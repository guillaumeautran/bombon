{
  pkgs,
  lib,
  writeText,
  runCommand,
  jq,
}:

let

  # Find the outputs of a derivation.
  #
  # Returns a list of all derivations that correspond to an output of the input
  # derivation.
  drvOutputs =
    drv: if builtins.hasAttr "outputs" drv then map (output: drv.${output}) drv.outputs else [ drv ];

  # Find the dependencies of a derivation via it's `drvAttrs`.
  #
  # Returns a list of all dependencies.
  drvDeps =
    drv:
    lib.concatMap (
      v:
      if lib.isDerivation v then
        drvOutputs v
      else if lib.isList v then
        lib.concatMap drvOutputs (lib.filter lib.isDerivation v)
      else
        [ ]
    ) (builtins.attrValues drv.drvAttrs);

  wrap = drv: {
    key = drv.outPath;
    inherit drv;
  };

  contextReferences =
    value:
    if builtins.isString value then
      lib.mapAttrsToList (path: context: {
        inherit path;
        outputs = context.outputs or [ ];
        allOutputs = context.allOutputs or false;
      }) (builtins.getContext value)
    else if lib.isList value then
      lib.concatMap contextReferences value
    else if builtins.isAttrs value && !(lib.isDerivation value) then
      lib.concatMap contextReferences (builtins.attrValues value)
    else
      [ ];

  contextDerivations =
    drv:
    let
      # Contexts only carry a .drv path. Resolve a matching top-level package
      # candidate, and reject it unless its drvPath matches exactly.
      resolve =
        reference:
        let
          storeName = builtins.match "[0-9a-z]{32}-(.*)\\.drv" (builtins.baseNameOf reference.path);
          packageName = if storeName == null then null else (lib.parseDrvName (builtins.head storeName)).name;
          packageNameParts = if packageName == null then [ ] else lib.splitString "-" packageName;
          packageNamespace =
            if packageNameParts == [ ] then
              null
            else
              builtins.match "([a-zA-Z]+).*" (builtins.head packageNameParts);
          namespaceNames =
            if packageNamespace == null then
              [ ]
            else
              lib.filter (
                name: lib.hasSuffix "Packages" name && lib.hasPrefix (builtins.head packageNamespace) name
              ) (builtins.attrNames pkgs);
          suffixParts = lib.drop 1 packageNameParts;
          nestedNames = lib.unique (
            lib.concatMap (
              index:
              let
                parts = lib.drop index suffixParts;
              in
              [
                (lib.concatStringsSep "-" parts)
                (lib.concatStrings parts)
              ]
            ) (lib.genList (index: index) (builtins.length suffixParts))
          );
          candidateAt =
            attrs: name:
            if !builtins.hasAttr name attrs then
              null
            else
              let
                value = builtins.tryEval (builtins.getAttr name attrs);
                isDerivation =
                  if value.success then
                    builtins.tryEval (lib.isDerivation value.value)
                  else
                    {
                      success = false;
                      value = false;
                    };
              in
              if isDerivation.success && isDerivation.value then value.value else null;
          topLevelCandidates = if packageName == null then [ ] else [ (candidateAt pkgs packageName) ];
          nestedCandidates = lib.concatMap (
            namespace:
            let
              scopeResult = builtins.tryEval (builtins.getAttr namespace pkgs);
            in
            if !scopeResult.success then [ ] else map (name: candidateAt scopeResult.value name) nestedNames
          ) namespaceNames;
          candidateMatches =
            candidate:
            if candidate == null then
              false
            else
              let
                result = builtins.tryEval (candidate.drvPath == reference.path);
              in
              result.success && result.value;
          candidate = lib.findFirst candidateMatches null (topLevelCandidates ++ nestedCandidates);
          candidateFound = candidate != null;
          outputs =
            if !candidateFound then
              [ ]
            else if reference.allOutputs || reference.outputs == [ ] then
              candidate.outputs
            else
              reference.outputs;
        in
        if !candidateFound then
          [ ]
        else
          map (output: candidate.${output}) (lib.filter (output: builtins.hasAttr output candidate) outputs);
    in
    lib.concatMap resolve (lib.concatMap contextReferences (builtins.attrValues drv.drvAttrs));

  # Walk through the whole DAG of dependencies, using the `outPath` as an
  # index for the elements.
  #
  # Returns a list of all of `drv`'s buildtime dependencies.
  # Elements in the list have two fields:
  #
  #  - key: the store path of the input.
  #  - drv: the actual derivation object.
  #
  # All outputs are included because they have different outPaths
  buildtimeDerivations =
    drv0:
    builtins.genericClosure {
      startSet = map wrap (drvOutputs drv0);
      operator = item: map wrap (drvDeps item.drv);
    };

  metadataDerivations =
    drv0:
    let
      allDerivations = buildtimeDerivations drv0;
      derivationsWithContext = builtins.genericClosure {
        startSet = allDerivations;
        operator = item: map wrap (contextDerivations item.drv);
      };
      buildtimePaths = map (item: item.key) allDerivations;
    in
    builtins.filter (item: !(builtins.elem item.key buildtimePaths)) derivationsWithContext;

  # Like lib.getAttrs but omit attrs that do not exist.
  optionalGetAttrs =
    names: attrs: lib.genAttrs (builtins.filter (x: lib.hasAttr x attrs) names) (name: attrs.${name});

  # Retrieve only the required fields from a derivation.
  #
  # Also renames outPath so that builtins.toJSON actually emits JSON and not
  # only the nix store path.
  fields =
    metadataOnly: drv:
    let
      # A derivation whose `meta.license` is a hand-rolled attrset or a plain string
      # does not carry `licenseType`, so `lib.licenses.toSPDX` throws
      # `attribute 'licenseType' missing` and aborts the entire SBOM. Guard the call.
      toSPDX =
        license:
        if license ? licenseType then
          lib.licenses.toSPDX license
        else if lib.isString license then
          license
        else
          "LicenseRef-unknown";

      meta = lib.recursiveUpdate drv.meta (
        lib.optionalAttrs (drv.meta ? license) {
          license = if !(lib.isList drv.meta.license) then toSPDX drv.meta.license else drv.meta.license;
        }
      );
    in
    (optionalGetAttrs [
      "name"
      "pname"
      "version"
      "outputName"
      "outputHash"
    ] drv)
    // {
      path = drv.outPath;
      inherit metadataOnly;
    }
    // lib.optionalAttrs (drv ? src && drv.src ? urls) {
      src = {
        inherit (drv.src) urls;
      }
      // lib.optionalAttrs (drv.src ? outputHash) {
        hash = drv.src.outputHash;
      };
    }
    // lib.optionalAttrs (!metadataOnly) {
      patches = lib.flatten (drv.patches or [ ]);
      # The store paths of this derivation's direct build-time dependencies, so the transformer can emit build-time `dependsOn` edges.
      buildReferences = lib.unique (map (o: o.outPath) (drvDeps drv));
    }
    // lib.optionalAttrs (!metadataOnly && drv ? bombonVendoredSbom) {
      vendoredSbom = drv.bombonVendoredSbom.outPath;
    }
    // lib.optionalAttrs (drv ? meta) {
      inherit meta;
    };

in

drv: extraPaths:

let

  allDrvs = [ drv ] ++ extraPaths;

  allBuildtimeDerivations = lib.flatten (map buildtimeDerivations allDrvs);

  allMetadataDerivations = lib.concatMap metadataDerivations allDrvs;

  allFields =
    map (item: fields false item.drv) allBuildtimeDerivations
    ++ map (item: fields true item.drv) allMetadataDerivations;

  # The transformer reads only the patches and vendored SBOMs. The other store
  # paths are just names to it, and with their context building the SBOM
  # would realise the whole build closure.
  unformattedJson = writeText "${drv.name}-unformatted-buildtime-dependencies.json" (
    builtins.unsafeDiscardStringContext (builtins.toJSON allFields)
  );

  readPaths = lib.concatMap (
    f: (f.patches or [ ]) ++ lib.optional (f ? vendoredSbom) f.vendoredSbom
  ) allFields;

in

# Format the json so that the transformer can better report where errors occur
runCommand "${drv.name}-buildtime-dependencies.json"
  {
    # There are too many paths for an environment variable.
    __structuredAttrs = true;
    inherit readPaths;
  }
  ''
    ${jq}/bin/jq < ${unformattedJson} > "$out"
  ''
