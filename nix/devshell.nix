{ inputs, self, ... }:
{
  perSystem =
    { pkgs, system, ... }:
    let
      math = inputs.math.packages.${system};
    in
    {
      checks.docs = pkgs.runCommand "check-merismos-docs" { } ''
        ${math.math-docs}/bin/math-docs check ${self}
        touch "$out"
      '';

      devShells.default = pkgs.mkShell {
        packages = [
          math.math-docs
          math.blueprint
          math.verify
          pkgs.bubblewrap
          pkgs.elan
          pkgs.git
          pkgs.curl
          pkgs.nushell
        ];

        # pkgs.elan supplies the lake/lean proxies; ELAN_HOME is only where the
        # toolchain named in ../lean-toolchain gets cached on first use.
        shellHook = ''
          export ELAN_HOME="''${ELAN_HOME:-$HOME/.elan}"
          # Comparator looks up nanoda_bin on PATH. Elan has no proxy for it.
          if [ -f lean-toolchain ] && toolchain=$(lean --print-prefix); then
            export PATH="$PATH:$toolchain/bin"
          fi
        '';
      };
    };
}
