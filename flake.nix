{
  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/release-25.05";
    flake-utils.url = "github:numtide/flake-utils";
  };
  outputs = { self, nixpkgs, flake-utils, ... }: flake-utils.lib.eachDefaultSystem (system: let
    pkgs = import nixpkgs {
      inherit system;
    };
  in {
    devShells.default = pkgs.mkShellNoCC {
      buildInputs = (with pkgs; [
        coqPackages_8_20.vscoq-language-server
        coqPackages_9_0.coq # vscoq needs coqtop
        languagetool
      ]) ++ (with pkgs.rocqPackages_9_0; [
        rocq-core
        stdlib
      ]);
    };
  });
}
