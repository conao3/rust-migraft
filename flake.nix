{
  description = "migraft: offline DDL-to-migration SQL generator with static lock checks and a Lean 4 verified diff core";
  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";
    flake-parts.url = "github:hercules-ci/flake-parts";
    treefmt-nix = {
      url = "github:numtide/treefmt-nix";
      inputs.nixpkgs.follows = "nixpkgs";
    };
    leanfran = {
      url = "github:conao3/lean-leanfran";
      inputs.nixpkgs.follows = "nixpkgs";
    };
    leankeel = {
      url = "github:conao3/rust-leankeel";
      inputs.nixpkgs.follows = "nixpkgs";
    };
  };
  outputs =
    inputs:
    inputs.flake-parts.lib.mkFlake { inherit inputs; } {
      systems = [
        "x86_64-linux"
        "aarch64-darwin"
      ];
      imports = [ inputs.treefmt-nix.flakeModule ];
      perSystem =
        { pkgs, system, ... }:
        let
          leanfran = inputs.leanfran.packages.${system}.leanfran;
          cargo-leanfran = inputs.leanfran.packages.${system}.cargo-leanfran.overrideAttrs {
            doCheck = false;
          };
        in
        {
          treefmt = {
            projectRootFile = "flake.nix";
            programs.nixfmt.enable = true;
            programs.rustfmt.enable = true;
            programs.shfmt.enable = true;
          };
          devShells.default = pkgs.mkShell {
            packages = [
              pkgs.cargo
              pkgs.rustc
              pkgs.clippy
              pkgs.rustfmt
              pkgs.rust-analyzer
              pkgs.lean4
              pkgs.gnumake
              pkgs.postgresql_17
              pkgs.rustPlatform.bindgenHook
              leanfran
              cargo-leanfran
              (inputs.leankeel.packages.${system}.default.overrideAttrs { doCheck = false; })
            ];
            LEANFRAN_CLI = "${leanfran}/bin/leanfran";
          };
          packages.default = pkgs.rustPlatform.buildRustPackage {
            pname = "migraft";
            version = "0.2.1";
            src = ./.;
            cargoLock.lockFile = ./Cargo.lock;
            doCheck = false;
            nativeBuildInputs = [ pkgs.rustPlatform.bindgenHook ];
            dontCargoUseSystemLibs = true;
            LEANFRAN_OFFLINE = "1";
            meta.mainProgram = "migraft";
            meta.license = pkgs.lib.licenses.asl20;
          };
        };
    };
}
