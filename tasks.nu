def main [] {
    print "usage: nu tasks.nu <task>"
    print ""
    print "tasks:"
    print "  build     compile the Lean library"
    print "  cache     fetch prebuilt mathlib artifacts"
    print "  controls  run the exact control-matrix checks"
    print "  axioms    audit headline and closing-theorem axioms under --trust=0"
    print "  check     evaluate the flake, run its checks, and audit axioms"
    print "  fmt       rewrite the tree with the flake's formatters"
}

# Compile the Lean library
def "main build" [] {
    lake build
}

# Fetch prebuilt mathlib artifacts (run after changing lean-toolchain or the mathlib rev)
def "main cache" [] {
    lake exe cache get
}

# Run the exact control-matrix checks
def "main controls" [] {
    uv run scripts/controls.py
}

# Audit axioms of headline and closing theorems under --trust=0
def "main axioms" [] {
    math-docs axioms
    lake env lean --trust=0 scripts/Axioms.lean
}

# Evaluate the flake, run its checks, and audit axioms
def "main check" [] {
    nix flake check
    main axioms
}

# Rewrite the tree with the flake's formatters
def "main fmt" [] {
    nix fmt
}
