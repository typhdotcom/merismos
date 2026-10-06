def main [] {
    print "usage: nu tasks.nu <task>"
    print ""
    print "tasks:"
    print "  build     compile the Lean library"
    print "  cache     fetch prebuilt mathlib artifacts"
    print "  controls  run the exact control-matrix checks"
    print "  axioms    print the axioms of the closing theorems"
    print "  check     evaluate the flake and run its checks"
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

# Print the axioms of the closing theorems
def "main axioms" [] {
    lake env lean scripts/Axioms.lean
}

# Evaluate the flake and run its checks
def "main check" [] {
    nix flake check
}

# Rewrite the tree with the flake's formatters
def "main fmt" [] {
    nix fmt
}
