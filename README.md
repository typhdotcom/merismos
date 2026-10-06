# merismos

*Subsystems from observable algebras*

Merismos is a Lean 4 project about what operational information determines
the parts of a finite quantum system. Its question is:

> When do operations determine parts?

[PROPOSAL.md](PROPOSAL.md) specifies reconstruction of tensor factors from
complete labelled observable-algebra families, uniqueness up to the stated
coordinate symmetries, sector and multiplicity structure for a single
algebra, and exact controls for information lost by forgetting the family.
The planned bridge to Anamnesis identifies restriction of observable states
with its actual marginal comparison and recovery theory.

## Built status

M0 is accepted: the package builds on the accepted Anamnesis baseline,
the algebra datum is defined, and [PLAN.md](PLAN.md) records the reviewed
proof route. M1's spatial normal form is the next milestone; `REVIEW.md`
carries its obligations. No Merismos structural theorem is proved yet.

`Merismos/Family.lean` defines the datum in finite matrix coordinates: an
observable algebra is a `StarSubalgebra ℂ (Matrix n n ℂ)`, `commutant` and
`center` are the embedded commutant and center, a labelled family is
`I → Alg n`, and `Family.IsComplete` is exactly pairwise commutation of
distinct members together with `⨆ i, a i = ⊤`. A `Realization` is a choice
of factor index types `κ i`, a unitary `F` from the ambient coordinates to
the product coordinates `Π i, κ i`, and for each label the equality of
`F a(i) F*` with the full local factor algebra `LocalAlgebra κ i`. Whether a
realization exists, and how unique it is, are the M2 obligations.

`Merismos/Recon/Mathlib.lean` and `Merismos/Recon/Anamnesis.lean` compile
the dependency reconnaissance: each example restates a declaration of the
pinned mathlib, Amalgam or Anamnesis with the hypotheses it actually
carries. The Wedderburn–Artin examples show the algebraic-versus-unitary
gap in the imported statements; PLAN.md's proof route does not pass through
them. The coordinate transports of the bridge (associator, per-factor
profile matching, role relabelling) are restated with their domains,
codomains and actions.

`scripts/controls.py` checks every control matrix of PROPOSAL section 9 in
exact arithmetic (61 checks). These are identities about specific matrices,
not theorems.

## Dependencies

The package pins `leanprover/lean4:v4.33.1` and requires Anamnesis by git at
its accepted candidate `cee4f48b03d4c0a568c852da13966178b163b5ff`, inheriting
Amalgam `3c4d5607` and mathlib `0df444a3` (v4.33.1). Fresh resolution of all
manifest entries from their published sources and a fresh Merismos build
using pinned dependency caches have been verified.

## Working

```text
nix develop            # elan, lake, git, curl, nushell
nu tasks.nu build      # lake build
nu tasks.nu controls   # uv run scripts/controls.py
nu tasks.nu check      # nix flake check
nu tasks.nu fmt        # nix fmt
```

The supplied grouping of accessible observables remains an explicit
assumption of the program.
