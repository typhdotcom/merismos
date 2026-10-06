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

M0 is accepted. M1, the spatial structure of one observable algebra, is
implemented and awaiting review; `REVIEW.md` carries the review state.
Reconstruction of tensor factors (M2) and the bridge to Anamnesis (M3) are
not yet proved.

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

For every `D : Alg n` on a nonempty finite index type,
`spatialNormalForm` gives finite nonempty sectors `J`, positive
multiplicities `m j` and block sizes `d j`, and a rectangular unitary
`V : Matrix (Σ j, Fin (m j) × Fin (d j)) n ℂ` with
`V D V* = ⨁ⱼ 1_{m j} ⊗ M_{d j}` and `V D' V* = ⨁ⱼ M_{m j} ⊗ 1_{d j}` as
equalities of embedded sets (`Merismos/Algebra/NormalForm.lean`). The sector
projections are exactly the minimal nonzero central projections of `D`
(`sectorEquiv`), `dim (p_j D p_j) = d_j²`, `rank p_j = m_j d_j`,
`dim D = Σ d_j²` and `dim H = Σ m_j d_j`, and any two normal forms are
matched preserving sectors and both integers (`exists_matching`). The proof
decomposes `ℂⁿ` into irreducible invariant subspaces, groups them by
Schur's lemma, and reads `V` off an adapted orthonormal basis
(`Merismos/Algebra/Invariant.lean`, `AdaptedBasis.lean`).

`Merismos/Algebra/DoubleCommutant.lean` proves `D'' = D` from Jacobson
density. `Merismos/Algebra/Criterion.lean` proves `D ∨ D' = Z(D)'` and
`D ∨ D' = ⊤ ↔ Z(D) = ℂ1`, and gives the one-sector bipartite form when the
center is scalar. `Merismos/Algebra/Factor.lean` proves that `M_L ⊗ 1` and
`1 ⊗ M_K` on `L × K` are each other's commutants and meet in the scalars.

`Merismos/Models/BlockPair.lean` is control 3. `M₂ ⊕ M₂` on `ℂ⁴` has
commutant and center `ℂ1 ⊕ ℂ1`, two sectors with `(m, d) = (1, 2)` in every
normal form, and `D ∨ D' = D ≠ M₄`. Its dimensions are 8, 2, 2, corners 4 and
ranks 2. The multiplication map `D ⊗[ℂ] D' → M₄` sends the nonzero tensor
`P ⊗ Q` of the two sector projections to `0`.

`Merismos/Status.lean` restates these results at their full hypotheses.
`nu tasks.nu axioms` prints the axioms of the closing theorems: `propext`,
`Classical.choice` and `Quot.sound` only.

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
nu tasks.nu axioms     # #print axioms for the closing theorems
nu tasks.nu check      # nix flake check
nu tasks.nu fmt        # nix fmt
```

The supplied grouping of accessible observables remains an explicit
assumption of the program.
