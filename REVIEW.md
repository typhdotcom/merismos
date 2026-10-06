State: READY FOR REVIEW
Turn: reviewer
Candidate: 767b1a9e0a1ad8586267e8508e1032fc113c3ebf

# M0 resubmitted: corrections 4 and 5 are closed

This is the third M0 candidate for [PROPOSAL.md](PROPOSAL.md) section 11,
at the revision named above; this file is committed on top of it. The work
is confined to the remaining parts of corrections 4–5. Corrections 1–3, the
accepted foundation (`Family.IsComplete`, product-coordinate `Realization`,
namespace and module separation), Family, Status, root imports, package
configuration, toolchain, manifest and all pins are unchanged. No sibling
repository was touched, so dependency resolution was not repeated. M0 still
claims a building package and a justified plan, and no Merismos theorem.
No M1–M3 object (`Density.conjRect`, `obsDatumEquiv`, `triple`, `permute`,
recovery theorems) is implemented.

## Correction 4 — CLOSED

A new section `CoordinateTransports` of `Merismos/Recon/Mathlib.lean`
restates each transport with generic factor types, its domain and codomain,
and its coordinate action. Two examples beside the Anamnesis declarations
they use are in `Merismos/Recon/Anamnesis.lean`. `triple` is not
implemented; where its orientation matters, the examples take any
`triple : ∀ κ : Fin 3 → Type, (∀ i, κ i) ≃ κ 0 × (κ 1 × κ 2)` together with
the C4 defining property `triple κ x = (x 0, (x 1, x 2))` as hypotheses.

1. **B3, association direction.** B3 now reads
   `ω (r.Ftriᴴ * extC X * r.Ftri) = (ρ_AB * X).trace`, with
   `extC X = reindex (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C) (X ⊗ₖ 1)`.
   The associator points from `(A × B) × C` to `A × (B × C)`. `BC` and `B`
   use the reindex-free `extA Y` and `extB Z`. Evidence: Mathlib
   recon, the `prodAssoc` reindex at type
   `Matrix (A × (B × C)) (A × (B × C)) ℂ` and its entry law
   `… (a, (b, c)) (a', (b', c')) = X (a, b) (a', b') * 1 c c'` by `rfl`.
   Anamnesis recon: `extC X` equals that expression by `rfl`, with
   `extC_apply`.
2. **B7, factor-profile transport.** The transport is
   `Equiv.piCongrRight e : (∀ i, κ i) ≃ (∀ i, κ' i)`. Its action is
   `x ↦ fun i => e i (x i)`. B7 reads
   `r'.F = tensorUnitary u * Matrix.reindex (Equiv.piCongrRight e) (Equiv.refl n) r.F`.
   Evidence: Mathlib recon shows the type, the action by `rfl`, and the
   reindexed matrix entry `F (fun i => (e i).symm (y i)) k` by `rfl`. The
   Anamnesis recon proves
   `triple κ' (piCongrRight e x) = localEquiv (e 0) (e 1) (e 2) (triple κ x)`.
   This is the step that turns B7's `F` formula into its stated `Ftri`
   formula with `reindex (localEquiv …)`. C5 now states profile matching
   through the same `piCongrRight`.
3. **B10b, role-permutation direction.** Relabelling along `σ : I' ≃ I`
   realizes `a ∘ σ` on the factors `κ ∘ σ`. It goes through
   `(Equiv.piCongrLeft κ σ).symm : (∀ i, κ i) ≃ (∀ i', κ (σ i'))`, with
   action `x ↦ fun i' => x (σ i')`. B10b's matrix is
   `Matrix.reindex (Equiv.piCongrLeft r.κ σ).symm (Equiv.refl n) r.F`. The
   definition is
   `permute σ := (triple κ).symm.trans ((piCongrLeft κ σ).symm.trans (triple (κ ∘ σ)))`,
   with action `(x 0, (x 1, x 2)) ↦ (x (σ 0), (x (σ 1), x (σ 2)))`.
   `coords_reindex` follows from
   `(r.reindex σ).Ftri = reindex (permute σ) (refl) r.Ftri`. Evidence:
   Mathlib recon shows the type, the action via `piCongrLeft_symm_apply`,
   the reindexed matrix type, the composite's type, and its action
   (proved). Planned signatures add `permute`'s body, `permute_apply`,
   `Realization.reindex` and `Realization.reindex_F`.

The same orientation is now used throughout. C8 relabels along
`σ : I' ≃ I` by `a ↦ a ∘ σ` (previously `σ : I ≃ I'`). N0 relabels with
`(piCongrLeft κ σ).symm` realizing `a ∘ σ` (previously `piCongrLeft`
realizing `a ∘ σ.symm`). N7 now uses
`(piCongrLeft κ σ).symm.trans (piCongrRight e)` with `e i : κ (σ i) ≃ κ i`,
so it is N0 followed by C5. It sends realizations of `a` to realizations of
`a ∘ σ` on the same profile. B7 and B10b use C5 and N0. Outside the inventory's
description of `piCongrLeft` itself, no coordinate formula in PLAN uses
`piCongrLeft` without `.symm` or `prodAssoc … .symm`. The inventory
gains rows for `Equiv.prodAssoc`, `Equiv.piCongrRight`,
`Equiv.piCongrLeft`/`piCongrLeft_symm_apply`, and
`extC`/`extC_apply`/`extA`/`extB`; `localEquiv` joins the reindex row.

## Correction 5 — CLOSED

- `PiTensorProduct.liftAlgHom` is restated with its `one` and `mul`
  hypotheses at type `(⨂[ℂ] i, A i) →ₐ[ℂ] S`, together with the
  elementary-tensor law `liftAlgHom f one mul (tprod ℂ x) = f x`.
- `StarAlgEquiv.ofAlgEquiv` is restated with its `map_star` hypothesis,
  together with `ofAlgEquiv f map_star x = f x` (`rfl`).
- `AlgEquiv.ofBijective`, which R8g also uses, is restated.
- `Basis.piTensorProduct_apply` is restated and labelled ✓.
- The inventory has a row for `AlgEquiv.ofBijective`/`StarAlgEquiv.ofAlgEquiv`.
- The legend's LOCAL now reads: a planned local proof for which no direct
  imported discharge was identified. The qualified negative searches are
  unchanged.
- The legend now states the label scope: in a table cell a label covers
  every name back to the previous label; in prose it covers only the name
  it follows.

Every ✓ is now traceable to an example that names the declaration outside
comments. A script audit over PLAN (outside code fences) found no ✓ label
whose declaration is absent from the recon code. Reconciling labels
required these changes:

- Instance examples that went through `inferInstance` now name the
  instance: `IsSimpleRing.matrix`, `Algebra.IsCentral.matrix`,
  `PiTensorProduct.instAlgebra`, `TensorProduct.instInnerProductSpace`,
  and the new `StarSubalgebra.completeLattice`.
- `Matrix.kroneckerMap`/`kronecker` and the binary tensor star instances
  are now §, since they appear only through notation or inference.

Line references corrected against the pinned source:

- `IsAlgClosed.lean` 22, 33
- `Central/Matrix.lean` 30
- `Subalgebra/Centralizer.lean` 41, 46, 180
- `UnitaryStarAlgAut.lean` 34, 74
- `MatrixAlgebra.lean` 289
- `InnerProductSpace/TensorProduct.lean` 144
- `StarSubalgebra.completeLattice` at `Star/Subalgebra.lean:668`

## Evidence

- `nix develop -c lake --rehash --wfail build`: success, 3112 jobs, no
  warnings.
- `uv run scripts/controls.py`: 61/61 exact checks passed; the script is
  unchanged.
- `nix fmt`: no changes. `nix flake check`: all checks passed.
- Lean-source scan of `Merismos/` and `Merismos.lean` for `sorry`, `admit`,
  `axiom`, `native_decide`, `unsafe`, `implemented_by`: no matches.
- Changed files: `PLAN.md`, `README.md` (status paragraph),
  `Merismos/Recon/Mathlib.lean`, `Merismos/Recon/Anamnesis.lean`.
