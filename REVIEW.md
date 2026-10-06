State: READY FOR REVIEW
Turn: reviewer
Candidate: 3faa99a9ffa4133cbbcc80c5d56ef38fad39a031

# M2 submitted: reconstruction of the labelled subsystem structure

This is the M2 candidate for [PROPOSAL.md](PROPOSAL.md) section 11, at the
revision named above; this file is committed on top of it. M0 and M1 stay
accepted as recorded at `ee15ed98`. The following are unchanged:

- `Family.IsComplete` (exactly commutation plus generation), `Realization`,
  `embedAt`, `LocalAlgebra`, and the orientation `F a(i) F* = LocalAlgebra`;
- the dependency pins, manifest, toolchain and `scripts/controls.py`;
- every M1 module.

No sibling repository was touched. M3 objects are not implemented.

## Route changes

PLAN routes R, N and F are rewritten as compiled. The endpoints and
hypotheses are the drawers' endpoints and hypotheses. Four proof steps
differ from the M0 plan:

- **R3 (remaining members generate the multiplicity algebra).** The
  averaging map is replaced by `eq_commutant_of_le_of_sup_eq_top`: on a
  nonempty `n`, `C ≤ B'` and `B ⊔ C = ⊤` imply `C = B'`. In bipartite
  coordinates for `B`, `C = C₀ ⊗ 1` and the relative commutant of `C₀` is
  scalar, so `C₀ = ⊤` by M1 double commutation. The same lemma gives every
  grouped law directly from completeness.
- **R4 (recursion).** The recursion peels the label `none` of `Option α`
  after relabelling `I ≃ Option (Fin k)`, instead of peeling `i` through
  `Equiv.piSplitAt`. The factor types `optionFactors d κ` reduce
  definitionally at `none` and `some j`.
- **R8a (tensor star).** The basis construction is replaced by
  `PiTensorProduct.lift` into `ConjModule`, the conjugate module. The star is
  a global `StarRing` instance on `⨂[ℂ] i, A i`; the pinned mathlib has none.
  `eq_star_of_tprod` proves uniqueness among conjugate-linear additive maps
  with the elementary-tensor law. Nothing is transported from the target.
- **N2 (inner automorphisms).** The matrix-unit-system proof is replaced by
  `exists_unitaryMap_of_starAlgHom`. A unital star map `ψ : M_X → M_n` whose
  range has scalar commutant is `M ↦ Fᴴ M F` for a unitary `F`. Local
  Skolem–Noether, `StarAlgEquiv.exists_unitary_conj`, is its bijective case.

PLAN's routes, dependency table, negative searches, obligation map,
compiled signatures, control signatures, module layout, C4/C5 text and
risks are updated to match.

## Drawers

### D6 — Prove completeness exactly characterizes realizations

Status: addressed

**The criterion.**

- `isComplete_iff_nonempty_realization [Nonempty n] : a.IsComplete ↔ Nonempty (Realization a)`,
  in `Family/Reconstruction.lean`. It combines:
  - `nonempty_realization`;
  - `Realization.isComplete`, which needs no `Nonempty n`.
- `Realization.ofComplete` is a chosen realization.
- `IsComplete` carries no factorization or injectivity field.
- `[Nonempty n]` is needed: on an empty `n` no unitary maps onto the nonempty
  product of factors.

**The recursion.**

- `nonempty_realization_aux` inducts on `card I`.
- The step is `nonempty_realization_option`:
  - `a none` is a factor and has a bipartite unitary `U`.
  - `IsComplete.commutant_eq` gives `(a none)' = ⨆ⱼ a (some j)`.
  - The family `b j := (conjAlg U (a (some j))).comap kronLeftHom` on `Fin m` is
    proved complete. Its generation is the drawer's requirement, proved before
    recursing: the images of the `b j` join to `conjAlg U ((a none)') = M_m ⊗ 1`,
    and `StarSubalgebra.map_injective` concludes.
- The empty-label case is `realization_of_isEmpty [IsEmpty I] [Nonempty n]`. It
  proves `Fintype.card n = 1 ∧ Nonempty (Realization a)` and constructs the
  realization with factors `Unit`.

**Consequences, all at full finite-index hypotheses.**

- `IsComplete.center_eq_bot`: factorhood.
- `IsComplete.commutant_eq : commutant (a i) = ⨆ j : {j // j ≠ i}, a j`, with
  `Models.singleLabel_commutant` for a single label (`= ⊥ = ℂ1`).
- `Realization.finrank_member : finrank ℂ (a i) = card (r.κ i) ^ 2`.
- `Realization.card_eq_prod : card n = ∏ card (r.κ i)`.
- `Realization.card_eq_profile`: `card (r.κ i) = a.profile i`, where
  `profile a i = Nat.sqrt (finrank ℂ (a i))`.

**Grouped laws** over `S T : Set I`, with `a.join S := ⨆ i ∈ S, a i`:

- `IsComplete.commutant_join : commutant (a.join S) = a.join Sᶜ`;
- `IsComplete.join_inf_join : a.join S ⊓ a.join T = a.join (S ∩ T)`;
- `join_sup_join : a.join S ⊔ a.join T = a.join (S ∪ T)`.

They are derived from completeness alone, so they hold for every complete
family, and on empty `n` through `Alg.eq_of_isEmpty`.

**Scalar slots and single labels** are covered without special cases;
the D10 models instantiate them.

Closure evidence: the theorems above, restated in Status at full hypotheses,
including the empty-label case and `eq_commutant_of_le_of_sup_eq_top`.

### D7 — Construct the actual multiplication star-isomorphism

Status: addressed

**The source involution** (`Family/TensorStar.lean`), for complex star
algebras `A i`:

- `star (⨂ₜ x) = lift starMultilinear` into `ConjModule`;
- instances `Star`, `InvolutiveStar`, `StarRing (⨂[ℂ] i, A i)` and
  `StarModule ℂ (⨂[ℂ] i, A i)`;
- `star_tprod : star (tprod ℂ x) = tprod ℂ fun i => star (x i)`;
- `tensor_star_star` and `tensor_star_mul`, proved on elementary tensors by
  `PiTensorProduct.induction_on`;
- `eq_star_of_tprod`, the uniqueness characterization.

The instance is a bare instance, not a type synonym.

**The multiplication equivalence** (`Family/Multiplication.lean`):

- `prodMap h X = Finset.univ.noncommProd (X ·) (h.pairwise X _)`. Commutation
  of the factors is justified by `Family.Commuting.pairwise`; multilinearity
  comes from `noncommProd_update_eq`.
- `mulHom h := liftAlgHom (prodMap h) …`, with
  `mulHom_tprod : mulHom h (tprod ℂ X) = univ.noncommProd (X ·) _`.
- `mulHom_star` holds on all tensors through `star_noncommProd`.
- `mulHom_surjective`: the star-closed range contains every member, so it
  contains `⊤`.
- `mulHom_injective [Nonempty n]`: dimensions agree, with
  `finrank_piTensorProduct_members` through `Basis.piTensorProduct` and a
  realization.
- `mulEquiv [Nonempty n] (h : a.IsComplete) : (⨂[ℂ] i, a i) ≃⋆ₐ[ℂ] Matrix n n ℂ`
  is `StarAlgEquiv.ofBijective (mulStarHom h.1) …`.
- `mulEquiv_tprod` and `mulEquiv_star` are its laws.

Closure evidence: the instances, `star_tprod`, `mulEquiv`, `mulEquiv_tprod`,
`mulEquiv_star` and the bijectivity pair, all restated in Status through the
root.

### D8 — Prove the exact local-unitary freedom and gauge kernel

Status: addressed

Profiles are matched by fixing one `κ` with `[∀ i, Nonempty (κ i)]`. The
family is `induced F i := conjAlg F.symm (LocalAlgebra κ i)`, and
`coe_induced` computes it as `{F* Y F | Y ∈ LocalAlgebra κ i}`
(`Family/Uniqueness.lean`).

**The normalizer theorem.**

- `conjAlg_localAlgebra_iff [Nonempty I] (W)`:
  `(∀ i, conjAlg W (LocalAlgebra κ i) = LocalAlgebra κ i) ↔ ∃ u, W.val = tensorUnitary u`.
- The forward direction is `eq_tensorUnitary_of_conjAlg_eq`:
  - `exists_factor_unitary` makes each factor map a star endomorphism of
    `M_{κ i}`;
  - `exists_unitaryMap_of_starAlgHom` (`Algebra/Inner.lean`) makes it inner;
  - the leftover scalar phase is absorbed into one factor using `[Nonempty I]`.
- The backward direction is `conjAlg_tensorUnitary`.

**Uniqueness.**

- `induced_eq_induced_iff [Nonempty I] (F G)`:
  `induced F = induced G ↔ ∃ u, G.val = tensorUnitary u * F.val`.
- The backward direction, `induced_tensorUnitary_comp`, needs no `Nonempty I`.

**Kernel.**

- `tensorUnitary_eq_one_iff u`:
  `tensorUnitary u = 1 ↔ ∃ z, (∀ i, ‖z i‖ = 1 ∧ u i = z i • 1) ∧ ∏ i, z i = 1`.
- It holds for any labels, including empty labels and one-dimensional factors.

**Free action.**

- `localUnitaries κ := tensorUnitary.range` is the gauge group.
- `localUnitaries_free`: if `g ∈ localUnitaries κ` and `g * F = F`, then `g = 1`.
- No injectivity of `tensorUnitary` is claimed.
  `Models.tensorUnitary_scalarSlots_not_injective` proves it fails at profile
  `(2, 1, 1)`.

**Empty-label counterexample.**

- `Models.emptyLabels_nonunique` uses the coordinate maps `1` and `-1` on `ℂ¹`
  with no labels.
- They induce the same family.
- For every `u`, `-1 ≠ tensorUnitary u * 1`.

Closure evidence: the theorems above, each restated in Status with its
explicit hypotheses, and the local Skolem–Noether theorem.

### D9 — Package reconstruction and its coordinate transports

Status: addressed

**The equivalence** (`Family/Uniqueness.lean`).

- `Presentations κ n` is the quotient of `UnitaryMap (∀ i, κ i) n` by
  `presentationSetoid`, where `G ~ F ↔ ∃ u, G.val = tensorUnitary u * F.val`.
- `CompleteFamilies κ n` is
  `{a // a.IsComplete ∧ ∀ i, finrank ℂ (a i) = card (κ i) ^ 2}`, with the
  family-side dimension constraints.
- `reconstructionEquiv κ n [Nonempty I] [Nonempty n]` has
  `toFun := presentationFamily`, the lift of `induced`, and
  `invFun a := ⟦reconstruct a⟧`.
- `reconstruct a` is `Realization.ofComplete` transported to `κ` by
  `Realization.matchProfile`, through `Equiv.piCongrRight` of
  `Fintype.equivOfCardEq`.

Laws:

- `reconstructionEquiv_mk : (reconstructionEquiv κ n ⟦F⟧).val = induced F`;
- `reconstructionEquiv_symm_apply`;
- `induced_reconstruct`;
- both round trips: `reconstructionEquiv_symm_apply_apply` and
  `reconstructionEquiv_apply_symm_apply`;
- `coe_induced`, the induced-algebra computation law.

Fibers:

- `fiberEquiv F : {G // induced G = induced F} ≃ localUnitaries κ` sends
  `G ↦ G F*`, with inverse `g ↦ g F`.
- Each fiber is therefore one local-unitary orbit, acted on freely and
  transitively.

**Ambient covariance.**

- `induced_comp_symm : induced (F.comp U.symm) = fun i => conjAlg U (induced F i)`;
- `IsComplete.conj`, `Realization.conj` with `(r.conj U).F = r.F * U*`;
- `CompleteFamilies.conj` and `reconstructionEquiv_comp_symm`.

**Label covariance.** The orientation is the checked one.
`Realization.relabel r σ : Realization (a ∘ σ)` for `σ : I' ≃ I` has:

- factors `(r.relabel σ).κ i' = r.κ (σ i')`;
- `Realization.relabel_F : (r.relabel σ).F = Matrix.reindex (Equiv.piCongrLeft r.κ σ).symm (Equiv.refl n) r.F`.

At the presentation level:

- `relabelMap F σ` and `induced_relabelMap : induced (relabelMap F σ) = induced F ∘ σ`;
- `CompleteFamilies.relabel σ` transports the profile to `κ ∘ σ`;
- `reconstructionEquiv_relabelMap` commutes the equivalence with relabelling.

Profile matching uses `Equiv.piCongrRight` (`Realization.matchProfile`,
`conjAlg_ofEquiv_congr`).

**Permutations at a fixed profile.**

- `permOp σ e` for `σ : Equiv.Perm I` and `e i : κ (σ i) ≃ κ i` is relabelling
  followed by profile matching.
- `exists_perm_iff [Nonempty I] (F G)`: `∃ σ, induced G = induced F ∘ σ` holds
  exactly when `∃ σ e u, G.val = tensorUnitary u * (permOp σ e).val * F.val`.
- `permutes_localAlgebra_iff [Nonempty I] (W)` is the corresponding unlabelled
  normalizer.
- Both are image statements over `(σ, e, u)`: scalar slots stay as labelled
  members, and no faithfulness is asserted.

Closure evidence: the equivalence with its actual maps, both round trips,
the computation law, `fiberEquiv`, and the ambient, label and permutation
theorems, all restated in Status.

### D10 — Formalize controls 1, 2, 4 and the boundary cases

Status: addressed

All models go through the public definitions and the general M2 results
(`Merismos/Models/`). `Models/Pair.lean` proves
`induced (pairCoords κ) = stdPairOf κ = ![kroneckerLeft (κ 0) (κ 1), kroneckerRight (κ 0) (κ 1)]`.

**Control 1** (`QubitQutrit.lean`).

- `qubitQutrit = ![kroneckerLeft (Fin 2) (Fin 3), kroneckerRight (Fin 2) (Fin 3)]`.
- `qubitQutrit_isComplete`, and `qubitQutrit_profile = ![2, 3]`.
- `qubitQutrit_finrank` gives dimensions 4 and 9.
- `qubitQutrit_commutant` and `qubitQutrit_center`.
- The standard realization: `qubitQutrit_realization : induced qqCoords = qubitQutrit`.
- `qubitQutrit_roundTrip`: `reconstructionEquiv ⟦qqCoords⟧ = qubitQutritFamily`,
  and the inverse returns `⟦qqCoords⟧`.

**Control 2** (`Cnot.lean`).

- `cnot = UnitaryMap.ofEquiv cnotEquiv`, where `cnotEquiv (a, b) = (a, b + a)`.
- `cnot_conj_X : C (X ⊗ 1) C* = X ⊗ X` and `cnot_conj_Z : C (1 ⊗ Z) C* = Z ⊗ Z`.
- Both families are complete with profile `(2, 2)`: `stdPair_isComplete`,
  `cnotPair_isComplete`, `stdPair_profile`, `cnotPair_profile`.
- `cnotPair_realization` is its coordinate realization `F C*`.
- Non-membership certificates in both original factor algebras:
  - `xx_notMem_stdPair i`, at entry `((0,0),(1,1))`;
  - `zz_notMem_stdPair i`, at two diagonal entries.
- `xx_mem_cnotPair` and `zz_mem_cnotPair`.
- `cnotPair_ne_stdPair σ`, for both label permutations.
- `forget_cnotPair`.

**Control 4** (`Multiplicity.lean`). The ambient space is
`ℂ² ⊗ (ℂ² ⊗ ℂ²)`, with `leftQubit = kroneckerLeft (Fin 2) (Fin 2 × Fin 2) = M₂ ⊗ 1₄`.

- `leftQubit_center`, `leftQubit_commutant` and `finrank_leftQubit`, giving
  dimensions 4 and 16.
- `leftQubit_normalForm_unique nf`: every normal form has one sector with
  `(m, d) = (4, 2)`; `leftQubit_normalForm` gives existence.
- `leftQubit_fixed_pointwise V X hX`: `(1 ⊗ V) X (1 ⊗ V)* = X` for every unitary
  `V` and every `X ∈ D`.
- `refinement b = Fin.cons leftQubit (fun j => (b j).map kronRightHom)`, with
  `refinement_isComplete`.
- `refinements_isComplete`, and `refinements_supplied_ne`: both refinements have
  member `0` equal to `leftQubit` and differ, by `1 ⊗ (X ⊗ X)`.

**Boundary** (`Boundary.lean`).

- `singleLabel_isComplete_iff` and `singleLabel_commutant`.
- `doubleFull_generated_not_commuting`: the family generates `M₂` and fails
  commutation, witnessed by `XZ ≠ ZX`. The accepted block-pair model remains
  the converse failure.
- `scalarSlots = ![⊤, ⊥, ⊥]`: `scalarSlots_isComplete`,
  `scalarSlots_profile = ![2, 1, 1]`, `scalarSlots_realization`, and
  `tensorUnitary_scalarSlots_not_injective`.
- Dimension one: `dimOne`, and the empty-label `card n = 1` instance of
  `realization_of_isEmpty`.
- `emptyLabels_nonunique`, from D8.

Closure evidence: the compiled model theorems above and their Status
examples. `scripts/controls.py` is unchanged supporting evidence.

### D11 — Prove the loss of information and universal symmetry obstruction

Status: addressed

In `Forgetting.lean`:

- `IsComplete.forget_eq_top`: `forget` returns `⊤` for every complete family.
- `TwoQubitFamilies n` is `{a : Family (Fin 2) n // a.IsComplete ∧ a.profile = ![2, 2]}`.
- `forget_not_injective`: `forget` is not injective on
  `TwoQubitFamilies (Fin 2 × Fin 2)`. The standard and CNOT pairs have equal
  `forget` and differ by `cnotPair_ne_stdPair`.

**Universal obstruction.**

- `exists_stdPair_coords`: every complete `a` with `profile = ![2, 2]` is
  `conjAlg Φ* stdPair` for a unitary `Φ`. The proof:
  - derives `Nonempty n` from the profile;
  - realizes `a`;
  - matches the profile to `Fin 2` factors;
  - composes with `pairCoords`.
- `exists_unitary_moves h hp : ∃ U, ∀ σ : Equiv.Perm (Fin 2), (fun i => conjAlg U (a i)) ≠ a ∘ σ`
  holds for every such `a` on every finite `n`, with `U = Φ* C Φ`. This
  transports control 2's witness through reconstruction. It does not move
  only the standard family.

**No equivariant choice.**

- `no_equivariant_choice` rules out any assignment `c : Alg n → Family (Fin 2) n`
  with:
  - `c ⊤` complete with profile `(2, 2)`;
  - `∀ U D, ∃ σ, c (conjAlg U D) = (fun i => conjAlg U (c D i)) ∘ σ`.
- The proof uses `conjAlg U ⊤ = ⊤`.
- The datum is the embedded full algebra alone. No claim about noncomputable
  choice is made.

Closure evidence: the fixed-profile non-injectivity and the universally
quantified obstruction, restated in Status.

### D12 — Keep M2 claims, imports and proof evidence reviewable

Status: addressed

**Root and Status.**

- `Merismos.lean` imports all 14 new modules.
- `Merismos/Status.lean` mirrors D6–D11 at full hypotheses and keeps every M0
  and M1 example.

**Docs.**

- README describes the proved M2 results and states that M3 is not proved.
- PLAN marks routes S, R, N and F as compiled. The obligation map marks M2 rows
  PROVED and keeps route B as M3 obligations.

**Imports.** `#min_imports` was run on a copy of each new module:

- `Family/Coordinates` dropped `Mathlib.Algebra.Star.BigOperators`.
- `Family/TensorStar` was pruned to `Data.Complex.Basic`,
  `LinearAlgebra.DFinsupp` and `RingTheory.PiTensorProduct`.
- Every other new module already imported exactly its reported set.
- `Status` declares only examples and imports exactly the modules it restates.

**Axiom audit.** `scripts/Axioms.lean` now names 94 declarations: the 33 from
M1 and 61 new. Through `import Merismos`, every one reports exactly
`[propext, Classical.choice, Quot.sound]`. The new names, under `Merismos.`:

- reconstruction:
  - `eq_commutant_of_le_of_sup_eq_top`, `iSup_localAlgebra`, `isComplete_localAlgebra`;
  - `Family.IsComplete.{commutant_join, join_inf_join, commutant_eq, center_eq_bot}`;
  - `realization_of_isEmpty`, `nonempty_realization`, `isComplete_iff_nonempty_realization`;
  - `Realization.{isComplete, finrank_member, card_eq_prod, relabel_F}`;
- multiplication:
  - `star_tprod`, `eq_star_of_tprod`;
  - `mulEquiv`, `mulEquiv_tprod`, `mulEquiv_star`, `mulHom_injective`, `mulHom_surjective`;
- normalizer and gauge:
  - `exists_unitaryMap_of_starAlgHom`, `StarAlgEquiv.exists_unitary_conj`;
  - `conjAlg_localAlgebra_iff`, `induced_eq_induced_iff`;
  - `tensorUnitary_eq_one_iff`, `localUnitaries_free`;
- equivalence and transport:
  - `coe_induced`, `reconstructionEquiv`, `reconstructionEquiv_symm_apply_apply`,
    `reconstructionEquiv_apply_symm_apply`, `induced_reconstruct`, `fiberEquiv`;
  - `induced_comp_symm`, `reconstructionEquiv_comp_symm`;
  - `induced_relabelMap`, `reconstructionEquiv_relabelMap`;
  - `exists_perm_iff`, `permutes_localAlgebra_iff`;
- models (`Models.`):
  - control 1: `qubitQutrit_roundTrip`, `qubitQutrit_profile`;
  - control 2: `cnot_conj_X`, `cnot_conj_Z`, `xx_notMem_stdPair`,
    `zz_notMem_stdPair`, `cnotPair_ne_stdPair`;
  - control 4: `leftQubit_normalForm_unique`, `leftQubit_fixed_pointwise`,
    `refinements_isComplete`, `refinements_supplied_ne`;
  - boundary: `singleLabel_isComplete_iff`, `singleLabel_commutant`,
    `doubleFull_generated_not_commuting`, `scalarSlots_realization`,
    `tensorUnitary_scalarSlots_not_injective`, `dimOne`, `emptyLabels_nonunique`;
- obstruction: `Family.IsComplete.forget_eq_top`, `forget_not_injective`,
  `exists_unitary_moves`, `no_equivariant_choice`.

## Evidence

All of the following were run on the candidate revision.

- `rm -rf .lake/build && nix develop -c lake --rehash --wfail build`:
  success, 3135 jobs, no warnings, from a clean project build directory.
- `nix develop -c nu tasks.nu axioms`: 94 declarations, each
  `[propext, Classical.choice, Quot.sound]`.
- Case-sensitive scan (`rg -s -w`) of `Merismos/`, `Merismos.lean` and
  `scripts/` for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`,
  `implemented_by`: no matches.
- `nix fmt`: no changes. `nix flake check`: all checks passed.
- `nu tasks.nu controls`: 61/61 exact checks passed. The script is unchanged
  and supports, but does not prove, the Lean statements.
- The datum, pins, manifest and toolchain are unchanged, so the M0
  fresh-resolution evidence still applies.

Changed files since `ee15ed98`:

- new:
  - `Merismos/Algebra/{Conjugation,Complement,Inner}.lean`;
  - `Merismos/Family/{Coordinates,Reconstruction,TensorStar,Multiplication,Uniqueness}.lean`;
  - `Merismos/Forgetting.lean`;
  - `Merismos/Models/{Pair,QubitQutrit,Cnot,Multiplicity,Boundary}.lean`;
- modified: `Merismos.lean`, `Merismos/Status.lean`, `scripts/Axioms.lean`,
  `PLAN.md`, `README.md`.
