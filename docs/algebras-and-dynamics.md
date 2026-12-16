# Observable Algebras, Spatial Normal Form, and Dynamics

A single observable algebra `D : Alg n` (`StarSubalgebra ℂ (Matrix n n ℂ)`) on a nonempty finite-dimensional space determines an intrinsic sector decomposition into multiplicity and factor blocks, unique up to sector matching, and characterizes exactly which Hamiltonians preserve `D` under unitary evolution.

## Double commutant, center criterion, and spatial normal form

<!-- finding:spatial_normal_form -->

Every finite-dimensional embedded star subalgebra `D` satisfies `D'' = D`,
`D ⊔ D' = ⊤ ↔ Z(D) = ⊥`, and admits a rectangular-unitary spatial normal form
`V D V* = ⨁ⱼ 1_{m j} ⊗ M_{d j}`, `V D' V* = ⨁ⱼ M_{m j} ⊗ 1_{d j}` unique up
to sector matching; non-scalar center (`M₂ ⊕ M₂`) creates a nonzero tensor
kernel in `D ⊗ D' → M₄`, and multiplicity (`M₂ ⊗ 1₄`) admits distinct complete
refinements.

<!-- /finding -->

In [`Merismos/Family.lean`](../Merismos/Family.lean), [`Alg`](../Merismos/Family.lean#L35 "lean:Merismos.Alg"), [`commutant`](../Merismos/Family.lean#L40 "lean:Merismos.commutant") (`D'`), and [`center`](../Merismos/Family.lean#L44 "lean:Merismos.center") (`Z(D) = D ⊓ D'`) define the single-algebra primitives. Built from irreducible invariant subspaces and Schur's lemma ([`Merismos/Algebra/Invariant.lean`](../Merismos/Algebra/Invariant.lean), [`AdaptedBasis.lean`](../Merismos/Algebra/AdaptedBasis.lean)), the structural theorems are:

- **Double commutant** ([`Merismos/Algebra/DoubleCommutant.lean`](../Merismos/Algebra/DoubleCommutant.lean)): [`commutant_commutant`](../Merismos/Algebra/DoubleCommutant.lean#L133 "lean:Merismos.commutant_commutant") proves `D'' = D` via semisimplicity and Jacobson density.
- **Spatial normal form** ([`Merismos/Algebra/NormalForm.lean`](../Merismos/Algebra/NormalForm.lean)): [`spatialNormalForm`](../Merismos/Algebra/NormalForm.lean#L338 "lean:Merismos.spatialNormalForm") produces finite nonempty sectors `J`, positive multiplicities `m j` and block sizes `d j`, and a rectangular unitary `V` with `V D V* = ⨁ⱼ 1_{m j} ⊗ M_{d j}` and `V D' V* = ⨁ⱼ M_{m j} ⊗ 1_{d j}`. The sector projections are the minimal nonzero central projections, and [`SpatialNormalForm.exists_matching`](../Merismos/Algebra/NormalForm.lean#L522-L524 "lean:Merismos.SpatialNormalForm.exists_matching") proves uniqueness of `(m j, d j)` up to sector bijection.
- **Center criterion** ([`Merismos/Algebra/Criterion.lean`](../Merismos/Algebra/Criterion.lean)): `D ⊔ D' = Z(D)'`, [`sup_commutant_eq_top_iff`](../Merismos/Algebra/Criterion.lean#L54 "lean:Merismos.sup_commutant_eq_top_iff") proves `D ⊔ D' = ⊤ ↔ center D = ⊥`, and [`exists_bipartite`](../Merismos/Algebra/Criterion.lean#L75-L78 "lean:Merismos.exists_bipartite") extracts the one-sector bipartite form `1_m ⊗ M_d` / `M_m ⊗ 1_d` when the center is scalar.

Two concrete controls exhibit the exact boundary of single-algebra data:

- **Control 3 (`M₂ ⊕ M₂` on `ℂ⁴`)** ([`Merismos/Models/BlockPair.lean`](../Merismos/Models/BlockPair.lean)): two sectors with `(m, d) = (1, 2)`, `D ⊔ D' = D ≠ M₄`, and the multiplication map `D ⊗[ℂ] D' → M₄` sends the nonzero tensor `P ⊗ Q` of the two sector projections to `0` ([`blockPair_tensor_kernel`](../Merismos/Models/BlockPair.lean#L323-L325 "lean:Merismos.Models.blockPair_tensor_kernel")).
- **Control 4 (`M₂ ⊗ 1₄` on `ℂ² ⊗ ℂ⁴`)** ([`Merismos/Models/Multiplicity.lean`](../Merismos/Models/Multiplicity.lean)): single sector with `(m, d) = (4, 2)` fixed pointwise by every `1 ⊗ V`, admitting distinct complete three-label refinements ([`refinements_supplied_ne`](../Merismos/Models/Multiplicity.lean#L127-L129 "lean:Merismos.Models.refinements_supplied_ne"))—multiplicity does not supply finer access.

## Unitary flow invariance

<!-- finding:flow_invariance -->

For any embedded observable algebra `D` and matrix `H`, the unitary flow
`e^{itH} D e^{-itH} ⊆ D` holds for all real `t` if and only if `[H, D] ⊆ D`,
if and only if `H = A + B` with `A ∈ D` and `B ∈ D'`.

<!-- /finding -->

In [`Merismos/Algebra/Invariance.lean`](../Merismos/Algebra/Invariance.lean) and [`Merismos/Algebra/Evolution.lean`](../Merismos/Algebra/Evolution.lean):

- [`commutatorInvariant_iff`](../Merismos/Algebra/Invariance.lean#L119-L120 "lean:Merismos.commutatorInvariant_iff") proves `[H, D] ⊆ D ↔ ∃ A ∈ D, ∃ B ∈ D', H = A + B` via a block computation in the spatial normal form (zero inter-sector blocks, and `1 ⊗ aⱼ + zⱼ ⊗ 1` inside each sector).
- [`evolution_invariant_iff`](../Merismos/Algebra/Evolution.lean#L91-L94 "lean:Merismos.evolution_invariant_iff") equates `e^{itH} D e^{-itH} ⊆ D` for all `t : ℝ` with `H ∈ D + D'` (differentiating at `t = 0` one way and factoring `e^{it(A+B)} = e^{itA} e^{itB}` the other).

Double commutation, the center criterion, the spatial normal form, and unitary flow invariance are independently verified through [`Headline.spatial_normal_form_and_flow_invariance`](../comparator/Solution.lean#L27-L41 "lean:Headline.spatial_normal_form_and_flow_invariance").
