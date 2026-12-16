# Tensor-Factor Reconstruction and Gauge Uniqueness

A labelled family `a : Family I n` of embedded observable algebras is complete ([`Family.IsComplete`](../Merismos/Family.lean#L65 "lean:Merismos.Family.IsComplete")) when distinct members commute and `⨆ i, a i = ⊤`. Completeness alone is necessary and sufficient for a unitary tensor-factor realization, and with nonempty labels the coordinate map is unique up to local unitaries.

## Reconstruction, multiplication isomorphism, and local-unitary uniqueness

<!-- finding:tensor_reconstruction -->

On a nonempty finite space, a labelled family of observable algebras is
complete (pairwise commuting and jointly generating) if and only if it admits
a unitary tensor-factor realization, giving `⨂ᵢ a(i) ≃⋆ₐ[ℂ] End(H)`; with
nonempty labels and fixed profile, coordinate maps modulo local unitaries
correspond bijectively to complete families, with gauge kernel equal to scalar
phase tuples of product one.

<!-- /finding -->

In [`Merismos/Family/Reconstruction.lean`](../Merismos/Family/Reconstruction.lean), inducting on `Fintype.card I` by peeling off one factor at a time via [`exists_bipartite`](../Merismos/Algebra/Criterion.lean#L75-L78 "lean:Merismos.exists_bipartite") proves [`isComplete_iff_nonempty_realization`](../Merismos/Family/Reconstruction.lean#L392-L393 "lean:Merismos.isComplete_iff_nonempty_realization"): on a nonempty finite space, `a.IsComplete ↔ Nonempty (Realization a)`. Every grouped join `a(S) = ⨆ i ∈ S, a i` has commutant `a(Sᶜ)`, joins meet as `a(S) ⊓ a(T) = a(S ∩ T)`, each member is a factor with `dim a(i) = dᵢ²`, and `dim H = ∏ dᵢ`.

In [`Merismos/Family/TensorStar.lean`](../Merismos/Family/TensorStar.lean) and [`Merismos/Family/Multiplication.lean`](../Merismos/Family/Multiplication.lean), the componentwise star on `⨂[ℂ] i, a i` lifts unordered products of commuting members to a star-algebra isomorphism [`mulEquiv`](../Merismos/Family/Multiplication.lean#L154 "lean:Merismos.mulEquiv") satisfying [`mulEquiv_tprod`](../Merismos/Family/Multiplication.lean#L161-L163 "lean:Merismos.mulEquiv_tprod") (`mulEquiv (⨂ₜ i, X i) = ∏ᵢ X i`), deriving the Zanardi–Lidar–Lloyd algebraic tensor identification from commutation and generation alone.

In [`Merismos/Family/Uniqueness.lean`](../Merismos/Family/Uniqueness.lean), fixing a positive factor profile `κ : I → Type` with `[Nonempty I]`:

- [`induced_eq_induced_iff`](../Merismos/Family/Uniqueness.lean#L240-L241 "lean:Merismos.induced_eq_induced_iff") proves two coordinate unitaries `F, G` induce the same labelled family if and only if `G = (⨂ᵢ uᵢ) F` for a tuple of local unitaries `u`.
- [`tensorUnitary_eq_one_iff`](../Merismos/Family/Uniqueness.lean#L267-L269 "lean:Merismos.tensorUnitary_eq_one_iff") characterizes the gauge kernel as scalar phase tuples with product one, so its image acts freely on each fiber.
- [`reconstructionEquiv`](../Merismos/Family/Uniqueness.lean#L391-L392 "lean:Merismos.reconstructionEquiv") identifies coordinate presentations modulo local unitaries with complete families of dimensions `dᵢ²` ([`reconstructionEquiv_apply_symm_apply`](../Merismos/Family/Uniqueness.lean#L411-L412 "lean:Merismos.reconstructionEquiv_apply_symm_apply")), and is covariant under ambient unitary conjugation, label permutations, and profile matching. Forgetting labels adds exactly permutations of equally dimensioned slots.

Existence and local-unitary uniqueness are independently verified through [`Headline.tensor_reconstruction_and_uniqueness`](../comparator/Solution.lean#L48-L59 "lean:Headline.tensor_reconstruction_and_uniqueness"). Concrete round-trip and boundary cases (qubit–qutrit Control 1, single label, non-commuting generators, scalar slots `(2, 1, 1)`, empty-label counterexample) live in [`Merismos/Models/QubitQutrit.lean`](../Merismos/Models/QubitQutrit.lean) and [`Merismos/Models/Boundary.lean`](../Merismos/Models/Boundary.lean).
