import Merismos
import comparator.Solution
import VersoBlueprint.Informal.Block
import VersoBlueprint.Realizations.Authoring
import VersoBlueprint.Realizations.Capture

open Lean Elab Command Informal
open Verso.Genre Verso.Genre.Manual

set_option verso.blueprint.project "merismos"
set_option verso.blueprint.policies "[{\"kind\":\"formalization\",\"sourceOrigin\":\"merismos\",\"targetOrigin\":\"merismos\",\"sourceFormat\":\"verso\",\"targetFormat\":\"lean\"}]"
set_option maxHeartbeats 8000000

run_cmd liftCoreM do
  Realizations.Authoring.configureProject `merismos

#docs (Manual) merismosDoc "Subsystems from observable algebras" :=
:::::::
:::theorem "spatial_normal_form" (lean := "Merismos.commutant_commutant, Merismos.sup_commutant_eq_top_iff, Merismos.spatialNormalForm, Merismos.SpatialNormalForm.exists_matching, Merismos.exists_bipartite, Merismos.Models.blockPair_tensor_kernel, Merismos.Models.refinements_supplied_ne")
Every finite-dimensional embedded star subalgebra `D` satisfies `D'' = D`,
`D ⊔ D' = ⊤ ↔ Z(D) = ⊥`, and admits a rectangular-unitary spatial normal form
`V D V* = ⨁ⱼ 1_{m j} ⊗ M_{d j}`, `V D' V* = ⨁ⱼ M_{m j} ⊗ 1_{d j}` unique up
to sector matching; non-scalar center (`M₂ ⊕ M₂`) creates a nonzero tensor
kernel in `D ⊗ D' → M₄`, and multiplicity (`M₂ ⊗ 1₄`) admits distinct complete
refinements.
:::

:::theorem "flow_invariance" (lean := "Merismos.commutatorInvariant_iff, Merismos.evolution_invariant_iff, Headline.spatial_normal_form_and_flow_invariance") (uses := "spatial_normal_form")
For any embedded observable algebra `D` and matrix `H`, the unitary flow
`e^{itH} D e^{-itH} ⊆ D` holds for all real `t` if and only if `[H, D] ⊆ D`,
if and only if `H = A + B` with `A ∈ D` and `B ∈ D'`.
:::

:::theorem "tensor_reconstruction" (lean := "Merismos.isComplete_iff_nonempty_realization, Merismos.mulEquiv_tprod, Merismos.induced_eq_induced_iff, Merismos.tensorUnitary_eq_one_iff, Merismos.reconstructionEquiv_apply_symm_apply, Headline.tensor_reconstruction_and_uniqueness") (uses := "spatial_normal_form")
On a nonempty finite space, a labelled family of observable algebras is
complete (pairwise commuting and jointly generating) if and only if it admits
a unitary tensor-factor realization, giving `⨂ᵢ a(i) ≃⋆ₐ[ℂ] End(H)`; with
nonempty labels and fixed profile, coordinate maps modulo local unitaries
correspond bijectively to complete families, with gauge kernel equal to scalar
phase tuples of product one.
:::

:::theorem "forgetting_obstruction" (lean := "Merismos.forget_not_injective, Merismos.exists_unitary_moves, Merismos.no_equivariant_choice") (uses := "tensor_reconstruction")
Forgetting labels collapses every complete family to `End(H)` and fails
injectivity at profile `(2, 2)` (standard vs. CNOT pair); every complete
`(2, 2)` family is moved by some ambient unitary even modulo label exchange,
so no assignment from algebras to `(2, 2)` families is equivariant.
:::

:::theorem "hamiltonian_selection_obstruction" (lean := "Merismos.exists_commute_moves, Merismos.not_covariant, Merismos.conjAlg_eq_of_eq_bot, Merismos.exists_covariant_rule_iff, Headline.no_covariant_hamiltonian_selection") (uses := "tensor_reconstruction")
For any Hermitian `H` and any complete family with two distinct labels of
dimension at least two, some unitary commuting with `H` moves the family even
modulo relabelling, ruling out any covariant rule reading parts from one
Hamiltonian (sharp when all other factors are scalar); for a tuple of
Hamiltonians, a covariant rule exists iff every unitary in the joint commutant
fixes the family.
:::

:::theorem "anamnesis_bridge" (lean := "Merismos.compareObs_recoverFor_snd, Merismos.compareObs_recoverFor_fst_iff, Merismos.markovFor_iff_cmiFor_eq_zero, Merismos.markovFor_iff_recoverFor_compareObs") (uses := "tensor_reconstruction")
For any complete three-role family, restricting observable states to `a_AB`
and `a_BC` matches Anamnesis's marginal comparison across every realization;
the transported recovery operator, Petz reconstruction, conditional mutual
information, and operational Markovness are realization-independent, with
normality of `Θ_a(d)` characterizing exact `AB` recovery and unique Markov
completion.
:::

:::theorem "entropy_field_and_ghz" (lean := "Merismos.defect_entropyField_eq_cmiFor, Merismos.submodular_entropyField, Merismos.Models.cmiFor_std, Merismos.Models.cmiFor_ghz, Merismos.Models.recoverFor_ghz_ne, Merismos.Models.not_realizable_entropyField_ghz, Headline.entropy_field_submodular_and_part_relativity") (uses := "anamnesis_bridge")
For every complete family `a` and state `ρ`, the subset entropy field
`S ↦ S(ρ | a(S))` lies in Descent's `Submodular` chamber with defect on
partitions equal to `cmiFor`; on the fixed pure 3-qubit state `|000⟩`, the
standard and GHZ-rotated families give `cmi = 0` vs. `cmi = log 2`, distinct
reconstructions, and a non-monotone entropy field outside Descent's finite
Gibbs class.
:::
:::::::
