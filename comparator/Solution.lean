import Descent.Core.Defect
import Descent.Realization.FiniteGibbs
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Merismos.Algebra.Blocks
import Merismos.Algebra.Criterion
import Merismos.Algebra.DoubleCommutant
import Merismos.Algebra.Evolution
import Merismos.Algebra.NormalForm
import Merismos.Bridge.EntropyField
import Merismos.Bridge.State
import Merismos.Family
import Merismos.Family.Reconstruction
import Merismos.Family.Uniqueness
import Merismos.Models.Ghz
import Merismos.Selection.Hamiltonian

/-!
# Headline proofs

Proofs of the headline theorems from the `Merismos` library.
-/

namespace Headline

open Matrix Merismos NormedSpace

theorem spatial_normal_form_and_flow_invariance
    {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] (D : Alg n) (H : Matrix n n ℂ) :
    (commutant (commutant D) = D) ∧
      (D ⊔ commutant D = ⊤ ↔ center D = ⊥) ∧
      (∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J) (m d : J → ℕ),
        (∀ j, 0 < m j ∧ 0 < d j) ∧
        ∃ V : Matrix (Σ j, Fin (m j) × Fin (d j)) n ℂ,
          Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
          (fun X => V * X * Vᴴ) '' (D : Set (Matrix n n ℂ)) =
            blockDiagonal (fun j => oneKronecker (m j) (d j)) ∧
          (fun X => V * X * Vᴴ) '' (commutant D : Set (Matrix n n ℂ)) =
            blockDiagonal (fun j => kroneckerOne (m j) (d j))) ∧
      ((∀ t : ℝ, ∀ X ∈ D,
          exp (t • (Complex.I • H)) * X * exp (-(t • (Complex.I • H))) ∈ D) ↔
        ∃ A ∈ D, ∃ B ∈ commutant D, H = A + B) := by
  refine ⟨commutant_commutant D, sup_commutant_eq_top_iff D, ?_, evolution_invariant_iff⟩
  obtain ⟨nf⟩ := spatialNormalForm D
  exact ⟨nf.J, inferInstance, inferInstance, inferInstance, nf.m, nf.d,
    fun j => ⟨nf.m_pos j, nf.d_pos j⟩, nf.V, nf.star_mul_self, nf.mul_star_self,
    nf.algebra_eq, nf.commutant_eq⟩

theorem tensor_reconstruction_and_uniqueness :
    (∀ (I n : Type) [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n] [Nonempty n]
        (a : Family I n), a.IsComplete ↔ Nonempty (Realization a)) ∧
      (∀ (I n : Type) [Fintype I] [DecidableEq I] [Nonempty I]
        [Fintype n] [DecidableEq n]
        (κ : I → Type) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [∀ i, Nonempty (κ i)]
        (F G : Matrix (∀ i, κ i) n ℂ),
        Fᴴ * F = 1 → F * Fᴴ = 1 → Gᴴ * G = 1 → G * Gᴴ = 1 →
        ((∀ i, (fun X => Fᴴ * X * F) '' (LocalAlgebra κ i : Set (Matrix (∀ j, κ j) (∀ j, κ j) ℂ)) =
            (fun X => Gᴴ * X * G) '' (LocalAlgebra κ i : Set (Matrix (∀ j, κ j) (∀ j, κ j) ℂ))) ↔
          ∃ u : ∀ i, Matrix.unitaryGroup (κ i) ℂ,
            G = (Matrix.of fun x y => ∏ i, (u i : Matrix (κ i) (κ i) ℂ) (x i) (y i)) * F)) := by
  refine ⟨fun I n _ _ _ _ _ a => isComplete_iff_nonempty_realization, ?_⟩
  intro I n _ _ _ _ _ κ _ _ _ F G hF₁ hF₂ hG₁ hG₂
  let uF : UnitaryMap (∀ i, κ i) n := ⟨F, hF₁, hF₂⟩
  let uG : UnitaryMap (∀ i, κ i) n := ⟨G, hG₁, hG₂⟩
  have hiff := induced_eq_induced_iff uF uG
  have hlhs : (∀ i, (fun X => Fᴴ * X * F) '' (LocalAlgebra κ i : Set (Matrix (∀ j, κ j) (∀ j, κ j) ℂ)) =
      (fun X => Gᴴ * X * G) '' (LocalAlgebra κ i : Set (Matrix (∀ j, κ j) (∀ j, κ j) ℂ))) ↔
        induced uF = induced uG := by
    rw [funext_iff]
    refine forall_congr' fun i => ?_
    have h1 : (induced uF i : Set (Matrix n n ℂ)) =
        (fun X => Fᴴ * X * F) '' (LocalAlgebra κ i : Set (Matrix (∀ j, κ j) (∀ j, κ j) ℂ)) := by
      ext X
      simp only [induced_apply, SetLike.mem_coe, mem_conjAlg, UnitaryMap.symm_val,
        conjTranspose_conjTranspose, Set.mem_image]
      refine ⟨fun hX => ⟨F * X * Fᴴ, hX, conj_symm_conj hF₁ X⟩, ?_⟩
      rintro ⟨Y, hY, rfl⟩
      rwa [conj_conj_symm hF₂ Y]
    have h2 : (induced uG i : Set (Matrix n n ℂ)) =
        (fun X => Gᴴ * X * G) '' (LocalAlgebra κ i : Set (Matrix (∀ j, κ j) (∀ j, κ j) ℂ)) := by
      ext X
      simp only [induced_apply, SetLike.mem_coe, mem_conjAlg, UnitaryMap.symm_val,
        conjTranspose_conjTranspose, Set.mem_image]
      refine ⟨fun hX => ⟨G * X * Gᴴ, hX, conj_symm_conj hG₁ X⟩, ?_⟩
      rintro ⟨Y, hY, rfl⟩
      rwa [conj_conj_symm hG₂ Y]
    rw [← h1, ← h2]
    exact SetLike.coe_set_eq
  exact hlhs.trans hiff

theorem no_covariant_hamiltonian_selection
    {I n : Type} [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n]
    {a : Family I n} (ha : a.IsComplete) {i₀ i₁ : I} (hi : i₀ ≠ i₁)
    (h₀ : 4 ≤ Module.finrank ℂ (a i₀)) (h₁ : 4 ≤ Module.finrank ℂ (a i₁))
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    ∃ U : Matrix n n ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ U * H = H * U ∧
      ∀ σ : Equiv.Perm I, ∃ i,
        (fun X => U * X * Uᴴ) '' (a i : Set (Matrix n n ℂ)) ≠ (a (σ i) : Set (Matrix n n ℂ)) := by
  have hp₀ : 2 ≤ a.profile i₀ := by
    rw [Family.profile, Nat.le_sqrt]
    exact h₀
  have hp₁ : 2 ≤ a.profile i₁ := by
    rw [Family.profile, Nat.le_sqrt]
    exact h₁
  obtain ⟨U, hUH, hmove⟩ := exists_commute_moves ha hi hp₀ hp₁ hH
  refine ⟨U.val, U.star_mul_self, U.mul_star_self, hUH, fun σ => ?_⟩
  by_contra h
  push Not at h
  refine hmove σ (funext fun i => ?_)
  apply SetLike.coe_injective
  have hc : (conjAlg U (a i) : Set (Matrix n n ℂ)) =
      (fun X => U.val * X * U.valᴴ) '' (a i : Set (Matrix n n ℂ)) := by
    ext X
    simp only [SetLike.mem_coe, mem_conjAlg, Set.mem_image]
    refine ⟨fun hX => ⟨U.valᴴ * X * U.val, hX, conj_conj_symm U.mul_star_self X⟩, ?_⟩
    rintro ⟨Y, hY, rfl⟩
    rwa [conj_symm_conj U.star_mul_self Y]
  exact hc.trans (h i)

theorem entropy_field_submodular_and_part_relativity :
    (∀ (I n : Type) [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n] [Nonempty n]
        (a : Family I n), a.IsComplete → ∀ ρ : Anamnesis.Density n,
        ∃ K : Set I → ℝ,
          (∀ S T : Set I, 0 ≤ Descent.defect K S T) ∧
          (∀ (S : Set I) (k : Type) [Fintype k] [DecidableEq k]
              (e : Matrix k k ℂ ≃⋆ₐ[ℂ] (⨆ i ∈ S, a i : Alg n)),
            K S = Anamnesis.vonNeumannEntropy
              (State.densityEquiv ((State.ofDensity ρ).comap
                ((StarSubalgebra.subtype _).comp e.toStarAlgHom))))) ∧
      (∃ (ρ : Anamnesis.Density (Fin 2 × (Fin 2 × Fin 2)))
        (a b : Family (Fin 3) (Fin 2 × (Fin 2 × Fin 2)))
        (Ka Kb : Set (Fin 3) → ℝ),
        a.IsComplete ∧ b.IsComplete ∧
        (∀ S T, 0 ≤ Descent.defect Ka S T) ∧ (∀ S T, 0 ≤ Descent.defect Kb S T) ∧
        (∀ (S : Set (Fin 3)) (k : Type) [Fintype k] [DecidableEq k]
            (e : Matrix k k ℂ ≃⋆ₐ[ℂ] (⨆ i ∈ S, a i : Alg (Fin 2 × (Fin 2 × Fin 2)))),
          Ka S = Anamnesis.vonNeumannEntropy
            (State.densityEquiv ((State.ofDensity ρ).comap
              ((StarSubalgebra.subtype _).comp e.toStarAlgHom)))) ∧
        (∀ (S : Set (Fin 3)) (k : Type) [Fintype k] [DecidableEq k]
            (e : Matrix k k ℂ ≃⋆ₐ[ℂ] (⨆ i ∈ S, b i : Alg (Fin 2 × (Fin 2 × Fin 2)))),
          Kb S = Anamnesis.vonNeumannEntropy
            (State.densityEquiv ((State.ofDensity ρ).comap
              ((StarSubalgebra.subtype _).comp e.toStarAlgHom)))) ∧
        Descent.defect Ka {0, 1} {1, 2} = 0 ∧
        Descent.defect Kb {0, 1} {1, 2} = Real.log 2 ∧
        Kb Set.univ < Kb {1} ∧
        ¬ ∃ (Ω : Type) (_ : DecidableEq Ω) (X : Descent.FiniteGibbs (Set (Fin 3)) Ω),
            X.logPartition = Kb) := by
  have hent : ∀ {I n : Type} [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n]
      (a : Family I n) (ρ : Anamnesis.Density n) (S : Set I)
      (k : Type) [Fintype k] [DecidableEq k] (e : Matrix k k ℂ ≃⋆ₐ[ℂ] (⨆ i ∈ S, a i : Alg n)),
      entropyField a ρ S = Anamnesis.vonNeumannEntropy
        (State.densityEquiv ((State.ofDensity ρ).comap
          ((StarSubalgebra.subtype _).comp e.toStarAlgHom))) := by
    intro I n _ _ _ _ a ρ S k _ _ e
    rw [entropyField_apply, algEntropy]
    exact State.entropy_eq (D := a.join S) e (State.restrictTo (a.join S) (State.ofDensity ρ))
  refine ⟨fun I n _ _ _ _ _ a ha ρ =>
      ⟨entropyField a ρ, submodular_entropyField ha ρ, fun S k _ _ e => hent a ρ S k e⟩, ?_⟩
  refine ⟨Models.zeroState, Models.stdTriple, Models.ghzFamily,
    entropyField Models.stdTriple Models.zeroState,
    entropyField Models.ghzFamily Models.zeroState,
    Models.stdTriple_isComplete, Models.ghzFamily_isComplete,
    submodular_entropyField Models.stdTriple_isComplete Models.zeroState,
    submodular_entropyField Models.ghzFamily_isComplete Models.zeroState,
    fun S k _ _ e => hent Models.stdTriple Models.zeroState S k e,
    fun S k _ _ e => hent Models.ghzFamily Models.zeroState S k e,
    ?_, Models.defect_entropyField_ghz, Models.entropyField_ghz_lt,
    Models.not_realizable_entropyField_ghz⟩
  rw [defect_entropyField_pair Models.stdTriple_isComplete, Models.cmiFor_std]

end Headline
