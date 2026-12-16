import Descent.Core.Defect
import Descent.Realization.FiniteGibbs
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Merismos.Algebra.Blocks
import Merismos.Bridge.State
import Merismos.Family

/-!
# Headline theorems

Independent verification interface for the main theorems of Merismos.
-/

namespace Headline

open Matrix Merismos NormedSpace

/-- Single-algebra structure and unitary flow invariance:
1. Double commutant `D'' = D` and center criterion `D ⊔ D' = ⊤ ↔ Z(D) = ⊥`.
2. Spatial normal form `V D V* = ⨁ⱼ 1_{m j} ⊗ M_{d j}`, `V D' V* = ⨁ⱼ M_{m j} ⊗ 1_{d j}`
   for every embedded star subalgebra `D` on a nonempty finite index type.
3. The unitary flow `e^{itH} D e^{-itH} ⊆ D` preserves `D` for all real `t` iff
   `H ∈ D + D'`. -/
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
  sorry

/-- Tensor-factor reconstruction and uniqueness up to local unitaries:
1. A labelled family on a nonempty finite space is complete iff it has a unitary
   tensor-factor `Realization`.
2. With nonempty labels and fixed positive profile `κ`, two unitaries induce the same
   local algebras iff they differ by a tensor product of local unitaries. -/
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
  sorry

/-- No covariant selection of tensor factors from one Hamiltonian:
for any Hermitian `H` and any complete family with two distinct labels of factor
dimension at least two (`finrank ℂ (a i) ≥ 4`), some unitary commuting with `H` moves
the family even modulo label permutation. -/
theorem no_covariant_hamiltonian_selection
    {I n : Type} [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n]
    {a : Family I n} (ha : a.IsComplete) {i₀ i₁ : I} (hi : i₀ ≠ i₁)
    (h₀ : 4 ≤ Module.finrank ℂ (a i₀)) (h₁ : 4 ≤ Module.finrank ℂ (a i₁))
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    ∃ U : Matrix n n ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ U * H = H * U ∧
      ∀ σ : Equiv.Perm I, ∃ i,
        (fun X => U * X * Uᴴ) '' (a i : Set (Matrix n n ℂ)) ≠ (a (σ i) : Set (Matrix n n ℂ)) := by
  sorry

/-- Submodularity of the algebraic entropy field and GHZ part relativity:
1. For every complete family `a` on a nonempty finite space and every density `ρ`, the
   subset entropy field `K : Set I → ℝ` computing von Neumann entropy on every grouping
   `⨆ i ∈ S, a i` exists and is `Descent`-submodular (`0 ≤ Descent.defect K S T`).
2. For a single pure 3-qubit state `ρ`, two complete 3-label families produce submodular
   entropy fields with `defect K_a {0, 1} {1, 2} = 0` and
   `defect K_b {0, 1} {1, 2} = Real.log 2`, and `K_b` is non-monotone (`K_b Set.univ < K_b {1}`),
   hence realized by no `Descent.FiniteGibbs` model. -/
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
  sorry

end Headline
