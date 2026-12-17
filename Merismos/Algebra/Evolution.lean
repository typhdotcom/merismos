module

public import Merismos.Algebra.Invariance
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Invariance under the flow

A finite-dimensional star subalgebra is closed, hence closed under `exp`. For any `K`,
`exp (t K) D exp (-t K) ⊆ D` for all real `t` exactly when `[K, D] ⊆ D`
(`conj_exp_mem_iff`): one direction differentiates at `t = 0`, the other splits
`K = A + B` with `A ∈ D`, `B ∈ D'` and `exp (t K) = exp (t A) exp (t B)`. With `K = i H`, the
unitary flow of `H` preserves `D` exactly when `H ∈ D + D'` (`evolution_invariant_iff`).
-/

@[expose] public section

namespace Merismos

open Matrix NormedSpace Filter Topology

variable {n : Type} [Fintype n] [DecidableEq n]

theorem Alg.isClosed (D : Alg n) : IsClosed (D : Set (Matrix n n ℂ)) :=
  (Subalgebra.toSubmodule D.toSubalgebra).isClosed_of_finiteDimensional

theorem exp_mem_alg (D : Alg n) {X : Matrix n n ℂ} (hX : X ∈ D) : exp X ∈ D :=
  NormedSpace.exp_mem (R := ℂ) D.isClosed hX

theorem conj_exp_mem_of_commutatorInvariant {K : Matrix n n ℂ} {D : Alg n}
    (h : CommutatorInvariant K D) (c : ℂ) {X : Matrix n n ℂ} (hX : X ∈ D) :
    exp (c • K) * X * exp (-(c • K)) ∈ D := by
  obtain ⟨A, hA, B, hB, rfl⟩ := commutatorInvariant_iff.1 h
  have hAB : Commute A B := mem_commutant.1 hB A hA
  have hE := exp_mem_alg _ (StarSubalgebra.smul_mem _ hB c)
  have hEX : exp (c • B) * X = X * exp (c • B) := (mem_commutant.1 hE X hX).symm
  have hF : exp (-(c • A)) ∈ D := exp_mem_alg D (neg_mem (StarSubalgebra.smul_mem _ hA c))
  have hEF : exp (c • B) * exp (-(c • A)) = exp (-(c • A)) * exp (c • B) :=
    (mem_commutant.1 hE _ hF).symm
  have hEG : exp (c • B) * exp (-(c • B)) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_right (Commute.refl (c • B))), add_neg_cancel,
      exp_zero]
  rw [smul_add, neg_add, Matrix.exp_add_of_commute _ _ ((hAB.smul_left c).smul_right c),
    Matrix.exp_add_of_commute _ _ ((hAB.smul_left c).smul_right c).neg_left.neg_right]
  rw [show exp (c • A) * exp (c • B) * X * (exp (-(c • A)) * exp (-(c • B))) =
      exp (c • A) * X * exp (-(c • A)) * (exp (c • B) * exp (-(c • B))) by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (exp (c • B)) X, hEX, Matrix.mul_assoc X,
      ← Matrix.mul_assoc (exp (c • B)) (exp (-(c • A))), hEF, Matrix.mul_assoc], hEG,
    Matrix.mul_one]
  exact mul_mem (mul_mem (exp_mem_alg D (StarSubalgebra.smul_mem _ hA c)) hX) hF

theorem commutatorInvariant_of_conj_exp_mem {K : Matrix n n ℂ} {D : Alg n}
    (h : ∀ t : ℝ, ∀ X ∈ D, exp (t • K) * X * exp (-(t • K)) ∈ D) : CommutatorInvariant K D := by
  intro X hX
  open scoped Matrix.Norms.Operator in
  have hd : HasDerivAt (fun t : ℝ => exp (t • K) * X * exp (t • -K)) (K * X - X * K) 0 := by
    have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) K 0).mul_const X
    have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-K) 0
    convert h1.mul h2 using 1
    · rfl
    · rfl
    · simp [sub_eq_add_neg]
  open scoped Matrix.Norms.Operator in
  have ht := hd.tendsto_slope_zero
  refine D.isClosed.mem_of_tendsto ht (Eventually.of_forall fun t => ?_)
  rw [zero_add, ← Complex.coe_smul]
  refine StarSubalgebra.smul_mem _ (sub_mem ?_ ?_) _
  · simpa [smul_neg] using h t X hX
  · simpa using hX

/-- **Invariance under the flow.** `exp (t K) D exp (-t K) ⊆ D` for every real `t` exactly when
`[K, D] ⊆ D`. -/
theorem conj_exp_mem_iff {K : Matrix n n ℂ} {D : Alg n} :
    (∀ t : ℝ, ∀ X ∈ D, exp (t • K) * X * exp (-(t • K)) ∈ D) ↔ CommutatorInvariant K D :=
  ⟨commutatorInvariant_of_conj_exp_mem, fun h t X hX => by
    simpa [Complex.coe_smul] using conj_exp_mem_of_commutatorInvariant h (t : ℂ) hX⟩

theorem commutatorInvariant_smul_iff {K : Matrix n n ℂ} {D : Alg n} {c : ℂ} (hc : c ≠ 0) :
    CommutatorInvariant (c • K) D ↔ CommutatorInvariant K D := by
  have e : ∀ (c : ℂ) X, (c • K) * X - X * (c • K) = c • (K * X - X * K) := fun c X => by
    rw [smul_sub, Matrix.smul_mul, Matrix.mul_smul]
  refine ⟨fun h X hX => ?_, fun h X hX => e c X ▸ StarSubalgebra.smul_mem _ (h X hX) c⟩
  have := StarSubalgebra.smul_mem _ (h X hX) c⁻¹
  rwa [e, smul_smul, inv_mul_cancel₀ hc, one_smul] at this

/-- **The unitary flow of `H` preserves `D` exactly when `H ∈ D + D'`.** -/
theorem evolution_invariant_iff {H : Matrix n n ℂ} {D : Alg n} :
    (∀ t : ℝ, ∀ X ∈ D,
        exp (t • (Complex.I • H)) * X * exp (-(t • (Complex.I • H))) ∈ D) ↔
      ∃ A ∈ D, ∃ B ∈ commutant D, H = A + B := by
  rw [conj_exp_mem_iff, commutatorInvariant_smul_iff Complex.I_ne_zero, commutatorInvariant_iff]

end Merismos
