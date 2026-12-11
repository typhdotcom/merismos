module

public import Merismos.Family.Coordinates

/-!
# Rank-one perturbations of local unitaries

With two distinct labels whose factors have at least two coordinates each, no tensor product of
local unitaries differs from the identity by a nonzero rank-one matrix
(`tensorUnitary_ne_one_add_vecMulVec`).

The proof writes `⨂ᵢ uᵢ = (uᵢ₀ at i₀) · R`, with `R` the product of the other factors, so that
`(uᵢ₀ at i₀) - R*` is again rank one: a member of the local algebra at `i₀` minus a product
matrix that is the identity at `i₀`. Such a difference vanishes between points that differ both
at `i₀` and elsewhere, has equal entries along parallel edges, and satisfies a parallelogram law
on its diagonal (`eq_zero_of_embedAt_sub_tensorMatrix_eq_vecMulVec`); on a rank-one matrix
`w vᵀ` with `w x ≠ 0` these force `v = 0` at every point.
-/

@[expose] public section

namespace Merismos

open Matrix Function

variable {I : Type} [Fintype I] [DecidableEq I]
variable {κ : I → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

omit [∀ i, Fintype (κ i)] in
theorem embedAt_apply_of_ne {i₀ : I} (Y : Matrix (κ i₀) (κ i₀) ℂ) {p q : ∀ i, κ i} {j : I}
    (hj : j ≠ i₀) (hpq : p j ≠ q j) : embedAt κ i₀ Y p q = 0 := by
  simp only [embedAt, of_apply]
  exact ite_eq_right_iff.2 fun h => absurd (h j hj) hpq

omit [∀ i, Fintype (κ i)] in
theorem embedAt_apply_of_eq {i₀ : I} (Y : Matrix (κ i₀) (κ i₀) ℂ) {p q : ∀ i, κ i}
    (hpq : ∀ j, j ≠ i₀ → p j = q j) : embedAt κ i₀ Y p q = Y (p i₀) (q i₀) := by
  simp only [embedAt, of_apply]
  exact ite_eq_left_iff.2 fun h => absurd hpq h

omit [DecidableEq I] [∀ i, Fintype (κ i)] in
theorem tensorMatrix_apply_of_ne {i₀ : I} {M : ∀ i, Matrix (κ i) (κ i) ℂ} (hM : M i₀ = 1)
    {p q : ∀ i, κ i} (hpq : p i₀ ≠ q i₀) : tensorMatrix M p q = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hM, one_apply_ne hpq])

omit [∀ i, Fintype (κ i)] in
theorem tensorMatrix_apply_update {i₀ : I} {M : ∀ i, Matrix (κ i) (κ i) ℂ} (hM : M i₀ = 1)
    {p q : ∀ i, κ i} (hpq : p i₀ = q i₀) (c : κ i₀) :
    tensorMatrix M (update p i₀ c) (update q i₀ c) = tensorMatrix M p q := by
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j = i₀
  · subst hj; simp [hM, hpq]
  · simp [update_of_ne hj]

/-- **No rank-one matrix in `M_{κ i₀} ⊗ 1 + (1 at i₀) ⊗ ⋯`.** If a member `Y` of the local
algebra at `i₀`, minus a product matrix that is the identity at `i₀`, is a rank-one matrix
`w vᵀ`, and both `κ i₀` and some other `κ i₁` have two coordinates, then `w = 0` or `v = 0`. -/
theorem eq_zero_of_embedAt_sub_tensorMatrix_eq_vecMulVec {i₀ i₁ : I} (hi : i₀ ≠ i₁)
    [Nontrivial (κ i₀)] [Nontrivial (κ i₁)] (Y : Matrix (κ i₀) (κ i₀) ℂ)
    {M : ∀ i, Matrix (κ i) (κ i) ℂ} (hM : M i₀ = 1) {w v : (∀ i, κ i) → ℂ}
    (h : embedAt κ i₀ Y - tensorMatrix M = vecMulVec w v) : w = 0 ∨ v = 0 := by
  have E : ∀ p q, embedAt κ i₀ Y p q - tensorMatrix M p q = w p * v q := fun p q => by
    rw [← vecMulVec_apply, ← h, Matrix.sub_apply]
  by_contra hne
  push Not at hne
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hne.1
  replace hx : w x ≠ 0 := hx
  apply hne.2
  obtain ⟨a, ha⟩ := exists_ne (x i₀)
  obtain ⟨b, hb⟩ := exists_ne (x i₁)
  have hi' := Ne.symm hi
  -- Points differing from `x` at `i₀` and elsewhere.
  have V4 : ∀ y : ∀ i, κ i, y i₀ ≠ x i₀ → (∃ j, j ≠ i₀ ∧ y j ≠ x j) → v y = 0 := by
    rintro y h₀ ⟨j, hj, hy⟩
    have := E x y
    rw [embedAt_apply_of_ne Y hj (Ne.symm hy), tensorMatrix_apply_of_ne hM (Ne.symm h₀)] at this
    simpa [hx] using this.symm
  -- Points differing from `x` only at `i₀`.
  have V2 : ∀ y : ∀ i, κ i, y i₀ ≠ x i₀ → (∀ j, j ≠ i₀ → y j = x j) → v y = 0 := by
    intro y h₀ hy
    set P₄ := update y i₁ b
    set P₃ := update P₄ i₀ (x i₀)
    have h4 : v P₄ = 0 := V4 P₄ (by simp [P₄, update_of_ne hi, h₀])
      ⟨i₁, hi', by simp [P₄, hb]⟩
    have e1 := E x y
    have e2 := E P₃ P₄
    rw [embedAt_apply_of_eq Y fun j hj => (hy j hj).symm,
      tensorMatrix_apply_of_ne hM (Ne.symm h₀)] at e1
    rw [embedAt_apply_of_eq Y fun j hj => by simp [P₃, update_of_ne hj],
      tensorMatrix_apply_of_ne hM (by simp [P₃, P₄, update_of_ne hi, Ne.symm h₀]), h4] at e2
    simp only [P₃, P₄, update_self, update_of_ne hi] at e2
    have : w x * v y = 0 := by rw [← e1, sub_zero]; simpa using e2
    simpa [hx] using this
  -- Points agreeing with `x` at `i₀` and differing elsewhere.
  have V3 : ∀ y : ∀ i, κ i, y i₀ = x i₀ → (∃ j, j ≠ i₀ ∧ y j ≠ x j) → v y = 0 := by
    rintro y h₀ ⟨j, hj, hy⟩
    set P₄ := update y i₀ a
    set P₂ := update x i₀ a
    have h4 : v P₄ = 0 := V4 P₄ (by simp [P₄, ha]) ⟨j, hj, by simp [P₄, update_of_ne hj, hy]⟩
    have e1 := E x y
    have e2 := E P₂ P₄
    rw [embedAt_apply_of_ne Y hj (Ne.symm hy)] at e1
    rw [embedAt_apply_of_ne Y hj (by simp [P₂, P₄, update_of_ne hj, Ne.symm hy]),
      tensorMatrix_apply_update hM h₀.symm, h4] at e2
    have : w x * v y = 0 := by rw [← e1, e2, mul_zero]
    simpa [hx] using this
  -- The point `x` itself, by the parallelogram law on the diagonal.
  have V1 : v x = 0 := by
    set P₂ := update x i₀ a
    set P₃ := update x i₁ b
    set P₄ := update P₃ i₀ a
    have h2 : v P₂ = 0 := V2 P₂ (by simp [P₂, ha]) fun j hj => by simp [P₂, update_of_ne hj]
    have h3 : v P₃ = 0 := V3 P₃ (by simp [P₃, update_of_ne hi]) ⟨i₁, hi', by simp [P₃, hb]⟩
    have h4 : v P₄ = 0 := V4 P₄ (by simp [P₄, ha]) ⟨i₁, hi', by simp [P₄, P₃, update_of_ne hi', hb]⟩
    have e1 := E x x
    have e2 := E P₂ P₂
    have e3 := E P₃ P₃
    have e4 := E P₄ P₄
    rw [embedAt_apply_of_eq Y fun _ _ => rfl] at e1 e2 e3 e4
    rw [h2] at e2
    rw [h3] at e3
    rw [h4, tensorMatrix_apply_update hM rfl] at e4
    rw [tensorMatrix_apply_update hM rfl] at e2
    simp only [P₂, P₃, P₄, update_self, update_of_ne hi] at e2 e3 e4
    have : w x * v x = 0 := by linear_combination -e1 + e2 + e3 - e4
    simpa [hx] using this
  funext y
  by_cases h₀ : y i₀ = x i₀ <;> by_cases h₁ : ∀ j, j ≠ i₀ → y j = x j
  · have : y = x := funext fun j => by
      by_cases hj : j = i₀
      · subst hj; exact h₀
      · exact h₁ j hj
    rw [this, V1]; rfl
  · push Not at h₁; exact V3 y h₀ h₁
  · exact V2 y h₀ h₁
  · push Not at h₁; exact V4 y h₀ h₁

/-- **No local unitary is the identity plus a nonzero rank-one matrix**, once two distinct labels
have factors with at least two coordinates. -/
theorem tensorUnitary_ne_one_add_vecMulVec {i₀ i₁ : I} (hi : i₀ ≠ i₁) [Nontrivial (κ i₀)]
    [Nontrivial (κ i₁)] (u : ∀ i, unitaryGroup (κ i) ℂ) {w v : (∀ i, κ i) → ℂ} (hw : w ≠ 0)
    (hv : v ≠ 0) : (tensorUnitary u : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) ≠ 1 + vecMulVec w v := by
  intro h
  set U : ∀ i, Matrix (κ i) (κ i) ℂ := fun i => (u i : Matrix (κ i) (κ i) ℂ)
  set R := tensorMatrix (update U i₀ 1)
  have hT : (tensorUnitary u : Matrix _ _ ℂ) = embedAt κ i₀ (U i₀) * R := by
    have := tensorMatrix_update_mul (update U i₀ 1) i₀ (U i₀)
    rw [update_self, Matrix.mul_one, update_idem, update_eq_self] at this
    rw [tensorUnitary_apply, ← this]
  have hU : ∀ j, update U i₀ 1 j * (update U i₀ 1 j)ᴴ = 1 ∧
      (update U i₀ 1 j)ᴴ * update U i₀ 1 j = 1 := fun j => by
    by_cases hj : j = i₀
    · subst hj; simp
    · simp only [update_of_ne hj, U, ← star_eq_conjTranspose]
      exact ⟨Unitary.mul_star_self_of_mem (u j).2, Unitary.star_mul_self_of_mem (u j).2⟩
  have hR : Rᴴ = tensorMatrix fun j => (update U i₀ 1 j)ᴴ := conjTranspose_tensorMatrix _
  have hRR : R * Rᴴ = 1 := by
    rw [hR, tensorMatrix_mul, ← tensorMatrix_one]
    exact congrArg tensorMatrix (funext fun j => (hU j).1)
  have hRR' : Rᴴ * R = 1 := by
    rw [hR, tensorMatrix_mul, ← tensorMatrix_one]
    exact congrArg tensorMatrix (funext fun j => (hU j).2)
  have key : embedAt κ i₀ (U i₀) - Rᴴ = vecMulVec w (v ᵥ* Rᴴ) := by
    calc embedAt κ i₀ (U i₀) - Rᴴ = embedAt κ i₀ (U i₀) * R * Rᴴ - Rᴴ := by
          rw [Matrix.mul_assoc, hRR, Matrix.mul_one]
      _ = (1 + vecMulVec w v) * Rᴴ - Rᴴ := by rw [← hT, h]
      _ = vecMulVec w (v ᵥ* Rᴴ) := by
          rw [Matrix.add_mul, Matrix.one_mul, add_sub_cancel_left, vecMulVec_mul]
  rcases eq_zero_of_embedAt_sub_tensorMatrix_eq_vecMulVec hi (U i₀)
    (M := fun j => (update U i₀ 1 j)ᴴ) (by simp) (by rw [← hR]; exact key) with h' | h'
  · exact hw h'
  · apply hv
    rw [← vecMul_one v, ← hRR', ← vecMul_vecMul, h', zero_vecMul]

end Merismos
