module

public import Merismos.Algebra.Conjugation

/-!
# Unital star maps out of a full matrix algebra are spatial

If `ψ : M_X → M_n` is a unital star-algebra map whose range has scalar commutant, then
`ψ M = Fᴴ M F` for a unitary `F : Matrix X n ℂ`. With `f x y = ψ (E_xy)` and `P = f x₀ x₀`, a
column of `P` gives a unit vector `ξ` with `P ξ = ξ`, and `F` has rows `(f x x₀ ξ)ᴴ`. Then
`F Fᴴ = 1` by the matrix-unit relations, and `Fᴴ F` commutes with the range, so it is a nonzero
scalar projection, hence `1`. This forces `P` to be the rank-one projection onto `ξ`, which gives
`Fᴴ E_xy F = f x y`.

The case `n = X` with `ψ` bijective is the local Skolem–Noether theorem: every star automorphism
of `M_X` is conjugation by a unitary.
-/

@[expose] public section

namespace Merismos

open Matrix Module ComplexConjugate

variable {n X : Type} [Fintype n] [DecidableEq n] [Fintype X] [DecidableEq X]

theorem single_mul_single_ite {l m k : Type} [Fintype m] [DecidableEq l] [DecidableEq m]
    [DecidableEq k] (i : l) (j j' : m) (k' : k) (a b : ℂ) :
    (single i j a : Matrix l m ℂ) * (single j' k' b : Matrix m k ℂ) =
      if j = j' then single i k' (a * b) else 0 := by
  split_ifs with h
  · subst h; simp
  · simp [h]

theorem sum_single_diag : ∑ x : X, single x x (1 : ℂ) = 1 := by
  ext i j
  rw [Matrix.sum_apply, Finset.sum_eq_single i (fun x _ hx => by simp [hx])
    (by simp)]
  simp [single_apply, Matrix.one_apply]

/-- **Spatial implementation.** A unital star-algebra map out of `M_X` whose range has scalar
commutant is `M ↦ Fᴴ M F` for a unitary `F`. -/
theorem exists_unitaryMap_of_starAlgHom [Nonempty X] [Nonempty n]
    (ψ : Matrix X X ℂ →⋆ₐ[ℂ] Matrix n n ℂ)
    (hψ : ∀ R : Matrix n n ℂ, (∀ M, R * ψ M = ψ M * R) → ∃ c : ℂ, R = c • 1) :
    ∃ F : UnitaryMap X n, ∀ M, ψ M = F.valᴴ * M * F.val := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨f, hf⟩ : ∃ f : X → X → Matrix n n ℂ, f = fun x y => ψ (single x y 1) := ⟨_, rfl⟩
  have hmul : ∀ x y z w, f x y * f z w = if y = z then f x w else 0 := fun x y z w => by
    simp only [hf, ← map_mul, single_mul_single_ite, one_mul]
    split_ifs <;> simp
  have hstar : ∀ x y, (f x y)ᴴ = f y x := fun x y => by
    simp only [hf, ← star_eq_conjTranspose, ← map_star]
    rw [star_eq_conjTranspose, conjTranspose_single, star_one]
  have hψM : ∀ M, ψ M = ∑ x, ∑ y, M x y • f x y := fun M => by
    conv_lhs => rw [matrix_eq_sum_single M]
    simp only [map_sum, hf, ← map_smul, smul_single, smul_eq_mul, mul_one]
  obtain ⟨P, hPdef⟩ : ∃ P, P = f x₀ x₀ := ⟨_, rfl⟩
  have hPl : ∀ x, f x x₀ * P = f x x₀ := fun x => by rw [hPdef, hmul, ite_eq_left rfl]
  have hPr : ∀ y, P * f x₀ y = f x₀ y := fun y => by rw [hPdef, hmul, ite_eq_left rfl]
  have hfx : ∀ x y, f x y = f x x₀ * P * f x₀ y := fun x y => by
    rw [hPl, hmul, ite_eq_left rfl]
  have hP : P ≠ 0 := by
    intro hP0
    have h1 := hψM 1
    rw [map_one] at h1
    refine one_ne_zero (h1.trans (Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_))
    rw [hfx, hP0, Matrix.mul_zero, Matrix.zero_mul, smul_zero]
  have hPP : Pᴴ * P = P := by rw [hPdef, hstar, hmul, ite_eq_left rfl]
  obtain ⟨i, k, hik⟩ : ∃ i k, P i k ≠ 0 := by
    by_contra hcon
    exact hP (Matrix.ext fun i k => not_not.1 fun h => hcon ⟨i, k, h⟩)
  obtain ⟨p, hpdef⟩ : ∃ p : ℝ, p = ∑ j, Complex.normSq (P j k) := ⟨_, rfl⟩
  have hPkk : P k k = p := by
    have h1 := congrFun (congrFun hPP k) k
    rw [← h1, Matrix.mul_apply, hpdef]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [conjTranspose_apply, Complex.normSq_eq_conj_mul_self]
    rfl
  have hp : 0 < p := hpdef ▸ lt_of_lt_of_le (Complex.normSq_pos.2 hik)
    (Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (P j k)) (Finset.mem_univ i))
  obtain ⟨s, hsdef⟩ : ∃ s : ℂ, s = ((Real.sqrt p)⁻¹ : ℝ) := ⟨_, rfl⟩
  have hs : star s * s * P k k = 1 := by
    rw [hPkk, hsdef, Complex.star_def, Complex.conj_ofReal]
    norm_cast
    rw [← sq, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  obtain ⟨E, hE⟩ : ∃ E : Matrix n n ℂ, E = single k k 1 := ⟨_, rfl⟩
  obtain ⟨F, hFdef⟩ : ∃ F : Matrix X n ℂ, F = ∑ x, single x k s * f x₀ x := ⟨_, rfl⟩
  have hFh : Fᴴ = ∑ x, f x x₀ * single k x (star s) := by
    simp only [hFdef, conjTranspose_sum, conjTranspose_mul, hstar, conjTranspose_single]
  have hFF : F * Fᴴ = 1 := by
    rw [hFh, hFdef, Matrix.sum_mul, ← sum_single_diag]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_sum, Finset.sum_eq_single x]
    · rw [show single x k s * f x₀ x * (f x x₀ * single k x (star s)) =
        single x k s * (f x₀ x * f x x₀) * single k x (star s) by simp only [Matrix.mul_assoc],
        hmul, ite_eq_left rfl, ← hPdef, single_mul_mul_single]
      congr 1
      rw [← hs]
      ring
    · intro y _ hyx
      rw [show single x k s * f x₀ x * (f y x₀ * single k y (star s)) =
        single x k s * (f x₀ x * f y x₀) * single k y (star s) by simp only [Matrix.mul_assoc],
        hmul, ite_eq_right (Ne.symm hyx), Matrix.mul_zero, Matrix.zero_mul]
    · simp
  have hconj : ∀ u v, Fᴴ * (single u v (1 : ℂ) : Matrix X X ℂ) * F =
      (star s * s) • (f u x₀ * E * f x₀ v) := by
    intro u v
    rw [hFh, hFdef, Matrix.sum_mul, Matrix.sum_mul, Finset.sum_eq_single u]
    · rw [Matrix.mul_sum, Finset.sum_eq_single v]
      · rw [show f u x₀ * single k u (star s) * single u v (1 : ℂ) * (single v k s * f x₀ v) =
          f u x₀ * (single k u (star s) * single u v (1 : ℂ) * single v k s) * f x₀ v by
            simp only [Matrix.mul_assoc], single_mul_single_same, single_mul_single_same,
          mul_one, hE, show (single k k (star s * s) : Matrix n n ℂ) =
            (star s * s) • (single k k (1 : ℂ) : Matrix n n ℂ) by
              rw [smul_single, smul_eq_mul, mul_one], Matrix.mul_smul, Matrix.smul_mul]
      · intro y _ hyv
        rw [show f u x₀ * single k u (star s) * single u v (1 : ℂ) * (single y k s * f x₀ y) =
          f u x₀ * single k u (star s) * (single u v (1 : ℂ) * single y k s) * f x₀ y by
            simp only [Matrix.mul_assoc], single_mul_single_ite, ite_eq_right (Ne.symm hyv),
          Matrix.mul_zero, Matrix.zero_mul]
      · simp
    · intro x _ hxu
      rw [show f x x₀ * single k x (star s) * single u v (1 : ℂ) = f x x₀ * (single k x (star s) *
        single u v (1 : ℂ)) by simp only [Matrix.mul_assoc], single_mul_single_ite, ite_eq_right hxu,
        Matrix.mul_zero, Matrix.zero_mul]
    · simp
  obtain ⟨S, hSdef⟩ : ∃ S, S = ∑ x, f x x₀ * E * f x₀ x := ⟨_, rfl⟩
  have hR : Fᴴ * F = (star s * s) • S := by
    rw [← Matrix.mul_one Fᴴ, ← sum_single_diag, Matrix.mul_sum, Matrix.sum_mul, hSdef,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ => hconj x x
  have hSf : ∀ u v, S * f u v = f u v * S := by
    intro u v
    rw [hSdef, Finset.sum_mul, Finset.mul_sum, Finset.sum_eq_single u, Finset.sum_eq_single v]
    · rw [Matrix.mul_assoc, hmul, ite_eq_left rfl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hmul,
        ite_eq_left rfl]
    · intro y _ hy
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hmul, ite_eq_right (Ne.symm hy), Matrix.zero_mul,
        Matrix.zero_mul]
    · simp
    · intro y _ hy
      rw [Matrix.mul_assoc, hmul, ite_eq_right hy, Matrix.mul_zero]
    · simp
  obtain ⟨c, hc⟩ := hψ (Fᴴ * F) fun M => by
    rw [hR, hψM]
    simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hSf]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => smul_comm _ _ _
  have hc1 : c = 1 := by
    have hidem : (Fᴴ * F) * (Fᴴ * F) = Fᴴ * F := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc F, hFF, Matrix.one_mul]
    rw [hc, smul_mul_smul_comm, Matrix.mul_one] at hidem
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hc
      have : F = 0 := by rw [← Matrix.one_mul F, ← hFF, Matrix.mul_assoc, hc, Matrix.mul_zero]
      exact one_ne_zero (hFF.symm.trans (by rw [this, Matrix.zero_mul]))
    obtain ⟨j⟩ := ‹Nonempty n›
    have := congrFun (congrFun hidem j) j
    simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at this
    exact mul_left_cancel₀ hc0 (this.trans (mul_one c).symm)
  rw [hc1, one_smul] at hc
  have hPEP : P = (star s * s) • (P * E * P) := by
    have h1 : P * (Fᴴ * F) * P = P := by rw [hc, Matrix.mul_one, hPdef, hmul, ite_eq_left rfl]
    rw [hR, Matrix.mul_smul, Matrix.smul_mul, hSdef, Finset.mul_sum, Finset.sum_mul] at h1
    conv_lhs => rw [← h1]
    rw [Finset.sum_eq_single x₀]
    · rw [show P * (f x₀ x₀ * E * f x₀ x₀) * P = (P * f x₀ x₀) * E * (f x₀ x₀ * P) by
        simp only [Matrix.mul_assoc], hPr, hPl, hPdef]
    · intro x _ hx
      rw [show P * (f x x₀ * E * f x₀ x) * P = (P * f x x₀) * E * (f x₀ x * P) by
        simp only [Matrix.mul_assoc], hPdef, hmul, ite_eq_right (Ne.symm hx), Matrix.zero_mul,
        Matrix.zero_mul]
    · simp
  refine ⟨⟨F, hc, hFF⟩, fun M => ?_⟩
  rw [hψM, show Fᴴ * M * F = Fᴴ * (∑ x, ∑ y, single x y (M x y)) * F by
    rw [← matrix_eq_sum_single M]]
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [show single x y (M x y) = M x y • single x y (1 : ℂ) by rw [smul_single, smul_eq_mul,
    mul_one], Matrix.mul_smul, Matrix.smul_mul, hconj, hfx]
  congr 1
  rw [hPEP, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [show f x x₀ * (P * E * P) * f x₀ y = (f x x₀ * P) * E * (P * f x₀ y) by
    simp only [Matrix.mul_assoc], hPl, hPr]

/-- **Local Skolem–Noether.** Every star automorphism of `M_X` is conjugation by a unitary. -/
theorem StarAlgEquiv.exists_unitary_conj [Nonempty X] (α : Matrix X X ℂ ≃⋆ₐ[ℂ] Matrix X X ℂ) :
    ∃ u : unitaryGroup X ℂ, ∀ M, α M = u * M * star u := by
  obtain ⟨F, hF⟩ := exists_unitaryMap_of_starAlgHom α.toStarAlgHom fun R hR => by
    have hR' : R ∈ commutant (⊤ : Alg X) := mem_commutant.2 fun Y _ => by
      obtain ⟨M, rfl⟩ := α.surjective Y
      exact (hR M).symm
    rw [commutant_top] at hR'
    obtain ⟨c, hc⟩ := StarSubalgebra.mem_bot.1 hR'
    exact ⟨c, by rw [← hc, Algebra.algebraMap_eq_smul_one]⟩
  exact ⟨F.symm.toUnitary, fun M => (hF M).trans (by
    simp [UnitaryMap.toUnitary, UnitaryMap.symm, star_eq_conjTranspose])⟩

end Merismos
