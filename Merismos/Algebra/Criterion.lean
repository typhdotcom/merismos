module

public import Mathlib.Algebra.Central.Matrix
public import Merismos.Algebra.NormalForm

/-!
# The exact center criterion

`D ⊔ D' = Z(D)'`, and `D ⊔ D' = ⊤` exactly when the center is the scalars. Both follow from
double commutation: the commutant of `D ⊔ D'` is `D' ⊓ D'' = Z(D)`. When the center is scalar
the normal form has one sector, which gives the bipartite form `V D V* = 1 ⊗ M_d`,
`V D' V* = M_m ⊗ 1` on `Fin m × Fin d`.
-/

@[expose] public section

namespace Merismos

open Matrix

open scoped Kronecker

variable {n : Type} [Fintype n] [DecidableEq n]

theorem commutant_antitone {D D' : Alg n} (h : D ≤ D') : commutant D' ≤ commutant D :=
  StarSubalgebra.centralizer_le ℂ _ _ h

theorem commutant_bot : commutant (⊥ : Alg n) = ⊤ := by
  refine eq_top_iff.2 fun X _ => mem_commutant.2 fun Y hY => ?_
  obtain ⟨c, rfl⟩ := StarSubalgebra.mem_bot.1 hY
  exact Algebra.commutes c X

theorem commutant_top : commutant (⊤ : Alg n) = ⊥ := by
  refine eq_bot_iff.2 fun X hX => ?_
  have hX' : X ∈ Subalgebra.center ℂ (Matrix n n ℂ) :=
    Subalgebra.mem_center_iff.2 fun Y => mem_commutant.1 hX Y trivial
  rw [Algebra.IsCentral.center_eq_bot] at hX'
  exact StarSubalgebra.mem_bot.2 (Algebra.mem_bot.1 hX')

/-- `D ∨ D' = Z(D)'`. -/
theorem sup_commutant_eq_centralizer_center (D : Alg n) :
    D ⊔ commutant D = commutant (center D) := by
  apply le_antisymm
  · refine sup_le ?_ (commutant_antitone inf_le_left)
    calc D = commutant (commutant D) := (commutant_commutant D).symm
      _ ≤ commutant (center D) := commutant_antitone inf_le_right
  · have hK : commutant (D ⊔ commutant D) ≤ center D := le_inf
      ((commutant_antitone le_sup_right).trans (commutant_commutant D).le)
      (commutant_antitone le_sup_left)
    calc commutant (center D) ≤ commutant (commutant (D ⊔ commutant D)) := commutant_antitone hK
      _ = D ⊔ commutant D := commutant_commutant _

/-- `D ∨ D' = End(H) ↔ Z(D) = ℂ1`. -/
theorem sup_commutant_eq_top_iff (D : Alg n) : D ⊔ commutant D = ⊤ ↔ center D = ⊥ := by
  rw [sup_commutant_eq_centralizer_center]
  refine ⟨fun h => ?_, fun h => by rw [h, commutant_bot]⟩
  rw [← commutant_commutant (center D), h, commutant_top]

/-- A nonzero star projection among the scalars is the identity. -/
theorem eq_one_of_mem_bot [Nonempty n] {p : Matrix n n ℂ} (hp : p ∈ (⊥ : Alg n))
    (hpp : IsStarProjection p) (hne : p ≠ 0) : p = 1 := by
  obtain ⟨c, rfl⟩ := StarSubalgebra.mem_bot.1 hp
  obtain ⟨i⟩ := ‹Nonempty n›
  have hidem := congrFun (congrFun hpp.isIdempotentElem.eq i) i
  simp only [Algebra.algebraMap_eq_smul_one, smul_mul_smul_comm,
    Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at hidem
  have hc : c ≠ 0 := by rintro rfl; exact hne (by simp)
  have : c = 1 := by
    have h' : c * c = c * 1 := by rw [mul_one]; exact hidem
    exact mul_left_cancel₀ hc h'
  rw [this, map_one]

/-- **The one-sector bipartite form.** If the center of `D` is the scalars, `D` and `D'` are the
two tensor factors of a single bipartite coordinate system. -/
theorem exists_bipartite [Nonempty n] {D : Alg n} (h : center D = ⊥) :
    ∃ m d : ℕ, 0 < m ∧ 0 < d ∧ ∃ V : Matrix (Fin m × Fin d) n ℂ, Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      (fun X => V * X * Vᴴ) '' (D : Set (Matrix n n ℂ)) = oneKronecker m d ∧
      (fun X => V * X * Vᴴ) '' (commutant D : Set (Matrix n n ℂ)) = kroneckerOne m d := by
  obtain ⟨nf⟩ := spatialNormalForm D
  have hsector : ∀ j, nf.sector j = 1 := fun j =>
    eq_one_of_mem_bot (h ▸ (nf.sector_minimal j).mem_center) (nf.sector_minimal j).isStarProjection
      (nf.sector_minimal j).ne_zero
  have : Subsingleton nf.J := ⟨fun j j' => nf.sector_injective (by rw [hsector, hsector])⟩
  let _ : Unique nf.J := uniqueOfSubsingleton (Classical.arbitrary _)
  set j₀ : nf.J := default
  let e := Equiv.uniqueSigma fun j => Fin (nf.m j) × Fin (nf.d j)
  set V' : Matrix (Fin (nf.m j₀) × Fin (nf.d j₀)) n ℂ := nf.V.submatrix e.symm id
  have hV'h : V'ᴴ = nf.Vᴴ.submatrix id e.symm := conjTranspose_submatrix _ _ _
  have hconj : ∀ X, V' * X * V'ᴴ = (nf.V * X * nf.Vᴴ).submatrix e.symm e.symm := fun X => by
    rw [hV'h, show nf.V.submatrix e.symm id * X = (nf.V * X).submatrix e.symm id by
      ext x y; simp [Matrix.mul_apply]]
    ext x y
    simp [Matrix.mul_apply]
  have hblock : ∀ M : ∀ j, Matrix (Fin (nf.m j) × Fin (nf.d j)) (Fin (nf.m j) × Fin (nf.d j)) ℂ,
      (blockDiagonal' M).submatrix e.symm e.symm = M j₀ := fun M => by
    ext x y
    exact blockDiagonal'_apply_eq M j₀ x y
  refine ⟨nf.m j₀, nf.d j₀, nf.m_pos j₀, nf.d_pos j₀, V', ?_, ?_, ?_, ?_⟩
  · rw [hV'h, show nf.Vᴴ.submatrix id e.symm * nf.V.submatrix e.symm id =
      (nf.Vᴴ * nf.V).submatrix id id from submatrix_mul_equiv _ _ _ e.symm _, nf.star_mul_self,
      submatrix_id_id]
  · rw [hV'h, show nf.V.submatrix e.symm id * nf.Vᴴ.submatrix id e.symm =
      (nf.V * nf.Vᴴ).submatrix e.symm e.symm from
        submatrix_mul_equiv _ _ _ (Equiv.refl n) _, nf.mul_star_self, submatrix_one_equiv]
  · ext Y
    simp only [Set.mem_image, hconj]
    constructor
    · rintro ⟨X, hX, rfl⟩
      obtain ⟨Yb, hYb⟩ := mem_blockDiagonal_oneKronecker.1 (conj_mem_of_image_eq nf.algebra_eq hX)
      exact ⟨Yb j₀, by rw [← hYb, oneKron, hblock]⟩
    · rintro ⟨Y₀, rfl⟩
      obtain ⟨X, hX, hXY⟩ := nf.algebra_eq.symm ▸
        mem_blockDiagonal_oneKronecker.2 ⟨Pi.single j₀ Y₀, rfl⟩
      exact ⟨X, hX, by simp only at hXY; rw [hXY, oneKron, hblock, Pi.single_eq_same]⟩
  · ext Y
    simp only [Set.mem_image, hconj]
    constructor
    · rintro ⟨X, hX, rfl⟩
      obtain ⟨Zb, hZb⟩ := mem_blockDiagonal_kroneckerOne.1
        (conj_mem_of_image_eq nf.commutant_eq hX)
      exact ⟨Zb j₀, by rw [← hZb, kronOne, hblock]⟩
    · rintro ⟨Z₀, rfl⟩
      obtain ⟨X, hX, hXZ⟩ := nf.commutant_eq.symm ▸
        mem_blockDiagonal_kroneckerOne.2 ⟨Pi.single j₀ Z₀, rfl⟩
      exact ⟨X, hX, by simp only at hXZ; rw [hXZ, kronOne, hblock, Pi.single_eq_same]⟩

end Merismos
