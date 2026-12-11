module

public import Merismos.Algebra.Blocks
public import Merismos.Algebra.DoubleCommutant

/-!
# Bipartite factor algebras

On `L × K`, the factor algebras `M_L ⊗ 1 = {Y ⊗ₖ 1}` and `1 ⊗ M_K = {1 ⊗ₖ Z}` are unital star
subalgebras, each is the commutant of the other, and their intersection is the scalars. These
are the factor and commutant laws used by the bipartite splitting; the hypotheses are
only finiteness of the index types and, for the scalar intersection, their nonemptiness.
-/

@[expose] public section

namespace Merismos

open Matrix Module

open scoped Kronecker

variable (L K : Type) [Fintype L] [DecidableEq L] [Fintype K] [DecidableEq K]

/-- `M_L ⊗ 1` on `L × K`. -/
def kroneckerLeft : Alg (L × K) where
  carrier := Set.range fun Y : Matrix L L ℂ => Y ⊗ₖ (1 : Matrix K K ℂ)
  mul_mem' := by
    rintro _ _ ⟨Y, rfl⟩ ⟨Y', rfl⟩
    exact ⟨Y * Y', by dsimp only; rw [← mul_kronecker_mul, Matrix.mul_one]⟩
  one_mem' := ⟨1, one_kronecker_one⟩
  add_mem' := by
    rintro _ _ ⟨Y, rfl⟩ ⟨Y', rfl⟩
    exact ⟨Y + Y', add_kronecker _ _ _⟩
  zero_mem' := ⟨0, zero_kronecker _⟩
  algebraMap_mem' c := ⟨c • 1, by
    dsimp only
    rw [smul_kronecker, one_kronecker_one, Algebra.algebraMap_eq_smul_one]⟩
  star_mem' := by
    rintro _ ⟨Y, rfl⟩
    exact ⟨star Y, by
      dsimp only; simp only [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one]⟩

/-- `1 ⊗ M_K` on `L × K`. -/
def kroneckerRight : Alg (L × K) where
  carrier := Set.range fun Z : Matrix K K ℂ => (1 : Matrix L L ℂ) ⊗ₖ Z
  mul_mem' := by
    rintro _ _ ⟨Z, rfl⟩ ⟨Z', rfl⟩
    exact ⟨Z * Z', by dsimp only; rw [← mul_kronecker_mul, Matrix.mul_one]⟩
  one_mem' := ⟨1, one_kronecker_one⟩
  add_mem' := by
    rintro _ _ ⟨Z, rfl⟩ ⟨Z', rfl⟩
    exact ⟨Z + Z', kronecker_add _ _ _⟩
  zero_mem' := ⟨0, kronecker_zero _⟩
  algebraMap_mem' c := ⟨c • 1, by
    dsimp only
    rw [kronecker_smul, one_kronecker_one, Algebra.algebraMap_eq_smul_one]⟩
  star_mem' := by
    rintro _ ⟨Z, rfl⟩
    exact ⟨star Z, by
      dsimp only; simp only [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one]⟩

variable {L K}

theorem mem_kroneckerLeft {X : Matrix (L × K) (L × K) ℂ} :
    X ∈ kroneckerLeft L K ↔ ∃ Y : Matrix L L ℂ, Y ⊗ₖ (1 : Matrix K K ℂ) = X := Iff.rfl

theorem mem_kroneckerRight {X : Matrix (L × K) (L × K) ℂ} :
    X ∈ kroneckerRight L K ↔ ∃ Z : Matrix K K ℂ, (1 : Matrix L L ℂ) ⊗ₖ Z = X := Iff.rfl

theorem oneKronecker_eq (m d : ℕ) :
    oneKronecker m d = (kroneckerRight (Fin m) (Fin d) : Set (Matrix _ _ ℂ)) := rfl

theorem kroneckerOne_eq (m d : ℕ) :
    kroneckerOne m d = (kroneckerLeft (Fin m) (Fin d) : Set (Matrix _ _ ℂ)) := rfl

/-- The commutant of `M_L ⊗ 1` is `1 ⊗ M_K`. -/
theorem commutant_kroneckerLeft : commutant (kroneckerLeft L K) = kroneckerRight L K := by
  ext X
  rw [mem_commutant, mem_kroneckerRight]
  constructor
  · intro hX
    by_cases hL : IsEmpty L
    · exact ⟨0, Subsingleton.elim _ _⟩
    obtain ⟨a₀⟩ := not_isEmpty_iff.1 hL
    refine ⟨Matrix.of fun k l => X (a₀, k) (a₀, l), ?_⟩
    ext ⟨b, k⟩ ⟨b', l⟩
    have h := congrFun (congrFun (hX _ ⟨Matrix.single a₀ b 1, rfl⟩) (a₀, k)) (b', l)
    simp only [Matrix.mul_apply, kronecker_apply, Matrix.single_apply, Matrix.one_apply,
      Fintype.sum_prod_type] at h
    simp only [kronecker_apply, Matrix.one_apply, of_apply]
    have h' : X (b, k) (b', l) = if b = b' then X (a₀, k) (a₀, l) else 0 := by
      simpa [Finset.sum_ite_eq, Finset.sum_ite_eq', ite_and] using h
    rw [h']
    by_cases hb : b = b' <;> simp [hb]
  · rintro ⟨Z, rfl⟩ _ ⟨Y, rfl⟩
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul]

/-- The commutant of `1 ⊗ M_K` is `M_L ⊗ 1`, by double commutation. -/
theorem commutant_kroneckerRight : commutant (kroneckerRight L K) = kroneckerLeft L K := by
  rw [← commutant_kroneckerLeft, commutant_commutant]

/-- `M_L ⊗ 1` and `1 ⊗ M_K` meet in the scalars. -/
theorem kroneckerLeft_inf_kroneckerRight [Nonempty L] [Nonempty K] :
    kroneckerLeft L K ⊓ kroneckerRight L K = ⊥ := by
  refine eq_bot_iff.2 ?_
  rintro X ⟨⟨Y, hY⟩, ⟨Z, hZ⟩⟩
  dsimp only at hY hZ
  obtain ⟨a₀⟩ := ‹Nonempty L›
  obtain ⟨k₀⟩ := ‹Nonempty K›
  refine StarSubalgebra.mem_bot.2 ⟨Y a₀ a₀, ?_⟩
  rw [Algebra.algebraMap_eq_smul_one, ← hY]
  have hYZ := hY.trans hZ.symm
  have hYs : ∀ a b, Y a b = Y a₀ a₀ * (1 : Matrix L L ℂ) a b := fun a b => by
    have h1 := congrFun (congrFun hYZ (a, k₀)) (b, k₀)
    have h2 := congrFun (congrFun hYZ (a₀, k₀)) (a₀, k₀)
    simp only [kroneckerMap_apply, one_apply_eq, mul_one, one_mul] at h1 h2
    rw [h1, ← h2, mul_comm]
  ext ⟨a, k⟩ ⟨b, l⟩
  rw [Matrix.smul_apply, kroneckerMap_apply, hYs a b, smul_eq_mul]
  by_cases h : a = b <;> by_cases h' : k = l <;> simp [h, h', Matrix.one_apply]

/-- The center of `M_L ⊗ 1` is the scalars. -/
theorem center_kroneckerLeft [Nonempty L] [Nonempty K] : center (kroneckerLeft L K) = ⊥ := by
  rw [center, commutant_kroneckerLeft, kroneckerLeft_inf_kroneckerRight]

/-- The center of `1 ⊗ M_K` is the scalars. -/
theorem center_kroneckerRight [Nonempty L] [Nonempty K] : center (kroneckerRight L K) = ⊥ := by
  rw [center, commutant_kroneckerRight, inf_comm, kroneckerLeft_inf_kroneckerRight]

end Merismos
