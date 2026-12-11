module

public import Merismos.Algebra.Conjugation
public import Merismos.Algebra.Factor

/-!
# Complementary commuting algebras

If `C` commutes with `B` and `B ⊔ C` is everything, then `C` is the whole commutant of `B`
(`eq_commutant_of_le_of_sup_eq_top`). The proof puts `B` in its one-sector bipartite form,
where `C` becomes `C₀ ⊗ 1` inside `B' = M_L ⊗ 1`; the relative commutant of `C₀` is scalar,
so double commutation on `L` gives `C₀ = M_L`. This is the step by which reconstruction proves
that the remaining members of a complete family generate the whole multiplicity algebra.
-/

@[expose] public section

namespace Merismos

open Matrix Module

open scoped Kronecker

section Kronecker

variable (L K : Type) [Fintype L] [DecidableEq L] [Fintype K] [DecidableEq K]

/-- `Y ↦ Y ⊗ 1` as a star-algebra map. -/
def kronLeftHom : Matrix L L ℂ →⋆ₐ[ℂ] Matrix (L × K) (L × K) ℂ where
  toFun Y := Y ⊗ₖ (1 : Matrix K K ℂ)
  map_one' := one_kronecker_one
  map_mul' Y Y' := by rw [← mul_kronecker_mul, Matrix.mul_one]
  map_zero' := zero_kronecker _
  map_add' Y Y' := add_kronecker _ _ _
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_kronecker,
      one_kronecker_one]
  map_star' Y := by simp only [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one]

/-- `Z ↦ 1 ⊗ Z` as a star-algebra map. -/
def kronRightHom : Matrix K K ℂ →⋆ₐ[ℂ] Matrix (L × K) (L × K) ℂ where
  toFun Z := (1 : Matrix L L ℂ) ⊗ₖ Z
  map_one' := one_kronecker_one
  map_mul' Z Z' := by rw [← mul_kronecker_mul, Matrix.mul_one]
  map_zero' := kronecker_zero _
  map_add' Z Z' := kronecker_add _ _ _
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, kronecker_smul,
      one_kronecker_one]
  map_star' Z := by simp only [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one]

variable {L K}

theorem kronLeftHom_apply (Y : Matrix L L ℂ) : kronLeftHom L K Y = Y ⊗ₖ 1 := rfl

theorem kronRightHom_apply (Z : Matrix K K ℂ) : kronRightHom L K Z = 1 ⊗ₖ Z := rfl

theorem kronLeftHom_injective [Nonempty K] : Function.Injective (kronLeftHom L K) := by
  intro Y Y' h
  obtain ⟨k⟩ := ‹Nonempty K›
  ext a b
  simpa [kronLeftHom_apply, kroneckerMap_apply] using congrFun (congrFun h (a, k)) (b, k)

theorem kronRightHom_injective [Nonempty L] : Function.Injective (kronRightHom L K) := by
  intro Z Z' h
  obtain ⟨a⟩ := ‹Nonempty L›
  ext k l
  simpa [kronRightHom_apply, kroneckerMap_apply] using congrFun (congrFun h (a, k)) (a, l)

theorem kroneckerLeft_eq_range : kroneckerLeft L K = (kronLeftHom L K).range := rfl

theorem kroneckerRight_eq_range : kroneckerRight L K = (kronRightHom L K).range := rfl

/-- `M_L ⊗ 1` and `1 ⊗ M_K` generate `M_{L × K}`. -/
theorem kroneckerLeft_sup_kroneckerRight [Nonempty L] [Nonempty K] :
    kroneckerLeft L K ⊔ kroneckerRight L K = ⊤ := by
  rw [← commutant_commutant (kroneckerLeft L K ⊔ kroneckerRight L K), commutant_sup,
    commutant_kroneckerLeft, commutant_kroneckerRight, inf_comm,
    kroneckerLeft_inf_kroneckerRight, commutant_bot]

end Kronecker

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The image of an injective star-algebra map from `M_k` has dimension `(card k)²`. -/
theorem finrank_range_of_injective {k : Type} [Fintype k] [DecidableEq k]
    {f : Matrix k k ℂ →⋆ₐ[ℂ] Matrix n n ℂ} (hf : Function.Injective f) :
    finrank ℂ f.range = Fintype.card k ^ 2 := by
  have h : Subalgebra.toSubmodule f.range.toSubalgebra = LinearMap.range f.toLinearMap := by
    refine Submodule.ext fun X => ?_
    rfl
  have := LinearMap.finrank_range_of_inj (f := f.toLinearMap) hf
  rw [← h, Module.finrank_matrix, Module.finrank_self, mul_one] at this
  rw [sq]
  exact this

theorem finrank_kroneckerLeft {L K : Type} [Fintype L] [DecidableEq L] [Fintype K]
    [DecidableEq K] [Nonempty K] : finrank ℂ (kroneckerLeft L K) = Fintype.card L ^ 2 := by
  rw [kroneckerLeft_eq_range]
  exact finrank_range_of_injective (kronLeftHom_injective (K := K))

theorem finrank_kroneckerRight {L K : Type} [Fintype L] [DecidableEq L] [Fintype K]
    [DecidableEq K] [Nonempty L] : finrank ℂ (kroneckerRight L K) = Fintype.card K ^ 2 := by
  rw [kroneckerRight_eq_range]
  exact finrank_range_of_injective (kronRightHom_injective (L := L))

/-- **Complementary commuting algebras.** If `C` commutes with `B` and `B ⊔ C = End(H)`, then
`C = B'`. In particular `B` is a factor. -/
theorem eq_commutant_of_le_of_sup_eq_top [Nonempty n] {B C : Alg n} (hC : C ≤ commutant B)
    (h : B ⊔ C = ⊤) : C = commutant B := by
  have hBC : commutant B ⊓ commutant C = ⊥ := by rw [← commutant_sup, h, commutant_top]
  have hZ : center B = ⊥ :=
    eq_bot_iff.2 fun X hX => hBC.le ⟨hX.2, le_commutant_comm.1 hC hX.1⟩
  obtain ⟨m, d, hm, hd, V, h₁, h₂, -, hD'⟩ := exists_bipartite hZ
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set U : UnitaryMap (Fin m × Fin d) n := ⟨V, h₁, h₂⟩
  have hB' : conjAlg U (commutant B) = kroneckerLeft (Fin m) (Fin d) :=
    conjAlg_eq_of_image_eq U (hD'.trans (kroneckerOne_eq m d))
  have hC₁ : conjAlg U C ≤ kroneckerLeft (Fin m) (Fin d) := hB' ▸ (conjAlg_le_conjAlg U).2 hC
  have hmeet : commutant (conjAlg U C) ⊓ kroneckerLeft (Fin m) (Fin d) = ⊥ := by
    rw [← hB', commutant_conjAlg, ← conjAlg_inf, inf_comm, hBC, conjAlg_bot]
  set C₀ : Alg (Fin m) := (conjAlg U C).comap (kronLeftHom (Fin m) (Fin d))
  have hC₀ : commutant C₀ = ⊥ := by
    refine eq_bot_iff.2 fun Y hY => ?_
    have hY' : Y ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ) ∈
        commutant (conjAlg U C) ⊓ kroneckerLeft (Fin m) (Fin d) := by
      refine ⟨mem_commutant.2 fun X hX => ?_, ⟨Y, rfl⟩⟩
      obtain ⟨Z, rfl⟩ := hC₁ hX
      have := mem_commutant.1 hY Z hX
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, this]
    rw [hmeet] at hY'
    obtain ⟨c, hc⟩ := StarSubalgebra.mem_bot.1 hY'
    refine StarSubalgebra.mem_bot.2 ⟨c, kronLeftHom_injective (K := Fin d) ?_⟩
    rw [AlgHomClass.commutes]
    exact hc
  have hC₀top : C₀ = ⊤ := by rw [← commutant_commutant C₀, hC₀, commutant_bot]
  refine conjAlg_injective U (le_antisymm ((conjAlg_le_conjAlg U).2 hC) ?_)
  rw [hB']
  rintro _ ⟨Y, rfl⟩
  have : Y ∈ C₀ := hC₀top ▸ StarSubalgebra.mem_top
  exact this

end Merismos
