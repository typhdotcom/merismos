module

public import Merismos.Family.Uniqueness

/-!
# Two-factor coordinates

For `κ : Fin 2 → Type`, the product coordinates `Π i, κ i` are `κ 0 × κ 1` through
`piFinTwoEquiv`. The induced family of this identification is `(M ⊗ 1, 1 ⊗ M)`, the standard
pair of factor algebras used by controls 1, 2 and 4.
-/

@[expose] public section

namespace Merismos.Models

open Matrix Module Function

open scoped Kronecker

variable (κ : Fin 2 → Type) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

/-- The standard pair `(M_{κ 0} ⊗ 1, 1 ⊗ M_{κ 1})` on `κ 0 × κ 1`. -/
def stdPairOf : Family (Fin 2) (κ 0 × κ 1) :=
  ![kroneckerLeft (κ 0) (κ 1), kroneckerRight (κ 0) (κ 1)]

/-- The identification `κ 0 × κ 1 → Π i, κ i` as a unitary coordinate map. -/
def pairCoords : UnitaryMap (∀ i, κ i) (κ 0 × κ 1) :=
  UnitaryMap.ofEquiv (piFinTwoEquiv κ).symm

variable {κ}

omit [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
theorem tensorMatrix_fin_two (M : ∀ i, Matrix (κ i) (κ i) ℂ) :
    (tensorMatrix M).submatrix (piFinTwoEquiv κ).symm (piFinTwoEquiv κ).symm = M 0 ⊗ₖ M 1 := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [tensorMatrix_apply, Fin.prod_univ_two, kroneckerMap_apply, piFinTwoEquiv]

omit [∀ i, Fintype (κ i)] in
theorem embedAt_zero_submatrix (Y : Matrix (κ 0) (κ 0) ℂ) :
    (embedAt κ 0 Y).submatrix (piFinTwoEquiv κ).symm (piFinTwoEquiv κ).symm = Y ⊗ₖ 1 := by
  rw [embedAt_eq_tensorMatrix, tensorMatrix_fin_two, update_self,
    update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  rfl

omit [∀ i, Fintype (κ i)] in
theorem embedAt_one_submatrix (Z : Matrix (κ 1) (κ 1) ℂ) :
    (embedAt κ 1 Z).submatrix (piFinTwoEquiv κ).symm (piFinTwoEquiv κ).symm = 1 ⊗ₖ Z := by
  rw [embedAt_eq_tensorMatrix, tensorMatrix_fin_two, update_self,
    update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  rfl

theorem conjAlg_pairCoords : ∀ i, conjAlg (pairCoords κ) (stdPairOf κ i) = LocalAlgebra κ i := by
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · ext X
    rw [pairCoords, mem_conjAlg_ofEquiv, mem_localAlgebra]
    change (∃ Y, Y ⊗ₖ (1 : Matrix (κ 1) (κ 1) ℂ) = _) ↔ _
    refine exists_congr fun Y => ?_
    rw [← embedAt_zero_submatrix, submatrix_equiv_inj, eq_comm]
  · ext X
    rw [pairCoords, mem_conjAlg_ofEquiv, mem_localAlgebra]
    change (∃ Z, (1 : Matrix (κ 0) (κ 0) ℂ) ⊗ₖ Z = _) ↔ _
    refine exists_congr fun Z => ?_
    rw [← embedAt_one_submatrix, submatrix_equiv_inj, eq_comm]

/-- The two-factor coordinates induce the standard pair. -/
theorem induced_pairCoords : induced (pairCoords κ) = stdPairOf κ :=
  funext fun i => by rw [induced_apply, ← conjAlg_pairCoords i, conjAlg_symm_conjAlg]

/-- The standard pair is complete. -/
theorem isComplete_stdPairOf [∀ i, Nonempty (κ i)] : (stdPairOf κ).IsComplete :=
  induced_pairCoords (κ := κ) ▸ isComplete_induced (pairCoords κ)

end Merismos.Models
