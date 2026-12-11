module

public import Merismos.Models.Pair

/-!
# Control 2: the full algebra forgets the split

On `ℂ² ⊗ ℂ²`, the standard pair and its conjugate by controlled-NOT are both complete, both
generate `M₄`, and differ even after exchanging labels: `X ⊗ X` lies in the first conjugated
member and in neither standard member.
-/

@[expose] public section

namespace Merismos.Models

open Matrix Module

open scoped Kronecker

/-- Two-qubit factor indices. -/
abbrev qubits : Fin 2 → Type := fun _ => Fin 2

/-- The standard two-qubit pair `(M₂ ⊗ 1, 1 ⊗ M₂)`. -/
def stdPair : Family (Fin 2) (Fin 2 × Fin 2) :=
  stdPairOf qubits

theorem stdPair_isComplete : stdPair.IsComplete :=
  isComplete_stdPairOf

theorem stdPair_realization : induced (pairCoords qubits) = stdPair :=
  induced_pairCoords

/-- `|a, b⟩ ↦ |a, b + a⟩`. -/
def cnotEquiv : Fin 2 × Fin 2 ≃ Fin 2 × Fin 2 where
  toFun p := (p.1, p.2 + p.1)
  invFun p := (p.1, p.2 + p.1)
  left_inv := by decide
  right_inv := by decide

/-- Controlled-NOT, `C |a, b⟩ = |a, b xor a⟩`. -/
def cnot : UnitaryMap (Fin 2 × Fin 2) (Fin 2 × Fin 2) :=
  UnitaryMap.ofEquiv cnotEquiv

/-- The Pauli `X`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The Pauli `Z`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

theorem cnot_conj (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    cnot.val * M * cnot.valᴴ = M.submatrix cnotEquiv.symm cnotEquiv.symm :=
  UnitaryMap.ofEquiv_conj _ _

/-- `C (X ⊗ 1) C* = X ⊗ X`. -/
theorem cnot_conj_X : cnot.val * (pauliX ⊗ₖ 1) * cnot.valᴴ = pauliX ⊗ₖ pauliX := by
  rw [cnot_conj]
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [cnotEquiv, pauliX, kroneckerMap_apply]

/-- `C (1 ⊗ Z) C* = Z ⊗ Z`. -/
theorem cnot_conj_Z : cnot.val * (1 ⊗ₖ pauliZ) * cnot.valᴴ = pauliZ ⊗ₖ pauliZ := by
  rw [cnot_conj]
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [cnotEquiv, pauliZ, kroneckerMap_apply]

/-- The conjugated pair `bᵢ = C aᵢ C*`. -/
def cnotPair : Family (Fin 2) (Fin 2 × Fin 2) :=
  fun i => conjAlg cnot (stdPair i)

theorem cnotPair_isComplete : cnotPair.IsComplete :=
  stdPair_isComplete.conj cnot

/-- `F C*` realizes the conjugated pair. -/
theorem cnotPair_realization : induced ((pairCoords qubits).comp cnot.symm) = cnotPair := by
  rw [induced_comp_symm, stdPair_realization]
  rfl

theorem xx_mem_cnotPair : pauliX ⊗ₖ pauliX ∈ cnotPair 0 := by
  rw [← cnot_conj_X]
  exact (conj_mem_conjAlg cnot).2 ⟨pauliX, rfl⟩

theorem zz_mem_cnotPair : pauliZ ⊗ₖ pauliZ ∈ cnotPair 1 := by
  rw [← cnot_conj_Z]
  exact (conj_mem_conjAlg cnot).2 ⟨pauliZ, rfl⟩

/-- `X ⊗ X` is in neither standard factor algebra. -/
theorem xx_notMem_stdPair (i : Fin 2) : pauliX ⊗ₖ pauliX ∉ stdPair i := by
  fin_cases i
  · rintro ⟨Y, hY⟩
    have := congrFun (congrFun hY (0, 0)) (1, 1)
    simp [pauliX, kroneckerMap_apply] at this
  · rintro ⟨Z, hZ⟩
    have := congrFun (congrFun hZ (0, 0)) (1, 1)
    simp [pauliX, kroneckerMap_apply] at this

/-- `Z ⊗ Z` is in neither standard factor algebra. -/
theorem zz_notMem_stdPair (i : Fin 2) : pauliZ ⊗ₖ pauliZ ∉ stdPair i := by
  fin_cases i
  · rintro ⟨Y, hY⟩
    have h₁ := congrFun (congrFun hY (0, 0)) (0, 0)
    have h₂ := congrFun (congrFun hY (0, 1)) (0, 1)
    simp [pauliZ, kroneckerMap_apply] at h₁ h₂
    rw [h₁] at h₂
    norm_num at h₂
  · rintro ⟨Z, hZ⟩
    have h₁ := congrFun (congrFun hZ (0, 0)) (0, 0)
    have h₂ := congrFun (congrFun hZ (1, 0)) (1, 0)
    simp [pauliZ, kroneckerMap_apply] at h₁ h₂
    rw [h₁] at h₂
    norm_num at h₂

/-- The two complete families differ, even after exchanging labels. -/
theorem cnotPair_ne_stdPair (σ : Equiv.Perm (Fin 2)) : cnotPair ≠ stdPair ∘ σ := fun h =>
  xx_notMem_stdPair (σ 0) (by
    have := xx_mem_cnotPair
    rw [h] at this
    exact this)

/-- Both generate the full algebra. -/
theorem forget_cnotPair : cnotPair.forget = stdPair.forget := by
  rw [Family.forget, Family.forget, cnotPair_isComplete.2, stdPair_isComplete.2]

theorem stdPair_profile : stdPair.profile = ![2, 2] := by
  funext i
  fin_cases i
  · change Nat.sqrt (finrank ℂ (kroneckerLeft (Fin 2) (Fin 2))) = 2
    rw [finrank_kroneckerLeft, Fintype.card_fin, Nat.sqrt_eq']
  · change Nat.sqrt (finrank ℂ (kroneckerRight (Fin 2) (Fin 2))) = 2
    rw [finrank_kroneckerRight, Fintype.card_fin, Nat.sqrt_eq']

theorem cnotPair_profile : cnotPair.profile = ![2, 2] := by
  rw [← stdPair_profile]
  funext i
  exact congrArg Nat.sqrt (finrank_conjAlg cnot)

end Merismos.Models
