module

public import Anamnesis.Models.Bell
public import Merismos.Bridge.Independence

/-!
# Three qubits and the Bell calibration

The ambient space is `ℂ² ⊗ (ℂ² ⊗ ℂ²)`, indexed by `Q3 = Fin 2 × (Fin 2 × Fin 2)`. The standard
family `stdTriple` is induced by the coordinate map `(triple qubit3).symm`, whose right-associated
coordinate matrix is the identity, so its coordinates are the ambient ones.

Bell calibration: Anamnesis's `bellDatum` (both observed pairs Bell states) transported into the
intrinsic datum type is a lawful observation datum of `stdTriple` with empty ordinary completion
fiber, by `bell_completion_isEmpty`.
-/

@[expose] public section

namespace Merismos.Models

open Matrix Anamnesis

/-- Three qubit factors. -/
abbrev qubit3 : Fin 3 → Type := fun _ => Fin 2

/-- `ℂ² ⊗ (ℂ² ⊗ ℂ²)`. -/
abbrev Q3 : Type := Fin 2 × (Fin 2 × Fin 2)

/-- The standard coordinate map `ℂ² ⊗ (ℂ² ⊗ ℂ²) → Π i, ℂ²`. -/
def stdCoords3 : UnitaryMap (∀ i, qubit3 i) Q3 :=
  UnitaryMap.ofEquiv (triple qubit3).symm

/-- The standard three-qubit family. -/
def stdTriple : Family (Fin 3) Q3 := induced stdCoords3

theorem stdTriple_isComplete : stdTriple.IsComplete := isComplete_induced stdCoords3

/-- The standard realization. -/
abbrev rStd : Realization stdTriple := Realization.ofUnitaryMap stdCoords3

theorem rStd_Ftri : rStd.Ftri = (1 : Matrix Q3 Q3 ℂ) := by
  change ((UnitaryMap.ofEquiv (triple qubit3)).comp stdCoords3).val = 1
  rw [stdCoords3, UnitaryMap.ofEquiv_comp_ofEquiv, Equiv.symm_trans_self,
    UnitaryMap.ofEquiv_refl]
  rfl

/-- The standard coordinates are the ambient ones. -/
theorem rStd_coords (ρ : Density Q3) : rStd.coords ρ = ρ :=
  Density.ext (by rw [Realization.coords_val, rStd_Ftri]; simp)

/-- The Bell datum as an intrinsic observation datum: lawful states on `a_AB` and `a_BC`. -/
noncomputable def bellObs : ObsDatum stdTriple := rStd.obsDatumEquiv.symm Anamnesis.Models.bellDatum

/-- Its components are the trace functionals of the Bell state. -/
theorem bellObs_apply (X Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    bellObs.fst (rStd.roleAB X) = (Anamnesis.Models.bellState.val * X).trace ∧
      bellObs.snd (rStd.roleBC Y) = (Anamnesis.Models.bellState.val * Y).trace :=
  rStd.obsDatumEquiv_symm_apply Anamnesis.Models.bellDatum X Y

/-- **Bell calibration**: the intrinsic datum has no ordinary completion. -/
theorem bellObs_completion_isEmpty : IsEmpty (ObsCompletion stdTriple bellObs) := by
  have h := (rStd.completionEquiv bellObs).isEmpty_congr
  rw [bellObs, Equiv.apply_symm_apply] at h
  exact h.2 Anamnesis.Models.bell_completion_isEmpty

end Merismos.Models
