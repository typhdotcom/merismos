module

public import Merismos.Models.Pair

/-!
# Control 1: a qubit and a qutrit

On `ℂ² ⊗ ℂ³`, `a₁ = M₂ ⊗ 1₃` and `a₂ = 1₂ ⊗ M₃` are complete with profile `(2, 3)`, mutual
commutants and factors. The two-factor coordinates realize them, and reconstruction returns
exactly this presentation class.
-/

@[expose] public section

namespace Merismos.Models

open Matrix Module

/-- The factor indices `(Fin 2, Fin 3)`. -/
abbrev qqFactors : Fin 2 → Type := fun i => Fin (![2, 3] i)

instance qqFactors.nonempty : ∀ i, Nonempty (qqFactors i) :=
  Fin.forall_fin_two.2 ⟨⟨⟨0, by decide⟩⟩, ⟨⟨0, by decide⟩⟩⟩

/-- Control 1: `M₂ ⊗ 1₃` and `1₂ ⊗ M₃` on `ℂ² ⊗ ℂ³`. -/
def qubitQutrit : Family (Fin 2) (Fin 2 × Fin 3) :=
  ![kroneckerLeft (Fin 2) (Fin 3), kroneckerRight (Fin 2) (Fin 3)]

theorem qubitQutrit_eq : qubitQutrit = stdPairOf qqFactors := rfl

/-- The standard coordinate map `ℂ² ⊗ ℂ³ → Π i, ℂ^{dᵢ}`. -/
def qqCoords : UnitaryMap (∀ i, qqFactors i) (Fin 2 × Fin 3) :=
  pairCoords qqFactors

/-- The standard coordinate map realizes the family. -/
theorem qubitQutrit_realization : induced qqCoords = qubitQutrit :=
  induced_pairCoords

theorem qubitQutrit_isComplete : qubitQutrit.IsComplete :=
  isComplete_stdPairOf (κ := qqFactors)

theorem qubitQutrit_finrank :
    finrank ℂ (qubitQutrit 0) = 4 ∧ finrank ℂ (qubitQutrit 1) = 9 :=
  ⟨finrank_kroneckerLeft, finrank_kroneckerRight⟩

/-- The dimension profile is `(2, 3)`. -/
theorem qubitQutrit_profile : qubitQutrit.profile = ![2, 3] := by
  funext i
  fin_cases i
  · change Nat.sqrt (finrank ℂ (qubitQutrit 0)) = 2
    rw [qubitQutrit_finrank.1]
    exact Nat.sqrt_eq' 2
  · change Nat.sqrt (finrank ℂ (qubitQutrit 1)) = 3
    rw [qubitQutrit_finrank.2]
    exact Nat.sqrt_eq' 3

theorem qubitQutrit_commutant :
    commutant (qubitQutrit 0) = qubitQutrit 1 ∧ commutant (qubitQutrit 1) = qubitQutrit 0 :=
  ⟨commutant_kroneckerLeft, commutant_kroneckerRight⟩

theorem qubitQutrit_center (i : Fin 2) : center (qubitQutrit i) = ⊥ :=
  qubitQutrit_isComplete.center_eq_bot i

/-- The family as a point of the reconstruction codomain at profile `(2, 3)`. -/
def qubitQutritFamily : CompleteFamilies qqFactors (Fin 2 × Fin 3) :=
  ⟨qubitQutrit, qubitQutrit_isComplete, fun i => by
    rw [← qubitQutrit_realization, finrank_induced]⟩

/-- The reconstruction round trip: the standard presentation maps to the family, and
reconstruction returns its local-unitary class. -/
theorem qubitQutrit_roundTrip :
    reconstructionEquiv qqFactors (Fin 2 × Fin 3) ⟦qqCoords⟧ = qubitQutritFamily ∧
      (reconstructionEquiv qqFactors (Fin 2 × Fin 3)).symm qubitQutritFamily = ⟦qqCoords⟧ := by
  have h : reconstructionEquiv qqFactors (Fin 2 × Fin 3) ⟦qqCoords⟧ = qubitQutritFamily :=
    Subtype.ext qubitQutrit_realization
  exact ⟨h, (Equiv.symm_apply_eq _).2 h.symm⟩

end Merismos.Models
