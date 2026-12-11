module

public import Merismos.Models.Cnot

/-!
# Forgetting the access structure

`forget` keeps only the generated algebra, which is `End(H)` for every complete family. Even at
the fixed profile `(2, 2)` it is not injective (control 2). For *every* complete family `a` at
this profile, reconstruction gives coordinates in which `a` is the standard qubit pair, and the
CNOT conjugation transported to those coordinates moves `a` even modulo label exchange. Since
`End(H)` is fixed by every ambient conjugation, no choice of such a family from the full algebra
alone is equivariant.
-/

@[expose] public section

namespace Merismos

open Matrix Module Models

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Forgetting the labels of a complete family returns the full algebra. -/
theorem Family.IsComplete.forget_eq_top {I : Type} {a : Family I n} (h : a.IsComplete) :
    a.forget = ⊤ :=
  h.2

/-- Complete two-label families at profile `(2, 2)` on `n`. -/
def TwoQubitFamilies (n : Type) [Fintype n] [DecidableEq n] : Type :=
  {a : Family (Fin 2) n // a.IsComplete ∧ a.profile = ![2, 2]}

/-- **Forgetting is not injective**, even at the fixed profile `(2, 2)`. -/
theorem forget_not_injective :
    ¬ Function.Injective fun a : TwoQubitFamilies (Fin 2 × Fin 2) => a.val.forget := by
  intro h
  have := @h ⟨stdPair, stdPair_isComplete, stdPair_profile⟩ ⟨cnotPair, cnotPair_isComplete,
    cnotPair_profile⟩ forget_cnotPair.symm
  exact cnotPair_ne_stdPair 1 (congrArg Subtype.val this).symm

/-- Every complete family at profile `(2, 2)` is the standard pair in some unitary coordinates
`Φ : H → ℂ² ⊗ ℂ²`. -/
theorem exists_stdPair_coords {a : Family (Fin 2) n} (h : a.IsComplete)
    (hp : a.profile = ![2, 2]) :
    ∃ Φ : UnitaryMap (Fin 2 × Fin 2) n, ∀ i, a i = conjAlg Φ.symm (stdPair i) := by
  have : Nonempty n := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have h0 := congrFun hp 0
    rw [Family.profile, Alg.eq_of_isEmpty (a 0) ⊥] at h0
    have : finrank ℂ (⊥ : Alg n) = 0 :=
      Module.finrank_zero_of_subsingleton
    rw [this] at h0
    exact absurd h0 (by decide)
  let r := Realization.ofComplete h
  have hcard : ∀ i, Fintype.card (r.κ i) = Fintype.card (qubits i) := fun i => by
    rw [r.card_eq_profile, hp, Fintype.card_fin]
    fin_cases i <;> rfl
  refine ⟨(pairCoords qubits).symm.comp (r.matchProfile hcard), fun i => ?_⟩
  have h1 : a i = induced (r.matchProfile hcard) i := by rw [r.induced_matchProfile]
  rw [h1, induced_apply, ← stdPair_realization, induced_apply,
    UnitaryMap.symm_comp, ← conjAlg_comp]
  congr 1
  ext x y
  simp [UnitaryMap.comp_val, UnitaryMap.symm_val, Matrix.mul_assoc,
    (pairCoords qubits).mul_star_self]

/-- **The universal symmetry obstruction.** Every complete family at profile `(2, 2)` is moved
by some ambient unitary, even modulo label exchange. -/
theorem exists_unitary_moves {a : Family (Fin 2) n} (h : a.IsComplete)
    (hp : a.profile = ![2, 2]) :
    ∃ U : UnitaryMap n n, ∀ σ : Equiv.Perm (Fin 2), (fun i => conjAlg U (a i)) ≠ a ∘ σ := by
  obtain ⟨Φ, hΦ⟩ := exists_stdPair_coords h hp
  refine ⟨Φ.symm.comp (cnot.comp Φ), fun σ hσ => cnotPair_ne_stdPair σ (funext fun i => ?_)⟩
  have := congrFun hσ i
  simp only [Function.comp_apply, hΦ, conjAlg_comp, conjAlg_conjAlg_symm] at this
  exact conjAlg_injective Φ.symm this

/-- **No equivariant choice.** There is no assignment of a complete `(2, 2)` family to the full
algebra that is equivariant, modulo label exchange, under every ambient unitary conjugation: the
full algebra is fixed by all of them, while no such family is. -/
theorem no_equivariant_choice :
    ¬ ∃ c : Alg n → Family (Fin 2) n, (c ⊤).IsComplete ∧ (c ⊤).profile = ![2, 2] ∧
      ∀ (U : UnitaryMap n n) (D : Alg n), ∃ σ : Equiv.Perm (Fin 2),
        c (conjAlg U D) = (fun i => conjAlg U (c D i)) ∘ σ := by
  rintro ⟨c, hc, hp, hequiv⟩
  obtain ⟨U, hU⟩ := exists_unitary_moves hc hp
  obtain ⟨σ, hσ⟩ := hequiv U ⊤
  rw [conjAlg_top] at hσ
  refine hU σ.symm (funext fun i => ?_)
  have := congrFun hσ (σ.symm i)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
  exact this.symm

end Merismos
