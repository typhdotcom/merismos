module

public import Merismos.Models.Cnot

/-!
# Boundary cases

* A single label is complete exactly when its member is the full algebra, and then the commutant
  of that member is the empty join `ℂ1`.
* Two copies of the full algebra generate it but do not commute: generation does not imply
  commutation (control 3 is the converse failure).
* Repeated scalar slots `(M₂, ℂ1, ℂ1)` are complete with profile `(2, 1, 1)`; the tensor map on
  local unitaries is then not injective, so the gauge group is the image, not the product, and
  the grouped joins `S ↦ a(S)` do not determine `S`.
* On a one-dimensional space the full algebra is the scalars.
* With no labels, `F = 1` and `G = -1` on `ℂ¹` induce the same empty family, but no tensor product
  of local unitaries relates them: uniqueness needs nonempty labels.
-/

@[expose] public section

namespace Merismos.Models

open Matrix Module

open scoped Kronecker

variable {n : Type} [Fintype n] [DecidableEq n]

/-- A single label is complete exactly when its member is everything. -/
theorem singleLabel_isComplete_iff (D : Alg n) : Family.IsComplete (fun _ : Unit => D) ↔ D = ⊤ :=
  ⟨fun h => by rw [← h.2, Family.generated, iSup_const], fun h =>
    ⟨fun i j hij => absurd (Subsingleton.elim i j) hij, by rw [Family.generated, iSup_const, h]⟩⟩

/-- For a single complete label, the commutant of the member is the empty join `ℂ1`. -/
theorem singleLabel_commutant {D : Alg n} (h : Family.IsComplete (fun _ : Unit => D)) :
    commutant D = ⊥ := by
  rw [show D = (fun _ : Unit => D) Unit.unit from rfl, h.commutant_eq]
  have : IsEmpty {j : Unit // j ≠ Unit.unit} := ⟨fun j => j.2 rfl⟩
  exact iSup_of_empty (ι := {j : Unit // j ≠ Unit.unit}) _

/-- `(M₂, M₂)` generates `M₂` but its members do not commute. -/
theorem doubleFull_generated_not_commuting :
    Family.generated (fun _ : Fin 2 => (⊤ : Alg (Fin 2))) = ⊤ ∧
      ¬ Family.Commuting (fun _ : Fin 2 => (⊤ : Alg (Fin 2))) := by
  refine ⟨by rw [Family.generated, iSup_const], fun h => ?_⟩
  have := congrFun (congrFun (h 0 1 (by decide) pauliX trivial pauliZ trivial) 0) 1
  simp [pauliX, pauliZ, Matrix.mul_apply] at this
  norm_num at this

/-- Repeated scalar slots `(M₂, ℂ1, ℂ1)`. -/
def scalarSlots : Family (Fin 3) (Fin 2) := ![⊤, ⊥, ⊥]

theorem scalarSlots_isComplete : scalarSlots.IsComplete := by
  refine ⟨fun i j hij X hX Y hY => ?_, eq_top_iff.2 (le_iSup scalarSlots 0)⟩
  have hbot : ∀ k : Fin 3, k ≠ 0 → scalarSlots k = ⊥ := by
    intro k hk
    fin_cases k
    · exact absurd rfl hk
    · rfl
    · rfl
  by_cases hi : i = 0
  · obtain ⟨c, rfl⟩ := StarSubalgebra.mem_bot.1 (hbot j (hi ▸ Ne.symm hij) ▸ hY)
    exact (Algebra.commutes c X).symm
  · obtain ⟨c, rfl⟩ := StarSubalgebra.mem_bot.1 (hbot i hi ▸ hX)
    exact Algebra.commutes c Y

theorem scalarSlots_profile : scalarSlots.profile = ![2, 1, 1] := by
  funext i
  fin_cases i
  · change Nat.sqrt (finrank ℂ (⊤ : Alg (Fin 2))) = 2
    rw [Alg.finrank_top, Fintype.card_fin, Nat.sqrt_eq']
  · change Nat.sqrt (finrank ℂ (⊥ : Alg (Fin 2))) = 1
    rw [Alg.finrank_bot]
    rfl
  · change Nat.sqrt (finrank ℂ (⊥ : Alg (Fin 2))) = 1
    rw [Alg.finrank_bot]
    rfl

/-- Grouped joins do not determine their label sets when scalar slots are present. -/
theorem scalarSlots_join_not_injective : ¬ Function.Injective scalarSlots.join := fun h => by
  have : scalarSlots.join {1} = scalarSlots.join {2} := by
    simp only [Family.join, Set.mem_singleton_iff, iSup_iSup_eq_left]
    rfl
  exact absurd (Set.singleton_eq_singleton_iff.1 (h this)) (by decide)

/-- The repeated scalar slots have a realization with factor dimensions `(2, 1, 1)`. -/
theorem scalarSlots_realization :
    ∃ r : Realization scalarSlots, ∀ i, Fintype.card (r.κ i) = ![2, 1, 1] i :=
  let r := Realization.ofComplete scalarSlots_isComplete
  ⟨r, fun i => by rw [r.card_eq_profile, scalarSlots_profile]⟩

/-- Factor indices `(2, 1, 1)`. -/
abbrev scalarFactors : Fin 3 → Type := fun i => Fin (![2, 1, 1] i)

instance scalarFactors.nonempty : ∀ i, Nonempty (scalarFactors i) := by
  intro i
  fin_cases i <;> exact ⟨⟨0, by decide⟩⟩

/-- With scalar slots the tensor map on local unitaries is not injective: the phases
`(1, -1, -1)` have trivial tensor product. -/
theorem tensorUnitary_scalarSlots_not_injective :
    ¬ Function.Injective (tensorUnitary (κ := scalarFactors)) := by
  intro hinj
  let neg : ∀ i, unitaryGroup (scalarFactors i) ℂ := fun i => -1
  let u : ∀ i, unitaryGroup (scalarFactors i) ℂ := Function.update neg 0 1
  have hu : tensorUnitary u = 1 := (tensorUnitary_eq_one_iff u).2
    ⟨![1, -1, -1], fun i => by
      fin_cases i <;> simp [u, neg] <;> rfl, by
        simp [Fin.prod_univ_three]⟩
  have : u = 1 := hinj (hu.trans (map_one _).symm)
  have h1 := congrArg (fun v : ∀ i, unitaryGroup (scalarFactors i) ℂ =>
    ((v 1 : Matrix (scalarFactors 1) (scalarFactors 1) ℂ) ⟨0, by decide⟩ ⟨0, by decide⟩)) this
  simp only [u, neg, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0), Unitary.coe_neg,
    OneMemClass.coe_one, Matrix.neg_apply, Matrix.one_apply_eq] at h1
  norm_num at h1

/-- On a one-dimensional space the full algebra is the scalars, and the single full label is
complete. -/
theorem dimOne : Family.IsComplete (fun _ : Unit => (⊤ : Alg (Fin 1))) ∧ (⊤ : Alg (Fin 1)) = ⊥ := by
  refine ⟨(singleLabel_isComplete_iff _).2 rfl, eq_bot_iff.2 fun X _ => ?_⟩
  refine StarSubalgebra.mem_bot.2 ⟨X 0 0, ?_⟩
  ext i j
  fin_cases i
  fin_cases j
  simp [Algebra.algebraMap_eq_smul_one]

/-- The empty product of factors. -/
abbrev emptyFactors : Empty → Type := fun _ => Unit

/-- The coordinate map `c ↦ c` on `ℂ¹`, and its negative. -/
def emptyCoords (c : ℂ) (hc : star c * c = 1) : UnitaryMap (∀ i, emptyFactors i) (Fin 1) where
  val := Matrix.of fun _ _ => c
  star_mul_self := by
    ext x y
    rw [Subsingleton.elim x y]
    simpa [Matrix.mul_apply] using hc
  mul_star_self := by
    ext x y
    rw [Subsingleton.elim x y]
    simpa [Matrix.mul_apply, mul_comm c] using hc

/-- **Uniqueness needs nonempty labels.** With no labels, `F = 1` and `G = -1` on `ℂ¹` induce the
same (empty) family, while the tensor product of the only tuple of local unitaries is `1`. -/
theorem emptyLabels_nonunique :
    induced (emptyCoords 1 (by simp)) = induced (emptyCoords (-1) (by simp)) ∧
      ∀ u : ∀ i, unitaryGroup (emptyFactors i) ℂ,
        (emptyCoords (-1) (by simp)).val ≠
          (tensorUnitary u : Matrix _ _ ℂ) * (emptyCoords 1 (by simp)).val := by
  refine ⟨funext fun i => i.elim, fun u h => ?_⟩
  have hu : (tensorUnitary u : Matrix (∀ i, emptyFactors i) (∀ i, emptyFactors i) ℂ) = 1 := by
    rw [tensorUnitary_apply]
    ext x y
    rw [Subsingleton.elim x y]
    simp [tensorMatrix_apply]
  rw [hu, Matrix.one_mul] at h
  have := congrFun (congrFun h (fun i => i.elim)) 0
  simp [emptyCoords] at this
  norm_num at this

/-- The empty-label base case: a complete family with no labels lives on `ℂ¹`. -/
example : Fintype.card (Fin 1) = 1 :=
  (realization_of_isEmpty (I := Empty) (n := Fin 1) (a := fun i => i.elim)
    ⟨fun i => i.elim, by rw [Family.generated, iSup_of_empty]; exact (dimOne.2).symm⟩).1

end Merismos.Models
