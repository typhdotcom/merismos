module

public import Merismos.Models.Cnot

/-!
# Control 4: multiplicity does not supply finer access

On `ℂ² ⊗ ℂ⁴`, with `ℂ⁴ = ℂ² ⊗ ℂ²`, the supplied algebra is `D = M₂ ⊗ 1₄`. It is a factor with
commutant `1₂ ⊗ M₄`, and every spatial normal form has one sector with `(m, d) = (4, 2)`.
Every `1 ⊗ V` fixes `D` pointwise. Refining the multiplicity space by the standard and by the
CNOT-conjugated qubit pairs gives two complete three-label families that share the member `D`
and differ.
-/

@[expose] public section

namespace Merismos.Models

open Matrix Module

open scoped Kronecker

/-- `ℂ² ⊗ (ℂ² ⊗ ℂ²)`. -/
abbrev MultIdx : Type := Fin 2 × (Fin 2 × Fin 2)

/-- The supplied algebra `D = M₂ ⊗ 1₄`. -/
def leftQubit : Alg MultIdx :=
  kroneckerLeft (Fin 2) (Fin 2 × Fin 2)

theorem leftQubit_center : center leftQubit = ⊥ :=
  center_kroneckerLeft

theorem leftQubit_commutant : commutant leftQubit = kroneckerRight (Fin 2) (Fin 2 × Fin 2) :=
  commutant_kroneckerLeft

theorem finrank_leftQubit :
    finrank ℂ leftQubit = 4 ∧ finrank ℂ (commutant leftQubit) = 16 := by
  rw [leftQubit_commutant, leftQubit, finrank_kroneckerLeft, finrank_kroneckerRight]
  simp

/-- Every spatial normal form of `D` has one sector, with multiplicity `4` and block size `2`. -/
theorem leftQubit_normalForm_unique (nf : SpatialNormalForm leftQubit) :
    Nonempty (nf.J ≃ Unit) ∧ ∀ j, nf.m j = 4 ∧ nf.d j = 2 := by
  have hsector : ∀ j, nf.sector j = 1 := fun j =>
    eq_one_of_mem_bot (leftQubit_center ▸ (nf.sector_minimal j).mem_center)
      (nf.sector_minimal j).isStarProjection (nf.sector_minimal j).ne_zero
  have : Subsingleton nf.J := ⟨fun j j' => nf.sector_injective (by rw [hsector, hsector])⟩
  let _ : Unique nf.J := uniqueOfSubsingleton (Classical.arbitrary _)
  refine ⟨⟨Equiv.ofUnique _ _⟩, fun j => ?_⟩
  have hd := nf.finrank_eq_sum
  have hm := nf.finrank_commutant_eq_sum
  rw [finrank_leftQubit.1, Fintype.sum_unique, Subsingleton.elim default j] at hd
  rw [finrank_leftQubit.2, Fintype.sum_unique, Subsingleton.elim default j] at hm
  exact ⟨Nat.pow_left_injective two_ne_zero (hm.symm.trans (by norm_num)),
    Nat.pow_left_injective two_ne_zero (hd.symm.trans (by norm_num))⟩

theorem leftQubit_normalForm :
    ∃ nf : SpatialNormalForm leftQubit, Nonempty (nf.J ≃ Unit) ∧ ∀ j, nf.m j = 4 ∧ nf.d j = 2 :=
  let ⟨nf⟩ := spatialNormalForm leftQubit
  ⟨nf, leftQubit_normalForm_unique nf⟩

/-- Every multiplicity-space unitary `1 ⊗ V` fixes `D` pointwise. -/
theorem leftQubit_fixed_pointwise (V : unitaryGroup (Fin 2 × Fin 2) ℂ) (X : Matrix MultIdx MultIdx ℂ)
    (hX : X ∈ leftQubit) :
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (V : Matrix _ _ ℂ)) * X *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (V : Matrix _ _ ℂ))ᴴ = X := by
  obtain ⟨Y, rfl⟩ := hX
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, ← star_eq_conjTranspose,
    Unitary.mul_star_self_of_mem V.2]

/-- The three-label refinement `(D, 1 ⊗ b₀, 1 ⊗ b₁)` of `D` by a family `b` on the multiplicity
space. -/
def refinement (b : Family (Fin 2) (Fin 2 × Fin 2)) : Family (Fin 3) MultIdx :=
  Fin.cons leftQubit fun j => (b j).map (kronRightHom (Fin 2) (Fin 2 × Fin 2))

theorem refinement_zero (b : Family (Fin 2) (Fin 2 × Fin 2)) : refinement b 0 = leftQubit := rfl

theorem refinement_succ (b : Family (Fin 2) (Fin 2 × Fin 2)) (j : Fin 2) :
    refinement b j.succ = (b j).map (kronRightHom (Fin 2) (Fin 2 × Fin 2)) := rfl

theorem kron_left_right_comm {L K : Type} [Fintype L] [Fintype K] (Y : Matrix L L ℂ)
    (Z : Matrix K K ℂ) [DecidableEq L] [DecidableEq K] :
    (Y ⊗ₖ (1 : Matrix K K ℂ)) * ((1 : Matrix L L ℂ) ⊗ₖ Z) =
      ((1 : Matrix L L ℂ) ⊗ₖ Z) * (Y ⊗ₖ (1 : Matrix K K ℂ)) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one]

/-- A refinement by a complete family is complete. -/
theorem refinement_isComplete {b : Family (Fin 2) (Fin 2 × Fin 2)} (hb : b.IsComplete) :
    (refinement b).IsComplete := by
  refine ⟨fun i j hij X hX Y hY => ?_, eq_top_iff.2 ?_⟩
  · induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j =>
        obtain ⟨Y', rfl⟩ := hX
        obtain ⟨Z, -, rfl⟩ := hY
        exact kron_left_right_comm Y' Z
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        obtain ⟨Z, -, rfl⟩ := hX
        obtain ⟨Y', rfl⟩ := hY
        exact (kron_left_right_comm Y' Z).symm
      | succ j =>
        obtain ⟨Z, hZ, rfl⟩ := hX
        obtain ⟨Z', hZ', rfl⟩ := hY
        rw [← map_mul, ← map_mul, hb.1 i j (fun h => hij (h ▸ rfl)) Z hZ Z' hZ']
  · rw [← kroneckerLeft_sup_kroneckerRight]
    refine sup_le (le_iSup (refinement b) 0) ?_
    rw [kroneckerRight_eq_range, StarAlgHom.range_eq_map_top, ← hb.2, Family.generated,
      (StarSubalgebra.gc_map_comap _).l_iSup]
    exact iSup_le fun j => le_iSup (refinement b) j.succ

/-- Refinement by the standard qubit pair. -/
def stdRefinement : Family (Fin 3) MultIdx := refinement stdPair

/-- Refinement by the CNOT-conjugated qubit pair. -/
def cnotRefinement : Family (Fin 3) MultIdx := refinement cnotPair

theorem refinements_isComplete : stdRefinement.IsComplete ∧ cnotRefinement.IsComplete :=
  ⟨refinement_isComplete stdPair_isComplete, refinement_isComplete cnotPair_isComplete⟩

/-- Both refinements contain the supplied algebra as the same member and differ. -/
theorem refinements_supplied_ne :
    stdRefinement 0 = leftQubit ∧ cnotRefinement 0 = leftQubit ∧
      stdRefinement ≠ cnotRefinement := by
  refine ⟨rfl, rfl, fun h => ?_⟩
  have hmem : (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (pauliX ⊗ₖ pauliX) ∈ cnotRefinement 1 :=
    ⟨_, xx_mem_cnotPair, rfl⟩
  rw [← h] at hmem
  obtain ⟨Z, hZ, hZX⟩ := hmem
  exact xx_notMem_stdPair 0 (kronRightHom_injective hZX ▸ hZ)

end Merismos.Models
