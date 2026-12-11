module

public import Anamnesis.Diagonal.Recovery
public import Merismos.Bridge.EntropyField
public import Merismos.Models.ThreeQubit

/-!
# Control 5: Markovness depends on the decomposition

The ambient state is fixed throughout: `ρ = |000⟩⟨000|` on `ℂ² ⊗ (ℂ² ⊗ ℂ²)`. The standard family
reads it in coordinates `F = 1`; the second family is realized by
`G = CNOT_{A→C} CNOT_{A→B} (H ⊗ 1 ⊗ 1)`, which reads it as the GHZ state.

* Standard family: all marginal entropies vanish, so `cmi = 0`, the state is operationally Markov,
  and recovery of its observation returns `ρ`.
* GHZ family: the joint entropy is `0` (pure) and `S(AB) = S(BC) = S(B) = log 2`, so
  `cmi = log 2 > 0` and the state is not Markov.
* Both observed data have Markov completions. For the GHZ datum the diagonal state
  `(|000⟩⟨000| + |111⟩⟨111|)/2` is one, so `Θ` is normal and it is the production recovery; in the
  fixed ambient coordinates the recovery is `(|000⟩⟨000| + |100⟩⟨100|)/2 ≠ ρ`.
* The entropy field of the GHZ family has `S(a(B)) = log 2 > 0 = S(a(ABC))`: it is not monotone,
  hence not the log-partition of a finite Gibbs realization.
-/

@[expose] public section

namespace Merismos.Models

open Matrix Anamnesis

open scoped Kronecker

/-! ### The circuit -/

/-- `1/√2`. -/
noncomputable def amp : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

theorem amp_star : star amp = amp := by simp [amp]

@[simp]
theorem amp_conj : (starRingEnd ℂ) amp = amp := amp_star

theorem amp_mul : amp * amp = 1 / 2 := by
  rw [amp, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- The Hadamard matrix. -/
noncomputable def hadamard : Matrix (Fin 2) (Fin 2) ℂ := !![amp, amp; amp, -amp]

/-- The Hadamard gate as a unitary. -/
noncomputable def hadamardU : UnitaryMap (Fin 2) (Fin 2) where
  val := hadamard
  star_mul_self := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hadamard, Matrix.mul_apply, Fin.sum_univ_two, ← star_eq_conjTranspose,
        amp_mul] <;> norm_num
  mul_star_self := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hadamard, Matrix.mul_apply, Fin.sum_univ_two, ← star_eq_conjTranspose,
        amp_mul] <;> norm_num

/-- `CNOT_{A→B} : |a, b, c⟩ ↦ |a, b + a, c⟩`. -/
def cnotAB : Q3 ≃ Q3 where
  toFun x := (x.1, (x.2.1 + x.1, x.2.2))
  invFun x := (x.1, (x.2.1 + x.1, x.2.2))
  left_inv := by decide
  right_inv := by decide

/-- `CNOT_{A→C} : |a, b, c⟩ ↦ |a, b, c + a⟩`. -/
def cnotAC : Q3 ≃ Q3 where
  toFun x := (x.1, (x.2.1, x.2.2 + x.1))
  invFun x := (x.1, (x.2.1, x.2.2 + x.1))
  left_inv := by decide
  right_inv := by decide

/-- `G = CNOT_{A→C} CNOT_{A→B} (H ⊗ 1 ⊗ 1)`. -/
noncomputable def ghzG : UnitaryMap Q3 Q3 :=
  (UnitaryMap.ofEquiv cnotAC).comp
    ((UnitaryMap.ofEquiv cnotAB).comp (hadamardU.kronecker (UnitaryMap.id (Fin 2 × Fin 2))))

theorem ofEquiv_mulVec {p q : Type} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (e : p ≃ q) (v : p → ℂ) : (UnitaryMap.ofEquiv e).val *ᵥ v = v ∘ e.symm := by
  ext x
  simp [UnitaryMap.ofEquiv, mulVec, dotProduct, Matrix.one_apply]

/-! ### The two families -/

/-- The family realized by `G`. -/
noncomputable def ghzFamily : Family (Fin 3) Q3 := induced (stdCoords3.comp ghzG)

theorem ghzFamily_isComplete : ghzFamily.IsComplete := isComplete_induced _

/-- The realization by `G`. -/
noncomputable abbrev rGhz : Realization ghzFamily := Realization.ofUnitaryMap (stdCoords3.comp ghzG)

theorem rGhz_Ftri : rGhz.Ftri = ghzG.val := by
  change ((UnitaryMap.ofEquiv (triple qubit3)).comp (stdCoords3.comp ghzG)).val = _
  rw [← UnitaryMap.comp_assoc, stdCoords3, UnitaryMap.ofEquiv_comp_ofEquiv,
    Equiv.symm_trans_self, UnitaryMap.ofEquiv_refl, UnitaryMap.comp_val, UnitaryMap.id_val,
    Matrix.one_mul]

theorem rGhz_coords_val (ρ : Density Q3) :
    (rGhz.coords ρ).val = ghzG.val * ρ.val * ghzG.valᴴ := by
  rw [Realization.coords_val, rGhz_Ftri]

/-! ### The fixed state and its GHZ coordinates -/

/-- `|000⟩`. -/
def ket000 : Q3 → ℂ := Pi.single (0, (0, 0)) 1

/-- The fixed ambient state `ρ = |000⟩⟨000|`. -/
noncomputable def zeroState : Density Q3 :=
  Density.ofVector ket000 (by simp [ket000, dotProduct, Pi.single_apply])

/-- `(|000⟩ + |111⟩)/√2`. -/
noncomputable def ghzVector : Q3 → ℂ :=
  fun x => if x = (0, (0, 0)) ∨ x = (1, (1, 1)) then amp else 0

theorem ghzVector_norm : star ghzVector ⬝ᵥ ghzVector = 1 := by
  simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two, ghzVector]
  simp [amp_star, amp_mul]
  norm_num

/-- The GHZ state. -/
noncomputable def ghzState : Density Q3 := Density.ofVector ghzVector ghzVector_norm

/-- `G |000⟩ = (|000⟩ + |111⟩)/√2`. -/
theorem ghzG_mulVec : ghzG.val *ᵥ ket000 = ghzVector := by
  simp only [ghzG, UnitaryMap.comp_val, ← mulVec_mulVec, ofEquiv_mulVec]
  ext ⟨a, b, c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [ket000, ghzVector, cnotAB, cnotAC, UnitaryMap.kronecker, hadamardU, hadamard,
      kroneckerMap_apply]

/-- In the coordinates of `G` the fixed state is the GHZ state. -/
theorem rGhz_coords_zeroState : rGhz.coords zeroState = ghzState := by
  refine Density.ext ?_
  rw [rGhz_coords_val, zeroState, Density.ofVector_val, mul_vecMulVec, vecMulVec_mul,
    ← star_mulVec, ghzG_mulVec]
  rfl

theorem rStd_coords_zeroState : rStd.coords zeroState = zeroState := rStd_coords _

/-! ### Distributions and entropies -/

/-- Uniform on `{(0,0), (1,1)}`. -/
noncomputable def pDiag : Anamnesis.Dist (Fin 2 × Fin 2) where
  val x := if x.1 = x.2 then 1 / 2 else 0
  nonneg x := by split_ifs <;> norm_num
  sum_eq_one := by simp [Fintype.sum_prod_type]

/-- Uniform on `{000, 111}`. -/
noncomputable def pGhz : Anamnesis.Dist Q3 where
  val x := if x = (0, (0, 0)) ∨ x = (1, (1, 1)) then 1 / 2 else 0
  nonneg x := by split_ifs <;> norm_num
  sum_eq_one := by simp [Fintype.sum_prod_type, Fin.sum_univ_two]; norm_num

/-- The point mass at `000`. -/
noncomputable def pZero : Anamnesis.Dist Q3 where
  val x := if x = (0, (0, 0)) then 1 else 0
  nonneg x := by split_ifs <;> norm_num
  sum_eq_one := by simp

theorem zeroState_eq : zeroState = diagonalEmbed pZero := by
  refine Density.ext ?_
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases a' <;> fin_cases b' <;>
    fin_cases c' <;> simp [zeroState, pZero, ket000, vecMulVec_apply]

theorem marginalAB_ghzState : marginalAB ghzState = diagonalEmbed pDiag := by
  refine Density.ext ?_
  ext ⟨a, b⟩ ⟨a', b'⟩
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [marginalAB_val, traceC_apply, ghzState, ghzVector, vecMulVec_apply,
      pDiag, amp_mul]

theorem marginalBC_ghzState : marginalBC ghzState = diagonalEmbed pDiag := by
  refine Density.ext ?_
  ext ⟨a, b⟩ ⟨a', b'⟩
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [marginalBC_val, traceA_apply, ghzState, ghzVector, vecMulVec_apply,
      pDiag, amp_mul]

theorem marginalB_ghzState : marginalB ghzState = diagonalEmbed pDiag.marginLeft := by
  rw [marginalB, marginalAB_ghzState, traceLeftDensity_diagonalEmbed]

theorem negMulLog_half : Real.negMulLog 2⁻¹ = Real.log 2 / 2 := by
  rw [Real.negMulLog, Real.log_inv]
  ring

theorem entropy_pDiag : vonNeumannEntropy (diagonalEmbed pDiag) = Real.log 2 := by
  rw [vonNeumannEntropy_diagonalEmbed]
  simp [pDiag, Fintype.sum_prod_type, Fin.sum_univ_two, negMulLog_half]

theorem entropy_pDiag_marginLeft :
    vonNeumannEntropy (diagonalEmbed pDiag.marginLeft) = Real.log 2 := by
  rw [vonNeumannEntropy_diagonalEmbed]
  simp [pDiag, Dist.marginLeft_apply, negMulLog_half]
  ring

theorem entropy_pGhz : vonNeumannEntropy (diagonalEmbed pGhz) = Real.log 2 := by
  rw [vonNeumannEntropy_diagonalEmbed]
  simp [pGhz, Fintype.sum_prod_type, Fin.sum_univ_two, negMulLog_half]

/-! ### GHZ coordinates: the entropies and non-Markovness -/

/-- The GHZ state is pure, so its joint entropy is `0`. -/
theorem entropy_ghzState : vonNeumannEntropy ghzState = 0 :=
  vonNeumannEntropy_of_isPure _ (isPure_ofVector _ _)

/-- `S(AB) = S(BC) = S(B) = log 2` for the GHZ state. -/
theorem ghz_marginal_entropies :
    vonNeumannEntropy (marginalAB ghzState) = Real.log 2 ∧
      vonNeumannEntropy (marginalBC ghzState) = Real.log 2 ∧
      vonNeumannEntropy (marginalB ghzState) = Real.log 2 := by
  rw [marginalAB_ghzState, marginalBC_ghzState, marginalB_ghzState]
  exact ⟨entropy_pDiag, entropy_pDiag, entropy_pDiag_marginLeft⟩

theorem cmi_ghzState : cmi ghzState = Real.log 2 := by
  rw [cmi, ghz_marginal_entropies.1, ghz_marginal_entropies.2.1, ghz_marginal_entropies.2.2,
    entropy_ghzState]
  ring

/-- **The GHZ family**: `cmi = log 2`. -/
theorem cmiFor_ghz : cmiFor ghzFamily_isComplete zeroState = Real.log 2 := by
  rw [cmiFor_eq ghzFamily_isComplete rGhz, rGhz_coords_zeroState, cmi_ghzState]

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- **The GHZ family**: the fixed state is not operationally Markov. -/
theorem not_markovFor_ghz : ¬ MarkovFor ghzFamily_isComplete zeroState := by
  rw [markovFor_iff_cmiFor_eq_zero, cmiFor_ghz]
  exact log_two_pos.ne'

/-! ### Standard coordinates: Markovness and recovery -/

theorem cmi_zeroState : cmi zeroState = 0 := by
  rw [zeroState_eq, cmi, marginalAB_diagonalEmbed, marginalBC_diagonalEmbed,
    marginalB_diagonalEmbed, vonNeumannEntropy_diagonalEmbed, vonNeumannEntropy_diagonalEmbed,
    vonNeumannEntropy_diagonalEmbed, vonNeumannEntropy_diagonalEmbed]
  simp [pZero, Dist.marginAB_apply, Dist.marginBC_apply, Dist.marginB_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Finset.filter_eq']

/-- **The standard family**: `cmi = 0`. -/
theorem cmiFor_std : cmiFor stdTriple_isComplete zeroState = 0 := by
  rw [cmiFor_eq stdTriple_isComplete rStd, rStd_coords, cmi_zeroState]

/-- **The standard family**: the fixed state is operationally Markov. -/
theorem markovFor_std : MarkovFor stdTriple_isComplete zeroState :=
  (markovFor_iff_cmiFor_eq_zero _ _).2 cmiFor_std

/-- **The standard family**: recovery of the observation returns `ρ`. -/
theorem recoverFor_std :
    recoverFor stdTriple_isComplete (compareObs stdTriple zeroState) = zeroState :=
  recoverFor_compareObs _ markovFor_std

/-- The standard datum has a Markov completion, so its `Θ` is normal. -/
theorem std_markovCompletion :
    Nonempty (MarkovCompletionFor stdTriple_isComplete (compareObs stdTriple zeroState)) ∧
      IsStarNormal (thetaFor stdTriple_isComplete (compareObs stdTriple zeroState)) :=
  ⟨⟨⟨⟨zeroState, rfl⟩, markovFor_std⟩⟩, isStarNormal_thetaFor_compareObs _ markovFor_std⟩

/-! ### GHZ datum: Markov completion and production recovery -/

/-- `(|000⟩⟨000| + |111⟩⟨111|)/2`, in GHZ coordinates. -/
noncomputable def ghzMix : Density Q3 := diagonalEmbed pGhz

theorem pGhz_marginAB : pGhz.marginAB = pDiag := by
  ext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp [Dist.marginAB_apply, pGhz, pDiag]

theorem pGhz_marginBC : pGhz.marginBC = pDiag := by
  ext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp [Dist.marginBC_apply, pGhz, pDiag]

theorem compare_ghzMix : Anamnesis.compare ghzMix = Anamnesis.compare ghzState :=
  Datum.ext'
    (by rw [sigma_compare, sigma_compare, ghzMix, marginalAB_diagonalEmbed, pGhz_marginAB,
      marginalAB_ghzState])
    (by rw [tau_compare, tau_compare, ghzMix, marginalBC_diagonalEmbed, pGhz_marginBC,
      marginalBC_ghzState])

theorem markov_ghzMix : Anamnesis.Markov ghzMix := by
  rw [markov_iff_cmi_eq_zero, cmi, ghzMix, marginalAB_diagonalEmbed, marginalBC_diagonalEmbed,
    marginalB_diagonalEmbed, pGhz_marginAB, pGhz_marginBC, ← Dist.marginLeft_marginAB,
    pGhz_marginAB, entropy_pDiag, entropy_pDiag_marginLeft, entropy_pGhz]
  ring

/-- The ambient Markov completion of the GHZ datum. -/
noncomputable def ghzCompletion : Density Q3 := rGhz.coords.symm ghzMix

theorem compareObs_ghzCompletion :
    compareObs ghzFamily ghzCompletion = compareObs ghzFamily zeroState := by
  apply rGhz.obsDatumEquiv.injective
  rw [rGhz.obsDatumEquiv_compareObs, rGhz.obsDatumEquiv_compareObs, ghzCompletion,
    Equiv.apply_symm_apply, rGhz_coords_zeroState, compare_ghzMix]

theorem markovFor_ghzCompletion : MarkovFor ghzFamily_isComplete ghzCompletion := by
  rw [markovFor_iff ghzFamily_isComplete rGhz, ghzCompletion, Equiv.apply_symm_apply]
  exact markov_ghzMix

/-- The GHZ datum has a Markov completion, so its `Θ` is normal. -/
theorem ghz_markovCompletion :
    Nonempty (MarkovCompletionFor ghzFamily_isComplete (compareObs ghzFamily zeroState)) ∧
      IsStarNormal (thetaFor ghzFamily_isComplete (compareObs ghzFamily zeroState)) := by
  have hne : Nonempty (MarkovCompletionFor ghzFamily_isComplete
      (compareObs ghzFamily zeroState)) :=
    ⟨⟨⟨ghzCompletion, compareObs_ghzCompletion⟩, markovFor_ghzCompletion⟩⟩
  exact ⟨hne, (markovCompletionFor_nonempty_iff _ _).1 hne⟩

/-- Production recovery of the GHZ datum is the Markov completion. -/
theorem recoverFor_ghz :
    recoverFor ghzFamily_isComplete (compareObs ghzFamily zeroState) = ghzCompletion := by
  rw [← compareObs_ghzCompletion, recoverFor_compareObs _ markovFor_ghzCompletion]

/-- In GHZ coordinates the recovered state is `(|000⟩⟨000| + |111⟩⟨111|)/2`. -/
theorem recoverFor_ghz_coords :
    rGhz.coords (recoverFor ghzFamily_isComplete (compareObs ghzFamily zeroState)) = ghzMix := by
  rw [recoverFor_ghz, ghzCompletion, Equiv.apply_symm_apply]

/-- `(|000⟩⟨000| + |100⟩⟨100|)/2`, in the fixed ambient coordinates. -/
noncomputable def pMix000_100 : Anamnesis.Dist Q3 where
  val x := if x.2 = (0, 0) then 1 / 2 else 0
  nonneg x := by split_ifs <;> norm_num
  sum_eq_one := by simp [Fintype.sum_prod_type]

noncomputable def halfMix000_100 : Density Q3 := diagonalEmbed pMix000_100

theorem conj_ghzG_ghzMix : ghzG.valᴴ * ghzMix.val * ghzG.val = halfMix000_100.val := by
  have hperm : ((UnitaryMap.ofEquiv cnotAB).valᴴ * ((UnitaryMap.ofEquiv cnotAC).valᴴ *
      ghzMix.val * (UnitaryMap.ofEquiv cnotAC).val) * (UnitaryMap.ofEquiv cnotAB).val) =
      ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ
        (diagonal fun x : Fin 2 × Fin 2 => if x = (0, 0) then (1 : ℂ) else 0) := by
    rw [UnitaryMap.ofEquiv_conj_symm, UnitaryMap.ofEquiv_conj_symm, ghzMix, diagonalEmbed_val,
      submatrix_submatrix]
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases a' <;> fin_cases b' <;>
      fin_cases c' <;> simp [cnotAB, cnotAC, pGhz, kroneckerMap_apply]
  have hH : (hadamardU.kronecker (UnitaryMap.id (Fin 2 × Fin 2))).valᴴ *
      (((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ
        (diagonal fun x : Fin 2 × Fin 2 => if x = (0, 0) then (1 : ℂ) else 0)) *
      (hadamardU.kronecker (UnitaryMap.id (Fin 2 × Fin 2))).val =
      ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ
        (diagonal fun x : Fin 2 × Fin 2 => if x = (0, 0) then (1 : ℂ) else 0) := by
    simp only [UnitaryMap.kronecker, UnitaryMap.id_val, conjTranspose_kronecker,
      conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
      Matrix.smul_mul, hadamardU.star_mul_self]
  have hassoc : ghzG.valᴴ * ghzMix.val * ghzG.val =
      (hadamardU.kronecker (UnitaryMap.id (Fin 2 × Fin 2))).valᴴ *
        ((UnitaryMap.ofEquiv cnotAB).valᴴ * ((UnitaryMap.ofEquiv cnotAC).valᴴ *
          ghzMix.val * (UnitaryMap.ofEquiv cnotAC).val) * (UnitaryMap.ofEquiv cnotAB).val) *
        (hadamardU.kronecker (UnitaryMap.id (Fin 2 × Fin 2))).val := by
    simp only [ghzG, UnitaryMap.comp_val, conjTranspose_mul, Matrix.mul_assoc]
  rw [hassoc, hperm, hH]
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases a' <;> fin_cases b' <;>
    fin_cases c' <;>
    simp [halfMix000_100, pMix000_100, kroneckerMap_apply]

/-- In the fixed ambient coordinates the recovered state is `(|000⟩⟨000| + |100⟩⟨100|)/2`. -/
theorem recoverFor_ghz_ambient :
    recoverFor ghzFamily_isComplete (compareObs ghzFamily zeroState) = halfMix000_100 := by
  rw [recoverFor_ghz]
  refine Density.ext ?_
  rw [ghzCompletion, Realization.coords_symm_val, rGhz_Ftri, conj_ghzG_ghzMix]

/-- The recovered state differs from the fixed state `ρ`. -/
theorem recoverFor_ghz_ne :
    recoverFor ghzFamily_isComplete (compareObs ghzFamily zeroState) ≠ zeroState := by
  rw [recoverFor_ghz_ambient]
  intro h
  have := congrFun (congrFun (congrArg Density.val h) (1, (0, 0))) (1, (0, 0))
  simp [halfMix000_100, pMix000_100, zeroState, ket000, vecMulVec_apply] at this

/-! ### The entropy field is not monotone -/

/-- `S(a(B)) = log 2` for the GHZ family. -/
theorem entropyField_ghz_B : entropyField ghzFamily zeroState {1} = Real.log 2 := by
  rw [entropyField_apply, Family.join_singleton, rGhz.algEntropy_roleB, rGhz_coords_zeroState]
  exact ghz_marginal_entropies.2.2

/-- `S(a(ABC)) = 0`: the ambient state is pure. -/
theorem entropyField_ghz_univ : entropyField ghzFamily zeroState Set.univ = 0 := by
  rw [entropyField_apply, Family.join_univ, ghzFamily_isComplete.generated_eq, algEntropy_top,
    ← rGhz.vonNeumannEntropy_coords, rGhz_coords_zeroState, entropy_ghzState]

theorem entropyField_ghz_lt :
    entropyField ghzFamily zeroState Set.univ < entropyField ghzFamily zeroState {1} := by
  rw [entropyField_ghz_B, entropyField_ghz_univ]
  exact log_two_pos

/-- The entropy field is not monotone. -/
theorem not_monotone_entropyField_ghz : ¬ Monotone (entropyField ghzFamily zeroState) :=
  fun hm => absurd (hm (Set.subset_univ {1})) (not_le.2 entropyField_ghz_lt)

/-- **Outside the finite Gibbs class**: no finite Gibbs realization has this log-partition. -/
theorem not_realizable_entropyField_ghz :
    ¬ Descent.Realizable (entropyField ghzFamily zeroState) :=
  not_realizable_of_lt (Set.subset_univ {1}) entropyField_ghz_lt

/-- Nor is it the logarithm of a positive monotone valuation. -/
theorem not_logField_entropyField_ghz :
    ¬ ∃ Z, Descent.IsPositiveValuation Z ∧ Descent.logField Z = entropyField ghzFamily zeroState :=
  not_logField_of_lt (Set.subset_univ {1}) entropyField_ghz_lt

/-- The defect at `{A, B}, {B, C}` is `log 2 > 0`. -/
theorem defect_entropyField_ghz :
    Descent.defect (entropyField ghzFamily zeroState) {0, 1} {1, 2} = Real.log 2 := by
  rw [defect_entropyField_pair ghzFamily_isComplete, cmiFor_ghz]

end Merismos.Models
