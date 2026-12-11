module

public import Merismos.Bridge.Independence

/-!
# The closing recovery, Markov, entropy and channel results

The Anamnesis theorems are transported through `obsDatumEquiv`, `completionEquiv` and
the realization independence of `thetaFor`, `recoverFor`, `MarkovFor` and `cmiFor`:

* `recoverFor h d` is a density with value `Θ_a(d) Θ_a(d)*`; it always has the supplied `BC`
  restriction, and the supplied `AB` restriction exactly when `Θ_a(d)` is normal;
* `cmiFor` is nonnegative and vanishes exactly on operational Markov states; Markov completions
  exist exactly under normality and form a subsingleton;
* comparison after recovery, and recovery after comparison of a Markov state, are round trips,
  packaged as `markovEquivFor`;
* the entropy gap `S(recover_a(d)) - S(ρ) = cmi_a(ρ)` on every ordinary completion, with the
  unique entropy maximum;
* in every realization the recovered density is the ampliation of the CPTP `petzChannel d_F`
  applied to the supplied `AB` density.

Normality is invariant under `X ↦ F_tri* X F_tri` (`isStarNormal_conjTranspose_mul_mul`).
-/

@[expose] public section

namespace Merismos

open Matrix Anamnesis

variable {n : Type} [Fintype n] [DecidableEq n] {a : Family (Fin 3) n}

theorem isStarNormal_conjTranspose_mul_mul {T : Type} [Fintype T] [DecidableEq T]
    (F : UnitaryMap T n) (Θ : Matrix T T ℂ) :
    IsStarNormal (F.valᴴ * Θ * F.val) ↔ IsStarNormal Θ := by
  have key : ∀ A B : Matrix T T ℂ,
      F.valᴴ * A * F.val * (F.valᴴ * B * F.val) = F.valᴴ * (A * B) * F.val := fun A B => by
    rw [show F.valᴴ * A * F.val * (F.valᴴ * B * F.val) =
      F.valᴴ * A * (F.val * F.valᴴ) * B * F.val by simp only [Matrix.mul_assoc],
      F.mul_star_self, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have hstar : star (F.valᴴ * Θ * F.val) = F.valᴴ * star Θ * F.val := by
    simp only [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rw [isStarNormal_iff, isStarNormal_iff, Commute, Commute, SemiconjBy, SemiconjBy, hstar, key,
    key]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have := congrArg (fun M => F.val * M * F.valᴴ) h
  simpa only [conj_conj_symm F.mul_star_self] using this

variable [Nonempty n] (h : a.IsComplete)

section Closing

variable (d : ObsDatum a)

/-- `recover_a(d) = Θ_a(d) Θ_a(d)*`. -/
theorem recoverFor_val : (recoverFor h d).val = thetaFor h d * (thetaFor h d)ᴴ := by
  let r := Realization.ofComplete h
  rw [recoverFor_val_eq h r, thetaFor_eq h r, recover_val, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc r.Ftri r.Ftriᴴ, r.Ftri_unitary.2, Matrix.one_mul]

theorem obsDatumEquiv_compareObs_recoverFor (r : Realization a) :
    r.obsDatumEquiv (compareObs a (recoverFor h d)) =
      Anamnesis.compare (Anamnesis.recover (r.obsDatumEquiv d)) := by
  rw [r.obsDatumEquiv_compareObs, recoverFor_eq h r]

/-- Recovery always returns the supplied `BC` state. -/
theorem compareObs_recoverFor_snd : (compareObs a (recoverFor h d)).snd = d.snd := by
  let r := Realization.ofComplete h
  apply r.repBC.injective
  have := congrArg Datum.tau (obsDatumEquiv_compareObs_recoverFor h d r)
  rw [r.obsDatumEquiv_tau, tau_compare, marginalBC_recover] at this
  exact this

/-- Recovery returns the supplied `AB` state exactly when `Θ_a(d)` is normal. -/
theorem compareObs_recoverFor_fst_iff :
    (compareObs a (recoverFor h d)).fst = d.fst ↔ IsStarNormal (thetaFor h d) := by
  let r := Realization.ofComplete h
  have := congrArg Datum.sigma (obsDatumEquiv_compareObs_recoverFor h d r)
  rw [r.obsDatumEquiv_sigma, sigma_compare] at this
  rw [← r.repAB.injective.eq_iff, this, ← r.obsDatumEquiv_sigma,
    marginalAB_recover_iff_isStarNormal, thetaFor_eq h r,
    show r.Ftri = r.tri.val from rfl, isStarNormal_conjTranspose_mul_mul]

/-- Under normality, recovery completes the datum. -/
theorem compareObs_recoverFor (hd : IsStarNormal (thetaFor h d)) :
    compareObs a (recoverFor h d) = d :=
  Function.Pullback.ext ((compareObs_recoverFor_fst_iff h d).2 hd) (compareObs_recoverFor_snd h d)

end Closing

/-- `cmi_a ρ ≥ 0`. -/
theorem cmiFor_nonneg (ρ : Density n) : 0 ≤ cmiFor h ρ := by
  rw [cmiFor_eq h (Realization.ofComplete h)]
  exact cmi_nonneg _

/-- `MarkovFor a ρ ↔ cmi_a ρ = 0`. -/
theorem markovFor_iff_cmiFor_eq_zero (ρ : Density n) : MarkovFor h ρ ↔ cmiFor h ρ = 0 := by
  rw [markovFor_iff h (Realization.ofComplete h), cmiFor_eq h (Realization.ofComplete h)]
  exact markov_iff_cmi_eq_zero _

/-- Recovery after comparison of a Markov state returns the state. -/
theorem recoverFor_compareObs {ρ : Density n} (hρ : MarkovFor h ρ) :
    recoverFor h (compareObs a ρ) = ρ := by
  let r := Realization.ofComplete h
  apply r.coords.injective
  rw [recoverFor_eq h r, r.obsDatumEquiv_compareObs]
  exact recover_compare ((markovFor_iff h r ρ).1 hρ)

theorem isStarNormal_thetaFor_compareObs {ρ : Density n} (hρ : MarkovFor h ρ) :
    IsStarNormal (thetaFor h (compareObs a ρ)) := by
  let r := Realization.ofComplete h
  rw [thetaFor_eq h r, r.obsDatumEquiv_compareObs, show r.Ftri = r.tri.val from rfl,
    isStarNormal_conjTranspose_mul_mul]
  exact Markov.isStarNormal ((markovFor_iff h r ρ).1 hρ)

theorem markovFor_recoverFor (d : ObsDatum a) (hd : IsStarNormal (thetaFor h d)) :
    MarkovFor h (recoverFor h d) := by
  let r := Realization.ofComplete h
  rw [markovFor_iff h r, recoverFor_eq h r]
  rw [thetaFor_eq h r, show r.Ftri = r.tri.val from rfl, isStarNormal_conjTranspose_mul_mul] at hd
  exact markov_recover _ hd

/-- The Markov completions of an observation datum. -/
def MarkovCompletionFor (d : ObsDatum a) : Type :=
  {ρ : ObsCompletion a d // MarkovFor h ρ.val}

/-- Markov completions correspond to Anamnesis's, in every realization. -/
noncomputable def markovCompletionEquiv (r : Realization a) (d : ObsDatum a) :
    MarkovCompletionFor h d ≃ MarkovCompletion (r.obsDatumEquiv d) :=
  (r.completionEquiv d).subtypeEquiv fun ρ => markovFor_iff h r ρ.val

/-- Markov completions exist exactly when `Θ_a(d)` is normal. -/
theorem markovCompletionFor_nonempty_iff (d : ObsDatum a) :
    Nonempty (MarkovCompletionFor h d) ↔ IsStarNormal (thetaFor h d) := by
  let r := Realization.ofComplete h
  rw [(markovCompletionEquiv h r d).nonempty_congr, markovCompletion_nonempty_iff_isStarNormal,
    thetaFor_eq h r, show r.Ftri = r.tri.val from rfl, isStarNormal_conjTranspose_mul_mul]

/-- There is at most one Markov completion, without a normality hypothesis. -/
instance markovCompletionFor_subsingleton (d : ObsDatum a) :
    Subsingleton (MarkovCompletionFor h d) :=
  (markovCompletionEquiv h (Realization.ofComplete h) d).subsingleton

/-- **The Markov equivalence**: comparison forward, recovery backward. -/
noncomputable def markovEquivFor :
    {ρ : Density n // MarkovFor h ρ} ≃ {d : ObsDatum a // IsStarNormal (thetaFor h d)} where
  toFun ρ := ⟨compareObs a ρ.val, isStarNormal_thetaFor_compareObs h ρ.2⟩
  invFun d := ⟨recoverFor h d.val, markovFor_recoverFor h d.val d.2⟩
  left_inv ρ := Subtype.ext (recoverFor_compareObs h ρ.2)
  right_inv d := Subtype.ext (compareObs_recoverFor h d.val d.2)

theorem markovEquivFor_apply_coe (ρ : {ρ : Density n // MarkovFor h ρ}) :
    (markovEquivFor h ρ).val = compareObs a ρ.val := rfl

theorem markovEquivFor_symm_apply_coe (d : {d : ObsDatum a // IsStarNormal (thetaFor h d)}) :
    ((markovEquivFor h).symm d).val = recoverFor h d.val := rfl

/-- **The entropy gap**: on every ordinary completion of a normal datum,
`S(recover_a(d)) - S(ρ) = cmi_a(ρ)`. -/
theorem entropy_gap_for (d : ObsDatum a) (hd : IsStarNormal (thetaFor h d))
    (ρ : ObsCompletion a d) :
    vonNeumannEntropy (recoverFor h d) - vonNeumannEntropy ρ.val = cmiFor h ρ.val := by
  let r := Realization.ofComplete h
  rw [thetaFor_eq h r, show r.Ftri = r.tri.val from rfl,
    isStarNormal_conjTranspose_mul_mul] at hd
  have := entropy_gap _ hd (r.completionEquiv d ρ)
  rw [r.completionEquiv_apply_coe, r.vonNeumannEntropy_coords] at this
  rw [← r.vonNeumannEntropy_coords (recoverFor h d), recoverFor_eq h r, this,
    cmiFor_eq h r]

/-- The recovered state is the entropy maximum of the ordinary fiber. -/
theorem entropy_le_recoverFor (d : ObsDatum a) (hd : IsStarNormal (thetaFor h d))
    (ρ : ObsCompletion a d) : vonNeumannEntropy ρ.val ≤ vonNeumannEntropy (recoverFor h d) := by
  have := entropy_gap_for h d hd ρ
  have := cmiFor_nonneg h ρ.val
  linarith

/-- The maximum is unique. -/
theorem entropy_eq_recoverFor_iff (d : ObsDatum a) (hd : IsStarNormal (thetaFor h d))
    (ρ : ObsCompletion a d) :
    vonNeumannEntropy ρ.val = vonNeumannEntropy (recoverFor h d) ↔ ρ.val = recoverFor h d := by
  refine ⟨fun hE => ?_, fun hv => by rw [hv]⟩
  have hgap := entropy_gap_for h d hd ρ
  have hm : MarkovFor h ρ.val := (markovFor_iff_cmiFor_eq_zero h ρ.val).2 (by linarith)
  have := recoverFor_compareObs h hm
  rw [ρ.2] at this
  exact this.symm

/-! ### The channel content -/

/-- In every realization the recovered density is the ampliation of the production
`petzChannel d_F` applied to the supplied `AB` density. -/
theorem recoverFor_eq_channel (r : Realization a) (d : ObsDatum a) :
    (r.coords (recoverFor h d)).val =
      ampliate (r.κ 0) (petzChannel (r.obsDatumEquiv d)) (r.obsDatumEquiv d).sigma.val := by
  rw [recoverFor_eq h r, (recover_eq_channel_apply _).2]

omit [Nonempty n] in
/-- The fixed-datum channel is linear, completely positive and trace preserving. -/
theorem isChannel_petzChannel_for (r : Realization a) (d : ObsDatum a) :
    IsChannel (petzChannel (r.obsDatumEquiv d)) :=
  petzChannel_isChannel _

omit [Nonempty n] in
/-- Support convention: on inputs supported under the overlap support projection, the trace
supplement vanishes and the channel is the Petz support formula. -/
theorem petzChannel_for_eq_candidate_of_support (r : Realization a) (d : ObsDatum a)
    {X : Matrix (r.κ 1) (r.κ 1) ℂ}
    (hX : supportProj (gammaIsHermitian (r.obsDatumEquiv d)) * X *
      supportProj (gammaIsHermitian (r.obsDatumEquiv d)) = X) :
    petzChannel (r.obsDatumEquiv d) X = petzCandidate (r.obsDatumEquiv d) X :=
  petzChannel_eq_candidate_of_support _ hX

omit [Nonempty n] in
/-- The channel is calibrated by the supplied data: it sends the overlap state to `τ_BC`. -/
theorem petzChannel_for_gamma (r : Realization a) (d : ObsDatum a) :
    petzChannel (r.obsDatumEquiv d) (gamma (r.obsDatumEquiv d)) = (r.obsDatumEquiv d).tau.val :=
  petzChannel_gamma _

end Merismos
