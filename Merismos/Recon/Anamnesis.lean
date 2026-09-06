import Amalgam.Core.Comparison
import Anamnesis.Bridge
import Anamnesis.Comparison
import Anamnesis.Completion
import Anamnesis.Marginal
import Anamnesis.Models.Bell
import Anamnesis.Recovery
import Anamnesis.State
import Anamnesis.Transport.Reindex
import Anamnesis.Transport.Unitary

/-!
# Reconnaissance of the pinned Anamnesis

Each `example` restates an accepted Anamnesis interface that the physical bridge of
PROPOSAL.md section 8 consumes, at the generality the bridge needs. Compilation is evidence
that the pinned revision exports these declarations in this form. `Anamnesis.Status` is not
imported, as the proposal directs.
-/

namespace Merismos.Recon

open Anamnesis Matrix
open scoped Kronecker ComplexOrder

variable {ιA ιB ιC : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιC] [DecidableEq ιC]

/-- Lawful density operators: positive semidefinite with unit ordinary trace. -/
example {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Density ι) :
    ρ.val.PosSemidef ∧ ρ.val.trace = 1 :=
  ⟨ρ.posSemidef, ρ.trace_eq_one⟩

/-- The actual marginals on the right-associated product `ιA × (ιB × ιC)`. -/
example (ρ : Density (ιA × ιB × ιC)) : (marginalAB ρ).val = traceC ρ.val :=
  marginalAB_val ρ

example (ρ : Density (ιA × ιB × ιC)) : (marginalBC ρ).val = traceA ρ.val :=
  marginalBC_val ρ

/-- The trace pairing of a marginal with a local observable, the bridge's normalization law. -/
example {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix (m × n) (m × n) ℂ) (X : Matrix m m ℂ) :
    (traceRight M * X).trace = (M * (X ⊗ₖ (1 : Matrix n n ℂ))).trace :=
  trace_traceRight_mul M X

/-- The observation datum is Amalgam's pullback of the two overlap marginalizations. -/
example : Datum ιA ιB ιC =
    Function.Pullback (traceLeftDensity : Density (ιA × ιB) → Density ιB)
      (traceRightDensity : Density (ιB × ιC) → Density ιB) :=
  rfl

/-- The comparison is the actual lift of the marginal square, and its fiber is the ordinary
completion type. -/
example : (Anamnesis.compare : Density (ιA × ιB × ιC) → Datum ιA ιB ιC) =
    Function.Pullback.lift marginalAB marginalBC marginalB_eq :=
  rfl

example (d : Datum ιA ιB ιC) :
    Completion d ≃
      {ρ : Density (ιA × ιB × ιC) // marginalAB ρ = d.sigma ∧ marginalBC ρ = d.tau} :=
  completion_equiv d

/-- The production reconstruction and its unconditional `BC` law. -/
example (d : Datum ιA ιB ιC) : (recover d).val = Theta d * (Theta d)ᴴ :=
  recover_val d

example (d : Datum ιA ιB ιC) : marginalBC (recover d) = d.tau :=
  marginalBC_recover d

/-- The normality criterion for the `AB` law. -/
example (d : Datum ιA ιB ιC) : marginalAB (recover d) = d.sigma ↔ IsStarNormal (Theta d) :=
  marginalAB_recover_iff_isStarNormal d

/-- The full CPTP Petz channel and its action on the supplied `AB` state. -/
example (d : Datum ιA ιB ιC) : IsChannel (petzChannel d) :=
  petzChannel_isChannel d

example (d : Datum ιA ιB ιC) : ampliate ιA (petzChannel d) d.sigma.val = (recover d).val :=
  (recover_eq_channel_apply d).2

/-- Operational Markovness and its entropic characterization. -/
example (ρ : Density (ιA × ιB × ιC)) :
    Markov ρ ↔
      ∃ R : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix (ιB × ιC) (ιB × ιC) ℂ,
        IsChannel R ∧ ampliate ιA R (marginalAB ρ).val = ρ.val :=
  Iff.rfl

example (ρ : Density (ιA × ιB × ιC)) : 0 ≤ cmi ρ :=
  cmi_nonneg ρ

example (ρ : Density (ιA × ιB × ιC)) : Markov ρ ↔ cmi ρ = 0 :=
  markov_iff_cmi_eq_zero ρ

/-- Markov completions exist exactly under the criterion, and are unique. -/
example (d : Datum ιA ιB ιC) : Nonempty (MarkovCompletion d) ↔ IsStarNormal (Theta d) :=
  markovCompletion_nonempty_iff_isStarNormal d

example (d : Datum ιA ιB ιC) : Subsingleton (MarkovCompletion d) :=
  markovCompletion_subsingleton d

/-- The closing equivalence and the entropy gap. -/
noncomputable example :
    {ρ : Density (ιA × ιB × ιC) // Markov ρ} ≃ {d : Datum ιA ιB ιC // IsStarNormal (Theta d)} :=
  markovEquiv

example (d : Datum ιA ιB ιC) (h : IsStarNormal (Theta d)) (ρ : Completion d) :
    vonNeumannEntropy (recover d) - vonNeumannEntropy ρ.val = cmi ρ.val :=
  entropy_gap d h ρ

/-- Local-unitary transport of states, data, comparison and recovery. -/
example (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (ρ : Density (ιA × ιB × ιC)) :
    Anamnesis.compare (conjLocal U V W ρ) = conjDatum U V W (Anamnesis.compare ρ) :=
  compare_conjLocal U V W ρ

example (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (d : Datum ιA ιB ιC) :
    recover (conjDatum U V W d) = conjLocal U V W (recover d) :=
  recover_conjDatum U V W d

example (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (ρ : Density (ιA × ιB × ιC)) :
    Markov (conjLocal U V W ρ) ↔ Markov ρ :=
  markov_conjLocal_iff U V W ρ

example (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (ρ : Density (ιA × ιB × ιC)) :
    cmi (conjLocal U V W ρ) = cmi ρ :=
  cmi_conjLocal U V W ρ

example (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (d : Datum ιA ιB ιC) :
    Completion d ≃ Completion (conjDatum U V W d) :=
  completionCongr U V W d

/-- Relabelling transport. -/
example {ιA' ιB' ιC' : Type} [Fintype ιA'] [DecidableEq ιA'] [Fintype ιB'] [DecidableEq ιB']
    [Fintype ιC'] [DecidableEq ιC'] (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC')
    (d : Datum ιA ιB ιC) :
    recover (reindexDatum eA eB eC d) = reindexLocal eA eB eC (recover d) :=
  recover_reindexDatum eA eB eC d

/-- The Bell calibration: a lawful datum with an empty ordinary completion fiber. -/
noncomputable example : Datum (Fin 2) (Fin 2) (Fin 2) := Models.bellDatum

example : IsEmpty (Completion Models.bellDatum) := Models.bell_completion_isEmpty

/-- Amalgam's fiber identification, the interface behind `completion_equiv`. -/
example {G L R B : Type} {p : L → B} {q : R → B} (f : G → L) (g : G → R)
    (h : ∀ x, p (f x) = q (g x)) (c : Function.Pullback p q) :
    {x // Function.Pullback.lift f g h x = c} ≃ {x // f x = c.fst ∧ g x = c.snd} :=
  Function.Pullback.fiberLiftEquiv c

end Merismos.Recon
