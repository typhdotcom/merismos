module

public import Amalgam.Core.Comparison
public import Anamnesis.Bridge
public import Anamnesis.Comparison
public import Anamnesis.Completion
public import Anamnesis.Extension
public import Anamnesis.Marginal
public import Anamnesis.Models.Bell
public import Anamnesis.Models.Cat
public import Anamnesis.Recovery
public import Anamnesis.State
public import Anamnesis.Transport.Reindex
public import Anamnesis.Transport.Unitary

/-!
# Reconnaissance of the pinned Anamnesis

Each `example` restates an Anamnesis interface that the physical bridge
consumes, at the generality the bridge needs. Compilation is evidence
that the pinned revision exports these declarations in this form. `Anamnesis.Status` is not
imported.
-/

@[expose] public section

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

section TransportLimits

/-! The imported transport APIs at their real types: square unitaries on one index type, and
index equivalences inside each fixed role. The rectangular and role-permuting cases are
proved in Merismos. -/

/-- Conjugation of a density is by a square unitary on the same index type. -/
example {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix.unitaryGroup ι ℂ) (ρ : Density ι) :
    (conjDensity U ρ).val = (U : Matrix ι ι ℂ) * ρ.val * star (U : Matrix ι ι ℂ) :=
  conjDensity_val U ρ

/-- Relabelling of a density is along an equivalence of index types. -/
example {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (ρ : Density ι) : (reindexDensity e ρ).val = Matrix.reindex e e ρ.val :=
  reindexDensity_val e ρ

/-- The local unitary of three roles is the Kronecker triple on `ιA × (ιB × ιC)`. -/
example (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) : Matrix.unitaryGroup (ιA × ιB × ιC) ℂ :=
  localUnitary U V W

/-- `Theta` transforms covariantly under local unitaries. -/
example (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (d : Datum ιA ιB ιC) :
    Theta (conjDatum U V W d)
      = (localUnitary U V W : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ) * Theta d
        * star (localUnitary U V W : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ) :=
  Theta_conjDatum U V W d

/-- Relabelling inside each role: the equivalences are `ιA ≃ ιA'`, `ιB ≃ ιB'`, `ιC ≃ ιC'`;
roles are not permuted. -/
example {ιA' ιB' ιC' : Type} [Fintype ιA'] [DecidableEq ιA'] [Fintype ιB'] [DecidableEq ιB']
    [Fintype ιC'] [DecidableEq ιC'] (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC')
    (ρ : Density (ιA × ιB × ιC)) : Density (ιA' × ιB' × ιC') :=
  reindexLocal eA eB eC ρ

example {ιA' ιB' ιC' : Type} [Fintype ιA'] [DecidableEq ιA'] [Fintype ιB'] [DecidableEq ιB']
    [Fintype ιC'] [DecidableEq ιC'] (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC')
    (d : Datum ιA ιB ιC) :
    Theta (reindexDatum eA eB eC d)
      = Matrix.reindex (localEquiv eA eB eC) (localEquiv eA eB eC) (Theta d) :=
  Theta_reindexDatum eA eB eC d

example {ιA' ιB' ιC' : Type} [Fintype ιA'] [DecidableEq ιA'] [Fintype ιB'] [DecidableEq ιB']
    [Fintype ιC'] [DecidableEq ιC'] (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC')
    (ρ : Density (ιA × ιB × ιC)) :
    Markov (reindexLocal eA eB eC ρ) ↔ Markov ρ :=
  markov_reindexLocal_iff eA eB eC ρ

example {ιA' ιB' ιC' : Type} [Fintype ιA'] [DecidableEq ιA'] [Fintype ιB'] [DecidableEq ιB']
    [Fintype ιC'] [DecidableEq ιC'] (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC')
    (ρ : Density (ιA × ιB × ιC)) :
    cmi (reindexLocal eA eB eC ρ) = cmi ρ :=
  cmi_reindexLocal eA eB eC ρ

/-- An `AB` observable acts on right-associated coordinates as `extC X`, the Kronecker
extension carried from `(ιA × ιB) × ιC` to `ιA × (ιB × ιC)` by the associator. -/
example (X : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    extC (ιC := ιC) X =
      Matrix.reindex (Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC)
        (X ⊗ₖ (1 : Matrix ιC ιC ℂ)) :=
  rfl

example (X : Matrix (ιA × ιB) (ιA × ιB) ℂ) (a a' : ιA) (b b' : ιB) (c c' : ιC) :
    extC X (a, b, c) (a', b', c') = if c = c' then X (a, b) (a', b') else 0 :=
  extC_apply X a a' b b' c c'

/-- Per-factor profile matching on `Π i : Fin 3, κ i`, read through any `triple`
with `triple κ x = (x 0, (x 1, x 2))`, is `localEquiv` of the three factor equivalences. -/
example (triple : ∀ κ : Fin 3 → Type, (∀ i, κ i) ≃ κ 0 × (κ 1 × κ 2))
    (htriple : ∀ (κ : Fin 3 → Type) (x : ∀ i, κ i), triple κ x = (x 0, (x 1, x 2)))
    {κ κ' : Fin 3 → Type} (e : ∀ i, κ i ≃ κ' i) (x : ∀ i, κ i) :
    triple κ' (Equiv.piCongrRight e x) = localEquiv (e 0) (e 1) (e 2) (triple κ x) := by
  simp [htriple, localEquiv]

/-- Normality and entropy are invariant under square unitary conjugation and relabelling. -/
example {ι : Type} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℂ}
    (hK : K ∈ Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    IsStarNormal (K * A * star K) ↔ IsStarNormal A :=
  isStarNormal_conj_iff hK A

example {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix.unitaryGroup ι ℂ) (ρ : Density ι) :
    vonNeumannEntropy (conjDensity U ρ) = vonNeumannEntropy ρ :=
  vonNeumannEntropy_conjDensity U ρ

example {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (ρ : Density ι) : vonNeumannEntropy (reindexDensity e ρ) = vonNeumannEntropy ρ :=
  vonNeumannEntropy_reindexDensity e ρ

/-- Amalgam's fiber transport along a coherent equivalence of squares, with its underlying-state
law; the interface behind the planned `completionEquiv`. -/
example {G L R B G' L' R' B' : Type} {p : L → B} {q : R → B} {p' : L' → B'} {q' : R' → B'}
    {f : G → L} {g : G → R} {h : ∀ x, p (f x) = q (g x)}
    {f' : G' → L'} {g' : G' → R'} {h' : ∀ x, p' (f' x) = q' (g' x)}
    (eL : L ≃ L') (eR : R ≃ R') (eB : B ≃ B')
    (hp : ∀ l, p' (eL l) = eB (p l)) (hq : ∀ r, q' (eR r) = eB (q r))
    (eG : G ≃ G') (hf : ∀ x, f' (eG x) = eL (f x)) (hg : ∀ x, g' (eG x) = eR (g x))
    (c : Function.Pullback p q) :
    {x // Function.Pullback.lift f g h x = c} ≃
      {x' // Function.Pullback.lift f' g' h' x' = Function.Pullback.congr eL eR eB hp hq c} :=
  Function.Pullback.fiberLiftCongr (h' := h') eL eR eB hp hq eG hf hg c

example {G L R B G' L' R' B' : Type} {p : L → B} {q : R → B} {p' : L' → B'} {q' : R' → B'}
    {f : G → L} {g : G → R} {h : ∀ x, p (f x) = q (g x)}
    {f' : G' → L'} {g' : G' → R'} {h' : ∀ x, p' (f' x) = q' (g' x)}
    (eL : L ≃ L') (eR : R ≃ R') (eB : B ≃ B')
    (hp : ∀ l, p' (eL l) = eB (p l)) (hq : ∀ r, q' (eR r) = eB (q r))
    (eG : G ≃ G') (hf : ∀ x, f' (eG x) = eL (f x)) (hg : ∀ x, g' (eG x) = eR (g x))
    (c : Function.Pullback p q) (x : {x // Function.Pullback.lift f g h x = c}) :
    (Function.Pullback.fiberLiftCongr (h' := h') eL eR eB hp hq eG hf hg c x : G') = eG x :=
  Function.Pullback.fiberLiftCongr_apply_coe eL eR eB hp hq eG hf hg c x

end TransportLimits

/-- The cat family on `Bool` indices: at `p = 1/2` it is GHZ, with `cmi = log 2`. -/
example : cmi Anamnesis.Models.ghzState = Real.log 2 ∧ ¬ Markov Anamnesis.Models.ghzState :=
  ⟨Anamnesis.Models.cmi_ghzState, Anamnesis.Models.not_markov_ghzState⟩

end Merismos.Recon
