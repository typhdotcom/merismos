module

public import Merismos.Bridge.Coordinates
public import Merismos.Bridge.State

/-!
# Observation data and their density representatives

For a family `a : Family (Fin 3) n` with roles `A, B, C`, an observation datum is a pair of
states on the embedded algebras `a_AB = a_A ⊔ a_B` and `a_BC = a_B ⊔ a_C` whose restrictions to
`a_B` agree: `ObsDatum a` is the pullback of the two restrictions. Its states are arbitrary
lawful functionals; no global completion is assumed. `compareObs a ρ` restricts the global
state `X ↦ Tr (ρ X)`, and `ObsCompletion a d` is its actual fiber.

A realization `r` identifies each role algebra with a full matrix algebra on the local factors,
so each state has a unique density representative (`Realization.repAB`, `repBC`, `repB`) with
the local trace formula. Restriction to `a_B` becomes the partial trace, and agreement of
restricted functionals is exactly Anamnesis's overlap equation (`restrict_eq_iff_overlap`).
This gives `obsDatumEquiv r : ObsDatum a ≃ Anamnesis.Datum`. The representatives of a
restricted global state are the actual marginals of `F_tri ρ F_tri*`
(`obsDatumEquiv_compareObs`), so the completion fibers correspond (`completionEquiv`).
-/

@[expose] public section

namespace Merismos

open Matrix Anamnesis

open scoped Kronecker

variable {n : Type} [Fintype n] [DecidableEq n]

/-! ### Restriction -/

namespace State

/-- Restriction along an inclusion of embedded algebras. -/
def restrict {A B : Alg n} (h : A ≤ B) : State B → State A :=
  comap (StarSubalgebra.inclusion h)

/-- Restriction of a state on `End(H)` to an embedded algebra. -/
def restrictTo (A : Alg n) : State (Matrix n n ℂ) → State A :=
  comap A.subtype

@[simp]
theorem restrict_apply {A B : Alg n} (h : A ≤ B) (ω : State B) (X : A) :
    restrict h ω X = ω (StarSubalgebra.inclusion h X) := rfl

@[simp]
theorem restrictTo_apply (A : Alg n) (ω : State (Matrix n n ℂ)) (X : A) :
    restrictTo A ω X = ω X := rfl

theorem restrict_restrict {A B C : Alg n} (h₁ : A ≤ B) (h₂ : B ≤ C) (ω : State C) :
    restrict h₁ (restrict h₂ ω) = restrict (h₁.trans h₂) ω := ext fun _ => rfl

theorem restrict_restrictTo {A B : Alg n} (h : A ≤ B) (ω : State (Matrix n n ℂ)) :
    restrict h (restrictTo B ω) = restrictTo A ω := ext fun _ => rfl

end State

/-! ### The observation datum -/

variable {a : Family (Fin 3) n}

/-- Compatible states on `a_AB` and `a_BC`: the pullback of the two restrictions to `a_B`. -/
abbrev ObsDatum (a : Family (Fin 3) n) : Type :=
  Function.Pullback (State.restrict a.roleB_le_roleAB : State a.roleAB → State (a 1))
    (State.restrict a.roleB_le_roleBC : State a.roleBC → State (a 1))

/-- The comparison: restrict the global state `X ↦ Tr (ρ X)` to both observed roles. -/
def compareObs (a : Family (Fin 3) n) : Density n → ObsDatum a :=
  Function.Pullback.lift (fun ρ => State.restrictTo a.roleAB (State.ofDensity ρ))
    (fun ρ => State.restrictTo a.roleBC (State.ofDensity ρ)) fun _ => State.ext fun _ => rfl

theorem compareObs_fst (ρ : Density n) :
    (compareObs a ρ).fst = State.restrictTo a.roleAB (State.ofDensity ρ) := rfl

theorem compareObs_snd (ρ : Density n) :
    (compareObs a ρ).snd = State.restrictTo a.roleBC (State.ofDensity ρ) := rfl

/-- The ordinary completion fiber of an observation datum. -/
abbrev ObsCompletion (a : Family (Fin 3) n) (d : ObsDatum a) : Type :=
  {ρ : Density n // compareObs a ρ = d}

/-! ### Density representatives in a realization -/

section Representatives

variable (r : Realization a)

/-- The density of a state on `a_AB`, on `K_A ⊗ K_B`. -/
noncomputable def Realization.repAB : State a.roleAB ≃ Density (r.κ 0 × r.κ 1) :=
  (State.congr r.roleAB).trans State.densityEquiv

/-- The density of a state on `a_BC`, on `K_B ⊗ K_C`. -/
noncomputable def Realization.repBC : State a.roleBC ≃ Density (r.κ 1 × r.κ 2) :=
  (State.congr r.roleBC).trans State.densityEquiv

/-- The density of a state on `a_B`, on `K_B`. -/
noncomputable def Realization.repB : State (a 1) ≃ Density (r.κ 1) :=
  (State.congr r.roleB).trans State.densityEquiv

/-- The local trace formula on `AB`: `ω (F* (extC X) F) = Tr (ρ_AB X)`. -/
theorem Realization.repAB_trace (ω : State a.roleAB) (X : Matrix (r.κ 0 × r.κ 1) _ ℂ) :
    ω (r.roleAB X) = ((r.repAB ω).val * X).trace :=
  State.apply_eq_trace_density (State.congr r.roleAB ω) X

theorem Realization.repBC_trace (ω : State a.roleBC) (Y : Matrix (r.κ 1 × r.κ 2) _ ℂ) :
    ω (r.roleBC Y) = ((r.repBC ω).val * Y).trace :=
  State.apply_eq_trace_density (State.congr r.roleBC ω) Y

theorem Realization.repB_trace (ω : State (a 1)) (Z : Matrix (r.κ 1) (r.κ 1) ℂ) :
    ω (r.roleB Z) = ((r.repB ω).val * Z).trace :=
  State.apply_eq_trace_density (State.congr r.roleB ω) Z

/-- Uniqueness of the `AB` representative. -/
theorem Realization.repAB_eq_iff (ω : State a.roleAB) (σ : Density (r.κ 0 × r.κ 1)) :
    r.repAB ω = σ ↔ ∀ X, ω (r.roleAB X) = (σ.val * X).trace :=
  ⟨fun h X => h ▸ r.repAB_trace ω X, fun h => State.density_eq_of_trace _ σ h⟩

theorem Realization.repBC_eq_iff (ω : State a.roleBC) (τ : Density (r.κ 1 × r.κ 2)) :
    r.repBC ω = τ ↔ ∀ Y, ω (r.roleBC Y) = (τ.val * Y).trace :=
  ⟨fun h Y => h ▸ r.repBC_trace ω Y, fun h => State.density_eq_of_trace _ τ h⟩

theorem Realization.repB_eq_iff (ω : State (a 1)) (γ : Density (r.κ 1)) :
    r.repB ω = γ ↔ ∀ Z, ω (r.roleB Z) = (γ.val * Z).trace :=
  ⟨fun h Z => h ▸ r.repB_trace ω Z, fun h => State.density_eq_of_trace _ γ h⟩

/-- The inverse of a representative is the trace functional. -/
theorem Realization.repAB_symm_apply (σ : Density (r.κ 0 × r.κ 1)) (X : Matrix _ _ ℂ) :
    r.repAB.symm σ (r.roleAB X) = (σ.val * X).trace := by
  rw [r.repAB_trace, Equiv.apply_symm_apply]

theorem Realization.repBC_symm_apply (τ : Density (r.κ 1 × r.κ 2)) (Y : Matrix _ _ ℂ) :
    r.repBC.symm τ (r.roleBC Y) = (τ.val * Y).trace := by
  rw [r.repBC_trace, Equiv.apply_symm_apply]

theorem Realization.roleAB_one_kronecker (Z : Matrix (r.κ 1) (r.κ 1) ℂ) :
    r.roleAB ((1 : Matrix (r.κ 0) (r.κ 0) ℂ) ⊗ₖ Z) =
      StarSubalgebra.inclusion a.roleB_le_roleAB (r.roleB Z) :=
  Subtype.ext (by rw [r.roleAB_apply, ← extB_eq_extC]; rfl)

theorem Realization.roleBC_kronecker_one (Z : Matrix (r.κ 1) (r.κ 1) ℂ) :
    r.roleBC (Z ⊗ₖ (1 : Matrix (r.κ 2) (r.κ 2) ℂ)) =
      StarSubalgebra.inclusion a.roleB_le_roleBC (r.roleB Z) :=
  Subtype.ext rfl

/-- Restriction from `AB` to `B` is the left partial trace of representatives. -/
theorem Realization.repB_restrict_AB (ω : State a.roleAB) :
    r.repB (State.restrict a.roleB_le_roleAB ω) = traceLeftDensity (r.repAB ω) := by
  rw [r.repB_eq_iff]
  intro Z
  rw [State.restrict_apply, ← r.roleAB_one_kronecker, r.repAB_trace, traceLeftDensity_val,
    trace_traceLeft_mul]

/-- Restriction from `BC` to `B` is the right partial trace of representatives. -/
theorem Realization.repB_restrict_BC (ω : State a.roleBC) :
    r.repB (State.restrict a.roleB_le_roleBC ω) = traceRightDensity (r.repBC ω) := by
  rw [r.repB_eq_iff]
  intro Z
  rw [State.restrict_apply, ← r.roleBC_kronecker_one, r.repBC_trace, traceRightDensity_val,
    trace_traceRight_mul]

/-- **The overlap equation.** Two local states agree on `a_B` exactly when their representatives
satisfy Anamnesis's overlap equation. -/
theorem Realization.restrict_eq_iff_overlap (ω : State a.roleAB) (ω' : State a.roleBC) :
    State.restrict a.roleB_le_roleAB ω = State.restrict a.roleB_le_roleBC ω' ↔
      traceLeftDensity (r.repAB ω) = traceRightDensity (r.repBC ω') := by
  rw [← r.repB_restrict_AB, ← r.repB_restrict_BC, r.repB.injective.eq_iff]

/-- **The datum equivalence.** Forward components are the two density representatives, inverse
components the trace functionals. -/
noncomputable def Realization.obsDatumEquiv : ObsDatum a ≃ Datum (r.κ 0) (r.κ 1) (r.κ 2) :=
  Function.Pullback.congr r.repAB r.repBC r.repB (fun ω => (r.repB_restrict_AB ω).symm)
    (fun ω => (r.repB_restrict_BC ω).symm)

@[simp]
theorem Realization.obsDatumEquiv_sigma (d : ObsDatum a) :
    (r.obsDatumEquiv d).sigma = r.repAB d.fst := rfl

@[simp]
theorem Realization.obsDatumEquiv_tau (d : ObsDatum a) :
    (r.obsDatumEquiv d).tau = r.repBC d.snd := rfl

theorem Realization.obsDatumEquiv_symm_fst (e : Datum (r.κ 0) (r.κ 1) (r.κ 2)) :
    (r.obsDatumEquiv.symm e).fst = r.repAB.symm e.sigma := rfl

theorem Realization.obsDatumEquiv_symm_snd (e : Datum (r.κ 0) (r.κ 1) (r.κ 2)) :
    (r.obsDatumEquiv.symm e).snd = r.repBC.symm e.tau := rfl

/-- The inverse components are trace functionals on the local factors. -/
theorem Realization.obsDatumEquiv_symm_apply (e : Datum (r.κ 0) (r.κ 1) (r.κ 2))
    (X : Matrix (r.κ 0 × r.κ 1) _ ℂ) (Y : Matrix (r.κ 1 × r.κ 2) _ ℂ) :
    (r.obsDatumEquiv.symm e).fst (r.roleAB X) = (e.sigma.val * X).trace ∧
      (r.obsDatumEquiv.symm e).snd (r.roleBC Y) = (e.tau.val * Y).trace :=
  ⟨r.repAB_symm_apply _ X, r.repBC_symm_apply _ Y⟩

/-! ### The comparison square -/

omit [DecidableEq n] in
theorem trace_conj_swap {T : Type} [Fintype T] (ρ : Matrix n n ℂ) (F : Matrix T n ℂ)
    (E : Matrix T T ℂ) : (ρ * (Fᴴ * (E * F))).trace = (E * (F * (ρ * Fᴴ))).trace := by
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem Realization.repAB_compareObs (ρ : Density n) :
    r.repAB (compareObs a ρ).fst = marginalAB (r.coords ρ) := by
  rw [r.repAB_eq_iff]
  intro X
  rw [compareObs_fst, State.restrictTo_apply, r.roleAB_apply, State.ofDensity_apply,
    marginalAB_val, r.coords_val, Matrix.trace_mul_comm (traceC _), ← trace_extC_mul]
  simp only [Matrix.mul_assoc]
  exact trace_conj_swap _ _ _

theorem Realization.repBC_compareObs (ρ : Density n) :
    r.repBC (compareObs a ρ).snd = marginalBC (r.coords ρ) := by
  rw [r.repBC_eq_iff]
  intro Y
  rw [compareObs_snd, State.restrictTo_apply, r.roleBC_apply, State.ofDensity_apply,
    marginalBC_val, r.coords_val, Matrix.trace_mul_comm (traceA _), ← trace_extA_mul]
  simp only [Matrix.mul_assoc]
  exact trace_conj_swap _ _ _

/-- **The comparison square.** The representatives of a restricted global state are the actual
Anamnesis marginals of `F_tri ρ F_tri*`. -/
theorem Realization.obsDatumEquiv_compareObs (ρ : Density n) :
    r.obsDatumEquiv (compareObs a ρ) = Anamnesis.compare (r.coords ρ) :=
  Function.Pullback.ext (r.repAB_compareObs ρ) (r.repBC_compareObs ρ)

/-- The overlap representative of a restricted global state is the actual `B` marginal. -/
theorem Realization.repB_compareObs (ρ : Density n) :
    r.repB (State.restrictTo (a 1) (State.ofDensity ρ)) = marginalB (r.coords ρ) := by
  rw [← State.restrict_restrictTo a.roleB_le_roleAB, r.repB_restrict_AB]
  exact congrArg traceLeftDensity (r.repAB_compareObs ρ)

/-- The local trace formula for a global state: `Tr (ρ F* (X ⊗ 1_C) F) = Tr (ρ_AB X)`. -/
theorem Realization.trace_mul_roleAB (ρ : Density n) (X : Matrix (r.κ 0 × r.κ 1) _ ℂ) :
    (ρ.val * (r.roleAB X : Matrix n n ℂ)).trace = ((marginalAB (r.coords ρ)).val * X).trace := by
  rw [← r.repAB_compareObs]
  exact r.repAB_trace (compareObs a ρ).fst X

theorem Realization.trace_mul_roleBC (ρ : Density n) (Y : Matrix (r.κ 1 × r.κ 2) _ ℂ) :
    (ρ.val * (r.roleBC Y : Matrix n n ℂ)).trace = ((marginalBC (r.coords ρ)).val * Y).trace := by
  rw [← r.repBC_compareObs]
  exact r.repBC_trace (compareObs a ρ).snd Y

theorem Realization.trace_mul_roleB (ρ : Density n) (Z : Matrix (r.κ 1) (r.κ 1) ℂ) :
    (ρ.val * (r.roleB Z : Matrix n n ℂ)).trace = ((marginalB (r.coords ρ)).val * Z).trace := by
  rw [← r.repB_compareObs]
  exact r.repB_trace (State.restrictTo (a 1) (State.ofDensity ρ)) Z

/-- **The completion fibers correspond**, with `ρ ↦ F_tri ρ F_tri*` and its inverse on
underlying states. -/
noncomputable def Realization.completionEquiv (d : ObsDatum a) :
    ObsCompletion a d ≃ Completion (r.obsDatumEquiv d) :=
  Function.Pullback.fiberLiftCongr (h' := marginalB_eq) r.repAB r.repBC r.repB
    (fun ω => (r.repB_restrict_AB ω).symm) (fun ω => (r.repB_restrict_BC ω).symm) r.coords
    (fun ρ => (r.repAB_compareObs ρ).symm) (fun ρ => (r.repBC_compareObs ρ).symm) d

@[simp]
theorem Realization.completionEquiv_apply_coe (d : ObsDatum a) (ρ : ObsCompletion a d) :
    (r.completionEquiv d ρ).val = r.coords ρ.val := rfl

@[simp]
theorem Realization.completionEquiv_symm_apply_coe (d : ObsDatum a)
    (σ : Completion (r.obsDatumEquiv d)) :
    ((r.completionEquiv d).symm σ).val = r.coords.symm σ.val := rfl

end Representatives

end Merismos
