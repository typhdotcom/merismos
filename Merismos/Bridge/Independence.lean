module

public import Merismos.Bridge.Observation
public import Merismos.Family.Uniqueness

/-!
# Recovery and Markovness descend to the embedded family

In a realization `r`, with `d_r = r.obsDatumEquiv d`,

* `r.theta d = F_tri* Θ(d_r) F_tri`,
* `r.recover d = F_tri* recover(d_r) F_tri`,
* `r.Markov ρ = Markov (F_tri ρ F_tri*)` and `r.cmi ρ = cmi (F_tri ρ F_tri*)`,

using Anamnesis's actual `Theta`, `recover`, operational `Markov` and `cmi`. Two realizations of
the same family differ by a relabelling inside each factor and a tensor product of local
unitaries (uniqueness after profile matching). In right-associated coordinates these are
`localEquiv` and `localUnitary`, under which the datum transforms by `reindexDatum` and
`conjDatum` and the coordinates by `reindexLocal` and `conjLocal` (`change_obsDatumEquiv`,
`change_coords`). Anamnesis's transport laws then make all four quantities independent
of the realization, for every datum and without normality. The family-level `thetaFor`,
`recoverFor`, `MarkovFor` and `cmiFor` use a chosen realization and agree with every one.
-/

@[expose] public section

namespace Merismos

open Matrix Anamnesis

open scoped Kronecker

variable {n : Type} [Fintype n] [DecidableEq n] {a : Family (Fin 3) n}

/-! ### Realization-level operations -/

namespace Realization

variable (r : Realization a)

/-- `F_tri* Θ(d_r) F_tri`. -/
noncomputable def theta (d : ObsDatum a) : Matrix n n ℂ :=
  r.Ftriᴴ * Theta (r.obsDatumEquiv d) * r.Ftri

/-- `F_tri* recover(d_r) F_tri`, a lawful ambient density. -/
noncomputable def recover (d : ObsDatum a) : Density n :=
  r.coords.symm (Anamnesis.recover (r.obsDatumEquiv d))

/-- Operational Markovness in the coordinates of `r`. -/
def Markov (ρ : Density n) : Prop :=
  Anamnesis.Markov (r.coords ρ)

/-- Conditional mutual information in the coordinates of `r`. -/
noncomputable def cmi (ρ : Density n) : ℝ :=
  Anamnesis.cmi (r.coords ρ)

theorem coords_recover (d : ObsDatum a) :
    r.coords (r.recover d) = Anamnesis.recover (r.obsDatumEquiv d) :=
  Equiv.apply_symm_apply _ _

end Realization

/-! ### Transport lemmas for changes of realization -/

section Transport

variable (r₁ r₂ : Realization a)

theorem repAB_eq_of_roleAB (g : Matrix (r₂.κ 0 × r₂.κ 1) (r₂.κ 0 × r₂.κ 1) ℂ →
      Matrix (r₁.κ 0 × r₁.κ 1) (r₁.κ 0 × r₁.κ 1) ℂ)
    (hg : ∀ X, r₂.roleAB X = r₁.roleAB (g X)) (ω : State a.roleAB) (σ : Density _)
    (hσ : ∀ X, ((r₁.repAB ω).val * g X).trace = (σ.val * X).trace) : r₂.repAB ω = σ :=
  (r₂.repAB_eq_iff ω σ).2 fun X => by rw [hg, r₁.repAB_trace, hσ]

theorem repBC_eq_of_roleBC (g : Matrix (r₂.κ 1 × r₂.κ 2) (r₂.κ 1 × r₂.κ 2) ℂ →
      Matrix (r₁.κ 1 × r₁.κ 2) (r₁.κ 1 × r₁.κ 2) ℂ)
    (hg : ∀ Y, r₂.roleBC Y = r₁.roleBC (g Y)) (ω : State a.roleBC) (τ : Density _)
    (hτ : ∀ Y, ((r₁.repBC ω).val * g Y).trace = (τ.val * Y).trace) : r₂.repBC ω = τ :=
  (r₂.repBC_eq_iff ω τ).2 fun Y => by rw [hg, r₁.repBC_trace, hτ]

end Transport

section LocalUnitary

variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C]
  [DecidableEq C]

theorem conjTranspose_localUnitary_mul_extC (U : unitaryGroup A ℂ) (V : unitaryGroup B ℂ)
    (W : unitaryGroup C ℂ) (X : Matrix (A × B) (A × B) ℂ) :
    (localUnitary U V W : Matrix (A × B × C) (A × B × C) ℂ)ᴴ * extC X *
        (localUnitary U V W : Matrix (A × B × C) (A × B × C) ℂ) =
      extC (((U : Matrix A A ℂ) ⊗ₖ (V : Matrix B B ℂ))ᴴ * X * ((U : Matrix A A ℂ) ⊗ₖ V)) := by
  have h := conj_extC (U := star (U : Matrix A A ℂ)) (V := star (V : Matrix B B ℂ))
    (W := star (W : Matrix C C ℂ)) (star W).2 X
  simp only [star_kronecker, star_star] at h
  rw [localUnitary_coe, ← star_eq_conjTranspose, ← star_eq_conjTranspose]
  simp only [star_kronecker]
  exact h

theorem conjTranspose_localUnitary_mul_extA (U : unitaryGroup A ℂ) (V : unitaryGroup B ℂ)
    (W : unitaryGroup C ℂ) (Y : Matrix (B × C) (B × C) ℂ) :
    (localUnitary U V W : Matrix (A × B × C) (A × B × C) ℂ)ᴴ * extA Y *
        (localUnitary U V W : Matrix (A × B × C) (A × B × C) ℂ) =
      extA (((V : Matrix B B ℂ) ⊗ₖ (W : Matrix C C ℂ))ᴴ * Y * ((V : Matrix B B ℂ) ⊗ₖ W)) := by
  rw [localUnitary_coe, conjTranspose_kronecker, extA, extA, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.mul_one, ← star_eq_conjTranspose (U : Matrix A A ℂ),
    Unitary.star_mul_self_of_mem U.2]

theorem conjTranspose_localUnitary_mul_extB (U : unitaryGroup A ℂ) (V : unitaryGroup B ℂ)
    (W : unitaryGroup C ℂ) (Z : Matrix B B ℂ) :
    (localUnitary U V W : Matrix (A × B × C) (A × B × C) ℂ)ᴴ * extB Z *
        (localUnitary U V W : Matrix (A × B × C) (A × B × C) ℂ) =
      extB ((V : Matrix B B ℂ)ᴴ * Z * (V : Matrix B B ℂ)) := by
  rw [extB_eq_extA, conjTranspose_localUnitary_mul_extA, conjTranspose_kronecker,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
    ← star_eq_conjTranspose (W : Matrix C C ℂ), Unitary.star_mul_self_of_mem W.2]
  rfl

end LocalUnitary

section Generic

variable (r r' : Realization a)

theorem conjTranspose_mul_mul_mul {k l m' : Type} [Fintype k] [Fintype l] [Fintype m']
    (K : Matrix l k ℂ) (F : Matrix k m' ℂ) (E : Matrix l l ℂ) :
    (K * F)ᴴ * E * (K * F) = Fᴴ * (Kᴴ * E * K) * F := by
  simp only [conjTranspose_mul, Matrix.mul_assoc]

theorem trace_mul_conjTranspose_mul {k l : Type} [Fintype k] [Fintype l] (σ : Matrix k k ℂ)
    (K : Matrix l k ℂ) (X : Matrix l l ℂ) :
    (σ * (Kᴴ * X * K)).trace = (K * σ * Kᴴ * X).trace := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]

variable {r r'} (K : UnitaryMap (r'.κ 0 × (r'.κ 1 × r'.κ 2)) (r.κ 0 × (r.κ 1 × r.κ 2)))
  (hF : r'.Ftri = K.val * r.Ftri)
include hF

theorem coords_val_of_Ftri (ρ : Density n) :
    (r'.coords ρ).val = K.val * (r.coords ρ).val * K.valᴴ := by
  rw [r'.coords_val, r.coords_val, hF, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem theta_eq_of_Ftri (d : ObsDatum a)
    (hΘ : Theta (r'.obsDatumEquiv d) = K.val * Theta (r.obsDatumEquiv d) * K.valᴴ) :
    r'.theta d = r.theta d := by
  rw [Realization.theta, Realization.theta, hΘ, hF, conjTranspose_mul_mul_mul,
    conj_symm_conj K.star_mul_self]

theorem recover_eq_of_Ftri (d : ObsDatum a)
    (hrec : (Anamnesis.recover (r'.obsDatumEquiv d)).val =
      K.val * (Anamnesis.recover (r.obsDatumEquiv d)).val * K.valᴴ) :
    r'.recover d = r.recover d := by
  refine Density.ext ?_
  rw [Realization.recover, Realization.recover, r'.coords_symm_val, r.coords_symm_val, hrec,
    hF, conjTranspose_mul_mul_mul, conj_symm_conj K.star_mul_self]

end Generic

theorem UnitaryMap.ofEquiv_comp_ofEquiv {p q s : Type} [Fintype p] [DecidableEq p] [Fintype q]
    [DecidableEq q] [Fintype s] [DecidableEq s] (e₁ : p ≃ q) (e₂ : q ≃ s) :
    (UnitaryMap.ofEquiv e₂).comp (UnitaryMap.ofEquiv e₁) = UnitaryMap.ofEquiv (e₁.trans e₂) := by
  ext x y
  simp [UnitaryMap.comp_val, UnitaryMap.ofEquiv, Matrix.one_apply, Equiv.symm_apply_eq]

theorem UnitaryMap.ofEquiv_refl {p : Type} [Fintype p] [DecidableEq p] :
    UnitaryMap.ofEquiv (Equiv.refl p) = UnitaryMap.id p := by
  ext x y
  simp [UnitaryMap.ofEquiv]

theorem extC_submatrix_localEquiv {A B C A' B' C' : Type} [DecidableEq C] [DecidableEq C']
    (eA : A ≃ A') (eB : B ≃ B') (eC : C ≃ C') (X : Matrix (A' × B') (A' × B') ℂ) :
    (extC (ιC := C') X).submatrix (localEquiv eA eB eC) (localEquiv eA eB eC) =
      extC (X.submatrix (eA.prodCongr eB) (eA.prodCongr eB)) := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp [extC_apply, localEquiv]

theorem extA_submatrix_localEquiv {A B C A' B' C' : Type} [DecidableEq A] [DecidableEq A']
    (eA : A ≃ A') (eB : B ≃ B') (eC : C ≃ C') (Y : Matrix (B' × C') (B' × C') ℂ) :
    (extA (ιA := A') Y).submatrix (localEquiv eA eB eC) (localEquiv eA eB eC) =
      extA (Y.submatrix (eB.prodCongr eC) (eB.prodCongr eC)) := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp [extA_apply, localEquiv]

theorem trace_mul_submatrix {k l : Type} [Fintype k] [Fintype l] (σ : Matrix k k ℂ) (e : k ≃ l)
    (X : Matrix l l ℂ) : (σ * X.submatrix e e).trace = (σ.submatrix e.symm e.symm * X).trace := by
  rw [← trace_submatrix_equiv (σ.submatrix e.symm e.symm * X) e, ← submatrix_mul_equiv _ _ _ e]
  simp

section Change

variable {r r' : Realization a} (f : ∀ i, r.κ i ≃ r'.κ i) (u : ∀ i, unitaryGroup (r.κ i) ℂ)

/-- The change of right-associated coordinates: `localEquiv f` after `localUnitary u`. -/
def changeMap : UnitaryMap (r'.κ 0 × (r'.κ 1 × r'.κ 2)) (r.κ 0 × (r.κ 1 × r.κ 2)) :=
  (UnitaryMap.ofEquiv (localEquiv (f 0) (f 1) (f 2))).comp
    (UnitaryMap.ofUnitary (localUnitary (u 0) (u 1) (u 2)))

theorem changeMap_conj (M : Matrix (r.κ 0 × (r.κ 1 × r.κ 2)) (r.κ 0 × (r.κ 1 × r.κ 2)) ℂ) :
    (changeMap f u).val * M * (changeMap f u).valᴴ =
      Matrix.reindex (localEquiv (f 0) (f 1) (f 2)) (localEquiv (f 0) (f 1) (f 2))
        ((localUnitary (u 0) (u 1) (u 2) : Matrix _ _ ℂ) * M *
          star (localUnitary (u 0) (u 1) (u 2) : Matrix _ _ ℂ)) := by
  have key : ∀ (P : Matrix (r'.κ 0 × (r'.κ 1 × r'.κ 2)) (r.κ 0 × (r.κ 1 × r.κ 2)) ℂ)
      (L : Matrix (r.κ 0 × (r.κ 1 × r.κ 2)) (r.κ 0 × (r.κ 1 × r.κ 2)) ℂ),
      P * L * M * (Lᴴ * Pᴴ) = P * (L * M * Lᴴ) * Pᴴ := fun P L => by
    simp only [Matrix.mul_assoc]
  rw [changeMap, UnitaryMap.comp_val, conjTranspose_mul, key, UnitaryMap.ofEquiv_conj,
    Matrix.reindex_apply, star_eq_conjTranspose]
  rfl

variable (hf : r'.F = (UnitaryMap.ofEquiv (Equiv.piCongrRight f)).val *
  ((tensorUnitary u : Matrix (∀ i, r.κ i) (∀ i, r.κ i) ℂ) * r.F))
include hf

/-- A change of realization is `localEquiv ∘ localUnitary` in right-associated coordinates. -/
theorem change_Ftri : r'.Ftri = (changeMap f u).val * r.Ftri := by
  have hP := UnitaryMap.ofEquiv_conj (triple r.κ) (tensorUnitary u : Matrix _ _ ℂ)
  rw [tensorUnitary_apply, tensorMatrix_triple] at hP
  have hPT : (UnitaryMap.ofEquiv (triple r.κ)).val * (tensorUnitary u : Matrix _ _ ℂ) =
      (localUnitary (u 0) (u 1) (u 2) : Matrix _ _ ℂ) * (UnitaryMap.ofEquiv (triple r.κ)).val := by
    rw [localUnitary_coe, tensorUnitary_apply, ← hP, Matrix.mul_assoc _ _ (UnitaryMap.ofEquiv _).val,
      (UnitaryMap.ofEquiv (triple r.κ)).star_mul_self, Matrix.mul_one]
  have he : (Equiv.piCongrRight f).trans (triple r'.κ) =
      (triple r.κ).trans (localEquiv (f 0) (f 1) (f 2)) := by
    ext x <;> rfl
  show (UnitaryMap.ofEquiv (triple r'.κ)).val * r'.F =
    (changeMap f u).val * ((UnitaryMap.ofEquiv (triple r.κ)).val * r.F)
  rw [hf, ← Matrix.mul_assoc, ← UnitaryMap.comp_val, UnitaryMap.ofEquiv_comp_ofEquiv, he,
    ← UnitaryMap.ofEquiv_comp_ofEquiv, UnitaryMap.comp_val, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ _ r.F, hPT, changeMap, UnitaryMap.comp_val]
  simp only [Matrix.mul_assoc]
  rfl

theorem change_obsDatumEquiv (d : ObsDatum a) :
    r'.obsDatumEquiv d =
      reindexDatum (f 0) (f 1) (f 2) (conjDatum (u 0) (u 1) (u 2) (r.obsDatumEquiv d)) := by
  have hF := change_Ftri f u hf
  refine Function.Pullback.ext ?_ ?_
  · refine repAB_eq_of_roleAB r r' (fun X =>
      (((u 0 : Matrix _ _ ℂ) ⊗ₖ (u 1 : Matrix _ _ ℂ))ᴴ *
        X.submatrix ((f 0).prodCongr (f 1)) ((f 0).prodCongr (f 1)) *
        ((u 0 : Matrix _ _ ℂ) ⊗ₖ (u 1 : Matrix _ _ ℂ)))) (fun X => Subtype.ext ?_) _ _
      fun X => ?_
    · rw [Realization.roleAB_apply, Realization.roleAB_apply, hF, conjTranspose_mul_mul_mul,
        changeMap, UnitaryMap.comp_val, conjTranspose_mul_mul_mul, UnitaryMap.ofEquiv_conj_symm,
        extC_submatrix_localEquiv]
      exact congrArg (fun M => r.Ftriᴴ * M * r.Ftri)
        (conjTranspose_localUnitary_mul_extC (u 0) (u 1) (u 2) _)
    · rw [trace_mul_conjTranspose_mul, trace_mul_submatrix]
      rfl
  · refine repBC_eq_of_roleBC r r' (fun Y =>
      (((u 1 : Matrix _ _ ℂ) ⊗ₖ (u 2 : Matrix _ _ ℂ))ᴴ *
        Y.submatrix ((f 1).prodCongr (f 2)) ((f 1).prodCongr (f 2)) *
        ((u 1 : Matrix _ _ ℂ) ⊗ₖ (u 2 : Matrix _ _ ℂ)))) (fun Y => Subtype.ext ?_) _ _
      fun Y => ?_
    · rw [Realization.roleBC_apply, Realization.roleBC_apply, hF, conjTranspose_mul_mul_mul,
        changeMap, UnitaryMap.comp_val, conjTranspose_mul_mul_mul, UnitaryMap.ofEquiv_conj_symm,
        extA_submatrix_localEquiv]
      exact congrArg (fun M => r.Ftriᴴ * M * r.Ftri)
        (conjTranspose_localUnitary_mul_extA (u 0) (u 1) (u 2) _)
    · rw [trace_mul_conjTranspose_mul, trace_mul_submatrix]
      rfl

theorem change_coords (ρ : Density n) :
    r'.coords ρ = reindexLocal (f 0) (f 1) (f 2) (conjLocal (u 0) (u 1) (u 2) (r.coords ρ)) :=
  Density.ext ((coords_val_of_Ftri _ (change_Ftri f u hf) ρ).trans (by
    rw [changeMap_conj, reindexLocal_val, conjLocal_val]
    rfl))

theorem change_theta (d : ObsDatum a) : r'.theta d = r.theta d :=
  theta_eq_of_Ftri _ (change_Ftri f u hf) d (by
    rw [change_obsDatumEquiv f u hf, Theta_reindexDatum, Theta_conjDatum, changeMap_conj])

theorem change_recover (d : ObsDatum a) : r'.recover d = r.recover d :=
  recover_eq_of_Ftri _ (change_Ftri f u hf) d (by
    rw [change_obsDatumEquiv f u hf, recover_reindexDatum, recover_conjDatum, reindexLocal_val,
      conjLocal_val, changeMap_conj]
    rfl)

theorem change_markov_iff (ρ : Density n) : r'.Markov ρ ↔ r.Markov ρ := by
  rw [Realization.Markov, Realization.Markov, change_coords f u hf, markov_reindexLocal_iff,
    markov_conjLocal_iff]

theorem change_cmi (ρ : Density n) : r'.cmi ρ = r.cmi ρ := by
  rw [Realization.cmi, Realization.cmi, change_coords f u hf, cmi_reindexLocal, cmi_conjLocal]

end Change

/-- **Any two realizations differ by a change of coordinates**: a relabelling inside each factor
after a tensor product of local unitaries. -/
theorem Realization.exists_change (r r' : Realization a) :
    ∃ (f : ∀ i, r.κ i ≃ r'.κ i) (u : ∀ i, unitaryGroup (r.κ i) ℂ),
      r'.F = (UnitaryMap.ofEquiv (Equiv.piCongrRight f)).val *
        ((tensorUnitary u : Matrix (∀ i, r.κ i) (∀ i, r.κ i) ℂ) * r.F) := by
  have hc : ∀ i, Fintype.card (r'.κ i) = Fintype.card (r.κ i) := fun i => by
    rw [r'.card_eq_profile, r.card_eq_profile]
  let g := fun i => Fintype.equivOfCardEq (hc i)
  obtain ⟨u, hu⟩ := (induced_eq_induced_iff r.toUnitaryMap (r'.matchProfile hc)).1
    (by rw [r.induced_eq, r'.induced_matchProfile])
  refine ⟨fun i => (g i).symm, u, ?_⟩
  have hu' : (tensorUnitary u : Matrix (∀ i, r.κ i) (∀ i, r.κ i) ℂ) * r.F =
      (r'.matchProfile hc).val := hu.symm
  rw [hu']
  change r'.F = _ * ((UnitaryMap.ofEquiv (Equiv.piCongrRight g)).val * r'.F)
  rw [← Matrix.mul_assoc, ← UnitaryMap.comp_val, UnitaryMap.ofEquiv_comp_ofEquiv,
    show (Equiv.piCongrRight g).trans (Equiv.piCongrRight fun i => (g i).symm) = Equiv.refl _ by
      ext x i
      simp, UnitaryMap.ofEquiv_refl, UnitaryMap.id_val, Matrix.one_mul]

/-! ### Independence of the realization -/

section Independence

variable (r r' : Realization a)

theorem Realization.theta_eq (d : ObsDatum a) : r'.theta d = r.theta d :=
  let ⟨f, u, hf⟩ := r.exists_change r'
  change_theta f u hf d

theorem Realization.recover_eq (d : ObsDatum a) : r'.recover d = r.recover d :=
  let ⟨f, u, hf⟩ := r.exists_change r'
  change_recover f u hf d

theorem Realization.markov_iff (ρ : Density n) : r'.Markov ρ ↔ r.Markov ρ :=
  let ⟨f, u, hf⟩ := r.exists_change r'
  change_markov_iff f u hf ρ

theorem Realization.cmi_eq (ρ : Density n) : r'.cmi ρ = r.cmi ρ :=
  let ⟨f, u, hf⟩ := r.exists_change r'
  change_cmi f u hf ρ

end Independence

/-! ### The family-level operations -/

variable [Nonempty n]

/-- `Θ_a(d)`, computed in a chosen realization; `thetaFor_eq` holds in every realization. -/
noncomputable def thetaFor (h : a.IsComplete) (d : ObsDatum a) : Matrix n n ℂ :=
  (Realization.ofComplete h).theta d

/-- `recover_a(d)`, a lawful ambient density. -/
noncomputable def recoverFor (h : a.IsComplete) (d : ObsDatum a) : Density n :=
  (Realization.ofComplete h).recover d

/-- Operational Markovness of an ambient state for the family. -/
def MarkovFor (h : a.IsComplete) (ρ : Density n) : Prop :=
  (Realization.ofComplete h).Markov ρ

/-- Conditional mutual information of an ambient state for the family. -/
noncomputable def cmiFor (h : a.IsComplete) (ρ : Density n) : ℝ :=
  (Realization.ofComplete h).cmi ρ

variable (h : a.IsComplete) (r : Realization a)

/-- `Θ_a(d) = F_tri* Θ(d_F) F_tri` in every realization. -/
theorem thetaFor_eq (d : ObsDatum a) :
    thetaFor h d = r.Ftriᴴ * Theta (r.obsDatumEquiv d) * r.Ftri :=
  r.theta_eq _ d

/-- `recover_a(d)` has coordinates `recover(d_F)` in every realization. -/
theorem recoverFor_eq (d : ObsDatum a) :
    r.coords (recoverFor h d) = Anamnesis.recover (r.obsDatumEquiv d) := by
  rw [recoverFor, Realization.recover_eq r, r.coords_recover]

theorem recoverFor_val_eq (d : ObsDatum a) :
    (recoverFor h d).val = r.Ftriᴴ * (Anamnesis.recover (r.obsDatumEquiv d)).val * r.Ftri := by
  rw [recoverFor, Realization.recover_eq r]
  rfl

/-- `MarkovFor` is operational Markovness in every realization. -/
theorem markovFor_iff (ρ : Density n) : MarkovFor h ρ ↔ Anamnesis.Markov (r.coords ρ) :=
  Realization.markov_iff r _ ρ

/-- The existential form agrees with the statement in every realization. -/
theorem markovFor_iff_exists (ρ : Density n) :
    MarkovFor h ρ ↔ ∃ r : Realization a, Anamnesis.Markov (r.coords ρ) :=
  ⟨fun hm => ⟨_, hm⟩, fun ⟨r, hr⟩ => (markovFor_iff h r ρ).2 hr⟩

theorem cmiFor_eq (ρ : Density n) : cmiFor h ρ = Anamnesis.cmi (r.coords ρ) :=
  Realization.cmi_eq r _ ρ

end Merismos
