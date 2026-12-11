module

public import Merismos.Bridge.Independence

/-!
# Ambient covariance and the ordered-role transport

**Ambient covariance.** An ambient unitary `U` transports the embedded family to
`i ↦ U a(i) U*`, an observation datum `d` to `d.conj U` (precomposition with
`Y ↦ U* Y U` on each role algebra), and a global state to `U ρ U*` (`Density.conjRect U`).
Comparison commutes with this transport, and in the transported realization `F U*` the datum
and coordinates are unchanged, so `Θ` and recovery conjugate while Markovness and `cmi` are
invariant. This is a simultaneous transport of family, datum and state; keeping the state
fixed while changing the family (control 5) is a different operation.

**Ordered roles.** For `σ : Equiv.Perm (Fin 3)` the family `a ∘ σ` has roles
`(a (σ 0), a (σ 1), a (σ 2))`; its realization `r.relabel σ` reads coordinates through
`permute σ : (x 0, (x 1, x 2)) ↦ (x (σ 0), (x (σ 1), x (σ 2)))`. This transports the ordered
role assignment. It is a different observation question when `σ` moves the overlap role, and no
invariance of Markovness under it is asserted.
-/

@[expose] public section

namespace Merismos

open Matrix Anamnesis

variable {n : Type} [Fintype n] [DecidableEq n] {a : Family (Fin 3) n}

/-! ### Restricting conjugation to embedded algebras -/

/-- `Y ↦ U* Y U` from `E` onto `D`, for `E = U D U*`. -/
noncomputable def conjAlgEquiv (U : UnitaryMap n n) (D E : Alg n) (h : conjAlg U D = E) :
    E ≃⋆ₐ[ℂ] D :=
  StarAlgEquiv.ofBijective
    (((conjBy U).symm.toStarAlgHom.comp E.subtype).codRestrict D fun Y => by
      change U.valᴴ * (Y : Matrix n n ℂ) * U.val ∈ D
      rw [← mem_conjAlg, h]
      exact Y.2)
    ⟨fun X Y hXY => Subtype.ext ((conjBy U).symm.injective (congrArg Subtype.val hXY)), fun X =>
      ⟨⟨U.val * X * U.valᴴ, h ▸ (conj_mem_conjAlg U).2 X.2⟩, Subtype.ext
        (conj_symm_conj U.star_mul_self X)⟩⟩

theorem conjAlgEquiv_apply (U : UnitaryMap n n) (D E : Alg n) (h : conjAlg U D = E) (Y : E) :
    (conjAlgEquiv U D E h Y : Matrix n n ℂ) = U.valᴴ * Y * U.val := rfl

/-! ### Transport of data -/

variable (U : UnitaryMap n n)

/-- The transported family `i ↦ U a(i) U*`. -/
abbrev Family.conj (a : Family (Fin 3) n) : Family (Fin 3) n := fun i => conjAlg U (a i)

theorem conjAlg_roleAB : conjAlg U a.roleAB = (a.conj U).roleAB := conjAlg_sup U

theorem conjAlg_roleBC : conjAlg U a.roleBC = (a.conj U).roleBC := conjAlg_sup U

/-- The transported observation datum: each state is precomposed with `Y ↦ U* Y U`. -/
noncomputable def ObsDatum.conj (d : ObsDatum a) : ObsDatum (a.conj U) :=
  Function.Pullback.congr
    (State.congr (conjAlgEquiv U a.roleAB (a.conj U).roleAB (conjAlg_roleAB U)))
    (State.congr (conjAlgEquiv U a.roleBC (a.conj U).roleBC (conjAlg_roleBC U)))
    (State.congr (conjAlgEquiv U (a 1) ((a.conj U) 1) rfl))
    (fun _ => State.ext fun _ => rfl) (fun _ => State.ext fun _ => rfl) d

theorem ObsDatum.conj_fst_apply (d : ObsDatum a) (Y : (a.conj U).roleAB) :
    (ObsDatum.conj U d).fst Y = d.fst (conjAlgEquiv U a.roleAB (a.conj U).roleAB (conjAlg_roleAB U) Y) := rfl

theorem ObsDatum.conj_snd_apply (d : ObsDatum a) (Y : (a.conj U).roleBC) :
    (ObsDatum.conj U d).snd Y = d.snd (conjAlgEquiv U a.roleBC (a.conj U).roleBC (conjAlg_roleBC U) Y) := rfl

/-- **Comparison is covariant**: comparing `U ρ U*` for the transported family is the
transported comparison. -/
theorem compareObs_conj (ρ : Density n) :
    compareObs (a.conj U) (Density.conjRect U ρ) = ObsDatum.conj U (compareObs a ρ) := by
  have key : ∀ Y : Matrix n n ℂ,
      ((Density.conjRect U ρ).val * Y).trace = (ρ.val * (U.valᴴ * Y * U.val)).trace := fun Y => by
    rw [Density.conjRect_val, show U.val * ρ.val * U.valᴴ * Y = U.val * (ρ.val * U.valᴴ * Y) by
      simp only [Matrix.mul_assoc], Matrix.trace_mul_comm U.val]
    simp only [Matrix.mul_assoc]
  refine Function.Pullback.ext (State.ext fun Y => ?_) (State.ext fun Y => ?_)
  · rw [ObsDatum.conj_fst_apply, compareObs_fst, compareObs_fst, State.restrictTo_apply,
      State.restrictTo_apply, State.ofDensity_apply, State.ofDensity_apply, conjAlgEquiv_apply,
      key]
  · rw [ObsDatum.conj_snd_apply, compareObs_snd, compareObs_snd, State.restrictTo_apply,
      State.restrictTo_apply, State.ofDensity_apply, State.ofDensity_apply, conjAlgEquiv_apply,
      key]

/-! ### Coordinates of the transported realization -/

section Realization

variable (r : Realization a)

/-- The transported realization has coordinate matrix `F_tri U*`. -/
theorem Realization.conj_Ftri : (r.conj U).Ftri = r.Ftri * U.valᴴ := by
  change (UnitaryMap.ofEquiv (triple r.κ)).val * (r.F * U.valᴴ) = _
  rw [← Matrix.mul_assoc]
  rfl

theorem Realization.conj_coords (ρ : Density n) :
    (r.conj U).coords (Density.conjRect U ρ) = r.coords ρ :=
  Density.ext (by
    rw [Realization.coords_val, Realization.coords_val, r.conj_Ftri, Density.conjRect_val,
      conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U.valᴴ U.val, U.star_mul_self, Matrix.one_mul,
      ← Matrix.mul_assoc U.valᴴ U.val, U.star_mul_self, Matrix.one_mul])

/-- The transported datum has the same density representatives in the transported realization. -/
theorem Realization.conj_obsDatumEquiv (d : ObsDatum a) :
    (r.conj U).obsDatumEquiv (ObsDatum.conj U d) = r.obsDatumEquiv d := by
  have key : ∀ M : Matrix (r.κ 0 × (r.κ 1 × r.κ 2)) (r.κ 0 × (r.κ 1 × r.κ 2)) ℂ,
      U.valᴴ * ((r.Ftri * U.valᴴ)ᴴ * M * (r.Ftri * U.valᴴ)) * U.val = r.Ftriᴴ * M * r.Ftri :=
    fun M => by
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc, U.star_mul_self, Matrix.mul_one]
      rw [← Matrix.mul_assoc U.valᴴ U.val, U.star_mul_self, Matrix.one_mul]
  refine Function.Pullback.ext ?_ ?_
  · change (r.conj U).repAB (ObsDatum.conj U d).fst = r.repAB d.fst
    refine ((r.conj U).repAB_eq_iff _ _).2 fun X => ?_
    rw [← r.repAB_trace]
    change d.fst (conjAlgEquiv U a.roleAB (a.conj U).roleAB (conjAlg_roleAB U)
      ((r.conj U).roleAB X)) = d.fst (r.roleAB X)
    congr 1
    refine Subtype.ext ?_
    rw [conjAlgEquiv_apply, Realization.roleAB_apply, Realization.roleAB_apply, r.conj_Ftri, key]
  · change (r.conj U).repBC (ObsDatum.conj U d).snd = r.repBC d.snd
    refine ((r.conj U).repBC_eq_iff _ _).2 fun Y => ?_
    rw [← r.repBC_trace]
    change d.snd (conjAlgEquiv U a.roleBC (a.conj U).roleBC (conjAlg_roleBC U)
      ((r.conj U).roleBC Y)) = d.snd (r.roleBC Y)
    congr 1
    refine Subtype.ext ?_
    rw [conjAlgEquiv_apply, Realization.roleBC_apply, Realization.roleBC_apply, r.conj_Ftri, key]

end Realization

/-! ### Covariance of the family-level operations -/

variable [Nonempty n] (h : a.IsComplete)

/-- `Θ` conjugates. -/
theorem thetaFor_conj (d : ObsDatum a) :
    thetaFor (h.conj U) (ObsDatum.conj U d) = U.val * thetaFor h d * U.valᴴ := by
  let r := Realization.ofComplete h
  rw [thetaFor_eq (h.conj U) (r.conj U), thetaFor_eq h r, r.conj_obsDatumEquiv, r.conj_Ftri,
    conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

/-- Recovery is transported. -/
theorem recoverFor_conj (d : ObsDatum a) :
    recoverFor (h.conj U) (ObsDatum.conj U d) = Density.conjRect U (recoverFor h d) := by
  let r := Realization.ofComplete h
  apply (r.conj U).coords.injective
  rw [recoverFor_eq (h.conj U) (r.conj U), r.conj_coords, recoverFor_eq h r,
    r.conj_obsDatumEquiv]

/-- Markovness is invariant under the simultaneous transport. -/
theorem markovFor_conj (ρ : Density n) :
    MarkovFor (h.conj U) (Density.conjRect U ρ) ↔ MarkovFor h ρ := by
  let r := Realization.ofComplete h
  rw [markovFor_iff (h.conj U) (r.conj U), r.conj_coords, markovFor_iff h r]

/-- Conditional mutual information is invariant under the simultaneous transport. -/
theorem cmiFor_conj (ρ : Density n) :
    cmiFor (h.conj U) (Density.conjRect U ρ) = cmiFor h ρ := by
  let r := Realization.ofComplete h
  rw [cmiFor_eq (h.conj U) (r.conj U), r.conj_coords, cmiFor_eq h r]

/-! ### The ordered roles under relabelling -/

section Roles

/-- Right-associated coordinates of `κ` carried to those of `κ ∘ σ`. -/
def permute {κ : Fin 3 → Type} (σ : Equiv.Perm (Fin 3)) :
    κ 0 × (κ 1 × κ 2) ≃ κ (σ 0) × (κ (σ 1) × κ (σ 2)) :=
  (triple κ).symm.trans ((Equiv.piCongrLeft κ σ).symm.trans (triple fun i => κ (σ i)))

theorem permute_apply {κ : Fin 3 → Type} (σ : Equiv.Perm (Fin 3)) (x : ∀ i, κ i) :
    permute σ (x 0, (x 1, x 2)) = (x (σ 0), (x (σ 1), x (σ 2))) := by
  simp only [permute, Equiv.trans_apply, triple_symm_mk, triple_apply,
    Equiv.piCongrLeft_symm_apply]

omit [Nonempty n] in
/-- The relabelled family has the permuted ordered roles. -/
theorem Family.roles_comp (σ : Equiv.Perm (Fin 3)) :
    Family.roleAB (a ∘ σ) = a (σ 0) ⊔ a (σ 1) ∧ (a ∘ σ) 1 = a (σ 1) ∧
      Family.roleBC (a ∘ σ) = a (σ 1) ⊔ a (σ 2) :=
  ⟨rfl, rfl, rfl⟩

variable (r : Realization a) (σ : Equiv.Perm (Fin 3))

omit [Nonempty n] in
/-- The relabelled realization reads right-associated coordinates through `permute σ`. -/
theorem Realization.relabel_Ftri :
    (r.relabel σ).Ftri = Matrix.reindex (permute σ) (Equiv.refl n) r.Ftri := by
  have hrel : (r.relabel σ).tri =
      (UnitaryMap.ofEquiv (permute σ)).comp r.tri := by
    rw [Realization.tri, Realization.tri]
    change (UnitaryMap.ofEquiv (triple _)).comp
        ((UnitaryMap.ofEquiv (Equiv.piCongrLeft r.κ σ).symm).comp r.toUnitaryMap) = _
    rw [← UnitaryMap.comp_assoc, ← UnitaryMap.comp_assoc, UnitaryMap.ofEquiv_comp_ofEquiv,
      UnitaryMap.ofEquiv_comp_ofEquiv]
    congr 2
    ext x <;> simp [permute, triple_symm_mk]
  rw [Realization.Ftri, hrel, UnitaryMap.comp_val, UnitaryMap.ofEquiv_mul]
  rfl

omit [Nonempty n] in
theorem Realization.relabel_coords (ρ : Density n) :
    (r.relabel σ).coords ρ = reindexDensity (permute σ) (r.coords ρ) := by
  refine Density.ext ?_
  rw [Realization.coords_val, r.relabel_Ftri, reindexDensity_val, Realization.coords_val]
  ext x y
  simp [Matrix.mul_apply, conjTranspose_apply]

end Roles

end Merismos
