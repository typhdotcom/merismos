module

public import Anamnesis.Transport.Reindex
public import Anamnesis.Transport.Unitary
public import Merismos.Family.Reconstruction

/-!
# Bridge coordinates

For three labels the product coordinates are read in right-associated form through
`triple κ : (Π i, κ i) ≃ κ 0 × (κ 1 × κ 2)`, `x ↦ (x 0, (x 1, x 2))`. A realization `r` gives the
unitary `r.tri = ofEquiv (triple r.κ) ∘ r.F`, whose matrix `r.Ftri` is
`Matrix.reindex (triple r.κ) (Equiv.refl n) r.F`.

In these coordinates the role algebras are Anamnesis's identity extensions:
`a_B` is the image of `extB`, `a_BC = a_B ⊔ a_C` of `extA`, and `a_AB = a_A ⊔ a_B` of `extC`
(`conjAlg_tri_B`, `conjAlg_tri_BC`, `conjAlg_tri_AB`). The two joins are the commutants of
`a_C` and `a_A`. Each role algebra is therefore a full matrix algebra (`roleAB`, `roleBC`,
`roleB`), so its states are densities on the local factors.

`Density.conjRect F` transports densities along a rectangular unitary, agrees with Anamnesis's
`conjDensity` and `reindexDensity`, and preserves entropy.
-/

@[expose] public section

namespace Merismos

open Matrix Function Anamnesis

open scoped Kronecker ComplexOrder

/-! ### Right-associated coordinates -/

/-- `(Π i : Fin 3, κ i) ≃ κ 0 × (κ 1 × κ 2)`. -/
def triple (κ : Fin 3 → Type) : (∀ i, κ i) ≃ κ 0 × (κ 1 × κ 2) where
  toFun x := (x 0, (x 1, x 2))
  invFun p := Fin.cons p.1 (Fin.cons p.2.1 (Fin.cons p.2.2 finZeroElim))
  left_inv x := funext fun i => by fin_cases i <;> rfl
  right_inv _ := rfl

@[simp]
theorem triple_apply (κ : Fin 3 → Type) (x : ∀ i, κ i) : triple κ x = (x 0, (x 1, x 2)) := rfl

@[simp]
theorem triple_symm_mk {κ : Fin 3 → Type} (x : ∀ i, κ i) : (triple κ).symm (x 0, (x 1, x 2)) = x :=
  (triple κ).symm_apply_apply x

section Tensor

variable {κ : Fin 3 → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

omit [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
theorem tensorMatrix_triple (M : ∀ i, Matrix (κ i) (κ i) ℂ) :
    (tensorMatrix M).submatrix (triple κ).symm (triple κ).symm = M 0 ⊗ₖ (M 1 ⊗ₖ M 2) := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [submatrix_apply, tensorMatrix_apply, Fin.prod_univ_three, kroneckerMap_apply,
    mul_assoc]
  rfl

omit [∀ i, Fintype (κ i)] in
theorem embedAt_zero_triple (Y : Matrix (κ 0) (κ 0) ℂ) :
    (embedAt κ 0 Y).submatrix (triple κ).symm (triple κ).symm = Y ⊗ₖ 1 := by
  rw [embedAt_eq_tensorMatrix, tensorMatrix_triple, update_self,
    update_of_ne (by decide : (1 : Fin 3) ≠ 0), update_of_ne (by decide : (2 : Fin 3) ≠ 0),
    Pi.one_apply, Pi.one_apply, one_kronecker_one]

omit [∀ i, Fintype (κ i)] in
theorem embedAt_one_triple (Z : Matrix (κ 1) (κ 1) ℂ) :
    (embedAt κ 1 Z).submatrix (triple κ).symm (triple κ).symm = extB Z := by
  rw [embedAt_eq_tensorMatrix, tensorMatrix_triple, update_self,
    update_of_ne (by decide : (0 : Fin 3) ≠ 1), update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
  rfl

omit [∀ i, Fintype (κ i)] in
theorem embedAt_two_triple (W : Matrix (κ 2) (κ 2) ℂ) :
    (embedAt κ 2 W).submatrix (triple κ).symm (triple κ).symm = 1 ⊗ₖ (1 ⊗ₖ W) := by
  rw [embedAt_eq_tensorMatrix, tensorMatrix_triple, update_self,
    update_of_ne (by decide : (0 : Fin 3) ≠ 2), update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
  rfl

end Tensor

/-! ### The identity extensions as star-algebra maps -/

section Extensions

variable (A B C : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C]
  [DecidableEq C]

/-- `extA : Y ↦ 1_A ⊗ Y`. -/
def extAHom : Matrix (B × C) (B × C) ℂ →⋆ₐ[ℂ] Matrix (A × (B × C)) (A × (B × C)) ℂ :=
  kronRightHom A (B × C)

/-- `extB : Z ↦ 1_A ⊗ (Z ⊗ 1_C)`. -/
def extBHom : Matrix B B ℂ →⋆ₐ[ℂ] Matrix (A × (B × C)) (A × (B × C)) ℂ :=
  (kronRightHom A (B × C)).comp (kronLeftHom B C)

/-- `extC : X ↦ (X ⊗ 1_C)` carried to `A × (B × C)` by the associator. -/
def extCHom : Matrix (A × B) (A × B) ℂ →⋆ₐ[ℂ] Matrix (A × (B × C)) (A × (B × C)) ℂ :=
  (conjBy (UnitaryMap.ofEquiv (Equiv.prodAssoc A B C))).toStarAlgHom.comp (kronLeftHom (A × B) C)

variable {A B C}

theorem extAHom_apply (Y : Matrix (B × C) (B × C) ℂ) : extAHom A B C Y = extA Y := rfl

theorem extBHom_apply (Z : Matrix B B ℂ) : extBHom A B C Z = extB Z := rfl

theorem extCHom_apply (X : Matrix (A × B) (A × B) ℂ) : extCHom A B C X = extC X := by
  change (UnitaryMap.ofEquiv (Equiv.prodAssoc A B C)).val * (X ⊗ₖ 1) *
    (UnitaryMap.ofEquiv (Equiv.prodAssoc A B C)).valᴴ = _
  rw [UnitaryMap.ofEquiv_conj]
  rfl

end Extensions

/-! ### Realizations of three labels -/

variable {n : Type} [Fintype n] [DecidableEq n] {a : Family (Fin 3) n}

/-- The coordinate map of a realization in right-associated coordinates. -/
def Realization.tri (r : Realization a) : UnitaryMap (r.κ 0 × (r.κ 1 × r.κ 2)) n :=
  (UnitaryMap.ofEquiv (triple r.κ)).comp r.toUnitaryMap

/-- The matrix `F_tri : H → K_A ⊗ (K_B ⊗ K_C)`. -/
def Realization.Ftri (r : Realization a) : Matrix (r.κ 0 × (r.κ 1 × r.κ 2)) n ℂ :=
  r.tri.val

theorem Realization.Ftri_eq (r : Realization a) :
    r.Ftri = Matrix.reindex (triple r.κ) (Equiv.refl n) r.F := by
  rw [Realization.Ftri, Realization.tri, UnitaryMap.comp_val, UnitaryMap.ofEquiv_mul]
  rfl

theorem Realization.Ftri_unitary (r : Realization a) :
    r.Ftriᴴ * r.Ftri = 1 ∧ r.Ftri * r.Ftriᴴ = 1 :=
  ⟨r.tri.star_mul_self, r.tri.mul_star_self⟩

/-- The roles `AB = A ⊔ B`, `BC = B ⊔ C`, and the overlap `B`. -/
abbrev Family.roleAB (a : Family (Fin 3) n) : Alg n := a 0 ⊔ a 1

abbrev Family.roleBC (a : Family (Fin 3) n) : Alg n := a 1 ⊔ a 2

theorem Family.roleB_le_roleAB (a : Family (Fin 3) n) : a 1 ≤ a.roleAB := le_sup_right

theorem Family.roleB_le_roleBC (a : Family (Fin 3) n) : a 1 ≤ a.roleBC := le_sup_left

theorem Family.join_pair (a : Family (Fin 3) n) (i j : Fin 3) :
    a.join {i, j} = a i ⊔ a j := by
  rw [Set.insert_eq, Family.join_union, Family.join_singleton, Family.join_singleton]

theorem Family.IsComplete.commutant_two {a : Family (Fin 3) n} (h : a.IsComplete) :
    commutant (a 2) = a.roleAB := by
  rw [← Family.join_singleton a 2, h.commutant_join]
  show _ = a 0 ⊔ a 1
  rw [← Family.join_pair]
  congr 1
  ext i
  fin_cases i <;> simp

theorem Family.IsComplete.commutant_zero {a : Family (Fin 3) n} (h : a.IsComplete) :
    commutant (a 0) = a.roleBC := by
  rw [← Family.join_singleton a 0, h.commutant_join]
  show _ = a 1 ⊔ a 2
  rw [← Family.join_pair]
  congr 1
  ext i
  fin_cases i <;> simp

/-- **The overlap law.** `a_AB ⊓ a_BC = a_B`, from the grouped laws. -/
theorem Family.IsComplete.roleAB_inf_roleBC {a : Family (Fin 3) n} (h : a.IsComplete) :
    a.roleAB ⊓ a.roleBC = a 1 := by
  show (a 0 ⊔ a 1) ⊓ (a 1 ⊔ a 2) = a 1
  rw [← Family.join_pair, ← Family.join_pair, h.join_inf_join, ← Family.join_singleton a 1]
  congr 1
  ext i
  fin_cases i <;> simp

theorem eq_submatrix_iff {p q : Type} {M : Matrix p p ℂ} {X : Matrix q q ℂ} (e : p ≃ q) :
    M = X.submatrix e e ↔ M.submatrix e.symm e.symm = X := by
  constructor
  · rintro rfl
    simp
  · rintro rfl
    simp

section Roles

variable (r : Realization a)

theorem Realization.conjAlg_tri (i : Fin 3) :
    conjAlg r.tri (a i) = conjAlg (UnitaryMap.ofEquiv (triple r.κ)) (LocalAlgebra r.κ i) := by
  rw [Realization.tri, conjAlg_comp, r.conjAlg_eq]

theorem Realization.conjAlg_tri_A : conjAlg r.tri (a 0) = kroneckerLeft (r.κ 0) (r.κ 1 × r.κ 2) := by
  rw [r.conjAlg_tri]
  ext X
  rw [mem_conjAlg_ofEquiv, mem_localAlgebra]
  change _ ↔ ∃ Y, Y ⊗ₖ (1 : Matrix (r.κ 1 × r.κ 2) (r.κ 1 × r.κ 2) ℂ) = X
  refine exists_congr fun Y => ?_
  rw [← embedAt_zero_triple, ← submatrix_equiv_inj (triple r.κ).symm, submatrix_submatrix]
  simp [eq_comm]

theorem Realization.conjAlg_tri_B : conjAlg r.tri (a 1) = (extBHom (r.κ 0) (r.κ 1) (r.κ 2)).range := by
  rw [r.conjAlg_tri]
  ext X
  rw [mem_conjAlg_ofEquiv, mem_localAlgebra]
  change _ ↔ ∃ Z, extB Z = X
  refine exists_congr fun Z => ?_
  rw [← embedAt_one_triple, ← submatrix_equiv_inj (triple r.κ).symm, submatrix_submatrix]
  simp [eq_comm]

theorem Realization.conjAlg_tri_C :
    conjAlg r.tri (a 2) = conjAlg (UnitaryMap.ofEquiv (Equiv.prodAssoc (r.κ 0) (r.κ 1) (r.κ 2)))
      (kroneckerRight (r.κ 0 × r.κ 1) (r.κ 2)) := by
  rw [r.conjAlg_tri]
  ext X
  rw [mem_conjAlg_ofEquiv, mem_conjAlg_ofEquiv, mem_localAlgebra]
  change _ ↔ ∃ W, (1 : Matrix (r.κ 0 × r.κ 1) (r.κ 0 × r.κ 1) ℂ) ⊗ₖ W = _
  refine exists_congr fun W => ?_
  rw [eq_submatrix_iff, eq_submatrix_iff, embedAt_two_triple,
    show (1 : Matrix (r.κ 0 × r.κ 1) (r.κ 0 × r.κ 1) ℂ) = 1 ⊗ₖ 1 from one_kronecker_one.symm,
    kronecker_assoc']

theorem Realization.conjAlg_tri_BC :
    conjAlg r.tri a.roleBC = (extAHom (r.κ 0) (r.κ 1) (r.κ 2)).range := by
  rw [← r.isComplete.commutant_zero, ← commutant_conjAlg, r.conjAlg_tri_A, commutant_kroneckerLeft,
    kroneckerRight_eq_range]
  rfl

theorem Realization.conjAlg_tri_AB :
    conjAlg r.tri a.roleAB = (extCHom (r.κ 0) (r.κ 1) (r.κ 2)).range := by
  rw [← r.isComplete.commutant_two, ← commutant_conjAlg, r.conjAlg_tri_C, commutant_conjAlg,
    commutant_kroneckerRight, kroneckerLeft_eq_range, StarAlgHom.range_eq_map_top,
    StarAlgHom.range_eq_map_top, conjAlg_eq_map, StarSubalgebra.map_map]
  rfl

end Roles

/-! ### Role algebras are full matrix algebras -/

section RoleEquiv

variable {T k : Type} [Fintype T] [DecidableEq T] [Fintype k] [DecidableEq k]

/-- If `F D F* = range f` for an injective `f : M_k → M_T`, then `D ≅ M_k` by
`X ↦ F* (f X) F`. -/
noncomputable def roleEquiv (F : UnitaryMap T n) (f : Matrix k k ℂ →⋆ₐ[ℂ] Matrix T T ℂ)
    (hf : Injective f) (D : Alg n) (hD : conjAlg F D = f.range) : Matrix k k ℂ ≃⋆ₐ[ℂ] D :=
  StarAlgEquiv.ofBijective
    (((conjBy F).symm.toStarAlgHom.comp f).codRestrict D fun X => by
      change (F.valᴴ * f X * F.val : Matrix n n ℂ) ∈ D
      rw [← mem_conjAlg, hD]
      exact ⟨X, rfl⟩)
    ⟨fun X Y h => hf ((conjBy F).symm.injective (congrArg Subtype.val h)), fun Y => by
      have hY : F.val * (Y : Matrix n n ℂ) * F.valᴴ ∈ conjAlg F D := (conj_mem_conjAlg F).2 Y.2
      rw [hD] at hY
      obtain ⟨X, hX⟩ := hY
      refine ⟨X, Subtype.ext ?_⟩
      have hX' : f X = F.val * (Y : Matrix n n ℂ) * F.valᴴ := hX
      change F.valᴴ * f X * F.val = (Y : Matrix n n ℂ)
      rw [hX', conj_symm_conj F.star_mul_self]⟩

theorem roleEquiv_apply (F : UnitaryMap T n) (f : Matrix k k ℂ →⋆ₐ[ℂ] Matrix T T ℂ)
    (hf : Injective f) (D : Alg n) (hD : conjAlg F D = f.range) (X : Matrix k k ℂ) :
    (roleEquiv F f hf D hD X : Matrix n n ℂ) = F.valᴴ * f X * F.val := rfl

end RoleEquiv

section Roles

variable (r : Realization a)

/-- `M_{A×B} ≅ a_AB`, `X ↦ F_tri* (extC X) F_tri`. -/
noncomputable def Realization.roleAB : Matrix (r.κ 0 × r.κ 1) (r.κ 0 × r.κ 1) ℂ ≃⋆ₐ[ℂ] a.roleAB :=
  roleEquiv r.tri _ (by rw [show ⇑(extCHom (r.κ 0) (r.κ 1) (r.κ 2)) = extC from
    funext extCHom_apply]; exact extC_injective) _ r.conjAlg_tri_AB

/-- `M_{B×C} ≅ a_BC`, `Y ↦ F_tri* (extA Y) F_tri`. -/
noncomputable def Realization.roleBC : Matrix (r.κ 1 × r.κ 2) (r.κ 1 × r.κ 2) ℂ ≃⋆ₐ[ℂ] a.roleBC :=
  roleEquiv r.tri _ extA_injective _ r.conjAlg_tri_BC

/-- `M_B ≅ a_B`, `Z ↦ F_tri* (extB Z) F_tri`. -/
noncomputable def Realization.roleB : Matrix (r.κ 1) (r.κ 1) ℂ ≃⋆ₐ[ℂ] a 1 :=
  roleEquiv r.tri _ extB_injective _ r.conjAlg_tri_B

theorem Realization.roleAB_apply (X : Matrix (r.κ 0 × r.κ 1) (r.κ 0 × r.κ 1) ℂ) :
    (r.roleAB X : Matrix n n ℂ) = r.Ftriᴴ * extC X * r.Ftri := by
  rw [Realization.roleAB, roleEquiv_apply, extCHom_apply]
  rfl

theorem Realization.roleBC_apply (Y : Matrix (r.κ 1 × r.κ 2) (r.κ 1 × r.κ 2) ℂ) :
    (r.roleBC Y : Matrix n n ℂ) = r.Ftriᴴ * extA Y * r.Ftri := rfl

theorem Realization.roleB_apply (Z : Matrix (r.κ 1) (r.κ 1) ℂ) :
    (r.roleB Z : Matrix n n ℂ) = r.Ftriᴴ * extB Z * r.Ftri := rfl

end Roles

/-! ### Rectangular density transport -/

section ConjRect

variable {m : Type} [Fintype m] [DecidableEq m]

/-- `ρ ↦ F ρ F*` along a rectangular unitary, with inverse `σ ↦ F* σ F`. -/
def Density.conjRect (F : UnitaryMap m n) : Density n ≃ Density m where
  toFun ρ :=
    { val := F.val * ρ.val * F.valᴴ
      posSemidef := ρ.posSemidef.mul_mul_conjTranspose_same F.val
      trace_eq_one := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, F.star_mul_self, Matrix.one_mul,
          ρ.trace_eq_one] }
  invFun σ :=
    { val := F.valᴴ * σ.val * F.val
      posSemidef := by
        have h := σ.posSemidef.mul_mul_conjTranspose_same F.valᴴ
        rwa [conjTranspose_conjTranspose] at h
      trace_eq_one := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, F.mul_star_self, Matrix.one_mul,
          σ.trace_eq_one] }
  left_inv ρ := Density.ext (conj_symm_conj F.star_mul_self ρ.val)
  right_inv σ := Density.ext (conj_conj_symm F.mul_star_self σ.val)

@[simp]
theorem Density.conjRect_val (F : UnitaryMap m n) (ρ : Density n) :
    (Density.conjRect F ρ).val = F.val * ρ.val * F.valᴴ := rfl

@[simp]
theorem Density.conjRect_symm_val (F : UnitaryMap m n) (σ : Density m) :
    ((Density.conjRect F).symm σ).val = F.valᴴ * σ.val * F.val := rfl

theorem Density.conjRect_comp {l : Type} [Fintype l] [DecidableEq l] (G : UnitaryMap l m)
    (F : UnitaryMap m n) (ρ : Density n) :
    Density.conjRect (G.comp F) ρ = Density.conjRect G (Density.conjRect F ρ) :=
  Density.ext (by simp [UnitaryMap.comp_val, conjTranspose_mul, Matrix.mul_assoc])

/-- Agreement with Anamnesis's square conjugation. -/
theorem Density.conjRect_ofUnitary (U : unitaryGroup n ℂ) (ρ : Density n) :
    Density.conjRect (UnitaryMap.ofUnitary U) ρ = conjDensity U ρ :=
  Density.ext (by simp [UnitaryMap.ofUnitary, star_eq_conjTranspose])

/-- Agreement with Anamnesis's reindexing. -/
theorem Density.conjRect_ofEquiv (e : n ≃ m) (ρ : Density n) :
    Density.conjRect (UnitaryMap.ofEquiv e) ρ = reindexDensity e ρ :=
  Density.ext (by rw [conjRect_val, UnitaryMap.ofEquiv_conj, reindexDensity_val]; rfl)

/-- Entropy is invariant under rectangular unitary transport. -/
theorem vonNeumannEntropy_conjRect (F : UnitaryMap m n) (ρ : Density n) :
    vonNeumannEntropy (Density.conjRect F ρ) = vonNeumannEntropy ρ := by
  have hcard := card_eq_of_unitary F.star_mul_self F.mul_star_self
  let e : n ≃ m := Fintype.equivOfCardEq hcard
  have h : F = (F.comp (UnitaryMap.ofEquiv e).symm).comp (UnitaryMap.ofEquiv e) := by
    ext x y
    simp [UnitaryMap.comp_val, Matrix.mul_assoc, (UnitaryMap.ofEquiv e).star_mul_self]
  rw [h, Density.conjRect_comp, Density.conjRect_ofEquiv,
    show F.comp (UnitaryMap.ofEquiv e).symm =
      UnitaryMap.ofUnitary (F.comp (UnitaryMap.ofEquiv e).symm).toUnitary from rfl,
    Density.conjRect_ofUnitary, vonNeumannEntropy_conjDensity, vonNeumannEntropy_reindexDensity]

end ConjRect

/-- The coordinates of an ambient density in a realization: `ρ ↦ F_tri ρ F_tri*`. -/
def Realization.coords (r : Realization a) : Density n ≃ Density (r.κ 0 × (r.κ 1 × r.κ 2)) :=
  Density.conjRect r.tri

theorem Realization.coords_val (r : Realization a) (ρ : Density n) :
    (r.coords ρ).val = r.Ftri * ρ.val * r.Ftriᴴ := rfl

theorem Realization.coords_symm_val (r : Realization a) (σ : Density (r.κ 0 × (r.κ 1 × r.κ 2))) :
    (r.coords.symm σ).val = r.Ftriᴴ * σ.val * r.Ftri := rfl

theorem Realization.vonNeumannEntropy_coords (r : Realization a) (ρ : Density n) :
    vonNeumannEntropy (r.coords ρ) = vonNeumannEntropy ρ :=
  vonNeumannEntropy_conjRect _ ρ

end Merismos
