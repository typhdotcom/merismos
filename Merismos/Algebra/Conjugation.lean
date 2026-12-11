module

public import Merismos.Algebra.Criterion

/-!
# Conjugation by rectangular unitaries

A unitary `F : Matrix m n ℂ` from `n`-coordinates to `m`-coordinates, with `Fᴴ F = 1` and
`F Fᴴ = 1`, transports operators by `X ↦ F X Fᴴ`. This is the star-algebra equivalence
`conjBy F`; on embedded algebras it is the order isomorphism `conjAlg F`, which commutes with
commutants and preserves dimensions. The commutant also turns joins into meets.
-/

@[expose] public section

namespace Merismos

open Matrix Module

open scoped Kronecker

variable {l m n : Type} [Fintype l] [Fintype m] [Fintype n] [DecidableEq l] [DecidableEq m]
  [DecidableEq n]

instance Alg.finiteDimensional (D : Alg n) : FiniteDimensional ℂ D :=
  Module.Finite.of_injective
    ({ toFun := Subtype.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      D →ₗ[ℂ] Matrix n n ℂ) Subtype.val_injective

section Commutant

theorem le_commutant_comm {D E : Alg n} : D ≤ commutant E ↔ E ≤ commutant D :=
  ⟨fun h X hX => mem_commutant.2 fun _ hY => (mem_commutant.1 (h hY) X hX).symm,
    fun h X hX => mem_commutant.2 fun _ hY => (mem_commutant.1 (h hY) X hX).symm⟩

theorem commutant_iSup {ι : Sort*} (D : ι → Alg n) :
    commutant (⨆ i, D i) = ⨅ i, commutant (D i) := by
  refine le_antisymm (le_iInf fun i => commutant_antitone (le_iSup D i)) fun X hX => ?_
  have hX' : ∀ i, D i ≤ commutant (StarAlgebra.adjoin ℂ {X}) := fun i =>
    le_commutant_comm.1 (StarAlgebra.adjoin_le (Set.singleton_subset_iff.2
      (iInf_le (fun i => commutant (D i)) i hX)))
  exact le_commutant_comm.1 (iSup_le hX') (StarAlgebra.subset_adjoin ℂ {X} rfl)

theorem commutant_sup (D E : Alg n) : commutant (D ⊔ E) = commutant D ⊓ commutant E := by
  rw [sup_eq_iSup, commutant_iSup, inf_eq_iInf]
  congr 1
  funext b
  cases b <;> rfl

end Commutant

/-- A unitary from `n`-coordinates to `m`-coordinates. -/
@[ext]
structure UnitaryMap (m n : Type) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] where
  /-- The coordinate matrix. -/
  val : Matrix m n ℂ
  star_mul_self : valᴴ * val = 1
  mul_star_self : val * valᴴ = 1

namespace UnitaryMap

/-- Composition `G F`. -/
def comp (G : UnitaryMap l m) (F : UnitaryMap m n) : UnitaryMap l n where
  val := G.val * F.val
  star_mul_self := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc G.valᴴ, G.star_mul_self,
      Matrix.one_mul, F.star_mul_self]
  mul_star_self := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc F.val, F.mul_star_self,
      Matrix.one_mul, G.mul_star_self]

/-- The inverse `Fᴴ`. -/
def symm (F : UnitaryMap m n) : UnitaryMap n m where
  val := F.valᴴ
  star_mul_self := by rw [conjTranspose_conjTranspose, F.mul_star_self]
  mul_star_self := by rw [conjTranspose_conjTranspose, F.star_mul_self]

/-- The identity. -/
protected def id (n : Type) [Fintype n] [DecidableEq n] : UnitaryMap n n :=
  ⟨1, by simp, by simp⟩

/-- A square unitary matrix. -/
def ofUnitary (U : unitaryGroup n ℂ) : UnitaryMap n n where
  val := U
  star_mul_self := by rw [← star_eq_conjTranspose]; exact Unitary.star_mul_self_of_mem U.2
  mul_star_self := by rw [← star_eq_conjTranspose]; exact Unitary.mul_star_self_of_mem U.2

/-- The square unitary matrix of a unitary map on one index type. -/
def toUnitary (F : UnitaryMap n n) : unitaryGroup n ℂ :=
  ⟨F.val, Unitary.mem_iff.2 ⟨F.star_mul_self, F.mul_star_self⟩⟩

/-- The permutation unitary of an index equivalence `e : n ≃ m`. -/
def ofEquiv (e : n ≃ m) : UnitaryMap m n where
  val := (1 : Matrix n n ℂ).submatrix e.symm id
  star_mul_self := by
    ext x y
    simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq, Matrix.one_apply]
    rw [← e.sum_comp]
    simp [eq_comm]
  mul_star_self := by
    ext x y
    simp [Matrix.mul_apply, Matrix.one_apply]

/-- The Kronecker product of two unitary maps. -/
def kronecker {m' n' : Type} [Fintype m'] [Fintype n'] [DecidableEq m'] [DecidableEq n']
    (F : UnitaryMap m n) (G : UnitaryMap m' n') : UnitaryMap (m × m') (n × n') where
  val := F.val ⊗ₖ G.val
  star_mul_self := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, F.star_mul_self, G.star_mul_self,
      one_kronecker_one]
  mul_star_self := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, F.mul_star_self, G.mul_star_self,
      one_kronecker_one]

@[simp] theorem comp_val (G : UnitaryMap l m) (F : UnitaryMap m n) :
    (G.comp F).val = G.val * F.val := rfl

theorem comp_assoc {k : Type} [Fintype k] [DecidableEq k] (H : UnitaryMap k l)
    (G : UnitaryMap l m) (F : UnitaryMap m n) : (H.comp G).comp F = H.comp (G.comp F) :=
  UnitaryMap.ext (Matrix.mul_assoc _ _ _)

@[simp] theorem symm_val (F : UnitaryMap m n) : F.symm.val = F.valᴴ := rfl

@[simp] theorem id_val : (UnitaryMap.id n).val = 1 := rfl

theorem ofEquiv_mul {k : Type} (e : n ≃ m) (M : Matrix n k ℂ) :
    (ofEquiv e).val * M = M.submatrix e.symm id := by
  ext x y
  simp [ofEquiv, Matrix.mul_apply, Matrix.one_apply]

theorem ofEquiv_conj (e : n ≃ m) (X : Matrix n n ℂ) :
    (ofEquiv e).val * X * (ofEquiv e).valᴴ = X.submatrix e.symm e.symm := by
  ext x y
  simp [ofEquiv, Matrix.mul_apply, Matrix.one_apply]

theorem ofEquiv_conj_symm (e : n ≃ m) (Y : Matrix m m ℂ) :
    (ofEquiv e).valᴴ * Y * (ofEquiv e).val = Y.submatrix e e := by
  ext x y
  simp only [ofEquiv, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq,
    Matrix.one_apply]
  simp_rw [← e.sum_comp]
  simp

end UnitaryMap

/-- Conjugation `X ↦ F X Fᴴ` as a star-algebra equivalence. -/
def conjBy (F : UnitaryMap m n) : Matrix n n ℂ ≃⋆ₐ[ℂ] Matrix m m ℂ where
  toFun X := F.val * X * F.valᴴ
  invFun Y := F.valᴴ * Y * F.val
  left_inv X := conj_symm_conj F.star_mul_self X
  right_inv Y := conj_conj_symm F.mul_star_self Y
  map_mul' X Y := conj_mul F.star_mul_self X Y
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_star' X := (star_conj (V := F.val) X).symm
  map_smul' c X := by simp only [Matrix.mul_smul, Matrix.smul_mul]

theorem conjBy_apply (F : UnitaryMap m n) (X : Matrix n n ℂ) :
    conjBy F X = F.val * X * F.valᴴ := rfl

theorem conjBy_symm_apply (F : UnitaryMap m n) (Y : Matrix m m ℂ) :
    (conjBy F).symm Y = F.valᴴ * Y * F.val := rfl

/-- The transported algebra `F D Fᴴ`. -/
def conjAlg (F : UnitaryMap m n) (D : Alg n) : Alg m :=
  D.comap (conjBy F).symm.toStarAlgHom

section ConjAlg

variable (F : UnitaryMap m n) {D E : Alg n}

theorem mem_conjAlg {Y : Matrix m m ℂ} : Y ∈ conjAlg F D ↔ F.valᴴ * Y * F.val ∈ D := Iff.rfl

theorem conjAlg_eq_map : conjAlg F D = D.map (conjBy F).toStarAlgHom := by
  ext Y
  simp only [StarSubalgebra.mem_map]
  refine ⟨fun h => ⟨_, h, conj_conj_symm F.mul_star_self Y⟩, ?_⟩
  rintro ⟨X, hX, rfl⟩
  change F.valᴴ * (F.val * X * F.valᴴ) * F.val ∈ D
  rwa [conj_symm_conj F.star_mul_self]

theorem conj_mem_conjAlg {X : Matrix n n ℂ} : F.val * X * F.valᴴ ∈ conjAlg F D ↔ X ∈ D := by
  rw [mem_conjAlg, conj_symm_conj F.star_mul_self]

theorem coe_conjAlg :
    (conjAlg F D : Set (Matrix m m ℂ)) = (fun X => F.val * X * F.valᴴ) '' (D : Set _) := by
  ext Y
  refine ⟨fun h => ⟨_, h, conj_conj_symm F.mul_star_self Y⟩, ?_⟩
  rintro ⟨X, hX, rfl⟩
  exact (conj_mem_conjAlg F).2 hX

theorem conjAlg_eq_of_image_eq {T : Alg m}
    (h : (fun X => F.val * X * F.valᴴ) '' (D : Set (Matrix n n ℂ)) = (T : Set _)) :
    conjAlg F D = T :=
  SetLike.coe_injective ((coe_conjAlg F).trans h)

theorem conjAlg_comp (G : UnitaryMap l m) : conjAlg (G.comp F) D = conjAlg G (conjAlg F D) := by
  ext Y
  simp only [mem_conjAlg, UnitaryMap.comp_val, conjTranspose_mul, Matrix.mul_assoc]

theorem conjAlg_symm_conjAlg : conjAlg F.symm (conjAlg F D) = D := by
  ext X
  rw [mem_conjAlg, UnitaryMap.symm_val, conjTranspose_conjTranspose, conj_mem_conjAlg]

theorem conjAlg_conjAlg_symm {T : Alg m} : conjAlg F (conjAlg F.symm T) = T := by
  ext Y
  rw [mem_conjAlg, mem_conjAlg, UnitaryMap.symm_val, conjTranspose_conjTranspose,
    conj_conj_symm F.mul_star_self]

theorem conjAlg_id : conjAlg (UnitaryMap.id n) D = D := by
  ext X
  simp [mem_conjAlg]

theorem mem_conjAlg_ofEquiv (e : n ≃ m) {Y : Matrix m m ℂ} :
    Y ∈ conjAlg (UnitaryMap.ofEquiv e) D ↔ Y.submatrix e e ∈ D := by
  rw [mem_conjAlg, UnitaryMap.ofEquiv_conj_symm]

/-- Conjugation as an order isomorphism of embedded algebras. -/
def conjOrderIso : Alg n ≃o Alg m where
  toFun := conjAlg F
  invFun := conjAlg F.symm
  left_inv _ := conjAlg_symm_conjAlg F
  right_inv _ := conjAlg_conjAlg_symm F
  map_rel_iff' {D E} := by
    refine ⟨fun h X hX => ?_, fun h Y hY => h hY⟩
    exact (conj_mem_conjAlg F).1 (h ((conj_mem_conjAlg F).2 hX))

theorem conjOrderIso_apply : conjOrderIso F D = conjAlg F D := rfl

theorem conjAlg_injective : Function.Injective (conjAlg F : Alg n → Alg m) :=
  (conjOrderIso F).injective

theorem conjAlg_le_conjAlg : conjAlg F D ≤ conjAlg F E ↔ D ≤ E :=
  (conjOrderIso F).le_iff_le

theorem conjAlg_eq_iff {T : Alg m} : conjAlg F D = T ↔ D = conjAlg F.symm T :=
  ⟨fun h => by rw [← h, conjAlg_symm_conjAlg], fun h => by rw [h, conjAlg_conjAlg_symm]⟩

theorem conjAlg_iSup {ι : Sort*} (D : ι → Alg n) : conjAlg F (⨆ i, D i) = ⨆ i, conjAlg F (D i) :=
  (conjOrderIso F).map_iSup D

theorem conjAlg_sup : conjAlg F (D ⊔ E) = conjAlg F D ⊔ conjAlg F E :=
  (conjOrderIso F).map_sup D E

theorem conjAlg_inf : conjAlg F (D ⊓ E) = conjAlg F D ⊓ conjAlg F E :=
  (conjOrderIso F).map_inf D E

theorem conjAlg_top : conjAlg F (⊤ : Alg n) = ⊤ :=
  (conjOrderIso F).map_top

theorem conjAlg_bot : conjAlg F (⊥ : Alg n) = ⊥ :=
  (conjOrderIso F).map_bot

theorem commutant_conjAlg : commutant (conjAlg F D) = conjAlg F (commutant D) := by
  ext Y
  rw [mem_conjAlg, mem_commutant, mem_commutant]
  refine ⟨fun h X hX => ?_, fun h Y' hY' => ?_⟩
  · have := h _ ((conj_mem_conjAlg F).2 hX)
    have := congrArg (conjBy F).symm this
    simpa only [map_mul, conjBy_symm_apply, conj_symm_conj F.star_mul_self] using this
  · have hY'' : F.valᴴ * Y' * F.val ∈ D := hY'
    have := congrArg (conjBy F) (h _ hY'')
    simpa only [map_mul, conjBy_apply, conj_conj_symm F.mul_star_self] using this

theorem center_conjAlg : center (conjAlg F D) = conjAlg F (center D) := by
  rw [center, center, commutant_conjAlg, conjAlg_inf]

theorem toSubmodule_conjAlg :
    Subalgebra.toSubmodule (conjAlg F D).toSubalgebra =
      (Subalgebra.toSubmodule D.toSubalgebra).map (conjBy F).toAlgEquiv.toLinearEquiv.toLinearMap := by
  refine Submodule.ext fun Y => ?_
  simp only [Submodule.mem_map, Subalgebra.mem_toSubmodule, StarSubalgebra.mem_toSubalgebra]
  refine ⟨fun h => ⟨_, h, conj_conj_symm F.mul_star_self Y⟩, ?_⟩
  rintro ⟨X, hX, rfl⟩
  exact (conj_mem_conjAlg F).2 hX

theorem finrank_conjAlg : finrank ℂ (conjAlg F D) = finrank ℂ D := by
  have := LinearEquiv.finrank_map_eq (conjBy F).toAlgEquiv.toLinearEquiv
    (Subalgebra.toSubmodule D.toSubalgebra)
  rw [← toSubmodule_conjAlg] at this
  exact this

end ConjAlg

end Merismos
