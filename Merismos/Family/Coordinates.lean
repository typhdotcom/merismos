module

public import Merismos.Algebra.Complement

/-!
# Product coordinates

On `Π i, κ i` the tensor product of factor matrices is `tensorMatrix M`, with entries
`∏ i, M i (x i) (y i)`. It is multiplicative and star-preserving, and `embedAt κ i Y` is the
tensor product with `Y` in slot `i` and `1` elsewhere. Hence `embedAt κ i` is an injective
unital star-algebra map, its images for distinct labels commute, `LocalAlgebra κ i` is its
range, and the local algebras generate everything: each matrix unit is a tensor product of
local matrix units. The product of factorwise unitaries is `tensorUnitary`.

The coordinate transports used by reconstruction and covariance are tensor-product identities:
peeling the label `none` off `Option α`, relabelling along `σ : I' ≃ I` through
`(Equiv.piCongrLeft κ σ).symm`, and matching profiles through `Equiv.piCongrRight`.
-/

@[expose] public section

namespace Merismos

open Matrix Module Function

open scoped Kronecker

section TensorMatrix

variable {I : Type} [Fintype I] [DecidableEq I]
variable {κ : I → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

/-- The tensor product `⨂ᵢ Mᵢ` in product coordinates. -/
def tensorMatrix (M : ∀ i, Matrix (κ i) (κ i) ℂ) : Matrix (∀ i, κ i) (∀ i, κ i) ℂ :=
  Matrix.of fun x y => ∏ i, M i (x i) (y i)

omit [DecidableEq I] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
theorem tensorMatrix_apply (M : ∀ i, Matrix (κ i) (κ i) ℂ) (x y : ∀ i, κ i) :
    tensorMatrix M x y = ∏ i, M i (x i) (y i) := rfl

omit [∀ i, DecidableEq (κ i)] in
theorem tensorMatrix_mul (M N : ∀ i, Matrix (κ i) (κ i) ℂ) :
    tensorMatrix M * tensorMatrix N = tensorMatrix (M * N) := by
  ext x y
  simp only [tensorMatrix_apply, Matrix.mul_apply, Pi.mul_apply, Finset.prod_univ_sum,
    Fintype.piFinset_univ, ← Finset.prod_mul_distrib]

omit [DecidableEq I] [∀ i, Fintype (κ i)] in
theorem tensorMatrix_one : tensorMatrix (1 : ∀ i, Matrix (κ i) (κ i) ℂ) = 1 := by
  ext x y
  simp only [tensorMatrix_apply, Pi.one_apply, Matrix.one_apply, Fintype.prod_boole, funext_iff]

omit [DecidableEq I] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
theorem conjTranspose_tensorMatrix (M : ∀ i, Matrix (κ i) (κ i) ℂ) :
    (tensorMatrix M)ᴴ = tensorMatrix fun i => (M i)ᴴ := by
  ext x y
  simp only [conjTranspose_apply, tensorMatrix_apply, star_prod]

omit [DecidableEq I] [∀ i, Fintype (κ i)] in
theorem tensorMatrix_scalar (z : I → ℂ) :
    tensorMatrix (fun i => z i • (1 : Matrix (κ i) (κ i) ℂ)) = (∏ i, z i) • 1 := by
  ext x y
  have h := congrFun (congrFun (tensorMatrix_one (κ := κ)) x) y
  simp only [tensorMatrix_apply, Pi.one_apply] at h
  simp only [tensorMatrix_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, h]

omit [DecidableEq I] [∀ i, Fintype (κ i)] in
theorem single_eq_tensorMatrix (x y : ∀ i, κ i) :
    single x y (1 : ℂ) = tensorMatrix fun i => single (x i) (y i) 1 := by
  ext a b
  simp only [tensorMatrix_apply, single_apply]
  rw [Fintype.prod_boole]
  simp only [funext_iff, forall_and]

omit [∀ i, Fintype (κ i)] in
theorem embedAt_eq_tensorMatrix (i : I) (Y : Matrix (κ i) (κ i) ℂ) :
    embedAt κ i Y = tensorMatrix (update 1 i Y) := by
  ext x y
  have h : ∀ j ∈ ({i}ᶜ : Finset I),
      update (1 : ∀ j, Matrix (κ j) (κ j) ℂ) i Y j (x j) (y j) = if x j = y j then 1 else 0 :=
    fun j hj => by rw [update_of_ne (by simpa using hj), Pi.one_apply, Matrix.one_apply]
  rw [tensorMatrix_apply, Fintype.prod_eq_mul_prod_compl i, Finset.prod_congr rfl h,
    Finset.prod_boole]
  simp only [update_self, embedAt, of_apply, Finset.mem_compl, Finset.mem_singleton]
  split_ifs <;> simp

theorem tensorMatrix_update_mul (M : ∀ i, Matrix (κ i) (κ i) ℂ) (i : I)
    (Y : Matrix (κ i) (κ i) ℂ) :
    tensorMatrix (update M i (Y * M i)) = embedAt κ i Y * tensorMatrix M := by
  rw [embedAt_eq_tensorMatrix, tensorMatrix_mul]
  congr 1
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [update_of_ne h]

theorem tensorMatrix_update_smul (M : ∀ i, Matrix (κ i) (κ i) ℂ) (i : I) (c : ℂ) :
    tensorMatrix (update M i (c • M i)) = c • tensorMatrix M := by
  rw [show c • M i = (c • 1) * M i by rw [Matrix.smul_mul, Matrix.one_mul],
    tensorMatrix_update_mul, embedAt_eq_tensorMatrix,
    show update (1 : ∀ i, Matrix (κ i) (κ i) ℂ) i (c • 1) =
      fun j => (if j = i then c else 1) • (1 : Matrix (κ j) (κ j) ℂ) by
        funext j; by_cases h : j = i
        · subst h; simp
        · simp [h],
    tensorMatrix_scalar, Fintype.prod_ite_eq', Matrix.smul_mul, Matrix.one_mul]

end TensorMatrix

section Embed

variable {I : Type} [Fintype I] [DecidableEq I]
variable (κ : I → Type) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

/-- `Y ↦ 1 ⊗ ⋯ ⊗ Y ⊗ ⋯ ⊗ 1` as a unital star-algebra map. -/
def embedAtHom (i : I) : Matrix (κ i) (κ i) ℂ →⋆ₐ[ℂ] Matrix (∀ j, κ j) (∀ j, κ j) ℂ where
  toFun := embedAt κ i
  map_one' := by
    change embedAt κ i 1 = 1
    rw [embedAt_eq_tensorMatrix, show (1 : Matrix (κ i) (κ i) ℂ) =
      (1 : ∀ j, Matrix (κ j) (κ j) ℂ) i from rfl, update_eq_self, tensorMatrix_one]
  map_mul' Y Y' := by
    rw [embedAt_eq_tensorMatrix, embedAt_eq_tensorMatrix, embedAt_eq_tensorMatrix,
      tensorMatrix_mul, ← update_mul, one_mul]
  map_zero' := by ext x y; simp [embedAt]
  map_add' Y Y' := by ext x y; simp only [embedAt, of_apply, Matrix.add_apply]; split_ifs <;> simp
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, embedAt_eq_tensorMatrix,
      show (c • 1 : Matrix (κ i) (κ i) ℂ) = c • (1 : ∀ j, Matrix (κ j) (κ j) ℂ) i from rfl,
      tensorMatrix_update_smul, tensorMatrix_one]
  map_star' Y := by
    rw [embedAt_eq_tensorMatrix, embedAt_eq_tensorMatrix, star_eq_conjTranspose,
      star_eq_conjTranspose, conjTranspose_tensorMatrix]
    congr 1
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [update_of_ne h]

variable {κ}

theorem embedAtHom_apply (i : I) (Y : Matrix (κ i) (κ i) ℂ) : embedAtHom κ i Y = embedAt κ i Y :=
  rfl

omit [∀ i, Fintype (κ i)] in
theorem embedAt_injective [∀ i, Nonempty (κ i)] (i : I) : Injective (embedAt κ i) := by
  intro Y Y' h
  obtain ⟨x₀⟩ : Nonempty (∀ j, κ j) := inferInstance
  ext a b
  have := congrFun (congrFun h (update x₀ i a)) (update x₀ i b)
  simp only [embedAt, of_apply, update_self] at this
  rwa [ite_eq_left fun j hj => by rw [update_of_ne hj, update_of_ne hj], ite_eq_left fun j hj => by
    rw [update_of_ne hj, update_of_ne hj]] at this

theorem embedAt_mul_embedAt_comm {i j : I} (hij : i ≠ j) (Y : Matrix (κ i) (κ i) ℂ)
    (Z : Matrix (κ j) (κ j) ℂ) : embedAt κ i Y * embedAt κ j Z = embedAt κ j Z * embedAt κ i Y := by
  rw [embedAt_eq_tensorMatrix, embedAt_eq_tensorMatrix, tensorMatrix_mul, tensorMatrix_mul]
  congr 1
  funext k
  simp only [Pi.mul_apply]
  by_cases hi : k = i
  · subst hi; simp [update_of_ne hij]
  · by_cases hj : k = j
    · subst hj; simp [update_of_ne hi]
    · simp [update_of_ne hi, update_of_ne hj]

theorem localAlgebra_eq_range (i : I) : LocalAlgebra κ i = (embedAtHom κ i).range :=
  le_antisymm (StarAlgebra.adjoin_le (by rintro _ ⟨Y, rfl⟩; exact ⟨Y, rfl⟩))
    (by rintro _ ⟨Y, rfl⟩; exact StarAlgebra.subset_adjoin ℂ _ ⟨Y, rfl⟩)

theorem mem_localAlgebra {i : I} {X : Matrix (∀ j, κ j) (∀ j, κ j) ℂ} :
    X ∈ LocalAlgebra κ i ↔ ∃ Y, embedAt κ i Y = X := by
  rw [localAlgebra_eq_range]
  rfl

theorem embedAt_mem_localAlgebra (i : I) (Y : Matrix (κ i) (κ i) ℂ) :
    embedAt κ i Y ∈ LocalAlgebra κ i :=
  mem_localAlgebra.2 ⟨Y, rfl⟩

theorem finrank_localAlgebra [∀ i, Nonempty (κ i)] (i : I) :
    finrank ℂ (LocalAlgebra κ i) = Fintype.card (κ i) ^ 2 := by
  rw [localAlgebra_eq_range]
  exact finrank_range_of_injective (embedAt_injective i)

theorem tensorMatrix_mem_iSup (M : ∀ i, Matrix (κ i) (κ i) ℂ) :
    tensorMatrix M ∈ ⨆ i, LocalAlgebra κ i := by
  suffices h : ∀ S : Finset I, tensorMatrix (S.piecewise M 1) ∈ ⨆ i, LocalAlgebra κ i by
    simpa using h Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp [tensorMatrix_one, one_mem]
  | insert j S hj ih =>
    rw [Finset.piecewise_insert, show M j = M j * S.piecewise M 1 j by
      rw [Finset.piecewise_eq_of_notMem _ _ _ hj, Pi.one_apply, Matrix.mul_one],
      tensorMatrix_update_mul]
    exact mul_mem ((le_iSup (LocalAlgebra κ) j) (embedAt_mem_localAlgebra j _)) ih

/-- The local factor algebras generate the full algebra of the product coordinates. -/
theorem iSup_localAlgebra : ⨆ i, LocalAlgebra κ i = ⊤ := by
  refine eq_top_iff.2 fun X _ => ?_
  rw [matrix_eq_sum_single X]
  refine sum_mem fun x _ => sum_mem fun y _ => ?_
  rw [show single x y (X x y) = X x y • single x y (1 : ℂ) by rw [smul_single, smul_eq_mul,
    mul_one], single_eq_tensorMatrix]
  exact SMulMemClass.smul_mem _ (tensorMatrix_mem_iSup _)

/-- Distinct local factor algebras commute. -/
theorem localAlgebra_commute {i j : I} (hij : i ≠ j) {X Y : Matrix (∀ k, κ k) (∀ k, κ k) ℂ}
    (hX : X ∈ LocalAlgebra κ i) (hY : Y ∈ LocalAlgebra κ j) : X * Y = Y * X := by
  obtain ⟨Y', rfl⟩ := mem_localAlgebra.1 hX
  obtain ⟨Z', rfl⟩ := mem_localAlgebra.1 hY
  exact embedAt_mul_embedAt_comm hij Y' Z'

/-- The family of local factor algebras is complete. -/
theorem isComplete_localAlgebra : Family.IsComplete (LocalAlgebra κ) :=
  ⟨fun _ _ hij _ hX _ hY => localAlgebra_commute hij hX hY, iSup_localAlgebra⟩

end Embed

section Unitary

variable {I : Type} [Fintype I] [DecidableEq I]
variable {κ : I → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

/-- The product of factorwise unitaries `⨂ᵢ uᵢ`. -/
def tensorUnitary : (∀ i, unitaryGroup (κ i) ℂ) →* unitaryGroup (∀ i, κ i) ℂ where
  toFun u := ⟨tensorMatrix fun i => (u i : Matrix (κ i) (κ i) ℂ), by
    rw [Unitary.mem_iff, star_eq_conjTranspose, conjTranspose_tensorMatrix, tensorMatrix_mul,
      tensorMatrix_mul]
    refine ⟨?_, ?_⟩ <;> rw [← tensorMatrix_one] <;> congr 1 <;> funext i <;>
      simp [← star_eq_conjTranspose]⟩
  map_one' := Subtype.ext tensorMatrix_one
  map_mul' u v := Subtype.ext (tensorMatrix_mul _ _).symm

theorem tensorUnitary_apply (u : ∀ i, unitaryGroup (κ i) ℂ) :
    (tensorUnitary u : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) =
      tensorMatrix fun i => (u i : Matrix (κ i) (κ i) ℂ) := rfl

/-- Conjugating a local operator by a tensor-product unitary conjugates its factor. -/
theorem tensorUnitary_conj_embedAt (u : ∀ i, unitaryGroup (κ i) ℂ) (i : I)
    (Y : Matrix (κ i) (κ i) ℂ) :
    (tensorUnitary u : Matrix _ _ ℂ) * embedAt κ i Y * (tensorUnitary u : Matrix _ _ ℂ)ᴴ =
      embedAt κ i (u i * Y * (u i : Matrix (κ i) (κ i) ℂ)ᴴ) := by
  rw [tensorUnitary_apply, embedAt_eq_tensorMatrix, embedAt_eq_tensorMatrix,
    conjTranspose_tensorMatrix, tensorMatrix_mul, tensorMatrix_mul]
  congr 1
  funext j
  simp only [Pi.mul_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [update_of_ne h, ← star_eq_conjTranspose]

end Unitary

section Transport

/-- Peeling off the label `none`: `⨂_{Option α} M = M none ⊗ ⨂_α M ∘ some`. -/
theorem tensorMatrix_option {α : Type} [Fintype α] [DecidableEq α] {κ : Option α → Type}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (M : ∀ i, Matrix (κ i) (κ i) ℂ) :
    tensorMatrix M = (M none ⊗ₖ tensorMatrix fun j => M (some j)).submatrix
      Equiv.piOptionEquivProd Equiv.piOptionEquivProd := by
  ext x y
  simp [tensorMatrix_apply, kroneckerMap_apply, Fintype.prod_option, Equiv.piOptionEquivProd]

theorem embedAt_none {α : Type} [Fintype α] [DecidableEq α] {κ : Option α → Type}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (Y : Matrix (κ none) (κ none) ℂ) :
    embedAt κ none Y = (Y ⊗ₖ (1 : Matrix (∀ j, κ (some j)) (∀ j, κ (some j)) ℂ)).submatrix
      Equiv.piOptionEquivProd Equiv.piOptionEquivProd := by
  rw [embedAt_eq_tensorMatrix, tensorMatrix_option, update_self]
  congr 3
  rw [← tensorMatrix_one]
  congr 1

theorem embedAt_some {α : Type} [Fintype α] [DecidableEq α] {κ : Option α → Type}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (j : α) (Y : Matrix (κ (some j)) (κ (some j)) ℂ) :
    embedAt κ (some j) Y = ((1 : Matrix (κ none) (κ none) ℂ) ⊗ₖ
      embedAt (fun j => κ (some j)) j Y).submatrix
        Equiv.piOptionEquivProd Equiv.piOptionEquivProd := by
  rw [embedAt_eq_tensorMatrix, tensorMatrix_option, update_of_ne (Option.some_ne_none j).symm,
    embedAt_eq_tensorMatrix, update_comp_eq_of_injective' _ (Option.some_injective α)]
  rfl

/-- `(Π_α κ ∘ some) × κ none ≃ Π_{Option α} κ`. -/
def optionSplit {α : Type} (κ : Option α → Type) : (∀ j, κ (some j)) × κ none ≃ ∀ o, κ o :=
  (Equiv.prodComm _ _).trans Equiv.piOptionEquivProd.symm

theorem submatrix_equiv_inj {m m' : Type} {A B : Matrix m m ℂ} (e : m' ≃ m) :
    A.submatrix e e = B.submatrix e e ↔ A = B :=
  ⟨fun h => by simpa using congrArg (fun M => M.submatrix e.symm e.symm) h, fun h => h ▸ rfl⟩

theorem embedAt_none_submatrix {α : Type} [Fintype α] [DecidableEq α] {κ : Option α → Type}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (Y : Matrix (κ none) (κ none) ℂ) :
    (embedAt κ none Y).submatrix (optionSplit κ) (optionSplit κ) = 1 ⊗ₖ Y := by
  rw [embedAt_none, submatrix_submatrix]
  ext ⟨u, k⟩ ⟨v, l⟩
  simp [optionSplit, kroneckerMap_apply, mul_comm]

theorem embedAt_some_submatrix {α : Type} [Fintype α] [DecidableEq α] {κ : Option α → Type}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (j : α)
    (Y : Matrix (κ (some j)) (κ (some j)) ℂ) :
    (embedAt κ (some j) Y).submatrix (optionSplit κ) (optionSplit κ) =
      embedAt (fun j => κ (some j)) j Y ⊗ₖ 1 := by
  rw [embedAt_some, submatrix_submatrix]
  ext ⟨u, k⟩ ⟨v, l⟩
  simp [optionSplit, kroneckerMap_apply, mul_comm]

variable {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
variable {κ : I → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

omit [DecidableEq I] [DecidableEq I'] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
/-- Relabelling along `σ : I' ≃ I`. -/
theorem tensorMatrix_relabel (σ : I' ≃ I) (M : ∀ i, Matrix (κ i) (κ i) ℂ) :
    tensorMatrix (fun i' => M (σ i')) =
      (tensorMatrix M).submatrix (Equiv.piCongrLeft κ σ) (Equiv.piCongrLeft κ σ) := by
  ext x y
  simp only [tensorMatrix_apply, submatrix_apply]
  rw [← σ.prod_comp]
  simp

omit [∀ i, Fintype (κ i)] in
theorem embedAt_relabel (σ : I' ≃ I) (i' : I') (Y : Matrix (κ (σ i')) (κ (σ i')) ℂ) :
    embedAt (fun i' => κ (σ i')) i' Y =
      (embedAt κ (σ i') Y).submatrix (Equiv.piCongrLeft κ σ) (Equiv.piCongrLeft κ σ) := by
  rw [embedAt_eq_tensorMatrix, embedAt_eq_tensorMatrix, ← tensorMatrix_relabel,
    update_comp_eq_of_injective' _ σ.injective]
  rfl

omit [DecidableEq I] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
/-- Matching profiles along `e i : κ i ≃ κ' i`. -/
theorem tensorMatrix_congr {κ' : I → Type} [∀ i, Fintype (κ' i)] [∀ i, DecidableEq (κ' i)]
    (e : ∀ i, κ i ≃ κ' i) (M : ∀ i, Matrix (κ i) (κ i) ℂ) :
    tensorMatrix (fun i => (M i).submatrix (e i).symm (e i).symm) =
      (tensorMatrix M).submatrix (Equiv.piCongrRight e).symm (Equiv.piCongrRight e).symm := by
  ext x y
  simp [tensorMatrix_apply]

omit [∀ i, Fintype (κ i)] in
theorem embedAt_congr {κ' : I → Type} [∀ i, Fintype (κ' i)] [∀ i, DecidableEq (κ' i)]
    (e : ∀ i, κ i ≃ κ' i) (i : I) (Y : Matrix (κ i) (κ i) ℂ) :
    embedAt κ' i (Y.submatrix (e i).symm (e i).symm) =
      (embedAt κ i Y).submatrix (Equiv.piCongrRight e).symm (Equiv.piCongrRight e).symm := by
  rw [embedAt_eq_tensorMatrix, embedAt_eq_tensorMatrix, ← tensorMatrix_congr]
  congr 1
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [update_of_ne h]

end Transport

section Conj

variable {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
variable {κ : I → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

/-- Relabelling coordinates carries `LocalAlgebra κ (σ i')` to `LocalAlgebra (κ ∘ σ) i'`. -/
theorem conjAlg_ofEquiv_relabel (σ : I' ≃ I) (i' : I') :
    conjAlg (UnitaryMap.ofEquiv (Equiv.piCongrLeft κ σ).symm) (LocalAlgebra κ (σ i')) =
      LocalAlgebra (fun i' => κ (σ i')) i' := by
  ext X
  rw [mem_conjAlg_ofEquiv, mem_localAlgebra, mem_localAlgebra]
  refine exists_congr fun Y => ?_
  rw [embedAt_relabel, ← submatrix_equiv_inj (Equiv.piCongrLeft κ σ).symm, submatrix_submatrix]
  simp

/-- Matching profiles along `e i : κ i ≃ κ' i` carries each local algebra to the matching one. -/
theorem conjAlg_ofEquiv_congr {κ' : I → Type} [∀ i, Fintype (κ' i)] [∀ i, DecidableEq (κ' i)]
    (e : ∀ i, κ i ≃ κ' i) (i : I) :
    conjAlg (UnitaryMap.ofEquiv (Equiv.piCongrRight e)) (LocalAlgebra κ i) = LocalAlgebra κ' i := by
  ext X
  rw [mem_conjAlg_ofEquiv, mem_localAlgebra, mem_localAlgebra]
  constructor
  · rintro ⟨Y, hY⟩
    refine ⟨Y.submatrix (e i).symm (e i).symm, ?_⟩
    rw [embedAt_congr, hY, submatrix_submatrix]
    simp
  · rintro ⟨Z, rfl⟩
    refine ⟨Z.submatrix (e i) (e i), ?_⟩
    rw [← submatrix_equiv_inj (Equiv.piCongrRight e).symm, ← embedAt_congr, submatrix_submatrix]
    simp

end Conj

end Merismos
