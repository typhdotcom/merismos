module

public import Merismos.Algebra.Criterion

/-!
# Control 3: the block pair `M₂ ⊕ M₂` on `ℂ⁴`

`blockPair` is the algebra of matrices on `Fin 4` vanishing between the blocks `{0, 1}` and
`{2, 3}`. Its commutant and center are the block scalars `diag(a, a, b, b)`, it has two sectors
with `(m, d) = (1, 2)`, `D ⊔ D' = D ≠ M₄`, and its dimensions are those of control 3.

The normal form is exhibited through the coordinate permutation `⟨j, 0, r⟩ ↦ 2 j + r` and is
an instance of the general `SpatialNormalForm`; every other normal form matches it by
`SpatialNormalForm.exists_matching`.

The multiplication map `D ⊗ D' → M₄`, `X ⊗ Y ↦ X Y`, has the nonzero tensor `P ⊗ Q` of the two
sector projections in its kernel, so it is not injective even though `D` and `D'` commute.
-/

@[expose] public section

namespace Merismos.Models

open Matrix Module

open scoped Kronecker TensorProduct

/-- The block of an index of `ℂ⁴`: `{0, 1} ↦ 0`, `{2, 3} ↦ 1`. -/
def blk (i : Fin 4) : Fin 2 := ⟨i.val / 2, by omega⟩

/-- `M₂ ⊕ M₂` on `ℂ⁴`. -/
def blockPair : Alg (Fin 4) where
  carrier := {X | ∀ i j, blk i ≠ blk j → X i j = 0}
  mul_mem' {X Y} hX hY i j hij := by
    simp only [Set.mem_ofPred_eq] at hX hY
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hik : blk i = blk k
    · rw [hY k j (hik ▸ hij), mul_zero]
    · rw [hX i k hik, zero_mul]
  one_mem' i j hij := one_apply_ne fun h => hij (congrArg blk h)
  add_mem' {X Y} hX hY i j hij := by
    simp only [Set.mem_ofPred_eq] at hX hY
    rw [Matrix.add_apply, hX i j hij, hY i j hij, add_zero]
  zero_mem' _ _ _ := rfl
  algebraMap_mem' c i j hij := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
      one_apply_ne fun h => hij (congrArg blk h), smul_zero]
  star_mem' {X} hX i j hij := by
    simp only [Set.mem_ofPred_eq] at hX
    rw [star_apply, hX j i (Ne.symm hij), star_zero]

theorem mem_blockPair {X : Matrix (Fin 4) (Fin 4) ℂ} :
    X ∈ blockPair ↔ ∀ i j, blk i ≠ blk j → X i j = 0 := Iff.rfl

/-- The block scalars `diag(c 0, c 0, c 1, c 1)`. -/
def pairScalars (c : Fin 2 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ := diagonal fun i => c (blk i)

/-- The first sector projection `diag(1, 1, 0, 0)`. -/
def P : Matrix (Fin 4) (Fin 4) ℂ := pairScalars (Pi.single 0 1)

/-- The second sector projection `diag(0, 0, 1, 1)`. -/
def Q : Matrix (Fin 4) (Fin 4) ℂ := pairScalars (Pi.single 1 1)

theorem pairScalars_mem_blockPair (c : Fin 2 → ℂ) : pairScalars c ∈ blockPair :=
  fun _ _ hij => diagonal_apply_ne _ fun h => hij (congrArg blk h)

theorem single_mem_blockPair {i j : Fin 4} (h : blk i = blk j) :
    Matrix.single i j (1 : ℂ) ∈ blockPair := fun a b hab => by
  rw [Matrix.single_apply]
  split_ifs with h'
  · obtain ⟨rfl, rfl⟩ := h'; exact absurd h hab
  · rfl

/-- The commutant of `M₂ ⊕ M₂` is the block scalars `ℂ1 ⊕ ℂ1`. -/
theorem mem_commutant_blockPair {X : Matrix (Fin 4) (Fin 4) ℂ} :
    X ∈ commutant blockPair ↔ ∃ c, pairScalars c = X := by
  constructor
  · intro hX
    have hc : ∀ i j, blk i = blk j → Matrix.single i j 1 * X = X * Matrix.single i j 1 :=
      fun i j h => mem_commutant.1 hX _ (single_mem_blockPair h)
    have hoff : ∀ a b, a ≠ b → X a b = 0 := fun a b hab => by
      have := congrFun (congrFun (hc a a rfl) a) b
      rwa [Matrix.single_mul_apply_same, one_mul,
        Matrix.mul_single_apply_of_ne (hbj := Ne.symm hab)] at this
    have h01 : X 1 1 = X 0 0 := by
      have := congrFun (congrFun (hc 0 1 rfl) 0) 1
      simpa [Matrix.single_mul_apply_same, Matrix.mul_single_apply_same] using this
    have h23 : X 3 3 = X 2 2 := by
      have := congrFun (congrFun (hc 2 3 rfl) 2) 3
      simpa [Matrix.single_mul_apply_same, Matrix.mul_single_apply_same] using this
    refine ⟨![X 0 0, X 2 2], ?_⟩
    ext a b
    by_cases hab : a = b
    · subst hab
      fin_cases a <;> simp [pairScalars, blk, h01, h23]
    · rw [pairScalars, diagonal_apply_ne _ hab, hoff a b hab]
  · rintro ⟨c, rfl⟩
    refine mem_commutant.2 fun Y hY => ?_
    ext i j
    rw [pairScalars, mul_diagonal, diagonal_mul]
    by_cases h : blk i = blk j
    · rw [h, mul_comm]
    · rw [hY i j h, zero_mul, mul_zero]

theorem commutant_blockPair_le : commutant blockPair ≤ blockPair := fun X hX => by
  obtain ⟨c, rfl⟩ := mem_commutant_blockPair.1 hX
  exact pairScalars_mem_blockPair c

/-- The center of `M₂ ⊕ M₂` is the block scalars. -/
theorem mem_center_blockPair {X : Matrix (Fin 4) (Fin 4) ℂ} :
    X ∈ center blockPair ↔ ∃ c, pairScalars c = X := by
  rw [center, inf_of_le_right commutant_blockPair_le, mem_commutant_blockPair]

/-- `D ⊔ D' = D`. -/
theorem blockPair_sup_commutant : blockPair ⊔ commutant blockPair = blockPair :=
  sup_of_le_left commutant_blockPair_le

/-- `D ≠ M₄`. -/
theorem blockPair_ne_top : blockPair ≠ ⊤ := by
  intro h
  have : Matrix.single (0 : Fin 4) 2 (1 : ℂ) ∈ blockPair := h ▸ trivial
  have := this 0 2 (by decide)
  simp at this

/-- The pair `(D, D')` commutes but does not generate `M₄`: commutation does not imply
generation. -/
theorem blockPair_pair_commuting_not_generated :
    Family.Commuting ![blockPair, commutant blockPair] ∧
      Family.generated ![blockPair, commutant blockPair] ≠ ⊤ := by
  refine ⟨fun i j hij X hX Y hY => ?_, fun h => blockPair_ne_top (eq_top_iff.2 ?_)⟩
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact mem_commutant.1 hY X hX
    · exact (mem_commutant.1 hX Y hY).symm
    · exact absurd rfl hij
  · rw [← h, Family.generated]
    refine iSup_le fun i => ?_
    fin_cases i
    · exact le_rfl
    · exact commutant_blockPair_le

/-- Hence the center is not the scalars, as the general criterion requires. -/
theorem blockPair_center_ne_bot : center blockPair ≠ ⊥ := fun h =>
  blockPair_ne_top (blockPair_sup_commutant ▸ (sup_commutant_eq_top_iff _).2 h)

/-! ### The normal form -/

/-- The coordinate permutation `⟨j, 0, r⟩ ↦ 2 j + r`. -/
def coordEquiv : (Σ _ : Fin 2, Fin 1 × Fin 2) ≃ Fin 4 :=
  (Equiv.sigmaEquivProd (Fin 2) (Fin 1 × Fin 2)).trans
    ((Equiv.prodCongr (Equiv.refl _) (Equiv.uniqueProd (Fin 2) (Fin 1))).trans finProdFinEquiv)

theorem blk_coordEquiv (k : Σ _ : Fin 2, Fin 1 × Fin 2) : blk (coordEquiv k) = k.1 := by
  obtain ⟨j, a, r⟩ := k
  fin_cases j <;> fin_cases a <;> fin_cases r <;> decide

/-- The permutation unitary of `coordEquiv`. -/
def coordV : Matrix (Σ _ : Fin 2, Fin 1 × Fin 2) (Fin 4) ℂ :=
  (1 : Matrix (Fin 4) (Fin 4) ℂ).submatrix coordEquiv id

theorem coordV_conj (X : Matrix (Fin 4) (Fin 4) ℂ) :
    coordV * X * coordVᴴ = X.submatrix coordEquiv coordEquiv := by
  ext k l
  simp [coordV, Matrix.mul_apply, Matrix.one_apply]

theorem coordV_star_mul_self : coordVᴴ * coordV = 1 := by
  rw [coordV, conjTranspose_submatrix, conjTranspose_one,
    show (1 : Matrix (Fin 4) (Fin 4) ℂ).submatrix id coordEquiv * (1 : Matrix _ _ ℂ).submatrix
      coordEquiv id = ((1 : Matrix (Fin 4) (Fin 4) ℂ) * 1).submatrix id id from
      submatrix_mul_equiv _ _ _ coordEquiv _, Matrix.mul_one, submatrix_id_id]

theorem coordV_mul_star_self : coordV * coordVᴴ = 1 := by
  rw [coordV, conjTranspose_submatrix, conjTranspose_one,
    show (1 : Matrix (Fin 4) (Fin 4) ℂ).submatrix coordEquiv id * (1 : Matrix _ _ ℂ).submatrix
      id coordEquiv = ((1 : Matrix (Fin 4) (Fin 4) ℂ) * 1).submatrix coordEquiv coordEquiv from
      submatrix_mul_equiv _ _ _ (Equiv.refl _) _, Matrix.mul_one, submatrix_one_equiv]

theorem coordV_conj_pairScalars (c : Fin 2 → ℂ) :
    coordV * pairScalars c * coordVᴴ =
      (blockScalar c : Matrix (Σ _ : Fin 2, Fin 1 × Fin 2) (Σ _ : Fin 2, Fin 1 × Fin 2) ℂ) := by
  rw [coordV_conj]
  ext k l
  simp only [submatrix_apply, pairScalars, diagonal_apply, blockScalar_apply,
    coordEquiv.apply_eq_iff_eq, blk_coordEquiv]

theorem coordV_conj_mem {X : Matrix (Fin 4) (Fin 4) ℂ} (hX : X ∈ blockPair) :
    coordV * X * coordVᴴ ∈ blockDiagonal fun _ : Fin 2 => oneKronecker 1 2 := by
  refine mem_blockDiagonal_oneKronecker.2
    ⟨fun j => Matrix.of fun r r' => X (coordEquiv ⟨j, 0, r⟩) (coordEquiv ⟨j, 0, r'⟩), ?_⟩
  rw [coordV_conj]
  ext ⟨j, a, r⟩ ⟨j', a', r'⟩
  rw [submatrix_apply, oneKron]
  by_cases hj : j = j'
  · subst hj
    obtain rfl : a = 0 := Subsingleton.elim _ _
    obtain rfl : a' = 0 := Subsingleton.elim _ _
    rw [blockDiagonal'_apply_eq, kronecker_apply, one_apply_eq, one_mul, of_apply]
  · rw [blockDiagonal'_apply_ne _ _ _ hj]
    exact (hX (coordEquiv ⟨j, a, r⟩) (coordEquiv ⟨j', a', r'⟩)
      (by rw [blk_coordEquiv, blk_coordEquiv]; exact hj)).symm

theorem coordV_image :
    (fun X => coordV * X * coordVᴴ) '' (blockPair : Set (Matrix (Fin 4) (Fin 4) ℂ)) =
        blockDiagonal (fun _ : Fin 2 => oneKronecker 1 2) ∧
      (fun X => coordV * X * coordVᴴ) '' (commutant blockPair : Set (Matrix (Fin 4) (Fin 4) ℂ)) =
        blockDiagonal (fun _ : Fin 2 => kroneckerOne 1 2) :=
  image_eq_of_subset coordV_star_mul_self coordV_mul_star_self (fun _ hX => coordV_conj_mem hX)
    (fun X hX => by
      obtain ⟨c, rfl⟩ := mem_commutant_blockPair.1 hX
      rw [coordV_conj_pairScalars]
      exact blockScalar_mem_kroneckerOne c)
    fun _ ha _ hb => commute_of_mem_blockDiagonal ha hb

/-- The explicit normal form of `M₂ ⊕ M₂`: two sectors, each with `(m, d) = (1, 2)`. -/
noncomputable abbrev normalForm : SpatialNormalForm blockPair :=
  SpatialNormalForm.mk (J := Fin 2) (m := fun _ => 1) (d := fun _ => 2) (fun _ => Nat.one_pos)
    (fun _ => Nat.two_pos) coordV coordV_star_mul_self coordV_mul_star_self
    (fun j => coordVᴴ * blockIndicator j * coordV)
    (isMinimalCentralProjection_sector (fun _ => Nat.one_pos) (fun _ => Nat.two_pos)
      coordV_star_mul_self coordV_mul_star_self coordV_image.1 coordV_image.2)
    (fun _ => conj_conj_symm coordV_mul_star_self _) coordV_image.1 coordV_image.2

theorem normalForm_sector_zero : normalForm.sector (0 : Fin 2) = P := by
  change coordVᴴ * blockScalar (Pi.single 0 1) * coordV = P
  rw [← coordV_conj_pairScalars, conj_symm_conj coordV_star_mul_self, P]

theorem normalForm_sector_one : normalForm.sector (1 : Fin 2) = Q := by
  change coordVᴴ * blockScalar (Pi.single 1 1) * coordV = Q
  rw [← coordV_conj_pairScalars, conj_symm_conj coordV_star_mul_self, Q]

/-- Control 3 through the general normal form: two sectors with `(m, d) = (1, 2)`. -/
theorem blockPair_normalForm :
    ∃ nf : SpatialNormalForm blockPair, Nonempty (nf.J ≃ Fin 2) ∧ ∀ j, nf.m j = 1 ∧ nf.d j = 2 :=
  ⟨normalForm, ⟨Equiv.refl _⟩, fun _ => ⟨rfl, rfl⟩⟩

/-- Every normal form of `M₂ ⊕ M₂` has two sectors, each with `(m, d) = (1, 2)`. -/
theorem blockPair_normalForm_unique (nf : SpatialNormalForm blockPair) :
    Nonempty (nf.J ≃ Fin 2) ∧ ∀ j, nf.m j = 1 ∧ nf.d j = 2 := by
  obtain ⟨e, he⟩ := nf.exists_matching normalForm
  exact ⟨⟨e⟩, fun j => ⟨((he j).2.1).symm, ((he j).2.2).symm⟩⟩

/-- The minimal central projections of `M₂ ⊕ M₂` are exactly `P` and `Q`. -/
theorem isMinimalCentralProjection_blockPair_iff {p : Matrix (Fin 4) (Fin 4) ℂ} :
    IsMinimalCentralProjection blockPair p ↔ p = P ∨ p = Q := by
  constructor
  · intro hp
    obtain ⟨j, rfl⟩ := normalForm.exists_sector_eq hp
    fin_cases j
    · exact Or.inl normalForm_sector_zero
    · exact Or.inr normalForm_sector_one
  · rintro (rfl | rfl)
    · rw [← normalForm_sector_zero]; exact normalForm.sector_minimal (0 : Fin 2)
    · rw [← normalForm_sector_one]; exact normalForm.sector_minimal (1 : Fin 2)

/-! ### Dimensions -/

theorem finrank_blockPair : finrank ℂ blockPair = 8 := by
  rw [normalForm.finrank_eq_sum]; rfl

theorem finrank_commutant_blockPair : finrank ℂ (commutant blockPair) = 2 := by
  rw [normalForm.finrank_commutant_eq_sum]; rfl

theorem finrank_center_blockPair : finrank ℂ (center blockPair) = 2 := by
  rw [normalForm.finrank_center]; rfl

theorem finrank_corner_P : finrank ℂ (corner blockPair P) = 4 := by
  rw [← normalForm_sector_zero, normalForm.finrank_corner]; rfl

theorem finrank_corner_Q : finrank ℂ (corner blockPair Q) = 4 := by
  rw [← normalForm_sector_one, normalForm.finrank_corner]; rfl

theorem rank_P : P.rank = 2 := by
  rw [← normalForm_sector_zero, normalForm.rank_sector]; rfl

theorem rank_Q : Q.rank = 2 := by
  rw [← normalForm_sector_one, normalForm.rank_sector]; rfl

/-! ### The tensor kernel -/

theorem P_mem : P ∈ blockPair := pairScalars_mem_blockPair _

theorem Q_mem_commutant : Q ∈ commutant blockPair := mem_commutant_blockPair.2 ⟨_, rfl⟩

theorem Q_eq_one_sub_P : Q = 1 - P := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P, Q, pairScalars, blk]

theorem P_mul_Q : P * Q = 0 := by
  rw [P, Q, pairScalars, pairScalars, diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blk]

/-- The multiplication map `D ⊗[ℂ] D' → M₄`. -/
noncomputable def mulMap : blockPair ⊗[ℂ] commutant blockPair →ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  Algebra.TensorProduct.lift blockPair.subtype.toAlgHom (commutant blockPair).subtype.toAlgHom
    fun X Y => mem_commutant.1 Y.2 X X.2

theorem mulMap_tmul (X : blockPair) (Y : commutant blockPair) :
    mulMap (X ⊗ₜ Y) = (X : Matrix (Fin 4) (Fin 4) ℂ) * Y :=
  Algebra.TensorProduct.lift_tmul _ _ _ X Y

/-- The tensor `P ⊗ Q` is nonzero: the product of the `(0,0)` entry of the first factor and the
`(2,2)` entry of the second is a bilinear functional taking the value `1` on it. -/
theorem P_tmul_Q_ne_zero :
    ((⟨P, P_mem⟩ : blockPair) ⊗ₜ[ℂ] (⟨Q, Q_mem_commutant⟩ : commutant blockPair)) ≠ 0 := by
  let f : blockPair →ₗ[ℂ] ℂ :=
    { toFun := fun X => (X : Matrix (Fin 4) (Fin 4) ℂ) 0 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let g : commutant blockPair →ₗ[ℂ] ℂ :=
    { toFun := fun Y => (Y : Matrix (Fin 4) (Fin 4) ℂ) 2 2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  intro h
  have := congrArg (TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ f g)) h
  rw [TensorProduct.lift.tmul, map_zero, LinearMap.compl₁₂_apply, LinearMap.mul_apply'] at this
  change P 0 0 * Q 2 2 = 0 at this
  simp [P, Q, pairScalars, blk] at this

/-- **The tensor kernel of control 3.** The multiplication map sends the nonzero tensor `P ⊗ Q`
to `P Q = 0`. -/
theorem blockPair_tensor_kernel :
    ((⟨P, P_mem⟩ : blockPair) ⊗ₜ[ℂ] (⟨Q, Q_mem_commutant⟩ : commutant blockPair)) ≠ 0 ∧
      mulMap ((⟨P, P_mem⟩ : blockPair) ⊗ₜ[ℂ] (⟨Q, Q_mem_commutant⟩ : commutant blockPair)) = 0 :=
  ⟨P_tmul_Q_ne_zero, by rw [mulMap_tmul]; exact P_mul_Q⟩

end Merismos.Models
