module

public import Merismos.Algebra.AdaptedBasis
public import Merismos.Algebra.Blocks
public import Merismos.Algebra.DoubleCommutant

/-!
# The spatial normal form

For every `D : Alg n` on a nonempty finite index type there are finite nonempty sectors `J`,
positive multiplicities `m j` and block sizes `d j`, and a rectangular unitary
`V : Matrix (Σ j, Fin (m j) × Fin (d j)) n ℂ` with

```text
V D  V* = ⨁ⱼ 1_{m j} ⊗ M_{d j}(ℂ),
V D' V* = ⨁ⱼ M_{m j}(ℂ) ⊗ 1_{d j},
```

as equalities of embedded sets with independent choices in each block. The sector projections
`V* (indicator of block j) V` are exactly the minimal nonzero central projections of `D`.

The construction reads `V` off an orthonormal basis adapted to `D` acting on
`EuclideanSpace ℂ n` (`Merismos.Operator.exists_adaptedBasis`). That basis gives the two
inclusions; the double commutant theorem and the commutation of the two block algebras turn
them into equalities.
-/

@[expose] public section

namespace Merismos

open Matrix Module Operator

open scoped InnerProductSpace Kronecker

section Conj

variable {n ι : Type} [Fintype n] [Fintype ι] {V : Matrix ι n ℂ}

theorem conj_mul [DecidableEq n] (h : Vᴴ * V = 1) (X Y : Matrix n n ℂ) :
    V * (X * Y) * Vᴴ = (V * X * Vᴴ) * (V * Y * Vᴴ) := by
  rw [show (V * X * Vᴴ) * (V * Y * Vᴴ) = V * X * (Vᴴ * V) * Y * Vᴴ by
    simp only [Matrix.mul_assoc], h, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

theorem conj_conj_symm [DecidableEq ι] (h : V * Vᴴ = 1) (Y : Matrix ι ι ℂ) :
    V * (Vᴴ * Y * V) * Vᴴ = Y := by
  rw [show V * (Vᴴ * Y * V) * Vᴴ = (V * Vᴴ) * Y * (V * Vᴴ) by simp only [Matrix.mul_assoc], h,
    Matrix.one_mul, Matrix.mul_one]

theorem conj_symm_conj [DecidableEq n] (h : Vᴴ * V = 1) (X : Matrix n n ℂ) :
    Vᴴ * (V * X * Vᴴ) * V = X := by
  rw [show Vᴴ * (V * X * Vᴴ) * V = (Vᴴ * V) * X * (Vᴴ * V) by simp only [Matrix.mul_assoc], h,
    Matrix.one_mul, Matrix.mul_one]

theorem conj_injective [DecidableEq n] (h : Vᴴ * V = 1) :
    Function.Injective fun X : Matrix n n ℂ => V * X * Vᴴ := by
  intro X X' hX
  have := congrArg (fun Y => Vᴴ * Y * V) hX
  simpa only [conj_symm_conj h] using this

omit [Fintype ι] in
theorem star_conj (X : Matrix n n ℂ) : star (V * X * Vᴴ) = V * star X * Vᴴ := by
  simp only [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

omit [Fintype n] in
theorem star_conj_symm (Y : Matrix ι ι ℂ) : star (Vᴴ * Y * V) = Vᴴ * star Y * V := by
  simp only [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem isIdempotentElem_conj_symm [DecidableEq ι] (h : V * Vᴴ = 1) {B : Matrix ι ι ℂ}
    (hB : IsIdempotentElem B) : IsIdempotentElem (Vᴴ * B * V) := by
  rw [IsIdempotentElem, show Vᴴ * B * V * (Vᴴ * B * V) = Vᴴ * (B * (V * Vᴴ) * B) * V by
    simp only [Matrix.mul_assoc], h, Matrix.mul_one, hB.eq]

theorem rank_conj_symm [DecidableEq ι] (h : V * Vᴴ = 1) (Y : Matrix ι ι ℂ) :
    (Vᴴ * Y * V).rank = Y.rank := by
  refine le_antisymm ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)) ?_
  conv_lhs => rw [← conj_conj_symm h Y]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

/-- Conjugation by a rectangular unitary as a linear equivalence. -/
noncomputable def conjLinearEquiv [DecidableEq n] [DecidableEq ι] (h₁ : Vᴴ * V = 1)
    (h₂ : V * Vᴴ = 1) : Matrix n n ℂ ≃ₗ[ℂ] Matrix ι ι ℂ where
  toFun X := V * X * Vᴴ
  invFun Y := Vᴴ * Y * V
  map_add' X X' := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
  left_inv := conj_symm_conj h₁
  right_inv := conj_conj_symm h₂

theorem card_eq_of_unitary [DecidableEq n] [DecidableEq ι] (h₁ : Vᴴ * V = 1)
    (h₂ : V * Vᴴ = 1) : Fintype.card n = Fintype.card ι := by
  refine le_antisymm ?_ ?_
  · calc Fintype.card n = (Vᴴ * V).rank := by rw [h₁, rank_one]
      _ ≤ V.rank := rank_mul_le_right _ _
      _ ≤ Fintype.card ι := rank_le_card_height V
  · calc Fintype.card ι = (V * Vᴴ).rank := by rw [h₂, rank_one]
      _ ≤ V.rank := rank_mul_le_left _ _
      _ ≤ Fintype.card n := rank_le_card_width V

omit [Fintype ι] in
theorem conj_mem_of_image_eq {S : Set (Matrix n n ℂ)} {T : Set (Matrix ι ι ℂ)}
    (h : (fun X => V * X * Vᴴ) '' S = T) {X : Matrix n n ℂ} (hX : X ∈ S) : V * X * Vᴴ ∈ T :=
  h ▸ Set.mem_image_of_mem _ hX

theorem conj_symm_mem_of_image_eq [DecidableEq n] (h₁ : Vᴴ * V = 1) {S : Set (Matrix n n ℂ)}
    {T : Set (Matrix ι ι ℂ)} (h : (fun X => V * X * Vᴴ) '' S = T) {Y : Matrix ι ι ℂ}
    (hY : Y ∈ T) : Vᴴ * Y * V ∈ S := by
  rw [← h] at hY
  obtain ⟨X, hX, rfl⟩ := hY
  rwa [conj_symm_conj h₁]

/-- If conjugation by a rectangular unitary maps `D` into a set `𝒜` and `D'` into a set `ℬ`
commuting with `𝒜`, then both inclusions are equalities. The second inclusion is upgraded by
the definition of the commutant, the first by double commutation. -/
theorem image_eq_of_subset [DecidableEq n] [DecidableEq ι] (h₁ : Vᴴ * V = 1) (h₂ : V * Vᴴ = 1)
    {D : Alg n} {𝒜 ℬ : Set (Matrix ι ι ℂ)} (hA : ∀ X ∈ D, V * X * Vᴴ ∈ 𝒜)
    (hB : ∀ X ∈ commutant D, V * X * Vᴴ ∈ ℬ) (hcomm : ∀ a ∈ 𝒜, ∀ b ∈ ℬ, a * b = b * a) :
    (fun X => V * X * Vᴴ) '' (D : Set (Matrix n n ℂ)) = 𝒜 ∧
      (fun X => V * X * Vᴴ) '' (commutant D : Set (Matrix n n ℂ)) = ℬ := by
  have hB' : ℬ ⊆ (fun X => V * X * Vᴴ) '' (commutant D : Set (Matrix n n ℂ)) := by
    intro b hb
    refine ⟨Vᴴ * b * V, mem_commutant.2 fun Y hY => conj_injective h₁ ?_, conj_conj_symm h₂ b⟩
    simp only [conj_mul h₁, conj_conj_symm h₂]
    exact hcomm _ (hA Y hY) b hb
  have hA' : 𝒜 ⊆ (fun X => V * X * Vᴴ) '' (D : Set (Matrix n n ℂ)) := by
    intro a ha
    refine ⟨Vᴴ * a * V, ?_, conj_conj_symm h₂ a⟩
    rw [SetLike.mem_coe, ← commutant_commutant D]
    refine mem_commutant.2 fun Y hY => conj_injective h₁ ?_
    simp only [conj_mul h₁, conj_conj_symm h₂]
    exact (hcomm a ha _ (hB Y hY)).symm
  exact ⟨subset_antisymm (Set.image_subset_iff.2 hA) hA',
    subset_antisymm (Set.image_subset_iff.2 hB) hB'⟩

end Conj

variable {n : Type} [Fintype n] [DecidableEq n]

/-- `p` is a minimal nonzero central projection of `D`. -/
structure IsMinimalCentralProjection (D : Alg n) (p : Matrix n n ℂ) : Prop where
  mem_center : p ∈ center D
  isStarProjection : IsStarProjection p
  ne_zero : p ≠ 0
  minimal : ∀ q ∈ center D, IsStarProjection q → q * p = q → q = 0 ∨ q = p

/-- The corner `p D p`, a subspace of `Matrix n n ℂ` with unit `p`; not a unital subalgebra of
the ambient algebra unless `p = 1`. -/
def corner (D : Alg n) (p : Matrix n n ℂ) : Submodule ℂ (Matrix n n ℂ) :=
  (Subalgebra.toSubmodule D.toSubalgebra).map (LinearMap.mulLeft ℂ p ∘ₗ LinearMap.mulRight ℂ p)

theorem mem_corner {D : Alg n} {p X : Matrix n n ℂ} :
    X ∈ corner D p ↔ ∃ Y ∈ D, p * Y * p = X := by
  simp [corner, Matrix.mul_assoc]

/-- The spatial normal form of `D`: sectors, multiplicities, block sizes,
a rectangular unitary, the identification of each sector with a minimal central projection, and
the block forms of `D` and `D'`. -/
structure SpatialNormalForm (D : Alg n) where
  /-- The sectors. -/
  J : Type
  [fintypeJ : Fintype J]
  [decEqJ : DecidableEq J]
  [nonemptyJ : Nonempty J]
  /-- The representation multiplicities. -/
  m : J → ℕ
  /-- The block sizes. -/
  d : J → ℕ
  m_pos : ∀ j, 0 < m j
  d_pos : ∀ j, 0 < d j
  /-- The coordinate unitary `H ≃ᵤ ⨁ⱼ ℂ^{m j} ⊗ ℂ^{d j}`. -/
  V : Matrix (Σ j, Fin (m j) × Fin (d j)) n ℂ
  star_mul_self : Vᴴ * V = 1
  mul_star_self : V * Vᴴ = 1
  /-- The sector projections on `H`. -/
  sector : J → Matrix n n ℂ
  sector_minimal : ∀ j, IsMinimalCentralProjection D (sector j)
  sector_eq : ∀ j, V * sector j * Vᴴ = blockIndicator j
  algebra_eq : (fun X => V * X * Vᴴ) '' (D : Set (Matrix n n ℂ)) =
    blockDiagonal fun j => oneKronecker (m j) (d j)
  commutant_eq : (fun X => V * X * Vᴴ) '' (commutant D : Set (Matrix n n ℂ)) =
    blockDiagonal fun j => kroneckerOne (m j) (d j)

attribute [instance] SpatialNormalForm.fintypeJ SpatialNormalForm.decEqJ
  SpatialNormalForm.nonemptyJ

section Coordinates

/-! Consequences of the two image equalities, for any coordinate unitary. -/

variable {J : Type} [Fintype J] [DecidableEq J] {m d : J → ℕ}
  {V : Matrix (Σ j, Fin (m j) × Fin (d j)) n ℂ} {D : Alg n}

local notation "𝒜" => blockDiagonal fun j => oneKronecker (m j) (d j)
local notation "ℬ" => blockDiagonal fun j => kroneckerOne (m j) (d j)

omit [Fintype J] in
theorem conj_center (hm : ∀ j, 0 < m j)
    (hA : (fun X => V * X * Vᴴ) '' (D : Set (Matrix n n ℂ)) = 𝒜)
    (hB : (fun X => V * X * Vᴴ) '' (commutant D : Set (Matrix n n ℂ)) = ℬ) {X}
    (hX : X ∈ center D) : ∃ c, blockScalar c = V * X * Vᴴ :=
  exists_blockScalar_of_mem hm (conj_mem_of_image_eq hA hX.1) (conj_mem_of_image_eq hB hX.2)

theorem conj_symm_blockScalar_mem_center (h₁ : Vᴴ * V = 1)
    (hA : (fun X => V * X * Vᴴ) '' (D : Set (Matrix n n ℂ)) = 𝒜)
    (hB : (fun X => V * X * Vᴴ) '' (commutant D : Set (Matrix n n ℂ)) = ℬ) (c : J → ℂ) :
    Vᴴ * blockScalar c * V ∈ center D :=
  ⟨conj_symm_mem_of_image_eq h₁ hA (blockScalar_mem_oneKronecker c),
    conj_symm_mem_of_image_eq h₁ hB (blockScalar_mem_kroneckerOne c)⟩

/-- A central star projection is, in coordinates, a block scalar with values `0` and `1`. -/
theorem conj_isStarProjection_center (hm : ∀ j, 0 < m j) (hd : ∀ j, 0 < d j)
    (h₁ : Vᴴ * V = 1) (hA : (fun X => V * X * Vᴴ) '' (D : Set (Matrix n n ℂ)) = 𝒜)
    (hB : (fun X => V * X * Vᴴ) '' (commutant D : Set (Matrix n n ℂ)) = ℬ) {q}
    (hq : q ∈ center D) (hqp : IsStarProjection q) :
    ∃ c : J → ℂ, blockScalar c = V * q * Vᴴ ∧ ∀ j, c j = 0 ∨ c j = 1 := by
  have : ∀ j, Nonempty (Fin (m j) × Fin (d j)) := fun j => ⟨(⟨0, hm j⟩, ⟨0, hd j⟩)⟩
  obtain ⟨c, hc⟩ := conj_center hm hA hB hq
  refine ⟨c, hc, fun j => ?_⟩
  have hcc : c * c = c := by
    apply blockScalar_injective (ι := fun j => Fin (m j) × Fin (d j))
    rw [← blockScalar_mul, hc, ← conj_mul h₁, hqp.isIdempotentElem.eq]
  have hj : c j * c j = c j * 1 := by rw [mul_one]; exact congrFun hcc j
  by_cases h : c j = 0
  · exact Or.inl h
  · exact Or.inr (mul_left_cancel₀ h hj)

theorem isMinimalCentralProjection_sector (hm : ∀ j, 0 < m j) (hd : ∀ j, 0 < d j)
    (h₁ : Vᴴ * V = 1) (h₂ : V * Vᴴ = 1)
    (hA : (fun X => V * X * Vᴴ) '' (D : Set (Matrix n n ℂ)) = 𝒜)
    (hB : (fun X => V * X * Vᴴ) '' (commutant D : Set (Matrix n n ℂ)) = ℬ) (j : J) :
    IsMinimalCentralProjection D (Vᴴ * blockIndicator j * V) := by
  have hne : ∀ j, Nonempty (Fin (m j) × Fin (d j)) := fun j => ⟨(⟨0, hm j⟩, ⟨0, hd j⟩)⟩
  refine ⟨conj_symm_blockScalar_mem_center h₁ hA hB _, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact isIdempotentElem_conj_symm h₂ (isIdempotentElem_blockIndicator j)
  · rw [IsSelfAdjoint, star_conj_symm, star_blockIndicator]
  · intro h0
    apply blockIndicator_ne_zero (ι := fun j => Fin (m j) × Fin (d j)) j
    rw [← conj_conj_symm h₂ (blockIndicator j), h0, Matrix.mul_zero, Matrix.zero_mul]
  · intro q hq hqp hqle
    obtain ⟨c, hc, h01⟩ := conj_isStarProjection_center hm hd h₁ hA hB hq hqp
    have hc' : c = c * Pi.single j 1 := by
      apply blockScalar_injective (ι := fun j => Fin (m j) × Fin (d j))
      rw [← blockScalar_mul, hc, ← blockIndicator, ← conj_conj_symm h₂ (blockIndicator j),
        ← conj_mul h₁, hqle]
    rcases h01 j with h | h
    · left
      have : c = 0 := by
        rw [hc']; funext j'; by_cases hj : j' = j
        · subst hj; simp [h]
        · simp [hj]
      apply conj_injective h₁
      simp only [← hc, this, Matrix.mul_zero, Matrix.zero_mul]
      rw [blockScalar_eq_diagonal]; simp
    · right
      have : c = Pi.single j 1 := by
        rw [hc']; funext j'; by_cases hj : j' = j
        · subst hj; simp [h]
        · simp [hj]
      rw [← conj_symm_conj h₁ q, ← hc, this, blockIndicator]

/-- Every minimal nonzero central projection of `D` is a sector projection. -/
theorem exists_sector_eq (hm : ∀ j, 0 < m j) (hd : ∀ j, 0 < d j) (h₁ : Vᴴ * V = 1)
    (h₂ : V * Vᴴ = 1) (hA : (fun X => V * X * Vᴴ) '' (D : Set (Matrix n n ℂ)) = 𝒜)
    (hB : (fun X => V * X * Vᴴ) '' (commutant D : Set (Matrix n n ℂ)) = ℬ) {p}
    (hp : IsMinimalCentralProjection D p) : ∃ j, Vᴴ * blockIndicator j * V = p := by
  obtain ⟨c, hc, h01⟩ := conj_isStarProjection_center hm hd h₁ hA hB hp.mem_center
    hp.isStarProjection
  obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hp.ne_zero
    apply conj_injective h₁
    simp only [← hc, show c = 0 from funext hall, Matrix.mul_zero, Matrix.zero_mul]
    rw [blockScalar_eq_diagonal]; simp
  have hcj : c j = 1 := (h01 j).resolve_left hj
  have hsec := isMinimalCentralProjection_sector hm hd h₁ h₂ hA hB j
  refine ⟨j, (hp.minimal _ hsec.mem_center hsec.isStarProjection ?_).resolve_left
    hsec.ne_zero⟩
  apply conj_injective h₁
  simp only
  rw [conj_mul h₁, conj_conj_symm h₂, ← hc, blockIndicator, blockScalar_mul]
  congr 1
  funext j'
  by_cases h : j' = j
  · subst h; simp [hcj]
  · simp [h]

end Coordinates

section Existence

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The coordinate matrix of an orthonormal basis of `EuclideanSpace ℂ n`; its rows are the
conjugated basis vectors. -/
noncomputable def basisMatrix (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ n)) : Matrix ι n ℂ :=
  Matrix.of fun k i => star ((b k).ofLp i)

omit [DecidableEq ι] in
theorem basisMatrix_conj (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ n)) (X : Matrix n n ℂ)
    (k l : ι) : (basisMatrix b * X * (basisMatrix b)ᴴ) k l = ⟪b k, toOpEquiv n X (b l)⟫_ℂ := by
  simp only [basisMatrix, Matrix.mul_apply, conjTranspose_apply, of_apply, star_star,
    EuclideanSpace.inner_eq_star_dotProduct, toOpEquiv, Matrix.ofLp_toEuclideanCLM, dotProduct,
    mulVec, Pi.star_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  ring

theorem basisMatrix_mul_conjTranspose (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ n)) :
    basisMatrix b * (basisMatrix b)ᴴ = 1 := by
  ext k l
  have := basisMatrix_conj b 1 k l
  rw [Matrix.mul_one] at this
  rw [this, map_one, one_apply_eq_self, orthonormal_iff_ite.1 b.orthonormal,
    Matrix.one_apply]

omit [DecidableEq ι] in
theorem conjTranspose_mul_basisMatrix (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ n)) :
    (basisMatrix b)ᴴ * basisMatrix b = 1 := by
  ext i i'
  have := b.sum_inner_mul_inner (EuclideanSpace.single i 1) (EuclideanSpace.single i' 1)
  simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, map_one,
    one_mul, PiLp.single_apply] at this
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [basisMatrix, conjTranspose_apply, of_apply, star_star]
  have h' : ∑ x, (b x).ofLp i * star ((b x).ofLp i') = if i = i' then 1 else 0 := by
    rw [show (fun x => (b x).ofLp i * star ((b x).ofLp i')) =
      fun x => (b x).ofLp i * (starRingEnd ℂ) ((b x).ofLp i') from rfl, this]
    by_cases h : i = i'
    · subst h; simp
    · simp [h, Ne.symm h]
  exact h'

/-- **The spatial normal form.** Every embedded algebra on a nonempty finite index type has one. -/
theorem spatialNormalForm [Nonempty n] (D : Alg n) : Nonempty (SpatialNormalForm D) := by
  obtain ⟨β⟩ := exists_adaptedBasis (toOp D)
  have h₂ : basisMatrix β.b * (basisMatrix β.b)ᴴ = 1 := basisMatrix_mul_conjTranspose β.b
  have h₁ : (basisMatrix β.b)ᴴ * basisMatrix β.b = 1 := conjTranspose_mul_basisMatrix β.b
  have hA : ∀ X ∈ D, basisMatrix β.b * X * (basisMatrix β.b)ᴴ ∈
      blockDiagonal fun j => oneKronecker (β.m j) (β.d j) := by
    intro X hX
    obtain ⟨Y, hY⟩ := β.alg _ (toOp_mem_toOp.2 hX)
    refine mem_blockDiagonal_oneKronecker.2 ⟨Y, ?_⟩
    ext k l
    rw [basisMatrix_conj, hY]
    rfl
  have hB : ∀ X ∈ commutant D, basisMatrix β.b * X * (basisMatrix β.b)ᴴ ∈
      blockDiagonal fun j => kroneckerOne (β.m j) (β.d j) := by
    intro X hX
    obtain ⟨Z, hZ⟩ := β.comm _ (by rw [← toOp_commutant]; exact toOp_mem_toOp.2 hX)
    refine mem_blockDiagonal_kroneckerOne.2 ⟨Z, ?_⟩
    ext k l
    rw [basisMatrix_conj, hZ]
    rfl
  obtain ⟨hAeq, hBeq⟩ := image_eq_of_subset h₁ h₂ hA hB fun _ ha _ hb =>
    commute_of_mem_blockDiagonal ha hb
  exact ⟨SpatialNormalForm.mk (J := β.J) (m := β.m) (d := β.d) β.m_pos β.d_pos
    (basisMatrix β.b) h₁ h₂ (fun j => (basisMatrix β.b)ᴴ * blockIndicator j * basisMatrix β.b)
    (isMinimalCentralProjection_sector β.m_pos β.d_pos h₁ h₂ hAeq hBeq)
    (fun j => conj_conj_symm h₂ _) hAeq hBeq⟩

end Existence

namespace SpatialNormalForm

variable {D : Alg n} (nf : SpatialNormalForm D)

theorem sector_eq_conj (j : nf.J) : nf.sector j = nf.Vᴴ * blockIndicator j * nf.V := by
  rw [← nf.sector_eq j, conj_symm_conj nf.star_mul_self]

theorem sector_injective : Function.Injective nf.sector := by
  have : ∀ j, Nonempty (Fin (nf.m j) × Fin (nf.d j)) := fun j =>
    ⟨(⟨0, nf.m_pos j⟩, ⟨0, nf.d_pos j⟩)⟩
  intro j j' h
  apply blockIndicator_injective (ι := fun j => Fin (nf.m j) × Fin (nf.d j))
  rw [← nf.sector_eq, ← nf.sector_eq, h]

/-- Every minimal nonzero central projection is a sector. -/
theorem exists_sector_eq {p : Matrix n n ℂ} (hp : IsMinimalCentralProjection D p) :
    ∃ j, nf.sector j = p := by
  obtain ⟨j, hj⟩ := Merismos.exists_sector_eq nf.m_pos nf.d_pos nf.star_mul_self
    nf.mul_star_self nf.algebra_eq nf.commutant_eq hp
  exact ⟨j, by rw [sector_eq_conj, hj]⟩

/-- The sectors of a normal form are exactly the minimal nonzero central projections of `D`. -/
noncomputable def sectorEquiv : nf.J ≃ {p : Matrix n n ℂ // IsMinimalCentralProjection D p} :=
  Equiv.ofBijective (fun j => ⟨nf.sector j, nf.sector_minimal j⟩)
    ⟨fun _ _ h => nf.sector_injective (congrArg Subtype.val h),
      fun ⟨_, hp⟩ => (nf.exists_sector_eq hp).imp fun _ hj => Subtype.ext hj⟩

theorem sectorEquiv_apply (j : nf.J) : (nf.sectorEquiv j : Matrix n n ℂ) = nf.sector j := rfl

/-- `dim_ℂ H = Σⱼ mⱼ dⱼ`. -/
theorem card_eq_sum : Fintype.card n = ∑ j, nf.m j * nf.d j := by
  rw [card_eq_of_unitary nf.star_mul_self nf.mul_star_self, Fintype.card_sigma]
  simp

/-- `rank_H (p_j) = mⱼ dⱼ`. -/
theorem rank_sector (j : nf.J) : (nf.sector j).rank = nf.m j * nf.d j := by
  rw [sector_eq_conj, rank_conj_symm nf.mul_star_self, rank_blockIndicator]
  simp

theorem map_algebra :
    (Subalgebra.toSubmodule D.toSubalgebra).map
        (conjLinearEquiv nf.star_mul_self nf.mul_star_self : Matrix n n ℂ →ₗ[ℂ] _) =
      LinearMap.range (oneKronLin nf.m nf.d) := by
  ext Y
  simp only [Submodule.mem_map, LinearMap.mem_range]
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact mem_blockDiagonal_oneKronecker.1 (conj_mem_of_image_eq nf.algebra_eq hX)
  · rintro ⟨Yb, rfl⟩
    exact ⟨_, conj_symm_mem_of_image_eq nf.star_mul_self nf.algebra_eq
      (mem_blockDiagonal_oneKronecker.2 ⟨Yb, rfl⟩), conj_conj_symm nf.mul_star_self _⟩

theorem map_commutant :
    (Subalgebra.toSubmodule (commutant D).toSubalgebra).map
        (conjLinearEquiv nf.star_mul_self nf.mul_star_self : Matrix n n ℂ →ₗ[ℂ] _) =
      LinearMap.range (kronOneLin nf.m nf.d) := by
  ext Y
  simp only [Submodule.mem_map, LinearMap.mem_range]
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact mem_blockDiagonal_kroneckerOne.1 (conj_mem_of_image_eq nf.commutant_eq hX)
  · rintro ⟨Zb, rfl⟩
    exact ⟨_, conj_symm_mem_of_image_eq nf.star_mul_self nf.commutant_eq
      (mem_blockDiagonal_kroneckerOne.2 ⟨Zb, rfl⟩), conj_conj_symm nf.mul_star_self _⟩

/-- `dim_ℂ D = Σⱼ dⱼ²`. -/
theorem finrank_eq_sum : finrank ℂ D = ∑ j, nf.d j ^ 2 := by
  have h := LinearEquiv.finrank_map_eq
    (conjLinearEquiv nf.star_mul_self nf.mul_star_self) (Subalgebra.toSubmodule D.toSubalgebra)
  rw [nf.map_algebra, LinearMap.finrank_range_of_inj (oneKronLin_injective nf.m_pos),
    finrank_pi_matrix] at h
  exact h.symm

/-- `dim_ℂ D' = Σⱼ mⱼ²`. -/
theorem finrank_commutant_eq_sum : finrank ℂ (commutant D) = ∑ j, nf.m j ^ 2 := by
  have h := LinearEquiv.finrank_map_eq
    (conjLinearEquiv nf.star_mul_self nf.mul_star_self)
    (Subalgebra.toSubmodule (commutant D).toSubalgebra)
  rw [nf.map_commutant, LinearMap.finrank_range_of_inj (kronOneLin_injective nf.d_pos),
    finrank_pi_matrix] at h
  exact h.symm

/-- The center consists of the independent scalars on the sectors. -/
theorem mem_center_iff {X : Matrix n n ℂ} :
    X ∈ center D ↔ ∃ c : nf.J → ℂ, blockScalar c = nf.V * X * nf.Vᴴ := by
  refine ⟨conj_center nf.m_pos nf.algebra_eq nf.commutant_eq, fun ⟨c, hc⟩ => ?_⟩
  have := conj_symm_blockScalar_mem_center nf.star_mul_self nf.algebra_eq nf.commutant_eq c
  rwa [hc, conj_symm_conj nf.star_mul_self] at this

theorem map_center :
    (Subalgebra.toSubmodule (center D).toSubalgebra).map
        (conjLinearEquiv nf.star_mul_self nf.mul_star_self : Matrix n n ℂ →ₗ[ℂ] _) =
      LinearMap.range (blockScalarLin nf.m nf.d) := by
  ext Y
  simp only [Submodule.mem_map, LinearMap.mem_range]
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact conj_center nf.m_pos nf.algebra_eq nf.commutant_eq hX
  · rintro ⟨c, rfl⟩
    exact ⟨_, conj_symm_blockScalar_mem_center nf.star_mul_self nf.algebra_eq nf.commutant_eq c,
      conj_conj_symm nf.mul_star_self _⟩

/-- The center has one dimension per sector. -/
theorem finrank_center : finrank ℂ (center D) = Fintype.card nf.J := by
  have h := LinearEquiv.finrank_map_eq
    (conjLinearEquiv nf.star_mul_self nf.mul_star_self)
    (Subalgebra.toSubmodule (center D).toSubalgebra)
  rw [nf.map_center, LinearMap.finrank_range_of_inj
    (blockScalarLin_injective nf.m_pos nf.d_pos), Module.finrank_fintype_fun_eq_card] at h
  exact h.symm

theorem map_corner (j : nf.J) :
    (corner D (nf.sector j)).map
        (conjLinearEquiv nf.star_mul_self nf.mul_star_self : Matrix n n ℂ →ₗ[ℂ] _) =
      LinearMap.range (oneKronLin nf.m nf.d ∘ₗ LinearMap.single ℂ _ j) := by
  have hsingle : ∀ Yb : ∀ j, Matrix (Fin (nf.d j)) (Fin (nf.d j)) ℂ,
      (fun j' => ((Pi.single j (1 : ℂ) : nf.J → ℂ) j' * (Pi.single j 1 : nf.J → ℂ) j') • Yb j') =
        Pi.single j (Yb j) := fun Yb => by
    funext j'
    by_cases h : j' = j
    · subst h; simp
    · simp [h]
  have hcorner : ∀ Yb, blockIndicator j * oneKron nf.m nf.d Yb * blockIndicator j =
      oneKron nf.m nf.d (Pi.single j (Yb j)) := fun Yb => by
    rw [blockIndicator, blockScalar_mul_oneKron_mul_blockScalar, hsingle]
  ext Y
  simp only [Submodule.mem_map, LinearMap.mem_range, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.coe_single]
  constructor
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨X', hX', rfl⟩ := mem_corner.1 hX
    obtain ⟨Yb, hYb⟩ := mem_blockDiagonal_oneKronecker.1 (conj_mem_of_image_eq nf.algebra_eq hX')
    refine ⟨Yb j, ?_⟩
    change oneKron nf.m nf.d (Pi.single j (Yb j)) = nf.V * (nf.sector j * X' * nf.sector j) * nf.Vᴴ
    rw [conj_mul nf.star_mul_self, conj_mul nf.star_mul_self, nf.sector_eq, ← hYb, hcorner]
  · rintro ⟨Y₀, rfl⟩
    refine ⟨nf.Vᴴ * oneKron nf.m nf.d (Pi.single j Y₀) * nf.V, ?_, conj_conj_symm nf.mul_star_self _⟩
    refine mem_corner.2 ⟨_, conj_symm_mem_of_image_eq nf.star_mul_self nf.algebra_eq
      (mem_blockDiagonal_oneKronecker.2 ⟨Pi.single j Y₀, rfl⟩), ?_⟩
    apply conj_injective nf.star_mul_self
    simp only
    rw [conj_mul nf.star_mul_self, conj_mul nf.star_mul_self, nf.sector_eq,
      conj_conj_symm nf.mul_star_self, hcorner, Pi.single_eq_same]

/-- `dim_ℂ (p_j D p_j) = dⱼ²`. -/
theorem finrank_corner (j : nf.J) : finrank ℂ (corner D (nf.sector j)) = nf.d j ^ 2 := by
  have h := LinearEquiv.finrank_map_eq (conjLinearEquiv nf.star_mul_self nf.mul_star_self)
    (corner D (nf.sector j))
  rw [nf.map_corner, LinearMap.finrank_range_of_inj] at h
  · rw [← h, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, sq]
  · rw [LinearMap.coe_comp, LinearMap.coe_single]
    exact (oneKronLin_injective nf.m_pos).comp (Pi.single_injective j)

/-- Two normal forms of the same algebra have a matching of sectors that preserves the sector
projections, the multiplicities and the block sizes. -/
theorem exists_matching (nf' : SpatialNormalForm D) :
    ∃ e : nf.J ≃ nf'.J, ∀ j, nf'.sector (e j) = nf.sector j ∧ nf'.m (e j) = nf.m j ∧
      nf'.d (e j) = nf.d j := by
  refine ⟨nf.sectorEquiv.trans nf'.sectorEquiv.symm, fun j => ?_⟩
  have hs : nf'.sector ((nf.sectorEquiv.trans nf'.sectorEquiv.symm) j) = nf.sector j := by
    rw [← sectorEquiv_apply, Equiv.trans_apply, Equiv.apply_symm_apply, sectorEquiv_apply]
  refine ⟨hs, ?_, ?_⟩
  · have hd : nf'.d ((nf.sectorEquiv.trans nf'.sectorEquiv.symm) j) = nf.d j := by
      have := nf'.finrank_corner ((nf.sectorEquiv.trans nf'.sectorEquiv.symm) j)
      rw [hs, nf.finrank_corner] at this
      exact (Nat.pow_left_injective two_ne_zero this).symm
    have := nf'.rank_sector ((nf.sectorEquiv.trans nf'.sectorEquiv.symm) j)
    rw [hs, nf.rank_sector, hd] at this
    exact (Nat.eq_of_mul_eq_mul_right (nf.d_pos j) this).symm
  · have := nf'.finrank_corner ((nf.sectorEquiv.trans nf'.sectorEquiv.symm) j)
    rw [hs, nf.finrank_corner] at this
    exact (Nat.pow_left_injective two_ne_zero this).symm

/-- The multiset of pairs `(mⱼ, dⱼ)` is intrinsic to the embedded algebra. -/
theorem pairs_eq (nf' : SpatialNormalForm D) :
    (Finset.univ.val.map fun j => (nf.m j, nf.d j)) =
      Finset.univ.val.map fun j => (nf'.m j, nf'.d j) := by
  obtain ⟨e, he⟩ := nf.exists_matching nf'
  rw [← Multiset.map_univ_val_equiv e]
  simp only [Multiset.map_map, Function.comp_apply, (he _).2.1, (he _).2.2]

end SpatialNormalForm

end Merismos
