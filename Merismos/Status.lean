import Merismos.Algebra.Criterion
import Merismos.Algebra.Factor
import Merismos.Family
import Merismos.Models.BlockPair

/-!
# Status manifest

Typed examples mirroring the load-bearing claims of `README.md`: the algebra datum, the
completeness predicate and the realization structure (M0), and the spatial structure of one
observable algebra with control 3 (M1). Every milestone extends this manifest so that
renaming, weakening or deleting a result breaks the build.

No library module imports this file; only the root `Merismos` aggregator does.
-/

namespace Merismos.Status

open Merismos Matrix Module

open scoped Kronecker TensorProduct

section Datum

variable {n I : Type} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]

/-- An observable algebra is a unital star subalgebra of the ambient matrix algebra. -/
example : Alg n = StarSubalgebra ℂ (Matrix n n ℂ) := rfl

/-- The commutant is the star centralizer of the embedded set. -/
example (D : Alg n) : commutant D = StarSubalgebra.centralizer ℂ (D : Set (Matrix n n ℂ)) :=
  rfl

/-- The center is `D ∩ D'`. -/
example (D : Alg n) : center D = D ⊓ commutant D := rfl

/-- Completeness is exactly pairwise commutation and full generation. -/
example (a : Family I n) :
    a.IsComplete ↔
      (∀ i j, i ≠ j → ∀ X ∈ a i, ∀ Y ∈ a j, X * Y = Y * X) ∧ (⨆ i, a i) = ⊤ :=
  Iff.rfl

/-- Forgetting the labels keeps only the generated algebra. -/
example (a : Family I n) : a.forget = ⨆ i, a i := rfl

/-- A realization supplies factor coordinates and a unitary; membership of each transported
member in the full local factor algebra is an equality of embedded sets. -/
example (a : Family I n) (r : Realization a) (i : I) :
    (fun X => r.F * X * r.Fᴴ) '' (a i : Set (Matrix n n ℂ)) = (LocalAlgebra r.κ i : Set _) :=
  r.local_eq i

example (a : Family I n) (r : Realization a) : r.Fᴴ * r.F = 1 ∧ r.F * r.Fᴴ = 1 :=
  ⟨r.star_mul_self, r.mul_star_self⟩

end Datum

section NormalForm

variable {n : Type} [Fintype n] [DecidableEq n]

/-! ### M1: the spatial normal form (D1) -/

/-- Every embedded algebra on a nonempty finite space has a spatial normal form. -/
example [Nonempty n] (D : Alg n) : Nonempty (SpatialNormalForm D) := spatialNormalForm D

/-- Its sectors are finite and nonempty, its multiplicities and block sizes positive. -/
example (D : Alg n) (nf : SpatialNormalForm D) :
    Nonempty (Fintype nf.J) ∧ Nonempty nf.J ∧ (∀ j, 0 < nf.m j) ∧ ∀ j, 0 < nf.d j :=
  ⟨⟨inferInstance⟩, inferInstance, nf.m_pos, nf.d_pos⟩

/-- The coordinate matrix `V : Matrix (Σ j, Fin (m j) × Fin (d j)) n ℂ` satisfies both unitary
identities. -/
example (D : Alg n) (nf : SpatialNormalForm D) :
    (nf.V : Matrix (Σ j, Fin (nf.m j) × Fin (nf.d j)) n ℂ)ᴴ * nf.V = 1 ∧ nf.V * nf.Vᴴ = 1 :=
  ⟨nf.star_mul_self, nf.mul_star_self⟩

/-- `V D V* = ⨁ⱼ 1_{m j} ⊗ M_{d j}` and `V D' V* = ⨁ⱼ M_{m j} ⊗ 1_{d j}`, as embedded sets. -/
example (D : Alg n) (nf : SpatialNormalForm D) :
    (fun X => nf.V * X * nf.Vᴴ) '' (D : Set (Matrix n n ℂ)) =
        blockDiagonal (fun j => oneKronecker (nf.m j) (nf.d j)) ∧
      (fun X => nf.V * X * nf.Vᴴ) '' (commutant D : Set (Matrix n n ℂ)) =
        blockDiagonal (fun j => kroneckerOne (nf.m j) (nf.d j)) :=
  ⟨nf.algebra_eq, nf.commutant_eq⟩

/-- Block-diagonal sets allow an independent choice in each block. -/
example {J : Type} [DecidableEq J] {ι : J → Type} [∀ j, DecidableEq (ι j)]
    (S : ∀ j, Set (Matrix (ι j) (ι j) ℂ)) (X : Matrix (Σ j, ι j) (Σ j, ι j) ℂ) :
    X ∈ blockDiagonal S ↔ ∃ M : ∀ j, Matrix (ι j) (ι j) ℂ, (∀ j, M j ∈ S j) ∧
      blockDiagonal' M = X :=
  Iff.rfl

example (m d : ℕ) :
    oneKronecker m d = Set.range fun Y : Matrix (Fin d) (Fin d) ℂ =>
      (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ Y := rfl

example (m d : ℕ) :
    kroneckerOne m d = Set.range fun Z : Matrix (Fin m) (Fin m) ℂ =>
      Z ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ) := rfl

/-- The standard factor and commutant laws on `L × K`. -/
example (L K : Type) [Fintype L] [DecidableEq L] [Fintype K] [DecidableEq K] :
    commutant (kroneckerLeft L K) = kroneckerRight L K ∧
      commutant (kroneckerRight L K) = kroneckerLeft L K :=
  ⟨commutant_kroneckerLeft, commutant_kroneckerRight⟩

example (L K : Type) [Fintype L] [DecidableEq L] [Fintype K] [DecidableEq K] [Nonempty L]
    [Nonempty K] : center (kroneckerLeft L K) = ⊥ ∧ center (kroneckerRight L K) = ⊥ :=
  ⟨center_kroneckerLeft, center_kroneckerRight⟩

/-! ### M1: intrinsic sectors and multiplicities (D2) -/

/-- A minimal nonzero central projection. -/
example (D : Alg n) (p : Matrix n n ℂ) :
    IsMinimalCentralProjection D p ↔ p ∈ center D ∧ IsStarProjection p ∧ p ≠ 0 ∧
      ∀ q ∈ center D, IsStarProjection q → q * p = q → q = 0 ∨ q = p :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- Each sector is a minimal central projection, the indicator of its block in coordinates. -/
example (D : Alg n) (nf : SpatialNormalForm D) (j : nf.J) :
    IsMinimalCentralProjection D (nf.sector j) ∧ nf.V * nf.sector j * nf.Vᴴ = blockIndicator j :=
  ⟨nf.sector_minimal j, nf.sector_eq j⟩

/-- Every minimal nonzero central projection is a sector. -/
example (D : Alg n) (nf : SpatialNormalForm D) (p : Matrix n n ℂ)
    (hp : IsMinimalCentralProjection D p) : ∃ j, nf.sector j = p :=
  nf.exists_sector_eq hp

/-- The sector labels are exactly the minimal nonzero central projections. -/
noncomputable example (D : Alg n) (nf : SpatialNormalForm D) :
    nf.J ≃ {p : Matrix n n ℂ // IsMinimalCentralProjection D p} :=
  nf.sectorEquiv

/-- The corner `p D p`. -/
example (D : Alg n) (p X : Matrix n n ℂ) : X ∈ corner D p ↔ ∃ Y ∈ D, p * Y * p = X := mem_corner

/-- The four dimension identities of PROPOSAL section 5. -/
example (D : Alg n) (nf : SpatialNormalForm D) (j : nf.J) :
    finrank ℂ (corner D (nf.sector j)) = nf.d j ^ 2 ∧
      (nf.sector j).rank = nf.m j * nf.d j ∧
      finrank ℂ D = ∑ j, nf.d j ^ 2 ∧
      Fintype.card n = ∑ j, nf.m j * nf.d j :=
  ⟨nf.finrank_corner j, nf.rank_sector j, nf.finrank_eq_sum, nf.card_eq_sum⟩

/-- The commutant and the center have dimensions `Σⱼ mⱼ²` and `card J`. -/
example (D : Alg n) (nf : SpatialNormalForm D) :
    finrank ℂ (commutant D) = ∑ j, nf.m j ^ 2 ∧ finrank ℂ (center D) = Fintype.card nf.J :=
  ⟨nf.finrank_commutant_eq_sum, nf.finrank_center⟩

/-- Any two normal forms are matched by a sector equivalence that preserves the embedded sector
projections and both positive integers. -/
example (D : Alg n) (nf nf' : SpatialNormalForm D) :
    ∃ e : nf.J ≃ nf'.J, ∀ j, nf'.sector (e j) = nf.sector j ∧ nf'.m (e j) = nf.m j ∧
      nf'.d (e j) = nf.d j :=
  nf.exists_matching nf'

example (D : Alg n) (nf nf' : SpatialNormalForm D) :
    (Finset.univ.val.map fun j => (nf.m j, nf.d j)) =
      Finset.univ.val.map fun j => (nf'.m j, nf'.d j) :=
  nf.pairs_eq nf'

/-! ### M1: double commutation and the center criterion (D3) -/

/-- `⊥` is the scalar operators. -/
example (X : Matrix n n ℂ) : X ∈ (⊥ : Alg n) ↔ X ∈ Set.range (algebraMap ℂ (Matrix n n ℂ)) :=
  StarSubalgebra.mem_bot

example (D : Alg n) : commutant (commutant D) = D := commutant_commutant D

example (D : Alg n) : D ⊔ commutant D = commutant (center D) :=
  sup_commutant_eq_centralizer_center D

example (D : Alg n) : D ⊔ commutant D = ⊤ ↔ center D = ⊥ := sup_commutant_eq_top_iff D

/-- With scalar center, `D` and `D'` are the two factors of one bipartite coordinate system. -/
example [Nonempty n] (D : Alg n) (h : center D = ⊥) :
    ∃ m d : ℕ, 0 < m ∧ 0 < d ∧ ∃ V : Matrix (Fin m × Fin d) n ℂ, Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      (fun X => V * X * Vᴴ) '' (D : Set (Matrix n n ℂ)) = oneKronecker m d ∧
      (fun X => V * X * Vᴴ) '' (commutant D : Set (Matrix n n ℂ)) = kroneckerOne m d :=
  exists_bipartite h

end NormalForm

section BlockPair

/-! ### M1: control 3 (D4) -/

open Models

example (X : Matrix (Fin 4) (Fin 4) ℂ) :
    X ∈ blockPair ↔ ∀ i j, blk i ≠ blk j → X i j = 0 := mem_blockPair

example : P = diagonal ![1, 1, 0, 0] ∧ Q = diagonal ![0, 0, 1, 1] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [P, Q, pairScalars, blk]

example : Q = 1 - P ∧ P * Q = 0 := ⟨Q_eq_one_sub_P, P_mul_Q⟩

/-- `D' = Z(D) = ℂ1 ⊕ ℂ1`, the block scalars. -/
example (X : Matrix (Fin 4) (Fin 4) ℂ) :
    (X ∈ commutant blockPair ↔ ∃ c, pairScalars c = X) ∧
      (X ∈ center blockPair ↔ ∃ c, pairScalars c = X) :=
  ⟨mem_commutant_blockPair, mem_center_blockPair⟩

example (c : Fin 2 → ℂ) : pairScalars c = diagonal fun i => c (blk i) := rfl

/-- `D ⊔ D' = D ≠ M₄`, and the center is not scalar. -/
example : blockPair ⊔ commutant blockPair = blockPair ∧ blockPair ≠ ⊤ ∧ center blockPair ≠ ⊥ :=
  ⟨blockPair_sup_commutant, blockPair_ne_top, blockPair_center_ne_bot⟩

/-- Two sectors with `(m, d) = (1, 2)`, for the exhibited and for every normal form. -/
example : ∃ nf : SpatialNormalForm blockPair, Nonempty (nf.J ≃ Fin 2) ∧
    ∀ j, nf.m j = 1 ∧ nf.d j = 2 :=
  blockPair_normalForm

example (nf : SpatialNormalForm blockPair) :
    Nonempty (nf.J ≃ Fin 2) ∧ ∀ j, nf.m j = 1 ∧ nf.d j = 2 :=
  blockPair_normalForm_unique nf

example (p : Matrix (Fin 4) (Fin 4) ℂ) :
    IsMinimalCentralProjection blockPair p ↔ p = P ∨ p = Q :=
  isMinimalCentralProjection_blockPair_iff

/-- The dimensions of control 3. -/
example : finrank ℂ blockPair = 8 ∧ finrank ℂ (commutant blockPair) = 2 ∧
    finrank ℂ (center blockPair) = 2 ∧ finrank ℂ (corner blockPair P) = 4 ∧
    finrank ℂ (corner blockPair Q) = 4 ∧ P.rank = 2 ∧ Q.rank = 2 :=
  ⟨finrank_blockPair, finrank_commutant_blockPair, finrank_center_blockPair, finrank_corner_P,
    finrank_corner_Q, rank_P, rank_Q⟩

/-- The multiplication map `D ⊗[ℂ] D' →ₐ[ℂ] M₄` and its elementary-tensor law. -/
noncomputable example : blockPair ⊗[ℂ] commutant blockPair →ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  mulMap

example (X : blockPair) (Y : commutant blockPair) :
    mulMap (X ⊗ₜ Y) = (X : Matrix (Fin 4) (Fin 4) ℂ) * Y :=
  mulMap_tmul X Y

/-- The nonzero tensor `P ⊗ Q` lies in its kernel. -/
example : ((⟨P, P_mem⟩ : blockPair) ⊗ₜ[ℂ] (⟨Q, Q_mem_commutant⟩ : commutant blockPair)) ≠ 0 ∧
    mulMap ((⟨P, P_mem⟩ : blockPair) ⊗ₜ[ℂ] (⟨Q, Q_mem_commutant⟩ : commutant blockPair)) = 0 :=
  blockPair_tensor_kernel

end BlockPair

end Merismos.Status
