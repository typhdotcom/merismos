module

public import Merismos.Algebra.Evolution
public import Merismos.Bridge.Covariance
public import Merismos.Bridge.EntropyField
public import Merismos.Forgetting
public import Merismos.Models.Ghz
public import Merismos.Family.Multiplication
public import Merismos.Models.BlockPair
public import Merismos.Models.Boundary
public import Merismos.Models.Multiplicity
public import Merismos.Models.QubitQutrit
public import Merismos.Selection.Family

/-!
# Status manifest

Typed examples mirroring the load-bearing claims of `README.md`: the algebra datum, the
completeness predicate and the realization structure, the spatial structure of one
observable algebra with control 3, its invariance under a commutator or a flow, the
reconstruction of labelled subsystem structure with controls 1, 2, 4, the boundary cases and
the forgetting obstruction, the covariance obstructions for one Hamiltonian and for tuples of
them, the observation and recovery bridge to Anamnesis, the entropy field as a Descent defect
field, and control 5. Renaming, weakening or deleting a result breaks the build.

No library module imports this file; only the root `Merismos` aggregator does.
-/

@[expose] public section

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

/-! ### The spatial normal form -/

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

/-! ### Intrinsic sectors and multiplicities -/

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

example (D : Alg n) (nf : SpatialNormalForm D) (j : nf.J) :
    (nf.sectorEquiv j : Matrix n n ℂ) = nf.sector j :=
  nf.sectorEquiv_apply j

/-- The corner `p D p`. -/
example (D : Alg n) (p X : Matrix n n ℂ) : X ∈ corner D p ↔ ∃ Y ∈ D, p * Y * p = X := mem_corner

/-- The four dimension identities of the spatial normal form. -/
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

/-- The center consists of the independent scalars on the sectors. -/
example (D : Alg n) (nf : SpatialNormalForm D) (X : Matrix n n ℂ) :
    X ∈ center D ↔ ∃ c : nf.J → ℂ, blockScalar c = nf.V * X * nf.Vᴴ :=
  nf.mem_center_iff

example {J : Type} [DecidableEq J] {ι : J → Type} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [Fintype J] (c : J → ℂ) :
    (blockScalar c : Matrix (Σ j, ι j) (Σ j, ι j) ℂ) = diagonal fun k => c k.1 :=
  blockScalar_eq_diagonal c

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

/-! ### Double commutation and the center criterion -/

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

section Invariance

/-! ### Algebras invariant under a commutator or a flow -/

variable {n : Type} [Fintype n] [DecidableEq n]

/-- `[H, D] ⊆ D` exactly when `H ∈ D + D'`, for every `H`. -/
example (H : Matrix n n ℂ) (D : Alg n) :
    (∀ X ∈ D, H * X - X * H ∈ D) ↔ ∃ A ∈ D, ∃ B ∈ commutant D, H = A + B :=
  commutatorInvariant_iff

/-- The unitary flow of `H` preserves `D` exactly when `H ∈ D + D'`. -/
example (H : Matrix n n ℂ) (D : Alg n) :
    (∀ t : ℝ, ∀ X ∈ D, NormedSpace.exp (t • (Complex.I • H)) * X *
        NormedSpace.exp (-(t • (Complex.I • H))) ∈ D) ↔
      ∃ A ∈ D, ∃ B ∈ commutant D, H = A + B :=
  evolution_invariant_iff

/-- For Hermitian `H` the summands can be taken Hermitian. -/
example (H : Matrix n n ℂ) (D : Alg n) (hH : H.IsHermitian) (h : CommutatorInvariant H D) :
    ∃ A ∈ D, A.IsHermitian ∧ ∃ B ∈ commutant D, B.IsHermitian ∧ H = A + B :=
  exists_isHermitian_eq_add hH h

/-- The splitting is unique up to the center. -/
example (D : Alg n) (A A' B B' : Matrix n n ℂ) (hA : A ∈ D) (hA' : A' ∈ D)
    (hB : B ∈ commutant D) (hB' : B' ∈ commutant D) (h : A + B = A' + B') :
    A - A' ∈ center D :=
  sub_mem_center_of_add_eq hA hA' hB hB' h

/-- The conserved part of `D` under Hermitian `H = A + B` is the part commuting with `A`. -/
example (D : Alg n) (H A B X : Matrix n n ℂ) (hH : H.IsHermitian) (hB : B ∈ commutant D)
    (hHAB : H = A + B) :
    X ∈ conserved D H ↔ X ∈ D ∧ A * X = X * A :=
  mem_conserved_iff_of_eq_add hH hB hHAB

/-- In normal form, `V A V* = ⨁ⱼ 1 ⊗ aⱼ` gives `V (conserved D H) V* = ⨁ⱼ 1 ⊗ {aⱼ}'`. -/
example (D : Alg n) (nf : SpatialNormalForm D) (H A B X : Matrix n n ℂ) (hH : H.IsHermitian)
    (hB : B ∈ commutant D) (hHAB : H = A + B) (a : ∀ j, Matrix (Fin (nf.d j)) (Fin (nf.d j)) ℂ)
    (ha : nf.V * A * nf.Vᴴ = oneKron nf.m nf.d a) :
    X ∈ conserved D H ↔
      ∃ Y, nf.V * X * nf.Vᴴ = oneKron nf.m nf.d Y ∧ ∀ j, a j * Y j = Y j * a j :=
  nf.mem_conserved_iff hH hB hHAB a ha

/-- All of `D` is conserved exactly when every block `aⱼ` is a scalar, exactly when `H ∈ D'`. -/
example (D : Alg n) (nf : SpatialNormalForm D) (H A B : Matrix n n ℂ) (hH : H.IsHermitian)
    (hA : A ∈ D) (hB : B ∈ commutant D) (hHAB : H = A + B)
    (a : ∀ j, Matrix (Fin (nf.d j)) (Fin (nf.d j)) ℂ)
    (ha : nf.V * A * nf.Vᴴ = oneKron nf.m nf.d a) :
    (conserved D H = D ↔ ∀ j, ∃ c : ℂ, a j = c • 1) ∧ (conserved D H = D ↔ H ∈ commutant D) :=
  ⟨nf.conserved_eq_self_iff hH hA hB hHAB a ha, conserved_eq_self_iff hH⟩

/-- An algebra containing every `[H, ·]`-invariant star subalgebra of `R` contains every element
of `R` commuting with `H`. -/
example (R D : Alg n) (H X : Matrix n n ℂ) (hH : H.IsHermitian)
    (hmax : ∀ E : Alg n, E ≤ R → CommutatorInvariant H E → E ≤ D) (hX : X ∈ R)
    (hXH : H * X = X * H) : X ∈ D :=
  mem_of_commute_of_maximal hH hmax hX hXH

end Invariance

section BlockPair

/-! ### Control 3 -/

open Merismos.Models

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

/-- As a two-label family, `(D, D')` commutes but does not generate: the converse boundary. -/
example : Family.Commuting ![blockPair, commutant blockPair] ∧
    Family.generated ![blockPair, commutant blockPair] ≠ ⊤ :=
  blockPair_pair_commuting_not_generated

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

section Reconstruction

variable {n I : Type} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]

/-! ### Completeness exactly characterizes realizations -/

/-- The criterion, on a nonempty finite ambient space. -/
example [Nonempty n] (a : Family I n) : a.IsComplete ↔ Nonempty (Realization a) :=
  isComplete_iff_nonempty_realization

example (a : Family I n) (r : Realization a) : a.IsComplete := r.isComplete

/-- No labels: completeness forces `card n = 1`, and a realization exists. -/
example [IsEmpty I] [Nonempty n] (a : Family I n) (h : a.IsComplete) :
    Fintype.card n = 1 ∧ Nonempty (Realization a) :=
  realization_of_isEmpty h

/-- Factorhood and the mutual commutants. -/
example (a : Family I n) (h : a.IsComplete) (i : I) :
    center (a i) = ⊥ ∧ commutant (a i) = ⨆ j : {j // j ≠ i}, a j :=
  ⟨h.center_eq_bot i, h.commutant_eq i⟩

/-- The grouped laws, `a(S) = ⨆_{i ∈ S} a i`. -/
example (a : Family I n) (S : Set I) : a.join S = ⨆ i ∈ S, a i := rfl

example (a : Family I n) (h : a.IsComplete) (S T : Set I) :
    commutant (a.join S) = a.join Sᶜ ∧ a.join S ⊓ a.join T = a.join (S ∩ T) ∧
      a.join S ⊔ a.join T = a.join (S ∪ T) :=
  ⟨h.commutant_join S, h.join_inf_join S T, Family.join_sup_join S T⟩

/-- The remaining members of a commuting generating family fill the whole commutant. -/
example [Nonempty n] (B C : Alg n) (hC : C ≤ commutant B) (h : B ⊔ C = ⊤) :
    C = commutant B :=
  eq_commutant_of_le_of_sup_eq_top hC h

/-- Dimensions are determined label by label: `dim a(i) = dᵢ²`, `dim H = ∏ dᵢ`. -/
example (a : Family I n) (r : Realization a) (i : I) :
    finrank ℂ (a i) = Fintype.card (r.κ i) ^ 2 ∧
      Fintype.card n = ∏ i, Fintype.card (r.κ i) ∧ Fintype.card (r.κ i) = a.profile i :=
  ⟨r.finrank_member i, r.card_eq_prod, r.card_eq_profile i⟩

/-! ### The multiplication star-isomorphism -/

/-- The componentwise star on `⨂ᵢ a(i)` and its elementary-tensor law. -/
noncomputable example (a : Family I n) : StarRing (⨂[ℂ] i, a i) := inferInstance

example (a : Family I n) : StarModule ℂ (⨂[ℂ] i, a i) := inferInstance

example (a : Family I n) (X : ∀ i, a i) :
    star (PiTensorProduct.tprod ℂ X) = PiTensorProduct.tprod ℂ fun i => star (X i) :=
  star_tprod X

/-- The multiplication equivalence, its computation as the unordered product of commuting
members, and star preservation on all tensors. -/
noncomputable example [Nonempty n] (a : Family I n) (h : a.IsComplete) :
    (⨂[ℂ] i, a i) ≃⋆ₐ[ℂ] Matrix n n ℂ :=
  mulEquiv h

example [Nonempty n] (a : Family I n) (h : a.IsComplete) (X : ∀ i, a i) :
    mulEquiv h (PiTensorProduct.tprod ℂ X) =
      Finset.univ.noncommProd (fun i => (X i : Matrix n n ℂ)) (h.1.pairwise X _) :=
  mulEquiv_tprod h X

example [Nonempty n] (a : Family I n) (h : a.IsComplete) (t : ⨂[ℂ] i, a i) :
    mulEquiv h (star t) = star (mulEquiv h t) :=
  mulEquiv_star h t

example [Nonempty n] (a : Family I n) (h : a.IsComplete) :
    Function.Bijective (mulHom h.1) :=
  ⟨mulHom_injective h, mulHom_surjective h⟩

/-! ### Local-unitary freedom and the gauge kernel -/

variable {κ : I → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [∀ i, Nonempty (κ i)]

/-- The induced family `i ↦ F* LocalAlgebra(i) F`. -/
example (F : UnitaryMap (∀ i, κ i) n) (i : I) :
    (induced F i : Set (Matrix n n ℂ)) =
      (fun Y => F.valᴴ * Y * F.val) '' (LocalAlgebra κ i : Set _) :=
  coe_induced F i

/-- The normalizer theorem. -/
example [Nonempty I] (W : UnitaryMap (∀ i, κ i) (∀ i, κ i)) :
    (∀ i, conjAlg W (LocalAlgebra κ i) = LocalAlgebra κ i) ↔
      ∃ u : ∀ i, unitaryGroup (κ i) ℂ, W.val = tensorUnitary u :=
  conjAlg_localAlgebra_iff W

/-- Uniqueness up to local unitaries, both directions. -/
example [Nonempty I] (F G : UnitaryMap (∀ i, κ i) n) :
    induced F = induced G ↔ ∃ u : ∀ i, unitaryGroup (κ i) ℂ,
      G.val = (tensorUnitary u : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) * F.val :=
  induced_eq_induced_iff F G

/-- Local Skolem–Noether. -/
example {K : Type} [Fintype K] [DecidableEq K] [Nonempty K]
    (α : Matrix K K ℂ ≃⋆ₐ[ℂ] Matrix K K ℂ) :
    ∃ u : unitaryGroup K ℂ, ∀ M, α M = u * M * star u :=
  α.exists_unitary_conj

/-- The gauge kernel: scalar phase tuples with product one, for any labels. -/
example (u : ∀ i, unitaryGroup (κ i) ℂ) :
    tensorUnitary u = 1 ↔
      ∃ z : I → ℂ, (∀ i, ‖z i‖ = 1 ∧ (u i : Matrix (κ i) (κ i) ℂ) = z i • 1) ∧ ∏ i, z i = 1 :=
  tensorUnitary_eq_one_iff u

/-- The gauge group is the image of the tensor map, and it acts freely. -/
example : localUnitaries κ = (tensorUnitary (κ := κ)).range := rfl

example (g : unitaryGroup (∀ i, κ i) ℂ) (hg : g ∈ localUnitaries κ)
    (F : UnitaryMap (∀ i, κ i) n) (h : (g : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) * F.val = F.val) :
    g = 1 :=
  localUnitaries_free hg F h

/-! ### The reconstruction equivalence and its transports -/

/-- Presentations modulo local unitaries are equivalent to complete families with
`dim a(i) = dᵢ²`; the forward map is `induced`, the inverse is reconstruction. -/
noncomputable example [Nonempty I] [Nonempty n] : Presentations κ n ≃ CompleteFamilies κ n :=
  reconstructionEquiv κ n

example : CompleteFamilies κ n =
    {a : Family I n // a.IsComplete ∧ ∀ i, finrank ℂ (a i) = Fintype.card (κ i) ^ 2} := rfl

example : Presentations κ n = Quotient (presentationSetoid κ n) := rfl

example (F G : UnitaryMap (∀ i, κ i) n) :
    (presentationSetoid κ n).r F G ↔ ∃ u : ∀ i, unitaryGroup (κ i) ℂ,
      G.val = (tensorUnitary u : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) * F.val :=
  Iff.rfl

example [Nonempty I] [Nonempty n] (F : UnitaryMap (∀ i, κ i) n) :
    (reconstructionEquiv κ n ⟦F⟧).val = induced F :=
  reconstructionEquiv_mk F

example [Nonempty I] [Nonempty n] (a : CompleteFamilies κ n) :
    (reconstructionEquiv κ n).symm a = ⟦reconstruct a⟧ ∧ induced (reconstruct a) = a.val :=
  ⟨reconstructionEquiv_symm_apply a, induced_reconstruct a⟩

example [Nonempty I] [Nonempty n] (P : Presentations κ n) (a : CompleteFamilies κ n) :
    (reconstructionEquiv κ n).symm (reconstructionEquiv κ n P) = P ∧
      reconstructionEquiv κ n ((reconstructionEquiv κ n).symm a) = a :=
  ⟨reconstructionEquiv_symm_apply_apply P, reconstructionEquiv_apply_symm_apply a⟩

/-- Each fiber is one free and transitive local-unitary orbit. -/
noncomputable example [Nonempty I] (F : UnitaryMap (∀ i, κ i) n) :
    {G : UnitaryMap (∀ i, κ i) n // induced G = induced F} ≃ localUnitaries κ :=
  fiberEquiv F

example [Nonempty I] (F : UnitaryMap (∀ i, κ i) n)
    (G : {G : UnitaryMap (∀ i, κ i) n // induced G = induced F}) (g : localUnitaries κ) :
    (((fiberEquiv F G : unitaryGroup (∀ i, κ i) ℂ)) : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) =
        G.1.val * F.valᴴ ∧
      ((fiberEquiv F).symm g).1.val =
        ((g : unitaryGroup (∀ i, κ i) ℂ) : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) * F.val :=
  ⟨rfl, fiberEquiv_symm_apply F g⟩

/-- Ambient covariance. -/
example (F : UnitaryMap (∀ i, κ i) n) (U : UnitaryMap n n) :
    induced (F.comp U.symm) = fun i => conjAlg U (induced F i) :=
  induced_comp_symm F U

example (a : Family I n) (r : Realization a) (U : UnitaryMap n n) :
    (r.conj U).F = r.F * U.valᴴ :=
  r.conj_F U

/-- Relabelling along `σ : I' ≃ I`: label `i'` is carried by coordinate `σ i'`, through
`(Equiv.piCongrLeft κ σ).symm`, with profile `κ ∘ σ`. -/
example {I' : Type} [Fintype I'] [DecidableEq I'] (a : Family I n) (r : Realization a)
    (σ : I' ≃ I) :
    (r.relabel σ).F = Matrix.reindex (Equiv.piCongrLeft r.κ σ).symm (Equiv.refl n) r.F ∧
      ∀ i', (r.relabel σ).κ i' = r.κ (σ i') :=
  ⟨r.relabel_F σ, r.relabel_κ σ⟩

example {I' : Type} [Fintype I'] [DecidableEq I'] (F : UnitaryMap (∀ i, κ i) n) (σ : I' ≃ I) :
    induced (relabelMap F σ) = induced F ∘ σ :=
  induced_relabelMap F σ

/-- The reconstruction equivalence is covariant: ambient conjugation acts on both sides, and
relabelling carries the profile with the labels. -/
example [Nonempty I] [Nonempty n] (F : UnitaryMap (∀ i, κ i) n) (U : UnitaryMap n n) :
    reconstructionEquiv κ n ⟦F.comp U.symm⟧ = (reconstructionEquiv κ n ⟦F⟧).conj U ∧
      ((reconstructionEquiv κ n ⟦F⟧).conj U).val =
        fun i => conjAlg U ((reconstructionEquiv κ n ⟦F⟧).val i) :=
  ⟨reconstructionEquiv_comp_symm F U, rfl⟩

example {I' : Type} [Fintype I'] [DecidableEq I'] [Nonempty I] [Nonempty I'] [Nonempty n]
    (F : UnitaryMap (∀ i, κ i) n) (σ : I' ≃ I) :
    relabelMap F σ = (UnitaryMap.ofEquiv (Equiv.piCongrLeft κ σ).symm).comp F ∧
      reconstructionEquiv (fun i' => κ (σ i')) n ⟦relabelMap F σ⟧ =
        (reconstructionEquiv κ n ⟦F⟧).relabel σ ∧
      ((reconstructionEquiv κ n ⟦F⟧).relabel σ).val = (reconstructionEquiv κ n ⟦F⟧).val ∘ σ :=
  ⟨rfl, reconstructionEquiv_relabelMap F σ, rfl⟩

/-- Profile matching uses `Equiv.piCongrRight`. -/
example (a : Family I n) (r : Realization a)
    (h : ∀ i, Fintype.card (r.κ i) = Fintype.card (κ i)) :
    r.matchProfile h = (UnitaryMap.ofEquiv (Equiv.piCongrRight fun i =>
      Fintype.equivOfCardEq (h i))).comp r.toUnitaryMap ∧ induced (r.matchProfile h) = a :=
  ⟨rfl, r.induced_matchProfile h⟩

/-- Forgetting labels at a fixed profile adds exactly the permutation operators of equally
dimensioned slots. -/
example [Nonempty I] (F G : UnitaryMap (∀ i, κ i) n) :
    (∃ σ : Equiv.Perm I, induced G = induced F ∘ σ) ↔
      ∃ (σ : Equiv.Perm I) (e : ∀ i, κ (σ i) ≃ κ i) (u : ∀ i, unitaryGroup (κ i) ℂ),
        G.val = (tensorUnitary u : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) * (permOp σ e).val * F.val :=
  exists_perm_iff F G

example [Nonempty I] (W : UnitaryMap (∀ i, κ i) (∀ i, κ i)) :
    (∃ σ : Equiv.Perm I, ∀ i, conjAlg W (LocalAlgebra κ (σ i)) = LocalAlgebra κ i) ↔
      ∃ (σ : Equiv.Perm I) (e : ∀ i, κ (σ i) ≃ κ i) (u : ∀ i, unitaryGroup (κ i) ℂ),
        W.val = (tensorUnitary u : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) * (permOp σ e).val :=
  permutes_localAlgebra_iff W

end Reconstruction

section Controls

open Merismos.Models

/-! ### Controls 1, 2, 4 and the boundary cases -/

/-- Control 1: the qubit–qutrit pair. -/
example : qubitQutrit = ![kroneckerLeft (Fin 2) (Fin 3), kroneckerRight (Fin 2) (Fin 3)] := rfl

example : qubitQutrit.IsComplete ∧ qubitQutrit.profile = ![2, 3] ∧
    induced qqCoords = qubitQutrit :=
  ⟨qubitQutrit_isComplete, qubitQutrit_profile, qubitQutrit_realization⟩

example : reconstructionEquiv qqFactors (Fin 2 × Fin 3) ⟦qqCoords⟧ = qubitQutritFamily ∧
    (reconstructionEquiv qqFactors (Fin 2 × Fin 3)).symm qubitQutritFamily = ⟦qqCoords⟧ :=
  qubitQutrit_roundTrip

/-- Control 2: CNOT. -/
example (x : Fin 2 × Fin 2) : cnotEquiv x = (x.1, x.2 + x.1) := rfl

example : cnot.val * (pauliX ⊗ₖ 1) * cnot.valᴴ = pauliX ⊗ₖ pauliX ∧
    cnot.val * (1 ⊗ₖ pauliZ) * cnot.valᴴ = pauliZ ⊗ₖ pauliZ :=
  ⟨cnot_conj_X, cnot_conj_Z⟩

example : stdPair.IsComplete ∧ cnotPair.IsComplete ∧ stdPair.profile = ![2, 2] ∧
    cnotPair.profile = ![2, 2] :=
  ⟨stdPair_isComplete, cnotPair_isComplete, stdPair_profile, cnotPair_profile⟩

example (i : Fin 2) : pauliX ⊗ₖ pauliX ∉ stdPair i ∧ pauliZ ⊗ₖ pauliZ ∉ stdPair i :=
  ⟨xx_notMem_stdPair i, zz_notMem_stdPair i⟩

example : pauliX ⊗ₖ pauliX ∈ cnotPair 0 ∧ pauliZ ⊗ₖ pauliZ ∈ cnotPair 1 :=
  ⟨xx_mem_cnotPair, zz_mem_cnotPair⟩

example (σ : Equiv.Perm (Fin 2)) : cnotPair ≠ stdPair ∘ σ := cnotPair_ne_stdPair σ

/-- `bᵢ = C aᵢ C*`; both pairs are realized and generate `M₄`. -/
example (i : Fin 2) : cnotPair i = conjAlg cnot (stdPair i) := rfl

example : induced (pairCoords qubits) = stdPair ∧
    induced ((pairCoords qubits).comp cnot.symm) = cnotPair :=
  ⟨stdPair_realization, cnotPair_realization⟩

example : stdPair.forget = ⊤ ∧ cnotPair.forget = ⊤ :=
  ⟨stdPair_isComplete.forget_eq_top, cnotPair_isComplete.forget_eq_top⟩

/-- Control 4: `D = M₂ ⊗ 1₄` has one sector with `(m, d) = (4, 2)` in every normal form. -/
example (nf : SpatialNormalForm leftQubit) :
    Nonempty (nf.J ≃ Unit) ∧ ∀ j, nf.m j = 4 ∧ nf.d j = 2 :=
  leftQubit_normalForm_unique nf

example : center leftQubit = ⊥ ∧
    commutant leftQubit = kroneckerRight (Fin 2) (Fin 2 × Fin 2) :=
  ⟨leftQubit_center, leftQubit_commutant⟩

example (V : unitaryGroup (Fin 2 × Fin 2) ℂ) (X : Matrix MultIdx MultIdx ℂ) (hX : X ∈ leftQubit) :
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (V : Matrix _ _ ℂ)) * X *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (V : Matrix _ _ ℂ))ᴴ = X :=
  leftQubit_fixed_pointwise V X hX

example : stdRefinement.IsComplete ∧ cnotRefinement.IsComplete ∧
    stdRefinement 0 = leftQubit ∧ cnotRefinement 0 = leftQubit ∧ stdRefinement ≠ cnotRefinement :=
  ⟨refinements_isComplete.1, refinements_isComplete.2, refinements_supplied_ne⟩

/-- The refinements are `(D, 1 ⊗ b₀, 1 ⊗ b₁)` for the two pairs of control 2. -/
example : leftQubit = kroneckerLeft (Fin 2) (Fin 2 × Fin 2) ∧
    stdRefinement = refinement stdPair ∧ cnotRefinement = refinement cnotPair :=
  ⟨rfl, rfl, rfl⟩

example (b : Family (Fin 2) (Fin 2 × Fin 2)) (j : Fin 2) (Z : Matrix (Fin 2 × Fin 2) _ ℂ) :
    refinement b 0 = leftQubit ∧
      refinement b j.succ = (b j).map (kronRightHom (Fin 2) (Fin 2 × Fin 2)) ∧
      kronRightHom (Fin 2) (Fin 2 × Fin 2) Z = (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Z :=
  ⟨rfl, rfl, rfl⟩

/-- Boundary cases. -/
example {n : Type} [Fintype n] [DecidableEq n] (D : Alg n) :
    Family.IsComplete (fun _ : Unit => D) ↔ D = ⊤ :=
  singleLabel_isComplete_iff D

example {n : Type} [Fintype n] [DecidableEq n] {D : Alg n}
    (h : Family.IsComplete (fun _ : Unit => D)) : commutant D = ⊥ :=
  singleLabel_commutant h

example : Family.generated (fun _ : Fin 2 => (⊤ : Alg (Fin 2))) = ⊤ ∧
    ¬ Family.Commuting (fun _ : Fin 2 => (⊤ : Alg (Fin 2))) :=
  doubleFull_generated_not_commuting

example : scalarSlots = ![⊤, ⊥, ⊥] ∧ scalarSlots.IsComplete ∧ scalarSlots.profile = ![2, 1, 1] :=
  ⟨rfl, scalarSlots_isComplete, scalarSlots_profile⟩

example : ∃ r : Realization scalarSlots, ∀ i, Fintype.card (r.κ i) = ![2, 1, 1] i :=
  scalarSlots_realization

example : ¬ Function.Injective (tensorUnitary (κ := scalarFactors)) :=
  tensorUnitary_scalarSlots_not_injective

example : ¬ Function.Injective scalarSlots.join := scalarSlots_join_not_injective

example : Family.IsComplete (fun _ : Unit => (⊤ : Alg (Fin 1))) ∧ (⊤ : Alg (Fin 1)) = ⊥ := dimOne

/-- Uniqueness needs nonempty labels. -/
example : induced (emptyCoords 1 (by simp)) = induced (emptyCoords (-1) (by simp)) ∧
    ∀ u : ∀ i, unitaryGroup (emptyFactors i) ℂ, (emptyCoords (-1) (by simp)).val ≠
      (tensorUnitary u : Matrix _ _ ℂ) * (emptyCoords 1 (by simp)).val :=
  emptyLabels_nonunique

/-! ### What forgetting loses -/

example {n I : Type} [Fintype n] [DecidableEq n] (a : Family I n) (h : a.IsComplete) :
    a.forget = ⊤ :=
  h.forget_eq_top

example : ¬ Function.Injective fun a : TwoQubitFamilies (Fin 2 × Fin 2) => a.val.forget :=
  forget_not_injective

/-- Every complete `(2, 2)` family is moved by some ambient unitary, modulo label exchange. -/
example {n : Type} [Fintype n] [DecidableEq n] (a : Family (Fin 2) n) (h : a.IsComplete)
    (hp : a.profile = ![2, 2]) :
    ∃ U : UnitaryMap n n, ∀ σ : Equiv.Perm (Fin 2), (fun i => conjAlg U (a i)) ≠ a ∘ σ :=
  exists_unitary_moves h hp

/-- No equivariant choice of a `(2, 2)` family from the full algebra. -/
example {n : Type} [Fintype n] [DecidableEq n] :
    ¬ ∃ c : Alg n → Family (Fin 2) n, (c ⊤).IsComplete ∧ (c ⊤).profile = ![2, 2] ∧
      ∀ (U : UnitaryMap n n) (D : Alg n), ∃ σ : Equiv.Perm (Fin 2),
        c (conjAlg U D) = (fun i => conjAlg U (c D i)) ∘ σ :=
  no_equivariant_choice

end Controls

section Selection

/-! ### No covariant choice of parts from one Hamiltonian -/

variable {n I : Type} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]

/-- No local unitary is the identity plus a nonzero rank-one matrix, given two distinct labels
whose factors have at least two coordinates. -/
example {κ : I → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {i₀ i₁ : I}
    (hi : i₀ ≠ i₁) [Nontrivial (κ i₀)] [Nontrivial (κ i₁)] (u : ∀ i, unitaryGroup (κ i) ℂ)
    {w v : (∀ i, κ i) → ℂ} (hw : w ≠ 0) (hv : v ≠ 0) :
    (tensorUnitary u : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) ≠ 1 + vecMulVec w v :=
  tensorUnitary_ne_one_add_vecMulVec hi u hw hv

/-- For every Hermitian `H` and every complete family with two distinct labels of dimension at
least two, some unitary commuting with `H` moves the family, even modulo relabelling. -/
example {a : Family I n} (ha : a.IsComplete) {i₀ i₁ : I} (hi : i₀ ≠ i₁)
    (h₀ : 2 ≤ a.profile i₀) (h₁ : 2 ≤ a.profile i₁) {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    ∃ U : UnitaryMap n n, U.val * H = H * U.val ∧
      ∀ σ : Equiv.Perm I, (fun i => conjAlg U (a i)) ≠ a ∘ σ :=
  exists_commute_moves ha hi h₀ h₁ hH

/-- The same at a fixed profile, for the family induced by any coordinate map. -/
example {κ : I → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [∀ i, Nonempty (κ i)]
    {i₀ i₁ : I} (hi : i₀ ≠ i₁) [Nontrivial (κ i₀)] [Nontrivial (κ i₁)]
    (F : UnitaryMap (∀ i, κ i) n) {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    ∃ U : UnitaryMap n n, U.val * H = H * U.val ∧
      ∀ σ : Equiv.Perm I, (fun i => conjAlg U (induced F i)) ≠ induced F ∘ σ :=
  exists_commute_moves_induced hi F hH

/-- No rule reading labelled families off matrices is covariant, even modulo relabelling, at a
Hermitian `H` where its value is complete with two labels of dimension at least two. -/
example {rule : Matrix n n ℂ → Family I n} {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (ha : (rule H).IsComplete) {i₀ i₁ : I} (hi : i₀ ≠ i₁) (h₀ : 2 ≤ (rule H).profile i₀)
    (h₁ : 2 ≤ (rule H).profile i₁) :
    ¬ ∀ U : UnitaryMap n n, ∃ σ : Equiv.Perm I,
      rule (U.val * H * U.valᴴ) = (fun i => conjAlg U (rule H i)) ∘ σ :=
  not_covariant hH ha hi h₀ h₁

/-- Sharpness: with every member but one scalar, every unitary fixes the family. -/
example {a : Family I n} (ha : a.IsComplete) {i₀ : I} (hbot : ∀ i, i ≠ i₀ → a i = ⊥)
    (U : UnitaryMap n n) : (fun i => conjAlg U (a i)) = a :=
  conjAlg_eq_of_eq_bot ha hbot U

end Selection

section SelectionFamily

/-! ### Covariant choices from a family of Hamiltonians -/

variable {n I J : Type} [Fintype n] [DecidableEq n]

/-- A tuple has the same matrices in the frames `F` and `F W` exactly when `W` commutes with
every member. -/
example {m : Type} [Fintype m] [DecidableEq m] (F : UnitaryMap m n) (W : UnitaryMap n n)
    (Hs : J → Matrix n n ℂ) :
    (∀ j, (F.comp W).val * Hs j * (F.comp W).valᴴ = F.val * Hs j * F.valᴴ) ↔
      ∀ j, W.val * Hs j = Hs j * W.val :=
  frame_matrices_eq_iff F W Hs

/-- For Hermitian members, that is membership in the joint commutant. -/
example (Hs : J → Matrix n n ℂ) (hH : ∀ j, (Hs j).IsHermitian) (W : Matrix n n ℂ) :
    W ∈ jointCommutant Hs ↔ ∀ j, W * Hs j = Hs j * W :=
  mem_jointCommutant hH

/-- A covariant rule with value `a` at `Hs` exists exactly when every unitary commuting with all
members fixes `a`. -/
example (Hs : J → Matrix n n ℂ) (a : Family I n) :
    (∃ rule : (J → Matrix n n ℂ) → Family I n, rule Hs = a ∧
        ∀ (U : UnitaryMap n n) Ks, rule (conjTuple U Ks) = fun i => conjAlg U (rule Ks i)) ↔
      ∀ W : UnitaryMap n n, (∀ j, W.val * Hs j = Hs j * W.val) →
        (fun i => conjAlg W (a i)) = a :=
  exists_covariant_rule_iff Hs a

example (U : UnitaryMap n n) (Hs : J → Matrix n n ℂ) (j : J) :
    conjTuple U Hs j = U.val * Hs j * U.valᴴ := rfl

/-- With scalar joint commutant, every family is the value of a covariant rule. -/
example (Hs : J → Matrix n n ℂ) (hH : ∀ j, (Hs j).IsHermitian) (hbot : jointCommutant Hs = ⊥)
    (a : Family I n) :
    ∃ rule : (J → Matrix n n ℂ) → Family I n, rule Hs = a ∧
      ∀ (U : UnitaryMap n n) Ks, rule (conjTuple U Ks) = fun i => conjAlg U (rule Ks i) :=
  exists_covariant_rule_of_eq_bot hH hbot a

/-- With one Hermitian member, no complete family with two factors of dimension at least two
is. -/
example [Fintype I] [DecidableEq I] (H : Matrix n n ℂ) (hH : H.IsHermitian) (a : Family I n)
    (ha : a.IsComplete) {i₀ i₁ : I} (hi : i₀ ≠ i₁) (h₀ : 2 ≤ a.profile i₀)
    (h₁ : 2 ≤ a.profile i₁) :
    ¬ ∃ rule : (Unit → Matrix n n ℂ) → Family I n, rule (fun _ => H) = a ∧
      ∀ (U : UnitaryMap n n) Ks, rule (conjTuple U Ks) = fun i => conjAlg U (rule Ks i) :=
  not_exists_covariant_rule_single hH ha hi h₀ h₁

end SelectionFamily

section Bridge

open Anamnesis

variable {n : Type} [Fintype n] [DecidableEq n] {a : Family (Fin 3) n}

/-! ### Intrinsic observations and coordinate transport -/

/-- A state is a complex-linear unital functional, nonnegative on every `X* X`. -/
example {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] (ω : State A) :
    ω 1 = 1 ∧ ∀ X : A, 0 ≤ (ω (star X * X)).re ∧ (ω (star X * X)).im = 0 :=
  ⟨ω.map_one', ω.nonneg'⟩

/-- Restriction is precomposition with the inclusion, and it composes. -/
example {A B C : Alg n} (h₁ : A ≤ B) (h₂ : B ≤ C) (ω : State C) (X : A) :
    State.restrict h₁ (State.restrict h₂ ω) X = ω (StarSubalgebra.inclusion (h₁.trans h₂) X) ∧
      State.restrict h₁ (State.restrict h₂ ω) = State.restrict (h₁.trans h₂) ω :=
  ⟨rfl, State.restrict_restrict h₁ h₂ ω⟩

/-- The overlap law `a_AB ⊓ a_BC = a_B`, from the grouped laws. -/
example (h : a.IsComplete) : (a 0 ⊔ a 1) ⊓ (a 1 ⊔ a 2) = a 1 := h.roleAB_inf_roleBC

/-- The observation datum is the pullback of the two restrictions; comparison restricts
`X ↦ Tr (ρ X)`; the ordinary completion type is its fiber. -/
example : ObsDatum a = Function.Pullback (State.restrict a.roleB_le_roleAB : State a.roleAB → _)
    (State.restrict a.roleB_le_roleBC : State a.roleBC → _) := rfl

example (ρ : Density n) (X : a.roleAB) (Y : a.roleBC) :
    (compareObs a ρ).fst X = (ρ.val * X).trace ∧ (compareObs a ρ).snd Y = (ρ.val * Y).trace :=
  ⟨rfl, rfl⟩

example (d : ObsDatum a) : ObsCompletion a d = {ρ : Density n // compareObs a ρ = d} := rfl

/-- Right-associated coordinates and the coordinate matrix of a realization. -/
example (κ : Fin 3 → Type) (x : ∀ i, κ i) : triple κ x = (x 0, (x 1, x 2)) := rfl

example (r : Realization a) :
    r.Ftri = Matrix.reindex (triple r.κ) (Equiv.refl n) r.F ∧ r.Ftriᴴ * r.Ftri = 1 ∧
      r.Ftri * r.Ftriᴴ = 1 :=
  ⟨r.Ftri_eq, r.Ftri_unitary⟩

/-- The role algebras in coordinates: `AB` through `extC`, `BC` through `extA`, `B` through
`extB`. -/
example (r : Realization a) (X : Matrix (r.κ 0 × r.κ 1) (r.κ 0 × r.κ 1) ℂ)
    (Y : Matrix (r.κ 1 × r.κ 2) (r.κ 1 × r.κ 2) ℂ) (Z : Matrix (r.κ 1) (r.κ 1) ℂ) :
    (r.roleAB X : Matrix n n ℂ) = r.Ftriᴴ * extC X * r.Ftri ∧
      (r.roleBC Y : Matrix n n ℂ) = r.Ftriᴴ * extA Y * r.Ftri ∧
      (r.roleB Z : Matrix n n ℂ) = r.Ftriᴴ * extB Z * r.Ftri :=
  ⟨r.roleAB_apply X, r.roleBC_apply Y, r.roleB_apply Z⟩

/-- Rectangular density transport, its inverse, and its agreements and entropy invariance. -/
example {m : Type} [Fintype m] [DecidableEq m] (F : UnitaryMap m n) (ρ : Density n)
    (σ : Density m) :
    (Density.conjRect F ρ).val = F.val * ρ.val * F.valᴴ ∧
      ((Density.conjRect F).symm σ).val = F.valᴴ * σ.val * F.val ∧
      (Density.conjRect F).symm (Density.conjRect F ρ) = ρ ∧
      Density.conjRect F ((Density.conjRect F).symm σ) = σ ∧
      vonNeumannEntropy (Density.conjRect F ρ) = vonNeumannEntropy ρ :=
  ⟨rfl, rfl, Equiv.symm_apply_apply _ ρ, Equiv.apply_symm_apply _ σ,
    vonNeumannEntropy_conjRect F ρ⟩

example (U : unitaryGroup n ℂ) (ρ : Density n) :
    Density.conjRect (UnitaryMap.ofUnitary U) ρ = conjDensity U ρ :=
  Density.conjRect_ofUnitary U ρ

example {m : Type} [Fintype m] [DecidableEq m] (e : n ≃ m) (ρ : Density n) :
    Density.conjRect (UnitaryMap.ofEquiv e) ρ = reindexDensity e ρ :=
  Density.conjRect_ofEquiv e ρ

/-! ### Density representatives and the datum equivalence -/

/-- States on a full matrix algebra are densities. -/
example {k : Type} [Fintype k] [DecidableEq k] (ω : State (Matrix k k ℂ)) (X : Matrix k k ℂ) :
    ω X = (ω.density.val * X).trace :=
  ω.apply_eq_trace_density X

noncomputable example {k : Type} [Fintype k] [DecidableEq k] :
    State (Matrix k k ℂ) ≃ Density k :=
  State.densityEquiv

/-- Unique local representatives of arbitrary states on the roles. -/
example (r : Realization a) (ω : State a.roleAB) (σ : Density (r.κ 0 × r.κ 1)) :
    r.repAB ω = σ ↔ ∀ X, ω (r.roleAB X) = (σ.val * X).trace :=
  r.repAB_eq_iff ω σ

example (r : Realization a) (ω : State a.roleBC) (τ : Density (r.κ 1 × r.κ 2)) :
    r.repBC ω = τ ↔ ∀ Y, ω (r.roleBC Y) = (τ.val * Y).trace :=
  r.repBC_eq_iff ω τ

example (r : Realization a) (ω : State (a 1)) (γ : Density (r.κ 1)) :
    r.repB ω = γ ↔ ∀ Z, ω (r.roleB Z) = (γ.val * Z).trace :=
  r.repB_eq_iff ω γ

/-- Agreement of restricted functionals is the overlap equation. -/
example (r : Realization a) (ω : State a.roleAB) (ω' : State a.roleBC) :
    State.restrict a.roleB_le_roleAB ω = State.restrict a.roleB_le_roleBC ω' ↔
      traceLeftDensity (r.repAB ω) = traceRightDensity (r.repBC ω') :=
  r.restrict_eq_iff_overlap ω ω'

/-- The datum equivalence on the whole datum types. -/
noncomputable example (r : Realization a) : ObsDatum a ≃ Datum (r.κ 0) (r.κ 1) (r.κ 2) :=
  r.obsDatumEquiv

example (r : Realization a) (d : ObsDatum a) :
    (r.obsDatumEquiv d).sigma = r.repAB d.fst ∧ (r.obsDatumEquiv d).tau = r.repBC d.snd :=
  ⟨rfl, rfl⟩

example (r : Realization a) (e : Datum (r.κ 0) (r.κ 1) (r.κ 2)) (X Y) :
    (r.obsDatumEquiv.symm e).fst (r.roleAB X) = (e.sigma.val * X).trace ∧
      (r.obsDatumEquiv.symm e).snd (r.roleBC Y) = (e.tau.val * Y).trace :=
  r.obsDatumEquiv_symm_apply e X Y

/-- Representatives of a restricted global state are the actual marginals. -/
example (r : Realization a) (ρ : Density n) :
    r.repAB (compareObs a ρ).fst = marginalAB (r.coords ρ) ∧
      r.repBC (compareObs a ρ).snd = marginalBC (r.coords ρ) :=
  ⟨r.repAB_compareObs ρ, r.repBC_compareObs ρ⟩

example (r : Realization a) (ρ : Density n) :
    r.repB (State.restrictTo (a 1) (State.ofDensity ρ)) = marginalB (r.coords ρ) :=
  r.repB_compareObs ρ

/-- The local trace formulas `Tr (ρ F* (X ⊗ 1_C) F) = Tr (ρ_AB X)`, and on `BC` and `B`. -/
example (r : Realization a) (ρ : Density n) (X : Matrix (r.κ 0 × r.κ 1) (r.κ 0 × r.κ 1) ℂ)
    (Y : Matrix (r.κ 1 × r.κ 2) (r.κ 1 × r.κ 2) ℂ) (Z : Matrix (r.κ 1) (r.κ 1) ℂ) :
    (ρ.val * (r.Ftriᴴ * extC X * r.Ftri)).trace = ((marginalAB (r.coords ρ)).val * X).trace ∧
      (ρ.val * (r.Ftriᴴ * extA Y * r.Ftri)).trace = ((marginalBC (r.coords ρ)).val * Y).trace ∧
      (ρ.val * (r.Ftriᴴ * extB Z * r.Ftri)).trace = ((marginalB (r.coords ρ)).val * Z).trace := by
  rw [← r.roleAB_apply, ← r.roleBC_apply, ← r.roleB_apply]
  exact ⟨r.trace_mul_roleAB ρ X, r.trace_mul_roleBC ρ Y, r.trace_mul_roleB ρ Z⟩

/-- `extC X` is `X ⊗ 1_C` in right-associated coordinates. -/
example {ιA ιB ιC : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    [Fintype ιC] [DecidableEq ιC] (X : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    extC (ιC := ιC) X = Matrix.reindex (Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC)
      (X ⊗ₖ (1 : Matrix ιC ιC ℂ)) :=
  rfl

/-- Both round trips of the datum equivalence (its `Equiv` inverse laws). -/
example (r : Realization a) (d : ObsDatum a) (e : Datum (r.κ 0) (r.κ 1) (r.κ 2)) :
    r.obsDatumEquiv.symm (r.obsDatumEquiv d) = d ∧ r.obsDatumEquiv (r.obsDatumEquiv.symm e) = e :=
  ⟨r.obsDatumEquiv.symm_apply_apply d, r.obsDatumEquiv.apply_symm_apply e⟩

/-- Normalization: `(1_m / m) ⊗ σ` represents `σ` under `X ↦ 1 ⊗ X`; `1_m ⊗ σ` gives `m` on
the identity. -/
example {k : Type} [Fintype k] [DecidableEq k] (m : Type) [Fintype m] [DecidableEq m]
    [Nonempty m] (σ : Density k) (X : Matrix k k ℂ) :
    ((uniformExtension m σ).val * ((1 : Matrix m m ℂ) ⊗ₖ X)).trace = (σ.val * X).trace ∧
      (((1 : Matrix m m ℂ) ⊗ₖ σ.val) * ((1 : Matrix m m ℂ) ⊗ₖ (1 : Matrix k k ℂ))).trace =
        Fintype.card m :=
  ⟨trace_uniformExtension_mul m σ X, trace_one_kronecker_density m σ⟩

/-! ### Comparison and completion fibers -/

example (r : Realization a) (ρ : Density n) :
    r.obsDatumEquiv (compareObs a ρ) = Anamnesis.compare (r.coords ρ) :=
  r.obsDatumEquiv_compareObs ρ

noncomputable example (r : Realization a) (d : ObsDatum a) :
    ObsCompletion a d ≃ Completion (r.obsDatumEquiv d) :=
  r.completionEquiv d

example (r : Realization a) (d : ObsDatum a) (ρ : ObsCompletion a d)
    (σ : Completion (r.obsDatumEquiv d)) :
    (r.completionEquiv d ρ).val = r.coords ρ.val ∧
      ((r.completionEquiv d).symm σ).val = r.coords.symm σ.val :=
  ⟨rfl, rfl⟩

/-- Bell calibration: a lawful intrinsic datum with empty ordinary fiber. -/
example : Models.bellObs = Models.rStd.obsDatumEquiv.symm Anamnesis.Models.bellDatum := rfl

example : IsEmpty (ObsCompletion Models.stdTriple Models.bellObs) :=
  Models.bellObs_completion_isEmpty

/-! ### Realization independence -/

variable [Nonempty n]

example (h : a.IsComplete) (r : Realization a) (d : ObsDatum a) (ρ : Density n) :
    thetaFor h d = r.Ftriᴴ * Theta (r.obsDatumEquiv d) * r.Ftri ∧
      r.coords (recoverFor h d) = Anamnesis.recover (r.obsDatumEquiv d) ∧
      (MarkovFor h ρ ↔ Anamnesis.Markov (r.coords ρ)) ∧
      cmiFor h ρ = Anamnesis.cmi (r.coords ρ) :=
  ⟨thetaFor_eq h r d, recoverFor_eq h r d, markovFor_iff h r ρ, cmiFor_eq h r ρ⟩

/-- `recover_a(d) = F_tri* recover(d_F) F_tri` on underlying matrices. -/
example (h : a.IsComplete) (r : Realization a) (d : ObsDatum a) :
    (recoverFor h d).val = r.Ftriᴴ * (Anamnesis.recover (r.obsDatumEquiv d)).val * r.Ftri :=
  recoverFor_val_eq h r d

example (h : a.IsComplete) (ρ : Density n) :
    MarkovFor h ρ ↔ ∃ r : Realization a, Anamnesis.Markov (r.coords ρ) :=
  markovFor_iff_exists h ρ

/-- Two realizations differ by `localEquiv` after `localUnitary` in right-associated
coordinates. -/
example (r r' : Realization a) :
    ∃ (f : ∀ i, r.κ i ≃ r'.κ i) (u : ∀ i, unitaryGroup (r.κ i) ℂ),
      r'.F = (UnitaryMap.ofEquiv (Equiv.piCongrRight f)).val *
        ((tensorUnitary u : Matrix (∀ i, r.κ i) (∀ i, r.κ i) ℂ) * r.F) :=
  r.exists_change r'

/-! ### The closing results -/

variable (h : a.IsComplete)

example (d : ObsDatum a) :
    (recoverFor h d).val = thetaFor h d * (thetaFor h d)ᴴ ∧
      (compareObs a (recoverFor h d)).snd = d.snd ∧
      ((compareObs a (recoverFor h d)).fst = d.fst ↔ IsStarNormal (thetaFor h d)) :=
  ⟨recoverFor_val h d, compareObs_recoverFor_snd h d, compareObs_recoverFor_fst_iff h d⟩

example (ρ : Density n) : 0 ≤ cmiFor h ρ ∧ (MarkovFor h ρ ↔ cmiFor h ρ = 0) :=
  ⟨cmiFor_nonneg h ρ, markovFor_iff_cmiFor_eq_zero h ρ⟩

example (d : ObsDatum a) :
    (Nonempty (MarkovCompletionFor h d) ↔ IsStarNormal (thetaFor h d)) ∧
      Subsingleton (MarkovCompletionFor h d) :=
  ⟨markovCompletionFor_nonempty_iff h d, inferInstance⟩

example (d : ObsDatum a) (hd : IsStarNormal (thetaFor h d)) (ρ : Density n)
    (hρ : MarkovFor h ρ) :
    compareObs a (recoverFor h d) = d ∧ recoverFor h (compareObs a ρ) = ρ :=
  ⟨compareObs_recoverFor h d hd, recoverFor_compareObs h hρ⟩

noncomputable example :
    {ρ : Density n // MarkovFor h ρ} ≃ {d : ObsDatum a // IsStarNormal (thetaFor h d)} :=
  markovEquivFor h

example (ρ : {ρ : Density n // MarkovFor h ρ})
    (d : {d : ObsDatum a // IsStarNormal (thetaFor h d)}) :
    (markovEquivFor h ρ).val = compareObs a ρ.val ∧
      ((markovEquivFor h).symm d).val = recoverFor h d.val :=
  ⟨rfl, rfl⟩

example (ρ : {ρ : Density n // MarkovFor h ρ})
    (d : {d : ObsDatum a // IsStarNormal (thetaFor h d)}) :
    (markovEquivFor h).symm (markovEquivFor h ρ) = ρ ∧
      markovEquivFor h ((markovEquivFor h).symm d) = d :=
  ⟨(markovEquivFor h).symm_apply_apply ρ, (markovEquivFor h).apply_symm_apply d⟩

example (d : ObsDatum a) (hd : IsStarNormal (thetaFor h d)) (ρ : ObsCompletion a d) :
    vonNeumannEntropy (recoverFor h d) - vonNeumannEntropy ρ.val = cmiFor h ρ.val ∧
      vonNeumannEntropy ρ.val ≤ vonNeumannEntropy (recoverFor h d) ∧
      (vonNeumannEntropy ρ.val = vonNeumannEntropy (recoverFor h d) ↔ ρ.val = recoverFor h d) :=
  ⟨entropy_gap_for h d hd ρ, entropy_le_recoverFor h d hd ρ, entropy_eq_recoverFor_iff h d hd ρ⟩

/-- In every realization the recovery is the ampliated CPTP `petzChannel` applied to the
supplied `AB` density. -/
example (r : Realization a) (d : ObsDatum a) :
    (r.coords (recoverFor h d)).val =
        ampliate (r.κ 0) (petzChannel (r.obsDatumEquiv d)) (r.obsDatumEquiv d).sigma.val ∧
      IsChannel (petzChannel (r.obsDatumEquiv d)) ∧
      petzChannel (r.obsDatumEquiv d) (gamma (r.obsDatumEquiv d)) =
        (r.obsDatumEquiv d).tau.val :=
  ⟨recoverFor_eq_channel h r d, isChannel_petzChannel_for r d, petzChannel_for_gamma r d⟩

/-- The support convention is Anamnesis's: no faithfulness of the overlap is assumed. -/
example (r : Realization a) (d : ObsDatum a) {X : Matrix (r.κ 1) (r.κ 1) ℂ}
    (hX : supportProj (gammaIsHermitian (r.obsDatumEquiv d)) * X *
      supportProj (gammaIsHermitian (r.obsDatumEquiv d)) = X) :
    petzChannel (r.obsDatumEquiv d) X = petzCandidate (r.obsDatumEquiv d) X :=
  petzChannel_for_eq_candidate_of_support r d hX

/-! ### Ambient covariance and ordered roles -/

example (U : UnitaryMap n n) (ρ : Density n) (d : ObsDatum a) :
    compareObs (a.conj U) (Density.conjRect U ρ) = ObsDatum.conj U (compareObs a ρ) ∧
      thetaFor (h.conj U) (ObsDatum.conj U d) = U.val * thetaFor h d * U.valᴴ ∧
      recoverFor (h.conj U) (ObsDatum.conj U d) = Density.conjRect U (recoverFor h d) ∧
      (MarkovFor (h.conj U) (Density.conjRect U ρ) ↔ MarkovFor h ρ) ∧
      cmiFor (h.conj U) (Density.conjRect U ρ) = cmiFor h ρ :=
  ⟨compareObs_conj U ρ, thetaFor_conj U h d, recoverFor_conj U h d, markovFor_conj U h ρ,
    cmiFor_conj U h ρ⟩

example (r : Realization a) (U : UnitaryMap n n) (ρ : Density n) :
    (r.conj U).F = r.F * U.valᴴ ∧ (r.conj U).Ftri = r.Ftri * U.valᴴ ∧
      (r.conj U).coords (Density.conjRect U ρ) = r.coords ρ :=
  ⟨rfl, r.conj_Ftri U, r.conj_coords U ρ⟩

example {κ : Fin 3 → Type} (σ : Equiv.Perm (Fin 3)) (x : ∀ i, κ i) :
    permute σ (x 0, (x 1, x 2)) = (x (σ 0), (x (σ 1), x (σ 2))) :=
  permute_apply σ x

example (r : Realization a) (σ : Equiv.Perm (Fin 3)) (ρ : Density n) :
    (r.relabel σ).Ftri = Matrix.reindex (permute σ) (Equiv.refl n) r.Ftri ∧
      (r.relabel σ).coords ρ = reindexDensity (permute σ) (r.coords ρ) ∧
      Family.roleAB (a ∘ σ) = a (σ 0) ⊔ a (σ 1) ∧ (a ∘ σ) 1 = a (σ 1) :=
  ⟨r.relabel_Ftri σ, r.relabel_coords σ ρ, rfl, rfl⟩

end Bridge

section EntropyField

open Anamnesis Descent

variable {n : Type} [Fintype n] [DecidableEq n]

/-! ### Entropy as a defect field -/

/-- The entropy of a state on a full algebra is computed along every star isomorphism, and is
invariant under star isomorphisms of the algebra. -/
example {k : Type} [Fintype k] [DecidableEq k] {D : Alg n} (e : Matrix k k ℂ ≃⋆ₐ[ℂ] D)
    (ω : State D) : ω.entropy = vonNeumannEntropy (State.congr e ω).density :=
  State.entropy_eq e ω

example {m : Type} [Fintype m] [DecidableEq m] {E : Alg m} {D : Alg n} (ψ : E ≃⋆ₐ[ℂ] D)
    (ω : State D) : (State.congr ψ ω).entropy = ω.entropy :=
  State.entropy_congr ψ ω

/-- The field on sets of labels, and its defect. -/
example {I : Type} (a : Family I n) (ρ : Density n) (S T : Set I) :
    entropyField a ρ S = (State.restrictTo (a.join S) (State.ofDensity ρ)).entropy ∧
      defect (entropyField a ρ) S T = entropyField a ρ S + entropyField a ρ T -
        entropyField a ρ (S ∩ T) - entropyField a ρ (S ∪ T) :=
  ⟨rfl, rfl⟩

example (ρ : Density n) : algEntropy ρ ⊤ = vonNeumannEntropy ρ := algEntropy_top ρ

/-- Three labels: the defect at `{A, B}, {B, C}` is the conditional mutual information, and it
vanishes exactly when recovery returns the state. -/
example [Nonempty n] {a : Family (Fin 3) n} (h : a.IsComplete) (ρ : Density n) :
    defect (entropyField a ρ) {0, 1} {1, 2} = cmiFor h ρ ∧
      (defect (entropyField a ρ) {0, 1} {1, 2} = 0 ↔ recoverFor h (compareObs a ρ) = ρ) :=
  ⟨defect_entropyField_pair h ρ, defect_entropyField_pair_eq_zero_iff h ρ⟩

example {a : Family (Fin 3) n} (r : Realization a) (ρ : Density n) :
    defect (entropyField a ρ) {0, 1} {1, 2} = cmi (r.coords ρ) :=
  r.defect_entropyField_eq_cmi ρ

example [Nonempty n] {a : Family (Fin 3) n} (h : a.IsComplete) (ρ : Density n) :
    MarkovFor h ρ ↔ recoverFor h (compareObs a ρ) = ρ :=
  markovFor_iff_recoverFor_compareObs h ρ

/-- Any labels: three disjoint label sets covering them group into a complete three-role family,
whose conditional mutual information is the defect at `A ∪ B, B ∪ C`. -/
example {I : Type} [Nonempty n] {a : Family I n} (h : a.IsComplete) {A B C : Set I}
    (hP : IsPartition3 A B C) (ρ : Density n) :
    a.group3 A B C = ![a.join A, a.join B, a.join C] ∧ (a.group3 A B C).IsComplete ∧
      defect (entropyField a ρ) (A ∪ B) (B ∪ C) = cmiFor (h.group3 hP) ρ ∧
      0 ≤ defect (entropyField a ρ) (A ∪ B) (B ∪ C) ∧
      (defect (entropyField a ρ) (A ∪ B) (B ∪ C) = 0 ↔ MarkovFor (h.group3 hP) ρ) :=
  ⟨rfl, h.group3 hP, defect_entropyField_eq_cmiFor h hP ρ, defect_entropyField_nonneg h hP ρ,
    defect_entropyField_eq_zero_iff h hP ρ⟩

example {I : Type} (A B C : Set I) :
    IsPartition3 A B C ↔ Disjoint A B ∧ Disjoint B C ∧ Disjoint A C ∧ A ∪ B ∪ C = Set.univ :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- Marginalization: every grouping of a complete family is a full matrix algebra carrying a
complete subfamily with the same entropies. -/
example {I : Type} [Nonempty n] {a : Family I n} (h : a.IsComplete) (ρ : Density n) (U : Set I) :
    ∃ (k : Type) (_ : Fintype k) (_ : DecidableEq k) (b : Family U k) (σ : Density k),
      b.IsComplete ∧ ∀ S : Set U, entropyField b σ S = entropyField a ρ (Subtype.val '' S) :=
  h.exists_marginal ρ U

/-- **Strong subadditivity on every pair**: the entropy field is submodular. -/
example {I : Type} [Nonempty n] {a : Family I n} (h : a.IsComplete) (ρ : Density n) :
    Submodular (entropyField a ρ) :=
  submodular_entropyField h ρ

/-- A field that decreases somewhere is outside the finite Gibbs class and its envelope. -/
example {R : Type*} [Lattice R] {K : ContextField R ℝ} {s t : R} (hst : s ≤ t) (hK : K t < K s) :
    ¬ Realizable K ∧ ¬ ∃ Z, IsPositiveValuation Z ∧ logField Z = K :=
  ⟨not_realizable_of_lt hst hK, not_logField_of_lt hst hK⟩

end EntropyField

section Ghz

open Anamnesis Merismos.Models

/-! ### Fixed-state control 5 -/

example : stdTriple.IsComplete ∧ ghzFamily.IsComplete :=
  ⟨stdTriple_isComplete, ghzFamily_isComplete⟩

/-- `a = F* LocalAlgebra F` with `F = 1` and `b = G* LocalAlgebra G`, in right-associated
coordinates; `G = CNOT_AC CNOT_AB (H ⊗ 1)`. -/
example : stdCoords3 = UnitaryMap.ofEquiv (triple qubit3).symm ∧ stdTriple = induced stdCoords3 ∧
    ghzFamily = induced (stdCoords3.comp ghzG) ∧ rStd.Ftri = 1 ∧ rGhz.Ftri = ghzG.val :=
  ⟨rfl, rfl, rfl, rStd_Ftri, rGhz_Ftri⟩

example : ghzG = (UnitaryMap.ofEquiv cnotAC).comp
    ((UnitaryMap.ofEquiv cnotAB).comp (hadamardU.kronecker (UnitaryMap.id (Fin 2 × Fin 2)))) ∧
    hadamardU.val = !![amp, amp; amp, -amp] ∧ amp = ((Real.sqrt 2)⁻¹ : ℝ) :=
  ⟨rfl, rfl, rfl⟩

example (x : Q3) :
    cnotAB x = (x.1, (x.2.1 + x.1, x.2.2)) ∧ cnotAC x = (x.1, (x.2.1, x.2.2 + x.1)) :=
  ⟨rfl, rfl⟩

/-- `ρ = |000⟩⟨000|`, the GHZ mixture, and the pulled-back recovery as diagonal states. -/
example : zeroState = diagonalEmbed pZero ∧ ghzMix = diagonalEmbed pGhz ∧
    halfMix000_100 = diagonalEmbed pMix000_100 :=
  ⟨zeroState_eq, rfl, rfl⟩

example (x : Q3) :
    pZero.val x = (if x = (0, (0, 0)) then 1 else 0) ∧
      pGhz.val x = (if x = (0, (0, 0)) ∨ x = (1, (1, 1)) then 1 / 2 else 0) ∧
      pMix000_100.val x = (if x.2 = (0, 0) then 1 / 2 else 0) :=
  ⟨rfl, rfl, rfl⟩

example : ghzG.val *ᵥ ket000 = ghzVector ∧ rGhz.coords zeroState = ghzState ∧
    rStd.coords zeroState = zeroState :=
  ⟨ghzG_mulVec, rGhz_coords_zeroState, rStd_coords_zeroState⟩

example : MarkovFor stdTriple_isComplete zeroState ∧ cmiFor stdTriple_isComplete zeroState = 0 ∧
    recoverFor stdTriple_isComplete (compareObs stdTriple zeroState) = zeroState :=
  ⟨markovFor_std, cmiFor_std, recoverFor_std⟩

example : ¬ MarkovFor ghzFamily_isComplete zeroState ∧
    cmiFor ghzFamily_isComplete zeroState = Real.log 2 ∧ 0 < Real.log 2 :=
  ⟨not_markovFor_ghz, cmiFor_ghz, log_two_pos⟩

example : vonNeumannEntropy ghzState = 0 ∧
    vonNeumannEntropy (marginalAB ghzState) = Real.log 2 ∧
    vonNeumannEntropy (marginalBC ghzState) = Real.log 2 ∧
    vonNeumannEntropy (marginalB ghzState) = Real.log 2 :=
  ⟨entropy_ghzState, ghz_marginal_entropies⟩

example : IsStarNormal (thetaFor stdTriple_isComplete (compareObs stdTriple zeroState)) ∧
    IsStarNormal (thetaFor ghzFamily_isComplete (compareObs ghzFamily zeroState)) :=
  ⟨std_markovCompletion.2, ghz_markovCompletion.2⟩

example : rGhz.coords (recoverFor ghzFamily_isComplete (compareObs ghzFamily zeroState)) = ghzMix ∧
    recoverFor ghzFamily_isComplete (compareObs ghzFamily zeroState) = halfMix000_100 ∧
    recoverFor ghzFamily_isComplete (compareObs ghzFamily zeroState) ≠ zeroState :=
  ⟨recoverFor_ghz_coords, recoverFor_ghz_ambient, recoverFor_ghz_ne⟩

/-- The entropy field of the GHZ family: `S(B) = log 2 > 0 = S(ABC)`, so it is not monotone,
not realizable and not a logarithmic positive valuation; its defect at `{A, B}, {B, C}` is
`log 2`. -/
example : entropyField ghzFamily zeroState {1} = Real.log 2 ∧
    entropyField ghzFamily zeroState Set.univ = 0 ∧
    ¬ Monotone (entropyField ghzFamily zeroState) ∧
    ¬ Descent.Realizable (entropyField ghzFamily zeroState) ∧
    ¬ (∃ Z, Descent.IsPositiveValuation Z ∧
      Descent.logField Z = entropyField ghzFamily zeroState) ∧
    Descent.defect (entropyField ghzFamily zeroState) {0, 1} {1, 2} = Real.log 2 :=
  ⟨entropyField_ghz_B, entropyField_ghz_univ, not_monotone_entropyField_ghz,
    not_realizable_entropyField_ghz, not_logField_entropyField_ghz, defect_entropyField_ghz⟩

end Ghz

end Merismos.Status
