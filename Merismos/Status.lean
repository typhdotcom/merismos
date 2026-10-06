import Merismos.Forgetting
import Merismos.Family.Multiplication
import Merismos.Models.BlockPair
import Merismos.Models.Boundary
import Merismos.Models.Multiplicity
import Merismos.Models.QubitQutrit

/-!
# Status manifest

Typed examples mirroring the load-bearing claims of `README.md`: the algebra datum, the
completeness predicate and the realization structure (M0), the spatial structure of one
observable algebra with control 3 (M1), and the reconstruction of labelled subsystem structure
with controls 1, 2, 4, the boundary cases and the forgetting obstruction (M2). Every milestone extends this manifest so that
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

section Reconstruction

variable {n I : Type} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]

/-! ### M2: completeness exactly characterizes realizations (D6) -/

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

/-! ### M2: the multiplication star-isomorphism (D7) -/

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

/-! ### M2: local-unitary freedom and the gauge kernel (D8) -/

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

/-! ### M2: the reconstruction equivalence and its transports (D9) -/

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

open Models

/-! ### M2: controls 1, 2, 4 and the boundary cases (D10) -/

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

/-- Boundary cases. -/
example {n : Type} [Fintype n] [DecidableEq n] (D : Alg n) :
    Family.IsComplete (fun _ : Unit => D) ↔ D = ⊤ :=
  singleLabel_isComplete_iff D

example : Family.generated (fun _ : Fin 2 => (⊤ : Alg (Fin 2))) = ⊤ ∧
    ¬ Family.Commuting (fun _ : Fin 2 => (⊤ : Alg (Fin 2))) :=
  doubleFull_generated_not_commuting

example : scalarSlots = ![⊤, ⊥, ⊥] ∧ scalarSlots.IsComplete ∧ scalarSlots.profile = ![2, 1, 1] :=
  ⟨rfl, scalarSlots_isComplete, scalarSlots_profile⟩

example : ∃ r : Realization scalarSlots, ∀ i, Fintype.card (r.κ i) = ![2, 1, 1] i :=
  scalarSlots_realization

example : ¬ Function.Injective (tensorUnitary (κ := scalarFactors)) :=
  tensorUnitary_scalarSlots_not_injective

example : Family.IsComplete (fun _ : Unit => (⊤ : Alg (Fin 1))) ∧ (⊤ : Alg (Fin 1)) = ⊥ := dimOne

/-- Uniqueness needs nonempty labels. -/
example : induced (emptyCoords 1 (by simp)) = induced (emptyCoords (-1) (by simp)) ∧
    ∀ u : ∀ i, unitaryGroup (emptyFactors i) ℂ, (emptyCoords (-1) (by simp)).val ≠
      (tensorUnitary u : Matrix _ _ ℂ) * (emptyCoords 1 (by simp)).val :=
  emptyLabels_nonunique

/-! ### M2: what forgetting loses (D11) -/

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

end Merismos.Status
