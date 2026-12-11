module

public import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
public import Mathlib.Algebra.Central.Matrix
public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Algebra.Star.UnitaryStarAlgAut
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Algebra.Star.TensorProduct
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.LinearAlgebra.PiTensorProduct.Finite
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Matrix
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.MatrixAlgebra
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.SimpleModule.IsAlgClosed
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import Mathlib.RingTheory.SimpleRing.Matrix

/-!
# Reconnaissance of the pinned mathlib

Each `example` restates a mathlib declaration that Merismos relies on,
with the hypotheses it actually carries at the pinned revision. Compilation is the evidence that
the declaration exists in this form; it proves nothing about Merismos.

The block on Wedderburn–Artin is the algebraic-versus-unitary gap made visible: the imported
conclusions are bare `≃ₐ[ℂ]` equivalences of abstract algebras, with no star, no inner product
and no unitary on the supplied space. The upgrades are proved locally.
-/

@[expose] public section

namespace Merismos.Recon

open Matrix

section StructureTheory

variable (R : Type) [Ring R] [Algebra ℂ R]

/-- Simple finite-dimensional complex algebras are matrix algebras, as bare algebras. -/
example [IsSimpleRing R] [FiniteDimensional ℂ R] :
    ∃ (n : ℕ) (_ : NeZero n), Nonempty (R ≃ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) :=
  IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed ℂ R

/-- Semisimple finite-dimensional complex algebras are products of matrix algebras. The
statement carries neither multiplicities nor a representation on any space. -/
example [IsSemisimpleRing R] [FiniteDimensional ℂ R] :
    ∃ (n : ℕ) (d : Fin n → ℕ), (∀ i, NeZero (d i)) ∧
      Nonempty (R ≃ₐ[ℂ] ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) :=
  IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ R

/-- For an Artinian ring, semisimplicity is vanishing of the Jacobson radical; the route to
semisimplicity of a star-closed matrix subalgebra passes through this criterion. -/
example [IsArtinianRing R] : IsSemisimpleRing R ↔ Ring.jacobson R = ⊥ :=
  IsArtinianRing.isSemisimpleRing_iff_jacobson

/-- Semisimplicity of a module is complementedness of its submodule lattice: every invariant
subspace has an invariant complement. -/
example (M : Type) [AddCommGroup M] [Module R M] [IsSemisimpleModule R M] :
    ComplementedLattice (Submodule R M) :=
  inferInstance

end StructureTheory

section MatrixAlgebra

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]

/-- The full matrix algebra is simple. -/
example : IsSimpleRing (Matrix n n ℂ) := IsSimpleRing.matrix n ℂ

/-- The full matrix algebra is central over `ℂ`. -/
example : Algebra.IsCentral ℂ (Matrix n n ℂ) := Algebra.IsCentral.matrix ℂ ℂ n

/-- Hence conjugations by two unitaries agree exactly when the unitaries differ by a scalar. -/
example (u₁ u₂ : unitary (Matrix n n ℂ)) :
    Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u₁ = Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u₂ ↔
      ∃ α : ℂ, (u₁ : Matrix n n ℂ) = α • (u₂ : Matrix n n ℂ) :=
  Unitary.conjStarAlgAut_ext_iff u₁ u₂

/-- `dim_ℂ M_n(ℂ) = n²`. -/
example :
    Module.finrank ℂ (Matrix n n ℂ) = Fintype.card n * Fintype.card n * Module.finrank ℂ ℂ :=
  Module.finrank_matrix (R := ℂ) (M := ℂ) n n

/-- Unitary conjugation is a star-algebra automorphism `x ↦ u x u*`. -/
example (u : unitary (Matrix n n ℂ)) (x : Matrix n n ℂ) :
    Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u x = u * x * star (u : Matrix n n ℂ) :=
  rfl

/-- The unitary group of matrices, and its defining equation. -/
example (A : Matrix n n ℂ) : A ∈ Matrix.unitaryGroup n ℂ ↔ A * star A = 1 :=
  Matrix.mem_unitaryGroup_iff

/-- The spectral theorem for Hermitian matrices, in the form of a unitary conjugation of a real
diagonal matrix. This is the spectral-splitting input of the spatial normal form. -/
example {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
      (diagonal (RCLike.ofReal ∘ hA.eigenvalues)) :=
  hA.spectral_theorem

end MatrixAlgebra

section Commutants

variable {A : Type} [Semiring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- The star centralizer of a set is a star subalgebra; for star-closed `s` it is the plain
centralizer. -/
example (s : Set A) : StarSubalgebra ℂ A := StarSubalgebra.centralizer ℂ s

example (s : Set A) (z : A) :
    z ∈ StarSubalgebra.centralizer ℂ s ↔ ∀ g ∈ s, g * z = z * g ∧ star g * z = z * star g :=
  StarSubalgebra.mem_centralizer_iff ℂ

/-- A set lies in its double centralizer; the reverse inclusion (`D'' = D`) is not in mathlib
for matrix subalgebras and is proved in `Merismos/Algebra/DoubleCommutant.lean`. -/
example (s : Set A) :
    StarAlgebra.adjoin ℂ s ≤
      StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ s : Set A) :=
  StarAlgebra.adjoin_le_centralizer_centralizer ℂ s

/-- Star subalgebras form a complete lattice, so the join `⨆ i, a i` of a family exists. -/
example : CompleteLattice (StarSubalgebra ℂ A) := StarSubalgebra.completeLattice

example {I : Type} (a : I → StarSubalgebra ℂ A) : StarSubalgebra ℂ A := ⨆ i, a i

/-- Centralizers of a sup are the inf of centralizers, at the plain-subalgebra level. -/
example (S T : Subalgebra ℂ A) :
    Subalgebra.centralizer ℂ ((S ⊔ T : Subalgebra ℂ A) : Set A) =
      Subalgebra.centralizer ℂ (S : Set A) ⊓ Subalgebra.centralizer ℂ (T : Set A) :=
  Subalgebra.centralizer_coe_sup S T

end Commutants

section Tensor

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

open scoped Kronecker TensorProduct

/-- The Kronecker product is the matrix form of the algebra tensor product, as star algebras. -/
example :
    Matrix m m ℂ ⊗[ℂ] Matrix n n ℂ ≃⋆ₐ[ℂ] Matrix (m × n) (m × n) (ℂ ⊗[ℂ] ℂ) :=
  Matrix.kroneckerTMulStarAlgEquiv m n ℂ ℂ ℂ ℂ

/-- Its scalar-collapsed form, as a bare algebra equivalence. -/
example : Matrix m m ℂ ⊗[ℂ] Matrix n n ℂ ≃ₐ[ℂ] Matrix (m × n) (m × n) ℂ :=
  Matrix.kroneckerAlgEquiv m n ℂ

/-- Kronecker products multiply factorwise. -/
example (A B : Matrix m m ℂ) (C D : Matrix n n ℂ) :
    (A * B) ⊗ₖ (C * D) = (A ⊗ₖ C) * (B ⊗ₖ D) :=
  Matrix.mul_kronecker_mul A B C D

/-- Kronecker products of unitaries are unitary. -/
example {U : Matrix m m ℂ} {V : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ)
    (hV : V ∈ Matrix.unitaryGroup n ℂ) : U ⊗ₖ V ∈ Matrix.unitaryGroup (m × n) ℂ :=
  Matrix.kronecker_mem_unitary hU hV

/-- Relabelling of matrix indices is an algebra automorphism. -/
example (e : m ≃ n) : Matrix m m ℂ ≃ₐ[ℂ] Matrix n n ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ e

/-- Finite tensor products over an index type exist as algebras; no inner product is defined
on them at this revision. -/
example {I : Type} (K : I → Type) [∀ i, Ring (K i)] [∀ i, Algebra ℂ (K i)] :
    Algebra ℂ (⨂[ℂ] i, K i) :=
  PiTensorProduct.instAlgebra

/-- The binary Hilbert tensor product carries the product inner product. -/
noncomputable example (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] : InnerProductSpace ℂ (E ⊗[ℂ] F) :=
  TensorProduct.instInnerProductSpace

end Tensor

section Projections

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Dimension count for an orthogonal complement, used to read multiplicities from ranks. -/
example (K : Submodule ℂ E) : Module.finrank ℂ K + Module.finrank ℂ Kᗮ = Module.finrank ℂ E :=
  Submodule.finrank_add_finrank_orthogonal K

end Projections

section RouteInputs

/-! Decisive existing interfaces of the revised route, restated with their hypotheses. -/

open scoped TensorProduct ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I]

/-- `Basis.piTensorProduct`: a basis of the multi-tensor product from bases of the factors; the
input of the dimension count and of the star construction on the tensor product. -/
noncomputable example {κ : I → Type} {M : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    (b : ∀ i, Module.Basis (κ i) ℂ (M i)) : Module.Basis (∀ i, κ i) ℂ (⨂[ℂ] i, M i) :=
  Basis.piTensorProduct b

example {κ : I → Type} {M : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    (b : ∀ i, Module.Basis (κ i) ℂ (M i)) (x : ∀ i, M i) (p : ∀ i, κ i) :
    (Basis.piTensorProduct b).repr (PiTensorProduct.tprod ℂ x) p = ∏ i, (b i).repr (x i) (p i) :=
  Basis.piTensorProduct_repr_tprod_apply b x p

example {κ : I → Type} {M : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    (b : ∀ i, Module.Basis (κ i) ℂ (M i)) (p : ∀ i, κ i) :
    Basis.piTensorProduct b p = PiTensorProduct.tprod ℂ (fun i => b i (p i)) :=
  Basis.piTensorProduct_apply b p

/-- Finiteness of the multi-tensor product of finite modules. -/
example {M : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    [∀ i, Module.Finite ℂ (M i)] : Module.Finite ℂ (⨂[ℂ] i, M i) :=
  PiTensorProduct.finite

/-- Dimension from a finite basis, and the cardinality of a dependent product. -/
example {M ι : Type} [AddCommGroup M] [Module ℂ M] [Fintype ι] (b : Module.Basis ι ℂ M) :
    Module.finrank ℂ M = Fintype.card ι :=
  Module.finrank_eq_card_basis b

example {κ : I → Type} [∀ i, Fintype (κ i)] :
    Fintype.card (∀ i, κ i) = ∏ i, Fintype.card (κ i) :=
  Fintype.card_pi

/-- `PiTensorProduct.lift` identifies multilinear maps with linear maps on the tensor product. -/
example {M : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)] {E : Type}
    [AddCommGroup E] [Module ℂ E] :
    ((∀ i, M i) →ₘₗ[ℂ] E) ≃ₗ[ℂ] (⨂[ℂ] i, M i) →ₗ[ℂ] E :=
  PiTensorProduct.lift

/-- `PiTensorProduct.liftAlgHom`: a multilinear map that sends `1` to `1` and is multiplicative
lifts to an algebra map, with the elementary-tensor computation law. -/
noncomputable example {A : I → Type} [∀ i, Ring (A i)] [∀ i, Algebra ℂ (A i)] {S : Type}
    [Ring S] [Algebra ℂ S] (f : (∀ i, A i) →ₘₗ[ℂ] S) (one : f 1 = 1)
    (mul : ∀ x y, f (x * y) = f x * f y) : (⨂[ℂ] i, A i) →ₐ[ℂ] S :=
  PiTensorProduct.liftAlgHom f one mul

example {A : I → Type} [∀ i, Ring (A i)] [∀ i, Algebra ℂ (A i)] {S : Type} [Ring S]
    [Algebra ℂ S] (f : (∀ i, A i) →ₘₗ[ℂ] S) (one : f 1 = 1)
    (mul : ∀ x y, f (x * y) = f x * f y) (x : ∀ i, A i) :
    PiTensorProduct.liftAlgHom f one mul (PiTensorProduct.tprod ℂ x) = f x := by
  simp

/-- A bijective algebra map is an algebra equivalence, and an algebra equivalence that preserves
`star` is a star-algebra equivalence with the same underlying map. -/
noncomputable example {A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    (f : A →ₐ[ℂ] B) (hf : Function.Bijective f) : A ≃ₐ[ℂ] B :=
  AlgEquiv.ofBijective f hf

example {A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B] [Star A] [Star B]
    (f : A ≃ₐ[ℂ] B) (map_star : ∀ x, f (star x) = star (f x)) : A ≃⋆ₐ[ℂ] B :=
  StarAlgEquiv.ofAlgEquiv f map_star

example {A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B] [Star A] [Star B]
    (f : A ≃ₐ[ℂ] B) (map_star : ∀ x, f (star x) = star (f x)) (x : A) :
    StarAlgEquiv.ofAlgEquiv f map_star x = f x :=
  rfl

/-- The unordered product of pairwise commuting matrices, and its peeling law. -/
example {n : Type} [Fintype n] [DecidableEq n] (f : I → Matrix n n ℂ)
    (comm : ((Finset.univ : Finset I) : Set I).Pairwise (Function.onFun Commute f)) : Matrix n n ℂ :=
  Finset.univ.noncommProd f comm

example {n : Type} [Fintype n] [DecidableEq n] (f : I → Matrix n n ℂ)
    (comm : ((Finset.univ : Finset I) : Set I).Pairwise (Function.onFun Commute f)) (a : I) :
    f a * (Finset.univ.erase a).noncommProd f
        (fun _ hx _ hy hxy => comm (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hxy)
      = Finset.univ.noncommProd f comm :=
  Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ a) f comm

/-- The binary tensor lift of two commuting algebra maps; the control-3 multiplication map. -/
example {A B C : Type} [Ring A] [Ring B] [Ring C] [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ C]
    (f : A →ₐ[ℂ] C) (g : B →ₐ[ℂ] C) (hfg : ∀ x y, Commute (f x) (g y)) :
    A ⊗[ℂ] B →ₐ[ℂ] C :=
  Algebra.TensorProduct.lift f g hfg

/-- The binary tensor star is componentwise; mathlib provides it for two factors only. -/
example {A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B] [StarRing A] [StarRing B]
    [StarModule ℂ A] [StarModule ℂ B] (x : A) (y : B) :
    star (x ⊗ₜ[ℂ] y) = star x ⊗ₜ[ℂ] star y :=
  TensorProduct.star_tmul x y

/-- Injectivity from surjectivity between spaces of equal finite dimension. -/
example {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (H : Module.finrank ℂ V = Module.finrank ℂ W)
    (f : V →ₗ[ℂ] W) : Function.Injective f ↔ Function.Surjective f :=
  LinearMap.injective_iff_surjective_of_finrank_eq_finrank H

/-- Positivity is preserved by rectangular conjugation, the input of the rectangular density
transport. -/
example {m n : Type} [Fintype n] [Fintype m] {A : Matrix n n ℂ} (hA : A.PosSemidef)
    (B : Matrix m n ℂ) : (B * A * Bᴴ).PosSemidef :=
  hA.mul_mul_conjTranspose_same B

/-- The trace inner product on matrices is a definition parameterized by a positive semidefinite
weight, not an instance; at weight `1` it is the Hilbert–Schmidt pairing. -/
noncomputable example {n : Type} [Fintype n] [DecidableEq n] :
    letI : SeminormedAddCommGroup (Matrix n n ℂ) :=
      (1 : Matrix n n ℂ).toMatrixSeminormedAddCommGroup n Matrix.PosSemidef.one
    InnerProductSpace ℂ (Matrix n n ℂ) :=
  (1 : Matrix n n ℂ).toMatrixInnerProductSpace n Matrix.PosSemidef.one

/-- Polynomial functional calculus of a Hermitian matrix is polynomial evaluation; the mechanism
that keeps spectral projections inside a subalgebra. -/
example {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (q : Polynomial ℝ) : cfc (fun x : ℝ => q.eval x) A = Polynomial.aeval A q :=
  cfc_polynomial q A hA

/-- The index splittings used by the label recursion and the three-role bridge. -/
example {κ : I → Type} (i : I) : (∀ j, κ j) ≃ κ i × ∀ j : {j // j ≠ i}, κ j :=
  Equiv.piSplitAt i κ

example {k : ℕ} (κ : Fin (k + 1) → Type) : κ 0 × (∀ i : Fin k, κ i.succ) ≃ ∀ i, κ i :=
  Fin.consEquiv κ

end RouteInputs

section CoordinateTransports

/-! The three coordinate transports of the bridge, with domain, codomain and action. An
equivalence `e : m ≃ l` reindexes `Matrix m _ ℂ` to `Matrix l _ ℂ`, so each must point from the
source coordinates to the target coordinates. -/

open scoped Kronecker

/-- `X ⊗ₖ 1_C` lives on `(A × B) × C`; the associator `(A × B) × C ≃ A × (B × C)`
carries it to right-associated coordinates. -/
example {A B C : Type} [DecidableEq C] (X : Matrix (A × B) (A × B) ℂ) :
    Matrix (A × (B × C)) (A × (B × C)) ℂ :=
  Matrix.reindex (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C) (X ⊗ₖ (1 : Matrix C C ℂ))

example {A B C : Type} [DecidableEq C] (X : Matrix (A × B) (A × B) ℂ) (a a' : A) (b b' : B)
    (c c' : C) :
    Matrix.reindex (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C) (X ⊗ₖ (1 : Matrix C C ℂ))
        (a, (b, c)) (a', (b', c')) = X (a, b) (a', b') * (1 : Matrix C C ℂ) c c' :=
  rfl

variable {I : Type}

/-- Matching profiles by `e i : κ i ≃ κ' i` acts inside each factor,
`x ↦ fun i => e i (x i)`; the base label type is unchanged. -/
example {κ κ' : I → Type} (e : ∀ i, κ i ≃ κ' i) : (∀ i, κ i) ≃ ∀ i, κ' i :=
  Equiv.piCongrRight e

example {κ κ' : I → Type} (e : ∀ i, κ i ≃ κ' i) (x : ∀ i, κ i) :
    Equiv.piCongrRight e x = fun i => e i (x i) :=
  rfl

example {κ κ' : I → Type} {n : Type} (e : ∀ i, κ i ≃ κ' i) (F : Matrix (∀ i, κ i) n ℂ)
    (y : ∀ i, κ' i) (k : n) :
    Matrix.reindex (Equiv.piCongrRight e) (Equiv.refl n) F y k = F (fun i => (e i).symm (y i)) k :=
  rfl

/-- Relabelling along `σ : I' ≃ I` realizes `a ∘ σ` on the factors `κ ∘ σ`,
through `(piCongrLeft κ σ).symm` with action `x ↦ fun i' => x (σ i')`. -/
example {I' : Type} (κ : I → Type) (σ : I' ≃ I) : (∀ i, κ i) ≃ ∀ i', κ (σ i') :=
  (Equiv.piCongrLeft κ σ).symm

example {I' : Type} (κ : I → Type) (σ : I' ≃ I) (x : ∀ i, κ i) :
    (Equiv.piCongrLeft κ σ).symm x = fun i' => x (σ i') :=
  funext (Equiv.piCongrLeft_symm_apply κ σ x)

example {I' n : Type} (κ : I → Type) (σ : I' ≃ I) (F : Matrix (∀ i, κ i) n ℂ) :
    Matrix (∀ i', κ (σ i')) n ℂ :=
  Matrix.reindex (Equiv.piCongrLeft κ σ).symm (Equiv.refl n) F

/-- `permute σ` conjugates the label relabelling by the right-associated coordinates
of any `triple` with `triple κ x = (x 0, (x 1, x 2))`, and permutes the three components. -/
example (triple : ∀ κ : Fin 3 → Type, (∀ i, κ i) ≃ κ 0 × (κ 1 × κ 2)) (κ : Fin 3 → Type)
    (σ : Fin 3 ≃ Fin 3) : κ 0 × (κ 1 × κ 2) ≃ κ (σ 0) × (κ (σ 1) × κ (σ 2)) :=
  (triple κ).symm.trans ((Equiv.piCongrLeft κ σ).symm.trans (triple fun i => κ (σ i)))

example (triple : ∀ κ : Fin 3 → Type, (∀ i, κ i) ≃ κ 0 × (κ 1 × κ 2))
    (htriple : ∀ (κ : Fin 3 → Type) (x : ∀ i, κ i), triple κ x = (x 0, (x 1, x 2)))
    (κ : Fin 3 → Type) (σ : Fin 3 ≃ Fin 3) (x : ∀ i, κ i) :
    ((triple κ).symm.trans ((Equiv.piCongrLeft κ σ).symm.trans (triple fun i => κ (σ i))))
        (x 0, (x 1, x 2)) = (x (σ 0), (x (σ 1), x (σ 2))) := by
  rw [← htriple κ x, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.trans_apply, htriple]
  simp only [Equiv.piCongrLeft_symm_apply]

end CoordinateTransports

end Merismos.Recon
