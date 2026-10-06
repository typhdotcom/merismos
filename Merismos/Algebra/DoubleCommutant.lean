import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.RingTheory.SimpleModule.Basic
import Merismos.Algebra.Invariant
import Merismos.Family

/-!
# Double commutation

For a unital star subalgebra `A` of operators on a finite-dimensional complex inner product
space, `A'' = A`. The space is a semisimple `A`-module because the orthogonal complement of an
`A`-submodule is again one; Jacobson's density theorem then produces, for an operator commuting
with every `A`-linear endomorphism, an element of `A` agreeing with it on a basis.

The matrix statement `commutant (commutant D) = D` is transported through
`Matrix.toEuclideanCLM`, the star-algebra equivalence between `Matrix n n ℂ` and operators on
`EuclideanSpace ℂ n`.
-/

namespace Merismos

open ContinuousLinearMap Module

namespace Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

attribute [local instance] completeSpace

variable (A : StarSubalgebra ℂ (E →L[ℂ] E))

local instance : IsScalarTower ℂ A.toSubalgebra E := ⟨fun _ _ _ => rfl⟩

/-- The `ℂ`-subspace underlying an `A`-submodule is invariant. -/
theorem isInvariant_restrictScalars (N : Submodule A.toSubalgebra E) :
    IsInvariant A (N.restrictScalars ℂ) :=
  fun T hT _ hx => N.smul_mem (⟨T, hT⟩ : A.toSubalgebra) hx

/-- `E` is a semisimple `A`-module: orthogonal complements are complements. -/
theorem isSemisimpleModule : IsSemisimpleModule A.toSubalgebra E := by
  rw [isSemisimpleModule_iff]
  refine ⟨fun N => ?_⟩
  set Nc := N.restrictScalars ℂ
  have hinv : IsInvariant A Ncᗮ := (isInvariant_restrictScalars A N).orthogonal
  let N' : Submodule A.toSubalgebra E :=
    { carrier := Ncᗮ
      add_mem' := Ncᗮ.add_mem
      zero_mem' := Ncᗮ.zero_mem
      smul_mem' := fun r x hx => hinv r.1 r.2 x hx }
  refine ⟨N', ?_, ?_⟩
  · rw [disjoint_iff, eq_bot_iff]
    intro x hx
    have : x ∈ Nc ⊓ Ncᗮ := ⟨hx.1, hx.2⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at this
    exact (Submodule.mem_bot _).2 this
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hx : x = Nc.starProjection x + (x - Nc.starProjection x) := by abel
    rw [hx]
    exact Submodule.add_mem_sup (Nc.starProjection_apply_mem x)
      (Nc.sub_starProjection_mem_orthogonal x)

/-- The double commutant theorem for operator star algebras in finite dimension. -/
theorem opCommutant_opCommutant : opCommutant (opCommutant A) = A := by
  classical
  refine le_antisymm (fun T hT => ?_) fun T hT => ?_
  · have := isSemisimpleModule A
    let f : Module.End (Module.End A.toSubalgebra E) E :=
      { toFun := T
        map_add' := map_add T
        map_smul' := fun g x => by
          let G : E →L[ℂ] E := LinearMap.toContinuousLinearMap (g.restrictScalars ℂ)
          have hG : G ∈ opCommutant A := mem_opCommutant.2 fun S hS => by
            ext y
            exact (g.map_smul (⟨S, hS⟩ : A.toSubalgebra) y).symm
          exact (congrArg (fun U : E →L[ℂ] E => U x) (mem_opCommutant.1 hT G hG)).symm }
    let b := Module.finBasis ℂ E
    obtain ⟨r, hr⟩ := jacobson_density f (Finset.univ.image b)
    have hTr : T = (r : E →L[ℂ] E) := by
      refine ContinuousLinearMap.coe_injective (b.ext fun i => ?_)
      exact hr (b i) (Finset.mem_image_of_mem b (Finset.mem_univ i))
    exact hTr ▸ r.2
  · exact mem_opCommutant.2 fun S hS => (mem_opCommutant.1 hS T hT).symm

end Operator

open Operator

variable {n : Type} [Fintype n] [DecidableEq n]

theorem mem_commutant {D : Alg n} {X : Matrix n n ℂ} :
    X ∈ commutant D ↔ ∀ Y ∈ D, Y * X = X * Y := by
  refine ⟨fun h Y hY => ((StarSubalgebra.mem_centralizer_iff ℂ).1 h Y hY).1, fun h => ?_⟩
  exact (StarSubalgebra.mem_centralizer_iff ℂ).2 fun Y hY => ⟨h Y hY, h (star Y) (star_mem hY)⟩

/-- The star-algebra equivalence of `Matrix n n ℂ` with operators on `EuclideanSpace ℂ n`. -/
noncomputable abbrev toOpEquiv (n : Type) [Fintype n] [DecidableEq n] :
    Matrix n n ℂ ≃⋆ₐ[ℂ] (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
  Matrix.toEuclideanCLM

/-- An embedded algebra as an operator star algebra on `EuclideanSpace ℂ n`. -/
noncomputable def toOp (D : Alg n) :
    StarSubalgebra ℂ (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
  D.map (toOpEquiv n : Matrix n n ℂ →⋆ₐ[ℂ] _)

theorem mem_toOp {D : Alg n} {T : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n} :
    T ∈ toOp D ↔ (toOpEquiv n).symm T ∈ D := by
  refine ⟨fun h => ?_, fun h => ⟨_, h, (toOpEquiv n).apply_symm_apply T⟩⟩
  obtain ⟨X, hX, rfl⟩ := h
  simpa using hX

theorem toOp_mem_toOp {D : Alg n} {X : Matrix n n ℂ} : toOpEquiv n X ∈ toOp D ↔ X ∈ D := by
  rw [mem_toOp, StarAlgEquiv.symm_apply_apply]

theorem toOp_commutant (D : Alg n) : toOp (commutant D) = opCommutant (toOp D) := by
  ext T
  rw [mem_toOp, mem_commutant, mem_opCommutant]
  refine ⟨fun h S hS => ?_, fun h Y hY => ?_⟩
  · have := h _ (mem_toOp.1 hS)
    apply (toOpEquiv n).symm.injective
    rwa [map_mul, map_mul]
  · have := h _ (toOp_mem_toOp.2 hY)
    simpa only [map_mul, StarAlgEquiv.symm_apply_apply] using congrArg (toOpEquiv n).symm this

theorem toOp_injective : Function.Injective (toOp : Alg n → _) := by
  intro D D' h
  ext X
  rw [← toOp_mem_toOp, h, toOp_mem_toOp]

/-- The double commutant theorem: `D'' = D` for every embedded algebra. -/
theorem commutant_commutant (D : Alg n) : commutant (commutant D) = D := by
  apply toOp_injective
  rw [toOp_commutant, toOp_commutant, opCommutant_opCommutant]

end Merismos
