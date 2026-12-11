module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.RingTheory.PiTensorProduct

/-!
# The componentwise star on a finite tensor product of star algebras

For complex star algebras `A i`, the involution of `⨂[ℂ] i, A i` is
`star (⨂ₜ i, x i) = ⨂ₜ i, star (x i)`, extended additively and conjugate-linearly. Since
`(xᵢ) ↦ ⨂ₜ i, star (x i)` is conjugate-linear in each slot, it is a complex multilinear map into
`ConjModule`, the same additive group with scalars acting through conjugation; `star` is its
lift. The involution and anti-multiplicativity are checked on elementary tensors, which span.
-/

@[expose] public section

namespace Merismos

open PiTensorProduct ComplexConjugate

open scoped TensorProduct

/-- An additive group with complex scalars acting through conjugation. -/
def ConjModule (T : Type*) : Type _ := T

namespace ConjModule

variable {T : Type*} [AddCommMonoid T] [Module ℂ T]

instance : AddCommMonoid (ConjModule T) := ‹AddCommMonoid T›

instance : Module ℂ (ConjModule T) := Module.compHom T (starRingEnd ℂ)

/-- The identity from `T`. -/
def toConj : T ≃+ ConjModule T := AddEquiv.refl _

theorem toConj_smul (c : ℂ) (t : T) : toConj (c • t) = conj c • toConj t := by
  change c • t = conj (conj c) • t
  rw [Complex.conj_conj]

end ConjModule

open ConjModule

variable {ι : Type*} {A : ι → Type*} [∀ i, Ring (A i)] [∀ i, Algebra ℂ (A i)]
  [∀ i, StarRing (A i)] [∀ i, StarModule ℂ (A i)]

/-- `(xᵢ) ↦ ⨂ₜ i, star (x i)`, complex multilinear into the conjugate module. -/
noncomputable def starMultilinear : (∀ i, A i) →ₘₗ[ℂ] ConjModule (⨂[ℂ] i, A i) where
  toFun x := toConj (tprod ℂ fun i => star (x i))
  map_update_add' x i a b := by
    rw [← map_add]
    congr 1
    simp only [funext fun j => Function.apply_update (fun _ => star) x i _ j, star_add,
      MultilinearMap.map_update_add]
  map_update_smul' x i c a := by
    change toConj (tprod ℂ fun j => star (Function.update x i (c • a) j)) =
      toConj (conj c • tprod ℂ fun j => star (Function.update x i a j))
    congr 1
    simp only [funext fun j => Function.apply_update (fun _ => star) x i _ j, star_smul,
      MultilinearMap.map_update_smul]
    rfl

/-- The componentwise involution. -/
noncomputable instance : Star (⨂[ℂ] i, A i) where
  star t := toConj.symm (lift starMultilinear t)

theorem star_tprod (x : ∀ i, A i) : star (tprod ℂ x) = tprod ℂ fun i => star (x i) := by
  change toConj.symm (lift starMultilinear (tprod ℂ x)) = _
  rw [lift.tprod]
  rfl

theorem tensor_star_add (s t : ⨂[ℂ] i, A i) : star (s + t) = star s + star t := by
  change toConj.symm (lift starMultilinear (s + t)) = _
  rw [map_add, map_add]
  rfl

theorem tensor_star_smul (c : ℂ) (t : ⨂[ℂ] i, A i) : star (c • t) = conj c • star t := by
  change toConj.symm (lift starMultilinear (c • t)) = _
  rw [map_smul]
  rfl

theorem tensor_star_star (t : ⨂[ℂ] i, A i) : star (star t) = t := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    rw [tensor_star_smul, star_tprod, tensor_star_smul, star_tprod, Complex.conj_conj]
    simp only [star_star]
  | add s t hs ht => rw [tensor_star_add, tensor_star_add, hs, ht]

theorem tensor_star_mul (s t : ⨂[ℂ] i, A i) : star (s * t) = star t * star s := by
  induction s using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    induction t using PiTensorProduct.induction_on with
    | smul_tprod r' y =>
      rw [smul_mul_smul_comm, tprod_mul_tprod, tensor_star_smul, star_tprod, tensor_star_smul,
        star_tprod, tensor_star_smul, star_tprod, smul_mul_smul_comm, tprod_mul_tprod, map_mul,
        mul_comm (conj r)]
      congr 2
      funext i
      exact star_mul _ _
    | add t t' ht ht' => rw [mul_add, tensor_star_add, ht, ht', tensor_star_add, add_mul]
  | add s s' hs hs' => rw [add_mul, tensor_star_add, hs, hs', tensor_star_add, mul_add]

noncomputable instance : InvolutiveStar (⨂[ℂ] i, A i) where
  star_involutive := tensor_star_star

noncomputable instance : StarRing (⨂[ℂ] i, A i) where
  star_mul := tensor_star_mul
  star_add := tensor_star_add

noncomputable instance : StarModule ℂ (⨂[ℂ] i, A i) where
  star_smul c t := tensor_star_smul c t

/-- The componentwise star is the only conjugate-linear additive map agreeing with
`⨂ₜ i, x i ↦ ⨂ₜ i, star (x i)` on elementary tensors. -/
theorem eq_star_of_tprod {f : (⨂[ℂ] i, A i) → ⨂[ℂ] i, A i} (hadd : ∀ s t, f (s + t) = f s + f t)
    (hsmul : ∀ (c : ℂ) t, f (c • t) = conj c • f t)
    (htprod : ∀ x, f (tprod ℂ x) = tprod ℂ fun i => star (x i)) (t : ⨂[ℂ] i, A i) :
    f t = star t := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r x => rw [hsmul, htprod, tensor_star_smul, star_tprod]
  | add s t hs ht => rw [hadd, hs, ht, tensor_star_add]

end Merismos
