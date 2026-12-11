module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.LinearAlgebra.PiTensorProduct.Finite
public import Merismos.Family.Reconstruction
public import Merismos.Family.TensorStar

/-!
# The multiplication star-isomorphism

For a commuting family, the unordered product `(Xᵢ) ↦ ∏ᵢ Xᵢ` (`Finset.noncommProd`, justified by
pairwise commutation) is multilinear, unital and multiplicative, so it lifts to an algebra map
`mulHom` on `⨂[ℂ] i, a i` sending `⨂ₜ i, X i` to `∏ᵢ X i`. It preserves the componentwise star
of `TensorStar`. Its range is a star subalgebra containing every member, so generation makes it
surjective, and the dimensions `∏ᵢ dᵢ² = (card n)²` of a realization make it injective.
-/

@[expose] public section

namespace Merismos

open Matrix Module PiTensorProduct Function

open scoped TensorProduct

theorem star_noncommProd {R ι : Type*} [Monoid R] [StarMul R] (s : Finset ι) (f : ι → R) (comm)
    (comm') : star (s.noncommProd f comm) = s.noncommProd (fun i => star (f i)) comm' := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.noncommProd_empty, star_one]
  | cons x s hx ih =>
    rw [Finset.noncommProd_cons, Finset.noncommProd_cons, star_mul, ih]
    refine (Finset.noncommProd_commute _ _ _ _ fun j hj => ?_).eq.symm
    exact (comm (Finset.mem_cons_self x s) (Finset.mem_cons_of_mem hj)
      (ne_of_mem_of_not_mem hj hx).symm).star_star

variable {n : Type} [Fintype n] [DecidableEq n] {I : Type} [Fintype I] {a : Family I n}

omit [Fintype I] in
theorem Family.Commuting.pairwise (h : a.Commuting) (X : ∀ i, a i) (s : Finset I) :
    (s : Set I).Pairwise (onFun Commute fun i => (X i : Matrix n n ℂ)) :=
  fun i _ j _ hij => h i j hij _ (X i).2 _ (X j).2

omit [Fintype I] in
theorem noncommProd_update_eq [DecidableEq I] (h : a.Commuting) (s : Finset I) (X : ∀ i, a i)
    {i : I} (hi : i ∈ s) (z : a i) :
    s.noncommProd (fun j => (update X i z j : Matrix n n ℂ)) (h.pairwise _ s) =
      (z : Matrix n n ℂ) * (s.erase i).noncommProd (fun j => (X j : Matrix n n ℂ))
        ((h.pairwise X s).mono (Finset.erase_subset i s)) := by
  rw [← Finset.mul_noncommProd_erase _ hi, update_self]
  congr 1
  exact Finset.noncommProd_congr rfl (fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)])
    _

/-- The unordered product of one element from each member of a commuting family. -/
noncomputable def prodMap (h : a.Commuting) : (∀ i, a i) →ₘₗ[ℂ] Matrix n n ℂ where
  toFun X := Finset.univ.noncommProd (fun i => (X i : Matrix n n ℂ)) (h.pairwise X _)
  map_update_add' X i x y := by
    change Finset.univ.noncommProd (fun j => (update X i (x + y) j : Matrix n n ℂ)) _ =
      Finset.univ.noncommProd (fun j => (update X i x j : Matrix n n ℂ)) _ +
        Finset.univ.noncommProd (fun j => (update X i y j : Matrix n n ℂ)) _
    rw [noncommProd_update_eq h _ X (Finset.mem_univ i), noncommProd_update_eq h _ X
      (Finset.mem_univ i), noncommProd_update_eq h _ X (Finset.mem_univ i),
      show ((x + y : a i) : Matrix n n ℂ) = x + y from rfl, Matrix.add_mul]
  map_update_smul' X i c x := by
    change Finset.univ.noncommProd (fun j => (update X i (c • x) j : Matrix n n ℂ)) _ =
      c • Finset.univ.noncommProd (fun j => (update X i x j : Matrix n n ℂ)) _
    rw [noncommProd_update_eq h _ X (Finset.mem_univ i), noncommProd_update_eq h _ X
      (Finset.mem_univ i), show ((c • x : a i) : Matrix n n ℂ) = c • x from rfl, Matrix.smul_mul]

theorem prodMap_apply (h : a.Commuting) (X : ∀ i, a i) :
    prodMap h X = Finset.univ.noncommProd (fun i => (X i : Matrix n n ℂ)) (h.pairwise X _) := rfl

/-- The multiplication map `⨂ᵢ a(i) → End(H)` as an algebra map. -/
noncomputable def mulHom [DecidableEq I] (h : a.Commuting) : (⨂[ℂ] i, a i) →ₐ[ℂ] Matrix n n ℂ :=
  liftAlgHom (prodMap h)
    (by
      rw [prodMap_apply, Finset.noncommProd_eq_pow_card Finset.univ
        (fun i => ((1 : ∀ i, a i) i : Matrix n n ℂ)) _ 1 fun _ _ => rfl, one_pow])
    (fun X Y => by
      rw [prodMap_apply, prodMap_apply, prodMap_apply,
        ← Finset.noncommProd_mul_distrib (comm_gf := fun i _ j _ hij => h i j hij _ (Y i).2 _ (X j).2)]
      rfl)

variable [DecidableEq I]

/-- The elementary-tensor computation law: `⨂ₜ i, X i ↦ ∏ᵢ X i`. -/
theorem mulHom_tprod (h : a.Commuting) (X : ∀ i, a i) :
    mulHom h (tprod ℂ X) = Finset.univ.noncommProd (fun i => (X i : Matrix n n ℂ))
      (h.pairwise X _) := by
  simp [mulHom, prodMap_apply]

/-- Star preservation on all tensors. -/
theorem mulHom_star (h : a.Commuting) (t : ⨂[ℂ] i, a i) :
    mulHom h (star t) = star (mulHom h t) := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r X =>
    rw [tensor_star_smul, star_tprod, map_smul, map_smul, mulHom_tprod, mulHom_tprod, star_smul,
      star_noncommProd _ _ _ fun _ hi _ hj hij => (h.pairwise X _ hi hj hij).star_star]
    rfl
  | add s t hs ht => rw [tensor_star_add, map_add, map_add, hs, ht, star_add]

/-- The multiplication map as a star-algebra map. -/
noncomputable def mulStarHom (h : a.Commuting) : (⨂[ℂ] i, a i) →⋆ₐ[ℂ] Matrix n n ℂ :=
  { mulHom h with map_star' := mulHom_star h }

theorem mulStarHom_apply (h : a.Commuting) (t : ⨂[ℂ] i, a i) : mulStarHom h t = mulHom h t := rfl

theorem mulHom_mulSingle (h : a.Commuting) (i : I) (Y : a i) :
    mulHom h (tprod ℂ (Pi.mulSingle i Y)) = Y := by
  rw [mulHom_tprod]
  simp only [show (Pi.mulSingle i Y : ∀ i, a i) = update (1 : ∀ j, a j) i Y from rfl]
  rw [noncommProd_update_eq h _ 1 (Finset.mem_univ i), Finset.noncommProd_eq_pow_card _
    (fun j => ((1 : ∀ j, a j) j : Matrix n n ℂ)) _ 1 fun _ _ => rfl, one_pow, Matrix.mul_one]

/-- Surjectivity: the star-closed range contains every member, hence their generated algebra. -/
theorem mulHom_surjective (h : a.IsComplete) : Surjective (mulHom h.1) := by
  have hle : ∀ i, a i ≤ StarAlgHom.range (A := ⨂[ℂ] i, a i) (mulStarHom h.1) := by
    intro i Y hY
    change ∃ x, mulHom h.1 x = Y
    exact ⟨_, mulHom_mulSingle h.1 i ⟨Y, hY⟩⟩
  have htop : (⊤ : Alg n) ≤ StarAlgHom.range (A := ⨂[ℂ] i, a i) (mulStarHom h.1) :=
    h.2.ge.trans (iSup_le hle)
  intro Y
  exact htop StarSubalgebra.mem_top

theorem finrank_piTensorProduct_members :
    finrank ℂ (⨂[ℂ] i, a i) = ∏ i, finrank ℂ (a i) := by
  rw [finrank_eq_card_basis (Basis.piTensorProduct fun i => Module.finBasis ℂ (a i)),
    Fintype.card_pi]
  simp

/-- Injectivity, by dimension: `dim ⨂ᵢ a(i) = ∏ᵢ dᵢ² = (dim H)²`. -/
theorem mulHom_injective [Nonempty n] (h : a.IsComplete) : Injective (mulHom h.1) := by
  have r := Realization.ofComplete h
  let b := Basis.piTensorProduct fun i => Module.finBasis ℂ (a i)
  have hf : ⇑(PiTensorProduct.lift (prodMap h.1)) = ⇑(mulHom h.1) := by
    funext t
    induction t using PiTensorProduct.induction_on with
    | smul_tprod c x => simp [mulHom, PiTensorProduct.lift.tprod]
    | add s t hs ht => simp [map_add, hs, ht]
  let g := (PiTensorProduct.lift (prodMap h.1)).comp b.equivFun.symm.toLinearMap
  have hdim : finrank ℂ ((∀ i, Fin (finrank ℂ (a i))) → ℂ) = finrank ℂ (Matrix n n ℂ) := by
    rw [Module.finrank_pi, Fintype.card_pi, finrank_matrix, finrank_self, mul_one,
      r.card_eq_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [Fintype.card_fin, r.finrank_member, sq]
  have hgsurj : Surjective g := (hf ▸ mulHom_surjective h).comp b.equivFun.symm.surjective
  have hginj : Injective g :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := g)).2 hgsurj
  rw [← hf]
  intro x y hxy
  exact b.equivFun.injective (hginj (by simpa [g] using hxy))

/-- **The multiplication star-isomorphism** `⨂ᵢ a(i) ≃⋆ₐ[ℂ] End(H)` of a complete family. -/
noncomputable def mulEquiv [Nonempty n] (h : a.IsComplete) : (⨂[ℂ] i, a i) ≃⋆ₐ[ℂ] Matrix n n ℂ :=
  StarAlgEquiv.ofBijective (mulStarHom h.1) ⟨mulHom_injective h, mulHom_surjective h⟩

theorem mulEquiv_apply [Nonempty n] (h : a.IsComplete) (t : ⨂[ℂ] i, a i) :
    mulEquiv h t = mulHom h.1 t := rfl

/-- `mulEquiv (⨂ₜ i, X i) = ∏ᵢ X i`, the unordered product of commuting members. -/
theorem mulEquiv_tprod [Nonempty n] (h : a.IsComplete) (X : ∀ i, a i) :
    mulEquiv h (tprod ℂ X) =
      Finset.univ.noncommProd (fun i => (X i : Matrix n n ℂ)) (h.1.pairwise X _) :=
  mulHom_tprod h.1 X

theorem mulEquiv_star [Nonempty n] (h : a.IsComplete) (t : ⨂[ℂ] i, a i) :
    mulEquiv h (star t) = star (mulEquiv h t) :=
  map_star (mulEquiv h) t

end Merismos
