import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Merismos.Algebra.Invariant

/-!
# An orthonormal basis adapted to an operator star algebra

From a decomposition of `E` into pairwise orthogonal irreducible subspaces, group the summands
into unitary equivalence classes `j : J`. A class with `m j` members, each of dimension `d j`,
receives the basis vectors `U_{j,a} f_{j,r}` for `a : Fin (m j)` and `r : Fin (d j)`, where
`f_j` is an orthonormal basis of a chosen representative and `U_{j,a}` a unitary intertwiner
from the representative onto the `a`-th member.

In this basis every element of `A` is block diagonal with the same `d j × d j` block repeated
on the `m j` members of class `j`, and every element of the commutant is block diagonal with a
`m j × m j` matrix acting on the member index alone. The repetition is the content of the
intertwiners; the absence of cross-class components is Schur's lemma.
-/

namespace Merismos.Operator

open ContinuousLinearMap Module Matrix

open scoped InnerProductSpace Kronecker

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

attribute [local instance] completeSpace

/-- An orthonormal basis indexed by `Σ j, Fin (m j) × Fin (d j)` in which `A` has the form
`⨁ⱼ 1_{m j} ⊗ M_{d j}` and its commutant the form `⨁ⱼ M_{m j} ⊗ 1_{d j}`, both as inclusions. -/
structure AdaptedBasis (A : StarSubalgebra ℂ (E →L[ℂ] E)) where
  /-- The equivalence classes of irreducible summands. -/
  J : Type
  [fintype : Fintype J]
  [decEq : DecidableEq J]
  [nonempty : Nonempty J]
  /-- The multiplicity of each class. -/
  m : J → ℕ
  /-- The dimension of each class. -/
  d : J → ℕ
  m_pos : ∀ j, 0 < m j
  d_pos : ∀ j, 0 < d j
  /-- The adapted orthonormal basis. -/
  b : OrthonormalBasis (Σ j, Fin (m j) × Fin (d j)) ℂ E
  alg : ∀ T ∈ A, ∃ Y : ∀ j, Matrix (Fin (d j)) (Fin (d j)) ℂ, ∀ k l,
    ⟪b k, T (b l)⟫_ℂ =
      blockDiagonal' (fun j => (1 : Matrix (Fin (m j)) (Fin (m j)) ℂ) ⊗ₖ Y j) k l
  comm : ∀ T ∈ opCommutant A, ∃ Z : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℂ, ∀ k l,
    ⟪b k, T (b l)⟫_ℂ =
      blockDiagonal' (fun j => Z j ⊗ₖ (1 : Matrix (Fin (d j)) (Fin (d j)) ℂ)) k l

attribute [instance] AdaptedBasis.fintype AdaptedBasis.decEq AdaptedBasis.nonempty

/-- A decomposition into pairwise orthogonal irreducible subspaces. -/
structure Decomposition (A : StarSubalgebra ℂ (E →L[ℂ] E)) where
  S : Finset (Submodule ℂ E)
  irreducible : ∀ W ∈ S, IsIrreducible A W
  pairwise : (S : Set (Submodule ℂ E)).Pairwise (fun W W' => W ⟂ W')
  sup_eq : (⨆ W ∈ S, W) = ⊤

namespace Decomposition

variable {A : StarSubalgebra ℂ (E →L[ℂ] E)} (Δ : Decomposition A)

/-- Unitary equivalence of summands. -/
def setoid : Setoid Δ.S where
  r W W' := Equivalent A W W'
  iseqv := ⟨fun W => Equivalent.refl (Δ.irreducible _ W.2).invariant, Equivalent.symm,
    Equivalent.trans⟩

/-- The classes of summands. -/
abbrev J : Type := Quotient Δ.setoid

noncomputable instance : Fintype Δ.J := by classical exact Quotient.fintype _

noncomputable instance : DecidableEq Δ.J := Classical.decEq _

/-- The members of a class. -/
def Mem (j : Δ.J) : Type := {W : Δ.S // Quotient.mk Δ.setoid W = j}

noncomputable instance (j : Δ.J) : Fintype (Δ.Mem j) := by
  classical exact Subtype.fintype _

/-- The multiplicity of a class. -/
noncomputable def m (j : Δ.J) : ℕ := Fintype.card (Δ.Mem j)

/-- The chosen representative of a class. -/
noncomputable def rep (j : Δ.J) : Submodule ℂ E := (Quotient.out j).1

/-- The dimension of a class. -/
noncomputable def d (j : Δ.J) : ℕ := finrank ℂ (Δ.rep j)

/-- An enumeration of the members of a class. -/
noncomputable def enum (j : Δ.J) : Fin (Δ.m j) ≃ Δ.Mem j := (Fintype.equivFin _).symm

/-- The `a`-th member of class `j`. -/
noncomputable def memb (j : Δ.J) (a : Fin (Δ.m j)) : Submodule ℂ E := (Δ.enum j a).1.1

theorem memb_mem (j : Δ.J) (a : Fin (Δ.m j)) : Δ.memb j a ∈ Δ.S := (Δ.enum j a).1.2

theorem rep_mem (j : Δ.J) : Δ.rep j ∈ Δ.S := (Quotient.out j).2

theorem irreducible_rep (j : Δ.J) : IsIrreducible A (Δ.rep j) := Δ.irreducible _ (Δ.rep_mem j)

theorem irreducible_memb (j : Δ.J) (a : Fin (Δ.m j)) : IsIrreducible A (Δ.memb j a) :=
  Δ.irreducible _ (Δ.memb_mem j a)

theorem exists_intertwines (j : Δ.J) (a : Fin (Δ.m j)) :
    ∃ U, Intertwines A (Δ.rep j) (Δ.memb j a) U := by
  have h : Quotient.mk Δ.setoid (Quotient.out j) = Quotient.mk Δ.setoid (Δ.enum j a).1 := by
    rw [Quotient.out_eq, (Δ.enum j a).2]
  exact Quotient.exact h

/-- The unitary intertwiner from the representative onto the `a`-th member. -/
noncomputable def U (j : Δ.J) (a : Fin (Δ.m j)) : E →L[ℂ] E :=
  Classical.choose (Δ.exists_intertwines j a)

theorem intertwines_U (j : Δ.J) (a : Fin (Δ.m j)) :
    Intertwines A (Δ.rep j) (Δ.memb j a) (Δ.U j a) :=
  Classical.choose_spec (Δ.exists_intertwines j a)

/-- The orthonormal basis of the representative. -/
noncomputable def f (j : Δ.J) : OrthonormalBasis (Fin (Δ.d j)) ℂ (Δ.rep j) :=
  stdOrthonormalBasis ℂ _

/-- The adapted vectors. -/
noncomputable def v (k : Σ j, Fin (Δ.m j) × Fin (Δ.d j)) : E :=
  Δ.U k.1 k.2.1 (Δ.f k.1 k.2.2 : E)

theorem v_mem (j : Δ.J) (a : Fin (Δ.m j)) (r : Fin (Δ.d j)) : Δ.v ⟨j, a, r⟩ ∈ Δ.memb j a :=
  (Δ.intertwines_U j a).apply_mem _

theorem memb_ne_of_ne {j j' : Δ.J} (a : Fin (Δ.m j)) (a' : Fin (Δ.m j')) (h : j ≠ j') :
    Δ.memb j a ≠ Δ.memb j' a' := by
  intro he
  apply h
  have : (Δ.enum j a).1 = (Δ.enum j' a').1 := Subtype.ext he
  rw [← (Δ.enum j a).2, ← (Δ.enum j' a').2, this]

theorem memb_ne_of_ne' {j : Δ.J} {a a' : Fin (Δ.m j)} (h : a ≠ a') :
    Δ.memb j a ≠ Δ.memb j a' := by
  intro he
  exact h ((Δ.enum j).injective (Subtype.ext (Subtype.ext he)))

theorem inner_eq_zero_of_ne {W W' : Submodule ℂ E} (hW : W ∈ Δ.S) (hW' : W' ∈ Δ.S)
    (hne : W ≠ W') {x y : E} (hx : x ∈ W) (hy : y ∈ W') : ⟪x, y⟫_ℂ = 0 :=
  (Δ.pairwise hW hW' hne).inner_eq hx hy

theorem orthonormal_v : Orthonormal ℂ Δ.v := by
  rw [orthonormal_iff_ite]
  rintro ⟨j, a, r⟩ ⟨j', a', r'⟩
  by_cases hj : j = j'
  · subst hj
    by_cases ha : a = a'
    · subst ha
      rw [v, v, (Δ.intertwines_U j a).inner_map_map_of_mem (Δ.f j r').2, ← Submodule.coe_inner,
        orthonormal_iff_ite.1 (Δ.f j).orthonormal]
      by_cases hr : r = r'
      · subst hr; simp
      · rw [if_neg hr, if_neg]
        intro h
        exact hr (by simpa using h)
    · rw [Δ.inner_eq_zero_of_ne (Δ.memb_mem j a) (Δ.memb_mem j a') (Δ.memb_ne_of_ne' ha)
        (Δ.v_mem j a r) (Δ.v_mem j a' r'), if_neg]
      intro h
      exact ha (by simp_all)
  · rw [Δ.inner_eq_zero_of_ne (Δ.memb_mem j a) (Δ.memb_mem j' a') (Δ.memb_ne_of_ne a a' hj)
      (Δ.v_mem j a r) (Δ.v_mem j' a' r'), if_neg]
    intro h
    exact hj (congrArg Sigma.fst h)

theorem top_le_span_v : ⊤ ≤ Submodule.span ℂ (Set.range Δ.v) := by
  rw [← Δ.sup_eq]
  refine iSup₂_le fun W hW => ?_
  obtain ⟨j, hj⟩ : ∃ j, Quotient.mk Δ.setoid ⟨W, hW⟩ = j := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, Δ.enum j a = ⟨⟨W, hW⟩, hj⟩ := ⟨_, Equiv.apply_symm_apply _ _⟩
  have hmemb : Δ.memb j a = W := by simp [memb, ha]
  intro w hw
  rw [← hmemb] at hw
  have hU := Δ.intertwines_U j a
  let y : Δ.rep j := ⟨star (Δ.U j a) w, hU.star_apply_mem w⟩
  have hw' : w = Δ.U j a (y : E) := (hU.apply_star_apply hw).symm
  rw [hw', ← (Δ.f j).sum_repr y, Submodule.coe_sum, map_sum]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [Submodule.coe_smul, map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, a, r⟩, rfl⟩)

/-- The adapted orthonormal basis. -/
noncomputable def b : OrthonormalBasis (Σ j, Fin (Δ.m j) × Fin (Δ.d j)) ℂ E :=
  OrthonormalBasis.mk Δ.orthonormal_v Δ.top_le_span_v

theorem b_apply (k : Σ j, Fin (Δ.m j) × Fin (Δ.d j)) : Δ.b k = Δ.v k := by
  simp [b]

theorem m_pos (j : Δ.J) : 0 < Δ.m j := by
  have : Nonempty (Δ.Mem j) := ⟨⟨Quotient.out j, Quotient.out_eq j⟩⟩
  exact Fintype.card_pos

theorem d_pos (j : Δ.J) : 0 < Δ.d j := by
  rw [d, Nat.pos_iff_ne_zero]
  intro h
  exact (Δ.irreducible_rep j).ne_bot (Submodule.finrank_eq_zero.1 h)

theorem inner_v_alg {T : E →L[ℂ] E} (hT : T ∈ A) (k l : Σ j, Fin (Δ.m j) × Fin (Δ.d j)) :
    ⟪Δ.v k, T (Δ.v l)⟫_ℂ =
      blockDiagonal' (fun j => (1 : Matrix (Fin (Δ.m j)) (Fin (Δ.m j)) ℂ) ⊗ₖ
        Matrix.of fun r r' : Fin (Δ.d j) => ⟪(Δ.f j r : E), T (Δ.f j r')⟫_ℂ) k l := by
  obtain ⟨j, a, r⟩ := k
  obtain ⟨j', a', r'⟩ := l
  have hTl : T (Δ.v ⟨j', a', r'⟩) ∈ Δ.memb j' a' :=
    (Δ.irreducible_memb j' a').invariant T hT _ (Δ.v_mem j' a' r')
  by_cases hj : j = j'
  · subst hj
    rw [blockDiagonal'_apply_eq, kronecker_apply]
    by_cases ha : a = a'
    · subst ha
      have hU := Δ.intertwines_U j a
      change ⟪Δ.U j a (Δ.f j r : E), T (Δ.U j a (Δ.f j r' : E))⟫_ℂ = _
      rw [commute_of_mem_opCommutant hT hU.1, hU.inner_map_map,
        (Submodule.starProjection_eq_self_iff).2
          ((Δ.irreducible_rep j).invariant T hT _ (Δ.f j r').2)]
      simp
    · rw [Δ.inner_eq_zero_of_ne (Δ.memb_mem j a) (Δ.memb_mem j a') (Δ.memb_ne_of_ne' ha)
        (Δ.v_mem j a r) hTl, one_apply_ne ha, zero_mul]
  · rw [blockDiagonal'_apply_ne _ _ _ hj, Δ.inner_eq_zero_of_ne (Δ.memb_mem j a)
      (Δ.memb_mem j' a') (Δ.memb_ne_of_ne a a' hj) (Δ.v_mem j a r) hTl]

theorem exists_scalar {T : E →L[ℂ] E} (hT : T ∈ opCommutant A) (j : Δ.J) (a a' : Fin (Δ.m j)) :
    ∃ c : ℂ, ∀ x ∈ Δ.rep j, star (Δ.U j a) (T (Δ.U j a' x)) = c • x := by
  have hR : star (Δ.U j a) * T * Δ.U j a' ∈ opCommutant A :=
    mul_mem (mul_mem (star_mem (Δ.intertwines_U j a).1) hT) (Δ.intertwines_U j a').1
  obtain ⟨c, hc⟩ := (Δ.irreducible_rep j).exists_smul hR
    (fun x _ => (Δ.intertwines_U j a).star_apply_mem _)
  exact ⟨c, fun x hx => by simpa [mul_apply_eq_comp] using hc x hx⟩

/-- The scalar by which `U_a* T U_a'` acts on the representative of class `j`. -/
noncomputable def scalar {T : E →L[ℂ] E} (hT : T ∈ opCommutant A) (j : Δ.J) :
    Matrix (Fin (Δ.m j)) (Fin (Δ.m j)) ℂ :=
  Matrix.of fun a a' => Classical.choose (Δ.exists_scalar hT j a a')

theorem inner_v_comm {T : E →L[ℂ] E} (hT : T ∈ opCommutant A)
    (k l : Σ j, Fin (Δ.m j) × Fin (Δ.d j)) :
    ⟪Δ.v k, T (Δ.v l)⟫_ℂ =
      blockDiagonal' (fun j => Δ.scalar hT j ⊗ₖ (1 : Matrix (Fin (Δ.d j)) (Fin (Δ.d j)) ℂ))
        k l := by
  obtain ⟨j, a, r⟩ := k
  obtain ⟨j', a', r'⟩ := l
  by_cases hj : j = j'
  · subst hj
    rw [blockDiagonal'_apply_eq, kronecker_apply]
    change ⟪Δ.U j a (Δ.f j r : E), T (Δ.U j a' (Δ.f j r' : E))⟫_ℂ = _
    rw [← adjoint_inner_right,
      ← star_eq_adjoint, Classical.choose_spec (Δ.exists_scalar hT j a a') _ (Δ.f j r').2,
      inner_smul_right, ← Submodule.coe_inner, orthonormal_iff_ite.1 (Δ.f j).orthonormal]
    by_cases hr : r = r'
    · subst hr; simp [scalar]
    · simp [scalar, hr]
  · rw [blockDiagonal'_apply_ne _ _ _ hj]
    by_contra hne
    have hx : Δ.v ⟨j, a, r⟩ ∈ Δ.memb j a := Δ.v_mem j a r
    have hP : (Δ.memb j a).starProjection (T (Δ.v ⟨j', a', r'⟩)) ≠ 0 := by
      intro h0
      apply hne
      rw [← (Submodule.starProjection_eq_self_iff).2 hx,
        Submodule.inner_starProjection_left_eq_right, h0, inner_zero_right]
    have heq := (Δ.irreducible_memb j' a').equivalent_of_ne_zero (Δ.irreducible_memb j a) hT
      (Δ.v_mem j' a' r') hP
    have : Quotient.mk Δ.setoid (Δ.enum j' a').1 = Quotient.mk Δ.setoid (Δ.enum j a).1 :=
      Quotient.sound heq
    rw [(Δ.enum j' a').2, (Δ.enum j a).2] at this
    exact hj this.symm

end Decomposition

/-- Every operator star algebra on a nonzero finite-dimensional space has an adapted basis. -/
theorem exists_adaptedBasis [Nontrivial E] (A : StarSubalgebra ℂ (E →L[ℂ] E)) :
    Nonempty (AdaptedBasis A) := by
  obtain ⟨S, hirr, hpair, hsup⟩ := exists_decomposition A
  obtain ⟨Δ⟩ : Nonempty (Decomposition A) := ⟨⟨S, hirr, hpair, hsup⟩⟩
  have hne : Nonempty Δ.J := by
    obtain ⟨W, hW⟩ : Δ.S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      apply (bot_ne_top : (⊥ : Submodule ℂ E) ≠ ⊤)
      rw [← Δ.sup_eq, h]
      simp
    exact ⟨Quotient.mk _ ⟨W, hW⟩⟩
  exact ⟨AdaptedBasis.mk (J := Δ.J) (nonempty := hne) (m := Δ.m) (d := Δ.d) Δ.m_pos Δ.d_pos Δ.b
    (fun T hT => ⟨_, fun k l => by rw [Δ.b_apply, Δ.b_apply]; exact Δ.inner_v_alg hT k l⟩)
    (fun T hT => ⟨_, fun k l => by rw [Δ.b_apply, Δ.b_apply]; exact Δ.inner_v_comm hT k l⟩)⟩

end Merismos.Operator
