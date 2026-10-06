import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Invariant subspaces of an operator star algebra

The representation-theoretic core of the spatial normal form (PLAN route S). Throughout, `E` is a
finite-dimensional complex inner product space and `A` a unital star subalgebra of `E →L[ℂ] E`.

A subspace is `A`-invariant when every element of `A` maps it into itself. Since `A` is closed
under adjoints, orthogonal complements of invariant subspaces are invariant and the orthogonal
projection onto an invariant subspace commutes with `A`. Every invariant subspace is an
orthogonal sum of irreducible ones. Schur's lemma has two forms here: an element of the
commutant that maps an irreducible subspace into itself is scalar on it, and an element of the
commutant that is nonzero from one irreducible subspace to another yields a partial isometry
in the commutant between them.
-/

namespace Merismos.Operator

open ContinuousLinearMap Module

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Finite-dimensional spaces are complete, which supplies the adjoint on `E →L[ℂ] E`. Used as a
local instance throughout the operator-algebra modules. -/
theorem completeSpace : CompleteSpace E := FiniteDimensional.complete ℂ E

attribute [local instance] completeSpace

/-- The commutant of an operator star algebra. -/
noncomputable def opCommutant (A : StarSubalgebra ℂ (E →L[ℂ] E)) : StarSubalgebra ℂ (E →L[ℂ] E) :=
  StarSubalgebra.centralizer ℂ (A : Set (E →L[ℂ] E))

theorem mem_opCommutant {A : StarSubalgebra ℂ (E →L[ℂ] E)} {T : E →L[ℂ] E} :
    T ∈ opCommutant A ↔ ∀ S ∈ A, S * T = T * S := by
  refine ⟨fun h S hS => ((StarSubalgebra.mem_centralizer_iff ℂ).1 h S hS).1, fun h => ?_⟩
  exact (StarSubalgebra.mem_centralizer_iff ℂ).2 fun S hS => ⟨h S hS, h (star S) (star_mem hS)⟩

theorem commute_of_mem_opCommutant {A : StarSubalgebra ℂ (E →L[ℂ] E)} {S T : E →L[ℂ] E}
    (hS : S ∈ A) (hT : T ∈ opCommutant A) (x : E) : S (T x) = T (S x) :=
  congrArg (fun U : E →L[ℂ] E => U x) (mem_opCommutant.1 hT S hS)

theorem star_mul_self_starProjection (W : Submodule ℂ E) :
    star W.starProjection * W.starProjection = W.starProjection := by
  rw [(isSelfAdjoint_starProjection W).star_eq, W.isIdempotentElem_starProjection.eq]

theorem starProjection_mul_starProjection (W : Submodule ℂ E) :
    W.starProjection * W.starProjection = W.starProjection :=
  W.isIdempotentElem_starProjection.eq

theorem star_starProjection (W : Submodule ℂ E) : star W.starProjection = W.starProjection :=
  (isSelfAdjoint_starProjection W).star_eq

/-- `W` is mapped into itself by every element of `A`. -/
def IsInvariant (A : StarSubalgebra ℂ (E →L[ℂ] E)) (W : Submodule ℂ E) : Prop :=
  ∀ T ∈ A, ∀ x ∈ W, T x ∈ W

section Invariant

variable {A : StarSubalgebra ℂ (E →L[ℂ] E)}

theorem isInvariant_top : IsInvariant A ⊤ := fun _ _ _ _ => Submodule.mem_top

theorem IsInvariant.inf {U W : Submodule ℂ E} (hU : IsInvariant A U) (hW : IsInvariant A W) :
    IsInvariant A (U ⊓ W) :=
  fun T hT x hx => ⟨hU T hT x hx.1, hW T hT x hx.2⟩

/-- Orthogonal complements of invariant subspaces are invariant, because `A` is star-closed. -/
theorem IsInvariant.orthogonal {W : Submodule ℂ E} (h : IsInvariant A W) : IsInvariant A Wᗮ := by
  intro T hT x hx
  rw [Submodule.mem_orthogonal]
  intro w hw
  rw [← adjoint_inner_left]
  have hT' : adjoint T ∈ A := star_eq_adjoint T ▸ star_mem hT
  exact (Submodule.mem_orthogonal _ _).1 hx _ (h _ hT' w hw)

/-- The orthogonal projection onto an invariant subspace lies in the commutant. -/
theorem IsInvariant.starProjection_mem {W : Submodule ℂ E} (h : IsInvariant A W) :
    W.starProjection ∈ opCommutant A := by
  rw [mem_opCommutant]
  intro S hS
  ext x
  simp only [mul_apply_eq_comp]
  have h1 : S (W.starProjection x) ∈ W := h S hS _ (W.starProjection_apply_mem x)
  have h2 : S (x - W.starProjection x) ∈ Wᗮ :=
    h.orthogonal S hS _ (W.sub_starProjection_mem_orthogonal x)
  have hx : S x = S (W.starProjection x) + S (x - W.starProjection x) := by
    rw [← map_add, add_sub_cancel]
  rw [hx, map_add, (Submodule.starProjection_eq_self_iff).2 h1,
    (Submodule.starProjection_apply_eq_zero_iff W).2 h2, add_zero]

/-- The range of an element of the commutant is invariant. -/
theorem isInvariant_range {U : E →L[ℂ] E} (hU : U ∈ opCommutant A) :
    IsInvariant A (LinearMap.range (U : E →ₗ[ℂ] E)) := by
  rintro T hT _ ⟨y, rfl⟩
  exact ⟨T y, (commute_of_mem_opCommutant hT hU y).symm⟩

end Invariant

/-- An irreducible subspace: nonzero, invariant, and with no invariant subspaces strictly
between `⊥` and itself. -/
structure IsIrreducible (A : StarSubalgebra ℂ (E →L[ℂ] E)) (W : Submodule ℂ E) : Prop where
  ne_bot : W ≠ ⊥
  invariant : IsInvariant A W
  minimal : ∀ U, IsInvariant A U → U ≤ W → U = ⊥ ∨ U = W

section Irreducible

variable {A : StarSubalgebra ℂ (E →L[ℂ] E)}

/-- Every nonzero invariant subspace contains an irreducible one: take a nonzero invariant
subspace of least dimension. -/
theorem exists_isIrreducible_le {U : Submodule ℂ E} (hU : IsInvariant A U) (hne : U ≠ ⊥) :
    ∃ W ≤ U, IsIrreducible A W := by
  classical
  have hex : ∃ k, ∃ W : Submodule ℂ E,
      W ≤ U ∧ W ≠ ⊥ ∧ IsInvariant A W ∧ finrank ℂ W = k :=
    ⟨_, U, le_rfl, hne, hU, rfl⟩
  obtain ⟨W, hWU, hWne, hWinv, hWk⟩ := Nat.find_spec hex
  refine ⟨W, hWU, hWne, hWinv, fun V hV hVW => ?_⟩
  by_contra hcon
  push Not at hcon
  have hlt : finrank ℂ V < finrank ℂ W :=
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hVW hcon.2)
  exact Nat.find_min hex (hWk ▸ hlt) ⟨V, hVW.trans hWU, hcon.1, hV, rfl⟩

/-- Every invariant subspace is the join of a finite family of pairwise orthogonal irreducible
subspaces. -/
theorem exists_decomposition_le (U : Submodule ℂ E) (hU : IsInvariant A U) :
    ∃ S : Finset (Submodule ℂ E), (∀ W ∈ S, IsIrreducible A W) ∧
      (S : Set (Submodule ℂ E)).Pairwise (fun W W' => W ⟂ W') ∧ (⨆ W ∈ S, W) = U := by
  classical
  induction hk : finrank ℂ U using Nat.strong_induction_on generalizing U with
  | _ k ih =>
    by_cases hbot : U = ⊥
    · exact ⟨∅, by simp, by simp, by simp [hbot]⟩
    obtain ⟨W, hWU, hW⟩ := exists_isIrreducible_le hU hbot
    set U' := Wᗮ ⊓ U with hU'
    have hU'inv : IsInvariant A U' := hW.invariant.orthogonal.inf hU
    have hWU' : ∀ V ≤ U', V ⟂ W := fun V hV =>
      Submodule.isOrtho_iff_le.2 (hV.trans inf_le_left)
    have hW_not_le : ¬ W ≤ U' := by
      intro h
      apply hW.ne_bot
      rw [← Submodule.inf_orthogonal_eq_bot W]
      exact (inf_eq_left.2 (h.trans inf_le_left)).symm
    have hlt : U' < U := lt_of_le_of_ne inf_le_right fun h => hW_not_le (h ▸ hWU)
    obtain ⟨S, hS, hpair, hsup⟩ :=
      ih _ (by rw [← hk]; exact Submodule.finrank_lt_finrank_of_lt hlt) U' hU'inv rfl
    have hle : ∀ V ∈ S, V ≤ U' := fun V hV => by
      rw [← hsup]; exact le_biSup (fun W => W) hV
    have hWS : W ∉ S := fun h => hW_not_le (hle W h)
    refine ⟨insert W S, ?_, ?_, ?_⟩
    · intro V hV
      rcases Finset.mem_insert.1 hV with rfl | hV
      · exact hW
      · exact hS V hV
    · rw [Finset.coe_insert]
      refine (Set.pairwise_insert_of_notMem hWS).2 ⟨hpair, fun V hV => ?_⟩
      exact ⟨(hWU' V (hle V hV)).symm, hWU' V (hle V hV)⟩
    · rw [Finset.iSup_insert, hsup, hU']
      exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hWU

/-- The decomposition of the whole space. -/
theorem exists_decomposition (A : StarSubalgebra ℂ (E →L[ℂ] E)) :
    ∃ S : Finset (Submodule ℂ E), (∀ W ∈ S, IsIrreducible A W) ∧
      (S : Set (Submodule ℂ E)).Pairwise (fun W W' => W ⟂ W') ∧ (⨆ W ∈ S, W) = ⊤ :=
  exists_decomposition_le ⊤ isInvariant_top

/-- Schur's lemma, scalar form: an element of the commutant that maps an irreducible subspace
into itself acts on it as a scalar. -/
theorem IsIrreducible.exists_smul {W : Submodule ℂ E} (hW : IsIrreducible A W)
    {R : E →L[ℂ] E} (hR : R ∈ opCommutant A) (hmaps : ∀ x ∈ W, R x ∈ W) :
    ∃ c : ℂ, ∀ x ∈ W, R x = c • x := by
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hW.ne_bot
  let R' : Module.End ℂ W := (R : E →ₗ[ℂ] E).restrict fun x hx => hmaps x hx
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue R'
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  have hv' : R (v : E) = c • (v : E) := by
    have := congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 hv.1)
    simpa [R'] using this
  let K : Submodule ℂ E := W ⊓ LinearMap.ker ((R : E →ₗ[ℂ] E) - c • LinearMap.id)
  have hmemK : ∀ x, x ∈ K ↔ x ∈ W ∧ R x = c • x := fun x => by
    simp [K, sub_eq_zero]
  have hK : IsInvariant A K := by
    intro T hT x hx
    rw [hmemK] at hx ⊢
    refine ⟨hW.invariant T hT x hx.1, ?_⟩
    rw [← commute_of_mem_opCommutant hT hR, hx.2, map_smul]
  have hKne : K ≠ ⊥ := by
    intro h
    have : (v : E) ∈ K := (hmemK _).2 ⟨v.2, hv'⟩
    rw [h, Submodule.mem_bot] at this
    exact hv.2 (Subtype.ext this)
  rcases hW.minimal K hK inf_le_left with h | h
  · exact absurd h hKne
  · exact ⟨c, fun x hx => ((hmemK x).1 (h ▸ hx)).2⟩

end Irreducible

/-! ### Partial isometries between irreducible subspaces -/

/-- `U` is a unitary intertwiner from `W` onto `W'`: an element of the commutant with
`U* U = P_W` and `U U* = P_W'`. -/
def Intertwines (A : StarSubalgebra ℂ (E →L[ℂ] E)) (W W' : Submodule ℂ E) (U : E →L[ℂ] E) :
    Prop :=
  U ∈ opCommutant A ∧ star U * U = W.starProjection ∧ U * star U = W'.starProjection

/-- `W` and `W'` are unitarily equivalent as `A`-representations. -/
def Equivalent (A : StarSubalgebra ℂ (E →L[ℂ] E)) (W W' : Submodule ℂ E) : Prop :=
  ∃ U, Intertwines A W W' U

section PartialIsometry

variable {A : StarSubalgebra ℂ (E →L[ℂ] E)} {W W' : Submodule ℂ E} {U : E →L[ℂ] E}

/-- A partial isometry with initial projection `P` satisfies `U P = U`. -/
theorem mul_starProjection_of_star_mul_self (h : star U * U = W.starProjection) :
    U * W.starProjection = U := by
  ext x
  simp only [mul_apply_eq_comp]
  have hz : U (x - W.starProjection x) = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ), ← adjoint_inner_right, ← star_eq_adjoint,
      ← mul_apply_eq_comp, h, (Submodule.starProjection_apply_eq_zero_iff W).2
        (W.sub_starProjection_mem_orthogonal x), inner_zero_right]
  rwa [map_sub, sub_eq_zero, eq_comm] at hz

theorem Intertwines.mul_starProjection (h : Intertwines A W W' U) : U * W.starProjection = U :=
  mul_starProjection_of_star_mul_self h.2.1

theorem Intertwines.starProjection_mul (h : Intertwines A W W' U) :
    W'.starProjection * U = U := by
  rw [← h.2.2, mul_assoc, h.2.1, h.mul_starProjection]

theorem Intertwines.star_eq (h : Intertwines A W W' U) :
    W.starProjection * star U = star U := by
  have := congrArg star h.mul_starProjection
  rwa [star_mul, star_starProjection] at this

theorem Intertwines.apply_mem (h : Intertwines A W W' U) (x : E) : U x ∈ W' := by
  rw [← h.starProjection_mul, mul_apply_eq_comp]
  exact W'.starProjection_apply_mem _

theorem Intertwines.star_apply_mem (h : Intertwines A W W' U) (x : E) : star U x ∈ W := by
  rw [← h.star_eq, mul_apply_eq_comp]
  exact W.starProjection_apply_mem _

theorem Intertwines.inner_map_map (h : Intertwines A W W' U) (x y : E) :
    ⟪U x, U y⟫_ℂ = ⟪x, W.starProjection y⟫_ℂ := by
  rw [← h.2.1, mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_right]

theorem Intertwines.inner_map_map_of_mem (h : Intertwines A W W' U) {x y : E} (hy : y ∈ W) :
    ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [h.inner_map_map, (Submodule.starProjection_eq_self_iff).2 hy]

theorem Intertwines.star_apply_apply (h : Intertwines A W W' U) {x : E} (hx : x ∈ W) :
    star U (U x) = x := by
  rw [← mul_apply_eq_comp, h.2.1, (Submodule.starProjection_eq_self_iff).2 hx]

theorem Intertwines.apply_star_apply (h : Intertwines A W W' U) {x : E} (hx : x ∈ W') :
    U (star U x) = x := by
  rw [← mul_apply_eq_comp, h.2.2, (Submodule.starProjection_eq_self_iff).2 hx]

theorem Intertwines.symm (h : Intertwines A W W' U) : Intertwines A W' W (star U) := by
  refine ⟨star_mem h.1, ?_, ?_⟩
  · rw [star_star, h.2.2]
  · rw [star_star, h.2.1]

theorem Intertwines.trans {W'' : Submodule ℂ E} {U' : E →L[ℂ] E} (h : Intertwines A W W' U)
    (h' : Intertwines A W' W'' U') : Intertwines A W W'' (U' * U) := by
  refine ⟨mul_mem h'.1 h.1, ?_, ?_⟩
  · calc star (U' * U) * (U' * U) = star U * (star U' * U') * U := by
          rw [star_mul]; simp only [mul_assoc]
      _ = (star U * U) * (star U * U) := by rw [h'.2.1, ← h.2.2]; simp only [mul_assoc]
      _ = W.starProjection := by rw [h.2.1, starProjection_mul_starProjection]
  · calc U' * U * star (U' * U) = U' * (U * star U) * star U' := by
          rw [star_mul]; simp only [mul_assoc]
      _ = (U' * star U') * (U' * star U') := by rw [h.2.2, ← h'.2.1]; simp only [mul_assoc]
      _ = W''.starProjection := by rw [h'.2.2, starProjection_mul_starProjection]

theorem intertwines_refl (hW : IsInvariant A W) : Intertwines A W W W.starProjection :=
  ⟨hW.starProjection_mem, star_mul_self_starProjection W, by
    rw [star_starProjection, starProjection_mul_starProjection]⟩

theorem Equivalent.refl (hW : IsInvariant A W) : Equivalent A W W := ⟨_, intertwines_refl hW⟩

theorem Equivalent.symm (h : Equivalent A W W') : Equivalent A W' W :=
  let ⟨_, hU⟩ := h; ⟨_, hU.symm⟩

theorem Equivalent.trans {W'' : Submodule ℂ E} (h : Equivalent A W W')
    (h' : Equivalent A W' W'') : Equivalent A W W'' :=
  let ⟨_, hU⟩ := h; let ⟨_, hU'⟩ := h'; ⟨_, hU.trans hU'⟩

end PartialIsometry

section Schur

variable {A : StarSubalgebra ℂ (E →L[ℂ] E)}

/-- Schur's lemma, equivalence form: if an element of the commutant has a nonzero component from
an irreducible `W` to an irreducible `W'`, then `W` and `W'` are unitarily equivalent. -/
theorem IsIrreducible.equivalent_of_ne_zero {W W' : Submodule ℂ E} (hW : IsIrreducible A W)
    (hW' : IsIrreducible A W') {S : E →L[ℂ] E} (hS : S ∈ opCommutant A) {x₀ : E}
    (hx₀ : x₀ ∈ W) (hne : W'.starProjection (S x₀) ≠ 0) : Equivalent A W W' := by
  have hPc : W.starProjection ∈ opCommutant A := hW.invariant.starProjection_mem
  have hP'c : W'.starProjection ∈ opCommutant A := hW'.invariant.starProjection_mem
  obtain ⟨R, hR⟩ : ∃ R, R = W'.starProjection * S * W.starProjection := ⟨_, rfl⟩
  have hRc : R ∈ opCommutant A := hR ▸ mul_mem (mul_mem hP'c hS) hPc
  have hRP : R * W.starProjection = R := by
    rw [hR, mul_assoc, starProjection_mul_starProjection]
  have hRx₀ : R x₀ = W'.starProjection (S x₀) := by
    rw [hR, mul_apply_eq_comp, mul_apply_eq_comp, (Submodule.starProjection_eq_self_iff).2 hx₀]
  have hstarR : star R = W.starProjection * (star S * W'.starProjection) := by
    rw [hR, star_mul, star_mul, star_starProjection, star_starProjection]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = star R * R := ⟨_, rfl⟩
  have hQc : Q ∈ opCommutant A := hQ ▸ mul_mem (star_mem hRc) hRc
  have hQP : Q * W.starProjection = Q := by rw [hQ, mul_assoc, hRP]
  have hQmaps : ∀ x ∈ W, Q x ∈ W := fun x _ => by
    rw [hQ, hstarR, mul_assoc, mul_apply_eq_comp]
    exact W.starProjection_apply_mem _
  obtain ⟨c, hc⟩ := hW.exists_smul hQc hQmaps
  -- `c` is the positive real number `‖R x₀‖² / ‖x₀‖²`.
  have hx₀ne : x₀ ≠ 0 := by rintro rfl; simp at hne
  have hRne : R x₀ ≠ 0 := by rwa [hRx₀]
  have hinner : ⟪x₀, Q x₀⟫_ℂ = ⟪R x₀, R x₀⟫_ℂ := by
    rw [hQ, mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_right]
  rw [hc x₀ hx₀, inner_smul_right] at hinner
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ‖R x₀‖ ^ 2 / ‖x₀‖ ^ 2 := ⟨_, rfl⟩
  have htpos : 0 < t := ht ▸ div_pos (pow_pos (norm_pos_iff.2 hRne) 2)
    (pow_pos (norm_pos_iff.2 hx₀ne) 2)
  have hct : c = (t : ℂ) := by
    have h1 : ⟪x₀, x₀⟫_ℂ = ((‖x₀‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have h2 : ⟪R x₀, R x₀⟫_ℂ = ((‖R x₀‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [h1, h2] at hinner
    have hx : ((‖x₀‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (pow_pos (norm_pos_iff.2 hx₀ne) 2).ne'
    rw [ht, Complex.ofReal_div, eq_div_iff hx]
    exact hinner
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt t := ⟨_, rfl⟩
  have hspos : 0 < s := hs ▸ Real.sqrt_pos.2 htpos
  have hst : s * s = t := hs ▸ Real.mul_self_sqrt htpos.le
  obtain ⟨U, hU⟩ : ∃ U, U = ((s⁻¹ : ℝ) : ℂ) • R := ⟨_, rfl⟩
  have hUc : U ∈ opCommutant A := hU ▸ SMulMemClass.smul_mem _ hRc
  have hstarU : star U = ((s⁻¹ : ℝ) : ℂ) • star R := by
    rw [hU, star_smul, Complex.star_def, Complex.conj_ofReal]
  have hUU : star U * U = W.starProjection := by
    rw [hstarU, hU, smul_mul_smul_comm, ← hQ]
    ext x
    rw [smul_apply, ← hQP, mul_apply_eq_comp, hc _ (W.starProjection_apply_mem x), hct, smul_smul]
    have : ((s⁻¹ : ℝ) : ℂ) * ((s⁻¹ : ℝ) : ℂ) * (t : ℂ) = 1 := by
      rw [← hst]; push_cast
      have : (s : ℂ) ≠ 0 := by exact_mod_cast hspos.ne'
      field_simp
    rw [this, one_smul]
  have hUmem : ∀ x, U x ∈ W' := fun x => by
    rw [hU, smul_apply, hR, mul_assoc, mul_apply_eq_comp]
    exact W'.smul_mem _ (W'.starProjection_apply_mem _)
  have hUP : U * W.starProjection = U := mul_starProjection_of_star_mul_self hUU
  -- The range of `U` is a nonzero invariant subspace of `W'`, hence all of `W'`.
  have hrange : LinearMap.range (U : E →ₗ[ℂ] E) = W' := by
    rcases hW'.minimal _ (isInvariant_range hUc) (by rintro _ ⟨y, rfl⟩; exact hUmem y)
      with h | h
    · exfalso
      have : U x₀ ∈ LinearMap.range (U : E →ₗ[ℂ] E) := ⟨x₀, rfl⟩
      rw [h, Submodule.mem_bot, hU, smul_apply, smul_eq_zero] at this
      rcases this with h0 | h0
      · exact (inv_pos.2 hspos).ne' (by exact_mod_cast h0)
      · exact hRne h0
    · exact h
  refine ⟨U, hUc, hUU, ?_⟩
  ext x
  rw [mul_apply_eq_comp]
  have hstar0 : star U (x - W'.starProjection x) = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ), star_eq_adjoint, adjoint_inner_right]
    have : (x - W'.starProjection x) ∈ W'ᗮ := W'.sub_starProjection_mem_orthogonal x
    rw [Submodule.mem_orthogonal] at this
    exact this _ (hUmem _)
  have hx' : star U x = star U (W'.starProjection x) := by
    have : x = W'.starProjection x + (x - W'.starProjection x) := by abel
    conv_lhs => rw [this]
    rw [map_add, hstar0, add_zero]
  obtain ⟨y, hy⟩ : W'.starProjection x ∈ LinearMap.range (U : E →ₗ[ℂ] E) :=
    hrange ▸ W'.starProjection_apply_mem x
  rw [hx', ← hy]
  change U (star U (U y)) = U y
  rw [← mul_apply_eq_comp (star U), hUU, ← mul_apply_eq_comp, hUP]

end Schur

end Merismos.Operator
