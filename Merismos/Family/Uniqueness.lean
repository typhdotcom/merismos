module

public import Merismos.Algebra.Inner
public import Merismos.Family.Reconstruction

/-!
# Uniqueness of realizations and the reconstruction equivalence

Fix a positive profile `κ`. A unitary coordinate map `F : H → ⨂ᵢ Kᵢ` induces the family
`induced F i = F* LocalAlgebra(i) F`.

* `eq_tensorUnitary_of_conjAlg_eq` (normalizer theorem): with nonempty labels, a unitary of the
  product coordinates preserving every local factor algebra is a tensor product of local
  unitaries. Each factor map is a star automorphism of `M_{κ i}`, inner by local Skolem–Noether;
  what remains commutes with all local algebras, so it is a phase absorbed into one factor.
* `induced_eq_induced_iff`: `induced F = induced G ↔ ∃ u, G = (⨂ᵢ uᵢ) F`.
* `tensorUnitary_eq_one_iff`: the gauge kernel is the scalar phase tuples with product one;
  `localUnitaries` acts freely on coordinate maps.
* `reconstructionEquiv`: presentations modulo local unitaries are equivalent to complete
  families with `dim a(i) = dᵢ²`; the forward map is `induced`, the inverse is reconstruction.
  `fiberEquiv` identifies each fiber with one free and transitive local-unitary orbit.
* Covariance: ambient conjugation (`induced_comp_symm`), relabelling (`induced_relabelMap`), and
  permutations of equally dimensioned slots (`exists_perm_iff`, `permutes_localAlgebra_iff`).
-/

@[expose] public section

namespace Merismos

open Matrix Module Function

theorem UnitaryMap.symm_comp {l m n : Type} [Fintype l] [Fintype m] [Fintype n] [DecidableEq l]
    [DecidableEq m] [DecidableEq n] (G : UnitaryMap l m) (F : UnitaryMap m n) :
    (G.comp F).symm = F.symm.comp G.symm :=
  UnitaryMap.ext (conjTranspose_mul _ _)

theorem UnitaryMap.comp_symm_comp {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (W : UnitaryMap m m) (F : UnitaryMap m n) :
    (W.comp F).val * F.valᴴ = W.val := by
  rw [UnitaryMap.comp_val, Matrix.mul_assoc, F.mul_star_self, Matrix.mul_one]

variable {I : Type} [Fintype I] [DecidableEq I]
variable {κ : I → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [∀ i, Nonempty (κ i)]
variable {n : Type} [Fintype n] [DecidableEq n]

section Local

omit [∀ i, Nonempty (κ i)] in
theorem tensorUnitary_conjTranspose_conj_embedAt (u : ∀ i, unitaryGroup (κ i) ℂ) (i : I)
    (Y : Matrix (κ i) (κ i) ℂ) :
    (tensorUnitary u : Matrix _ _ ℂ)ᴴ * embedAt κ i Y * (tensorUnitary u : Matrix _ _ ℂ) =
      embedAt κ i ((u i : Matrix (κ i) (κ i) ℂ)ᴴ * Y * u i) := by
  rw [tensorUnitary_apply, embedAt_eq_tensorMatrix, embedAt_eq_tensorMatrix,
    conjTranspose_tensorMatrix, tensorMatrix_mul, tensorMatrix_mul]
  congr 1
  funext j
  simp only [Pi.mul_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [update_of_ne h, ← star_eq_conjTranspose]

omit [∀ i, Nonempty (κ i)] in
/-- Local unitaries preserve every local factor algebra. -/
theorem conjAlg_tensorUnitary (u : ∀ i, unitaryGroup (κ i) ℂ) (i : I) :
    conjAlg (UnitaryMap.ofUnitary (tensorUnitary u)) (LocalAlgebra κ i) = LocalAlgebra κ i := by
  ext X
  rw [mem_conjAlg]
  change (tensorUnitary u : Matrix _ _ ℂ)ᴴ * X * (tensorUnitary u : Matrix _ _ ℂ) ∈ _ ↔ _
  rw [mem_localAlgebra, mem_localAlgebra]
  constructor
  · rintro ⟨Y, hY⟩
    refine ⟨u i * Y * (u i : Matrix (κ i) (κ i) ℂ)ᴴ, ?_⟩
    rw [← tensorUnitary_conj_embedAt, hY]
    exact conj_conj_symm (UnitaryMap.ofUnitary (tensorUnitary u)).mul_star_self X
  · rintro ⟨Y, rfl⟩
    exact ⟨_, (tensorUnitary_conjTranspose_conj_embedAt u i Y).symm⟩

/-- Each factor of a normalizing unitary is implemented by a local unitary. -/
theorem exists_factor_unitary (W : UnitaryMap (∀ i, κ i) (∀ i, κ i))
    (h : ∀ i, conjAlg W (LocalAlgebra κ i) = LocalAlgebra κ i) (i : I) :
    ∃ v : unitaryGroup (κ i) ℂ, ∀ Y, W.val * embedAt κ i Y * W.valᴴ =
      embedAt κ i (v * Y * (v : Matrix (κ i) (κ i) ℂ)ᴴ) := by
  have hinj : Injective (embedAtHom κ i) := embedAt_injective i
  have hφ : ∀ Y, ((conjBy W).toStarAlgHom.comp (embedAtHom κ i)) Y ∈ (embedAtHom κ i).range :=
    fun Y => by
      rw [← localAlgebra_eq_range, ← h i]
      exact (conj_mem_conjAlg W).2 (embedAt_mem_localAlgebra i Y)
  set α : Matrix (κ i) (κ i) ℂ →⋆ₐ[ℂ] Matrix (κ i) (κ i) ℂ :=
    (StarAlgEquiv.ofInjective _ hinj).symm.toStarAlgHom.comp
      (((conjBy W).toStarAlgHom.comp (embedAtHom κ i)).codRestrict _ hφ)
  have hα : ∀ Y, embedAt κ i (α Y) = W.val * embedAt κ i Y * W.valᴴ := fun Y =>
    congrArg Subtype.val ((StarAlgEquiv.ofInjective _ hinj).apply_symm_apply
      (((conjBy W).toStarAlgHom.comp (embedAtHom κ i)).codRestrict _ hφ Y))
  have hsurj : Surjective α := fun Z => by
    have hs : conjAlg W.symm (LocalAlgebra κ i) = LocalAlgebra κ i :=
      ((conjAlg_eq_iff W).1 (h i)).symm
    have : W.valᴴ * embedAt κ i Z * W.val ∈ LocalAlgebra κ i := by
      have h1 := (conj_mem_conjAlg W.symm (D := LocalAlgebra κ i)).2 (embedAt_mem_localAlgebra i Z)
      rwa [hs, UnitaryMap.symm_val, conjTranspose_conjTranspose] at h1
    obtain ⟨M, hM⟩ := mem_localAlgebra.1 this
    refine ⟨M, embedAt_injective i ?_⟩
    rw [hα, hM]
    exact conj_conj_symm W.mul_star_self _
  have : Nonempty (κ i) := inferInstance
  obtain ⟨F, hF⟩ := exists_unitaryMap_of_starAlgHom α fun R hR => by
    have hR' : R ∈ commutant (⊤ : Alg (κ i)) := mem_commutant.2 fun Y _ => by
      obtain ⟨M, rfl⟩ := hsurj Y
      exact (hR M).symm
    rw [commutant_top] at hR'
    obtain ⟨c, hc⟩ := StarSubalgebra.mem_bot.1 hR'
    exact ⟨c, by rw [← hc, Algebra.algebraMap_eq_smul_one]⟩
  refine ⟨F.symm.toUnitary, fun Y => ?_⟩
  rw [← hα, hF]
  show embedAt κ i (F.valᴴ * Y * F.val) = embedAt κ i (F.valᴴ * Y * F.valᴴᴴ)
  rw [conjTranspose_conjTranspose]

/-- **The normalizer theorem.** With nonempty labels, a unitary of the product coordinates that
preserves every local factor algebra is a tensor product of local unitaries. -/
theorem eq_tensorUnitary_of_conjAlg_eq [Nonempty I] (W : UnitaryMap (∀ i, κ i) (∀ i, κ i))
    (h : ∀ i, conjAlg W (LocalAlgebra κ i) = LocalAlgebra κ i) :
    ∃ u : ∀ i, unitaryGroup (κ i) ℂ, W.val = tensorUnitary u := by
  choose v hv using exists_factor_unitary W h
  set T : Matrix (∀ i, κ i) (∀ i, κ i) ℂ := Subtype.val (tensorUnitary v)
  have hTT : T * Tᴴ = 1 := (UnitaryMap.ofUnitary (tensorUnitary v)).mul_star_self
  have hTT' : Tᴴ * T = 1 := (UnitaryMap.ofUnitary (tensorUnitary v)).star_mul_self
  have hcomm : Tᴴ * W.val ∈ commutant (⊤ : Alg (∀ i, κ i)) := by
    rw [← iSup_localAlgebra, commutant_iSup]
    refine StarSubalgebra.mem_iInf.2 fun i => mem_commutant.2 fun X hX => ?_
    obtain ⟨Y, rfl⟩ := mem_localAlgebra.1 hX
    have h1 : W.val * embedAt κ i Y =
        embedAt κ i ((v i : Matrix (κ i) (κ i) ℂ) * Y * (v i : Matrix _ _ ℂ)ᴴ) * W.val := by
      rw [← hv, Matrix.mul_assoc, Matrix.mul_assoc, W.star_mul_self, Matrix.mul_one]
    have h2' : Tᴴ * embedAt κ i ((v i : Matrix (κ i) (κ i) ℂ) * Y * (v i : Matrix _ _ ℂ)ᴴ) * T =
        embedAt κ i Y := by
      rw [show T = Subtype.val (tensorUnitary v) from rfl,
        tensorUnitary_conjTranspose_conj_embedAt]
      congr 1
      simp only [← Matrix.mul_assoc, ← star_eq_conjTranspose, Unitary.star_mul_self_of_mem (v i).2,
        Matrix.one_mul]
      rw [Matrix.mul_assoc, Unitary.star_mul_self_of_mem (v i).2, Matrix.mul_one]
    have h2 : Tᴴ * embedAt κ i ((v i : Matrix (κ i) (κ i) ℂ) * Y * (v i : Matrix _ _ ℂ)ᴴ) =
        embedAt κ i Y * Tᴴ := by
      rw [← h2', Matrix.mul_assoc _ T, hTT, Matrix.mul_one]
    exact (by rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, h2, Matrix.mul_assoc] :
      Tᴴ * W.val * embedAt κ i Y = embedAt κ i Y * (Tᴴ * W.val)).symm
  rw [commutant_top] at hcomm
  obtain ⟨c, hc⟩ := StarSubalgebra.mem_bot.1 hcomm
  rw [Algebra.algebraMap_eq_smul_one] at hc
  have hW : W.val = c • T := by
    rw [← Matrix.one_mul W.val, ← hTT, Matrix.mul_assoc, ← hc, Matrix.mul_smul, Matrix.mul_one]
  have hc1 : star c * c = 1 := by
    have h1 := W.star_mul_self
    rw [hW, conjTranspose_smul, smul_mul_smul_comm, hTT'] at h1
    obtain ⟨x⟩ : Nonempty (∀ i, κ i) := inferInstance
    have := congrFun (congrFun h1 x) x
    simpa using this
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hc2 : c * star c = 1 := by rw [mul_comm]; exact hc1
  let w : unitaryGroup (κ i₀) ℂ := ⟨c • (v i₀ : Matrix (κ i₀) (κ i₀) ℂ), by
    rw [Unitary.mem_iff, star_smul, smul_mul_smul_comm, smul_mul_smul_comm,
      Unitary.star_mul_self_of_mem (v i₀).2, Unitary.mul_star_self_of_mem (v i₀).2]
    exact ⟨by rw [hc1, one_smul], by rw [hc2, one_smul]⟩⟩
  refine ⟨update v i₀ w, ?_⟩
  rw [hW, tensorUnitary_apply, show T = tensorMatrix fun i => (v i : Matrix (κ i) (κ i) ℂ) from rfl,
    ← tensorMatrix_update_smul _ i₀]
  congr 1
  funext j
  by_cases hj : j = i₀
  · subst hj; simp [w]
  · simp [update_of_ne hj]

/-- **The normalizer theorem, both directions.** With nonempty labels, a unitary of the product
coordinates preserves every local factor algebra exactly when it is a tensor product of local
unitaries. -/
theorem conjAlg_localAlgebra_iff [Nonempty I] (W : UnitaryMap (∀ i, κ i) (∀ i, κ i)) :
    (∀ i, conjAlg W (LocalAlgebra κ i) = LocalAlgebra κ i) ↔
      ∃ u : ∀ i, unitaryGroup (κ i) ℂ, W.val = tensorUnitary u := by
  refine ⟨eq_tensorUnitary_of_conjAlg_eq W, fun ⟨u, hu⟩ i => ?_⟩
  rw [show W = UnitaryMap.ofUnitary (tensorUnitary u) from UnitaryMap.ext hu,
    conjAlg_tensorUnitary]

end Local

section Induced

/-- The family induced by a coordinate map: `i ↦ F* LocalAlgebra(i) F`. -/
def induced (F : UnitaryMap (∀ i, κ i) n) : Family I n :=
  fun i => conjAlg F.symm (LocalAlgebra κ i)

omit [∀ i, Nonempty (κ i)] in
theorem induced_apply (F : UnitaryMap (∀ i, κ i) n) (i : I) :
    induced F i = conjAlg F.symm (LocalAlgebra κ i) := rfl

omit [∀ i, Nonempty (κ i)] in
/-- The induced-algebra computation law: `induced F i = {F* Y F | Y ∈ LocalAlgebra(i)}`. -/
theorem coe_induced (F : UnitaryMap (∀ i, κ i) n) (i : I) :
    (induced F i : Set (Matrix n n ℂ)) =
      (fun Y => F.valᴴ * Y * F.val) '' (LocalAlgebra κ i : Set _) := by
  rw [induced_apply, coe_conjAlg, UnitaryMap.symm_val, conjTranspose_conjTranspose]

omit [∀ i, Nonempty (κ i)] in
theorem mem_induced {F : UnitaryMap (∀ i, κ i) n} {i : I} {X : Matrix n n ℂ} :
    X ∈ induced F i ↔ F.val * X * F.valᴴ ∈ LocalAlgebra κ i := by
  rw [induced_apply, mem_conjAlg, UnitaryMap.symm_val, conjTranspose_conjTranspose]

omit [∀ i, Nonempty (κ i)] in
theorem conjAlg_induced (F : UnitaryMap (∀ i, κ i) n) (i : I) :
    conjAlg F (induced F i) = LocalAlgebra κ i :=
  conjAlg_conjAlg_symm F

/-- A coordinate map realizes the family it induces. -/
abbrev Realization.ofUnitaryMap (F : UnitaryMap (∀ i, κ i) n) : Realization (induced F) :=
  Realization.mk' κ F (conjAlg_induced F)

theorem Realization.ofUnitaryMap_F (F : UnitaryMap (∀ i, κ i) n) :
    (Realization.ofUnitaryMap F).F = F.val := rfl

theorem isComplete_induced (F : UnitaryMap (∀ i, κ i) n) : (induced F).IsComplete :=
  (Realization.ofUnitaryMap F).isComplete

theorem finrank_induced (F : UnitaryMap (∀ i, κ i) n) (i : I) :
    finrank ℂ (induced F i) = Fintype.card (κ i) ^ 2 :=
  (Realization.ofUnitaryMap F).finrank_member i

/-- A realization's coordinate map induces the realized family. -/
theorem Realization.induced_eq {a : Family I n} (r : Realization a) :
    induced r.toUnitaryMap = a :=
  funext fun i => by rw [induced_apply, ← r.conjAlg_eq i, conjAlg_symm_conjAlg]

omit [∀ i, Nonempty (κ i)] in
theorem induced_tensorUnitary_comp (u : ∀ i, unitaryGroup (κ i) ℂ) (F : UnitaryMap (∀ i, κ i) n) :
    induced ((UnitaryMap.ofUnitary (tensorUnitary u)).comp F) = induced F :=
  funext fun i => by
    rw [induced_apply, induced_apply, UnitaryMap.symm_comp, conjAlg_comp,
      ← (conjAlg_eq_iff _).1 (conjAlg_tensorUnitary u i)]

/-- **Uniqueness up to local unitaries.** With nonempty labels, two unitary coordinate maps of the
same profile induce the same labelled family exactly when they differ by a tensor product of
local unitaries. -/
theorem induced_eq_induced_iff [Nonempty I] (F G : UnitaryMap (∀ i, κ i) n) :
    induced F = induced G ↔ ∃ u : ∀ i, unitaryGroup (κ i) ℂ, G.val = (tensorUnitary u : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) * F.val := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := eq_tensorUnitary_of_conjAlg_eq (G.comp F.symm) fun i => by
      rw [conjAlg_comp, ← induced_apply, h, induced_apply, conjAlg_conjAlg_symm]
    refine ⟨u, ?_⟩
    rw [← hu, UnitaryMap.comp_val, UnitaryMap.symm_val, Matrix.mul_assoc, F.star_mul_self,
      Matrix.mul_one]
  · rintro ⟨u, hu⟩
    rw [show G = (UnitaryMap.ofUnitary (tensorUnitary u)).comp F from UnitaryMap.ext hu,
      induced_tensorUnitary_comp]

end Induced

section Gauge

omit [DecidableEq I] [∀ i, Nonempty (κ i)] in
theorem tensorUnitary_mul_val (u v : ∀ i, unitaryGroup (κ i) ℂ) :
    [DecidableEq I] → (tensorUnitary u : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) * tensorUnitary v =
      tensorUnitary (u * v) := by
  intro
  rw [map_mul]
  rfl

/-- **The gauge kernel.** A tuple of local unitaries has trivial tensor product exactly when it is
a tuple of scalar phases with product one. This includes one-dimensional factors. -/
theorem tensorUnitary_eq_one_iff (u : ∀ i, unitaryGroup (κ i) ℂ) :
    tensorUnitary u = 1 ↔
      ∃ z : I → ℂ, (∀ i, ‖z i‖ = 1 ∧ (u i : Matrix (κ i) (κ i) ℂ) = z i • 1) ∧ ∏ i, z i = 1 := by
  constructor
  · intro h
    have hscalar : ∀ i, ∃ z : ℂ, (u i : Matrix (κ i) (κ i) ℂ) = z • 1 := fun i => by
      have hc : (u i : Matrix (κ i) (κ i) ℂ) ∈ commutant (⊤ : Alg (κ i)) :=
        mem_commutant.2 fun Y _ => by
          have h1 := tensorUnitary_conj_embedAt u i Y
          rw [h] at h1
          simp only [OneMemClass.coe_one, Matrix.one_mul, conjTranspose_one, Matrix.mul_one] at h1
          have h2 := embedAt_injective i h1
          calc Y * u i = (u i * Y * (u i : Matrix (κ i) (κ i) ℂ)ᴴ) * u i := by rw [← h2]
            _ = u i * Y := by
              rw [Matrix.mul_assoc, ← star_eq_conjTranspose, Unitary.star_mul_self_of_mem (u i).2,
                Matrix.mul_one]
      rw [commutant_top] at hc
      obtain ⟨z, hz⟩ := StarSubalgebra.mem_bot.1 hc
      exact ⟨z, by rw [← hz, Algebra.algebraMap_eq_smul_one]⟩
    choose z hz using hscalar
    refine ⟨z, fun i => ⟨?_, hz i⟩, ?_⟩
    · have h1 : star (u i : Matrix (κ i) (κ i) ℂ) * u i = 1 := Unitary.star_mul_self_of_mem (u i).2
      rw [hz i, star_smul, star_one, smul_mul_smul_comm, Matrix.one_mul] at h1
      obtain ⟨x⟩ : Nonempty (κ i) := inferInstance
      have h2 := congrFun (congrFun h1 x) x
      simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at h2
      have h3 : Complex.normSq (z i) = 1 := by
        exact_mod_cast Complex.normSq_eq_conj_mul_self.trans h2
      rw [Complex.normSq_eq_norm_sq] at h3
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3
    · have h1 := congrArg Subtype.val h
      rw [tensorUnitary_apply, show (fun i => (u i : Matrix (κ i) (κ i) ℂ)) =
        fun i => z i • (1 : Matrix (κ i) (κ i) ℂ) from funext hz, tensorMatrix_scalar] at h1
      obtain ⟨x⟩ : Nonempty (∀ i, κ i) := inferInstance
      have h2 := congrFun (congrFun h1 x) x
      simpa using h2
  · rintro ⟨z, hz, hprod⟩
    apply Subtype.ext
    rw [tensorUnitary_apply, show (fun i => (u i : Matrix (κ i) (κ i) ℂ)) =
      fun i => z i • (1 : Matrix (κ i) (κ i) ℂ) from funext fun i => (hz i).2,
      tensorMatrix_scalar, hprod, one_smul]
    rfl

variable (κ) in
/-- The gauge group: the image of the tensor-product map from local unitaries. -/
def localUnitaries : Subgroup (unitaryGroup (∀ i, κ i) ℂ) :=
  (tensorUnitary (κ := κ)).range

omit [∀ i, Nonempty (κ i)] in
/-- The gauge group acts freely on coordinate maps by left composition. -/
theorem localUnitaries_free {g : unitaryGroup (∀ i, κ i) ℂ} (_hg : g ∈ localUnitaries κ)
    (F : UnitaryMap (∀ i, κ i) n) (h : (g : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) * F.val = F.val) :
    g = 1 := by
  apply Subtype.ext
  calc (g : Matrix (∀ i, κ i) (∀ i, κ i) ℂ)
        = (g : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) * (F.val * F.valᴴ) := by
        rw [F.mul_star_self, Matrix.mul_one]
    _ = 1 := by rw [← Matrix.mul_assoc, h, F.mul_star_self]

end Gauge

section Equivalence

variable (κ n) in
/-- Coordinate maps related by left composition with local unitaries. -/
def presentationSetoid : Setoid (UnitaryMap (∀ i, κ i) n) where
  r F G := ∃ u : ∀ i, unitaryGroup (κ i) ℂ, G.val = (tensorUnitary u : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) * F.val
  iseqv := {
    refl := fun F => ⟨1, by rw [map_one]; exact (Matrix.one_mul _).symm⟩
    symm := fun {F G} ⟨u, h⟩ => ⟨u⁻¹, by
      rw [h, ← Matrix.mul_assoc, tensorUnitary_mul_val, inv_mul_cancel, map_one]
      exact (Matrix.one_mul _).symm⟩
    trans := fun {F G H} ⟨u, h⟩ ⟨v, h'⟩ => ⟨v * u, by
      rw [h', h, ← Matrix.mul_assoc, tensorUnitary_mul_val]⟩ }

variable (κ n) in
/-- Tensor presentations: unitary coordinate maps modulo local unitaries. -/
abbrev Presentations : Type := Quotient (presentationSetoid κ n)

variable (κ n) in
/-- Complete families whose members have dimensions `dᵢ² = (card κᵢ)²`. -/
def CompleteFamilies : Type :=
  {a : Family I n // a.IsComplete ∧ ∀ i, finrank ℂ (a i) = Fintype.card (κ i) ^ 2}

/-- The forward map `[F] ↦ (i ↦ F* LocalAlgebra(i) F)`. -/
def presentationFamily : Presentations κ n → CompleteFamilies κ n :=
  Quotient.lift (fun F => ⟨induced F, isComplete_induced F, finrank_induced F⟩)
    fun F G ⟨u, h⟩ => Subtype.ext <| by
      change induced F = induced G
      rw [show G = (UnitaryMap.ofUnitary (tensorUnitary u)).comp F from UnitaryMap.ext h,
        induced_tensorUnitary_comp]

theorem presentationFamily_mk (F : UnitaryMap (∀ i, κ i) n) :
    (presentationFamily ⟦F⟧).val = induced F := rfl

/-- A realization transported to the profile `κ` along `card (r.κ i) = card (κ i)`. -/
noncomputable def Realization.matchProfile {a : Family I n} (r : Realization a)
    (h : ∀ i, Fintype.card (r.κ i) = Fintype.card (κ i)) : UnitaryMap (∀ i, κ i) n :=
  (UnitaryMap.ofEquiv (Equiv.piCongrRight fun i => Fintype.equivOfCardEq (h i))).comp
    r.toUnitaryMap

omit [∀ i, Nonempty (κ i)] in
theorem Realization.induced_matchProfile {a : Family I n} (r : Realization a)
    (h : ∀ i, Fintype.card (r.κ i) = Fintype.card (κ i)) : induced (r.matchProfile h) = a :=
  funext fun i => by
    rw [induced_apply, Realization.matchProfile, UnitaryMap.symm_comp, conjAlg_comp,
      ← (conjAlg_eq_iff _).1 (conjAlg_ofEquiv_congr _ i), ← r.conjAlg_eq i, conjAlg_symm_conjAlg]

/-- **Reconstruction.** A coordinate map of profile `κ` inducing a given complete family. -/
noncomputable def reconstruct [Nonempty n] (a : CompleteFamilies κ n) : UnitaryMap (∀ i, κ i) n :=
  (Realization.ofComplete a.2.1).matchProfile fun i => by
    have h := (Realization.ofComplete a.2.1).finrank_member i
    rw [a.2.2 i] at h
    exact (Nat.pow_left_injective two_ne_zero h).symm

omit [∀ i, Nonempty (κ i)] in
theorem induced_reconstruct [Nonempty n] (a : CompleteFamilies κ n) :
    induced (reconstruct a) = a.val :=
  Realization.induced_matchProfile _ _

variable (κ n) in
/-- **The reconstruction equivalence.** At a fixed positive profile, tensor presentations modulo
local unitaries are equivalent to complete families with `dim a(i) = dᵢ²`. The forward map is
`[F] ↦ induced F`, the inverse is reconstruction. -/
noncomputable def reconstructionEquiv [Nonempty I] [Nonempty n] :
    Presentations κ n ≃ CompleteFamilies κ n where
  toFun := presentationFamily
  invFun a := ⟦reconstruct a⟧
  left_inv := Quotient.ind fun F =>
    Quotient.sound ((induced_eq_induced_iff (reconstruct _) F).1 (induced_reconstruct _))
  right_inv a := Subtype.ext (induced_reconstruct a)

theorem reconstructionEquiv_mk [Nonempty I] [Nonempty n] (F : UnitaryMap (∀ i, κ i) n) :
    (reconstructionEquiv κ n ⟦F⟧).val = induced F := rfl

theorem reconstructionEquiv_symm_apply [Nonempty I] [Nonempty n] (a : CompleteFamilies κ n) :
    (reconstructionEquiv κ n).symm a = ⟦reconstruct a⟧ := rfl

/-- Round trip from presentations. -/
theorem reconstructionEquiv_symm_apply_apply [Nonempty I] [Nonempty n] (P : Presentations κ n) :
    (reconstructionEquiv κ n).symm (reconstructionEquiv κ n P) = P :=
  (reconstructionEquiv κ n).symm_apply_apply P

/-- Round trip from families. -/
theorem reconstructionEquiv_apply_symm_apply [Nonempty I] [Nonempty n] (a : CompleteFamilies κ n) :
    reconstructionEquiv κ n ((reconstructionEquiv κ n).symm a) = a :=
  (reconstructionEquiv κ n).apply_symm_apply a

/-- **Fibers are orbits.** The coordinate maps inducing `induced F` form one orbit of the gauge
group, which acts on it freely and transitively. -/
noncomputable def fiberEquiv [Nonempty I] (F : UnitaryMap (∀ i, κ i) n) :
    {G : UnitaryMap (∀ i, κ i) n // induced G = induced F} ≃ localUnitaries κ where
  toFun G := ⟨(G.1.comp F.symm).toUnitary, by
    obtain ⟨u, hu⟩ := (induced_eq_induced_iff F G.1).1 G.2.symm
    refine ⟨u, Subtype.ext ?_⟩
    change (tensorUnitary u : Matrix _ _ ℂ) = G.1.val * F.valᴴ
    rw [hu, Matrix.mul_assoc, F.mul_star_self, Matrix.mul_one]⟩
  invFun g := ⟨(UnitaryMap.ofUnitary g).comp F, by
    obtain ⟨u, hu⟩ := g.2
    rw [show (g : unitaryGroup (∀ i, κ i) ℂ) = tensorUnitary u from hu.symm]
    exact induced_tensorUnitary_comp u F⟩
  left_inv G := Subtype.ext (UnitaryMap.ext (by
    change G.1.val * F.valᴴ * F.val = G.1.val
    rw [Matrix.mul_assoc, F.star_mul_self, Matrix.mul_one]))
  right_inv g := Subtype.ext (Subtype.ext (by
    change ((g : unitaryGroup (∀ i, κ i) ℂ) : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) * F.val * F.valᴴ =
      (g : unitaryGroup (∀ i, κ i) ℂ)
    rw [Matrix.mul_assoc, F.mul_star_self, Matrix.mul_one]))

theorem fiberEquiv_symm_apply [Nonempty I] (F : UnitaryMap (∀ i, κ i) n)
    (g : localUnitaries κ) :
    ((fiberEquiv F).symm g).1.val =
      ((g : unitaryGroup (∀ i, κ i) ℂ) : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) * F.val := rfl

end Equivalence

section Covariance

omit [∀ i, Nonempty (κ i)] in
/-- **Ambient covariance.** `induced (F U*) = U (induced F) U*`. -/
theorem induced_comp_symm (F : UnitaryMap (∀ i, κ i) n) (U : UnitaryMap n n) :
    induced (F.comp U.symm) = fun i => conjAlg U (induced F i) :=
  funext fun i => by
    rw [induced_apply, induced_apply, UnitaryMap.symm_comp, conjAlg_comp,
      show U.symm.symm = U from UnitaryMap.ext (conjTranspose_conjTranspose _)]

/-- Ambient conjugation acts on complete families of profile `κ`. -/
def CompleteFamilies.conj (U : UnitaryMap n n) (a : CompleteFamilies κ n) : CompleteFamilies κ n :=
  ⟨fun i => conjAlg U (a.val i), a.2.1.conj U, fun i => by rw [finrank_conjAlg, a.2.2 i]⟩

theorem reconstructionEquiv_comp_symm [Nonempty I] [Nonempty n] (F : UnitaryMap (∀ i, κ i) n)
    (U : UnitaryMap n n) :
    reconstructionEquiv κ n ⟦F.comp U.symm⟧ = (reconstructionEquiv κ n ⟦F⟧).conj U :=
  Subtype.ext (induced_comp_symm F U)

variable {I' : Type} [Fintype I'] [DecidableEq I']

/-- Relabelling a coordinate map along `σ : I' ≃ I`, through `(Equiv.piCongrLeft κ σ).symm`. -/
def relabelMap (F : UnitaryMap (∀ i, κ i) n) (σ : I' ≃ I) : UnitaryMap (∀ i', κ (σ i')) n :=
  (UnitaryMap.ofEquiv (Equiv.piCongrLeft κ σ).symm).comp F

omit [∀ i, Nonempty (κ i)] in
/-- **Relabelling covariance.** The relabelled map has profile `κ ∘ σ` and induces `a ∘ σ`. -/
theorem induced_relabelMap (F : UnitaryMap (∀ i, κ i) n) (σ : I' ≃ I) :
    induced (relabelMap F σ) = induced F ∘ σ :=
  funext fun i' => by
    rw [induced_apply, relabelMap, UnitaryMap.symm_comp, conjAlg_comp,
      ← (conjAlg_eq_iff _).1 (conjAlg_ofEquiv_relabel σ i')]
    rfl

/-- Relabelling complete families, transporting the profile with the labels. -/
def CompleteFamilies.relabel (σ : I' ≃ I) (a : CompleteFamilies κ n) :
    CompleteFamilies (fun i' => κ (σ i')) n :=
  ⟨a.val ∘ σ, a.2.1.relabel σ, fun i' => a.2.2 (σ i')⟩

theorem reconstructionEquiv_relabelMap [Nonempty I] [Nonempty I'] [Nonempty n]
    (F : UnitaryMap (∀ i, κ i) n) (σ : I' ≃ I) :
    reconstructionEquiv (fun i' => κ (σ i')) n ⟦relabelMap F σ⟧ =
      (reconstructionEquiv κ n ⟦F⟧).relabel σ :=
  Subtype.ext (induced_relabelMap F σ)

/-- The permutation operator of `σ` with slot identifications `e i : κ (σ i) ≃ κ i`:
relabelling followed by profile matching, `x ↦ fun i => e i (x (σ i))`. -/
def permOp (σ : Equiv.Perm I) (e : ∀ i, κ (σ i) ≃ κ i) : UnitaryMap (∀ i, κ i) (∀ i, κ i) :=
  (UnitaryMap.ofEquiv (Equiv.piCongrRight e)).comp
    (UnitaryMap.ofEquiv (Equiv.piCongrLeft κ σ).symm)

omit [∀ i, Nonempty (κ i)] in
theorem conjAlg_permOp (σ : Equiv.Perm I) (e : ∀ i, κ (σ i) ≃ κ i) (i : I) :
    conjAlg (permOp σ e) (LocalAlgebra κ (σ i)) = LocalAlgebra κ i := by
  rw [permOp, conjAlg_comp, conjAlg_ofEquiv_relabel, conjAlg_ofEquiv_congr]

omit [∀ i, Nonempty (κ i)] in
theorem induced_permOp_comp (σ : Equiv.Perm I) (e : ∀ i, κ (σ i) ≃ κ i)
    (F : UnitaryMap (∀ i, κ i) n) : induced ((permOp σ e).comp F) = induced F ∘ σ :=
  funext fun i => by
    rw [induced_apply, UnitaryMap.symm_comp, conjAlg_comp,
      ← (conjAlg_eq_iff _).1 (conjAlg_permOp σ e i)]
    rfl

/-- **Forgetting labels at a fixed profile.** Two coordinate maps induce the same family up to a
permutation of labels exactly when they differ by local unitaries composed with a permutation
operator of equally dimensioned slots. -/
theorem exists_perm_iff [Nonempty I] (F G : UnitaryMap (∀ i, κ i) n) :
    (∃ σ : Equiv.Perm I, induced G = induced F ∘ σ) ↔
      ∃ (σ : Equiv.Perm I) (e : ∀ i, κ (σ i) ≃ κ i) (u : ∀ i, unitaryGroup (κ i) ℂ),
        G.val = (tensorUnitary u : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) * (permOp σ e).val * F.val := by
  constructor
  · rintro ⟨σ, h⟩
    have hcard : ∀ i, Fintype.card (κ (σ i)) = Fintype.card (κ i) := fun i => by
      have h1 := finrank_induced G i
      rw [h, Function.comp_apply, finrank_induced] at h1
      exact Nat.pow_left_injective two_ne_zero h1
    let e := fun i => Fintype.equivOfCardEq (hcard i)
    obtain ⟨u, hu⟩ :=
      (induced_eq_induced_iff ((permOp σ e).comp F) G).1 (by rw [induced_permOp_comp, h])
    exact ⟨σ, e, u, by rw [hu, UnitaryMap.comp_val, Matrix.mul_assoc]⟩
  · rintro ⟨σ, e, u, h⟩
    refine ⟨σ, ?_⟩
    rw [show G = (UnitaryMap.ofUnitary (tensorUnitary u)).comp ((permOp σ e).comp F) from
      UnitaryMap.ext (by rw [h, Matrix.mul_assoc]; rfl), induced_tensorUnitary_comp,
      induced_permOp_comp]

/-- **The unlabelled normalizer.** With nonempty labels, the unitaries of the product coordinates
that permute the local factor algebras are exactly the products of local unitaries with the
permutation operators of equally dimensioned slots. -/
theorem permutes_localAlgebra_iff [Nonempty I] (W : UnitaryMap (∀ i, κ i) (∀ i, κ i)) :
    (∃ σ : Equiv.Perm I, ∀ i, conjAlg W (LocalAlgebra κ (σ i)) = LocalAlgebra κ i) ↔
      ∃ (σ : Equiv.Perm I) (e : ∀ i, κ (σ i) ≃ κ i) (u : ∀ i, unitaryGroup (κ i) ℂ),
        W.val = (tensorUnitary u : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) * (permOp σ e).val := by
  constructor
  · rintro ⟨σ, h⟩
    have hcard : ∀ i, Fintype.card (κ (σ i)) = Fintype.card (κ i) := fun i => by
      have h1 := finrank_conjAlg W (D := LocalAlgebra κ (σ i))
      rw [h i, finrank_localAlgebra, finrank_localAlgebra] at h1
      exact (Nat.pow_left_injective two_ne_zero h1).symm
    let e := fun i => Fintype.equivOfCardEq (hcard i)
    obtain ⟨u, hu⟩ := eq_tensorUnitary_of_conjAlg_eq (W.comp (permOp σ e).symm) fun i => by
      rw [conjAlg_comp, ← (conjAlg_eq_iff _).1 (conjAlg_permOp σ e i), h i]
    refine ⟨σ, e, u, ?_⟩
    rw [← hu, UnitaryMap.comp_val, UnitaryMap.symm_val, Matrix.mul_assoc,
      (permOp σ e).star_mul_self, Matrix.mul_one]
  · rintro ⟨σ, e, u, h⟩
    refine ⟨σ, fun i => ?_⟩
    rw [show W = (UnitaryMap.ofUnitary (tensorUnitary u)).comp (permOp σ e) from
      UnitaryMap.ext h, conjAlg_comp, conjAlg_permOp, conjAlg_tensorUnitary]

end Covariance

end Merismos
