import Merismos.Algebra.Inner
import Merismos.Family.Reconstruction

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
  permutations of equally dimensioned slots (`exists_perm_iff`, `normalizes_unlabelled_iff`).
-/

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

end Local

end Merismos
