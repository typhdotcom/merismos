module

public import Merismos.Family.RankOne
public import Merismos.Family.Uniqueness
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# No covariant choice of parts from one Hamiltonian

A rule reading a labelled family off a Hermitian matrix is covariant if
`rule (U H U*) = U · rule H` for every unitary `U`. Every unitary commuting with `H` then fixes
`rule H`. For every Hermitian `H` and every complete family with two distinct labels of
dimension at least two, some unitary commuting with `H` moves the family, even modulo
relabelling (`exists_commute_moves`), so no rule is covariant at `H`, even modulo relabelling
(`not_covariant`).

The witness multiplies one eigenvector of `H` by a phase `ω` with `ω ^ card (Perm I) ≠ 1`
(`phaseAt`). If it permuted the members, its `card (Perm I)`-th power would preserve each, hence
be a tensor product of local unitaries by the normalizer theorem; that power is the identity plus
a nonzero rank-one matrix, which no local unitary is (`tensorUnitary_ne_one_add_vecMulVec`).

The hypothesis is sharp: a complete family whose members other than one are the scalars is fixed
by every unitary (`conjAlg_eq_of_eq_bot`).
-/

@[expose] public section

namespace Merismos

open Matrix Function

variable {n : Type} [Fintype n] [DecidableEq n]

theorem conjAlg_ofUnitary_pow {I : Type} {a : Family I n} {g : unitaryGroup n ℂ}
    {σ : Equiv.Perm I} (h : ∀ i, conjAlg (UnitaryMap.ofUnitary g) (a i) = a (σ i)) (k : ℕ)
    (i : I) : conjAlg (UnitaryMap.ofUnitary (g ^ k)) (a i) = a ((σ ^ k) i) := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero, pow_zero, Equiv.Perm.one_apply,
      show UnitaryMap.ofUnitary (1 : unitaryGroup n ℂ) = UnitaryMap.id n from UnitaryMap.ext rfl,
      conjAlg_id]
  | succ k ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply,
      show UnitaryMap.ofUnitary (g * g ^ k) =
        (UnitaryMap.ofUnitary g).comp (UnitaryMap.ofUnitary (g ^ k)) from UnitaryMap.ext rfl,
      conjAlg_comp, ih, h]

/-- The diagonal unitary that is the phase `ω` at `k` and `1` elsewhere. -/
noncomputable def phaseAt (k : n) {ω : ℂ} (hω : ‖ω‖ = 1) : unitaryGroup n ℂ :=
  ⟨diagonal (update 1 k ω), by
    rw [Unitary.mem_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      diagonal_mul_diagonal, ← diagonal_one]
    constructor <;> congr 1 <;> funext x <;> by_cases hx : x = k <;>
      simp [hx, Complex.conj_mul', Complex.mul_conj', hω]⟩

theorem coe_phaseAt_pow (k : n) {ω : ℂ} (hω : ‖ω‖ = 1) (M : ℕ) :
    ((phaseAt k hω ^ M : unitaryGroup n ℂ) : Matrix n n ℂ) =
      1 + vecMulVec (Pi.single k (ω ^ M - 1)) (Pi.single k 1) := by
  rw [SubmonoidClass.coe_pow, phaseAt, diagonal_pow]
  ext x y
  by_cases hxy : x = y
  · subst hxy; by_cases hx : x = k
    · subst hx; simp [vecMulVec_apply]
    · simp [hx, vecMulVec_apply]
  · rw [Matrix.add_apply, one_apply_ne hxy, zero_add, vecMulVec_apply, diagonal_apply_ne _ hxy]
    by_cases hx : x = k
    · subst hx; simp [Ne.symm hxy]
    · simp [hx]

theorem conj_diagonal_commute {E : Matrix n n ℂ} (h : star E * E = 1) (d e : n → ℂ) :
    E * diagonal d * star E * (E * diagonal e * star E) =
      E * diagonal e * star E * (E * diagonal d * star E) := by
  have key : ∀ d e : n → ℂ,
      E * diagonal d * star E * (E * diagonal e * star E) = E * diagonal (d * e) * star E := by
    intro d e
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star E) E, h, Matrix.one_mul, ← Matrix.mul_assoc (diagonal d),
      diagonal_mul_diagonal]
    rfl
  rw [key, key, mul_comm d e]

section Moves

variable {I : Type} [Fintype I] [DecidableEq I]
variable {κ : I → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [∀ i, Nonempty (κ i)]

/-- **A unitary commuting with `H` moves the family.** For every Hermitian `H` and every
coordinate map `F` whose profile has two distinct labels with factors of at least two
coordinates, some unitary commuting with `H` moves `induced F`, even modulo relabelling. The
witness is a phase `ω` on one eigenvector of `H` with `ω ^ card (Perm I) ≠ 1`: if it permuted
the members, its `card (Perm I)`-th power would fix each of them and be a local unitary, while
that power is the identity plus a nonzero rank-one matrix. -/
theorem exists_commute_moves_induced {i₀ i₁ : I} (hi : i₀ ≠ i₁) [Nontrivial (κ i₀)]
    [Nontrivial (κ i₁)] (F : UnitaryMap (∀ i, κ i) n) {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    ∃ U : UnitaryMap n n, U.val * H = H * U.val ∧
      ∀ σ : Equiv.Perm I, (fun i => conjAlg U (induced F i)) ≠ induced F ∘ σ := by
  have : Nonempty I := ⟨i₀⟩
  obtain ⟨k⟩ : Nonempty n := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    obtain ⟨x⟩ : Nonempty (∀ i, κ i) := inferInstance
    have := congrFun (congrFun F.mul_star_self x) x
    simp [Matrix.mul_apply] at this
  set M := Fintype.card (Equiv.Perm I)
  have hM : M ≠ 0 := Fintype.card_ne_zero
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (M + 1 : ℕ))
  have hprim : IsPrimitiveRoot ω (M + 1) := Complex.isPrimitiveRoot_exp _ (by omega)
  have hω : ‖ω‖ = 1 := by
    have h1 := congrArg norm hprim.pow_eq_one
    rw [norm_pow, norm_one] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 h1
  have hωM : ω ^ M ≠ 1 := hprim.pow_ne_one_of_pos_of_lt hM (by omega)
  set E := hH.eigenvectorUnitary
  set g : unitaryGroup n ℂ := E * phaseAt k hω * E⁻¹
  have hE : (E⁻¹ : unitaryGroup n ℂ) = star E := rfl
  have hEE : star (E : Matrix n n ℂ) * E = 1 := Unitary.star_mul_self_of_mem E.2
  have hEE' : (E : Matrix n n ℂ) * star (E : Matrix n n ℂ) = 1 :=
    Unitary.mul_star_self_of_mem E.2
  refine ⟨UnitaryMap.ofUnitary g, ?_, fun σ hσ => ?_⟩
  · have hHd := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hHd
    change ((E * phaseAt k hω * E⁻¹ : unitaryGroup n ℂ) : Matrix n n ℂ) * H =
      H * ((E * phaseAt k hω * E⁻¹ : unitaryGroup n ℂ) : Matrix n n ℂ)
    rw [hE, MulMemClass.coe_mul, MulMemClass.coe_mul, Unitary.coe_star, hHd]
    exact conj_diagonal_commute hEE _ _
  · have hfix : ∀ i, conjAlg (UnitaryMap.ofUnitary g) (induced F i) = induced F (σ i) :=
      fun i => congrFun hσ i
    have hpow := conjAlg_ofUnitary_pow hfix M
    rw [pow_card_eq_one] at hpow
    set T : UnitaryMap (∀ i, κ i) (∀ i, κ i) :=
      F.comp ((UnitaryMap.ofUnitary (g ^ M)).comp F.symm)
    obtain ⟨u, hu⟩ := eq_tensorUnitary_of_conjAlg_eq T fun i => by
      rw [conjAlg_comp, conjAlg_comp, ← induced_apply, hpow, Equiv.Perm.one_apply,
        conjAlg_induced]
    set G : Matrix (∀ i, κ i) n ℂ := F.val * (E : Matrix n n ℂ)
    have hGG : G * Gᴴ = 1 := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (E : Matrix n n ℂ),
        ← star_eq_conjTranspose, hEE', Matrix.one_mul, F.mul_star_self]
    have hGG' : Gᴴ * G = 1 := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc F.valᴴ, F.star_mul_self,
        Matrix.one_mul, ← star_eq_conjTranspose, hEE]
    set a : n → ℂ := Pi.single k (ω ^ M - 1)
    set b : n → ℂ := Pi.single k 1
    have hT : T.val = 1 + vecMulVec (G *ᵥ a) (b ᵥ* Gᴴ) := by
      change F.val * (((g ^ M : unitaryGroup n ℂ) : Matrix n n ℂ) * F.valᴴ) = _
      rw [conj_pow, MulMemClass.coe_mul, MulMemClass.coe_mul, hE, Unitary.coe_star,
        coe_phaseAt_pow, show (1 : Matrix _ _ ℂ) + vecMulVec (G *ᵥ a) (b ᵥ* Gᴴ) =
          G * (1 + vecMulVec a b) * Gᴴ by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hGG, mul_vecMulVec, vecMulVec_mul]]
      simp only [G, conjTranspose_mul, ← star_eq_conjTranspose, Matrix.mul_assoc]
      rfl
    have ha : G *ᵥ a ≠ 0 := fun h => by
      have := congrArg (Gᴴ *ᵥ ·) h
      simp only [mulVec_mulVec, hGG', one_mulVec, mulVec_zero] at this
      exact sub_ne_zero.2 hωM (by simpa [a] using congrFun this k)
    have hb : b ᵥ* Gᴴ ≠ 0 := fun h => by
      have := congrArg (· ᵥ* G) h
      simp only [vecMul_vecMul, hGG', vecMul_one, zero_vecMul] at this
      simpa [b] using congrFun this k
    exact tensorUnitary_ne_one_add_vecMulVec hi u ha hb (hu.symm.trans hT)

end Moves

section Families

variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem Family.nonempty_of_two_le_profile {a : Family I n} {i : I} (h : 2 ≤ a.profile i) :
    Nonempty n := by
  by_contra hn
  rw [not_nonempty_iff] at hn
  rw [Family.profile, Alg.eq_of_isEmpty (a i) ⊥,
    Module.finrank_zero_of_subsingleton (M := (⊥ : Alg n))] at h
  exact absurd h (by decide)

/-- **The obstruction for complete families.** For every Hermitian `H` and every complete family
with two distinct labels of dimension at least two, some unitary commuting with `H` moves the
family, even modulo relabelling. -/
theorem exists_commute_moves {a : Family I n} (ha : a.IsComplete) {i₀ i₁ : I} (hi : i₀ ≠ i₁)
    (h₀ : 2 ≤ a.profile i₀) (h₁ : 2 ≤ a.profile i₁) {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    ∃ U : UnitaryMap n n, U.val * H = H * U.val ∧
      ∀ σ : Equiv.Perm I, (fun i => conjAlg U (a i)) ≠ a ∘ σ := by
  have := Family.nonempty_of_two_le_profile h₀
  let r := Realization.ofComplete ha
  have : Nontrivial (r.κ i₀) :=
    Fintype.one_lt_card_iff_nontrivial.1 (by rw [r.card_eq_profile]; omega)
  have : Nontrivial (r.κ i₁) :=
    Fintype.one_lt_card_iff_nontrivial.1 (by rw [r.card_eq_profile]; omega)
  have hr := r.induced_eq
  rw [← hr]
  exact exists_commute_moves_induced hi r.toUnitaryMap hH

/-- **No covariant choice of parts from one Hamiltonian.** Let a rule assign labelled families
to matrices. If at some Hermitian `H` its value is a complete family with two distinct labels of
dimension at least two, the rule is not covariant at `H`, even modulo relabelling:
`rule (U H U*) = (U · rule H) ∘ σ` fails for some unitary `U`. -/
theorem not_covariant {rule : Matrix n n ℂ → Family I n} {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (ha : (rule H).IsComplete) {i₀ i₁ : I} (hi : i₀ ≠ i₁)
    (h₀ : 2 ≤ (rule H).profile i₀) (h₁ : 2 ≤ (rule H).profile i₁) :
    ¬ ∀ U : UnitaryMap n n, ∃ σ : Equiv.Perm I,
      rule (U.val * H * U.valᴴ) = (fun i => conjAlg U (rule H i)) ∘ σ := by
  intro hcov
  obtain ⟨U, hUH, hU⟩ := exists_commute_moves ha hi h₀ h₁ hH
  obtain ⟨σ, hσ⟩ := hcov U
  rw [hUH, Matrix.mul_assoc, U.mul_star_self, Matrix.mul_one] at hσ
  refine hU σ.symm (funext fun i => ?_)
  have := congrFun hσ (σ.symm i)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
  exact this.symm

omit [Fintype I] in
/-- **The bound is sharp.** A complete family whose members other than `i₀` are the scalars is
fixed by every unitary, so the constant rule is covariant. -/
theorem conjAlg_eq_of_eq_bot {a : Family I n} (ha : a.IsComplete) {i₀ : I}
    (hbot : ∀ i, i ≠ i₀ → a i = ⊥) (U : UnitaryMap n n) : (fun i => conjAlg U (a i)) = a := by
  have htop : a i₀ = ⊤ := by
    rw [← ha.generated_eq, Family.generated]
    refine le_antisymm (le_iSup a i₀) (iSup_le fun i => ?_)
    by_cases hi : i = i₀
    · rw [hi]
    · rw [hbot i hi]; exact bot_le
  funext i
  by_cases hi : i = i₀
  · rw [hi, htop, conjAlg_top]
  · rw [hbot i hi, conjAlg_bot]

end Families

end Merismos
