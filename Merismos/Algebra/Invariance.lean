module

public import Merismos.Algebra.Factor
public import Merismos.Algebra.NormalForm
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Algebras invariant under a commutator

For `D : Alg n` and any `H`, `[H, D] ⊆ D` exactly when `H ∈ D + D'`
(`commutatorInvariant_iff`). The nontrivial direction is a block computation in the spatial
normal form: on `L × K`, if every `[H, 1 ⊗ Y]` lies in `1 ⊗ M_K` then `H = 1 ⊗ A + B ⊗ 1`
(`exists_eq_add_of_commutator_mem_kroneckerRight`); the sector projections are in `D`, so `H` has
no off-diagonal sector blocks, and each diagonal block splits by the factor case. For Hermitian
`H` both summands can be taken Hermitian, and the splitting is unique up to the center.

`conserved D H` is the part of `D` commuting with `H`. With `H = A + B`, `A ∈ D`, `B ∈ D'`, it is
the part of `D` commuting with `A`; in normal form, with `V A V* = ⨁ⱼ 1 ⊗ aⱼ`, it is
`⨁ⱼ 1 ⊗ {aⱼ}'` (`SpatialNormalForm.mem_conserved_iff`). It is all of `D` exactly when `H ∈ D'`,
exactly when every `aⱼ` is a scalar.
-/

@[expose] public section

namespace Merismos

open Matrix Module

open scoped Kronecker

section Factor

variable {L K : Type} [Fintype L] [DecidableEq L] [Fintype K] [DecidableEq K]

/-- **The factor case.** On `L × K`, if every `[H, 1 ⊗ Y]` is again of the form `1 ⊗ Y'`, then
`H = 1 ⊗ A + B ⊗ 1`. -/
theorem exists_eq_add_of_commutator_mem_kroneckerRight [Nonempty L] [Nonempty K]
    {H : Matrix (L × K) (L × K) ℂ}
    (h : ∀ Y : Matrix K K ℂ, ∃ Y', H * (1 ⊗ₖ Y) - (1 ⊗ₖ Y) * H = 1 ⊗ₖ Y') :
    ∃ (A : Matrix K K ℂ) (B : Matrix L L ℂ), H = 1 ⊗ₖ A + B ⊗ₖ 1 := by
  obtain ⟨a₀⟩ := ‹Nonempty L›
  obtain ⟨r₀⟩ := ‹Nonempty K›
  choose Y' hY' using h
  refine ⟨Matrix.of fun r s => H (a₀, r) (a₀, s),
    Matrix.of fun a b => H (a, r₀) (b, r₀) - if a = b then H (a₀, r₀) (a₀, r₀) else 0, ?_⟩
  ext ⟨a, r⟩ ⟨b, s⟩
  have e1 := congrFun (congrFun (hY' (single s r₀ 1)) (a, r)) (b, r₀)
  have e2 := congrFun (congrFun (hY' (single s r₀ 1)) (a₀, r)) (a₀, r₀)
  simp only [Matrix.sub_apply, Matrix.mul_apply, kronecker_apply, single_apply, Matrix.one_apply,
    Fintype.sum_prod_type] at e1 e2
  simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq'] at e1 e2
  simp only [Matrix.add_apply, kronecker_apply, Matrix.one_apply, of_apply]
  by_cases hab : a = b <;> by_cases hrs : r = s
  · subst hab hrs; simp at e1 e2 ⊢; linear_combination e1 - e2
  · subst hab; simp [hrs, Ne.symm hrs] at e1 e2 ⊢; linear_combination e1 - e2
  · subst hrs; simp [hab] at e1 ⊢; linear_combination e1
  · simp [hab, hrs, Ne.symm hrs] at e1 ⊢; exact e1

end Factor

section Blocks

variable {J : Type} [Fintype J] [DecidableEq J] {m d : J → ℕ}

local notation "N" => Σ j, Fin (m j) × Fin (d j)

/-- **The block case.** On `Σ j, Fin (m j) × Fin (d j)` with positive `m` and `d`, if every
`[K, ⨁ⱼ 1 ⊗ Yⱼ]` is again block-diagonal of that form, then `K = ⨁ⱼ (1 ⊗ Yⱼ + Zⱼ ⊗ 1)`. -/
theorem exists_eq_add_of_commutator_mem_oneKron (hm : ∀ j, 0 < m j) (hd : ∀ j, 0 < d j)
    {K : Matrix N N ℂ} (h : ∀ Y, ∃ Y', K * oneKron m d Y - oneKron m d Y * K = oneKron m d Y') :
    ∃ Y Z, K = oneKron m d Y + kronOne m d Z := by
  have hoff : ∀ (k l : N), k.1 ≠ l.1 → K k l = 0 := by
    rintro ⟨j₁, x⟩ ⟨j₂, y⟩ (hj : j₁ ≠ j₂)
    obtain ⟨Y', hY'⟩ := h fun j => (Pi.single j₂ (1 : ℂ) : J → ℂ) j • 1
    rw [← blockScalar_eq_oneKron] at hY'
    have := congrFun (congrFun hY' ⟨j₁, x⟩) ⟨j₂, y⟩
    rw [oneKron, blockDiagonal'_apply_ne _ _ _ hj] at this
    simpa [blockScalar_eq_diagonal, Matrix.sub_apply, mul_diagonal, diagonal_mul, hj] using this
  have hK : K = blockDiagonal' (blockDiag' K) := by
    ext ⟨j₁, x⟩ ⟨j₂, y⟩
    by_cases hj : j₁ = j₂
    · subst hj; simp [blockDiagonal'_apply_eq, blockDiag'_apply]
    · rw [blockDiagonal'_apply_ne _ _ _ hj]; exact hoff ⟨j₁, x⟩ ⟨j₂, y⟩ hj
  have hblock : ∀ j (Y₀ : Matrix (Fin (d j)) (Fin (d j)) ℂ), ∃ Y',
      blockDiag' K j * (1 ⊗ₖ Y₀) - (1 ⊗ₖ Y₀) * blockDiag' K j = 1 ⊗ₖ Y' := by
    intro j Y₀
    obtain ⟨Y', hY'⟩ := h (Pi.single j Y₀)
    refine ⟨Y' j, ?_⟩
    rw [hK, oneKron, oneKron, ← blockDiagonal'_mul, ← blockDiagonal'_mul,
      ← blockDiagonal'_sub] at hY'
    have := congrFun (blockDiagonal'_injective hY') j
    simpa using this
  have : ∀ j, ∃ (A : Matrix (Fin (d j)) (Fin (d j)) ℂ) (B : Matrix (Fin (m j)) (Fin (m j)) ℂ),
      blockDiag' K j = 1 ⊗ₖ A + B ⊗ₖ 1 := fun j =>
    have : Nonempty (Fin (m j)) := ⟨⟨0, hm j⟩⟩
    have : Nonempty (Fin (d j)) := ⟨⟨0, hd j⟩⟩
    exists_eq_add_of_commutator_mem_kroneckerRight (hblock j)
  choose A B hAB using this
  refine ⟨A, B, ?_⟩
  rw [hK, oneKron, kronOne, ← blockDiagonal'_add]
  exact congrArg blockDiagonal' (funext hAB)

end Blocks

variable {n : Type} [Fintype n] [DecidableEq n]

/-- `D` is invariant under the commutator with `H`: `[H, D] ⊆ D`. -/
def CommutatorInvariant (H : Matrix n n ℂ) (D : Alg n) : Prop :=
  ∀ X ∈ D, H * X - X * H ∈ D

theorem commutatorInvariant_of_eq_add {H A B : Matrix n n ℂ} {D : Alg n} (hA : A ∈ D)
    (hB : B ∈ commutant D) (hH : H = A + B) : CommutatorInvariant H D := by
  intro X hX
  have : B * X = X * B := (mem_commutant.1 hB X hX).symm
  rw [hH, Matrix.add_mul, Matrix.mul_add, this, add_sub_add_right_eq_sub]
  exact sub_mem (mul_mem hA hX) (mul_mem hX hA)

/-- **Invariance under the commutator.** `[H, D] ⊆ D` exactly when `H ∈ D + D'`. -/
theorem commutatorInvariant_iff {H : Matrix n n ℂ} {D : Alg n} :
    CommutatorInvariant H D ↔ ∃ A ∈ D, ∃ B ∈ commutant D, H = A + B := by
  refine ⟨fun h => ?_, fun ⟨A, hA, B, hB, hH⟩ => commutatorInvariant_of_eq_add hA hB hH⟩
  cases isEmpty_or_nonempty n
  · exact ⟨0, zero_mem _, 0, zero_mem _, Subsingleton.elim _ _⟩
  obtain ⟨nf⟩ := spatialNormalForm D
  have h₁ := nf.star_mul_self
  have h₂ := nf.mul_star_self
  obtain ⟨Y, Z, hYZ⟩ := exists_eq_add_of_commutator_mem_oneKron (K := nf.V * H * nf.Vᴴ)
    nf.m_pos nf.d_pos fun Y => by
      have hX := conj_symm_mem_of_image_eq h₁ nf.algebra_eq
        (mem_blockDiagonal_oneKronecker.2 ⟨Y, rfl⟩)
      have := mem_blockDiagonal_oneKronecker.1 (conj_mem_of_image_eq nf.algebra_eq (h _ hX))
      obtain ⟨Y', hY'⟩ := this
      refine ⟨Y', ?_⟩
      rw [hY', Matrix.mul_sub, Matrix.sub_mul, conj_mul h₁, conj_mul h₁, conj_conj_symm h₂]
  refine ⟨nf.Vᴴ * oneKron nf.m nf.d Y * nf.V,
    conj_symm_mem_of_image_eq h₁ nf.algebra_eq (mem_blockDiagonal_oneKronecker.2 ⟨Y, rfl⟩),
    nf.Vᴴ * kronOne nf.m nf.d Z * nf.V,
    conj_symm_mem_of_image_eq h₁ nf.commutant_eq (mem_blockDiagonal_kroneckerOne.2 ⟨Z, rfl⟩),
    ?_⟩
  rw [← Matrix.add_mul, ← Matrix.mul_add, ← hYZ, conj_symm_conj h₁]


/-- A Hermitian `H` with `[H, D] ⊆ D` is a sum of Hermitian elements of `D` and `D'`. -/
theorem exists_isHermitian_eq_add {H : Matrix n n ℂ} {D : Alg n} (hH : H.IsHermitian)
    (h : CommutatorInvariant H D) :
    ∃ A ∈ D, A.IsHermitian ∧ ∃ B ∈ commutant D, B.IsHermitian ∧ H = A + B := by
  obtain ⟨A, hA, B, hB, rfl⟩ := commutatorInvariant_iff.1 h
  refine ⟨(1 / 2 : ℂ) • (A + star A), StarSubalgebra.smul_mem _ (add_mem hA (star_mem hA)) _, ?_,
    (1 / 2 : ℂ) • (B + star B), StarSubalgebra.smul_mem _ (add_mem hB (star_mem hB)) _, ?_, ?_⟩
  · simp [IsHermitian, ← star_eq_conjTranspose, star_smul, add_comm]
  · simp [IsHermitian, ← star_eq_conjTranspose, star_smul, add_comm]
  · have h' : star (A + B) = A + B := hH
    rw [← smul_add, add_add_add_comm, ← star_add, h', ← two_smul ℂ (A + B), smul_smul]
    norm_num

/-- The splitting `H = A + B` is unique up to the center: two splittings differ there. -/
theorem sub_mem_center_of_add_eq {D : Alg n} {A A' B B' : Matrix n n ℂ} (hA : A ∈ D)
    (hA' : A' ∈ D) (hB : B ∈ commutant D) (hB' : B' ∈ commutant D) (h : A + B = A' + B') :
    A - A' ∈ center D :=
  ⟨sub_mem hA hA', by
    rw [show A - A' = B' - B by rw [sub_eq_sub_iff_add_eq_add, h, add_comm]]
    exact sub_mem hB' hB⟩

/-- The conserved part of `D` under `H`: the elements of `D` commuting with `H`. -/
def conserved (D : Alg n) (H : Matrix n n ℂ) : Alg n :=
  D ⊓ StarSubalgebra.centralizer ℂ {H}

theorem mem_conserved {D : Alg n} {H X : Matrix n n ℂ} (hH : H.IsHermitian) :
    X ∈ conserved D H ↔ X ∈ D ∧ H * X = X * H := by
  have : star H = H := hH
  simp [conserved, StarSubalgebra.mem_centralizer_iff, this]

theorem conserved_le (D : Alg n) (H : Matrix n n ℂ) : conserved D H ≤ D := inf_le_left

/-- With `H = A + B`, `A ∈ D`, `B ∈ D'`, an element of `D` is conserved exactly when it commutes
with `A`. -/
theorem mem_conserved_iff_of_eq_add {D : Alg n} {H A B X : Matrix n n ℂ} (hH : H.IsHermitian)
    (hB : B ∈ commutant D) (hHAB : H = A + B) :
    X ∈ conserved D H ↔ X ∈ D ∧ A * X = X * A := by
  rw [mem_conserved hH]
  refine and_congr_right fun hX => ?_
  have : B * X = X * B := (mem_commutant.1 hB X hX).symm
  rw [hHAB, Matrix.add_mul, Matrix.mul_add, this, add_left_inj]

/-- The whole of `D` is conserved exactly when `H` commutes with `D`. -/
theorem conserved_eq_self_iff {D : Alg n} {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    conserved D H = D ↔ H ∈ commutant D := by
  rw [mem_commutant]
  refine ⟨fun h X hX => ((mem_conserved hH).1 (h.symm ▸ hX : X ∈ conserved D H)).2.symm,
    fun h => le_antisymm (conserved_le D H) fun X hX => (mem_conserved hH).2 ⟨hX, (h X hX).symm⟩⟩

/-- With `H = A + B`, `A ∈ D`, `B ∈ D'`: `H ∈ D'` exactly when `A` is central. -/
theorem mem_commutant_iff_mem_center {D : Alg n} {H A B : Matrix n n ℂ} (hA : A ∈ D)
    (hB : B ∈ commutant D) (hHAB : H = A + B) : H ∈ commutant D ↔ A ∈ center D := by
  refine ⟨fun h => ⟨hA, ?_⟩, fun h => hHAB ▸ add_mem h.2 hB⟩
  rw [show A = H - B by rw [hHAB, add_sub_cancel_right]]
  exact sub_mem h hB

/-- If `D` contains every star subalgebra of `R` with `[H, E] ⊆ E`, every element of `R`
commuting with `H` lies in `D`. -/
theorem mem_of_commute_of_maximal {R D : Alg n} {H X : Matrix n n ℂ} (hH : H.IsHermitian)
    (hmax : ∀ E : Alg n, E ≤ R → CommutatorInvariant H E → E ≤ D) (hX : X ∈ R)
    (hXH : H * X = X * H) : X ∈ D :=
  hmax (conserved R H) (conserved_le R H)
    (fun Y hY => by rw [((mem_conserved hH).1 hY).2, sub_self]; exact zero_mem _)
    ((mem_conserved hH).2 ⟨hX, hXH⟩)

section NormalForm

variable {D : Alg n} (nf : SpatialNormalForm D)

theorem oneKron_mul {J : Type} [Fintype J] [DecidableEq J] {m d : J → ℕ}
    (Y Y' : ∀ j, Matrix (Fin (d j)) (Fin (d j)) ℂ) :
    oneKron m d Y * oneKron m d Y' = oneKron m d (Y * Y') := by
  rw [oneKron, oneKron, oneKron, ← blockDiagonal'_mul]
  congr 1
  funext j
  rw [← mul_kronecker_mul, Matrix.one_mul]
  rfl

/-- **The conserved part in normal form.** With `H = A + B`, `A ∈ D`, `B ∈ D'` and
`V A V* = ⨁ⱼ 1 ⊗ aⱼ`, the conserved elements are `V* (⨁ⱼ 1 ⊗ Yⱼ) V` with each `Yⱼ` in the
commutant of `aⱼ`: `V (conserved D H) V* = ⨁ⱼ 1 ⊗ {aⱼ}'`. -/
theorem SpatialNormalForm.mem_conserved_iff {H A B X : Matrix n n ℂ} (hH : H.IsHermitian)
    (hB : B ∈ commutant D) (hHAB : H = A + B) (a : ∀ j, Matrix (Fin (nf.d j)) (Fin (nf.d j)) ℂ)
    (ha : nf.V * A * nf.Vᴴ = oneKron nf.m nf.d a) :
    X ∈ conserved D H ↔
      ∃ Y, nf.V * X * nf.Vᴴ = oneKron nf.m nf.d Y ∧ ∀ j, a j * Y j = Y j * a j := by
  have h₁ := nf.star_mul_self
  rw [mem_conserved_iff_of_eq_add hH hB hHAB]
  constructor
  · rintro ⟨hX, hAX⟩
    obtain ⟨Y, hY⟩ := mem_blockDiagonal_oneKronecker.1 (conj_mem_of_image_eq nf.algebra_eq hX)
    refine ⟨Y, hY.symm, ?_⟩
    have := congrArg (fun M => nf.V * M * nf.Vᴴ) hAX
    simp only [conj_mul h₁, ha, ← hY, oneKron_mul] at this
    exact congrFun (oneKronLin_injective nf.m_pos this)
  · rintro ⟨Y, hY, hYa⟩
    refine ⟨?_, conj_injective h₁ ?_⟩
    · have := conj_symm_mem_of_image_eq h₁ nf.algebra_eq
        (mem_blockDiagonal_oneKronecker.2 ⟨Y, rfl⟩)
      rwa [← hY, conj_symm_conj h₁] at this
    · simp only [conj_mul h₁, ha, hY, oneKron_mul]
      exact congrArg _ (funext hYa)

/-- In normal form, `A ∈ D` is central exactly when every block `aⱼ` is a scalar. -/
theorem SpatialNormalForm.mem_center_iff_scalar {A : Matrix n n ℂ}
    (a : ∀ j, Matrix (Fin (nf.d j)) (Fin (nf.d j)) ℂ)
    (ha : nf.V * A * nf.Vᴴ = oneKron nf.m nf.d a) :
    A ∈ center D ↔ ∀ j, ∃ c : ℂ, a j = c • 1 := by
  rw [nf.mem_center_iff, ha]
  constructor
  · rintro ⟨c, hc⟩ j
    rw [blockScalar_eq_oneKron] at hc
    have hc' : (fun j => c j • (1 : Matrix (Fin (nf.d j)) (Fin (nf.d j)) ℂ)) = a :=
      oneKronLin_injective nf.m_pos hc
    exact ⟨c j, (congrFun hc' j).symm⟩
  · intro h
    choose c hc using h
    exact ⟨c, by rw [blockScalar_eq_oneKron]; exact congrArg _ (funext fun j => (hc j).symm)⟩

/-- **The whole algebra is conserved exactly when every block of `A` is a scalar.** -/
theorem SpatialNormalForm.conserved_eq_self_iff {H A B : Matrix n n ℂ} (hH : H.IsHermitian)
    (hA : A ∈ D) (hB : B ∈ commutant D) (hHAB : H = A + B)
    (a : ∀ j, Matrix (Fin (nf.d j)) (Fin (nf.d j)) ℂ)
    (ha : nf.V * A * nf.Vᴴ = oneKron nf.m nf.d a) :
    conserved D H = D ↔ ∀ j, ∃ c : ℂ, a j = c • 1 := by
  rw [Merismos.conserved_eq_self_iff hH, mem_commutant_iff_mem_center hA hB hHAB,
    nf.mem_center_iff_scalar a ha]

end NormalForm

end Merismos
