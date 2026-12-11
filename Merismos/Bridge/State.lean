module

public import Anamnesis.Transport.Unitary

/-!
# States on observable algebras

A state on a complex star algebra is a complex-linear functional with `ω 1 = 1` that is
nonnegative, in the complex order, on every `X* X`: the value has zero imaginary part and
nonnegative real part. Restriction is precomposition with a star-algebra map
(`State.comap`), and in particular with the inclusion of an embedded algebra.

On a full matrix algebra the trace pairing is nondegenerate, so states are exactly densities:
`State.densityEquiv : State (Matrix k k ℂ) ≃ Anamnesis.Density k`, with
`ω X = Tr (ρ X)` (`State.apply_eq_trace`). Positivity of `ω` gives `ω (X*) = conj (ω X)` by
polarization (`State.apply_star`), which makes the representative Hermitian.
-/

@[expose] public section

namespace Merismos

open Matrix ComplexConjugate

open scoped ComplexOrder Kronecker

/-- A state: a complex-linear unital functional, nonnegative on every `X* X`. -/
structure State (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] where
  /-- The underlying linear functional. -/
  toFun : A →ₗ[ℂ] ℂ
  map_one : toFun 1 = 1
  nonneg : ∀ X : A, 0 ≤ toFun (star X * X)

namespace State

variable {A B C : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [Ring B] [StarRing B] [Algebra ℂ B]
  [Ring C] [StarRing C] [Algebra ℂ C]

instance : CoeFun (State A) fun _ => A → ℂ := ⟨fun ω => ω.toFun⟩

theorem coe_toFun (ω : State A) (X : A) : ω.toFun X = ω X := rfl

@[ext]
theorem ext {ω ω' : State A} (h : ∀ X, ω X = ω' X) : ω = ω' := by
  cases ω
  cases ω'
  congr
  exact LinearMap.ext h

theorem map_one' (ω : State A) : ω 1 = 1 := ω.map_one

/-- `ω (X* X)` is real and nonnegative. -/
theorem nonneg' (ω : State A) (X : A) : 0 ≤ (ω (star X * X)).re ∧ (ω (star X * X)).im = 0 := by
  have h := Complex.nonneg_iff.1 (ω.nonneg X)
  exact ⟨h.1, h.2.symm⟩

/-- **Polarization.** A state is star-preserving: `ω (X*) = conj (ω X)`. -/
theorem apply_star [StarModule ℂ A] (ω : State A) (X : A) : ω (star X) = conj (ω X) := by
  have h1 := (ω.nonneg' (1 + X)).2
  have h2 := (ω.nonneg' (1 + Complex.I • X)).2
  have hX := (ω.nonneg' X).2
  have e1 : star (1 + X) * (1 + X) = 1 + X + star X + star X * X := by
    simp only [star_add, star_one, add_mul, mul_add, one_mul, mul_one]
    abel
  have e2 : star (1 + Complex.I • X) * (1 + Complex.I • X) =
      1 + Complex.I • X - Complex.I • star X + star X * X := by
    simp only [star_add, star_one, star_smul, Complex.star_def, Complex.conj_I, add_mul, mul_add,
      one_mul, mul_one, neg_smul, neg_mul, smul_mul_smul_comm, Complex.I_mul_I]
    module
  rw [e1] at h1
  rw [e2] at h2
  simp only [map_add, map_sub, map_smul, ω.map_one, smul_eq_mul, Complex.add_im,
    Complex.sub_im, Complex.mul_im, Complex.one_im, Complex.I_re, Complex.I_im] at h1 h2 hX
  apply Complex.ext
  · simp only [Complex.conj_re]
    simp only [zero_mul, one_mul, zero_add] at h2
    linarith
  · simp only [Complex.conj_im]
    linarith

/-- Precomposition with a star-algebra map. -/
def comap (f : A →⋆ₐ[ℂ] B) (ω : State B) : State A where
  toFun := ω.toFun ∘ₗ f.toAlgHom.toLinearMap
  map_one := by simp [ω.map_one]
  nonneg X := by
    have := ω.nonneg (f X)
    rw [← map_star, ← map_mul] at this
    exact this

@[simp]
theorem comap_apply (f : A →⋆ₐ[ℂ] B) (ω : State B) (X : A) : ω.comap f X = ω (f X) := rfl

theorem comap_comap (f : A →⋆ₐ[ℂ] B) (g : B →⋆ₐ[ℂ] C) (ω : State C) :
    (ω.comap g).comap f = ω.comap (g.comp f) := rfl

theorem comap_id (ω : State A) : ω.comap (StarAlgHom.id ℂ A) = ω := rfl

/-- States are transported contravariantly along a star-algebra equivalence. -/
def congr (e : A ≃⋆ₐ[ℂ] B) : State B ≃ State A where
  toFun := comap e.toStarAlgHom
  invFun := comap e.symm.toStarAlgHom
  left_inv ω := ext fun X => by simp
  right_inv ω := ext fun X => by simp

@[simp]
theorem congr_apply (e : A ≃⋆ₐ[ℂ] B) (ω : State B) (X : A) : congr e ω X = ω (e X) := rfl

end State

section Matrix

variable {k : Type} [Fintype k] [DecidableEq k]

namespace State

/-- The state `X ↦ Tr (ρ X)` of a density, with ordinary trace. -/
def ofDensity (ρ : Anamnesis.Density k) : State (Matrix k k ℂ) where
  toFun := (Matrix.traceLinearMap k ℂ ℂ) ∘ₗ LinearMap.mulLeft ℂ ρ.val
  map_one := by simp [ρ.trace_eq_one]
  nonneg X := by
    change 0 ≤ (ρ.val * (star X * X)).trace
    rw [star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    exact (ρ.posSemidef.mul_mul_conjTranspose_same X).trace_nonneg

@[simp]
theorem ofDensity_apply (ρ : Anamnesis.Density k) (X : Matrix k k ℂ) :
    ofDensity ρ X = (ρ.val * X).trace := rfl

/-- The representative matrix `ρ i j = ω (E_ji)`. -/
def densityMatrix (ω : State (Matrix k k ℂ)) : Matrix k k ℂ :=
  Matrix.of fun i j => ω (single j i 1)

/-- The trace formula `ω X = Tr (ρ X)`. -/
theorem apply_eq_trace (ω : State (Matrix k k ℂ)) (X : Matrix k k ℂ) :
    ω X = (ω.densityMatrix * X).trace := by
  have hX : X = ∑ i, ∑ j, X i j • single i j (1 : ℂ) := by
    conv_lhs => rw [matrix_eq_sum_single X]
    simp only [smul_single, smul_eq_mul, mul_one]
  rw [hX]
  simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
    Matrix.trace_smul, Anamnesis.trace_mul_single]
  rfl

theorem nonempty_of_state (ω : State (Matrix k k ℂ)) : Nonempty k := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 := ω.map_one'
  rw [Subsingleton.elim (1 : Matrix k k ℂ) 0, ← coe_toFun, map_zero] at h1
  exact zero_ne_one h1

theorem densityMatrix_posSemidef (ω : State (Matrix k k ℂ)) : ω.densityMatrix.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    simp only [conjTranspose_apply, densityMatrix, of_apply]
    have h := ω.apply_star (single i j (1 : ℂ))
    rw [star_eq_conjTranspose, conjTranspose_single, star_one] at h
    rw [coe_toFun, coe_toFun, h]
    rfl
  · obtain ⟨i₀⟩ := ω.nonempty_of_state
    set Y : Matrix k k ℂ := vecMulVec (Pi.single i₀ 1) (star x)
    have hY : star Y * Y = vecMulVec x (star x) := by
      ext i j
      simp [Y, star_eq_conjTranspose, Matrix.mul_apply, vecMulVec_apply, Pi.single_apply]
    have h := ω.nonneg Y
    rw [hY, apply_eq_trace] at h
    convert h using 1
    simp only [dotProduct, mulVec, Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply,
      Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

/-- The unique density representing a state on a full matrix algebra. -/
def density (ω : State (Matrix k k ℂ)) : Anamnesis.Density k where
  val := ω.densityMatrix
  posSemidef := ω.densityMatrix_posSemidef
  trace_eq_one := by rw [← Matrix.mul_one ω.densityMatrix, ← apply_eq_trace, ω.map_one']

theorem density_val (ω : State (Matrix k k ℂ)) : ω.density.val = ω.densityMatrix := rfl

theorem apply_eq_trace_density (ω : State (Matrix k k ℂ)) (X : Matrix k k ℂ) :
    ω X = (ω.density.val * X).trace :=
  apply_eq_trace ω X

/-- Uniqueness: a density with the trace formula is the representative. -/
theorem density_eq_of_trace (ω : State (Matrix k k ℂ)) (ρ : Anamnesis.Density k)
    (h : ∀ X, ω X = (ρ.val * X).trace) : ω.density = ρ :=
  Anamnesis.Density.ext (Anamnesis.eq_of_trace_mul_eq fun X => by
    rw [← apply_eq_trace_density, h])

/-- **States on a full matrix algebra are densities**, through the ordinary trace pairing. -/
def densityEquiv : State (Matrix k k ℂ) ≃ Anamnesis.Density k where
  toFun := density
  invFun := ofDensity
  left_inv ω := ext fun X => by rw [ofDensity_apply, ← apply_eq_trace_density]
  right_inv ρ := density_eq_of_trace _ ρ fun _ => rfl

theorem densityEquiv_apply (ω : State (Matrix k k ℂ)) : densityEquiv ω = ω.density := rfl

theorem densityEquiv_symm_apply (ρ : Anamnesis.Density k) :
    densityEquiv.symm ρ = ofDensity ρ := rfl

end State

/-! ### Normalization -/

/-- The ambient extension `(1_m / m) ⊗ σ` of a local density `σ`. -/
noncomputable def uniformExtension (m : Type) [Fintype m] [DecidableEq m] [Nonempty m]
    (σ : Anamnesis.Density k) : Anamnesis.Density (m × k) where
  val := (Anamnesis.Density.uniform m).val ⊗ₖ σ.val
  posSemidef := (Anamnesis.Density.uniform m).posSemidef.kronecker σ.posSemidef
  trace_eq_one := by
    rw [trace_kronecker, (Anamnesis.Density.uniform m).trace_eq_one, σ.trace_eq_one, mul_one]

/-- Under `X ↦ 1_m ⊗ X`, the ambient extension `(1_m / m) ⊗ σ` represents the local state of
`σ`. -/
theorem trace_uniformExtension_mul (m : Type) [Fintype m] [DecidableEq m] [Nonempty m]
    (σ : Anamnesis.Density k) (X : Matrix k k ℂ) :
    ((uniformExtension m σ).val * ((1 : Matrix m m ℂ) ⊗ₖ X)).trace = (σ.val * X).trace := by
  rw [uniformExtension, ← mul_kronecker_mul, trace_kronecker, Matrix.mul_one,
    (Anamnesis.Density.uniform m).trace_eq_one, one_mul]

/-- The unnormalized extension `1_m ⊗ σ` would multiply the state by `m`: on the identity
observable it gives `m`, not `1`. -/
theorem trace_one_kronecker_density (m : Type) [Fintype m] [DecidableEq m]
    (σ : Anamnesis.Density k) :
    (((1 : Matrix m m ℂ) ⊗ₖ σ.val) * ((1 : Matrix m m ℂ) ⊗ₖ (1 : Matrix k k ℂ))).trace =
      Fintype.card m := by
  rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, trace_kronecker, trace_one,
    σ.trace_eq_one, mul_one]

end Matrix

end Merismos
