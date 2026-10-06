import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Block coordinates

The coordinate side of the spatial normal form, on the block index `Σ j, Fin (m j) × Fin (d j)`.
`blockDiagonal S` is the set of block-diagonal matrices whose `j`-th block lies in `S j`;
`oneKronecker m d = {1_m ⊗ Y}` and `kroneckerOne m d = {Z ⊗ 1_d}`. The two block algebras
commute, their intersection consists of the independent scalars on the sectors, and each is the
image of an injective linear map, which gives their dimensions.
-/

namespace Merismos

open Matrix Module

open scoped Kronecker

/-- `1_m ⊗ M_d(ℂ)` on `Fin m × Fin d`. -/
def oneKronecker (m d : ℕ) : Set (Matrix (Fin m × Fin d) (Fin m × Fin d) ℂ) :=
  Set.range fun Y : Matrix (Fin d) (Fin d) ℂ => (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ Y

/-- `M_m(ℂ) ⊗ 1_d` on `Fin m × Fin d`. -/
def kroneckerOne (m d : ℕ) : Set (Matrix (Fin m × Fin d) (Fin m × Fin d) ℂ) :=
  Set.range fun Z : Matrix (Fin m) (Fin m) ℂ => Z ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)

section Block

variable {J : Type} [DecidableEq J] {ι : J → Type} [∀ j, DecidableEq (ι j)]

/-- Block-diagonal matrices whose `j`-th block lies in `S j`, chosen independently. -/
def blockDiagonal (S : ∀ j, Set (Matrix (ι j) (ι j) ℂ)) :
    Set (Matrix (Σ j, ι j) (Σ j, ι j) ℂ) :=
  {X | ∃ M : ∀ j, Matrix (ι j) (ι j) ℂ, (∀ j, M j ∈ S j) ∧ blockDiagonal' M = X}

/-- The block-diagonal matrix that is the scalar `c j` on block `j`. -/
def blockScalar (c : J → ℂ) : Matrix (Σ j, ι j) (Σ j, ι j) ℂ :=
  blockDiagonal' fun j => c j • (1 : Matrix (ι j) (ι j) ℂ)

/-- The indicator of the `j`-th summand. -/
def blockIndicator (j : J) : Matrix (Σ j, ι j) (Σ j, ι j) ℂ :=
  blockScalar (Pi.single j 1)

theorem blockScalar_eq_diagonal (c : J → ℂ) :
    (blockScalar c : Matrix (Σ j, ι j) (Σ j, ι j) ℂ) = diagonal fun k => c k.1 := by
  simp only [blockScalar, smul_one_eq_diagonal, blockDiagonal'_diagonal]

theorem blockScalar_apply (c : J → ℂ) (k l : Σ j, ι j) :
    (blockScalar c : Matrix (Σ j, ι j) (Σ j, ι j) ℂ) k l = if k = l then c k.1 else 0 := by
  rw [blockScalar_eq_diagonal, diagonal_apply]

theorem star_blockScalar (c : J → ℂ) :
    star (blockScalar c : Matrix (Σ j, ι j) (Σ j, ι j) ℂ) = blockScalar (star c) := by
  simp only [blockScalar_eq_diagonal, star_eq_conjTranspose, diagonal_conjTranspose,
    Pi.star_apply]
  rfl

theorem blockScalar_injective [∀ j, Nonempty (ι j)] :
    Function.Injective (blockScalar : (J → ℂ) → Matrix (Σ j, ι j) (Σ j, ι j) ℂ) := by
  intro c c' h
  funext j
  obtain ⟨x⟩ := ‹∀ j, Nonempty (ι j)› j
  have := congrFun (congrFun h ⟨j, x⟩) ⟨j, x⟩
  simpa [blockScalar_apply] using this

theorem blockIndicator_injective [∀ j, Nonempty (ι j)] :
    Function.Injective (blockIndicator : J → Matrix (Σ j, ι j) (Σ j, ι j) ℂ) := by
  intro j j' h
  have := congrFun (blockScalar_injective h) j
  by_contra hne
  simp [hne] at this

theorem star_blockIndicator (j : J) :
    star (blockIndicator j : Matrix (Σ j, ι j) (Σ j, ι j) ℂ) = blockIndicator j := by
  rw [blockIndicator, star_blockScalar]
  congr 1
  funext j'
  by_cases h : j' = j <;> simp [h]

theorem blockIndicator_ne_zero [∀ j, Nonempty (ι j)] (j : J) :
    (blockIndicator j : Matrix (Σ j, ι j) (Σ j, ι j) ℂ) ≠ 0 := by
  intro h
  obtain ⟨x⟩ := ‹∀ j, Nonempty (ι j)› j
  have := congrFun (congrFun h ⟨j, x⟩) ⟨j, x⟩
  simp [blockIndicator, blockScalar_apply] at this

variable [Fintype J] [∀ j, Fintype (ι j)]

theorem blockScalar_mul (c c' : J → ℂ) :
    (blockScalar c : Matrix (Σ j, ι j) (Σ j, ι j) ℂ) * blockScalar c' = blockScalar (c * c') := by
  simp only [blockScalar_eq_diagonal, diagonal_mul_diagonal, Pi.mul_apply]

theorem blockScalar_mul_blockDiagonal' (c : J → ℂ) (M : ∀ j, Matrix (ι j) (ι j) ℂ) :
    blockScalar c * blockDiagonal' M = blockDiagonal' fun j => c j • M j := by
  rw [blockScalar, ← blockDiagonal'_mul]
  simp only [smul_mul_assoc, one_mul]

theorem blockDiagonal'_mul_blockScalar (c : J → ℂ) (M : ∀ j, Matrix (ι j) (ι j) ℂ) :
    blockDiagonal' M * blockScalar c = blockDiagonal' fun j => c j • M j := by
  rw [blockScalar, ← blockDiagonal'_mul]
  simp only [mul_smul_comm, mul_one]

theorem isIdempotentElem_blockIndicator (j : J) :
    IsIdempotentElem (blockIndicator j : Matrix (Σ j, ι j) (Σ j, ι j) ℂ) := by
  rw [IsIdempotentElem, blockIndicator, blockScalar_mul]
  congr 1
  funext j'
  by_cases h : j' = j <;> simp [h]

theorem rank_blockIndicator (j : J) :
    (blockIndicator j : Matrix (Σ j, ι j) (Σ j, ι j) ℂ).rank = Fintype.card (ι j) := by
  classical
  rw [blockIndicator, blockScalar_eq_diagonal, rank_diagonal]
  have : {k : Σ j, ι j // (Pi.single j (1 : ℂ) : J → ℂ) k.1 ≠ 0} ≃ {k : Σ j, ι j // k.1 = j} :=
    Equiv.subtypeEquivRight fun k => by by_cases h : k.1 = j <;> simp [h]
  rw [Fintype.card_congr (this.trans (Equiv.sigmaSubtype j))]

end Block

section Kronecker

variable {J : Type} [DecidableEq J] (m d : J → ℕ)

/-- The block algebra `⨁ⱼ 1_{m j} ⊗ M_{d j}`, as a function of its blocks. -/
def oneKron (Y : ∀ j, Matrix (Fin (d j)) (Fin (d j)) ℂ) :
    Matrix (Σ j, Fin (m j) × Fin (d j)) (Σ j, Fin (m j) × Fin (d j)) ℂ :=
  blockDiagonal' fun j => (1 : Matrix (Fin (m j)) (Fin (m j)) ℂ) ⊗ₖ Y j

/-- The block algebra `⨁ⱼ M_{m j} ⊗ 1_{d j}`, as a function of its blocks. -/
def kronOne (Z : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℂ) :
    Matrix (Σ j, Fin (m j) × Fin (d j)) (Σ j, Fin (m j) × Fin (d j)) ℂ :=
  blockDiagonal' fun j => Z j ⊗ₖ (1 : Matrix (Fin (d j)) (Fin (d j)) ℂ)

variable {m d}

theorem mem_blockDiagonal_oneKronecker {X : Matrix (Σ j, Fin (m j) × Fin (d j))
    (Σ j, Fin (m j) × Fin (d j)) ℂ} :
    X ∈ blockDiagonal (fun j => oneKronecker (m j) (d j)) ↔ ∃ Y, oneKron m d Y = X := by
  constructor
  · rintro ⟨M, hM, rfl⟩
    choose Y hY using hM
    exact ⟨Y, congrArg blockDiagonal' (funext hY)⟩
  · rintro ⟨Y, rfl⟩
    exact ⟨_, fun j => ⟨Y j, rfl⟩, rfl⟩

theorem mem_blockDiagonal_kroneckerOne {X : Matrix (Σ j, Fin (m j) × Fin (d j))
    (Σ j, Fin (m j) × Fin (d j)) ℂ} :
    X ∈ blockDiagonal (fun j => kroneckerOne (m j) (d j)) ↔ ∃ Z, kronOne m d Z = X := by
  constructor
  · rintro ⟨M, hM, rfl⟩
    choose Z hZ using hM
    exact ⟨Z, congrArg blockDiagonal' (funext hZ)⟩
  · rintro ⟨Z, rfl⟩
    exact ⟨_, fun j => ⟨Z j, rfl⟩, rfl⟩

theorem oneKron_mul_kronOne [Fintype J] (Y : ∀ j, Matrix (Fin (d j)) (Fin (d j)) ℂ)
    (Z : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℂ) :
    oneKron m d Y * kronOne m d Z = kronOne m d Z * oneKron m d Y := by
  rw [oneKron, kronOne, ← blockDiagonal'_mul, ← blockDiagonal'_mul]
  congr 1
  funext j
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, one_mul, mul_one]

/-- The two block algebras commute. -/
theorem commute_of_mem_blockDiagonal [Fintype J] {X X' : Matrix (Σ j, Fin (m j) × Fin (d j))
    (Σ j, Fin (m j) × Fin (d j)) ℂ} (hX : X ∈ blockDiagonal (fun j => oneKronecker (m j) (d j)))
    (hX' : X' ∈ blockDiagonal (fun j => kroneckerOne (m j) (d j))) : X * X' = X' * X := by
  obtain ⟨Y, rfl⟩ := mem_blockDiagonal_oneKronecker.1 hX
  obtain ⟨Z, rfl⟩ := mem_blockDiagonal_kroneckerOne.1 hX'
  exact oneKron_mul_kronOne Y Z

theorem blockScalar_eq_oneKron (c : J → ℂ) :
    (blockScalar c : Matrix (Σ j, Fin (m j) × Fin (d j)) (Σ j, Fin (m j) × Fin (d j)) ℂ) =
      oneKron m d fun j => c j • 1 := by
  simp only [blockScalar, oneKron, kronecker_smul, one_kronecker_one]

theorem blockScalar_eq_kronOne (c : J → ℂ) :
    (blockScalar c : Matrix (Σ j, Fin (m j) × Fin (d j)) (Σ j, Fin (m j) × Fin (d j)) ℂ) =
      kronOne m d fun j => c j • 1 := by
  simp only [blockScalar, kronOne, smul_kronecker, one_kronecker_one]

theorem blockScalar_mem_oneKronecker (c : J → ℂ) :
    (blockScalar c : Matrix (Σ j, Fin (m j) × Fin (d j)) (Σ j, Fin (m j) × Fin (d j)) ℂ) ∈
      blockDiagonal (fun j => oneKronecker (m j) (d j)) :=
  mem_blockDiagonal_oneKronecker.2 ⟨_, (blockScalar_eq_oneKron c).symm⟩

theorem blockScalar_mem_kroneckerOne (c : J → ℂ) :
    (blockScalar c : Matrix (Σ j, Fin (m j) × Fin (d j)) (Σ j, Fin (m j) × Fin (d j)) ℂ) ∈
      blockDiagonal (fun j => kroneckerOne (m j) (d j)) :=
  mem_blockDiagonal_kroneckerOne.2 ⟨_, (blockScalar_eq_kronOne c).symm⟩

/-- The intersection of the two block algebras is the independent scalars on the sectors. -/
theorem exists_blockScalar_of_mem (hm : ∀ j, 0 < m j) {X : Matrix (Σ j, Fin (m j) × Fin (d j))
    (Σ j, Fin (m j) × Fin (d j)) ℂ} (hX : X ∈ blockDiagonal (fun j => oneKronecker (m j) (d j)))
    (hX' : X ∈ blockDiagonal (fun j => kroneckerOne (m j) (d j))) : ∃ c, blockScalar c = X := by
  obtain ⟨Y, rfl⟩ := mem_blockDiagonal_oneKronecker.1 hX
  obtain ⟨Z, hZ⟩ := mem_blockDiagonal_kroneckerOne.1 hX'
  have hYZ : ∀ j, (1 : Matrix (Fin (m j)) (Fin (m j)) ℂ) ⊗ₖ Y j = Z j ⊗ₖ 1 := fun j =>
    congrFun (blockDiagonal'_injective hZ) j |>.symm
  refine ⟨fun j => Z j ⟨0, hm j⟩ ⟨0, hm j⟩, ?_⟩
  rw [blockScalar_eq_oneKron]
  congr 1
  funext j
  have hY : ∀ r r', Y j r r' = Z j ⟨0, hm j⟩ ⟨0, hm j⟩ * (1 : Matrix (Fin (d j)) _ ℂ) r r' :=
    fun r r' => by
      have := congrFun (congrFun (hYZ j) (⟨0, hm j⟩, r)) (⟨0, hm j⟩, r')
      simpa [kronecker_apply] using this
  ext r r'
  rw [hY, Matrix.smul_apply, smul_eq_mul]

theorem blockScalar_mul_oneKron_mul_blockScalar [Fintype J] (c : J → ℂ) (Y : ∀ j, Matrix (Fin (d j)) _ ℂ) :
    blockScalar c * oneKron m d Y * blockScalar c = oneKron m d fun j => (c j * c j) • Y j := by
  rw [oneKron, blockScalar_mul_blockDiagonal', blockDiagonal'_mul_blockScalar, oneKron]
  congr 1
  funext j
  rw [smul_smul, kronecker_smul]

variable (m d)

/-- `Y ↦ ⨁ⱼ 1 ⊗ Y j` as a linear map. -/
def oneKronLin :
    (∀ j, Matrix (Fin (d j)) (Fin (d j)) ℂ) →ₗ[ℂ]
      Matrix (Σ j, Fin (m j) × Fin (d j)) (Σ j, Fin (m j) × Fin (d j)) ℂ where
  toFun := oneKron m d
  map_add' Y Y' := by
    rw [oneKron, oneKron, oneKron, ← blockDiagonal'_add]
    congr 1; funext j; exact kronecker_add _ _ _
  map_smul' c Y := by
    rw [oneKron, oneKron, RingHom.id_apply, ← blockDiagonal'_smul]
    congr 1; funext j; exact kronecker_smul c (1 : Matrix (Fin (m j)) (Fin (m j)) ℂ) (Y j)

/-- `Z ↦ ⨁ⱼ Z j ⊗ 1` as a linear map. -/
def kronOneLin :
    (∀ j, Matrix (Fin (m j)) (Fin (m j)) ℂ) →ₗ[ℂ]
      Matrix (Σ j, Fin (m j) × Fin (d j)) (Σ j, Fin (m j) × Fin (d j)) ℂ where
  toFun := kronOne m d
  map_add' Z Z' := by
    rw [kronOne, kronOne, kronOne, ← blockDiagonal'_add]
    congr 1; funext j; exact add_kronecker _ _ _
  map_smul' c Z := by
    rw [kronOne, kronOne, RingHom.id_apply, ← blockDiagonal'_smul]
    congr 1; funext j; exact smul_kronecker c (Z j) (1 : Matrix (Fin (d j)) (Fin (d j)) ℂ)

/-- `c ↦ ⨁ⱼ c j • 1` as a linear map. -/
def blockScalarLin :
    (J → ℂ) →ₗ[ℂ] Matrix (Σ j, Fin (m j) × Fin (d j)) (Σ j, Fin (m j) × Fin (d j)) ℂ where
  toFun := blockScalar
  map_add' c c' := by simp only [blockScalar_eq_diagonal, Pi.add_apply, diagonal_add]
  map_smul' a c := by
    simp only [blockScalar_eq_diagonal, RingHom.id_apply]
    exact diagonal_smul a _

variable {m d}

theorem oneKronLin_injective (hm : ∀ j, 0 < m j) : Function.Injective (oneKronLin m d) := by
  intro Y Y' h
  funext j
  ext r r'
  have := congrFun (congrFun h ⟨j, ⟨0, hm j⟩, r⟩) ⟨j, ⟨0, hm j⟩, r'⟩
  simpa [oneKronLin, oneKron, kronecker_apply] using this

theorem kronOneLin_injective (hd : ∀ j, 0 < d j) : Function.Injective (kronOneLin m d) := by
  intro Z Z' h
  funext j
  ext a a'
  have := congrFun (congrFun h ⟨j, a, ⟨0, hd j⟩⟩) ⟨j, a', ⟨0, hd j⟩⟩
  simpa [kronOneLin, kronOne, kronecker_apply] using this

theorem blockScalarLin_injective (hm : ∀ j, 0 < m j) (hd : ∀ j, 0 < d j) :
    Function.Injective (blockScalarLin m d) := by
  have : ∀ j, Nonempty (Fin (m j) × Fin (d j)) := fun j => ⟨(⟨0, hm j⟩, ⟨0, hd j⟩)⟩
  exact blockScalar_injective

omit [DecidableEq J] in
theorem finrank_pi_matrix [Fintype J] (k : J → ℕ) :
    finrank ℂ (∀ j, Matrix (Fin (k j)) (Fin (k j)) ℂ) = ∑ j, k j ^ 2 := by
  rw [Module.finrank_pi_fintype]
  congr 1
  funext j
  rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, sq]

end Kronecker

end Merismos
