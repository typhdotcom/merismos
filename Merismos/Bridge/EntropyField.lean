module

public import Descent.Geometry.Chambers
public import Descent.Realization.Envelope
public import Descent.Realization.Realizable
public import Merismos.Algebra.Inner
public import Merismos.Bridge.Closing

/-!
# Entropy as a defect field

A state on an embedded algebra isomorphic to a full matrix algebra has an entropy: the von Neumann
entropy of its density representative along any star isomorphism `M_k ≃ D`
(`State.entropy_eq`). Two such isomorphisms differ by a star isomorphism `M_k ≃ M_k'`, which is
conjugation by a rectangular unitary (`exists_unitaryMap_of_starAlgHom`), so the value does not
depend on the choice.

For a labelled family `a` and an ambient density `ρ`, `entropyField a ρ` is the context field on
`Set I` sending a set of labels `S` to the entropy of `ρ` restricted to the grouped member
`a(S)`. Its Descent defect at `S, T` is `S(a(S)) + S(a(T)) - S(a(S ∩ T)) - S(a(S ∪ T))`.

For three pairwise disjoint label sets `A, B, C` covering the labels of a complete family, the
grouped family `(a(A), a(B), a(C))` is complete, and the defect at `A ∪ B, B ∪ C` is its
conditional mutual information (`defect_entropyField_eq_cmiFor`). Its zero locus is exactly the
operational Markov states, equivalently the states that recovery from their own observation
datum returns (`markovFor_iff_recoverFor_compareObs`).

Every grouping `a(U)` is a full matrix algebra `M_k`, and the members labelled in `U` pull back
to a complete family on `M_k` with the same entropies (`IsComplete.exists_marginal`). Applied to
`S \ T, S ∩ T, T \ S` inside `S ∪ T`, strong subadditivity gives a nonnegative defect on every
pair: the field lies in Descent's `Submodular` chamber (`submodular_entropyField`).

A field that decreases along some `s ≤ t` is not the log-partition of a finite Gibbs realization
and not the logarithm of a positive monotone valuation (`not_realizable_of_lt`,
`not_logField_of_lt`); control 5 shows the entropy field does decrease.
-/

@[expose] public section

namespace Merismos

open Matrix Anamnesis Descent

variable {n : Type} [Fintype n] [DecidableEq n]

/-! ### Entropy of a state on a full matrix algebra -/

section FullEntropy

variable {k k' : Type} [Fintype k] [DecidableEq k] [Fintype k'] [DecidableEq k']

/-- A star isomorphism of full matrix algebras is spatial: `φ X = Fᴴ X F` for a unitary `F`. -/
theorem exists_unitaryMap_of_starAlgEquiv [Nonempty k] [Nonempty k']
    (φ : Matrix k k ℂ ≃⋆ₐ[ℂ] Matrix k' k' ℂ) :
    ∃ F : UnitaryMap k k', ∀ X, φ X = F.valᴴ * X * F.val :=
  exists_unitaryMap_of_starAlgHom φ.toStarAlgHom fun R hR => by
    have hR' : R ∈ commutant (⊤ : Alg k') := mem_commutant.2 fun Y _ => by
      obtain ⟨M, rfl⟩ := φ.surjective Y
      exact (hR M).symm
    rw [commutant_top] at hR'
    obtain ⟨c, hc⟩ := StarSubalgebra.mem_bot.1 hR'
    exact ⟨c, by rw [← hc, Algebra.algebraMap_eq_smul_one]⟩

/-- Entropy of density representatives is invariant under star isomorphisms of full matrix
algebras. -/
theorem vonNeumannEntropy_density_congr (φ : Matrix k k ℂ ≃⋆ₐ[ℂ] Matrix k' k' ℂ)
    (ω : State (Matrix k' k' ℂ)) :
    vonNeumannEntropy (State.congr φ ω).density = vonNeumannEntropy ω.density := by
  have := (State.congr φ ω).nonempty_of_state
  have := ω.nonempty_of_state
  obtain ⟨F, hF⟩ := exists_unitaryMap_of_starAlgEquiv φ
  rw [show (State.congr φ ω).density = Density.conjRect F ω.density from
    State.density_eq_of_trace _ _ fun X => by
      rw [State.congr_apply, hF, State.apply_eq_trace_density, Density.conjRect_val,
        Matrix.mul_assoc, trace_conj_swap, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]]
  exact vonNeumannEntropy_conjRect F _

/-- An embedded algebra is full when it is star isomorphic to some `M_m`. -/
def Alg.IsFull (D : Alg n) : Prop :=
  ∃ m : ℕ, Nonempty (Matrix (Fin m) (Fin m) ℂ ≃⋆ₐ[ℂ] D)

/-- The star isomorphism `M_k ≃ M_{Fin |k|}` of a relabelling. -/
noncomputable def finStarEquiv (k : Type) [Fintype k] [DecidableEq k] :
    Matrix (Fin (Fintype.card k)) (Fin (Fintype.card k)) ℂ ≃⋆ₐ[ℂ] Matrix k k ℂ :=
  conjBy (UnitaryMap.ofEquiv (Fintype.equivFin k).symm)

theorem Alg.isFull_of_starAlgEquiv {D : Alg n} (e : Matrix k k ℂ ≃⋆ₐ[ℂ] D) : D.IsFull :=
  ⟨Fintype.card k, ⟨(finStarEquiv k).trans e⟩⟩

open Classical in
/-- The entropy of a state on an embedded algebra: the entropy of its density along a chosen
star isomorphism with a full matrix algebra, and `0` if there is none. -/
noncomputable def State.entropy {D : Alg n} (ω : State D) : ℝ :=
  if h : D.IsFull then vonNeumannEntropy (State.congr (Classical.choice h.choose_spec) ω).density
  else 0

/-- The entropy is computed along every star isomorphism `M_k ≃ D`. -/
theorem State.entropy_eq {D : Alg n} (e : Matrix k k ℂ ≃⋆ₐ[ℂ] D) (ω : State D) :
    ω.entropy = vonNeumannEntropy (State.congr e ω).density := by
  have hD : D.IsFull := Alg.isFull_of_starAlgEquiv e
  simp only [State.entropy, hD, ↓reduceDIte]
  rw [show State.congr (Classical.choice hD.choose_spec) ω =
      State.congr ((Classical.choice hD.choose_spec).trans e.symm) (State.congr e ω) from
    State.ext fun X => by simp, vonNeumannEntropy_density_congr]

/-- The entropy of the ambient state `X ↦ Tr (ρ X)` restricted to `D`. -/
noncomputable def algEntropy (ρ : Density n) (D : Alg n) : ℝ :=
  (State.restrictTo D (State.ofDensity ρ)).entropy

/-- `M_n ≅ ⊤`. -/
noncomputable def topStarEquiv : Matrix n n ℂ ≃⋆ₐ[ℂ] (⊤ : Alg n) :=
  StarAlgEquiv.ofBijective ((StarAlgHom.id ℂ (Matrix n n ℂ)).codRestrict ⊤ fun _ => trivial)
    ⟨fun _ _ h => congrArg Subtype.val h, fun Y => ⟨Y.val, rfl⟩⟩

/-- On the full algebra the entropy is that of `ρ`. -/
theorem algEntropy_top (ρ : Density n) : algEntropy ρ ⊤ = vonNeumannEntropy ρ := by
  rw [algEntropy, State.entropy_eq topStarEquiv]
  congr 1
  exact State.density_eq_of_trace _ _ fun _ => rfl

end FullEntropy

/-! ### The entropy field -/

/-- The entropy field of `ρ` on sets of labels: `S ↦ S(ρ|a(S))`. -/
noncomputable def entropyField {I : Type} (a : Family I n) (ρ : Density n) :
    ContextField (Set I) ℝ :=
  fun S => algEntropy ρ (a.join S)

theorem entropyField_apply {I : Type} (a : Family I n) (ρ : Density n) (S : Set I) :
    entropyField a ρ S = algEntropy ρ (a.join S) := rfl

/-- The defect of the entropy field, written out. -/
theorem defect_entropyField {I : Type} (a : Family I n) (ρ : Density n) (S T : Set I) :
    defect (entropyField a ρ) S T = algEntropy ρ (a.join S) + algEntropy ρ (a.join T) -
      algEntropy ρ (a.join (S ∩ T)) - algEntropy ρ (a.join (S ∪ T)) := rfl

/-! ### Three labels -/

section Three

variable {a : Family (Fin 3) n}

theorem Realization.algEntropy_roleAB (r : Realization a) (ρ : Density n) :
    algEntropy ρ a.roleAB = vonNeumannEntropy (marginalAB (r.coords ρ)) := by
  rw [algEntropy, State.entropy_eq r.roleAB, ← r.repAB_compareObs]
  rfl

theorem Realization.algEntropy_roleBC (r : Realization a) (ρ : Density n) :
    algEntropy ρ a.roleBC = vonNeumannEntropy (marginalBC (r.coords ρ)) := by
  rw [algEntropy, State.entropy_eq r.roleBC, ← r.repBC_compareObs]
  rfl

theorem Realization.algEntropy_roleB (r : Realization a) (ρ : Density n) :
    algEntropy ρ (a 1) = vonNeumannEntropy (marginalB (r.coords ρ)) := by
  rw [algEntropy, State.entropy_eq r.roleB, ← r.repB_compareObs]
  rfl

theorem pair_inter_pair : ({0, 1} : Set (Fin 3)) ∩ {1, 2} = {1} := by
  ext i
  fin_cases i <;> simp

theorem pair_union_pair : ({0, 1} : Set (Fin 3)) ∪ {1, 2} = Set.univ := by
  ext i
  fin_cases i <;> simp

/-- In a realization, the defect at `{A, B}, {B, C}` is `cmi` of the coordinates. -/
theorem Realization.defect_entropyField_eq_cmi (r : Realization a) (ρ : Density n) :
    defect (entropyField a ρ) {0, 1} {1, 2} = Anamnesis.cmi (r.coords ρ) := by
  rw [Merismos.defect_entropyField, pair_inter_pair, pair_union_pair, a.join_pair, a.join_pair,
    a.join_singleton, a.join_univ, r.isComplete.generated_eq, algEntropy_top,
    ← r.vonNeumannEntropy_coords ρ, r.algEntropy_roleAB, r.algEntropy_roleBC, r.algEntropy_roleB]
  rfl

variable [Nonempty n] (h : a.IsComplete)

/-- **The defect is the conditional mutual information**:
`D_S({A, B}, {B, C}) = S(AB) + S(BC) - S(B) - S(ABC) = cmi_a(ρ)`. -/
theorem defect_entropyField_pair (ρ : Density n) :
    defect (entropyField a ρ) {0, 1} {1, 2} = cmiFor h ρ := by
  rw [cmiFor_eq h (Realization.ofComplete h), (Realization.ofComplete h).defect_entropyField_eq_cmi]

end Three

/-! ### Grouping three disjoint label sets -/

section Grouping

variable {I : Type} {a : Family I n}

/-- The three-role family `(a(A), a(B), a(C))`. -/
def Family.group3 (a : Family I n) (A B C : Set I) : Family (Fin 3) n :=
  ![a.join A, a.join B, a.join C]

/-- Three label sets partition the labels. -/
structure IsPartition3 (A B C : Set I) : Prop where
  disjoint_AB : Disjoint A B
  disjoint_BC : Disjoint B C
  disjoint_AC : Disjoint A C
  cover : A ∪ B ∪ C = Set.univ

theorem Family.IsComplete.group3 (h : a.IsComplete) {A B C : Set I} (hP : IsPartition3 A B C) :
    (a.group3 A B C).IsComplete := by
  have key : ∀ {S T : Set I}, Disjoint S T →
      ∀ X ∈ a.join S, ∀ Y ∈ a.join T, X * Y = Y * X := fun hST X hX Y hY =>
    mem_commutant.1 (h.commuting.join_le_commutant hST hY) X hX
  refine ⟨fun i j hij => ?_, eq_top_iff.2 ?_⟩
  · fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact key hP.disjoint_AB | exact key hP.disjoint_BC | exact key hP.disjoint_AC
      | exact key hP.disjoint_AB.symm | exact key hP.disjoint_BC.symm
      | exact key hP.disjoint_AC.symm
  · rw [← h.generated_eq]
    refine iSup_le fun i => ?_
    have hi : i ∈ A ∪ B ∪ C := hP.cover ▸ Set.mem_univ i
    have hle : ∀ (S : Set I) (j : Fin 3), i ∈ S → a.group3 A B C j = a.join S →
        a i ≤ ⨆ j, a.group3 A B C j := fun S j hiS hj => by
      have h1 : a i ≤ a.join S := le_iSup₂_of_le i hiS le_rfl
      rw [← hj] at h1
      exact h1.trans (le_iSup (a.group3 A B C) j)
    rcases hi with (hA | hB) | hC
    · exact hle A 0 hA rfl
    · exact hle B 1 hB rfl
    · exact hle C 2 hC rfl

theorem entropyField_group3 (A B C : Set I) (ρ : Density n) (S : Set (Fin 3)) (U : Set I)
    (hU : (a.group3 A B C).join S = a.join U) : entropyField (a.group3 A B C) ρ S =
      entropyField a ρ U := by
  rw [entropyField_apply, entropyField_apply, hU]

theorem IsPartition3.inter {A B C : Set I} (hP : IsPartition3 A B C) :
    (A ∪ B) ∩ (B ∪ C) = B := by
  rw [Set.union_comm A B, ← Set.union_inter_distrib_left, hP.disjoint_AC.inter_eq,
    Set.union_empty]

theorem IsPartition3.union {A B C : Set I} (hP : IsPartition3 A B C) :
    (A ∪ B) ∪ (B ∪ C) = Set.univ := by
  rw [← hP.cover]
  ext
  simp only [Set.mem_union]
  tauto

variable [Nonempty n] (h : a.IsComplete) {A B C : Set I} (hP : IsPartition3 A B C)
include h hP

/-- **The defect is the conditional mutual information of the grouping.** For pairwise disjoint
label sets `A, B, C` covering the labels, `D_S(A ∪ B, B ∪ C) = cmi` of the three-role family
`(a(A), a(B), a(C))`. -/
theorem defect_entropyField_eq_cmiFor (ρ : Density n) :
    defect (entropyField a ρ) (A ∪ B) (B ∪ C) = cmiFor (h.group3 hP) ρ := by
  rw [← defect_entropyField_pair (h.group3 hP), defect_entropyField, defect_entropyField,
    hP.inter, hP.union, pair_inter_pair, pair_union_pair, Family.join_pair, Family.join_pair,
    Family.join_singleton, Family.join_univ (a.group3 A B C), (h.group3 hP).generated_eq,
    Family.join_univ a, h.generated_eq, Family.join_union, Family.join_union]
  rfl

/-- **Strong subadditivity as a sign law**: the defect is nonnegative on such pairs. -/
theorem defect_entropyField_nonneg (ρ : Density n) :
    0 ≤ defect (entropyField a ρ) (A ∪ B) (B ∪ C) := by
  rw [defect_entropyField_eq_cmiFor h hP]
  exact cmiFor_nonneg _ ρ

/-- **The zero locus is the Markov locus** of the grouping. -/
theorem defect_entropyField_eq_zero_iff (ρ : Density n) :
    defect (entropyField a ρ) (A ∪ B) (B ∪ C) = 0 ↔ MarkovFor (h.group3 hP) ρ := by
  rw [defect_entropyField_eq_cmiFor h hP, markovFor_iff_cmiFor_eq_zero]

end Grouping

/-! ### The zero locus is the recoverable locus -/

section Recoverable

variable {a : Family (Fin 3) n} [Nonempty n] (h : a.IsComplete)

/-- A state is Markov exactly when recovery from its own observation datum returns it. -/
theorem markovFor_iff_recoverFor_compareObs (ρ : Density n) :
    MarkovFor h ρ ↔ recoverFor h (compareObs a ρ) = ρ := by
  refine ⟨recoverFor_compareObs h, fun hρ => ?_⟩
  have hd : IsStarNormal (thetaFor h (compareObs a ρ)) := by
    rw [← compareObs_recoverFor_fst_iff, hρ]
  have := markovFor_recoverFor h _ hd
  rwa [hρ] at this

/-- **Zero defect is exact recovery**: `D_S({A, B}, {B, C}) = 0` exactly when recovering `ρ`
from its restrictions to `a_AB` and `a_BC` returns `ρ`. -/
theorem defect_entropyField_pair_eq_zero_iff (ρ : Density n) :
    defect (entropyField a ρ) {0, 1} {1, 2} = 0 ↔ recoverFor h (compareObs a ρ) = ρ := by
  rw [defect_entropyField_pair h, ← markovFor_iff_cmiFor_eq_zero,
    markovFor_iff_recoverFor_compareObs]

end Recoverable

/-! ### Marginals and full submodularity -/

section Marginal

variable {k : Type} [Fintype k] [DecidableEq k]

/-- Entropy is invariant under star isomorphisms of the algebra. -/
theorem State.entropy_congr {m : Type} [Fintype m] [DecidableEq m] {E : Alg m} {D : Alg n}
    (ψ : E ≃⋆ₐ[ℂ] D) (ω : State D) : (State.congr ψ ω).entropy = ω.entropy := by
  by_cases hD : D.IsFull
  · obtain ⟨_, ⟨e⟩⟩ := hD
    rw [State.entropy_eq e, State.entropy_eq (e.trans ψ.symm)]
    congr 2
    exact State.ext fun X => by simp
  · have hE : ¬ E.IsFull := fun ⟨_, ⟨e⟩⟩ => hD ⟨_, ⟨e.trans ψ⟩⟩
    simp only [State.entropy, hD, hE, ↓reduceDIte]

/-- An injective star map carries `E` isomorphically onto its image. -/
noncomputable def mapStarEquiv (φ : Matrix k k ℂ →⋆ₐ[ℂ] Matrix n n ℂ) (hφ : Function.Injective φ)
    (E : Alg k) : E ≃⋆ₐ[ℂ] E.map φ :=
  StarAlgEquiv.ofBijective
    ((φ.comp (StarSubalgebra.subtype E)).codRestrict (E.map φ) fun X =>
      StarSubalgebra.mem_map.2 ⟨X.1, X.2, rfl⟩)
    ⟨fun _ _ h => Subtype.ext (hφ (congrArg Subtype.val h)), fun Y => by
      obtain ⟨X, hX, hXY⟩ := StarSubalgebra.mem_map.1 Y.2
      exact ⟨⟨X, hX⟩, Subtype.ext hXY⟩⟩

/-- Pulling a state back along an injective star map `φ` preserves the entropy of every
subalgebra: `S(φ^* ω | E) = S(ω | φ(E))`. -/
theorem algEntropy_map (φ : Matrix k k ℂ →⋆ₐ[ℂ] Matrix n n ℂ) (hφ : Function.Injective φ)
    (ρ : Density n) (σ : Density k) (hσ : State.ofDensity σ = (State.ofDensity ρ).comap φ)
    (E : Alg k) : algEntropy σ E = algEntropy ρ (E.map φ) := by
  rw [algEntropy, algEntropy, ← State.entropy_congr (mapStarEquiv φ hφ E), hσ]
  rfl

theorem map_comap_of_le_range (φ : Matrix k k ℂ →⋆ₐ[ℂ] Matrix n n ℂ) {E : Alg n}
    (hE : E ≤ φ.range) : (E.comap φ).map φ = E := by
  ext X
  rw [StarSubalgebra.mem_map]
  refine ⟨fun ⟨Y, hY, hYX⟩ => hYX ▸ hY, fun hX => ?_⟩
  obtain ⟨Y, hY⟩ := hE hX
  exact ⟨Y, (StarSubalgebra.mem_comap _ _ _).2 (hY ▸ hX), hY⟩

/-- A member of a realized family is a full matrix algebra: `M_{κ i} ≅ a(i)`. -/
noncomputable def Realization.memberEquiv {I : Type} [Fintype I] [DecidableEq I] {a : Family I n}
    (r : Realization a) (i : I) : Matrix (r.κ i) (r.κ i) ℂ ≃⋆ₐ[ℂ] a i :=
  roleEquiv r.toUnitaryMap (embedAtHom r.κ i)
    (by rw [show ⇑(embedAtHom r.κ i) = embedAt r.κ i from funext (embedAtHom_apply i)]
        exact embedAt_injective (κ := r.κ) i)
    (a i) (by rw [r.conjAlg_eq, localAlgebra_eq_range])

variable {I : Type} {a : Family I n}

theorem isPartition3_compl (U : Set I) : IsPartition3 U ∅ Uᶜ :=
  ⟨Set.disjoint_empty _, Set.empty_disjoint _, disjoint_compl_right, by simp⟩

variable [Nonempty n] (h : a.IsComplete)
include h

/-- Every grouped member of a complete family is a full matrix algebra. -/
theorem Family.IsComplete.exists_joinEquiv (U : Set I) :
    ∃ (k : Type) (_ : Fintype k) (_ : DecidableEq k) (_ : Nonempty k),
      Nonempty (Matrix k k ℂ ≃⋆ₐ[ℂ] a.join U) :=
  let r := Realization.ofComplete (h.group3 (isPartition3_compl U))
  ⟨r.κ 0, inferInstance, inferInstance, inferInstance, ⟨r.memberEquiv 0⟩⟩

/-- **Marginalization.** The members of a complete family with labels in `U` form a complete
family on the factor `a(U) ≅ M_k`, and the restriction of `ρ` is a density `σ` there with the
same entropy on every grouping. -/
theorem Family.IsComplete.exists_marginal (ρ : Density n) (U : Set I) :
    ∃ (k : Type) (_ : Fintype k) (_ : DecidableEq k) (b : Family U k) (σ : Density k),
      b.IsComplete ∧ ∀ S : Set U, entropyField b σ S = entropyField a ρ (Subtype.val '' S) := by
  obtain ⟨k, _, _, _, ⟨e⟩⟩ := h.exists_joinEquiv U
  let φ : Matrix k k ℂ →⋆ₐ[ℂ] Matrix n n ℂ := (StarSubalgebra.subtype _).comp e.toStarAlgHom
  have hφ : Function.Injective φ := fun X Y hXY => e.injective (Subtype.ext hXY)
  have hrange : ∀ i ∈ U, a i ≤ φ.range := fun i hi X hX =>
    ⟨e.symm ⟨X, (le_iSup₂_of_le (f := fun j (_ : j ∈ U) => a j) i hi le_rfl :
      a i ≤ a.join U) hX⟩, by simp [φ]⟩
  let b : Family U k := fun i => (a i).comap φ
  have hjoin : ∀ S : Set U, (b.join S).map φ = a.join (Subtype.val '' S) := fun S => by
    rw [Family.join, (StarSubalgebra.gc_map_comap φ).l_iSup₂, Family.join, iSup_image]
    exact iSup_congr fun i => iSup_congr fun _ => map_comap_of_le_range φ (hrange i i.2)
  let σ : Density k := ((State.ofDensity ρ).comap φ).density
  refine ⟨k, inferInstance, inferInstance, b, σ, ⟨fun i j hij X hX Y hY => hφ ?_, ?_⟩, fun S => ?_⟩
  · rw [map_mul, map_mul]
    exact h.commuting i j (fun he => hij (Subtype.ext he)) _ hX _ hY
  · refine eq_top_iff.2 fun Y _ => ?_
    have hY : φ Y ∈ (b.join Set.univ).map φ := by
      rw [hjoin, Set.image_univ, Subtype.range_coe]
      exact (e Y).2
    obtain ⟨Y', hY', hYY'⟩ := StarSubalgebra.mem_map.1 hY
    rw [← hφ hYY', ← Family.join_univ]
    exact hY'
  · rw [entropyField_apply, entropyField_apply, ← hjoin,
      algEntropy_map φ hφ ρ σ (State.densityEquiv.left_inv _)]

/-- **Strong subadditivity on every pair of label sets**:
`S(a(S)) + S(a(T)) ≥ S(a(S ∩ T)) + S(a(S ∪ T))`. The entropy field lies in Descent's
`Submodular` chamber. -/
theorem submodular_entropyField (ρ : Density n) : Submodular (entropyField a ρ) := by
  intro S T
  obtain ⟨k, _, _, b, σ, hb, hσ⟩ := h.exists_marginal ρ (S ∪ T)
  have : Nonempty k := (State.ofDensity σ).nonempty_of_state
  let S' : Set ↥(S ∪ T) := Subtype.val ⁻¹' S
  let T' : Set ↥(S ∪ T) := Subtype.val ⁻¹' T
  have hP : IsPartition3 (S' \ T') (S' ∩ T') (T' \ S') :=
    ⟨Set.disjoint_sdiff_inter, Set.disjoint_sdiff_right.mono_left Set.inter_subset_left,
      disjoint_sdiff_sdiff, Set.eq_univ_of_forall fun x => by
        rcases x.2 with hx | hx <;> by_cases hS : (x : I) ∈ S <;> by_cases hT : (x : I) ∈ T <;>
          simp_all [S', T']⟩
  have := defect_entropyField_nonneg hb hP σ
  rw [Set.sdiff_union_inter, Set.inter_comm, Set.inter_union_sdiff, defect_entropyField] at this
  have himg : ∀ X : Set I, X ⊆ S ∪ T →
      entropyField b σ (Subtype.val ⁻¹' X) = entropyField a ρ X := fun X hX => by
    rw [hσ, Subtype.image_preimage_coe, Set.inter_eq_right.2 hX]
  have e1 := himg S Set.subset_union_left
  have e2 := himg T Set.subset_union_right
  have e3 := himg (S ∩ T) (Set.inter_subset_left.trans Set.subset_union_left)
  have e4 := himg (S ∪ T) le_rfl
  simp only [entropyField_apply] at e1 e2 e3 e4
  rw [Set.preimage_union] at e4
  rw [Merismos.defect_entropyField, ← e1, ← e2, ← e3, ← e4]
  exact this

end Marginal

/-! ### Outside the finite Gibbs class -/

section Obstruction

variable {R : Type*} [Lattice R]

/-- A field with `K s > K t` at some `s ≤ t` is not the log-partition of a finite Gibbs
realization. -/
theorem not_realizable_of_lt {K : ContextField R ℝ} {s t : R} (hst : s ≤ t) (hK : K t < K s) :
    ¬ Realizable K := fun hR => absurd (hR.monotone hst) (not_le.2 hK)

/-- Nor is it the logarithm of a positive monotone valuation. -/
theorem not_logField_of_lt {K : ContextField R ℝ} {s t : R} (hst : s ≤ t) (hK : K t < K s) :
    ¬ ∃ Z, IsPositiveValuation Z ∧ logField Z = K := by
  rintro ⟨Z, hZ, rfl⟩
  exact absurd (hZ.logField_mono hst) (not_le.2 hK)

end Obstruction

end Merismos
