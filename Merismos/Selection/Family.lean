module

public import Merismos.Selection.Hamiltonian

/-!
# Covariant choices from a family of Hamiltonians

A tuple `Hs` of matrices is moved by `U` to `U · Hs = (U Hⱼ U*)ⱼ`. Its matrices are the same in
the frames `F` and `F W` exactly when `W` commutes with every `Hⱼ`
(`frame_matrices_eq_iff`); for Hermitian `Hⱼ` this is membership of `W` in the joint commutant
`jointCommutant Hs` (`mem_jointCommutant`).

A rule assigning labelled families to tuples, with value `a` at `Hs`, is covariant under every
ambient unitary exactly when every unitary commuting with all `Hⱼ` fixes `a`
(`exists_covariant_rule_iff`); off the orbit of `Hs` the rule can be the scalar family. When the
joint commutant is the scalars, every family `a` qualifies (`exists_covariant_rule_of_eq_bot`);
for one Hermitian matrix and a complete family with two factors of dimension at least two,
none does (`not_exists_covariant_rule_single`).
-/

@[expose] public section

namespace Merismos

open Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {J : Type}

/-- `U · Hs = (U Hⱼ U*)ⱼ`. -/
def conjTuple (U : UnitaryMap n n) (Hs : J → Matrix n n ℂ) : J → Matrix n n ℂ :=
  fun j => U.val * Hs j * U.valᴴ

/-- The joint commutant of a tuple: the star algebra of matrices commuting with every `Hⱼ` and
every `Hⱼ*`. -/
def jointCommutant (Hs : J → Matrix n n ℂ) : Alg n :=
  StarSubalgebra.centralizer ℂ (Set.range Hs)

theorem mem_jointCommutant {Hs : J → Matrix n n ℂ} (hH : ∀ j, (Hs j).IsHermitian)
    {W : Matrix n n ℂ} : W ∈ jointCommutant Hs ↔ ∀ j, W * Hs j = Hs j * W := by
  simp only [jointCommutant, StarSubalgebra.mem_centralizer_iff, Set.forall_mem_range]
  refine ⟨fun h j => (h j).1.symm, fun h j => ?_⟩
  have : star (Hs j) = Hs j := hH j
  rw [this]
  exact ⟨(h j).symm, (h j).symm⟩

theorem conjTuple_eq_self_iff (W : UnitaryMap n n) (Hs : J → Matrix n n ℂ) :
    conjTuple W Hs = Hs ↔ ∀ j, W.val * Hs j = Hs j * W.val := by
  refine ⟨fun h j => ?_, fun h => funext fun j => ?_⟩
  · have := congrFun h j
    calc W.val * Hs j = W.val * Hs j * W.valᴴ * W.val := by
          rw [Matrix.mul_assoc _ W.valᴴ, W.star_mul_self, Matrix.mul_one]
      _ = Hs j * W.val := by rw [← conjTuple, this]
  · rw [conjTuple, h, Matrix.mul_assoc, W.mul_star_self, Matrix.mul_one]

/-- **Same matrices in two frames.** The matrices `F Hⱼ F*` of a tuple in the frame `F` equal
those in the frame `F W` exactly when `W` commutes with every `Hⱼ`. -/
theorem frame_matrices_eq_iff {m : Type} [Fintype m] [DecidableEq m] (F : UnitaryMap m n)
    (W : UnitaryMap n n) (Hs : J → Matrix n n ℂ) :
    (∀ j, (F.comp W).val * Hs j * (F.comp W).valᴴ = F.val * Hs j * F.valᴴ) ↔
      ∀ j, W.val * Hs j = Hs j * W.val := by
  rw [← conjTuple_eq_self_iff, funext_iff]
  refine forall_congr' fun j => ?_
  rw [UnitaryMap.comp_val, conjTranspose_mul,
    show F.val * W.val * Hs j * (W.valᴴ * F.valᴴ) = F.val * conjTuple W Hs j * F.valᴴ by
      simp only [conjTuple, Matrix.mul_assoc]]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have := congrArg (fun X => F.valᴴ * X * F.val) h
  simpa only [conj_symm_conj F.star_mul_self] using this

theorem conjTuple_comp (U V : UnitaryMap n n) (Hs : J → Matrix n n ℂ) :
    conjTuple (U.comp V) Hs = conjTuple U (conjTuple V Hs) := by
  funext j
  simp only [conjTuple, UnitaryMap.comp_val, conjTranspose_mul, Matrix.mul_assoc]

variable {I : Type}

/-- **Covariant rules from a tuple.** A rule with value `a` at `Hs`, covariant under every
ambient unitary, exists exactly when every unitary commuting with all `Hⱼ` fixes `a`. -/
theorem exists_covariant_rule_iff (Hs : J → Matrix n n ℂ) (a : Family I n) :
    (∃ rule : (J → Matrix n n ℂ) → Family I n, rule Hs = a ∧
        ∀ (U : UnitaryMap n n) Ks, rule (conjTuple U Ks) = fun i => conjAlg U (rule Ks i)) ↔
      ∀ W : UnitaryMap n n, (∀ j, W.val * Hs j = Hs j * W.val) →
        (fun i => conjAlg W (a i)) = a := by
  constructor
  · rintro ⟨rule, hrule, hcov⟩ W hW
    rw [← hrule, ← hcov, (conjTuple_eq_self_iff W Hs).2 hW]
  · intro hfix
    classical
    have key : ∀ V V' : UnitaryMap n n, conjTuple V Hs = conjTuple V' Hs →
        (fun i => conjAlg V (a i)) = fun i => conjAlg V' (a i) := by
      intro V V' h
      have hW := hfix (V.symm.comp V') ((conjTuple_eq_self_iff _ _).1 (by
        rw [conjTuple_comp, ← h, ← conjTuple_comp]
        funext j
        simp [conjTuple, UnitaryMap.comp_val, V.star_mul_self]))
      funext i
      have := congrFun hW i
      simp only [conjAlg_comp] at this
      calc conjAlg V (a i) = conjAlg V (conjAlg V.symm (conjAlg V' (a i))) := by rw [this]
        _ = conjAlg V' (a i) := conjAlg_conjAlg_symm V
    refine ⟨fun Ks => if h : ∃ V : UnitaryMap n n, Ks = conjTuple V Hs then
      fun i => conjAlg h.choose (a i) else fun _ => ⊥, ?_, fun U Ks => ?_⟩
    · have h : ∃ V : UnitaryMap n n, Hs = conjTuple V Hs :=
        ⟨UnitaryMap.id n, funext fun j => by simp [conjTuple]⟩
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true h)]
      have := key h.choose (UnitaryMap.id n) (h.choose_spec.symm.trans
        (funext fun j => by simp [conjTuple]))
      rw [this]
      funext i
      exact conjAlg_id
    · by_cases h : ∃ V : UnitaryMap n n, Ks = conjTuple V Hs
      · have h' : ∃ V : UnitaryMap n n, conjTuple U Ks = conjTuple V Hs :=
          ⟨U.comp h.choose, by rw [conjTuple_comp, ← h.choose_spec]⟩
        dsimp only
        rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h')]
        have := key h'.choose (U.comp h.choose)
          (by rw [← h'.choose_spec, conjTuple_comp, ← h.choose_spec])
        rw [this]
        funext i
        exact conjAlg_comp _ _
      · have h' : ¬ ∃ V : UnitaryMap n n, conjTuple U Ks = conjTuple V Hs := by
          rintro ⟨V, hV⟩
          refine h ⟨U.symm.comp V, ?_⟩
          rw [conjTuple_comp, ← hV, ← conjTuple_comp]
          funext j
          simp [conjTuple, UnitaryMap.comp_val, U.star_mul_self]
        dsimp only
        rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h')]
        funext i
        exact (conjAlg_bot _).symm

/-- A scalar unitary fixes every algebra. -/
theorem conjAlg_eq_self_of_mem_bot {W : UnitaryMap n n} (hW : W.val ∈ (⊥ : Alg n)) (D : Alg n) :
    conjAlg W D = D := by
  cases isEmpty_or_nonempty n
  · exact Alg.eq_of_isEmpty _ _
  obtain ⟨c, hc⟩ := StarSubalgebra.mem_bot.1 hW
  rw [Algebra.algebraMap_eq_smul_one] at hc
  have hcc : star c * c = 1 := by
    have h := W.star_mul_self
    rw [← hc, conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, Matrix.one_mul] at h
    obtain ⟨x⟩ := ‹Nonempty n›
    simpa using congrFun (congrFun h x) x
  ext X
  rw [mem_conjAlg, ← hc, conjTranspose_smul, conjTranspose_one, smul_mul_assoc, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_comm, hcc, one_smul]

/-- **A tuple with scalar joint commutant admits a covariant rule with any value.** -/
theorem exists_covariant_rule_of_eq_bot {Hs : J → Matrix n n ℂ} (hH : ∀ j, (Hs j).IsHermitian)
    (hbot : jointCommutant Hs = ⊥) (a : Family I n) :
    ∃ rule : (J → Matrix n n ℂ) → Family I n, rule Hs = a ∧
      ∀ (U : UnitaryMap n n) Ks, rule (conjTuple U Ks) = fun i => conjAlg U (rule Ks i) :=
  (exists_covariant_rule_iff Hs a).2 fun _ hW => funext fun i =>
    conjAlg_eq_self_of_mem_bot (hbot ▸ (mem_jointCommutant hH).2 hW) (a i)

/-- **One Hamiltonian admits none** with a complete value having two factors of dimension at
least two. -/
theorem not_exists_covariant_rule_single [Fintype I] [DecidableEq I] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) {a : Family I n} (ha : a.IsComplete) {i₀ i₁ : I} (hi : i₀ ≠ i₁)
    (h₀ : 2 ≤ a.profile i₀) (h₁ : 2 ≤ a.profile i₁) :
    ¬ ∃ rule : (Unit → Matrix n n ℂ) → Family I n, rule (fun _ => H) = a ∧
      ∀ (U : UnitaryMap n n) Ks, rule (conjTuple U Ks) = fun i => conjAlg U (rule Ks i) := by
  rw [exists_covariant_rule_iff]
  intro hfix
  obtain ⟨U, hUH, hU⟩ := exists_commute_moves ha hi h₀ h₁ hH
  exact hU 1 (hfix U fun _ => hUH)

end Merismos
