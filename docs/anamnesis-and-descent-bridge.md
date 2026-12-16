# Bridge to Anamnesis, Descent Entropy Fields, and Controls

Given a complete family of observable algebras, algebraic state restriction reproduces Anamnesis's tripartite marginal comparison and Petz recovery independently of coordinates, while subset entropies form a `Descent`-submodular context field that lies outside `Descent`'s monotone finite Gibbs class.

## Realization-independent bridge to Anamnesis

<!-- finding:anamnesis_bridge -->

For any complete three-role family, restricting observable states to `a_AB`
and `a_BC` matches Anamnesis's marginal comparison across every realization;
the transported recovery operator, Petz reconstruction, conditional mutual
information, and operational Markovness are realization-independent, with
normality of `Θ_a(d)` characterizing exact `AB` recovery and unique Markov
completion.

<!-- /finding -->

In [`Merismos/Bridge/State.lean`](../Merismos/Bridge/State.lean), a [`State`](../Merismos/Bridge/State.lean#L28 "lean:Merismos.State") on a complex star algebra is a unital positive linear functional, identified with `Anamnesis.Density k` on full matrix algebras by [`State.densityEquiv`](../Merismos/Bridge/State.lean#L191 "lean:Merismos.State.densityEquiv"). For a complete three-role family `a : Family (Fin 3) n`, [`Merismos/Bridge/Observation.lean`](../Merismos/Bridge/Observation.lean) forms the overlap-agreeing state pullback [`ObsDatum`](../Merismos/Bridge/Observation.lean#L67 "lean:Merismos.ObsDatum") on `a_AB` and `a_BC` over `a_B` and identifies it with `Anamnesis.Datum` in any realization.

Because any two realizations differ by profile matching and local unitaries ([`Merismos/Bridge/Independence.lean`](../Merismos/Bridge/Independence.lean)), the transported recovery operator `thetaFor`, reconstruction `recoverFor`, operational Markovness `MarkovFor`, and conditional mutual information `cmiFor` are independent of the chosen realization. [`Merismos/Bridge/Closing.lean`](../Merismos/Bridge/Closing.lean) transports Anamnesis's main theorems:

- Unconditional `BC` reproduction ([`compareObs_recoverFor_snd`](../Merismos/Bridge/Closing.lean#L71 "lean:Merismos.compareObs_recoverFor_snd")) and conditional `AB` reproduction characterized by normality of `Θ_a(d)` ([`compareObs_recoverFor_fst_iff`](../Merismos/Bridge/Closing.lean#L79-L80 "lean:Merismos.compareObs_recoverFor_fst_iff")).
- Entropic characterization of operational Markovness ([`markovFor_iff_cmiFor_eq_zero`](../Merismos/Bridge/Closing.lean#L101 "lean:Merismos.markovFor_iff_cmiFor_eq_zero")) and exact self-recovery ([`markovFor_iff_recoverFor_compareObs`](../Merismos/Bridge/EntropyField.lean#L278-L279 "lean:Merismos.markovFor_iff_recoverFor_compareObs")).
- Covariance under ambient conjugation and role permutation ([`Merismos/Bridge/Covariance.lean`](../Merismos/Bridge/Covariance.lean)), plus the three-qubit Bell empty-completion control ([`Merismos/Models/ThreeQubit.lean`](../Merismos/Models/ThreeQubit.lean)).

## Submodular entropy fields and GHZ part relativity

<!-- finding:entropy_field_and_ghz -->

For every complete family `a` and state `ρ`, the subset entropy field
`S ↦ S(ρ | a(S))` lies in Descent's `Submodular` chamber with defect on
partitions equal to `cmiFor`; on the fixed pure 3-qubit state `|000⟩`, the
standard and GHZ-rotated families give `cmi = 0` vs. `cmi = log 2`, distinct
reconstructions, and a non-monotone entropy field outside Descent's finite
Gibbs class.

<!-- /finding -->

In [`Merismos/Bridge/EntropyField.lean`](../Merismos/Bridge/EntropyField.lean), [`entropyField`](../Merismos/Bridge/EntropyField.lean#L127-L128 "lean:Merismos.entropyField") assigns to each label subset `S : Set I` the von Neumann entropy of `ρ` restricted to `a(S) = ⨆ i ∈ S, a i`. For any three-part partition `(A, B, C)` of `I`, [`defect_entropyField_eq_cmiFor`](../Merismos/Bridge/EntropyField.lean#L250-L251 "lean:Merismos.defect_entropyField_eq_cmiFor") identifies `Descent.defect (entropyField a ρ) (A ∪ B) (B ∪ C)` with `cmiFor`, and marginalizing inside `S ∪ T` proves [`submodular_entropyField`](../Merismos/Bridge/EntropyField.lean#L394 "lean:Merismos.submodular_entropyField"): the entropy field of every complete family lies in Descent's `Submodular` chamber.

In [`Merismos/Models/Ghz.lean`](../Merismos/Models/Ghz.lean) (Control 5), keeping the pure ambient state `|000⟩⟨000|` fixed while comparing the standard three-qubit family against the family conjugated by `G = CNOT_AC CNOT_AB (H ⊗ 1)` (in which `|000⟩` has GHZ coordinates) yields:

- Standard family: [`cmiFor_std`](../Merismos/Models/Ghz.lean#L247 "lean:Merismos.Models.cmiFor_std") equals `0`, Markov, recovered exactly.
- GHZ family: [`cmiFor_ghz`](../Merismos/Models/Ghz.lean#L227 "lean:Merismos.Models.cmiFor_ghz") equals `Real.log 2`, non-Markov, and recovery returns `(|000⟩⟨000| + |100⟩⟨100|)/2 ≠ |000⟩⟨000|` ([`recoverFor_ghz_ne`](../Merismos/Models/Ghz.lean#L370-L371 "lean:Merismos.Models.recoverFor_ghz_ne")).
- Non-monotonicity: `S(a(B)) = log 2 > 0 = S(a(ABC))`, so the GHZ entropy field lies outside Descent's finite Gibbs class ([`not_realizable_entropyField_ghz`](../Merismos/Models/Ghz.lean#L399-L400 "lean:Merismos.Models.not_realizable_entropyField_ghz")) and its monotone valuation envelope.

Submodularity of the algebraic entropy field and the GHZ part-relativity / non-Gibbs separation are independently verified through [`Headline.entropy_field_submodular_and_part_relativity`](../comparator/Solution.lean#L119-L148 "lean:Headline.entropy_field_submodular_and_part_relativity").

## Exact control-matrix checks

Outside Lean, [`scripts/controls.py`](../scripts/controls.py) checks 61 exact matrix identities covering Controls 1–5 as an independent sanity script.
