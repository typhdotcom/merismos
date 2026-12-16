# Merismos

A Lean 4 formalization of quantum subsystems from embedded observable algebras—spatial normal forms, unitary flow invariance, tensor-factor reconstruction and local-unitary uniqueness, Hamiltonian covariance obstructions, and bridges to `Anamnesis` and `Descent`.

Given a finite-dimensional Hilbert space `n → ℂ`, an observable algebra is a unital complex star subalgebra `D : Alg n` of `Matrix n n ℂ`. Merismos proves what parts an access structure determines: a single algebra determines its sector decomposition `⨁ⱼ 1_{m j} ⊗ M_{d j}` and invariant Hamiltonians `H ∈ D + D'`; a complete labelled family (pairwise commuting, jointly generating) determines a unitary tensor factorization uniquely up to local unitaries; neither `End(H)` nor a single Hermitian Hamiltonian covariantly selects a split with two nontrivial factors; and restricting states to subalgebras recovers Anamnesis's Petz/Markov theory while making subset entropies a `Descent`-submodular (but generally non-monotone) context field.

## Headline Results

Four flagship theorems are exported for independent verification in [`comparator/Challenge.lean`](comparator/Challenge.lean) and proved in [`comparator/Solution.lean`](comparator/Solution.lean) (with every proof living strictly outside `Challenge.lean`'s imports):

| Result | Statement | Challenge / Proof |
| --- | --- | --- |
| Spatial normal form & flow invariance | For every `D : Alg n` on nonempty finite `n`, `D'' = D`, `D ⊔ D' = ⊤ ↔ Z(D) = ⊥`, `V D V* = ⨁ⱼ 1_{m j} ⊗ M_{d j}` with `V D' V* = ⨁ⱼ M_{m j} ⊗ 1_{d j}`, and `e^{itH} D e^{-itH} ⊆ D` for all `t : ℝ` iff `H ∈ D + D'` | [statement](comparator/Challenge.lean#L24-L38 "lean:Headline.spatial_normal_form_and_flow_invariance") / [proof](comparator/Solution.lean#L27-L41 "lean:Headline.spatial_normal_form_and_flow_invariance") |
| Tensor reconstruction & uniqueness | `a.IsComplete ↔ Nonempty (Realization a)`, and with nonempty labels two unitaries of fixed profile induce the same local algebras iff they differ by a tensor product of local unitaries | [statement](comparator/Challenge.lean#L46-L57 "lean:Headline.tensor_reconstruction_and_uniqueness") / [proof](comparator/Solution.lean#L48-L59 "lean:Headline.tensor_reconstruction_and_uniqueness") |
| No covariant Hamiltonian selection | For any Hermitian `H` and any complete family with two distinct labels of factor dimension `≥ 2`, some unitary commuting with `H` moves the family even modulo relabelling | [statement](comparator/Challenge.lean#L64-L71 "lean:Headline.no_covariant_hamiltonian_selection") / [proof](comparator/Solution.lean#L90-L97 "lean:Headline.no_covariant_hamiltonian_selection") |
| Submodular entropy field & GHZ part relativity | Every complete family and density induce a `Descent`-submodular subset entropy field; on the fixed pure state `ket000`, the standard and GHZ families give `cmi = 0` vs. `log 2` and a non-monotone entropy field outside `Descent.FiniteGibbs` | [statement](comparator/Challenge.lean#L82-L111 "lean:Headline.entropy_field_submodular_and_part_relativity") / [proof](comparator/Solution.lean#L119-L148 "lean:Headline.entropy_field_submodular_and_part_relativity") |

Additional structure proved across the library:

- **Algebraic tensor isomorphism**: for any complete family, unordered multiplication defines a star-algebra isomorphism `⨂ᵢ a(i) ≃⋆ₐ[ℂ] Matrix n n ℂ` ([`Merismos/Family/Multiplication.lean`](Merismos/Family/Multiplication.lean)), deriving Zanardi–Lidar–Lloyd from commutation and generation alone.
- **Forgetting and Hamiltonian tuples**: forgetting labels collapses complete families to `End(H)` and admits no equivariant `(2, 2)` section ([`Merismos/Forgetting.lean`](Merismos/Forgetting.lean)); a tuple of Hamiltonians admits a covariant rule for `a` iff every unitary in its joint commutant fixes `a` ([`Merismos/Selection/Family.lean`](Merismos/Selection/Family.lean)).
- **Realization-independent Anamnesis bridge**: algebraic state restriction on a complete three-role family transports Anamnesis's `Theta`, `recover`, `Markov`, `cmi`, and entropy gap independently of the chosen realization ([`Merismos/Bridge/Closing.lean`](Merismos/Bridge/Closing.lean)).
- **Five concrete controls**: qubit–qutrit round trip (Control 1), CNOT non-injectivity of forgetting (Control 2), `M₂ ⊕ M₂` tensor kernel `P ⊗ Q ↦ 0` (Control 3), `M₂ ⊗ 1₄` multiplicity non-uniqueness of refinement (Control 4), and fixed `|000⟩` under standard vs. GHZ families (Control 5).

## Scope

All results are finite-dimensional and exact over `Matrix n n ℂ`, taking the labelled observable-algebra family as supplied datum. Approximate/noisy access, infinite dimensions, selection from couplings or experiment, and classification of all intermediate joint-commutant subgroups are outside scope.

## Documentation

- [Observable Algebras, Spatial Normal Form, and Dynamics](docs/algebras-and-dynamics.md) — double commutant, center criterion, spatial normal form and sector matching, unitary flow invariance `H ∈ D + D'`, Controls 3 and 4.
- [Tensor-Factor Reconstruction and Gauge Uniqueness](docs/reconstruction-and-uniqueness.md) — `a.IsComplete ↔ Nonempty (Realization a)`, multiplication star-isomorphism, local-unitary uniqueness, gauge kernel, and covariance.
- [Forgetting and Covariance Obstructions](docs/selection-obstructions.md) — Control 2 (CNOT), non-existence of equivariant choices from `End(H)` or one Hermitian `H`, and tuple joint-commutant characterization.
- [Bridge to Anamnesis, Descent Entropy Fields, and Controls](docs/anamnesis-and-descent-bridge.md) — algebraic states, realization-independent Petz/Markov bridge, `Descent`-submodular entropy fields, Control 5 (GHZ), and exact control checks.
- Structured findings live in [`docs/Blueprint.lean`](docs/Blueprint.lean) and export to [`docs/findings.json`](docs/findings.json).

## Layout

| Path | Contents |
| --- | --- |
| [`Merismos/Family.lean`](Merismos/Family.lean), [`Merismos/Family/`](Merismos/Family/Reconstruction.lean) | Labelled families, realizations, tensor reconstruction, multiplication star-isomorphism, local-unitary uniqueness, rank-one obstruction |
| [`Merismos/Algebra/`](Merismos/Algebra/NormalForm.lean) | Invariant subspaces, adapted basis, double commutant, spatial normal form, center criterion, commutator & unitary-flow invariance |
| [`Merismos/Forgetting.lean`](Merismos/Forgetting.lean), [`Merismos/Selection/`](Merismos/Selection/Hamiltonian.lean) | Non-injectivity of forgetting, one-Hamiltonian and tuple covariance obstructions |
| [`Merismos/Bridge/`](Merismos/Bridge/Closing.lean) | Algebraic states, observation data, realization independence, Anamnesis transport, `Descent`-submodular `entropyField` |
| [`Merismos/Models/`](Merismos/Models/Ghz.lean) | Controls 1–5 (`QubitQutrit`, `Cnot`, `BlockPair`, `Multiplicity`, `Ghz`), three-qubit Bell datum, boundary cases |
| [`comparator/`](comparator/Challenge.lean) | Independent Comparator challenge and solution modules |
| [`scripts/controls.py`](scripts/controls.py) | Standalone 61-check exact control-matrix verification script |

## Sources

- Zanardi, Lidar, Lloyd, *Quantum tensor product structures are observable-induced* ([arXiv:quant-ph/0308043](https://arxiv.org/abs/quant-ph/0308043v1))
- Zanardi, *Virtual Quantum Subsystems* ([arXiv:quant-ph/0103030](https://arxiv.org/abs/quant-ph/0103030v2))
- Zanardi, Dallas, Andreadakis, Lloyd ([arXiv:2212.14340](https://arxiv.org/abs/2212.14340)) and Kabernik ([arXiv:1801.09770](https://arxiv.org/abs/1801.09770))
- Stoica ([arXiv:2102.08620](https://arxiv.org/abs/2102.08620)) and Soulas, Franzmann, Di Biagio ([arXiv:2512.07468](https://arxiv.org/abs/2512.07468))
- Davidson, *C\*-algebras by example*, III.1

## Building and Verification

Requires a Nix development shell (or Lean matching [`lean-toolchain`](lean-toolchain)):

```nu
nix develop -c lake build Merismos Headlines
nix develop -c math-docs check --built
nix develop -c math-verify
nix flake check
```

To run the standalone control-matrix checks:

```nu
nu tasks.nu controls
```
