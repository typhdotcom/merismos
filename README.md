# merismos

*Subsystems from observable algebras*

Merismos is a Lean 4 project about what operational information determines
the parts of a finite quantum system. Its question is:

> When do operations determine parts?

It covers reconstruction of tensor factors from
complete labelled observable-algebra families, uniqueness up to the stated
coordinate symmetries, sector and multiplicity structure for a single
algebra and the Hamiltonians that preserve it, exact controls for information
lost by forgetting the family, and the impossibility of reading a family off
one Hamiltonian covariantly. The bridge to Anamnesis identifies restriction of observable states with its
actual marginal comparison and recovery theory.

## Built status

The spatial structure of one observable algebra and its invariance under a
flow, the reconstruction of labelled tensor factors, the covariance
obstructions, the bridge to Anamnesis and the entropy field as a Descent defect
field are proved.

`Merismos/Family.lean` defines the datum in finite matrix coordinates: an
observable algebra is a `StarSubalgebra ℂ (Matrix n n ℂ)`, `commutant` and
`center` are the embedded commutant and center, a labelled family is
`I → Alg n`, and `Family.IsComplete` is exactly pairwise commutation of
distinct members together with `⨆ i, a i = ⊤`. A `Realization` is a choice
of factor index types `κ i`, a unitary `F` from the ambient coordinates to
the product coordinates `Π i, κ i`, and for each label the equality of
`F a(i) F*` with the full local factor algebra `LocalAlgebra κ i`. Whether a
realization exists, and how unique it is, is proved below.

`Merismos/Recon/Mathlib.lean` and `Merismos/Recon/Anamnesis.lean` compile
the dependency reconnaissance: each example restates a declaration of the
pinned mathlib, Amalgam or Anamnesis with the hypotheses it actually
carries. The Wedderburn–Artin examples show the algebraic-versus-unitary
gap in the imported statements; the proofs here do not pass through
them. The coordinate transports of the bridge (associator, per-factor
profile matching, role relabelling) are restated with their domains,
codomains and actions.

For every `D : Alg n` on a nonempty finite index type,
`spatialNormalForm` gives finite nonempty sectors `J`, positive
multiplicities `m j` and block sizes `d j`, and a rectangular unitary
`V : Matrix (Σ j, Fin (m j) × Fin (d j)) n ℂ` with
`V D V* = ⨁ⱼ 1_{m j} ⊗ M_{d j}` and `V D' V* = ⨁ⱼ M_{m j} ⊗ 1_{d j}` as
equalities of embedded sets (`Merismos/Algebra/NormalForm.lean`). The sector
projections are exactly the minimal nonzero central projections of `D`
(`sectorEquiv`), `dim (p_j D p_j) = d_j²`, `rank p_j = m_j d_j`,
`dim D = Σ d_j²` and `dim H = Σ m_j d_j`, and any two normal forms are
matched preserving sectors and both integers (`exists_matching`). The proof
decomposes `ℂⁿ` into irreducible invariant subspaces, groups them by
Schur's lemma, and reads `V` off an adapted orthonormal basis
(`Merismos/Algebra/Invariant.lean`, `AdaptedBasis.lean`).

`Merismos/Algebra/DoubleCommutant.lean` proves `D'' = D` from Jacobson
density. `Merismos/Algebra/Criterion.lean` proves `D ∨ D' = Z(D)'` and
`D ∨ D' = ⊤ ↔ Z(D) = ℂ1`, and gives the one-sector bipartite form when the
center is scalar. `Merismos/Algebra/Factor.lean` proves that `M_L ⊗ 1` and
`1 ⊗ M_K` on `L × K` are each other's commutants and meet in the scalars.

`Merismos/Algebra/Invariance.lean` proves, for every `D : Alg n` and every
matrix `H`, that `[H, D] ⊆ D` exactly when `H = A + B` with `A ∈ D` and
`B ∈ D'` (`commutatorInvariant_iff`). `Merismos/Algebra/Evolution.lean`
identifies this with `e^{itH} D e^{-itH} ⊆ D` for every real `t`
(`evolution_invariant_iff`), by differentiating at `t = 0` one way and
`e^{it(A+B)} = e^{itA} e^{itB}` the other. The nontrivial direction is a block
computation in the normal form: `H` has no blocks between sectors, and on each
sector `[H, 1 ⊗ Y] ∈ 1 ⊗ M_d` for all `Y` forces `H = 1 ⊗ a + z ⊗ 1`. For
Hermitian `H` both summands can be taken Hermitian, and two splittings differ by
an element of the center. The conserved part `conserved D H`, the elements of `D`
commuting with Hermitian `H`, is the part commuting with `A`; when
`V A V* = ⨁ⱼ 1 ⊗ aⱼ` it is `V* (⨁ⱼ 1 ⊗ {aⱼ}') V`
(`SpatialNormalForm.mem_conserved_iff`). It is all of `D` exactly when every
`aⱼ` is a scalar, exactly when `H ∈ D'`. Any algebra containing every
`[H, ·]`-invariant star subalgebra of `R` contains every element of `R` that
commutes with `H`.

`Merismos/Models/BlockPair.lean` is control 3. `M₂ ⊕ M₂` on `ℂ⁴` has
commutant and center `ℂ1 ⊕ ℂ1`, two sectors with `(m, d) = (1, 2)` in every
normal form, and `D ∨ D' = D ≠ M₄`. Its dimensions are 8, 2, 2, corners 4 and
ranks 2. The multiplication map `D ⊗[ℂ] D' → M₄` sends the nonzero tensor
`P ⊗ Q` of the two sector projections to `0`.

On a nonempty finite ambient space, a labelled family is complete exactly
when it has a realization (`isComplete_iff_nonempty_realization`,
`Merismos/Family/Reconstruction.lean`). From completeness alone, every
grouped join `a(S) = ⨆_{i ∈ S} a i` has commutant `a(Sᶜ)`, joins meet as
`a(S) ⊓ a(T) = a(S ∩ T)`, each member is a factor, and with no labels
`card n = 1`. The proof splits off one factor at a time by its bipartite
form; `eq_commutant_of_le_of_sup_eq_top` shows the remaining members
generate the whole multiplicity algebra. A realization gives
`dim a(i) = dᵢ²` and `dim H = ∏ dᵢ`.

`⨂[ℂ] i, A i` carries the componentwise star `⨂ₜ xᵢ ↦ ⨂ₜ star xᵢ`
(`Merismos/Family/TensorStar.lean`). For a complete family,
`mulEquiv : (⨂[ℂ] i, a i) ≃⋆ₐ[ℂ] Matrix n n ℂ` sends `⨂ₜ Xᵢ` to the
unordered product `∏ᵢ Xᵢ` of commuting members
(`Merismos/Family/Multiplication.lean`).

`Merismos/Family/Uniqueness.lean` fixes a profile `κ` and writes
`induced F i = F* LocalAlgebra(i) F`. A unitary preserving every local factor
algebra is a tensor product of local unitaries (with nonempty labels; the
factor automorphisms are inner by `StarAlgEquiv.exists_unitary_conj`), so
`induced F = induced G ↔ G = (⨂ᵢ uᵢ) F`. The kernel of `u ↦ ⨂ᵢ uᵢ` is the
scalar phase tuples with product one, and its image acts freely.
`reconstructionEquiv` identifies coordinate maps modulo local unitaries with
complete families of dimensions `dᵢ²`, with `induced` forward and
reconstruction back; each fiber is one orbit. Ambient conjugation, relabelling
(through `(Equiv.piCongrLeft κ σ).symm`) and profile matching (through
`Equiv.piCongrRight`) are covariant, and forgetting labels adds exactly the
permutation operators of equally dimensioned slots.

The models in `Merismos/Models/` include controls 1, 2 and 4 and the
boundary cases. Control 1 is the qubit–qutrit pair with its round trip. Control 2 is
CNOT, with `C (X ⊗ 1) C* = X ⊗ X` and `C (1 ⊗ Z) C* = Z ⊗ Z`; the conjugated
pair differs from the standard one even after exchanging labels. Control 4
has `(m, d) = (4, 2)` for `M₂ ⊗ 1₄`, which every `1 ⊗ V` fixes pointwise,
and two complete refinements that share it and differ. The boundary cases
are a single label, full algebras that generate without commuting, scalar
slots `(2, 1, 1)` with a non-injective tensor map on local unitaries,
dimension one, and the empty-label counterexample to uniqueness.
`Merismos/Forgetting.lean` proves `forget` is not injective at profile
`(2, 2)`. Every complete `(2, 2)` family is moved by some ambient unitary,
even modulo label exchange, so no choice from the full algebra is
equivariant.

`Merismos/Selection/Hamiltonian.lean` asks the same of one Hamiltonian. For
every Hermitian `H` and every complete family with two distinct labels of
dimension at least two, some unitary commuting with `H` moves the family, even
modulo relabelling (`exists_commute_moves`). The witness multiplies one
eigenvector of `H` by a phase `ω` with `ω^N ≠ 1`, `N = |Perm I|`. If it
permuted the members, its `N`-th power would preserve each and be a tensor
product of local unitaries, but that power is the identity plus a nonzero
rank-one matrix, which no such product is when two factors have dimension at
least two (`tensorUnitary_ne_one_add_vecMulVec`,
`Merismos/Family/RankOne.lean`). So no rule reading labelled families off
matrices satisfies `rule (U H U*) = (U · rule H) ∘ σ` for every `U` at a
Hermitian `H` where its value is such a family (`not_covariant`). A complete
family whose other members are all `ℂ1` is fixed by every unitary
(`conjAlg_eq_of_eq_bot`), so two nontrivial factors are needed.

`Merismos/Selection/Family.lean` treats a tuple `Hs = (Hⱼ)` of matrices, moved
by `U` to `(U Hⱼ U*)ⱼ`. The tuple has the same matrices in the frames `F` and
`F W` exactly when `W` commutes with every `Hⱼ` (`frame_matrices_eq_iff`), for
Hermitian members exactly when `W` lies in the joint commutant
(`mem_jointCommutant`). A rule assigning labelled families to tuples, with
value `a` at `Hs` and covariant under every unitary, exists exactly when every
unitary commuting with all `Hⱼ` fixes `a` (`exists_covariant_rule_iff`); off
the orbit of `Hs` it can return the scalar family. When the joint commutant is
`ℂ1` every `a` qualifies; for one Hermitian member and a complete `a` with two
factors of dimension at least two, none does.

`Merismos/Bridge/` is the bridge for three ordered roles `A, B, C` of a
complete family. A state on a star algebra is a normalized positive linear
functional; restricting states on `a_AB = a 0 ∨ a 1` and `a_BC = a 1 ∨ a 2`
to their overlap `a_B` gives the observation datum `ObsDatum a`, and
`compareObs` restricts a global density. In any realization, each role
algebra is a full matrix algebra (`roleEquiv`), every state on it has a
unique density representative, restriction to `a_B` is the partial trace,
and `obsDatumEquiv` identifies `ObsDatum a` with Anamnesis's `Datum`,
matching `compareObs` with `compare` after `ρ ↦ F_tri ρ F_tri*`
(`completionEquiv` on fibers). `thetaFor`, `recoverFor`, `MarkovFor` and
`cmiFor` are Anamnesis's `Theta`, `recover`, `Markov` and `cmi` in a chosen
realization, and agree with every realization, because two realizations
differ by a profile matching and local unitaries. Anamnesis's closing
results transport: recovery reproduces `d_BC`, reproduces `d_AB` exactly
when `Θ` is normal, and Markov states correspond to normal data. On every
ordinary completion of a normal datum, the entropy gap is the conditional
mutual information. In coordinates, recovery is the ampliation of the Petz
channel applied to the observed `AB` density. Ambient conjugation and role
permutation are separate transport laws. The Bell datum is a lawful
observation datum for the standard three-qubit family with no completion.

`Merismos/Bridge/EntropyField.lean` makes entropy a Descent context field. A
state on an algebra star isomorphic to some `M_k` has the entropy of its density
along any such isomorphism (`State.entropy_eq`); two isomorphisms differ by a
rectangular unitary. `entropyField a ρ : ContextField (Set I) ℝ` sends a set of
labels `S` to the entropy of `ρ` restricted to `a(S)`, and its Descent defect at
`S, T` is `S(a(S)) + S(a(T)) − S(a(S ∩ T)) − S(a(S ∪ T))`. For pairwise disjoint
`A, B, C` covering the labels of a complete family, `(a(A), a(B), a(C))` is a
complete three-role family and the defect at `A ∪ B, B ∪ C` is its `cmiFor`
(`defect_entropyField_eq_cmiFor`; for three labels, `defect_entropyField_pair`).
Every grouping `a(U)` is a full matrix algebra carrying the members labelled in
`U` as a complete family with the same entropies (`IsComplete.exists_marginal`),
so strong subadditivity applies inside `S ∪ T` to every pair, and the field is
`Submodular` for every complete family on any label type
(`submodular_entropyField`).

Control 5 (`Merismos/Models/Ghz.lean`) fixes `|000⟩` and two complete
three-qubit families. In standard coordinates it is Markov with zero
conditional mutual information and recovered exactly. For the embedded
family `G* LocalAlgebra(i) G`, where `G = CNOT_AC CNOT_AB (H ⊗ 1)`, its
coordinates are GHZ, the
conditional mutual information is `log 2`, it is not Markov, and recovery
returns `(|000⟩⟨000| + |100⟩⟨100|)/2 ≠ |000⟩⟨000|`. Its entropy field has
`S(a(B)) = log 2` and `S(a(ABC)) = 0`.

`Merismos/Status.lean` restates these results at their full hypotheses.
`nu tasks.nu axioms` prints the axioms of the closing theorems and checks
that every declaration of every Merismos module uses only `propext`,
`Classical.choice` and `Quot.sound`.

`scripts/controls.py` checks every control matrix in
exact arithmetic (61 checks). These are identities about specific matrices,
not theorems.

## What the access datum determines

**The datum.** The input is a labelled family of embedded observable
algebras on a nonempty finite-dimensional space. Which observables are
grouped into which member, and the labels,
are supplied; nothing here derives them. A complete family (pairwise
commuting, jointly generating) determines its parts: each member is a
factor `M_{dᵢ}` embedded as `F* (1 ⊗ … ⊗ M_{dᵢ} ⊗ … ⊗ 1) F`, with
`dᵢ² = dim a(i)`, `dim H = ∏ dᵢ`, the commutant of every grouping of
members, and `⨂ᵢ a(i) ≅ End(H)` by multiplication. It does not determine the
coordinate map `F`. With at least one label, two realizations of the same
family differ exactly by local unitaries `⨂ᵢ uᵢ`, after identifying each
factor's index set; these change coordinates and leave the embedded family
unchanged. Phase tuples with product one act trivially, so the gauge group is the image of
`u ↦ ⨂ᵢ uᵢ`, which acts freely.

**Labels, scalar slots, ambient unitaries.** Labels are part of the datum.
Forgetting them while keeping the factor slots adds exactly the
permutations of equally dimensioned slots. A scalar slot `ℂ1` is a
one-dimensional factor with only scalar observables. Its label and the
number of supplied slots remain part of the family; deleting repeated
scalar slots loses further data. The scalar algebra by itself cannot recover
that count, and a grouped join cannot recover its label set. For a complete
family with at least one label, an ambient unitary outside the local-unitary
image changes the labelled embedded family. If labels are forgotten,
permutation operators are also allowed. Arbitrary ambient unitaries act
covariantly on families, realizations and the reconstruction equivalence.

**One algebra.** A single algebra `D` determines its sectors, the minimal
central projections, and in each sector the pair `(m, d)`: `D` acts as
`1_m ⊗ M_d` and its commutant as `M_m ⊗ 1`. These numbers are invariants of
the embedding, multiplicities included. They do not split a multiplicity
space further. Every unitary on it fixes `D` pointwise, and control 4 has two
different complete refinements of the same `D`. When the center is not
scalar the sector decomposition is the result; no sector is chosen, and the
commutant is a defined algebra, not granted access.

**Dynamics of one algebra.** A Hamiltonian `H` preserves `D` under its flow
exactly when `H ∈ D + D'`. In the normal form it then acts as `1 ⊗ aⱼ + zⱼ ⊗ 1`
on sector `j`: the sectors are conserved, `aⱼ` moves the observables of `D`
and `zⱼ` acts on the multiplicity space, where `D` cannot see it. The blocks
`aⱼ` are fixed up to one scalar per sector. Inside `D`, `H` conserves exactly
`⨁ⱼ 1 ⊗ {aⱼ}'`, which is all of `D` only when every `aⱼ` is a scalar. These are
statements about a given `D` and `H`; they do not choose `D`.

**Forgetting the family.** Every complete family generates `End(H)`, so
forgetting the family keeps nothing else. At profile `(2, 2)` the standard
and CNOT pairs differ even after exchanging labels. Every complete `(2, 2)`
family is moved by some ambient unitary, modulo label exchange, while
`End(H)` is fixed by all of them. So no assignment of two-qubit families to
algebras can be equivariant, modulo label exchange, and give `End(H)` a
complete `(2, 2)` family. A factorization of compatible dimensions can be
chosen noncomputably; the obstruction is to an equivariant choice from
`End(H)` alone.

**One Hamiltonian.** Replacing the algebra by a Hamiltonian does not help.
The unitaries commuting with a Hermitian `H` include a phase on any one
eigenvector, and for every complete family with two factors of dimension at
least two one of them moves the family, modulo relabelling. A rule that reads
parts off `H` covariantly must return a family they all fix, so no such rule
exists, even at a single `H` and even modulo relabelling. This is Stoica's
Theorem 1 in the covariance form of Soulas, Franzmann and Di Biagio
(Proposition 2.10), proved here for every profile with two nontrivial factors,
with an explicit witness in place of their torus-rank count. It does not
cover rules that use more than `H`, such as a state, a family of couplings, or
locality in given coordinates. For a tuple of Hamiltonians the obstruction is
exactly the unitaries of the joint commutant: a family can be the value of a
covariant rule exactly when all of them fix it. When the joint commutant is
`ℂ1` every family qualifies, so covariance then forbids nothing and selects
nothing. Which commutants other than `ℂ1` admit a complete family is not
classified here.

**Coordinates versus parts.** Moving family, datum and state together by an
ambient unitary changes no verdict: recovery, `Θ`, Markovness and
conditional mutual information are covariant. Keeping the state fixed and
changing the family can change them. In control 5 the ambient state
`ρ = |000⟩⟨000|` is fixed. The first family is `F* LocalAlgebra F` with
`F = 1`; the second is `G* LocalAlgebra G` with
`G = CNOT_AC CNOT_AB (H ⊗ 1)`, in which `ρ` has GHZ coordinates. For the
first, `ρ` is Markov with conditional mutual information `0`. For the second
it is `log 2`, and recovery returns `(|000⟩⟨000| + |100⟩⟨100|)/2 ≠ ρ`.

**Completions and recovery.** An observation datum is any compatible pair of
states on `a_AB` and `a_BC`; the Bell datum has no ordinary completion.
Normality of `Θ_a(d)` decides whether recovery reproduces the datum and
whether a Markov completion exists, which is then unique. It does not decide
whether some other ordinary completion exists. Under normality, every
ordinary completion `ρ` satisfies
`S(recover_a(d)) − S(ρ) = cmi(ρ) ≥ 0`, so recovery is the unique entropy
maximum in the fiber. For a fixed datum, recovery applies a linear CPTP Petz
channel; the rule `d ↦ recover_a(d)` is not claimed to be linear.

**Entropy as a defect field.** Strong subadditivity is a sign law for the
defect of the entropy field: `D_S(S, T) ≥ 0` on every pair of label sets, which
is Descent's `Submodular` chamber (nonnegative defect). On a pair `A ∪ B, B ∪ C` cut
from a partition, the defect is the conditional mutual information of the
grouping, so its zero locus is exactly the Markov states, which are exactly the
states recovered from their own `AB` and `BC` restrictions
(`markovFor_iff_recoverFor_compareObs`). The field is not monotone: for the GHZ
family `S(a(B)) = log 2 > 0 = S(a(ABC))`. Descent's finite Gibbs log-partitions
are monotone, as are logarithms of positive monotone valuations, so the entropy
field lies in the submodular chamber but outside Descent's finite Gibbs class
and its envelope (`not_realizable_entropyField_ghz`,
`not_logField_entropyField_ghz`).

**Scope.** The theorems are finite and exact, and they take the access family
as given. They do not derive it from experience or identify a subsystem with a
subject. On selection they are negative: no covariant rule reads a complete
family off the full algebra (profile `(2, 2)`) or off one Hamiltonian (two
factors of dimension at least two). They do not say what further data selects
physically preferred parts. Approximate or noisy access, infinite dimensions,
selection from states, couplings or experiment, control costs and the
classification of all partial refinements are outside this scope. The
existence proofs are noncomputable and say nothing about efficiency.

The four questions the theorems answer:

- *What parts does this access structure determine?* For a complete
  family, the labelled factors, their dimensions and the commutant of every
  grouping. For a single algebra, its sectors and their `(m, d)`.
- *What choices only change their coordinates?* Local unitaries and index
  identifications within factors. With labels forgotten, also permutations
  of equally dimensioned slots.
- *What changes the parts themselves?* For a complete family with nonempty
  labels, ambient unitaries outside the local-unitary image change the
  labelled family. If labels are forgotten, exclude the permitted
  permutation operators too. CNOT in control 2 and `G` in control 5 change
  the parts; for a fixed state this can change Markovness and recovery.
- *What is lost when the access structure is forgotten?* Everything except
  `End(H)`. Different families forget to the same algebra, and no
  equivariant choice recovers one, from the algebra or from one Hamiltonian.

## Sources

- **ZLL**: Zanardi, Lidar, Lloyd,
  [*Quantum tensor product structures are observable-induced*](https://arxiv.org/abs/quant-ph/0308043v1).
  Its Proposition 1 takes the algebraic tensor identification `⊗ᵢ Aᵢ ≅ End(H)`
  as part of the hypothesis. Merismos derives it from commutation and
  generation alone, and proves the unitary form, not only the algebraic one.
- **Zanardi**: [*Virtual Quantum Subsystems*](https://arxiv.org/abs/quant-ph/0103030v2).
  Equation (2) is the decomposition `H ≅ ⊕ⱼ ℂᵐʲ ⊗ ℂᵈʲ`, `A ≅ ⊕ⱼ 1 ⊗ M_{dⱼ}`,
  `A' ≅ ⊕ⱼ M_{mⱼ} ⊗ 1`, asserted there as standard and proved here through
  irreducible subspaces and Schur's lemma. Abstract algebra isomorphism,
  concrete representation and unitary realization are kept apart.
- **Zanardi, Dallas, Andreadakis, Lloyd**:
  [*Operational quantum mereology and minimal scrambling*](https://arxiv.org/abs/2212.14340),
  Corollary i, and **Kabernik**, [arXiv:1801.09770](https://arxiv.org/abs/1801.09770),
  Proposition 2: the flow of `H` preserves an algebra `A` exactly when
  `H ∈ A + A'`, with the block form. Formalized here as
  `commutatorInvariant_iff` and `evolution_invariant_iff`.
- **Stoica**, [arXiv:2102.08620](https://arxiv.org/abs/2102.08620), Theorem 1,
  and **Soulas, Franzmann, Di Biagio**,
  [*On the emergence of preferred structures in quantum theory*](https://arxiv.org/abs/2512.07468),
  Proposition 2.10: no tensor factorization is determined covariantly by one
  Hamiltonian, by the unitaries commuting with it. Formalized here as
  `exists_commute_moves` and `not_covariant`.
- **Davidson**: *C\*-algebras by example*, III.1. The finite-dimensional
  multiplicity decomposition, minimal central projections and the double
  commutant theorem; only the concrete finite-dimensional case is used.

## Dependencies

The package pins `leanprover/lean4:v4.34.1` and requires, by git from
`https://git.typh.com/typh/`, Anamnesis at its v0.2.0 revision
`f73e1adcdd4b76b64809df47d54b38dc115d18dd` and Descent at its v0.2.0 revision
`4f676a0109d3a89f431eb6632fc5b8586c0713ae`. Both inherit Amalgam `c8bf0735` (v0.2.0) and
mathlib `d13f23b7` (v4.34.1).

## Working

```text
nix develop            # elan, lake, git, curl, nushell
nu tasks.nu build      # lake build
nu tasks.nu controls   # uv run scripts/controls.py
nu tasks.nu axioms     # #print axioms for the closing theorems
nu tasks.nu check      # nix flake check
nu tasks.nu fmt        # nix fmt
```
