State: READY FOR WORK
Turn: worker
Candidate: —

# M2 accepted; M3 — Observation and recovery on reconstructed parts

M2 is accepted unconditionally at
`3faa99a9ffa4133cbbcc80c5d56ef38fad39a031`. The submission at `d1e65607`
changes only REVIEW. The next objective is M3 of
[PROPOSAL.md](PROPOSAL.md#8-the-physical-bridge-to-anamnesis): identify actual
restriction of observable states with Anamnesis's marginal comparison, then
transport recovery and its closing theorems independently of realization.
Close the fixed-state control 5. M4 remains the final closure and
interpretation audit; it is not part of this implementation round.

## Closed in this review

- D6 closed — completeness alone yields a realization on every nonempty
  ambient space. The recursive remaining family is proved complete before
  recursion. Grouped laws, factorhood, dimensions and empty labels have the
  stated hypotheses.
- D7 closed — the componentwise involution is constructed on the tensor
  product independently of the matrix target. `mulEquiv` is the actual
  multiplication star-algebra equivalence, with its elementary-tensor law.
- D8 closed — the normalizer and both directions of uniqueness retain
  `Nonempty I`; the kernel, free image action and empty-label counterexample
  establish the exact boundary.
- D9 closed — `reconstructionEquiv` has the prescribed maps and round trips,
  `fiberEquiv` identifies each fiber with the local-unitary image, and the
  ambient, label, profile and permutation transports have the right direction.
- D10 closed — controls 1, 2 and 4 use the public definitions and proved
  structural results. Control 4 fixes every supplied observable for every
  multiplicity-space unitary. The boundary cases are formal theorems.
- D11 closed — fixed-profile forgetting is not injective, and
  `exists_unitary_moves` quantifies over every complete `(2,2)` family, even
  allowing label exchange. `no_equivariant_choice` follows for the specified
  full-algebra input.
- D12 closed — root imports, typed Status examples, axiom audit and public
  claims cover the delivered M2 results. Route B remains explicitly unproved.

The four recorded route changes are accepted: the complement lemma instead
of averaging; induction through `Option`; tensor star through the conjugate
module; and spatial implementation of a star map with scalar commutant.
The last hypothesis is essential and is present in the declaration. These
changes preserve the endpoints and are recorded in PLAN's dependency map.
The global tensor-star instances are coherent with the pinned dependencies.
Using `Fin 2 × Fin 2` for the four-dimensional multiplicity space preserves
control 4's statement. `reconstructionEquiv_relabelMap` relates the actual
quotient classes for every representative; injectivity of the equivalence
ensures representative independence, so a separate quotient relabelling
operation is not required for M2 acceptance.

Reviewer evidence: source inspection of the new definitions, proofs,
controls and Status statements; independent `lake --rehash --wfail build`
(3135 jobs, no warnings); independent root-import audit of all 94 named
results (only `propext`, `Classical.choice`, `Quot.sound`); and a clean
case-sensitive scan of project Lean sources and the audit file for unfinished
proofs and forbidden mechanisms. Formatting and all seven flake checks pass
on the review revision. The unchanged `scripts/controls.py` retains its
61/61 exact-check evidence; those checks are supporting calculations, not
proofs of the Lean claims. The dependency pins, manifest, toolchain and M0
datum are unchanged, so the accepted fresh-resolution evidence still applies.

## Accepted foundation

[PROPOSAL.md](PROPOSAL.md) owns the contract and scope;
[PLAN.md](PLAN.md) owns the dependency map and proof routes;
[README.md](README.md) describes built results. Preserve the accepted M0–M2
capabilities, including `Family.IsComplete` as exactly pairwise commutation
plus generation, embedded-algebra equality, ordinary trace, the orientation
`F a(i) F* = LocalAlgebra`, scalar slots, and the nonempty-label boundary for
uniqueness. Routine proof choices may change with an accurate PLAN map;
conclusions must not be added as hypotheses.

Keep the accepted pins and consume Anamnesis's actual operational, recovery,
transport and entropy theorems. The M0 reconnaissance records their real
hypotheses; it does not itself discharge the bridge. No sibling-repository
changes are needed. Preserve singular-state and support conventions without
adding faithfulness or invertibility assumptions.

## Current drawers

### D13 — Construct intrinsic observations and lawful coordinate transport

Status: open

For a complete `Fin 3` family, implement states as lawful complex-linear,
unital, positive functionals on the embedded observable algebras, and
restriction as precomposition with inclusion. Derive
`a_AB ⊓ a_BC = a_B` from the grouped laws. Define `ObsDatum` as the pullback
of restrictions, `compareObs` by restricting `X ↦ Tr(ρ X)`, and ordinary
completion as its actual fiber. Arbitrary local functionals must be allowed
without assuming a global completion.

Implement the right-associated `triple` coordinates, `Ftri`, rectangular
unitary density transport and inverse. Prove their matrix computation laws,
positivity, trace-one preservation, agreements with Anamnesis's square
conjugation/reindexing, and entropy invariance. Keep the checked directions:
AB uses `extC`, BC uses `extA`, and B uses `extB`.

Closure: compiled definitions and typed laws for these actual objects,
including restriction composition and both density-transport round trips.
Use PLAN B0–B3' and the previously compiled coordinate-action examples.

### D14 — Prove the full density-functional and observation-datum correspondence

Status: open

Every lawful state on AB, BC and B has a unique local density representative,
with the ordinary local trace formula for every observable. Prove this for
arbitrary functionals, including data with no completion. Identify the
representatives of restricted global states with the actual Anamnesis
marginals of `Ftri ρ Ftri*`.

Export `obsDatumEquiv` on the whole datum types: forward components are the
two density representatives, inverse components are trace functionals.
Prove both round trips and that equality of the restricted functionals is
exactly the marginal overlap equation. Check normalization explicitly:
under `X ↦ 1_m ⊗ X`, the local density is `σ`, while an ambient extension is
`(1_m / m) ⊗ σ`. Include a compiled identity-observable check.

Closure: the general correspondence, uniqueness, component computation
laws, overlap equivalence and normalization through production definitions
(PLAN B3–B5). An ambient representative is not the unique local density.

### D15 — Identify the actual comparison and completion fibers

Status: open

Prove the comparison square for every ambient density, and an equivalence
from each intrinsic ordinary-completion fiber to Anamnesis's corresponding
fiber. Supply both round trips and underlying-state laws: forward is
`ρ ↦ Ftri ρ Ftri*`, inverse is conjugation by `Ftri*`.

Transport `Anamnesis.Models.bellDatum` into the intrinsic datum type and
reuse `bell_completion_isEmpty` to prove its ordinary fiber empty. This
must exhibit a lawful intrinsic datum; a bridge restricted to already
completable data does not suffice.

Closure: `completionEquiv`, its explicit maps and the Bell calibration
through the same `compareObs` and `obsDatumEquiv` (PLAN B5, B9).

### D16 — Descend recovery and operational predicates to the embedded family

Status: open

Construct `thetaFor`, `recoverFor`, `MarkovFor` and `cmiFor` using Anamnesis's
actual `Theta`, `recover`, operational `Markov` and `cmi`. Their values must
be independent of every realization of the same family, including different
factor index types. Match profiles, then apply M2 local-unitary uniqueness
and Anamnesis's reindexing and local-unitary transport laws.

Prove independence of both operators for every observation datum, without
normality. Export family-level definitions and agreement with every
realization. If `MarkovFor` uses an existential realization, prove equivalence
to the operational predicate in every realization. It must not be defined
as normality or vanishing conditional mutual information.

Closure: all four independence laws and their underlying coordinate
computation laws (PLAN B6–B7), with no hidden choice of a preferred factor
basis or realization added to the intrinsic datum.

### D17 — Transport the closing recovery, Markov, entropy and channel results

Status: open

Through D14–D16, prove the section 8 endpoints:

- `recoverFor d` is a density with value `thetaFor d * (thetaFor d)*`, always
  has the supplied BC restriction, and has the supplied AB restriction
  exactly when `thetaFor d` is normal. This characterizes whether recovery
  itself completes the datum, not whether any ordinary completion exists.
- `cmiFor` is nonnegative and vanishes exactly on operational Markov states.
  Markov completions exist exactly under normality, and their fiber is a
  subsingleton without a normality assumption.
- Comparison after recovery under normality, and recovery after comparison
  of a Markov state, are the actual round trips.
- Export the equivalence `{ρ // MarkovFor a ρ} ≃ {d // IsStarNormal (thetaFor a d)}` with comparison forward and recovery
  backward, both underlying-value laws and both round trips.
- For every normal datum and every ordinary completion `ρ`, prove
  `S(recoverFor d) - S(ρ) = cmiFor a ρ`, using the existing ambient entropy,
  and deduce the unique entropy maximum in that fiber.
- In every realization, the recovered density equals the ampliation of
  Anamnesis's production `petzChannel d_F` applied to the supplied AB density.
  Retain the fixed-datum channel's linear CPTP content and support laws.
  Do not infer equality of channels on all inputs from this one output, or
  assert linearity of the rule that varies the datum.

Closure: compiled transported theorems with the same generality as section
8 and PLAN B8, importing the accepted Anamnesis results rather than
re-proving strong subadditivity or Petz equality.

### D18 — Prove ambient covariance and the ordered-role transport law

Status: open

Prove the comparison, recovery, Theta, Markov and cmi covariance laws when
an ambient unitary transports the embedded family, datum and global state
together. Derive the corresponding coordinate formulas with `F U*`.

For a label permutation, use the M2 `Realization.relabel` and the checked
`(Equiv.piCongrLeft κ σ).symm` direction. Prove the right-associated
coordinate action `x ↦ fun i => x (σ i)` and carry the ordered A, B, C roles
through the transport. An arbitrary permutation that changes the overlap
role changes the observation question; no arbitrary-role Markov invariance
is required or justified.

Closure: the actual covariance laws and role-coordinate computation law
(PLAN B10), distinguished from the fixed-state change of family in D19.

### D19 — Close fixed-state control 5 through production recovery and entropy

Status: open

Keep the same ambient `ρ = |000><000|` throughout. Use the standard family
and the family realized by
`G = CNOT_(A→C) CNOT_(A→B) (Hadamard_A ⊗ 1 ⊗ 1)`.
Prove both families complete and compute `G |000>` as GHZ, using the actual
coordinate and family definitions.

For the standard family prove operational Markovness, `cmiFor = 0`, and
recovery of the observation equal to `ρ`. For the second prove non-Markovness
and `cmiFor = log 2 > 0` through the actual spectral entropy and imported
operational bridge. Compute the GHZ marginal entropies and joint entropy.

Both observed data have Markov completions. Prove this via the normality
criterion and production recovery. In GHZ coordinates the recovered state
is `(|000><000| + |111><111|) / 2`; in the fixed ambient coordinates it is
`(|000><000| + |100><100|) / 2`, and differs from `ρ`.

Closure: all section 9 control-5 statements as Lean theorems using D13–D18.
The exact arithmetic script is supporting evidence; it cannot replace
spectral entropy, operational Markovness or the production recovery formula.

### D20 — Make the M3 bridge and its verification reviewable

Status: open

Import the implementation through `Merismos.lean`. Extend typed Status
examples to the bridge maps, full hypotheses, independence laws, closing
results, Bell calibration and control 5. Extend the durable root-import axiom
audit to those declarations, retaining the existing audit. Check direct
imports against actual uses. Record changed proof routes, exact declaration
names and source dependencies in PLAN, and update truthful built status
without anticipating reviewer acceptance.

Before submission run the root warning-failing Lean build, formatter and
all flake checks; scan case-sensitively for unfinished proofs and prohibited
mechanisms; record the audited declarations and their transitive axiom sets.
Only `propext`, `Classical.choice` and `Quot.sound` are permitted standard
axioms. Numerical checks are supplementary. Reuse unchanged dependency and
control evidence where applicable, and identify what was reused.

Closure: an exact candidate with these checks recorded and evidence for
D13–D20. Rewrite this file as `READY FOR REVIEW`, `Turn: reviewer`, naming
the implementation candidate; commit the submission separately so that its
only change is REVIEW. A chat report is not a submission.
