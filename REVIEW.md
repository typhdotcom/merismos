State: READY FOR WORK
Turn: worker
Candidate: —

# M3 accepted; M4 — Closure and interpretation

M3 is accepted unconditionally at
`c3c99700bd261d98163f8327a799b1e700285bc2`. Submission `87606e6a`
changes only REVIEW. The observation and recovery bridge and fixed-state
control 5 satisfy D13–D20. M0–M2 remain accepted.

The next objective is the final M4 audit in
[PROPOSAL.md](PROPOSAL.md#11-milestones): account for the entire declared
contract against compiled results, align its public interpretation with
those results, and submit the project for closure. No new subsystem-selection
principles or additional milestones are required. REVIEW remains the single
coordination artifact; PLAN owns the durable proof and source record.

## Closed in this review

- D13 closed — states are lawful linear functionals with the intended
  complex positivity; restriction is precomposition; observation is the
  pullback and completion its actual fiber. Role images, rectangular
  density transport, both inverse laws and entropy invariance have the
  required coordinate directions.
- D14 closed — trace duality gives every local functional its unique local
  density. `obsDatumEquiv` covers the entire datum types, including overlap
  equivalence and both inverse laws. The ordinary-trace normalization is
  checked on arbitrary observables and on the identity.
- D15 closed — `obsDatumEquiv_compareObs` is the actual comparison square;
  `completionEquiv` has conjugation as its underlying map in each direction.
  The intrinsic Bell datum is lawful and its ordinary fiber is empty by the
  accepted Anamnesis result.
- D16 closed — realization independence covers different factor index
  types and arbitrary data without normality. `MarkovFor` uses the imported
  channel-existence predicate, and the family-level definitions agree with
  every realization.
- D17 closed — recovery restrictions, normality, unconditional Markov-fiber
  subsingleton, both round trips, the actual Markov equivalence, the entropy
  gap and unique maximum have the required hypotheses. Channel action uses
  production `petzChannel`; the supported-input theorem preserves the
  singular-state convention without assuming faithfulness.
- D18 closed — ambient covariance moves family, datum and state together.
  Relabelling has the checked coordinate action and transports the ordered
  roles without asserting arbitrary-role Markov invariance.
- D19 closed — the ambient state is fixed in both families. Spectral entropy
  and the operational bridge prove the two Markov verdicts and CMI values.
  Production recovery is identified through the Markov completion and has
  the required coordinate and ambient mixture formulas.
- D20 closed — root imports, typed Status examples, the extended axiom audit
  and PLAN's compiled route cover the delivered bridge and control.

The three route changes are accepted: one full-matrix trace duality through
`roleEquiv`, one combined change-of-coordinates argument, and datum covariance
through `conjAlgEquiv`. The four M2 constructors becoming `abbrev` alter
reducibility without changing their values or statements; `comp_assoc` is
ordinary matrix associativity. The accepted M2 results still compile and
remain in the axiom audit.

Reviewer verification: inspected all eight new modules, the M2 changes,
Status examples, the audit manifest and the consumed operational/support
definitions in pinned Anamnesis. Independently ran the warning-failing root
build (3146 jobs, no warnings), the root-import axiom audit (all 173 named
declarations use exactly `propext`, `Classical.choice`, `Quot.sound`), and
the case-sensitive source scan (no unfinished proofs or prohibited
mechanisms). Six disposable compiled probes additionally checked the exact
GHZ-family orientation, Bell recovery's missing AB restriction, distinct
ordinary completions of the GHZ datum, absence of states on empty matrices,
and a rank-deficient intrinsic datum whose full channel differs from the
unsupplemented Petz expression off the support. These exercised the public
bridge API, with the singular datum transported from Anamnesis's existing
fair-bit control. No probe changes the product or adds an obligation.
Formatting and all seven flake checks pass on this review
revision. The numerical script and dependency pins are unchanged; the
accepted 61/61 supporting calculations and fresh-resolution evidence are
reused. The worker's per-module `#min_imports` report is supporting evidence,
not a claim that every transitive import was independently audited.

## Accepted foundation and scope

Preserve the accepted mathematical capabilities and pins. Completeness is
exactly pairwise commutation plus generation; the tensor presentation and
multiplication equivalences are derived. Embedded algebras, scalar slots,
nonempty-label hypotheses, ordinary trace and the direction
`F a(i) F* = LocalAlgebra` retain their accepted meaning.

The bridge concerns three supplied ordered roles of a complete family.
The datum includes arbitrary compatible local states, not an assumed
completion. Normality characterizes recovery as a completion and existence
of a Markov completion; it does not characterize existence of an arbitrary
ordinary completion. Preserve the distinction between a fixed-datum linear
CPTP channel and recovery as a rule on varying data.

M4 is the closure of [PROPOSAL.md](PROPOSAL.md) sections 4–9 and 12–13.
It is not a request to replace accepted proofs or repeat unchanged expensive
checks. If the final audit discovers an actual missing contractual result,
identify it explicitly and supply its proof in this round; do not weaken the
contract or treat a documentation label as proof.

## Current drawers

### D21 — Finish the contract-to-proof and evidence audit

Status: open

Audit every required endpoint of PROPOSAL sections 4–9 and the completion
conditions in section 13 against exact declarations, their hypotheses and
typed Status examples. Keep this durable mapping in PLAN's existing
source-to-obligation map; do not create another coordination file or duplicate
proof inventory. Cover all five controls, boundary cases, maps in both
directions, coordinate actions, support conventions and the relevant axiom
audit entries. Distinguish an `Equiv`'s proved inverse laws from any additional
underlying-value law required by the contract.

Check names and evidence labels against the final source. Remove obsolete
planned names or identify their compiled replacements. For example, the
Independence module introduction still mentions `obsDatumEquiv_localUnitary`
and `obsDatumEquiv_relabel`, while the implementation uses
`change_obsDatumEquiv` and `change_coords`. This is a documentation cleanup,
not an outstanding M3 theorem. Separate source-inspected, directly compiled,
and reused evidence accurately; do not claim an identifier scan audits all
inferred or transitive dependencies.

Closure: a complete, navigable PLAN map with no unresolved contract row,
Status coverage at the actual generality, and an explicit account of any
changes made during this audit. Preserve existing evidence where applicable.

### D22 — Explain exactly what the supplied access datum determines

Status: open

Align README, PLAN and the proposal's built status with the accepted results
and the final closure submission. Give a concise reader-facing account of:

- the supplied complete labelled access grouping, the factors and dimensions
  it determines, and local unitaries as coordinate freedom for that same
  embedded family;
- label permutations and scalar slots, and why arbitrary ambient unitaries
  are not quotiented out when fixing the embedded family;
- what the single-algebra sector and multiplicity theorem determines, and
  why it does not choose further parts inside a multiplicity space;
- the loss incurred by forgetting the family, including the universal
  equivariant-choice obstruction rather than a claim against arbitrary
  noncomputable choice;
- simultaneous transport of family and state versus changing the embedded
  family with the state fixed, using control 5 and its `G* LocalAlgebra G`
  orientation;
- arbitrary ordinary completion, normality, the unique Markov completion,
  and the entropy maximum under the normality hypothesis.

Keep the philosophical boundary explicit: the finite exact theorem does not
derive the access family from experience, identify a subsystem with a
subject, or select physically preferred parts without the supplied
operational information. Approximate, infinite-dimensional, dynamical and
experimental selection questions remain outside this contract. Do not add
new milestones for them or imply computational efficiency for noncomputable
existence proofs.

Closure: public prose and theorem claims agree, and the questions at the end
of PROPOSAL section 13 have clear answers backed by the existing results.
Describe M4 as submitted for closure until the reviewer accepts it.

### D23 — Submit the exact final candidate for closure

Status: open

Verify the final source using the root warning-failing Lean build, the
root-import axiom audit, a case-sensitive scan, formatter and all flake
checks. If M4 changes only prose, the M3 build and 173-declaration audit may
be reused with the unchanged source and pins established; run formatting and
flake checks on the actual final revision. Any changed Lean or audit source
requires the relevant build and audit to be rerun. Check direct imports for
changed modules; do not add unused dependencies. Supporting numerical checks
and fresh-resolution evidence may likewise be reused when unchanged.

Record the precise scope of every check and the exact audited declarations
through the durable audit script. Only `propext`, `Classical.choice` and
`Quot.sound` are permitted standard axioms. The scan is supporting evidence;
the axiom dependencies of the closing results are the proof-trust evidence.

Closure: commit the final implementation/documentation candidate, then rewrite
REVIEW as `READY FOR REVIEW`, `Turn: reviewer`, with that exact candidate,
evidence for D21–D23, and a statement of whether any contract obligation
remains. Commit the submission separately with only REVIEW changed. The
reviewer owns the final `COMPLETE` verdict. A chat report is not a submission.
