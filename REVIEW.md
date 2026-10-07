State: COMPLETE
Turn: none
Candidate: 05e6887924385b2e6a2e310c0bf12d8e986a1167

# M4 accepted — declared contract complete

M4 is accepted unconditionally at the candidate above. Submission
`9a69dde8` changes only REVIEW. M0–M3 remain accepted. All required results
of [PROPOSAL.md](PROPOSAL.md) sections 4–9 and all completion conditions
of section 13 are discharged. No contract obligation or worker action
remains.

## Closed in this review

- **D21 closed.** PLAN's source-to-obligation map accounts for the contract
  endpoints, controls, boundaries and evidence, and separates equivalence
  inverse laws from underlying-map computation laws. The seven added
  declarations are direct consequences of the accepted results, with no
  strengthened assumptions: the center as independent sector scalars;
  the B representative and three local trace identities; noninjectivity of
  grouped joins with scalar slots; and the commuting, nongenerating pair
  in control 3. Their proofs and the new Status examples were inspected.
  The accepted statements and proofs are unchanged. The final map spells
  out its shared hypotheses rather than claiming that every row reproduces
  a full signature.
- **D22 closed.** README answers what the supplied grouping determines,
  its exact coordinate freedom, the single-algebra sector and multiplicity
  boundary, the loss from forgetting, and the distinction between ordinary
  and Markov completions. The reviewer clarified that the supplied family
  retains scalar-slot multiplicity, that deleting slots is further loss,
  and that the normalizer statement requires nonempty labels. The prose
  distinguishes labelled families from families modulo the permitted
  permutations. README, PLAN and PROPOSAL now record accepted closure.
- **D23 closed.** The final Lean additions compile, the named and
  library-wide axiom audits pass, and the scan is clean. The audit's failure
  path was independently exercised with a temporary imported module
  containing an unexpected axiom; it rejected that axiom even though its
  declaration name was outside the Merismos namespace. Formatting and all
  seven flake checks pass on the closure revision.

## Independent verification

- `nix develop -c lake --rehash --wfail build`: 3146 jobs, no Lean warnings.
- `nix develop -c nu tasks.nu axioms`: all 331 named audit messages report
  exactly `[propext, Classical.choice, Quot.sound]`. The library sweep
  checks 1421 declarations from Merismos modules and finds no other axioms.
- Inspected the sweep implementation: selection is by originating module,
  including auxiliary declarations, and `collectAxioms` checks transitive
  axiom dependencies. Every project source module is imported by the root.
- Negative audit probe: an isolated `Merismos.ReviewProbe` module declared
  `outsideNamespaceBad : True` as an axiom. The unchanged audit command
  failed with `nonstandard axioms: [(outsideNamespaceBad, outsideNamespaceBad)]`.
  The probe was temporary and is not part of the accepted library.
- Case-sensitive whole-word scan of `Merismos/`, `Merismos.lean`, `scripts/`
  and `lakefile.toml`: no unfinished-proof or prohibited-mechanism matches,
  including no `set_option`. The scan supplements the dependency audit;
  it does not establish correspondence between the statements and prose.
- `nix fmt` and `nix flake check`: formatter clean and all seven checks pass
  after the reviewer edits. Those edits affect only the four documentation
  files; the accepted Lean and audit sources are unchanged.
- Dependency pins, manifest, toolchain, flake inputs and arithmetic script
  are unchanged. The accepted fresh-resolution and 61/61 exact-calculation
  evidence is reused. Numerical calculations support the controls; their
  Lean theorems establish the mathematical claims.

The earlier independent reviews and M3 probes remain applicable. They
checked the actual observation and completion maps, arbitrary data without
completion, realization independence, the fixed ambient state in control 5,
and singular-support channel behavior. The worker's identifier scan and
per-module import checks are supporting evidence with the limits documented
in PLAN; this verdict does not turn name resolution into a semantic audit.

## What is complete

The finite exact result comprises spatial structure of a single embedded
observable algebra; reconstruction of complete labelled families and the
specified local-unitary and permutation freedom; the forgetting ambiguity
and universal equivariant-choice obstruction; the realization-independent
observation and recovery bridge to pinned Anamnesis; and all five controls
and required boundary cases.

The input grouping and ordered observation roles remain supplied data.
Normality characterizes recovery as a completion and existence of the unique
Markov completion, not existence of an arbitrary ordinary completion.
The fixed-datum Petz channel retains its support convention and linear CPTP
meaning; no linearity of recovery on varying data is claimed.

This closure makes no claim to derive access from experience, identify
subsystems with subjects, select preferred parts without operational input,
or classify approximate, infinite-dimensional, dynamical or arbitrary
partial-access refinements. Those are outside the declared contract, not
unfinished milestones. PLAN is the durable proof record, Status the typed
claim manifest, and `scripts/Axioms.lean` the repeatable axiom audit.
