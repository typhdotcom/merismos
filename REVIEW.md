State: READY FOR REVIEW
Turn: reviewer
Candidate: 05e6887924385b2e6a2e310c0bf12d8e986a1167

# M4 submitted for closure

This is the closure candidate for [PROPOSAL.md](PROPOSAL.md) sections 4–9
and 12–13, at the revision named above. This file is committed on top of it
and changes nothing else. M0–M3 stay accepted, with M3 at `c3c99700`. The
following are unchanged:

- `Family.IsComplete` (exactly commutation plus generation), `Realization`,
  the orientation `F a(i) F* = LocalAlgebra`, ordinary trace, scalar slots and
  the `Nonempty I` boundary of uniqueness;
- the dependency pins, manifest, toolchain and `scripts/controls.py`;
- every accepted statement and proof. The audit only adds declarations and
  Status examples and corrects documentation.

No sibling repository was touched. No hypothesis was added to an existing
statement, and no contract conclusion is assumed anywhere.

**No contract obligation remains open.** The audit found four endpoints that
the accepted results implied but did not state as declarations. Each is now
proved, as listed under D21. None needed a new route or a weaker contract.

## Drawers

### D21 — Finish the contract-to-proof and evidence audit

Status: addressed

**The map.** PLAN's
[source-to-obligation map](PLAN.md#source-to-obligation-map) is rewritten in
place as the audit. It has one table for each of PROPOSAL sections 4, 5, 6,
7, 8 and 9 and one for sections 12–13.

- Each row names a contract endpoint, the declarations that discharge it
  with their non-instance hypotheses, and the evidence: **S** (a Status
  example), **D** (the example is `rfl`/`Iff.rfl`, so the definition has the
  stated form) and **A** (named in the audit list).

- The section 13 completion conditions 1–5 map to these row groups.

- Its coverage includes:

  - all five controls;
  - the boundary cases, including both independence failures of the raw
    hypotheses;
  - maps in both directions and coordinate actions (`triple`, `piCongrLeft`,
    `piCongrRight`, `prodAssoc`, `permute`);
  - the support convention (`petzChannel_for_eq_candidate_of_support`, with
    no faithfulness assumed);
  - the explicit non-claims: channel equality on other inputs, linearity of
    `d ↦ recoverFor h d`, and Markov invariance under role permutation.

- A separate table, *Equivalences: inverse laws and value laws*, covers
  every `Equiv` the contract uses. It keeps each equivalence's round trips
  (its own inverse laws) apart from the value laws that fix its underlying
  maps:

  - `sectorEquiv`, `reconstructionEquiv`, `fiberEquiv`, `mulEquiv`;
  - `densityEquiv`, `conjRect`/`coords`, `repAB`/`repBC`/`repB`;
  - `obsDatumEquiv`, `completionEquiv`, `markovCompletionEquiv`,
    `markovEquivFor`;
  - `State.congr`, `roleEquiv`, `conjAlgEquiv`.

- The map separates its evidence kinds:

  - compiled (the root build and the library-wide axiom sweep);
  - typed Status examples, which check types only;
  - source-inspected (§ inventory rows and the Anamnesis definitions
    consumed);
  - reused (the 61 exact checks and fresh resolution).

  It also states the limits of the identifier scan.

**Endpoints stated as declarations during this audit**, each marked **M4**
in the map and in PLAN's signature blocks:

| Contract text | Was | Now |
| --- | --- | --- |
| §5 "Their center consists of the independent scalar operators on the sectors" | only `finrank_center` and the internal `map_center` | `SpatialNormalForm.mem_center_iff : X ∈ center D ↔ ∃ c, blockScalar c = V X V*` |
| §8 `Tr(ρ · F* (X_AB ⊗ 1_C) F) = Tr(ρ_AB · X_AB)` "and similarly on BC and B" | derivable from `repAB_trace` and `repAB_compareObs`; nothing for `B` | `Realization.trace_mul_roleAB`, `trace_mul_roleBC`, `trace_mul_roleB`, and `Realization.repB_compareObs : r.repB (restrictTo (a 1) (ofDensity ρ)) = marginalB (r.coords ρ)` |
| §6 grouped laws "do not make `S ↦ a(S)` injective when scalar slots are present" | prose only | `Models.scalarSlots_join_not_injective` |
| §9 "Control 3 gives the converse failure" of the raw hypotheses | `blockPair_sup_commutant`, `blockPair_ne_top` about `D ⊔ D'` | `Models.blockPair_pair_commuting_not_generated`: the family `![D, D']` commutes and does not generate |

**Status coverage.** `Merismos/Status.lean` now also restates the
following, at the generality of the contract:

- §5:
  - the center as block scalars, with `blockScalar_eq_diagonal`;
  - the value law `sectorEquiv_apply`.
- §6:
  - both value laws of `fiberEquiv` (forward `G ↦ G F*`, by `rfl`);
  - covariance of the reconstruction equivalence itself:
    `reconstructionEquiv_comp_symm` with `CompleteFamilies.conj`, and
    `reconstructionEquiv_relabelMap` with the profile `κ ∘ σ`;
  - the definition of `relabelMap`.
- Control 2:
  - `bᵢ = conjAlg cnot (stdPair i)` by `rfl`;
  - both realizations;
  - `forget = ⊤` for both pairs.
- Control 4: the refinements are `(D, 1 ⊗ b₀, 1 ⊗ b₁)` for the two pairs
  of control 2 (`refinement`, `kronRightHom`, all `rfl`).
- Control 5, by `rfl`:
  - `stdCoords3`, `stdTriple = induced stdCoords3` and
    `ghzFamily = induced (stdCoords3.comp ghzG)`;
  - `ghzG = CNOT_AC ∘ CNOT_AB ∘ (H ⊗ 1)` with `cnotAB`, `cnotAC` and the
    Hadamard entries;
  - `rStd.Ftri = 1`, `rGhz.Ftri = ghzG`;
  - the three states as explicit diagonal distributions.
- Boundaries: `singleLabel_commutant` and the two new results above.
- §8:
  - the three trace formulas, in the form `ρ F_tri* (extC X) F_tri` with
    `extC X = X ⊗ 1` through `Equiv.prodAssoc`;
  - `repB_compareObs`;
  - `recoverFor_val_eq : (recoverFor h d).val = F_tri* recover(d_F) F_tri`;
  - the round trips of `obsDatumEquiv` and `markovEquivFor`, stated as
    their `Equiv` laws.

**Names checked against the source.**

- An identifier scan resolved, by name suffix against the root-import
  environment:
  - every backticked identifier in PLAN, README, PROPOSAL and every module
    docstring;
  - every declaration name in PLAN's signature blocks (177 names, all
    resolved).
- Two stale names were found and corrected:
  - the Independence module docstring named `obsDatumEquiv_localUnitary` and
    `obsDatumEquiv_relabel`; it now names `change_obsDatumEquiv` and
    `change_coords`;
  - the Uniqueness module docstring named `normalizes_unlabelled_iff`; it
    now names `permutes_localAlgebra_iff`.
- PLAN's inventory row for the matrix CFC instance now gives its actual
  name, `Matrix.IsHermitian.instContinuousFunctionalCalculus`.
- The names that remain unresolved are:
  - the M0 planned names, each listed with its compiled replacement under
    PLAN's signature blocks;
  - negative-search patterns;
  - file, module and scoped-namespace names, and mathematical notation;
  - one § inventory row outside the import closure,
    `Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo`, present
    at `LinearAlgebra/Eigenspace/Pi.lean:148`.
- The scan checks that each name exists. It does not check that the prose
  describes it correctly, and it does not cover inferred instances,
  transitive dependencies or names inside multi-token code spans.

**PLAN changes elsewhere:**

- the header status and a pointer to the map;
- S8 now names `mem_center_iff`;
- B4 now names `repB_compareObs` and the trace formulas;
- B5 now names the full value-law names;
- the signature blocks include the M4 declarations.

### D22 — Explain exactly what the supplied access datum determines

Status: addressed

README has a new section, *What the access datum determines*. Each
paragraph is backed by the map rows named here:

- **The datum.** Grouping and labels are supplied. A complete family
  determines:

  - its factors, with `dᵢ² = dim a(i)` and `dim H = ∏ dᵢ`;
  - the commutant of every grouping;
  - the multiplication isomorphism.

  With at least one label, local unitaries are exactly the coordinate
  freedom for the same embedded family. The gauge group is the image of
  the tensor map, it acts freely, and its kernel is the phase tuples with
  product one (§6 rows).

- **Labels, scalar slots, ambient unitaries.**

  - Forgetting labels adds exactly the permutations of equal slots.
  - Scalar slots carry only scalars, so neither their number nor the label
    set behind a grouped join is determined
    (`scalarSlots_join_not_injective`).
  - An ambient unitary that is not local in the family's own coordinates
    changes the embedded family. It is therefore covariant, not quotiented
    out (`conjAlg_localAlgebra_iff`, `induced_comp_symm`,
    `induced_eq_induced_iff`).

- **One algebra.**

  - Sectors and `(m, d)` are invariants of the embedding.
  - A multiplicity space is not split further: `leftQubit_fixed_pointwise`
    and the two refinements of control 4.
  - With a non-scalar center no sector is selected, and the commutant is
    not granted access.

- **Forgetting the family.** `forget = End(H)` and non-injectivity at
  `(2, 2)`. The obstruction is stated as a fact about equivariant choice,
  explicitly not about noncomputable choice.

- **Coordinates versus parts.** Joint transport changes no verdict.
  Control 5 keeps `ρ` fixed and changes the family to `G* LocalAlgebra G`,
  which changes `cmi` from `0` to `log 2` and recovery to
  `(|000⟩⟨000| + |100⟩⟨100|)/2 ≠ ρ`.

- **Completions and recovery.**

  - Data need not be completable (Bell).
  - Normality decides whether recovery reproduces the datum and whether a
    Markov completion exists, which is then unique. It does not decide
    whether arbitrary ordinary completions exist.
  - Under normality, recovery is the unique entropy maximum.
  - The per-datum channel is linear CPTP; the rule `d ↦ recover_a(d)` is
    not claimed to be linear.

- **Scope.** The section gives the philosophical boundary in the
  proposal's terms and names the questions that are out of scope. It
  states that existence proofs are noncomputable and say nothing about
  efficiency.

- It ends with answers to the four questions at the end of PROPOSAL
  section 13.

Built status is aligned in three places: README ("M4, the closure audit, is
submitted for closure"), PLAN's header, and PROPOSAL's *Status and purpose*
paragraph (its only change). README's axioms line now describes the
library-wide check. The trailing sentence about the supplied grouping moved
into the Scope paragraph.

### D23 — Submit the exact final candidate for closure

Status: addressed

Lean and the audit script changed, so all checks were rerun on the candidate
source:

- **Build.** Clean warning-failing root build: removed `.lake/build` and ran
  `nix develop -c lake --wfail build`. Result: 3146 jobs and no Lean
  warnings; the only warning is nix's dirty-tree notice before the commit.

- **Axiom audit.** `nix develop -c lake env lean scripts/Axioms.lean`
  through `import Merismos`, in two parts:

  - **Named list:** 331 `#print axioms` lines, each reporting exactly
    `[propext, Classical.choice, Quot.sound]`. It is the 173 accepted at M3,
    plus:
    - the seven new declarations (`mem_center_iff`, `repB_compareObs`,
      the three `trace_mul_role*`, `scalarSlots_join_not_injective`,
      `blockPair_pair_commuting_not_generated`) and `recoverFor_val_eq`,
      which was compiled at M3;
    - every other `Merismos` declaration named in PLAN's map. These are
      resolved mechanically from the map's code spans and listed under their
      own heading in the script.
  - **Library sweep:** `#audit_library` walks every constant from every
    `Merismos` module, auxiliary ones included, and fails on any axiom
    outside the three. It reports
    `1421 declarations in Merismos modules use only [propext, Classical.choice, Quot.sound]`.
    The axiom dependencies of the closing results are the proof-trust
    evidence.

- **Scan.** A case-sensitive whole-word scan of `Merismos/`, `Merismos.lean`,
  `scripts/` and `lakefile.toml` found no `sorry`, `admit`, `axiom`,
  `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`,
  `ofReduceBool`, `skipKernelTC` or `sorryAx`. There is no `set_option`
  anywhere. This is supporting evidence only.

- **Imports.** No import changed. `#min_imports`, appended to copies of the
  changed modules, reproduces each module's direct imports exactly:

  - `Algebra/NormalForm`, `Bridge/Observation`, `Bridge/Independence`,
    `Family/Uniqueness`, `Models/Boundary`;
  - `Models/BlockPair` keeps its single import, `Algebra/Criterion`.

  `Status.lean` contains only examples, so `#min_imports` reports nothing
  for it. Its import list is unchanged, and every new example uses modules
  it already imported.

- **Formatting and flake checks.** `nix fmt -- --fail-on-change` (0
  changed) and `nix flake check` both pass on the committed candidate. All
  seven checks pass: `actionlint`, `deadnix`, `formatting`, `gitleaks`,
  `markers`, `shellcheck`, `statix`.

- **Reused.** `scripts/controls.py`, the pins, the manifest and the toolchain
  are byte-identical to M3 (empty diff from `87606e6a`), so fresh-resolution
  evidence is reused. The script was also rerun: `61/61 exact checks passed`.

**Remaining obligations: none.** Every endpoint of PROPOSAL sections 4–9
and every completion condition of section 13 has a row in PLAN's map with
compiled declarations, Status coverage and audited axioms. The reviewer owns
the `COMPLETE` verdict.
