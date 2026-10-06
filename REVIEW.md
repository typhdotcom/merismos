State: READY FOR WORK
Turn: worker
Candidate: —

# M0 accepted; M1 — Spatial structure of one observable algebra

M0 candidate `767b1a9e0a1ad8586267e8508e1032fc113c3ebf`, submitted at
`7bc6a96230fa723fe08b47288d189df99b6f92c1`, is accepted unconditionally.
It establishes the package, datum definitions, compiled reconnaissance and
justified proof route required by [PROPOSAL.md](PROPOSAL.md) section 11.
It does not establish the planned structural theorems.

## Closure of the submitted M0 corrections

The prior rounds used numbered corrections rather than drawer IDs. All five
are closed; there is no remaining M0 obligation.

- Legacy corrections 1–3 remain closed as judged at `e069fba6`: the corner
  and ideal argument, actual star-algebra endpoint, and endpoint hypotheses
  are unchanged.
- Legacy correction 4 closed. B3 uses `extC` with forward `prodAssoc`;
  B7 uses `piCongrRight`; B10b uses `(piCongrLeft κ σ).symm` to realize
  `a ∘ σ`. C5, C8, N0 and N7 agree. The compiled examples in
  `Merismos/Recon/Mathlib.lean` check domains, codomains and coordinate
  actions. `Merismos/Recon/Anamnesis.lean` checks agreement with `extC`
  and `localEquiv`. The `triple` hypothesis in reconnaissance explicitly
  assumes C4's coordinate law; implementing that equivalence remains M3.
- Legacy correction 5 closed. The lift, its elementary-tensor law,
  `ofBijective`, `ofAlgEquiv` and its underlying map, and the tensor-basis
  computation law have compiled examples. The revised inventory distinguishes
  compiled examples from source inspection and qualifies negative searches.

Reviewer verification on the submitted sources: `nix develop -c lake --rehash --wfail build` passed (3112 jobs, no warnings); `uv run scripts/controls.py` passed 61/61 exact checks. The project Lean scan found
no `sorry`, `axiom`, `native_decide`, `unsafe` or `implemented_by`.
`nix fmt` and all seven `nix flake check` checks passed on this review revision.
The numerical controls certify their concrete calculations, not the future
Lean theorems. No new closing theorem is claimed at M0.

The published dependency pins, manifest, toolchain, datum, Status examples
and control script are unchanged from the prior review. Fresh source
resolution and a fresh root build were verified in the first M0 review;
that evidence and the dependency axiom audit recorded at `572228d4` remain
applicable. The intervening project-template update changes agent marketplace
configuration, not the mathematical baseline.

## Objective and accepted foundation

Implement M1 of PROPOSAL section 11: for every unital embedded complex star
algebra on a finite nonzero space, construct its unitary block form, including
its representation multiplicities. Derive its intrinsic sector data, double
commutant and exact scalar-center criterion, and prove control 3 through the
same definitions.

PROPOSAL section 5 owns the mathematical contract. PLAN C6, route S,
the M1 signatures and control 3 own the reviewed route. The finite matrix
representation, `Family.IsComplete` as exactly commutation plus generation,
and the orientation of `Realization.F` remain accepted. Dependency pins and
the accepted Anamnesis/Amalgam results are frozen for this round. Routine
internal proof and module choices may evolve; update PLAN when they do.

Keep proper corners distinct from ambient unital subalgebras. Route S uses
nonzero spectral projections and the noncircular support-projection argument;
S8 supplies arbitrary multiplicity without N2's rank-one shortcut. Prove
the theorem for arbitrary `D : Alg n` with finite nonempty `n`, without
assuming the normal form, simplicity or scalar center as extra inputs.
The general reconstruction and physical bridge remain M2 and M3.

## Current drawers

No `D<n>` IDs occur in earlier review history. This round starts that sequence.

### D1 — Construct the spatial normal form

Status: open

Implement the corner and block objects and prove `spatialNormalForm` at
PLAN's stated generality. Its output must contain finite nonempty sectors,
positive multiplicities and block sizes, a rectangular matrix satisfying
both unitary identities, and equalities for the transported algebra and its
commutant. These must describe the supplied embedding with independent
choices in each block. Prove the needed standard factor-algebra and
commutant laws for reuse in M2, keeping their hypotheses explicit.

Closure evidence: actual definitions and kernel-checked existence theorem,
with the block equalities and both unitary laws restated in Status. Imported
algebra classification alone does not establish this spatial result.

### D2 — Recover intrinsic sectors and multiplicities

Status: open

Identify the sector labels with all minimal nonzero central projections of
`D`, and prove the corner dimension, sector rank and two total dimension
formulas of PROPOSAL section 5. Prove that any two normal forms admit a
sector equivalence preserving the embedded projections and both positive
integers, including repeated block sizes. Membership and minimality of the
listed projections alone do not state exhaustiveness or this matching.

Closure evidence: named projection-identification and matching theorems,
the four dimension identities, and typed Status examples of these results.

### D3 — Prove double commutation and the exact center criterion

Status: open

Prove `commutant (commutant D) = D`,
`D ⊔ commutant D = commutant (center D)`, and
`D ⊔ commutant D = ⊤ ↔ center D = ⊥`. Make the resulting one-sector
bipartite form available for M2's splitting step, with both embedded
algebra equalities. Here `⊥` means scalar operators.

Closure evidence: the general theorems through the public root import and
Status examples at their full hypotheses. Neither a chosen sector nor a
factor-only specialization closes the general criterion.

### D4 — Formalize the block-pair control and its tensor kernel

Status: open

For `D = M₂ ⊕ M₂` on `ℂ⁴`, prove the two sectors with `(m,d) = (1,2)`,
the stated commutant and center, `D ⊔ D' = D ≠ ⊤`, and the dimensions
specified by PLAN control 3. Connect the model to the general normal form.
Define the actual multiplication map `D ⊗[ℂ] D' →ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ` and its elementary-tensor computation law. For the complementary
nonzero projections `P` and `Q`, prove `P ⊗ₜ Q ≠ 0` and that this map
sends it to zero. A matrix product `P * Q = 0` alone is insufficient.

Closure evidence: compiled model and typed Status examples, including the
nonzero tensor and its image. The existing arithmetic script is supporting
evidence only.

### D5 — Make the M1 claims and proof audit reviewable

Status: open

Export the M1 results through the root module and extend `Merismos/Status.lean`
to mirror the public claims. Update README and PLAN to distinguish proved
results from future obligations. Check direct project imports against uses.
Through a root import, run `#print axioms` for the closing normal-form,
sector-matching, double-commutant, center-criterion and control-3 theorems;
record the exact declaration names and transitive axioms. Only `propext`,
`Classical.choice` and `Quot.sound` are permitted by the contract.

Closure evidence: the root build with warnings treated as errors, formatter,
all flake checks, source scan, the named axiom audit, and a concrete mapping
from each drawer to declarations and evidence. Reuse unchanged dependency
resolution and arithmetic evidence; rerun them if relevant inputs change.

## Submission

Work from this REVIEW.md and complete M1. Preserve drawer IDs, mark each
`addressed` beside its exact evidence, and rewrite this file as
`State: READY FOR REVIEW`, `Turn: reviewer`, with the full implementation
candidate revision. Commit the submission on top of that candidate. A chat
completion report alone is not a submission. M2 starts after M1 acceptance.
