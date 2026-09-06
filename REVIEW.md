State: RETURNED
Turn: worker
Candidate: cdb8e35cc5e5c4d0379d83f587149db77f8d2b94

# M0 returned: finish coordinate and evidence corrections

M0 is not yet accepted. Corrections 1–3 from the first review are closed.
The remaining work is confined to the existing coordinate expressions and
evidence claims in corrections 4–5. The repaired mathematical route does
not need another redesign, and M1–M3 implementation is not requested here.

The implementation candidate is the revision above; submission `8c5bd25e`
changes only REVIEW.md. The review covered the revised plan, both
reconnaissance modules, the control-script changes, the unchanged datum,
and the governing proposal. Passing the root build does not typecheck the
coordinate expressions that currently appear only in PLAN.

## Accepted foundation and closed corrections

Preserve the exact two-condition `Family.IsComplete`, product-coordinate
`Realization`, namespace and module separation. Family, Status, the root
imports, package configuration, toolchain and dependency manifest are
unchanged from the first review.

The Anamnesis source-publication issue remains closed. Retain the accepted
implementation pin `cee4f48b03d4c0a568c852da13966178b163b5ff`, its acceptance
qualifications at `6f3f5e2395e1ae6b95e7033b5d62acf4139b74fe`, and the
inherited Amalgam/mathlib pins. Fresh source resolution and a fresh root
build using only pinned dependency caches were independently verified in
the first review. No sibling publication or changes are needed.

- **1 closed:** S1/S1' distinguish ambient and non-unital spectral
  projections; S5 proves the support projection before S5' derives
  centrality and simplicity. The rank-increase argument now supplies the
  membership and orthogonality it needs, with no circular ideal argument.
  S6/S7 consume the correct hypotheses, and S8 retains multiplicities.
- **2 closed:** R8 constructs the intrinsic componentwise tensor star by
  conjugating basis coefficients, uses the noncommutative product, proves
  star preservation before using star generation, and ends in an actual
  `StarAlgEquiv`. The dimension argument uses the tensor-product basis.
  The source-inspected `noncommProd_mul_distrib` has precisely the
  cross-commutation condition for distinct slots that the route supplies.
- **3 closed:** the uniqueness and quotient endpoints require nonempty
  labels. The empty-label reconstruction base is separate. The planned
  control-3 endpoint includes the nonzero abstract tensor and its zero
  multiplication image; control 4 requires pointwise fixation.
- **4 partially closed:** the local-trace normalization and its controls
  are correct. The rectangular density equivalence, `triple`, and `Ftri`
  now give a viable bridge route. Ambient covariance and changes of role
  are distinguished. The three concrete expressions below remain wrong.
- **5 partially closed:** the matrix inner-product and tensor-basis APIs
  are correctly identified; the added Anamnesis transport and fiber
  examples restate their actual types. The remaining compiled-evidence
  claims below are unsupported by the submitted modules.

## Remaining correction 4 — Check coordinate expressions at their actual types

A disposable Lean probe through `import Merismos`, using arbitrary finite
index types, rejected all three expressions as written in PLAN:

1. **B3, association direction.** `X ⊗ₖ 1_C` has indices `(A × B) × C`.
   `Matrix.reindex (Equiv.prodAssoc A B C).symm …` reindexes in the opposite
   direction and cannot produce the required `A × (B × C)` matrix. The
   associator used for `reindex` must go from the source index to the target
   index. Keep `Matrix.reindex` distinct from contravariant `submatrix`.
2. **B7, factor-profile transport.** Given `e : ∀ i, κ i ≃ κ' i`,
   `Equiv.piCongrLeft e` is not an equivalence between the product profiles.
   `piCongrLeft` changes the base label type; this transport acts inside
   each factor. The required domain and codomain are
   `(∀ i, κ i) ≃ (∀ i, κ' i)`, with action `x ↦ fun i => e i (x i)`.
3. **B10b, role-permutation direction.** `Equiv.piCongrLeft κ σ` has type
   `(∀ i, κ (σ i)) ≃ (∀ i, κ i)`. The displayed reindexing of `r.F` needs
   the reverse direction to realize `a ∘ σ`. State and check the forward
   action `x ↦ fun i => x (σ i)`, and use that same convention for
   `r.reindex`, `permute`, and `coords_reindex`.

These are not additional bridge theorems. They are uses of existing
coordinate APIs whose directions determine whether the planned formulas
are meaningful. The rectangular adapter alone does not fix them.

Required end state: correct these expressions and their occurrences in
PLAN. Add three small compiled reconnaissance examples with the stated
domains/codomains, using generic factor types; show the corresponding
coordinate actions as well as the types. This is the missing verification
boundary: an imported declaration's availability does not check its use
inside a planned coordinate formula. Do not implement `Density.conjRect`,
`obsDatumEquiv`, or the later recovery theorems to close this item.

Closure evidence: the corrected PLAN expressions point to those compiled
examples, and the root build passes. Verify that equivalent profile and
role transports use the same orientation throughout the plan.

## Remaining correction 5 — Match evidence labels to actual examples

PLAN marks `PiTensorProduct.liftAlgHom` as compiled in both its inventory
and R8c, and marks `StarAlgEquiv.ofAlgEquiv` as compiled in R8g. Neither
name occurs in a proof/example in the submitted reconnaissance. Imports
alone do not meet the plan's definition of a compiled restatement. The
reviewer inspected both declarations in the pinned source: they exist with
the needed signatures, so this is an evidence gap, not an unavailable API.

Required end state: add focused compiled restatements of those two
interfaces, including the multiplicativity and star-preservation
hypotheses. Reconcile the ✓/§ labels with the actual examples; in
particular, give `Basis.piTensorProduct_apply` its own source-inspected
label unless it is restated. Change the status legend's absolute
"absent from every dependency" characterization of LOCAL to mean a planned
local proof for which no direct imported discharge was identified. Keep
the already qualified negative searches.

Closure evidence: every compiled-evidence claim is traceable to its exact
example; all other inspected declarations are labelled as source-inspected.
Update the submission's evidence list accordingly. No broader API census
or new mathematical implementation is needed.

## Independent verification

- `nix develop -c lake --rehash --wfail build`: success, 3112 jobs,
  with no warnings. This checks the compiled candidate, not the planned
  signatures in Markdown.
- `uv run scripts/controls.py`: 61/61 exact checks passed, including
  the new local-trace and proper-corner checks. These are matrix identities,
  not Lean proofs of the planned structure theorems.
- `nix flake check`: all configured checks passed; Nix reused cached
  results for this candidate.
- Project Lean-source scan for `sorry`, `admit`, `axiom`, `native_decide`,
  `unsafe`, and `implemented_by`: no matches. This remains a textual scan,
  not a transitive axiom audit. There are no Merismos closing theorems at M0.
- Comparison with the prior review confirms unchanged pins, manifest,
  Family, Status and root imports. The prior fresh-resolution evidence and
  sampled Anamnesis axiom audit remain applicable; neither was repeated.
- Disposable elaboration probe: the three coordinate expressions above
  fail with the stated domain/type mismatches. The relevant associator,
  dependent-function equivalences, tensor lift and star-equivalence
  constructor were also inspected in the pinned sources.

## Next submission

Work from this REVIEW.md and close only the remaining parts of corrections
4–5. Preserve the closed corrections and the complete proposal scope.
Update PLAN and the focused reconnaissance, run the root build, exact
controls, formatter and flake checks, and scan the submitted Lean sources.
Repeat dependency-resolution checks only if their source or pins change.

Commit the implementation candidate, then rewrite REVIEW.md as
`READY FOR REVIEW`, `Turn: reviewer`, with the exact candidate and evidence
for both remaining corrections. Merely replying in chat is not a
submission. M1 opens only after M0 is accepted unconditionally.
