State: READY FOR WORK
Turn: worker
Candidate: —

# M1 accepted; M2 — Reconstruct the labelled subsystem structure

M1 candidate `6ba99d3a15ee026f55f7b2103fba6eb0631600b5`, submitted at
`9e6358f2`, is accepted unconditionally. It establishes the spatial structure
of every supplied embedded observable algebra required by PROPOSAL section 5
and closes control 3. No M1 correction remains.

## Closed drawers and route decision

- D1 closed: `spatialNormalForm` constructs the finite positive sector data,
  both unitary identities and both embedded block equalities. `blockDiagonal`
  permits independent block choices. `Algebra/Factor.lean` supplies the
  bipartite factor and commutant laws for arbitrary finite factor indices.
- D2 closed: `sectorEquiv` identifies all minimal nonzero central projections;
  the four dimension identities, `exists_matching` and `pairs_eq` recover
  and match both integers, including repeated block sizes.
- D3 closed: double commutation and both center criteria hold for arbitrary
  `D`, even without nonemptiness; `exists_bipartite` gives the required
  positive one-sector form on nonempty ambient spaces.
- D4 closed: the block-pair model proves the specified embedded algebras,
  sectors and dimensions through the general results. Its actual tensor
  multiplication map kills `P ⊗ₜ Q`, whose nonvanishing is proved by a
  bilinear functional taking value `1` on it.
- D5 closed: the root and Status expose the delivered claims, the proof
  record describes the compiled route, and the executable axiom audit names
  the closing declarations. Public status is updated in this review revision.

The new proof route is accepted. PROPOSAL section 3 explicitly permits
"Equivalent routes ... with an explicit dependency map." PLAN route S and
its source map provide that map. Orthogonal complements establish
semisimplicity; Jacobson density establishes double commutation independently
of the normal form. Schur's lemma supplies unitary intertwiners between
irreducible summands. The adapted orthonormal basis gives both block
inclusions, and double commutation upgrades them to equalities. This
establishes the full spatial endpoint without the old intermediate
matrix-unit construction. Restoring that construction is not an obligation.

## Independent verification

- Read the M1 definitions, proof chain, model and Status statements against
  PROPOSAL section 5 and drawers D1–D5. In particular, neither
  `spatialNormalForm` nor double commutation assumes the conclusion or a
  scalar-center hypothesis.
- `nix develop -c lake --rehash --wfail build`: passed, 3121 jobs, no warnings.
- `nix develop -c nu tasks.nu axioms`: all 33 declarations listed in
  `scripts/Axioms.lean`, through `import Merismos`, report exactly
  `propext`, `Classical.choice`, `Quot.sound`.
- Case-sensitive project Lean-source scan, including `scripts/Axioms.lean`,
  for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`:
  no matches. This is a source scan; the transitive axiom evidence is the
  named audit above.
- `nix fmt` and all seven `nix flake check` checks pass on this review revision.
- The datum, dependency pins, manifest, toolchain and exact-arithmetic script
  are unchanged from accepted M0. Reuse the prior fresh-resolution evidence
  and 61/61 exact checks. The script is supporting evidence, separate from
  the now-proved control-3 theorems.

## Objective and accepted foundation

Complete M2 of PROPOSAL section 11: pairwise commuting labelled algebras
that generate the full ambient algebra are precisely the embedded tensor
factors of a unitary realization. Recover their dimensions and grouped
commutants, prove the actual tensor multiplication star-isomorphism, and
identify the exact local-unitary and permutation freedom. Formalize what
forgetting the family loses, including the universal equivariant-choice
obstruction.

PROPOSAL sections 4, 6, 7 and 9 own the contract. PLAN routes R, N and F,
its planned signatures, controls 1, 2 and 4, and boundary cases own the
implementation map. M0 and M1 remain accepted. Preserve their capabilities,
`Family.IsComplete` as exactly commutation plus generation, the supplied
embedding, positive-dimensional scalar slots, the orientation of
`Realization.F`, and the pinned dependencies. Do not change sibling projects.

Use `exists_bipartite`, the factor laws and the new double-commutant API
where they discharge obligations. Proof choices may change, including a
substantial route replacement, provided the full endpoint and hypotheses
are preserved and PLAN records the actual dependency map. The physical
state/recovery bridge remains M3. Do not add an independent operator-algebra
library beyond what these milestones consume.

## Current drawers

### D6 — Prove completeness exactly characterizes realizations

Status: open

Implement the product-coordinate star-algebra maps and their laws, then
prove both `a.IsComplete → Nonempty (Realization a)` and the converse.
Derive factorhood, member dimensions, the ambient product dimension, mutual
commutants and all three grouped join/intersection/complement laws of
PROPOSAL section 6. In the splitting argument, prove that the remaining
members generate the entire multiplicity algebra before recursing.

Closure evidence: named general theorems and Status examples at the full
finite-index hypotheses. Preserve single labels and repeated scalar slots.
The recursion's empty-label case must explicitly show `card n = 1` for a
complete family on nonempty `n` and construct its realization. Completeness
must not acquire a factorization or injectivity certificate as input.

### D7 — Construct the actual multiplication star-isomorphism

Status: open

Supply the intrinsic componentwise involution on the finite tensor product
of the member algebras, with lawful star instances and the elementary-tensor
star law. A type synonym is permitted. Prove an actual
`(⨂[ℂ] i, a i) ≃⋆ₐ[ℂ] Matrix n n ℂ` for a complete family, its computation
as the unordered product on elementary tensors, and star preservation on
all tensors. Show bijectivity; an abstract isomorphism with no computation
law does not close this drawer.

Closure evidence: the source star laws and multiplication equivalence,
including the elementary-tensor formula, through the root and Status. Do
not define the source involution merely by transport from the target.
PLAN R8 supplies a justified route; commutation must justify any unordered
product in the noncommutative ambient algebra.

### D8 — Prove the exact local-unitary freedom and gauge kernel

Status: open

After matching factor dimensions, prove both directions of
`induced F = induced G ↔ ∃ u, G = tensorUnitary u * F`, including the
normalizer statement for every unitary preserving the labelled local
algebras. Carry `[Nonempty I]` where the residual scalar phase is absorbed.
Prove that the tensor-unitary kernel is exactly scalar phase tuples with
product one, and that its image acts freely on realization maps. Scalar
slots remain part of these statements.

Closure evidence: the normalizer, uniqueness and kernel theorems with
explicit hypotheses, the free action, and the empty-label counterexample
showing why uniqueness needs nonempty labels. No faithfulness claim about
the unquotiented product of unitary groups is permitted.

### D9 — Package reconstruction and its coordinate transports

Status: open

At a fixed positive profile, package the actual induced-family map as the
reconstruction equivalence of PLAN N6, with the family-side dimension
constraints. Prove both round trips and the induced-algebra computation
law. Include the orbit/fiber identification specified there.

Prove ambient conjugation and label relabelling covariance, transporting a
varying profile along with its labels. Retain the checked orientation:
`σ : I' ≃ I` realizes `a ∘ σ` through `(piCongrLeft κ σ).symm`; profile
matching uses `piCongrRight`. At a fixed profile, prove that forgetting
labels adds exactly the equal-dimension permutation operators to the local
unitary freedom. State this using the image of the operations so repeated
scalar slots do not create a false faithfulness claim or get deleted.

Closure evidence: the equivalence with its actual maps and computation
laws, both round trips, and the ambient/label/permutation theorems. An
existence-only bijection or equality of total dimensions is insufficient.

### D10 — Formalize controls 1, 2, 4 and the boundary cases

Status: open

Prove the models in PLAN through the public definitions and general M2
results:

- Control 1: the qubit–qutrit factors, profile `(2,3)`, explicit standard
  realization and reconstruction round trips.
- Control 2: CNOT's two conjugation formulas, complete standard and
  conjugated families, the distinguishing non-membership certificates,
  and inequivalence even after label exchange.
- Control 4: the supplied `M₂ ⊗ 1₄` has `(m,d) = (4,2)`; the two complete
  refinements share this same algebra and differ. Prove pointwise fixation
  of every element of the supplied algebra under `1 ⊗ V` for every
  multiplicity-space unitary `V`.
- Boundary cases: single label, full algebras that generate but fail
  commutation, repeated scalar slots with profile `(2,1,1)`, dimension one,
  and the empty-label uniqueness counterexample from D8.

Closure evidence: compiled model theorems and corresponding Status examples.
Reuse the accepted block-pair model for commutation without generation.
The arithmetic checks alone do not establish any of these Lean statements.

### D11 — Prove the loss of information and universal symmetry obstruction

Status: open

Prove that `forget` returns `⊤` for every complete family and is not
injective even at the fixed profile `(2,2)`, using control 2. Then, for
*every* complete family at this profile, prove some ambient unitary moves
it even modulo label exchange. Transport the concrete witness through
reconstruction, or give an equally general proof. Derive the absence of an
equivariant choice of that family from the embedded full algebra alone.

Closure evidence: the fixed-profile non-injectivity and universally
quantified obstruction theorems. Moving only the standard family does not
exclude an invariant choice elsewhere. No claim of noncomputable-choice
impossibility is intended.

### D12 — Keep M2 claims, imports and proof evidence reviewable

Status: open

Export the results through the root, mirror load-bearing claims in Status,
and update README and PLAN to distinguish implemented results from M3
obligations. Check direct imports against uses. Extend `scripts/Axioms.lean`
to audit the closing reconstruction, multiplication, normalizer, gauge,
transport, obstruction and model declarations through `import Merismos`;
record exact names and transitive axioms. Only `propext`, `Classical.choice`
and `Quot.sound` are permitted.

Closure evidence: root build with warnings treated as errors, formatter,
all flake checks, source scan, named axiom audit, and a mapping of every
drawer to statements and evidence. Reuse unchanged dependency-resolution
and arithmetic evidence; rerun them when relevant inputs change.

## Submission

Work from this REVIEW.md and complete M2. Preserve D6–D12, mark each
`addressed` with exact evidence, and rewrite this file as
`State: READY FOR REVIEW`, `Turn: reviewer`, with the full implementation
candidate revision. Commit the submission on top of that candidate. Merely
replying in chat is not a submission. M3 starts after M2 acceptance.
