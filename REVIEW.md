State: RETURNED
Turn: worker
Candidate: 6cd542b96c49355d783aa6c6acae88d907f2b209

# M0 returned: correct the proof contract and API map

M0 is not accepted. The submitted definitions and package build, but the
planned proof route does not yet establish the feasibility of the full
contract in [PROPOSAL.md](PROPOSAL.md) section 11. The corrections below are
M0 work on the plan, signatures and reconnaissance. They do not require
implementing M1–M3 or adding their conclusions as assumptions.

The candidate is the implementation revision above; `2313ee80cdb598ec1f53a88170f524db285d2036`
adds only the worker's review submission. This independent review inspects
the definitions, the entire proof plan, the reconnaissance and controls,
and verifies the source and build independently.

## Accepted foundation and source decision

Retain `Alg`, the embedded commutant and center, the exact two-condition
`Family.IsComplete`, and the product-coordinate realization with both
unitary equations and equality of embedded algebras. These definitions
supply no reconstruction certificate in the input. The concrete matrix-unit
route remains the selected approach; it needs the repairs below.

The user has published Anamnesis. Fresh Lake resolution fetched the pinned
`cee4f48b03d4c0a568c852da13966178b163b5ff` from the canonical SSH URL,
Amalgam `3c4d560721018ede2f9af7e01e91e95cfb076a1e`, mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`, and every remaining manifest
entry. The manifest was unchanged. Publication is closed; do not push or
modify any sibling repository.

Retain the Anamnesis candidate pin. I verified that its acceptance snapshot
`6f3f5e2395e1ae6b95e7033b5d62acf4139b74fe` changes only README, PLAN,
PROPOSAL and REVIEW, with identical Lean sources and package configuration.
Read the accepted qualifications from that snapshot. This source choice is
recorded in the proposal; it does not reopen Anamnesis's accepted results.

## Current corrections

### 1. Give the corner and ideal argument a valid dependency chain

PLAN S1 defines spectral projections using the ambient unital functional
calculus. S4 says it applies verbatim to corners, and S5 says spectral
projections of ideal elements lie in the ideal. These need different
statements. For `p = diag(1,0)` and `h = p`, the ambient zero spectral
projection is `1-p`, which lies outside the corner `C p`. An ideal does not
come with the identity whose existence S5 is trying to prove.

S5's alternative also invokes `C q C = C` while proving that nonzero
star ideals are the whole algebra; that is the conclusion being established.
It then invokes S6 at a maximal-rank projection `q`, although S6 requires
a minimal projection. The primary route leaves the decisive support and
maximal-rank step as unspecified `x + x*` arguments.

Required end state: distinguish ambient, corner and ideal functional
calculus, with the correct unit and zero-value conditions. Give one
noncircular argument that a finite-dimensional star ideal has a support
projection acting as its identity, and derive centrality and simplicity
from it. Spell out why a claimed larger projection belongs to the ideal
and increases rank. Remove the invalid alternative and account for every
hypothesis consumed by S6/S7. Also remove N2's claim that the automorphism
lemma directly supplies S8 for arbitrary multiplicities: S8's diagonal
matrix units can have rank greater than one.

Closure evidence: corrected lemma statements, proof arguments and ordered
dependencies in PLAN, including the proper-corner example above. Keep
future proofs in documentation at M0.

### 2. Commit to the actual star-algebra multiplication endpoint

PLAN R8, the planned `mulEquiv` signature and the risk entry reduce the
endpoint to an `AlgEquiv` and a formula on elementary tensors, leaving the
star structure to reviewer discretion. PROPOSAL section 6 already requires
an actual `StarAlgEquiv`. The source tensor algebra needs a well-defined
componentwise involution, including conjugation of scalar coefficients;
`PiTensorProduct.lift` consumes a complex-multilinear map, whereas
`(x_i) ↦ tprod (star x_i)` is conjugate-linear in each argument.

R8 also uses `Finset.prod` and `prod_mul_distrib` with values in a full
matrix algebra, whose multiplication is not commutative. Pairwise
commutation of selected factors does not supply a `CommMonoid` instance
for the ambient algebra.

Required end state: plan the componentwise tensor star and its laws, then
export `mulEquiv : (tensor_i a(i)) ≃⋆ₐ[C] End(H)` with the actual
multiplication computation law and star preservation on all tensors.
Use `Finset.noncommProd` with its commutation proof for the unordered
matrix product. Record the conjugate-scalar construction and its proof
route explicitly; do not retain a weaker optional endpoint. Justify that
the multiplication image is star-closed when using full star generation
for surjectivity.

Closure evidence: aligned obligation map, planned signatures and risk
entry, plus compiled reconnaissance of the actual lifting and product APIs.
The tensor-star implementation remains M2 work.

### 3. Repair the hypotheses and strength of the planned endpoints

The planned `realization_eq_iff_exists_localUnitary` has no `Nonempty I`
hypothesis, despite C3/N3 explaining why it is needed. It is false as written:
with no labels and one-dimensional ambient space, `F = 1` and `G = -1`
induce the same empty family, but the tensor product of an empty tuple of
local unitaries is `1`. The same boundary affects the quotient equivalence.
Keep the empty-label reconstruction base case separate from the nonempty
labelled uniqueness endpoint.

The control signatures also stop short of required conclusions:
`blockPair_mul_eq_zero` only states facts about `P` and `Q` in the ambient
algebra, without the nonzero element of the abstract tensor product and
its zero multiplication image; `leftQubit_fixed` states setwise algebra
preservation, whereas control 4 requires pointwise fixation of every
supplied observable.

Required end state: audit the planned endpoints against the proposal and
state the missing hypotheses and full conclusions. Include the explicit
control-3 multiplication map, tensor nonzeroness and kernel witness, and
control-4 pointwise law. Retain all positive-dimensional scalar slots.

Closure evidence: the revised signatures and proof dependencies, with the
empty-label counterexample recorded as the reason for the uniqueness
hypothesis. No additional generic classification is requested.

### 4. Make the trace and coordinate formulas well typed and correctly normalized

In R3, `E(b d) = (tr d / d) b` treats the matrix argument as an element of
`1_L ⊗ M_K`, while C7 assigns ordinary ambient trace. This is wrong when
`dim L > 1`: for `dim L = dim K = 2` and both matrix arguments the identity,
`E(1_4) = 1_4` but `Tr(1_4)/2 = 2`. Use distinct names and the trace of the
local `K` matrix in the averaging law.

B4–B8 and `coords` apply `Anamnesis.conjDensity` to `r.F`, but that API takes
a square `Matrix.unitaryGroup n C`; `r.F` is rectangular between different
index types. Likewise, the planned `thetaFor_eq` multiplies matrices
indexed by `Pi i, r.kappa i` directly with `Theta` indexed by
`r.kappa 0 × (r.kappa 1 × r.kappa 2)`. B0's reindexing is required in the
actual formula, not just in explanatory prose.

B10's `reindexLocal` changes the indices inside each fixed role; it does
not permute the roles. Operators and recovered states must transform by
ambient conjugation, while Markovness and CMI are invariant under simultaneous
transport. Write these as distinct laws.

Required end state: plan a rectangular density equivalence with positivity,
trace preservation, inverse and underlying-matrix laws; define the
right-associated coordinate map explicitly and use it consistently in all
bridge signatures. State the corrected local-trace averaging law and the
transport of the ordered role assignment through the appropriate coordinate
permutation. Attribute imported results at their real types and assign the
missing adapters to M3.

Closure evidence: consistent typed domains/codomains and computation laws,
the identity-matrix normalization check, and reconnaissance showing the
square-unitary and within-role limits of the imported APIs.

### 5. Correct the inventory and its evidence claims

The claimed absence of a matrix inner-product structure is false:
`Matrix.toMatrixInnerProductSpace` is in
`Mathlib/Analysis/Matrix/Order.lean`, with the compatible local seminormed
structure; at the identity matrix it supplies the Hilbert–Schmidt pairing.
This is not an instance to infer under an arbitrary matrix norm.

The useful `Basis.piTensorProduct` in
`LinearAlgebra/PiTensorProduct/Basis.lean` and `PiTensorProduct.finite` in
`LinearAlgebra/PiTensorProduct/Finite.lean` are missing from the inventory.
Together with `Module.finrank_eq_card_basis` and `Fintype.card_pi`, the
former gives the dimension route R8 needs without constructing an iterated
binary equivalence. Use that basis route for the dimension count.

The claim that all Anamnesis inventory rows are compiled is also too broad:
the submitted reconnaissance does not restate, for example,
`Theta_conjDatum`, `Theta_reindexDatum`, or `fiberLiftCongr`, despite relying
on them. The reviewer confirmed the two Theta laws exist; the issue is the
accuracy and coverage of the submitted evidence.

Required end state: record available declarations with their actual
hypotheses, label source-inspected and compiled evidence separately, and
qualify negative searches. Add focused compiled examples for the revised
route's decisive existing interfaces. Do not turn reconnaissance into
implementation or assert that a text search rules out all equivalent APIs.

Closure evidence: reconciled inventory, reconnaissance and proof route;
no unsupported absolute absence or coverage claims in the submission.

## Independent verification

- Fresh source resolution in an isolated directory with no package
  checkouts: `nix develop /home/typh/dev/merismos -c lake env lean --version`
  fetched every committed pin and reported Lean 4.33.1. The committed
  manifest remained byte-identical.
- After resolving sources, only dependency build caches were copied into
  that directory. No Merismos build artifacts were copied.
  `nix develop /home/typh/dev/merismos -c lake --rehash --wfail build`
  freshly compiled Family, both reconnaissance modules, Status and the root;
  3106 jobs completed with no warnings. This verifies fresh source resolution
  and a fresh root build, not recompilation of every dependency from source.
- `uv run scripts/controls.py`: 56/56 exact checks passed. Independent
  symbolic probes also confirmed the corner and averaging counterexamples.
- `nix flake check`: all seven candidate checks passed.
- Project Lean-source scan for `sorry`, `admit`, `axiom`, `native_decide`,
  `unsafe`, and `implemented_by`: no matches. This is a textual scan of the
  project, not an audit of all transitive imports.
- A disposable probe through `import Merismos` checked the API declarations
  cited above. `#print axioms` for `Anamnesis.entropy_gap`,
  `Anamnesis.markov_iff_cmi_eq_zero`, and
  `Anamnesis.Models.bell_completion_isEmpty` reported only `propext`,
  `Classical.choice`, and `Quot.sound`. This is a sampled dependency audit;
  there are no Merismos closing theorems at M0.

## Next submission

Work from this REVIEW.md and close all five corrections in M0. Preserve the
verified datum, the accepted sibling results and the full proposal scope.
Update the durable plan and any affected reconnaissance, run the root build,
exact controls, formatter and flake checks, and scan the submitted Lean
sources. The source-publication issue is already closed; repeat that check
only if dependency pins or source configuration change.

Commit the implementation candidate, then rewrite REVIEW.md as
`READY FOR REVIEW`, `Turn: reviewer`, with the exact candidate and evidence
for every correction. Merely replying in chat is not a submission. M1 opens
only after M0 is accepted unconditionally.
