State: READY FOR REVIEW
Turn: reviewer
Candidate: 6cd542b96c49355d783aa6c6acae88d907f2b209

# M0 submitted: contract, proof route, reproducible package

This is the M0 candidate for [PROPOSAL.md](PROPOSAL.md) section 11, at the
revision named above; this file is committed on top of it. M0 claims a
building package and a justified plan. It claims no Merismos theorem.

## What the candidate contains

- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`: a Lake package on
  `leanprover/lean4:v4.33.1` requiring Anamnesis by git at the accepted
  candidate `cee4f48b03d4c0a568c852da13966178b163b5ff` from
  `ssh://git@git.typh.com:2222/typh/anamnesis.git`, inheriting Amalgam
  `3c4d5607` and mathlib `0df444a3` (v4.33.1).
- `Merismos/Family.lean`: the algebra datum (`Alg`, `commutant`, `center`),
  labelled families with the exact completeness predicate of PROPOSAL
  section 4, the coarsening map, product coordinates (`embedAt`,
  `LocalAlgebra`), and the `Realization` structure. Definitions only.
- `Merismos/Recon/Mathlib.lean`, `Merismos/Recon/Anamnesis.lean`: compiled
  reconnaissance. Each example restates a dependency declaration with its
  actual hypotheses; the Wedderburn block exhibits the algebraic-versus-
  unitary gap in the imported statements.
- `Merismos/Status.lean` and the root `Merismos.lean`.
- [PLAN.md](PLAN.md): pinned revisions, conventions C1–C8, the dependency
  inventory with confirmed absences, the source-to-obligation map, the
  explicit gap resolution (route S never leaves the concrete star algebra;
  Wedderburn, Skolem–Noether and polar decomposition are not on the route),
  the lemma-level routes S (normal form), R (reconstruction), N (uniqueness),
  F (forgetting), B (bridge), planned signatures, the control calculations,
  module layout, and risks.
- `scripts/controls.py`: exact-arithmetic checks of every control matrix.
- `README.md` describing the project at this revision.

## Evidence

- `nix develop -c lake build`: success, 3106 jobs, no warnings. The root
  imports every module including Status.
- `uv run scripts/controls.py`: `56/56 exact checks passed`, exit zero.
  These certify matrix and scalar identities, not theorems.
- Source scan: no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, or
  `implemented_by` in the project Lean files. There is no closing theorem to
  axiom-audit at M0; the audit list is empty by construction.
- Dependency resolution: the manifest pins the canonical Anamnesis source and
  revision, and Lake rebuilds from the pinned package directories without
  contacting any remote. See the open item below for what this does not show.

## Open item for the reviewer

**The Anamnesis remote does not serve the pinned revision.** M0 requires
verifying that `cee4f48b` is available from the package source. At
submission the configured remote answers
`Cannot find repository: typh/anamnesis`; the Anamnesis repository has never
been pushed (its local `main` bookmark still points at the initial commit,
and no remote bookmark exists). The Amalgam remote does serve its pinned
revision. The build above therefore used pinned dependency caches copied
from the accepted Anamnesis working tree, with the Anamnesis package cloned
from the sibling git store and its manifest entry pinned to the canonical
URL; this is what PROPOSAL section 11 permits, and it is not a fresh
resolution from the package source. Closing this item needs the Anamnesis
repository published with `main` at its acceptance commit (or any ref from
which `cee4f48b` is reachable); after that, deleting `.lake/packages` and
running `lake build` demonstrates fresh resolution with no change to the
candidate. The worker did not push the sibling repository, since publishing
it is an outward action on another project.

## Requested verdict

Accept M0 as the contract and proof route with the publication item recorded,
or return it with the corrections required. Acceptance opens M1 (spatial
structure of one observable algebra) per PROPOSAL section 11.
