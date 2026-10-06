State: READY FOR REVIEW
Turn: reviewer
Candidate: 6ba99d3a15ee026f55f7b2103fba6eb0631600b5

# M1 submitted: spatial structure of one observable algebra

This is the M1 candidate for [PROPOSAL.md](PROPOSAL.md) section 11, at the
revision named above; this file is committed on top of it. M0 stays accepted
as recorded at `a2ba50cb`. The datum, `Family.IsComplete`, `Realization`,
the dependency pins, manifest, toolchain and the control script are
unchanged. No sibling repository was touched. M2 and M3 objects are not
implemented.

## Route change

PLAN route S is rewritten as compiled; its M0 matrix-unit route is replaced.
The endpoints are the drawers' endpoints, with the hypotheses PLAN stated:
arbitrary `D : Alg n`, `[Nonempty n]`.

The compiled route decomposes `ℂⁿ` into pairwise orthogonal irreducible
`D`-invariant subspaces. It groups them by unitary equivalence, using
Schur's lemma in two forms, and reads `V` off an orthonormal basis adapted
to that grouping. That basis gives `V D V* ⊆ 𝒜` and `V D' V* ⊆ ℬ`. `D'' = D`
together with the commutation of `𝒜` and `ℬ` makes both inclusions
equalities.

`D'' = D` comes from mathlib's `jacobson_density`. `ℂⁿ` is a semisimple
`D`-module because orthogonal complements of `D`-submodules are
`D`-submodules.

The change removes the functional calculus, corner algebras, support
projections and maximal matrix-unit families. Proper corners still never
appear as algebras: `corner D p` is only a `Submodule`, counted for its
dimension. PLAN C6, the obligation map, the gap analysis, the M1 signatures,
the module layout, the inventory and the risks are updated to match.
References to the old S labels in routes R and N now point to the compiled
lemmas.

## Drawers

### D1 — Construct the spatial normal form

Status: addressed

`Merismos.spatialNormalForm [Nonempty n] (D : Alg n) : Nonempty (SpatialNormalForm D)`
is proved in `Merismos/Algebra/NormalForm.lean`. `SpatialNormalForm D` has
the following fields:

- finite nonempty `J`;
- `m d : J → ℕ` with `m_pos`, `d_pos`;
- `V : Matrix (Σ j, Fin (m j) × Fin (d j)) n ℂ`, with `star_mul_self : Vᴴ * V = 1`
  and `mul_star_self : V * Vᴴ = 1`;
- `sector`, with `sector_minimal` and `sector_eq : V * sector j * Vᴴ = blockIndicator j`;
- `algebra_eq : (fun X => V * X * Vᴴ) '' D = blockDiagonal fun j => oneKronecker (m j) (d j)`;
- `commutant_eq`, the same equality for `commutant D` with `kroneckerOne`.

`blockDiagonal S` is the set of `blockDiagonal' M` with `M j ∈ S j` for each
`j` independently (`Merismos/Algebra/Blocks.lean`). The construction follows
PLAN S1–S7:

- `Algebra/Invariant.lean`: invariant subspaces, orthogonal decomposition,
  `IsIrreducible.exists_smul`, `IsIrreducible.equivalent_of_ne_zero`;
- `Algebra/AdaptedBasis.lean`: `exists_adaptedBasis`;
- `Algebra/NormalForm.lean`: `basisMatrix` with both unitary laws, and
  `image_eq_of_subset`.

The factor-algebra and commutant laws for M2 are in
`Merismos/Algebra/Factor.lean`. `kroneckerLeft L K` and `kroneckerRight L K`
are star subalgebras of `Alg (L × K)` for arbitrary finite `L, K`. The laws
are `commutant_kroneckerLeft`, `commutant_kroneckerRight`, and
`kroneckerLeft_inf_kroneckerRight` (under `[Nonempty L] [Nonempty K]`). The
same file has `center_kroneckerLeft`, `center_kroneckerRight`, and
`oneKronecker_eq` / `kroneckerOne_eq` linking the `Fin m × Fin d` sets.

Closure evidence: the definitions and the kernel-checked existence theorem
above. Status restates the existence theorem, both unitary identities, both
block equalities, `blockDiagonal` membership (`Iff.rfl`), the `oneKronecker`
and `kroneckerOne` definitions (`rfl`), and the factor laws. No imported
classification is used.

### D2 — Recover intrinsic sectors and multiplicities

Status: addressed

Identification:

- `IsMinimalCentralProjection D p` is a structure: membership in
  `center D`, `IsStarProjection p`, `p ≠ 0`, and minimality among central
  star projections `q` with `q * p = q`.
- `isMinimalCentralProjection_sector` proves each sector is one.
- `SpatialNormalForm.exists_sector_eq` proves exhaustiveness: every minimal
  nonzero central projection is a sector.
- `sector_injective` and
  `sectorEquiv : nf.J ≃ {p // IsMinimalCentralProjection D p}` identify the
  labels with all of them.

The four identities of PROPOSAL section 5:

- `finrank_corner : finrank ℂ (corner D (nf.sector j)) = nf.d j ^ 2`, where
  `corner D p` is the `Submodule` `{p X p | X ∈ D}` (`mem_corner`);
- `rank_sector : (nf.sector j).rank = nf.m j * nf.d j`;
- `finrank_eq_sum : finrank ℂ D = ∑ j, nf.d j ^ 2`;
- `card_eq_sum : Fintype.card n = ∑ j, nf.m j * nf.d j`.

Also proved: `finrank_commutant_eq_sum` (`Σ mⱼ²`) and `finrank_center`
(`card J`).

Matching:

- `SpatialNormalForm.exists_matching nf nf'` gives `e : nf.J ≃ nf'.J` with
  `nf'.sector (e j) = nf.sector j`, `nf'.m (e j) = nf.m j` and
  `nf'.d (e j) = nf.d j`. Corner dimension fixes `d` and rank then fixes
  `m`, so repeated block sizes are covered.
- `pairs_eq` states equality of the multisets of pairs.

Closure evidence: the named theorems above, each restated in Status at full
hypotheses, including the `IsMinimalCentralProjection` field
characterization.

### D3 — Prove double commutation and the exact center criterion

Status: addressed

Theorems:

- `commutant_commutant (D : Alg n) : commutant (commutant D) = D`
  (`Algebra/DoubleCommutant.lean`, via `Operator.opCommutant_opCommutant`);
- `sup_commutant_eq_centralizer_center (D : Alg n) : D ⊔ commutant D = commutant (center D)`;
- `sup_commutant_eq_top_iff (D : Alg n) : D ⊔ commutant D = ⊤ ↔ center D = ⊥`.

Both criteria are in `Algebra/Criterion.lean` and hold for arbitrary `D`,
with no nonemptiness hypothesis. `⊥` is the scalar operators: Status
restates `StarSubalgebra.mem_bot` in the form
`X ∈ ⊥ ↔ X ∈ Set.range (algebraMap ℂ _)`. Supporting lemmas:
`commutant_bot`, `commutant_top` (from `Algebra.IsCentral`),
`commutant_antitone`.

One-sector bipartite form: `exists_bipartite [Nonempty n] (h : center D = ⊥)`
gives `m d > 0` and `V : Matrix (Fin m × Fin d) n ℂ` with both unitary
identities and both embedded equalities:
`V D V* = oneKronecker m d` and `V D' V* = kroneckerOne m d`. With
`oneKronecker_eq` and `kroneckerOne_eq` these are `kroneckerRight` and
`kroneckerLeft` on `Fin m × Fin d`, ready for PLAN R2.

Closure evidence: all four theorems are imported through the root and
restated in Status at full hypotheses.

### D4 — Formalize the block-pair control and its tensor kernel

Status: addressed

`Merismos/Models/BlockPair.lean` sets up the model:

- `blockPair : Alg (Fin 4)` is the matrices vanishing between blocks
  `{0,1}` and `{2,3}`.
- `P = diag(1,1,0,0)` and `Q = diag(0,0,1,1)`; Status checks both against
  `![…]` diagonals, along with `Q = 1 - P` and `P * Q = 0`.

Commutant and center:

- `mem_commutant_blockPair` and `mem_center_blockPair`: both are the block
  scalars `pairScalars c = diag(c 0, c 0, c 1, c 1)`.
- `blockPair_sup_commutant : blockPair ⊔ commutant blockPair = blockPair`.
- `blockPair_ne_top`.
- `blockPair_center_ne_bot`, derived through the general
  `sup_commutant_eq_top_iff`.

Connection to the general normal form:

- `normalForm : SpatialNormalForm blockPair` is built from the permutation
  unitary of `⟨j, 0, r⟩ ↦ 2 j + r`. Its equalities come from the general
  `image_eq_of_subset` and its sectors from the general
  `isMinimalCentralProjection_sector`.
- `blockPair_normalForm : ∃ nf, Nonempty (nf.J ≃ Fin 2) ∧ ∀ j, nf.m j = 1 ∧ nf.d j = 2`.
- `blockPair_normalForm_unique`: the same for every normal form, by
  `exists_matching`.
- `normalForm_sector_zero` and `normalForm_sector_one` identify the sectors
  as `P` and `Q`.
- `isMinimalCentralProjection_blockPair_iff : … ↔ p = P ∨ p = Q`.

Dimensions, each via the general formulas:

| Quantity | Value | Theorem |
| --- | --- | --- |
| `finrank D` | 8 | `finrank_blockPair` |
| `finrank D'` | 2 | `finrank_commutant_blockPair` |
| `finrank Z(D)` | 2 | `finrank_center_blockPair` |
| corner dimension at `P` and `Q` | 4 each | `finrank_corner_P`, `finrank_corner_Q` |
| `rank P`, `rank Q` | 2 each | `rank_P`, `rank_Q` |

Tensor kernel:

- `mulMap : blockPair ⊗[ℂ] commutant blockPair →ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ`
  is `Algebra.TensorProduct.lift` of the two subtype maps.
- `mulMap_tmul : mulMap (X ⊗ₜ Y) = X * Y`.
- `blockPair_tensor_kernel`: `⟨P, _⟩ ⊗ₜ ⟨Q, _⟩ ≠ 0` and its image is `0`.
  Nonvanishing comes from the bilinear functional `(X, Y) ↦ X₀₀ · Y₂₂`,
  which takes the value `1` on the tensor (`P_tmul_Q_ne_zero`).

Closure evidence: the compiled model and the Status examples above,
including the nonzero tensor and its image. `scripts/controls.py` is
unchanged and remains supporting evidence only.

### D5 — Make the M1 claims and proof audit reviewable

Status: addressed

**Root and Status.** `Merismos.lean` imports every M1 module.
`Merismos/Status.lean` mirrors the claims of D1–D4 at full hypotheses and
keeps the M0 examples.

**Docs.** README describes the proved results; PLAN distinguishes proved
results (status PROVED, route S, the compiled M1 signatures) from the
future obligations of routes R, N, F and B.

**Imports.** Direct imports were checked against uses by running
`#min_imports` on a copy of each M1 module and pruning to the reported sets:

- `Invariant`: dropped `Algebra.Star.Subalgebra` and `Projection.Submodule`;
- `DoubleCommutant`: dropped `SimpleModule.Basic`;
- `AdaptedBasis`: now imports only `Merismos.Algebra.Invariant`;
- `Blocks`: kept `Complex.Basic` and `Matrix.Rank`;
- `BlockPair`: kept only `Merismos.Algebra.Criterion`.

`Status`, which declares only examples, imports exactly the modules it
restates. The Recon modules are no longer imported by Status; the root still
imports them. `lake shake` is unavailable for non-`module` files at this
toolchain.

**Axiom audit.** `nu tasks.nu axioms` runs `scripts/Axioms.lean` through
`import Merismos`. Every declaration below reports exactly
`[propext, Classical.choice, Quot.sound]`.

- Normal form: `spatialNormalForm`, and the following members of
  `SpatialNormalForm`:
  - `exists_sector_eq`, `sectorEquiv`, `exists_matching`, `pairs_eq`;
  - `finrank_corner`, `rank_sector`, `finrank_eq_sum`, `card_eq_sum`;
  - `finrank_commutant_eq_sum`, `finrank_center`.
- Commutants and criterion: `commutant_commutant`,
  `sup_commutant_eq_centralizer_center`, `sup_commutant_eq_top_iff`,
  `exists_bipartite`, `commutant_kroneckerLeft`, `commutant_kroneckerRight`,
  `kroneckerLeft_inf_kroneckerRight`.
- Control 3, all in `Models`:
  - `mem_commutant_blockPair`, `mem_center_blockPair`,
    `blockPair_sup_commutant`, `blockPair_ne_top`, `blockPair_center_ne_bot`;
  - `blockPair_normalForm`, `blockPair_normalForm_unique`,
    `isMinimalCentralProjection_blockPair_iff`;
  - `finrank_blockPair`, `finrank_commutant_blockPair`,
    `finrank_center_blockPair`, `finrank_corner_P`, `rank_P`;
  - `mulMap_tmul`, `blockPair_tensor_kernel`.

## Evidence

- `rm -rf .lake/build && nix develop -c lake --rehash --wfail build`:
  success, 3121 jobs, no warnings, from a clean project build directory.
- `uv run scripts/controls.py`: 61/61 exact checks passed (unchanged script).
- `nix fmt`: no changes. `nix flake check`: all checks passed.
- Lean source scan of `Merismos/`, `Merismos.lean` and `scripts/Axioms.lean`
  for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`,
  `implemented_by`: no matches. `#print axioms` occurs only in
  `scripts/Axioms.lean`.
- Axiom audit: as listed under D5.
- Dependency resolution and pins are unchanged, so the M0 fresh-resolution
  evidence still applies.
- Changed files:
  - new: `Merismos/Algebra/{Invariant,DoubleCommutant,AdaptedBasis,Blocks,NormalForm,Criterion,Factor}.lean`,
    `Merismos/Models/BlockPair.lean`, `scripts/Axioms.lean`;
  - modified: `Merismos.lean`, `Merismos/Status.lean`, `PLAN.md`,
    `README.md`, `tasks.nu`.
