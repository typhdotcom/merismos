State: READY FOR REVIEW
Turn: reviewer
Candidate: cdb8e35cc5e5c4d0379d83f587149db77f8d2b94

# M0 resubmitted: the five corrections are closed

This is the second M0 candidate for [PROPOSAL.md](PROPOSAL.md) section 11,
at the revision named above; this file is committed on top of it. The
accepted foundation of the first review is retained unchanged: the
definitions in `Merismos/Family.lean`, the exact two-condition
`Family.IsComplete`, the product-coordinate `Realization`, the Anamnesis pin
`cee4f48b` with its acceptance snapshot `6f3f5e23`, and the concrete
matrix-unit route. No sibling repository was touched. M0 still claims a
building package and a justified plan, and no Merismos theorem.

## Corrections and their closure evidence

### 1. Corner and ideal argument — CLOSED

PLAN route S now separates three functional calculi. S1 is the ambient
unital calculus on `D`. S1' is the non-unital calculus: for a subspace `C`
closed under products and star and a Hermitian `h ∈ C`, only the projections
for nonzero eigenvalues are in `C`, obtained from Lagrange polynomials with
zero constant term; the zero-eigenvalue projection is not claimed. The
proper-corner example `p = diag(1,0)`, `h = p`, whose ambient zero projection
`1 - p` lies outside `{p x p}`, is recorded at the head of route S and
checked in `scripts/controls.py` (two checks). S3 defines `CornerAlgebra p`
with its unit `p`, and S4–S8 are stated for it.

S5 is the noncircular support-projection lemma for a finite-dimensional star
algebra without a unit: a nonzero projection exists by S1' applied to
`x* x`; among projections in `I` take `q` of maximal rank; if `x ≠ q x` then
`y := x - q x ∈ I`, `h := y y* ∈ I` is nonzero with `q h = 0`, its
nonzero-eigenvalue projections `e` lie in `I` (S1', no constant term) and
satisfy `q e = e q = 0`, so `q + e ∈ I` is a projection of strictly larger
rank. The membership and the rank increase are spelled out. S5' derives
centrality of `q` and then simplicity from S5 and the scalar center of the
corner (S3); it consumes the support projection, not the conclusion. The
former alternative that invoked `C q C = C` and applied S6 at a maximal-rank
projection is removed.

S6 states its hypotheses in full: `e` minimal in the sense of S4, `x ∈ C`,
`x = x e`, `x ≠ 0`, plus the optional `x = q x` giving `v v* ≤ q`. S7 lists
every consumed lemma (S4, S5', S6, finiteness of rank) and shows where
`x = x e` and `x = q x` come from. S8 constructs `V_j` through an
orthonormal basis of `range e_11` and states explicitly that its diagonal
units have rank `m`, which may exceed one; N2 no longer claims to supply S8
and records that its rank-one argument needs multiplicity one.

### 2. Star-algebra multiplication endpoint — CLOSED

PLAN R8 is now a seven-step construction ending in
`mulEquiv : (⨂[ℂ] i, a i) ≃⋆ₐ[ℂ] Matrix n n ℂ`. R8a constructs the
componentwise star on the source through `Basis.piTensorProduct`:
`star t := Σ_p conj (B.repr t p) • ⨂ₜ i, star (b i (p i))`, with additivity,
conjugate-homogeneity, `star (tprod x) = tprod (star ∘ x)` (via
`MultilinearMap.map_sum_finset` and `Basis.piTensorProduct_repr_tprod_apply`),
involutivity and antimultiplicativity checked on elementary tensors, and the
resulting `StarRing`/`StarModule ℂ` instances. It records why
`PiTensorProduct.lift` cannot be used directly (complex-multilinear only).
R8b defines the product map with `Finset.noncommProd` and its commutation
proof from `a.Commuting`, with multilinearity from
`Finset.mul_noncommProd_erase`; `Finset.prod` is not used, and the text says
why. R8c lifts with `PiTensorProduct.liftAlgHom` using
`Finset.noncommProd_mul_distrib`. R8d proves star preservation on all
tensors. R8e uses R8d to show the range is star-closed before invoking full
star generation. R8f counts dimensions through `Basis.piTensorProduct`,
`Module.finrank_eq_card_basis` and `Fintype.card_pi`. R8g packages the
`StarAlgEquiv`. The obligation map, planned signatures (`star_tprod`,
`prodMap`, `mulEquiv`, `mulEquiv_tprod`, `mulEquiv_star`) and the risk entry
are aligned; the optional `AlgEquiv` endpoint is gone. The compiled
reconnaissance now restates `Basis.piTensorProduct`,
`piTensorProduct_repr_tprod_apply`, `PiTensorProduct.finite`,
`PiTensorProduct.lift`, `PiTensorProduct.liftAlgHom`, `Finset.noncommProd`,
`Finset.mul_noncommProd_erase`, `Module.finrank_eq_card_basis`,
`Fintype.card_pi`, `LinearMap.injective_iff_surjective_of_finrank_eq_finrank`
and `TensorProduct.star_tmul`.

### 3. Hypotheses and strength of the planned endpoints — CLOSED

`realization_eq_iff_exists_localUnitary` and `reconstructionEquiv` (with its
two computation laws) now carry `[Nonempty I]`, and N3, N4 and N6 state
where it is used. The empty-label counterexample (`I` empty, `n = Fin 1`,
`F = 1`, `G = -1`, `tensorUnitary` of the empty tuple is `1`) is recorded in
C3, in R4's base case `realization_of_isEmpty`, next to the theorem, and as
the planned model `Models.emptyLabels_nonunique`. The reconstruction base
case is separate from the uniqueness endpoint.

Control 3 now plans `Models.blockPair_mulMap` as
`Algebra.TensorProduct.lift` of the two inclusions with the commutation
proof, `blockPair_mulMap_tmul`, and `blockPair_tensor_kernel : (P ⊗ₜ Q ≠ 0) ∧ mulMap (P ⊗ₜ Q) = 0`, with the nonvanishing route through two
functionals. Control 4 now plans `leftQubit_fixed_pointwise : ∀ X ∈ leftQubit, (1 ⊗ₖ V) X (1 ⊗ₖ V)ᴴ = X`.
Scalar slots are retained, with `Models.scalarSlots_realization` checking
the profile `![2, 1, 1]`. `starAlgAut_matrix_inner` carries `[Nonempty K]`.

### 4. Trace and coordinate formulas — CLOSED

R3's averaging law is restated with distinct names:
`E(Y ⊗ₖ Z) = (Tr_K Z / card K) • (Y ⊗ₖ 1)` and
`E(b * (1 ⊗ₖ Z)) = (Tr_K Z / card K) • b`, with `Tr_K` the trace of the local
`K` matrix; C7 records that the ambient trace of `1 ⊗ₖ Z` is
`card L · Tr_K Z`. The identity-matrix check (`E(1) = 1` while
`Tr_{L×K}(1)/card K = 2`) and two further averaging checks are in
`scripts/controls.py`.

B3' plans `Density.conjRect F h₁ h₂ : Density ι ≃ Density κ` for rectangular
`F` with both unitary equations, with positivity from
`Matrix.PosSemidef.mul_mul_conjTranspose_same`, trace preservation, both
inverse laws, the underlying-matrix laws, and agreement lemmas with
`conjDensity` (square) and `reindexDensity` (index equivalence). C4 and B0
define `triple κ : (Π i, κ i) ≃ κ 0 × (κ 1 × κ 2)` and
`r.Ftri := reindex (triple r.κ) (refl) r.F`; every bridge signature uses
`Ftri` and `coords r := Density.conjRect r.Ftri`, including
`thetaFor_eq : thetaFor a h d = r.Ftriᴴ * Theta (obsDatumEquiv r d) * r.Ftri`.
B7 spells out how the imported square-unitary and within-role laws apply
after the agreement lemmas.

B10 is split: B10a states ambient covariance with operators conjugating
(`thetaFor_conj`, `recoverFor_conj`) and invariants invariant
(`markovFor_conj`, `cmiFor_conj`); B10b states role permutation as the
transport of the ordered role assignment through the coordinate permutation
`permute σ` (`coords_reindex`), explicitly distinguished from
`reindexLocal`, with no Markov relation asserted. The compiled
reconnaissance restates `conjDensity_val` at its square type,
`reindexDensity_val`, `localUnitary`, `reindexLocal` with within-role
equivalences, `Theta_conjDatum`, `Theta_reindexDatum`,
`markov_reindexLocal_iff`, `cmi_reindexLocal`, `isStarNormal_conj_iff`, the
two entropy invariances, and `mul_mul_conjTranspose_same` with a rectangular
`B`. The adapters are assigned to M3 in the obligation map.

### 5. Inventory and evidence claims — CLOSED

The false absence claim is removed; the inventory records
`Matrix.toMatrixInnerProductSpace` at `Analysis/Matrix/Order.lean:336` with
its `PosSemidef` weight and the `letI` seminormed structure, as a definition
rather than an instance, and it is compiled at weight `1`.
`Basis.piTensorProduct`, `PiTensorProduct.finite`,
`Module.finrank_eq_card_basis` and `Fintype.card_pi` are inventoried and
compiled, and R8f uses the basis route. Every inventory row now carries an
evidence label: ✓ for a compiled example in a reconnaissance module, § for
a declaration read at the stated path and line. The former "confirmed
absent" section is replaced by "Negative searches", listing the patterns
tried and stating that equivalent APIs under other names are not excluded,
with the route's independent fallback in each row. The Anamnesis rows that
were previously claimed as compiled but were not (`Theta_conjDatum`,
`Theta_reindexDatum`, `fiberLiftCongr`) now have compiled examples, the last
with its full signature and `fiberLiftCongr_apply_coe`.

## Evidence

- `nix develop -c lake build`: success, 3112 jobs, no warnings. The root
  imports `Family`, both reconnaissance modules and `Status`.
- `uv run scripts/controls.py`: `61/61 exact checks passed`, exit zero. These
  certify matrix and scalar identities, not theorems.
- `nix fmt` then `nix flake check`: all seven checks pass.
- Source scan of the project Lean files for `sorry`, `admit`, `axiom`,
  `native_decide`, `unsafe`, `implemented_by`: no matches. This is a textual
  scan of the project, not an audit of transitive imports; there is no
  Merismos closing theorem to axiom-audit at M0.
- Dependency pins and `lake-manifest.json` are unchanged from the accepted
  first candidate, so the reviewer's fresh-resolution check was not repeated.

## Requested verdict

Accept M0 as the contract and proof route, or return it with the corrections
required. Acceptance opens M1 (spatial structure of one observable algebra)
per PROPOSAL section 11.
