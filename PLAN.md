# Merismos proof plan

This is the proof record for [PROPOSAL.md](PROPOSAL.md): pinned revisions,
conventions, the dependency inventory against the pinned mathlib, Amalgam and
Anamnesis, the source-to-obligation map, the proof route for the spatial normal
form, reconstruction and the normalizer theorem, the planned signatures, and
the exact control calculations. PROPOSAL.md owns the contract, README.md
describes the built results, and `REVIEW.md` carries the coordination state.

Built status at this revision: M0. The compiled content is the algebra datum,
the completeness predicate, the realization structure
(`Merismos/Family.lean`), two reconnaissance modules, and the Status manifest.
No Merismos theorem is proved. Every lemma named under [Proof route](#proof-route)
is an obligation of the milestone in its status column, not a result.

## Pinned revisions

| Component | Revision |
| --- | --- |
| Lean toolchain | `leanprover/lean4:v4.33.1` |
| mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` (v4.33.1), inherited |
| Amalgam | `3c4d560721018ede2f9af7e01e91e95cfb076a1e`, inherited through Anamnesis |
| Anamnesis | `cee4f48b03d4c0a568c852da13966178b163b5ff`, the accepted N4 candidate; required directly in `lakefile.toml` |

Anamnesis is required by git from `ssh://git@git.typh.com:2222/typh/anamnesis.git`
at the accepted candidate revision; mathlib and Amalgam are inherited from it, so
the whole chain elaborates against one Lean/mathlib pair. The accepted revision
is the candidate `cee4f48b`; the acceptance commit `6f3f5e23` changed only
documentation, and pinning the candidate keeps the package identical to what the
Anamnesis reviewer audited.

**Dependency-source finding (M0).** The configured Anamnesis remote does not
currently serve the pinned revision: at the time of this plan
`ssh://git@git.typh.com:2222/typh/anamnesis.git` answers
`Cannot find repository: typh/anamnesis`, while the Amalgam remote serves
`3c4d5607` and its local `main` bookmark is pushed. The Anamnesis repository
has never been pushed: its local `main` still points at its initial commit and
no remote bookmark exists. The build recorded in `REVIEW.md` therefore used
pinned dependency caches: the package checkouts of the accepted Anamnesis
working tree were copied into `.lake/packages`, and the Anamnesis checkout was
cloned from the sibling's git store and then pinned in `lake-manifest.json` to
the canonical URL. Lake does not contact a remote when a package directory is
already at the manifest revision, so the manifest is the final contract while
the cache stands in for the unpublished remote. Fresh resolution from the
canonical source is blocked until the Anamnesis repository is published with
`cee4f48b` reachable; this is the single open M0 item and is recorded in
`REVIEW.md`.

## Status legend

- **AVAILABLE** — a mathlib, Amalgam or Anamnesis declaration discharges the
  obligation directly, in the form quoted.
- **LOCAL** — routine, absent from every dependency, so Merismos states and
  proves it.
- **LOCAL-HEAVY** — substantive theorem work with no formal source in the
  pinned dependencies.

## Sources and notation

- **ZLL** — Zanardi, Lidar, Lloyd, *Quantum tensor product structures are
  observable-induced*, arXiv:quant-ph/0308043v1. Note 11 fixes the algebra
  convention: subalgebras are unital and closed under adjoints, generated
  algebras are the smallest such containing the generators. Proposition 1
  states that a family of pairwise commuting subalgebras that generate the
  full algebra, with the algebraic tensor identification
  `⊗ᵢ Aᵢ ≅ End(H)` taken as part of the hypothesis (their completeness
  axiom), induces a tensor product structure; note 17 says the isomorphism is
  "induced by" Wedderburn. Merismos derives the tensor identification from
  commutation and generation alone (route R below) and proves the unitary,
  not merely algebraic, form.
- **Zanardi** — *Virtual Quantum Subsystems*, arXiv:quant-ph/0103030v2.
  Equation (2) is the representation decomposition
  `H ≅ ⊕ⱼ Cᵐʲ ⊗ Cᵈʲ`, `A ≅ ⊕ⱼ 1ₘⱼ ⊗ M_{dⱼ}`, `A' ≅ ⊕ⱼ M_{mⱼ} ⊗ 1_{dⱼ}`. The
  paper asserts it as standard; route S below is its proof at the level of
  matrix units, and the three notions it conflates in passing — abstract
  algebra isomorphism, concrete representation, unitary realization — are
  kept apart by conventions C2–C5.
- **Davidson** — *C\*-algebras by example*, III.1 (finite-dimensional
  C\*-algebras), for the textbook argument behind route S: central
  projections, minimal projections, matrix units, and the multiplicity
  decomposition. Only the finite-dimensional, concrete case is used, and
  every step is re-derived below in matrix form.

`Mₙ` abbreviates `Matrix n n ℂ`, `D'` the commutant, `Z(D) = D ∩ D'`,
`a(S)` the join of the members with labels in `S`. Kronecker products of
matrices are `⊗ₖ`. Statements about `dim` are complex dimensions
(`Module.finrank ℂ`).

## Conventions

### C1 — Index types and the ambient algebra

Universe-`0` index types `n : Type` with `[Fintype n] [DecidableEq n]`, and
`[Nonempty n]` where positive dimension is needed. The ambient Hilbert space is
`n → ℂ` with its standard inner product, `End(H)` is `Matrix n n ℂ`, star is
`conjTranspose`, `Alg n := StarSubalgebra ℂ (Matrix n n ℂ)`. This is the same
coordinate choice as Anamnesis C1 and is what makes the bridge (route B) a
matter of reindexing rather than of a second operator library. The orthonormal
coordinate independence PROPOSAL section 10 asks for is proved as covariance
under ambient unitary conjugation (route N), not by working basis-free.

### C2 — Commutant and center

`commutant D := StarSubalgebra.centralizer ℂ (D : Set (Matrix n n ℂ))` and
`center D := D ⊓ commutant D`, both embedded in the same `Alg n`. Since `D` is
star-closed, `StarSubalgebra.mem_centralizer_iff` reduces to plain commutation
with every element of `D`. `Merismos/Family.lean` has both definitions.

### C3 — Labelled families and completeness

`Family I n := I → Alg n`. `Family.Commuting a` is pairwise commutation of
elements of distinct members; `Family.generated a := ⨆ i, a i` is the join in
the complete lattice of star subalgebras, which is the unital star algebra
generated by the union; `Family.IsComplete a := a.Commuting ∧ a.generated = ⊤`.
This is exactly PROPOSAL section 4's predicate. The label type `I` carries
`[Fintype I] [DecidableEq I]` wherever product coordinates are formed; the
predicate itself needs neither. `Nonempty I` is a hypothesis of individual
theorems (the phase absorption in route N), not of the datum.

### C4 — Product coordinates

Given factor index types `κ : I → Type`, each with `Fintype`, `DecidableEq`
and `Nonempty`, the tensor product `⨂ᵢ Kᵢ` is represented by
`Matrix (Π i, κ i) (Π i, κ i) ℂ`: the product of all factor indices, with no
association or ordering convention to fix at all. The local factor algebra is
`LocalAlgebra κ i := StarAlgebra.adjoin ℂ (Set.range (embedAt κ i))` where
`embedAt κ i Y` is the matrix `(x, y) ↦ if (∀ j ≠ i, x j = y j) then Y (x i) (y i) else 0`.
That the range of `embedAt κ i` is already a star subalgebra (so the adjoin is
literally the image) is lemma R0 below.

The binary form `Matrix (m × d) (m × d) ℂ` with `⊗ₖ` is used inside proofs
(route S produces one block `L ⊗ ℂᵈ` at a time; route R peels one label at a
time through `Equiv.piSplitAt i κ : (Π j, κ j) ≃ κ i × Π j : {j // j ≠ i}, κ j`).
For the Anamnesis bridge the three-label case is reindexed to the
right-associated `κ 0 × (κ 1 × κ 2)` by `Fin.consEquiv` applied twice (lemma B0).

### C5 — Realizations

`Realization a` bundles `κ`, its instances, a matrix
`F : Matrix (Π i, κ i) n ℂ` with `Fᴴ * F = 1` and `F * Fᴴ = 1`, and
`local_eq : ∀ i, (fun X => F * X * Fᴴ) '' (a i) = LocalAlgebra κ i` as sets.
The orientation is PROPOSAL section 4's: `F` sends ambient vectors to tensor
coordinates and `F a(i) F* = LocalAlgebra`. Equality of embedded sets is
chosen over an equality of `StarSubalgebra.map` images so that the definition
carries no proof that conjugation by a rectangular unitary is a star algebra
map; that is lemma R0' and is used, not assumed.

The dimension profile of a realization is `i ↦ Fintype.card (κ i)`. Two
realizations are compared after identifying profiles by index equivalences
`κ i ≃ κ' i`, transported with `Matrix.reindexAlgEquiv`; this is the
"matching factor dimensions" of PROPOSAL section 6.

### C6 — Spatial normal form data

For a single `D : Alg n`, the normal form is a finite sector type `J`,
multiplicity index types `L j` and block index types `K j` (with
`m j = card (L j)`, `d j = card (K j)`), and a unitary
`V : Matrix (Σ j, L j × K j) n ℂ` with `V D V* = ⨁ⱼ 1 ⊗ M_{K j}` and
`V D' V* = ⨁ⱼ M_{L j} ⊗ 1`, block diagonally. Sectors are identified with the
minimal nonzero central projections `p j ∈ Z(D)` by `V p_j V* =` the indicator
of the `j`-th summand. The corner `p_j D p_j` is a subspace (not a unital
subalgebra) of `Matrix n n ℂ`, and its dimension and the rank of `p_j`
recover `(m_j, d_j)`.

### C7 — States, restriction, and trace normalization

A state on an observable algebra `A : Alg n` is `ω : A →ₗ[ℂ] ℂ` with `ω 1 = 1`
and `ω (star X * X)` real and nonnegative. Restriction along `A ≤ B` is
precomposition with `StarSubalgebra.inclusion`. The global state of a density
`ρ` is `X ↦ (ρ * X).trace` with ordinary trace. Every density-representative
statement is on the factor coordinates `κ A × κ B` etc. of a realization, with
ordinary trace there; an ambient density extending a local state `σ` is
`(1/m) 1ₘ ⊗ σ`, never `1ₘ ⊗ σ`. This is Anamnesis's convention and route B
never renormalizes.

### C8 — Transport

Ambient conjugation by `U ∈ unitaryGroup n ℂ` acts on families by
`i ↦ U a(i) U*` and on realizations by `F ↦ F U*`. Relabelling by `σ : I ≃ I'`
acts by precomposition and transports profiles. Local unitaries
`u : Π i, unitaryGroup (κ i) ℂ` act on product coordinates through
`⨂ᵢ uᵢ`, defined as the matrix `(x, y) ↦ Π i, uᵢ (x i) (y i)`, and on
realizations by left composition. Every invariance claim in routes N and B is
a covariance law for these three actions.

## API inventory

Every entry below was confirmed at the pinned mathlib either by a compiled
`example` in `Merismos/Recon/Mathlib.lean` (marked ✓) or by reading the source
at the stated path. Paths are relative to the mathlib checkout root.

### Structure theory of finite-dimensional algebras

| Declaration | File | Exact form / hypotheses |
| --- | --- | --- |
| `IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed` ✓ | `RingTheory/SimpleModule/IsAlgClosed.lean:17` | `[Field F] [IsAlgClosed F] [Ring R] [Algebra F R] [IsSimpleRing R] [FiniteDimensional F R] → ∃ n (_ : NeZero n), Nonempty (R ≃ₐ[F] Matrix (Fin n) (Fin n) F)`; bare algebra equivalence |
| `IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed` ✓ | same file, line 27 | `[IsSemisimpleRing R] [FiniteDimensional F R] → ∃ n (d : Fin n → ℕ), (∀ i, NeZero (d i)) ∧ Nonempty (R ≃ₐ[F] Π i, Matrix (Fin (d i)) (Fin (d i)) F)`; no multiplicities, no representation |
| `IsArtinianRing.isSemisimpleRing_iff_jacobson` ✓ | `RingTheory/Artinian/Module.lean:650` | `[IsArtinianRing R] : IsSemisimpleRing R ↔ Ring.jacobson R = ⊥` |
| `IsSemisimpleModule` ✓ | `RingTheory/SimpleModule/Basic.lean:65` | a class extending `ComplementedLattice (Submodule R M)` |
| `jacobson_density` | `RingTheory/SimpleModule/Basic.lean:568` | `[IsSemisimpleModule R M] (f : End (End R M) M) (s : Finset M) : ∃ r : R, ∀ m ∈ s, f m = r • m` |
| `IsSimpleRing.matrix` ✓ | `RingTheory/SimpleRing/Matrix.lean:21` | `IsSimpleRing (Matrix ι ι A)` for simple `A`, `[Nonempty ι]` |
| `Algebra.IsCentral.matrix` ✓ | `Algebra/Central/Matrix.lean:22` | `IsCentral K (Matrix ι ι D)` for central `D`; with `IsCentral.self` gives `IsCentral ℂ (Matrix n n ℂ)` |
| `Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo` | `LinearAlgebra/Eigenspace/Pi.lean:148` | simultaneous generalized-eigenspace decomposition of a commuting family; not needed by route S, recorded as the alternative to S3 |

Route S does not use the first two rows. They are inventoried because
PROPOSAL section 10 names them and because the
[gap analysis](#the-algebraic-versus-unitary-gap) needs their exact form.

### Star subalgebras, centralizers, unitaries

| Declaration | File | Exact form / hypotheses |
| --- | --- | --- |
| `StarSubalgebra.centralizer` ✓ | `Algebra/Star/Subalgebra.lean:312` | `(s : Set A) : StarSubalgebra R A`, the plain centralizer of `s ∪ star s` |
| `StarSubalgebra.mem_centralizer_iff` ✓ | same, line 321 | `z ∈ centralizer R s ↔ ∀ g ∈ s, g * z = z * g ∧ star g * z = z * star g`; `R` explicit |
| `StarAlgebra.adjoin`, `adjoin_le_iff` | same, lines 433, 485 | the generated star subalgebra and its universal property |
| `StarAlgebra.adjoin_le_centralizer_centralizer` ✓ | same, line 580 | `adjoin R s ≤ centralizer R (centralizer R s)`; the easy half of double commutation |
| `StarSubalgebra` complete lattice ✓ | same file | `⨆ i, a i` exists; `coe_iSup_of_directed` at line 959 needs directedness and is not usable for a general join |
| `Subalgebra.centralizer_coe_sup` ✓, `centralizer_coe_iSup` | `Algebra/Algebra/Subalgebra/Centralizer.lean:29,33` | centralizer of a join is the meet of centralizers, at the `Subalgebra` level |
| `Subalgebra.centralizer_tensorProduct_eq_center_tensorProduct_left` | same, line 156 | commutant of `A ⊗ 1` in `A ⊗ B` is `Z(A) ⊗ B` for free `B`; abstract tensor form, recorded as an alternative to R7 |
| `Unitary.conjStarAlgAut` ✓ | `Algebra/Star/UnitaryStarAlgAut.lean:27` | `unitary R →* (R ≃⋆ₐ[S] R)`, `u ↦ (x ↦ u * x * star u)`; `S R` explicit |
| `Unitary.conjStarAlgAut_ext_iff` ✓ | same, line 58 | under `Algebra.IsCentral S R`: conjugations agree iff `u₁ = α • u₂` |
| `Matrix.unitaryGroup`, `mem_unitaryGroup_iff` ✓ | `LinearAlgebra/UnitaryGroup.lean:60,72` | `A * star A = 1` |
| `Matrix.kronecker_mem_unitary` ✓ | same, line 91 | Kronecker products of unitaries are unitary |
| `Matrix.IsHermitian.spectral_theorem` ✓ | `Analysis/Matrix/Spectrum.lean:141` | `A = conjStarAlgAut 𝕜 _ hA.eigenvectorUnitary (diagonal (ofReal ∘ hA.eigenvalues))` |
| `Matrix.IsHermitian.eigenvectorUnitary`, `eigenvalues` | same, lines 87, 65 | the unitary and the real eigenvalue function |
| `cfc_polynomial` | `Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Unital.lean:592` | `cfc (fun x => q.eval x) a = aeval a q`; with `cfc_congr` this puts spectral projections of `h ∈ D` inside `D` (S2) |
| `IsStarProjection` | `Algebra/Star/StarProjection.lean` | self-adjoint idempotents, the projection notion used throughout route S |
| `Module.finrank_matrix` ✓ | `LinearAlgebra/Dimension/Constructions.lean:263` | `finrank R (Matrix m n M) = card m * card n * finrank R M` |
| `Submodule.finrank_add_finrank_orthogonal` ✓ | `Analysis/InnerProductSpace/Projection/FiniteDimensional.lean:112` | dimension count for orthogonal complements |

### Tensor products and Kronecker calculus

| Declaration | File | Exact form / hypotheses |
| --- | --- | --- |
| `Matrix.kroneckerMap`, `kronecker`, `mul_kronecker_mul` ✓, `one_kronecker_one`, `kronecker_assoc`, `kroneckerMap_reindex`, `conjTranspose_kronecker`, `trace_kronecker` | `LinearAlgebra/Matrix/Kronecker.lean` | the binary calculus used inside routes S, R, N |
| `Matrix.kroneckerTMulStarAlgEquiv` ✓ | `RingTheory/MatrixAlgebra.lean:264` | `Matrix m m A ⊗[R] Matrix n n B ≃⋆ₐ[S] Matrix (m × n) (m × n) (A ⊗[R] B)`; explicit args `m n R S A B` |
| `Matrix.kroneckerAlgEquiv` ✓ | same, line 285 | `Matrix m m R ⊗[R] Matrix n n R ≃ₐ[R] Matrix (m × n) (m × n) R` |
| `Algebra.TensorProduct` star instances | `RingTheory/TensorProduct/Basic.lean:748,756` | `StarMul`, `StarRing` on the binary `A ⊗[R] B` |
| `Module.finrank_tensorProduct` | `LinearAlgebra/Dimension/Constructions.lean:376` | binary dimension formula |
| `PiTensorProduct` algebra ✓, `PiTensorProduct.liftAlgHom` | `RingTheory/PiTensorProduct.lean:155,208` | `liftAlgHom (f : MultilinearMap R A S) (one : f 1 = 1) (mul : ∀ x y, f (x * y) = f x * f y)`; multiplicativity is a hypothesis on the multilinear map, which for the product map `(Xᵢ) ↦ Πᵢ Xᵢ` is exactly pairwise commutation |
| `TensorProduct.instInnerProductSpace` ✓ | `Analysis/InnerProductSpace/TensorProduct.lean:119` | product inner product on the binary Hilbert tensor product |
| `Matrix.reindexAlgEquiv` ✓ | `LinearAlgebra/Matrix/Reindex.lean:211` | relabelling as an algebra automorphism |
| `Equiv.piSplitAt` | `Logic/Equiv/Prod.lean:480` | `(Π j, β j) ≃ β i × Π j : {j // j ≠ i}, β j` |
| `Fin.consEquiv` | `Data/Fin/Tuple/Basic.lean:183` | `α 0 × (Π i, α (succ i)) ≃ Π i, α i` |

### Anamnesis and Amalgam

All rows are compiled in `Merismos/Recon/Anamnesis.lean` at the generality the
bridge needs; module paths are relative to the Anamnesis root.

| Declaration | Module | Form consumed |
| --- | --- | --- |
| `Density` | `State.lean` | `val`, `posSemidef`, `trace_eq_one` |
| `marginalAB`, `marginalBC`, `marginalB`, `traceA`, `traceC`, `traceRight`, `traceLeft` | `Marginal.lean` | actual partial traces on `ιA × (ιB × ιC)` |
| `trace_traceRight_mul` | `Marginal.lean:194` | `(traceRight M * X).trace = (M * (X ⊗ₖ 1)).trace`; the normalization law of C7 |
| `Datum`, `compare`, `Completion`, `completion_equiv` | `Comparison.lean` | `Datum` is `Function.Pullback traceLeftDensity traceRightDensity` by `rfl`; `compare` is `Function.Pullback.lift marginalAB marginalBC marginalB_eq` by `rfl` |
| `Theta`, `recover`, `recover_val`, `marginalBC_recover`, `petzChannel`, `petzChannel_isChannel`, `recover_eq_channel_apply` | `Recovery.lean` | production reconstruction and channel |
| `Markov`, `cmi`, `cmi_nonneg`, `markov_iff_cmi_eq_zero` | `Markov.lean`, `Entropy.lean`, `Bridge.lean` | operational Markovness, conditional mutual information, the entropic bridge |
| `marginalAB_recover_iff_isStarNormal`, `markovCompletion_nonempty_iff_isStarNormal`, `markovCompletion_subsingleton`, `markovEquiv`, `entropy_gap` | `Completion.lean` | criterion, Markov fiber, closing equivalence, entropy gap |
| `conjLocal`, `conjDatum`, `compare_conjLocal`, `recover_conjDatum`, `markov_conjLocal_iff`, `cmi_conjLocal`, `completionCongr`, `markovEquiv_conjLocal` | `Transport/Unitary.lean` | local-unitary covariance, consumed by B7 |
| `reindexLocal`, `reindexDatum`, `recover_reindexDatum`, `markov_reindexLocal_iff`, `cmi_reindexLocal` | `Transport/Reindex.lean` | relabelling covariance, consumed by B7 |
| `Models.bellDatum`, `Models.bell_completion_isEmpty` | `Models/Bell.lean` | the calibration of B9 |
| `Function.Pullback.lift`, `fiberLiftEquiv`, `fiberLiftCongr` | Amalgam `Core/Comparison.lean:79,127,338` | comparison and fiber interfaces; the bridge reuses them for the restriction square |

`Anamnesis.Status` is not imported anywhere, as directed.

### Confirmed absent from the pinned dependencies

`rg` over `Mathlib/` returns no Skolem–Noether theorem in any form, no polar
decomposition of matrices or operators, no double-commutant theorem for
subalgebras of `Matrix n n 𝕜` (`VonNeumannAlgebra.centralizer_centralizer`
is the defining property of that structure, not a theorem about concrete
finite-dimensional star subalgebras), no `Star` or inner-product structure on
`PiTensorProduct`, no `finrank` formula for `PiTensorProduct`, no
matrix-unit system as a named notion, no conditional expectation, and no
simultaneous *unitary* diagonalization of commuting Hermitian matrices (only
the generalized-eigenspace decomposition). The Hilbert–Schmidt inner product
on `Matrix n n ℂ` exists only as the Frobenius norm
(`Matrix.frobeniusNormedAddCommGroup`, `Analysis/Matrix/Normed.lean:509`),
not as an `InnerProductSpace` instance.

| Missing | Consequence |
| --- | --- |
| star automorphisms of `Mₙ` are inner | N2, LOCAL-HEAVY, proved through matrix units (no general Skolem–Noether needed) |
| polar decomposition | not on the route: S6 uses the scalar case `x* x = λ e` at a minimal projection instead |
| double commutant for matrix subalgebras | S10, derived from the normal form |
| star and inner product on `PiTensorProduct` | R8 packages the multiplication isomorphism as an `AlgEquiv` with a star computation law; see [Risks](#risks-and-open-questions) |
| conditional expectation onto `A ⊗ 1` | R6, LOCAL, the averaging formula `E(W) = (1/d) Σᵣₛ (1 ⊗ eᵣₛ) W (1 ⊗ eₛᵣ)` |
| `InnerProductSpace` on matrices | S1 works in `EuclideanSpace ℂ (n × n)` through `WithLp.equiv`, or avoids the inner product entirely by using projections directly (see S1) |

## Source-to-obligation map

Section numbers refer to PROPOSAL.md. The fourth column names the lemma group
under [Proof route](#proof-route); the last gives the API status and owning
milestone.

| § | Obligation | Planned declaration(s) | Route | Status, owner |
| --- | --- | --- | --- | --- |
| 4 | datum, commutant, center, completeness, realization | `Alg`, `commutant`, `center`, `Family.IsComplete`, `Realization` | — | implemented, M0 |
| 4 | reindexing and unitary laws of product coordinates | `embedAt` laws, `tensorUnitary`, `piSplitAt` transport | R0, N0 | LOCAL, M2 |
| 5 | spatial normal form with sectors and unitary `V` | `spatialNormalForm` | S1–S9 | LOCAL-HEAVY, M1 |
| 5 | `D'' = D`, minimal central projections are the sectors | `commutant_commutant`, `sector_eq_minimal_central` | S10, S4 | LOCAL, M1 |
| 5 | intrinsic `(mⱼ, dⱼ)` through corner dimension and rank | `finrank_corner`, `rank_sector`, `finrank_eq_sum`, `card_eq_sum` | S11 | LOCAL, M1 |
| 5 | `D ∨ D' = Z(D)'` and `D ∨ D' = ⊤ ↔ Z(D) = ⊥` | `sup_commutant_eq_centralizer_center`, `sup_commutant_eq_top_iff` | S12 | LOCAL, M1 |
| 6 | completeness ⇒ realization | `Realization.ofComplete` | R1–R5 | LOCAL-HEAVY, M2 |
| 6 | realization ⇒ completeness | `IsComplete.ofRealization` | R0, R9 | LOCAL, M2 |
| 6 | factors, mutual commutants, dimension laws | `center_eq_bot`, `commutant_eq_generated_others`, `finrank_member`, `card_eq_prod` | R7 | LOCAL, M2 |
| 6 | multiplication isomorphism with elementary-tensor law | `mulEquiv`, `mulEquiv_tprod`, `mulEquiv_star` | R8 | LOCAL-HEAVY, M2 |
| 6 | grouped-factor laws | `commutant_join`, `join_inf`, `join_sup` | R7 | LOCAL, M2 |
| 6 | local-unitary uniqueness both directions | `realization_eq_iff_exists_localUnitary` | N1–N4 | LOCAL-HEAVY, M2 |
| 6 | gauge kernel and free action | `tensorUnitary_eq_one_iff`, `localUnitary_free` | N5 | LOCAL, M2 |
| 6 | reconstruction equivalence, both round trips | `reconstructionEquiv` | N6 | LOCAL, M2 |
| 6 | ambient and label covariance, permutation freedom | `Realization.conj`, `Realization.reindex`, `permutation_freedom` | N0, N7 | LOCAL, M2 |
| 7 | `forget` returns `⊤`; not injective at profile `(2,2)` | `forget_eq_top`, `forget_not_injective` | F1 | LOCAL, M2 |
| 7 | equivariant-choice obstruction | `no_equivariant_family` | F2 | LOCAL, M2 |
| 8 | states, restriction, observation datum, comparison | `State`, `restrict`, `ObsDatum`, `compareObs` | B1–B2 | LOCAL, M3 |
| 8 | unique density representatives, marginal identification | `State.density`, `density_restrict_eq_marginal` | B3–B4 | LOCAL, M3 |
| 8 | datum equivalence, fiber equivalence, Bell calibration | `obsDatumEquiv`, `completionEquiv`, `bell_obs` | B5, B9 | LOCAL, M3 |
| 8 | `Theta_a`, `recover_a`, `MarkovFor`, `cmiFor` and their independence | `thetaFor`, `recoverFor`, `MarkovFor`, `cmiFor`, `*_congr` | B6–B7 | LOCAL-HEAVY, M3 |
| 8 | transported closing results, channel content, covariance | `markovEquivFor`, `entropy_gap_for`, `recoverFor_eq_channel`, `*_conj` | B8, B10 | LOCAL, M3 |
| 9 | controls 1–5 and the boundary instances | `Models/*` | see [Exact control calculations](#exact-control-calculations) | M1 (control 3), M2 (1, 2, 4, boundary), M3 (5) |
| 12 | Status manifest, axiom audit | `Merismos/Status.lean`, `REVIEW.md` | — | M0 started, every milestone |

## The algebraic-versus-unitary gap

What the imported structure theorems give: `IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed`
produces, for a simple finite-dimensional `D`, some `e : D ≃ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ`.
Nothing in `e` sees the star of `D`: transporting the star of `D` along `e`
gives an involution `x ↦ e (star (e.symm x))` on `M_d` that is an antilinear
antiautomorphism but in general not `conjTranspose`. Turning `e` into a star
equivalence requires (i) that every antiautomorphism of `M_d` that is a
composite of `conjTranspose` with an algebra automorphism is inner
(Skolem–Noether, absent), and (ii) a positivity argument identifying the
implementing element with a positive-definite matrix and its square root
(absent). Even then `e` is an isomorphism of abstract algebras and says nothing
about the representation of `D` on `ℂⁿ`; the multiplicity `m` of the block and
the unitary `V` are not in its conclusion. The semisimple version has the same
defects plus the loss of the identification between its `Fin n` sector index
and the central projections of `D`.

Resolution adopted: route S below never leaves the concrete algebra. Every
object it produces — central projections, minimal projections, partial
isometries, matrix units, the isometry `L ⊗ ℂᵈ → range p` — is an element of
`D`, of `D'`, or a matrix built from them, and the star relations hold by
construction because each step uses the star of `D`. Semisimplicity and the
Wedderburn isomorphism are consequences of the normal form, not inputs to it,
and are not proved because nothing consumes them. The polar-decomposition
alternative of PROPOSAL section 3 is likewise not needed: the only
"unitarization" on the route is the scalar case at a minimal projection (S6),
where `x* x = λ e` with `λ > 0` and `v := λ^{-1/2} x` is directly a partial
isometry. The general polar decomposition would only be needed to unitarize
an arbitrary intertwiner between two abstractly given star representations,
which the route never has to do.

Why this is a justified selection and not merely an aversion to Wedderburn:
the two absent ingredients (inner-ness of automorphisms and the positivity
upgrade) are each at least as long as the matrix-unit construction they would
replace, and the matrix-unit construction is needed anyway for the multiplicity
space and the unitary `V`. The choice also matches PROPOSAL section 3's
"possible route" and its warning against arbitrary algebraic matrix units.

## Proof route

Every lemma below is a planned statement with hypotheses, a proof argument,
its API status, and its owning milestone. Lemma labels are referenced from the
obligation map and from the risks. Ambient variables are those of C1–C5.

### (S) The spatial normal form of one algebra (M1)

Input: `D : Alg n`, `[Nonempty n]`.

**S1 — Spectral projections of self-adjoint elements lie in `D`.** For
`h ∈ D` Hermitian and `t : ℝ`, the spectral projection
`P_t(h) := cfc (fun x => if x = t then 1 else 0) h` lies in `D`, is a star
projection, the `P_t(h)` for distinct `t` are orthogonal, they sum to `1`, and
`h = Σₜ t • P_t(h)`. Proof: `spectrum ℝ h` is finite; take the Lagrange
polynomial `q` with `q(s) = [s = t]` on the spectrum; `cfc_congr` and
`cfc_polynomial` give `P_t(h) = aeval h q ∈ D`. Projection and orthogonality
laws are `cfc_mul`, `cfc_star`, `cfc_sum`. LOCAL. Corollary: if `D ≠ ℂ1`
then `D` contains a projection other than `0, 1` (a non-scalar Hermitian
element exists since `D` is star-closed and `x = (x + x*)/2 + i (x - x*)/(2i)`;
a Hermitian element with a single eigenvalue is scalar). LOCAL.

**S2 — Center is spanned by orthogonal minimal projections.** Choose a
Hermitian basis `h₁, …, h_k` of `Z(D)` (exists: real and imaginary parts of any
basis span). For each `χ : Fin k → ℝ` put `p_χ := Πᵢ P_{χ i}(hᵢ)`. Then each
`p_χ ∈ Z(D)`, the nonzero `p_χ` are pairwise orthogonal projections summing to
`1`, every `z ∈ Z(D)` satisfies `z p_χ = (Σᵢ cᵢ χ i) p_χ` when
`z = Σ cᵢ hᵢ`, hence `Z(D) = span {p_χ}` and each nonzero `p_χ` is minimal in
`Z(D)`. Conversely every minimal nonzero projection of `Z(D)` is one of them.
Define `J := {χ // p_χ ≠ 0}`, `p j := p_χ`. Proof: commutativity of `Z(D)`
makes the products projections; the eigenvalue computation is the definition
of `P_t`. LOCAL. This is the "spectral splitting" of PROPOSAL section 3, item
1; the alternative through `iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo`
would still need the projections to be built from `D`, so is not shorter.

**S3 — Sector reduction.** For `j : J`, `D_j := {p_j x p_j | x ∈ D} = {x ∈ D | x = p_j x p_j}`
is a subspace of `Matrix n n ℂ` closed under products and star with unit
`p_j`, and `Z(D_j) = ℂ p_j` in the sense that `z ∈ D_j` commuting with all of
`D_j` is a scalar multiple of `p_j`. Proof: such `z` commutes with every
`x ∈ D`, since `x = Σⱼ p_j x p_j` and `z = p_j z p_j` annihilates the other
blocks; so `z ∈ Z(D)`, and `z = z p_j` forces `z ∈ ℂ p_j` by minimality
(S2). LOCAL. Formally `D_j` is not a `StarSubalgebra` of
`Matrix n n ℂ`; it is carried as a `Submodule ℂ (Matrix n n ℂ)` with the
predicates `mul_mem`, `star_mem`, `unit p_j`, and every later lemma is stated
for such "corner algebras". This is the one place where a light local
structure (`CornerAlgebra p`) is warranted, to avoid restating closure
hypotheses in S4–S8.

**S4 — Minimal projections exist and are scalar-cornered.** In a corner algebra
`C` with unit `p ≠ 0`, there is a projection `e ∈ C`, `e ≠ 0`, minimal in the
sense that every projection `f ∈ C` with `f ≤ e` is `0` or `e`; and for such
`e`, `e C e = ℂ e`. Proof: minimal by `rank` (or by dimension of range), using
S1 inside `C` (S1 holds verbatim for corner algebras with `p` for `1`). For
`e C e = ℂ e`: a Hermitian `y ∈ e C e` with two distinct eigenvalues on
`range e` has a nontrivial spectral projection `f ≤ e`, `f ∈ C`, contradicting
minimality; so every Hermitian element of `e C e` is scalar on `e`, and
`e C e` is spanned by its Hermitian elements. LOCAL.

**S5 — Ideals of a corner algebra with scalar center are trivial.** If `I ⊆ C`
is a nonzero subspace with `C I ⊆ I`, `I C ⊆ I`, `star I ⊆ I`, then `I = C`.
Proof: `I` is itself a corner-like algebra; by S1 and finite dimension it has
a largest projection `q` (the projection onto the sum of ranges: take a
Hermitian element of `I` with maximal rank; its support projection is in `I`
by S1 and dominates every element of `I`, else `x + x*`-type arguments produce
larger rank). Then `q x = x = x q` for `x ∈ I`; two-sidedness gives
`c q = q c q = q c` for `c ∈ C`, so `q ∈ Z(C) = ℂ p`, `q = p`, `I = C`. LOCAL,
with the "largest projection" step the fiddly part; an alternative avoiding it
is the trace argument: for `x ∈ I` nonzero, `x* x ∈ I` is Hermitian nonzero,
its spectral projections are in `I`, so `I` contains a nonzero projection;
among projections in `I` pick one of maximal rank and show it is `p` by the
same two-sided argument applied to `p - q` (if `p - q ≠ 0` then
`(p - q) C q ≠ 0` else `(p - q) ∈` annihilator of `C q C = C` by two-sidedness,
contradiction; an element `(p - q) c q ≠ 0` produces by S6 a projection
`≤ p - q` in `I`, enlarging the rank). Either way LOCAL.

**S6 — Partial isometries from a minimal projection (the scalar polar
decomposition).** For `e` minimal in `C` and `x ∈ C` with `x = x e ≠ 0`:
`x* x ∈ e C e = ℂ e`, so `x* x = λ e` with `λ > 0` (trace), and
`v := λ^{-1/2} x` satisfies `v* v = e`, `v v* ` a projection in `C` of the
same rank as `e`. LOCAL.

**S7 — Matrix units.** In a corner algebra `C` with unit `p` and scalar center,
there are `d ≥ 1` and elements `e_rs ∈ C` (`r s : Fin d`) with
`e_rs* = e_sr`, `e_rs e_tu = δ_st e_ru`, `Σ_r e_rr = p`, and
`C = span {e_rs}`. Proof: take `e` minimal (S4), and a maximal family of
pairwise orthogonal projections `e_1 = e, …, e_d` each of the form `v_r v_r*`
with `v_r* v_r = e`, `v_1 = e` (maximal by finiteness of rank). If
`q := p - Σ e_r ≠ 0`, then `q C e ≠ 0` (otherwise `q` annihilates the
two-sided ideal `C e C`, which is `C` by S5, so `q = q p = 0`); pick
`x = q c e ≠ 0`, apply S6 to get `v` with `v* v = e`, `v v* ≤ q` orthogonal to
all `e_r`, contradicting maximality. Put `e_rs := v_r v_s*`. Relations are
direct. Spanning: for `x ∈ C`, `x = Σ_rs e_rr x e_ss = Σ v_r (v_r* x v_s) v_s*`
and `v_r* x v_s ∈ e C e = ℂ e`. LOCAL-HEAVY (the longest single lemma of M1).

**S8 — The multiplicity isometry.** With `e_rs` as in S7 and
`L := range e_11 ≤ (n → ℂ)` (a `Submodule`, `m := finrank L`), the map
`W : L ⊗ ℂᵈ → range p`, `v ⊗ b_r ↦ e_r1 v`, extended linearly, is a surjective
isometry, and `W (1 ⊗ E_rs) W* = e_rs` on `range p`. In matrix form: choose an
orthonormal basis of `L` indexed by `Fin m`; then
`V_j : Matrix (Fin m × Fin d) n ℂ` with rows `(a, r) ↦ (e_r1 ℓ_a)*` satisfies
`V_j V_j* = 1`, `V_j* V_j = p_j`, and `V_j e_rs V_j* = 1 ⊗ₖ E_rs`. Proof:
`⟨e_r1 v, e_s1 w⟩ = ⟨v, e_1r e_s1 w⟩ = δ_rs ⟨v, e_11 w⟩ = δ_rs ⟨v, w⟩` for
`v, w ∈ L`; surjectivity from `w = Σ_r e_r1 (e_1r w)` with `e_1r w ∈ L`.
LOCAL.

**S9 — Assembly of `V`.** `V : Matrix (Σ j, Fin (m j) × Fin (d j)) n ℂ` is the
vertical stack of the `V_j`; it is unitary because the `p_j` are orthogonal
and sum to `1`; `V D V* = ⨁ⱼ 1 ⊗ M_{d j}` by S7 spanning; the block form of
`V D' V*` is S10. LOCAL. The statement `spatialNormalForm` bundles `J`,
`m`, `d`, `V`, and the three equalities, with `p_j` identified.

**S10 — Commutant in coordinates, and `D'' = D`.** In
`Matrix (Fin m × Fin d) (Fin m × Fin d) ℂ`, the commutant of `{1 ⊗ₖ Y}` is
`{X ⊗ₖ 1}` and symmetrically; across blocks, an operator commuting with all
`p_j` is block diagonal. Hence `V D' V* = ⨁ⱼ M_{m j} ⊗ 1` and applying the
same lemma again `V D'' V* = ⨁ⱼ 1 ⊗ M_{d j} = V D V*`, so `D'' = D`. Proof of
the coordinate lemma: entrywise, `(1 ⊗ Y) Z = Z (1 ⊗ Y)` for all `Y`
(matrix units suffice) forces `Z_{(a,r),(b,s)} = δ_rs Z'_{ab}`. LOCAL.

**S11 — Intrinsic invariants.** For the matched `p_j`:
`finrank (p_j D p_j) = d_j²`, `rank p_j = m_j d_j`, `finrank D = Σ d_j²`,
`card n = Σ m_j d_j`. Proof: transport by `V` and count in the block form;
`p_j D p_j = span {e_rs}` in sector `j`. Consequence (the matching statement
of PROPOSAL section 5): two normal forms with their sector identifications
give the same function `p ↦ (m, d)` on minimal central projections, hence
the same multiset of pairs. LOCAL.

**S12 — Criterion.** `D ⊔ D' = (Z(D))'` and `D ⊔ D' = ⊤ ↔ Z(D) = ⊥`. Proof in
coordinates: `⨁ⱼ M_{m j} ⊗ M_{d j}` is the commutant of the diagonal scalars
`⨁ⱼ ℂ 1`; and it is everything iff there is one sector. LOCAL. Control 3 is
the instance with `J = Fin 2`, `(m, d) = (1, 2), (1, 2)`.

### (R) Reconstruction (M2)

Input: `I` with `[Fintype I] [DecidableEq I]`, `a : Family I n`.

**R0 — Product-coordinate calculus.** `embedAt κ i` is a unital star algebra
map `Matrix (κ i) (κ i) ℂ → Matrix (Π j, κ j) (Π j, κ j) ℂ`, injective, its
images for distinct labels commute, `range (embedAt κ i)` is a star
subalgebra (so `LocalAlgebra κ i = StarAlgebra.adjoin` of it equals it), and
`⨆ᵢ LocalAlgebra κ i = ⊤` (every matrix unit `E_{x,y}` of the product is
`Πᵢ embedAt κ i (E_{x i, y i})`). Under `Equiv.piSplitAt i κ`,
`embedAt κ i Y` corresponds to `Y ⊗ₖ 1` and `embedAt κ j Y` (`j ≠ i`) to
`1 ⊗ₖ embedAt κ' j Y` for the restricted family `κ'`. LOCAL. **R0'**:
conjugation by a rectangular `F` with `Fᴴ F = 1 = F Fᴴ` is a star algebra
isomorphism `Matrix n n ℂ ≃⋆ₐ[ℂ] Matrix (Π i, κ i) (Π i, κ i) ℂ`, and
`Realization.local_eq` is equivalent to `(a i).map (conjBy F) = LocalAlgebra κ i`.
LOCAL.

**R1 — Members of a complete family are factors.** If `a.IsComplete` then
`center (a i) = ⊥` for every `i`. Proof: `z ∈ Z(a i)` commutes with `a i` and,
by pairwise commutation, with every `a j`; the centralizer of `{z}` is a star
subalgebra containing every `a j`, hence `⨆ a j = ⊤`; so `z` is central in
`Matrix n n ℂ` and `Algebra.IsCentral.matrix` makes it scalar. LOCAL.

**R2 — Splitting off one factor.** For `i : I` and `D := a i` with
`Z(D) = ⊥`, S9 with one sector gives `L`, `K := Fin d`, and unitary
`V : Matrix (L × K) n ℂ` with `V D V* = 1 ⊗ M_K`, `V D' V* = M_L ⊗ 1`.
AVAILABLE from M1.

**R3 — The other members generate the multiplicity algebra.** With
`B := ⨆_{j ≠ i} a j`, completeness gives `B ≤ D'` and `B ⊔ D = ⊤`. Then
`V B V* = M_L ⊗ 1`. Proof: for commuting star subalgebras `B, D`, `B ⊔ D` is
the span of products `b d` (LOCAL lemma `sup_eq_span_mul` — the span is a
star subalgebra containing both). Let `E(W) := (1/d) Σ_{r,s} (1 ⊗ e_rs) W (1 ⊗ e_sr)`;
then `E(Y ⊗ Z) = (tr Z / d) Y ⊗ 1`, `E` fixes `M_L ⊗ 1` pointwise, and
`E(b d) = (tr d / d) b` for `b ∈ V B V*`, `d ∈ 1 ⊗ M_K`. Any `X ∈ M_L ⊗ 1` is a
sum of `b_k d_k`, so `X = E(X) = Σ (tr d_k / d) b_k ∈ V B V*`. LOCAL. This is
the step ZLL's completeness axiom assumes; here it is derived.

**R4 — Recursion on labels.** Transport the family `j ↦ V (a j) V*` for
`j ≠ i` to `L`: each such member is `(a' j) ⊗ 1` for a unique
`a' j : Alg L` (by S10's coordinate lemma, elements of `D'` are `X ⊗ 1`), and
`a' : Family {j // j ≠ i} L` is complete on `L` (commutation inherited;
generation is R3). Induction on `Fintype.card I` (via `Fintype.induction_empty_option`
or well-founded recursion on the card with `Equiv.piSplitAt`) yields a
realization of `a'`, and composing with `V` and `Equiv.piSplitAt i κ` yields
one of `a`. Base case `I` empty: completeness says `⊤ = ⨆ ∅ = ⊥`, so
`card n = 1`, and the realization is the unique index `Π j : ∅, κ j`, with
`F` the `1 × 1` unit. LOCAL-HEAVY (bookkeeping of dependent index types across
the recursion is the risk, see Risks).

**R5 — `Realization.ofComplete`.** Package R4 as
`Family.IsComplete a → Nonempty (Realization a)` and (noncomputably)
`Realization.ofComplete`. LOCAL.

**R6 — Conditional expectation.** The map `E` of R3, its algebraic laws, and
its trace form `E(W) = Tr_K(W)/d ⊗ 1`; identified with Anamnesis's
`traceRight` when the bridge needs it (B4). LOCAL.

**R7 — Consequences of a realization.** For `r : Realization a`:
`center (a i) = ⊥`; `commutant (a i) = ⨆_{j ≠ i} a j` (in coordinates, S10 and
R0 give `(LocalAlgebra i)' = ⨆_{j≠i} LocalAlgebra j`); for the single-label
case the right side is `⊥ = ℂ1`; `finrank (a i) = d_i²` and
`card n = Π d_i` (`Module.finrank_matrix` and `Fintype.card_pi`); the
grouped laws `a(S)' = a(I ∖ S)`, `a(S) ⊓ a(T) = a(S ∩ T)`,
`a(S) ⊔ a(T) = a(S ∪ T)` (the last is lattice algebra; the first two are the
coordinate commutant lemma applied to the split `Π_{S} × Π_{I∖S}`). LOCAL.

**R8 — The multiplication isomorphism.** `mulHom : (⨂[ℂ] i, a i) →ₐ[ℂ] Matrix n n ℂ`
is `PiTensorProduct.liftAlgHom` of the multilinear map `(Xᵢ) ↦ Πᵢ (Xᵢ : Matrix n n ℂ)`
(product over `Finset.univ` in any order; `one` is trivial, `mul` is pairwise
commutation, which is exactly the `Commuting` hypothesis plus
`Finset.prod_mul_distrib` for commuting factors). Surjective: its range is a
subalgebra containing every `a i`. Injective: dimension count
`finrank (⨂ a i) = Π finrank (a i) = Π d_i² = (card n)²` — the `PiTensorProduct`
finrank formula is absent and is proved locally by induction through
`PiTensorProduct` ≃ iterated binary products, or bypassed by exhibiting the
inverse on matrix units: `E_{x,y} ↦ ⨂ᵢ (F* embedAt κ i (E_{x i, y i}) F)`,
which is well-defined by R0 and is a two-sided inverse by R0 spanning.
Star law: `mulHom (⨂ star Xᵢ) = star (mulHom (⨂ Xᵢ))` on elementary tensors
(`Finset.prod` of commuting elements reverses under star up to commutation).
Packaging as `≃⋆ₐ[ℂ]` needs a `StarRing` instance on `⨂[ℂ] i, a i`, absent
from mathlib; see Risks for the two options. LOCAL-HEAVY.

**R9 — Completeness from a realization.** `Realization a → a.IsComplete`:
commutation and generation transport through R0' from the corresponding laws
of `LocalAlgebra` in R0. LOCAL.

### (N) Uniqueness and the normalizer theorem (M2)

**N0 — Local unitaries.** `tensorUnitary u : Matrix (Π i, κ i) (Π i, κ i) ℂ`
for `u : Π i, unitaryGroup (κ i) ℂ`, `(x, y) ↦ Πᵢ uᵢ (x i) (y i)`; it is
unitary, multiplicative in `u`, equals `Πᵢ embedAt κ i uᵢ`, and satisfies
`tensorUnitary u * embedAt κ i Y * (tensorUnitary u)* = embedAt κ i (uᵢ Y uᵢ*)`.
Hence conjugation by `tensorUnitary u` preserves every `LocalAlgebra κ i`
and `(tensorUnitary u * F)` is again a realization. Ambient covariance:
`F U*` realizes `i ↦ U (a i) U*`; relabelling: `Matrix.reindex` along
`Equiv.piCongrLeft` realizes `a ∘ σ.symm` with profile transported. LOCAL.

**N1 — Same family ⇒ normalizing unitary.** If `F, G : Realization a` share
`κ`, then `W := G F*` is unitary on product coordinates and
`W (LocalAlgebra κ i) W* = LocalAlgebra κ i` for all `i`. LOCAL.

**N2 — Star automorphisms of `M_d` are inner.** If `α : Matrix K K ℂ ≃⋆ₐ[ℂ] Matrix K K ℂ`
then `∃ u ∈ unitaryGroup K ℂ, ∀ x, α x = u * x * u*`. Proof: `f_rs := α E_rs`
is a system of matrix units (`f_rs* = f_sr`, `f_rs f_tu = δ f_ru`,
`Σ f_rr = 1`); `tr f_11 = tr f_rr` for all `r` (trace of
`f_r1 f_1r = tr f_1r f_r1`), so `d · tr f_11 = d`, `f_11` is a rank-one
projection `ξ ξ*`; `u := Σ_r f_r1 ξ e_r*` satisfies `u* u = 1 = u u*` and
`u E_rs u* = f_rs`; linearity finishes. LOCAL-HEAVY (the local Skolem–Noether).
The same lemma, applied to the matrix units of S7, is an alternative proof of
S8's unitary and is what PROPOSAL section 3 item 4 calls for.

**N3 — Normalizing unitaries are local up to a scalar.** If a unitary `W` on
`Π i, κ i` satisfies `W L_i W* = L_i` for every local algebra, then there are
`uᵢ` with `W = tensorUnitary u`, after absorbing a phase. Proof: for each `i`,
`Y ↦ embedAt⁻¹ (W (embedAt Y) W*)` is a star automorphism of `Matrix (κ i) (κ i) ℂ`
(R0 injectivity and normalization), so N2 gives `uᵢ`. Then
`W' := (tensorUnitary u)* W` commutes with every `embedAt κ i Y`, hence with
`⨆ LocalAlgebra = ⊤`, hence `W' = z 1` with `|z| = 1`
(`Algebra.IsCentral.matrix`, unitarity). With `I` nonempty, replace `u_{i₀}`
by `z u_{i₀}`. LOCAL.

**N4 — Uniqueness theorem.** For `F, G : Realization a` with the same `κ`:
`(∃ u, G.F = tensorUnitary u * F.F) ↔ True` — i.e. it always holds — and
conversely, for any realization `F` and any `u`, `tensorUnitary u * F.F`
realizes the same family. Stated as
`realization_eq_iff_exists_localUnitary : (∀ i, induced F i = induced G i) ↔ ∃ u, G.F = tensorUnitary u * F.F`
for unitaries `F, G` of the right shape, where `induced F i := F* (LocalAlgebra κ i) F`.
LOCAL given N1–N3.

**N5 — Gauge kernel and free action.** `tensorUnitary u = 1 ↔ ∃ z : I → ℂ, (∀ i, ‖z i‖ = 1 ∧ uᵢ = z i • 1) ∧ Π z i = 1`.
Proof: from `tensorUnitary u = 1`, conjugation fixes every `embedAt κ i Y`, so
`uᵢ` commutes with `Matrix (κ i) (κ i) ℂ` and is scalar `z i`; then
`tensorUnitary u = (Π z i) 1`. Free action: `tensorUnitary u * F = F` implies
`tensorUnitary u = 1` by right-multiplying with `F*`. LOCAL.

**N6 — The reconstruction equivalence.** Fix a profile `κ`. Let
`Presentations κ n` be the quotient of `{F : Matrix (Π i, κ i) n ℂ // unitary}`
by `F ~ tensorUnitary u * F`, and `CompleteFamilies κ n` the complete families
with `finrank (a i) = (card (κ i))²`. The map `[F] ↦ (i ↦ F* (LocalAlgebra κ i) F)`
is well defined (N0), lands in complete families (R9, R7), is injective (N4)
and surjective (R5 with the profile matched by R7's dimension law and a
reindexing of `κ`). Both round trips and the induced-algebra computation law
are the content of `reconstructionEquiv`. The fiber formulation
`{F // induced F = a} ≃ localUnitaryOrbit` is the same statement through
Amalgam's `Function.Pullback`-free fiber lemmas (`Function.subsingleton_fiber_iff`
style) and is provided as a corollary. LOCAL.

**N7 — Permutations of equal-dimension slots.** For `σ : I ≃ I` with
`card (κ (σ i)) = card (κ i)`, the reindexing of coordinates along
`Equiv.piCongrLeft` composed with chosen `κ i ≃ κ (σ i)` sends realizations
of `a` to realizations of `a ∘ σ.symm`; the set of unitaries preserving the
unlabelled family `{a i}` is the image of local unitaries composed with these
permutation operators. Proof: a unitary that permutes the labelled algebras
composes with the permutation operator to one that fixes them, then N3.
Stated on images so that scalar slots create no false faithfulness claim.
LOCAL.

### (F) Forgetting the access structure (M2)

**F1 — `forget` and its non-injectivity.** `Family.forget a = ⊤` for complete
`a` is the definition. Non-injectivity at profile `(2,2)`: the standard pair
`a` and `b := CNOT a CNOT*` on `Fin 2 × Fin 2` are both complete
(R9 for `a`; N0 ambient covariance for `b`), and `b 0 ≠ a 0`, `b 0 ≠ a 1`
because `X ⊗ X ∈ b 0` while `X ⊗ X ∉ a 0` and `∉ a 1` (control 2, proved
by the partial-trace membership test of R6: `T ∈ M_2 ⊗ 1 ↔ T = (Tr_2 T / 2) ⊗ 1`).
Hence `forget a = forget b` while `a ≠ b ∘ σ` for both `σ`. LOCAL.

**F2 — Equivariant-choice obstruction.** For every complete `a` at profile
`(2,2)` on `n` with `card n = 4`, there is `U ∈ unitaryGroup n ℂ` such that
for every `σ : Fin 2 ≃ Fin 2`, `(i ↦ U (a i) U*) ≠ a ∘ σ`. Proof: R5 gives
`F` realizing `a`; put `U := F* CNOT' F` where `CNOT'` is CNOT transported
to `Π i : Fin 2, κ i`; then `U a U* = F* (CNOT' L CNOT'*) F` and the claim
reduces to F1's certificate by injectivity of conjugation. Consequently no
function from the full algebra (a single point, fixed by all conjugations)
to complete `(2,2)`-families is equivariant modulo label exchange. LOCAL.

### (B) The physical bridge (M3)

**B0 — Three-label coordinates.** For `κ : Fin 3 → Type`, the equivalence
`(Π i, κ i) ≃ κ 0 × (κ 1 × κ 2)` from `Fin.consEquiv` twice, and the transport
of `embedAt` to Anamnesis's `extA`, `extB`, `extC` (`Extension.lean`) and of
`tensorUnitary` to `localUnitary U V W` (`Transport/Unitary.lean:337`). LOCAL.

**B1 — States and restriction.** `State A` for `A : Alg n` as in C7; `restrict (h : A ≤ B) : State B → State A`;
`State.ofDensity ρ : State ⊤` and its restrictions; restriction is functorial
and commutes: the square `a_AB ≥ a_B ≤ a_BC` gives
`restrict (a_B ≤ a_AB) ∘ restrict (a_AB ≤ ⊤) = restrict (a_B ≤ a_BC) ∘ restrict (a_BC ≤ ⊤)`.
`a_AB ⊓ a_BC = a_B` is R7's grouped law for `S = {A, B}`, `T = {B, C}`. LOCAL.

**B2 — Observation datum and comparison.** `ObsDatum a := Function.Pullback (restrict : State a_AB → State a_B) (restrict : State a_BC → State a_B)`
and `compareObs a := Function.Pullback.lift (restrict ∘ ofDensity) (restrict ∘ ofDensity) (B1 square)`;
`ObsCompletion a d := {ρ // compareObs a ρ = d}` with `fiberLiftEquiv`. LOCAL,
Amalgam AVAILABLE.

**B3 — Density representatives.** For a realization `F` and a state `ω` on
`a_AB`, there is a unique `Density (κ 0 × κ 1)` with
`ω (F* (X ⊗ₖ 1) F) = (ρ_AB * X).trace` for all `X`; likewise for `BC`, `B`.
Proof: the trace pairing on `Matrix k k ℂ` is nondegenerate, so every linear
functional is `X ↦ (ρ X).trace` for a unique `ρ`; `ω 1 = 1` gives unit trace;
positivity of `ω` on `X* X` gives `ρ` positive semidefinite by testing on
rank-one `X = v w*`; the identification of `a_AB` with `M_{κ0×κ1} ⊗ 1` is
R7 in coordinates. Covers arbitrary lawful local functionals with no global
completion. LOCAL.

**B4 — Marginal identification.** For `ρ` global, the representative of the
restriction of `ofDensity ρ` to `a_AB` is `marginalAB (conjDensity F ρ)` (with
B0's reindexing), by `trace_traceRight_mul` and its `traceC` form; similarly
`BC` and `B`. LOCAL, Anamnesis AVAILABLE for the trace laws.

**B5 — Datum and fiber equivalences.** `obsDatumEquiv F : ObsDatum a ≃ Anamnesis.Datum (κ 0) (κ 1) (κ 2)`
with the two representatives forward and trace functionals back; agreement of
restricted functionals is the overlap equation (B3 uniqueness). The
comparison square commutes (B4), so `completionEquiv F d : ObsCompletion a d ≃ Completion (obsDatumEquiv F d)`
by `fiberLiftCongr`, with underlying-state law `ρ ↦ conjDensity F ρ`. LOCAL.

**B6 — Transported operations.** `thetaFor F d := F* Theta (d_F) F`,
`recoverFor F d := conjDensity F⁻¹ (recover d_F)` (a lawful density),
`MarkovFor F ρ := Markov (conjDensity F ρ)`, `cmiFor F ρ := cmi (conjDensity F ρ)`,
all through B0. LOCAL.

**B7 — Independence of the realization.** For two realizations `F, G` of the
same family with matched profiles, N4 gives `G = tensorUnitary u * F` (after a
reindexing `κ ≃ κ'`), so `conjDensity G ρ = conjLocal u₀ u₁ u₂ (conjDensity F ρ)`
up to `reindexLocal`. Then `Theta_conjDatum`, `recover_conjDatum`,
`markov_conjLocal_iff`, `cmi_conjLocal` and their `reindex` versions give
`thetaFor G d = thetaFor F d`, `recoverFor G d = recoverFor F d`,
`MarkovFor G ρ ↔ MarkovFor F ρ`, `cmiFor G ρ = cmiFor F ρ`, for every `d`
and without normality. Hence the definitions descend to the family:
`thetaFor a`, etc., by choosing `Realization.ofComplete` and proving choice
independence. The existential form of `MarkovFor a` is equivalent to the
statement in every realization by the same laws. LOCAL, with Anamnesis's
transport theorems doing the work.

**B8 — Transported closing results.** `recoverFor a d` has `val = thetaFor a d * (thetaFor a d)*`
and the supplied `BC` restriction; its `AB` restriction is the supplied one
iff `IsStarNormal (thetaFor a d)` (`isStarNormal_conj_iff`); Markov
completions exist iff that criterion holds and form a subsingleton;
`compareObs a (recoverFor a d) = d` under the criterion and
`recoverFor a (compareObs a ρ) = ρ` for `MarkovFor a ρ`; the entropy gap with
`S` the von Neumann entropy of the ambient density (`vonNeumannEntropy_conjDensity`);
`markovEquivFor a : {ρ // MarkovFor a ρ} ≃ {d // IsStarNormal (thetaFor a d)}`
with both computation laws. Channel content: in any realization the operation
is `petzChannel d_F`, and the representative of `recoverFor` is
`ampliate (petzChannel d_F) σ_AB` (`recover_eq_channel_apply`). All LOCAL
transports of Anamnesis theorems through B5–B7.

**B9 — Bell calibration.** `bell_obs : IsEmpty (ObsCompletion a_std (obsDatumEquiv 1).symm bellDatum)`
on the standard three-qubit family with `F = 1`, from `bell_completion_isEmpty`
and B5. LOCAL.

**B10 — Covariance and role permutation.** Simultaneous ambient transport of
`ρ` and `a` by `U` preserves `MarkovFor`, `cmiFor`, `thetaFor`, `recoverFor`
(realization `F U*` for the transported family, B6 definitions). Permuting
roles is a change of the observation question and is stated only as the
transport of the ordered role assignment along `reindexLocal`. Control 5 is
the fixed-state, changed-family contrast. LOCAL.

## Planned signatures

Documentation only; nothing here is compiled, and no signature may become an
axiom or acquire a placeholder proof. Ambient variables:

```lean
variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {I : Type} [Fintype I] [DecidableEq I]
variable {κ : I → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [∀ i, Nonempty (κ i)]
```

### Spatial normal form (M1)

```lean
structure SpatialNormalForm (D : Alg n) where
  J : Type
  [fintypeJ : Fintype J] [decEqJ : DecidableEq J] [nonemptyJ : Nonempty J]
  m : J → ℕ
  d : J → ℕ
  m_pos : ∀ j, 0 < m j
  d_pos : ∀ j, 0 < d j
  V : Matrix (Σ j, Fin (m j) × Fin (d j)) n ℂ
  star_mul_self : Vᴴ * V = 1
  mul_star_self : V * Vᴴ = 1
  sector : J → Matrix n n ℂ
  sector_mem_center : ∀ j, sector j ∈ center D
  sector_minimal : ∀ j, IsMinimalCentralProjection D (sector j)
  sector_eq : ∀ j, V * sector j * Vᴴ = blockIndicator j
  algebra_eq : (fun X => V * X * Vᴴ) '' (D : Set _) = blockDiagonal (fun j => oneKronecker (m j) (d j))
  commutant_eq : (fun X => V * X * Vᴴ) '' (commutant D : Set _) = blockDiagonal (fun j => kroneckerOne (m j) (d j))

theorem spatialNormalForm (D : Alg n) : Nonempty (SpatialNormalForm D)
theorem commutant_commutant (D : Alg n) : commutant (commutant D) = D
theorem finrank_corner (D : Alg n) (nf : SpatialNormalForm D) (j : nf.J) :
    Module.finrank ℂ (corner D (nf.sector j)) = nf.d j ^ 2
theorem rank_sector (D : Alg n) (nf : SpatialNormalForm D) (j : nf.J) :
    (nf.sector j).rank = nf.m j * nf.d j
theorem finrank_eq_sum (D : Alg n) (nf : SpatialNormalForm D) :
    Module.finrank ℂ D = ∑ j, nf.d j ^ 2
theorem card_eq_sum (D : Alg n) (nf : SpatialNormalForm D) :
    Fintype.card n = ∑ j, nf.m j * nf.d j
theorem sup_commutant_eq_centralizer_center (D : Alg n) :
    D ⊔ commutant D = commutant (center D)
theorem sup_commutant_eq_top_iff (D : Alg n) : D ⊔ commutant D = ⊤ ↔ center D = ⊥
```

`IsMinimalCentralProjection`, `corner`, `blockIndicator`, `blockDiagonal`,
`oneKronecker`, `kroneckerOne` are M1 definitions on the block index
`Σ j, Fin (m j) × Fin (d j)`. The sector identification makes two normal
forms comparable through `sector`, which is the concrete matching PROPOSAL
section 5 requires.

### Reconstruction and uniqueness (M2)

```lean
theorem Family.IsComplete.center_eq_bot {a : Family I n} (h : a.IsComplete) (i : I) :
    center (a i) = ⊥
theorem Realization.ofComplete {a : Family I n} (h : a.IsComplete) : Nonempty (Realization a)
theorem Realization.isComplete {a : Family I n} (r : Realization a) : a.IsComplete
theorem Realization.commutant_eq {a : Family I n} (r : Realization a) (i : I) :
    commutant (a i) = ⨆ j : {j // j ≠ i}, a j
theorem Realization.finrank_member {a : Family I n} (r : Realization a) (i : I) :
    Module.finrank ℂ (a i) = Fintype.card (r.κ i) ^ 2
theorem Realization.card_eq_prod {a : Family I n} (r : Realization a) :
    Fintype.card n = ∏ i, Fintype.card (r.κ i)
theorem Family.commutant_join {a : Family I n} (r : Realization a) (S : Finset I) :
    commutant (⨆ i ∈ S, a i) = ⨆ i ∈ Sᶜ, a i
theorem Family.join_inf {a : Family I n} (r : Realization a) (S T : Finset I) :
    (⨆ i ∈ S, a i) ⊓ (⨆ i ∈ T, a i) = ⨆ i ∈ S ∩ T, a i

noncomputable def mulEquiv {a : Family I n} (h : a.IsComplete) :
    (⨂[ℂ] i, a i) ≃ₐ[ℂ] Matrix n n ℂ
theorem mulEquiv_tprod {a : Family I n} (h : a.IsComplete) (X : ∀ i, a i) :
    mulEquiv h (⨂ₜ[ℂ] i, X i) = ∏ i, (X i : Matrix n n ℂ)
theorem mulEquiv_star_tprod {a : Family I n} (h : a.IsComplete) (X : ∀ i, a i) :
    mulEquiv h (⨂ₜ[ℂ] i, star (X i)) = star (mulEquiv h (⨂ₜ[ℂ] i, X i))

def tensorUnitary (u : ∀ i, Matrix.unitaryGroup (κ i) ℂ) :
    Matrix.unitaryGroup (∀ i, κ i) ℂ
def induced (F : Matrix (∀ i, κ i) n ℂ) : Family I n :=
  fun i => (LocalAlgebra κ i).comap (conjBy F)  -- F* LocalAlgebra F
theorem realization_eq_iff_exists_localUnitary
    {F G : Matrix (∀ i, κ i) n ℂ} (hF : IsUnitaryMap F) (hG : IsUnitaryMap G) :
    induced F = induced G ↔ ∃ u, G = tensorUnitary u * F
theorem tensorUnitary_eq_one_iff (u : ∀ i, Matrix.unitaryGroup (κ i) ℂ) :
    tensorUnitary u = 1 ↔
      ∃ z : I → ℂ, (∀ i, ‖z i‖ = 1 ∧ (u i : Matrix _ _ ℂ) = z i • 1) ∧ ∏ i, z i = 1
theorem starAlgAut_matrix_inner (α : Matrix (κ i) (κ i) ℂ ≃⋆ₐ[ℂ] Matrix (κ i) (κ i) ℂ) :
    ∃ u ∈ Matrix.unitaryGroup (κ i) ℂ, ∀ X, α X = u * X * star u

noncomputable def reconstructionEquiv (κ : I → Type) [...] :
    Presentations κ n ≃ {a : Family I n // a.IsComplete ∧ ∀ i, Module.finrank ℂ (a i) = Fintype.card (κ i) ^ 2}
theorem reconstructionEquiv_apply_mk (F) : (reconstructionEquiv κ ⟦F⟧).val = induced F
theorem reconstructionEquiv_symm_apply (a) : ∃ F, reconstructionEquiv κ.symm a = ⟦F⟧ ∧ induced F = a
theorem forget_not_injective :
    ¬ Function.Injective (fun a : {a : Family (Fin 2) (Fin 2 × Fin 2) // a.IsComplete ∧ profile a = ![2, 2]} => a.val.forget)
theorem no_equivariant_family {a : Family (Fin 2) n} (h : a.IsComplete) (hp : profile a = ![2, 2]) :
    ∃ U : Matrix.unitaryGroup n ℂ, ∀ σ : Fin 2 ≃ Fin 2, (fun i => (a i).conj U) ≠ a ∘ σ
```

`Presentations κ n` is the quotient of unitary coordinate maps by left
composition with `tensorUnitary`; `profile a i` is the `d_i` read from
`finrank (a i)`.

### The bridge (M3)

```lean
structure State (A : Alg n) where
  toFun : A →ₗ[ℂ] ℂ
  map_one : toFun 1 = 1
  nonneg : ∀ X : A, 0 ≤ (toFun (star X * X)).re ∧ (toFun (star X * X)).im = 0

def State.restrict {A B : Alg n} (h : A ≤ B) : State B → State A
def State.ofDensity (ρ : Anamnesis.Density n) : State (⊤ : Alg n)
def roles (a : Family (Fin 3) n) : Alg n × Alg n × Alg n   -- a_AB, a_BC, a_B
theorem inf_roles {a : Family (Fin 3) n} (r : Realization a) : (a 0 ⊔ a 1) ⊓ (a 1 ⊔ a 2) = a 1
abbrev ObsDatum (a : Family (Fin 3) n) :=
  Function.Pullback (State.restrict (le_AB a) : State (a 0 ⊔ a 1) → State (a 1))
    (State.restrict (le_BC a) : State (a 1 ⊔ a 2) → State (a 1))
def compareObs (a : Family (Fin 3) n) : Anamnesis.Density n → ObsDatum a
abbrev ObsCompletion (a) (d : ObsDatum a) := {ρ // compareObs a ρ = d}

noncomputable def obsDatumEquiv {a} (r : Realization a) :
    ObsDatum a ≃ Anamnesis.Datum (r.κ 0) (r.κ 1) (r.κ 2)
theorem obsDatumEquiv_compare {a} (r : Realization a) (ρ) :
    obsDatumEquiv r (compareObs a ρ) = Anamnesis.compare (coords r ρ)
noncomputable def completionEquiv {a} (r : Realization a) (d : ObsDatum a) :
    ObsCompletion a d ≃ Anamnesis.Completion (obsDatumEquiv r d)
theorem completionEquiv_apply_coe {a} (r : Realization a) (d) (ρ : ObsCompletion a d) :
    (completionEquiv r d ρ).val = coords r ρ.val

noncomputable def thetaFor (a : Family (Fin 3) n) (h : a.IsComplete) : ObsDatum a → Matrix n n ℂ
noncomputable def recoverFor (a) (h : a.IsComplete) : ObsDatum a → Anamnesis.Density n
def MarkovFor (a) (h : a.IsComplete) (ρ : Anamnesis.Density n) : Prop
noncomputable def cmiFor (a) (h : a.IsComplete) (ρ : Anamnesis.Density n) : ℝ
theorem thetaFor_eq {a} (h) (r : Realization a) (d) :
    thetaFor a h d = r.Fᴴ * Anamnesis.Theta (obsDatumEquiv r d) * r.F
theorem recoverFor_eq {a} (h) (r : Realization a) (d) :
    coords r (recoverFor a h d) = Anamnesis.recover (obsDatumEquiv r d)
theorem markovFor_iff {a} (h) (r : Realization a) (ρ) : MarkovFor a h ρ ↔ Anamnesis.Markov (coords r ρ)
theorem cmiFor_eq {a} (h) (r : Realization a) (ρ) : cmiFor a h ρ = Anamnesis.cmi (coords r ρ)
theorem recoverFor_val (a) (h) (d) : (recoverFor a h d).val = thetaFor a h d * (thetaFor a h d)ᴴ
theorem restrictBC_recoverFor (a) (h) (d) : (compareObs a (recoverFor a h d)).snd = d.snd
theorem restrictAB_recoverFor_iff (a) (h) (d) :
    (compareObs a (recoverFor a h d)).fst = d.fst ↔ IsStarNormal (thetaFor a h d)
theorem cmiFor_nonneg (a) (h) (ρ) : 0 ≤ cmiFor a h ρ
theorem markovFor_iff_cmiFor_eq_zero (a) (h) (ρ) : MarkovFor a h ρ ↔ cmiFor a h ρ = 0
noncomputable def markovEquivFor (a) (h) :
    {ρ // MarkovFor a h ρ} ≃ {d : ObsDatum a // IsStarNormal (thetaFor a h d)}
theorem entropy_gap_for (a) (h) (d) (hd : IsStarNormal (thetaFor a h d)) (ρ : ObsCompletion a d) :
    vonNeumannEntropy (recoverFor a h d) - vonNeumannEntropy ρ.val = cmiFor a h ρ.val
theorem recoverFor_eq_channel {a} (h) (r : Realization a) (d) :
    (Anamnesis.recover (obsDatumEquiv r d)).val =
      Anamnesis.ampliate (r.κ 0) (Anamnesis.petzChannel (obsDatumEquiv r d)) (obsDatumEquiv r d).sigma.val
theorem markovFor_conj (a) (h) (U : Matrix.unitaryGroup n ℂ) (ρ) :
    MarkovFor (a.conj U) (h.conj U) (conjDensity U ρ) ↔ MarkovFor a h ρ
```

`coords r ρ := reindex (B0) (conjDensity r.F ρ)` is the state in the
realization's tensor coordinates. `vonNeumannEntropy` on `Density n` is
Anamnesis's, whose unitary invariance is `vonNeumannEntropy_conjDensity`.

### Controls (M1–M3)

```lean
-- control 3 (M1)
theorem Models.blockPair_normalForm : ∃ nf : SpatialNormalForm blockPair, nf.J ≃ Fin 2 ∧ ∀ j, (nf.m j, nf.d j) = (1, 2)
theorem Models.blockPair_sup_commutant : blockPair ⊔ commutant blockPair = blockPair
theorem Models.blockPair_center_ne_bot : center blockPair ≠ ⊥
theorem Models.blockPair_mul_eq_zero : P * Q = 0 ∧ P ≠ 0 ∧ Q ≠ 0 ∧ P ∈ blockPair ∧ Q ∈ commutant blockPair
-- control 1 (M2)
theorem Models.qubitQutrit_isComplete : (qubitQutrit).IsComplete
theorem Models.qubitQutrit_profile : profile qubitQutrit = ![2, 3]
theorem Models.qubitQutrit_realization : induced (1 : Matrix _ _ ℂ) = qubitQutrit
theorem Models.qubitQutrit_roundTrip : reconstructionEquiv _ ⟦1⟧ = ⟨qubitQutrit, _⟩ ∧ reconstructionEquiv _ |>.symm ⟨qubitQutrit, _⟩ = ⟦1⟧
-- control 2 (M2)
theorem Models.cnot_conj_X : cnot * (X ⊗ₖ 1) * cnotᴴ = X ⊗ₖ X
theorem Models.cnot_conj_Z : cnot * (1 ⊗ₖ Z) * cnotᴴ = Z ⊗ₖ Z
theorem Models.xx_notMem_std : X ⊗ₖ X ∉ stdPair 0 ∧ X ⊗ₖ X ∉ stdPair 1
theorem Models.cnotPair_ne_std : ∀ σ : Fin 2 ≃ Fin 2, cnotPair ≠ stdPair ∘ σ
theorem Models.forget_cnotPair : cnotPair.forget = stdPair.forget
-- control 4 (M2)
theorem Models.leftQubit_normalForm : ∃ nf : SpatialNormalForm leftQubit, nf.J ≃ Fin 1 ∧ ∀ j, (nf.m j, nf.d j) = (4, 2)
theorem Models.leftQubit_refinements_isComplete : stdRefinement.IsComplete ∧ cnotRefinement.IsComplete
theorem Models.leftQubit_refinements_ne : stdRefinement ≠ cnotRefinement ∧ stdRefinement 0 = cnotRefinement 0
theorem Models.leftQubit_fixed (V : Matrix.unitaryGroup (Fin 4) ℂ) : (leftQubit).conj (1 ⊗ₖ V) = leftQubit
-- control 5 (M3)
theorem Models.ghz_markovFor_std : MarkovFor stdTriple _ zeroState
theorem Models.ghz_not_markovFor_ghzFamily : ¬ MarkovFor ghzFamily _ zeroState
theorem Models.ghz_cmiFor : cmiFor stdTriple _ zeroState = 0 ∧ cmiFor ghzFamily _ zeroState = Real.log 2
theorem Models.ghz_recoverFor : recoverFor ghzFamily _ (compareObs ghzFamily zeroState) = halfMix000_100
theorem Models.std_recoverFor : recoverFor stdTriple _ (compareObs stdTriple zeroState) = zeroState
-- boundary (M2)
theorem Models.singleLabel_isComplete_iff (D : Alg n) : (fun _ : Unit => D).IsComplete ↔ D = ⊤
theorem Models.doubleFull_not_commuting : ¬ (fun _ : Fin 2 => (⊤ : Alg (Fin 2))).Commuting
theorem Models.scalarSlots_isComplete : (![⊤, ⊥, ⊥] : Family (Fin 3) (Fin 2)).IsComplete
theorem Models.dimOne : (fun _ : Unit => (⊤ : Alg (Fin 1))).IsComplete ∧ (⊤ : Alg (Fin 1)) = ⊥
```

## Exact control calculations

`scripts/controls.py` (run with `uv run scripts/controls.py`, or
`nu tasks.nu controls`) computes every matrix and scalar identity of
PROPOSAL section 9 in exact arithmetic: algebra spans and commutants over `ℚ`
with `fractions.Fraction`, spectral quantities with sympy radicals. It exits
nonzero on any failure. At M0 it reports `56/56 exact checks passed`.

### What is certified, and what is not

The script certifies linear-algebra identities about specific matrices:
commutation of listed generators, dimensions of generated algebras and
commutants, membership and non-membership of named operators in named
subalgebras, the CNOT conjugation identities, corner dimensions and ranks,
and the GHZ/product recovery computation through the `Theta` formula of
Anamnesis. It certifies nothing about the generic theorems: not that the
spans it computes are what `⨆` denotes in Lean (that is R0 and the models'
proofs), not the normal form, not reconstruction, uniqueness, or the
equivariance obstruction, not a channel identity or an operational Markov
verdict (control 5's `cmi = log 2` is an entropy computation, and Markov
failure follows in Lean from `markov_iff_cmi_eq_zero`, not from the script).

Conventions of the script are those of C4 and C7 with lexicographic product
bases. Complex dimensions of the rational spans equal the rational dimensions
because every generator used is a real matrix; this is a fact about the
specific generators, checked by the script's construction, not a general
principle the Lean proofs rely on.

### Boundary checks

The single-label family `End(ℂ²)` generates `End(ℂ²)`; the two-label family
`(End(ℂ²), End(ℂ²))` generates it but `X Z ≠ Z X` breaks pairwise
commutation; `(End(ℂ²), ℂ1)` and `(End(ℂ²), ℂ1, ℂ1)` are complete;
`End(ℂ¹)` has dimension one. Control 3 is the converse failure (commutation
without generation).

### Control 1

On `ℂ² ⊗ ℂ³`: `a₁ = M₂ ⊗ 1`, `a₂ = 1 ⊗ M₃` commute, have dimensions `4, 9`,
generate the `36`-dimensional full algebra, are mutual commutants, and have
scalar centers.

### Control 2

`CNOT` is unitary, `C (X ⊗ 1) C* = X ⊗ X`, `C (1 ⊗ Z) C* = Z ⊗ Z`; the
conjugated pair `b` commutes and generates `M₄`, as does the standard pair
`a`; `X ⊗ X ∈ b₁`, `Z ⊗ Z ∈ b₂`, and neither lies in `a₁` or `a₂`. Hence
`{b₁, b₂} ≠ {a₁, a₂}` even after label exchange. The non-membership is the
certificate F1 uses.

### Control 3

`D = M₂ ⊕ M₂` has dimension `8`; `D' = ℂ1 ⊕ ℂ1` has dimension `2`; they
commute; `D ⊔ D' = D ≠ M₄`; `Z(D) = D'` has two sectors; `D'' = D`.
`P = diag(1,1,0,0) ∈ D`, `Q = 1 - P ∈ D'`, both nonzero with `P Q = 0`. Each
sector has `dim (p D p) = 4 = 2²` and `rank p = 2 = 1 · 2`, so
`(m, d) = (1, 2)` twice, `8 = 4 + 4`, `4 = 2 + 2`.

### Control 4

`D = M₂ ⊗ 1₄` on `ℂ⁸`: `dim D = 4`, `Z(D) = ℂ1`, `D' = 1 ⊗ M₄` of dimension
`16`, `D'' = D`, `(m, d) = (4, 2)`, `D ⊔ D' = M₈`. The two three-factor
refinements `(D, 1 ⊗ a₁, 1 ⊗ a₂)` and `(D, 1 ⊗ b₁, 1 ⊗ b₂)` are both
complete; `1 ⊗ CNOT` fixes `D` pointwise; `1 ⊗ X ⊗ X` lies in `1 ⊗ b₁` and
in neither `1 ⊗ aᵢ`; the supplied `D` is the same member of both.

### Control 5

`G = CNOT_{A→C} CNOT_{A→B} (H ⊗ 1 ⊗ 1)` is unitary and `G|000⟩ = (|000⟩ + |111⟩)/√2`.
For `ρ = |000⟩⟨000|`: in `F = 1` coordinates `Theta` is normal,
`recover (compare ρ) = ρ`, `cmi = 0`. In `G` coordinates the state is the GHZ
projector, `σ_AB = τ_BC = (|00⟩⟨00| + |11⟩⟨11|)/2`, `γ_B = 1/2`, joint
entropy `0`, `S(AB) = S(BC) = S(B) = log 2`, `cmi = log 2 > 0`, `Theta` is
normal (so a Markov completion of the datum exists),
`recover = (|000⟩⟨000| + |111⟩⟨111|)/2` with both supplied marginals, and
`G* recover G = (|000⟩⟨000| + |100⟩⟨100|)/2 ≠ ρ`, whereas the `F` family
returns `ρ`. The pulled-back recovery also differs from the GHZ projector,
consistent with GHZ not being Markov.

## Module layout and milestone mapping

Namespace `Merismos` throughout. `Merismos.lean` is the only importer of
`Merismos/Status.lean`.

| Module | Contents | Milestone |
| --- | --- | --- |
| `Merismos/Family.lean` | `Alg`, `commutant`, `center`, `Family`, `IsComplete`, `forget`, `embedAt`, `LocalAlgebra`, `Realization` | M0, implemented |
| `Merismos/Recon/Mathlib.lean` | compiled dependency reconnaissance against mathlib | M0, implemented |
| `Merismos/Recon/Anamnesis.lean` | compiled reconnaissance of the Anamnesis and Amalgam interfaces | M0, implemented |
| `Merismos/Status.lean` | typed manifest | M0, every milestone |
| `Merismos/Algebra/Spectral.lean` | S1: spectral projections inside a star subalgebra | M1 |
| `Merismos/Algebra/Corner.lean` | S3–S6: corner algebras, minimal projections, the scalar polar step | M1 |
| `Merismos/Algebra/MatrixUnits.lean` | S7: matrix units | M1 |
| `Merismos/Algebra/Commutant.lean` | S10, S12: coordinate commutant lemma, `commutant_commutant`, the criterion | M1 |
| `Merismos/Algebra/NormalForm.lean` | S2, S8, S9, S11: `SpatialNormalForm`, sectors, invariants | M1 |
| `Merismos/Family/Coordinates.lean` | R0, N0: `embedAt` laws, `tensorUnitary`, `piSplitAt` transport, `conjBy` | M2 |
| `Merismos/Family/Reconstruction.lean` | R1–R7, R9 | M2 |
| `Merismos/Family/Multiplication.lean` | R8 | M2 |
| `Merismos/Family/Uniqueness.lean` | N1–N7 | M2 |
| `Merismos/Forgetting.lean` | F1, F2 | M2 |
| `Merismos/Observation.lean` | B1–B2 | M3 |
| `Merismos/Bridge.lean` | B0, B3–B10 | M3 |
| `Merismos/Models/BlockPair.lean` | control 3 | M1 |
| `Merismos/Models/QubitQutrit.lean`, `Models/Cnot.lean`, `Models/Multiplicity.lean`, `Models/Boundary.lean` | controls 1, 2, 4 and the boundary instances | M2 |
| `Merismos/Models/Ghz.lean` | control 5 | M3 |

Preamble for matrix modules: `open Matrix` and
`open scoped Kronecker ComplexOrder`, with `MatrixOrder` and
`Matrix.Norms.L2Operator` only where the CFC or positivity API needs them.

## Risks and open questions

- **Unpublished Anamnesis remote (M0, open).** See the dependency-source
  finding above. Closure of M0's "fresh root build without unversioned sibling
  sources" needs the Anamnesis repository published with `cee4f48b`
  reachable; the manifest already names that source.
- **Dependent index bookkeeping in R4.** The recursion removes one label and
  works on `Π j : {j // j ≠ i}, κ j`. Mitigation: state R2–R3 for an
  arbitrary binary split `Matrix (L × K) …` and let a single transport lemma
  (`Equiv.piSplitAt`) do all the reindexing; alternatively recurse on
  `Fin k`-indexed families with `Fin.consEquiv` and transport the general `I`
  through `Fintype.equivFin`. Decide at M2 start after prototyping R0.
- **Star structure on `⨂[ℂ] i, a i` (R8).** mathlib provides `StarRing`
  only on the binary tensor product. Options: define the star on the
  `PiTensorProduct` locally through `PiTensorProduct.lift` applied to the
  multilinear map `(xᵢ) ↦ tprod (star ∘ xᵢ)` composed with a conjugation of
  scalars, or export `mulEquiv` as an `AlgEquiv` with `mulEquiv_star_tprod`
  and derive the `≃⋆ₐ` packaging from a `StarRing` instance if it is added.
  PROPOSAL section 6 requires bijectivity and the elementary-tensor law; the
  star law on elementary tensors is stated and proved either way, and the
  reviewer decides whether the `AlgEquiv` plus star law meets "star-algebra
  isomorphism" or whether the local instance is mandatory.
- **S5/S7 length.** The ideal and maximal-family arguments are elementary
  but long in Lean. A single well-chosen induction (on `rank`) covers both;
  the plan allows an alternative route to S7 through Jacobson density
  (`jacobson_density` is available) if the direct argument stalls, at the cost
  of proving semisimplicity of `D` first (the orthogonal-complement argument
  of PROPOSAL section 3).
- **Corner algebras.** S3–S8 are stated for `CornerAlgebra p`, a local
  structure, to avoid restating closure hypotheses. Keep it minimal and
  internal to `Merismos/Algebra`; nothing public depends on it.
- **Bridge coordinates.** Anamnesis's `Datum` is indexed by three types with
  `Fintype`/`DecidableEq`; the realization gives `κ : Fin 3 → Type`, and B0
  must produce these three types and their instances definitionally enough
  for `Density (κ 0 × κ 1)` to typecheck without `cast`. Prototype B0 before
  B3.
- **Scalar slots.** `Nonempty (κ i)` with `card = 1` is allowed everywhere;
  `embedAt` on a one-element factor is the identity map on scalars, and N5's
  kernel includes such slots. The boundary instances of PROPOSAL section 9
  test this at M2.
