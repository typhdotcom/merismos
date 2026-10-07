# Merismos proof plan

This is the proof record for [PROPOSAL.md](PROPOSAL.md): pinned revisions,
conventions, the dependency inventory against the pinned mathlib, Amalgam and
Anamnesis, the source-to-obligation map, the proof route for the spatial normal
form, reconstruction and the normalizer theorem, the planned signatures, and
the exact control calculations. PROPOSAL.md owns the contract, README.md
describes the built results, and `REVIEW.md` carries the coordination state.

Built status at this revision: M0–M4 accepted; the declared contract is complete.
The compiled content is the algebra datum, the completeness predicate,
the realization structure (`Merismos/Family.lean`), the spatial structure of
one algebra (`Merismos/Algebra/`), reconstruction, the multiplication
isomorphism, uniqueness and the reconstruction equivalence
(`Merismos/Family/`), the forgetting obstruction (`Merismos/Forgetting.lean`),
the observation and recovery bridge to Anamnesis (`Merismos/Bridge/`),
controls 1–5 and the boundary cases (`Merismos/Models/`), two reconnaissance
modules, and the Status manifest. Routes S, R, N, F and B below describe the
compiled proofs, and the [source-to-obligation map](#source-to-obligation-map)
accounts for every contract endpoint.

## Pinned revisions

| Component | Revision |
| --- | --- |
| Lean toolchain | `leanprover/lean4:v4.33.1` |
| mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` (v4.33.1), inherited |
| Amalgam | `3c4d560721018ede2f9af7e01e91e95cfb076a1e`, inherited through Anamnesis |
| Anamnesis | `cee4f48b03d4c0a568c852da13966178b163b5ff`, the accepted N4 candidate; required directly in `lakefile.toml` |

Anamnesis is required by git from `ssh://git@git.typh.com:2222/typh/anamnesis.git`
at the accepted candidate revision; mathlib and Amalgam are inherited from it, so
the whole chain elaborates against one Lean/mathlib pair. The candidate
`cee4f48b` is pinned rather than the acceptance commit `6f3f5e23` because the
latter changes only README, PLAN, PROPOSAL and REVIEW, with identical Lean
sources and package configuration; the accepted qualifications are read from
that snapshot. The remote serves the pinned revision; fresh resolution of every
manifest entry from its published source was verified at M0 review.

## Status legend

- **AVAILABLE** — a mathlib, Amalgam or Anamnesis declaration discharges the
  obligation directly, in the form quoted.
- **LOCAL** — routine; a planned local proof for which no direct imported
  discharge was identified.
- **LOCAL-HEAVY** — substantive theorem work with no formal source in the
  pinned dependencies.
- **PROVED** — compiled in a Merismos module through the root import, with
  only `propext`, `Classical.choice` and `Quot.sound` in its axiom closure.

Evidence labels in the inventory: **✓** means a compiled `example` in
`Merismos/Recon/Mathlib.lean` or `Merismos/Recon/Anamnesis.lean` restates the
declaration with its hypotheses at the pinned revision; **§** means the
declaration was read at the stated path and line but is not restated in a
compiled example; **◆** means the declaration is used by a compiled Merismos
proof of route S, R, N or F, whose compilation is the evidence. In a table cell a label covers every name back to the
previous label; in prose it covers only the name it follows. Coordinate
expressions marked ✓ are restated at their types, with their actions, in
section `CoordinateTransports` of `Merismos/Recon/Mathlib.lean` or beside the
Anamnesis declaration they use.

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
  paper asserts it as standard; route S below is its proof through
  irreducible subspaces and Schur's lemma, and the three notions it conflates
  in passing — abstract
  algebra isomorphism, concrete representation, unitary realization — are
  kept apart by conventions C2–C5.
- **Davidson** — *C\*-algebras by example*, III.1 (finite-dimensional
  C\*-algebras), for the textbook material behind route S: the
  multiplicity decomposition, minimal central projections and the double
  commutant theorem. Only the finite-dimensional, concrete case is used, and
  route S derives it from invariant subspaces of the supplied space.

`Mₙ` abbreviates `Matrix n n ℂ`, `D'` the commutant, `Z(D) = D ∩ D'`,
`a(S)` the join of the members with labels in `S`. Kronecker products of
matrices are `⊗ₖ`. Statements about `dim` are complex dimensions
(`Module.finrank ℂ`). `Tr` is the ordinary matrix trace on the algebra
named by its subscript; `Tr_K Z` is the trace of a `Matrix K K ℂ`, never a
trace on a larger space.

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
predicate itself needs neither. `Nonempty I` is not part of the datum. It is
a hypothesis of the uniqueness endpoints (route N), where it is necessary:
with `I` empty and `card n = 1`, both `F = 1` and `G = -1` induce the empty
family, but the tensor product of an empty tuple of local unitaries is `1`,
so `G ≠ (⨂ᵢ uᵢ) F` for every `u`. The reconstruction base case at empty `I`
(R3) is kept separate from the uniqueness endpoint.

### C4 — Product coordinates

Given factor index types `κ : I → Type`, each with `Fintype`, `DecidableEq`
and `Nonempty`, the tensor product `⨂ᵢ Kᵢ` is represented by
`Matrix (Π i, κ i) (Π i, κ i) ℂ`: the product of all factor indices, with no
association or ordering convention to fix at all. The local factor algebra is
`LocalAlgebra κ i := StarAlgebra.adjoin ℂ (Set.range (embedAt κ i))` where
`embedAt κ i Y` is the matrix `(x, y) ↦ if (∀ j ≠ i, x j = y j) then Y (x i) (y i) else 0`.
That the range of `embedAt κ i` is already a star subalgebra (so the adjoin is
literally the image) is `localAlgebra_eq_range` (R0); `embedAt κ i Y` is the
tensor product `tensorMatrix (update 1 i Y)` with entries
`∏ⱼ (update 1 i Y) j (x j) (y j)`.

The binary form `Matrix (L × K) (L × K) ℂ` with `⊗ₖ` is used inside proofs
(route S produces one block `L ⊗ ℂᵈ` at a time; route R peels the label
`none` of `Option α` through `optionSplit κ : (Π j, κ (some j)) × κ none ≃ Π o, κ o`).

For the Anamnesis bridge the three-label case is reindexed to the
right-associated product by an explicit equivalence

```lean
def triple (κ : Fin 3 → Type) : (∀ i, κ i) ≃ κ 0 × (κ 1 × κ 2)
```

built from `Fin.consEquiv` twice and the unique-index equivalence for
`Fin 0`; its defining property is `triple κ x = (x 0, (x 1, x 2))`. Every
bridge signature uses the right-associated coordinates through this map,
never the raw `Π i, κ i`.

### C5 — Realizations

`Realization a` bundles `κ`, its instances, a matrix
`F : Matrix (Π i, κ i) n ℂ` with `Fᴴ * F = 1` and `F * Fᴴ = 1`, and
`local_eq : ∀ i, (fun X => F * X * Fᴴ) '' (a i) = LocalAlgebra κ i` as sets.
The orientation is PROPOSAL section 4's: `F` sends ambient vectors to tensor
coordinates and `F a(i) F* = LocalAlgebra`. Equality of embedded sets is
chosen over an equality of `StarSubalgebra.map` images so that the definition
carries no proof that conjugation by a rectangular unitary is a star algebra
map; that is `conjBy`/`conjAlg` (R0), and `conjAlg_eq_of_image_eq` and
`Realization.conjAlg_eq` convert between the two forms.

`F` is rectangular: its row index is the product type and its column index
the ambient `n`. Every imported Anamnesis transport API is for square
unitaries (`Matrix.unitaryGroup ι ℂ`) or for index equivalences; the
rectangular case is supplied by the local lemma B3' (`Density.conjRect`).
For a three-label realization,
`r.Ftri : Matrix (κ 0 × (κ 1 × κ 2)) n ℂ := Matrix.reindex (triple r.κ) (Equiv.refl n) r.F`
is again a rectangular unitary and is the matrix used in every bridge formula.

The dimension profile of a realization is `i ↦ Fintype.card (κ i)`. Two
realizations are compared after identifying profiles by index equivalences
`e i : κ i ≃ κ' i`, which act inside each factor through
`Equiv.piCongrRight e : (Π i, κ i) ≃ (Π i, κ' i)`, `x ↦ fun i => e i (x i)` ✓;
a coordinate map transports as `Matrix.reindex (Equiv.piCongrRight e) (Equiv.refl n) F`
and each local factor by `Matrix.reindexAlgEquiv` along `e i`. This is the
"matching factor dimensions" of PROPOSAL section 6.

### C6 — Spatial normal form data

For a single `D : Alg n`, the normal form is a finite nonempty sector type
`J`, positive multiplicities `m j` and block sizes `d j`, and a rectangular
unitary `V : Matrix (Σ j, Fin (m j) × Fin (d j)) n ℂ` with
`V D V* = ⨁ⱼ 1_{m j} ⊗ M_{d j}` and `V D' V* = ⨁ⱼ M_{m j} ⊗ 1_{d j}` as
equalities of embedded sets, the blocks chosen independently
(`blockDiagonal`, `oneKronecker`, `kroneckerOne` in `Merismos/Algebra/Blocks.lean`).
Sectors are identified with the minimal nonzero central projections
`p j ∈ Z(D)` by `V p_j V* = blockIndicator j`. The corner
`corner D p = {p X p | X ∈ D}` is a `Submodule`, not a unital subalgebra of
`Matrix n n ℂ`, and its dimension and the rank of `p_j` recover
`(m_j, d_j)`.

### C7 — States, restriction, and trace normalization

A state on a complex star algebra (in particular an observable algebra
`A : Alg n`, as a type) is `ω : A →ₗ[ℂ] ℂ` with `ω 1 = 1` and
`0 ≤ ω (star X * X)` in the complex order, i.e. real and nonnegative. Restriction along `A ≤ B` is
precomposition with `StarSubalgebra.inclusion`. The global state of a density
`ρ` is `X ↦ (ρ * X).trace` with ordinary trace on `Matrix n n ℂ`. Every
density-representative statement is on the factor coordinates `κ 0 × κ 1`
etc. of a realization, with ordinary trace there; an ambient density
extending a local state `σ` is `(1/m) 1ₘ ⊗ σ`, never `1ₘ ⊗ σ`. This is
Anamnesis's convention (`uniformExtension`, `trace_uniformExtension_mul`)
and route B never renormalizes.

Traces of local factors are always written with their space: in the
averaging law `E(W) = (1 / card K) • Σ_{r s} (1 ⊗ E_rs) W (1 ⊗ E_sr)` of
`scripts/controls.py`, `Tr_K Z` is the trace of `Z : Matrix K K ℂ`, and the
ambient trace of `1 ⊗ₖ Z` on `L × K` is `card L · Tr_K Z`, not `Tr_K Z`. The
check `E(1_{L×K}) = 1_{L×K}` while `Tr_{L×K}(1)/card K = card L` (equal to
`2`, not `1`, for `card L = card K = 2`) is in `scripts/controls.py`.

### C8 — Transport

Ambient conjugation by `U ∈ unitaryGroup n ℂ` acts on families by
`i ↦ U a(i) U*` and on realizations by `F ↦ F U*`. Relabelling by `σ : I' ≃ I`
acts by precomposition, `a ↦ a ∘ σ`, with profile `κ ∘ σ` and coordinates
through `(Equiv.piCongrLeft κ σ).symm : (Π i, κ i) ≃ (Π i', κ (σ i'))`,
`x ↦ fun i' => x (σ i')` ✓ (N6). Local unitaries
`u : Π i, unitaryGroup (κ i) ℂ` act on product coordinates through
`⨂ᵢ uᵢ`, defined as the matrix `(x, y) ↦ Π i, uᵢ (x i) (y i)`, and on
realizations by left composition. Every invariance claim in routes N and B is
a covariance law for these three actions. Permuting the three roles of the
bridge is a fourth action, on the ordered role assignment; it is stated
separately in B10 and is not an invariance of Markovness.

## API inventory

Paths are relative to the mathlib checkout root, or to the Anamnesis and
Amalgam roots where stated. Evidence labels are as in the status legend.

### Structure theory of finite-dimensional algebras

| Declaration | File | Exact form / hypotheses |
| --- | --- | --- |
| `IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed` ✓ | `RingTheory/SimpleModule/IsAlgClosed.lean:22` | `[Field F] [IsAlgClosed F] [Ring R] [Algebra F R] [IsSimpleRing R] [FiniteDimensional F R] → ∃ n (_ : NeZero n), Nonempty (R ≃ₐ[F] Matrix (Fin n) (Fin n) F)`; bare algebra equivalence |
| `IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed` ✓ | same file, line 33 | `[IsSemisimpleRing R] [FiniteDimensional F R] → ∃ n (d : Fin n → ℕ), (∀ i, NeZero (d i)) ∧ Nonempty (R ≃ₐ[F] Π i, Matrix (Fin (d i)) (Fin (d i)) F)`; no multiplicities, no representation |
| `IsArtinianRing.isSemisimpleRing_iff_jacobson` ✓ | `RingTheory/Artinian/Module.lean:650` | `[IsArtinianRing R] : IsSemisimpleRing R ↔ Ring.jacobson R = ⊥` |
| `IsSemisimpleModule` ✓ | `RingTheory/SimpleModule/Basic.lean:65` | a class extending `ComplementedLattice (Submodule R M)` |
| `jacobson_density` § | `RingTheory/SimpleModule/Basic.lean:568` | `[IsSemisimpleModule R M] (f : End (End R M) M) (s : Finset M) : ∃ r : R, ∀ m ∈ s, f m = r • m` |
| `IsSimpleRing.matrix` ✓ | `RingTheory/SimpleRing/Matrix.lean:21` | `IsSimpleRing (Matrix ι ι A)` for simple `A`, `[Nonempty ι]` |
| `Algebra.IsCentral.matrix` ✓ | `Algebra/Central/Matrix.lean:30` | `IsCentral K (Matrix ι ι D)` for central `D`; with `IsCentral.self` gives `IsCentral ℂ (Matrix n n ℂ)` |
| `Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo` § | `LinearAlgebra/Eigenspace/Pi.lean:148` | simultaneous generalized-eigenspace decomposition of a commuting family; not used by route S |

Route S does not use the first two rows. They are inventoried because
PROPOSAL section 10 names them and because the
[gap analysis](#the-algebraic-versus-unitary-gap) needs their exact form.

### Star subalgebras, centralizers, unitaries, functional calculus

| Declaration | File | Exact form / hypotheses |
| --- | --- | --- |
| `StarSubalgebra.centralizer` ✓ | `Algebra/Star/Subalgebra.lean:312` | `(s : Set A) : StarSubalgebra R A`, the plain centralizer of `s ∪ star s` |
| `StarSubalgebra.mem_centralizer_iff` ✓ | same, line 321 | `z ∈ centralizer R s ↔ ∀ g ∈ s, g * z = z * g ∧ star g * z = z * star g`; `R` explicit |
| `StarAlgebra.adjoin` ✓, `adjoin_le_iff` § | same, lines 433, 485 | the generated star subalgebra and its universal property |
| `StarAlgebra.adjoin_le_centralizer_centralizer` ✓ | same, line 580 | `adjoin R s ≤ centralizer R (centralizer R s)`; the easy half of double commutation |
| `StarSubalgebra.completeLattice` ✓ | same, line 668 | `⨆ i, a i` exists; `coe_iSup_of_directed` at line 959 needs directedness and is not usable for a general join |
| `Subalgebra.centralizer_coe_sup` ✓, `centralizer_coe_iSup` § | `Algebra/Algebra/Subalgebra/Centralizer.lean:41,46` | centralizer of a join is the meet of centralizers, at the `Subalgebra` level |
| `Subalgebra.centralizer_tensorProduct_eq_center_tensorProduct_left` § | same, line 180 | commutant of `A ⊗ 1` in `A ⊗ B` is `Z(A) ⊗ B` for free `B`; abstract tensor form, an alternative to R1–R2 not taken |
| `Unitary.conjStarAlgAut` ✓ | `Algebra/Star/UnitaryStarAlgAut.lean:34` | `unitary R →* (R ≃⋆ₐ[S] R)`, `u ↦ (x ↦ u * x * star u)`; `S R` explicit |
| `Unitary.conjStarAlgAut_ext_iff` ✓ | same, line 74 | under `Algebra.IsCentral S R`: conjugations agree iff `u₁ = α • u₂` |
| `Matrix.unitaryGroup`, `mem_unitaryGroup_iff` ✓ | `LinearAlgebra/UnitaryGroup.lean:60,72` | `A * star A = 1`; square matrices only |
| `Matrix.kronecker_mem_unitary` ✓ | same, line 91 | Kronecker products of unitaries are unitary |
| `Matrix.IsHermitian.spectral_theorem` ✓ | `Analysis/Matrix/Spectrum.lean:141` | `A = conjStarAlgAut 𝕜 _ hA.eigenvectorUnitary (diagonal (ofReal ∘ hA.eigenvalues))` |
| `Matrix.IsHermitian.eigenvectorUnitary`, `eigenvalues` § | same, lines 87, 65 | the unitary and the real eigenvalue function |
| `Matrix.IsHermitian.instContinuousFunctionalCalculus` §, `cfc_polynomial` ✓ | `Analysis/Matrix/HermitianFunctionalCalculus.lean:97`, `Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Unital.lean:592` | the Hermitian CFC on matrices; `cfc (fun x => q.eval x) a = aeval a q` for `q : ℝ[X]`; the spectral mechanism of the M0 plan; not used by the compiled route S |
| `IsStarProjection` § | `Algebra/Star/StarProjection.lean` | self-adjoint idempotents, the projection notion used throughout route S |
| `Module.finrank_matrix` ✓ | `LinearAlgebra/Dimension/Constructions.lean:263` | `finrank R (Matrix m n M) = card m * card n * finrank R M` |
| `Submodule.finrank_add_finrank_orthogonal` ✓ | `Analysis/InnerProductSpace/Projection/FiniteDimensional.lean:112` | dimension count for orthogonal complements |
| `Matrix.toMatrixInnerProductSpace` ✓ | `Analysis/Matrix/Order.lean:336` | `(M : Matrix n n 𝕜) (hM : M.PosSemidef) : letI := M.toMatrixSeminormedAddCommGroup hM; InnerProductSpace 𝕜 (Matrix n n 𝕜)` with `⟪x, y⟫ = (y * M * xᴴ).trace`; a definition to be installed locally, not an instance to infer under an arbitrary matrix norm; at `M = 1` it is the Hilbert–Schmidt pairing |
| `Matrix.PosSemidef.mul_mul_conjTranspose_same` ✓ | `LinearAlgebra/Matrix/PosDef.lean:321` | `(hA : A.PosSemidef) (B : Matrix m n R) : (B * A * Bᴴ).PosSemidef`; rectangular `B`, the positivity input of B3' |
| `LinearMap.injective_iff_surjective_of_finrank_eq_finrank` ✓ | `LinearAlgebra/FiniteDimensional/Lemmas.lean:197` | for `f : V →ₗ[K] W` with `finrank K V = finrank K W`; the bijectivity step of R8 |

### Tensor products and Kronecker calculus

| Declaration | File | Exact form / hypotheses |
| --- | --- | --- |
| `Matrix.kroneckerMap`, `kronecker` §, `mul_kronecker_mul` ✓, `one_kronecker_one`, `kronecker_assoc`, `kroneckerMap_reindex`, `conjTranspose_kronecker`, `trace_kronecker` § | `LinearAlgebra/Matrix/Kronecker.lean` | the binary calculus used inside routes S, R, N |
| `Matrix.kroneckerTMulStarAlgEquiv` ✓ | `RingTheory/MatrixAlgebra.lean:264` | `Matrix m m A ⊗[R] Matrix n n B ≃⋆ₐ[S] Matrix (m × n) (m × n) (A ⊗[R] B)`; explicit args `m n R S A B` |
| `Matrix.kroneckerAlgEquiv` ✓ | same, line 289 | `Matrix m m R ⊗[R] Matrix n n R ≃ₐ[R] Matrix (m × n) (m × n) R` |
| `Algebra.TensorProduct` star instances §, `star_tmul` ✓ | `RingTheory/TensorProduct/Basic.lean:748,756`, `Algebra/Star/TensorProduct.lean:32` | `StarMul`, `StarRing` on the binary `A ⊗[R] B`, `star (x ⊗ₜ y) = star x ⊗ₜ star y`; binary only |
| `Algebra.TensorProduct.lift` ✓ | `RingTheory/TensorProduct/Basic.lean` | `(f : A →ₐ[S] C) (g : B →ₐ[R] C) (hfg : ∀ x y, Commute (f x) (g y)) : A ⊗[R] B →ₐ[S] C`; the control-3 multiplication map |
| `TensorProduct.lift`, `Basis.tensorProduct` § | `LinearAlgebra/TensorProduct/Basic.lean`, `LinearAlgebra/TensorProduct/Basis.lean:38` | bilinear lift and basis of a binary tensor product; nonvanishing of `P ⊗ₜ Q` for nonzero `P, Q` is derived from a pair of functionals through the lift (control 3) |
| `Module.finrank_tensorProduct` § | `LinearAlgebra/Dimension/Constructions.lean:376` | binary dimension formula |
| `PiTensorProduct.instAlgebra` ✓, `PiTensorProduct.liftAlgHom` ✓ | `RingTheory/PiTensorProduct.lean:155,208` | `liftAlgHom (f : MultilinearMap R A S) (one : f 1 = 1) (mul : ∀ x y, f (x * y) = f x * f y) : (⨂[R] i, A i) →ₐ[R] S`, with `liftAlgHom f one mul (tprod R x) = f x`; `mul` is a hypothesis on the multilinear map, which for the unordered product map is exactly pairwise commutation (R8) |
| `PiTensorProduct.lift` ✓ | `LinearAlgebra/PiTensorProduct/Basic.lean:428` | `MultilinearMap R s E ≃ₗ[R] (⨂[R] i, s i) →ₗ[R] E`; complex-multilinear only, so the conjugate-linear star is its lift into the conjugate module `ConjModule` (R7) |
| `Basis.piTensorProduct` ✓, `piTensorProduct_apply` ✓, `piTensorProduct_repr_tprod_apply` ✓ | `LinearAlgebra/PiTensorProduct/Basis.lean` | `[Finite ι] (b : Π i, Basis (κ i) R (M i)) : Basis (Π i, κ i) R (⨂[R] i, M i)`, with `B p = ⨂ₜ i, b i (p i)` and `B.repr (tprod x) p = Π i, (b i).repr (x i) (p i)`; the dimension route and the star construction of R8 |
| `PiTensorProduct.finite` ✓ | `LinearAlgebra/PiTensorProduct/Finite.lean:22` | `Module.Finite R (⨂[R] i, M i)` for finitely many finite modules |
| `Module.finrank_eq_card_basis` ✓, `Fintype.card_pi` ✓ | `LinearAlgebra/Dimension/StrongRankCondition.lean:451`, `Data/Fintype/Pi.lean` | `finrank R M = card ι` for a basis indexed by `ι`; `card (Π i, κ i) = Π i, card (κ i)` |
| `Finset.noncommProd` ✓, `mul_noncommProd_erase` ✓, `noncommProd_mul_distrib` § | `Data/Finset/NoncommProd.lean:247,342,392` | the unordered product of pairwise commuting elements of a noncommutative monoid, its peeling law `f a * (s.erase a).noncommProd f _ = s.noncommProd f _`, and its multiplicativity under cross-commutation |
| `TensorProduct.instInnerProductSpace` ✓ | `Analysis/InnerProductSpace/TensorProduct.lean:144` | product inner product on the binary Hilbert tensor product |
| `Matrix.reindexAlgEquiv` ✓ | `LinearAlgebra/Matrix/Reindex.lean:211` | relabelling as an algebra automorphism |
| `Equiv.piSplitAt` ✓ | `Logic/Equiv/Prod.lean:480` | `(Π j, β j) ≃ β i × Π j : {j // j ≠ i}, β j`; not on the compiled route, which peels `none` through `Equiv.piOptionEquivProd` |
| `Fin.consEquiv` ✓ | `Data/Fin/Tuple/Basic.lean:183` | `α 0 × (Π i, α (succ i)) ≃ Π i, α i` |
| `AlgEquiv.ofBijective` ✓, `StarAlgEquiv.ofAlgEquiv` ✓ | `Algebra/Algebra/Equiv.lean:558`, `Algebra/Star/StarAlgHom.lean:862` | `ofBijective (f : A →ₐ[R] B) (hf : Bijective f) : A ≃ₐ[R] B`; `ofAlgEquiv (f : A ≃ₐ[R] B) (map_star : ∀ x, f (star x) = star (f x)) : A ≃⋆ₐ[R] B` with `ofAlgEquiv f map_star x = f x`; the compiled packaging of R8 uses `StarAlgEquiv.ofBijective` on the star-algebra map directly |
| `Equiv.prodAssoc` ✓ | `Logic/Equiv/Prod.lean:101` | `(α × β) × γ ≃ α × (β × γ)`; reindexes `X ⊗ₖ 1_C` to right-associated coordinates, as in Anamnesis's `extC` (B3) |
| `Equiv.piCongrRight` ✓ | `Logic/Equiv/Basic.lean:143` | `(F : ∀ a, β₁ a ≃ β₂ a) : (∀ a, β₁ a) ≃ ∀ a, β₂ a`, `x ↦ fun a => F a (x a)`; profile matching inside each factor (C5, B7) |
| `Equiv.piCongrLeft` ✓, `piCongrLeft_symm_apply` ✓ | `Logic/Equiv/Basic.lean:847,859` | `piCongrLeft P e : (∀ a, P (e a)) ≃ ∀ b, P b` for `e : α ≃ β`; `(piCongrLeft P e).symm g a = g (e a)`; relabelling uses the `symm`, `x ↦ fun i' => x (σ i')` (C8, N6, N7, B10) |

### Anamnesis and Amalgam

Module paths are relative to the Anamnesis root, or the Amalgam root where
stated. ✓ rows are compiled in `Merismos/Recon/Anamnesis.lean`.

| Declaration | Module | Form consumed |
| --- | --- | --- |
| `Density` ✓ | `State.lean` | `val`, `posSemidef`, `trace_eq_one` |
| `marginalAB`, `marginalBC` ✓, `marginalB`, `traceA`, `traceC`, `traceRight`, `traceLeft` § | `Marginal.lean` | actual partial traces on `ιA × (ιB × ιC)` |
| `trace_traceRight_mul` ✓ | `Marginal.lean:194` | `(traceRight M * X).trace = (M * (X ⊗ₖ 1)).trace`; the normalization law of C7 |
| `Datum`, `compare`, `Completion`, `completion_equiv` ✓ | `Comparison.lean` | `Datum` is `Function.Pullback traceLeftDensity traceRightDensity` by `rfl`; `compare` is `Function.Pullback.lift marginalAB marginalBC marginalB_eq` by `rfl` |
| `Theta`, `recover`, `recover_val`, `marginalBC_recover`, `petzChannel`, `petzChannel_isChannel`, `recover_eq_channel_apply` ✓ | `Recovery.lean` | production reconstruction and channel |
| `Markov`, `cmi`, `cmi_nonneg`, `markov_iff_cmi_eq_zero` ✓ | `Markov.lean`, `Entropy.lean`, `Bridge.lean` | operational Markovness, conditional mutual information, the entropic bridge |
| `marginalAB_recover_iff_isStarNormal`, `markovCompletion_nonempty_iff_isStarNormal`, `markovCompletion_subsingleton`, `markovEquiv`, `entropy_gap` ✓ | `Completion.lean` | criterion, Markov fiber, closing equivalence, entropy gap |
| `conjDensity` ✓ | `Transport/Unitary.lean:249` | `(U : Matrix.unitaryGroup ι ℂ) (ρ : Density ι) : Density ι`, **square** unitary on one index type; `conjDensity_val` |
| `extC` ✓, `extC_apply` ✓, `extA`, `extB` § | `Extension.lean:101,124,90,95` | `extC X = reindex (Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC) (X ⊗ₖ 1)` by `rfl`, `extC X (a, b, c) (a', b', c') = if c = c' then X (a, b) (a', b') else 0`; `extA Y = 1 ⊗ₖ Y`, `extB Z = 1 ⊗ₖ (Z ⊗ₖ 1)`; the observable embeddings of B3 |
| `localUnitary` ✓ | `Transport/Unitary.lean:337` | `unitaryGroup ιA ℂ → unitaryGroup ιB ℂ → unitaryGroup ιC ℂ → unitaryGroup (ιA × ιB × ιC) ℂ`, the Kronecker triple |
| `conjLocal`, `conjDatum`, `compare_conjLocal`, `Theta_conjDatum`, `recover_conjDatum`, `markov_conjLocal_iff`, `cmi_conjLocal`, `completionCongr`, `isStarNormal_conj_iff`, `vonNeumannEntropy_conjDensity` ✓ | `Transport/Unitary.lean` | local-unitary covariance within the fixed three roles; `Theta_conjDatum : Theta (conjDatum U V W d) = localUnitary U V W * Theta d * star (localUnitary U V W)` |
| `localEquiv`, `reindexDensity`, `reindexLocal`, `reindexDatum`, `Theta_reindexDatum`, `recover_reindexDatum`, `markov_reindexLocal_iff`, `cmi_reindexLocal`, `vonNeumannEntropy_reindexDensity` ✓ | `Transport/Reindex.lean` | relabelling covariance for equivalences `eA : ιA ≃ ιA'`, `eB`, `eC` **inside each fixed role**; `Theta_reindexDatum : Theta (reindexDatum eA eB eC d) = reindex (localEquiv eA eB eC) (localEquiv eA eB eC) (Theta d)`; not a permutation of roles |
| `Models.bellDatum`, `Models.bell_completion_isEmpty` ✓ | `Models/Bell.lean` | the calibration of B9 |
| `Function.Pullback.lift`, `fiberLiftEquiv` ✓ | Amalgam `Core/Comparison.lean:79,127` | comparison and fiber interfaces |
| `Function.Pullback.congr`, `fiberLiftCongr`, `fiberLiftCongr_apply_coe` ✓ | Amalgam `Core/Comparison.lean:297,338,344` | `fiberLiftCongr eL eR eB hp hq eG hf hg c : {x // lift f g h x = c} ≃ {x' // lift f' g' h' x' = congr eL eR eB hp hq c}` with the underlying law `= eG x`; the transport behind B5 |

`Anamnesis.Status` is not imported anywhere, as directed.

### Route S dependencies

| Declaration | File | Use |
| --- | --- | --- |
| `jacobson_density` ◆, `isSemisimpleModule_iff` ◆ | `RingTheory/SimpleModule/Basic.lean:568` | `D'' = D` from semisimplicity of `ℂⁿ` as a `D`-module (S4) |
| `Module.End.exists_eigenvalue` ◆ | `LinearAlgebra/Eigenspace/Triangularizable.lean:63` | Schur's scalar case (S3) |
| `Submodule.starProjection` laws ◆ | `Analysis/InnerProductSpace/Projection/Basic.lean` | `starProjection_eq_self_iff`, `starProjection_apply_eq_zero_iff`, `sub_starProjection_mem_orthogonal`; S1–S3 |
| `Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection` ◆ | `Analysis/InnerProductSpace/Projection/Submodule.lean:36` | the decomposition step (S2) |
| `isSelfAdjoint_starProjection` ◆, `ContinuousLinearMap.adjoint_inner_left` ◆, `adjoint_inner_right` ◆, `star_eq_adjoint` ◆ | `Analysis/InnerProductSpace/Adjoint.lean:391,123,127,274` | star relations on operators (S1, S3) |
| `Matrix.toEuclideanCLM` ◆ | `Analysis/CStarAlgebra/Matrix.lean:103` | `Matrix n n ℂ ≃⋆ₐ[ℂ] (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)` (S4–S6) |
| `stdOrthonormalBasis` ◆, `OrthonormalBasis.mk` ◆, `OrthonormalBasis.sum_inner_mul_inner` ◆ | `Analysis/InnerProductSpace/PiL2.lean:714,508` | the adapted basis and Parseval (S5, S6) |
| `Matrix.blockDiagonal'` laws ◆ | `Data/Matrix/Block.lean` | `_apply_eq`, `_apply_ne`, `_mul`, `_injective`, `_diagonal`; block coordinates |
| `Matrix.rank_diagonal` ◆, `rank_mul_le_left` ◆, `rank_mul_le_right` ◆, `rank_one` ◆ | `LinearAlgebra/Matrix/Rank.lean:414,182,188,155` | ranks of sectors and of the two unitary laws (S9) |
| `Algebra.IsCentral.center_eq_bot` ◆ | `Algebra/Central/Basic.lean:35` | `⊤' = ⊥` (S10) |
| `Algebra.TensorProduct.lift_tmul` ◆, `TensorProduct.lift.tmul` ◆ | `RingTheory/TensorProduct/Maps.lean:168`, `LinearAlgebra/TensorProduct/Basic.lean:127` | the control-3 multiplication map and its kernel witness (S12) |

### Routes R, N, F dependencies

| Declaration | File | Use |
| --- | --- | --- |
| `StarSubalgebra.comap` ◆, `map_injective` ◆, `gc_map_comap` ◆, `StarAlgHom.range_eq_map_top` ◆, `StarAlgEquiv.ofInjective` ◆, `StarAlgHom.codRestrict` ◆ | `Algebra/Star/Subalgebra.lean` | `conjAlg`, the `bⱼ` of R4, the factor maps of N2 |
| `StarAlgebra.adjoin_le` ◆, `subset_adjoin` ◆ | same | `LocalAlgebra κ i = (embedAtHom κ i).range` |
| `Fintype.prod_sum` ◆, `Fintype.prod_boole` ◆, `Fintype.prod_eq_mul_prod_compl` ◆, `Fintype.prod_option` ◆, `Equiv.prod_comp` ◆ | `Algebra/BigOperators/Ring/Finset.lean:301`, `Algebra/BigOperators/GroupWithZero/Finset.lean:76`, `Algebra/BigOperators/Group/Finset/Piecewise.lean`, `Data/Fintype/BigOperators.lean:102`, `Algebra/BigOperators/Group/Finset/Defs.lean:750` | `tensorMatrix` laws and its transports (R0) |
| `Function.update_comp_eq_of_injective'` ◆, `Function.update_mul` ◆, `Finset.piecewise_insert` ◆ | `Logic/Function/Basic.lean`, `Algebra/Group/Pi/Lemmas.lean`, `Data/Finset/Piecewise.lean` | `embedAt` transports; generation by induction on labels |
| `Equiv.piOptionEquivProd` ◆, `Fintype.equivFinOfCardEq` ◆, `Fintype.equivOfCardEq` ◆, `finSuccEquiv` ◆ | `Logic/Equiv/Basic.lean:44`, `Data/Fintype/EquivFin.lean`, `Logic/Equiv/Fin/Basic.lean` | the recursion of R4–R5 and profile matching |
| `Matrix.matrix_eq_sum_single` ◆, `single_mul_single_same` ◆, `single_mul_mul_single` ◆ | `Data/Matrix/Basis.lean` | N1 and generation |
| `PiTensorProduct.lift` ◆, `lift.tprod` ◆, `PiTensorProduct.induction_on` ◆, `Module.compHom` ◆ | `LinearAlgebra/PiTensorProduct/Basic.lean:428,447,356`, `Algebra/Module/RingHom.lean:57` | the componentwise star (R7) |
| `PiTensorProduct.liftAlgHom` ✓◆, `Finset.noncommProd_mul_distrib` ◆, `mul_noncommProd_erase` ◆, `noncommProd_commute` ◆, `noncommProd_cons` ◆ | `RingTheory/PiTensorProduct.lean`, `Data/Finset/NoncommProd.lean` | `mulHom` (R8) |
| `Basis.piTensorProduct` ✓◆, `PiTensorProduct.finite` ✓◆, `LinearMap.injective_iff_surjective_of_finrank_eq_finrank` ◆, `StarAlgEquiv.ofBijective` ◆ | `LinearAlgebra/PiTensorProduct/*`, `LinearAlgebra/FiniteDimensional/Lemmas.lean:197`, `Algebra/Star/StarAlgHom.lean:1082` | bijectivity and packaging of `mulEquiv` |
| `Algebra.IsCentral` for matrices ◆ (through `commutant_top`) | `Algebra/Central/Matrix.lean` | scalar commutants in N1, N2, N4 |

### Negative searches

The following searches over `Mathlib/` at the pinned revision returned no
hit for the named patterns. A negative search rules out those names and
phrasings; it does not exclude an equivalent statement under a name the
search did not try. Each row states what the route does instead, so the plan
does not depend on the absence.

| Searched | Patterns | Consequence |
| --- | --- | --- |
| Skolem–Noether | `SkolemNoether`, `skolem` (only model theory and filter lemmas) | N1 proves spatial implementation of unital star maps out of `M_X`, and inner-ness of star automorphisms of `M_X`, locally |
| polar decomposition of matrices or operators | `polar` (only order-theoretic polars) | not on the route: S3 uses the scalar case `R* R = λ P_W` on an irreducible `W` |
| double commutant for subalgebras of `Matrix n n 𝕜` | `centralizer_centralizer` (only the defining property of `VonNeumannAlgebra` and closure lemmas) | S4 derives `D'' = D` from `jacobson_density` |
| star or inner product on `PiTensorProduct`, semilinear `PiTensorProduct.map` | `Star`/`Inner` in `RingTheory/PiTensorProduct.lean`, `LinearAlgebra/PiTensorProduct/*`, `Analysis`; `σ`-semilinear maps in `PiTensorProduct/Basic.lean` | R7 constructs the componentwise star through `ConjModule`; no Hilbert structure on the multi-tensor is needed since coordinates are matrices |
| `finrank` of `PiTensorProduct` | `finrank_piTensorProduct`, `rank_piTensorProduct` | R8 counts through `Basis.piTensorProduct` |
| matrix-unit systems, conditional expectations | `MatrixUnit`, `conditionalExpectation` in algebra files | routes S and R need neither; N1 uses the matrix units `E_xy` of `M_X` directly |
| simultaneous unitary diagonalization of commuting Hermitian matrices | `IsHermitian` with `Commute` in `Analysis/Matrix` | route S needs none; the center is read off the adapted basis (S8) |

## Source-to-obligation map

This is the M4 contract audit: every required endpoint of PROPOSAL sections
4–9 and every completion condition of section 13, with the compiled
declarations that discharge it, their hypotheses, and the evidence. Section
numbers refer to PROPOSAL.md; route labels refer to
[Proof route](#proof-route). Names are in namespace `Merismos` (models in
`Merismos.Models`). Ambient instances `[Fintype _] [DecidableEq _]` are
omitted. The tables abbreviate common contexts: `h : a.IsComplete`,
`r : Realization a`, `nf : SpatialNormalForm D`,
`hd : IsStarNormal (thetaFor h d)`, and `hρ : MarkovFor h ρ`.
Fixed profiles have finite nonempty factor types `κ i`; the generic tensor
star uses complex algebras with `StarRing` and `StarModule ℂ` instances.
Family-level bridge results take `[Nonempty n]` and `h`; realization-level
results take `r`. Additional nonemptiness and substantive restrictions are
shown in the rows. Full elaborated signatures and instance assumptions are
in the declarations and typed Status examples. No contract row is open.

Evidence kinds are kept apart:

- **compiled** — every named declaration is compiled by the warning-failing
  root build. `#audit_library` in `scripts/Axioms.lean` checks that every
  declaration of every `Merismos` module, auxiliary ones included, depends
  only on `propext`, `Classical.choice` and `Quot.sound`.
- **S** — restated by a typed `example` in `Merismos/Status.lean` at the
  stated generality; **D** — that example is `rfl` or `Iff.rfl`, so the
  definition itself has the stated form. Compilation checks the types;
  correspondence with the prose is a matter for review.
- **A** — additionally named in the `#print axioms` list of
  `scripts/Axioms.lean`, which prints its axioms individually.
- **source-inspected** — the [API inventory](#api-inventory) rows marked §
  and the consumed Anamnesis definitions (`petzChannel`, `supportProj`,
  `Markov`) were read at the pinned revisions; they are not compiled
  restatements.
- **reused** — `scripts/controls.py` (61/61 exact checks) and fresh
  resolution of the manifest from published sources, verified at earlier
  reviews; script and pins are unchanged.

An identifier scan resolved every backticked identifier in this file,
README.md and the module docstrings, and every declaration name in the
signature blocks below, against the root-import environment by name
suffix. It checks existence only; it does not check that the prose
describes the declaration correctly, and it does not see inferred
instances, mathlib-transitive dependencies or names inside multi-token code
spans. The remaining unresolved names are the M0 planned names listed with
their compiled replacements under [Planned signatures](#planned-signatures),
negative-search patterns, file and module names, mathematical notation, and
declarations of mathlib modules outside the import closure (§ rows).

Declarations added during the M4 audit are marked **M4**; the rest were
accepted at M1–M3.

### Section 4 — objects and hypotheses

| Endpoint | Declarations and hypotheses | Ev. |
| --- | --- | --- |
| embedded algebras, commutant, center, `C1` | `Alg n := StarSubalgebra ℂ (Matrix n n ℂ)`; `commutant D` (star centralizer of the set); `center D = D ⊓ commutant D`; `⊥` is the scalars (`StarSubalgebra.mem_bot`) | S D |
| completeness is exactly commutation and generation | `Family.IsComplete a ↔ (∀ i j, i ≠ j → ∀ X ∈ a i, ∀ Y ∈ a j, X * Y = Y * X) ∧ ⨆ i, a i = ⊤`; a `Prop` with no further field; `I` needs no instance | S D |
| realization with `F a(i) F* = LocalAlgebra` as equality | `Realization a`: factors `κ`, `F : Matrix (Π i, κ i) n ℂ`, `Fᴴ F = 1`, `F Fᴴ = 1`, `local_eq` as equality of embedded sets | S |
| positive dimension, nonempty labels | `[Nonempty n]` on the endpoints that need positive dimension: the normal form, existence of realizations (R5), `mulEquiv` and the family-level bridge; `[Nonempty I]` only on the uniqueness endpoints, where `emptyLabels_nonunique` shows it is necessary | S A |
| association, ordering and reindexing laws | product coordinates `Π i, κ i` need no convention (C4); bridge coordinates `triple` (B0) with `triple κ x = (x 0, (x 1, x 2))`; relabelling through `(Equiv.piCongrLeft κ σ).symm` and profile matching through `Equiv.piCongrRight` (`embedAt_relabel`, `embedAt_congr`, `conjAlg_ofEquiv_relabel`, `conjAlg_ofEquiv_congr`, `tensorMatrix_triple`) | S D, compiled |

### Section 5 — one algebra (route S, M1)

| Endpoint | Declarations and hypotheses | Ev. |
| --- | --- | --- |
| spatial normal form, `J` finite nonempty, `m, d > 0`, unitary `V`, both block equalities | `spatialNormalForm [Nonempty n] (D)`; fields `m_pos`, `d_pos`, `star_mul_self`, `mul_star_self`, `algebra_eq`, `commutant_eq` | S A |
| blocks are independent | `blockDiagonal S` membership is a choice `M j ∈ S j` per block; `oneKronecker`, `kroneckerOne` as ranges | S D |
| the center is the independent scalars on sectors | `SpatialNormalForm.mem_center_iff` **M4**: `X ∈ center D ↔ ∃ c, blockScalar c = V X V*`; `blockScalar_eq_diagonal`; `finrank_center` | S A |
| `D'' = D` | `commutant_commutant (D)` on any `n` | S A |
| sectors are the minimal central projections | `sector_minimal`, `sector_eq`, `exists_sector_eq`, `sectorEquiv` with value law `sectorEquiv_apply` | S A |
| intrinsic `(mⱼ, dⱼ)` | `finrank_corner` (`corner` a `Submodule`, `mem_corner`), `rank_sector`, `finrank_eq_sum`, `card_eq_sum`, also `finrank_commutant_eq_sum` | S A |
| any two normal forms match | `exists_matching` (sectors and both integers), `pairs_eq` (multisets) | S A |
| `D ∨ D' = Z(D)'`, `D ∨ D' = ⊤ ↔ Z(D) = ⊥` | `sup_commutant_eq_centralizer_center`, `sup_commutant_eq_top_iff` | S A |
| one sector and a bipartite form under scalar center | `exists_bipartite [Nonempty n] (h : center D = ⊥)` | S A |
| failing criterion keeps every sector | `spatialNormalForm` has no criterion hypothesis and selects no sector; control 3 | S A |
| bipartite factor laws consumed by R | `commutant_kroneckerLeft`, `commutant_kroneckerRight`, `kroneckerLeft_inf_kroneckerRight`, `center_kroneckerLeft` (`[Nonempty L] [Nonempty K]` for the last two) | S A |

### Section 6 — reconstruction and ambiguity (routes R, N, M2)

| Endpoint | Declarations and hypotheses | Ev. |
| --- | --- | --- |
| completeness iff a realization exists | `isComplete_iff_nonempty_realization [Nonempty n]`; `Realization.isComplete` on any `n`; `nonempty_realization`, `Realization.ofComplete`; empty labels `realization_of_isEmpty [IsEmpty I] [Nonempty n]` | S A |
| each member is a factor | `IsComplete.center_eq_bot (h) (i)` | S A |
| `a(i)'` is the join of the others, `C1` for one label | `IsComplete.commutant_eq`; `Models.singleLabel_commutant` | S A |
| componentwise tensor star | `StarRing`, `StarModule ℂ` on `⨂[ℂ] i, A i`; `star_tprod`; uniqueness `eq_star_of_tprod` | S A |
| multiplication star-isomorphism, elementary-tensor law, bijectivity | `mulEquiv [Nonempty n] (h)`, `mulEquiv_tprod` (unordered `Finset.univ.noncommProd`), `mulEquiv_star`, `mulHom_injective`, `mulHom_surjective` | S A |
| dimensions label by label | `Realization.finrank_member`, `card_eq_prod`, `card_eq_profile` | S A |
| grouped-factor laws | `IsComplete.commutant_join`, `IsComplete.join_inf_join`, `Family.join_sup_join` over `Set I` | S A |
| `S ↦ a(S)` not injective with scalar slots | `Models.scalarSlots_join_not_injective` **M4** | S A |
| uniqueness in both directions, normalizer | `induced_eq_induced_iff [Nonempty I]`; `conjAlg_localAlgebra_iff [Nonempty I]`; profile matching `Realization.matchProfile`, `induced_matchProfile` | S A |
| gauge group, kernel, free action | `localUnitaries κ = tensorUnitary.range`; `tensorUnitary_eq_one_iff` (any labels, scalar slots included); `localUnitaries_free`; the unquotiented product is not free: `Models.tensorUnitary_scalarSlots_not_injective` | S D A |
| reconstruction equivalence, actual maps, both round trips | `reconstructionEquiv [Nonempty I] [Nonempty n] : Presentations κ n ≃ CompleteFamilies κ n` at a fixed profile; value laws `reconstructionEquiv_mk` (`= induced F`) and `reconstructionEquiv_symm_apply` (`= ⟦reconstruct a⟧`) with `induced_reconstruct`; round trips are the `Equiv` inverse laws `reconstructionEquiv_symm_apply_apply`, `reconstructionEquiv_apply_symm_apply` | S A |
| induced-algebra computation law | `coe_induced : induced F i = {F* Y F | Y ∈ LocalAlgebra κ i}` | S A |
| fibers are single orbits | `fiberEquiv [Nonempty I] F`; value laws: forward `G ↦ G F*` (`rfl`), inverse `fiberEquiv_symm_apply` | S A |
| ambient covariance | `induced_comp_symm`; `reconstructionEquiv_comp_symm` with `CompleteFamilies.conj`; `Realization.conj_F`; `IsComplete.conj` | S A |
| relabelling transports the profile | `induced_relabelMap`; `reconstructionEquiv_relabelMap [Nonempty I] [Nonempty I'] [Nonempty n]` with `CompleteFamilies.relabel` (profile `κ ∘ σ`); `Realization.relabel_F`, `relabel_κ` | S D A |
| permutations of equal-dimension slots | `exists_perm_iff [Nonempty I]`, `permutes_localAlgebra_iff [Nonempty I]`, `permOp σ e`; images of `(σ, e, u)`, no faithfulness | S A |
| ambient unitaries are not in the relation | `presentationSetoid`: `G ~ F ↔ ∃ u, G = (⨂ u) F`; control 2 changes the family by an ambient unitary | S D |

### Section 7 — forgetting (route F, M2)

| Endpoint | Declarations and hypotheses | Ev. |
| --- | --- | --- |
| `forget(a) = End(H)` | `Family.forget a = ⨆ i, a i`; `IsComplete.forget_eq_top (h)` | S D A |
| not injective at profile `(2, 2)` | `forget_not_injective` on `TwoQubitFamilies (Fin 2 × Fin 2)` | S A |
| every complete `(2, 2)` family is moved, modulo label exchange | `exists_unitary_moves (h) (hp : a.profile = ![2, 2])`, through `exists_stdPair_coords` (reconstruction conjugates control 2's witness) | S A |
| no equivariant choice from the full algebra | `no_equivariant_choice` | S A |

### Section 8 — the bridge (route B, M3)

| Endpoint | Declarations and hypotheses | Ev. |
| --- | --- | --- |
| `a_AB ∩ a_BC = a_B`, before coordinates | `IsComplete.roleAB_inf_roleBC (h)` | S A |
| states and restriction | `State A`: linear, `ω 1 = 1`, `ω (X* X)` real and nonnegative; `State.restrict` is precomposition with `inclusion`; `restrict_restrict` | S D A |
| ordinary-trace global state, observation datum, comparison, fiber | `State.ofDensity ρ X = Tr (ρ X)`; `ObsDatum a` the pullback of the two restrictions on arbitrary states; `compareObs` by `Function.Pullback.lift`; `ObsCompletion a d` its fiber | S D A |
| unique local representatives of arbitrary states | `Realization.repAB_eq_iff`, `repBC_eq_iff`, `repB_eq_iff`; `State.densityEquiv` with `apply_eq_trace_density`, `density_eq_of_trace` | S A |
| `Tr (ρ F* (X_AB ⊗ 1_C) F) = Tr (ρ_AB X_AB)`, and on `BC`, `B` | `Realization.trace_mul_roleAB`, `trace_mul_roleBC`, `trace_mul_roleB` **M4**, with `roleAB_apply` (`F_tri* extC X F_tri`) and `extC X = X ⊗ 1` through `Equiv.prodAssoc` | S D A |
| representatives are the Anamnesis marginals | `repAB_compareObs`, `repBC_compareObs`, `repB_compareObs` **M4** | S A |
| datum equivalence: forward representatives, inverse trace functionals, round trips | `Realization.obsDatumEquiv`; value laws `obsDatumEquiv_sigma`, `obsDatumEquiv_tau` (`rfl`), `obsDatumEquiv_symm_apply`; round trips are its `Equiv` inverse laws | S A |
| agreement on `a_B` is the overlap equation | `restrict_eq_iff_overlap` | S A |
| comparison square, completion fibers with value laws both ways | `obsDatumEquiv_compareObs`; `completionEquiv`, `completionEquiv_apply_coe` (`ρ ↦ F_tri ρ F_tri*`), `completionEquiv_symm_apply_coe` | S A |
| Bell calibration | `Models.bellObs = rStd.obsDatumEquiv.symm bellDatum`; `bellObs_completion_isEmpty` from `bell_completion_isEmpty` | S D A |
| trace normalization | `trace_uniformExtension_mul` (`(1/m) 1 ⊗ σ`), `trace_one_kronecker_density` (`1 ⊗ σ` gives `m`) | S A |
| `Θ_a`, `recover_a` independent of the realization, every datum, no normality | `thetaFor_eq`, `recoverFor_eq`, `recoverFor_val_eq` (`= F_tri* recover(d_F) F_tri`) for `[Nonempty n] (h) (r)`; `Realization.exists_change`, `change_obsDatumEquiv`, `change_coords`, `Realization.theta_eq`, `recover_eq` | S A |
| `MarkovFor`, `cmiFor` independent; existential form | `markovFor_iff`, `cmiFor_eq`, `markovFor_iff_exists`; `MarkovFor` is Anamnesis's channel-existence `Markov` in coordinates | S A |
| `recover_a(d).val = Θ Θ*`; `BC` restriction; `AB` iff normal | `recoverFor_val`, `compareObs_recoverFor_snd`, `compareObs_recoverFor_fst_iff` | S A |
| `cmiFor ≥ 0`, zero iff `MarkovFor` | `cmiFor_nonneg`, `markovFor_iff_cmiFor_eq_zero` | S A |
| Markov completions exist iff normal; subsingleton | `markovCompletionFor_nonempty_iff`, `markovCompletionFor_subsingleton` (unconditional) | S A |
| round trips under the criterion | `compareObs_recoverFor (hd)`, `recoverFor_compareObs (hρ)` | S A |
| entropy gap, unique maximum | `entropy_gap_for (hd) (ρ : ObsCompletion a d)`, `entropy_le_recoverFor`, `entropy_eq_recoverFor_iff` | S A |
| `{ρ // MarkovFor} ≃ {d // IsStarNormal Θ}` | `markovEquivFor (h)`; value laws `markovEquivFor_apply_coe` (comparison), `markovEquivFor_symm_apply_coe` (`recoverFor`); round trips are its `Equiv` inverse laws | S A |
| entropy is coordinate independent | `vonNeumannEntropy_conjRect`, `Realization.vonNeumannEntropy_coords` | S A |
| rectangular density transport | `Density.conjRect` with value laws both ways, `conjRect_ofUnitary`, `conjRect_ofEquiv` | S A |
| CPTP content, singular convention | `recoverFor_eq_channel` (ampliated `petzChannel d_F` on the supplied `AB` density), `isChannel_petzChannel_for`, `petzChannel_for_gamma`, `petzChannel_for_eq_candidate_of_support` (no faithfulness); no channel equality on other inputs and no linearity of `d ↦ recoverFor h d` is stated | S A |
| ambient covariance of family, datum and state together | `compareObs_conj`, `thetaFor_conj`, `recoverFor_conj`, `markovFor_conj`, `cmiFor_conj`; `Realization.conj_Ftri`, `conj_coords`, `conj_obsDatumEquiv` | S A |
| ordered roles move with relabelling | `permute_apply`, `Realization.relabel_Ftri`, `relabel_coords`, `Family.roles_comp`; no Markov invariance under role permutation | S D A |

### Section 9 — controls and boundaries

| Endpoint | Declarations and hypotheses | Ev. |
| --- | --- | --- |
| control 1 | `qubitQutrit = ![M₂ ⊗ 1, 1 ⊗ M₃]`, `qubitQutrit_isComplete`, `qubitQutrit_profile = ![2, 3]`, `qubitQutrit_realization`, `qubitQutrit_roundTrip` | S D A |
| control 2 | `cnotEquiv`, `cnotPair i = conjAlg cnot (stdPair i)`; `cnot_conj_X`, `cnot_conj_Z`; both complete with profile `(2, 2)`, both realized, `forget = ⊤` for both; `xx_mem_cnotPair`, `zz_mem_cnotPair`, `xx_notMem_stdPair`, `zz_notMem_stdPair`; `cnotPair_ne_stdPair σ` for every `σ` | S D A |
| control 3 | `mem_blockPair`, `mem_commutant_blockPair`, `mem_center_blockPair`, `blockPair_sup_commutant`, `blockPair_ne_top`, `blockPair_center_ne_bot`, `blockPair_normalForm`, `blockPair_normalForm_unique`, `isMinimalCentralProjection_blockPair_iff`, `finrank_blockPair`, `finrank_commutant_blockPair`, `finrank_center_blockPair`, `finrank_corner_P`, `finrank_corner_Q`, `rank_P`, `rank_Q`, `mulMap_tmul`, `blockPair_tensor_kernel` | S A |
| control 4 | `leftQubit = kroneckerLeft`, `leftQubit_center`, `leftQubit_commutant`, `leftQubit_normalForm_unique` (`(4, 2)` for every normal form), `leftQubit_fixed_pointwise`; `refinement b = (D, 1 ⊗ b₀, 1 ⊗ b₁)` with `stdRefinement`, `cnotRefinement` from control 2; `refinements_isComplete`, `refinements_supplied_ne` | S D A |
| control 5 | `stdTriple = induced stdCoords3`, `ghzFamily = induced (stdCoords3.comp ghzG)`, `ghzG` with `cnotAB`, `cnotAC`, `hadamardU`; `rStd_Ftri`, `rGhz_Ftri`, `ghzG_mulVec`, `rGhz_coords_zeroState`; `markovFor_std`, `cmiFor_std`, `recoverFor_std`; `not_markovFor_ghz`, `cmiFor_ghz`, `log_two_pos`; `entropy_ghzState`, `ghz_marginal_entropies`; `std_markovCompletion`, `ghz_markovCompletion`; `recoverFor_ghz_coords` (`ghzMix`), `recoverFor_ghz_ambient` (`halfMix000_100`), `recoverFor_ghz_ne`; `zeroState_eq` and the three distributions | S D A |
| `dim H = 1`, single label, scalar slots | `dimOne`; `singleLabel_isComplete_iff`, `singleLabel_commutant`; `scalarSlots = ![⊤, ⊥, ⊥]` (a repeated scalar member), `scalarSlots_isComplete`, `scalarSlots_profile`, `scalarSlots_realization` | S D A |
| independence of the two raw hypotheses | `doubleFull_generated_not_commuting`; converse `blockPair_pair_commuting_not_generated` **M4** | S A |
| exact arithmetic of the control matrices | `scripts/controls.py`, 61/61 | reused |

### Sections 12 and 13 — gates and completion

| Condition | Discharge | Ev. |
| --- | --- | --- |
| §12 root build, Status through the root only | `lake --wfail build` of `Merismos`; `Merismos.lean` is the only importer of `Merismos/Status.lean` | compiled |
| §12 axiom audit | `scripts/Axioms.lean`: the named list, and `#audit_library` over every `Merismos` declaration | compiled |
| §12 scan, imports | case-sensitive scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`; `#min_imports` for changed modules | supporting |
| §13.1 single algebra | section 5 rows | S A |
| §13.2 families and realizations modulo local unitaries | section 6 rows | S A |
| §13.3 coarsening ambiguity and obstruction, no granted access or silent sector | section 7 rows; section 5 failure row; control 4 | S A |
| §13.4 bridge independent of realization | section 8 rows | S A |
| §13.5 controls and audits | section 9 rows; this section | S A, reused |

### Equivalences: inverse laws and value laws

An `Equiv`'s round trips are its own inverse laws. Where the contract also
fixes the underlying maps, those are separate value laws.

| Equivalence | Round trips | Value laws |
| --- | --- | --- |
| `SpatialNormalForm.sectorEquiv` | `Equiv` | `sectorEquiv_apply` (`j ↦ sector j`) |
| `reconstructionEquiv` | `reconstructionEquiv_symm_apply_apply`, `reconstructionEquiv_apply_symm_apply` | `reconstructionEquiv_mk`, `reconstructionEquiv_symm_apply`, `induced_reconstruct` |
| `fiberEquiv F` | `Equiv` | forward `G F*` (`rfl`), `fiberEquiv_symm_apply` |
| `mulEquiv h` | `StarAlgEquiv` | `mulEquiv_tprod`, `mulEquiv_star` |
| `State.densityEquiv` | `Equiv` | `apply_eq_trace_density`, `densityEquiv_apply`, `densityEquiv_symm_apply` |
| `Density.conjRect F`, `Realization.coords` | `Equiv` | `conjRect_val`, `conjRect_symm_val`, `coords_val`, `coords_symm_val` |
| `Realization.repAB`, `repBC`, `repB` | `Equiv` | `repAB_trace`, `repBC_trace`, `repB_trace`, `repAB_symm_apply`, `repBC_symm_apply` |
| `Realization.obsDatumEquiv` | `Equiv` (stated in Status) | `obsDatumEquiv_sigma`, `obsDatumEquiv_tau`, `obsDatumEquiv_symm_apply`, `obsDatumEquiv_compareObs` |
| `Realization.completionEquiv d` | `Equiv` | `completionEquiv_apply_coe`, `completionEquiv_symm_apply_coe` |
| `markovCompletionEquiv` | `Equiv` | through `completionEquiv` |
| `markovEquivFor h` | `Equiv` (stated in Status) | `markovEquivFor_apply_coe`, `markovEquivFor_symm_apply_coe` |
| `State.congr`, `roleEquiv`, `conjAlgEquiv` | `Equiv`, `StarAlgEquiv` | `congr_apply`, `roleEquiv_apply`, `conjAlgEquiv_apply` |

## The algebraic-versus-unitary gap

What the imported structure theorems give: `IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed`
produces, for a simple finite-dimensional `D`, some `e : D ≃ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ`.
Nothing in `e` sees the star of `D`: transporting the star of `D` along `e`
gives an involution `x ↦ e (star (e.symm x))` on `M_d` that is an antilinear
antiautomorphism but in general not `conjTranspose`. Turning `e` into a star
equivalence requires (i) that every antiautomorphism of `M_d` that is a
composite of `conjTranspose` with an algebra automorphism is inner
(Skolem–Noether, not found), and (ii) a positivity argument identifying the
implementing element with a positive-definite matrix and its square root
(not found). Even then `e` is an isomorphism of abstract algebras and says
nothing about the representation of `D` on `ℂⁿ`; the multiplicity `m` of the
block and the unitary `V` are not in its conclusion. The semisimple version
has the same defects plus the loss of the identification between its `Fin n`
sector index and the central projections of `D`.

Resolution adopted: route S below never leaves the concrete representation.
Every object it produces — invariant subspaces of `ℂⁿ`, their orthogonal
projections, intertwiners in `D'`, the adapted orthonormal basis and the
coordinate unitary `V` — is a subspace of the supplied space, an element of
`D'`, or a matrix built from them, and the star relations hold by
construction because each step uses the star of `D`. The Wedderburn
isomorphism is a consequence of the normal form, not an input to it, and is
not proved because nothing consumes it. The polar-decomposition alternative of
PROPOSAL section 3 is likewise not needed: the only "unitarization" on the
route is Schur's scalar case (S3), where `R* R = λ P_W` with `λ > 0` on an
irreducible `W` and `λ^{-1/2} R` is directly a partial isometry.

Jacobson density enters only once, for `D'' = D` (S4), and needs only that
`ℂⁿ` is a semisimple `D`-module. This follows because every invariant
subspace has an invariant orthogonal complement; density is not used to
classify `D`.

## Proof route

Routes S (M1), R, N and F (M2) and B (M3) are compiled. Lemma labels are referenced from the
obligation map and from the risks. Ambient variables are those of C1–C5;
PROPOSAL section 11 keeps unproved signatures in documentation.

### (S) The spatial normal form of one algebra (M1)

Compiled. Input: `D : Alg n`, `[Nonempty n]`. The operator steps S1–S5 are
stated for a unital star subalgebra `A` of `E →L[ℂ] E` on a finite-dimensional
complex inner product space `E` (`Merismos.Operator`); the matrix statements
use `E = EuclideanSpace ℂ n` and `toOp D := D.map Matrix.toEuclideanCLM`,
a star-algebra equivalence under which `toOp (commutant D) = opCommutant (toOp D)`.
This replaces the matrix-unit route of the M0 plan (support projections,
corner algebras, maximal families of partial isometries): the endpoints are
unchanged, and the representation-theoretic route needs no functional
calculus and no rank-maximality arguments. Proper corners never appear as
algebras; `corner D p` is only a subspace whose dimension is counted (S9).

**S1 — Invariant subspaces** (`Algebra/Invariant.lean`). `W` is `A`-invariant
when `T W ⊆ W` for all `T ∈ A`. Because `A` is star-closed, `Wᗮ` is invariant
(`IsInvariant.orthogonal`) and `P_W := W.starProjection ∈ A'`
(`IsInvariant.starProjection_mem`); the range of any `U ∈ A'` is invariant.

**S2 — Orthogonal decomposition.** An irreducible subspace is nonzero,
invariant, with no invariant subspace strictly between `⊥` and itself. Every
nonzero invariant `U` contains one (least dimension), and by strong induction
on `finrank U`, `U` is the join of a finite family of pairwise orthogonal
irreducibles, via `W ⊔ (Wᗮ ⊓ U) = U` (`exists_decomposition`).

**S3 — Schur's lemma.** (a) If `R ∈ A'` maps an irreducible `W` into itself,
it is scalar on `W`: an eigenvalue `c` of `R|_W` exists over `ℂ`, and
`W ⊓ ker (R - c)` is invariant and nonzero (`IsIrreducible.exists_smul`).
(b) If `S ∈ A'` and `P_{W'} S x₀ ≠ 0` for some `x₀ ∈ W`, with `W, W'`
irreducible, then `R := P_{W'} S P_W ∈ A'`, `R* R` is scalar `λ` on `W` by (a),
`λ = ‖R x₀‖² / ‖x₀‖² > 0`, and `U := λ^{-1/2} R` satisfies `U* U = P_W`; its
range is a nonzero invariant subspace of `W'`, hence `W'`, and `U U* = P_{W'}`
(`IsIrreducible.equivalent_of_ne_zero`). Unitary equivalence through such `U`
is an equivalence relation (`Intertwines.symm`, `Intertwines.trans`).

**S4 — Double commutation** (`Algebra/DoubleCommutant.lean`). `E` is a
semisimple `A`-module: the orthogonal complement of an `A`-submodule is an
`A`-submodule and a complement. For `T ∈ A''`, `x ↦ T x` commutes with every
`A`-linear endomorphism (each is a `ℂ`-linear operator in `A'`), so
`jacobson_density` gives `r ∈ A` with `T = r` on a basis
(`opCommutant_opCommutant`). Transported: `commutant_commutant`.

**S5 — Adapted basis** (`Algebra/AdaptedBasis.lean`). Group the summands of S2
into classes `J` of S3(b)-equivalence; class `j` has `m j` members and
dimension `d j` (of a chosen representative), both positive. With an
orthonormal basis `f_j` of the representative and unitary intertwiners
`U_{j,a}` onto its members, `b ⟨j, a, r⟩ := U_{j,a} f_{j,r}` is an orthonormal
basis of `E`. For `T ∈ A`, `⟪b ⟨j,a,r⟩, T b ⟨j',a',r'⟩⟫ = δ_{jj'} δ_{aa'} ⟪f_r, T f_{r'}⟫`
(invariance, orthogonality of members, `T U = U T`); for `T ∈ A'` it is
`δ_{jj'} Z_{aa'} δ_{rr'}` with `Z_{aa'}` the scalar of `U_a* T U_{a'}` on the
representative (S3a), and zero across classes by S3(b) (`exists_adaptedBasis`).

**S6 — The coordinate unitary** (`Algebra/NormalForm.lean`).
`V ⟨j,a,r⟩ i := conj (b ⟨j,a,r⟩ i)` satisfies `V V* = 1` (orthonormality) and
`V* V = 1` (Parseval), and `(V X V*)_{kl} = ⟪b k, X b l⟫`. S5 gives
`V D V* ⊆ ⨁ⱼ 1 ⊗ M_{d j}` and `V D' V* ⊆ ⨁ⱼ M_{m j} ⊗ 1`.

**S7 — Equalities.** The two block algebras commute (mixed-product rule). If
`V D V* ⊆ 𝒜`, `V D' V* ⊆ ℬ` and `𝒜`, `ℬ` commute, then `V D' V* = ℬ` (an
element of `ℬ` pulls back into the commutant of `D`) and `V D V* = 𝒜` (an
element of `𝒜` pulls back into `D'' = D`) (`image_eq_of_subset`). The
sectors are `V* (blockIndicator j) V`; `spatialNormalForm` bundles `J`, `m`,
`d`, `V`, both unitary laws, the sectors and both equalities.

**S8 — Sectors are the minimal central projections.** In coordinates,
`Z(D)` is `𝒜 ∩ ℬ`, the block scalars `⨁ⱼ cⱼ 1` (`exists_blockScalar_of_mem`,
needs `m j > 0`). A central star projection has `cⱼ ∈ {0, 1}`; below a block
indicator it is `0` or the indicator, so each sector is minimal
(`isMinimalCentralProjection_sector`). Conversely a minimal one has some
`cⱼ = 1`, the `j`-th sector lies below it, and minimality forces equality
(`exists_sector_eq`). Sectors are injective, so `sectorEquiv` identifies `J`
with the minimal nonzero central projections, and `mem_center_iff` states the
center as the block scalars `V* (⨁ⱼ cⱼ 1) V`.

**S9 — Intrinsic invariants.** `card n = Σ mⱼ dⱼ` (rank of the two unitary
laws); `rank p_j = mⱼ dⱼ` (rank is conjugation invariant, and the indicator
is diagonal with `mⱼ dⱼ` ones); `finrank D = Σ dⱼ²`, `finrank D' = Σ mⱼ²`,
`finrank Z(D) = card J` and `finrank (p_j D p_j) = dⱼ²` (conjugation by `V`
is a linear equivalence onto the range of an injective linear map out of
`Π j, M_{d j}`, `Π j, M_{m j}`, `J → ℂ`, `M_{d j}`). Two normal forms are matched
through `sectorEquiv`; corner dimension then fixes `d`, and rank fixes `m`
(`exists_matching`, `pairs_eq`).

**S10 — Criterion** (`Algebra/Criterion.lean`). `D ⊔ D' ≤ Z(D)'` since
`Z(D) ⊆ D, D'`; conversely the commutant of `D ⊔ D'` lies in `D' ⊓ D'' = Z(D)`,
so `Z(D)' ≤ (D ⊔ D')'' = D ⊔ D'` by S4. Then `D ⊔ D' = ⊤` forces
`Z(D) = Z(D)'' = ⊤' = ⊥` (`Algebra.IsCentral` for matrices), and `Z(D) = ⊥`
gives `D ⊔ D' = ⊥' = ⊤`. With scalar center every sector is the nonzero scalar
projection `1`, so `J` is a singleton and reindexing `V` along
`Equiv.uniqueSigma` gives `exists_bipartite`.

**S11 — Bipartite factor laws** (`Algebra/Factor.lean`). On `L × K`,
`kroneckerLeft L K = {Y ⊗ 1}` and `kroneckerRight L K = {1 ⊗ Z}` are star
subalgebras; `commutant (kroneckerLeft L K) = kroneckerRight L K` entrywise
(commuting with `E_{a₀ b} ⊗ 1` forces `X_{(b,k),(b',l)} = δ_{bb'} X_{(a₀,k),(a₀,l)}`),
the converse by S4, and their intersection is `⊥` for nonempty `L, K`.
`oneKronecker m d` and `kroneckerOne m d` are the sets of these on
`Fin m × Fin d`.

**S12 — Control 3** (`Models/BlockPair.lean`). The commutant of `M₂ ⊕ M₂` is
computed from commutation with the matrix units `E_ii`, `E_01`, `E_23`. The
permutation `⟨j, 0, r⟩ ↦ 2 j + r` is a coordinate unitary for which the
inclusions of S7 hold, so S7 and S8 give an explicit normal form with
`J = Fin 2`, `(m, d) = (1, 2)`, sectors `P` and `Q`; S9 then gives every
dimension and, through `exists_matching`, the same data for every normal form.

### (R) Reconstruction (M2)

Compiled. Input: `I` with `[Fintype I] [DecidableEq I]`, `a : Family I n`.
The M0 plan's averaging map (R3, R6) and its peel-at-`i` recursion through
`Equiv.piSplitAt` are replaced: R3 of that plan is the complementary-commutant
lemma R1 below, and the recursion peels the label `none` of `Option α` after
relabelling `I ≃ Option (Fin k)`. The endpoints are unchanged.

**R0 — Conjugation and product coordinates** (`Algebra/Conjugation.lean`,
`Family/Coordinates.lean`). A `UnitaryMap m n` is a matrix `F : Matrix m n ℂ`
with `Fᴴ F = 1` and `F Fᴴ = 1`; composition, inverse, Kronecker products,
square unitaries and permutation matrices `ofEquiv e` are unitary maps.
`conjBy F : Matrix n n ℂ ≃⋆ₐ[ℂ] Matrix m m ℂ` is `X ↦ F X Fᴴ`, and
`conjAlg F D := D.comap (conjBy F).symm` is an order isomorphism of embedded
algebras (`conjOrderIso`) that commutes with commutants and preserves
dimension (`commutant_conjAlg`, `finrank_conjAlg`); its carrier is the image
`F D Fᴴ` (`coe_conjAlg`). The commutant turns joins into meets
(`commutant_iSup`). In product coordinates `tensorMatrix M` has entries
`∏ᵢ Mᵢ (x i) (y i)`; it is multiplicative and star-preserving, and
`embedAt κ i Y = tensorMatrix (update 1 i Y)`. Hence `embedAtHom κ i` is an
injective unital star-algebra map, distinct labels commute,
`LocalAlgebra κ i = (embedAtHom κ i).range` with dimension `(card κᵢ)²`, and
`⨆ᵢ LocalAlgebra κ i = ⊤` because each matrix unit is
`tensorMatrix (fun i => E_{x i, y i})`, a product of local factors by
induction on the labels (`iSup_localAlgebra`). `tensorUnitary` is the
monoid map `u ↦ tensorMatrix u` into the unitary group, and conjugation by it
acts factorwise on `embedAt` (`tensorUnitary_conj_embedAt`). Transport
identities: `embedAt_none`, `embedAt_some` and `embedAt_*_submatrix` for
`Option α` through `optionSplit`, `embedAt_relabel` for
`(Equiv.piCongrLeft κ σ).symm`, `embedAt_congr` for `Equiv.piCongrRight e`,
and their `conjAlg` forms `conjAlg_ofEquiv_relabel`, `conjAlg_ofEquiv_congr`.

**R1 — Complementary commuting algebras** (`Algebra/Complement.lean`).
`eq_commutant_of_le_of_sup_eq_top`: on a nonempty `n`, if `C ≤ B'` and
`B ⊔ C = ⊤` then `C = B'`. Here `B' ⊓ C' = (B ⊔ C)' = ⊥`, so
`Z(B) ⊆ B' ⊓ C' = ⊥`; `exists_bipartite` puts `B` as `1 ⊗ M_d` and `B'` as
`M_m ⊗ 1`, so `C = C₀ ⊗ 1` with `C₀ = C.comap kronLeftHom`. Anything commuting
with `C₀` gives an element of `B' ⊓ C' = ⊥`, so `C₀' = ⊥` and
`C₀ = C₀'' = ⊤` by S4. This is the step ZLL assume; it also gives
`kroneckerLeft_sup_kroneckerRight`.

**R2 — Grouped laws from completeness** (`Family/Reconstruction.lean`). With
`a.join S := ⨆_{i ∈ S} a i`, pairwise commutation gives
`a.join Sᶜ ≤ (a.join S)'`, and `a.join S ⊔ a.join Sᶜ = a.generated = ⊤`, so R1
gives `IsComplete.commutant_join : (a.join S)' = a.join Sᶜ`. Writing
`a.join S = (a.join Sᶜ)'` and using `commutant_sup`,
`IsComplete.join_inf_join : a.join S ⊓ a.join T = a.join (S ∩ T)`;
`join_sup_join` is `iSup_union`. Specializations: `IsComplete.commutant_eq`
(`a(i)' = ⨆_{j ≠ i} a j`, which is `⊥ = ℂ1` for a single label) and
`IsComplete.center_eq_bot`. On an empty `n` every two algebras are equal
(`Alg.eq_of_isEmpty`), so none of these needs `Nonempty n`. No realization is
used.

**R3 — The empty-label case.** `realization_of_isEmpty`: with no labels
`⊤ = a.generated = ⊥`, so `E_{xy}` is scalar for all `x, y`, `n` is a
subsingleton and `card n = 1`; the realization has factors `Unit` and the
`1 × 1` coordinate matrix `1`.

**R4 — The splitting step.** `nonempty_realization_option`, for
`a : Family (Option α) n` complete on a nonempty `n`, given realizations of
complete families on `α`. The factor `a none` (R2) has a bipartite unitary
`U` with `conjAlg U (a none) = 1 ⊗ M_d` and
`conjAlg U (a none)' = M_m ⊗ 1`. By R2, `(a none)' = ⨆ⱼ a (some j)`, so
each `conjAlg U (a (some j))` lies in `M_m ⊗ 1` and equals `bⱼ ⊗ 1` with
`bⱼ := (conjAlg U (a (some j))).comap kronLeftHom`. The family `b` on `Fin m`
commutes (`kronLeftHom` is injective) and generates: the images of the
`bⱼ ⊗ 1` join to `conjAlg U ((a none)') = M_m ⊗ 1 = ⊤ ⊗ 1`, and
`StarSubalgebra.map_injective` gives `⨆ bⱼ = ⊤`. This is where the remaining
members are shown to generate the whole multiplicity algebra before recursing.
A realization `r` of `b` gives factors `optionFactors d r.κ` (`Fin d` at
`none`, `r.κ` at `some`) and the coordinate map
`ofEquiv (optionSplit _) ∘ (r.F ⊗ 1) ∘ U`; the local equalities follow from
`conjAlg_kronecker_kroneckerRight`, `conjAlg_kronecker_map_kronLeftHom`,
`embedAt_none_submatrix` and `embedAt_some_submatrix`.

**R5 — Reconstruction.** `nonempty_realization_aux` inducts on `card I`,
relabelling `I ≃ Option (Fin k)` with `IsComplete.relabel` and
`Realization.relabel`. `nonempty_realization`,
`isComplete_iff_nonempty_realization` and `Realization.ofComplete` package it.
`Nonempty n` is required: on an empty `n` no unitary exists from `n` onto the
nonempty product of factors.

**R6 — Completeness from a realization and dimensions.**
`Realization.isComplete` transports commutation and generation through
`conjAlg r.toUnitaryMap` from `isComplete_localAlgebra`.
`Realization.finrank_member : dim a(i) = (card κᵢ)²` and
`Realization.card_eq_prod : card n = ∏ card κᵢ` (rank of the unitary laws,
`Fintype.card_pi`); `Realization.card_eq_profile` reads `card κᵢ` back as
`a.profile i = √(dim a(i))`.

**R7 — The componentwise tensor star** (`Family/TensorStar.lean`). For complex
star algebras `A i`, `(xᵢ) ↦ ⨂ₜ star xᵢ` is complex-multilinear into
`ConjModule (⨂[ℂ] i, A i)`, the same additive group with scalars acting
through conjugation, so `PiTensorProduct.lift` defines `star`. On elementary
tensors `star_tprod` holds by `lift.tprod`; additivity and
`star (c • t) = conj c • star t` are those of the lift; involutivity and
`star (s t) = star t * star s` are checked on `r • tprod x` by
`PiTensorProduct.induction_on`. The instances `StarRing` and `StarModule ℂ`
are placed on `⨂[ℂ] i, A i`; `eq_star_of_tprod` states uniqueness among
additive conjugate-linear maps with the elementary-tensor law. No basis and no
transport from the target is used.

**R8 — The multiplication star-isomorphism** (`Family/Multiplication.lean`).
`prodMap h X := univ.noncommProd (X ·) _`, with commutation supplied by
`Commuting.pairwise`; multilinearity peels slot `i` by `mul_noncommProd_erase`
(`noncommProd_update_eq`). `mulHom := liftAlgHom (prodMap h)` with
`noncommProd_eq_pow_card` for the unit and `noncommProd_mul_distrib` under
cross-commutation; `mulHom_tprod` is the elementary-tensor law.
`star_noncommProd` (commutation absorbs the reversal) gives `mulHom_star` on all
tensors. The star-closed range contains every member through
`tprod (Pi.mulSingle i Y)`, hence `⊤` (`mulHom_surjective`); with a realization,
`finrank (⨂ a i) = ∏ dᵢ² = (card n)²` through `Basis.piTensorProduct`, so
surjectivity gives injectivity (`mulHom_injective`). `mulEquiv` is
`StarAlgEquiv.ofBijective (mulStarHom h.1)`, with `mulEquiv_tprod` and
`mulEquiv_star`.

### (N) Uniqueness and the normalizer theorem (M2)

Compiled (`Algebra/Inner.lean`, `Family/Uniqueness.lean`). The M0 plan's
matrix-unit proof of N2 is replaced by a spatial-implementation lemma that
also needs no Skolem–Noether from mathlib.

**N1 — Spatial implementation.** `exists_unitaryMap_of_starAlgHom`: a unital
star-algebra map `ψ : M_X → M_n` (`X`, `n` nonempty) whose range has scalar
commutant is `M ↦ Fᴴ M F` for a unitary `F : Matrix X n ℂ`. With
`f x y = ψ E_xy`, `P = f x₀ x₀ ≠ 0` and `P k k = Σⱼ |P j k|² > 0`, the rows
`F x = s · (f x₀ x)_{k,·}`, `s = (P k k)^{-1/2}`, satisfy `F Fᴴ = 1` by the
matrix-unit relations; `Fᴴ F = s̄ s Σₓ f x x₀ E_kk f x₀ x` commutes with every
`f u v`, so it is a nonzero scalar idempotent, `1`; then
`P = s̄ s P E_kk P` and `Fᴴ E_uv F = f u v`. `StarAlgEquiv.exists_unitary_conj`
is the case `ψ = α` bijective: star automorphisms of `M_X` are inner by a
unitary.

**N2 — The normalizer theorem.** `eq_tensorUnitary_of_conjAlg_eq` for
`[Nonempty I]`: if `conjAlg W (LocalAlgebra κ i) = LocalAlgebra κ i` for all
`i`, each factor map is a star endomorphism of `M_{κ i}` through
`StarAlgEquiv.ofInjective (embedAtHom κ i)`, surjective because `W*` also
normalizes, so N1 gives `vᵢ` with `W e(Y) W* = e(vᵢ Y vᵢ*)`
(`exists_factor_unitary`). Then `(⨂ v)* W` commutes with every local algebra,
hence with `⊤`, and is a scalar `c` with `|c| = 1`; it is absorbed into one
factor by `tensorMatrix_update_smul`. `conjAlg_localAlgebra_iff` adds the
converse `conjAlg_tensorUnitary`.

**N3 — Uniqueness.** `induced F i := conjAlg F.symm (LocalAlgebra κ i)`, with
`coe_induced : induced F i = {F* Y F | Y ∈ LocalAlgebra κ i}`;
`Realization.induced_eq` and `Realization.ofUnitaryMap` make realizations of
`a` the same as coordinate maps with `induced F = a`.
`induced_eq_induced_iff` (`[Nonempty I]`):
`induced F = induced G ↔ ∃ u, G = (⨂ᵢ uᵢ) F`, forward by N2 applied to
`G F*`, backward by `induced_tensorUnitary_comp`. `emptyLabels_nonunique`
shows `Nonempty I` is needed.

**N4 — Gauge kernel and free action.** `tensorUnitary_eq_one_iff`, for any
labels: `⨂ᵢ uᵢ = 1` exactly when `uᵢ = zᵢ 1` with `|zᵢ| = 1` and `∏ zᵢ = 1`
(each `uᵢ` commutes with `M_{κ i}`, hence is scalar, and
`tensorMatrix_scalar` gives the product). `localUnitaries κ` is the range of
`tensorUnitary`; `localUnitaries_free` is freeness on coordinate maps. No
injectivity of `tensorUnitary` is claimed; `tensorUnitary_scalarSlots_not_injective`
exhibits its failure with scalar slots.

**N5 — The reconstruction equivalence.** `Presentations κ n` is the quotient
of `UnitaryMap (Π i, κ i) n` by `presentationSetoid` (`G ~ F` iff
`G = (⨂ u) F`), and `CompleteFamilies κ n` the complete families with
`dim a(i) = (card κᵢ)²`. `presentationFamily` lifts `induced`.
`Realization.matchProfile` transports a realization to the profile `κ`
through `Equiv.piCongrRight` (`Realization.induced_matchProfile`), and
`reconstruct a` applies it to `Realization.ofComplete`, with
`induced_reconstruct`. `reconstructionEquiv κ n` (`[Nonempty I] [Nonempty n]`)
has `toFun := presentationFamily`, `invFun a := ⟦reconstruct a⟧`, left inverse
by N3 and right inverse by `induced_reconstruct`. `fiberEquiv F` identifies
`{G // induced G = induced F}` with `localUnitaries κ` through `G ↦ G F*`, so
each fiber is one free and transitive orbit.

**N6 — Covariance.** Ambient: `induced_comp_symm`
(`induced (F U*) = U (induced F) U*`), `IsComplete.conj`, `Realization.conj`,
`CompleteFamilies.conj`, `reconstructionEquiv_comp_symm`. Relabelling along
`σ : I' ≃ I`: `Realization.relabel` with factors `κ ∘ σ` and
`Realization.relabel_F = reindex (piCongrLeft κ σ).symm (refl n) r.F`;
`relabelMap`, `induced_relabelMap : induced (relabelMap F σ) = induced F ∘ σ`,
`CompleteFamilies.relabel` and `reconstructionEquiv_relabelMap`, which carry the
profile along with the labels.

**N7 — Permutations of equal-dimension slots.** For `σ : Equiv.Perm I` and
`e i : κ (σ i) ≃ κ i`, `permOp σ e` is relabelling followed by profile
matching, `x ↦ fun i => e i (x (σ i))`, with
`conjAlg (permOp σ e) (LocalAlgebra κ (σ i)) = LocalAlgebra κ i`.
`exists_perm_iff` (`[Nonempty I]`): `induced G = induced F ∘ σ` for some `σ`
exactly when `G = (⨂ u) (permOp σ e) F` for some `σ`, `e`, `u`; dimensions
force `card κ (σ i) = card κ i`. `permutes_localAlgebra_iff` is the same for
unitaries permuting the local algebras. Both are statements about the image of
`(σ, e, u)`, so repeated scalar slots are kept and no faithfulness is claimed.

### (F) Forgetting the access structure (M2)

Compiled (`Forgetting.lean`, `Models/Cnot.lean`).

**F1 — `forget` and its non-injectivity.** `IsComplete.forget_eq_top`.
`forget_not_injective` on `TwoQubitFamilies (Fin 2 × Fin 2)`, the complete
families with `profile = ![2, 2]`: `stdPair` and `cnotPair` have equal
`forget` (`forget_cnotPair`) and differ by `cnotPair_ne_stdPair`, whose
certificate is `X ⊗ X ∈ cnotPair 0` and `X ⊗ X ∉ stdPair i` for both `i`
(entry `((0,0),(1,1))`).

**F2 — The universal obstruction.** `exists_stdPair_coords`: every complete
`a` with `profile = ![2, 2]` (which forces `Nonempty n`) is
`conjAlg Φ* stdPair` for a unitary `Φ : n → ℂ² ⊗ ℂ²`, by reconstruction,
profile matching and `pairCoords`. `exists_unitary_moves`: `U = Φ* C Φ` moves
`a` to `conjAlg Φ* cnotPair`, which differs from every `a ∘ σ` by
injectivity of `conjAlg Φ*` and F1. `no_equivariant_choice`: since
`conjAlg U ⊤ = ⊤`, an assignment `c` equivariant modulo label exchange would
make `c ⊤` fixed modulo label exchange by every `U`, contradicting
`exists_unitary_moves`.

### (B) The physical bridge (M3)

Compiled (`Merismos/Bridge/`, `Models/ThreeQubit.lean`, `Models/Ghz.lean`).
Input: `a : Family (Fin 3) n` with ordered roles `A, B, C`; the closing results
take `h : a.IsComplete` and `[Nonempty n]`. The accepted route changes are:
representatives use `roleEquiv` and one full-matrix trace duality;
independence uses one change-of-coordinates lemma (`localEquiv` after
`localUnitary`); ambient datum covariance uses `conjAlgEquiv`. These preserve
the M0 endpoints and hypotheses.

**B1 — States and restriction** (`Bridge/State.lean`, `Bridge/Observation.lean`).
`State A` for a complex star algebra `A` is a linear functional with
`ω 1 = 1` and `0 ≤ ω (X* X)` in the complex order (zero imaginary part,
nonnegative real part). `State.comap f` precomposes with a star-algebra map;
`State.restrict h` is `comap (StarSubalgebra.inclusion h)` and
`State.restrictTo D` is `comap D.subtype` from `State (Matrix n n ℂ)`;
`restrict_restrict` and `restrict_restrictTo` are the composition laws.
Polarization gives `State.apply_star : ω (X*) = conj (ω X)`.
`State.ofDensity ρ` is `X ↦ Tr (ρ X)`. On a full matrix algebra,
`State.densityEquiv : State (Matrix k k ℂ) ≃ Density k`: the representative is
`ρ i j = ω (E_ji)`, Hermitian by `apply_star`, positive by testing on
`X = e_{i₀} x*`, with `apply_eq_trace_density` and uniqueness
`density_eq_of_trace` (Anamnesis `eq_of_trace_mul_eq`). The overlap law
`IsComplete.roleAB_inf_roleBC` is R2's `join_inf_join` for `{0,1}`, `{1,2}`.

**B2 — Observation datum and comparison.** `ObsDatum a` is
`Function.Pullback (restrict a.roleB_le_roleAB) (restrict a.roleB_le_roleBC)`
on arbitrary states of `a_AB = a 0 ⊔ a 1` and `a_BC = a 1 ⊔ a 2`;
`compareObs a := Function.Pullback.lift (restrictTo a_AB ∘ ofDensity) (restrictTo a_BC ∘ ofDensity) _`, and `ObsCompletion a d` its fiber.

**B0 — Three-label coordinates** (`Bridge/Coordinates.lean`).
`triple κ x = (x 0, (x 1, x 2))` with inverse by `Fin.cons`;
`tensorMatrix_triple : (⨂ M).submatrix (triple κ).symm (triple κ).symm = M 0 ⊗ₖ (M 1 ⊗ₖ M 2)`. `r.tri = ofEquiv (triple r.κ) ∘ r.F` and
`r.Ftri_eq : r.Ftri = reindex (triple r.κ) (refl n) r.F`. In these
coordinates `a_B` is the range of `extB` (`conjAlg_tri_B`); `a_BC = (a_A)'`
is the range of `extA` (`conjAlg_tri_BC`, from `commutant_kroneckerLeft`);
`a_AB = (a_C)'` is the range of `extC` (`conjAlg_tri_AB`, through the
associator). `roleEquiv` turns each into a star-algebra equivalence
`r.roleAB : M_{A×B} ≃⋆ₐ a_AB`, `r.roleBC`, `r.roleB` with
`r.roleAB X = F_tri* (extC X) F_tri` etc.

**B3' — Rectangular density transport.** `Density.conjRect F`, an equivalence
`ρ ↦ F ρ F*` with inverse `σ ↦ F* σ F` for `F : UnitaryMap m n`, with
`conjRect_val`, `conjRect_symm_val`, `conjRect_comp`, agreement with
`conjDensity` (`conjRect_ofUnitary`) and `reindexDensity`
(`conjRect_ofEquiv`), and `vonNeumannEntropy_conjRect` (split `F` as a square
unitary after a reindexing). `r.coords := Density.conjRect r.tri`.

**B3 — Density representatives.** `r.repAB : State a_AB ≃ Density (A × B)` is
`State.congr r.roleAB` followed by `densityEquiv`; likewise `repBC`, `repB`.
`repAB_trace : ω (r.roleAB X) = Tr (ρ_AB X)` for every local `X` and
`repAB_eq_iff` is uniqueness, for arbitrary states including data with no
completion. Restriction to `a_B` is the partial trace
(`repB_restrict_AB`, `repB_restrict_BC`, by `extB = extC (1 ⊗ ·)` and
`extB = extA (· ⊗ 1)` with `trace_traceLeft_mul`, `trace_traceRight_mul`),
so `restrict_eq_iff_overlap` is exactly Anamnesis's overlap equation.

**B4 — Marginal identification.** `repAB_compareObs : r.repAB (compareObs a ρ).fst = marginalAB (r.coords ρ)` and `repBC_compareObs`, by `trace_extC_mul`,
`trace_extA_mul` and cyclicity; `repB_compareObs` follows through
`repB_restrict_AB`. Together with the trace laws of B3 they give the local
trace formulas `trace_mul_roleAB : Tr (ρ F_tri* (extC X) F_tri) = Tr (marginalAB (F_tri ρ F_tri*) X)`,
`trace_mul_roleBC` and `trace_mul_roleB`.

**B5 — Datum and fiber equivalences.** `r.obsDatumEquiv := Function.Pullback.congr r.repAB r.repBC r.repB _ _`, with `obsDatumEquiv_sigma/tau` (forward
components are representatives) and `obsDatumEquiv_symm_apply` (inverse
components are trace functionals). `obsDatumEquiv_compareObs` is the
comparison square and `r.completionEquiv d := fiberLiftCongr … r.coords …`
with `completionEquiv_apply_coe` and `completionEquiv_symm_apply_coe`.

**B6 — Operations in a realization** (`Bridge/Independence.lean`).
`r.theta d = F_tri* Θ(d_r) F_tri`, `r.recover d = r.coords.symm (recover d_r)`,
`r.Markov ρ = Markov (r.coords ρ)`, `r.cmi ρ = cmi (r.coords ρ)`, with
Anamnesis's actual `Theta`, `recover`, operational `Markov` and `cmi`.

**B7 — Independence of the realization.** `Realization.exists_change`: for two
realizations, M2 profile matching and `induced_eq_induced_iff` give
`f i : r.κ i ≃ r'.κ i` and local unitaries `u` with
`r'.F = P_f (⨂ u) r.F`. Then `change_Ftri : r'.Ftri = (localEquiv f ∘ localUnitary u) r.Ftri` (`tensorMatrix_triple`), `change_obsDatumEquiv : r'.obsDatumEquiv d = reindexDatum f (conjDatum u (r.obsDatumEquiv d))` and
`change_coords` (by the conjugation laws of `extA`, `extC` under
`localUnitary` and `localEquiv`). Anamnesis's `Theta_conjDatum`,
`Theta_reindexDatum`, `recover_conjDatum`, `recover_reindexDatum`,
`markov_conjLocal_iff`, `markov_reindexLocal_iff`, `cmi_conjLocal`,
`cmi_reindexLocal` give `theta_eq`, `recover_eq`, `markov_iff`, `cmi_eq` for
every datum, without normality. `thetaFor`, `recoverFor`, `MarkovFor`,
`cmiFor` use `Realization.ofComplete h` and agree with every realization
(`thetaFor_eq`, `recoverFor_eq`, `markovFor_iff`, `cmiFor_eq`);
`markovFor_iff_exists` is the existential form.

**B8 — Transported closing results** (`Bridge/Closing.lean`).
`isStarNormal_conjTranspose_mul_mul` transports normality through `F_tri`.
`recoverFor_val`, `compareObs_recoverFor_snd`, `compareObs_recoverFor_fst_iff`,
`compareObs_recoverFor`, `recoverFor_compareObs`, `cmiFor_nonneg`,
`markovFor_iff_cmiFor_eq_zero`; `MarkovCompletionFor` with
`markovCompletionEquiv`, `markovCompletionFor_nonempty_iff` and the
`Subsingleton` instance; `markovEquivFor` with both value laws;
`entropy_gap_for`, `entropy_le_recoverFor`, `entropy_eq_recoverFor_iff`;
`recoverFor_eq_channel` (ampliated `petzChannel d_r` on the supplied `AB`
density, from `recover_eq_channel_apply`), `isChannel_petzChannel_for`,
`petzChannel_for_gamma`, and the support law
`petzChannel_for_eq_candidate_of_support` (from
`petzChannel_eq_candidate_of_support`; no faithfulness assumed). No equality of channels on other inputs, and no
linearity of `d ↦ recoverFor h d`, is claimed.

**B9 — Bell calibration** (`Models/ThreeQubit.lean`). For the standard family
`stdTriple = induced (ofEquiv (triple qubit3).symm)`, `rStd.Ftri = 1`;
`bellObs := rStd.obsDatumEquiv.symm bellDatum` is a lawful intrinsic datum
(`bellObs_apply`) and `bellObs_completion_isEmpty` follows from
`bell_completion_isEmpty` through `completionEquiv`.

**B10 — Covariance and ordered roles** (`Bridge/Covariance.lean`).
*Ambient.* For `U : UnitaryMap n n`, `a.conj U = i ↦ U a(i) U*`,
`ObsDatum.conj U` precomposes each state with `Y ↦ U* Y U`
(`conjAlgEquiv`), and states move by `Density.conjRect U`.
`compareObs_conj`; `Realization.conj_Ftri : (r.conj U).Ftri = r.Ftri U*`,
`conj_coords`, `conj_obsDatumEquiv`; hence `thetaFor_conj` (conjugation),
`recoverFor_conj`, `markovFor_conj`, `cmiFor_conj`. *Roles.* For
`σ : Equiv.Perm (Fin 3)`, `permute σ : (x 0, (x 1, x 2)) ↦ (x (σ 0), (x (σ 1), x (σ 2)))` (`permute_apply`), `Realization.relabel_Ftri : (r.relabel σ).Ftri = reindex (permute σ) (refl) r.Ftri`, `relabel_coords`, and `Family.roles_comp`
records the permuted ordered roles. No Markov invariance under role
permutation is asserted.

**Control 5** (`Models/Ghz.lean`). `ghzG = CNOT_AC ∘ CNOT_AB ∘ (H ⊗ 1)`,
`ghzG_mulVec : G |000⟩ = ghzVector`, `rGhz_coords_zeroState`. Standard:
`cmi_zeroState` (all diagonal entropies vanish), `markovFor_std`,
`recoverFor_std`, `std_markovCompletion`. GHZ: `entropy_ghzState = 0` (pure),
`ghz_marginal_entropies` (`log 2` each, by `vonNeumannEntropy_diagonalEmbed`),
`cmiFor_ghz`, `not_markovFor_ghz`; the Markov completion `ghzMix`
(`compare_ghzMix`, `markov_ghzMix`), `ghz_markovCompletion` (normality),
`recoverFor_ghz_coords`, `recoverFor_ghz_ambient` (`conj_ghzG_ghzMix`) and
`recoverFor_ghz_ne`.

## Planned signatures

The blocks list compiled declarations (restated in `Merismos/Status.lean`), and no signature may become an axiom
or acquire a placeholder proof. Ambient variables:

```lean
variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {I : Type} [Fintype I] [DecidableEq I]
variable {κ : I → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [∀ i, Nonempty (κ i)]
```

### Spatial normal form (M1, compiled; M4 addition marked)

```lean
structure IsMinimalCentralProjection (D : Alg n) (p : Matrix n n ℂ) : Prop where
  mem_center : p ∈ center D
  isStarProjection : IsStarProjection p
  ne_zero : p ≠ 0
  minimal : ∀ q ∈ center D, IsStarProjection q → q * p = q → q = 0 ∨ q = p

def corner (D : Alg n) (p : Matrix n n ℂ) : Submodule ℂ (Matrix n n ℂ)  -- {p X p | X ∈ D}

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
  sector_minimal : ∀ j, IsMinimalCentralProjection D (sector j)
  sector_eq : ∀ j, V * sector j * Vᴴ = blockIndicator j
  algebra_eq : (fun X => V * X * Vᴴ) '' (D : Set _) =
    blockDiagonal fun j => oneKronecker (m j) (d j)
  commutant_eq : (fun X => V * X * Vᴴ) '' (commutant D : Set _) =
    blockDiagonal fun j => kroneckerOne (m j) (d j)

theorem spatialNormalForm [Nonempty n] (D : Alg n) : Nonempty (SpatialNormalForm D)
theorem commutant_commutant (D : Alg n) : commutant (commutant D) = D
theorem SpatialNormalForm.exists_sector_eq (nf : SpatialNormalForm D)
    (hp : IsMinimalCentralProjection D p) : ∃ j, nf.sector j = p
noncomputable def SpatialNormalForm.sectorEquiv (nf : SpatialNormalForm D) :
    nf.J ≃ {p : Matrix n n ℂ // IsMinimalCentralProjection D p}
theorem SpatialNormalForm.finrank_corner (nf) (j) : finrank ℂ (corner D (nf.sector j)) = nf.d j ^ 2
theorem SpatialNormalForm.rank_sector (nf) (j) : (nf.sector j).rank = nf.m j * nf.d j
theorem SpatialNormalForm.finrank_eq_sum (nf) : finrank ℂ D = ∑ j, nf.d j ^ 2
theorem SpatialNormalForm.card_eq_sum (nf) : Fintype.card n = ∑ j, nf.m j * nf.d j
theorem SpatialNormalForm.finrank_commutant_eq_sum (nf) : finrank ℂ (commutant D) = ∑ j, nf.m j ^ 2
theorem SpatialNormalForm.finrank_center (nf) : finrank ℂ (center D) = Fintype.card nf.J
theorem SpatialNormalForm.mem_center_iff (nf) :
    X ∈ center D ↔ ∃ c : nf.J → ℂ, blockScalar c = nf.V * X * nf.Vᴴ       -- M4
theorem SpatialNormalForm.exists_matching (nf nf' : SpatialNormalForm D) :
    ∃ e : nf.J ≃ nf'.J, ∀ j, nf'.sector (e j) = nf.sector j ∧ nf'.m (e j) = nf.m j ∧
      nf'.d (e j) = nf.d j
theorem SpatialNormalForm.pairs_eq (nf nf' : SpatialNormalForm D) :
    (Finset.univ.val.map fun j => (nf.m j, nf.d j)) = Finset.univ.val.map fun j => (nf'.m j, nf'.d j)
theorem sup_commutant_eq_centralizer_center (D : Alg n) : D ⊔ commutant D = commutant (center D)
theorem sup_commutant_eq_top_iff (D : Alg n) : D ⊔ commutant D = ⊤ ↔ center D = ⊥
theorem exists_bipartite [Nonempty n] {D : Alg n} (h : center D = ⊥) :
    ∃ m d : ℕ, 0 < m ∧ 0 < d ∧ ∃ V : Matrix (Fin m × Fin d) n ℂ, Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      (fun X => V * X * Vᴴ) '' (D : Set _) = oneKronecker m d ∧
      (fun X => V * X * Vᴴ) '' (commutant D : Set _) = kroneckerOne m d
theorem commutant_kroneckerLeft : commutant (kroneckerLeft L K) = kroneckerRight L K
theorem commutant_kroneckerRight : commutant (kroneckerRight L K) = kroneckerLeft L K
theorem kroneckerLeft_inf_kroneckerRight [Nonempty L] [Nonempty K] :
    kroneckerLeft L K ⊓ kroneckerRight L K = ⊥
```

`blockDiagonal S` is the set of `blockDiagonal' M` with `M j ∈ S j` for every
`j`; `oneKronecker m d = Set.range (1 ⊗ₖ ·)` and
`kroneckerOne m d = Set.range (· ⊗ₖ 1)` on `Fin m × Fin d`;
`blockIndicator j` is the block-diagonal indicator of block `j`. The operator
layer `Merismos.Operator` (S1–S5) is internal to the route.

### Reconstruction and uniqueness (M2, compiled)

```lean
-- conjugation and product coordinates
structure UnitaryMap (m n : Type) ... where
  val : Matrix m n ℂ
  star_mul_self : valᴴ * val = 1
  mul_star_self : val * valᴴ = 1
def conjBy (F : UnitaryMap m n) : Matrix n n ℂ ≃⋆ₐ[ℂ] Matrix m m ℂ   -- X ↦ F X Fᴴ
def conjAlg (F : UnitaryMap m n) (D : Alg n) : Alg m
theorem coe_conjAlg : (conjAlg F D : Set _) = (fun X => F.val * X * F.valᴴ) '' D
theorem commutant_conjAlg : commutant (conjAlg F D) = conjAlg F (commutant D)
theorem commutant_iSup (D : ι → Alg n) : commutant (⨆ i, D i) = ⨅ i, commutant (D i)
def tensorMatrix (M : ∀ i, Matrix (κ i) (κ i) ℂ) : Matrix (∀ i, κ i) (∀ i, κ i) ℂ
theorem embedAt_eq_tensorMatrix : embedAt κ i Y = tensorMatrix (update 1 i Y)
def embedAtHom (i : I) : Matrix (κ i) (κ i) ℂ →⋆ₐ[ℂ] Matrix (∀ j, κ j) (∀ j, κ j) ℂ
theorem embedAt_injective (i : I) : Function.Injective (embedAt κ i)
theorem localAlgebra_eq_range (i : I) : LocalAlgebra κ i = (embedAtHom κ i).range
theorem finrank_localAlgebra (i : I) : finrank ℂ (LocalAlgebra κ i) = card (κ i) ^ 2
theorem iSup_localAlgebra : ⨆ i, LocalAlgebra κ i = ⊤
theorem isComplete_localAlgebra : Family.IsComplete (LocalAlgebra κ)
def tensorUnitary : (∀ i, unitaryGroup (κ i) ℂ) →* unitaryGroup (∀ i, κ i) ℂ

-- R1–R6
theorem eq_commutant_of_le_of_sup_eq_top [Nonempty n] {B C : Alg n}
    (hC : C ≤ commutant B) (h : B ⊔ C = ⊤) : C = commutant B
def Family.join (a : Family I n) (S : Set I) : Alg n := ⨆ i ∈ S, a i
theorem Family.IsComplete.commutant_join (h : a.IsComplete) (S : Set I) :
    commutant (a.join S) = a.join Sᶜ
theorem Family.IsComplete.join_inf_join (h : a.IsComplete) (S T : Set I) :
    a.join S ⊓ a.join T = a.join (S ∩ T)
theorem Family.join_sup_join (S T : Set I) : a.join S ⊔ a.join T = a.join (S ∪ T)
theorem Family.IsComplete.commutant_eq (h : a.IsComplete) (i : I) :
    commutant (a i) = ⨆ j : {j // j ≠ i}, a j
theorem Family.IsComplete.center_eq_bot (h : a.IsComplete) (i : I) : center (a i) = ⊥
theorem realization_of_isEmpty [IsEmpty I] [Nonempty n] (h : a.IsComplete) :
    Fintype.card n = 1 ∧ Nonempty (Realization a)
theorem nonempty_realization [Nonempty n] (h : a.IsComplete) : Nonempty (Realization a)
theorem isComplete_iff_nonempty_realization [Nonempty n] :
    a.IsComplete ↔ Nonempty (Realization a)
theorem Realization.isComplete (r : Realization a) : a.IsComplete
theorem Realization.finrank_member (r : Realization a) (i : I) :
    finrank ℂ (a i) = Fintype.card (r.κ i) ^ 2
theorem Realization.card_eq_prod (r : Realization a) :
    Fintype.card n = ∏ i, Fintype.card (r.κ i)
theorem Realization.card_eq_profile (r : Realization a) (i : I) :
    Fintype.card (r.κ i) = a.profile i      -- profile a i := Nat.sqrt (finrank ℂ (a i))

-- R7–R8
noncomputable instance : StarRing (⨂[ℂ] i, A i)      -- A i complex star algebras
instance : StarModule ℂ (⨂[ℂ] i, A i)
theorem star_tprod (x : ∀ i, A i) : star (tprod ℂ x) = tprod ℂ fun i => star (x i)
noncomputable def mulEquiv [Nonempty n] (h : a.IsComplete) : (⨂[ℂ] i, a i) ≃⋆ₐ[ℂ] Matrix n n ℂ
theorem mulEquiv_tprod [Nonempty n] (h : a.IsComplete) (X : ∀ i, a i) :
    mulEquiv h (tprod ℂ X) = Finset.univ.noncommProd (fun i => (X i : Matrix n n ℂ)) _
theorem mulEquiv_star [Nonempty n] (h : a.IsComplete) (t : ⨂[ℂ] i, a i) :
    mulEquiv h (star t) = star (mulEquiv h t)

-- N1–N7
theorem exists_unitaryMap_of_starAlgHom [Nonempty X] [Nonempty n]
    (ψ : Matrix X X ℂ →⋆ₐ[ℂ] Matrix n n ℂ)
    (hψ : ∀ R, (∀ M, R * ψ M = ψ M * R) → ∃ c : ℂ, R = c • 1) :
    ∃ F : UnitaryMap X n, ∀ M, ψ M = F.valᴴ * M * F.val
theorem StarAlgEquiv.exists_unitary_conj [Nonempty X] (α : Matrix X X ℂ ≃⋆ₐ[ℂ] Matrix X X ℂ) :
    ∃ u : unitaryGroup X ℂ, ∀ M, α M = u * M * star u
theorem conjAlg_localAlgebra_iff [Nonempty I] (W : UnitaryMap (∀ i, κ i) (∀ i, κ i)) :
    (∀ i, conjAlg W (LocalAlgebra κ i) = LocalAlgebra κ i) ↔ ∃ u, W.val = tensorUnitary u
def induced (F : UnitaryMap (∀ i, κ i) n) : Family I n :=
  fun i => conjAlg F.symm (LocalAlgebra κ i)
theorem coe_induced : (induced F i : Set _) = (fun Y => F.valᴴ * Y * F.val) '' LocalAlgebra κ i
theorem induced_eq_induced_iff [Nonempty I] (F G : UnitaryMap (∀ i, κ i) n) :
    induced F = induced G ↔ ∃ u, G.val = tensorUnitary u * F.val
theorem tensorUnitary_eq_one_iff (u : ∀ i, unitaryGroup (κ i) ℂ) :
    tensorUnitary u = 1 ↔
      ∃ z : I → ℂ, (∀ i, ‖z i‖ = 1 ∧ (u i : Matrix _ _ ℂ) = z i • 1) ∧ ∏ i, z i = 1
def localUnitaries (κ) : Subgroup (unitaryGroup (∀ i, κ i) ℂ) := tensorUnitary.range
theorem localUnitaries_free (hg : g ∈ localUnitaries κ) (F : UnitaryMap (∀ i, κ i) n)
    (h : g * F.val = F.val) : g = 1
abbrev Presentations (κ n) := Quotient (presentationSetoid κ n)   -- G ~ F ↔ ∃ u, G = (⨂ u) F
def CompleteFamilies (κ n) :=
  {a : Family I n // a.IsComplete ∧ ∀ i, finrank ℂ (a i) = Fintype.card (κ i) ^ 2}
noncomputable def reconstructionEquiv [Nonempty I] [Nonempty n] :
    Presentations κ n ≃ CompleteFamilies κ n
theorem reconstructionEquiv_mk (F) : (reconstructionEquiv κ n ⟦F⟧).val = induced F
theorem reconstructionEquiv_symm_apply (a) : (reconstructionEquiv κ n).symm a = ⟦reconstruct a⟧
theorem induced_reconstruct [Nonempty n] (a) : induced (reconstruct a) = a.val
noncomputable def fiberEquiv [Nonempty I] (F) :
    {G : UnitaryMap (∀ i, κ i) n // induced G = induced F} ≃ localUnitaries κ
theorem induced_comp_symm (F) (U : UnitaryMap n n) :
    induced (F.comp U.symm) = fun i => conjAlg U (induced F i)
def Realization.relabel (r : Realization a) (σ : I' ≃ I) : Realization (a ∘ σ)
theorem Realization.relabel_F (r : Realization a) (σ : I' ≃ I) :
    (r.relabel σ).F = Matrix.reindex (Equiv.piCongrLeft r.κ σ).symm (Equiv.refl n) r.F
theorem induced_relabelMap (F) (σ : I' ≃ I) : induced (relabelMap F σ) = induced F ∘ σ
def permOp (σ : Equiv.Perm I) (e : ∀ i, κ (σ i) ≃ κ i) : UnitaryMap (∀ i, κ i) (∀ i, κ i)
theorem exists_perm_iff [Nonempty I] (F G) :
    (∃ σ : Equiv.Perm I, induced G = induced F ∘ σ) ↔
      ∃ σ e u, G.val = tensorUnitary u * (permOp σ e).val * F.val
theorem permutes_localAlgebra_iff [Nonempty I] (W) :
    (∃ σ : Equiv.Perm I, ∀ i, conjAlg W (LocalAlgebra κ (σ i)) = LocalAlgebra κ i) ↔
      ∃ σ e u, W.val = tensorUnitary u * (permOp σ e).val

-- F1–F2
theorem Family.IsComplete.forget_eq_top (h : a.IsComplete) : a.forget = ⊤
theorem forget_not_injective :
    ¬ Function.Injective fun a : TwoQubitFamilies (Fin 2 × Fin 2) => a.val.forget
theorem exists_unitary_moves {a : Family (Fin 2) n} (h : a.IsComplete)
    (hp : a.profile = ![2, 2]) :
    ∃ U : UnitaryMap n n, ∀ σ : Equiv.Perm (Fin 2), (fun i => conjAlg U (a i)) ≠ a ∘ σ
theorem no_equivariant_choice :
    ¬ ∃ c : Alg n → Family (Fin 2) n, (c ⊤).IsComplete ∧ (c ⊤).profile = ![2, 2] ∧
      ∀ U D, ∃ σ : Equiv.Perm (Fin 2), c (conjAlg U D) = (fun i => conjAlg U (c D i)) ∘ σ
```

`tensorUnitary u * F.val` abbreviates the coercion of `tensorUnitary u` to a
matrix. The M0 names `Realization.reindex`, `realization_eq_iff_exists_localUnitary`,
`starAlgAut_matrix_inner`, `no_equivariant_family` and `Family.commutant_join`
are compiled as `Realization.relabel`, `induced_eq_induced_iff`,
`StarAlgEquiv.exists_unitary_conj`, `exists_unitary_moves` and
`Family.IsComplete.commutant_join`; grouped laws are over `Set I` and derived from
completeness rather than from a chosen realization.

### The bridge (M3, compiled; M4 additions marked)

```lean
structure State (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] where
  toFun : A →ₗ[ℂ] ℂ
  map_one : toFun 1 = 1
  nonneg : ∀ X : A, 0 ≤ toFun (star X * X)          -- complex order
def State.restrict {A B : Alg n} (h : A ≤ B) : State B → State A
def State.restrictTo (A : Alg n) : State (Matrix n n ℂ) → State A
def State.ofDensity (ρ : Density k) : State (Matrix k k ℂ)          -- X ↦ Tr (ρ X)
def State.densityEquiv : State (Matrix k k ℂ) ≃ Density k
theorem Family.IsComplete.roleAB_inf_roleBC (h) : a.roleAB ⊓ a.roleBC = a 1
abbrev ObsDatum (a : Family (Fin 3) n) :=
  Function.Pullback (State.restrict a.roleB_le_roleAB) (State.restrict a.roleB_le_roleBC)
def compareObs (a) : Density n → ObsDatum a
abbrev ObsCompletion (a) (d : ObsDatum a) := {ρ : Density n // compareObs a ρ = d}

def triple (κ : Fin 3 → Type) : (∀ i, κ i) ≃ κ 0 × (κ 1 × κ 2)
def Realization.Ftri (r : Realization a) : Matrix (r.κ 0 × (r.κ 1 × r.κ 2)) n ℂ
theorem Realization.Ftri_eq (r) : r.Ftri = Matrix.reindex (triple r.κ) (Equiv.refl n) r.F
def Density.conjRect (F : UnitaryMap m n) : Density n ≃ Density m
theorem Density.conjRect_ofUnitary (U : unitaryGroup n ℂ) (ρ) : Density.conjRect (UnitaryMap.ofUnitary U) ρ = conjDensity U ρ
theorem Density.conjRect_ofEquiv (e : n ≃ m) (ρ) : Density.conjRect (UnitaryMap.ofEquiv e) ρ = reindexDensity e ρ
theorem vonNeumannEntropy_conjRect (F) (ρ) : vonNeumannEntropy (Density.conjRect F ρ) = vonNeumannEntropy ρ
def Realization.coords (r) : Density n ≃ Density (r.κ 0 × (r.κ 1 × r.κ 2))

noncomputable def Realization.repAB (r) : State a.roleAB ≃ Density (r.κ 0 × r.κ 1)
theorem Realization.repAB_eq_iff (r) (ω) (σ) : r.repAB ω = σ ↔ ∀ X, ω (r.roleAB X) = (σ.val * X).trace
theorem Realization.repB_compareObs (r) (ρ) :                                  -- M4
    r.repB (State.restrictTo (a 1) (State.ofDensity ρ)) = marginalB (r.coords ρ)
theorem Realization.trace_mul_roleAB (r) (ρ) (X) :                             -- M4, also BC, B
    (ρ.val * (r.roleAB X : Matrix n n ℂ)).trace = ((marginalAB (r.coords ρ)).val * X).trace
theorem Realization.restrict_eq_iff_overlap (r) (ω : State a.roleAB) (ω' : State a.roleBC) :
    State.restrict a.roleB_le_roleAB ω = State.restrict a.roleB_le_roleBC ω' ↔ traceLeftDensity (r.repAB ω) = traceRightDensity (r.repBC ω')
noncomputable def Realization.obsDatumEquiv (r) : ObsDatum a ≃ Datum (r.κ 0) (r.κ 1) (r.κ 2)
theorem Realization.obsDatumEquiv_compareObs (r) (ρ) :
    r.obsDatumEquiv (compareObs a ρ) = Anamnesis.compare (r.coords ρ)
noncomputable def Realization.completionEquiv (r) (d) : ObsCompletion a d ≃ Completion (r.obsDatumEquiv d)

noncomputable def thetaFor (h : a.IsComplete) : ObsDatum a → Matrix n n ℂ
noncomputable def recoverFor (h : a.IsComplete) : ObsDatum a → Density n
def MarkovFor (h : a.IsComplete) (ρ : Density n) : Prop
noncomputable def cmiFor (h : a.IsComplete) (ρ : Density n) : ℝ
theorem thetaFor_eq (h) (r) (d) : thetaFor h d = r.Ftriᴴ * Theta (r.obsDatumEquiv d) * r.Ftri
theorem recoverFor_eq (h) (r) (d) : r.coords (recoverFor h d) = Anamnesis.recover (r.obsDatumEquiv d)
theorem recoverFor_val_eq (h) (r) (d) :
    (recoverFor h d).val = r.Ftriᴴ * (Anamnesis.recover (r.obsDatumEquiv d)).val * r.Ftri
theorem markovFor_iff (h) (r) (ρ) : MarkovFor h ρ ↔ Anamnesis.Markov (r.coords ρ)
theorem cmiFor_eq (h) (r) (ρ) : cmiFor h ρ = Anamnesis.cmi (r.coords ρ)

theorem recoverFor_val (h) (d) : (recoverFor h d).val = thetaFor h d * (thetaFor h d)ᴴ
theorem compareObs_recoverFor_snd (h) (d) : (compareObs a (recoverFor h d)).snd = d.snd
theorem compareObs_recoverFor_fst_iff (h) (d) :
    (compareObs a (recoverFor h d)).fst = d.fst ↔ IsStarNormal (thetaFor h d)
theorem markovCompletionFor_nonempty_iff (h) (d) :
    Nonempty (MarkovCompletionFor h d) ↔ IsStarNormal (thetaFor h d)
noncomputable def markovEquivFor (h) :
    {ρ // MarkovFor h ρ} ≃ {d : ObsDatum a // IsStarNormal (thetaFor h d)}
theorem entropy_gap_for (h) (d) (hd : IsStarNormal (thetaFor h d)) (ρ : ObsCompletion a d) :
    vonNeumannEntropy (recoverFor h d) - vonNeumannEntropy ρ.val = cmiFor h ρ.val
theorem recoverFor_eq_channel (h) (r) (d) :
    (r.coords (recoverFor h d)).val =
      ampliate (r.κ 0) (petzChannel (r.obsDatumEquiv d)) (r.obsDatumEquiv d).sigma.val

theorem thetaFor_conj (U : UnitaryMap n n) (h) (d) :
    thetaFor (h.conj U) (ObsDatum.conj U d) = U.val * thetaFor h d * U.valᴴ
theorem recoverFor_conj (U) (h) (d) :
    recoverFor (h.conj U) (ObsDatum.conj U d) = Density.conjRect U (recoverFor h d)
theorem markovFor_conj (U) (h) (ρ) : MarkovFor (h.conj U) (Density.conjRect U ρ) ↔ MarkovFor h ρ
theorem cmiFor_conj (U) (h) (ρ) : cmiFor (h.conj U) (Density.conjRect U ρ) = cmiFor h ρ
def permute {κ : Fin 3 → Type} (σ : Equiv.Perm (Fin 3)) : κ 0 × (κ 1 × κ 2) ≃ κ (σ 0) × (κ (σ 1) × κ (σ 2))
theorem permute_apply (σ) (x : ∀ i, κ i) : permute σ (x 0, (x 1, x 2)) = (x (σ 0), (x (σ 1), x (σ 2)))
theorem Realization.relabel_coords (r) (σ) (ρ) :
    (r.relabel σ).coords ρ = reindexDensity (permute σ) (r.coords ρ)
```

The M0 names `bell_obs`, `coords_reindex`, `State.density_restrict_eq_marginal`
are compiled as `Models.bellObs_completion_isEmpty`, `Realization.relabel_coords`
and `Realization.repAB_compareObs`; the coordinate maps take a
`UnitaryMap` rather than a matrix with two proofs.

### Controls (M1–M4)

```lean
-- control 3 (M1, compiled); `P = diag(1,1,0,0)`, `Q = diag(0,0,1,1)`
theorem Models.mem_commutant_blockPair : X ∈ commutant blockPair ↔ ∃ c, pairScalars c = X
theorem Models.mem_center_blockPair : X ∈ center blockPair ↔ ∃ c, pairScalars c = X
theorem Models.blockPair_sup_commutant : blockPair ⊔ commutant blockPair = blockPair
theorem Models.blockPair_ne_top : blockPair ≠ ⊤
theorem Models.blockPair_pair_commuting_not_generated :                         -- M4
    Family.Commuting ![blockPair, commutant blockPair] ∧
      Family.generated ![blockPair, commutant blockPair] ≠ ⊤
theorem Models.blockPair_center_ne_bot : center blockPair ≠ ⊥
theorem Models.blockPair_normalForm :
    ∃ nf : SpatialNormalForm blockPair, Nonempty (nf.J ≃ Fin 2) ∧ ∀ j, nf.m j = 1 ∧ nf.d j = 2
theorem Models.blockPair_normalForm_unique (nf : SpatialNormalForm blockPair) :
    Nonempty (nf.J ≃ Fin 2) ∧ ∀ j, nf.m j = 1 ∧ nf.d j = 2
theorem Models.isMinimalCentralProjection_blockPair_iff :
    IsMinimalCentralProjection blockPair p ↔ p = P ∨ p = Q
theorem Models.finrank_blockPair : finrank ℂ blockPair = 8  -- also D' and Z(D): 2, corners: 4, ranks: 2
noncomputable def Models.mulMap : blockPair ⊗[ℂ] commutant blockPair →ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ
theorem Models.mulMap_tmul (X : blockPair) (Y : commutant blockPair) : mulMap (X ⊗ₜ Y) = X * Y
theorem Models.blockPair_tensor_kernel :
    (⟨P, _⟩ ⊗ₜ[ℂ] ⟨Q, _⟩ : blockPair ⊗[ℂ] commutant blockPair) ≠ 0 ∧ mulMap (⟨P, _⟩ ⊗ₜ ⟨Q, _⟩) = 0
-- nonvanishing via the bilinear functional `(X, Y) ↦ X₀₀ · Y₂₂`, which is `1` on `P ⊗ₜ Q`.
-- control 1 (M2, compiled); `qqFactors i = Fin (![2, 3] i)`
theorem Models.qubitQutrit_isComplete : qubitQutrit.IsComplete
theorem Models.qubitQutrit_profile : qubitQutrit.profile = ![2, 3]
theorem Models.qubitQutrit_realization : induced qqCoords = qubitQutrit
theorem Models.qubitQutrit_roundTrip :
    reconstructionEquiv qqFactors (Fin 2 × Fin 3) ⟦qqCoords⟧ = qubitQutritFamily ∧
      (reconstructionEquiv qqFactors (Fin 2 × Fin 3)).symm qubitQutritFamily = ⟦qqCoords⟧
-- control 2 (M2, compiled); `cnot = UnitaryMap.ofEquiv cnotEquiv`, `cnotEquiv (a, b) = (a, b + a)`
theorem Models.cnot_conj_X : cnot.val * (pauliX ⊗ₖ 1) * cnot.valᴴ = pauliX ⊗ₖ pauliX
theorem Models.cnot_conj_Z : cnot.val * (1 ⊗ₖ pauliZ) * cnot.valᴴ = pauliZ ⊗ₖ pauliZ
theorem Models.xx_notMem_stdPair (i : Fin 2) : pauliX ⊗ₖ pauliX ∉ stdPair i
theorem Models.zz_notMem_stdPair (i : Fin 2) : pauliZ ⊗ₖ pauliZ ∉ stdPair i
theorem Models.cnotPair_ne_stdPair (σ : Equiv.Perm (Fin 2)) : cnotPair ≠ stdPair ∘ σ
theorem Models.forget_cnotPair : cnotPair.forget = stdPair.forget
-- control 4 (M2, compiled); `leftQubit = kroneckerLeft (Fin 2) (Fin 2 × Fin 2)`
theorem Models.leftQubit_normalForm_unique (nf : SpatialNormalForm leftQubit) :
    Nonempty (nf.J ≃ Unit) ∧ ∀ j, nf.m j = 4 ∧ nf.d j = 2
theorem Models.refinements_isComplete : stdRefinement.IsComplete ∧ cnotRefinement.IsComplete
theorem Models.refinements_supplied_ne :
    stdRefinement 0 = leftQubit ∧ cnotRefinement 0 = leftQubit ∧ stdRefinement ≠ cnotRefinement
theorem Models.leftQubit_fixed_pointwise (V : unitaryGroup (Fin 2 × Fin 2) ℂ) (X) (hX : X ∈ leftQubit) :
    (1 ⊗ₖ V) * X * (1 ⊗ₖ V)ᴴ = X
-- control 5 (M3, compiled); `zeroState = |000⟩⟨000|`, `ghzG = CNOT_AC CNOT_AB (H ⊗ 1)`
theorem Models.ghzG_mulVec : ghzG.val *ᵥ ket000 = ghzVector
theorem Models.markovFor_std : MarkovFor stdTriple_isComplete zeroState
theorem Models.cmiFor_std : cmiFor stdTriple_isComplete zeroState = 0
theorem Models.recoverFor_std : recoverFor stdTriple_isComplete (compareObs stdTriple zeroState) = zeroState
theorem Models.not_markovFor_ghz : ¬ MarkovFor ghzFamily_isComplete zeroState
theorem Models.cmiFor_ghz : cmiFor ghzFamily_isComplete zeroState = Real.log 2
theorem Models.ghz_marginal_entropies :
    vonNeumannEntropy (marginalAB ghzState) = Real.log 2 ∧
      vonNeumannEntropy (marginalBC ghzState) = Real.log 2 ∧ vonNeumannEntropy (marginalB ghzState) = Real.log 2
theorem Models.ghz_markovCompletion :
    Nonempty (MarkovCompletionFor ghzFamily_isComplete (compareObs ghzFamily zeroState)) ∧
      IsStarNormal (thetaFor ghzFamily_isComplete (compareObs ghzFamily zeroState))
theorem Models.recoverFor_ghz_coords : rGhz.coords (recoverFor ghzFamily_isComplete (compareObs ghzFamily zeroState)) = ghzMix
theorem Models.recoverFor_ghz_ambient : recoverFor ghzFamily_isComplete (compareObs ghzFamily zeroState) = halfMix000_100
theorem Models.recoverFor_ghz_ne : recoverFor ghzFamily_isComplete (compareObs ghzFamily zeroState) ≠ zeroState
-- boundary (M2, compiled; M4 addition marked)
theorem Models.singleLabel_isComplete_iff (D : Alg n) : Family.IsComplete (fun _ : Unit => D) ↔ D = ⊤
theorem Models.singleLabel_commutant (h : Family.IsComplete (fun _ : Unit => D)) : commutant D = ⊥
theorem Models.doubleFull_generated_not_commuting :
    Family.generated (fun _ : Fin 2 => (⊤ : Alg (Fin 2))) = ⊤ ∧
      ¬ Family.Commuting (fun _ : Fin 2 => (⊤ : Alg (Fin 2)))
theorem Models.scalarSlots_realization :     -- scalarSlots = ![⊤, ⊥, ⊥] on Fin 2
    ∃ r : Realization scalarSlots, ∀ i, Fintype.card (r.κ i) = ![2, 1, 1] i
theorem Models.tensorUnitary_scalarSlots_not_injective :
    ¬ Function.Injective (tensorUnitary (κ := scalarFactors))
theorem Models.scalarSlots_join_not_injective : ¬ Function.Injective scalarSlots.join  -- M4
theorem Models.dimOne : Family.IsComplete (fun _ : Unit => (⊤ : Alg (Fin 1))) ∧ (⊤ : Alg (Fin 1)) = ⊥
theorem Models.emptyLabels_nonunique :
    induced (emptyCoords 1 _) = induced (emptyCoords (-1) _) ∧
      ∀ u, (emptyCoords (-1) _).val ≠ tensorUnitary u * (emptyCoords 1 _).val
```

Scalar slots `⊥ = ℂ1` are positive-dimensional factors (`card (κ i) = 1`)
and are kept throughout; `scalarSlots_realization` checks the profile.

## Exact control calculations

`scripts/controls.py` (run with `uv run scripts/controls.py`, or
`nu tasks.nu controls`) computes every matrix and scalar identity of
PROPOSAL section 9 in exact arithmetic: algebra spans and commutants over `ℚ`
with `fractions.Fraction`, spectral quantities with sympy radicals. It exits
nonzero on any failure. At this revision it reports `61/61 exact checks passed`: the 56 control checks of the first submission plus the five
normalization and functional-calculus checks below.

### What is certified, and what is not

The script certifies linear-algebra identities about specific matrices:
commutation of listed generators, dimensions of generated algebras and
commutants, membership and non-membership of named operators in named
subalgebras, the CNOT conjugation identities, corner dimensions and ranks,
the averaging normalization, the proper-corner example, and the GHZ/product
recovery computation through the `Theta` formula of Anamnesis. It certifies
nothing about the generic theorems: not that the spans it computes are what
`⨆` denotes in Lean (that is R0 and the models' proofs), not the normal
form, not reconstruction, uniqueness, or the equivariance obstruction, not a
channel identity or an operational Markov verdict (control 5's `cmi = log 2`
is an entropy computation, and Markov failure follows in Lean from
`markov_iff_cmi_eq_zero`, not from the script).

Conventions of the script are those of C4 and C7 with lexicographic product
bases. Complex dimensions of the rational spans equal the rational dimensions
because every generator used is a real matrix; this is a fact about the
specific generators, checked by the script's construction, not a general
principle the Lean proofs rely on.

### Normalization and functional-calculus checks

On `L × K` with `card L = card K = 2`: the averaging map `E` of R3 fixes
`1_{L×K}` while `Tr_{L×K}(1)/card K = 2`; `E(b * (1 ⊗ Z)) = (Tr_K Z / 2) • b`
for `b = X ⊗ 1` and `Z = diag(1, 3)`; and `E(Y ⊗ Z) = (Tr_K Z / 2) • (Y ⊗ 1)`.
The proper-corner example: for `p = diag(1, 0)` and `h = p`, the ambient
zero-eigenvalue spectral projection `1 - p` is not of the form `p x p`
(`p (1 - p) p = 0 ≠ 1 - p`), while the nonzero-eigenvalue projection `p`
is.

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
`P = diag(1,1,0,0) ∈ D`, `Q = 1 - P ∈ D'`, both nonzero with `P Q = 0`, and
`P ⊗ₜ Q ≠ 0` in `D ⊗[ℂ] D'`, the kernel witness of `blockPair_tensor_kernel`.
Each sector has `dim (p D p) = 4 = 2²` and `rank p = 2 = 1 · 2`, so
`(m, d) = (1, 2)` twice, `8 = 4 + 4`, `4 = 2 + 2`. All of these are compiled
in `Merismos/Models/BlockPair.lean` (S12); the script checks the same numbers
independently.

### Control 4

`D = M₂ ⊗ 1₄` on `ℂ⁸`: `dim D = 4`, `Z(D) = ℂ1`, `D' = 1 ⊗ M₄` of dimension
`16`, `D'' = D`, `(m, d) = (4, 2)`, `D ⊔ D' = M₈`. The two three-factor
refinements `(D, 1 ⊗ a₁, 1 ⊗ a₂)` and `(D, 1 ⊗ b₁, 1 ⊗ b₂)` are both
complete; `1 ⊗ CNOT` fixes every basis element of `D` pointwise, which is
the pointwise law of `leftQubit_fixed_pointwise` on a spanning set;
`1 ⊗ X ⊗ X` lies in `1 ⊗ b₁` and in neither `1 ⊗ aᵢ`; the supplied `D` is
the same member of both.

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
| `Merismos/Algebra/Invariant.lean` | S1–S3: invariant subspaces, orthogonal decomposition, Schur's lemma, intertwiners | M1, implemented |
| `Merismos/Algebra/DoubleCommutant.lean` | S4: `opCommutant_opCommutant`, `toOp`, `commutant_commutant` | M1, implemented |
| `Merismos/Algebra/AdaptedBasis.lean` | S5: `AdaptedBasis`, `exists_adaptedBasis` | M1, implemented |
| `Merismos/Algebra/Blocks.lean` | block coordinates: `blockDiagonal`, `oneKronecker`, `kroneckerOne`, `blockScalar`, `blockIndicator` and their laws | M1, implemented |
| `Merismos/Algebra/NormalForm.lean` | S6–S9: `SpatialNormalForm`, `spatialNormalForm`, sectors, invariants, matching | M1, implemented |
| `Merismos/Algebra/Criterion.lean` | S10: the criterion, `exists_bipartite` | M1, implemented |
| `Merismos/Algebra/Factor.lean` | S11: `kroneckerLeft`, `kroneckerRight` and their commutant laws | M1, implemented |
| `Merismos/Algebra/Conjugation.lean` | R0: `UnitaryMap`, `conjBy`, `conjAlg`, `conjOrderIso`, `commutant_iSup` | M2, implemented |
| `Merismos/Algebra/Complement.lean` | R1: `kronLeftHom`, `kronRightHom`, `kroneckerLeft_sup_kroneckerRight`, `eq_commutant_of_le_of_sup_eq_top` | M2, implemented |
| `Merismos/Algebra/Inner.lean` | N1: `exists_unitaryMap_of_starAlgHom`, `StarAlgEquiv.exists_unitary_conj` | M2, implemented |
| `Merismos/Family/Coordinates.lean` | R0: `tensorMatrix`, `embedAtHom`, `LocalAlgebra` laws, `tensorUnitary`, `Option`/relabel/profile transports | M2, implemented |
| `Merismos/Family/Reconstruction.lean` | R2–R6: grouped laws, `realization_of_isEmpty`, `nonempty_realization`, `Realization.relabel`, `Realization.conj` | M2, implemented |
| `Merismos/Family/TensorStar.lean` | R7: the componentwise star on `⨂[ℂ] i, A i` | M2, implemented |
| `Merismos/Family/Multiplication.lean` | R8: `prodMap`, `mulHom`, `mulEquiv` | M2, implemented |
| `Merismos/Family/Uniqueness.lean` | N2–N7: normalizer, `induced`, uniqueness, gauge kernel, `reconstructionEquiv`, `fiberEquiv`, covariance, `permOp` | M2, implemented |
| `Merismos/Forgetting.lean` | F1, F2 | M2, implemented |
| `Merismos/Bridge/State.lean` | B1: `State`, `comap`, `apply_star`, `densityEquiv`, normalization | M3, implemented |
| `Merismos/Bridge/Coordinates.lean` | B0, B3': `triple`, `Ftri`, role algebras, `roleEquiv`, `Density.conjRect`, `coords` | M3, implemented |
| `Merismos/Bridge/Observation.lean` | B1–B5: restriction, `ObsDatum`, `compareObs`, representatives, `obsDatumEquiv`, `completionEquiv` | M3, implemented |
| `Merismos/Bridge/Independence.lean` | B6–B7: operations in a realization, `exists_change`, independence, `thetaFor`, `recoverFor`, `MarkovFor`, `cmiFor` | M3, implemented |
| `Merismos/Bridge/Closing.lean` | B8: the closing results and channel content | M3, implemented |
| `Merismos/Bridge/Covariance.lean` | B10: ambient covariance and ordered roles | M3, implemented |
| `Merismos/Models/ThreeQubit.lean` | B9: the standard three-qubit family and the Bell calibration | M3, implemented |
| `Merismos/Models/BlockPair.lean` | control 3 (S12) | M1, implemented |
| `Merismos/Models/Pair.lean` | two-factor coordinates `pairCoords`, `induced_pairCoords` | M2, implemented |
| `Merismos/Models/QubitQutrit.lean`, `Models/Cnot.lean`, `Models/Multiplicity.lean`, `Models/Boundary.lean` | controls 1, 2, 4, the boundary instances and the empty-label counterexample | M2, implemented |
| `Merismos/Models/Ghz.lean` | control 5 | M3, implemented |

Preamble for matrix modules: `open Matrix` and
`open scoped Kronecker ComplexOrder`, with `MatrixOrder` and
`Matrix.Norms.L2Operator` only where the CFC or positivity API needs them.

## Resolved risks and boundary conventions

- **Dependent index types in the recursion (resolved at M2).** The recursion
  peels `none` from `Option α` with factors `optionFactors d r.κ`, which
  reduce definitionally at `none` and `some j`; relabelling `I ≃ Option (Fin k)`
  goes through `Realization.relabel`. Instance paths for
  `Π j, optionFactors d r.κ (some j)` and `Π j, r.κ j` differ only up to
  unfolding, so the coordinate equivalence is typed against `r.κ` and the
  transport lemmas are applied by definitional unification rather than `rw`.
- **The tensor star (resolved at M2).** The componentwise star is a global
  `StarRing` instance on `⨂[ℂ] i, A i` for complex star algebras; the pinned
  mathlib has no `Star` instance on `PiTensorProduct`, so none conflicts. A
  future mathlib instance would have to agree on elementary tensors, and
  `eq_star_of_tprod` shows any two such conjugate-linear maps are equal.
- **Operator layer completeness instance.** The adjoint on `E →L[ℂ] E`
  needs `CompleteSpace E`; route S supplies it from finite dimensionality as
  the local instance `Operator.completeSpace`. `CompleteSpace` is a `Prop`,
  so it cannot conflict with the `EuclideanSpace` instance at use sites.
- **Bridge coordinates (resolved at M3).** `triple` and `Ftri` take the
  index types `r.κ 0`, `r.κ 1`, `r.κ 2` and their instances from
  `Realization`. `Realization.mk'`, `conj`, `relabel` and `ofUnitaryMap` are
  reducible, so the factors of a derived realization unfold to the original
  ones when rewriting, and `Density.conjRect` is stated for arbitrary index
  types, so no cast is needed.
- **Scalar slots.** `Nonempty (κ i)` with `card = 1` is allowed everywhere;
  `embedAt` on a one-element factor is the identity map on scalars, and N4's
  kernel includes such slots. `scalarSlots_realization` and
  `tensorUnitary_scalarSlots_not_injective` test this, and
  `emptyLabels_nonunique` records why the uniqueness endpoints assume
  `Nonempty I`.
