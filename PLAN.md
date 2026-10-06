# Merismos proof plan

This is the proof record for [PROPOSAL.md](PROPOSAL.md): pinned revisions,
conventions, the dependency inventory against the pinned mathlib, Amalgam and
Anamnesis, the source-to-obligation map, the proof route for the spatial normal
form, reconstruction and the normalizer theorem, the planned signatures, and
the exact control calculations. PROPOSAL.md owns the contract, README.md
describes the built results, and `REVIEW.md` carries the coordination state.

Built status at this revision: M0 and M1 accepted, M2 implemented and under
review. The compiled content is the algebra datum, the completeness
predicate, the realization structure (`Merismos/Family.lean`), the spatial
structure of one algebra (`Merismos/Algebra/`), reconstruction, the
multiplication isomorphism, uniqueness and the reconstruction equivalence
(`Merismos/Family/`), the forgetting obstruction (`Merismos/Forgetting.lean`),
controls 1–4 and the boundary cases (`Merismos/Models/`), two reconnaissance
modules, and the Status manifest. Routes S, R, N and F below describe the
compiled proofs. Every lemma named under route B is an M3 obligation, not a
result.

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

A state on an observable algebra `A : Alg n` is `ω : A →ₗ[ℂ] ℂ` with `ω 1 = 1`
and `ω (star X * X)` real and nonnegative. Restriction along `A ≤ B` is
precomposition with `StarSubalgebra.inclusion`. The global state of a density
`ρ` is `X ↦ (ρ * X).trace` with ordinary trace on `Matrix n n ℂ`. Every
density-representative statement is on the factor coordinates `κ 0 × κ 1`
etc. of a realization, with ordinary trace there; an ambient density
extending a local state `σ` is `(1/m) 1ₘ ⊗ σ`, never `1ₘ ⊗ σ`. This is
Anamnesis's convention and route B never renormalizes.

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
| `Matrix.instContinuousFunctionalCalculus` §, `cfc_polynomial` ✓ | `Analysis/Matrix/HermitianFunctionalCalculus.lean:97`, `Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Unital.lean:592` | the Hermitian CFC on matrices; `cfc (fun x => q.eval x) a = aeval a q` for `q : ℝ[X]`; the spectral mechanism of the M0 plan; not used by the compiled route S |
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
| `Equiv.piCongrLeft` ✓, `piCongrLeft_symm_apply` ✓ | `Logic/Equiv/Basic.lean:847,859` | `piCongrLeft P e : (∀ a, P (e a)) ≃ ∀ b, P b` for `e : α ≃ β`; `(piCongrLeft P e).symm g a = g (e a)`; relabelling uses the `symm`, `x ↦ fun i' => x (σ i')` (C8, N6, N7, B10b) |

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

Section numbers refer to PROPOSAL.md. The fourth column names the lemma group
under [Proof route](#proof-route); the last gives the API status and owning
milestone.

| § | Obligation | Planned declaration(s) | Route | Status, owner |
| --- | --- | --- | --- | --- |
| 4 | datum, commutant, center, completeness, realization | `Alg`, `commutant`, `center`, `Family.IsComplete`, `Realization` | — | implemented, M0 |
| 4 | reindexing and unitary laws of product coordinates | `UnitaryMap`, `conjAlg`, `tensorMatrix`, `embedAtHom`, `tensorUnitary`, `optionSplit`, `embedAt_relabel`, `embedAt_congr`; `triple` | R0; B0 | PROVED, M2 (B0 at M3) |
| 5 | spatial normal form with sectors and unitary `V` | `spatialNormalForm` | S1–S7 | PROVED, M1 |
| 5 | `D'' = D` | `commutant_commutant` | S4 | PROVED, M1 |
| 5 | the sectors are exactly the minimal central projections | `SpatialNormalForm.exists_sector_eq`, `sectorEquiv` | S8 | PROVED, M1 |
| 5 | intrinsic `(mⱼ, dⱼ)` through corner dimension and rank, and their matching | `finrank_corner`, `rank_sector`, `finrank_eq_sum`, `card_eq_sum`, `exists_matching`, `pairs_eq` | S9 | PROVED, M1 |
| 5 | `D ∨ D' = Z(D)'` and `D ∨ D' = ⊤ ↔ Z(D) = ⊥`, one-sector bipartite form | `sup_commutant_eq_centralizer_center`, `sup_commutant_eq_top_iff`, `exists_bipartite` | S10 | PROVED, M1 |
| 5, 6 | bipartite factor and commutant laws on `L × K` | `commutant_kroneckerLeft`, `commutant_kroneckerRight`, `center_kroneckerLeft` | S11 | PROVED, M1 |
| 9 | control 3 | `Models.blockPair_normalForm`, `blockPair_tensor_kernel` and the dimension laws | S12 | PROVED, M1 |
| 6 | completeness ⇒ realization, including the empty-label base case | `nonempty_realization`, `isComplete_iff_nonempty_realization`, `realization_of_isEmpty`, `Realization.ofComplete` | R1–R5 | PROVED, M2 |
| 6 | realization ⇒ completeness | `Realization.isComplete` | R0, R6 | PROVED, M2 |
| 6 | factors, mutual commutants, dimension laws | `IsComplete.center_eq_bot`, `IsComplete.commutant_eq`, `Realization.finrank_member`, `Realization.card_eq_prod` | R2, R6 | PROVED, M2 |
| 6 | componentwise tensor star on `⨂ᵢ a(i)` | `StarRing`, `StarModule` instances, `star_tprod`, `eq_star_of_tprod` | R7 | PROVED, M2 |
| 6 | multiplication star-isomorphism with elementary-tensor law | `mulEquiv`, `mulEquiv_tprod`, `mulEquiv_star` | R8 | PROVED, M2 |
| 6 | grouped-factor laws | `IsComplete.commutant_join`, `IsComplete.join_inf_join`, `join_sup_join` | R1, R2 | PROVED, M2 |
| 6 | local-unitary uniqueness both directions and the normalizer, `Nonempty I` | `induced_eq_induced_iff`, `conjAlg_localAlgebra_iff`, `emptyLabels_nonunique` | N1–N3 | PROVED, M2 |
| 6 | gauge kernel and free action | `tensorUnitary_eq_one_iff`, `localUnitaries_free` | N4 | PROVED, M2 |
| 6 | reconstruction equivalence, both round trips, fibers, `Nonempty I` | `reconstructionEquiv`, `induced_reconstruct`, `fiberEquiv`, `coe_induced` | N5 | PROVED, M2 |
| 6 | ambient and label covariance, permutation freedom | `induced_comp_symm`, `Realization.conj`, `Realization.relabel`, `induced_relabelMap`, `exists_perm_iff`, `permutes_localAlgebra_iff` | N6, N7 | PROVED, M2 |
| 7 | `forget` returns `⊤`; not injective at profile `(2,2)` | `IsComplete.forget_eq_top`, `forget_not_injective` | F1 | PROVED, M2 |
| 7 | equivariant-choice obstruction | `exists_unitary_moves`, `no_equivariant_choice` | F2 | PROVED, M2 |
| 8 | states, restriction, observation datum, comparison | `State`, `restrict`, `ObsDatum`, `compareObs` | B1–B2 | LOCAL, M3 |
| 8 | rectangular density transport | `Density.conjRect` and its laws | B3' | LOCAL, M3 |
| 8 | unique density representatives, marginal identification | `State.density`, `density_restrict_eq_marginal` | B3–B4 | LOCAL, M3 |
| 8 | datum equivalence, fiber equivalence, Bell calibration | `obsDatumEquiv`, `completionEquiv`, `bell_obs` | B5, B9 | LOCAL, M3 |
| 8 | `Theta_a`, `recover_a`, `MarkovFor`, `cmiFor` and their independence | `thetaFor`, `recoverFor`, `MarkovFor`, `cmiFor`, `*_eq`, `*_iff` | B6–B7 | LOCAL-HEAVY, M3 |
| 8 | transported closing results, channel content | `markovEquivFor`, `entropy_gap_for`, `recoverFor_eq_channel` | B8 | LOCAL, M3 |
| 8 | ambient covariance and role permutation as distinct laws | `*_conj`, `coords_reindex` | B10 | LOCAL, M3 |
| 9 | controls 1–5 and the boundary instances | `Models/*` | see [Exact control calculations](#exact-control-calculations) | PROVED: M1 (control 3), M2 (1, 2, 4, boundary); M3 (5) |
| 12 | Status manifest, axiom audit | `Merismos/Status.lean`, `REVIEW.md` | — | M0 started, every milestone |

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

Routes S (M1), R, N and F (M2) are compiled. Every lemma in route B is a
planned statement with hypotheses, a proof argument, its dependencies, its
API status, and its owning milestone. Lemma labels are referenced from the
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
with the minimal nonzero central projections.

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

**B0 — Three-label coordinates.** `triple κ : (Π i : Fin 3, κ i) ≃ κ 0 × (κ 1 × κ 2)`
of C4, with `triple κ x = (x 0, (x 1, x 2))`; for `r : Realization a`,
`r.Ftri := Matrix.reindex (triple r.κ) (Equiv.refl n) r.F`, which satisfies
`r.Ftriᴴ * r.Ftri = 1` and `r.Ftri * r.Ftriᴴ = 1`. Transport of `embedAt` to
Anamnesis's `extA`, `extB`, `extC` (`Extension.lean`) and of `tensorUnitary`
to `localUnitary U V W`: `reindex (triple κ) (triple κ) (tensorUnitary u) = localUnitary (u 0) (u 1) (u 2)`.
The index types `r.κ 0`, `r.κ 1`, `r.κ 2` carry the instances of
`Realization` directly, so `Density (r.κ 0 × r.κ 1)` etc. typecheck without
casts. LOCAL.

**B1 — States and restriction.** `State A` for `A : Alg n` as in C7;
`restrict (h : A ≤ B) : State B → State A`; `State.ofDensity ρ : State ⊤`
and its restrictions; restriction is functorial and commutes: the square
`a_AB ≥ a_B ≤ a_BC` gives
`restrict (a_B ≤ a_AB) ∘ restrict (a_AB ≤ ⊤) = restrict (a_B ≤ a_BC) ∘ restrict (a_BC ≤ ⊤)`.
`a_AB ⊓ a_BC = a_B` is R2's grouped law `IsComplete.join_inf_join` for `S = {A, B}`, `T = {B, C}`. LOCAL.

**B2 — Observation datum and comparison.** `ObsDatum a := Function.Pullback (restrict : State a_AB → State a_B) (restrict : State a_BC → State a_B)`
and `compareObs a := Function.Pullback.lift (restrict ∘ ofDensity) (restrict ∘ ofDensity) (B1 square)`;
`ObsCompletion a d := {ρ // compareObs a ρ = d}` with `fiberLiftEquiv`. LOCAL,
Amalgam AVAILABLE.

**B3' — Rectangular density transport.** For index types `ι κ` and
`F : Matrix κ ι ℂ` with `Fᴴ * F = 1` and `F * Fᴴ = 1`, define
`Density.conjRect F : Density ι ≃ Density κ`, `ρ ↦ ⟨F * ρ.val * Fᴴ, _, _⟩`
with inverse `Fᴴ`. Positivity is `Matrix.PosSemidef.mul_mul_conjTranspose_same`
(rectangular `B = F`); unit trace is `trace_mul_comm` with `Fᴴ F = 1`; the
two inverse laws use `Fᴴ F = 1` and `F Fᴴ = 1`; the underlying-matrix law is
`(conjRect F ρ).val = F * ρ.val * Fᴴ`. For square `F ∈ unitaryGroup ι ℂ` it
agrees with Anamnesis's `conjDensity`, and for `F = reindex e (refl) 1` with
`e : ι ≃ κ` it agrees with `reindexDensity e`; both agreements are proved as
lemmas so that the imported transport theorems (stated for square unitaries
and for within-role index equivalences) apply after these identifications.
The coordinates of an ambient state in a realization are
`coords r ρ := Density.conjRect r.Ftri ρ : Density (r.κ 0 × (r.κ 1 × r.κ 2))`.
Dependencies: `mul_mul_conjTranspose_same` ✓, `conjDensity_val` ✓,
`reindexDensity_val` ✓. LOCAL.

**B3 — Density representatives.** For a realization `r` and a state `ω` on
`a_AB`, there is a unique `Density (r.κ 0 × r.κ 1)` with
`ω (r.Ftriᴴ * extC X * r.Ftri) = (ρ_AB * X).trace` for all
`X : Matrix (r.κ 0 × r.κ 1) (r.κ 0 × r.κ 1) ℂ`. Here Anamnesis's
`extC X = Matrix.reindex (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C) (X ⊗ₖ 1)` ✓
carries `X ⊗ₖ 1` from `(A × B) × C` to `A × (B × C)`, the associator pointing
from source to target. Likewise for `BC` with `extA Y` and for `B` with
`extB Z`, both reindex-free. Proof: the trace pairing on
`Matrix k k ℂ` is nondegenerate, so every linear functional is
`X ↦ (ρ X).trace` for a unique `ρ`; `ω 1 = 1` gives unit trace; positivity of
`ω` on `X* X` gives `ρ` positive semidefinite by testing on rank-one
`X = v w*`; the identification of `a_AB` with `M_{κ0×κ1} ⊗ 1` in
right-associated coordinates is `Realization.conjAlg_eq` (R0) with B0. Covers arbitrary lawful local
functionals with no global completion. LOCAL.

**B4 — Marginal identification.** For `ρ` global, the representative of the
restriction of `ofDensity ρ` to `a_AB` is `marginalAB (coords r ρ)`, by
`trace_traceRight_mul` and its `traceC` form; similarly `BC` and `B`. The
partial traces are those of Anamnesis on `r.κ 0 × (r.κ 1 × r.κ 2)`. LOCAL,
Anamnesis AVAILABLE for the trace laws.

**B5 — Datum and fiber equivalences.** `obsDatumEquiv r : ObsDatum a ≃ Anamnesis.Datum (r.κ 0) (r.κ 1) (r.κ 2)`
with the two representatives forward and trace functionals back; agreement of
restricted functionals is the overlap equation (B3 uniqueness). The
comparison square commutes (B4), so
`completionEquiv r d : ObsCompletion a d ≃ Completion (obsDatumEquiv r d)`
by `fiberLiftCongr` with `eG := Density.conjRect r.Ftri`, and the
underlying-state law `ρ ↦ coords r ρ` is `fiberLiftCongr_apply_coe`. LOCAL.

**B6 — Transported operations.** With `d_r := obsDatumEquiv r d`:
`thetaFor r d := r.Ftriᴴ * Theta d_r * r.Ftri : Matrix n n ℂ`,
`recoverFor r d := (Density.conjRect r.Ftri).symm (recover d_r) : Density n`,
`MarkovFor r ρ := Markov (coords r ρ)`, `cmiFor r ρ := cmi (coords r ρ)`.
All four are well typed: `Theta d_r` and `recover d_r` live on
`r.κ 0 × (r.κ 1 × r.κ 2)`, and `r.Ftri` maps `n` to exactly that index type.
LOCAL.

**B7 — Independence of the realization.** For two realizations `r, r'` of
the same family with matched profiles (index equivalences `e i : r.κ i ≃ r'.κ i`),
N4 gives `u` with `r'.F = tensorUnitary u * Matrix.reindex (Equiv.piCongrRight e) (Equiv.refl n) r.F` ✓
(`Nonempty (Fin 3)` holds), hence by B0 and
`triple r'.κ (Equiv.piCongrRight e x) = localEquiv (e 0) (e 1) (e 2) (triple r.κ x)` ✓
`r'.Ftri = localUnitary (u 0) (u 1) (u 2) * reindex (localEquiv (e 0) (e 1) (e 2)) (refl) r.Ftri`,
so `coords r' ρ = conjLocal (u 0) (u 1) (u 2) (reindexLocal (e 0) (e 1) (e 2) (coords r ρ))`
by the agreement lemmas of B3'. Then `Theta_conjDatum`, `Theta_reindexDatum`,
`recover_conjDatum`, `recover_reindexDatum`, `markov_conjLocal_iff`,
`markov_reindexLocal_iff`, `cmi_conjLocal`, `cmi_reindexLocal` give
`thetaFor r' d = thetaFor r d`, `recoverFor r' d = recoverFor r d`,
`MarkovFor r' ρ ↔ MarkovFor r ρ`, `cmiFor r' ρ = cmiFor r ρ`, for every `d`
and without normality; e.g. `thetaFor r' d` expands to
`r.Ftriᴴ * (reindex …)ᴴ * (localUnitary …)ᴴ * (localUnitary …) * (reindex …) * Theta d_r * (…)ᴴ * r.Ftri`
and the unitaries cancel to `thetaFor r d`. Hence the definitions descend to
the family: `thetaFor a h := thetaFor (Realization.ofComplete h)`, etc., with
the choice-independence lemmas `thetaFor_eq`, `recoverFor_eq`,
`markovFor_iff`, `cmiFor_eq` valid for every realization. The existential
form of `MarkovFor a h` is equivalent to the statement in every realization
by the same laws. Dependencies: N4, B0, B3', the eight Anamnesis transport
laws ✓. LOCAL.

**B8 — Transported closing results.** `recoverFor a h d` has
`val = thetaFor a h d * (thetaFor a h d)ᴴ` (from `recover_val` and
`conjRect` laws) and the supplied `BC` restriction (`marginalBC_recover`
through B4); its `AB` restriction is the supplied one iff
`IsStarNormal (thetaFor a h d)` (`marginalAB_recover_iff_isStarNormal` and
`isStarNormal_conj_iff` transported through the rectangular unitary, which
is a local lemma of the same shape); Markov completions exist iff that
criterion holds and form a subsingleton; `compareObs a (recoverFor a h d) = d`
under the criterion and `recoverFor a h (compareObs a ρ) = ρ` for
`MarkovFor a h ρ`; the entropy gap with `S` the von Neumann entropy of the
ambient density (`vonNeumannEntropy_conjDensity` generalized to `conjRect` by
`charpoly` invariance under `F (·) Fᴴ`, a local lemma);
`markovEquivFor a h : {ρ // MarkovFor a h ρ} ≃ {d // IsStarNormal (thetaFor a h d)}`
with both computation laws. Channel content: in any realization the operation
is `petzChannel d_r`, and `(coords r (recoverFor a h d)).val = ampliate (r.κ 0) (petzChannel d_r) d_r.sigma.val`
(`recover_eq_channel_apply`). All LOCAL transports of Anamnesis theorems
through B5–B7.

**B9 — Bell calibration.** For the standard three-qubit family with `F = 1`
(so `Ftri = reindex (triple _) (refl) 1`), `bell_obs : IsEmpty (ObsCompletion a_std ((obsDatumEquiv r_std).symm bellDatum))`
from `bell_completion_isEmpty` and B5. LOCAL.

**B10 — Covariance and role permutation, as distinct laws.**
*B10a, ambient covariance.* For `U ∈ unitaryGroup n ℂ`, the family
`a.conj U := i ↦ U (a i) U*` is complete with realization `r.conj U` whose
matrix is `r.F * U*` (N6), so `(r.conj U).Ftri = r.Ftri * U*` and
`coords (r.conj U) (conjDensity U ρ) = coords r ρ`. Consequently the
operators transform by conjugation and the invariants are invariant:
`thetaFor (a.conj U) _ (d.conj U) = U * thetaFor a h d * U*`,
`recoverFor (a.conj U) _ (d.conj U) = conjDensity U (recoverFor a h d)`,
`MarkovFor (a.conj U) _ (conjDensity U ρ) ↔ MarkovFor a h ρ`,
`cmiFor (a.conj U) _ (conjDensity U ρ) = cmiFor a h ρ`, where `d.conj U` is
the transport of observation data along the restriction isomorphisms induced
by `U`. Keeping `ρ` fixed while changing the family is control 5, and no
invariance is claimed there. *B10b, role permutation.* For `σ : Fin 3 ≃ Fin 3`,
the family `a ∘ σ` carries a different ordered role assignment; its
realization is `r.reindex σ` with factors `fun i => r.κ (σ i)` and matrix
`Matrix.reindex (Equiv.piCongrLeft r.κ σ).symm (Equiv.refl n) r.F` ✓ (N6), and
`coords (r.reindex σ) ρ = reindexDensity (permute σ) (coords r ρ)` where
`permute σ := (triple κ).symm.trans ((Equiv.piCongrLeft κ σ).symm.trans (triple fun i => κ (σ i)))`
has type `κ 0 × (κ 1 × κ 2) ≃ κ (σ 0) × (κ (σ 1) × κ (σ 2))` and action
`(x 0, (x 1, x 2)) ↦ (x (σ 0), (x (σ 1), x (σ 2)))` ✓. Since
`(r.reindex σ).Ftri = reindex (permute σ) (refl) r.Ftri`, `coords_reindex`
is the `reindexDensity_val` law. This is *not* Anamnesis's `reindexLocal`, which
relabels inside each fixed role; the bridge objects for `a ∘ σ` are those of
Anamnesis applied to the permuted datum, and the only law stated is this
transport of the ordered role assignment. Markovness and `cmi` for `a ∘ σ` are
different questions from those for `a`, and no relation between them is
asserted. LOCAL.

## Planned signatures

The M1 and M2 blocks list compiled declarations (restated in
`Merismos/Status.lean`); the M3 blocks are documentation only, and no signature may become an axiom
or acquire a placeholder proof. Ambient variables:

```lean
variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {I : Type} [Fintype I] [DecidableEq I]
variable {κ : I → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [∀ i, Nonempty (κ i)]
```

### Spatial normal form (M1, compiled)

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

### The bridge (M3)

```lean
structure State (A : Alg n) where
  toFun : A →ₗ[ℂ] ℂ
  map_one : toFun 1 = 1
  nonneg : ∀ X : A, 0 ≤ (toFun (star X * X)).re ∧ (toFun (star X * X)).im = 0

def State.restrict {A B : Alg n} (h : A ≤ B) : State B → State A
def State.ofDensity (ρ : Anamnesis.Density n) : State (⊤ : Alg n)
theorem inf_roles {a : Family (Fin 3) n} (r : Realization a) : (a 0 ⊔ a 1) ⊓ (a 1 ⊔ a 2) = a 1
abbrev ObsDatum (a : Family (Fin 3) n) :=
  Function.Pullback (State.restrict (le_AB a) : State (a 0 ⊔ a 1) → State (a 1))
    (State.restrict (le_BC a) : State (a 1 ⊔ a 2) → State (a 1))
def compareObs (a : Family (Fin 3) n) : Anamnesis.Density n → ObsDatum a
abbrev ObsCompletion (a) (d : ObsDatum a) := {ρ // compareObs a ρ = d}

-- B0 and B3'
def triple (κ : Fin 3 → Type) : (∀ i, κ i) ≃ κ 0 × (κ 1 × κ 2)
def Realization.Ftri {a : Family (Fin 3) n} (r : Realization a) :
    Matrix (r.κ 0 × (r.κ 1 × r.κ 2)) n ℂ :=
  Matrix.reindex (triple r.κ) (Equiv.refl n) r.F
theorem Realization.Ftri_unitary (r) : r.Ftriᴴ * r.Ftri = 1 ∧ r.Ftri * r.Ftriᴴ = 1
noncomputable def Density.conjRect {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (F : Matrix κ ι ℂ) (h₁ : Fᴴ * F = 1) (h₂ : F * Fᴴ = 1) :
    Anamnesis.Density ι ≃ Anamnesis.Density κ
theorem Density.conjRect_val (F h₁ h₂) (ρ : Anamnesis.Density ι) :
    (Density.conjRect F h₁ h₂ ρ).val = F * ρ.val * Fᴴ
theorem Density.conjRect_symm_val (F h₁ h₂) (σ : Anamnesis.Density κ) :
    ((Density.conjRect F h₁ h₂).symm σ).val = Fᴴ * σ.val * F
theorem Density.conjRect_eq_conjDensity (U : Matrix.unitaryGroup ι ℂ) (ρ) :
    Density.conjRect (U : Matrix ι ι ℂ) _ _ ρ = Anamnesis.conjDensity U ρ
theorem Density.conjRect_eq_reindexDensity (e : ι ≃ κ) (ρ) :
    Density.conjRect (Matrix.reindex e (Equiv.refl ι) 1) _ _ ρ = Anamnesis.reindexDensity e ρ
noncomputable def coords {a : Family (Fin 3) n} (r : Realization a) :
    Anamnesis.Density n ≃ Anamnesis.Density (r.κ 0 × (r.κ 1 × r.κ 2)) :=
  Density.conjRect r.Ftri r.Ftri_unitary.1 r.Ftri_unitary.2

-- B3–B5
noncomputable def obsDatumEquiv {a} (r : Realization a) :
    ObsDatum a ≃ Anamnesis.Datum (r.κ 0) (r.κ 1) (r.κ 2)
theorem obsDatumEquiv_compare {a} (r : Realization a) (ρ) :
    obsDatumEquiv r (compareObs a ρ) = Anamnesis.compare (coords r ρ)
noncomputable def completionEquiv {a} (r : Realization a) (d : ObsDatum a) :
    ObsCompletion a d ≃ Anamnesis.Completion (obsDatumEquiv r d)
theorem completionEquiv_apply_coe {a} (r : Realization a) (d) (ρ : ObsCompletion a d) :
    (completionEquiv r d ρ).val = coords r ρ.val

-- B6–B8
noncomputable def thetaFor (a : Family (Fin 3) n) (h : a.IsComplete) : ObsDatum a → Matrix n n ℂ
noncomputable def recoverFor (a) (h : a.IsComplete) : ObsDatum a → Anamnesis.Density n
def MarkovFor (a) (h : a.IsComplete) (ρ : Anamnesis.Density n) : Prop
noncomputable def cmiFor (a) (h : a.IsComplete) (ρ : Anamnesis.Density n) : ℝ
theorem thetaFor_eq {a} (h) (r : Realization a) (d) :
    thetaFor a h d = r.Ftriᴴ * Anamnesis.Theta (obsDatumEquiv r d) * r.Ftri
theorem recoverFor_eq {a} (h) (r : Realization a) (d) :
    coords r (recoverFor a h d) = Anamnesis.recover (obsDatumEquiv r d)
theorem markovFor_iff {a} (h) (r : Realization a) (ρ) :
    MarkovFor a h ρ ↔ Anamnesis.Markov (coords r ρ)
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
    (coords r (recoverFor a h d)).val =
      Anamnesis.ampliate (r.κ 0) (Anamnesis.petzChannel (obsDatumEquiv r d)) (obsDatumEquiv r d).sigma.val

-- B10a: ambient covariance (operators conjugate, invariants are invariant)
theorem thetaFor_conj (a) (h) (U : Matrix.unitaryGroup n ℂ) (d) :
    thetaFor (a.conj U) (h.conj U) (d.conj U) = U * thetaFor a h d * star (U : Matrix n n ℂ)
theorem recoverFor_conj (a) (h) (U) (d) :
    recoverFor (a.conj U) (h.conj U) (d.conj U) = Anamnesis.conjDensity U (recoverFor a h d)
theorem markovFor_conj (a) (h) (U) (ρ) :
    MarkovFor (a.conj U) (h.conj U) (Anamnesis.conjDensity U ρ) ↔ MarkovFor a h ρ
theorem cmiFor_conj (a) (h) (U) (ρ) :
    cmiFor (a.conj U) (h.conj U) (Anamnesis.conjDensity U ρ) = cmiFor a h ρ
-- B10b: role permutation transports the ordered assignment; nothing else is claimed
def permute {κ : Fin 3 → Type} (σ : Fin 3 ≃ Fin 3) :
    κ 0 × (κ 1 × κ 2) ≃ κ (σ 0) × (κ (σ 1) × κ (σ 2)) :=
  (triple κ).symm.trans ((Equiv.piCongrLeft κ σ).symm.trans (triple fun i => κ (σ i)))
theorem permute_apply {κ : Fin 3 → Type} (σ : Fin 3 ≃ Fin 3) (x : ∀ i, κ i) :
    permute σ (x 0, (x 1, x 2)) = (x (σ 0), (x (σ 1), x (σ 2)))
theorem coords_reindex {a} (r : Realization a) (σ : Fin 3 ≃ Fin 3) (ρ) :
    coords (r.reindex σ) ρ = Anamnesis.reindexDensity (permute σ) (coords r ρ)
```

`vonNeumannEntropy` on `Density n` is Anamnesis's; its invariance under
`conjRect` is the local lemma of B8.

### Controls (M1–M3)

```lean
-- control 3 (M1, compiled); `P = diag(1,1,0,0)`, `Q = diag(0,0,1,1)`
theorem Models.mem_commutant_blockPair : X ∈ commutant blockPair ↔ ∃ c, pairScalars c = X
theorem Models.mem_center_blockPair : X ∈ center blockPair ↔ ∃ c, pairScalars c = X
theorem Models.blockPair_sup_commutant : blockPair ⊔ commutant blockPair = blockPair
theorem Models.blockPair_ne_top : blockPair ≠ ⊤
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
-- control 5 (M3)
theorem Models.ghz_markovFor_std : MarkovFor stdTriple _ zeroState
theorem Models.ghz_not_markovFor_ghzFamily : ¬ MarkovFor ghzFamily _ zeroState
theorem Models.ghz_cmiFor : cmiFor stdTriple _ zeroState = 0 ∧ cmiFor ghzFamily _ zeroState = Real.log 2
theorem Models.ghz_recoverFor : recoverFor ghzFamily _ (compareObs ghzFamily zeroState) = halfMix000_100
theorem Models.std_recoverFor : recoverFor stdTriple _ (compareObs stdTriple zeroState) = zeroState
-- boundary (M2, compiled)
theorem Models.singleLabel_isComplete_iff (D : Alg n) : Family.IsComplete (fun _ : Unit => D) ↔ D = ⊤
theorem Models.singleLabel_commutant (h : Family.IsComplete (fun _ : Unit => D)) : commutant D = ⊥
theorem Models.doubleFull_generated_not_commuting :
    Family.generated (fun _ : Fin 2 => (⊤ : Alg (Fin 2))) = ⊤ ∧
      ¬ Family.Commuting (fun _ : Fin 2 => (⊤ : Alg (Fin 2)))
theorem Models.scalarSlots_realization :     -- scalarSlots = ![⊤, ⊥, ⊥] on Fin 2
    ∃ r : Realization scalarSlots, ∀ i, Fintype.card (r.κ i) = ![2, 1, 1] i
theorem Models.tensorUnitary_scalarSlots_not_injective :
    ¬ Function.Injective (tensorUnitary (κ := scalarFactors))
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
| `Merismos/Observation.lean` | B1–B2 | M3 |
| `Merismos/Bridge/Coordinates.lean` | B0, B3': `triple`, `Ftri`, `Density.conjRect`, `coords` and the agreement lemmas | M3 |
| `Merismos/Bridge.lean` | B3–B10 | M3 |
| `Merismos/Models/BlockPair.lean` | control 3 (S12) | M1, implemented |
| `Merismos/Models/Pair.lean` | two-factor coordinates `pairCoords`, `induced_pairCoords` | M2, implemented |
| `Merismos/Models/QubitQutrit.lean`, `Models/Cnot.lean`, `Models/Multiplicity.lean`, `Models/Boundary.lean` | controls 1, 2, 4, the boundary instances and the empty-label counterexample | M2, implemented |
| `Merismos/Models/Ghz.lean` | control 5 | M3 |

Preamble for matrix modules: `open Matrix` and
`open scoped Kronecker ComplexOrder`, with `MatrixOrder` and
`Matrix.Norms.L2Operator` only where the CFC or positivity API needs them.

## Risks and open questions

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
- **Bridge coordinates.** `triple` and `Ftri` fix the index types
  `r.κ 0`, `r.κ 1`, `r.κ 2` and their instances from `Realization`; the
  risk is that `Fin 3` literals `0, 1, 2` elaborate to different terms in
  different places. Prototype B0 before B3, and state B3' for arbitrary
  index types so that no cast is needed.
- **Scalar slots.** `Nonempty (κ i)` with `card = 1` is allowed everywhere;
  `embedAt` on a one-element factor is the identity map on scalars, and N4's
  kernel includes such slots. `scalarSlots_realization` and
  `tensorUnitary_scalarSlots_not_injective` test this, and
  `emptyLabels_nonunique` records why the uniqueness endpoints assume
  `Nonempty I`.
