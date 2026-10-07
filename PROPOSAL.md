# Merismos

*Subsystems from observable algebras*

## Status and purpose

This is the founding proposal for the Lean 4 project `merismos`, namespace
`Merismos`. It specifies work to implement and prove.

Built status: M0–M3 are accepted. Spatial structure, labelled reconstruction,
uniqueness, the forgetting obstruction, the observation and recovery bridge,
all five controls and the boundary cases are proved. M4, the closure and
interpretation audit, is submitted for closure; no contract obligation is
open. `PLAN.md` owns the proof route and the source map from every endpoint
to its declarations, `README.md` describes the built results and answers
the questions of section 13, and root `REVIEW.md` carries the single current
review state.

The central question is:

> Which features of a subsystem decomposition are determined by the declared
> operational data, and what freedom remains compatible with those same data?

The principal result is reconstruction of tensor factors from a complete
labelled family of commuting observable algebras, with the exact ambiguity of
that reconstruction proved. A second result describes the sector and
multiplicity structure determined by a single observable algebra. Explicit
controls show what is lost when the operational datum is weakened. A bridge
to Anamnesis makes its comparison and recovery theory independent of the
coordinate choices in a realization of the same algebra family.

This is a formalization and synthesis of established finite-dimensional
operator algebra. Its value is a checked contract for what the data determine,
including the failures of determination. Do not present the underlying
structure theorems as new discoveries or as a derivation of subjects.

## 1. The stake and the supplied information

Anamnesis fixes a subsystem decomposition and asks what its overlapping
observations determine about a joint state. Merismos fixes the ambient
quantum system and asks what observable structure determines its parts.

The primitive mathematical datum is a labelled family of concrete unital
complex star subalgebras of the ambient operator algebra. The embedding of
each algebra, its label, and its membership as one member of the family are
supplied information. Their pairwise commutation and joint generation are
conditions to test, not a hidden factorization certificate.

Calling these algebras accessible is a declared operational interpretation.
The theorem does not establish which controls an apparatus can implement,
derive the grouping of raw operations into algebras, or identify an observer.
Algebraic closure under linear combinations and products is not itself a
proof that each resulting observable or interaction is directly executable.
No cost model, control protocol, or distinction between primitive and
synthesized operations is inferred from the generated algebra alone.

Keep three levels separate throughout:

1. A complete labelled family can determine a subsystem structure up to
   specified changes of factor coordinates.
2. A single accessible algebra determines sectors and multiplicities, which
   need not specify several independently accessible tensor factors.
3. Forgetting the family and keeping only its generated algebra can erase
   the distinction between different subsystem structures.

In particular, the commutant is defined mathematically. Its operators do not
become accessible merely because they commute with supplied observables.
Likewise, the number and names of labelled parts are inputs. One-dimensional
factors carry only scalar observables; their number cannot be recovered from
an unlabelled set of distinct subalgebras.

## 2. Lineage and accepted dependencies

The local lineage includes these sibling projects:

```text
/home/typh/dev/descent
/home/typh/dev/amalgam
/home/typh/dev/anamnesis
```

They remain separate projects. Preserve their accepted results and completed
review states. Merismos does not reopen their scopes.

Anamnesis is the immediate dependency for the physical bridge. Its accepted
final implementation candidate is
`cee4f48b03d4c0a568c852da13966178b163b5ff`; acceptance and completion are
recorded at `6f3f5e2395e1ae6b95e7033b5d62acf4139b74fe`. Its configured remote
is `ssh://git@git.typh.com:2222/typh/anamnesis.git`. M0 must verify that the
selected revision is available from the package source; a configured remote
does not certify publication of a particular local commit.

Use the accepted implementation candidate as the package baseline and the
acceptance snapshot for its audited documentation. Review verified that the
two revisions have identical Lean sources and package configuration. It inherits
Amalgam at `3c4d560721018ede2f9af7e01e91e95cfb076a1e`, mathlib at
`0df444a360eaa60ab8c11dca51a86af692955474` (v4.33.1), and
`leanprover/lean4:v4.33.1`. Record a reproducible dependency source and revision;
an unversioned sibling path is not the final package contract. Keep one
compatible Lean/mathlib pair across the dependency chain.

Read Anamnesis's README and the following specific interfaces:

| Module | Relevant existing result |
| --- | --- |
| `Anamnesis/State.lean` | Lawful `Density` operators with positivity and unit trace |
| `Anamnesis/Marginal.lean` | Actual partial traces, state marginals, and trace pairings |
| `Anamnesis/Comparison.lean` | `Datum`, `compare`, `Completion`, and `completion_equiv` |
| `Anamnesis/Recovery.lean` | Production `Theta`, `recover`, and the full CPTP `petzChannel` |
| `Anamnesis/Bridge.lean` | Strong subadditivity and operational Markovness equivalent to zero conditional mutual information |
| `Anamnesis/Completion.lean` | Normality criterion, Markov-fiber uniqueness, `markovEquiv`, both round trips, and the entropy gap |
| `Anamnesis/Transport/Unitary.lean` | Local-unitary covariance of comparison, `Theta`, recovery and fibers; entropy, CMI and Markov invariance |
| `Anamnesis/Transport/Reindex.lean` | Corresponding laws for finite index relabelling |
| `Anamnesis/Diagonal/Recovery.lean` | Classical gluing and Shannon calibration through the production quantum definitions |
| `Anamnesis/Models/Bell.lean` | A lawful overlap datum with an empty ordinary completion fiber |
| `Anamnesis/Status.lean` | Model of a typed claim manifest; do not import it into proof modules |

Amalgam's `Function.Pullback.lift`, `fiberLiftEquiv`, and `fiberLiftCongr`
provide comparison and fiber interfaces. The underlying `Function.Pullback`
type is mathlib's. Reuse the actual APIs where consumed. Do not force the
subsystem theorem into an unrelated restriction-system architecture.

Descent supplies conceptual lineage about information lost by observation.
No theorem of Descent is presently required by this contract; add no dependency
merely to preserve a narrative chain.

## 3. Sources and proof obligations

Read the primary arguments, including hypotheses and proof notes:

- Zanardi, Lidar and Lloyd, [*Quantum tensor product structures are
  observable-induced*](https://arxiv.org/abs/quant-ph/0308043v1), particularly
  the algebra convention in note 11, Proposition 1 and note 17. Its
  completeness axiom includes an algebraic tensor-product identification.
  Merismos must derive that identification from the conditions in section 4.
- Zanardi, [*Virtual Quantum Subsystems*](https://arxiv.org/abs/quant-ph/0103030v2),
  particularly the discussion of tensor structures and the representation
  decomposition in equation (2). Distinguish abstract algebra isomorphism,
  concrete representation, and unitary realization.

M0 must map each required claim to its actual proof ingredients. A paper's
assertion that a proof is immediate is not an imported Lean theorem. In
particular, obtaining an algebra isomorphism from Wedderburn–Artin does not
by itself obtain a star-preserving isomorphism or a unitary on the supplied
Hilbert space. Those upgrades, representation multiplicities, and uniqueness
of the implementing coordinates are explicit obligations.

The intended proof chain is finite algebra and linear algebra: invariant
orthogonal complements for star-closed actions, semisimplicity, matrix blocks
over the algebraically closed field, their concrete multiplicity spaces, and
unitary implementation. For the family theorem, centrality and full generation
remove the extra sectors and inaccessible multiplicity. The normalizer theorem
then identifies the residual freedom. M0 must turn this chain into precise
lemma statements and select a justified implementation route. Do not assume
the desired normal form, a matrix-unit system, or a tensor decomposition in
the input structure to avoid proving the chain.

The proof route must account for these intermediate obligations without
using reconstruction or its uniqueness theorem upstream:

1. Obtain orthogonal central sector projections and, inside each sector,
   star-compatible matrix units `e_rs` spanning its algebra, with
   `e_rs* = e_sr`, `e_rs e_tu = delta_st e_ru`, and the diagonal units
   summing to the sector projection. A possible route uses spectral splitting
   of projections and normalized intertwiners between minimal projections.
   If using algebraic Wedderburn instead, prove the upgrade to these star
   relations; arbitrary algebraic matrix units need not satisfy them.
2. Put `L_j = range(e_11)` in sector `j`. Prove that
   `v ⊗ basis_r ↦ e_r1 v` extends to a surjective isometry from
   `L_j ⊗ C^(d_j)` onto that sector. This supplies the multiplicity
   `m_j = dim L_j` and the actual unitary, using the supplied inner product.
   The inverse of the assembled isometry has the orientation required of `V`.
3. For a complete family, a central element of `a(i)` commutes with every
   generator and hence all of `End(H)`. Apply the scalar-center case to
   split off `a(i)`. Show the other members lie in its multiplicity algebra
   and generate that whole algebra before recursing. Terminate on the
   number of labels, including scalar slots.
4. A unitary normalizing each standard factor induces a complex-linear
   star automorphism of each full matrix algebra. Prove each is implemented
   by a local unitary. After removing their tensor product, the residual
   unitary commutes with all of `End(H)` and is a scalar phase, absorbable
   into one local unitary because the label type is nonempty.

Equivalent routes are allowed with an explicit dependency map. Polar
decomposition can unitarize an invertible intertwiner between two proved
star representations: first show `T* T` commutes with the source action,
then use `T (T* T)^(-1/2)`. It does not turn an arbitrary algebra equivalence
into a star equivalence without those hypotheses.

## 4. Objects and exact hypotheses

Let `H` be a finite-dimensional complex Hilbert space with positive dimension.
Let `I` be a nonempty finite label type. One-dimensional factors and the
single-label case are included. A matrix implementation over arbitrary finite
nonempty index types is acceptable, provided its unitary and reindexing laws
establish the stated coordinate independence.

Write `End(H)` for the complex algebra of all linear operators, with adjoint
as star, and `Alg(H)` for its unital complex star subalgebras. All inclusions
and equalities below concern embedded subalgebras of this same ambient algebra.
The symbol `C1` denotes its scalar subalgebra. For a subalgebra `D`, write

```text
D'   = {X in End(H) | for every Y in D, XY = YX}
Z(D) = D ∩ D'
```

All generated algebras and joins are taken in `Alg(H)`; the empty join is
`C1`. The algebra tensor products are over `C`, with componentwise star.
Hilbert tensor products carry the product inner product; in finite dimension
no additional topological completion is needed.

The raw family is `a : I → Alg(H)`. Its completeness and independence predicate
has exactly these mathematical conditions:

```text
for i ≠ j, every X in a(i) commutes with every Y in a(j);
the unital star algebra generated by all a(i) is End(H).
```

It has no field containing factor spaces, factor dimensions, a unitary
realization, factorhood, mutual-commutant identities, multiplication-map
injectivity, or the conclusion of any later theorem.

A realization of `a` consists of positive-dimensional factor spaces `K_i`
and a unitary

```text
F : H ≃ᵤ tensor_i K_i
```

such that, for every label `i`,

```text
F a(i) F* = 1 ⊗ ... ⊗ End(K_i) ⊗ ... ⊗ 1.
```

This is equality with the full factor algebra, not containment in it. `F`
maps ambient vectors to tensor coordinates; the same orientation applies to
all state and observable transport below. Fix an association and ordering
convention for finite tensor products and prove the needed reindexing laws.

Unitaries, dimensions, algebras and labels are separate data. An abstract
statement that each `a(i)` happens to be isomorphic to a matrix algebra does
not realize their simultaneous embeddings on `H`.

## 5. What a single algebra determines

For every `D : Alg(H)`, prove a spatial normal form with a finite nonempty
sector type `J`, positive integers `m_j, d_j`, and a unitary `V` such that

```text
H       ≃ᵤ directSum_j (C^(m_j) ⊗ C^(d_j))
V D V*  =  directSum_j (1_(m_j) ⊗ M_(d_j)(C))
V D' V* =  directSum_j (M_(m_j)(C) ⊗ 1_(d_j)).
```

Here the right-hand algebras act block diagonally, with independent choices
in each block. Their center consists of the independent scalar operators on
the sectors. Prove the double-commutant law `D'' = D` and identify the minimal
central projections as the actual sector projections on `H`.

The multiset of pairs `(m_j, d_j)` must be intrinsic to this embedded algebra:
two such normal forms have a matching of sectors preserving both numbers.
An abstract isomorphism type of `D` alone does not determine the `m_j`; the
representation on the supplied `H` does. No ordering of sectors, preferred
basis within a factor, or preferred unit vector is claimed to be canonical.

Make the sector matching concrete: each normal form must identify its sector
labels with the minimal nonzero central projections of `D`. For the matched
projection `p_j`, prove

```text
dim_C (p_j D p_j) = d_j^2,   rank_H(p_j) = m_j d_j,
dim_C D = sum_j d_j^2,       dim_C H = sum_j m_j d_j.
```

The corner has unit `p_j` and acts on `range(p_j)`; it is not in general a
unital subalgebra of `End(H)` with unit `1`. These equations recover both
positive integers from the embedded sector, including repeated block sizes.

Derive the exact criterion

```text
D ∨ D' = Z(D)',
D ∨ D' = End(H)  ↔  Z(D) = C1.
```

When the criterion holds there is one sector and a bipartite realization of
`D` and `D'`. When it fails, the sector decomposition remains the result;
do not silently replace `H` by a chosen sector. In neither case does the
normal form grant experimental access to `D'` or split a multiplicity space
into further physically distinguished parts.

This normal form is a required theorem, not merely an explanatory diagram.
A classification of all possible extra access structures within every block
is outside the present endpoint.

## 6. Reconstruction and its precise ambiguity

Prove that the predicate in section 4 is necessary and sufficient for a
realization to exist. Its consequences must include:

- Each `a(i)` is a factor: `Z(a(i)) = C1`.
- The commutant of `a(i)` is exactly the algebra generated by the other
  family members. For a single label, that generated algebra is `C1`.
- Multiplication induces an actual star-algebra isomorphism
  `tensor_i a(i) ≃⋆ₐ[C] End(H)` whose action on elementary tensors is
  `tensor_i X_i ↦ product_i X_i`. Both bijectivity and this computation law
  are proved. Independence makes the product order immaterial.
- If `d_i = dim K_i`, then `dim_C a(i) = d_i^2` and
  `dim_C H = product_i d_i`. Thus the dimensions are determined label by label.

For `S ⊆ I`, write `a(S) = join_(i in S) a(i)`. Prove the grouped-factor
laws `a(S)' = a(I ∖ S)`, `a(S) ∩ a(T) = a(S ∩ T)`, and
`a(S) ∨ a(T) = a(S ∪ T)`. These supply the overlap identity used in section 8.
They do not make `S ↦ a(S)` injective when scalar slots are present.

The uniqueness endpoint concerns concrete realizations. After identifying
matching factor dimensions, two unitaries `F, G` induce the same labelled
embedded algebra family exactly when

```text
G = (tensor_i U_i) F
```

for factorwise unitaries `U_i`. Prove both directions, including that every
unitary preserving all the labelled factor algebras has this form. A statement
that two factorizations merely have equal total dimension is insufficient.

The tuple `(U_i)` need not be unique: phases on its entries can cancel in
their tensor product. State the gauge group as the image of the tensor map
from the product of local unitary groups, and prove its kernel is exactly

```text
{(z_i 1_(K_i))_i | abs(z_i) = 1 for all i, product_i z_i = 1}.
```

The image acts freely on realization maps by left composition. The
unquotiented product need not; quotient by this kernel if exporting a
faithful parameterization. This includes one-dimensional factors.

Package the result as an equivalence between tensor presentations modulo
local unitary changes and complete labelled algebra families. At a fixed
positive dimension profile `(d_i)` with product `dim H`, restrict the family
side to those satisfying `dim_C a(i) = d_i^2` for every label. Alternatively,
allow the profile to vary on the presentation side and prove it is determined
by the family. The forward map must be the actual map

```text
F ↦ (i ↦ F* LocalAlgebra(i) F),
```

and the inverse must be supplied by the reconstruction theorem. Prove both
round trips and the induced-algebra computation law. An equivalent fiber
formulation is acceptable if it exhibits the same maps and identifies every
fiber with precisely one local-unitary orbit.

Include covariance under ambient unitary conjugation and label relabelling.
For a fixed dimension profile, prove that permitting permutations of equally
dimensional factor slots adds exactly the corresponding permutation operators
to the local-unitary freedom. Use the image of these operations, so trivial
factors do not create false faithfulness claims. Relabelling a varying profile
must transport that profile too. Forgetting labels here retains the factor
slots and their multiplicities; deleting scalar factors is a further loss of
data. Arbitrary ambient unitaries are not part of the equivalence relation for
a fixed embedded family.

## 7. Forgetting the access structure

Define the coarsening map on actual complete labelled families,

```text
forget(a) = the algebra generated by all a(i).
```

It returns `End(H)` for every such family. Prove with the control in section 9
that even at a fixed nontrivial dimension profile it is not injective. Local
unitary equivalence of tensor presentations does not remove this ambiguity:
that equivalence already leaves the embedded family unchanged.

Also prove the associated symmetry obstruction at profile `(2,2)`. There is
no choice of an embedded two-qubit algebra family from the full algebra alone
that is equivariant under every ambient unitary conjugation. The input full
algebra is fixed by all those conjugations, while no such output family is.
An arbitrary choice of a factorization exists; the obstruction concerns
equivariance and determination from the stated datum. It is not a claim that
Lean cannot choose one noncomputably.

The obstruction must quantify over every complete family at this profile:
for each `a`, some ambient unitary moves it, even modulo label exchange.
Use reconstruction to conjugate control 2's witness to any such `a`.
Moving only the standard family would not rule out an invariant choice
elsewhere. Here forgetting produces an embedded full algebra with its
conjugation action, not a choice of matrix units or a preferred basis.

The normal form of section 5 and these failure results are the contract for
weaker data. Do not claim a classification of all refinements compatible with
arbitrary experimental constraints, Hamiltonians or control costs.

## 8. The physical bridge to Anamnesis

Specialize a complete labelled family to the three ordered roles `A, B, C`.
The overlap role `B` is supplied. Write

```text
a_AB = a_A ∨ a_B,   a_BC = a_B ∨ a_C.
```

Prove `a_AB ∩ a_BC = a_B`. These are embedded algebras in the original ambient
system, before choosing tensor coordinates.

A state on an observable algebra is a complex-linear functional that takes
`1` to `1` and, for every `X`, takes `star X * X` to a complex number with
zero imaginary part and nonnegative real part. Use an existing lawful
interface where suitable. For a global density operator `rho`, its
state is `omega_rho(X) = Tr(rho X)` with ordinary unnormalized matrix trace.
Restriction along an algebra inclusion is the actual observation operation.
In matrix coordinates, use Anamnesis's existing `Density` for global states.

Define the observation datum as the pullback of the two restriction maps
from states on `a_AB` and `a_BC` to states on `a_B`. Define the comparison by
restriction of `omega_rho`, using the commuting restriction square, and the
ordinary completion type as its actual fiber. Do not manufacture observation
functionals by assuming a global completion exists.

For each realization `F : H ≃ᵤ K_A ⊗ (K_B ⊗ K_C)`, prove that states on these
factor algebras have unique density-matrix representatives on `K_A ⊗ K_B`,
`K_B ⊗ K_C`, and `K_B`, respectively. This is not uniqueness of a representative
on the ambient `H`. Cover arbitrary lawful local functionals, including
observation data with no global completion. In particular, for the
representative `rho_AB` of a restricted global state,

```text
Tr(rho · F* (X_AB ⊗ 1_C) F) = Tr(rho_AB · X_AB)
```

for every `X_AB`, and similarly on `BC` and `B`. Identify `rho_AB` and `rho_BC`
with the actual Anamnesis marginals of `F rho F*`. This establishes the
comparison square and an equivalence of the actual completion fibers, with
explicit underlying-state computation laws in both directions.

Export an equivalence of the whole observation datum types, with the two
density representatives as its forward components and trace functionals as
its inverse. Prove both round trips and that agreement of restricted
functionals is equivalent to Anamnesis's overlap equation. As a bridge
calibration, transport `Anamnesis.Models.bellDatum` and
`bell_completion_isEmpty`: the intrinsic datum type must contain this datum
while its ordinary completion fiber is empty. Reuse the existing proof.

The trace normalization must be checked explicitly. For an embedding
`X ↦ 1_m ⊗ X`, a local density `sigma` represents its state by
`X ↦ Tr_d(sigma X)`. An ambient density extending that state is
`(1_m / m) ⊗ sigma`; using `1_m ⊗ sigma` with ambient trace would multiply
the state by `m`.

Let `d_F` denote the resulting `Anamnesis.Datum` for an intrinsic observation
datum `d`. Define, or construct with proved choice independence,

```text
Theta_a(d)   = F* Anamnesis.Theta(d_F) F
recover_a(d) = F* Anamnesis.recover(d_F) F.
```

The second expression transports a lawful density operator. Prove both are
independent of the realization of this same family, for every `d`, without
assuming normality. Use section 6's uniqueness theorem and Anamnesis's actual
local-unitary and reindexing transport laws.

For every datum, require `recover_a(d).val = Theta_a(d) Theta_a(d)*` and
that restriction of `recover_a(d)` to `a_BC` returns the supplied `BC`
state. Its `AB` restriction returns the supplied `AB` state exactly when
`Theta_a(d)` is normal, meaning `Theta_a(d) Theta_a(d)* = Theta_a(d)* Theta_a(d)`. Thus recovery is always a lawful state, but is an
ordinary completion exactly under this criterion. The criterion does not
decide whether some other ordinary completion exists.

Similarly define `MarkovFor a rho` and `cmiFor a rho` through Anamnesis's
existing operational and entropic definitions in a realization. Prove they
are independent of that choice; an existential definition of `MarkovFor`
must be proved equivalent to the statement in every realization. This is
reuse of the existing channel-based predicate, not a replacement definition
of Markovness as normality or an entropy equation.

Transport the closing results through this comparison:

- `cmiFor a rho` is nonnegative and vanishes exactly when `MarkovFor a rho`.
- Markov completions exist exactly when `Theta_a(d)` is normal, and their
  fiber is unconditionally a subsingleton.
- Comparing `recover_a(d)` returns `d` when the criterion holds; reconstructing
  the observations of a `MarkovFor a` state returns that state.
- For a datum passing the criterion and every ordinary completion `rho`,
  `S(recover_a(d)) - S(rho) = cmiFor a rho`. Consequently the reconstructed
  state is the unique entropy maximum in that ordinary fiber.

Package these laws as the actual equivalence
`{rho // MarkovFor a rho} ≃ {d // IsStarNormal (Theta_a(d))}`, with
restriction comparison forward and `recover_a` backward, and prove both
underlying-value computation laws as well as the round trips.

Here `S` is the existing von Neumann entropy of the ambient density operator;
its value is independent of an ambient orthonormal-coordinate choice by
unitary invariance.

Keep the CPTP content visible: in any realization the production operation
is Anamnesis's marginal-calibrated `petzChannel`, and the representative of
`recover_a(d)` equals its ampliation applied to the supplied `AB` state. No
second proof of strong subadditivity or Petz equality is requested. Preserve
all singular-state and support conventions of the imported theorem.

For fixed `d`, `petzChannel(d_F)` is a linear CPTP map from `B` to `BC`.
The rule `d ↦ recover_a(d)` depends on the supplied marginals and is not
itself asserted to be a linear channel on observation data. Agreement of
channel outputs on the supplied `AB` state does not establish equality of
channels on all inputs; only claim the latter with a separate proof.

Prove covariance when an ambient unitary transports both the global state
and the embedded algebra family. Distinguish this from keeping the state
fixed and changing the family, as in control 5. Changing the overlap role
is also a change of the observation question; permutation laws must carry
the ordered role assignment rather than assert arbitrary Markov invariance.

## 9. Exact controls

Every control must eventually be a Lean theorem through the production
definitions. Exact exploratory arithmetic may check the proposed matrices;
it does not establish a channel theorem, an orbit classification or an
operational Markov verdict. No minimal-dimension claim is required.

Alongside the five controls, instantiate the generic theorem at `dim H = 1`,
at a single label, and at a profile containing scalar slots. Check that the
single-label complete family is `End(H)` and that repeated scalar members
are allowed. To check the independence of the two raw hypotheses, the
two-label family `(End(C^2), End(C^2))` generates the full algebra but fails
pairwise commutation. Control 3 gives the converse failure. These are API
boundary checks, not additional classification projects.

### Control 1 — A complete family really reconstructs its factors

On `H = C^2 ⊗ C^3`, take `a_1 = M_2 ⊗ 1_3` and `a_2 = 1_2 ⊗ M_3`.
Prove commutation, full generation, the dimensions `(2,3)`, the identity
realization, and the reconstruction round trip modulo local unitaries.
This calibrates a non-qubit factor. The generic theorem must still cover
arbitrary finite positive dimensions and finite nonempty label sets.

### Control 2 — The full algebra forgets the split

On `C^2 ⊗ C^2`, let `a` be the standard pair and let `C` be controlled-NOT,
`C|a,b> = |a,b xor a>`. Set `b_i = C a_i C*`. Both families are complete,
and both generate `M_4`, but the embedded families differ, even allowing an
exchange of the two labels. Useful exact certificates are

```text
C (X ⊗ 1) C* = X ⊗ X
C (1 ⊗ Z) C* = Z ⊗ Z,
```

where `X,Z` are the Pauli matrices. Prove the necessary non-membership in
the original factor algebras, not merely inequality of two generators.
Use this control and the reconstruction theorem to discharge the
noninjectivity and equivariant-choice obstruction of section 7.

### Control 3 — Commutation can leave central sectors

On `C^2 ⊕ C^2`, take `D = M_2 ⊕ M_2` in its block-diagonal representation.
Its commutant is `D' = C1_2 ⊕ C1_2`. They commute, but their join is the
proper subalgebra `D`, and their common center has two sectors. Recover the
two pairs `(m_j,d_j) = (1,2)` through section 5's normal form.

Let `P = diag(1,1,0,0)` and `Q = 1-P`. Then `P` belongs to `D`, `Q` to
`D'`, and `P ⊗ Q` is a nonzero element of the abstract algebra tensor product
whose multiplication image is zero. This distinguishes commuting access
from a faithful tensor factorization and identifies the failed hypothesis.

### Control 4 — Multiplicity does not supply finer access

On `C^2 ⊗ C^4`, supply only `D = M_2 ⊗ 1_4`. Its center is scalar and its
commutant is `1_2 ⊗ M_4`; the single-algebra normal form has `(m,d) = (4,2)`.
The algebra determines this visible-factor/multiplicity distinction.

Every `1_2 ⊗ V`, with `V` unitary on `C^4`, fixes `D` pointwise. Within the
multiplicity space, use the two distinct two-qubit families from control 2.
They give distinct three-factor refinements with the same supplied `D`.
Prove that equality of the supplied observable algebra persists while these
refinements differ. Neither the finer split nor accessibility of its
operators follows from `D`.

### Control 5 — Markovness depends on the decomposition

Fix the ambient density operator `rho = |000><000|` on `C^8`. Use the
standard tensor-coordinate map `F = 1` and the map

```text
G = CNOT_(A→C) CNOT_(A→B) (Hadamard_A ⊗ 1_B ⊗ 1_C).
```

Let the two embedded families be `a_i = F* LocalAlgebra(i) F` and
`b_i = G* LocalAlgebra(i) G`. Keep the ambient `rho` fixed. Its coordinates
are a product state through `F` and the GHZ state through `G`:

```text
G |000> = (|000> + |111>) / sqrt(2).
```

Prove `MarkovFor a rho` and `not (MarkovFor b rho)`, with
`cmiFor a rho = 0` and `cmiFor b rho = log 2 > 0`. For GHZ coordinates the
joint entropy is zero and each of `AB`, `BC`, and `B` has entropy `log 2`.
Use the actual spectral entropy and the imported operational bridge.

Both observed data admit Markov completions. The GHZ-coordinate datum is
diagonal, and its reconstruction is

```text
(|000><000| + |111><111|) / 2.
```

Prove this through production recovery. Pulling it back by `G*` gives

```text
recover_b(compare_b(rho)) = (|000><000| + |100><100|) / 2,
```

an ambient state different from `rho`, whereas reconstruction for `a`
returns `rho`. Thus a change of embedded family can change the
recovery answer even when the ambient state and full operator algebra stay
fixed. This is compatible with invariance under a simultaneous transport of
state and family.

## 10. Formalization choices and reconnaissance

Read the local instructions and inspect the pinned dependencies before
choosing the concrete representation. Prefer `StarSubalgebra`, actual
unitaries or linear isometries, and existing tensor and matrix interfaces.
Do not use a bare algebra equivalence as if it preserved the Hilbert-space
inner product. Exclude conjugate-linear identifications: the algebras and
coordinate maps here are complex-linear.

The following files exist in the mathlib snapshot inherited from Anamnesis:

```text
Mathlib/Algebra/Star/Subalgebra.lean
Mathlib/Algebra/Star/StarAlgHom.lean
Mathlib/Algebra/Star/UnitaryStarAlgAut.lean
Mathlib/Algebra/Algebra/Subalgebra/Centralizer.lean
Mathlib/Algebra/Central/Matrix.lean
Mathlib/RingTheory/SimpleModule/WedderburnArtin.lean
Mathlib/RingTheory/SimpleModule/IsAlgClosed.lean
Mathlib/LinearAlgebra/TensorProduct/Matrix.lean
Mathlib/LinearAlgebra/PiTensorProduct/Basic.lean
Mathlib/Analysis/InnerProductSpace/TensorProduct.lean
Mathlib/Analysis/InnerProductSpace/Projection/FiniteDimensional.lean
Mathlib/LinearAlgebra/Matrix/Kronecker.lean
Mathlib/LinearAlgebra/UnitaryGroup.lean
```

In particular, `StarSubalgebra.centralizer` and
`Unitary.conjStarAlgAut` supply relevant operations. The declarations
`IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed` and
`IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed` supply algebraic
structure results under their stated hypotheses. They do not discharge the
spatial star-algebra normal form merely by being imported. M0 must inventory
actual declarations, determine which hypotheses can be proved for the chosen
matrix subalgebras, and expose any missing unitary or representation theorem.

Keep generic algebra independent of the physical bridge and the examples.
Suggested module boundaries, to be refined by actual proof use, are:

```text
Algebra / Commutant / SpatialNormalForm
                    |
            Family / Realization / Uniqueness
                    |
             Forgetting / Transport
                    |
         Observation / AnamnesisBridge
                    |
                  Models

Status is imported only by the root Merismos aggregator.
```

The proof library may use finite matrix coordinates throughout, with a
declared translation to finite-dimensional Hilbert spaces. For the physical
bridge use the right-associated order `A × (B × C)` of Anamnesis. Scalar
trace and state normalization must match its ordinary matrix trace. Do not
silently replace it by ambient normalized trace on an embedded factor:
the multiplicity changes that expression.

## 11. Milestones

Each milestone has one closing capability. Give its exact planned signatures
and proof dependencies before implementation; keep unproved signatures in
documentation. The stages serve this contract and do not authorize a broader
operator-algebra library as an end in itself.

### M0 — Establish the contract and proof route

Set up a reproducible Lake package on the accepted baseline and a root Status
manifest importing the verified reconnaissance modules. Produce PLAN with
the source-to-obligation map, actual dependency inventory, definitions of
the algebra datum and realization equivalence, and the chain proving spatial
normal form, reconstruction and the normalizer theorem. Resolve the
algebraic-versus-unitary gap explicitly. Check the control matrices in exact
arithmetic. Create the single REVIEW artifact and submit the precise candidate.
Closure is a building package and a concrete justified plan, not a claim
that the future Merismos theorems have already been proved. Demonstrate
dependency resolution and a fresh root build without unversioned sibling
sources. Pinned dependency caches may be used; prebuilt Merismos artifacts
must not substitute for compiling the candidate. Every missing proof ingredient
in PLAN must have a proposed statement, hypotheses, proof argument and owning
milestone; a declaration search alone does not justify feasibility.

### M1 — Spatial structure of one observable algebra

Implement lawful embedded star algebras and commutants as needed. Prove
section 5's unitary block form, intrinsic sector and multiplicity data,
double commutant, and the scalar-center criterion. Establish the standard
factor algebra laws consumed by reconstruction. Close control 3 through
these definitions. The result must describe the supplied representation,
including multiplicities, rather than only its abstract algebra type.

### M2 — Reconstruct the labelled subsystem structure

Prove the necessary-and-sufficient criterion, the actual multiplication
isomorphism, factor dimensions, mutual commutants, and exact local-unitary
uniqueness. Package the reconstruction equivalence and both round trips.
Prove its ambient and label transport laws, including the specified
permutation freedom. Close controls 1, 2 and 4 and the equivariant-choice
obstruction. The result identifies precisely what is preserved and what is
lost by the coarsening map.

### M3 — Observation and recovery on the reconstructed parts

Build the restriction comparison and prove its identification with Anamnesis's
actual marginal comparison. Establish the density-functional correspondence
needed for that identification, completion-fiber transport, and independence
of `Theta_a`, `recover_a`, `MarkovFor` and `cmiFor` from realization choices.
Transport the normality criterion, Markov uniqueness, round trips, channel
action, and entropy gap. Close the fixed-state control 5. The bridge must
consume the accepted Anamnesis theorems.

### M4 — Closure and interpretation

Audit every obligation and control against compiled declarations and typed
Status examples. Align README, PLAN and the proposal's built status. Explain
the supplied access grouping, exact symmetries, sector and multiplicity
boundaries, and the distinction between changing coordinates and changing
embedded parts. Close the program when no required result remains.

Do not create further milestones because other subsystem-selection principles
exist. A failure of this contract must be made explicit in review rather
than hidden by adding its conclusion as a hypothesis.

## 12. Verification and review discipline

During implementation there is exactly one active coordination artifact,
root `REVIEW.md`. Its control header is:

```text
State: READY FOR WORK | READY FOR REVIEW | RETURNED | COMPLETE
Turn: worker | reviewer | none
Candidate: <exact implementation revision or —>
```

Use one value on each line. A worker supplies the exact candidate and
evidence for every current obligation. The project reviewer inspects the
mathematical objects, hypotheses, proofs, controls and public claims and
owns acceptance. An internal worker review or a chat summary is not a
substitute. Acceptance is unconditional; required corrections must already
be resolved. The reviewer updates built status and either opens the next
necessary objective in REVIEW or marks the declared scope COMPLETE.

PLAN is the durable proof and source record, not a second task inbox. README
describes the project as implemented. `Merismos/Status.lean` mirrors its
load-bearing mathematical claims as typed examples at the stated generality.
Compilation checks those types; correspondence with the prose requires review.

Required gates are the root Lean build, formatter and flake checks, scans for
unfinished proofs and new axioms, and an axiom audit of the closing theorems
and controls through a root import. Audit the spatial normal form, the
reconstruction equivalence and its uniqueness law, the symmetry obstruction,
the physical bridge and all five controls as they become available. Record
exact audited declarations and their transitive axiom dependencies. Standard
Lean axioms `propext`, `Classical.choice` and `Quot.sound` are permitted;
report them accurately. Reject unfinished proof axioms and unproved
mathematical assumptions, including those imported from dependencies.

Check direct project imports against actual uses. State the limits of any
automated identifier scan; it is not an audit of every inferred or mathlib
transitive dependency. Numerical agreement does not certify algebra equality,
surjectivity, a universal symmetry claim or an operational Markov theorem.
Noncomputable constructions may be fully proved; no efficiency or numerical
stability claim follows from an existence theorem or explicit formula.

## 13. Completion and philosophical scope

The declared scope is complete when:

1. A single embedded observable algebra has the proved spatial normal form,
   sector and multiplicity invariants, and exact commutant laws of section 5.
2. Complete labelled families are equivalent to tensor realizations modulo
   precisely the stated local-unitary freedom, with dimensions, actual maps,
   both round trips and permutation conventions proved.
3. The coarsening map has an exact ambiguity witness and the specified
   equivariant-choice obstruction; incomplete access is described without
   granting additional operations or selecting a sector silently.
4. The restriction comparison and its fibers identify with Anamnesis's
   physical comparison, and its criterion, recovery, uniqueness and entropy
   results are independent of realization choices for the same family.
5. All five controls use the production API, and the support, coordinate,
   dependency, axiom and public-claim audits pass.

The consciousness investigation motivates asking what warrants a perspective's
boundary. Merismos specifies what follows from one explicit kind of access
datum. It does not derive that datum from experience, establish that a
subsystem is a subject, or show that one factorization is physically preferred
without the operational information that distinguishes it.

Deriving tensor factors from observable algebras makes the correspondence and
its assumptions explicit. Whether a particular access family is warranted
requires a further account of the apparatus, agent, dynamics or evidence.
That account must not be smuggled into the reconstruction theorem's name.

Approximate commutation, noisy access, infinite-dimensional algebras, gauge
field locality, control costs, dynamics-based selection, classification of
all partial access refinements, and a theory of subjects are new questions.
They do not become automatic debt of the finite exact theorem.

The completed result should let a reader distinguish:

> What parts does this access structure determine? What choices only change
> their coordinates? What changes the parts themselves? What information
> about that distinction is lost when the access structure is forgotten?
