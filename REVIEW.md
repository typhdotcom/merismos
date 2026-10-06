State: READY FOR REVIEW
Turn: reviewer
Candidate: c3c99700bd261d98163f8327a799b1e700285bc2

# M3 submitted: observation and recovery on reconstructed parts

This is the M3 candidate for [PROPOSAL.md](PROPOSAL.md) section 8 and
control 5 of section 9, at the revision named above; this file is committed
on top of it. M0–M2 stay accepted as recorded at `b207e33f`. The following
are unchanged:

- `Family.IsComplete` (exactly commutation plus generation), `Realization`,
  the orientation `F a(i) F* = LocalAlgebra`, ordinary trace, scalar slots and
  the `Nonempty I` boundary of uniqueness;
- the dependency pins, manifest, toolchain and `scripts/controls.py`;
- every M1 module, and every M2 statement.

M2 changes are limited to reducibility: `Realization.mk'`, `relabel`, `conj`
(`Family/Reconstruction.lean`) and `Realization.ofUnitaryMap`
(`Family/Uniqueness.lean`) are now `abbrev`, so the factor types of a derived
realization unfold when rewriting. `UnitaryMap.comp_assoc` is added to
`Algebra/Conjugation.lean`. No sibling repository was touched. No
faithfulness, invertibility or normality hypothesis is added anywhere it
is not part of the drawer's statement.

## Route changes

PLAN route B is rewritten as compiled. The endpoints and hypotheses are the
drawers'. Three proof steps differ from the M0 plan:

- **B1/B3 (states and representatives).** `State A` is defined for any
  complex star algebra rather than only for `Alg n`, so the role algebras,
  full matrix algebras and `Matrix n n ℂ` share one notion. Positivity is
  `0 ≤ ω (X* X)` in the complex order. Representatives no longer use three
  separate nondegeneracy arguments. `roleEquiv` makes each role algebra
  `a_AB`, `a_BC`, `a_B` a star-algebra equivalence with a full matrix algebra
  (`r.roleAB X = F_tri* (extC X) F_tri`, etc.). One trace duality on full
  matrix algebras, `State.densityEquiv`, then gives every representative by
  `State.congr`. Hermiticity of the representative comes from polarization
  (`State.apply_star`).
- **B7 (independence).** The two passes (profile matching, then local
  unitaries) are one change of coordinates. `Realization.exists_change`
  combines M2's `matchProfile` and `induced_eq_induced_iff`, and
  `changeMap f u = localEquiv f ∘ localUnitary u` acts on right-associated
  coordinates (`change_Ftri`). `change_obsDatumEquiv` and `change_coords`
  then feed Anamnesis's `conjDatum`/`reindexDatum` and
  `conjLocal`/`reindexLocal` laws in one step.
- **B10 (ambient covariance).** The transported datum `ObsDatum.conj U d`
  precomposes each state with the star-algebra equivalence `conjAlgEquiv`
  (`Y ↦ U* Y U`); states move by the rectangular `Density.conjRect U`.

PLAN's header status, proof-route introduction, route B (labels B0–B10), C7,
obligation map rows for sections 8 and 9, compiled M3 and control-5
signatures, module layout, and the bridge-coordinates risk are updated.
Every row names the actual declarations and the imported Anamnesis
theorems they consume.

## Drawers

### D13 — Construct intrinsic observations and lawful coordinate transport

Status: addressed

**States and restriction** (`Bridge/State.lean`, `Bridge/Observation.lean`).

- `State A` has fields `toFun : A →ₗ[ℂ] ℂ`, `map_one` and
  `nonneg : ∀ X, 0 ≤ toFun (star X * X)`. Supporting lemmas:
  - `State.nonneg'`: real part nonnegative and imaginary part zero;
  - `State.apply_star`: `ω (X*) = conj (ω X)`.
- Restriction is precomposition:
  - `State.comap f` along a star-algebra map;
  - `State.restrict h := comap (StarSubalgebra.inclusion h)`;
  - `State.restrictTo D := comap D.subtype`.
  - Composition laws: `State.restrict_restrict`, `State.restrict_restrictTo`.
- `Family.IsComplete.roleAB_inf_roleBC : a.roleAB ⊓ a.roleBC = a 1` follows
  from M2's `join_inf_join`. Here `a.roleAB = a 0 ⊔ a 1` and
  `a.roleBC = a 1 ⊔ a 2`.
- The datum, comparison and completion:
  - `ObsDatum a` is the Amalgam pullback of the two restrictions to `a 1`.
    Its components are arbitrary states on the two role algebras; no
    completion is assumed.
  - `compareObs a` lifts `ρ ↦ restrictTo (ofDensity ρ)`, where
    `State.ofDensity ρ = X ↦ Tr (ρ X)`. Its components are
    `compareObs_fst` and `compareObs_snd`.
  - `ObsCompletion a d` is the actual fiber `{ρ // compareObs a ρ = d}`.

**Coordinates and transport** (`Bridge/Coordinates.lean`).

- The right-associated coordinates:
  - `triple κ : (∀ i, κ i) ≃ κ 0 × (κ 1 × κ 2)` (`triple_apply`, `triple_symm_mk`);
  - `tensorMatrix_triple : ⨂ M ↦ M 0 ⊗ₖ (M 1 ⊗ₖ M 2)`;
  - `embedAt_zero_triple`, `embedAt_one_triple` (`= extB`), `embedAt_two_triple`.
- The realization coordinates:
  - `Realization.tri = ofEquiv (triple r.κ) ∘ r.F` and `Realization.Ftri`;
  - `Ftri_eq` (the reindex of `F`) and `Ftri_unitary`.
- Role images under conjugation. The checked directions are kept:
  - `conjAlg_tri_B` is the range of `extB`;
  - `conjAlg_tri_BC` is the range of `extA`, from `(a_A)'`;
  - `conjAlg_tri_AB` is the range of `extC`, from `(a_C)'`;
  - `conjAlg_tri_A` and `conjAlg_tri_C` are the remaining images.
- Rectangular density transport:
  - `Density.conjRect F : Density n ≃ Density m` for `F : UnitaryMap m n`.
  - Positivity and trace one are built into the structure.
  - Both round trips hold, since it is an `Equiv`.
  - Laws: `conjRect_val` (`F ρ F*`), `conjRect_symm_val` (`F* σ F`) and `conjRect_comp`.
  - Agreements: `conjRect_ofUnitary` (`= conjDensity`) and `conjRect_ofEquiv`
    (`= reindexDensity`).
  - Entropy invariance: `vonNeumannEntropy_conjRect`.
- `Realization.coords := Density.conjRect r.tri`, with `coords_val`,
  `coords_symm_val` and `vonNeumannEntropy_coords`.

Status examples: `Status.lean`, section `Bridge`, D13 block, including the
earlier coordinate-action examples.

### D14 — Prove the full density-functional and observation-datum correspondence

Status: addressed

**Trace duality on full matrix algebras** (`Bridge/State.lean`).

- `State.densityEquiv : State (Matrix k k ℂ) ≃ Density k`:
  - forward is `State.density`, with `apply_eq_trace_density : ω X = Tr (ρ X)`;
  - inverse is `ofDensity`;
  - uniqueness is `density_eq_of_trace`, through Anamnesis `eq_of_trace_mul_eq`.
- Supporting facts: `densityMatrix_posSemidef`, and `nonempty_of_state`
  (a state on `Matrix k k ℂ` forces `Nonempty k`).

**Local representatives** (`Bridge/Observation.lean`). These hold for every
state, including components of data with no completion.

- `Realization.repAB : State a.roleAB ≃ Density (κ 0 × κ 1)`, and likewise
  `repBC` and `repB`. Each is `State.congr r.roleAB` followed by `densityEquiv`.
- `repAB_trace : ω (r.roleAB X) = Tr (σ X)` for every local `X`;
  `repAB_eq_iff` is uniqueness. The same laws hold for `BC` and `B`.
- `repAB_compareObs` and `repBC_compareObs`: the representatives of a
  restricted global state are `marginalAB (r.coords ρ)` and
  `marginalBC (r.coords ρ)`, i.e. marginals of `F_tri ρ F_tri*`.
- Restriction to `a_B` is the partial trace:
  - `roleAB_one_kronecker` and `roleBC_kronecker_one` (B inside AB and BC);
  - `repB_restrict_AB` and `repB_restrict_BC`;
  - `restrict_eq_iff_overlap`: equality of the restricted functionals is
    exactly `traceLeftDensity σ = traceRightDensity τ`.

**The datum equivalence.**

- `Realization.obsDatumEquiv : ObsDatum a ≃ Datum (κ 0) (κ 1) (κ 2)` is
  `Function.Pullback.congr` on the whole types, so both round trips hold.
- Forward components are the representatives (`obsDatumEquiv_sigma`,
  `obsDatumEquiv_tau`).
- Inverse components are trace functionals (`obsDatumEquiv_symm_fst`,
  `obsDatumEquiv_symm_snd`, `obsDatumEquiv_symm_apply`).

**Normalization** (`Bridge/State.lean`).

- `uniformExtension m σ = (1_m / m) ⊗ σ`.
- `trace_uniformExtension_mul`: the ambient extension reproduces
  `Tr (σ X)` on `1_m ⊗ X`.
- `trace_one_kronecker_density` is the compiled identity-observable check.
  `1_m ⊗ σ` gives `card m` on the identity, so it is not the extension.
- Under `X ↦ 1_m ⊗ X` the unique local density is `σ` itself, per
  `repAB_eq_iff` with `roleAB_one_kronecker`.

Status examples: section `Bridge`, D14 block.

### D15 — Identify the actual comparison and completion fibers

Status: addressed

- `Realization.obsDatumEquiv_compareObs`: for every `ρ`,
  `r.obsDatumEquiv (compareObs a ρ) = Anamnesis.compare (r.coords ρ)`.
- `Realization.completionEquiv d : ObsCompletion a d ≃ Completion (r.obsDatumEquiv d)`
  is Amalgam `fiberLiftCongr` with `r.coords`. Both round trips are those of
  an `Equiv`. Underlying-state laws:
  - `completionEquiv_apply_coe` (`ρ ↦ F_tri ρ F_tri*`);
  - `completionEquiv_symm_apply_coe` (conjugation by `F_tri*`).
- Bell calibration (`Models/ThreeQubit.lean`):
  - `stdTriple` and `stdTriple_isComplete`; `rStd_Ftri = 1`;
  - `bellObs := rStd.obsDatumEquiv.symm Anamnesis.Models.bellDatum` is a
    lawful intrinsic datum. `bellObs_apply` gives its components as trace
    functionals of `bellState`.
  - `bellObs_completion_isEmpty` follows from Anamnesis's
    `bell_completion_isEmpty` through the same `completionEquiv`.

Status examples: section `Bridge`, D15 block.

### D16 — Descend recovery and operational predicates to the embedded family

Status: addressed

**Operations in a realization** (`Bridge/Independence.lean`). These use
Anamnesis's actual `Theta`, `recover`, operational `Markov` and `cmi`:

- `Realization.theta d = F_tri* Θ(d_r) F_tri`;
- `Realization.recover d = r.coords.symm (recover d_r)`;
- `Realization.Markov ρ = Markov (r.coords ρ)`;
- `Realization.cmi ρ = cmi (r.coords ρ)`.

**Independence.**

- `Realization.exists_change r r'` gives `f i : r.κ i ≃ r'.κ i` (M2
  `matchProfile`) and local unitaries `u` (M2 `induced_eq_induced_iff`) with
  `r'.F = P_f (⨂ u) r.F`. The factor index types may differ.
- Coordinate laws under `changeMap f u`:
  - `change_Ftri`;
  - `change_obsDatumEquiv : r'.obsDatumEquiv d = reindexDatum f (conjDatum u (r.obsDatumEquiv d))`;
  - `change_coords`, `change_theta`, `change_recover`, `change_markov_iff`,
    `change_cmi`.
- Imported laws consumed: `Theta_conjDatum`, `Theta_reindexDatum`,
  `recover_conjDatum`, `recover_reindexDatum`, `markov_conjLocal_iff`,
  `markov_reindexLocal_iff`, `cmi_conjLocal`, `cmi_reindexLocal`.
- `Realization.theta_eq`, `recover_eq`, `markov_iff` and `cmi_eq` hold for
  every datum, without normality.

**Family level** (`[Nonempty n]`, `h : a.IsComplete`).

- `thetaFor`, `recoverFor`, `MarkovFor` and `cmiFor` evaluate in
  `Realization.ofComplete h`. Nothing is added to `ObsDatum`.
- Agreement with every realization: `thetaFor_eq`, `recoverFor_eq`
  (coordinates), `recoverFor_val_eq`, `markovFor_iff`, `cmiFor_eq`.
- `markovFor_iff_exists` gives the existential form.
- `MarkovFor` is operational Markovness. It is not defined as normality or
  as vanishing `cmi`.

Status examples: section `Bridge`, D16 block. Among them is the existential
`exists_change`.

### D17 — Transport the closing recovery, Markov, entropy and channel results

Status: addressed. All results are in `Bridge/Closing.lean`, at `[Nonempty n]`
and `h : a.IsComplete`.

- **Recovery and its restrictions.**
  - `recoverFor_val : (recoverFor h d).val = thetaFor h d * (thetaFor h d)ᴴ`.
  - `compareObs_recoverFor_snd`: the supplied BC restriction, always.
  - `compareObs_recoverFor_fst_iff`: the supplied AB restriction exactly
    when `thetaFor h d` is normal.
  - Normality is transported by `isStarNormal_conjTranspose_mul_mul`.
- **Markov and `cmi`.**
  - `cmiFor_nonneg`; `markovFor_iff_cmiFor_eq_zero`.
  - `MarkovCompletionFor h d` with `markovCompletionEquiv`.
  - `markovCompletionFor_nonempty_iff` (normality).
  - The instance `markovCompletionFor_subsingleton` needs no normality.
- **Round trips.** `compareObs_recoverFor` (comparison after recovery, under
  normality) and `recoverFor_compareObs` (recovery after comparison, Markov).
- **The Markov equivalence.**
  - `markovEquivFor : {ρ // MarkovFor h ρ} ≃ {d // IsStarNormal (thetaFor h d)}`.
  - Comparison forward and recovery backward, with
    `markovEquivFor_apply_coe` and `markovEquivFor_symm_apply_coe`.
- **Entropy.** These use Anamnesis `vonNeumannEntropy` of the ambient density:
  - `entropy_gap_for : S(recoverFor h d) - S(ρ) = cmiFor h ρ` for normal `d`
    and every `ρ : ObsCompletion a d`;
  - `entropy_le_recoverFor`;
  - `entropy_eq_recoverFor_iff` (the unique maximum).
- **Channel content.**
  - `recoverFor_eq_channel r d`: in every realization, the coordinates of the
    recovery are `ampliate (κ 0) (petzChannel d_r)` applied to `d_r.sigma`
    (from `recover_eq_channel_apply`).
  - `isChannel_petzChannel_for`: linear CPTP.
  - `petzChannel_for_gamma`: calibration.
  - `petzChannel_for_eq_candidate_of_support`: Anamnesis's support law. No
    faithfulness is assumed.
  - Not claimed: channel equality on other inputs, or linearity of
    `d ↦ recoverFor h d`.

Strong subadditivity and Petz equality are imported (`cmi_nonneg`,
`markov_iff_cmi_eq_zero`, `entropy_gap`), not re-proved.

Status examples: section `Bridge`, D17 block.

### D18 — Prove ambient covariance and the ordered-role transport law

Status: addressed (`Bridge/Covariance.lean`)

- **Ambient transport.** For `U : UnitaryMap n n`, the family, datum and
  state move together:
  - the family: `Family.conj U a = i ↦ U a(i) U*`, with `conjAlg_roleAB` and
    `conjAlg_roleBC`;
  - the datum: `ObsDatum.conj U d`, by `conjAlgEquiv` (`conj_fst_apply`,
    `conj_snd_apply`);
  - the state: `Density.conjRect U ρ`.
- **Covariance laws.**
  - `compareObs_conj` (comparison);
  - `thetaFor_conj` (`U Θ U*`), `recoverFor_conj`, `markovFor_conj` and `cmiFor_conj`;
  - coordinate formulas: `Realization.conj_Ftri : (r.conj U).Ftri = r.Ftri * Uᴴ`,
    `conj_coords` and `conj_obsDatumEquiv`.
- **Ordered roles.** These use M2 `Realization.relabel` and its checked
  `(Equiv.piCongrLeft κ σ).symm`:
  - `permute σ` acts on right-associated coordinates;
  - `permute_apply : (x 0, (x 1, x 2)) ↦ (x (σ 0), (x (σ 1), x (σ 2)))`;
  - `Realization.relabel_Ftri` gives the `reindex (permute σ)` of `Ftri`;
  - `relabel_coords : (r.relabel σ).coords ρ = reindexDensity (permute σ) (r.coords ρ)`;
  - `Family.roles_comp` carries the ordered roles to `a ∘ σ`.
  - No Markov invariance under role permutation is stated. This is distinct
    from D19, where the state is fixed and the family changes.

Status examples: section `Bridge`, D18 block.

### D19 — Close fixed-state control 5 through production recovery and entropy

Status: addressed (`Models/Ghz.lean`). Throughout, `zeroState = |000⟩⟨000|`.

- **The two families.**
  - `ghzG = cnotAC ∘ cnotAB ∘ (hadamardU ⊗ 1)` as a `UnitaryMap`.
  - `ghzFamily = induced (stdCoords3.comp ghzG)`.
  - `ghzFamily_isComplete` and `stdTriple_isComplete`.
  - `ghzG_mulVec : G |000⟩ = ghzVector` (GHZ).
  - `rGhz_coords_zeroState` gives `ghzState` in GHZ coordinates;
    `rStd_coords_zeroState` gives `zeroState` in standard coordinates.
- **Standard family.**
  - `cmi_zeroState`, `cmiFor_std = 0`;
  - `markovFor_std` (operational);
  - `recoverFor_std : recoverFor _ (compareObs stdTriple ρ) = ρ`;
  - `std_markovCompletion`.
- **GHZ family.**
  - `entropy_ghzState = 0` (joint, pure);
  - `ghz_marginal_entropies` (`log 2` for AB, BC and B, by Anamnesis
    `vonNeumannEntropy_diagonalEmbed`);
  - `cmi_ghzState`, `cmiFor_ghz = log 2`;
  - `log_two_pos`, `not_markovFor_ghz`.
- **GHZ recovery.**
  - The Markov completion `ghzMix = diagonalEmbed pGhz`, which is
    `(|000⟩⟨000| + |111⟩⟨111|)/2`, with `compare_ghzMix` and `markov_ghzMix`.
  - `ghzCompletion` and `markovFor_ghzCompletion`.
  - `ghz_markovCompletion`: a Markov completion and normality.
  - `recoverFor_ghz_coords`: GHZ coordinates `ghzMix`.
  - `recoverFor_ghz_ambient`: ambient `halfMix000_100 = (|000⟩⟨000| + |100⟩⟨100|)/2`
    (`conj_ghzG_ghzMix`).
  - `recoverFor_ghz_ne : ≠ zeroState`.

All of these go through `compareObs`, `recoverFor`, `MarkovFor`, `cmiFor`
and Anamnesis's spectral entropy. The exact-arithmetic script is not used
as a proof.

Status examples: section `Ghz`, D19 block.

### D20 — Make the M3 bridge and its verification reviewable

Status: addressed

- **Root imports.** `Merismos.lean` imports `Bridge.{State, Coordinates, Observation, Independence, Closing, Covariance}` and
  `Models.{ThreeQubit, Ghz}`.
- **Status.** `Status.lean` restates the bridge maps, hypotheses,
  independence laws, closing results, Bell calibration and control 5 as
  typed examples (sections `Bridge`, D13–D18, and `Ghz`, D19). The M0–M2
  examples are retained.
- **Axiom audit.** `scripts/Axioms.lean` now has 173 root-import
  `#print axioms` lines: the 94 M2 entries plus 79 M3 entries.
- **Direct imports.** Each new module's imports were pruned to its
  `#min_imports` set, and rechecked on the candidate (`#min_imports` on each of the eight modules reports exactly its imports).
- **Documentation.** PLAN records the compiled route, the route changes,
  exact names and the imported dependencies. README's built status reads
  "M0–M2 are accepted; M3 is implemented and under review."

Verification on the candidate:

| Check | Result |
|---|---|
| `rm -rf .lake/build && nix develop -c lake --rehash --wfail build` | 3146 jobs, no warnings |
| `nix develop -c nu tasks.nu axioms` | 173 declarations, each `[propext, Classical.choice, Quot.sound]` |
| `rg -s -w "sorry\|admit\|axiom\|native_decide\|unsafe\|implemented_by" Merismos Merismos.lean scripts/Axioms.lean` | no matches |
| `nix fmt` | 0 files changed |
| `nix flake check` | all seven checks pass |
| `nu tasks.nu controls` | 61/61 exact checks passed |

`jj diff --from b207e33f --to c3c99700 --stat` touches only the 16 files
listed in this submission: the eight new modules, `Merismos.lean`,
`Status.lean`, `scripts/Axioms.lean`, the three M2 reducibility/`comp_assoc`
edits, PLAN and README.

**Reused evidence.** The dependency pins, `lake-manifest.json`, toolchain
and flake inputs are unchanged since M0, so the accepted fresh-resolution
evidence still applies. `scripts/controls.py` is unchanged. Its 61/61 result
was rerun and is supplementary only.
