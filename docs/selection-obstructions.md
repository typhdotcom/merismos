# Forgetting and Covariance Obstructions

Complete observable-algebra families determine tensor factors, but neither the generated full algebra `End(H)` nor a single Hermitian Hamiltonian `H` determines a complete family covariantly.

## Forgetting the family

<!-- finding:forgetting_obstruction -->

Forgetting labels collapses every complete family to `End(H)` and fails
injectivity at profile `(2, 2)` (standard vs. CNOT pair); every complete
`(2, 2)` family is moved by some ambient unitary even modulo label exchange,
so no assignment from algebras to `(2, 2)` families is equivariant.

<!-- /finding -->

Every complete family satisfies `a.forget = ⊤` (`End(H)`). In [`Merismos/Models/Cnot.lean`](../Merismos/Models/Cnot.lean) (Control 2), conjugating the standard two-qubit pair `(M₂ ⊗ 1, 1 ⊗ M₂)` by `CNOT` sends `X ⊗ 1 ↦ X ⊗ X` and `1 ⊗ Z ↦ Z ⊗ Z`, producing a second complete `(2, 2)` family that differs from the standard pair even after exchanging labels.

In [`Merismos/Forgetting.lean`](../Merismos/Forgetting.lean), [`forget_not_injective`](../Merismos/Forgetting.lean#L34-L35 "lean:Merismos.forget_not_injective") records non-injectivity at profile `(2, 2)`, [`exists_unitary_moves`](../Merismos/Forgetting.lean#L70-L72 "lean:Merismos.exists_unitary_moves") transports CNOT to show every complete `(2, 2)` family is moved by some ambient unitary even modulo label exchange, and [`no_equivariant_choice`](../Merismos/Forgetting.lean#L82-L85 "lean:Merismos.no_equivariant_choice") concludes that no assignment `Alg n → Family (Fin 2) n` producing a complete `(2, 2)` family at `⊤` is equivariant modulo label exchange.

## Covariance obstruction for one Hamiltonian and tuples

<!-- finding:hamiltonian_selection_obstruction -->

For any Hermitian `H` and any complete family with two distinct labels of
dimension at least two, some unitary commuting with `H` moves the family even
modulo relabelling, ruling out any covariant rule reading parts from one
Hamiltonian (sharp when all other factors are scalar); for a tuple of
Hamiltonians, a covariant rule exists iff every unitary in the joint commutant
fixes the family.

<!-- /finding -->

In [`Merismos/Selection/Hamiltonian.lean`](../Merismos/Selection/Hamiltonian.lean), for any Hermitian `H : Matrix n n ℂ` and any complete family `a` with two distinct labels of factor dimension at least two:

- [`exists_commute_moves`](../Merismos/Selection/Hamiltonian.lean#L181-L184 "lean:Merismos.exists_commute_moves") constructs an explicit unitary `U` commuting with `H`—multiplying one eigenvector of `H` by a phase `ω` with `ω^{|Perm I|} ≠ 1`—that moves `a` even modulo relabelling. If `U` permuted the members of `a`, its `|Perm I|`-th power would be a local tensor unitary `⨂ᵢ uᵢ`, contradicting [`tensorUnitary_ne_one_add_vecMulVec`](../Merismos/Family/RankOne.lean#L140-L142 "lean:Merismos.tensorUnitary_ne_one_add_vecMulVec") (no tensor product of local unitaries with two nontrivial factors equals `1` plus a nonzero rank-one matrix).
- [`not_covariant`](../Merismos/Selection/Hamiltonian.lean#L199-L203 "lean:Merismos.not_covariant") deduces that no rule reading labelled families off matrices can be covariant modulo relabelling at `H` (formalizing Stoica's Theorem 1 / Soulas–Franzmann–Di Biagio Proposition 2.10).
- [`conjAlg_eq_of_eq_bot`](../Merismos/Selection/Hamiltonian.lean#L216-L217 "lean:Merismos.conjAlg_eq_of_eq_bot") shows the two-nontrivial-factors hypothesis is sharp: a complete family whose other members are all `ℂ1` is fixed by every unitary.

In [`Merismos/Selection/Family.lean`](../Merismos/Selection/Family.lean), [`exists_covariant_rule_iff`](../Merismos/Selection/Family.lean#L79-L83 "lean:Merismos.exists_covariant_rule_iff") characterizes tuples `Hs` of matrices: a covariant rule taking value `a` at `Hs` exists if and only if every unitary commuting with all `Hⱼ` fixes `a` (so when the joint commutant is `ℂ1`, every family qualifies and covariance neither forbids nor selects a split).

The one-Hamiltonian obstruction is independently verified through [`Headline.no_covariant_hamiltonian_selection`](../comparator/Solution.lean#L90-L97 "lean:Headline.no_covariant_hamiltonian_selection").
