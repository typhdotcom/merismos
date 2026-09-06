import Merismos.Family
import Merismos.Recon.Anamnesis
import Merismos.Recon.Mathlib

/-!
# Status manifest

Typed examples mirroring the load-bearing claims of `README.md`. At M0 the built content is the
algebra datum, the completeness predicate, the realization structure, and the reconnaissance
modules; no Merismos theorem is claimed, and this file states none. Every later milestone
extends this manifest so that renaming, weakening or deleting a result breaks the build.

No library module imports this file; only the root `Merismos` aggregator does.
-/

namespace Merismos.Status

open Merismos Matrix

section Datum

variable {n I : Type} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]

/-- An observable algebra is a unital star subalgebra of the ambient matrix algebra. -/
example : Alg n = StarSubalgebra ℂ (Matrix n n ℂ) := rfl

/-- The commutant is the star centralizer of the embedded set. -/
example (D : Alg n) : commutant D = StarSubalgebra.centralizer ℂ (D : Set (Matrix n n ℂ)) :=
  rfl

/-- The center is `D ∩ D'`. -/
example (D : Alg n) : center D = D ⊓ commutant D := rfl

/-- Completeness is exactly pairwise commutation and full generation. -/
example (a : Family I n) :
    a.IsComplete ↔
      (∀ i j, i ≠ j → ∀ X ∈ a i, ∀ Y ∈ a j, X * Y = Y * X) ∧ (⨆ i, a i) = ⊤ :=
  Iff.rfl

/-- Forgetting the labels keeps only the generated algebra. -/
example (a : Family I n) : a.forget = ⨆ i, a i := rfl

/-- A realization supplies factor coordinates and a unitary; membership of each transported
member in the full local factor algebra is an equality of embedded sets. -/
example (a : Family I n) (r : Realization a) (i : I) :
    (fun X => r.F * X * r.Fᴴ) '' (a i : Set (Matrix n n ℂ)) = (LocalAlgebra r.κ i : Set _) :=
  r.local_eq i

example (a : Family I n) (r : Realization a) : r.Fᴴ * r.F = 1 ∧ r.F * r.Fᴴ = 1 :=
  ⟨r.star_mul_self, r.mul_star_self⟩

end Datum

end Merismos.Status
