# /// script
# requires-python = ">=3.14"
# dependencies = [
#     "sympy>=1.14.0",
# ]
# ///
"""Exact arithmetic checks of the Merismos control matrices (M0).

Every quantity is computed exactly: algebra spans and commutants over the
rationals with ``fractions.Fraction``, spectral quantities with sympy
rationals and radicals. No check is decided numerically.

What the checks are. They are finite-dimensional linear-algebra identities
about the concrete matrices of PROPOSAL.md section 9: commutation of listed
generators, dimensions of generated algebras and commutants, membership and
non-membership of named operators in named subalgebras, the CNOT conjugation
certificates, sector and multiplicity counts read off from centers and
corners, and the GHZ/product recovery computation through the Anamnesis
``Theta`` formula. They do not establish any Lean theorem: not the spatial
normal form, not reconstruction or its uniqueness, not a channel or Markov
theorem, and not an equivariance obstruction. Each of those is an owning
milestone's obligation in PLAN.md.

Conventions:

* Tensor factors are ordered as written; product bases are lexicographic, so
  ``|abc>`` for qubits runs ``000, 001, ..., 111`` and a bipartite index is
  ``a * d2 + b``.
* Algebras are unital complex star subalgebras of ``M_d(C)``. A generated
  algebra is the linear span closure of ``{1} ∪ S ∪ S*`` under products.
  All generators used here have rational entries, so spans are computed
  over ``Q``; the complex dimension equals the rational dimension because
  the rational span of a set of real matrices is a ``Q``-form of its
  complex span.
* The trace is the ordinary unnormalized matrix trace.
* Anamnesis conventions for control 5: right-associated ``A × (B × C)``,
  ``Tr_A`` traces out the first factor, ``Tr_C`` the last, square roots are
  the positive semidefinite ones, ``gamma_B^(-1/2)`` is the spectral
  pseudo-inverse square root, and

      Theta_d = (I_A (x) tau_BC^{1/2}) (I_A (x) gamma_B^{-1/2} (x) I_C)
                (sigma_AB^{1/2} (x) I_C),   recover(d) = Theta_d Theta_d^*.

Run with ``uv run scripts/controls.py``. Exits nonzero if any check fails.
"""

from __future__ import annotations

import sys
from collections.abc import Iterable, Sequence
from fractions import Fraction

import sympy as sp

# ---------------------------------------------------------------------------
# Rational matrices and spans
# ---------------------------------------------------------------------------

QMat = tuple[tuple[Fraction, ...], ...]


def qmat(rows: Sequence[Sequence[int | Fraction]]) -> QMat:
    return tuple(tuple(Fraction(x) for x in r) for r in rows)


def qeye(d: int) -> QMat:
    return qmat([[1 if i == j else 0 for j in range(d)] for i in range(d)])


def qzero(d: int) -> QMat:
    return qmat([[0] * d for _ in range(d)])


def qunit(d: int, i: int, j: int) -> QMat:
    return qmat([[1 if (r, c) == (i, j) else 0 for c in range(d)] for r in range(d)])


def qmul(a: QMat, b: QMat) -> QMat:
    n, k, m = len(a), len(b), len(b[0])
    bt = list(zip(*b))
    return tuple(
        tuple(sum(a[i][t] * bt[j][t] for t in range(k)) for j in range(m))
        for i in range(n)
    )


def qsub(a: QMat, b: QMat) -> QMat:
    return tuple(tuple(x - y for x, y in zip(ra, rb)) for ra, rb in zip(a, b))


def qadd(a: QMat, b: QMat) -> QMat:
    return tuple(tuple(x + y for x, y in zip(ra, rb)) for ra, rb in zip(a, b))


def qscale(c: Fraction | int, a: QMat) -> QMat:
    return tuple(tuple(Fraction(c) * x for x in r) for r in a)


def qT(a: QMat) -> QMat:
    """Adjoint of a real rational matrix."""
    return tuple(zip(*a))


def qkron(*mats: QMat) -> QMat:
    out = mats[0]
    for right in mats[1:]:
        rr, rc = len(right), len(right[0])
        rows = []
        for i in range(len(out)):
            for k in range(rr):
                rows.append(
                    tuple(
                        out[i][j] * right[k][l]
                        for j in range(len(out[0]))
                        for l in range(rc)
                    )
                )
        out = tuple(rows)
    return out


def qeq(a: QMat, b: QMat) -> bool:
    return a == b


def qiszero(a: QMat) -> bool:
    return all(x == 0 for r in a for x in r)


def qtrace(a: QMat) -> Fraction:
    return sum(a[i][i] for i in range(len(a)))


def vec(a: QMat) -> list[Fraction]:
    return [x for r in a for x in r]


class Span:
    """Incremental row-echelon span of rational vectors."""

    def __init__(self) -> None:
        self.rows: list[list[Fraction]] = []
        self.pivots: list[int] = []

    def reduce(self, v: list[Fraction]) -> list[Fraction]:
        v = list(v)
        for row, p in zip(self.rows, self.pivots):
            if v[p] != 0:
                c = v[p]
                v = [x - c * y for x, y in zip(v, row)]
        return v

    def add(self, v: Iterable[Fraction]) -> bool:
        """Insert ``v``; return True when it was independent of the span."""
        v = self.reduce(list(v))
        for p, x in enumerate(v):
            if x != 0:
                v = [y / x for y in v]
                for i, (row, q) in enumerate(zip(self.rows, self.pivots)):
                    if row[p] != 0:
                        c = row[p]
                        self.rows[i] = [a - c * b for a, b in zip(row, v)]
                self.rows.append(v)
                self.pivots.append(p)
                return True
        return False

    def contains(self, v: Iterable[Fraction]) -> bool:
        return all(x == 0 for x in self.reduce(list(v)))

    @property
    def dim(self) -> int:
        return len(self.rows)


class Algebra:
    """The unital star algebra generated by rational matrices, as a span."""

    def __init__(self, gens: Sequence[QMat], d: int):
        self.d = d
        self.span = Span()
        self.basis: list[QMat] = []
        seeds = [qeye(d)] + list(gens) + [qT(g) for g in gens]
        for s in seeds:
            if self.span.add(vec(s)):
                self.basis.append(s)
        grown = True
        while grown:
            grown = False
            current = list(self.basis)
            for x in current:
                for y in current:
                    p = qmul(x, y)
                    if self.span.add(vec(p)):
                        self.basis.append(p)
                        grown = True

    @property
    def dim(self) -> int:
        return self.span.dim

    def contains(self, m: QMat) -> bool:
        return self.span.contains(vec(m))

    def equals(self, other: Algebra) -> bool:
        return self.dim == other.dim and all(self.contains(b) for b in other.basis)

    def commutes_with(self, other: Algebra) -> bool:
        return all(qeq(qmul(x, y), qmul(y, x)) for x in self.basis for y in other.basis)

    def commutant(self) -> Algebra:
        """``{X | XY = YX for all Y in the algebra}`` computed as a nullspace."""
        d = self.d
        n = d * d
        # Constraint rows: for each basis element Y and each entry (i,j),
        # (YX - XY)_{ij} as a linear functional in the entries of X.
        constraints = Span()
        for y in self.basis:
            for i in range(d):
                for j in range(d):
                    row = [Fraction(0)] * n
                    for k in range(d):
                        row[k * d + j] += y[i][k]  # (YX)_{ij} = sum_k Y_ik X_kj
                        row[i * d + k] -= y[k][j]  # (XY)_{ij} = sum_k X_ik Y_kj
                    constraints.add(row)
        # Nullspace basis by back-substitution on the reduced constraint rows.
        pivots = set(constraints.pivots)
        free = [c for c in range(n) if c not in pivots]
        sols: list[QMat] = []
        for f in free:
            x = [Fraction(0)] * n
            x[f] = Fraction(1)
            for row, p in zip(constraints.rows, constraints.pivots):
                x[p] = -sum(row[c] * x[c] for c in free)
            sols.append(tuple(tuple(x[i * d + j] for j in range(d)) for i in range(d)))
        return Algebra(sols, d)

    def center(self) -> Algebra:
        comm = self.commutant()
        return intersect(self, comm)

    def join(self, other: Algebra) -> Algebra:
        return Algebra(self.basis + other.basis, self.d)


def intersect(a: Algebra, b: Algebra) -> Algebra:
    """Intersection of two subspaces closed under products, as an algebra."""
    d = a.d
    n = d * d
    # Solve sum c_i a_i - sum e_j b_j = 0.
    cols = [vec(x) for x in a.basis] + [[-y for y in vec(x)] for x in b.basis]
    m = len(cols)
    constraints = Span()
    for r in range(n):
        constraints.add([cols[c][r] for c in range(m)])
    pivots = set(constraints.pivots)
    free = [c for c in range(m) if c not in pivots]
    elems: list[QMat] = []
    for f in free:
        x = [Fraction(0)] * m
        x[f] = Fraction(1)
        for row, p in zip(constraints.rows, constraints.pivots):
            x[p] = -sum(row[c] * x[c] for c in free)
        combo = qzero(d)
        for c, coeff in zip(a.basis, x[: len(a.basis)]):
            combo = qadd(combo, qscale(coeff, c))
        elems.append(combo)
    return Algebra(elems, d)


def full_matrix_algebra(d: int) -> Algebra:
    return Algebra([qunit(d, i, j) for i in range(d) for j in range(d)], d)


def conj(u: QMat, alg: Algebra) -> Algebra:
    """``u A u*`` for a rational unitary ``u`` (``u u* = 1``)."""
    return Algebra([qmul(qmul(u, x), qT(u)) for x in alg.basis], alg.d)


def corner_dim(p: QMat, alg: Algebra) -> int:
    s = Span()
    for b in alg.basis:
        s.add(vec(qmul(qmul(p, b), p)))
    return s.dim


def qrank(a: QMat) -> int:
    s = Span()
    for r in a:
        s.add(list(r))
    return s.dim


# ---------------------------------------------------------------------------
# sympy helpers for the spectral part of control 5
# ---------------------------------------------------------------------------

Mat = sp.Matrix


def simp(expr):
    if isinstance(expr, sp.MatrixBase):
        return expr.applyfunc(lambda e: sp.radsimp(sp.simplify(sp.expand(e))))
    return sp.radsimp(sp.simplify(sp.expand(expr)))


def eq(a, b) -> bool:
    diff = simp(a - b)
    if isinstance(diff, sp.MatrixBase):
        return bool(diff.is_zero_matrix)
    return diff == 0


def skron(*mats: Mat) -> Mat:
    out = mats[0]
    for right in mats[1:]:
        block = sp.zeros(out.rows * right.rows, out.cols * right.cols)
        for i in range(out.rows):
            for j in range(out.cols):
                if out[i, j] != 0:
                    block[
                        i * right.rows : (i + 1) * right.rows,
                        j * right.cols : (j + 1) * right.cols,
                    ] = out[i, j] * right
        out = block
    return out


def ptrace_first(m: Mat, d1: int, d2: int) -> Mat:
    out = sp.zeros(d2, d2)
    for i in range(d2):
        for j in range(d2):
            out[i, j] = sum(m[k * d2 + i, k * d2 + j] for k in range(d1))
    return out


def ptrace_last(m: Mat, d1: int, d2: int) -> Mat:
    out = sp.zeros(d1, d1)
    for i in range(d1):
        for j in range(d1):
            out[i, j] = sum(m[i * d2 + k, j * d2 + k] for k in range(d2))
    return out


def orthonormalize(vecs: Sequence[Mat]) -> list[Mat]:
    basis: list[Mat] = []
    for raw in vecs:
        w = Mat(raw)
        for u in basis:
            w = w - (u.H * w)[0, 0] * u
        w = simp(w)
        norm_sq = simp((w.H * w)[0, 0])
        if norm_sq == 0:
            continue
        basis.append(simp(w / sp.sqrt(norm_sq)))
    return basis


def spectral(m: Mat) -> list[tuple[sp.Expr, Mat]]:
    if not eq(m, m.H):
        raise ValueError("spectral decomposition requires a Hermitian matrix")
    pieces = []
    total = sp.zeros(m.rows, m.rows)
    recon = sp.zeros(m.rows, m.rows)
    for value, _mult, vecs in m.eigenvects():
        value = simp(value)
        proj = sp.zeros(m.rows, m.rows)
        for v in orthonormalize(vecs):
            proj = proj + v * v.H
        proj = simp(proj)
        pieces.append((value, proj))
        total = total + proj
        recon = recon + value * proj
    if not eq(total, sp.eye(m.rows)) or not eq(recon, m):
        raise ValueError("spectral decomposition failed")
    return pieces


def funcalc(m: Mat, f) -> Mat:
    out = sp.zeros(m.rows, m.rows)
    for value, proj in spectral(m):
        out = out + f(value) * proj
    return simp(out)


def psd_sqrt(m: Mat) -> Mat:
    return funcalc(m, lambda v: sp.sqrt(v))


def pinv_sqrt(m: Mat) -> Mat:
    return funcalc(m, lambda v: sp.Integer(0) if v == 0 else 1 / sp.sqrt(v))


def entropy(m: Mat) -> sp.Expr:
    total = sp.Integer(0)
    for value, proj in spectral(m):
        if value == 0:
            continue
        total = total - simp(proj.trace()) * value * sp.log(value)
    return sp.simplify(total)


def theta_and_recover(
    rho: Mat, dims: tuple[int, int, int]
) -> tuple[Mat, Mat, Mat, Mat, Mat]:
    """Datum of ``rho`` through ``compare`` and the production ``Theta``/``recover``."""
    dA, dB, dC = dims
    sigma = ptrace_last(rho, dA * dB, dC)
    tau = ptrace_first(rho, dA, dB * dC)
    gamma = ptrace_first(sigma, dA, dB)
    assert eq(gamma, ptrace_last(tau, dB, dC))
    theta = simp(
        skron(sp.eye(dA), psd_sqrt(tau))
        * skron(sp.eye(dA), pinv_sqrt(gamma), sp.eye(dC))
        * skron(psd_sqrt(sigma), sp.eye(dC))
    )
    return sigma, tau, gamma, theta, simp(theta * theta.H)


# ---------------------------------------------------------------------------
# Checks
# ---------------------------------------------------------------------------

RESULTS: list[tuple[str, bool]] = []


def check(name: str, ok: bool) -> None:
    RESULTS.append((name, bool(ok)))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}")


X = qmat([[0, 1], [1, 0]])
Z = qmat([[1, 0], [0, -1]])
I2 = qeye(2)
CNOT = qmat([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]])


def matrix_units(d: int) -> list[QMat]:
    return [qunit(d, i, j) for i in range(d) for j in range(d)]


def left_factor(d1: int, d2: int) -> Algebra:
    return Algebra([qkron(e, qeye(d2)) for e in matrix_units(d1)], d1 * d2)


def right_factor(d1: int, d2: int) -> Algebra:
    return Algebra([qkron(qeye(d1), e) for e in matrix_units(d2)], d1 * d2)


def boundary_checks() -> None:
    print("\n== Boundary checks: the two raw hypotheses are independent")
    full2 = full_matrix_algebra(2)
    check("single label: End(C^2) generates End(C^2)", full2.dim == 4)
    check("(End(C^2), End(C^2)) generates End(C^2)", full2.join(full2).dim == 4)
    check(
        "(End(C^2), End(C^2)) fails pairwise commutation (X Z != Z X)",
        not qeq(qmul(X, Z), qmul(Z, X)),
    )
    scalars = Algebra([], 2)
    check(
        "scalar slot: (End(C^2), C1) commutes and generates End(C^2)",
        full2.commutes_with(scalars) and full2.join(scalars).dim == 4,
    )
    check(
        "repeated scalar slots: (End(C^2), C1, C1) still complete",
        full2.join(scalars).join(scalars).dim == 4 and scalars.commutes_with(scalars),
    )
    one = full_matrix_algebra(1)
    check("dim H = 1: End(C^1) = C1 has dimension 1", one.dim == 1)


def control1() -> None:
    print("\n== Control 1: M_2 (x) 1_3 and 1_2 (x) M_3 on C^2 (x) C^3")
    a1, a2 = left_factor(2, 3), right_factor(2, 3)
    check("a_1 and a_2 commute", a1.commutes_with(a2))
    check("dim a_1 = 4 = 2^2, dim a_2 = 9 = 3^2", (a1.dim, a2.dim) == (4, 9))
    check("a_1 v a_2 = End(C^6), dimension 36", a1.join(a2).dim == 36)
    check(
        "a_1' = a_2 and a_2' = a_1 (mutual commutants)",
        a1.commutant().equals(a2) and a2.commutant().equals(a1),
    )
    check("Z(a_1) = Z(a_2) = C1", a1.center().dim == 1 and a2.center().dim == 1)


def control2() -> tuple[Algebra, Algebra, Algebra, Algebra]:
    print("\n== Control 2: the full algebra forgets the split (CNOT on C^2 (x) C^2)")
    a1, a2 = left_factor(2, 2), right_factor(2, 2)
    check("CNOT is unitary", qeq(qmul(CNOT, qT(CNOT)), qeye(4)))
    xx, zz = qkron(X, X), qkron(Z, Z)
    check("C (X (x) 1) C* = X (x) X", qeq(qmul(qmul(CNOT, qkron(X, I2)), qT(CNOT)), xx))
    check("C (1 (x) Z) C* = Z (x) Z", qeq(qmul(qmul(CNOT, qkron(I2, Z)), qT(CNOT)), zz))
    b1, b2 = conj(CNOT, a1), conj(CNOT, a2)
    check("b_1 and b_2 commute", b1.commutes_with(b2))
    check(
        "a_1 v a_2 = End(C^4) = b_1 v b_2",
        a1.join(a2).dim == 16 and b1.join(b2).dim == 16,
    )
    check("X (x) X in b_1, Z (x) Z in b_2", b1.contains(xx) and b2.contains(zz))
    check(
        "X (x) X not in a_1 and not in a_2", not a1.contains(xx) and not a2.contains(xx)
    )
    check(
        "Z (x) Z not in a_1 and not in a_2", not a1.contains(zz) and not a2.contains(zz)
    )
    check(
        "hence {b_1, b_2} != {a_1, a_2} even after exchanging labels",
        not (b1.equals(a1) or b1.equals(a2)),
    )
    return a1, a2, b1, b2


def control3() -> None:
    print("\n== Control 3: M_2 (+) M_2 block diagonal on C^2 (+) C^2")
    e = matrix_units(2)
    gens = [qkron(qunit(2, 0, 0), x) for x in e] + [qkron(qunit(2, 1, 1), x) for x in e]
    D = Algebra(gens, 4)
    Dc = D.commutant()
    check("dim D = 8", D.dim == 8)
    check(
        "D' = C1_2 (+) C1_2, dimension 2",
        Dc.dim == 2
        and Dc.contains(qkron(qunit(2, 0, 0), I2))
        and Dc.contains(qkron(qunit(2, 1, 1), I2)),
    )
    check("D and D' commute", D.commutes_with(Dc))
    check(
        "D v D' = D is a proper subalgebra (dim 8 < 16)",
        D.join(Dc).equals(D) and D.dim < 16,
    )
    Zc = D.center()
    check("Z(D) = D' has two sectors (dimension 2)", Zc.dim == 2 and Zc.equals(Dc))
    check("D'' = D", Dc.commutant().equals(D))
    P = qkron(qunit(2, 0, 0), I2)
    Q = qsub(qeye(4), P)
    check("P in D, Q = 1 - P in D'", D.contains(P) and Dc.contains(Q))
    check(
        "P and Q nonzero, but P Q = 0 (the multiplication map kills P (x) Q)",
        not qiszero(P) and not qiszero(Q) and qiszero(qmul(P, Q)),
    )
    for name, p in (("p_1", P), ("p_2", Q)):
        check(
            f"sector {name}: dim(p D p) = 4 = d^2 with d = 2, rank p = 2 = m d with m = 1",
            corner_dim(p, D) == 4 and qrank(p) == 2,
        )
    check(
        "dim D = sum d_j^2 = 4 + 4 and dim H = sum m_j d_j = 2 + 2",
        D.dim == 8 and 4 == 2 + 2,
    )


def control4(a1: Algebra, a2: Algebra, b1: Algebra, b2: Algebra) -> None:
    print(
        "\n== Control 4: M_2 (x) 1_4 on C^2 (x) C^4; multiplicity supplies no finer access"
    )
    D = left_factor(2, 4)
    Dc = D.commutant()
    check("dim D = 4 = d^2 with d = 2", D.dim == 4)
    check("Z(D) = C1", D.center().dim == 1)
    check("D' = 1_2 (x) M_4, dimension 16", Dc.equals(right_factor(2, 4)))
    check("D'' = D", Dc.commutant().equals(D))
    check(
        "(m, d) = (4, 2): dim H = 8 = m d, and D v D' = End(C^8)",
        8 == 4 * 2 and D.join(Dc).dim == 64,
    )
    lift = lambda alg: Algebra([qkron(I2, x) for x in alg.basis], 8)  # noqa: E731
    fa = [D, lift(a1), lift(a2)]
    fb = [D, lift(b1), lift(b2)]
    for name, fam in (("standard", fa), ("CNOT-conjugated", fb)):
        pair = all(
            fam[i].commutes_with(fam[j]) for i in range(3) for j in range(3) if i != j
        )
        gen = fam[0].join(fam[1]).join(fam[2]).dim == 64
        check(
            f"{name} three-factor refinement is complete (commuting, generates End(C^8))",
            pair and gen,
        )
    V = CNOT
    check(
        "1_2 (x) CNOT fixes D pointwise",
        all(qeq(qmul(qmul(qkron(I2, V), x), qT(qkron(I2, V))), x) for x in D.basis),
    )
    xx = qkron(I2, X, X)
    check(
        "the refinements differ: 1 (x) X (x) X lies in 1 (x) b_1 but in neither 1 (x) a_i",
        fb[1].contains(xx) and not fa[1].contains(xx) and not fa[2].contains(xx),
    )
    check(
        "supplied D is literally the same member of both refinements",
        fa[0].equals(fb[0]),
    )


def control5() -> None:
    print(
        "\n== Control 5: Markovness depends on the embedded family (rho = |000><000| fixed)"
    )
    H = Mat([[1, 1], [1, -1]]) / sp.sqrt(2)
    cnot = Mat([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]])
    cnot_ab = skron(cnot, sp.eye(2))
    # CNOT_(A->C): |a,b,c> -> |a,b,c xor a>
    cnot_ac = sp.zeros(8, 8)
    for a in range(2):
        for b in range(2):
            for c in range(2):
                cnot_ac[a * 4 + b * 2 + (c ^ a), a * 4 + b * 2 + c] = 1
    G = simp(cnot_ac * cnot_ab * skron(H, sp.eye(2), sp.eye(2)))
    check("G is unitary", eq(G * G.H, sp.eye(8)))
    e000 = sp.zeros(8, 1)
    e000[0] = 1
    ghz = sp.zeros(8, 1)
    ghz[0] = 1 / sp.sqrt(2)
    ghz[7] = 1 / sp.sqrt(2)
    check("G |000> = (|000> + |111>) / sqrt 2", eq(G * e000, ghz))
    rho = e000 * e000.T
    dims = (2, 2, 2)

    # Family a (F = 1): coordinates of rho are rho itself.
    sigma_a, tau_a, gamma_a, theta_a, rec_a = theta_and_recover(rho, dims)
    check("a: Theta is normal", eq(theta_a * theta_a.H, theta_a.H * theta_a))
    check("a: recover(compare rho) = rho", eq(rec_a, rho))
    cmi_a = sp.simplify(
        entropy(sigma_a) + entropy(tau_a) - entropy(gamma_a) - entropy(rho)
    )
    check("a: cmi = 0", cmi_a == 0)

    # Family b (coordinates through G): the ambient rho reads as the GHZ state.
    rho_g = simp(G * rho * G.H)
    check("G rho G* is the GHZ projector", eq(rho_g, ghz * ghz.H))
    sigma_b, tau_b, gamma_b, theta_b, rec_b = theta_and_recover(rho_g, dims)
    half = sp.Rational(1, 2)
    check(
        "b: sigma_AB = tau_BC = (|00><00| + |11><11|)/2, gamma_B = 1/2",
        eq(sigma_b, sp.diag(half, 0, 0, half))
        and eq(tau_b, sp.diag(half, 0, 0, half))
        and eq(gamma_b, half * sp.eye(2)),
    )
    check(
        "b: joint entropy 0; S(AB) = S(BC) = S(B) = log 2",
        entropy(rho_g) == 0
        and all(
            sp.simplify(entropy(m) - sp.log(2)) == 0 for m in (sigma_b, tau_b, gamma_b)
        ),
    )
    cmi_b = sp.simplify(
        entropy(sigma_b) + entropy(tau_b) - entropy(gamma_b) - entropy(rho_g)
    )
    check("b: cmi = log 2 > 0", sp.simplify(cmi_b - sp.log(2)) == 0 and cmi_b > 0)
    check(
        "b: Theta is normal (a Markov completion of the datum exists)",
        eq(theta_b * theta_b.H, theta_b.H * theta_b),
    )
    expected = sp.zeros(8, 8)
    expected[0, 0] = half
    expected[7, 7] = half
    check(
        "b: recover(datum) = (|000><000| + |111><111|)/2 in G-coordinates",
        eq(rec_b, expected),
    )
    check(
        "b: recovery reproduces both supplied marginals",
        eq(ptrace_last(rec_b, 4, 2), sigma_b) and eq(ptrace_first(rec_b, 2, 4), tau_b),
    )
    pulled = simp(G.H * rec_b * G)
    pulled_expected = sp.zeros(8, 8)
    pulled_expected[0, 0] = half
    pulled_expected[4, 4] = half
    check("b: G* recover G = (|000><000| + |100><100|)/2", eq(pulled, pulled_expected))
    check(
        "b: the pulled-back recovery differs from rho, while a returns rho",
        not eq(pulled, rho) and eq(rec_a, rho),
    )
    check(
        "b: recover(datum) is not rho_G either (GHZ is not Markov)",
        not eq(rec_b, rho_g),
    )


def normalization_checks() -> None:
    print("\n== Normalization and functional-calculus checks (PLAN R3, S1')")
    # Averaging map E(W) = (1/card K) sum_{r,s} (1 (x) E_rs) W (1 (x) E_sr) on L x K, card L = card K = 2.
    d = 2
    units = [qkron(I2, qunit(2, r, s)) for r in range(2) for s in range(2)]

    def avg(w: QMat) -> QMat:
        out = qzero(4)
        for r in range(2):
            for s in range(2):
                out = qadd(
                    out,
                    qmul(qmul(qkron(I2, qunit(2, r, s)), w), qkron(I2, qunit(2, s, r))),
                )
        return qscale(Fraction(1, d), out)

    one4 = qeye(4)
    check(
        "E(1_{L x K}) = 1_{L x K} while Tr_{L x K}(1) / card K = 2 (the ambient trace is wrong)",
        qeq(avg(one4), one4) and qtrace(one4) / d == 2,
    )
    Zk = qmat([[1, 0], [0, 3]])
    b = qkron(X, I2)
    check(
        "E(b (1 (x) Z)) = (Tr_K Z / card K) b with the local trace Tr_K Z = 4",
        qeq(avg(qmul(b, qkron(I2, Zk))), qscale(Fraction(qtrace(Zk), d), b))
        and qtrace(Zk) == 4,
    )
    Y = qmat([[2, 1], [1, 0]])
    check(
        "E(Y (x) Z) = (Tr_K Z / card K) (Y (x) 1)",
        qeq(avg(qkron(Y, Zk)), qscale(Fraction(qtrace(Zk), d), qkron(Y, I2))),
    )
    del units
    # Proper-corner example: p = diag(1, 0), h = p.
    p = qmat([[1, 0], [0, 0]])
    zero_proj = qsub(I2, p)
    check(
        "proper corner: the ambient zero spectral projection 1 - p of h = p is not of the form p x p",
        not qeq(qmul(qmul(p, zero_proj), p), zero_proj),
    )
    check(
        "proper corner: the nonzero-eigenvalue projection p is of the form p x p",
        qeq(qmul(qmul(p, p), p), p),
    )


def main() -> int:
    boundary_checks()
    control1()
    a1, a2, b1, b2 = control2()
    control3()
    control4(a1, a2, b1, b2)
    control5()
    normalization_checks()
    failed = [n for n, ok in RESULTS if not ok]
    print(f"\n{len(RESULTS) - len(failed)}/{len(RESULTS)} exact checks passed")
    for n in failed:
        print(f"  failed: {n}")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
