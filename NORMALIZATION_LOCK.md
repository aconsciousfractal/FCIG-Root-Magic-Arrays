# P46 Normalization Lock

This file controls every proof, script, table and manuscript sentence. The
self-contained public fixture `P46-E00-PUBLIC` validates the conventions and
small exact artifacts distributed with this repository; it does not prove the
general theorems. No external input or solver is required.

## 1. Two order parameters

- `n` denotes the side length of a real/rational `n x n` matrix. The balance
  space, its dimension and the projection-frame statement are formulated for
  every integer `n>=3`; no field is required.
- Odd `n` is required only when using a unique centre cell and the three
  odd-order norm classes (generic, one diagonal and centre).
- `q` denotes a prime power when `AG(2,q)` is used. The affine statistic
  `Z(A)` is meaningful for every prime power, but the manuscript's
  root-magic/matrix interface and every `2q+2` line-exact statement require
  odd `q`.
- Set `n=q` only at the explicit interface between the frame theorem and
  affine geometry.
- `n=2` is an explicit exception: the constraint rank is `4` and `M_2={0}`.

## 2. Matrix balance space

`M_n` is the subspace of real `n x n` matrices whose `n` row sums, `n` column
sums and two main diagonal sums vanish. For every `n>=3`, the row/column
equations have one dependency and the two diagonal functionals add two
independent constraints. Thus the target theorem is

```text
rank = 2n+1,       dim M_n = n^2-2n-1.
```

The canonical cell vector is

```text
v_ij = orthogonal projection of E_ij onto M_n
```

under the Frobenius inner product. The projected cell vectors form a Parseval
frame for `M_n` by the standard projection identity, once that proof is written
inside P46. Any rescaling used to display `B2` must be stated and must not be
folded into the definition of `v_ij`.

S3 fixes the all-order projector. With `P=I-J/n`, reversal matrix `R`,
`D=P`, `A=PR`, and `r=tr(R)`, the diagonal Gram matrix is

```text
G = [[n-1,r-1],[r-1,n-1]].
```

Thus the coupling is `0` for odd `n` and `-1` for even `n`. The two diagonal
vectors may be treated as orthogonal only in odd order. The explicit formula
and the declared order-three B2 similarity are authoritative in the
corresponding sections of the manuscript.

## 3. Affine plane and lines

Represent `AG(2,q)` as `F_q^2`. Its `q(q+1)` affine lines are all cosets of the
`q+1` one-dimensional subspaces. Prime-power implementations must use the
actual finite field, not integer arithmetic modulo `q` unless `q` is prime.
`P46-E00-PUBLIC` includes a positive `GF(4)` incidence fixture and a deliberately
wrong `Z/4Z` control.

Coordinates are ordered `(x,y)`: the first JSON index is the legacy row/`x`
coordinate and the second is the column/`y` coordinate. The canonical affine
origin is `(0,0)`. For odd `q`, the prescribed `2q+2` distinct lines are:

- all `q` cosets in one direction;
- all `q` cosets in a second direction;
- one line through the origin in each of two further directions.

At the interface with an ordinary `q x q` matrix, fix a bijection
`iota:{0,...,q-1}->F_q` satisfying `iota(q-1-i)=-iota(i)`. Thus reversal of
the matrix index represents field negation, and the two matrix diagonals are
exactly the distinct affine lines `x=y` and `x=-y`. No such two-diagonal
interface is asserted in characteristic two.

The imported arrays use the legacy centre `((q-1)/2,(q-1)/2)` for the zero.
They may be presented in canonical-origin form only after the explicit affine
translation sending that centre to `(0,0)`; `P46-E00-PUBLIC` checks this conversion on
the B2 fixture and checks that `Z` and the profile fingerprint are unchanged.
An arbitrary translation permutes affine lines and therefore preserves `Z`,
but it need not preserve the two named diagonal lines. Coordinate names
"rows, columns, diagonals" are allowed only after an explicit matrix/field
ordering has been fixed.

## 4. Root configuration and coefficient domain

`Phi` is a finite centrally symmetric root configuration of size `q^2-1` in an
exact ambient vector space.

- B2 and D4 may use integer coordinates.
- F4 may use rational/scaled-integer coordinates, with scale recorded.
- H4 requires an exact quadratic-number-field representation such as
  `Z[phi]` pairs; it is not an integer root lattice.
- I2(12) with two lengths uses an exact representation in
  `Q(sqrt(2),sqrt(3))` or an explicitly equivalent number field.

All zero tests are ambient-vector equalities. They are never reduced modulo
`q` and never accepted through floating-point tolerances. The B2 control has
ambient profile `[3,1,1,3]`, fingerprint `[3,3,1,1]` and `Z=8`; the knowingly
wrong modulo-3 computation gives `[3,3,3,3]` and `Z=12` and must be rejected.

### 4.1 Target inner products for the S8A operator theorem

Vector addition and zero-line tests do not require a metric. The S8A adjoint,
root moment and scaled-coisometry statements do. They use the unique declared
positive-definite metric in which the carrier reflection group is orthogonal:

- stored B2 simple-root coordinates use Gram matrix
  `[[1,-1],[-1,2]]` and have moment constant `c_Phi=6`;
- stored D4 coordinates are Euclidean and have `c_Phi=12`;
- stored F4 coordinates are Euclidean and scaled by two, hence have
  `c_Phi=72` rather than the standard-scale value `18`;
- stored H4 `Q(phi)` coordinates are Euclidean after exact evaluation and
  scaled by two, hence have `c_Phi=120` rather than `30`;
- a two-length I2(12) carrier with two 12-root orbits of squared lengths
  `1,rho^2` has `c_Phi=6(1+rho^2)`.

No identity-coordinate metric may be silently substituted for the B2 Gram
matrix. For reducible carriers the moment operator is scalar on each
irreducible block; a single global scalar is asserted only when those block
constants agree.

## 5. Labelings and zero-line statistics

A labeling is a bijection

```text
A : AG(2,q) -> Phi union {0}.
```

For a direction `d`, define

```text
p_A(d) = number of its q parallel affine lines with zero ambient-vector sum.
```

The labelled directional profile is the function `d -> p_A(d)`; the canonical
profile fingerprint is the multiset sorted in decreasing order.

```text
Z(A)       = sum_d p_A(d)
Z_Phi(q)   = max over all bijective labelings A of Z(A).
```

Because `sum(Phi)=0`, the zero image may be normalized to the origin once the
`AGL(2,q)` precomposition invariance proof is written. Translation and one
nontrivial affine-map fixture already preserve `Z` and the fingerprint in
`P46-E00-PUBLIC`; this is a test, not a substitute for the proof. This invariance is
an invariance of the all-lines statistic, not of a previously named pair of
matrix diagonals.

## 6. Root-magic versus line-exact versus extremal

- **prescribed root-magic (odd `q`):** all selected `2q+2` distinct lines have
  zero sum under the locked negation-compatible matrix/field ordering;
- **line-exact root-magic (odd `q`):** prescribed root-magic and no other affine line has
  zero sum, hence `Z(A)=2q+2`;
- **extremal:** `Z(A)=Z_Phi(q)`.

No implication from line-exact to extremal is allowed.

## 7. Restricted D4 invariant

`Z_2(D4,5)` is the maximum of `Z(A)` among D4 labelings having at least two
complete zero-sum direction classes. After the invariance proof, those classes
may be normalized to rows and columns and the zero to the origin.

Closing `Z_2(D4,5)` does not close unrestricted `Z_D4(5)`.

## 8. Equivalence actions

- precomposition by `AGL(2,q)` on cells;
- postcomposition by the explicitly constructed root-configuration
  automorphism group on values.

Every quotient computation must first prove that the measured statistic is
invariant and must weight orbit representatives back to the labelled universe.
Equal group orders are not evidence that two carrier actions are identical.

## 9. Primitive zero-sum subsets

A nonempty subset of roots is primitive if its ambient-vector sum is zero and
no proper nonempty subset has zero sum. “Circuit” is used only after the exact
matroid convention is stated. Lines through the zero contain one fewer root in
their nonzero support; scripts and tables must distinguish line size from root
support size.

## 10. B2 census normalization

For `P46-E04`, use the simple-root realization

```text
Phi(B2) = ±{(1,0),(0,1),(1,1),(2,1)} subset Z^2.
```

Reduction modulo 3 is a bijection from these eight roots to
`F_3^2 \ {(0,0)}`. It is used only to identify the `GL(2,3)` action; line sums
are still evaluated in `Z^2`. The normalized census fixes the zero value at the
origin and enumerates `8!` assignments. The full `9!` universe is obtained by
translating the unique zero position, so its histogram is nine times the
normalized histogram and its maximizers are typed as `AGL(2,3)`, not
`GL(2,3)`.

## 11. Executable public normalization fixture

Run from the P46 root:

```powershell
python -X utf8 -B scripts/p46_s1_lock.py
```

Expected conditions include exact constraint rank for `n=3,...,12`, the
explicit `n=2` exception, valid `AG(2,3)` and `AG(2,4)`, rejection of the
`Z/4Z` control, the B2 ambient/modulo-`q` distinction, affine invariance and no
floating-point numbers in the selected mathematical payloads of exact public
certificate JSON files. The deterministic receipt is
`reports/P46_E00_PUBLIC_NORMALIZATION_FIXTURE.json`; regenerate it with
`--write-receipt`. The script is standard-library-only and reads only exact
artifacts distributed with this repository; no external input or solver is
required.
