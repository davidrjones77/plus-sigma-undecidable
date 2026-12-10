import PlusSigmaH10.Arithmetic
import PlusSigmaH10.Multiplication
import PlusSigmaH10.DPRM.BoundedQuantifier
import PlusSigmaH10.DPRM.HilbertTenth
import PlusSigmaH10.DPRM
import PlusSigmaH10.Systems
import PlusSigmaH10.Main
import PlusSigmaH10.DecisionProblem

/-!
# Hilbert's tenth problem in Lean, and for addition with the sum-of-divisors function

Everything in this library is proved in Lean 4 with Mathlib, with no `sorry`, no hypothesis and only
the standard axioms (`propext`, `Classical.choice`, `Quot.sound`); `CheckAxioms.lean` prints them.

## 1. The DPRM theorem and Hilbert's tenth problem (`PlusSigmaH10.DPRM`)

* `DPRM.dprm` — every computably enumerable set of natural numbers is Diophantine.
* `DPRM.hilbert_tenth_unsolvable` — Hilbert's tenth problem is unsolvable.

Built on Mathlib's `pow_dioph` (exponentiation is Diophantine); the bounded universal quantifier
theorem (`DPRM.forall_lt_dioph`), primitive recursive ⇒ Diophantine (`DPRM.primrec_dioph`) and
r.e. ⇒ Diophantine (`DPRM.re_dioph`) are proved here.

## 2. Equations in `+` and `σ` are undecidable

`σ(n)` is the sum of the divisors of `n`.

* `PSH10.flat_undecidable` — no algorithm decides whether a finite system of equations
  `x + y = z`, `x = c`, `σ(x) = y` (variables and numerals in `ℕ`, `σ(0) = 0`) has a solution in `ℕ`.
* `PSH10.flat_pos_undecidable` — the same over the positive integers, with positive numerals; no
  convention for `σ(0)` is involved.
* `PSH10.plusSigma_undecidable`, `plusSigma_finiteness_undecidable`, `plusSigma_positive_undecidable`
  — one fixed system with a parameter whose solvability (resp. finiteness of solutions; resp.
  solvability in positive integers) is not computable, for terms built freely from `+`, `σ`, numerals.
* `PSH10.plusSigma_re`, `PSH10.plusSigma_re_normal` — every computably enumerable set of natural
  numbers is the projection of the solution set of a finite `+σ` system.

The proof is elementary:

* `PlusSigma.primeS_iff` — `σ(n) = n + 1` iff `n` is prime;
* `PlusSigma.oddSq_iff` — `n` odd and `σ(n)` odd iff `n` is an odd square;
* `PlusSigma.psq_iff` — the prime window: for a prime `q ≥ 7`, the only odd square `y` with `y + 8q`
  and `y + 16q + 8` odd squares is `(2q − 1)²`, which gives `q ↦ q²` on primes;
* `PlusSigma.anchor` — if `X ≥ r²` is an odd square, `x ≤ 2r + 2` and `X + 4x + 4` is an odd square,
  then `X = x²`;
* `PlusSigma.sq_iff`, `PlusSigma.mul_iff` — with a prime `r > 4h`, the anchor pins `(r + 2h)²` and
  `(r + 4h)²`, and `8h² = r² + (r + 4h)² − 2(r + 2h)²`; so squaring and multiplication are
  existentially definable from `+` and `σ`;
* DPRM (part 1) then gives undecidability.
-/
