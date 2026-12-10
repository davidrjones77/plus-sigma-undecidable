import PlusSigmaH10.Arithmetic
import PlusSigmaH10.Multiplication
import PlusSigmaH10.DPRM.BoundedQuantifier
import PlusSigmaH10.DPRM.HilbertTenth
import PlusSigmaH10.DPRM
import PlusSigmaH10.Systems
import PlusSigmaH10.Main
import PlusSigmaH10.DecisionProblem
import PlusSigmaH10.SingleEquation
import PlusSigmaH10.FlatLanguages
import PlusSigmaH10.NestedTerms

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

## 3. Single equations (`PlusSigmaH10.SingleEquation`)

Hilbert's own form of the problem: one equation instead of a system.

* `PSH10.single_undecidable` — no algorithm decides whether a single equation `s = t`, with `s`, `t`
  terms built from variables, numerals, `+` and `σ`, has a solution in `ℕ`. Equations are data,
  coded by the explicit Gödel numbering `PSH10.Tm.encodeNat`.
* `PSH10.single_pos_undecidable` — the same over the positive integers, with positive numerals.
* `PSH10.single_depth_two_undecidable` — already for equations in which `σ` is nested at most twice
  (the equations produced by the reduction have this form: `PSH10.depth_collapse_le`).
* `PSH10.single_of_system` — every finite system has the same solutions as one equation
  (`PSH10.single`, with one new variable per equation); `PSH10.flat_reduces_to_single` is the
  computable reduction from flat systems.
* `PSH10.single_param_undecidable`, `PSH10.single_re` — one fixed equation with a numeral parameter
  whose solvability is not computable; every computably enumerable set is defined by a single
  equation with a numeral parameter.

The proof: `σ(2n) = 2σ(n) + σ(m)` with `m` the odd part of `n`, so `2σ(n) + 1 ≤ σ(2n)` for every
`n ≥ 1`, with equality exactly at the powers of two (`PlusSigma.P2R_le_P2L`,
`PlusSigma.P2L_eq_P2R_iff`). Two powers of two add up to a power of two only when they are equal, so
`a = b` exactly when some `c` makes `a + c + 1`, `b + c + 1` and their sum powers of two
(`PlusSigma.eq_of_GadL_eq_GadR`, `PlusSigma.GadL_eq_GadR_wit`). Each equation of a system becomes three
such tests; all the test inequalities point the same way, so their sum is an equality only when each
one is.

## 4. Primes and squares; the number of divisors (`PlusSigmaH10.FlatLanguages`)

The proof uses `σ` only to define the primes and the odd squares. For every *flat language*
(addition, numerals, finitely many binary relation symbols):

* `FlatLang.mulDef_of_primes_oddSq` — if the language existentially defines the primes and the odd
  squares, it existentially defines multiplication;
* `FlatLang.undecidable_of_mulDef` — if it defines multiplication, solvability of finite systems of
  its atomic formulas (as data) is undecidable.

Applications: `FlatLang.primeSq_undecidable` (`⟨ℕ; +, P, Sq⟩`), `FlatLang.tau_undecidable`
(`⟨ℕ; +, τ⟩`, with `τ` the number of divisors), `FlatLang.primeSqInt_undecidable` (`⟨ℤ; +, P, Sq⟩`),
and the definitions of multiplication `FlatLang.primeSq_mulDef`, `FlatLang.tau_mulDef`.
With arbitrary terms (`PlusSigmaH10.NestedTerms`): `FlatLang.primeSqTerm_undecidable`,
`FlatLang.tauTerm_undecidable` (`τ` nested freely), `FlatLang.primeSqTermInt_undecidable`. Also
`FlatLang.totient_two_mul_eq_iff`: `φ(2n) = n` exactly at the powers of two.
-/
