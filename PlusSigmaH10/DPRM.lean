import PlusSigmaH10.DPRM.HilbertTenth

/-!
# The DPRM theorem and the unsolvability of Hilbert's tenth problem

This file states the two classical results of Davis, Putnam, Robinson and Matiyasevich in their
final form, as proved in this repository.

* `DPRM.dprm` — **every computably enumerable set of natural numbers is Diophantine**: for every
  r.e. predicate `p` on `ℕ` there is a polynomial `P` with integer coefficients such that `p n` holds
  exactly when `P(n, t₁, …, tₘ) = 0` has a solution in natural numbers.
* `DPRM.hilbert_tenth_unsolvable` — **Hilbert's tenth problem is unsolvable**: there is a polynomial
  `P` with integer coefficients for which no algorithm decides, given `n`, whether `P(n, t) = 0` has a
  solution in natural numbers.

## What comes from Mathlib and what is proved here

Mathlib provides the framework of Diophantine sets (`Dioph`, `Poly`), Matiyasevich's theorem that
exponentiation is Diophantine (`pow_dioph`, formalized by Mario Carneiro via Pell equations), the
bounded evaluator `Nat.Partrec.Code.evaln` with `primrec_evaln`, and the undecidability of the halting
problem. Mathlib's own `Mathlib/NumberTheory/Dioph.lean` lists "Finish the solution of Hilbert's tenth
problem" as a to-do (Mathlib revision used here: February 2026).

Proved in this repository, on top of that:

* `DPRM.forall_lt_dioph` — Davis's bounded universal quantifier theorem (binomial coefficients and
  factorials as Diophantine functions, products of arithmetic progressions, prime divisors of
  `1 + (k + 1)·Q!`, the Chinese remainder theorem);
* `DPRM.primrec_dioph` — every primitive recursive function is Diophantine;
* `DPRM.re_dioph` — every r.e. predicate on `ℕ` is Diophantine (via the Kleene normal form);
* `DPRM.hilbert_tenth` — Hilbert's tenth problem, by reduction from the halting problem.

The full DPRM theorem had been formalized before in Coq (Larchey-Wendling and Forster), Isabelle
(Bayer et al.) and Mizar (Pąk), and in Lean 4 with Mathlib by Cameron Freer
(<https://github.com/cameronfreer/hilbert10>, public since August 2026, in a stronger form: both
directions, predicates on tuples, Hilbert's tenth problem over ℕ and ℤ). This proof was written
independently (checked 10 December 2026).

The statement here is the unary form (predicates on `ℕ`); the form for subsets of `ℕᵏ` follows by
Diophantine pairing but is not stated, and the converse (Diophantine ⇒ r.e.) is not formalized.
-/

namespace DPRM

/-- **The DPRM theorem** (Davis–Putnam–Robinson–Matiyasevich): every computably enumerable predicate
on `ℕ` is Diophantine. There is a polynomial `P` with integer coefficients, in the parameter and
finitely many further variables, such that `p n` holds exactly when `P(n, t) = 0` for some `t`. -/
theorem dprm {p : ℕ → Prop} (hp : REPred p) :
    ∃ (β : Type) (P : Poly (Unit ⊕ β)), ∀ n, p n ↔ ∃ t : β → ℕ, P (Sum.elim (fun _ => n) t) = 0 := by
  obtain ⟨β, P, hP⟩ := re_dioph hp
  exact ⟨β, P, fun n => hP (fun _ => n)⟩

/-- **Hilbert's tenth problem is unsolvable**: there is a polynomial `P` with integer coefficients
such that "`P(n, t) = 0` has a solution `t` in natural numbers" is not a computable predicate of `n`.
In particular no algorithm decides solvability of all Diophantine equations. -/
theorem hilbert_tenth_unsolvable : ∃ (β : Type) (P : Poly (Unit ⊕ β)),
    ¬ ComputablePred fun n : ℕ => ∃ t : β → ℕ, P (Sum.elim (fun _ => n) t) = 0 :=
  hilbert_tenth

end DPRM
