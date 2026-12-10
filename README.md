# Equations in addition and the sum-of-divisors function are undecidable

David R. Jones · [davidrjones77.github.io](https://davidrjones77.github.io) · December 2026

Two results, both proved in Lean 4 with Mathlib, with no `sorry`, no hypothesis and only the standard
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## 1. Main result: equations in + and σ are undecidable

σ(n) is the sum of the divisors of n.

```lean
theorem PSH10.flat_undecidable : ¬ ComputablePred FlatSolvable
theorem PSH10.flat_pos_undecidable : ¬ ComputablePred FlatSolvablePos
```

No algorithm decides whether a finite system of equations of the forms x + y = z, x = c and
σ(x) = y has a solution in natural numbers (with σ(0) = 0), or in positive integers (with positive
numerals, so no convention for σ(0) is involved). Systems are given as data, as lists of such
equations, coded by Mathlib's standard `Primcodable` instances.

Also proved: one fixed system with a parameter, with terms built freely from +, σ and numerals, whose
solvability, finiteness of solutions, and solvability in positive integers are not computable
(`PSH10.plusSigma_undecidable`, `plusSigma_finiteness_undecidable`, `plusSigma_positive_undecidable`);
and every computably enumerable set is the projection of the solution set of a finite +σ system
(`PSH10.plusSigma_re`, `plusSigma_re_normal`).

The proof is elementary. σ(n) = n + 1 picks out the primes, and "n odd and σ(n) odd" picks out the odd
squares. A prime window gives q ↦ q² on primes. The anchoring lemma (`PlusSigma.anchor`): if X ≥ r² is
an odd square, x ≤ 2r + 2, and X + 4x + 4 is an odd square, then X = x². With a prime r > 4h it pins
(r + 2h)² and (r + 4h)², and 8h² = r² + (r + 4h)² − 2(r + 2h)². So squaring, and hence multiplication,
is existentially definable from + and σ, and the DPRM theorem finishes. The full argument fits on one
page: [docs/proof.md](docs/proof.md).

## 2. Supporting result: the DPRM theorem and Hilbert's tenth problem, in Lean

```lean
theorem DPRM.dprm {p : ℕ → Prop} (hp : REPred p) :
    ∃ (β : Type) (P : Poly (Unit ⊕ β)), ∀ n, p n ↔ ∃ t : β → ℕ, P (Sum.elim (fun _ => n) t) = 0

theorem DPRM.hilbert_tenth_unsolvable : ∃ (β : Type) (P : Poly (Unit ⊕ β)),
    ¬ ComputablePred fun n : ℕ => ∃ t : β → ℕ, P (Sum.elim (fun _ => n) t) = 0
```

Every computably enumerable set of natural numbers is Diophantine (Davis, Putnam, Robinson,
Matiyasevich, 1970), and so no algorithm decides whether a polynomial equation with integer
coefficients has a solution in natural numbers.

Mathlib contains Matiyasevich's theorem that exponentiation is Diophantine (`pow_dioph`, by Mario
Carneiro), the framework of Diophantine sets, and the halting problem; its file
`Mathlib/NumberTheory/Dioph.lean` lists finishing Hilbert's tenth problem as a to-do. This repository
completes it: Davis's bounded universal quantifier theorem (`DPRM.forall_lt_dioph`), primitive
recursive functions are Diophantine (`DPRM.primrec_dioph`), r.e. sets are Diophantine
(`DPRM.re_dioph`), and Hilbert's tenth problem (`DPRM.hilbert_tenth`). As far as searches on 8–9
December 2026 show, DPRM had been fully formalized before in Coq, Isabelle and Mizar, but not in Lean.
Showcase file: [`PlusSigmaH10/DPRM.lean`](PlusSigmaH10/DPRM.lean).

## Building

You need about 8 GB of free disk space (most of it for Mathlib's prebuilt files).

1. Install elan, the Lean version manager: <https://github.com/leanprover/elan> (on Linux or macOS,
   the one-line `curl` installer in its README; on Windows, the installer there, or install the Lean 4
   extension for VS Code, which installs elan for you).
2. Clone this repository and enter it.
3. Download Mathlib's prebuilt files (about 10 minutes the first time), then build:

   ```
   lake exe cache get
   lake build
   ```

   `lake build` compiles the nine files of this library (a few minutes) and should end with
   `Build completed successfully`.
4. Check the axioms:

   ```
   lake env lean CheckAxioms.lean
   ```

   Every line should end with `[propext, Classical.choice, Quot.sound]`.

The Lean version is pinned in `lean-toolchain` (Lean 4.28.0) and Mathlib in `lake-manifest.json`
(the `v4.28.0` tag). The GitHub workflow in `.github/workflows/` runs the same build and axiom check on
every push.

## Files

| File | Contents |
|---|---|
| `PlusSigmaH10/DPRM.lean` | The DPRM theorem and Hilbert's tenth problem, stated in final form |
| `PlusSigmaH10/DPRM/BoundedQuantifier.lean` | Binomial coefficients, factorials, the bounded universal quantifier theorem |
| `PlusSigmaH10/DPRM/HilbertTenth.lean` | Pairing, primitive recursive ⇒ Diophantine, r.e. ⇒ Diophantine, Hilbert's tenth problem |
| `PlusSigmaH10/Arithmetic.lean` | Primes and odd squares from σ; the prime window |
| `PlusSigmaH10/Multiplication.lean` | The anchoring lemma; squaring and multiplication from + and σ |
| `PlusSigmaH10/Systems.lean` | Terms, equations and systems in + and σ |
| `PlusSigmaH10/Main.lean` | The parametrized theorems, in strict normal form |
| `PlusSigmaH10/DecisionProblem.lean` | The decision problem with systems as data; r.e. ⇒ +σ-definable |
| `CheckAxioms.lean` | Prints the axioms of the main theorems |
| `docs/proof.md` | The proof on one page |
| `CLAUDE.md` | Rules for AI-assisted development of this repository |
| `scripts/cloud-setup.sh` | Toolchain setup for a Claude Code cloud environment |

## What is not claimed

* The DPRM statement is the unary form (predicates on ℕ); the form for subsets of ℕᵏ follows by
  pairing but is not stated, and the converse (Diophantine ⇒ r.e.) is not formalized.
* `plusSigma_re` is one direction only.
* The systems are obtained through existential statements; no explicit system is printed.
* Nothing is claimed about single equations: whether one equation in + and σ can already be
  undecidable is open.
* The theorem says nothing about any particular equation, such as the odd perfect number question.

## Open questions

* **Single equations.** Is solvability of a single equation s = t, with terms built from +, σ and
  numerals, undecidable?
* **Büchi's problem, logical half.** Büchi's problem asks whether long sequences of squares with
  constant second difference 2 must be consecutive; a positive answer would make equations in + and the
  squares undecidable, and would also imply the theorem here. By the anchoring lemma, it would be
  enough to certify existentially, from + and the squares alone, a lower bound X ≥ r² for unboundedly
  many r.
* **Finiteness.** Is "the system has only finitely many solutions" Σ₂-complete for +σ systems? (For
  ordinary Diophantine equations this is open.)

## Provenance

The theorem was first proved on 8 December 2026 through the Green–Tao theorem on linear equations in
primes, with Green–Tao as a stated hypothesis in Lean. On 9 December the anchoring lemma made the proof
elementary and removed the hypothesis. Independent reviews by fresh AI agents checked the proofs, the
Lean statements and the decision-problem formalization; none found a serious error. The development
was done with Claude (Anthropic).
