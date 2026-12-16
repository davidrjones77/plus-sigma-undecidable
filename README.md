# Equations in addition and the sum-of-divisors function are undecidable

David R. Jones · December 2026

Two results, both proved in Lean 4 with Mathlib, with no `sorry`, no hypothesis and only the standard
axioms (`propext`, `Classical.choice`, `Quot.sound`).

> **Correction (16 December 2026): prior work by Pasten.** The existential definability of multiplication from + and σ,
> and from + with the primes and the squares, is not new. H. Pasten, *Arithmetic problems around the ABC conjecture and
> connections with logic* (PhD thesis, Queen's University, 2014), Chapter 8, proves that multiplication is
> positive-existentially definable over ℤ from +, the squares and the primes (Theorem 195), and deduces the same from +
> and the divisor function, or + and σ (Corollary 197, with σ(n) = 0 for n ≤ 0). So the undecidability of systems of
> (+, σ)-equations, and Theorem C of the article (primes and squares, and τ), were known. Our literature search of
> December 2026 missed this, and the article's statement that Theorems A and C had not appeared in the literature is
> withdrawn. The two proofs use σ in the same two ways (σ(n) = n + 1 for primes, parity for odd squares). Both certify a
> lower bound from primes near a given size. Pasten then pins squares with a three-term lemma (his Theorem 193), and the
> article with the anchoring lemma. The statements here are over ℕ and the positive integers rather than over ℤ.
> What may remain ours (not claimed until a new, dated search is done): the single-equation theorem (no algorithm for a
> single (+, σ)-equation, already with σ nested at most twice). The Lean formalization of DPRM is not new in substance:
> complete formal proofs of DPRM were given earlier in Coq, in Isabelle, and in Lean 4 with Mathlib (Freer), as the article states.

## 1. Main result: equations in + and σ are undecidable

σ(n) is the sum of the divisors of n.

```lean
theorem PSH10.single_undecidable : ¬ ComputablePred EqSolvable
theorem PSH10.flat_undecidable : ¬ ComputablePred FlatSolvable
```

**Single equations** (`single_undecidable`). No algorithm decides whether a single equation s = t,
where s and t are terms built from variables, numerals, + and σ, has a solution in natural numbers
(with σ(0) = 0). This is the form in which Hilbert posed his tenth problem: one equation, not a
system. Equations are data: pairs of terms, coded by an explicit Gödel numbering
(`PSH10.Tm.encodeNat`). The same holds over the positive integers with positive numerals, where the
numeral `num c` denotes c + 1 (`single_pos_undecidable`), and already for equations in which σ is nested at most twice
(`single_depth_two_undecidable`, `single_pos_depth_two_undecidable`).

**Systems of atomic equations** (`flat_undecidable`). No algorithm decides whether a finite system of
equations of the forms x + y = z, x = c and σ(x) = y has a solution in natural numbers, or in
positive integers (`flat_pos_undecidable`; positive numerals, so no convention for σ(0) is
involved). Systems are given as data, as lists of such equations, coded by Mathlib's standard
`Primcodable` instances.

The two forms are linked by `PSH10.single_of_system`: every finite system of equations in + and σ
has the same solutions as one equation with one extra variable per equation of the system, and
`PSH10.flat_reduces_to_single` is a computable reduction from flat systems to single equations.

Also proved: one fixed system with a parameter, with terms built freely from +, σ and numerals, whose
solvability, finiteness of solutions, and solvability in positive integers are not computable
(`PSH10.plusSigma_undecidable`, `plusSigma_finiteness_undecidable`, `plusSigma_positive_undecidable`);
and every computably enumerable set is the projection of the solution set of a finite +σ system
(`PSH10.plusSigma_re`, `plusSigma_re_normal`), and is also defined by a single equation with a numeral
parameter (`PSH10.single_re`; `PSH10.single_param_undecidable` is the single-equation form of the
parametrized theorem).

The proof is elementary. σ(n) = n + 1 picks out the primes, and "n odd and σ(n) odd" picks out the odd
squares. A prime window gives q ↦ q² on primes. The anchoring lemma (`PlusSigma.anchor`): if X ≥ r² is
an odd square, x ≤ 2r + 2, and X + 4x + 4 is an odd square, then X = x². With a prime r > 4h it pins
(r + 2h)² and (r + 4h)², and 8h² = r² + (r + 4h)² − 2(r + 2h)². So squaring, and hence multiplication,
is existentially definable from + and σ, and the DPRM theorem finishes.

From systems to one equation: σ(2n) = 2σ(n) + σ(m), where m is the odd part of n, so
σ(2n) ≥ 2σ(n) + 1 for every n ≥ 1, with equality exactly when n is a power of 2
(`PlusSigma.P2L_eq_P2R_iff`). Two powers of 2 add up to a power of 2 only when they are equal, so
a = b exactly when some c makes a + c + 1, b + c + 1 and their sum powers of 2
(`PlusSigma.eq_of_GadL_eq_GadR`). Each equation of a system becomes three such tests, and because
all the test inequalities point the same way, their sum is an equality only when each one is.

**Other structures** (`PlusSigmaH10/FlatLanguages.lean`). The proof uses σ only to recognize primes
and odd squares. In any language with +, numerals and finitely many binary relations that defines
those two sets, multiplication is existentially definable (`FlatLang.mulDef_of_primes_oddSq`) and
solvability of systems is undecidable (`FlatLang.undecidable_of_mulDef`). Hence no algorithm decides
systems in ⟨ℕ; +, primes, squares⟩ (`FlatLang.primeSq_undecidable`), in ⟨ℤ; +, primes, squares⟩
(`FlatLang.primeSqInt_undecidable`), or in ⟨ℕ; +, τ⟩ with τ the number of divisors
(`FlatLang.tau_undecidable`), also with nested terms such as τ(τ(x) + y)
(`FlatLang.primeSqTerm_undecidable`, `FlatLang.tauTerm_undecidable`,
`FlatLang.primeSqTermInt_undecidable`). With the squares alone, undecidability would follow from a positive
answer to Büchi's problem, which Vojta (Contemp. Math. 270, 2000) showed follows from the Bombieri–Lang
conjecture; for the range of any integer-valued polynomial of degree at least 2,
Pasten and Vidaux (Israel J. Math. 216, 2016) derive existential definability of multiplication from a
conjecture of Caporaso, Harris and Mazur. Cégielski, Richard and Vsemirnov (arXiv:math/0609554, 2006) show
that multiplication is existentially definable from +, 1 and x ↦ x·f(x) for every f in a class they define.

The full argument fits on one page: [docs/proof.md](docs/proof.md).
The article, with full proofs and references: [paper/plus-sigma.pdf](paper/plus-sigma.pdf) (LaTeX source
[paper/plus-sigma.tex](paper/plus-sigma.tex)).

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
proves what the +σ results need on top of it: Davis's bounded universal quantifier theorem
(`DPRM.forall_lt_dioph`), primitive recursive functions are Diophantine (`DPRM.primrec_dioph`), r.e.
sets are Diophantine (`DPRM.re_dioph`), and Hilbert's tenth problem (`DPRM.hilbert_tenth`), in the
unary form and in one direction. Showcase file: [`PlusSigmaH10/DPRM.lean`](PlusSigmaH10/DPRM.lean).

**Prior work.** This is not the first DPRM in Lean. Cameron Freer's
[hilbert10](https://github.com/cameronfreer/hilbert10) (public since August 2026, release v1.0.0)
proves DPRM in Lean 4 with Mathlib in a stronger form: both directions, for predicates on tuples,
together with Hilbert's tenth problem over ℕ and over ℤ, the degree-four case and a universal
polynomial. Our proof was written independently. The full DPRM theorem had also been formalized in Coq
(Larchey-Wendling and Forster), Isabelle (Bayer et al.) and Mizar (Pąk). Checked 10 December 2026.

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

   `lake build` compiles the twelve files of this library (a few minutes) and should end with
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
| `PlusSigmaH10/FlatLanguages.lean` | Flat languages; primes and squares; the number of divisors; ℤ |
| `PlusSigmaH10/NestedTerms.lean` | Theorem C with nested terms; φ(2n) ≤ n |
| `PlusSigmaH10/SingleEquation.lean` | Powers of two from σ; every system is one equation; single equations are undecidable |
| `CheckAxioms.lean` | Prints the axioms of the main theorems |
| `docs/proof.md` | The proof on one page |
| `paper/plus-sigma.tex`, `paper/plus-sigma.pdf` | The article (LaTeX source and PDF) |
| `LICENSE`, `paper/LICENSE` | Apache 2.0 for the code; CC BY 4.0 for the article and docs |
| `CLAUDE.md` | Rules for AI-assisted development of this repository |
| `scripts/cloud-setup.sh` | Toolchain setup for a Claude Code cloud environment |

## What is not claimed

* First-order (as opposed to existential) definability of multiplication from + and σ, and from
  + and τ, is not new: an odd number is a square exactly when σ of it is odd, and + with the
  squares defines × (Putnam, J. Symbolic Logic 22, 1957). Both structures are listed in I. Korec,
  *A list of arithmetical structures complete with respect to the first-order definability*,
  Theoret. Comput. Sci. 257 (2001), items 3.8 and 3.9 of Section 2. Those definitions use universal
  quantifiers; the results here concern the existential fragment.
* The DPRM statement is the unary form (predicates on ℕ); the form for subsets of ℕᵏ follows by
  pairing but is not stated, and the converse (Diophantine ⇒ r.e.) is not formalized.
* `plusSigma_re` and `single_re` are one direction only.
* The systems and equations are obtained through existential statements; none is printed.
* The single equations produced apply σ to terms that themselves contain σ (nesting depth 2,
  `PSH10.depth_collapse_le`). Nothing is claimed about *single* equations in which σ is applied
  only to σ-free terms (depth 1); that class contains the odd perfect number equation, and whether it
  is decidable is not settled here (no literature search on this question yet). Systems of depth 1
  are undecidable (`flat_undecidable`).
* The theorem says nothing about any particular equation, such as the odd perfect number question.
* Theorem C is formalized for finite systems of formulas with arbitrary terms
  (`PlusSigmaH10/NestedTerms.lean`); the general form is for unary or binary relations. Over ℤ,
  undecidability is proved; existential definability of multiplication is claimed only over ℕ.
* That a consistent theory extending Peano arithmetic cannot prove the unsolvability of some
  single equation (second part of Corollary 8.4 of the article) is a standard consequence of
  `PSH10.single_re` and is not formalized.

## Open questions

* **Single equations of depth 1** (not settled here). Is solvability undecidable for single equations
  in which σ is applied only to σ-free terms, that is, equations a₁σ(L₁) + ⋯ + aₖσ(Lₖ) = L₀ with
  integer coefficients aᵢ and affine forms Lᵢ with non-negative coefficients? (With nesting depth 2 it is undecidable:
  `single_depth_two_undecidable`.)
  The odd perfect number equation σ(2y + 1) = 4y + 2 is of this kind, and so is
  σ(2Q) + σ(Q + 1) = 2σ(Q) + Q + 3, whose solutions are exactly the powers of 2 with Q + 1 prime
  (`PlusSigma.fermat_equation_iff`; Q + 1 is then 2 or a Fermat prime, and a seventh solution would
  be a new Fermat prime).
* **Büchi's problem, logical half.** Büchi's problem asks whether long sequences of squares with
  constant second difference 2 must be consecutive; a positive answer would make equations in + and the
  squares undecidable. By the anchoring lemma, it would be
  enough to certify existentially, from + and the squares alone, a lower bound X ≥ r² for unboundedly
  many r.
* **Finiteness.** Is "the system has only finitely many solutions" Σ₂-complete for +σ systems? (For
  ordinary Diophantine equations this is open.)

## Developments since publication (added 16 December 2026)

The results above were proved 8–10 December 2026 and do not depend on anything below. The items concern the open
questions and remarks above. All are unrefereed preprints with Lean verification reported by their authors.

* **Büchi's problem.** OpenAI, *Vojta's conjecture and strong Bombieri–Lang* (11 December 2026), proves the strong
  Bombieri–Lang conjecture. By Vojta (Contemp. Math. 270, 2000, Theorem 0.5), Büchi's problem then has a positive answer,
  with a length that is not explicit. So the open question "Büchi's problem, logical half" is answered: equations in +
  and the squares are undecidable. Pasten and Vidaux note that their hypothesis (a bound on the rational points of curves of
  genus g ≥ 2 depending only on g and the degree of the number field) follows from the Bombieri–Lang conjecture, by
  Pacelli (Duke Math. J. 88, 1997). So their theorem cited above also no longer needs a conjecture: for every
  integer-valued polynomial of degree at least 2, multiplication is positive-existentially definable from + and its
  range.
  Combined with the parity of σ on odd numbers, a positive answer to Büchi's problem also gives a second route to
  existential definability of multiplication in ⟨ℕ; +, σ⟩. The proofs in this repository are elementary and use none
  of these results.
* **Finiteness.** OpenAI, *Single-fold Diophantine representations* (24 September 2026), proves Matiyasevich's single-fold
  conjecture. By Davis's argument (Proc. AMS 35, 1972), "the equation has only finitely many solutions" is then
  Σ₂-complete for ordinary Diophantine equations. So the remark "for ordinary Diophantine equations this is open" is
  superseded. The question for +σ systems remains open here.

## License

The Lean code and the rest of this repository are licensed under the Apache License 2.0
([LICENSE](LICENSE)), the license used by Mathlib. The article in `paper/` and the documentation in
`docs/` are licensed under CC BY 4.0 ([paper/LICENSE](paper/LICENSE)). Copyright 2026 David R. Jones.

## Provenance

The theorem was first proved on 8 December 2026 through the Green–Tao theorem on linear equations in
primes, with Green–Tao as a stated hypothesis in Lean. On 9 December the anchoring lemma made the proof
elementary and removed the hypothesis. The single-equation theorem was proved on 10 December 2026.
Independent reviews by fresh AI agents checked the proofs, the Lean statements, the decision-problem
formalization and the single-equation module (the last on 10 December 2026); none found a serious
error. The results, proofs, Lean formalization and article were developed with substantial assistance
from the AI system Claude (Anthropic); David R. Jones, an amateur with a background in software
engineering, directed and checked the work and is responsible for its content.
