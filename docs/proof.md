# The proof on one page

All variables range over the natural numbers ℕ = {0, 1, 2, …}. σ(n) is the sum of the divisors of n
(σ(0) = 0). Every step below is proved in Lean; the Lean name is given with each step.

**Step 1, primes** (`PlusSigma.primeS_iff`). σ(n) = n + 1 exactly when n is prime: the divisors of n
other than n sum to 1 exactly when 1 is the only one.

**Step 2, odd squares** (`PlusSigma.oddSq_iff`). For odd n, σ(n) is odd exactly when n is a square. All
divisors of n are odd, so σ(n) has the parity of the number of divisors, which is odd exactly for
squares. So `OddSq(n) :⟺ ∃ j k [n = 2j + 1 ∧ σ(n) = 2k + 1]` defines the odd squares.

**Step 3, the prime window** (`PlusSigma.psq_iff`). For a prime q ≥ 7, the only odd square y such
that y + 8q and y + 16q + 8 are odd squares is (2q − 1)². Indeed, y = a² and y + 8q = b² with a, b odd
give ((b − a)/2)·((b + a)/2) = 2q, so a = 2q − 1 or a = q − 2; for a = q − 2 the third number is
q² + 12q + 12, strictly between (q + 5)² and (q + 6)². With 4Y + 1 = y + 4q this gives Y = q². So
q ↦ q² is existentially definable on primes q ≥ 7.

**Step 4, the anchoring lemma** (`PlusSigma.anchor`). Let x ≤ 2r + 2. If X is an odd square with
X ≥ r² and X + 4x + 4 is an odd square, then X = x². Write X = a² and X + 4x + 4 = b² with a, b odd,
a ≥ r, and b = a + 2k with k ≥ 1. Then k(a + k) = x + 1. If k ≥ 2 then x + 1 ≥ 2(a + 2) ≥ 2r + 4,
which is impossible; so k = 1 and a = x. In words: a square that is known to be at least r², and
whose root is known up to a factor of two, is pinned exactly by the next odd square. The bound
x ≤ 2r + 2 cannot be improved (r = 5, x = 13, X = 25).

**Step 5, squaring** (`PlusSigma.Sq`, `PlusSigma.sq_iff`).

    Sq(h, H) :⟺ ∃ r R X X′ [ r is a prime ≥ 7 with R = r² (Step 3) ∧ r > 4h
                 ∧ OddSq(X)  ∧ X  ≥ R ∧ OddSq(X  + 4(r + 2h) + 4)
                 ∧ OddSq(X′) ∧ X′ ≥ R ∧ OddSq(X′ + 4(r + 4h) + 4)
                 ∧ 8H + 2X = R + X′ ]

Sound: by Step 4 with x = r + 2h and x = r + 4h (both ≤ 2r), X = (r + 2h)² and X′ = (r + 4h)², and
R + X′ − 2X = r² + (r + 4h)² − 2(r + 2h)² = 8h². Complete: take any prime r ≥ 4h + 7 (Euclid).

**Step 6, multiplication** (`PlusSigma.Mul`, `PlusSigma.mul_iff`). z = xy exactly when
∃ a b c [Sq(x + y, a) ∧ Sq(x, b) ∧ Sq(y, c) ∧ a = b + c + 2z].

Inequalities u ≤ v are written ∃k (u + k = v), so multiplication is the projection of the solution set
of a finite system of equations in +, σ and numerals (`PSH10.mulDef`).

**Step 7, undecidability.** By the DPRM theorem (`DPRM.dprm`, proved in this repository on top of
Mathlib's `pow_dioph`), every computably enumerable set is Diophantine, and some Diophantine set is not
decidable (`DPRM.hilbert_tenth_unsolvable`). Replacing each product in a Diophantine equation by
Step 6 turns it into an equivalent finite system of equations in + and σ. Hence no algorithm decides
solvability of such systems (`PSH10.plusSigma_undecidable`). With systems given as data, as lists of
atomic equations x + y = z, x = c, σ(x) = y, the statement is `PSH10.flat_undecidable`; over the
positive integers it is `PSH10.flat_pos_undecidable`.

**What the proof uses.** Beyond DPRM: the divisor characterization of primes, the parity of σ on odd
numbers, the factorizations of 2q for a prime q, and the infinitude of primes. Nothing analytic.

**What the theorem does not say.** It says nothing about any particular equation. The odd perfect
number question (∃n odd with σ(n) = 2n) is one +σ sentence; the theorem neither settles it nor shows it
undecidable or independent of ZFC.
