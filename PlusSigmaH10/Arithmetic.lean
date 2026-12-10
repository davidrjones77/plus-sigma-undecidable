import Mathlib

/-!
# Primes, odd squares and the prime window, from `+` and `σ`

* `PlusSigma.primeS_iff` — `σ(n) = n + 1` iff `n` is prime.
* `PlusSigma.oddSq_iff` — `n` odd and `σ(n)` odd iff `n` is an odd square.
* `PlusSigma.psq_iff` — the prime window: `Y = q²` for primes `q ≥ 7`, from `+` and `σ`.
-/

open ArithmeticFunction Finset

namespace PlusSigma

section Sigma

lemma odd_prod_iff {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) :
    Odd (∏ i ∈ s, f i) ↔ ∀ i ∈ s, Odd (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.odd_mul, ih, Finset.forall_mem_insert]

lemma isSquare_iff_even_factorization {n : ℕ} (hn : n ≠ 0) :
    IsSquare n ↔ ∀ p, Even (n.factorization p) := by
  constructor
  · rintro ⟨r, rfl⟩ p
    have hr : r ≠ 0 := by rintro rfl; exact hn (by simp)
    rw [Nat.factorization_mul hr hr, Finsupp.add_apply]
    exact ⟨_, rfl⟩
  · intro h
    let g : ℕ →₀ ℕ := Finsupp.mapRange (fun k => k / 2) (by simp) n.factorization
    have hg : ∀ p ∈ g.support, p.Prime := by
      intro p hp
      rw [Finsupp.mem_support_iff] at hp
      have h0 : n.factorization p ≠ 0 := by
        intro h0; apply hp; simp [g, h0]
      have hmem : p ∈ n.primeFactors := by
        rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr h0
      exact Nat.prime_of_mem_primeFactors hmem
    have hr : g.prod (· ^ ·) ≠ 0 := by
      rw [Finsupp.prod]
      exact Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hg p hp).ne_zero
    refine ⟨g.prod (· ^ ·), ?_⟩
    apply Nat.eq_of_factorization_eq hn (mul_ne_zero hr hr)
    intro p
    rw [Nat.factorization_mul hr hr, Finsupp.add_apply, Nat.prod_pow_factorization_eq_self hg]
    simp only [g, Finsupp.mapRange_apply]
    obtain ⟨k, hk⟩ := h p
    omega

/-- For odd `n`, `σ(n)` is odd exactly when `n` is a square. -/
theorem odd_sigma_iff_isSquare {n : ℕ} (hn : Odd n) : Odd (sigma 1 n) ↔ IsSquare n := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  rw [sigma_one_apply, Finset.odd_sum_iff_odd_card_odd]
  have hfil : ({x ∈ n.divisors | Odd x} : Finset ℕ) = n.divisors :=
    Finset.filter_true_of_mem fun d hd => Odd.of_dvd_nat hn (Nat.dvd_of_mem_divisors hd)
  rw [hfil, Nat.card_divisors hn0, odd_prod_iff, isSquare_iff_even_factorization hn0]
  constructor
  · intro h p
    by_cases hp : p ∈ n.primeFactors
    · obtain ⟨k, hk⟩ := h p hp
      exact ⟨k, by omega⟩
    · have h0 : n.factorization p = 0 := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hp
        exact hp
      rw [h0]; exact ⟨0, rfl⟩
  · intro h p _
    obtain ⟨k, hk⟩ := h p
    exact ⟨k, by omega⟩

/-- Odd squares, defined from `+` and `σ` only. -/
def OddSq (n : ℕ) : Prop := ∃ j k : ℕ, n = 2 * j + 1 ∧ sigma 1 n = 2 * k + 1

theorem oddSq_iff {n : ℕ} : OddSq n ↔ Odd n ∧ IsSquare n := by
  constructor
  · rintro ⟨j, k, hj, hk⟩
    have hn : Odd n := ⟨j, hj⟩
    exact ⟨hn, (odd_sigma_iff_isSquare hn).1 ⟨k, hk⟩⟩
  · rintro ⟨hn, hsq⟩
    obtain ⟨j, hj⟩ := hn
    obtain ⟨k, hk⟩ := (odd_sigma_iff_isSquare ⟨j, hj⟩).2 hsq
    exact ⟨j, k, hj, hk⟩

theorem oddSq_sq {r : ℕ} (hr : Odd r) : OddSq (r ^ 2) :=
  oddSq_iff.2 ⟨by rw [pow_two]; exact hr.mul hr, ⟨r, by ring⟩⟩


end Sigma

/-! ## Primes from σ -/

/-- Primes, defined from `+` and `σ`. -/
def PrimeS (n : ℕ) : Prop := sigma 1 n = n + 1

theorem primeS_iff (n : ℕ) : PrimeS n ↔ n.Prime := by
  unfold PrimeS
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.not_prime_zero]
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    ← Nat.sum_properDivisors_eq_one_iff_prime]
  constructor <;> intro h <;> omega

/-! ## The prime window -/

/-- `Y = q²` for a prime `q ≥ 7`, defined from `+` and `σ`. -/
def PSq (q Y : ℕ) : Prop :=
  PrimeS q ∧ (∃ k, q = k + 7) ∧
    ∃ y, OddSq y ∧ OddSq (y + 8 * q) ∧ OddSq (y + 16 * q + 8) ∧ 4 * Y + 1 = y + 4 * q

theorem odd_sq_root {n : ℕ} (h : OddSq n) : ∃ i, n = (2 * i + 1) ^ 2 := by
  obtain ⟨hodd, r, hr⟩ := oddSq_iff.1 h
  have hro : Odd r := by
    rw [hr] at hodd; exact (Nat.odd_mul.1 hodd).1
  obtain ⟨i, hi⟩ := hro
  exact ⟨i, by rw [hr, hi]; ring⟩

/-- Soundness of the window, no hypothesis. -/
theorem window_eq {q y : ℕ} (hq : q.Prime) (h7 : 7 ≤ q) (h0 : OddSq y) (h1 : OddSq (y + 8 * q))
    (h2 : OddSq (y + 16 * q + 8)) : y + 4 * q = 4 * q ^ 2 + 1 := by
  obtain ⟨i, hi⟩ := odd_sq_root h0
  obtain ⟨j, hj⟩ := odd_sq_root h1
  obtain ⟨l, hl⟩ := odd_sq_root h2
  -- (2j+1)^2 - (2i+1)^2 = 8q, so (j - i)(i + j + 1) = 2q
  have hji : i < j := by
    by_contra hc
    push_neg at hc
    have : (2 * j + 1) ^ 2 ≤ (2 * i + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hq0 := hq.pos
    nlinarith
  obtain ⟨c, rfl⟩ : ∃ c, j = i + c := ⟨j - i, by omega⟩
  have hcd : c * (2 * i + c + 1) = 2 * q := by nlinarith
  have hc0 : 0 < c := by omega
  -- c divides 2q
  have hdvd : c ∣ 2 * q := ⟨2 * i + c + 1, hcd.symm⟩
  obtain ⟨k₁, k₂, hk₁, hk₂, hk⟩ := Nat.dvd_mul.1 hdvd
  have hc : c = 1 ∨ c = 2 ∨ c = q ∨ c = 2 * q := by
    rcases (Nat.dvd_prime Nat.prime_two).1 hk₁ with rfl | rfl <;>
      rcases (Nat.dvd_prime hq).1 hk₂ with rfl | rfl <;> omega
  rcases hc with rfl | rfl | rfl | rfl
  · -- c = 1: i = q - 1
    have : i = q - 1 := by omega
    subst this
    obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hi
    rw [hi]; ring
  · -- c = 2: then y = (q-2)^2 and the third number is not a square
    have hq2 : 2 * i + 3 = q := by omega
    have hsq : (2 * l + 1) ^ 2 = q ^ 2 + 12 * q + 12 := by
      rw [← hl, hi, ← hq2]; ring
    rcases Nat.lt_or_ge (2 * l + 1) (q + 6) with h | h
    · have h' : 2 * l + 1 ≤ q + 5 := by omega
      have : (2 * l + 1) ^ 2 ≤ (q + 5) ^ 2 := Nat.pow_le_pow_left h' 2
      nlinarith
    · have : (q + 6) ^ 2 ≤ (2 * l + 1) ^ 2 := Nat.pow_le_pow_left h 2
      nlinarith
  · -- c = q: q (2i + q + 1) = 2q forces 2i + q + 1 = 2
    have h' := Nat.eq_of_mul_eq_mul_left hq.pos (hcd.trans (mul_comm _ _))
    omega
  · -- c = 2q: impossible
    have : (2 * q) * (2 * i + 2 * q + 1) = (2 * q) * 1 := by linarith
    have := Nat.eq_of_mul_eq_mul_left (by have := hq.pos; omega) this
    omega

theorem psq_iff (q Y : ℕ) : PSq q Y ↔ q.Prime ∧ 7 ≤ q ∧ Y = q ^ 2 := by
  constructor
  · rintro ⟨hp, ⟨k, hk⟩, y, h0, h1, h2, he⟩
    have hq := (primeS_iff q).1 hp
    have h7 : 7 ≤ q := by omega
    have := window_eq hq h7 h0 h1 h2
    refine ⟨hq, h7, ?_⟩
    nlinarith
  · rintro ⟨hq, h7, rfl⟩
    refine ⟨(primeS_iff q).2 hq, ⟨q - 7, by omega⟩, (2 * q - 1) ^ 2, ?_, ?_, ?_, ?_⟩
    · exact oddSq_sq ⟨q - 1, by omega⟩
    · have : (2 * q - 1) ^ 2 + 8 * q = (2 * q + 1) ^ 2 := by
        obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
        simp only [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]; ring
      rw [this]; exact oddSq_sq ⟨q, by ring⟩
    · have : (2 * q - 1) ^ 2 + 16 * q + 8 = (2 * q + 3) ^ 2 := by
        obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
        simp only [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]; ring
      rw [this]; exact oddSq_sq ⟨q + 1, by ring⟩
    · obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
      simp only [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]; ring

end PlusSigma
