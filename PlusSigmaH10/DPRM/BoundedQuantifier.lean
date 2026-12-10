import Mathlib

/-!
# DPRM, part 1: the bounded universal quantifier theorem

Binomial coefficients, factorials and products of arithmetic progressions are Diophantine; Davis's
bounded universal quantifier theorem `DPRM.forall_lt_dioph`. Built on Mathlib's `Dioph` and
`pow_dioph` (exponentiation is Diophantine, Carneiro).
-/

open ArithmeticFunction Finset

/-!
# DPRM, step 1a: binomial coefficients are Diophantine

`choose n k` is the `k`-th digit of `(u + 1)^n` in base `u = 2^n + 1`.
-/

open Finset

namespace DPRM

/-- Digit extraction: for digits `a j < u`, the `k`-th base-`u` digit of `Σ_{j<n} a j u^j` is `a k`. -/
theorem digit_extract (u : ℕ) (hu : 0 < u) :
    ∀ (k n : ℕ) (a : ℕ → ℕ), (∀ j, a j < u) →
      (∑ j ∈ range n, a j * u ^ j) / u ^ k % u = if k < n then a k else 0 := by
  intro k
  induction k with
  | zero =>
    intro n a ha
    cases n with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ']
      simp only [pow_zero, mul_one, Nat.div_one, if_pos (Nat.succ_pos m)]
      have : ∑ j ∈ range m, a (j + 1) * u ^ (j + 1) = u * ∑ j ∈ range m, a (j + 1) * u ^ j := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      rw [this, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha 0)]
  | succ k ih =>
    intro n a ha
    cases n with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ']
      have : ∑ j ∈ range m, a (j + 1) * u ^ (j + 1) = u * ∑ j ∈ range m, a (j + 1) * u ^ j := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      rw [this, pow_zero, mul_one, pow_succ', ← Nat.div_div_eq_div_mul]
      have hdiv : (u * ∑ j ∈ range m, a (j + 1) * u ^ j + a 0) / u =
          ∑ j ∈ range m, a (j + 1) * u ^ j := by
        rw [add_comm, Nat.add_mul_div_left _ _ hu, Nat.div_eq_of_lt (ha 0), zero_add]
      rw [hdiv, ih m (fun j => a (j + 1)) (fun j => ha (j + 1))]
      by_cases h : k < m
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]

/-- `choose n k = ((u + 1)^n / u^k) % u` with `u = 2^n + 1`. -/
theorem choose_eq_digit (n k : ℕ) :
    n.choose k = ((2 ^ n + 1 + 1) ^ n / (2 ^ n + 1) ^ k) % (2 ^ n + 1) := by
  set u := 2 ^ n + 1
  have hu : 0 < u := by positivity
  have hexp : (u + 1) ^ n = ∑ j ∈ range (n + 1), n.choose j * u ^ j := by
    rw [add_pow]; apply Finset.sum_congr rfl; intro j _; simp; ring
  have hlt : ∀ j, n.choose j < u := fun j => Nat.lt_succ_of_le (Nat.choose_le_two_pow n j)
  rw [hexp, digit_extract u hu k (n + 1) (fun j => n.choose j) hlt]
  split_ifs with h
  · rfl
  · exact Nat.choose_eq_zero_of_lt (by omega)

open Dioph in
/-- **Binomial coefficients are Diophantine.** -/
theorem choose_dioph {α : Type} {f g : (α → ℕ) → ℕ} (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v => (f v).choose (g v) := by
  have h2 : DiophFn fun v : α → ℕ => 2 ^ f v := pow_dioph (const_dioph 2) df
  have hu : DiophFn fun v : α → ℕ => 2 ^ f v + 1 := add_dioph h2 (const_dioph 1)
  have hu1 : DiophFn fun v : α → ℕ => 2 ^ f v + 1 + 1 := add_dioph hu (const_dioph 1)
  have hA : DiophFn fun v : α → ℕ => (2 ^ f v + 1 + 1) ^ f v := pow_dioph hu1 df
  have hB : DiophFn fun v : α → ℕ => (2 ^ f v + 1) ^ g v := pow_dioph hu dg
  have hC := mod_dioph (div_dioph hA hB) hu
  have e : (fun v => (f v).choose (g v)) =
      fun v => (2 ^ f v + 1 + 1) ^ f v / (2 ^ f v + 1) ^ g v % (2 ^ f v + 1) := by
    funext v; exact choose_eq_digit _ _
  rw [e]; exact hC


/-! ## Step 1b: factorials are Diophantine -/

theorem pow_le_desc (r : ℕ) : ∀ n, n ≤ r →
    r ^ (n + 1) ≤ r * r.descFactorial n + n ^ 2 * r ^ n := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have h := ih (by omega)
    have hd : r.descFactorial n ≤ r ^ n := Nat.descFactorial_le_pow r n
    rw [Nat.descFactorial_succ]
    have hrn : r - n + n = r := by omega
    set d := r.descFactorial n
    set A := r ^ n
    have e1 : r ^ (n + 1 + 1) = r * r ^ (n + 1) := by ring
    have e2 : r ^ (n + 1) = r * A := by ring
    rw [e1, e2]
    rw [e2] at h
    -- r * (r * A) ≤ r * ((r - n) * d) + (n+1)^2 * (r * A)
    have key : r * d = (r - n) * d + n * d := by rw [← add_mul, hrn]
    have s1 : r * (r * A) ≤ r * (r * d) + n ^ 2 * (r * A) := by
      have := Nat.mul_le_mul_left r h; nlinarith [this]
    have s2 : r * (r * d) = r * ((r - n) * d) + n * (r * d) := by
      calc r * (r * d) = r * ((r - n) * d + n * d) := by rw [← key]
        _ = r * ((r - n) * d) + n * (r * d) := by ring
    have s3 : n * (r * d) ≤ n * (r * A) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd)
    have s4 : n * (r * A) + n ^ 2 * (r * A) ≤ (n + 1) ^ 2 * (r * A) := by
      have : n + n ^ 2 ≤ (n + 1) ^ 2 := by nlinarith
      nlinarith [Nat.mul_le_mul_right (r * A) this]
    omega

/-- `n! = ⌊rⁿ / C(r, n)⌋` once `r > (n! + 1) n²` and `r ≥ n`. -/
theorem factorial_eq_div (n r : ℕ) (hr : (n.factorial + 1) * n ^ 2 < r) (hrn : n ≤ r) :
    n.factorial = r ^ n / r.choose n := by
  have hC : 0 < r.choose n := Nat.choose_pos hrn
  have hD : r.descFactorial n = n.factorial * r.choose n := Nat.descFactorial_eq_factorial_mul_choose r n
  symm
  apply Nat.div_eq_of_lt_le
  · rw [← hD]; exact Nat.descFactorial_le_pow r n
  · -- rⁿ < (n! + 1) C(r, n)
    have hP := pow_le_desc r n hrn
    set A := r ^ n
    set F := n.factorial
    set C := r.choose n
    have hr0 : 0 < r := lt_of_le_of_lt (Nat.zero_le _) hr
    have hA : 0 < A := pow_pos hr0 n
    have hF : 0 < F := Nat.factorial_pos n
    rw [hD] at hP
    have hpA : r ^ (n + 1) = r * A := by rw [pow_succ]; ring
    rw [hpA] at hP
    -- r * A ≤ r * (F * C) + n^2 * A, and r > (F+1) n^2
    have h1 : F * (r * A) ≤ F * (r * (F * C)) + F * (n ^ 2 * A) := by
      have := Nat.mul_le_mul_left F hP; nlinarith [this]
    by_contra hcon
    push_neg at hcon
    -- (F+1) * C ≤ A
    have h2 : r * (F * ((F + 1) * C)) ≤ r * (F * A) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcon)
    have h3 : (F + 1) * n ^ 2 * A < r * A := Nat.mul_lt_mul_of_pos_right hr hA
    nlinarith [h1, h2, h3]

open Dioph in
/-- **Factorials are Diophantine.** -/
theorem factorial_dioph {α : Type} {f : (α → ℕ) → ℕ} (df : DiophFn f) :
    DiophFn fun v => (f v).factorial := by
  have hr : DiophFn fun v : α → ℕ => 2 * f v ^ (f v + 2) + 1 :=
    add_dioph (mul_dioph (const_dioph 2) (pow_dioph df (add_dioph df (const_dioph 2)))) (const_dioph 1)
  have h := div_dioph (pow_dioph hr df) (choose_dioph hr df)
  have e : (fun v => (f v).factorial) =
      fun v => (2 * f v ^ (f v + 2) + 1) ^ f v / (2 * f v ^ (f v + 2) + 1).choose (f v) := by
    funext v
    apply factorial_eq_div
    · set n := f v
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0]; simp
      · have hfl : n.factorial ≤ n ^ n := Nat.factorial_le_pow n
        have h1 : 1 ≤ n ^ n := Nat.one_le_pow _ _ h0
        have : (n.factorial + 1) * n ^ 2 ≤ 2 * n ^ n * n ^ 2 := by
          apply Nat.mul_le_mul_right; omega
        have e2 : 2 * n ^ n * n ^ 2 = 2 * n ^ (n + 2) := by ring
        omega
    · set n := f v
      have : n ≤ n ^ (n + 2) := by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · rw [h0]; simp
        · calc n = n ^ 1 := (pow_one n).symm
            _ ≤ n ^ (n + 2) := Nat.pow_le_pow_right h0 (by omega)
      omega
  rw [e]; exact h


/-! ## Step 1c: products of arithmetic progressions -/

/-- `∏_{k<y} (a + b(k+1))`. -/
def prodAP (a b y : ℕ) : ℕ := ∏ k ∈ range y, (a + b * (k + 1))

theorem prod_succ_eq_desc (q y : ℕ) : ∏ k ∈ range y, (q + (k + 1)) = (q + y).descFactorial y := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [Finset.prod_range_succ, ih, show q + (y + 1) = (q + y) + 1 by ring,
      Nat.succ_descFactorial_succ]
    ring

theorem prodAP_lt (a b y : ℕ) (hb : 1 ≤ b) : prodAP a b y < b * (a + b * y) ^ y + 1 := by
  have h1 : prodAP a b y ≤ (a + b * y) ^ y := by
    have := Finset.prod_le_pow_card (range y) (fun k => a + b * (k + 1)) (a + b * y) (by
      intro k hk; simp only [Finset.mem_range] at hk
      have : k + 1 ≤ y := hk
      show a + b * (k + 1) ≤ a + b * y
      have := Nat.mul_le_mul_left b this; omega)
    simpa [prodAP] using this
  have h2 : (a + b * y) ^ y ≤ b * (a + b * y) ^ y := Nat.le_mul_of_pos_left _ hb
  omega

/-- `b^y · y! · C(q+y, y) = ∏_{k<y} (bq + b(k+1))`. -/
theorem prodAP_key (b q y : ℕ) :
    b ^ y * (y.factorial * (q + y).choose y) = ∏ k ∈ range y, (b * q + b * (k + 1)) := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose, ← prod_succ_eq_desc]
  rw [show b ^ y = ∏ _k ∈ range y, b by simp, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro k _; ring

theorem prodAP_iff (a b y z : ℕ) (hb : 1 ≤ b) :
    z = prodAP a b y ↔ ∃ q : ℕ, b * q ≡ a [MOD b * (a + b * y) ^ y + 1] ∧
      z ≡ b ^ y * (y.factorial * (q + y).choose y) [MOD b * (a + b * y) ^ y + 1] ∧
      z < b * (a + b * y) ^ y + 1 := by
  set M := b * (a + b * y) ^ y + 1
  have hcong : ∀ q, b * q ≡ a [MOD M] →
      b ^ y * (y.factorial * (q + y).choose y) ≡ prodAP a b y [MOD M] := by
    intro q hq
    rw [prodAP_key]
    unfold prodAP
    unfold Nat.ModEq
    rw [Finset.prod_nat_mod, Finset.prod_nat_mod (range y) M (fun k => a + b * (k + 1))]
    congr 1; apply Finset.prod_congr rfl; intro k _
    exact Nat.ModEq.add_right _ hq
  constructor
  · intro hz
    have hcop : Nat.Coprime b M := by
      show Nat.gcd b (b * (a + b * y) ^ y + 1) = 1
      simp
    obtain ⟨q, -, hq⟩ := Nat.exists_mul_mod_eq_of_coprime a hcop (by omega)
    refine ⟨q, hq, ?_, ?_⟩
    · rw [hz]; exact (hcong q hq).symm
    · rw [hz]; exact prodAP_lt a b y hb
  · rintro ⟨q, hq, hz, hzM⟩
    have h := hz.trans (hcong q hq)
    exact Nat.ModEq.eq_of_lt_of_lt h hzM (prodAP_lt a b y hb)


/-! ## Step 1d: three facts about `Poly` -/

/-- A polynomial depends on finitely many variables. -/
theorem poly_finite_support {γ : Type*} (p : Poly γ) :
    ∃ F : Finset γ, ∀ w w' : γ → ℕ, (∀ i ∈ F, w i = w' i) → p w = p w' := by
  classical
  induction p using Poly.induction with
  | H1 i => exact ⟨{i}, fun w w' h => by simp [h i (by simp)]⟩
  | H2 n => exact ⟨∅, fun w w' _ => by simp⟩
  | H3 f g hf hg =>
    obtain ⟨F, hF⟩ := hf; obtain ⟨G, hG⟩ := hg
    refine ⟨F ∪ G, fun w w' h => ?_⟩
    simp only [Poly.sub_apply]
    rw [hF w w' (fun i hi => h i (by simp [hi])), hG w w' (fun i hi => h i (by simp [hi]))]
  | H4 f g hf hg =>
    obtain ⟨F, hF⟩ := hf; obtain ⟨G, hG⟩ := hg
    refine ⟨F ∪ G, fun w w' h => ?_⟩
    simp only [Poly.mul_apply]
    rw [hF w w' (fun i hi => h i (by simp [hi])), hG w w' (fun i hi => h i (by simp [hi]))]

/-- A monotone majorant for `|p|`. -/
theorem poly_majorant {γ : Type*} (p : Poly γ) :
    ∃ q : Poly γ, (∀ w, 0 ≤ q w) ∧ ∀ w w' : γ → ℕ, (∀ i, w i ≤ w' i) → |p w| ≤ q w' := by
  induction p using Poly.induction with
  | H1 i =>
    refine ⟨Poly.proj i, fun w => by simp, fun w w' h => ?_⟩
    simp only [Poly.proj_apply, Nat.abs_cast]; exact_mod_cast h i
  | H2 n => exact ⟨Poly.const |n|, fun w => by simp, fun w w' _ => by simp⟩
  | H3 f g hf hg =>
    obtain ⟨qf, hf0, hf⟩ := hf; obtain ⟨qg, hg0, hg⟩ := hg
    refine ⟨qf + qg, fun w => by simp only [Poly.add_apply]; linarith [hf0 w, hg0 w],
      fun w w' h => ?_⟩
    simp only [Poly.sub_apply, Poly.add_apply]
    calc |f w - g w| ≤ |f w| + |g w| := abs_sub _ _
      _ ≤ qf w' + qg w' := add_le_add (hf w w' h) (hg w w' h)
  | H4 f g hf hg =>
    obtain ⟨qf, hf0, hf⟩ := hf; obtain ⟨qg, hg0, hg⟩ := hg
    refine ⟨qf * qg, fun w => by simp only [Poly.mul_apply]; exact mul_nonneg (hf0 w) (hg0 w),
      fun w w' h => ?_⟩
    simp only [Poly.mul_apply, abs_mul]
    exact mul_le_mul (hf w w' h) (hg w w' h) (abs_nonneg _) (hf0 w')

/-- Polynomials respect congruences. -/
theorem poly_modEq {γ : Type*} (p : Poly γ) (m : ℤ) (w w' : γ → ℕ)
    (h : ∀ i, ((w i : ℕ) : ℤ) ≡ (w' i : ℤ) [ZMOD m]) : p w ≡ p w' [ZMOD m] := by
  induction p using Poly.induction with
  | H1 i => simpa using h i
  | H2 n => simp
  | H3 f g hf hg => simp only [Poly.sub_apply]; exact hf.sub hg
  | H4 f g hf hg => simp only [Poly.mul_apply]; exact hf.mul hg


/-! ## Step 1e: number theory for the bounded quantifier theorem -/

theorem prime_dvd_mod_gt {Q k p : ℕ} (hp : p.Prime) (h : p ∣ 1 + (k + 1) * Q.factorial) : Q < p := by
  by_contra hle; push_neg at hle
  have h1 : p ∣ Q.factorial := Nat.dvd_factorial hp.pos hle
  have h2 : p ∣ (k + 1) * Q.factorial := Dvd.dvd.mul_left h1 _
  have : p ∣ 1 := (Nat.dvd_add_right h2).mp (by rwa [add_comm] at h)
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

theorem not_dvd_fact_of_dvd {Q k p : ℕ} (hp : p.Prime) (h : p ∣ 1 + (k + 1) * Q.factorial) :
    ¬ p ∣ Q.factorial := by
  intro h1
  have h2 : p ∣ (k + 1) * Q.factorial := Dvd.dvd.mul_left h1 _
  have : p ∣ 1 := (Nat.dvd_add_right h2).mp (by rwa [add_comm] at h)
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

theorem moduli_coprime {Q n k l : ℕ} (hQ : n ≤ Q) (hk : k < n) (hl : l < n) (hkl : k ≠ l) :
    Nat.Coprime (1 + (k + 1) * Q.factorial) (1 + (l + 1) * Q.factorial) := by
  apply Nat.coprime_of_dvd
  intro p hp h1 h2
  have ht := not_dvd_fact_of_dvd hp h1
  -- p ∣ difference = |l - k| * t
  have hd : (p : ℤ) ∣ ((l : ℤ) - k) * (Q.factorial : ℤ) := by
    have a1 : (p : ℤ) ∣ 1 + ((k : ℤ) + 1) * Q.factorial := by exact_mod_cast h1
    have a2 : (p : ℤ) ∣ 1 + ((l : ℤ) + 1) * Q.factorial := by exact_mod_cast h2
    have := dvd_sub a2 a1
    have e : 1 + ((l : ℤ) + 1) * Q.factorial - (1 + ((k : ℤ) + 1) * Q.factorial) =
      ((l : ℤ) - k) * Q.factorial := by ring
    rwa [e] at this
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpZ.dvd_or_dvd hd with h | h
  · -- p ∣ l - k, so p ≤ |l - k| < n ≤ Q
    have hne : (l : ℤ) - k ≠ 0 := by omega
    have hle := Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr h)
    have : p ≤ Q := by
      have : |(l : ℤ) - k| < n := by rw [abs_lt]; constructor <;> omega
      have : (p : ℤ) < n := lt_of_le_of_lt hle this
      omega
    exact ht (Nat.dvd_factorial hp.pos this)
  · exact ht (by exact_mod_cast h)

/-- If `m` divides both `1 + (c+1)t` and `1 + (k+1)t` and is coprime to `t`, then `c ≡ k (mod m)`. -/
theorem cong_of_dvd {m c k t : ℤ} (h1 : m ∣ 1 + (c + 1) * t) (h2 : m ∣ 1 + (k + 1) * t)
    (hcop : IsCoprime m t) : c ≡ k [ZMOD m] := by
  have h := dvd_sub h1 h2
  have e : 1 + (c + 1) * t - (1 + (k + 1) * t) = (c - k) * t := by ring
  rw [e] at h
  have h3 : m ∣ c - k := hcop.dvd_of_dvd_mul_right h
  exact Int.modEq_iff_dvd.mpr (by have := dvd_neg.mpr h3; rwa [neg_sub] at this)


theorem dvd_descFactorial_of_cong {m a j u : ℕ} (hj : j ≤ u) (h : (a : ℤ) ≡ j [ZMOD m]) :
    m ∣ a.descFactorial (u + 1) := by
  by_cases ha : a < u + 1
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr ha]; exact dvd_zero _
  · push_neg at ha
    rw [Nat.descFactorial_eq_prod_range]
    have hmem : j ∈ range (u + 1) := Finset.mem_range.mpr (by omega)
    have hdj : m ∣ a - j := by
      have := (Int.modEq_iff_dvd.mp h.symm)
      have e : ((a - j : ℕ) : ℤ) = (a : ℤ) - j := by push_cast [show j ≤ a by omega]; ring
      exact_mod_cast (e ▸ this)
    exact dvd_trans hdj (Finset.dvd_prod_of_mem _ hmem)

theorem cong_of_prime_dvd_descFactorial {p a u : ℕ} (hp : p.Prime)
    (h : p ∣ a.descFactorial (u + 1)) : ∃ j ≤ u, (a : ℤ) ≡ j [ZMOD p] := by
  by_cases ha : a ≤ u
  · exact ⟨a, ha, Int.ModEq.refl _⟩
  · push_neg at ha
    rw [Nat.descFactorial_eq_prod_range] at h
    obtain ⟨i, hi, hdi⟩ := (Prime.dvd_finset_prod_iff hp.prime _).mp h
    refine ⟨i, by simp at hi; omega, ?_⟩
    have hi' : i ≤ a := by simp at hi; omega
    apply Int.ModEq.symm
    apply Int.modEq_iff_dvd.mpr
    have e : ((a - i : ℕ) : ℤ) = (a : ℤ) - i := by push_cast [hi']; ring
    rw [← e]; exact_mod_cast hdi


/-! ## Step 1f: the core of the bounded quantifier theorem (Davis) -/

local infixr:67 " ::ₒ " => Option.elim'
local infixr:65 " ⊗ " => Sum.elim

theorem prodAP_mod_t (t n : ℕ) : prodAP 1 t n % t = 1 % t := by
  unfold prodAP
  rw [Finset.prod_nat_mod]
  have : ∀ k ∈ range n, (1 + t * (k + 1)) % t = 1 % t := by
    intro k _; rw [Nat.add_mul_mod_self_left]
  rw [Finset.prod_congr rfl this, Finset.prod_const, ← Nat.pow_mod, one_pow]

theorem prodAP_ge (t n : ℕ) (hn : 1 ≤ n) : 1 + t ≤ prodAP 1 t n := by
  unfold prodAP
  have h0 : (0 : ℕ) ∈ range n := Finset.mem_range.mpr hn
  have := Finset.single_le_prod' (f := fun k => 1 + t * (k + 1))
    (fun k _ => by show 1 ≤ 1 + t * (k + 1); omega) h0
  simpa using this

theorem prodAP_eq_prod_moduli (t n : ℕ) :
    prodAP 1 t n = ∏ k ∈ range n, (1 + (k + 1) * t) := by
  unfold prodAP; apply Finset.prod_congr rfl; intro k _; ring

theorem prod_dvd_of_pairwise_coprime {s : Finset ℕ} {m : ℕ → ℕ}
    (hcop : Set.Pairwise (s : Set ℕ) (Function.onFun Nat.Coprime m)) {z : ℤ} (h : ∀ k ∈ s, (m k : ℤ) ∣ z) :
    ((∏ k ∈ s, m k : ℕ) : ℤ) ∣ z := by
  push_cast
  exact Finset.prod_dvd_of_coprime
    (fun k hk l hl hkl => Nat.isCoprime_iff_coprime.mpr (hcop hk hl hkl)) h

theorem coprime_modulus_fact (k t : ℕ) : Nat.Coprime (1 + (k + 1) * t) t := by
  have e : 1 + (k + 1) * t = 1 + t * (k + 1) := by ring
  rw [e]
  simp [Nat.coprime_add_mul_left_left]

theorem bqt_core {α β : Type} (p q : Poly (Option α ⊕ β)) (Fβ : Finset β)
    (hsupp : ∀ (x : Option α → ℕ) (t t' : β → ℕ), (∀ i ∈ Fβ, t i = t' i) →
      p (x ⊗ t) = p (x ⊗ t'))
    (hq0 : ∀ w, 0 ≤ q w) (hq : ∀ w w' : Option α ⊕ β → ℕ, (∀ i, w i ≤ w' i) → |p w| ≤ q w')
    (v : α → ℕ) (n : ℕ) :
    (∀ k < n, ∃ t : β → ℕ, p ((k ::ₒ v) ⊗ t) = 0) ↔
    (n = 0 ∨ ∃ (u c : ℕ) (a : β → ℕ),
      1 + (c + 1) * ((q ((n ::ₒ v) ⊗ fun _ => u)).natAbs + n).factorial =
        prodAP 1 ((q ((n ::ₒ v) ⊗ fun _ => u)).natAbs + n).factorial n ∧
      (∀ i ∈ Fβ, (1 + (c + 1) * ((q ((n ::ₒ v) ⊗ fun _ => u)).natAbs + n).factorial) ∣
          (u + 1).factorial * (a i).choose (u + 1)) ∧
      ((1 + (c + 1) * ((q ((n ::ₒ v) ⊗ fun _ => u)).natAbs + n).factorial : ℕ) : ℤ) ∣
        p ((c ::ₒ v) ⊗ a)) := by
  classical
  constructor
  · intro H
    rcases Nat.eq_zero_or_pos n with hn | hn
    · exact Or.inl hn
    right
    choose! T hT using H
    let T' : ℕ → β → ℕ := fun k i => if i ∈ Fβ then T k i else 0
    have hT' : ∀ k < n, p ((k ::ₒ v) ⊗ T' k) = 0 := by
      intro k hk
      rw [hsupp _ (T' k) (T k) (by intro i hi; simp [T', hi])]
      exact hT k hk
    set u := (range n).sup (fun k => Fβ.sup (T k)) with hu
    have hTu : ∀ k < n, ∀ i, T' k i ≤ u := by
      intro k hk i
      simp only [T']
      split_ifs with hi
      · exact le_trans (Finset.le_sup (f := T k) hi)
          (Finset.le_sup (f := fun k => Fβ.sup (T k)) (Finset.mem_range.mpr hk))
      · exact Nat.zero_le _
    set Q := (q ((n ::ₒ v) ⊗ fun _ => u)).natAbs + n with hQ
    set t := Q.factorial with htdef
    have ht : 1 ≤ t := Nat.factorial_pos Q
    have hQn : n ≤ Q := by omega
    let m : ℕ → ℕ := fun k => 1 + (k + 1) * t
    have hm0 : ∀ k ∈ range n, m k ≠ 0 := by intro k _; simp [m]
    have hcop : Set.Pairwise (range n : Set ℕ) (Function.onFun Nat.Coprime m) := by
      intro k hk l hl hkl
      exact moduli_coprime hQn (by simpa using hk) (by simpa using hl) hkl
    have hPge := prodAP_ge t n hn
    have hmod : t ∣ prodAP 1 t n - 1 :=
      (Nat.modEq_iff_dvd' (by omega)).mp (prodAP_mod_t t n).symm
    obtain ⟨c1, hc1⟩ := hmod
    have hc1pos : 1 ≤ c1 := by
      rcases Nat.eq_zero_or_pos c1 with h0 | h0
      · rw [h0] at hc1; omega
      · exact h0
    have hM : 1 + (c1 - 1 + 1) * t = prodAP 1 t n := by
      rw [show c1 - 1 + 1 = c1 by omega]
      have : prodAP 1 t n = (prodAP 1 t n - 1) + 1 := by omega
      rw [this, hc1]; ring
    let a : β → ℕ := fun i => if i ∈ Fβ then
      (Nat.chineseRemainderOfFinset (fun k => T' k i) m (range n) hm0 hcop).1 else 0
    have ha : ∀ k < n, ∀ i, (a i : ℤ) ≡ (T' k i : ℤ) [ZMOD m k] := by
      intro k hk i
      by_cases hi : i ∈ Fβ
      · simp only [a, hi, if_true]
        exact Int.natCast_modEq_iff.mpr
          ((Nat.chineseRemainderOfFinset (fun k => T' k i) m (range n) hm0 hcop).2 k
            (Finset.mem_range.mpr hk))
      · simp only [a, T', hi, if_false]; rfl
    have hmk_dvd : ∀ k < n, m k ∣ prodAP 1 t n := by
      intro k hk; rw [prodAP_eq_prod_moduli]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hk)
    have hck : ∀ k < n, ((c1 - 1 : ℕ) : ℤ) ≡ (k : ℤ) [ZMOD m k] := by
      intro k hk
      apply cong_of_dvd (t := (t : ℤ))
      · have := hmk_dvd k hk; rw [← hM] at this; exact_mod_cast this
      · simp [m]
      · exact Nat.isCoprime_iff_coprime.mpr (coprime_modulus_fact k t)
    refine ⟨u, c1 - 1, a, hM, ?_, ?_⟩
    · intro i hi
      rw [hM, prodAP_eq_prod_moduli]
      have : ((∏ k ∈ range n, m k : ℕ) : ℤ) ∣ (((u + 1).factorial * (a i).choose (u + 1) : ℕ) : ℤ) := by
        apply prod_dvd_of_pairwise_coprime hcop
        intro k hk
        have hk' : k < n := Finset.mem_range.mp hk
        have := dvd_descFactorial_of_cong (hTu k hk' i) (ha k hk' i)
        rw [Nat.descFactorial_eq_factorial_mul_choose] at this
        exact_mod_cast this
      exact_mod_cast this
    · rw [hM, prodAP_eq_prod_moduli]
      apply prod_dvd_of_pairwise_coprime hcop
      intro k hk
      have hk' : k < n := Finset.mem_range.mp hk
      have hc := poly_modEq p (m k) ((((c1 - 1 : ℕ)) ::ₒ v) ⊗ a) ((k ::ₒ v) ⊗ T' k) (by
        intro x
        rcases x with (_ | x) | i
        · exact hck k hk'
        · rfl
        · exact ha k hk' i)
      rw [hT' k hk'] at hc
      have := hc.dvd
      simpa using (dvd_neg.mpr this)
  · intro H
    rcases H with hn | ⟨u, c, a, h1, h2, h3⟩
    · intro k hk; omega
    intro k hk
    set Q := (q ((n ::ₒ v) ⊗ fun _ => u)).natAbs + n with hQ
    set t := Q.factorial with htdef
    have ht : 1 ≤ t := Nat.factorial_pos Q
    set M := 1 + (c + 1) * t with hMdef
    have hmk : 1 + (k + 1) * t ∣ M := by
      rw [h1, prodAP_eq_prod_moduli]; exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hk)
    have hmk1 : 1 + (k + 1) * t ≠ 1 := by
      have : 1 ≤ (k + 1) * t := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    set pk := Nat.minFac (1 + (k + 1) * t)
    have hpk : pk.Prime := Nat.minFac_prime hmk1
    have hpkd : pk ∣ 1 + (k + 1) * t := Nat.minFac_dvd _
    have hQp : Q < pk := prime_dvd_mod_gt hpk hpkd
    have hnt : ¬ pk ∣ t := not_dvd_fact_of_dvd hpk hpkd
    have hpM : pk ∣ M := dvd_trans hpkd hmk
    have hcopt : IsCoprime (pk : ℤ) (t : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hpk).mpr hnt)
    have hck : (c : ℤ) ≡ (k : ℤ) [ZMOD pk] := by
      apply cong_of_dvd (t := (t : ℤ)) _ _ hcopt
      · exact_mod_cast hpM
      · exact_mod_cast hpkd
    have hj : ∀ i ∈ Fβ, ∃ j ≤ u, (a i : ℤ) ≡ j [ZMOD pk] := by
      intro i hi
      apply cong_of_prime_dvd_descFactorial hpk
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact dvd_trans hpM (h2 i hi)
    choose! J hJu hJc using hj
    let t' : β → ℕ := fun i => if i ∈ Fβ then J i else 0
    let a' : β → ℕ := fun i => if i ∈ Fβ then a i else 0
    refine ⟨t', ?_⟩
    have hpa : p ((c ::ₒ v) ⊗ a') = p ((c ::ₒ v) ⊗ a) :=
      hsupp _ a' a (by intro i hi; simp [a', hi])
    have hcongr := poly_modEq p pk ((k ::ₒ v) ⊗ t') ((c ::ₒ v) ⊗ a') (by
      intro x
      rcases x with (_ | x) | i
      · exact hck.symm
      · rfl
      · by_cases hi : i ∈ Fβ
        · simp only [Sum.elim_inr, t', a', hi, if_true]; exact (hJc i hi).symm
        · simp only [Sum.elim_inr, t', a', hi, if_false]; rfl)
    have hdiv : (pk : ℤ) ∣ p ((c ::ₒ v) ⊗ a) := dvd_trans (by exact_mod_cast hpM) h3
    have hdiv' : (pk : ℤ) ∣ p ((k ::ₒ v) ⊗ t') := by
      have h4 := hcongr.symm.dvd
      rw [hpa] at h4
      have := dvd_add h4 hdiv
      simpa using this
    have hbound : |p ((k ::ₒ v) ⊗ t')| ≤ q ((n ::ₒ v) ⊗ fun _ => u) := by
      apply hq
      intro x
      rcases x with (_ | x) | i
      · show k ≤ n; omega
      · exact le_refl _
      · show t' i ≤ u
        simp only [t']; split_ifs with hi
        · exact hJu i hi
        · exact Nat.zero_le _
    have hqQ : q ((n ::ₒ v) ⊗ fun _ => u) ≤ (Q : ℤ) := by
      have h0 := hq0 ((n ::ₒ v) ⊗ fun _ => u)
      rw [hQ]; push_cast
      rw [abs_of_nonneg h0]
      have : (0 : ℤ) ≤ n := by positivity
      linarith
    have hQp' : (Q : ℤ) < pk := by exact_mod_cast hQp
    exact Int.eq_zero_of_abs_lt_dvd hdiv' (lt_of_le_of_lt (le_trans hbound hqQ) hQp')


/-! ## Step 1g: Diophantine packaging -/

section Packaging
open Dioph

theorem prodAP_vec_dioph :
    Dioph {v : Vector3 ℕ 4 | 1 ≤ v &1 ∧ v &3 = prodAP (v &0) (v &1) (v &2)} := by
  have h := D.1 D≤ D&1 D∧ ((D∃) 4 <|
      (D≡ (D&2 D* D&0) (D&1) (D&2 D* pow_dioph (D&1 D+ D&2 D* D&3) (D&3) D+ D.1)) D∧
      (D≡ (D&4) (pow_dioph (D&2) (D&3) D* (factorial_dioph (D&3) D*
          choose_dioph (D&0 D+ D&3) (D&3)))
        (D&2 D* pow_dioph (D&1 D+ D&2 D* D&3) (D&3) D+ D.1)) D∧
      (D&4 D< D&2 D* pow_dioph (D&1 D+ D&2 D* D&3) (D&3) D+ D.1))
  refine Dioph.ext h (fun v => ?_)
  have key : (1 ≤ v &1 ∧ ∃ q : ℕ,
      v &1 * q ≡ v &0 [MOD v &1 * (v &0 + v &1 * v &2) ^ v &2 + 1] ∧
      v &3 ≡ v &1 ^ v &2 * ((v &2).factorial * (q + v &2).choose (v &2))
        [MOD v &1 * (v &0 + v &1 * v &2) ^ v &2 + 1] ∧
      v &3 < v &1 * (v &0 + v &1 * v &2) ^ v &2 + 1) ↔
      (1 ≤ v &1 ∧ v &3 = prodAP (v &0) (v &1) (v &2)) :=
    and_congr_right fun hb => (prodAP_iff _ _ _ _ hb).symm
  exact key

open Vector3 in
theorem prodAP_dioph {α : Type} {fa fb fy fz : (α → ℕ) → ℕ} (da : DiophFn fa) (db : DiophFn fb)
    (dy : DiophFn fy) (dz : DiophFn fz) :
    Dioph {w | 1 ≤ fb w ∧ fz w = prodAP (fa w) (fb w) (fy w)} :=
  dioph_comp prodAP_vec_dioph [fa, fb, fy, fz] ⟨da, db, dy, dz⟩

theorem dioph_univ {γ : Type} : Dioph (Set.univ : Set (γ → ℕ)) :=
  Dioph.of_no_dummies _ (0 : Poly γ) (fun v => ⟨fun _ => Poly.zero_apply v, fun _ => trivial⟩)

theorem dioph_finset_forall {γ ι : Type} (s : Finset ι) (S : ι → Set (γ → ℕ))
    (h : ∀ i ∈ s, Dioph (S i)) : Dioph {w | ∀ i ∈ s, w ∈ S i} := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Dioph.ext dioph_univ (fun w => by simp)
  | insert i s hi ih =>
    have d1 := h i (Finset.mem_insert_self i s)
    have d2 := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    exact Dioph.ext (Dioph.inter d1 d2) (fun w => by
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Finset.mem_insert, forall_eq_or_imp])

end Packaging


/-! ## Step 1h: the bounded universal quantifier theorem -/

section BQT
open Dioph

/-- Variable map for `q` at `(N :: v) ⊗ const u`. -/
def σq {α β : Type} : Option α ⊕ β → α ⊕ (Fin 5 ⊕ β)
  | Sum.inl none => Sum.inr (Sum.inl 2)
  | Sum.inl (some a) => Sum.inl a
  | Sum.inr _ => Sum.inr (Sum.inl 0)

/-- Variable map for `p` at `(c :: v) ⊗ a`. -/
def σp {α β : Type} : Option α ⊕ β → α ⊕ (Fin 5 ⊕ β)
  | Sum.inl none => Sum.inr (Sum.inl 1)
  | Sum.inl (some a) => Sum.inl a
  | Sum.inr b => Sum.inr (Sum.inr b)

theorem comp_σq {α β : Type} (v : α → ℕ) (x : Fin 5 ⊕ β → ℕ) :
    (v ⊗ x) ∘ σq = ((x (Sum.inl 2) ::ₒ v) ⊗ fun _ => x (Sum.inl 0)) := by
  funext i; rcases i with (_ | a) | b <;> rfl

theorem comp_σp {α β : Type} (v : α → ℕ) (x : Fin 5 ⊕ β → ℕ) :
    (v ⊗ x) ∘ σp = ((x (Sum.inl 1) ::ₒ v) ⊗ fun b => x (Sum.inr b)) := by
  funext i; rcases i with (_ | a) | b <;> rfl

/-- **Bounded universal quantifier theorem** (Davis–Putnam–Robinson). -/
theorem forall_lt_dioph {α : Type} {S : Set (Option α → ℕ)} (dS : Dioph S) {f : (α → ℕ) → ℕ}
    (df : DiophFn f) : Dioph {v : α → ℕ | ∀ k < f v, (k ::ₒ v) ∈ S} := by
  classical
  obtain ⟨β, p, hp⟩ := dS
  obtain ⟨F, hF⟩ := poly_finite_support p
  let Fβ : Finset β := F.preimage Sum.inr (Sum.inr_injective.injOn)
  have hsupp : ∀ (x : Option α → ℕ) (t t' : β → ℕ), (∀ i ∈ Fβ, t i = t' i) →
      p (x ⊗ t) = p (x ⊗ t') := by
    intro x t t' h
    apply hF
    intro i hi
    rcases i with i | i
    · rfl
    · exact h i (Finset.mem_preimage.mpr hi)
  obtain ⟨q, hq0, hq⟩ := poly_majorant p
  -- coordinates of the inner set
  let γ := Fin 5 ⊕ β
  let pr : γ → (α ⊕ γ → ℕ) → ℕ := fun j w => w (Sum.inr j)
  have dpr : ∀ j, DiophFn (pr j) := fun j => proj_dioph (Sum.inr j)
  let U := pr (Sum.inl 0); let C := pr (Sum.inl 1); let N := pr (Sum.inl 2)
  let Qv := pr (Sum.inl 3); let Tv := pr (Sum.inl 4)
  have dfv : DiophFn fun w : α ⊕ γ → ℕ => f (w ∘ Sum.inl) := reindex_diophFn Sum.inl df
  have dqv : DiophFn fun w : α ⊕ γ → ℕ => (q.map σq w).natAbs := abs_poly_dioph _
  have dpv : DiophFn fun w : α ⊕ γ → ℕ => (p.map σp w).natAbs := abs_poly_dioph _
  have dM : DiophFn fun w : α ⊕ γ → ℕ => 1 + (C w + 1) * Tv w :=
    add_dioph (const_dioph 1) (mul_dioph (add_dioph (dpr _) (const_dioph 1)) (dpr _))
  let S' : Set (α ⊕ γ → ℕ) :=
    {w | N w = f (w ∘ Sum.inl)} ∩ {w | Qv w = (q.map σq w).natAbs + N w} ∩
    {w | Tv w = (Qv w).factorial} ∩
    {w | 1 ≤ Tv w ∧ 1 + (C w + 1) * Tv w = prodAP 1 (Tv w) (N w)} ∩
    {w | ∀ i ∈ Fβ, w ∈ {w : α ⊕ γ → ℕ |
        1 + (C w + 1) * Tv w ∣ (U w + 1).factorial * (pr (Sum.inr i) w).choose (U w + 1)}} ∩
    {w | 1 + (C w + 1) * Tv w ∣ (p.map σp w).natAbs}
  have dS' : Dioph S' := by
    refine Dioph.inter (Dioph.inter (Dioph.inter (Dioph.inter (Dioph.inter ?_ ?_) ?_) ?_) ?_) ?_
    · exact eq_dioph (dpr _) dfv
    · exact eq_dioph (dpr _) (add_dioph dqv (dpr _))
    · exact eq_dioph (dpr _) (factorial_dioph (dpr _))
    · exact prodAP_dioph (const_dioph 1) (dpr _) (dpr _) dM
    · exact dioph_finset_forall Fβ _ (fun i _ => dvd_dioph dM
        (mul_dioph (factorial_dioph (add_dioph (dpr _) (const_dioph 1)))
          (choose_dioph (dpr _) (add_dioph (dpr _) (const_dioph 1)))))
    · exact dvd_dioph dM dpv
  have dEx : Dioph {v : α → ℕ | ∃ x : γ → ℕ, (v ⊗ x) ∈ S'} := ex_dioph dS'
  have d0 : Dioph {v : α → ℕ | f v = 0} := eq_dioph df (const_dioph 0)
  refine Dioph.ext (Dioph.union d0 dEx) (fun v => ?_)
  -- the equivalence
  have h1 : (∀ k < f v, (k ::ₒ v) ∈ S) ↔ ∀ k < f v, ∃ t : β → ℕ, p ((k ::ₒ v) ⊗ t) = 0 :=
    forall₂_congr fun k _ => hp _
  show (f v = 0 ∨ ∃ x : γ → ℕ, (v ⊗ x) ∈ S') ↔ ∀ k < f v, (k ::ₒ v) ∈ S
  rw [h1, bqt_core p q Fβ hsupp hq0 hq v (f v)]
  apply or_congr_right
  constructor
  · rintro ⟨x, ⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, ⟨_, e4⟩⟩, e5⟩, e6⟩⟩
    have e1' : x (Sum.inl 2) = f v := e1
    have e2' : x (Sum.inl 3) = (q.map σq (v ⊗ x)).natAbs + x (Sum.inl 2) := e2
    rw [Poly.map_apply, comp_σq] at e2'
    have e3' : x (Sum.inl 4) = (x (Sum.inl 3)).factorial := e3
    have e4' : 1 + (x (Sum.inl 1) + 1) * x (Sum.inl 4) = prodAP 1 (x (Sum.inl 4)) (x (Sum.inl 2)) :=
      e4
    have e5' : ∀ i ∈ Fβ, 1 + (x (Sum.inl 1) + 1) * x (Sum.inl 4) ∣
        (x (Sum.inl 0) + 1).factorial * (x (Sum.inr i)).choose (x (Sum.inl 0) + 1) := e5
    have e6' : 1 + (x (Sum.inl 1) + 1) * x (Sum.inl 4) ∣ (p.map σp (v ⊗ x)).natAbs := e6
    rw [Poly.map_apply, comp_σp] at e6'
    have hT : x (Sum.inl 4) =
        ((q ((f v ::ₒ v) ⊗ fun _ => x (Sum.inl 0))).natAbs + f v).factorial := by
      rw [e3', e2', e1']
    refine ⟨x (Sum.inl 0), x (Sum.inl 1), fun b => x (Sum.inr b), ?_, ?_, ?_⟩
    · rw [← hT, ← e1']; exact e4'
    · intro i hi; rw [← hT]; exact e5' i hi
    · rw [← hT]; exact Int.natCast_dvd.mpr e6'
  · rintro ⟨u, c, a, c1, c2, c3⟩
    set Q := (q ((f v ::ₒ v) ⊗ fun _ => u)).natAbs + f v with hQ
    refine ⟨Sum.elim ![u, c, f v, Q, Q.factorial] a, ?_⟩
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩, ?_⟩
    · show f v = f v; rfl
    · show Q = (q.map σq (v ⊗ Sum.elim ![u, c, f v, Q, Q.factorial] a)).natAbs + f v
      rw [Poly.map_apply, comp_σq]; rfl
    · show Q.factorial = Q.factorial; rfl
    · show 1 ≤ Q.factorial; exact Nat.factorial_pos Q
    · show 1 + (c + 1) * Q.factorial = prodAP 1 Q.factorial (f v); exact c1
    · intro i hi
      show 1 + (c + 1) * Q.factorial ∣ (u + 1).factorial * (a i).choose (u + 1)
      exact c2 i hi
    · show 1 + (c + 1) * Q.factorial ∣ (p.map σp (v ⊗ Sum.elim ![u, c, f v, Q, Q.factorial] a)).natAbs
      rw [Poly.map_apply, comp_σp]
      exact Int.natCast_dvd.mp c3

end BQT

end DPRM
