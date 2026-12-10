import PlusSigmaH10.Arithmetic

/-!
# The anchoring lemma; squaring and multiplication from `+` and `σ`

* `PlusSigma.anchor` — if `X ≥ r²` is an odd square, `x ≤ 2r + 2` and `X + 4x + 4` is an odd square,
  then `X = x²`.
* `PlusSigma.sq_iff`, `PlusSigma.mul_iff` — squaring and multiplication are existentially definable
  from `+` and `σ`.
-/

open ArithmeticFunction Finset

namespace PlusSigma

/-! ## Anchoring: the next odd square pins a root that is known up to a factor of two -/

/-- **Anchoring lemma.** If `X ≥ r²` is an odd square, `x ≤ 2r + 2`, and `X + 4x + 4` is an odd
square, then `X = x²`: the two squares are consecutive odd squares, because a larger gap would force
the root of `X` below `r`. -/
theorem anchor {r x X : ℕ} (hx : x ≤ 2 * r + 2) (h0 : OddSq X) (hR : r ^ 2 ≤ X)
    (h1 : OddSq (X + 4 * x + 4)) : X = x ^ 2 := by
  obtain ⟨i, hi⟩ := odd_sq_root h0
  obtain ⟨j, hj⟩ := odd_sq_root h1
  have hri : r ≤ 2 * i + 1 := by
    by_contra hc
    push_neg at hc
    have : (2 * i + 1) ^ 2 < r ^ 2 := Nat.pow_lt_pow_left hc (by norm_num)
    omega
  have hij : i < j := by
    by_contra hc
    push_neg at hc
    have : (2 * j + 1) ^ 2 ≤ (2 * i + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  obtain ⟨c, rfl⟩ : ∃ c, j = i + c + 1 := ⟨j - i - 1, by omega⟩
  have key : (c + 1) * (2 * i + c + 2) = x + 1 := by
    rw [hi] at hj
    nlinarith [hj]
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · have hxi : x = 2 * i + 1 := by
      simp only [zero_add, one_mul, add_zero] at key
      omega
    rw [hi, hxi]
  · exfalso
    have h2 : 2 * (2 * i + c + 2) ≤ (c + 1) * (2 * i + c + 2) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-! ## Squaring and multiplication, with no hypothesis -/

/-- `H = h²`, defined from `+` and `σ`. A prime `r > 4h` with its square `R` (the prime window)
anchors the roots of `X = (r + 2h)²` and `X' = (r + 4h)²`; then `8h² = R + X' − 2X`. -/
def Sq (h H : ℕ) : Prop :=
  ∃ r R X X' : ℕ, PSq r R ∧ (∃ k, r = 4 * h + k + 1) ∧
    OddSq X ∧ (∃ k, X = R + k) ∧ OddSq (X + 4 * r + 8 * h + 4) ∧
    OddSq X' ∧ (∃ k, X' = R + k) ∧ OddSq (X' + 4 * r + 16 * h + 4) ∧
    8 * H + 2 * X = R + X'

/-- **Squaring is existentially definable in `+` and `σ`** (no hypothesis). -/
theorem sq_iff (h H : ℕ) : Sq h H ↔ H = h ^ 2 := by
  constructor
  · rintro ⟨r, R, X, X', hP, ⟨k, hk⟩, hX, ⟨k₁, hk₁⟩, hX1, hX', ⟨k₂, hk₂⟩, hX'1, he⟩
    obtain ⟨-, -, rfl⟩ := (psq_iff r R).1 hP
    have e1 : X = (r + 2 * h) ^ 2 :=
      anchor (r := r) (by omega) hX (by omega)
        (by rw [show X + 4 * (r + 2 * h) + 4 = X + 4 * r + 8 * h + 4 by ring]; exact hX1)
    have e2 : X' = (r + 4 * h) ^ 2 :=
      anchor (r := r) (by omega) hX' (by omega)
        (by rw [show X' + 4 * (r + 4 * h) + 4 = X' + 4 * r + 16 * h + 4 by ring]; exact hX'1)
    rw [e1, e2] at he
    nlinarith [he]
  · rintro rfl
    obtain ⟨r, hr4, hr⟩ := Nat.exists_infinite_primes (4 * h + 7)
    have hodd : Odd r := hr.odd_of_ne_two (by omega)
    obtain ⟨m, hm⟩ := hodd
    refine ⟨r, r ^ 2, (r + 2 * h) ^ 2, (r + 4 * h) ^ 2, (psq_iff r _).2 ⟨hr, by omega, rfl⟩,
      ⟨r - 4 * h - 1, by omega⟩, ?_, ⟨4 * r * h + 4 * h ^ 2, by ring⟩, ?_, ?_,
      ⟨8 * r * h + 16 * h ^ 2, by ring⟩, ?_, by ring⟩
    · exact oddSq_sq ⟨m + h, by omega⟩
    · rw [show (r + 2 * h) ^ 2 + 4 * r + 8 * h + 4 = (r + 2 * h + 2) ^ 2 by ring]
      exact oddSq_sq ⟨m + h + 1, by omega⟩
    · exact oddSq_sq ⟨m + 2 * h, by omega⟩
    · rw [show (r + 4 * h) ^ 2 + 4 * r + 16 * h + 4 = (r + 4 * h + 2) ^ 2 by ring]
      exact oddSq_sq ⟨m + 2 * h + 1, by omega⟩

/-- Multiplication. -/
def Mul (x y z : ℕ) : Prop := ∃ a b c : ℕ, Sq (x + y) a ∧ Sq x b ∧ Sq y c ∧ a = b + c + 2 * z

/-- **Multiplication is existentially definable in `+` and `σ`** (no hypothesis). -/
theorem mul_iff (x y z : ℕ) : Mul x y z ↔ z = x * y := by
  simp only [Mul, sq_iff]
  constructor
  · rintro ⟨a, b, c, rfl, rfl, rfl, h⟩
    have : (x + y) ^ 2 = x ^ 2 + y ^ 2 + 2 * (x * y) := by ring
    linarith
  · rintro rfl
    exact ⟨_, _, _, rfl, rfl, rfl, by ring⟩

end PlusSigma
