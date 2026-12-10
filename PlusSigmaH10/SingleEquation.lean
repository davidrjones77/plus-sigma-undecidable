import PlusSigmaH10.DecisionProblem

/-!
# Single equations in `+` and `σ`

Every finite system of equations in `+` and `σ` is equivalent to a single equation, and so the
solvability of single equations is undecidable.

* `PlusSigma.P2R_le_P2L`, `PlusSigma.P2L_eq_P2R_iff` — the one-sided test for powers of two:
  `2σ(n) + 1 ≤ σ(2n)` for every `n ≥ 1`, with equality exactly when `n` is a power of two
  (because `σ(2n) = 2σ(n) + σ(m)`, `m` the odd part of `n`: `PlusSigma.sigma_two_mul_of_odd_part`).
* `PlusSigma.eq_of_GadL_eq_GadR`, `PlusSigma.GadL_eq_GadR_wit` — the equality gadget: `a = b` exactly when
  some `c` makes `a + c + 1`, `b + c + 1` and their sum powers of two.
* `PSH10.single_of_system` — every finite system `E` has the same solutions as the single equation
  `PSH10.single E` (one new variable per equation), and that equation is one-sided
  (`PSH10.single_le`: its right side never exceeds its left side).
* `PSH10.single_undecidable` — no algorithm decides whether a single equation `s = t`, with `s`, `t`
  terms built from variables, numerals, `+` and `σ`, has a solution in `ℕ`. Equations are data
  (`Eqn ℕ`, coded by the explicit Gödel numbering `PSH10.Tm.encodeNat`), and
  `PSH10.flat_reduces_to_single` is a computable many-one reduction from flat systems.
* `PSH10.single_pos_undecidable` — the same over the positive integers, with positive numerals.
* `PSH10.single_depth_two_undecidable` — already for equations in which `σ` is nested at most twice.
* `PSH10.single_param_undecidable`, `PSH10.single_re` — one fixed equation with a numeral parameter
  whose solvability is not computable; every computably enumerable set is defined by a single
  equation with a numeral parameter.
* `PlusSigma.fermat_equation_iff` — an example of nesting depth 1, the depth that remains open:
  `σ(2Q) + σ(Q + 1) = 2σ(Q) + Q + 3` holds exactly when `Q` is a power of two and `Q + 1` is prime.
-/

open ArithmeticFunction Finset

namespace PlusSigma

/-! ## A one-sided test for powers of two -/

theorem sum_range_two_pow (n : ℕ) : ∑ k ∈ range n, 2 ^ k + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

theorem sigma_two_pow (k : ℕ) : sigma 1 (2 ^ k) + 1 = 2 ^ (k + 1) := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  exact sum_range_two_pow (k + 1)

/-- `σ(2N) = 2σ(N) + σ(m)` for `N = 2 ^ k * m` with `m` odd. -/
theorem sigma_two_mul_of_odd_part (k m : ℕ) (hm : Odd m) :
    sigma 1 (2 ^ k * m + 2 ^ k * m) = sigma 1 (2 ^ k * m) + sigma 1 (2 ^ k * m) + sigma 1 m := by
  have hcop : ∀ j, Nat.Coprime (2 ^ j) m := fun j =>
    Nat.Coprime.pow_left j (Nat.coprime_two_left.mpr hm)
  have h1 : sigma 1 (2 ^ k * m) = sigma 1 (2 ^ k) * sigma 1 m :=
    isMultiplicative_sigma.map_mul_of_coprime (hcop k)
  have h2 : sigma 1 (2 ^ k * m + 2 ^ k * m) = sigma 1 (2 ^ (k + 1)) * sigma 1 m := by
    have : 2 ^ k * m + 2 ^ k * m = 2 ^ (k + 1) * m := by ring
    rw [this]
    exact isMultiplicative_sigma.map_mul_of_coprime (hcop (k + 1))
  have e1 := sigma_two_pow k
  have e2 := sigma_two_pow (k + 1)
  have e3 : sigma 1 (2 ^ (k + 1)) = sigma 1 (2 ^ k) + sigma 1 (2 ^ k) + 1 := by
    have : (2 : ℕ) ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
    omega
  rw [h1, h2, e3]
  ring

/-- Left side of the power-of-two test: `σ(2n)`. -/
def P2L (n : ℕ) : ℕ := sigma 1 (n + n)

/-- Right side of the power-of-two test: `2σ(n) + 1`. -/
def P2R (n : ℕ) : ℕ := sigma 1 n + sigma 1 n + 1

/-- The test is one-sided: `2σ(n) + 1 ≤ σ(2n)` for every `n ≥ 1`. -/
theorem P2R_le_P2L {n : ℕ} (hn : 1 ≤ n) : P2R n ≤ P2L n := by
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have hpos : 0 < sigma 1 m := sigma_pos 1 m (by rintro rfl; simp at hm)
  unfold P2L P2R
  rw [sigma_two_mul_of_odd_part k m hm]
  omega

/-- Equality holds exactly at the powers of two. -/
theorem P2L_eq_P2R_iff {n : ℕ} (hn : 1 ≤ n) : P2L n = P2R n ↔ ∃ k, n = 2 ^ k := by
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  unfold P2L P2R
  rw [sigma_two_mul_of_odd_part k m hm]
  constructor
  · intro h
    have h1 : sigma 1 m = 1 := by omega
    rw [sigma_eq_one_iff] at h1
    exact ⟨k, by rw [h1, mul_one]⟩
  · rintro ⟨j, hj⟩
    have hdvd : m ∣ 2 ^ j := ⟨2 ^ k, by rw [← hj]; ring⟩
    have hc : Nat.Coprime m (2 ^ j) :=
      Nat.Coprime.pow_right j (Nat.coprime_two_left.mpr hm).symm
    have hm1 : m = 1 := Nat.Coprime.eq_one_of_dvd hc hdvd
    have h1 : sigma 1 m = 1 := (sigma_eq_one_iff 1 m).mpr hm1
    omega

/-- Two powers of two add up to a power of two only when they are equal. -/
theorem two_pow_add_two_pow {i j k : ℕ} (h : 2 ^ i + 2 ^ j = 2 ^ k) : i = j := by
  have key : ∀ a b : ℕ, a < b → 2 ^ a + 2 ^ b ≠ 2 ^ k := by
    intro a b hab h'
    have ha : 0 < 2 ^ a := Nat.two_pow_pos a
    have h1 : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) hab
    have h2 : 2 ^ b < 2 ^ k := by omega
    have h3 : 2 ^ k < 2 ^ (b + 1) := by rw [pow_succ]; omega
    have h4 : b < k := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h2
    have h5 : k < b + 1 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h3
    omega
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h (key i j hij)
  · exact hij
  · exact absurd (by rw [add_comm]; exact h) (key j i hij)

/-! ## The equality gadget -/

/-- Left side of the equality gadget for the values `a`, `b` and the auxiliary value `c`. -/
def GadL (a b c : ℕ) : ℕ :=
  P2L (a + c + 1) + P2L (b + c + 1) + P2L ((a + c + 1) + (b + c + 1))

/-- Right side of the equality gadget. -/
def GadR (a b c : ℕ) : ℕ :=
  P2R (a + c + 1) + P2R (b + c + 1) + P2R ((a + c + 1) + (b + c + 1))

/-- The gadget is one-sided. -/
theorem GadR_le_GadL (a b c : ℕ) : GadR a b c ≤ GadL a b c := by
  unfold GadR GadL
  have h1 := P2R_le_P2L (n := a + c + 1) (by omega)
  have h2 := P2R_le_P2L (n := b + c + 1) (by omega)
  have h3 := P2R_le_P2L (n := (a + c + 1) + (b + c + 1)) (by omega)
  omega

/-- Soundness: equality in the gadget forces `a = b`. -/
theorem eq_of_GadL_eq_GadR {a b c : ℕ} (h : GadL a b c = GadR a b c) : a = b := by
  unfold GadR GadL at h
  have h1 := P2R_le_P2L (n := a + c + 1) (by omega)
  have h2 := P2R_le_P2L (n := b + c + 1) (by omega)
  have h3 := P2R_le_P2L (n := (a + c + 1) + (b + c + 1)) (by omega)
  obtain ⟨i, hi⟩ := (P2L_eq_P2R_iff (n := a + c + 1) (by omega)).mp (by omega)
  obtain ⟨j, hj⟩ := (P2L_eq_P2R_iff (n := b + c + 1) (by omega)).mp (by omega)
  obtain ⟨k, hk⟩ := (P2L_eq_P2R_iff (n := (a + c + 1) + (b + c + 1)) (by omega)).mp (by omega)
  have hij : i = j := two_pow_add_two_pow (k := k) (by rw [← hi, ← hj]; exact hk)
  subst hij
  omega

/-- The auxiliary value used for completeness: `a + wit a + 1 = 2 ^ (a + 1)`. -/
def wit (a : ℕ) : ℕ := 2 ^ (a + 1) - a - 1

theorem wit_spec (a : ℕ) : a + wit a + 1 = 2 ^ (a + 1) := by
  have h := Nat.lt_two_pow_self (n := a + 1)
  unfold wit
  omega

theorem wit_pos (a : ℕ) : 0 < wit a := by
  have h := Nat.lt_two_pow_self (n := a + 1)
  unfold wit
  omega

/-- Completeness: when the two values agree, `c = wit a` gives equality in the gadget. -/
theorem GadL_eq_GadR_wit (a : ℕ) : GadL a a (wit a) = GadR a a (wit a) := by
  unfold GadL GadR
  rw [wit_spec a]
  have hp : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
  have e1 : P2L (2 ^ (a + 1)) = P2R (2 ^ (a + 1)) := (P2L_eq_P2R_iff hp).mpr ⟨_, rfl⟩
  have e2 : P2L (2 ^ (a + 1) + 2 ^ (a + 1)) = P2R (2 ^ (a + 1) + 2 ^ (a + 1)) :=
    (P2L_eq_P2R_iff (by omega)).mpr ⟨a + 2, by ring⟩
  rw [e1, e2]

/-! ## An example of nesting depth 1

One-sided tests on `σ`-free terms already give single equations of depth 1 for conjunctions of
linear conditions, primality and power-of-two conditions. The equation below has one variable; a
solution `Q > 65536` would be a new Fermat prime `Q + 1`. -/

theorem succ_le_sigma {n : ℕ} (hn : 2 ≤ n) : n + 1 ≤ sigma 1 n := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have h1 : 1 ∈ n.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.mpr (by omega)
  have h2 : 1 ≤ ∑ x ∈ n.properDivisors, x :=
    Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) h1
  omega

/-- `σ(2Q) + σ(Q + 1) = 2σ(Q) + Q + 3` holds exactly when `Q` is a power of two and `Q + 1` is
prime. -/
theorem fermat_equation_iff {Q : ℕ} (hQ : 1 ≤ Q) :
    sigma 1 (Q + Q) + sigma 1 (Q + 1) = sigma 1 Q + sigma 1 Q + Q + 3 ↔
      (∃ k, Q = 2 ^ k) ∧ (Q + 1).Prime := by
  have h1 := P2R_le_P2L hQ
  have h2 := succ_le_sigma (n := Q + 1) (by omega)
  have e1 := P2L_eq_P2R_iff hQ
  have e2 := primeS_iff (Q + 1)
  unfold P2L P2R at h1 e1
  unfold PrimeS at e2
  constructor
  · intro h
    exact ⟨e1.mp (by omega), e2.mp (by omega)⟩
  · rintro ⟨hk, hp⟩
    have h3 := e1.mpr hk
    have h4 := e2.mpr hp
    omega

end PlusSigma

namespace PSH10

open PlusSigma

/-! ## The gadget as terms; folding a system into one equation -/

section Gadget

variable {κ : Type}

/-- Evaluation with positive numerals: the numeral `num c` denotes `c + 1`. With positive values of
the variables, every subterm is positive, so `σ` is never evaluated at `0`. -/
def Tm.evalPos (w : κ → ℕ) : Tm κ → ℕ
  | Tm.var i => w i
  | Tm.num n => n + 1
  | Tm.add a b => a.evalPos w + b.evalPos w
  | Tm.sig a => sigma 1 (a.evalPos w)

theorem Tm.evalPos_pos (w : κ → ℕ) (hw : ∀ i, 0 < w i) : ∀ t : Tm κ, 0 < t.evalPos w
  | Tm.var i => hw i
  | Tm.num n => Nat.succ_pos n
  | Tm.add a _ => Nat.add_pos_left (Tm.evalPos_pos w hw a) _
  | Tm.sig a => sigma_pos 1 _ (Tm.evalPos_pos w hw a).ne'

/-- `σ(t + t)`. -/
def p2L (t : Tm κ) : Tm κ := Tm.sig (Tm.add t t)

/-- `σ(t) + σ(t) + 1`, where `one` is a term of value `1`. -/
def p2R (one t : Tm κ) : Tm κ := Tm.add (Tm.add (Tm.sig t) (Tm.sig t)) one

/-- Left side of the equality gadget for the terms `A`, `B`, with auxiliary term `C`. -/
def gadL (one A B C : Tm κ) : Tm κ :=
  Tm.add (Tm.add (p2L (Tm.add (Tm.add A C) one)) (p2L (Tm.add (Tm.add B C) one)))
    (p2L (Tm.add (Tm.add (Tm.add A C) one) (Tm.add (Tm.add B C) one)))

/-- Right side of the equality gadget. -/
def gadR (one A B C : Tm κ) : Tm κ :=
  Tm.add (Tm.add (p2R one (Tm.add (Tm.add A C) one)) (p2R one (Tm.add (Tm.add B C) one)))
    (p2R one (Tm.add (Tm.add (Tm.add A C) one) (Tm.add (Tm.add B C) one)))

/-- The sum of the left sides of the gadgets along a list. -/
def foldL {α : Type} (one : Tm κ) (A B C : α → Tm κ) (S : List α) : Tm κ :=
  S.foldr (fun a acc => Tm.add (gadL one (A a) (B a) (C a)) acc) (Tm.num 0)

/-- The sum of the right sides of the gadgets along a list. -/
def foldR {α : Type} (one : Tm κ) (A B C : α → Tm κ) (S : List α) : Tm κ :=
  S.foldr (fun a acc => Tm.add (gadR one (A a) (B a) (C a)) acc) (Tm.num 0)

/-- The gadget lemmas hold for any evaluation `ev` that respects `+` and `σ` and gives `one` the
value `1`; this covers both `Tm.eval w` and `Tm.evalPos w`. -/
structure IsEval (ev : Tm κ → ℕ) (one : Tm κ) : Prop where
  add : ∀ a b, ev (Tm.add a b) = ev a + ev b
  sig : ∀ a, ev (Tm.sig a) = sigma 1 (ev a)
  one : ev one = 1

theorem isEval_eval (w : κ → ℕ) : IsEval (Tm.eval w) (Tm.num 1) :=
  ⟨fun _ _ => rfl, fun _ => rfl, rfl⟩

theorem isEval_evalPos (w : κ → ℕ) : IsEval (Tm.evalPos w) (Tm.num 0) :=
  ⟨fun _ _ => rfl, fun _ => rfl, rfl⟩

variable {ev : Tm κ → ℕ} {one : Tm κ}

theorem IsEval.gadL (h : IsEval ev one) (A B C : Tm κ) :
    ev (gadL one A B C) = GadL (ev A) (ev B) (ev C) := by
  simp only [PSH10.gadL, p2L, h.add, h.sig, h.one, GadL, P2L]

theorem IsEval.gadR (h : IsEval ev one) (A B C : Tm κ) :
    ev (gadR one A B C) = GadR (ev A) (ev B) (ev C) := by
  simp only [PSH10.gadR, p2R, h.add, h.sig, h.one, GadR, P2R]

/-- The folded equation is one-sided. -/
theorem IsEval.fold_le (h : IsEval ev one) {α : Type} (A B C : α → Tm κ) (S : List α) :
    ev (foldR one A B C S) ≤ ev (foldL one A B C S) := by
  induction S with
  | nil => exact le_refl _
  | cons a S ih =>
    simp only [foldL, foldR, List.foldr_cons, h.add, h.gadL, h.gadR] at ih ⊢
    have := GadR_le_GadL (ev (A a)) (ev (B a)) (ev (C a))
    omega

/-- The folded equation holds exactly when every gadget is an equality. -/
theorem IsEval.fold_eq_iff (h : IsEval ev one) {α : Type} (A B C : α → Tm κ) (S : List α) :
    ev (foldL one A B C S) = ev (foldR one A B C S) ↔
      ∀ a ∈ S, GadL (ev (A a)) (ev (B a)) (ev (C a)) = GadR (ev (A a)) (ev (B a)) (ev (C a)) := by
  induction S with
  | nil => simp [foldL, foldR]
  | cons a S ih =>
    have hle := h.fold_le A B C S
    have hg := GadR_le_GadL (ev (A a)) (ev (B a)) (ev (C a))
    simp only [foldL, foldR, List.foldr_cons, h.add, h.gadL, h.gadR, List.mem_cons,
      forall_eq_or_imp] at ih hle ⊢
    rw [← ih]
    constructor
    · intro H; constructor <;> omega
    · rintro ⟨H1, H2⟩; omega

end Gadget

/-! ## Every finite system is equivalent to a single equation -/

section Structural

variable {ι : Type}

/-- The single equation equivalent to the system `E`. Its variables are those of `E` (`Sum.inl`)
and one new variable `Sum.inr e` for each equation `e`. -/
def single (E : List (Eqn ι)) : Eqn (ι ⊕ Eqn ι) :=
  ⟨foldL (Tm.num 1) (fun e => e.lhs.subst (Tm.var ∘ Sum.inl)) (fun e => e.rhs.subst (Tm.var ∘ Sum.inl))
      (fun e => Tm.var (Sum.inr e)) E,
   foldR (Tm.num 1) (fun e => e.lhs.subst (Tm.var ∘ Sum.inl)) (fun e => e.rhs.subst (Tm.var ∘ Sum.inl))
      (fun e => Tm.var (Sum.inr e)) E⟩

/-- `single E` is one-sided: its right side never exceeds its left side. -/
theorem single_le (E : List (Eqn ι)) (u : ι ⊕ Eqn ι → ℕ) :
    (single E).rhs.eval u ≤ (single E).lhs.eval u :=
  (isEval_eval u).fold_le _ _ _ E

/-- **Systems and single equations.** An assignment `v` solves the finite system `E` exactly when
it extends to a solution of the single equation `single E`. -/
theorem single_of_system (E : List (Eqn ι)) (v : ι → ℕ) :
    Holds v E ↔ ∃ c : Eqn ι → ℕ,
      (single E).lhs.eval (Sum.elim v c) = (single E).rhs.eval (Sum.elim v c) := by
  have key : ∀ c : Eqn ι → ℕ,
      (single E).lhs.eval (Sum.elim v c) = (single E).rhs.eval (Sum.elim v c) ↔
        ∀ e ∈ E, GadL (e.lhs.eval v) (e.rhs.eval v) (c e) = GadR (e.lhs.eval v) (e.rhs.eval v) (c e) := by
    intro c
    rw [single, (isEval_eval (Sum.elim v c)).fold_eq_iff]
    simp only [Tm.eval_lift, Tm.eval, Sum.elim_comp_inl, Sum.elim_inr]
  constructor
  · intro h
    refine ⟨fun e => wit (e.lhs.eval v), (key _).mpr (fun e he => ?_)⟩
    rw [← h e he]
    exact GadL_eq_GadR_wit _
  · rintro ⟨c, hc⟩ e he
    exact eq_of_GadL_eq_GadR ((key c).mp hc e he)

end Structural

/-! ## Terms and equations as data

Terms with variables indexed by `ℕ` get an explicit Gödel numbering (a bijection with `ℕ`), and an
equation is a pair of terms. -/

namespace Tm

/-- An explicit Gödel numbering of the terms with variables indexed by `ℕ`:
`var x ↦ 4x`, `num n ↦ 4n + 1`, `a + b ↦ 4·⟨a, b⟩ + 2`, `σ a ↦ 4a + 3`. -/
def encodeNat : Tm ℕ → ℕ
  | var x => 4 * x
  | num n => 4 * n + 1
  | add a b => 4 * Nat.pair (encodeNat a) (encodeNat b) + 2
  | sig a => 4 * encodeNat a + 3

/-- The inverse of `encodeNat`. -/
def decodeNat (n : ℕ) : Tm ℕ :=
  if _h0 : n % 4 = 0 then var (n / 4)
  else if _h1 : n % 4 = 1 then num (n / 4)
  else if _h2 : n % 4 = 2 then
    have h : n / 4 < n := by omega
    have _h3 : (n / 4).unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) h
    have _h4 : (n / 4).unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) h
    add (decodeNat (n / 4).unpair.1) (decodeNat (n / 4).unpair.2)
  else
    have _h : n / 4 < n := by omega
    sig (decodeNat (n / 4))

theorem decodeNat_encodeNat : ∀ t : Tm ℕ, decodeNat (encodeNat t) = t
  | var x => by
      rw [encodeNat, decodeNat, dif_pos (by omega)]
      congr 1; omega
  | num n => by
      rw [encodeNat, decodeNat, dif_neg (by omega), dif_pos (by omega)]
      congr 1; omega
  | add a b => by
      have h : (4 * Nat.pair (encodeNat a) (encodeNat b) + 2) / 4
          = Nat.pair (encodeNat a) (encodeNat b) := by omega
      rw [encodeNat, decodeNat, dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
      simp only [h, Nat.unpair_pair, decodeNat_encodeNat a, decodeNat_encodeNat b]
  | sig a => by
      have h : (4 * encodeNat a + 3) / 4 = encodeNat a := by omega
      rw [encodeNat, decodeNat, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
      simp only [h, decodeNat_encodeNat a]

theorem encodeNat_decodeNat (n : ℕ) : encodeNat (decodeNat n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [decodeNat]
    split_ifs with h0 h1 h2
    · simp only [encodeNat]; omega
    · simp only [encodeNat]; omega
    · have hlt : n / 4 < n := by omega
      simp only [encodeNat]
      rw [ih _ (lt_of_le_of_lt (Nat.unpair_left_le _) hlt),
        ih _ (lt_of_le_of_lt (Nat.unpair_right_le _) hlt), Nat.pair_unpair]
      omega
    · have hlt : n / 4 < n := by omega
      simp only [encodeNat]
      rw [ih _ hlt]
      omega

/-- Terms over `ℕ`-indexed variables are in bijection with `ℕ`; `Primcodable` follows. -/
instance : Denumerable (Tm ℕ) :=
  Denumerable.mk' ⟨encodeNat, decodeNat, decodeNat_encodeNat, encodeNat_decodeNat⟩

theorem encode_eq (t : Tm ℕ) : Encodable.encode t = encodeNat t := rfl

theorem primrec_var : Primrec (Tm.var : ℕ → Tm ℕ) :=
  Primrec.encode_iff.1
    ((Primrec.nat_mul.comp (Primrec.const 4) Primrec.id).of_eq fun _ => rfl)

theorem primrec_num : Primrec (Tm.num : ℕ → Tm ℕ) :=
  Primrec.encode_iff.1
    ((Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id)).of_eq fun _ => rfl)

theorem primrec_add : Primrec₂ (Tm.add : Tm ℕ → Tm ℕ → Tm ℕ) :=
  Primrec₂.encode_iff.1
    ((Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 4)
          (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
            (Primrec.encode.comp Primrec.snd)))
        (Primrec.const 2)).of_eq fun _ => rfl)

theorem primrec_sig : Primrec (Tm.sig : Tm ℕ → Tm ℕ) :=
  Primrec.encode_iff.1
    ((Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.encode)
      (Primrec.const 3)).of_eq fun _ => rfl)

end Tm

/-- An equation is a pair of terms. -/
def Eqn.equivProd : Eqn ℕ ≃ Tm ℕ × Tm ℕ where
  toFun e := (e.lhs, e.rhs)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable (Eqn ℕ) := Primcodable.ofEquiv _ Eqn.equivProd

theorem Eqn.primrec_mk {α : Type} [Primcodable α] {f g : α → Tm ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => (⟨f a, g a⟩ : Eqn ℕ) :=
  (Primrec.of_equiv_iff Eqn.equivProd).1 ((hf.pair hg).of_eq fun _ => rfl)

theorem primrec_gadL {α : Type} [Primcodable α] (one : Tm ℕ) {A B C : α → Tm ℕ}
    (hA : Primrec A) (hB : Primrec B) (hC : Primrec C) :
    Primrec fun a => gadL one (A a) (B a) (C a) := by
  have h1 : Primrec fun a => Tm.add (Tm.add (A a) (C a)) one :=
    Tm.primrec_add.comp (Tm.primrec_add.comp hA hC) (Primrec.const one)
  have h2 : Primrec fun a => Tm.add (Tm.add (B a) (C a)) one :=
    Tm.primrec_add.comp (Tm.primrec_add.comp hB hC) (Primrec.const one)
  have hp : ∀ {f : α → Tm ℕ}, Primrec f → Primrec fun a => p2L (f a) := fun hf =>
    Tm.primrec_sig.comp (Tm.primrec_add.comp hf hf)
  exact Tm.primrec_add.comp (Tm.primrec_add.comp (hp h1) (hp h2))
    (hp (Tm.primrec_add.comp h1 h2))

theorem primrec_gadR {α : Type} [Primcodable α] (one : Tm ℕ) {A B C : α → Tm ℕ}
    (hA : Primrec A) (hB : Primrec B) (hC : Primrec C) :
    Primrec fun a => gadR one (A a) (B a) (C a) := by
  have h1 : Primrec fun a => Tm.add (Tm.add (A a) (C a)) one :=
    Tm.primrec_add.comp (Tm.primrec_add.comp hA hC) (Primrec.const one)
  have h2 : Primrec fun a => Tm.add (Tm.add (B a) (C a)) one :=
    Tm.primrec_add.comp (Tm.primrec_add.comp hB hC) (Primrec.const one)
  have hp : ∀ {f : α → Tm ℕ}, Primrec f → Primrec fun a => p2R one (f a) := fun hf =>
    Tm.primrec_add.comp (Tm.primrec_add.comp (Tm.primrec_sig.comp hf) (Tm.primrec_sig.comp hf))
      (Primrec.const one)
  exact Tm.primrec_add.comp (Tm.primrec_add.comp (hp h1) (hp h2))
    (hp (Tm.primrec_add.comp h1 h2))

/-! ## From flat systems to single equations, as a computable map -/

/-- Left side of an atom, as a term. The variable `x` of the flat system becomes `var (2 * x)`. -/
def atomL : Atom → Tm ℕ :=
  Sum.elim (fun p => Tm.add (Tm.var (2 * p.1)) (Tm.var (2 * p.2.1)))
    (Sum.elim (fun p => Tm.var (2 * p.1)) (fun p => Tm.sig (Tm.var (2 * p.1))))

/-- Right side of an atom, as a term. -/
def atomR : Atom → Tm ℕ :=
  Sum.elim (fun p => Tm.var (2 * p.2.2))
    (Sum.elim (fun p => Tm.num p.2) (fun p => Tm.var (2 * p.2)))

/-- The new variable of an atom: the odd index `2 * (code of the atom) + 1`. -/
def atomC (a : Atom) : Tm ℕ := Tm.var (2 * Encodable.encode a + 1)

/-- **The single equation of a flat system.** `one` is the term standing for the number `1`
(`num 1` over `ℕ`, `num 0` in the positive reading, where `num c` denotes `c + 1`). -/
def collapse (one : Tm ℕ) (S : List Atom) : Eqn ℕ :=
  ⟨foldL one atomL atomR atomC S, foldR one atomL atomR atomC S⟩

theorem atom_holds_iff (w : ℕ → ℕ) (a : Atom) :
    a.Holds (fun x => w (2 * x)) ↔ (atomL a).eval w = (atomR a).eval w := by
  rcases a with ⟨x, y, z⟩ | ⟨x, c⟩ | ⟨x, y⟩ <;> exact Iff.rfl

theorem atom_holdsPos_iff (w : ℕ → ℕ) (a : Atom) :
    a.HoldsPos (fun x => w (2 * x)) ↔ (atomL a).evalPos w = (atomR a).evalPos w := by
  rcases a with ⟨x, y, z⟩ | ⟨x, c⟩ | ⟨x, y⟩ <;> exact Iff.rfl

theorem atomL_eval_congr {w w' : ℕ → ℕ} (h : ∀ x, w (2 * x) = w' (2 * x)) (a : Atom) :
    (atomL a).eval w = (atomL a).eval w' := by
  rcases a with ⟨x, y, z⟩ | ⟨x, c⟩ | ⟨x, y⟩ <;> simp [atomL, Tm.eval, h]

theorem atomL_evalPos_congr {w w' : ℕ → ℕ} (h : ∀ x, w (2 * x) = w' (2 * x)) (a : Atom) :
    (atomL a).evalPos w = (atomL a).evalPos w' := by
  rcases a with ⟨x, y, z⟩ | ⟨x, c⟩ | ⟨x, y⟩ <;> simp [atomL, Tm.evalPos, h]

/-- The assignment that agrees with `w₀` on the even indices and gives the new variable of each atom
`a` the value `wit (val a)`. -/
def extW (val : Atom → ℕ) (w₀ : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j % 2 = 0 then w₀ (j / 2)
  else (Encodable.decode (α := Atom) (j / 2)).elim 1 (fun a => wit (val a))

theorem extW_even (val : Atom → ℕ) (w₀ : ℕ → ℕ) (x : ℕ) : extW val w₀ (2 * x) = w₀ x := by
  unfold extW
  rw [if_pos (by omega)]
  congr 1
  omega

theorem extW_odd (val : Atom → ℕ) (w₀ : ℕ → ℕ) (a : Atom) :
    extW val w₀ (2 * Encodable.encode a + 1) = wit (val a) := by
  have h : (2 * Encodable.encode a + 1) / 2 = Encodable.encode a := by omega
  unfold extW
  rw [if_neg (by omega), h, Encodable.encodek]
  rfl

theorem extW_pos (val : Atom → ℕ) {w₀ : ℕ → ℕ} (hw : ∀ x, 0 < w₀ x) (j : ℕ) :
    0 < extW val w₀ j := by
  unfold extW
  split_ifs
  · exact hw _
  · cases Encodable.decode (α := Atom) (j / 2) with
    | none => exact Nat.one_pos
    | some a => exact wit_pos _

/-- A single equation between `+σ` terms, with variables indexed by `ℕ`, has a solution in `ℕ`
(with `σ 0 = 0`). -/
def EqSolvable (e : Eqn ℕ) : Prop := ∃ w : ℕ → ℕ, e.lhs.eval w = e.rhs.eval w

/-- A single equation has a solution in positive integers, in the positive reading of numerals
(`num c` denotes `c + 1`). Every subterm is then positive, so no value of `σ` at `0` is involved. -/
def EqSolvablePos (e : Eqn ℕ) : Prop :=
  ∃ w : ℕ → ℕ, (∀ i, 0 < w i) ∧ e.lhs.evalPos w = e.rhs.evalPos w

/-- A flat system is solvable in `ℕ` exactly when its single equation is. -/
theorem collapse_iff (S : List Atom) : FlatSolvable S ↔ EqSolvable (collapse (Tm.num 1) S) := by
  constructor
  · rintro ⟨w₀, h⟩
    set val : Atom → ℕ := fun a => (atomL a).eval (fun j => w₀ (j / 2)) with hval
    set w := extW val w₀ with hw
    have hw0 : (fun x => w (2 * x)) = w₀ := funext (extW_even val w₀)
    refine ⟨w, ((isEval_eval w).fold_eq_iff _ _ _ S).mpr (fun a ha => ?_)⟩
    have hL : (atomL a).eval w = val a :=
      atomL_eval_congr (fun x => by rw [hw, extW_even]; congr 1; omega) a
    have hR : (atomR a).eval w = val a := by
      rw [← hL]
      exact ((atom_holds_iff w a).mp (by rw [hw0]; exact h a ha)).symm
    have hC : (atomC a).eval w = wit (val a) := extW_odd val w₀ a
    rw [hL, hR, hC]
    exact GadL_eq_GadR_wit _
  · rintro ⟨w, hw⟩
    refine ⟨fun x => w (2 * x), fun a ha => (atom_holds_iff w a).mpr ?_⟩
    exact eq_of_GadL_eq_GadR (((isEval_eval w).fold_eq_iff _ _ _ S).mp hw a ha)

/-- A flat system is solvable in positive integers exactly when its single equation is. -/
theorem collapse_iff_pos (S : List Atom) :
    FlatSolvablePos S ↔ EqSolvablePos (collapse (Tm.num 0) S) := by
  constructor
  · rintro ⟨w₀, hpos, h⟩
    set val : Atom → ℕ := fun a => (atomL a).evalPos (fun j => w₀ (j / 2)) with hval
    set w := extW val w₀ with hw
    have hw0 : (fun x => w (2 * x)) = w₀ := funext (extW_even val w₀)
    refine ⟨w, extW_pos val hpos, ((isEval_evalPos w).fold_eq_iff _ _ _ S).mpr (fun a ha => ?_)⟩
    have hL : (atomL a).evalPos w = val a :=
      atomL_evalPos_congr (fun x => by rw [hw, extW_even]; congr 1; omega) a
    have hR : (atomR a).evalPos w = val a := by
      rw [← hL]
      exact ((atom_holdsPos_iff w a).mp (by rw [hw0]; exact h a ha)).symm
    have hC : (atomC a).evalPos w = wit (val a) := extW_odd val w₀ a
    rw [hL, hR, hC]
    exact GadL_eq_GadR_wit _
  · rintro ⟨w, hpos, hw⟩
    refine ⟨fun x => w (2 * x), fun x => hpos _, fun a ha => (atom_holdsPos_iff w a).mpr ?_⟩
    exact eq_of_GadL_eq_GadR (((isEval_evalPos w).fold_eq_iff _ _ _ S).mp hw a ha)

theorem primrec_atomL : Primrec atomL := by
  have h1 : Primrec₂ fun (_ : Atom) (p : ℕ × ℕ × ℕ) =>
      Tm.add (Tm.var (2 * p.1)) (Tm.var (2 * p.2.1)) :=
    Tm.primrec_add.comp
      (Tm.primrec_var.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd)))
      (Tm.primrec_var.comp
        (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
  have h2 : Primrec₂ fun (_ : Atom × ((ℕ × ℕ) ⊕ (ℕ × ℕ))) (p : ℕ × ℕ) => Tm.var (2 * p.1) :=
    Tm.primrec_var.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))
  have h3 : Primrec₂ fun (_ : Atom × ((ℕ × ℕ) ⊕ (ℕ × ℕ))) (p : ℕ × ℕ) =>
      Tm.sig (Tm.var (2 * p.1)) :=
    Tm.primrec_sig.comp
      (Tm.primrec_var.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd)))
  have h23 : Primrec₂ fun (_ : Atom) (s : (ℕ × ℕ) ⊕ (ℕ × ℕ)) =>
      Sum.elim (fun p : ℕ × ℕ => Tm.var (2 * p.1)) (fun p : ℕ × ℕ => Tm.sig (Tm.var (2 * p.1))) s :=
    (Primrec.sumCasesOn Primrec.snd h2 h3).of_eq fun q => by rcases q.2 with p | p <;> rfl
  exact (Primrec.sumCasesOn Primrec.id h1 h23).of_eq fun a => by
    rcases a with p | s <;> rfl

theorem primrec_atomR : Primrec atomR := by
  have h1 : Primrec₂ fun (_ : Atom) (p : ℕ × ℕ × ℕ) => Tm.var (2 * p.2.2) :=
    Tm.primrec_var.comp
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have h2 : Primrec₂ fun (_ : Atom × ((ℕ × ℕ) ⊕ (ℕ × ℕ))) (p : ℕ × ℕ) => Tm.num p.2 :=
    Tm.primrec_num.comp (Primrec.snd.comp Primrec.snd)
  have h3 : Primrec₂ fun (_ : Atom × ((ℕ × ℕ) ⊕ (ℕ × ℕ))) (p : ℕ × ℕ) => Tm.var (2 * p.2) :=
    Tm.primrec_var.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))
  have h23 : Primrec₂ fun (_ : Atom) (s : (ℕ × ℕ) ⊕ (ℕ × ℕ)) =>
      Sum.elim (fun p : ℕ × ℕ => Tm.num p.2) (fun p : ℕ × ℕ => Tm.var (2 * p.2)) s :=
    (Primrec.sumCasesOn Primrec.snd h2 h3).of_eq fun q => by rcases q.2 with p | p <;> rfl
  exact (Primrec.sumCasesOn Primrec.id h1 h23).of_eq fun a => by
    rcases a with p | s <;> rfl

theorem primrec_atomC : Primrec atomC :=
  Tm.primrec_var.comp
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.encode))

theorem primrec_collapse (one : Tm ℕ) : Primrec (collapse one) := by
  have hL : Primrec₂ fun (_ : List Atom) (p : Atom × Tm ℕ) =>
      Tm.add (gadL one (atomL p.1) (atomR p.1) (atomC p.1)) p.2 :=
    Tm.primrec_add.comp
      (primrec_gadL one (primrec_atomL.comp (Primrec.fst.comp Primrec.snd))
        (primrec_atomR.comp (Primrec.fst.comp Primrec.snd))
        (primrec_atomC.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)
  have hR : Primrec₂ fun (_ : List Atom) (p : Atom × Tm ℕ) =>
      Tm.add (gadR one (atomL p.1) (atomR p.1) (atomC p.1)) p.2 :=
    Tm.primrec_add.comp
      (primrec_gadR one (primrec_atomL.comp (Primrec.fst.comp Primrec.snd))
        (primrec_atomR.comp (Primrec.fst.comp Primrec.snd))
        (primrec_atomC.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)
  exact Eqn.primrec_mk
    ((Primrec.list_foldr Primrec.id (Primrec.const (Tm.num 0)) hL).of_eq fun _ => rfl)
    ((Primrec.list_foldr Primrec.id (Primrec.const (Tm.num 0)) hR).of_eq fun _ => rfl)

/-! ## The single-equation theorems -/

/-- **Flat systems reduce to single equations**, by a computable map. -/
theorem flat_reduces_to_single : FlatSolvable ≤₀ EqSolvable :=
  ⟨collapse (Tm.num 1), (primrec_collapse _).to_comp, collapse_iff⟩

/-- The same over the positive integers. -/
theorem flat_pos_reduces_to_single_pos : FlatSolvablePos ≤₀ EqSolvablePos :=
  ⟨collapse (Tm.num 0), (primrec_collapse _).to_comp, collapse_iff_pos⟩

/-- **Hilbert's tenth problem for `+` and `σ`, single-equation form.** No algorithm decides whether
a single equation `s = t`, where `s` and `t` are terms built from variables, numerals, `+` and `σ`,
has a solution in `ℕ`. -/
theorem single_undecidable : ¬ ComputablePred EqSolvable := fun h =>
  flat_undecidable (ComputablePred.computable_of_manyOneReducible flat_reduces_to_single h)

/-- **The single-equation form over the positive integers.** No algorithm decides whether a single
equation between terms built from variables, positive numerals, `+` and `σ` has a solution in
positive integers. -/
theorem single_pos_undecidable : ¬ ComputablePred EqSolvablePos := fun h =>
  flat_pos_undecidable
    (ComputablePred.computable_of_manyOneReducible flat_pos_reduces_to_single_pos h)

/-! ## Nesting depth: the equations produced have depth at most 2 -/

/-- Nesting depth of `σ` in a term. -/
def Tm.depth {κ : Type} : Tm κ → ℕ
  | Tm.var _ => 0
  | Tm.num _ => 0
  | Tm.add a b => max a.depth b.depth
  | Tm.sig a => a.depth + 1

theorem depth_gadL_le {κ : Type} {one A B C : Tm κ} (h1 : one.depth = 0) (hA : A.depth ≤ 1)
    (hB : B.depth ≤ 1) (hC : C.depth = 0) : (gadL one A B C).depth ≤ 2 := by
  simp only [gadL, p2L, Tm.depth, h1, hC]
  omega

theorem depth_gadR_le {κ : Type} {one A B C : Tm κ} (h1 : one.depth = 0) (hA : A.depth ≤ 1)
    (hB : B.depth ≤ 1) (hC : C.depth = 0) : (gadR one A B C).depth ≤ 2 := by
  simp only [gadR, p2R, Tm.depth, h1, hC]
  omega

theorem depth_atomL_le (a : Atom) : (atomL a).depth ≤ 1 := by
  rcases a with ⟨x, y, z⟩ | ⟨x, c⟩ | ⟨x, y⟩ <;> simp [atomL, Tm.depth]

theorem depth_atomR_le (a : Atom) : (atomR a).depth ≤ 1 := by
  rcases a with ⟨x, y, z⟩ | ⟨x, c⟩ | ⟨x, y⟩ <;> simp [atomR, Tm.depth]

/-- In the single equation of a flat system, `σ` is nested at most twice. -/
theorem depth_collapse_le {one : Tm ℕ} (h1 : one.depth = 0) (S : List Atom) :
    (collapse one S).lhs.depth ≤ 2 ∧ (collapse one S).rhs.depth ≤ 2 := by
  induction S with
  | nil => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | cons a S ih =>
    have hL := depth_gadL_le (C := atomC a) h1 (depth_atomL_le a) (depth_atomR_le a) rfl
    have hR := depth_gadR_le (C := atomC a) h1 (depth_atomL_le a) (depth_atomR_le a) rfl
    obtain ⟨ih1, ih2⟩ := ih
    simp only [collapse, foldL, foldR, List.foldr_cons, Tm.depth] at ih1 ih2 ⊢
    exact ⟨max_le hL ih1, max_le hR ih2⟩

/-- **Depth 2 suffices.** No computable predicate agrees with solvability in `ℕ` on all single
equations in which `σ` is nested at most twice. -/
theorem single_depth_two_undecidable (P : Eqn ℕ → Prop)
    (hP : ∀ e : Eqn ℕ, e.lhs.depth ≤ 2 → e.rhs.depth ≤ 2 → (P e ↔ EqSolvable e)) :
    ¬ ComputablePred P := fun h =>
  flat_undecidable (ComputablePred.computable_of_manyOneReducible
    (⟨collapse (Tm.num 1), (primrec_collapse _).to_comp, fun S =>
      (collapse_iff S).trans
        (hP _ (depth_collapse_le rfl S).1 (depth_collapse_le rfl S).2).symm⟩ :
      FlatSolvable ≤₀ P) h)

/-- The same over the positive integers. -/
theorem single_pos_depth_two_undecidable (P : Eqn ℕ → Prop)
    (hP : ∀ e : Eqn ℕ, e.lhs.depth ≤ 2 → e.rhs.depth ≤ 2 → (P e ↔ EqSolvablePos e)) :
    ¬ ComputablePred P := fun h =>
  flat_pos_undecidable (ComputablePred.computable_of_manyOneReducible
    (⟨collapse (Tm.num 0), (primrec_collapse _).to_comp, fun S =>
      (collapse_iff_pos S).trans
        (hP _ (depth_collapse_le rfl S).1 (depth_collapse_le rfl S).2).symm⟩ :
      FlatSolvablePos ≤₀ P) h)

/-! ## One equation with a numeral parameter; computably enumerable sets -/

section Param

variable {ι : Type}

/-- A single equation has a solution in `ℕ`. -/
def Eqn.Solvable (e : Eqn ι) : Prop := ∃ w : ι → ℕ, e.lhs.eval w = e.rhs.eval w

open Classical in
/-- The equation obtained from `e` by writing the numeral `n` in place of the variable `x₀`. -/
noncomputable def Eqn.inst (e : Eqn ι) (x₀ : ι) (n : ℕ) : Eqn ι :=
  e.subst (fun i => if i = x₀ then Tm.num n else Tm.var i)

open Classical in
/-- `e` with the numeral `n` in place of `x₀` is solvable exactly when `e` has a solution with
`x₀ = n`. -/
theorem Eqn.solvable_inst_iff (e : Eqn ι) (x₀ : ι) (n : ℕ) :
    (e.inst x₀ n).Solvable ↔ ∃ w : ι → ℕ, w x₀ = n ∧ e.lhs.eval w = e.rhs.eval w := by
  have key : ∀ (t : Tm ι) (w : ι → ℕ),
      (t.subst (fun i => if i = x₀ then Tm.num n else Tm.var i)).eval w
        = t.eval (Function.update w x₀ n) := by
    intro t w
    rw [Tm.eval_subst]
    congr 1
    funext i
    by_cases hi : i = x₀
    · subst hi; simp [Tm.eval]
    · simp [hi, Tm.eval]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨Function.update w x₀ n, by simp, ?_⟩
    simpa only [Eqn.inst, Eqn.subst, key] using hw
  · rintro ⟨w, hw0, hw⟩
    refine ⟨w, ?_⟩
    simp only [Eqn.inst, Eqn.subst, key]
    rw [← hw0, Function.update_eq_self]
    exact hw

open Classical in
/-- Normal form for one equation with a parameter: finitely many variables, each occurring.
(The parameter is made to occur by adding it to both sides.) -/
theorem normal_single (x₀ : ι) (e : Eqn ι) :
    ∃ (κ : Type), Finite κ ∧ ∃ (y₀ : κ) (e' : Eqn κ), (∀ j, Occurs j [e']) ∧
      ∀ n : ℕ, (∃ w : κ → ℕ, w y₀ = n ∧ e'.lhs.eval w = e'.rhs.eval w) ↔
        ∃ u : ι → ℕ, u x₀ = n ∧ e.lhs.eval u = e.rhs.eval u := by
  set e₂ : Eqn ι := ⟨Tm.add (Tm.var x₀) e.lhs, Tm.add (Tm.var x₀) e.rhs⟩ with he₂
  have hx : Occurs x₀ [e₂] := ⟨e₂, List.mem_singleton_self _, Or.inl (by simp [he₂, Tm.vl])⟩
  have h2 : ∀ u : ι → ℕ, Holds u [e₂] ↔ e.lhs.eval u = e.rhs.eval u := fun u => by
    simp [Holds, he₂, Tm.eval]
  have hr : ∀ w : OVar [e₂] → ℕ, Holds w (restr [e₂]) ↔
      (e₂.subst (rs [e₂])).lhs.eval w = (e₂.subst (rs [e₂])).rhs.eval w := fun w => by
    simp [restr, Holds]
  refine ⟨OVar [e₂], finite_oVar [e₂], ⟨x₀, hx⟩, e₂.subst (rs [e₂]), occurs_restr [e₂],
    fun n => ?_⟩
  constructor
  · rintro ⟨w, hw, hh⟩
    refine ⟨fun i => if hi : Occurs i [e₂] then w ⟨i, hi⟩ else 0, ?_,
      (h2 _).mp (of_restr [e₂] w 0 ((hr w).mpr hh))⟩
    show (if hi : Occurs x₀ [e₂] then w ⟨x₀, hi⟩ else 0) = n
    rw [dif_pos hx]
    exact hw
  · rintro ⟨u, hu, hh⟩
    exact ⟨u ∘ Subtype.val, hu, (hr _).mp (restr_of [e₂] u ((h2 u).mpr hh))⟩

/-- A system with a parameter and its single equation have the same solvable parameters. -/
theorem single_param_iff (E : List (Eqn ι)) (x₀ : ι) (n : ℕ) :
    (∃ u : ι ⊕ Eqn ι → ℕ, u (Sum.inl x₀) = n ∧ (single E).lhs.eval u = (single E).rhs.eval u) ↔
      ∃ v : ι → ℕ, v x₀ = n ∧ Holds v E := by
  constructor
  · rintro ⟨u, hu, hh⟩
    exact ⟨u ∘ Sum.inl, hu, (single_of_system E _).mpr ⟨u ∘ Sum.inr, by
      rwa [Sum.elim_comp_inl_inr]⟩⟩
  · rintro ⟨v, hv, hh⟩
    obtain ⟨c, hc⟩ := (single_of_system E v).mp hh
    exact ⟨Sum.elim v c, hv, hc⟩

end Param

/-- **One equation with a numeral parameter.** There is a single equation `e` between terms built
from variables, numerals, `+` and `σ`, in finitely many variables each of which occurs in `e`, and a
variable `x₀`, such that "the equation obtained by writing the numeral `n` for `x₀` has a solution
in `ℕ`" is not a computable predicate of `n`. -/
theorem single_param_undecidable :
    ∃ (ι : Type), Finite ι ∧ ∃ (x₀ : ι) (e : Eqn ι), (∀ i, Occurs i [e]) ∧
      ¬ ComputablePred fun n : ℕ => (e.inst x₀ n).Solvable := by
  obtain ⟨ι, -, x₀, E, -, hE⟩ := plusSigma_undecidable
  obtain ⟨κ, hfin, y₀, e', hocc, hiff⟩ := normal_single (Sum.inl x₀ : ι ⊕ Eqn ι) (single E)
  refine ⟨κ, hfin, y₀, e', hocc, fun hc => hE (ComputablePred.of_eq hc (fun n => ?_))⟩
  rw [Eqn.solvable_inst_iff, hiff, single_param_iff]

/-- **Every computably enumerable set is defined by a single equation.** For every computably
enumerable set `p` of natural numbers there is a single equation `e` in `+` and `σ`, in finitely many
variables each occurring in `e`, and a variable `x₀`, such that `p n` holds exactly when the equation
obtained by writing the numeral `n` for `x₀` has a solution in `ℕ`. (One direction of "exactly the
computably enumerable sets"; the converse is routine and not formalized.) -/
theorem single_re {p : ℕ → Prop} (hp : REPred p) :
    ∃ (ι : Type), Finite ι ∧ ∃ (x₀ : ι) (e : Eqn ι), (∀ i, Occurs i [e]) ∧
      ∀ n, p n ↔ (e.inst x₀ n).Solvable := by
  obtain ⟨ι, x₀, E, hE⟩ := plusSigma_re hp
  obtain ⟨κ, hfin, y₀, e', hocc, hiff⟩ := normal_single (Sum.inl x₀ : ι ⊕ Eqn ι) (single E)
  refine ⟨κ, hfin, y₀, e', hocc, fun n => ?_⟩
  rw [Eqn.solvable_inst_iff, hiff, single_param_iff]
  exact hE n

/-- For `ℕ`-indexed variables, `EqSolvable` is `Eqn.Solvable`. -/
theorem eqSolvable_iff (e : Eqn ℕ) : EqSolvable e ↔ e.Solvable := Iff.rfl

/-! Sanity checks on the meaning of the statements. -/

/-- A trivial property of equations is computable, and so is reading off the left side of an
equation. (The first holds for any coding; that `Tm.encodeNat` is a natural coding, under which
evaluation of closed equations is computable, was checked in the review of 10 December 2026.) -/
example : ComputablePred fun _ : Eqn ℕ => True :=
  ⟨inferInstance, by simpa using Computable.const true⟩

example : Computable (Eqn.lhs : Eqn ℕ → Tm ℕ) :=
  (Primrec.fst.comp (Primrec.of_equiv (e := Eqn.equivProd))).to_comp

/-- `σ(x) = 12` is solvable (`x = 6`). -/
example : EqSolvable ⟨Tm.sig (Tm.var 0), Tm.num 12⟩ := ⟨fun _ => 6, by decide⟩

/-- `0 = 1` is not solvable. -/
example : ¬ EqSolvable ⟨Tm.num 0, Tm.num 1⟩ := by
  rintro ⟨w, hw⟩
  simp [Tm.eval] at hw

/-- In the positive reading `num 11` denotes `12`: `σ(x) = 12` is solvable in positive integers. -/
example : EqSolvablePos ⟨Tm.sig (Tm.var 0), Tm.num 11⟩ :=
  ⟨fun _ => 6, fun _ => by norm_num, by decide⟩

/-- `x + x = 1` (written `x + x = num 0` in the positive reading) has no positive solution. -/
example : ¬ EqSolvablePos ⟨Tm.add (Tm.var 0) (Tm.var 0), Tm.num 0⟩ := by
  rintro ⟨w, hpos, hw⟩
  simp only [Tm.evalPos] at hw
  have := hpos 0
  omega

/-- The Gödel numbering on an example: `x₁ + 0` has code `4·⟨4, 1⟩ + 2`. -/
example : Encodable.encode (Tm.add (Tm.var 1) (Tm.num 0)) = 4 * Nat.pair 4 1 + 2 := rfl

/-- The single equation of the system `{x = 3}` is solved by `x = 3`, `c = 0`, and has no
solution with `x = 2`, `c = 0`. -/
example : (single [(⟨Tm.var (), Tm.num 3⟩ : Eqn Unit)]).lhs.eval (Sum.elim (fun _ => 3) (fun _ => 0))
    = (single [(⟨Tm.var (), Tm.num 3⟩ : Eqn Unit)]).rhs.eval (Sum.elim (fun _ => 3) (fun _ => 0)) := by
  decide

example : (single [(⟨Tm.var (), Tm.num 3⟩ : Eqn Unit)]).lhs.eval (Sum.elim (fun _ => 2) (fun _ => 0))
    ≠ (single [(⟨Tm.var (), Tm.num 3⟩ : Eqn Unit)]).rhs.eval (Sum.elim (fun _ => 2) (fun _ => 0)) := by
  decide

end PSH10
