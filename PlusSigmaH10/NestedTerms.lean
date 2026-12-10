import PlusSigmaH10.FlatLanguages
import PlusSigmaH10.SingleEquation

/-!
# Theorem C with nested terms; Euler's function at powers of two

`PlusSigmaH10.FlatLanguages` proves Theorem C for finite systems of *atomic* formulas. Here the
decision problems allow arbitrary terms built from variables, numerals and `+` (and, for the
number-of-divisors function, `τ` nested freely). Each atomic system is a special case, by a
computable map, so these problems are undecidable too:

* `FlatLang.primeSqTerm_undecidable` — `⟨ℕ; +, P, Sq⟩`, formulas `s = t`, `P(t)`, `Sq(t)`;
* `FlatLang.tauTerm_undecidable` — `⟨ℕ; +, τ⟩`, equations `s = t` between terms with `τ` nested;
* `FlatLang.primeSqTermInt_undecidable` — `⟨ℤ; +, P, Sq⟩`.

Also proved: `FlatLang.totient_two_mul_le`, `FlatLang.totient_two_mul_eq_iff` — for `n ≥ 1`,
`φ(2n) ≤ n`, with equality exactly when `n` is a power of `2` (the open question on Euler's
function in the article).
-/

open PSH10

namespace FlatLang

/-! ## Euler's function at `2n` -/

theorem totient_two_pow_mul_odd (k m : ℕ) (hm : Odd m) :
    Nat.totient (2 ^ (k + 1) * m) = 2 ^ k * Nat.totient m := by
  have hcop : Nat.Coprime (2 ^ (k + 1)) m :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hm)
  rw [Nat.totient_mul hcop, Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos k)]
  simp

/-- `φ(2n) ≤ n` for every `n ≥ 1`. -/
theorem totient_two_mul_le {n : ℕ} (hn : 1 ≤ n) : Nat.totient (n + n) ≤ n := by
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  rw [show 2 ^ k * m + 2 ^ k * m = 2 ^ (k + 1) * m by ring, totient_two_pow_mul_odd k m hm]
  exact Nat.mul_le_mul_left _ (Nat.totient_le m)

/-- `φ(2n) = n` exactly when `n` is a power of `2` (for `n ≥ 1`). -/
theorem totient_two_mul_eq_iff {n : ℕ} (hn : 1 ≤ n) :
    Nat.totient (n + n) = n ↔ ∃ k, n = 2 ^ k := by
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  rw [show 2 ^ k * m + 2 ^ k * m = 2 ^ (k + 1) * m by ring, totient_two_pow_mul_odd k m hm]
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  constructor
  · intro h
    have h1 : Nat.totient m = m := Nat.eq_of_mul_eq_mul_left hpos h
    have hm1 : m = 1 := by
      by_contra hne
      have : 1 < m := by
        rcases hm with ⟨j, rfl⟩
        omega
      have := Nat.totient_lt m this
      omega
    exact ⟨k, by rw [hm1, mul_one]⟩
  · rintro ⟨j, hj⟩
    have hdvd : m ∣ 2 ^ j := ⟨2 ^ k, by rw [← hj]; ring⟩
    have hc : Nat.Coprime m (2 ^ j) :=
      Nat.Coprime.pow_right j (Nat.coprime_two_left.mpr hm).symm
    have hm1 : m = 1 := Nat.Coprime.eq_one_of_dvd hc hdvd
    subst hm1
    simp

/-! ## A primitive recursive eliminator for atomic formulas -/

/-- Definition by cases on an atomic formula with `ℕ`-numbered variables. -/
def LAtom.lift {m : ℕ} {β : Type} (fa : ℕ × ℕ × ℕ → β) (fc : ℕ × ℕ → β) (fr : Fin m × ℕ × ℕ → β)
    (a : LAtom m ℕ) : β :=
  Sum.elim fa (Sum.elim fc fr) (LAtom.equiv a)

theorem LAtom.primrec_lift {m : ℕ} {β : Type} [Primcodable β] {fa : ℕ × ℕ × ℕ → β}
    {fc : ℕ × ℕ → β} {fr : Fin m × ℕ × ℕ → β} (ha : Primrec fa) (hc : Primrec fc)
    (hr : Primrec fr) : Primrec (LAtom.lift fa fc fr) := by
  have hS : Primrec fun s : (ℕ × ℕ × ℕ) ⊕ ((ℕ × ℕ) ⊕ (Fin m × ℕ × ℕ)) =>
      Sum.elim fa (Sum.elim fc fr) s :=
    (Primrec.sumCasesOn Primrec.id (ha.comp Primrec.snd).to₂
      (Primrec.sumCasesOn Primrec.snd (hc.comp Primrec.snd).to₂
        (hr.comp Primrec.snd).to₂).to₂).of_eq
      (fun s => by rcases s with s | s | s <;> rfl)
  exact hS.comp (Primrec.of_equiv (e := (LAtom.equiv : LAtom m ℕ ≃ _)))

/-! ## `⟨ℕ; +, τ⟩` with nested terms -/

/-- Evaluation of a term with `τ` (the number of divisors) in place of `σ`. -/
def _root_.PSH10.Tm.evalTau (w : ℕ → ℕ) : Tm ℕ → ℕ
  | Tm.var i => w i
  | Tm.num n => n
  | Tm.add a b => a.evalTau w + b.evalTau w
  | Tm.sig a => (a.evalTau w).divisors.card

/-- A finite system of equations between terms built from variables, numerals, `+` and `τ`
(nested freely) has a solution in `ℕ`. -/
def TauTermSolvable (S : List (Eqn ℕ)) : Prop :=
  ∃ w : ℕ → ℕ, ∀ e ∈ S, e.lhs.evalTau w = e.rhs.evalTau w

/-- An atomic formula of `⟨ℕ; +, τ⟩` as an equation between terms. -/
def tauEqn : LAtom 1 ℕ → Eqn ℕ :=
  LAtom.lift (fun p => ⟨Tm.add (Tm.var p.1) (Tm.var p.2.1), Tm.var p.2.2⟩)
    (fun p => ⟨Tm.var p.1, Tm.num p.2⟩) (fun p => ⟨Tm.sig (Tm.var p.2.1), Tm.var p.2.2⟩)

theorem tauEqn_holds (w : ℕ → ℕ) (a : LAtom 1 ℕ) :
    (tauEqn a).lhs.evalTau w = (tauEqn a).rhs.evalTau w ↔ a.Holds RTau w := by
  cases a <;> rfl

theorem primrec_tauEqn : Primrec tauEqn :=
  LAtom.primrec_lift
    (Eqn.primrec_mk (Tm.primrec_add.comp (Tm.primrec_var.comp Primrec.fst)
      (Tm.primrec_var.comp (Primrec.fst.comp Primrec.snd)))
      (Tm.primrec_var.comp (Primrec.snd.comp Primrec.snd)))
    (Eqn.primrec_mk (Tm.primrec_var.comp Primrec.fst) (Tm.primrec_num.comp Primrec.snd))
    (Eqn.primrec_mk (Tm.primrec_sig.comp (Tm.primrec_var.comp (Primrec.fst.comp Primrec.snd)))
      (Tm.primrec_var.comp (Primrec.snd.comp Primrec.snd)))

/-- **Theorem C for `⟨ℕ; +, τ⟩`, with nested terms.** No algorithm decides whether a finite system
of equations between terms built from variables, numerals, `+` and `τ` has a solution in `ℕ`. -/
theorem tauTerm_undecidable : ¬ ComputablePred TauTermSolvable := fun h =>
  tau_undecidable (ComputablePred.computable_of_manyOneReducible
    ⟨fun S => S.map tauEqn, (Primrec.list_map Primrec.id (primrec_tauEqn.comp Primrec.snd).to₂).to_comp,
      fun S => by
        simp only [TauTermSolvable, LSolvable, LHolds, List.forall_mem_map, tauEqn_holds]⟩ h)

/-! ## Linear terms, for the primes and the squares -/

/-- Terms built from variables, numerals and `+`. -/
inductive LTm where
  | var : ℕ → LTm
  | num : ℕ → LTm
  | add : LTm → LTm → LTm

namespace LTm

def eval (w : ℕ → ℕ) : LTm → ℕ
  | var i => w i
  | num n => n
  | add a b => a.eval w + b.eval w

def evalZ (w : ℕ → ℤ) : LTm → ℤ
  | var i => w i
  | num n => n
  | add a b => a.evalZ w + b.evalZ w

/-- Gödel numbering: `var x ↦ 3x`, `num n ↦ 3n + 1`, `a + b ↦ 3·⟨a, b⟩ + 2`. -/
def encodeNat : LTm → ℕ
  | var x => 3 * x
  | num n => 3 * n + 1
  | add a b => 3 * Nat.pair (encodeNat a) (encodeNat b) + 2

def decodeNat (n : ℕ) : LTm :=
  if _h0 : n % 3 = 0 then var (n / 3)
  else if _h1 : n % 3 = 1 then num (n / 3)
  else
    have h : n / 3 < n := by omega
    have _h3 : (n / 3).unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) h
    have _h4 : (n / 3).unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) h
    add (decodeNat (n / 3).unpair.1) (decodeNat (n / 3).unpair.2)

theorem decodeNat_encodeNat : ∀ t : LTm, decodeNat (encodeNat t) = t
  | var x => by
      rw [encodeNat, decodeNat, dif_pos (by omega)]
      congr 1; omega
  | num n => by
      rw [encodeNat, decodeNat, dif_neg (by omega), dif_pos (by omega)]
      congr 1; omega
  | add a b => by
      have h : (3 * Nat.pair (encodeNat a) (encodeNat b) + 2) / 3
          = Nat.pair (encodeNat a) (encodeNat b) := by omega
      rw [encodeNat, decodeNat, dif_neg (by omega), dif_neg (by omega)]
      simp only [h, Nat.unpair_pair, decodeNat_encodeNat a, decodeNat_encodeNat b]

theorem encodeNat_decodeNat (n : ℕ) : encodeNat (decodeNat n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [decodeNat]
    split_ifs with h0 h1
    · simp only [encodeNat]; omega
    · simp only [encodeNat]; omega
    · have hlt : n / 3 < n := by omega
      simp only [encodeNat]
      rw [ih _ (lt_of_le_of_lt (Nat.unpair_left_le _) hlt),
        ih _ (lt_of_le_of_lt (Nat.unpair_right_le _) hlt), Nat.pair_unpair]
      omega

instance : Denumerable LTm :=
  Denumerable.mk' ⟨encodeNat, decodeNat, decodeNat_encodeNat, encodeNat_decodeNat⟩

theorem primrec_var : Primrec LTm.var :=
  Primrec.encode_iff.1
    ((Primrec.nat_mul.comp (Primrec.const 3) Primrec.id).of_eq fun _ => rfl)

theorem primrec_num : Primrec LTm.num :=
  Primrec.encode_iff.1
    ((Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id)).of_eq fun _ => rfl)

theorem primrec_add : Primrec₂ LTm.add :=
  Primrec₂.encode_iff.1
    ((Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 3)
          (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
            (Primrec.encode.comp Primrec.snd)))
        (Primrec.const 2)).of_eq fun _ => rfl)

end LTm

/-- Formulas of `+`, the primes and the squares: `s = t` (`inl`), `P(t)` (`inr (inl t)`),
`Sq(t)` (`inr (inr t)`). -/
abbrev PSForm : Type := (LTm × LTm) ⊕ (LTm ⊕ LTm)

/-- Truth in `ℕ`. -/
def PSForm.Holds (w : ℕ → ℕ) : PSForm → Prop
  | Sum.inl (s, t) => s.eval w = t.eval w
  | Sum.inr (Sum.inl t) => (t.eval w).Prime
  | Sum.inr (Sum.inr t) => IsSquare (t.eval w)

/-- Truth in `ℤ` (the primes are the positive primes). -/
def PSForm.HoldsZ (w : ℕ → ℤ) : PSForm → Prop
  | Sum.inl (s, t) => s.evalZ w = t.evalZ w
  | Sum.inr (Sum.inl t) => ∃ p : ℕ, p.Prime ∧ t.evalZ w = p
  | Sum.inr (Sum.inr t) => IsSquare (t.evalZ w)

/-- A finite system of formulas `s = t`, `P(t)`, `Sq(t)` has a solution in `ℕ`. -/
def PSTermSolvable (S : List PSForm) : Prop := ∃ w : ℕ → ℕ, ∀ φ ∈ S, φ.Holds w

/-- The same in `ℤ`. -/
def PSTermSolvableZ (S : List PSForm) : Prop := ∃ w : ℕ → ℤ, ∀ φ ∈ S, φ.HoldsZ w

/-- An atomic formula of `⟨+, P, Sq⟩` as a formula with terms. -/
def psForm : LAtom 2 ℕ → PSForm :=
  LAtom.lift (fun p => Sum.inl (LTm.add (LTm.var p.1) (LTm.var p.2.1), LTm.var p.2.2))
    (fun p => Sum.inl (LTm.var p.1, LTm.num p.2))
    (fun p => if p.1 = 0 then Sum.inr (Sum.inl (LTm.var p.2.1))
      else Sum.inr (Sum.inr (LTm.var p.2.1)))

theorem psForm_holds (w : ℕ → ℕ) (a : LAtom 2 ℕ) : (psForm a).Holds w ↔ a.Holds RPS w := by
  rcases a with ⟨x, y, z⟩ | ⟨x, c⟩ | ⟨r, x, y⟩
  · rfl
  · rfl
  · fin_cases r <;> simp [psForm, LAtom.lift, LAtom.equiv, PSForm.Holds, LTm.eval, LAtom.Holds, RPS]

theorem psForm_holdsZ (w : ℕ → ℤ) (a : LAtom 2 ℕ) : (psForm a).HoldsZ w ↔ a.HoldsZ RPSZ w := by
  rcases a with ⟨x, y, z⟩ | ⟨x, c⟩ | ⟨r, x, y⟩
  · rfl
  · rfl
  · fin_cases r <;> simp [psForm, LAtom.lift, LAtom.equiv, PSForm.HoldsZ, LTm.evalZ,
      LAtom.HoldsZ, RPSZ]

theorem primrec_psForm : Primrec psForm := by
  refine LAtom.primrec_lift
    (Primrec.sumInl.comp ((LTm.primrec_add.comp (LTm.primrec_var.comp Primrec.fst)
      (LTm.primrec_var.comp (Primrec.fst.comp Primrec.snd))).pair
      (LTm.primrec_var.comp (Primrec.snd.comp Primrec.snd))))
    (Primrec.sumInl.comp ((LTm.primrec_var.comp Primrec.fst).pair
      (LTm.primrec_num.comp Primrec.snd))) ?_
  exact Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0))
    (Primrec.sumInr.comp (Primrec.sumInl.comp (LTm.primrec_var.comp (Primrec.fst.comp Primrec.snd))))
    (Primrec.sumInr.comp (Primrec.sumInr.comp (LTm.primrec_var.comp (Primrec.fst.comp Primrec.snd))))

/-- **Theorem C for `⟨ℕ; +, P, Sq⟩`, with terms.** No algorithm decides whether a finite system
of formulas `s = t`, `P(t)`, `Sq(t)`, with `s`, `t` built from variables, numerals and `+`, has a
solution in `ℕ`. -/
theorem primeSqTerm_undecidable : ¬ ComputablePred PSTermSolvable := fun h =>
  primeSq_undecidable (ComputablePred.computable_of_manyOneReducible
    ⟨fun S => S.map psForm, (Primrec.list_map Primrec.id (primrec_psForm.comp Primrec.snd).to₂).to_comp,
      fun S => by
        simp only [PSTermSolvable, LSolvable, LHolds, List.forall_mem_map, psForm_holds]⟩ h)

/-- **Theorem C for `⟨ℤ; +, P, Sq⟩`, with terms.** The same in `ℤ`. -/
theorem primeSqTermInt_undecidable : ¬ ComputablePred PSTermSolvableZ := fun h =>
  primeSqInt_undecidable (ComputablePred.computable_of_manyOneReducible
    ⟨fun S => S.map psForm, (Primrec.list_map Primrec.id (primrec_psForm.comp Primrec.snd).to₂).to_comp,
      fun S => by
        simp only [PSTermSolvableZ, ZSolvable, List.forall_mem_map, psForm_holdsZ]⟩ h)

/-! Sanity checks. -/

/-- `x + x = 14` and `P(x)`: solvable (`x = 7`). -/
example : PSTermSolvable [Sum.inl (LTm.add (LTm.var 0) (LTm.var 0), LTm.num 14),
    Sum.inr (Sum.inl (LTm.var 0))] :=
  ⟨fun _ => 7, by simp [PSForm.Holds, LTm.eval]; norm_num⟩

/-- `τ(τ(x)) = 2` with `x = 4`: `τ(4) = 3`, `τ(3) = 2`. -/
example : TauTermSolvable [⟨Tm.sig (Tm.sig (Tm.var 0)), Tm.num 2⟩, ⟨Tm.var 0, Tm.num 4⟩] :=
  ⟨fun _ => 4, by simp [Tm.evalTau]; decide⟩

end FlatLang
