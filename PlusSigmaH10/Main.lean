import PlusSigmaH10.Multiplication
import PlusSigmaH10.Systems

/-!
# The main theorems

`PSH10.mulDef` (multiplication is a finite `+σ` system), `PSH10.plusSigma_undecidable`,
`PSH10.plusSigma_finiteness_undecidable`, `PSH10.plusSigma_positive_undecidable`, in the strict normal
form (finitely many variables, each occurring in the system).
-/

open ArithmeticFunction Finset

/-! ## Step 5b: the multiplication formula is a finite `+σ` system -/

namespace PSH10

open PlusSigma

/-- `c · t` as a term (repeated addition). -/
def Tm.nmul {ι : Type} : ℕ → Tm ι → Tm ι
  | 0, _ => Tm.num 0
  | c + 1, t => Tm.add (Tm.nmul c t) t

theorem Tm.eval_nmul {ι : Type} (w : ι → ℕ) (c : ℕ) (t : Tm ι) :
    (Tm.nmul c t).eval w = c * t.eval w := by
  induction c with
  | zero => simp [Tm.nmul, Tm.eval]
  | succ c ih => simp only [Tm.nmul, Tm.eval, ih]; ring

theorem Tm.eval_lift {ι κ : Type} (f : ι → κ) (t : Tm ι) (u : κ → ℕ) :
    (t.subst (Tm.var ∘ f)).eval u = t.eval (u ∘ f) := by
  rw [Tm.eval_subst]; rfl

theorem psdef_eq_terms {γ : Type} (t₁ t₂ : Tm γ) {F G : (γ → ℕ) → ℕ}
    (h₁ : ∀ w, t₁.eval w = F w) (h₂ : ∀ w, t₂.eval w = G w) (o₁ : t₁.SigOK) (o₂ : t₂.SigOK) :
    PSDef {w | F w = G w} :=
  PSDef.ext (psdef_atom t₁ t₂ o₁ o₂) (fun w => by simp only [Set.mem_setOf_eq, h₁, h₂])

theorem psdef_exists_term {γ : Type} {R : ℕ → (γ → ℕ) → Prop}
    (h : PSDef {u : Option γ → ℕ | R (u none) (u ∘ some)}) : PSDef {w | ∃ x, R x w} :=
  PSDef.ext (psdef_ex1 h) (fun _ => Iff.rfl)

theorem psdef_and {γ : Type} {A B : (γ → ℕ) → Prop} (hA : PSDef {w | A w}) (hB : PSDef {w | B w}) :
    PSDef {w | A w ∧ B w} :=
  PSDef.ext (psdef_inter hA hB) (fun _ => Iff.rfl)

theorem Tm.sigOK_nmul {ι : Type} (c : ℕ) {t : Tm ι} (ht : t.SigOK) : (Tm.nmul c t).SigOK := by
  induction c with
  | zero => trivial
  | succ c ih => exact ⟨ih, ht⟩

theorem psdef_primeS {γ : Type} {F : (γ → ℕ) → ℕ} (t : Tm γ) (ht : ∀ w, t.eval w = F w)
    (hto : t.SigOK) : PSDef {w | PrimeS (F w)} := by
  have h : PSDef {w | ∃ m, F w = m + 1 ∧ sigma 1 (m + 1) = m + 1 + 1} := by
    apply psdef_exists_term
    apply psdef_and
    · exact psdef_eq_terms (t.subst (Tm.var ∘ some)) (Tm.add (Tm.var none) (Tm.num 1))
        (by intro u; simp only [Tm.eval, Tm.eval_lift, ht] <;> rfl) (fun _ => rfl)
        (Tm.sigOK_lift _ hto) ⟨trivial, trivial⟩
    · exact psdef_eq_terms (Tm.sig (Tm.add (Tm.var none) (Tm.num 1)))
        (Tm.add (Tm.add (Tm.var none) (Tm.num 1)) (Tm.num 1)) (fun _ => rfl) (fun _ => rfl)
        ⟨⟨trivial, trivial⟩, fun w => by simp [Tm.eval]⟩ ⟨⟨trivial, trivial⟩, trivial⟩
  refine PSDef.ext h (fun w => ?_)
  show (∃ m, F w = m + 1 ∧ sigma 1 (m + 1) = m + 1 + 1) ↔ PrimeS (F w)
  unfold PrimeS
  constructor
  · rintro ⟨m, hm, hs⟩; rw [hm]; exact hs
  · intro h
    rcases Nat.eq_zero_or_pos (F w) with h0 | h0
    · rw [h0] at h; simp at h
    · exact ⟨F w - 1, by omega, by rw [show F w - 1 + 1 = F w by omega]; exact h⟩

theorem psdef_oddSq {γ : Type} {F : (γ → ℕ) → ℕ} (t : Tm γ) (ht : ∀ w, t.eval w = F w)
    (hto : t.SigOK) : PSDef {w | OddSq (F w)} := by
  have h : PSDef {w | ∃ j k, F w = 2 * j + 1 ∧ sigma 1 (2 * j + 1) = 2 * k + 1} := by
    apply psdef_exists_term
    apply psdef_exists_term
    apply psdef_and
    · exact psdef_eq_terms (t.subst (Tm.var ∘ some ∘ some))
        (Tm.add (Tm.nmul 2 (Tm.var (some none))) (Tm.num 1))
        (by intro u; simp only [Tm.eval, Tm.eval_lift, ht] <;> rfl)
        (by intro u; simp only [Tm.eval, Tm.eval_nmul] <;> rfl)
        (Tm.sigOK_lift _ hto) ⟨Tm.sigOK_nmul 2 trivial, trivial⟩
    · exact psdef_eq_terms (Tm.sig (Tm.add (Tm.nmul 2 (Tm.var (some none))) (Tm.num 1)))
        (Tm.add (Tm.nmul 2 (Tm.var none)) (Tm.num 1))
        (by intro u; simp only [Tm.eval, Tm.eval_nmul] <;> rfl)
        (by intro u; simp only [Tm.eval, Tm.eval_nmul] <;> rfl)
        ⟨⟨Tm.sigOK_nmul 2 trivial, trivial⟩, fun w => by simp [Tm.eval]⟩
        ⟨Tm.sigOK_nmul 2 trivial, trivial⟩
  refine PSDef.ext h (fun w => ?_)
  show (∃ j k, F w = 2 * j + 1 ∧ sigma 1 (2 * j + 1) = 2 * k + 1) ↔ OddSq (F w)
  unfold OddSq
  constructor
  · rintro ⟨j, k, h1, h2⟩; exact ⟨j, k, h1, by rw [h1]; exact h2⟩
  · rintro ⟨j, k, h1, h2⟩; exact ⟨j, k, h1, by rw [← h1]; exact h2⟩

theorem psdef_psq {γ : Type} {F G : (γ → ℕ) → ℕ} (t T : Tm γ) (ht : ∀ w, t.eval w = F w)
    (hT : ∀ w, T.eval w = G w) (hto : t.SigOK) (hTo : T.SigOK) : PSDef {w | PSq (F w) (G w)} := by
  unfold PSq
  apply psdef_and (psdef_primeS t ht hto)
  apply psdef_and
  · apply psdef_exists_term
    exact psdef_eq_terms (t.subst (Tm.var ∘ some)) (Tm.add (Tm.var none) (Tm.num 7)) (by intro u; simp only [Tm.eval, Tm.eval_nmul, Tm.eval_lift, ht, hT] <;> rfl) (fun _ => rfl) (Tm.sigOK_lift _ hto) ⟨trivial, trivial⟩
  · apply psdef_exists_term
    apply psdef_and (psdef_oddSq (Tm.var none) (fun _ => rfl) trivial)
    apply psdef_and (psdef_oddSq (Tm.add (Tm.var none) (Tm.nmul 8 (t.subst (Tm.var ∘ some)))) (by intro u; simp only [Tm.eval, Tm.eval_nmul, Tm.eval_lift, ht, hT] <;> rfl) ⟨trivial, (Tm.sigOK_nmul 8 (Tm.sigOK_lift _ hto))⟩)
    apply psdef_and (psdef_oddSq (Tm.add (Tm.add (Tm.var none) (Tm.nmul 16 (t.subst (Tm.var ∘ some)))) (Tm.num 8)) (by intro u; simp only [Tm.eval, Tm.eval_nmul, Tm.eval_lift, ht, hT] <;> rfl) ⟨⟨trivial, (Tm.sigOK_nmul 16 (Tm.sigOK_lift _ hto))⟩, trivial⟩)
    exact psdef_eq_terms (Tm.add (Tm.nmul 4 (T.subst (Tm.var ∘ some))) (Tm.num 1)) (Tm.add (Tm.var none) (Tm.nmul 4 (t.subst (Tm.var ∘ some)))) (by intro u; simp only [Tm.eval, Tm.eval_nmul, Tm.eval_lift, ht, hT] <;> rfl) (by intro u; simp only [Tm.eval, Tm.eval_nmul, Tm.eval_lift, ht, hT] <;> rfl) ⟨(Tm.sigOK_nmul 4 (Tm.sigOK_lift _ hTo)), trivial⟩ ⟨trivial, (Tm.sigOK_nmul 4 (Tm.sigOK_lift _ hto))⟩

theorem psdef_sq {γ : Type} {F G : (γ → ℕ) → ℕ} (t T : Tm γ) (ht : ∀ w, t.eval w = F w)
    (hT : ∀ w, T.eval w = G w) (hto : t.SigOK) (hTo : T.SigOK) :
    PSDef {w | PlusSigma.Sq (F w) (G w)} := by
  unfold PlusSigma.Sq
  apply psdef_exists_term
  apply psdef_exists_term
  apply psdef_exists_term
  apply psdef_exists_term
  apply psdef_and (psdef_psq (Tm.var (some (some (some none)))) (Tm.var (some (some none))) (fun _ => rfl) (fun _ => rfl) trivial trivial)
  apply psdef_and
  · apply psdef_exists_term
    exact psdef_eq_terms (Tm.var (some (some (some (some none))))) (Tm.add (Tm.add (Tm.nmul 4 (t.subst (Tm.var ∘ some ∘ some ∘ some ∘ some ∘ some))) (Tm.var none)) (Tm.num 1)) (fun _ => rfl) (by intro u; simp only [Tm.eval, Tm.eval_nmul, Tm.eval_lift, ht, hT] <;> rfl) trivial ⟨⟨(Tm.sigOK_nmul 4 (Tm.sigOK_lift _ hto)), trivial⟩, trivial⟩
  apply psdef_and (psdef_oddSq (Tm.var (some none)) (fun _ => rfl) trivial)
  apply psdef_and
  · apply psdef_exists_term
    exact psdef_eq_terms (Tm.var (some (some none))) (Tm.add (Tm.var (some (some (some none)))) (Tm.var none)) (fun _ => rfl) (fun _ => rfl) trivial ⟨trivial, trivial⟩
  apply psdef_and (psdef_oddSq (Tm.add (Tm.add (Tm.add (Tm.var (some none)) (Tm.nmul 4 (Tm.var (some (some (some none)))))) (Tm.nmul 8 (t.subst (Tm.var ∘ some ∘ some ∘ some ∘ some)))) (Tm.num 4)) (by intro u; simp only [Tm.eval, Tm.eval_nmul, Tm.eval_lift, ht, hT] <;> rfl) ⟨⟨⟨trivial, (Tm.sigOK_nmul 4 trivial)⟩, (Tm.sigOK_nmul 8 (Tm.sigOK_lift _ hto))⟩, trivial⟩)
  apply psdef_and (psdef_oddSq (Tm.var none) (fun _ => rfl) trivial)
  apply psdef_and
  · apply psdef_exists_term
    exact psdef_eq_terms (Tm.var (some none)) (Tm.add (Tm.var (some (some (some none)))) (Tm.var none)) (fun _ => rfl) (fun _ => rfl) trivial ⟨trivial, trivial⟩
  apply psdef_and (psdef_oddSq (Tm.add (Tm.add (Tm.add (Tm.var none) (Tm.nmul 4 (Tm.var (some (some (some none)))))) (Tm.nmul 16 (t.subst (Tm.var ∘ some ∘ some ∘ some ∘ some)))) (Tm.num 4)) (by intro u; simp only [Tm.eval, Tm.eval_nmul, Tm.eval_lift, ht, hT] <;> rfl) ⟨⟨⟨trivial, (Tm.sigOK_nmul 4 trivial)⟩, (Tm.sigOK_nmul 16 (Tm.sigOK_lift _ hto))⟩, trivial⟩)
  exact psdef_eq_terms (Tm.add (Tm.nmul 8 (T.subst (Tm.var ∘ some ∘ some ∘ some ∘ some))) (Tm.nmul 2 (Tm.var (some none)))) (Tm.add (Tm.var (some (some none))) (Tm.var none)) (by intro u; simp only [Tm.eval, Tm.eval_nmul, Tm.eval_lift, ht, hT] <;> rfl) (fun _ => rfl) ⟨(Tm.sigOK_nmul 8 (Tm.sigOK_lift _ hTo)), (Tm.sigOK_nmul 2 trivial)⟩ ⟨trivial, trivial⟩

theorem psdef_mul {γ : Type} {F G H : (γ → ℕ) → ℕ} (tx ty tz : Tm γ)
    (hx : ∀ w, tx.eval w = F w) (hy : ∀ w, ty.eval w = G w) (hz : ∀ w, tz.eval w = H w)
    (hxo : tx.SigOK) (hyo : ty.SigOK) (hzo : tz.SigOK) :
    PSDef {w | PlusSigma.Mul (F w) (G w) (H w)} := by
  unfold PlusSigma.Mul
  apply psdef_exists_term
  apply psdef_exists_term
  apply psdef_exists_term
  apply psdef_and (psdef_sq (Tm.add (tx.subst (Tm.var ∘ some ∘ some ∘ some)) (ty.subst (Tm.var ∘ some ∘ some ∘ some))) (Tm.var (some (some none))) (by intro u; simp only [Tm.eval, Tm.eval_nmul, Tm.eval_lift, hx, hy, hz] <;> rfl) (fun _ => rfl) ⟨(Tm.sigOK_lift _ hxo), (Tm.sigOK_lift _ hyo)⟩ trivial)
  apply psdef_and (psdef_sq (tx.subst (Tm.var ∘ some ∘ some ∘ some)) (Tm.var (some none)) (by intro u; simp only [Tm.eval, Tm.eval_nmul, Tm.eval_lift, hx, hy, hz] <;> rfl) (fun _ => rfl) (Tm.sigOK_lift _ hxo) trivial)
  apply psdef_and (psdef_sq (ty.subst (Tm.var ∘ some ∘ some ∘ some)) (Tm.var none) (by intro u; simp only [Tm.eval, Tm.eval_nmul, Tm.eval_lift, hx, hy, hz] <;> rfl) (fun _ => rfl) (Tm.sigOK_lift _ hyo) trivial)
  exact psdef_eq_terms (Tm.var (some (some none))) (Tm.add (Tm.add (Tm.var (some none)) (Tm.var none)) (Tm.nmul 2 (tz.subst (Tm.var ∘ some ∘ some ∘ some)))) (fun _ => rfl) (by intro u; simp only [Tm.eval, Tm.eval_nmul, Tm.eval_lift, hx, hy, hz] <;> rfl) trivial ⟨⟨trivial, trivial⟩, (Tm.sigOK_nmul 2 (Tm.sigOK_lift _ hzo))⟩

/-- **Multiplication is defined by a finite `+σ` system** (no hypothesis). -/
theorem mulDef : PSDef {v : Fin 3 → ℕ | v 2 = v 0 * v 1} :=
  PSDef.ext (psdef_mul (Tm.var 0) (Tm.var 1) (Tm.var 2) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) trivial trivial trivial) (fun v => PlusSigma.mul_iff _ _ _)

/-- First form of the main theorem: a finite `+σ` system with a parameter variable `x₀` whose
solvability in `ℕ` is not a computable predicate of the parameter. No hypothesis. -/
theorem plusSigma_undecidable_aux :
    ∃ (ι : Type) (x₀ : ι) (E : List (Eqn ι)),
      ¬ ComputablePred fun n : ℕ => ∃ w : ι → ℕ, w x₀ = n ∧ Holds w E := by
  obtain ⟨ι, x₀, E, -, h⟩ := undecidable_of_mulDef mulDef
  exact ⟨ι, x₀, E, h⟩


/-! ### The positive-integer variant

Every `σ`-argument of the system produced above is `≥ 1` under every assignment (`EqOK`). A generic
translation then moves solvability to positive integers: shift each variable by one, compensate the
shift with numerals, and give every `σ`-argument `a` its own fresh variable `[a]` constrained by
`[a] + cnt a = T a`. In the translated system every `σ` is applied to a single variable, so the
value `σ 0` is never used on positive assignments. -/

namespace Pos

variable {ι : Type}

/-- Occurrences of variables outside `σ` (each shifts the value by one). -/
def cnt : Tm ι → ℕ
  | Tm.var _ => 1
  | Tm.num _ => 0
  | Tm.add a b => cnt a + cnt b
  | Tm.sig _ => 0

/-- The shifted term: variables are the shifted copies, `σ a` becomes `σ [a]`. -/
def T : Tm ι → Tm (ι ⊕ Tm ι)
  | Tm.var x => Tm.var (Sum.inl x)
  | Tm.num n => Tm.num n
  | Tm.add a b => Tm.add (T a) (T b)
  | Tm.sig a => Tm.sig (Tm.var (Sum.inr a))

/-- The defining equations `[a] + cnt a = T a` of the fresh variables of `t`. -/
def C : Tm ι → List (Eqn (ι ⊕ Tm ι))
  | Tm.var _ => []
  | Tm.num _ => []
  | Tm.add a b => C a ++ C b
  | Tm.sig a => C a ++ [⟨Tm.add (Tm.var (Sum.inr a)) (Tm.num (cnt a)), T a⟩]

/-- Translation of one equation `l = r`. -/
def tr (e : Eqn ι) : List (Eqn (ι ⊕ Tm ι)) :=
  C e.lhs ++ C e.rhs ++
    [⟨Tm.add (T e.lhs) (Tm.num (cnt e.rhs)), Tm.add (T e.rhs) (Tm.num (cnt e.lhs))⟩]

/-- Translation of a system. -/
def trS (E : List (Eqn ι)) : List (Eqn (ι ⊕ Tm ι)) := E.flatMap tr

theorem holds_single {κ : Type} (w : κ → ℕ) (e : Eqn κ) :
    Holds w [e] ↔ e.lhs.eval w = e.rhs.eval w := by
  simp [Holds]

theorem holds_flatMap {κ μ : Type} (w : μ → ℕ) (E : List κ) (f : κ → List (Eqn μ)) :
    Holds w (E.flatMap f) ↔ ∀ e ∈ E, Holds w (f e) := by
  simp only [Holds, List.mem_flatMap]
  constructor
  · intro h e he e' he'; exact h e' ⟨e, he, he'⟩
  · rintro h e' ⟨e, he, he'⟩; exact h e he e' he'

/-- The shift invariant: under the defining equations, `T t = t + cnt t`. -/
theorem inv (w : ι → ℕ) (w' : ι ⊕ Tm ι → ℕ) (hw : ∀ x, w' (Sum.inl x) = w x + 1) :
    ∀ t : Tm ι, Holds w' (C t) → (T t).eval w' = t.eval w + cnt t
  | Tm.var x, _ => by simp [T, Tm.eval, cnt, hw]
  | Tm.num n, _ => by simp [T, Tm.eval, cnt]
  | Tm.add a b, h => by
      rw [C, holds_append] at h
      simp only [T, Tm.eval, cnt, inv w w' hw a h.1, inv w w' hw b h.2]; ring
  | Tm.sig a, h => by
      rw [C, holds_append, holds_single] at h
      have e1 := inv w w' hw a h.1
      have e2 := h.2
      simp only [Tm.eval] at e2
      rw [e1] at e2
      have e3 : w' (Sum.inr a) = a.eval w := by omega
      simp only [T, Tm.eval, cnt]
      rw [e3, add_zero]

/-- The positive assignment attached to a natural-number assignment. -/
def lift (w : ι → ℕ) : ι ⊕ Tm ι → ℕ := Sum.elim (fun x => w x + 1) (fun a => max 1 (a.eval w))

theorem lift_pos (w : ι → ℕ) : ∀ i, 0 < lift w i
  | Sum.inl _ => Nat.succ_pos _
  | Sum.inr _ => lt_of_lt_of_le Nat.one_pos (le_max_left _ _)

theorem C_holds (w : ι → ℕ) : ∀ t : Tm ι, t.SigOK → Holds (lift w) (C t)
  | Tm.var _, _ => by simp [C, Holds]
  | Tm.num _, _ => by simp [C, Holds]
  | Tm.add a b, h => by rw [C, holds_append]; exact ⟨C_holds w a h.1, C_holds w b h.2⟩
  | Tm.sig a, h => by
      rw [C, holds_append, holds_single]
      refine ⟨C_holds w a h.1, ?_⟩
      simp only [Tm.eval]
      rw [inv w (lift w) (fun _ => rfl) a (C_holds w a h.1)]
      show max 1 (a.eval w) + cnt a = a.eval w + cnt a
      rw [max_eq_right (h.2 w)]

theorem tr_sound (w' : ι ⊕ Tm ι → ℕ) (hpos : ∀ i, 0 < w' i) (E : List (Eqn ι))
    (h : Holds w' (trS E)) : Holds (fun x => w' (Sum.inl x) - 1) E := by
  have hw : ∀ x, w' (Sum.inl x) = (fun x => w' (Sum.inl x) - 1) x + 1 := fun x => by
    have := hpos (Sum.inl x); simp only; omega
  rw [trS, holds_flatMap] at h
  intro e he
  have h1 := h e he
  rw [tr, holds_append, holds_append, holds_single] at h1
  obtain ⟨⟨hl, hr⟩, heq⟩ := h1
  simp only [Tm.eval] at heq
  rw [inv _ w' hw _ hl, inv _ w' hw _ hr] at heq
  omega

theorem tr_complete (w : ι → ℕ) (E : List (Eqn ι)) (hok : EqOK E) (h : Holds w E) :
    Holds (lift w) (trS E) := by
  rw [trS, holds_flatMap]
  intro e he
  rw [tr, holds_append, holds_append, holds_single]
  refine ⟨⟨C_holds w _ (hok e he).1, C_holds w _ (hok e he).2⟩, ?_⟩
  simp only [Tm.eval]
  rw [inv w (lift w) (fun _ => rfl) _ (C_holds w _ (hok e he).1),
    inv w (lift w) (fun _ => rfl) _ (C_holds w _ (hok e he).2), h e he]
  ring

/-- In translated terms, `σ` is only ever applied to a variable. -/
def SigVar {κ : Type} : Tm κ → Prop
  | Tm.var _ => True
  | Tm.num _ => True
  | Tm.add a b => SigVar a ∧ SigVar b
  | Tm.sig (Tm.var _) => True
  | Tm.sig _ => False

theorem sigVar_T : ∀ t : Tm ι, SigVar (T t)
  | Tm.var _ => trivial
  | Tm.num _ => trivial
  | Tm.add a b => ⟨sigVar_T a, sigVar_T b⟩
  | Tm.sig _ => trivial

theorem sigVar_C : ∀ t : Tm ι, ∀ e ∈ C t, SigVar e.lhs ∧ SigVar e.rhs
  | Tm.var _ => by simp [C]
  | Tm.num _ => by simp [C]
  | Tm.add a b => by
      intro e he; rw [C, List.mem_append] at he
      rcases he with h | h; exacts [sigVar_C a e h, sigVar_C b e h]
  | Tm.sig a => by
      intro e he; rw [C, List.mem_append] at he
      rcases he with h | h
      · exact sigVar_C a e h
      · simp only [List.mem_singleton] at h; subst h; exact ⟨⟨trivial, trivial⟩, sigVar_T a⟩

theorem sigVar_trS (E : List (Eqn ι)) : ∀ e ∈ trS E, SigVar e.lhs ∧ SigVar e.rhs := by
  intro e he
  rw [trS, List.mem_flatMap] at he
  obtain ⟨e₀, -, he⟩ := he
  rw [tr, List.mem_append, List.mem_append] at he
  rcases he with (h | h) | h
  · exact sigVar_C _ e h
  · exact sigVar_C _ e h
  · simp only [List.mem_singleton] at h; subst h
    exact ⟨⟨sigVar_T _, trivial⟩, ⟨sigVar_T _, trivial⟩⟩

end Pos

/-- Transfer of undecidability to positive solutions (parameter shifted by one). -/
theorem undecidable_pos_of_ok {ι : Type} (x₀ : ι) (E : List (Eqn ι)) (hok : EqOK E)
    (hE : ¬ ComputablePred fun n : ℕ => ∃ w : ι → ℕ, w x₀ = n ∧ Holds w E) :
    ¬ ComputablePred fun n : ℕ =>
      ∃ w : ι ⊕ Tm ι → ℕ, (∀ i, 0 < w i) ∧ w (Sum.inl x₀) = n ∧ Holds w (Pos.trS E) := by
  intro hc
  apply hE
  obtain ⟨f, hf, hfe⟩ := ComputablePred.computable_iff.mp hc
  refine ComputablePred.computable_iff.mpr ⟨fun n => f (n + 1), hf.comp Computable.succ, ?_⟩
  funext n
  have := congrFun hfe (n + 1)
  simp only at this ⊢
  rw [← this]
  apply propext
  constructor
  · rintro ⟨w, hw, hh⟩
    exact ⟨Pos.lift w, Pos.lift_pos w, by simp [Pos.lift, hw], Pos.tr_complete w E hok hh⟩
  · rintro ⟨w', hpos, hw', hh⟩
    exact ⟨fun x => w' (Sum.inl x) - 1, by simp only [hw']; omega, Pos.tr_sound w' hpos E hh⟩

/-- **Positive-integer variant**, first form. There is a finite
`+σ` system, in which `σ` is applied only to variables, with a distinguished variable `x₀`, such that
"the system has a solution in positive integers with `x₀ = n`" is not computable in `n`. -/
theorem plusSigma_positive_undecidable_aux :
    ∃ (ι : Type) (x₀ : ι) (E : List (Eqn ι)), (∀ e ∈ E, Pos.SigVar e.lhs ∧ Pos.SigVar e.rhs) ∧
      ¬ ComputablePred fun n : ℕ => ∃ w : ι → ℕ, (∀ i, 0 < w i) ∧ w x₀ = n ∧ Holds w E := by
  obtain ⟨ι, x₀, E, hok, hE⟩ := undecidable_of_mulDef mulDef
  exact ⟨_, Sum.inl x₀, Pos.trS E, Pos.sigVar_trS E, undecidable_pos_of_ok x₀ E hok hE⟩


/-! ### Normal form: finitely many variables, every one occurring in the system

The statements above quantify over assignments to an arbitrary variable type `ι`. The final theorems
below use a strict normal form: `ι` is finite and every variable occurs in some equation, so a
solution is exactly an assignment to the variables of the system, and "finitely many solutions" has
its usual meaning. -/

/-- The variables of a term, with repetitions. -/
def Tm.vl {ι : Type} : Tm ι → List ι
  | Tm.var i => [i]
  | Tm.num _ => []
  | Tm.add a b => a.vl ++ b.vl
  | Tm.sig a => a.vl

/-- The variable `i` occurs in some equation of `E`. -/
def Occurs {ι : Type} (i : ι) (E : List (Eqn ι)) : Prop := ∃ e ∈ E, i ∈ e.lhs.vl ∨ i ∈ e.rhs.vl

theorem Tm.eval_congr {ι : Type} {w w' : ι → ℕ} :
    ∀ t : Tm ι, (∀ i ∈ t.vl, w i = w' i) → t.eval w = t.eval w'
  | Tm.var i, h => h i (by simp [Tm.vl])
  | Tm.num _, _ => rfl
  | Tm.add a b, h => by
      simp only [Tm.eval]
      rw [Tm.eval_congr a (fun i hi => h i (by simp [Tm.vl, hi])),
        Tm.eval_congr b (fun i hi => h i (by simp [Tm.vl, hi]))]
  | Tm.sig a, h => by simp only [Tm.eval]; rw [Tm.eval_congr a h]

theorem holds_congr {ι : Type} {w w' : ι → ℕ} (E : List (Eqn ι))
    (h : ∀ i, Occurs i E → w i = w' i) : Holds w E ↔ Holds w' E := by
  have key : ∀ e ∈ E, e.lhs.eval w = e.lhs.eval w' ∧ e.rhs.eval w = e.rhs.eval w' := fun e he =>
    ⟨Tm.eval_congr _ (fun i hi => h i ⟨e, he, Or.inl hi⟩),
      Tm.eval_congr _ (fun i hi => h i ⟨e, he, Or.inr hi⟩)⟩
  constructor
  · intro H e he; rw [← (key e he).1, ← (key e he).2]; exact H e he
  · intro H e he; rw [(key e he).1, (key e he).2]; exact H e he

theorem holds_cons {ι : Type} (w : ι → ℕ) (e : Eqn ι) (E : List (Eqn ι)) :
    Holds w (e :: E) ↔ e.lhs.eval w = e.rhs.eval w ∧ Holds w E := by
  simp [Holds]

theorem Tm.vl_subst_var {ι κ : Type} (f : ι → κ) :
    ∀ t : Tm ι, (t.subst (Tm.var ∘ f)).vl = t.vl.map f
  | Tm.var _ => rfl
  | Tm.num _ => rfl
  | Tm.add a b => by simp only [Tm.subst, Tm.vl, List.map_append, Tm.vl_subst_var f a,
      Tm.vl_subst_var f b]
  | Tm.sig a => Tm.vl_subst_var f a

section Restrict

variable {ι : Type} (E : List (Eqn ι))

/-- The variables that occur in `E`. -/
def OVar : Type := {i : ι // Occurs i E}

open Classical in
/-- Restriction substitution: occurring variables to themselves, the others to `0`. -/
noncomputable def rs : ι → Tm (OVar E) := fun i => if h : Occurs i E then Tm.var ⟨i, h⟩ else Tm.num 0

/-- The system `E` written in its occurring variables. -/
noncomputable def restr : List (Eqn (OVar E)) := E.map (Eqn.subst (rs E))

theorem finite_oVar : Finite (OVar E) := by
  have hs : {i : ι | Occurs i E} ⊆ {i | i ∈ E.flatMap (fun e => e.lhs.vl ++ e.rhs.vl)} := by
    rintro i ⟨e, he, h⟩
    simp only [Set.mem_setOf_eq, List.mem_flatMap, List.mem_append]
    exact ⟨e, he, h⟩
  exact ((List.finite_toSet _).subset hs).to_subtype

theorem rs_eval {w' : OVar E → ℕ} {i : ι} (hi : Occurs i E) : (rs E i).eval w' = w' ⟨i, hi⟩ := by
  simp [rs, hi, Tm.eval]

theorem restr_of (w : ι → ℕ) (h : Holds w E) : Holds (w ∘ Subtype.val) (restr E) := by
  rw [restr, holds_subst]
  exact (holds_congr E (fun i hi => by rw [rs_eval E hi]; rfl)).mpr h

open Classical in
theorem of_restr (w' : OVar E → ℕ) (c : ℕ) (h : Holds w' (restr E)) :
    Holds (fun i => if hi : Occurs i E then w' ⟨i, hi⟩ else c) E := by
  rw [restr, holds_subst] at h
  exact (holds_congr E (fun i hi => by rw [rs_eval E hi, dif_pos hi])).mp h

theorem vl_subst_rs : ∀ t : Tm ι, ∀ i (hi : Occurs i E), i ∈ t.vl →
    (⟨i, hi⟩ : OVar E) ∈ (t.subst (rs E)).vl
  | Tm.var j, i, hi, h => by
      simp only [Tm.vl, List.mem_singleton] at h
      subst h
      simp [Tm.subst, rs, hi, Tm.vl]
  | Tm.num _, _, _, h => by simp [Tm.vl] at h
  | Tm.add a b, i, hi, h => by
      simp only [Tm.vl, List.mem_append] at h
      simp only [Tm.subst, Tm.vl, List.mem_append]
      rcases h with h | h
      exacts [Or.inl (vl_subst_rs a i hi h), Or.inr (vl_subst_rs b i hi h)]
  | Tm.sig a, i, hi, h => vl_subst_rs a i hi h

theorem occurs_restr (j : OVar E) : Occurs j (restr E) := by
  rcases j with ⟨i, hi⟩
  have hi' := hi
  obtain ⟨e, he, h⟩ := hi'
  refine ⟨e.subst (rs E), List.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩
  rcases h with h | h
  exacts [Or.inl (vl_subst_rs E _ i hi h), Or.inr (vl_subst_rs E _ i hi h)]

theorem sigVar_subst_rs : ∀ t : Tm ι, Pos.SigVar t → (∀ i ∈ t.vl, Occurs i E) →
    Pos.SigVar (t.subst (rs E))
  | Tm.var i, _, _ => by
      simp only [Tm.subst, rs]; split <;> trivial
  | Tm.num _, _, _ => trivial
  | Tm.add a b, h, ho => ⟨sigVar_subst_rs a h.1 (fun i hi => ho i (by simp [Tm.vl, hi])),
      sigVar_subst_rs b h.2 (fun i hi => ho i (by simp [Tm.vl, hi]))⟩
  | Tm.sig (Tm.var i), _, ho => by
      have hi : Occurs i E := ho i (by simp [Tm.vl])
      simp only [Tm.subst, rs, dif_pos hi]
      trivial
  | Tm.sig (Tm.num _), h, _ => by simp [Pos.SigVar] at h
  | Tm.sig (Tm.add _ _), h, _ => by simp [Pos.SigVar] at h
  | Tm.sig (Tm.sig _), h, _ => by simp [Pos.SigVar] at h

theorem sigVar_restr (h : ∀ e ∈ E, Pos.SigVar e.lhs ∧ Pos.SigVar e.rhs) :
    ∀ e ∈ restr E, Pos.SigVar e.lhs ∧ Pos.SigVar e.rhs := by
  intro e he
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
  exact ⟨sigVar_subst_rs E _ (h e₀ he₀).1 (fun i hi => ⟨e₀, he₀, Or.inl hi⟩),
    sigVar_subst_rs E _ (h e₀ he₀).2 (fun i hi => ⟨e₀, he₀, Or.inr hi⟩)⟩

end Restrict

open Classical in
/-- Normalization over `ℕ`: the parameter is made to occur (by the equation `x₀ = x₀`), then the
system is restricted to its occurring variables. -/
theorem normal_nat {ι : Type} (x₀ : ι) (E : List (Eqn ι))
    (hE : ¬ ComputablePred fun n : ℕ => ∃ w : ι → ℕ, w x₀ = n ∧ Holds w E) :
    ∃ (κ : Type), Finite κ ∧ ∃ (y₀ : κ) (F : List (Eqn κ)), (∀ j, Occurs j F) ∧
      ¬ ComputablePred fun n : ℕ => ∃ w : κ → ℕ, w y₀ = n ∧ Holds w F := by
  set E₁ : List (Eqn ι) := ⟨Tm.var x₀, Tm.var x₀⟩ :: E with hE₁
  have h1 : ∀ w, Holds w E₁ ↔ Holds w E := fun w => by rw [hE₁, holds_cons]; simp
  have hx : Occurs x₀ E₁ := ⟨_, List.mem_cons_self .., Or.inl (by simp [Tm.vl])⟩
  refine ⟨OVar E₁, finite_oVar E₁, ⟨x₀, hx⟩, restr E₁, occurs_restr E₁,
    fun hc => hE (ComputablePred.of_eq hc (fun n => ?_))⟩
  constructor
  · rintro ⟨w', hw', hh⟩
    refine ⟨fun i => if hi : Occurs i E₁ then w' ⟨i, hi⟩ else 0, ?_, (h1 _).mp (of_restr E₁ w' 0 hh)⟩
    show (if hi : Occurs x₀ E₁ then w' ⟨x₀, hi⟩ else 0) = n
    rw [dif_pos hx]; exact hw'
  · rintro ⟨w, hw, hh⟩
    exact ⟨w ∘ Subtype.val, hw, restr_of E₁ w ((h1 w).mpr hh)⟩

open Classical in
/-- Normalization over the positive integers (unused variables are set to `1`). -/
theorem normal_pos {ι : Type} (x₀ : ι) (E : List (Eqn ι))
    (hS : ∀ e ∈ E, Pos.SigVar e.lhs ∧ Pos.SigVar e.rhs)
    (hE : ¬ ComputablePred fun n : ℕ => ∃ w : ι → ℕ, (∀ i, 0 < w i) ∧ w x₀ = n ∧ Holds w E) :
    ∃ (κ : Type), Finite κ ∧ ∃ (y₀ : κ) (F : List (Eqn κ)), (∀ j, Occurs j F) ∧
      (∀ e ∈ F, Pos.SigVar e.lhs ∧ Pos.SigVar e.rhs) ∧
      ¬ ComputablePred fun n : ℕ => ∃ w : κ → ℕ, (∀ j, 0 < w j) ∧ w y₀ = n ∧ Holds w F := by
  set E₁ : List (Eqn ι) := ⟨Tm.var x₀, Tm.var x₀⟩ :: E with hE₁
  have h1 : ∀ w, Holds w E₁ ↔ Holds w E := fun w => by rw [hE₁, holds_cons]; simp
  have hx : Occurs x₀ E₁ := ⟨_, List.mem_cons_self .., Or.inl (by simp [Tm.vl])⟩
  have hS₁ : ∀ e ∈ E₁, Pos.SigVar e.lhs ∧ Pos.SigVar e.rhs := by
    intro e he
    rcases List.mem_cons.mp he with rfl | h
    · exact ⟨trivial, trivial⟩
    · exact hS e h
  refine ⟨OVar E₁, finite_oVar E₁, ⟨x₀, hx⟩, restr E₁, occurs_restr E₁, sigVar_restr E₁ hS₁,
    fun hc => hE (ComputablePred.of_eq hc (fun n => ?_))⟩
  constructor
  · rintro ⟨w', hpos, hw', hh⟩
    refine ⟨fun i => if hi : Occurs i E₁ then w' ⟨i, hi⟩ else 1, fun i => ?_, ?_,
      (h1 _).mp (of_restr E₁ w' 1 hh)⟩
    · show 0 < (if hi : Occurs i E₁ then w' ⟨i, hi⟩ else 1)
      split
      · exact hpos _
      · exact Nat.one_pos
    · show (if hi : Occurs x₀ E₁ then w' ⟨x₀, hi⟩ else 1) = n
      rw [dif_pos hx]; exact hw'
  · rintro ⟨w, hpos, hw, hh⟩
    exact ⟨w ∘ Subtype.val, fun j => hpos _, hw, restr_of E₁ w ((h1 w).mpr hh)⟩

/-- **Main theorem** (no hypothesis). There is a finite system `E` of equations
between terms built from variables, numerals, `+` and `σ`, in finitely many variables each of which
occurs in `E`, with a distinguished variable `x₀`, such that "`E` has a solution in `ℕ` with
`x₀ = n`" is not a computable predicate of `n`. -/
theorem plusSigma_undecidable :
    ∃ (ι : Type), Finite ι ∧ ∃ (x₀ : ι) (E : List (Eqn ι)), (∀ i, Occurs i E) ∧
      ¬ ComputablePred fun n : ℕ => ∃ w : ι → ℕ, w x₀ = n ∧ Holds w E := by
  obtain ⟨ι, x₀, E, h⟩ := plusSigma_undecidable_aux
  exact normal_nat x₀ E h

/-- **Finiteness is undecidable too**: there is a finite `+σ` system in finitely many variables,
each occurring, with a parameter `x₀`, such that "the system has only finitely many solutions with
`x₀ = n`" is not computable in `n`. (A variable `y` with the equation `y = y` is added: every
solvable instance then has infinitely many solutions.) -/
theorem plusSigma_finiteness_undecidable :
    ∃ (ι : Type), Finite ι ∧ ∃ (x₀ : ι) (E : List (Eqn ι)), (∀ i, Occurs i E) ∧
      ¬ ComputablePred fun n : ℕ => Set.Finite {w : ι → ℕ | w x₀ = n ∧ Holds w E} := by
  obtain ⟨ι, hfin, x₀, E, hocc, hE⟩ := plusSigma_undecidable
  set F : List (Eqn (Option ι)) :=
    ⟨Tm.var none, Tm.var none⟩ :: E.map (Eqn.subst (Tm.var ∘ some)) with hF
  have hh : ∀ w : Option ι → ℕ, Holds w F ↔ Holds (w ∘ some) E := fun w => by
    rw [hF, holds_cons, holds_subst]; simp only [true_and]; rfl
  refine ⟨Option ι, inferInstance, some x₀, F, fun j => ?_, fun hc => hE ?_⟩
  · rcases j with _ | i
    · exact ⟨_, List.mem_cons_self .., Or.inl (by simp [Tm.vl])⟩
    · obtain ⟨e, he, h⟩ := hocc i
      refine ⟨e.subst (Tm.var ∘ some), List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, rfl⟩), ?_⟩
      simp only [Eqn.subst, Tm.vl_subst_var, List.mem_map]
      rcases h with h | h
      exacts [Or.inl ⟨i, h, rfl⟩, Or.inr ⟨i, h, rfl⟩]
  have key : ∀ n : ℕ, Set.Finite {w : Option ι → ℕ | w (some x₀) = n ∧ Holds w F} ↔
      ¬ ∃ w : ι → ℕ, w x₀ = n ∧ Holds w E := by
    intro n
    constructor
    · rintro hfin' ⟨w, hw, hE'⟩
      have hinf : Set.Infinite {w' : Option ι → ℕ | w' (some x₀) = n ∧ Holds w' F} :=
        Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (Option.elim' k w : Option ι → ℕ))
          (fun a b hab => congrFun hab none) (fun k => ⟨hw, (hh _).mpr hE'⟩)
      exact hinf hfin'
    · intro hno
      convert Set.finite_empty
      ext w
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hw hE'
      exact hno ⟨w ∘ some, hw, (hh w).mp hE'⟩
  have hc' : ComputablePred fun n : ℕ => ¬ ∃ w : ι → ℕ, w x₀ = n ∧ Holds w E :=
    ComputablePred.of_eq hc key
  exact ComputablePred.of_eq hc'.not (fun n => not_not)

/-- **Positive-integer variant** (no hypothesis). There is a finite
`+σ` system in finitely many variables, each occurring, in which `σ` is applied only to variables,
with a distinguished variable `x₀`, such that "the system has a solution in positive integers with
`x₀ = n`" is not computable in `n`. -/
theorem plusSigma_positive_undecidable :
    ∃ (ι : Type), Finite ι ∧ ∃ (x₀ : ι) (E : List (Eqn ι)), (∀ i, Occurs i E) ∧
      (∀ e ∈ E, Pos.SigVar e.lhs ∧ Pos.SigVar e.rhs) ∧
      ¬ ComputablePred fun n : ℕ => ∃ w : ι → ℕ, (∀ i, 0 < w i) ∧ w x₀ = n ∧ Holds w E := by
  obtain ⟨ι, x₀, E, hS, h⟩ := plusSigma_positive_undecidable_aux
  exact normal_pos x₀ E hS h

end PSH10
