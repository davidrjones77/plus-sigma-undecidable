import PlusSigmaH10.Main

/-!
# The decision problem with systems as data; r.e. sets are `+σ`-definable

`PSH10.flat_undecidable`, `PSH10.flat_pos_undecidable`, `PSH10.plusSigma_re`,
`PSH10.plusSigma_re_normal`.
-/

open ArithmeticFunction Finset

/-! ## Step 7: the decision problem, with systems as data

The theorems above give one fixed system with a parameter. Here systems are data: a system is a list of
atomic equations `x + y = z`, `x = c`, `σ x = y` over variables `ℕ`, coded by Mathlib's standard
`Primcodable` instances for `ℕ`, products, sums and lists. No algorithm decides which lists are solvable
(`flat_undecidable`), and the same holds over the positive integers with every numeral positive
(`flat_pos_undecidable`). -/

namespace PSH10

open ArithmeticFunction

deriving instance Countable for Tm

/-- Atomic equations over a variable type `κ`: `x + y = z`, `x = c`, `σ x = y`. -/
inductive GAtom (κ : Type) where
  | add : κ → κ → κ → GAtom κ
  | const : κ → ℕ → GAtom κ
  | sig : κ → κ → GAtom κ
  deriving Countable

namespace GAtom

/-- Meaning over `ℕ`. -/
def Holds {κ : Type} (u : κ → ℕ) : GAtom κ → Prop
  | add x y z => u x + u y = u z
  | const x c => u x = c
  | sig x y => sigma 1 (u x) = u y

/-- Meaning over the positive integers: `const x c` stands for `x = c + 1`, so every numeral is positive. -/
def HoldsPos {κ : Type} (u : κ → ℕ) : GAtom κ → Prop
  | add x y z => u x + u y = u z
  | const x c => u x = c + 1
  | sig x y => sigma 1 (u x) = u y

end GAtom

/-- A list of atoms holds under `u`. -/
def GHolds {κ : Type} (u : κ → ℕ) (F : List (GAtom κ)) : Prop := ∀ a ∈ F, a.Holds u

/-- A list of atoms holds under `u`, positive meaning. -/
def GHoldsPos {κ : Type} (u : κ → ℕ) (F : List (GAtom κ)) : Prop := ∀ a ∈ F, a.HoldsPos u

theorem gholds_append {κ : Type} (u : κ → ℕ) (F G : List (GAtom κ)) :
    GHolds u (F ++ G) ↔ GHolds u F ∧ GHolds u G := by
  simp only [GHolds, List.mem_append]
  constructor
  · intro h; exact ⟨fun a ha => h a (Or.inl ha), fun a ha => h a (Or.inr ha)⟩
  · rintro ⟨h1, h2⟩ a (ha | ha)
    exacts [h1 a ha, h2 a ha]

theorem gholds_single {κ : Type} (u : κ → ℕ) (a : GAtom κ) : GHolds u [a] ↔ a.Holds u := by
  simp [GHolds]

theorem gholds_flatMap {κ μ : Type} (u : μ → ℕ) (E : List κ) (f : κ → List (GAtom μ)) :
    GHolds u (E.flatMap f) ↔ ∀ e ∈ E, GHolds u (f e) := by
  simp only [GHolds, List.mem_flatMap]
  constructor
  · intro h e he a ha; exact h a ⟨e, he, ha⟩
  · rintro h a ⟨e, he, ha⟩; exact h e he a ha

/-! ### Flattening a term: one variable per subterm -/

section Flatten

variable {γ : Type}

/-- The variable that carries the value of a term. -/
def tv : Tm γ → γ ⊕ Tm γ
  | Tm.var x => Sum.inl x
  | Tm.num n => Sum.inr (Tm.num n)
  | Tm.add a b => Sum.inr (Tm.add a b)
  | Tm.sig a => Sum.inr (Tm.sig a)

/-- The atoms that tie each subterm variable to its value. -/
def fl : Tm γ → List (GAtom (γ ⊕ Tm γ))
  | Tm.var _ => []
  | Tm.num n => [GAtom.const (Sum.inr (Tm.num n)) n]
  | Tm.add a b => fl a ++ fl b ++ [GAtom.add (tv a) (tv b) (Sum.inr (Tm.add a b))]
  | Tm.sig a => fl a ++ [GAtom.sig (tv a) (Sum.inr (Tm.sig a))]

theorem fl_sound (u : γ ⊕ Tm γ → ℕ) :
    ∀ t : Tm γ, GHolds u (fl t) → u (tv t) = t.eval (u ∘ Sum.inl)
  | Tm.var _, _ => rfl
  | Tm.num n, h => by
      rw [fl, gholds_single] at h
      exact h
  | Tm.add a b, h => by
      rw [fl, gholds_append, gholds_append, gholds_single] at h
      obtain ⟨⟨ha, hb⟩, hab⟩ := h
      simp only [GAtom.Holds] at hab
      show u (Sum.inr (Tm.add a b)) = a.eval (u ∘ Sum.inl) + b.eval (u ∘ Sum.inl)
      rw [← fl_sound u a ha, ← fl_sound u b hb]
      exact hab.symm
  | Tm.sig a, h => by
      rw [fl, gholds_append, gholds_single] at h
      obtain ⟨ha, hs⟩ := h
      simp only [GAtom.Holds] at hs
      show u (Sum.inr (Tm.sig a)) = sigma 1 (a.eval (u ∘ Sum.inl))
      rw [← fl_sound u a ha]
      exact hs.symm

/-- The assignment that gives every subterm variable its value. -/
def lift0 (v : γ → ℕ) : γ ⊕ Tm γ → ℕ := Sum.elim v (fun t => t.eval v)

theorem lift0_tv (v : γ → ℕ) : ∀ t : Tm γ, lift0 v (tv t) = t.eval v
  | Tm.var _ => rfl
  | Tm.num _ => rfl
  | Tm.add _ _ => rfl
  | Tm.sig _ => rfl

theorem fl_complete (v : γ → ℕ) : ∀ t : Tm γ, GHolds (lift0 v) (fl t)
  | Tm.var _ => by simp [fl, GHolds]
  | Tm.num _ => by
      rw [fl, gholds_single]
      rfl
  | Tm.add a b => by
      rw [fl, gholds_append, gholds_append, gholds_single]
      refine ⟨⟨fl_complete v a, fl_complete v b⟩, ?_⟩
      show lift0 v (tv a) + lift0 v (tv b) = (Tm.add a b).eval v
      rw [lift0_tv, lift0_tv]
      rfl
  | Tm.sig a => by
      rw [fl, gholds_append, gholds_single]
      refine ⟨fl_complete v a, ?_⟩
      show sigma 1 (lift0 v (tv a)) = (Tm.sig a).eval v
      rw [lift0_tv]
      rfl

/-- Every `σ`-atom of a list has a first argument `≥ 1` under `u`. -/
def SigPos {κ : Type} (u : κ → ℕ) (F : List (GAtom κ)) : Prop :=
  ∀ x y, GAtom.sig x y ∈ F → 1 ≤ u x

theorem fl_sigpos (v : γ → ℕ) : ∀ t : Tm γ, t.SigOK → SigPos (lift0 v) (fl t)
  | Tm.var _, _ => by intro x y h; simp [fl] at h
  | Tm.num _, _ => by intro x y h; simp [fl] at h
  | Tm.add a b, h => by
      intro x y hm
      rw [fl, List.mem_append, List.mem_append, List.mem_singleton] at hm
      rcases hm with (hm | hm) | hm
      · exact fl_sigpos v a h.1 x y hm
      · exact fl_sigpos v b h.2 x y hm
      · exact absurd hm (by simp)
  | Tm.sig a, h => by
      intro x y hm
      rw [fl, List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | hm
      · exact fl_sigpos v a h.1 x y hm
      · injection hm with hx _
        subst hx
        rw [lift0_tv]
        exact h.2 v

/-- The variable carrying `0` (the value of the numeral `0`). -/
def zv : γ ⊕ Tm γ := Sum.inr (Tm.num 0)

/-- Flattening an equation `l = r`. -/
def flE (e : Eqn γ) : List (GAtom (γ ⊕ Tm γ)) :=
  fl e.lhs ++ fl e.rhs ++ [GAtom.const zv 0, GAtom.add (tv e.lhs) zv (tv e.rhs)]

/-- Flattening a system. -/
def flS (E : List (Eqn γ)) : List (GAtom (γ ⊕ Tm γ)) := E.flatMap flE

theorem flS_sound (u : γ ⊕ Tm γ → ℕ) (E : List (Eqn γ)) (h : GHolds u (flS E)) :
    Holds (u ∘ Sum.inl) E := by
  rw [flS, gholds_flatMap] at h
  intro e he
  have h1 := h e he
  rw [flE, gholds_append, gholds_append] at h1
  obtain ⟨⟨hl, hr⟩, hz⟩ := h1
  have hz0 : u zv = 0 := hz _ (List.mem_cons_self ..)
  have hzl : u (tv e.lhs) + u zv = u (tv e.rhs) :=
    hz _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  rw [← fl_sound u _ hl, ← fl_sound u _ hr]
  omega

theorem flS_complete (v : γ → ℕ) (E : List (Eqn γ)) (h : Holds v E) :
    GHolds (lift0 v) (flS E) := by
  rw [flS, gholds_flatMap]
  intro e he
  rw [flE, gholds_append, gholds_append]
  refine ⟨⟨fl_complete v _, fl_complete v _⟩, ?_⟩
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · rfl
  · show lift0 v (tv e.lhs) + lift0 v zv = lift0 v (tv e.rhs)
    rw [lift0_tv, lift0_tv, h e he]
    rfl

theorem flS_sigpos (v : γ → ℕ) (E : List (Eqn γ)) (hok : EqOK E) :
    SigPos (lift0 v) (flS E) := by
  intro x y hm
  rw [flS, List.mem_flatMap] at hm
  obtain ⟨e, he, hm⟩ := hm
  rw [flE, List.mem_append, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · exact fl_sigpos v _ (hok e he).1 x y hm
  · exact fl_sigpos v _ (hok e he).2 x y hm
  · simp at hm

end Flatten

/-! ### Shifting to the positive integers -/

section Shift

variable {κ : Type}

/-- Variables of the shifted system: the old ones (shifted by one), two fresh ones per atom, and `1`. -/
abbrev SV (κ : Type) : Type := κ ⊕ ((GAtom κ × Bool) ⊕ Unit)

def sv (x : κ) : SV κ := Sum.inl x
def fv (a : GAtom κ) (b : Bool) : SV κ := Sum.inr (Sum.inl (a, b))
def oneV : SV κ := Sum.inr (Sum.inr ())

/-- The positive atoms replacing one atom (old variable `x` becomes `x + 1`). -/
def shiftA : GAtom κ → List (GAtom (SV κ))
  | GAtom.add x y z =>
      [GAtom.add (sv x) (sv y) (fv (GAtom.add x y z) false),
       GAtom.add (sv z) oneV (fv (GAtom.add x y z) false)]
  | GAtom.const x c => [GAtom.const (sv x) c]
  | GAtom.sig x y =>
      [GAtom.add (fv (GAtom.sig x y) false) oneV (sv x),
       GAtom.add (fv (GAtom.sig x y) true) oneV (sv y),
       GAtom.sig (fv (GAtom.sig x y) false) (fv (GAtom.sig x y) true)]

/-- The shifted system. -/
def shiftS (F : List (GAtom κ)) : List (GAtom (SV κ)) := GAtom.const oneV 0 :: F.flatMap shiftA

theorem shiftS_sound (u : SV κ → ℕ) (hpos : ∀ i, 0 < u i) (F : List (GAtom κ))
    (h : GHoldsPos u (shiftS F)) : GHolds (fun x => u (sv x) - 1) F := by
  have h1 : u oneV = 1 := h _ (List.mem_cons_self ..)
  intro a ha
  have hA : ∀ b ∈ shiftA a, b.HoldsPos u := fun b hb =>
    h b (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨a, ha, hb⟩))
  cases a with
  | add x y z =>
      have e1 := hA (GAtom.add (sv x) (sv y) (fv (GAtom.add x y z) false)) (by simp [shiftA])
      have e2 := hA (GAtom.add (sv z) oneV (fv (GAtom.add x y z) false)) (by simp [shiftA])
      simp only [GAtom.HoldsPos] at e1 e2
      have := hpos (sv x); have := hpos (sv y); have := hpos (sv z)
      show u (sv x) - 1 + (u (sv y) - 1) = u (sv z) - 1
      omega
  | const x c =>
      have e1 := hA (GAtom.const (sv x) c) (by simp [shiftA])
      simp only [GAtom.HoldsPos] at e1
      show u (sv x) - 1 = c
      omega
  | sig x y =>
      have e1 := hA (GAtom.add (fv (GAtom.sig x y) false) oneV (sv x)) (by simp [shiftA])
      have e2 := hA (GAtom.add (fv (GAtom.sig x y) true) oneV (sv y)) (by simp [shiftA])
      have e3 := hA (GAtom.sig (fv (GAtom.sig x y) false) (fv (GAtom.sig x y) true)) (by simp [shiftA])
      simp only [GAtom.HoldsPos] at e1 e2 e3
      show sigma 1 (u (sv x) - 1) = u (sv y) - 1
      rw [show u (sv x) - 1 = u (fv (GAtom.sig x y) false) by omega,
        show u (sv y) - 1 = u (fv (GAtom.sig x y) true) by omega]
      exact e3

/-- Values of the fresh variables in the completeness direction. -/
def fval (u : κ → ℕ) : GAtom κ → Bool → ℕ
  | GAtom.add x y _, _ => u x + u y + 2
  | GAtom.const _ _, _ => 1
  | GAtom.sig x _, false => max 1 (u x)
  | GAtom.sig _ y, true => max 1 (u y)

/-- The positive assignment attached to a solution `u` of `F`. -/
def shiftW (u : κ → ℕ) : SV κ → ℕ
  | Sum.inl x => u x + 1
  | Sum.inr (Sum.inl (a, b)) => fval u a b
  | Sum.inr (Sum.inr ()) => 1

theorem shiftW_pos (u : κ → ℕ) : ∀ i, 0 < shiftW u i
  | Sum.inl _ => Nat.succ_pos _
  | Sum.inr (Sum.inl (GAtom.add _ _ _, _)) => by simp [shiftW, fval]
  | Sum.inr (Sum.inl (GAtom.const _ _, _)) => by simp [shiftW, fval]
  | Sum.inr (Sum.inl (GAtom.sig _ _, false)) => by simp [shiftW, fval]
  | Sum.inr (Sum.inl (GAtom.sig _ _, true)) => by simp [shiftW, fval]
  | Sum.inr (Sum.inr ()) => Nat.one_pos

theorem shiftS_complete (u : κ → ℕ) (F : List (GAtom κ)) (h : GHolds u F) (hs : SigPos u F) :
    GHoldsPos (shiftW u) (shiftS F) := by
  intro b hb
  rcases List.mem_cons.1 hb with rfl | hb
  · rfl
  obtain ⟨a, ha, hb⟩ := List.mem_flatMap.1 hb
  have hua := h a ha
  cases a with
  | add x y z =>
      simp only [GAtom.Holds] at hua
      simp only [shiftA, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · show u x + 1 + (u y + 1) = u x + u y + 2
        ring
      · show u z + 1 + 1 = u x + u y + 2
        omega
  | const x c =>
      simp only [GAtom.Holds] at hua
      simp only [shiftA, List.mem_cons, List.not_mem_nil, or_false] at hb
      subst hb
      show u x + 1 = c + 1
      omega
  | sig x y =>
      simp only [GAtom.Holds] at hua
      have hx : 1 ≤ u x := hs x y ha
      have hy : 1 ≤ u y := by
        rw [← hua]
        exact sigma_pos 1 _ (by omega)
      simp only [shiftA, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · show max 1 (u x) + 1 = u x + 1
        rw [max_eq_right hx]
      · show max 1 (u y) + 1 = u y + 1
        rw [max_eq_right hy]
      · show sigma 1 (max 1 (u x)) = max 1 (u y)
        rw [max_eq_right hx, max_eq_right hy]
        exact hua

end Shift

/-! ### Systems over `ℕ`-indexed variables, as data -/

/-- An atom with variables in `ℕ`: `inl (x, y, z)` is `x + y = z`, `inr (inl (x, c))` is `x = c`,
`inr (inr (x, y))` is `σ x = y`. `Primcodable` by Mathlib's instances. -/
abbrev Atom : Type := (ℕ × ℕ × ℕ) ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ))

/-- Meaning of an atom over `ℕ`. -/
def Atom.Holds (w : ℕ → ℕ) : Atom → Prop
  | Sum.inl (x, y, z) => w x + w y = w z
  | Sum.inr (Sum.inl (x, c)) => w x = c
  | Sum.inr (Sum.inr (x, y)) => sigma 1 (w x) = w y

/-- Meaning of an atom over the positive integers: `inr (inl (x, c))` is `x = c + 1`. -/
def Atom.HoldsPos (w : ℕ → ℕ) : Atom → Prop
  | Sum.inl (x, y, z) => w x + w y = w z
  | Sum.inr (Sum.inl (x, c)) => w x = c + 1
  | Sum.inr (Sum.inr (x, y)) => sigma 1 (w x) = w y

/-- **The decision problem.** A finite list of atoms has a solution in `ℕ`. -/
def FlatSolvable (S : List Atom) : Prop := ∃ w : ℕ → ℕ, ∀ a ∈ S, a.Holds w

/-- **The decision problem over the positive integers.** -/
def FlatSolvablePos (S : List Atom) : Prop := ∃ w : ℕ → ℕ, (∀ i, 0 < w i) ∧ ∀ a ∈ S, a.HoldsPos w

/-- Renaming the variables of an atom into `ℕ`. -/
def GAtom.toAtom {κ : Type} (e : κ → ℕ) : GAtom κ → Atom
  | GAtom.add x y z => Sum.inl (e x, e y, e z)
  | GAtom.const x c => Sum.inr (Sum.inl (e x, c))
  | GAtom.sig x y => Sum.inr (Sum.inr (e x, e y))

theorem toAtom_holds {κ : Type} (e : κ → ℕ) (w : ℕ → ℕ) :
    ∀ a : GAtom κ, (a.toAtom e).Holds w ↔ a.Holds (w ∘ e)
  | GAtom.add _ _ _ => Iff.rfl
  | GAtom.const _ _ => Iff.rfl
  | GAtom.sig _ _ => Iff.rfl

theorem toAtom_holdsPos {κ : Type} (e : κ → ℕ) (w : ℕ → ℕ) :
    ∀ a : GAtom κ, (a.toAtom e).HoldsPos w ↔ a.HoldsPos (w ∘ e)
  | GAtom.add _ _ _ => Iff.rfl
  | GAtom.const _ _ => Iff.rfl
  | GAtom.sig _ _ => Iff.rfl

/-- The restriction to occurring variables preserves `EqOK`. -/
theorem eqOK_restr {ι : Type} (E : List (Eqn ι)) (hok : EqOK E) : EqOK (restr E) := by
  unfold restr
  refine eqOK_map_subst hok _ (fun i => ?_)
  unfold rs
  split <;> trivial

open Classical in
/-- The main theorem in normal form, keeping `EqOK` (every `σ`-argument is `≥ 1` identically). -/
theorem plusSigma_undecidable_ok :
    ∃ (ι : Type), Finite ι ∧ ∃ (x₀ : ι) (E : List (Eqn ι)), EqOK E ∧
      ¬ ComputablePred fun n : ℕ => ∃ w : ι → ℕ, w x₀ = n ∧ Holds w E := by
  obtain ⟨ι, x₀, E, hok, hE⟩ := undecidable_of_mulDef mulDef
  set E₁ : List (Eqn ι) := ⟨Tm.var x₀, Tm.var x₀⟩ :: E with hE₁
  have h1 : ∀ w, Holds w E₁ ↔ Holds w E := fun w => by rw [hE₁, holds_cons]; simp
  have hx : Occurs x₀ E₁ := ⟨_, List.mem_cons_self .., Or.inl (by simp [Tm.vl])⟩
  have hok₁ : EqOK E₁ := by
    intro e he
    rcases List.mem_cons.1 he with rfl | h
    · exact ⟨trivial, trivial⟩
    · exact hok e h
  refine ⟨OVar E₁, finite_oVar E₁, ⟨x₀, hx⟩, restr E₁, eqOK_restr E₁ hok₁,
    fun hc => hE (ComputablePred.of_eq hc (fun n => ?_))⟩
  constructor
  · rintro ⟨w', hw', hh⟩
    refine ⟨fun i => if hi : Occurs i E₁ then w' ⟨i, hi⟩ else 0, ?_, (h1 _).mp (of_restr E₁ w' 0 hh)⟩
    show (if hi : Occurs x₀ E₁ then w' ⟨x₀, hi⟩ else 0) = n
    rw [dif_pos hx]; exact hw'
  · rintro ⟨w, hw, hh⟩
    exact ⟨w ∘ Subtype.val, hw, restr_of E₁ w ((h1 w).mpr hh)⟩

/-- Transfer of non-computability along a computable map. -/
theorem not_computablePred_of_reduce {α : Type} [Primcodable α] {P : α → Prop} {Q : ℕ → Prop}
    (f : ℕ → α) (hf : Computable f) (hPQ : ∀ n, P (f n) ↔ Q n) (hQ : ¬ ComputablePred Q) :
    ¬ ComputablePred P := by
  intro hc
  apply hQ
  obtain ⟨g, hg, hge⟩ := ComputablePred.computable_iff.mp hc
  refine ComputablePred.computable_iff.mpr ⟨fun n => g (f n), hg.comp hf, ?_⟩
  funext n
  have := congrFun hge (f n)
  simp only at this ⊢
  rw [← this]
  exact propext (hPQ n).symm

theorem computable_param (F : List Atom) (v : ℕ) :
    Computable fun n : ℕ => F ++ [(Sum.inr (Sum.inl (v, n)) : Atom)] :=
  Computable.list_append.comp (Computable.const F)
    (Computable.list_cons.comp
      (Computable.sumInr.comp (Computable.sumInl.comp ((Computable.const v).pair Computable.id)))
      (Computable.const []))

/-- **Hilbert's tenth problem for `+` and `σ`.** No algorithm decides whether a finite list of
equations `x + y = z`, `x = c`, `σ x = y` (variables and numerals in `ℕ`) has a solution in `ℕ`. -/
theorem flat_undecidable : ¬ ComputablePred FlatSolvable := by
  obtain ⟨ι, hfin, x₀, E, -, hE⟩ := plusSigma_undecidable_ok
  haveI := hfin
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (ι ⊕ Tm ι)
  set F : List Atom := (flS E).map (GAtom.toAtom e) with hF
  refine not_computablePred_of_reduce (fun n => F ++ [(Sum.inr (Sum.inl (e (Sum.inl x₀), n)) : Atom)])
    (computable_param F _) (fun n => ?_) hE
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨(w ∘ e) ∘ Sum.inl, ?_, flS_sound (w ∘ e) E ?_⟩
    · exact hw _ (List.mem_append_right _ (List.mem_singleton_self _))
    · intro a ha
      exact (toAtom_holds e w a).1 (hw _ (List.mem_append_left _ (List.mem_map_of_mem ha)))
  · rintro ⟨v, hv, hh⟩
    refine ⟨Function.extend e (lift0 v) (fun _ => 0), ?_⟩
    have hext : (Function.extend e (lift0 v) fun _ => 0) ∘ e = lift0 v :=
      funext fun k => he.extend_apply _ _ k
    intro a ha
    rw [List.mem_append] at ha
    rcases ha with ha | ha
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      rw [toAtom_holds, hext]
      exact flS_complete v E hh b hb
    · rw [List.mem_singleton] at ha
      subst ha
      show Function.extend e (lift0 v) (fun _ => 0) (e (Sum.inl x₀)) = n
      rw [he.extend_apply]
      exact hv

/-- **Hilbert's tenth problem for `+` and `σ` over the positive integers.** No algorithm decides
whether a finite list of equations `x + y = z`, `x = c + 1`, `σ x = y` has a solution in positive
integers. Every numeral in such a list is positive. -/
theorem flat_pos_undecidable : ¬ ComputablePred FlatSolvablePos := by
  obtain ⟨ι, hfin, x₀, E, hok, hE⟩ := plusSigma_undecidable_ok
  haveI := hfin
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (SV (ι ⊕ Tm ι))
  set G : List Atom := (shiftS (flS E)).map (GAtom.toAtom e) with hG
  refine not_computablePred_of_reduce
    (fun n => G ++ [(Sum.inr (Sum.inl (e (sv (Sum.inl x₀)), n)) : Atom)])
    (computable_param G _) (fun n => ?_) hE
  constructor
  · rintro ⟨w, hpos, hw⟩
    have hG' : GHoldsPos (w ∘ e) (shiftS (flS E)) := fun a ha =>
      (toAtom_holdsPos e w a).1 (hw _ (List.mem_append_left _ (List.mem_map_of_mem ha)))
    have hS := shiftS_sound (w ∘ e) (fun i => hpos _) _ hG'
    refine ⟨(fun x => (w ∘ e) (sv x) - 1) ∘ Sum.inl, ?_, flS_sound _ E hS⟩
    have h0 := hw _ (List.mem_append_right _ (List.mem_singleton_self _))
    simp only [Atom.HoldsPos] at h0
    show w (e (sv (Sum.inl x₀))) - 1 = n
    omega
  · rintro ⟨v, hv, hh⟩
    set W := shiftW (lift0 v) with hW
    refine ⟨Function.extend e W (fun _ => 1), fun i => ?_, ?_⟩
    · classical
      rw [Function.extend_def]
      split
      · exact shiftW_pos _ _
      · exact Nat.one_pos
    have hext : (Function.extend e W fun _ => 1) ∘ e = W := funext fun k => he.extend_apply _ _ k
    intro a ha
    rw [List.mem_append] at ha
    rcases ha with ha | ha
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      rw [toAtom_holdsPos, hext]
      exact shiftS_complete _ _ (flS_complete v E hh) (flS_sigpos v E hok) b hb
    · rw [List.mem_singleton] at ha
      subst ha
      show Function.extend e W (fun _ => 1) (e (sv (Sum.inl x₀))) = n + 1
      rw [he.extend_apply]
      show lift0 v (Sum.inl x₀) + 1 = n + 1
      rw [← hv]
      rfl

/-- **Every r.e. set is `+σ`-definable.** Every computably enumerable set of natural numbers is defined by a
finite system of equations in `+` and `σ` (over `ℕ`, with `σ 0 = 0`) with a parameter variable: `p n` holds
exactly when the system has a solution in `ℕ` with `x₀ = n`. One direction only (the converse, `+σ`-definable
⇒ r.e., is routine and not formalized); raw form, see `plusSigma_re_normal` for the normal form. -/
theorem plusSigma_re {p : ℕ → Prop} (hp : REPred p) :
    ∃ (ι : Type) (x₀ : ι) (E : List (Eqn ι)), ∀ n, p n ↔ ∃ w : ι → ℕ, w x₀ = n ∧ Holds w E := by
  obtain ⟨β, P, hP⟩ := DPRM.re_dioph hp
  obtain ⟨δ, E, -, hE⟩ := poly_psdef mulDef P
  refine ⟨(Unit ⊕ β) ⊕ δ, Sum.inl (Sum.inl ()), E, fun n => ?_⟩
  have hPn : p n ↔ ∃ t : β → ℕ, P (Sum.elim (fun _ => n) t) = 0 := hP (fun _ => n)
  rw [hPn]
  constructor
  · rintro ⟨t, ht⟩
    have hmem : Sum.elim (fun _ => n) t ∈ {u | P u = 0} := ht
    rw [hE] at hmem
    obtain ⟨e, he⟩ := hmem
    exact ⟨Sum.elim (Sum.elim (fun _ => n) t) e, rfl, he⟩
  · rintro ⟨w, hw, hh⟩
    have hmem : w ∘ Sum.inl ∈ {u | P u = 0} := by
      rw [hE]; exact ⟨w ∘ Sum.inr, by rwa [Sum.elim_comp_inl_inr]⟩
    refine ⟨fun b => w (Sum.inl (Sum.inr b)), ?_⟩
    have e : Sum.elim (fun _ => n) (fun b => w (Sum.inl (Sum.inr b))) = w ∘ Sum.inl := by
      funext i; rcases i with ⟨⟩ | b
      · exact hw.symm
      · rfl
    rw [e]; exact hmem

open Classical in
/-- `plusSigma_re` in the strict normal form: finitely many variables, each occurring in the system.
(Proof from the 9 December independent audit of the Step 7 extension.) -/
theorem plusSigma_re_normal {p : ℕ → Prop} (hp : REPred p) :
    ∃ (κ : Type), Finite κ ∧ ∃ (y₀ : κ) (F : List (Eqn κ)), (∀ j, Occurs j F) ∧
      ∀ n, p n ↔ ∃ w : κ → ℕ, w y₀ = n ∧ Holds w F := by
  obtain ⟨ι, x₀, E, hE⟩ := plusSigma_re hp
  set E₁ : List (Eqn ι) := ⟨Tm.var x₀, Tm.var x₀⟩ :: E with hE₁
  have h1 : ∀ w, Holds w E₁ ↔ Holds w E := fun w => by rw [hE₁, holds_cons]; simp
  have hx : Occurs x₀ E₁ := ⟨_, List.mem_cons_self .., Or.inl (by simp [Tm.vl])⟩
  refine ⟨OVar E₁, finite_oVar E₁, ⟨x₀, hx⟩, restr E₁, occurs_restr E₁, fun n => (hE n).trans ?_⟩
  constructor
  · rintro ⟨w, hw, hh⟩
    exact ⟨w ∘ Subtype.val, hw, restr_of E₁ w ((h1 w).mpr hh)⟩
  · rintro ⟨w', hw', hh⟩
    refine ⟨fun i => if hi : Occurs i E₁ then w' ⟨i, hi⟩ else 0, ?_, (h1 _).mp (of_restr E₁ w' 0 hh)⟩
    show (if hi : Occurs x₀ E₁ then w' ⟨x₀, hi⟩ else 0) = n
    rw [dif_pos hx]; exact hw'

/-! Sanity checks on the meaning of the decision problem. -/

/-- `σ(6) = 12`: the list `x₀ = 6, σ x₀ = x₁, x₁ = 12` is solvable. -/
example : FlatSolvable [Sum.inr (Sum.inl (0, 6)), Sum.inr (Sum.inr (0, 1)), Sum.inr (Sum.inl (1, 12))] := by
  refine ⟨fun i => if i = 0 then 6 else 12, ?_⟩
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · rfl
  · show sigma 1 6 = 12
    decide
  · rfl

/-- `x₀ = 1, x₀ = 2` is not solvable. -/
example : ¬ FlatSolvable [Sum.inr (Sum.inl (0, 1)), Sum.inr (Sum.inl (0, 2))] := by
  rintro ⟨w, hw⟩
  have h1 : w 0 = 1 := hw (Sum.inr (Sum.inl (0, 1))) (by simp)
  have h2 : w 0 = 2 := hw (Sum.inr (Sum.inl (0, 2))) (by simp)
  omega

end PSH10
