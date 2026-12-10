import PlusSigmaH10.DPRM.HilbertTenth

/-!
# Systems of `+, σ` equations

Terms in variables, numerals, `+` and `σ`; equations and systems; projections of solution sets
(`PSDef`); every polynomial equation becomes a `+σ` system once multiplication is `+σ`-definable.
-/

open ArithmeticFunction Finset

/-! ## Step 5: systems of `+, σ` equations -/

namespace PSH10

open ArithmeticFunction

/-- Terms built from variables, numerals, `+` and `σ`. -/
inductive Tm (ι : Type) where
  | var : ι → Tm ι
  | num : ℕ → Tm ι
  | add : Tm ι → Tm ι → Tm ι
  | sig : Tm ι → Tm ι

namespace Tm

/-- Evaluation (`σ = sigma 1`, with `σ 0 = 0`). -/
def eval {ι : Type} (w : ι → ℕ) : Tm ι → ℕ
  | var i => w i
  | num n => n
  | add a b => a.eval w + b.eval w
  | sig a => sigma 1 (a.eval w)

def subst {ι κ : Type} (s : ι → Tm κ) : Tm ι → Tm κ
  | var i => s i
  | num n => num n
  | add a b => add (a.subst s) (b.subst s)
  | sig a => sig (a.subst s)

theorem eval_subst {ι κ : Type} (s : ι → Tm κ) (w : κ → ℕ) (t : Tm ι) :
    (t.subst s).eval w = t.eval (fun i => (s i).eval w) := by
  induction t with
  | var i => rfl
  | num n => rfl
  | add a b iha ihb => simp only [subst, eval, iha, ihb]
  | sig a iha => simp only [subst, eval, iha]

end Tm

/-- Every `σ` in the term is applied to an argument that is `≥ 1` under every assignment. -/
def Tm.SigOK {ι : Type} : Tm ι → Prop
  | Tm.var _ => True
  | Tm.num _ => True
  | Tm.add a b => a.SigOK ∧ b.SigOK
  | Tm.sig a => a.SigOK ∧ ∀ w, 1 ≤ a.eval w

theorem Tm.sigOK_subst {ι κ : Type} (s : ι → Tm κ) (hs : ∀ i, (s i).SigOK) :
    ∀ t : Tm ι, t.SigOK → (t.subst s).SigOK
  | Tm.var i, _ => hs i
  | Tm.num _, _ => trivial
  | Tm.add a b, h => ⟨Tm.sigOK_subst s hs a h.1, Tm.sigOK_subst s hs b h.2⟩
  | Tm.sig a, h => ⟨Tm.sigOK_subst s hs a h.1, fun w => by rw [Tm.eval_subst]; exact h.2 _⟩

theorem Tm.sigOK_lift {ι κ : Type} (f : ι → κ) {t : Tm ι} (ht : t.SigOK) :
    (t.subst (Tm.var ∘ f)).SigOK :=
  Tm.sigOK_subst _ (fun i => show (Tm.var (f i)).SigOK from trivial) t ht

/-- An equation between two terms. -/
structure Eqn (ι : Type) where
  lhs : Tm ι
  rhs : Tm ι

def Eqn.subst {ι κ : Type} (s : ι → Tm κ) (e : Eqn ι) : Eqn κ := ⟨e.lhs.subst s, e.rhs.subst s⟩

/-- `w` solves every equation of the (finite) system `E`. -/
def Holds {ι : Type} (w : ι → ℕ) (E : List (Eqn ι)) : Prop := ∀ e ∈ E, e.lhs.eval w = e.rhs.eval w

/-- All terms of the system satisfy `Tm.SigOK`. -/
def EqOK {ι : Type} (E : List (Eqn ι)) : Prop := ∀ e ∈ E, e.lhs.SigOK ∧ e.rhs.SigOK

theorem eqOK_append {ι : Type} {E F : List (Eqn ι)} (hE : EqOK E) (hF : EqOK F) : EqOK (E ++ F) := by
  intro e he; rcases List.mem_append.mp he with h | h; exacts [hE e h, hF e h]

theorem eqOK_map_subst {ι κ : Type} {E : List (Eqn ι)} (hE : EqOK E) (s : ι → Tm κ)
    (hs : ∀ i, (s i).SigOK) : EqOK (E.map (Eqn.subst s)) := by
  intro e he
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
  exact ⟨Tm.sigOK_subst s hs _ (hE e' he').1, Tm.sigOK_subst s hs _ (hE e' he').2⟩

theorem holds_subst {ι κ : Type} (s : ι → Tm κ) (w : κ → ℕ) (E : List (Eqn ι)) :
    Holds w (E.map (Eqn.subst s)) ↔ Holds (fun i => (s i).eval w) E := by
  simp only [Holds, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    Eqn.subst, Tm.eval_subst]

theorem holds_append {ι : Type} (w : ι → ℕ) (E F : List (Eqn ι)) :
    Holds w (E ++ F) ↔ Holds w E ∧ Holds w F := by
  simp only [Holds, List.mem_append]
  constructor
  · intro h; exact ⟨fun e he => h e (Or.inl he), fun e he => h e (Or.inr he)⟩
  · rintro ⟨h1, h2⟩ e (he | he); exacts [h1 e he, h2 e he]

/-- A set is `+σ`-definable: the projection of the solution set of a finite system. -/
def PSDef {γ : Type} (S : Set (γ → ℕ)) : Prop :=
  ∃ (δ : Type) (E : List (Eqn (γ ⊕ δ))), EqOK E ∧ ∀ w, w ∈ S ↔ ∃ e : δ → ℕ, Holds (Sum.elim w e) E

theorem PSDef.ext {γ : Type} {S S' : Set (γ → ℕ)} (h : PSDef S) (H : ∀ w, w ∈ S ↔ w ∈ S') :
    PSDef S' := by
  obtain ⟨δ, E, hok, hE⟩ := h; exact ⟨δ, E, hok, fun w => (H w).symm.trans (hE w)⟩

theorem psdef_atom {γ : Type} (t₁ t₂ : Tm γ) (h₁ : t₁.SigOK) (h₂ : t₂.SigOK) :
    PSDef {w | t₁.eval w = t₂.eval w} := by
  refine ⟨Empty, [⟨t₁.subst (Tm.var ∘ Sum.inl), t₂.subst (Tm.var ∘ Sum.inl)⟩], ?_, fun w => ?_⟩
  · intro e he
    rw [List.mem_singleton] at he; subst he
    exact ⟨Tm.sigOK_lift _ h₁, Tm.sigOK_lift _ h₂⟩
  simp only [Set.mem_setOf_eq, Holds, List.mem_singleton, forall_eq, Tm.eval_subst,
    Function.comp_apply, Tm.eval, Sum.elim_inl]
  exact ⟨fun h => ⟨Empty.elim, h⟩, fun ⟨_, h⟩ => h⟩

theorem psdef_inter {γ : Type} {S T : Set (γ → ℕ)} (hS : PSDef S) (hT : PSDef T) :
    PSDef (S ∩ T) := by
  obtain ⟨δ₁, E₁, ok₁, h₁⟩ := hS; obtain ⟨δ₂, E₂, ok₂, h₂⟩ := hT
  let s₁ : γ ⊕ δ₁ → Tm (γ ⊕ (δ₁ ⊕ δ₂)) := Sum.elim (Tm.var ∘ Sum.inl) (Tm.var ∘ Sum.inr ∘ Sum.inl)
  let s₂ : γ ⊕ δ₂ → Tm (γ ⊕ (δ₁ ⊕ δ₂)) := Sum.elim (Tm.var ∘ Sum.inl) (Tm.var ∘ Sum.inr ∘ Sum.inr)
  refine ⟨δ₁ ⊕ δ₂, E₁.map (Eqn.subst s₁) ++ E₂.map (Eqn.subst s₂),
    eqOK_append (eqOK_map_subst ok₁ _ (fun i => by rcases i with i | i <;> trivial))
      (eqOK_map_subst ok₂ _ (fun i => by rcases i with i | i <;> trivial)), fun w => ?_⟩
  rw [Set.mem_inter_iff, h₁, h₂]
  simp only [holds_append, holds_subst]
  constructor
  · rintro ⟨⟨e₁, he₁⟩, ⟨e₂, he₂⟩⟩
    refine ⟨Sum.elim e₁ e₂, ?_, ?_⟩
    · convert he₁ using 2; rename_i i; rcases i with i | i <;> rfl
    · convert he₂ using 2; rename_i i; rcases i with i | i <;> rfl
  · rintro ⟨e, he₁, he₂⟩
    refine ⟨⟨e ∘ Sum.inl, ?_⟩, ⟨e ∘ Sum.inr, ?_⟩⟩
    · convert he₁ using 2; rename_i i; rcases i with i | i <;> rfl
    · convert he₂ using 2; rename_i i; rcases i with i | i <;> rfl

theorem psdef_subst {γ κ : Type} {S : Set (κ → ℕ)} (hS : PSDef S) (s : κ → Tm γ)
    (hs : ∀ k, (s k).SigOK) :
    PSDef {w : γ → ℕ | (fun k => (s k).eval w) ∈ S} := by
  obtain ⟨δ, E, ok, hE⟩ := hS
  let s' : κ ⊕ δ → Tm (γ ⊕ δ) :=
    Sum.elim (fun k => (s k).subst (Tm.var ∘ Sum.inl)) (Tm.var ∘ Sum.inr)
  refine ⟨δ, E.map (Eqn.subst s'), eqOK_map_subst ok _ (fun i => by
    rcases i with k | d
    · exact Tm.sigOK_lift _ (hs k)
    · trivial), fun w => ?_⟩
  rw [Set.mem_setOf_eq, hE]
  simp only [holds_subst]
  apply exists_congr; intro e
  apply Iff.of_eq; congr 1; funext i
  rcases i with k | d
  · simp only [s', Sum.elim_inl, Tm.eval_subst]; rfl
  · rfl

theorem psdef_ex1 {γ : Type} {S : Set (Option γ → ℕ)} (hS : PSDef S) :
    PSDef {w : γ → ℕ | ∃ x, Option.elim' x w ∈ S} := by
  obtain ⟨δ, E, ok, hE⟩ := hS
  let s : Option γ ⊕ δ → Tm (γ ⊕ Option δ) :=
    Sum.elim (fun o => Option.elim' (Tm.var (Sum.inr none)) (Tm.var ∘ Sum.inl) o)
      (Tm.var ∘ Sum.inr ∘ some)
  refine ⟨Option δ, E.map (Eqn.subst s), eqOK_map_subst ok _ (fun i => by
    rcases i with (_ | g) | d <;> trivial), fun w => ?_⟩
  simp only [Set.mem_setOf_eq, hE, holds_subst]
  constructor
  · rintro ⟨x, e, he⟩
    refine ⟨Option.elim' x e, ?_⟩
    convert he using 2; rename_i i; rcases i with (_ | g) | d <;> rfl
  · rintro ⟨e, he⟩
    refine ⟨e none, e ∘ some, ?_⟩
    convert he using 2; rename_i i; rcases i with (_ | g) | d <;> rfl


/-! ### Polynomials, given a definition of multiplication -/

/-- The graph of `F` is `+σ`-definable. -/
def PSFn {γ : Type} (F : (γ → ℕ) → ℕ) : Prop := PSDef {v : Option γ → ℕ | v none = F (v ∘ some)}

theorem psfn_proj {γ : Type} (i : γ) : PSFn fun w : γ → ℕ => w i :=
  psdef_atom (Tm.var none) (Tm.var (some i)) trivial trivial

theorem psfn_const {γ : Type} (n : ℕ) : PSFn fun _ : γ → ℕ => n :=
  psdef_atom (Tm.var none) (Tm.num n) trivial trivial

theorem psfn_bin {γ : Type} (op : ℕ → ℕ → ℕ) (hop : PSDef {v : Fin 3 → ℕ | v 2 = op (v 0) (v 1)})
    {F G : (γ → ℕ) → ℕ} (hF : PSFn F) (hG : PSFn G) : PSFn fun w => op (F w) (G w) := by
  let sF : Option γ → Tm (Option (Option (Option γ))) := fun o =>
    Option.elim' (Tm.var (some none)) (fun g => Tm.var (some (some (some g)))) o
  let sG : Option γ → Tm (Option (Option (Option γ))) := fun o =>
    Option.elim' (Tm.var none) (fun g => Tm.var (some (some (some g)))) o
  let sop : Fin 3 → Tm (Option (Option (Option γ))) :=
    ![Tm.var (some none), Tm.var none, Tm.var (some (some none))]
  have D2 := psdef_inter (psdef_inter (psdef_subst hF sF (fun o => by cases o <;> trivial))
    (psdef_subst hG sG (fun o => by cases o <;> trivial)))
    (psdef_subst hop sop (fun i => by fin_cases i <;> trivial))
  have D0 := psdef_ex1 (psdef_ex1 D2)
  refine PSDef.ext D0 (fun v => ?_)
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff, sF, sG, sop, Tm.eval, Option.elim'_none,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Function.comp_def, Option.elim'_some]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, hr⟩; rw [hr, ha, hb]
  · intro h; exact ⟨F fun g => v (some g), G fun g => v (some g), ⟨rfl, rfl⟩, h⟩

theorem psfn_add {γ : Type} {F G : (γ → ℕ) → ℕ} (hF : PSFn F) (hG : PSFn G) :
    PSFn fun w => F w + G w :=
  psfn_bin (· + ·) (psdef_atom (Tm.var 2) (Tm.add (Tm.var 0) (Tm.var 1)) trivial ⟨trivial, trivial⟩) hF hG

theorem psdef_eq_of_psfn {γ : Type} {A B : (γ → ℕ) → ℕ} (hA : PSFn A) (hB : PSFn B) :
    PSDef {w | A w = B w} := by
  refine PSDef.ext (psdef_ex1 (psdef_inter hA hB)) (fun w => ?_)
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Option.elim'_none, Function.comp_def,
    Option.elim'_some]
  constructor
  · rintro ⟨r, h1, h2⟩; rw [← h1, ← h2]
  · intro h; exact ⟨A w, rfl, h⟩

theorem poly_split {γ : Type} (hMul : PSDef {v : Fin 3 → ℕ | v 2 = v 0 * v 1}) (P : Poly γ) :
    ∃ A B : (γ → ℕ) → ℕ, PSFn A ∧ PSFn B ∧ ∀ w, P w = (A w : ℤ) - B w := by
  have hmul : ∀ {F G : (γ → ℕ) → ℕ}, PSFn F → PSFn G → PSFn fun w => F w * G w :=
    fun hF hG => psfn_bin (· * ·) hMul hF hG
  induction P using Poly.induction with
  | H1 i => exact ⟨fun w => w i, fun _ => 0, psfn_proj i, psfn_const 0, fun w => by simp⟩
  | H2 n => exact ⟨fun _ => n.toNat, fun _ => (-n).toNat, psfn_const _, psfn_const _,
      fun w => by simp⟩
  | H3 f g hf hg =>
    obtain ⟨A₁, B₁, a₁, b₁, e₁⟩ := hf; obtain ⟨A₂, B₂, a₂, b₂, e₂⟩ := hg
    refine ⟨fun w => A₁ w + B₂ w, fun w => B₁ w + A₂ w, psfn_add a₁ b₂, psfn_add b₁ a₂,
      fun w => ?_⟩
    simp only [Poly.sub_apply, e₁, e₂]; push_cast; ring
  | H4 f g hf hg =>
    obtain ⟨A₁, B₁, a₁, b₁, e₁⟩ := hf; obtain ⟨A₂, B₂, a₂, b₂, e₂⟩ := hg
    refine ⟨fun w => A₁ w * A₂ w + B₁ w * B₂ w, fun w => A₁ w * B₂ w + B₁ w * A₂ w,
      psfn_add (hmul a₁ a₂) (hmul b₁ b₂), psfn_add (hmul a₁ b₂) (hmul b₁ a₂), fun w => ?_⟩
    simp only [Poly.mul_apply, e₁, e₂]; push_cast; ring

theorem poly_psdef {γ : Type} (hMul : PSDef {v : Fin 3 → ℕ | v 2 = v 0 * v 1}) (P : Poly γ) :
    PSDef {w | P w = 0} := by
  obtain ⟨A, B, hA, hB, e⟩ := poly_split hMul P
  refine PSDef.ext (psdef_eq_of_psfn hA hB) (fun w => ?_)
  simp only [Set.mem_setOf_eq, e, sub_eq_zero]
  exact ⟨fun h => by rw [h], fun h => by exact_mod_cast h⟩

/-- **If multiplication is `+σ`-definable, then solvability of `+σ` systems is undecidable**:
there is a finite system with a distinguished variable whose solvability, as a function of the
value of that variable, is not computable. -/
theorem undecidable_of_mulDef (hMul : PSDef {v : Fin 3 → ℕ | v 2 = v 0 * v 1}) :
    ∃ (ι : Type) (x₀ : ι) (E : List (Eqn ι)), EqOK E ∧
      ¬ ComputablePred fun n : ℕ => ∃ w : ι → ℕ, w x₀ = n ∧ Holds w E := by
  obtain ⟨β, P, hP⟩ := DPRM.hilbert_tenth
  obtain ⟨δ, E, hok, hE⟩ := poly_psdef hMul P
  refine ⟨(Unit ⊕ β) ⊕ δ, Sum.inl (Sum.inl ()), E, hok, fun hc => hP ?_⟩
  refine ComputablePred.of_eq hc (fun n => ?_)
  constructor
  · rintro ⟨w, hw, hh⟩
    have hmem : w ∘ Sum.inl ∈ {u | P u = 0} := by
      rw [hE]; exact ⟨w ∘ Sum.inr, by rwa [Sum.elim_comp_inl_inr]⟩
    refine ⟨fun b => w (Sum.inl (Sum.inr b)), ?_⟩
    have e : Sum.elim (fun _ => n) (fun b => w (Sum.inl (Sum.inr b))) = w ∘ Sum.inl := by
      funext i; rcases i with ⟨⟩ | b
      · exact hw.symm
      · rfl
    rw [e]; exact hmem
  · rintro ⟨t, ht⟩
    have hmem : Sum.elim (fun _ => n) t ∈ {u | P u = 0} := ht
    rw [hE] at hmem
    obtain ⟨e, he⟩ := hmem
    exact ⟨Sum.elim (Sum.elim (fun _ => n) t) e, rfl, he⟩

end PSH10
