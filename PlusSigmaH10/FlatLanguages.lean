import PlusSigmaH10.DecisionProblem

/-!
# Other structures: primes and squares, and the number-of-divisors function

The proof for `+` and `σ` uses `σ` only to define the primes and the odd squares. This file makes
that precise for every *flat language*: addition, numerals and finitely many binary relation
symbols. If such a language existentially defines the primes and the odd squares, it existentially
defines multiplication (`FlatLang.mulDef_of_primes_oddSq`), and solvability of finite systems of its
atomic formulas is undecidable (`FlatLang.undecidable_of_mulDef`).

Applications (Theorem C of the article):

* `FlatLang.primeSq_undecidable` — `⟨ℕ; +, P, Sq⟩`, where `P` is the set of primes and `Sq` the
  set of squares;
* `FlatLang.tau_undecidable` — `⟨ℕ; +, τ⟩`, with `τ(n)` the number of divisors of `n`;
* `FlatLang.primeSqInt_undecidable` — `⟨ℤ; +, P, Sq⟩`.

Multiplication is existentially definable in the two structures on `ℕ`
(`FlatLang.primeSq_mulDef`, `FlatLang.tau_mulDef`).
-/

open ArithmeticFunction

namespace FlatLang

/-! ## Flat languages -/

/-- Atomic formulas of a flat language with `m` binary relation symbols, over variables `κ`:
`x + y = z`, `x = c` (a numeral), and `r(x, y)`. -/
inductive LAtom (m : ℕ) (κ : Type) where
  | add (x y z : κ)
  | const (x : κ) (c : ℕ)
  | rel (r : Fin m) (x y : κ)

/-- An interpretation of the `m` relation symbols on `ℕ`. -/
abbrev Rels (m : ℕ) : Type := Fin m → ℕ → ℕ → Prop

variable {m : ℕ}

namespace LAtom

variable {κ μ : Type}

/-- Truth of an atomic formula under an assignment. -/
def Holds (R : Rels m) (u : κ → ℕ) : LAtom m κ → Prop
  | add x y z => u x + u y = u z
  | const x c => u x = c
  | rel r x y => R r (u x) (u y)

/-- Renaming of variables. -/
def map (f : κ → μ) : LAtom m κ → LAtom m μ
  | add x y z => add (f x) (f y) (f z)
  | const x c => const (f x) c
  | rel r x y => rel r (f x) (f y)

theorem holds_map (R : Rels m) (f : κ → μ) (u : μ → ℕ) (a : LAtom m κ) :
    (a.map f).Holds R u ↔ a.Holds R (u ∘ f) := by
  cases a <;> rfl

/-- The variables of an atomic formula. -/
def vars : LAtom m κ → List κ
  | add x y z => [x, y, z]
  | const x _ => [x]
  | rel _ x y => [x, y]

theorem holds_congr (R : Rels m) {u u' : κ → ℕ} (a : LAtom m κ)
    (h : ∀ x ∈ a.vars, u x = u' x) : a.Holds R u ↔ a.Holds R u' := by
  cases a <;> simp_all [Holds, vars]

end LAtom

/-- A finite system of atomic formulas holds. -/
def LHolds (R : Rels m) {κ : Type} (u : κ → ℕ) (F : List (LAtom m κ)) : Prop :=
  ∀ a ∈ F, a.Holds R u

theorem lholds_map (R : Rels m) {κ μ : Type} (f : κ → μ) (u : μ → ℕ) (F : List (LAtom m κ)) :
    LHolds R u (F.map (LAtom.map f)) ↔ LHolds R (u ∘ f) F := by
  simp [LHolds, LAtom.holds_map]

theorem lholds_append (R : Rels m) {κ : Type} (u : κ → ℕ) (F G : List (LAtom m κ)) :
    LHolds R u (F ++ G) ↔ LHolds R u F ∧ LHolds R u G := by
  simp only [LHolds, List.mem_append]
  constructor
  · intro h; exact ⟨fun a ha => h a (Or.inl ha), fun a ha => h a (Or.inr ha)⟩
  · rintro ⟨h1, h2⟩ a (ha | ha); exacts [h1 a ha, h2 a ha]

/-! ## Existential definability -/

section Def

variable {R : Rels m}

/-- `S` is existentially definable: the projection of the solution set of a finite system. -/
def LDef (R : Rels m) {γ : Type} (S : Set (γ → ℕ)) : Prop :=
  ∃ (δ : Type) (F : List (LAtom m (γ ⊕ δ))), ∀ w, w ∈ S ↔ ∃ e : δ → ℕ, LHolds R (Sum.elim w e) F

theorem LDef.ext {γ : Type} {S S' : Set (γ → ℕ)} (h : LDef R S) (H : ∀ w, w ∈ S ↔ w ∈ S') :
    LDef R S' := by
  obtain ⟨δ, F, hF⟩ := h; exact ⟨δ, F, fun w => (H w).symm.trans (hF w)⟩

theorem ldef_atom {γ : Type} (a : LAtom m γ) : LDef R {w | a.Holds R w} := by
  refine ⟨Empty, [a.map Sum.inl], fun w => ?_⟩
  simp only [Set.mem_setOf_eq, LHolds, List.mem_singleton, forall_eq, LAtom.holds_map]
  exact ⟨fun h => ⟨Empty.elim, h⟩, fun ⟨_, h⟩ => h⟩

/-- `w i = w j`, using one auxiliary variable equal to `0`. -/
theorem ldef_eqv {γ : Type} (i j : γ) : LDef R {w : γ → ℕ | w i = w j} := by
  refine ⟨Unit, [LAtom.const (Sum.inr ()) 0, LAtom.add (Sum.inl i) (Sum.inr ()) (Sum.inl j)],
    fun w => ?_⟩
  simp only [Set.mem_setOf_eq, LHolds, List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq, LAtom.Holds, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h; exact ⟨fun _ => 0, rfl, by simp [h]⟩
  · rintro ⟨e, h0, h1⟩; omega

theorem ldef_inter {γ : Type} {S T : Set (γ → ℕ)} (hS : LDef R S) (hT : LDef R T) :
    LDef R (S ∩ T) := by
  obtain ⟨δ₁, F₁, h₁⟩ := hS; obtain ⟨δ₂, F₂, h₂⟩ := hT
  let s₁ : γ ⊕ δ₁ → γ ⊕ (δ₁ ⊕ δ₂) := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  let s₂ : γ ⊕ δ₂ → γ ⊕ (δ₁ ⊕ δ₂) := Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)
  refine ⟨δ₁ ⊕ δ₂, F₁.map (LAtom.map s₁) ++ F₂.map (LAtom.map s₂), fun w => ?_⟩
  rw [Set.mem_inter_iff, h₁, h₂]
  simp only [lholds_append, lholds_map]
  have c₁ : ∀ e : δ₁ ⊕ δ₂ → ℕ, Sum.elim w e ∘ s₁ = Sum.elim w (e ∘ Sum.inl) := fun e => by
    funext i; rcases i with i | i <;> rfl
  have c₂ : ∀ e : δ₁ ⊕ δ₂ → ℕ, Sum.elim w e ∘ s₂ = Sum.elim w (e ∘ Sum.inr) := fun e => by
    funext i; rcases i with i | i <;> rfl
  simp only [c₁, c₂]
  constructor
  · rintro ⟨⟨e₁, he₁⟩, ⟨e₂, he₂⟩⟩
    exact ⟨Sum.elim e₁ e₂, by simpa using he₁, by simpa using he₂⟩
  · rintro ⟨e, he₁, he₂⟩
    exact ⟨⟨_, he₁⟩, ⟨_, he₂⟩⟩

/-- Renaming the free variables. -/
theorem ldef_rename {γ κ : Type} {S : Set (κ → ℕ)} (hS : LDef R S) (f : κ → γ) :
    LDef R {w : γ → ℕ | w ∘ f ∈ S} := by
  obtain ⟨δ, F, hF⟩ := hS
  let s : κ ⊕ δ → γ ⊕ δ := Sum.elim (Sum.inl ∘ f) Sum.inr
  refine ⟨δ, F.map (LAtom.map s), fun w => ?_⟩
  rw [Set.mem_setOf_eq, hF]
  simp only [lholds_map]
  have c : ∀ e : δ → ℕ, Sum.elim w e ∘ s = Sum.elim (w ∘ f) e := fun e => by
    funext i; rcases i with i | i <;> rfl
  simp only [c]

/-- Existential quantification over finitely many variables. -/
theorem ldef_exists {γ : Type} {k : ℕ} {P : (Fin k → ℕ) → (γ → ℕ) → Prop}
    (h : LDef R {v : γ ⊕ Fin k → ℕ | P (v ∘ Sum.inr) (v ∘ Sum.inl)}) :
    LDef R {w : γ → ℕ | ∃ x, P x w} := by
  obtain ⟨δ, F, hF⟩ := h
  let s : (γ ⊕ Fin k) ⊕ δ → γ ⊕ (Fin k ⊕ δ) :=
    Sum.elim (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) (Sum.inr ∘ Sum.inr)
  refine ⟨Fin k ⊕ δ, F.map (LAtom.map s), fun w => ?_⟩
  simp only [Set.mem_setOf_eq, lholds_map]
  have c : ∀ e : Fin k ⊕ δ → ℕ,
      Sum.elim w e ∘ s = Sum.elim (Sum.elim w (e ∘ Sum.inl)) (e ∘ Sum.inr) := fun e => by
    funext i; rcases i with (i | i) | i <;> rfl
  simp only [c]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨e, he⟩ := (hF (Sum.elim w x)).1 (by simpa using hx)
    exact ⟨Sum.elim x e, by simpa using he⟩
  · rintro ⟨e, he⟩
    refine ⟨e ∘ Sum.inl, ?_⟩
    have := (hF (Sum.elim w (e ∘ Sum.inl))).2 ⟨e ∘ Sum.inr, he⟩
    simpa using this

theorem ldef_and {γ : Type} {A B : (γ → ℕ) → Prop} (hA : LDef R {w | A w}) (hB : LDef R {w | B w}) :
    LDef R {w | A w ∧ B w} :=
  ldef_inter hA hB

/-! ### Definable functions -/

/-- The graph of `F` is definable. -/
def LFn (R : Rels m) {γ : Type} (F : (γ → ℕ) → ℕ) : Prop :=
  LDef R {v : Option γ → ℕ | v none = F (v ∘ some)}

theorem LFn.congr {γ : Type} {F G : (γ → ℕ) → ℕ} (hF : LFn R F) (h : ∀ w, F w = G w) :
    LFn R G :=
  LDef.ext hF (fun v => by simp [h])

theorem lfn_proj {γ : Type} (i : γ) : LFn R fun w : γ → ℕ => w i :=
  ldef_eqv none (some i)

theorem lfn_const {γ : Type} (n : ℕ) : LFn R fun _ : γ → ℕ => n :=
  LDef.ext (ldef_atom (LAtom.const none n)) (fun _ => Iff.rfl)

theorem lfn_comp {γ κ : Type} {F : (γ → ℕ) → ℕ} (hF : LFn R F) (f : γ → κ) :
    LFn R fun v : κ → ℕ => F (v ∘ f) := by
  refine LDef.ext (ldef_rename hF (Option.map f)) (fun v => ?_)
  simp only [Set.mem_setOf_eq, Function.comp_def, Option.map_none, Option.map_some]

/-- A definable function, evaluated into one of finitely many new variables. -/
theorem lfn_at {γ : Type} {k : ℕ} {F : (γ → ℕ) → ℕ} (hF : LFn R F) (i : Fin k) :
    LDef R {v : γ ⊕ Fin k → ℕ | v (Sum.inr i) = F (v ∘ Sum.inl)} :=
  LDef.ext (ldef_rename hF (fun o => Option.elim' (Sum.inr i) Sum.inl o)) (fun v => by
    simp only [Set.mem_setOf_eq, Function.comp_def, Option.elim'])

theorem lfn_bin {γ : Type} (op : ℕ → ℕ → ℕ) (hop : LDef R {v : Fin 3 → ℕ | v 2 = op (v 0) (v 1)})
    {F G : (γ → ℕ) → ℕ} (hF : LFn R F) (hG : LFn R G) : LFn R fun w => op (F w) (G w) := by
  have D := ldef_and (ldef_and (lfn_at (lfn_comp hF some) 0) (lfn_at (lfn_comp hG some) 1))
    (ldef_rename hop (![Sum.inr 0, Sum.inr 1, Sum.inl none] : Fin 3 → Option γ ⊕ Fin 2))
  refine LDef.ext (ldef_exists (k := 2) (P := fun x v => v none = op (x 0) (x 1) ∧
      x 0 = F (v ∘ some) ∧ x 1 = G (v ∘ some)) (LDef.ext D (fun v => ?_))) (fun v => ?_)
  · simp only [Set.mem_setOf_eq, Function.comp_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h3, h1, h2⟩
    · rintro ⟨h3, h1, h2⟩; exact ⟨⟨h1, h2⟩, h3⟩
  · simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, h, h0, h1⟩; rw [h, h0, h1]
    · intro h; exact ⟨![F (v ∘ some), G (v ∘ some)], h, rfl, rfl⟩

theorem lfn_add {γ : Type} {F G : (γ → ℕ) → ℕ} (hF : LFn R F) (hG : LFn R G) :
    LFn R fun w => F w + G w :=
  lfn_bin (· + ·) (LDef.ext (ldef_atom (LAtom.add 0 1 2)) (fun v => by
    simp only [Set.mem_setOf_eq, LAtom.Holds]; exact eq_comm)) hF hG

theorem lfn_smul {γ : Type} (c : ℕ) {F : (γ → ℕ) → ℕ} (hF : LFn R F) :
    LFn R fun w => c * F w := by
  induction c with
  | zero => exact (lfn_const 0).congr (fun w => by simp)
  | succ c ih => exact (lfn_add ih hF).congr (fun w => by ring)

theorem ldef_eq_of_lfn {γ : Type} {A B : (γ → ℕ) → ℕ} (hA : LFn R A) (hB : LFn R B) :
    LDef R {w | A w = B w} := by
  have D := ldef_and (lfn_at (k := 1) hA 0) (lfn_at (k := 1) hB 0)
  refine LDef.ext (ldef_exists (k := 1) (P := fun x w => x 0 = A w ∧ x 0 = B w)
    (LDef.ext D (fun _ => Iff.rfl))) (fun w => ?_)
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨x, h1, h2⟩; rw [← h1, h2]
  · intro h; exact ⟨fun _ => A w, rfl, h⟩

/-- A definable unary predicate applied to a definable function. -/
theorem ldef_pred {γ : Type} {Q : ℕ → Prop} (hQ : LDef R {v : Fin 1 → ℕ | Q (v 0)})
    {F : (γ → ℕ) → ℕ} (hF : LFn R F) : LDef R {w | Q (F w)} := by
  have D := ldef_and (lfn_at (k := 1) hF 0)
    (ldef_rename hQ (fun _ : Fin 1 => (Sum.inr 0 : γ ⊕ Fin 1)))
  refine LDef.ext (ldef_exists (k := 1) (P := fun x w => x 0 = F w ∧ Q (x 0))
    (LDef.ext D (fun _ => Iff.rfl))) (fun w => ?_)
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨x, h1, h2⟩; rwa [← h1]
  · intro h; exact ⟨fun _ => F w, rfl, h⟩

theorem ldef_le {γ : Type} {A B : (γ → ℕ) → ℕ} (hA : LFn R A) (hB : LFn R B) :
    LDef R {w | A w ≤ B w} := by
  have D := ldef_eq_of_lfn (lfn_comp hB Sum.inl)
    (lfn_add (lfn_comp hA Sum.inl) (lfn_proj (Sum.inr (0 : Fin 1))))
  refine LDef.ext (ldef_exists (k := 1) (P := fun x w => B w = A w + x 0)
    (LDef.ext D (fun _ => Iff.rfl))) (fun w => ?_)
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨x, h⟩; omega
  · intro h; exact ⟨fun _ => B w - A w, by simp; omega⟩

/-! ### Polynomials, given a definition of multiplication -/

theorem poly_split {γ : Type} (hMul : LDef R {v : Fin 3 → ℕ | v 2 = v 0 * v 1}) (P : Poly γ) :
    ∃ A B : (γ → ℕ) → ℕ, LFn R A ∧ LFn R B ∧ ∀ w, P w = (A w : ℤ) - B w := by
  have hmul : ∀ {F G : (γ → ℕ) → ℕ}, LFn R F → LFn R G → LFn R fun w => F w * G w :=
    fun hF hG => lfn_bin (· * ·) hMul hF hG
  induction P using Poly.induction with
  | H1 i => exact ⟨fun w => w i, fun _ => 0, lfn_proj i, lfn_const 0, fun w => by simp⟩
  | H2 n => exact ⟨fun _ => n.toNat, fun _ => (-n).toNat, lfn_const _, lfn_const _,
      fun w => by simp⟩
  | H3 f g hf hg =>
    obtain ⟨A₁, B₁, a₁, b₁, e₁⟩ := hf; obtain ⟨A₂, B₂, a₂, b₂, e₂⟩ := hg
    refine ⟨fun w => A₁ w + B₂ w, fun w => B₁ w + A₂ w, lfn_add a₁ b₂, lfn_add b₁ a₂,
      fun w => ?_⟩
    simp only [Poly.sub_apply, e₁, e₂]; push_cast; ring
  | H4 f g hf hg =>
    obtain ⟨A₁, B₁, a₁, b₁, e₁⟩ := hf; obtain ⟨A₂, B₂, a₂, b₂, e₂⟩ := hg
    refine ⟨fun w => A₁ w * A₂ w + B₁ w * B₂ w, fun w => A₁ w * B₂ w + B₁ w * A₂ w,
      lfn_add (hmul a₁ a₂) (hmul b₁ b₂), lfn_add (hmul a₁ b₂) (hmul b₁ a₂), fun w => ?_⟩
    simp only [Poly.mul_apply, e₁, e₂]; push_cast; ring

theorem poly_ldef {γ : Type} (hMul : LDef R {v : Fin 3 → ℕ | v 2 = v 0 * v 1}) (P : Poly γ) :
    LDef R {w | P w = 0} := by
  obtain ⟨A, B, hA, hB, e⟩ := poly_split hMul P
  refine LDef.ext (ldef_eq_of_lfn hA hB) (fun w => ?_)
  simp only [Set.mem_setOf_eq, e, sub_eq_zero]
  exact ⟨fun h => by rw [h], fun h => by exact_mod_cast h⟩

end Def

/-! ## From primes and odd squares to multiplication -/

/-- Odd squares. -/
def OS (n : ℕ) : Prop := Odd n ∧ IsSquare n

theorem os_iff (n : ℕ) : OS n ↔ PlusSigma.OddSq n := PlusSigma.oddSq_iff.symm

/-- The prime window, without `σ`. -/
theorem psq_alt (q Y : ℕ) :
    (q.Prime ∧ 7 ≤ q ∧ ∃ y, OS y ∧ OS (y + 8 * q) ∧ OS (y + 16 * q + 8) ∧ 4 * Y + 1 = y + 4 * q)
      ↔ q.Prime ∧ 7 ≤ q ∧ Y = q ^ 2 := by
  rw [← PlusSigma.psq_iff]
  simp only [PlusSigma.PSq, PlusSigma.primeS_iff, os_iff]
  constructor
  · rintro ⟨hp, h7, hy⟩; exact ⟨hp, ⟨q - 7, by omega⟩, hy⟩
  · rintro ⟨hp, ⟨k, hk⟩, hy⟩; exact ⟨hp, by omega, hy⟩

/-- Squaring, without `σ`: the anchoring construction. -/
theorem sq_alt (h H : ℕ) :
    (∃ x : Fin 4 → ℕ, (x 0).Prime ∧ 7 ≤ x 0 ∧ x 1 = x 0 ^ 2 ∧ 4 * h + 1 ≤ x 0 ∧
      OS (x 2) ∧ x 1 ≤ x 2 ∧ OS (x 2 + 4 * x 0 + 8 * h + 4) ∧
      OS (x 3) ∧ x 1 ≤ x 3 ∧ OS (x 3 + 4 * x 0 + 16 * h + 4) ∧
      8 * H + 2 * x 2 = x 1 + x 3) ↔ H = h ^ 2 := by
  rw [← PlusSigma.sq_iff]
  constructor
  · rintro ⟨x, hp, h7, hR, hr, o2, l2, o2', o3, l3, o3', he⟩
    exact ⟨x 0, x 1, x 2, x 3, (PlusSigma.psq_iff _ _).2 ⟨hp, h7, hR⟩, ⟨x 0 - 4 * h - 1, by omega⟩,
      (os_iff _).1 o2, ⟨x 2 - x 1, by omega⟩, (os_iff _).1 o2', (os_iff _).1 o3,
      ⟨x 3 - x 1, by omega⟩, (os_iff _).1 o3', he⟩
  · rintro ⟨r, R, X, X', hP, ⟨k, hk⟩, o2, ⟨k₂, hk₂⟩, o2', o3, ⟨k₃, hk₃⟩, o3', he⟩
    obtain ⟨hp, h7, hR⟩ := (PlusSigma.psq_iff _ _).1 hP
    refine ⟨![r, R, X, X'], ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Matrix.cons_val_three]
    exact ⟨hp, h7, hR, by omega, (os_iff _).2 o2, by omega, (os_iff _).2 o2', (os_iff _).2 o3,
      by omega, (os_iff _).2 o3', he⟩

section Gadgets

variable {R : Rels m} (hP : LDef R {v : Fin 1 → ℕ | (v 0).Prime})
  (hO : LDef R {v : Fin 1 → ℕ | OS (v 0)})
include hP hO

theorem ldef_psq {γ : Type} {Fq FY : (γ → ℕ) → ℕ} (hq : LFn R Fq) (hY : LFn R FY) :
    LDef R {w | (Fq w).Prime ∧ 7 ≤ Fq w ∧ FY w = Fq w ^ 2} := by
  have q' := lfn_comp hq (Sum.inl : γ → γ ⊕ Fin 1)
  have Y' := lfn_comp hY (Sum.inl : γ → γ ⊕ Fin 1)
  have y : LFn R fun v : γ ⊕ Fin 1 → ℕ => v (Sum.inr 0) := lfn_proj _
  have inner := ldef_and (ldef_pred hO y) (ldef_and (ldef_pred hO (lfn_add y (lfn_smul 8 q')))
    (ldef_and (ldef_pred hO (lfn_add (lfn_add y (lfn_smul 16 q')) (lfn_const 8)))
      (ldef_eq_of_lfn (lfn_add (lfn_smul 4 Y') (lfn_const 1)) (lfn_add y (lfn_smul 4 q')))))
  have ex := ldef_exists (k := 1) (P := fun x w => OS (x 0) ∧ OS (x 0 + 8 * Fq w) ∧
    OS (x 0 + 16 * Fq w + 8) ∧ 4 * FY w + 1 = x 0 + 4 * Fq w) (LDef.ext inner (fun _ => Iff.rfl))
  have all := ldef_and (ldef_pred hP hq) (ldef_and (ldef_le (lfn_const 7) hq) ex)
  refine LDef.ext all (fun w => ?_)
  simp only [Set.mem_setOf_eq]
  rw [← psq_alt]
  constructor
  · rintro ⟨hp, h7, x, hx⟩; exact ⟨hp, h7, x 0, hx⟩
  · rintro ⟨hp, h7, y, hy⟩; exact ⟨hp, h7, fun _ => y, hy⟩

theorem ldef_sq {γ : Type} {Fh FH : (γ → ℕ) → ℕ} (hh : LFn R Fh) (hH : LFn R FH) :
    LDef R {w | FH w = Fh w ^ 2} := by
  have h' := lfn_comp hh (Sum.inl : γ → γ ⊕ Fin 4)
  have H' := lfn_comp hH (Sum.inl : γ → γ ⊕ Fin 4)
  have x : ∀ i : Fin 4, LFn R fun v : γ ⊕ Fin 4 → ℕ => v (Sum.inr i) := fun i => lfn_proj _
  have body := ldef_and (ldef_psq hP hO (x 0) (x 1))
    (ldef_and (ldef_le (lfn_add (lfn_smul 4 h') (lfn_const 1)) (x 0))
    (ldef_and (ldef_pred hO (x 2))
    (ldef_and (ldef_le (x 1) (x 2))
    (ldef_and (ldef_pred hO (lfn_add (lfn_add (lfn_add (x 2) (lfn_smul 4 (x 0)))
        (lfn_smul 8 h')) (lfn_const 4)))
    (ldef_and (ldef_pred hO (x 3))
    (ldef_and (ldef_le (x 1) (x 3))
    (ldef_and (ldef_pred hO (lfn_add (lfn_add (lfn_add (x 3) (lfn_smul 4 (x 0)))
        (lfn_smul 16 h')) (lfn_const 4)))
    (ldef_eq_of_lfn (lfn_add (lfn_smul 8 H') (lfn_smul 2 (x 2))) (lfn_add (x 1) (x 3))))))))))
  have ex := ldef_exists (k := 4) (P := fun x w => ((x 0).Prime ∧ 7 ≤ x 0 ∧ x 1 = x 0 ^ 2) ∧
      4 * Fh w + 1 ≤ x 0 ∧ OS (x 2) ∧ x 1 ≤ x 2 ∧ OS (x 2 + 4 * x 0 + 8 * Fh w + 4) ∧
      OS (x 3) ∧ x 1 ≤ x 3 ∧ OS (x 3 + 4 * x 0 + 16 * Fh w + 4) ∧
      8 * FH w + 2 * x 2 = x 1 + x 3) (LDef.ext body (fun _ => Iff.rfl))
  refine LDef.ext ex (fun w => ?_)
  simp only [Set.mem_setOf_eq]
  rw [← sq_alt]
  constructor
  · rintro ⟨x, ⟨a, b, c⟩, d⟩; exact ⟨x, a, b, c, d⟩
  · rintro ⟨x, a, b, c, d⟩; exact ⟨x, ⟨a, b, c⟩, d⟩

/-- **If a flat language defines the primes and the odd squares, it defines multiplication.** -/
theorem mulDef_of_primes_oddSq : LDef R {v : Fin 3 → ℕ | v 2 = v 0 * v 1} := by
  have v : ∀ i : Fin 3, LFn R fun u : Fin 3 ⊕ Fin 3 → ℕ => u (Sum.inl i) := fun i => lfn_proj _
  have a : ∀ i : Fin 3, LFn R fun u : Fin 3 ⊕ Fin 3 → ℕ => u (Sum.inr i) := fun i => lfn_proj _
  have body := ldef_and (ldef_sq hP hO (lfn_add (v 0) (v 1)) (a 0))
    (ldef_and (ldef_sq hP hO (v 0) (a 1))
    (ldef_and (ldef_sq hP hO (v 1) (a 2))
    (ldef_eq_of_lfn (a 0) (lfn_add (lfn_add (a 1) (a 2)) (lfn_smul 2 (v 2))))))
  have ex := ldef_exists (k := 3) (P := fun x w => x 0 = (w 0 + w 1) ^ 2 ∧ x 1 = w 0 ^ 2 ∧
      x 2 = w 1 ^ 2 ∧ x 0 = x 1 + x 2 + 2 * w 2) (LDef.ext body (fun _ => Iff.rfl))
  refine LDef.ext ex (fun w => ?_)
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨x, h0, h1, h2, h3⟩
    rw [h0, h1, h2] at h3
    nlinarith [h3]
  · intro h
    refine ⟨![(w 0 + w 1) ^ 2, w 0 ^ 2, w 1 ^ 2], ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | rfl | (rw [h]; ring)

end Gadgets

/-! ## Undecidability, with systems as data -/

section Undecidable

variable {R : Rels m}

/-- One fixed system, with variables numbered by `ℕ`, whose solvability with variable `0` set to
`n` is not computable in `n`. -/
theorem exists_param_undecidable (hMul : LDef R {v : Fin 3 → ℕ | v 2 = v 0 * v 1}) :
    ∃ F : List (LAtom m ℕ), ¬ ComputablePred fun n : ℕ => ∃ w : ℕ → ℕ, w 0 = n ∧ LHolds R w F := by
  obtain ⟨β, P, hP⟩ := DPRM.hilbert_tenth
  obtain ⟨δ, F, hF⟩ := poly_ldef hMul P
  letI : DecidableEq ((Unit ⊕ β) ⊕ δ) := Classical.decEq _
  let x₀ : (Unit ⊕ β) ⊕ δ := Sum.inl (Sum.inl ())
  let L : List ((Unit ⊕ β) ⊕ δ) := x₀ :: F.flatMap LAtom.vars
  let e : (Unit ⊕ β) ⊕ δ → ℕ := fun x => L.idxOf x
  have he0 : e x₀ = 0 := List.idxOf_cons_self
  refine ⟨F.map (LAtom.map e), fun hc => hP (ComputablePred.of_eq hc (fun n => ?_))⟩
  simp only [lholds_map]
  constructor
  · rintro ⟨w, hw, hh⟩
    have hmem := (hF ((w ∘ e) ∘ Sum.inl)).2 ⟨(w ∘ e) ∘ Sum.inr, by rwa [Sum.elim_comp_inl_inr]⟩
    refine ⟨fun b => w (e (Sum.inl (Sum.inr b))), ?_⟩
    have eq : Sum.elim (fun _ => n) (fun b => w (e (Sum.inl (Sum.inr b)))) = (w ∘ e) ∘ Sum.inl := by
      funext i; rcases i with ⟨⟩ | b
      · simp only [Sum.elim_inl, Function.comp_apply]; rw [← hw, ← he0]
      · rfl
    rw [eq]; exact hmem
  · rintro ⟨t, ht⟩
    obtain ⟨c, hc⟩ := (hF (Sum.elim (fun _ => n) t)).1 ht
    set u : (Unit ⊕ β) ⊕ δ → ℕ := Sum.elim (Sum.elim (fun _ => n) t) c with hu
    let w : ℕ → ℕ := fun j => (L[j]?).elim 0 u
    have hwe : ∀ x ∈ L, w (e x) = u x := fun x hx => by
      simp only [w, e, List.getElem?_idxOf hx, Option.elim_some]
    refine ⟨w, ?_, fun a ha => ?_⟩
    · rw [← he0, hwe x₀ (List.mem_cons_self ..)]; rfl
    · exact (LAtom.holds_congr R a (fun x hx => hwe x
        (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨a, ha, hx⟩)))).2 (hc a ha)

/-- Atomic formulas over `ℕ`-numbered variables, as data. -/
def LAtom.equiv : LAtom m ℕ ≃ (ℕ × ℕ × ℕ) ⊕ ((ℕ × ℕ) ⊕ (Fin m × ℕ × ℕ)) where
  toFun
    | .add x y z => Sum.inl (x, y, z)
    | .const x c => Sum.inr (Sum.inl (x, c))
    | .rel r x y => Sum.inr (Sum.inr (r, x, y))
  invFun
    | Sum.inl (x, y, z) => .add x y z
    | Sum.inr (Sum.inl (x, c)) => .const x c
    | Sum.inr (Sum.inr (r, x, y)) => .rel r x y
  left_inv a := by cases a <;> rfl
  right_inv s := by rcases s with ⟨x, y, z⟩ | ⟨x, c⟩ | ⟨r, x, y⟩ <;> rfl

instance : Primcodable (LAtom m ℕ) := Primcodable.ofEquiv _ LAtom.equiv

/-- A finite system of atomic formulas has a solution in `ℕ`. -/
def LSolvable (R : Rels m) (S : List (LAtom m ℕ)) : Prop := ∃ w : ℕ → ℕ, LHolds R w S

theorem computable_const_cons (F : List (LAtom m ℕ)) :
    Computable fun n : ℕ => (LAtom.const 0 n : LAtom m ℕ) :: F := by
  have h : Computable fun n : ℕ => (LAtom.const 0 n : LAtom m ℕ) :=
    ((Primrec.of_equiv_symm (e := (LAtom.equiv : LAtom m ℕ ≃ _))).comp
      (Primrec.sumInr.comp (Primrec.sumInl.comp ((Primrec.const 0).pair Primrec.id)))).to_comp
  exact Computable.list_cons.comp h (Computable.const F)

/-- **If a flat language defines multiplication, solvability of its systems is undecidable.** -/
theorem undecidable_of_mulDef (hMul : LDef R {v : Fin 3 → ℕ | v 2 = v 0 * v 1}) :
    ¬ ComputablePred (LSolvable R) := by
  obtain ⟨F, hF⟩ := exists_param_undecidable hMul
  refine PSH10.not_computablePred_of_reduce (fun n => LAtom.const 0 n :: F)
    (computable_const_cons F) (fun n => ?_) hF
  simp only [LSolvable, LHolds, List.forall_mem_cons, LAtom.Holds]

end Undecidable

/-! ## Odd numbers in any flat language -/

theorem ldef_odd {R : Rels m} : LDef R {v : Fin 1 → ℕ | Odd (v 0)} := by
  have D := ldef_eq_of_lfn (R := R) (lfn_proj (Sum.inl (0 : Fin 1)))
    (lfn_add (lfn_smul 2 (lfn_proj (Sum.inr (0 : Fin 1)))) (lfn_const 1))
  refine LDef.ext (ldef_exists (k := 1) (P := fun x w => w 0 = 2 * x 0 + 1)
    (LDef.ext D (fun _ => Iff.rfl))) (fun w => ?_)
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨x, h⟩; exact ⟨x 0, h⟩
  · rintro ⟨k, h⟩; exact ⟨fun _ => k, h⟩

/-! ## Theorem C, first structure: `⟨ℕ; +, P, Sq⟩` -/

/-- The primes (symbol `0`) and the squares (symbol `1`); the second argument is not used. -/
def RPS : Rels 2 := fun r x _ => (r = 0 ∧ x.Prime) ∨ (r = 1 ∧ IsSquare x)

theorem ldef_prime_PS : LDef RPS {v : Fin 1 → ℕ | (v 0).Prime} :=
  LDef.ext (ldef_atom (LAtom.rel 0 0 0)) (fun v => by simp [LAtom.Holds, RPS])

theorem ldef_sq_PS : LDef RPS {v : Fin 1 → ℕ | IsSquare (v 0)} :=
  LDef.ext (ldef_atom (LAtom.rel 1 0 0)) (fun v => by simp [LAtom.Holds, RPS])

theorem ldef_os_PS : LDef RPS {v : Fin 1 → ℕ | OS (v 0)} :=
  ldef_and ldef_odd ldef_sq_PS

/-- **Multiplication is existentially definable in `⟨ℕ; +, P, Sq⟩`.** -/
theorem primeSq_mulDef : LDef RPS {v : Fin 3 → ℕ | v 2 = v 0 * v 1} :=
  mulDef_of_primes_oddSq ldef_prime_PS ldef_os_PS

/-- **Theorem C for `⟨ℕ; +, P, Sq⟩`.** No algorithm decides whether a finite system of formulas
`x + y = z`, `x = c`, `x` is prime, `x` is a square, has a solution in `ℕ`. -/
theorem primeSq_undecidable : ¬ ComputablePred (LSolvable RPS) :=
  undecidable_of_mulDef primeSq_mulDef

/-! ## Theorem C, second structure: `⟨ℕ; +, τ⟩` -/

/-- `τ(x) = y`, where `τ(x)` is the number of divisors of `x` (`τ(0) = 0`). -/
def RTau : Rels 1 := fun _ x y => x.divisors.card = y

theorem card_divisors_eq_two_iff (n : ℕ) : n.divisors.card = 2 ↔ n.Prime := by
  constructor
  · intro h
    have hn0 : n ≠ 0 := by rintro rfl; simp at h
    have hn1 : n ≠ 1 := by rintro rfl; simp at h
    have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl <;> simp [hn0]
    have hcard : ({1, n} : Finset ℕ).card = 2 := Finset.card_pair (Ne.symm hn1)
    have heq : ({1, n} : Finset ℕ) = n.divisors :=
      Finset.eq_of_subset_of_card_le hsub (by rw [h, hcard])
    refine Nat.prime_def.2 ⟨by omega, fun d hd => ?_⟩
    have : d ∈ n.divisors := Nat.mem_divisors.2 ⟨hd, hn0⟩
    rw [← heq] at this
    simpa using this
  · intro hp
    rw [hp.divisors]
    exact Finset.card_pair (Ne.symm hp.one_lt.ne')

theorem odd_card_divisors_iff {n : ℕ} (hn0 : n ≠ 0) : Odd n.divisors.card ↔ IsSquare n := by
  rw [Nat.card_divisors hn0, PlusSigma.odd_prod_iff, PlusSigma.isSquare_iff_even_factorization hn0]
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

theorem ldef_prime_tau : LDef RTau {v : Fin 1 → ℕ | (v 0).Prime} := by
  have D := ldef_and (ldef_atom (R := RTau) (LAtom.rel 0 (Sum.inl (0 : Fin 1)) (Sum.inr (0 : Fin 1))))
    (ldef_atom (LAtom.const (Sum.inr (0 : Fin 1)) 2))
  refine LDef.ext (ldef_exists (k := 1) (P := fun x w => (w 0).divisors.card = x 0 ∧ x 0 = 2)
    (LDef.ext D (fun _ => Iff.rfl))) (fun w => ?_)
  simp only [Set.mem_setOf_eq, ← card_divisors_eq_two_iff]
  constructor
  · rintro ⟨x, h1, h2⟩; rw [h1, h2]
  · intro h; exact ⟨fun _ => 2, h, rfl⟩

theorem ldef_os_tau : LDef RTau {v : Fin 1 → ℕ | OS (v 0)} := by
  have D := ldef_and (ldef_atom (R := RTau) (LAtom.rel 0 (Sum.inl (0 : Fin 1)) (Sum.inr (0 : Fin 1))))
    (ldef_rename (ldef_odd (R := RTau)) (fun _ : Fin 1 => (Sum.inr 0 : Fin 1 ⊕ Fin 1)))
  have E := ldef_exists (k := 1) (P := fun x w => (w 0).divisors.card = x 0 ∧ Odd (x 0))
    (LDef.ext D (fun _ => Iff.rfl))
  refine LDef.ext (ldef_and (ldef_odd (R := RTau)) E) (fun w => ?_)
  simp only [Set.mem_setOf_eq, OS]
  constructor
  · rintro ⟨ho, x, h1, h2⟩
    exact ⟨ho, (odd_card_divisors_iff (by rintro h; rw [h] at ho; simp at ho)).1 (h1 ▸ h2)⟩
  · rintro ⟨ho, hs⟩
    exact ⟨ho, fun _ => (w 0).divisors.card, rfl,
      (odd_card_divisors_iff (by rintro h; rw [h] at ho; simp at ho)).2 hs⟩

/-- **Multiplication is existentially definable in `⟨ℕ; +, τ⟩`.** -/
theorem tau_mulDef : LDef RTau {v : Fin 3 → ℕ | v 2 = v 0 * v 1} :=
  mulDef_of_primes_oddSq ldef_prime_tau ldef_os_tau

/-- **Theorem C for `⟨ℕ; +, τ⟩`.** No algorithm decides whether a finite system of formulas
`x + y = z`, `x = c`, `τ(x) = y` has a solution in `ℕ`. -/
theorem tau_undecidable : ¬ ComputablePred (LSolvable RTau) :=
  undecidable_of_mulDef tau_mulDef

/-! ## Theorem C, third structure: `⟨ℤ; +, P, Sq⟩` -/

section Int

/-- Truth of an atomic formula under an assignment in `ℤ`. Numerals are natural numbers. -/
def LAtom.HoldsZ {κ : Type} (RZ : Fin m → ℤ → ℤ → Prop) (u : κ → ℤ) : LAtom m κ → Prop
  | .add x y z => u x + u y = u z
  | .const x c => u x = (c : ℤ)
  | .rel r x y => RZ r (u x) (u y)

theorem LAtom.holdsZ_map {κ μ : Type} (RZ : Fin m → ℤ → ℤ → Prop) (f : κ → μ) (u : μ → ℤ)
    (a : LAtom m κ) : (a.map f).HoldsZ RZ u ↔ a.HoldsZ RZ (u ∘ f) := by
  cases a <;> rfl

/-- A finite system of atomic formulas has a solution in `ℤ`. -/
def ZSolvable (RZ : Fin m → ℤ → ℤ → Prop) (S : List (LAtom m ℕ)) : Prop :=
  ∃ w : ℕ → ℤ, ∀ a ∈ S, a.HoldsZ RZ w

/-- The primes (symbol `0`) and the squares (symbol `1`) in `ℤ`. -/
def RPSZ : Fin 2 → ℤ → ℤ → Prop :=
  fun r x _ => (r = 0 ∧ ∃ p : ℕ, p.Prime ∧ x = p) ∨ (r = 1 ∧ IsSquare x)

theorem holdsZ_cast {κ : Type} (a : LAtom 2 κ) (u : κ → ℕ) (u' : κ → ℤ)
    (h : ∀ x ∈ a.vars, u' x = u x) : a.HoldsZ RPSZ u' ↔ a.Holds RPS u := by
  cases a with
  | add x y z =>
    simp only [LAtom.vars, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq] at h
    simp only [LAtom.HoldsZ, LAtom.Holds, h.1, h.2.1, h.2.2]
    exact_mod_cast Iff.rfl
  | const x c =>
    simp only [LAtom.vars, List.mem_singleton, forall_eq] at h
    simp only [LAtom.HoldsZ, LAtom.Holds, h]
    exact_mod_cast Iff.rfl
  | rel r x y =>
    simp only [LAtom.vars, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq] at h
    simp only [LAtom.HoldsZ, LAtom.Holds, RPSZ, RPS, h.1, Int.isSquare_natCast_iff]
    constructor
    · rintro (⟨hr, p, hp, he⟩ | h1)
      · exact Or.inl ⟨hr, by rw [show u x = p by exact_mod_cast he]; exact hp⟩
      · exact Or.inr h1
    · rintro (⟨hr, hp⟩ | h1)
      · exact Or.inl ⟨hr, u x, hp, rfl⟩
      · exact Or.inr h1

/-- Fresh variables for the non-negativity of the variable `j` (which becomes `2j`). -/
def nnv (j k : ℕ) : ℕ := 2 * (6 * j + k) + 1

/-- `2j` is a sum of four squares. -/
def nn (j : ℕ) : List (LAtom 2 ℕ) :=
  [.rel 1 (nnv j 0) (nnv j 0), .rel 1 (nnv j 1) (nnv j 1), .rel 1 (nnv j 2) (nnv j 2),
   .rel 1 (nnv j 3) (nnv j 3), .add (nnv j 0) (nnv j 1) (nnv j 4),
   .add (nnv j 4) (nnv j 2) (nnv j 5), .add (nnv j 5) (nnv j 3) (2 * j)]

theorem nn_nonneg (w : ℕ → ℤ) (j : ℕ) (h : ∀ a ∈ nn j, a.HoldsZ RPSZ w) : 0 ≤ w (2 * j) := by
  simp only [nn, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
    LAtom.HoldsZ, RPSZ] at h
  obtain ⟨h0, h1, h2, h3, a1, a2, a3⟩ := h
  have n0 : 0 ≤ w (nnv j 0) := by
    rcases h0 with ⟨h, _⟩ | ⟨_, hs⟩
    · exact absurd h (by decide)
    · exact hs.nonneg
  have n1 : 0 ≤ w (nnv j 1) := by
    rcases h1 with ⟨h, _⟩ | ⟨_, hs⟩
    · exact absurd h (by decide)
    · exact hs.nonneg
  have n2 : 0 ≤ w (nnv j 2) := by
    rcases h2 with ⟨h, _⟩ | ⟨_, hs⟩
    · exact absurd h (by decide)
    · exact hs.nonneg
  have n3 : 0 ≤ w (nnv j 3) := by
    rcases h3 with ⟨h, _⟩ | ⟨_, hs⟩
    · exact absurd h (by decide)
    · exact hs.nonneg
  linarith

/-- Four squares summing to `N` (Lagrange). -/
noncomputable def fourSq (N : ℕ) : Fin 4 → ℕ :=
  Classical.choose (show ∃ v : Fin 4 → ℕ, v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = N by
    obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares N
    exact ⟨![a, b, c, d], by simpa using h⟩)

theorem fourSq_spec (N : ℕ) :
    fourSq N 0 ^ 2 + fourSq N 1 ^ 2 + fourSq N 2 ^ 2 + fourSq N 3 ^ 2 = N :=
  Classical.choose_spec (show ∃ v : Fin 4 → ℕ, v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = N by
    obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares N
    exact ⟨![a, b, c, d], by simpa using h⟩)

/-- The values of the fresh variables for the value `N`. -/
noncomputable def fsv (N k : ℕ) : ℕ :=
  if k = 0 then fourSq N 0 ^ 2 else if k = 1 then fourSq N 1 ^ 2 else if k = 2 then fourSq N 2 ^ 2
  else if k = 3 then fourSq N 3 ^ 2 else if k = 4 then fourSq N 0 ^ 2 + fourSq N 1 ^ 2
  else fourSq N 0 ^ 2 + fourSq N 1 ^ 2 + fourSq N 2 ^ 2

/-- The integer assignment built from a natural one: the original variables at even indices,
the four-square witnesses at odd indices. -/
noncomputable def liftZ (w : ℕ → ℕ) (i : ℕ) : ℤ :=
  if i % 2 = 0 then (w (i / 2) : ℤ) else (fsv (w (i / 2 / 6)) (i / 2 % 6) : ℤ)

theorem liftZ_even (w : ℕ → ℕ) (j : ℕ) : liftZ w (2 * j) = w j := by
  simp [liftZ]

theorem liftZ_nnv (w : ℕ → ℕ) (j k : ℕ) (hk : k < 6) : liftZ w (nnv j k) = fsv (w j) k := by
  have h1 : nnv j k % 2 = 1 := by unfold nnv; omega
  have h2 : nnv j k / 2 / 6 = j := by unfold nnv; omega
  have h3 : nnv j k / 2 % 6 = k := by unfold nnv; omega
  simp [liftZ, h1, h2, h3]

theorem nn_holds (w : ℕ → ℕ) (j : ℕ) : ∀ a ∈ nn j, a.HoldsZ RPSZ (liftZ w) := by
  have e := fourSq_spec (w j)
  simp only [nn, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
    LAtom.HoldsZ, RPSZ, liftZ_nnv w j _ (by norm_num : (0 : ℕ) < 6),
    liftZ_nnv w j _ (by norm_num : (1 : ℕ) < 6), liftZ_nnv w j _ (by norm_num : (2 : ℕ) < 6),
    liftZ_nnv w j _ (by norm_num : (3 : ℕ) < 6), liftZ_nnv w j _ (by norm_num : (4 : ℕ) < 6),
    liftZ_nnv w j _ (by norm_num : (5 : ℕ) < 6), liftZ_even, fsv]
  simp only [show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
    show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
    show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide,
    show (4 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide,
    show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide,
    if_true, if_false]
  have e' : ((fourSq (w j) 0 : ℤ)) ^ 2 + (fourSq (w j) 1 : ℤ) ^ 2 + (fourSq (w j) 2 : ℤ) ^ 2 +
      (fourSq (w j) 3 : ℤ) ^ 2 = (w j : ℤ) := by exact_mod_cast e
  refine ⟨?_, ?_, ?_, ?_, by push_cast; ring, by push_cast; ring, by push_cast; linarith [e']⟩ <;>
    exact Or.inr ⟨trivial, _, by push_cast; ring⟩

/-- **Theorem C for `⟨ℤ; +, P, Sq⟩`.** No algorithm decides whether a finite system of formulas
`x + y = z`, `x = c`, `x` is a prime, `x` is a square, has a solution in `ℤ`. -/
theorem primeSqInt_undecidable : ¬ ComputablePred (ZSolvable RPSZ) := by
  obtain ⟨F, hF⟩ := exists_param_undecidable primeSq_mulDef
  let L : List ℕ := 0 :: F.flatMap LAtom.vars
  let FZ : List (LAtom 2 ℕ) := F.map (LAtom.map (2 * ·)) ++ L.flatMap nn
  refine PSH10.not_computablePred_of_reduce (fun n => LAtom.const 0 n :: FZ)
    (computable_const_cons FZ) (fun n => ?_) hF
  have hvars : ∀ a ∈ F, ∀ x ∈ a.vars, x ∈ L := fun a ha x hx =>
    List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨a, ha, hx⟩)
  simp only [ZSolvable, List.forall_mem_cons, FZ, List.mem_append, List.mem_map,
    List.mem_flatMap]
  change (∃ w : ℕ → ℤ, w 0 = n ∧ _) ↔ _
  constructor
  · rintro ⟨wz, h0, h⟩
    have hnn : ∀ j ∈ L, 0 ≤ wz (2 * j) := fun j hj =>
      nn_nonneg wz j (fun a ha => h a (Or.inr ⟨j, hj, ha⟩))
    refine ⟨fun j => (wz (2 * j)).toNat, ?_, fun a ha => ?_⟩
    · simp only [mul_zero, h0, Int.toNat_natCast]
    · have hz := h _ (Or.inl ⟨a, ha, rfl⟩)
      rw [LAtom.holdsZ_map] at hz
      refine (holdsZ_cast a _ (wz ∘ (2 * ·)) (fun x hx => ?_)).1 hz
      simp only [Function.comp_apply]
      exact (Int.toNat_of_nonneg (hnn x (hvars a ha x hx))).symm
  · rintro ⟨w, h0, h⟩
    refine ⟨liftZ w, ?_, fun b hb => ?_⟩
    · rw [show (0 : ℕ) = 2 * 0 by rfl, liftZ_even, h0]
    · rcases hb with ⟨a, ha, rfl⟩ | ⟨j, -, hj⟩
      · rw [LAtom.holdsZ_map]
        exact (holdsZ_cast a w _ (fun x _ => liftZ_even w x)).2 (h a ha)
      · exact nn_holds w j b hj

end Int

/-! Sanity checks: the decision problems are not trivial. -/

/-- `x = 7` and `x` prime: solvable. -/
example : LSolvable RPS [LAtom.const 0 7, LAtom.rel 0 0 0] :=
  ⟨fun _ => 7, by simp [LHolds, LAtom.Holds, RPS]; norm_num⟩

/-- `x = 4` and `x` prime: not solvable. -/
example : ¬ LSolvable RPS [LAtom.const 0 4, LAtom.rel 0 0 0] := by
  rintro ⟨w, h⟩
  simp only [LHolds, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
    LAtom.Holds, RPS] at h
  obtain ⟨h4, (⟨-, hp⟩ | ⟨h01, -⟩)⟩ := h
  · rw [h4] at hp; norm_num at hp
  · exact absurd h01 (by decide)

/-- `x = 6` and `τ(x) = y`, `y = 4`: solvable. -/
example : LSolvable RTau [LAtom.const 0 6, LAtom.rel 0 0 1, LAtom.const 1 4] :=
  ⟨fun i => if i = 0 then 6 else 4, by simp [LHolds, LAtom.Holds, RTau]; decide⟩

/-- `x + x = y`, `y = 2`, `x` a square: solvable in `ℤ`. -/
example : ZSolvable RPSZ [LAtom.add 0 0 1, LAtom.const 1 2, LAtom.rel 1 0 0] :=
  ⟨fun i => if i = 0 then 1 else 2, by simp [LAtom.HoldsZ, RPSZ]⟩

/-- A trivial property of systems is computable, so the statements are not vacuous. -/
example : ComputablePred fun _ : List (LAtom 2 ℕ) => True :=
  ⟨inferInstance, by simpa using Computable.const true⟩

end FlatLang
