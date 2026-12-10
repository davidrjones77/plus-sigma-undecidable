import PlusSigmaH10.DPRM.BoundedQuantifier

/-!
# DPRM, part 2: r.e. sets are Diophantine; Hilbert's tenth problem

Pairing and the β-function are Diophantine; primitive recursive functions are Diophantine
(`DPRM.primrec_dioph`); recursively enumerable sets are Diophantine (`DPRM.re_dioph`, unary form);
Hilbert's tenth problem is unsolvable (`DPRM.hilbert_tenth`).
-/

open ArithmeticFunction Finset

namespace DPRM



/-! ## Step 2a: pairing and the β-function are Diophantine -/

section Pairing
open Dioph

theorem pair_vec_dioph : DiophFn fun v : Vector3 ℕ 2 => Nat.pair (v &0) (v &1) := by
  rw [diophFn_vec]
  have h : @Dioph (Fin2 3) _ := (D&1 D< D&2 D∧ D&0 D= D&2 D* D&2 D+ D&1) D∨
    (D&2 D≤ D&1 D∧ D&0 D= D&1 D* D&1 D+ D&1 D+ D&2)
  refine Dioph.ext h (fun v => ?_)
  show (v &1 < v &2 ∧ v &0 = v &2 * v &2 + v &1) ∨ (v &2 ≤ v &1 ∧ v &0 = v &1 * v &1 + v &1 + v &2)
    ↔ Nat.pair (v &1) (v &2) = v &0
  unfold Nat.pair
  split_ifs with hlt
  · constructor
    · rintro (⟨_, e⟩ | ⟨hle, _⟩)
      · exact e.symm
      · omega
    · intro e; exact Or.inl ⟨hlt, e.symm⟩
  · constructor
    · rintro (⟨h1, _⟩ | ⟨_, e⟩)
      · exact absurd h1 hlt
      · exact e.symm
    · intro e; exact Or.inr ⟨by omega, e.symm⟩

theorem pair_dioph {α : Type} {f g : (α → ℕ) → ℕ} (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v => Nat.pair (f v) (g v) :=
  diophFn_comp2 df dg pair_vec_dioph

theorem unpair_left_vec_dioph : DiophFn fun v : Vector3 ℕ 1 => (v &0).unpair.1 := by
  rw [diophFn_vec]
  have h := (D∃) 2 <| D&2 D= pair_dioph (D&1) (D&0)
  refine Dioph.ext h (fun v => ?_)
  show (∃ y, v &1 = Nat.pair (v &0) y) ↔ (v &1).unpair.1 = v &0
  constructor
  · rintro ⟨y, e⟩; rw [e, Nat.unpair_pair]
  · intro e; exact ⟨(v &1).unpair.2, by rw [← e, Nat.pair_unpair]⟩

theorem unpair_right_vec_dioph : DiophFn fun v : Vector3 ℕ 1 => (v &0).unpair.2 := by
  rw [diophFn_vec]
  have h := (D∃) 2 <| D&2 D= pair_dioph (D&0) (D&1)
  refine Dioph.ext h (fun v => ?_)
  show (∃ y, v &1 = Nat.pair y (v &0)) ↔ (v &1).unpair.2 = v &0
  constructor
  · rintro ⟨y, e⟩; rw [e, Nat.unpair_pair]
  · intro e; exact ⟨(v &1).unpair.1, by rw [← e, Nat.pair_unpair]⟩

open Vector3 in
theorem unpair_left_dioph {α : Type} {f : (α → ℕ) → ℕ} (df : DiophFn f) :
    DiophFn fun v => (f v).unpair.1 :=
  diophFn_comp unpair_left_vec_dioph [f] df

open Vector3 in
theorem unpair_right_dioph {α : Type} {f : (α → ℕ) → ℕ} (df : DiophFn f) :
    DiophFn fun v => (f v).unpair.2 :=
  diophFn_comp unpair_right_vec_dioph [f] df

theorem beta_dioph {α : Type} {f g : (α → ℕ) → ℕ} (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v => Nat.beta (f v) (g v) :=
  mod_dioph (unpair_left_dioph df)
    (add_dioph (mul_dioph (add_dioph dg (const_dioph 1)) (unpair_right_dioph df)) (const_dioph 1))

end Pairing


/-! ## Step 2b: primitive recursive functions are Diophantine -/

section PrimrecDioph
open Dioph

/-- The sequence computed by primitive recursion. -/
def precSeq (f g : ℕ → ℕ) (z : ℕ) (m : ℕ) : ℕ :=
  m.rec (f z) fun y IH => g (Nat.pair z (Nat.pair y IH))

theorem prec_iff (f g : ℕ → ℕ) (z m r : ℕ) :
    r = precSeq f g z m ↔ ∃ s, Nat.beta s 0 = f z ∧
      (∀ y < m, Nat.beta s (y + 1) = g (Nat.pair z (Nat.pair y (Nat.beta s y)))) ∧
      r = Nat.beta s m := by
  constructor
  · intro hr
    let L := List.ofFn fun i : Fin (m + 1) => precSeq f g z i
    have hb : ∀ i ≤ m, Nat.beta (Nat.unbeta L) i = precSeq f g z i := by
      intro i hi
      have := Nat.beta_unbeta_coe L ⟨i, by simp [L]; omega⟩
      convert this using 1
      simp only [L, Fin.getElem_fin, List.getElem_ofFn]
    refine ⟨Nat.unbeta L, ?_, ?_, ?_⟩
    · rw [hb 0 (Nat.zero_le _)]; rfl
    · intro y hy
      rw [hb (y + 1) hy, hb y (by omega)]; rfl
    · rw [hr, hb m le_rfl]
  · rintro ⟨s, h0, hs, hr⟩
    have : ∀ y ≤ m, Nat.beta s y = precSeq f g z y := by
      intro y
      induction y with
      | zero => intro _; rw [h0]; rfl
      | succ y ih =>
        intro hy
        rw [hs y (by omega), ih (by omega)]; rfl
    rw [hr, this m le_rfl]

/-- `f` maps Diophantine functions to Diophantine functions. -/
def PRD (f : ℕ → ℕ) : Prop :=
  ∀ {α : Type} {h : (α → ℕ) → ℕ}, DiophFn h → DiophFn fun w => f (h w)

theorem prec_case {f g : ℕ → ℕ} (ihf : PRD f) (ihg : PRD g) :
    PRD (Nat.unpaired fun z n => n.rec (f z) fun y IH => g <| Nat.pair z <| Nat.pair y IH) := by
  intro α h dh
  -- over `Option (Option α)`: none = s, some none = r, rest = w
  have dW : DiophFn fun u : Option (Option α) → ℕ => h (u ∘ some ∘ some) :=
    reindex_diophFn (some ∘ some) dh
  have dz := unpair_left_dioph dW
  have dm := unpair_right_dioph dW
  have dA : Dioph {u : Option (Option α) → ℕ |
      Nat.beta (u none) 0 = f (h (u ∘ some ∘ some)).unpair.1} :=
    eq_dioph (beta_dioph (proj_dioph none) (const_dioph 0)) (ihf dz)
  -- over `Option (Option (Option α))`: none = y, some none = s, rest = w
  have dW3 : DiophFn fun u : Option (Option (Option α)) → ℕ => h (u ∘ some ∘ some ∘ some) :=
    reindex_diophFn (some ∘ some ∘ some) dh
  have dz3 := unpair_left_dioph dW3
  have dSB : Dioph {u : Option (Option (Option α)) → ℕ |
      Nat.beta (u (some none)) (u none + 1) =
        g (Nat.pair (h (u ∘ some ∘ some ∘ some)).unpair.1
          (Nat.pair (u none) (Nat.beta (u (some none)) (u none))))} :=
    eq_dioph (beta_dioph (proj_dioph (some none)) (add_dioph (proj_dioph none) (const_dioph 1)))
      (ihg (pair_dioph dz3 (pair_dioph (proj_dioph none)
        (beta_dioph (proj_dioph (some none)) (proj_dioph none)))))
  have dB := forall_lt_dioph dSB dm
  have dC : Dioph {u : Option (Option α) → ℕ |
      u (some none) = Nat.beta (u none) (h (u ∘ some ∘ some)).unpair.2} :=
    eq_dioph (proj_dioph (some none)) (beta_dioph (proj_dioph none) dm)
  have dT := ex1_dioph (Dioph.inter (Dioph.inter dA dB) dC)
  refine Dioph.ext dT (fun v => ?_)
  show (∃ s, (Nat.beta s 0 = f (h (v ∘ some)).unpair.1 ∧
      (∀ y < (h (v ∘ some)).unpair.2, Nat.beta s (y + 1) =
        g (Nat.pair (h (v ∘ some)).unpair.1 (Nat.pair y (Nat.beta s y))))) ∧
      v none = Nat.beta s (h (v ∘ some)).unpair.2) ↔
    precSeq f g (h (v ∘ some)).unpair.1 (h (v ∘ some)).unpair.2 = v none
  simp only [and_assoc]
  rw [eq_comm, prec_iff]

/-- **Every primitive recursive function is Diophantine.** -/
theorem primrec_dioph {f : ℕ → ℕ} (hf : Nat.Primrec f) : PRD f := by
  induction hf with
  | zero => intro α h dh; exact const_dioph 0
  | succ => intro α h dh; exact add_dioph dh (const_dioph 1)
  | left => intro α h dh; exact unpair_left_dioph dh
  | right => intro α h dh; exact unpair_right_dioph dh
  | pair _ _ ihf ihg => intro α h dh; exact pair_dioph (ihf dh) (ihg dh)
  | comp _ _ ihf ihg => intro α h dh; exact ihf (ihg dh)
  | prec _ _ ihf ihg => exact prec_case ihf ihg

end PrimrecDioph


/-! ## Step 3: recursively enumerable sets are Diophantine -/

section RE
open Dioph Nat.Partrec

/-- **DPRM**: every recursively enumerable predicate on `ℕ` is Diophantine. -/
theorem re_dioph {p : ℕ → Prop} (hp : REPred p) : Dioph {v : Unit → ℕ | p (v ())} := by
  classical
  have hF : Nat.Partrec fun n => (Part.assert (p n) fun _ => Part.some ()).map (fun _ => (0 : ℕ)) := by
    have : Partrec fun n : ℕ => (Part.assert (p n) fun _ => Part.some ()).map
        (fun _ : Unit => (0 : ℕ)) :=
      Partrec.map hp ((Computable.const 0).comp Computable.snd).to₂
    exact Partrec.nat_iff.mp this
  obtain ⟨c, hc⟩ := Code.exists_code.mp hF
  have hdom : ∀ n, p n ↔ (Code.eval c n).Dom := by
    intro n; rw [hc]; simp [Part.assert]
  let G : ℕ → ℕ := fun m => Encodable.encode (Code.evaln m.unpair.1 c m.unpair.2)
  have hG : Nat.Primrec G := by
    apply Primrec.nat_iff.mp
    exact Primrec.encode.comp (Code.primrec_evaln.comp
      (Primrec.pair (Primrec.pair (Primrec.fst.comp Primrec.unpair) (Primrec.const c))
        (Primrec.snd.comp Primrec.unpair)))
  have hkey : ∀ n, p n ↔ ∃ k, G (Nat.pair k n) ≠ 0 := by
    intro n
    rw [hdom n]
    simp only [G, Nat.unpair_pair]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := Code.evaln_complete.mp (Part.get_mem h)
      refine ⟨k, ?_⟩
      rw [Option.mem_def] at hk
      rw [hk]; simp
    · rintro ⟨k, hk⟩
      rcases ho : Code.evaln k c n with _ | x
      · rw [ho] at hk; simp at hk
      · exact Part.dom_iff_mem.mpr ⟨x, Code.evaln_complete.mpr ⟨k, ho⟩⟩
  have dS : Dioph {u : Option Unit → ℕ | G (Nat.pair (u none) (u (some ()))) ≠ 0} :=
    ne_dioph (primrec_dioph hG (pair_dioph (proj_dioph none) (proj_dioph (some ()))))
      (const_dioph 0)
  refine Dioph.ext (ex1_dioph dS) (fun v => ?_)
  show (∃ k, G (Nat.pair k (v ())) ≠ 0) ↔ p (v ())
  exact (hkey _).symm

/-! ## Step 4: Hilbert's tenth problem -/

/-- **Hilbert's tenth problem is unsolvable**: there is a polynomial `P` such that solvability of
`P(n, t) = 0` in `t` is not a computable predicate of `n`. -/
theorem hilbert_tenth : ∃ (β : Type) (P : Poly (Unit ⊕ β)),
    ¬ ComputablePred fun n : ℕ => ∃ t : β → ℕ, P (Sum.elim (fun _ => n) t) = 0 := by
  let q : ℕ → Prop := fun n => (Code.eval (Denumerable.ofNat Code n) 0).Dom
  have hq : REPred q :=
    Partrec.dom_re (Code.eval_part.comp (Computable.ofNat Code) (Computable.const 0))
  obtain ⟨β, P, hP⟩ := re_dioph hq
  refine ⟨β, P, fun hc => ?_⟩
  have hq' : ComputablePred q := by
    refine ComputablePred.of_eq hc (fun n => ?_)
    have := hP (fun _ => n)
    exact this.symm
  apply ComputablePred.halting_problem 0
  obtain ⟨f, hf, hfe⟩ := ComputablePred.computable_iff.mp hq'
  refine ComputablePred.computable_iff.mpr ⟨fun c => f (Encodable.encode c),
    hf.comp Computable.encode, ?_⟩
  funext c
  have := congrFun hfe (Encodable.encode c)
  simp only [q, Denumerable.ofNat_encode] at this
  exact this

end RE

end DPRM
