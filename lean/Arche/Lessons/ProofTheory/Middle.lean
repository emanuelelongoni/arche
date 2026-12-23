import Arche.Lessons.ProofTheory.Interpolation

/-!
`x.logic.proof-theory.middle.solution`: two interpolants, and the case without common relation
symbols.
-/

namespace Arche.Lessons.ProofTheory.Middle

open FirstOrder Sequents Interpolation

universe u v w

variable {L : Language.{u, v}} {n : ℕ}

/-- `I` is a formula as in Craig's theorem for `A → B`. -/
structure IsInterpolant (A B I : Fm L 0) : Prop where
  noPar : I.NoPar
  left : Entails A I
  right : Entails I B
  rel {k : ℕ} (R : L.Relations k) : Sym.rel R ∈ I.sym → Sym.rel R ∈ A.sym ∧ Sym.rel R ∈ B.sym
  const (c : L.Functions 0) : Sym.fn c ∈ I.sym → Sym.fn c ∈ A.sym ∧ Sym.fn c ∈ B.sym

/-- The implication `A → B`, that is `¬A ∨ B`. -/
def imp (A B : Fm L n) : Fm L n := .or A.neg B

theorem holds_imp {M : Type w} (S : L.Structure M) (e : ℕ → M) (A B : Fm L n) (x : Fin n → M) :
    (imp A B).Holds S e x ↔ (A.Holds S e x → B.Holds S e x) := by
  rw [imp, Fm.Holds, Fm.holds_neg]
  exact imp_iff_not_or.symm

/-! ### Part (a) -/

/-- The relation symbols `P`, `Q`, `R` of part (a). -/
inductive RelA : ℕ → Type
  | P : RelA 1
  | Q : RelA 1
  | R : RelA 1

/-- The constant `c` of part (a). -/
inductive FunA : ℕ → Type
  | c : FunA 0

/-- The language of part (a). -/
def LA : Language.{0, 0} := ⟨FunA, RelA⟩

/-- The atom `X(t)`. -/
def at₁ (X : RelA 1) (t : Tm LA n) : Fm LA n := .rel (L := LA) (k := 1) X fun _ => t

/-- The constant `c` as a term. -/
def cT : Tm LA n := .func (L := LA) (l := 0) FunA.c Fin.elim0

/-- `A = ∀x (P(x) → Q(x)) ∧ P(c)`. -/
def A₁ : Fm LA 0 := .and (.all (imp (at₁ .P (bv 0)) (at₁ .Q (bv 0)))) (at₁ .P cT)

/-- `B = ∀x (Q(x) → R(x)) → ∃x R(x)`. -/
def B₁ : Fm LA 0 := imp (.all (imp (at₁ .Q (bv 0)) (at₁ .R (bv 0)))) (.ex (at₁ .R (bv 0)))

/-- `I = ∃x Q(x)`. -/
def I₁ : Fm LA 0 := .ex (at₁ .Q (bv 0))

theorem holds_at₁ {M : Type w} (S : LA.Structure M) (e : ℕ → M) (x : Fin n → M) (X : RelA 1)
    (t : Tm LA n) : (at₁ X t).Holds S e x ↔ S.RelMap (n := 1) X fun _ => val S e x t := Iff.rfl

theorem val_new {M : Type w} (S : LA.Structure M) (e : ℕ → M) (a : M) :
    val S e (Fin.snoc ![] a : Fin 1 → M) (bv 0) = a := rfl

/-- Step 1: `∃x Q(x)` is right. -/
theorem partA : IsInterpolant A₁ B₁ I₁ := by
  have sI : ∀ s, s ∈ I₁.sym → s = Sym.rel (L := LA) (k := 1) RelA.Q := by
    rintro s (h | h)
    · exact h
    · simp [symT] at h
  have qA : Sym.rel (L := LA) (k := 1) RelA.Q ∈ A₁.sym := .inl (.inr (.inl rfl))
  have qB : Sym.rel (L := LA) (k := 1) RelA.Q ∈ B₁.sym := .inl (.inl (.inl rfl))
  refine ⟨fun k h => by simpa using sI _ h, fun M _ S e h => ?_, fun M _ S e h => ?_,
    fun X h => ?_, fun d h => by simpa using sI _ h⟩
  · -- from `A` follows `Q(c)`
    obtain ⟨h1, h2⟩ := h
    have := (holds_imp S e _ _ _).1 (h1 (val S e ![] cT))
    rw [holds_at₁, holds_at₁, val_new] at this
    exact ⟨val S e ![] cT, this h2⟩
  · -- if `Q(a)` holds and `Q(x)` always implies `R(x)`, then `R(a)`
    obtain ⟨a, ha⟩ := h
    exact (holds_imp S e _ _ _).2 fun h => ⟨a, (holds_imp S e _ _ _).1 (h a) ha⟩
  · rw [sI _ h]
    exact ⟨qA, qB⟩

/-! ### Part (b) -/

/-- The relation symbols `S` and `U` of part (b). -/
inductive RelB : ℕ → Type
  | S : RelB 2
  | U : RelB 1

/-- The language of part (b). -/
def LB : Language.{0, 0} := ⟨fun _ => Empty, RelB⟩

/-- The terms `s, t` as the two places of an atom. -/
def two (s t : Tm LB n) : Fin 2 → Tm LB n := ![s, t]

/-- The atom `S(s, t)`. -/
def S₂ (s t : Tm LB n) : Fm LB n := .rel (L := LB) (k := 2) RelB.S (two s t)

/-- The atom `U(t)`. -/
def U₁ (t : Tm LB n) : Fm LB n := .rel (L := LB) (k := 1) RelB.U fun _ => t

/-- `A = ∀x ∃y (S(x,y) ∧ ¬S(y,x))`. -/
def A₂ : Fm LB 0 := .all (.ex (.and (S₂ (bv 0) (bv 1)) (S₂ (bv 1) (bv 0)).neg))

/-- `B = ∃x ∃y ((S(x,y) ∧ U(x)) ∨ (S(x,y) ∧ ¬U(x)))`. -/
def B₂ : Fm LB 0 := .ex (.ex (.or (.and (S₂ (bv 0) (bv 1)) (U₁ (bv 0)))
  (.and (S₂ (bv 0) (bv 1)) (U₁ (bv 0)).neg)))

/-- `I = ∃x ∃y S(x,y)`. -/
def I₂ : Fm LB 0 := .ex (.ex (S₂ (bv 0) (bv 1)))

/-- Step 2: `∃x ∃y S(x,y)` is right. -/
theorem partB : IsInterpolant A₂ B₂ I₂ := by
  have sI : ∀ s, s ∈ I₂.sym → s = Sym.rel (L := LB) (k := 2) RelB.S := by
    rintro s (h | h)
    · exact h
    · obtain ⟨i, h⟩ := Set.mem_iUnion.1 h
      fin_cases i <;> exact h.elim
  have sA : Sym.rel (L := LB) (k := 2) RelB.S ∈ A₂.sym := .inl (.inl rfl)
  have sB : Sym.rel (L := LB) (k := 2) RelB.S ∈ B₂.sym := .inl (.inl (.inl rfl))
  refine ⟨fun k h => by simpa using sI _ h, fun M _ S e h => ?_, fun M _ S e h => ?_,
    fun R h => ?_, fun c => c.elim⟩
  · -- structures are not empty
    obtain ⟨b, hb, _⟩ := h (Classical.arbitrary M)
    exact ⟨_, b, hb⟩
  · -- either `U(x)` or `¬U(x)`
    obtain ⟨a, b, h⟩ := h
    by_cases hU : (U₁ (bv 0) : Fm LB 2).Holds S e (Fin.snoc (Fin.snoc ![] a : Fin 1 → M) b)
    · exact ⟨a, b, .inl ⟨h, hU⟩⟩
    · exact ⟨a, b, .inr ⟨h, (Fm.holds_neg S e _ _).2 hU⟩⟩
  · rw [sI _ h]
    exact ⟨sA, sB⟩

/-! ### Part (c) -/

/-- A formula without relation symbols is true in all structures, or false in all structures:
it is equivalent to `⊤` or to `⊥`. -/
theorem top_or_bot (F : Fm L n) (h : ∀ (k : ℕ) (R : L.Relations k), Sym.rel R ∉ F.sym) :
    (∀ (M : Type w) [Nonempty M] (S : L.Structure M) (e : ℕ → M) (x : Fin n → M),
      F.Holds S e x) ∨
    (∀ (M : Type w) [Nonempty M] (S : L.Structure M) (e : ℕ → M) (x : Fin n → M),
      ¬ F.Holds S e x) := by
  induction F with
  | top => exact .inl fun _ _ _ _ _ => trivial
  | bot => exact .inr fun _ _ _ _ _ h => h
  | rel R ts | nrel R ts => exact absurd (.inl rfl) (h _ R)
  | and A B hA hB =>
    rcases hA fun k R hR => h k R (.inl hR) with a | a
    · rcases hB fun k R hR => h k R (.inr hR) with b | b
      · exact .inl fun M _ S e x => ⟨a M S e x, b M S e x⟩
      · exact .inr fun M _ S e x h => b M S e x h.2
    · exact .inr fun M _ S e x h => a M S e x h.1
  | or A B hA hB =>
    rcases hA fun k R hR => h k R (.inl hR) with a | a
    · exact .inl fun M _ S e x => .inl (a M S e x)
    · rcases hB fun k R hR => h k R (.inr hR) with b | b
      · exact .inl fun M _ S e x => .inr (b M S e x)
      · exact .inr fun M _ S e x h => h.elim (a M S e x) (b M S e x)
  | all A ih =>
    rcases ih h with a | a
    · exact .inl fun M _ S e x b => a M S e _
    · exact .inr fun M _ S e x h => a M S e _ (h (Classical.arbitrary M))
  | ex A ih =>
    rcases ih h with a | a
    · exact .inl fun M _ S e x => ⟨Classical.arbitrary M, a M S e _⟩
    · exact .inr fun M _ S e x ⟨b, h⟩ => a M S e _ h

/-- `A` and `B` have no relation symbol in common. -/
def NoCommon (A B : Fm L 0) : Prop :=
  ∀ (k : ℕ) (R : L.Relations k), ¬ (Sym.rel R ∈ A.sym ∧ Sym.rel R ∈ B.sym)

/-- `F` and `G` are equivalent in all structures. -/
def Equivalent (F G : Fm L 0) : Prop := Entails F G ∧ Entails G F

/-- Step 3, the first claim: the interpolant is `⊤` or `⊥`; in the first case `B` is valid, in the
second `¬A`. -/
theorem partC {A B I : Fm L 0} (h : NoCommon A B) (hI : IsInterpolant A B I) :
    (Equivalent I .top ∧ Valid {B}) ∨ (Equivalent I .bot ∧ Valid {A.neg}) := by
  rcases top_or_bot.{u, v, max u v} I fun k R hR => h k R (hI.rel R hR) with t | t
  · refine .inl ⟨⟨fun _ _ _ _ _ => trivial, fun M _ S e _ => t M S e _⟩, fun M _ S e => ?_⟩
    exact ⟨B, rfl, hI.right M S e (t M S e _)⟩
  · refine .inr ⟨⟨fun M _ S e h => t M S e _ h, fun _ _ _ _ h => h.elim⟩, fun M _ S e => ?_⟩
    exact ⟨A.neg, rfl, (Fm.holds_neg S e A _).2 fun h => t M S e _ (hI.left M S e h)⟩

/-- `x.logic.proof-theory.middle.solution`, the parts (a), (b) and (c). -/
theorem middle :
    IsInterpolant A₁ B₁ I₁ ∧ IsInterpolant A₂ B₂ I₂ ∧
    ∀ (L : Language.{u, v}) [∀ n, IsEmpty (L.Functions (n + 1))] (A B : Fm L 0),
      A.NoPar → B.NoPar → NoCommon A B →
      (∀ I, IsInterpolant A B I → Equivalent I .top ∨ Equivalent I .bot) ∧
      (Entails A B → Valid {A.neg} ∨ Valid {B}) := by
  refine ⟨partA, partB, fun L _ A B hA hB h => ⟨fun I hI => ?_, fun hAB => ?_⟩⟩
  · exact (partC h hI).imp And.left And.left
  · obtain ⟨I, h0, h1, h2, h3, h4⟩ := interpolation A B hA hB hAB
    exact (partC h ⟨h0, h1, h2, h3 _, h4⟩).symm.imp And.right And.right

end Arche.Lessons.ProofTheory.Middle
