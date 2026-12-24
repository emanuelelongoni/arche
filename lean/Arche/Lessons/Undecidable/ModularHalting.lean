import Arche.Lessons.Undecidable.CleanTape
import Arche.Lessons.Undecidable.ModularMachine

/-! The argument of grp.undecidable.modular-halting.proof: the two halves of a tape are two
numbers. -/
namespace Arche.Lessons.Undecidable.ModularHalting
open Turing Relation CleanTape ModularMachine

variable {Γ Q : Type} [Inhabited Γ] {m : ℕ}

/-- The symbols and the states are different numbers in `{0, …, m - 1}`, and the blank is `0`. -/
structure Coding (Γ Q : Type) [Inhabited Γ] (m : ℕ) where
  sym : Γ → ℕ
  st : Q → ℕ
  sym_lt : ∀ a, sym a < m
  st_lt : ∀ q, st q < m
  sym_inj : Function.Injective sym
  st_inj : Function.Injective st
  ne : ∀ a q, sym a ≠ st q
  blank : sym default = 0

lemma exists_coding [Finite Γ] [Finite Q] (q : Q) : ∃ m, 2 ≤ m ∧ Nonempty (Coding Γ Q m) := by
  classical
  have := Fintype.ofFinite Γ
  have := Fintype.ofFinite Q
  let N := Fintype.card (Γ ⊕ Q)
  have h2 : 2 ≤ N := by
    have : 0 < Fintype.card Γ := Fintype.card_pos
    have : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨q⟩
    simp only [N, Fintype.card_sum]; omega
  let e₀ : Γ ⊕ Q ≃ Fin N := Fintype.equivFin _
  let zero : Fin N := ⟨0, by omega⟩
  let e := e₀.trans (Equiv.swap (e₀ (.inl default)) zero)
  have inj {x y : Γ ⊕ Q} (h : (e x : ℕ) = e y) : x = y := e.injective (Fin.ext h)
  refine ⟨N, h2, ⟨fun a => e (.inl a), fun q => e (.inr q), fun a => (e _).2, fun q => (e _).2,
    fun a b h => Sum.inl_injective (inj h), fun a b h => Sum.inr_injective (inj h),
    fun a q h => by simpa using inj h, ?_⟩⟩
  simp [e, zero]

namespace Coding
variable (k : Coding Γ Q m)

/-- The number `∑ aᵢ mⁱ` for a half of the tape with the symbols `a₀, a₁, …`. -/
def num (l : ListBlank Γ) : ℕ :=
  l.liftOn (fun l => Nat.ofDigits m (l.map k.sym)) (by
    rintro a _ ⟨n, rfl⟩
    have : Nat.ofDigits m ((List.replicate n (default : Γ)).map k.sym) = 0 := by
      rw [List.map_replicate, k.blank]
      induction n with
      | zero => rfl
      | succ n ih => rw [List.replicate_succ, Nat.ofDigits_cons, ih]; simp
    simp only [List.map_append, Nat.ofDigits_append, this, mul_zero, add_zero])

lemma num_mk (l : List Γ) : k.num (ListBlank.mk l) = Nat.ofDigits m (l.map k.sym) := rfl

lemma num_cons (a : Γ) (l : ListBlank Γ) : k.num (l.cons a) = k.num l * m + k.sym a := by
  induction l using ListBlank.induction_on with
  | _ l => rw [ListBlank.cons_mk, num_mk, num_mk, List.map_cons, Nat.ofDigits_cons]
           ring

lemma num_split (l : ListBlank Γ) : k.num l = k.num l.tail * m + k.sym l.head := by
  conv_lhs => rw [← ListBlank.cons_head_tail l]
  exact k.num_cons _ _

/-- Step 1. The pairs of numbers that belong to a configuration: the field on which the machine
stands is counted on the right in the first way and on the left in the second way. -/
def Rep (c : Q × Tape Γ) (p : ℕ × ℕ) : Prop :=
  p = (k.num c.2.left * m + k.st c.1, k.num c.2.right * m + k.sym c.2.head) ∨
  p = (k.num c.2.left * m + k.sym c.2.head, k.num c.2.right * m + k.st c.1)

variable (δ : Program Γ Q) (q₀ : Q)

/-- The quadruples of the modular machine: two for each instruction, and two for the state `q₀`. -/
inductive IsQuad : Quad → Prop
  | first {q a a' D q'} (h : δ q a = some (a', D, q')) :
      IsQuad (k.st q, k.sym a, k.sym a' * m + k.st q', decide (D = Dir.right))
  | second {q a a' D q'} (h : δ q a = some (a', D, q')) :
      IsQuad (k.sym a, k.st q, k.sym a' * m + k.st q', decide (D = Dir.right))
  | endFirst : IsQuad (k.st q₀, 0, 0, true)
  | endSecond : IsQuad (0, k.st q₀, 0, false)

variable {δ q₀}

lemma digit_lt {a b : ℕ} (ha : a < m) (hb : b < m) : a * m + b < m ^ 2 := by nlinarith

lemma quad_bound (hm : 2 ≤ m) {q : Quad} (h : k.IsQuad δ q₀ q) :
    q.1 < m ∧ q.2.1 < m ∧ q.2.2.1 < m ^ 2 := by
  cases h with
  | first h => exact ⟨k.st_lt _, k.sym_lt _, digit_lt (k.sym_lt _) (k.st_lt _)⟩
  | second h => exact ⟨k.sym_lt _, k.st_lt _, digit_lt (k.sym_lt _) (k.st_lt _)⟩
  | endFirst => exact ⟨k.st_lt _, by dsimp; omega, by dsimp; positivity⟩
  | endSecond => exact ⟨by dsimp; omega, k.st_lt _, by dsimp; positivity⟩

/-- There is at most one quadruple for each pair, because a state is never equal to a symbol. -/
lemma quad_unique (h0 : ∀ a, δ q₀ a = none) {p q : Quad} (hp : k.IsQuad δ q₀ p)
    (hq : k.IsQuad δ q₀ q) (h1 : p.1 = q.1) (h2 : p.2.1 = q.2.1) : p = q := by
  have zero (q : Q) (h : 0 = k.st q) : False := k.ne default q (k.blank.trans h)
  cases hp <;> cases hq <;> simp only at h1 h2
  case first.first h _ _ _ _ _ h' =>
    obtain rfl := k.st_inj h1; obtain rfl := k.sym_inj h2
    cases h.symm.trans h'; rfl
  case second.second h _ _ _ _ _ h' =>
    obtain rfl := k.sym_inj h1; obtain rfl := k.st_inj h2
    cases h.symm.trans h'; rfl
  case first.second => exact absurd h1.symm (k.ne _ _)
  case second.first => exact absurd h1 (k.ne _ _)
  case first.endFirst h => obtain rfl := k.st_inj h1; simp [h0] at h
  case endFirst.first h => obtain rfl := k.st_inj h1; simp [h0] at h
  case second.endSecond h => obtain rfl := k.st_inj h2; simp [h0] at h
  case endSecond.second h => obtain rfl := k.st_inj h2; simp [h0] at h
  case first.endSecond => exact (zero _ h1.symm).elim
  case endSecond.first => exact (zero _ h1).elim
  case second.endFirst => exact absurd h1 (k.ne _ _)
  case endFirst.second => exact absurd h1.symm (k.ne _ _)
  case endFirst.endFirst => rfl
  case endSecond.endSecond => rfl
  case endFirst.endSecond => exact (zero _ h1.symm).elim
  case endSecond.endFirst => exact (zero _ h1).elim

lemma quad_finite [Finite Γ] [Finite Q] : {q | k.IsQuad δ q₀ q}.Finite := by
  let f : Q × Γ × Option (Γ × Dir × Q) → Set Quad := fun x => match x.2.2 with
    | some (a', D, q') =>
      {(k.st x.1, k.sym x.2.1, k.sym a' * m + k.st q', decide (D = Dir.right)),
        (k.sym x.2.1, k.st x.1, k.sym a' * m + k.st q', decide (D = Dir.right))}
    | none => ∅
  have : {q | k.IsQuad δ q₀ q} ⊆
      (⋃ x : Q × Γ, f (x.1, x.2, δ x.1 x.2)) ∪ {(k.st q₀, 0, 0, true), (0, k.st q₀, 0, false)} := by
    intro q hq
    cases hq with
    | @first q a a' D q' h => left; refine Set.mem_iUnion.mpr ⟨⟨q, a⟩, ?_⟩; simp only [f, h]; simp
    | @second q a a' D q' h => left; refine Set.mem_iUnion.mpr ⟨⟨q, a⟩, ?_⟩; simp only [f, h]; simp
    | endFirst => right; simp
    | endSecond => right; simp
  refine Set.Finite.subset (Set.Finite.union (Set.finite_iUnion fun x => ?_) (by simp)) this
  simp only [f]
  split <;> simp

/-- The modular machine. -/
noncomputable def machine [Finite Γ] [Finite Q] (hm : 2 ≤ m) (h0 : ∀ a, δ q₀ a = none) : Machine where
  m := m
  two_le := hm
  quads := (k.quad_finite (δ := δ) (q₀ := q₀)).toFinset.toList
  bound := fun q hq => k.quad_bound hm (by simpa using hq)
  unique := fun p hp q hq => k.quad_unique h0 (by simpa using hp) (by simpa using hq)

variable [Finite Γ] [Finite Q] (hm : 2 ≤ m) (h0 : ∀ a, δ q₀ a = none)

lemma mem_quads (q : Quad) : q ∈ (k.machine hm h0).quads ↔ k.IsQuad δ q₀ q := by simp [machine]

/-- Step 2. One step of the modular machine leads from a pair for a configuration to a pair for the
next configuration. -/
lemma step {c c' : Q × Tape Γ} (h : Next δ c c') {p : ℕ × ℕ} (hp : k.Rep c p) :
    ∃ p', Step (k.machine hm h0) p p' ∧ k.Rep c' p' := by
  obtain ⟨a, D, q', hδ, rfl⟩ := h
  obtain ⟨q, x, L, R⟩ := c
  have h1 := (k.mem_quads hm h0 _).mpr (.first hδ)
  have h2 := (k.mem_quads hm h0 _).mpr (.second hδ)
  have goal (D' : Dir) (h1 : (k.st q, k.sym x, k.sym a * m + k.st q', decide (D' = .right)) ∈
        (k.machine hm h0).quads)
      (h2 : (k.sym x, k.st q, k.sym a * m + k.st q', decide (D' = .right)) ∈
        (k.machine hm h0).quads) (u v : ℕ) (hu : u = k.num L) (hv : v = k.num R) :
      ∃ p', Step (k.machine hm h0) p p' ∧
        k.Rep (q', ((⟨x, L, R⟩ : Tape Γ).write a).move D') p' := by
    subst hu hv
    cases D' with
    | right =>
      have e : k.num L * m ^ 2 + (k.sym a * m + k.st q') =
          k.num (L.cons a) * m + k.st q' := by rw [num_cons]; ring
      rcases hp with rfl | rfl
      · exact ⟨_, Step.right (M := k.machine hm h0) _ _ h1,
          Or.inl (Prod.ext e (k.num_split R))⟩
      · exact ⟨_, Step.right (M := k.machine hm h0) _ _ h2,
          Or.inl (Prod.ext e (k.num_split R))⟩
    | left =>
      have e : k.num R * m ^ 2 + (k.sym a * m + k.st q') =
          k.num (R.cons a) * m + k.st q' := by rw [num_cons]; ring
      rcases hp with rfl | rfl
      · exact ⟨_, Step.left (M := k.machine hm h0) _ _ h1,
          Or.inr (Prod.ext (k.num_split L) e)⟩
      · exact ⟨_, Step.left (M := k.machine hm h0) _ _ h2,
          Or.inr (Prod.ext (k.num_split L) e)⟩
  exact goal D h1 h2 _ _ rfl rfl

include k in
/-- There is no quadruple for `(0, 0)`, because `0` is not a state. -/
lemma stops : StopsAtZero (k.machine hm h0) := by
  have zero (q : Q) (h : k.st q = 0) : False := k.ne default q (k.blank.trans h.symm)
  have none {b : ℕ × Bool} (h : (0, 0, b) ∈ (k.machine hm h0).quads) : False := by
    rw [mem_quads] at h
    generalize hx : ((0, 0, b) : Quad) = x at h
    cases h <;> simp only [Prod.mk.injEq] at hx
    · exact zero _ hx.1.symm
    · exact zero _ hx.2.1.symm
    · exact zero _ hx.1.symm
    · exact zero _ hx.2.1.symm
  intro y hy
  generalize hx : ((0, 0) : ℕ × ℕ) = x at hy
  rcases hy with ⟨u, v, h⟩ | ⟨u, v, h⟩ <;>
  · simp only [Prod.mk.injEq] at hx
    have h1 : _ = 0 := (Nat.add_eq_zero_iff.mp hx.1.symm).2
    have h2 : _ = 0 := (Nat.add_eq_zero_iff.mp hx.2.symm).2
    subst h1 h2
    exact none h

/-- Step 3, one direction: if the Turing machine reaches `q₀`, then the tape is blank, and the
modular machine reaches `(0, 0)`. -/
lemma reaches {c : Q × Tape Γ} (h : ReflTransGen (Next δ) c (q₀, blankTape)) :
    ∀ p, k.Rep c p → p ∈ H₀ (k.machine hm h0) := by
  induction h using ReflTransGen.head_induction_on with
  | refl =>
    have hz : k.num (ListBlank.mk []) = 0 := rfl
    rintro p (rfl | rfl)
    · refine ReflTransGen.single ?_
      have := Step.right (M := k.machine hm h0) 0 0 ((k.mem_quads hm h0 _).mpr .endFirst)
      simpa [blankTape, hz, k.blank] using this
    · refine ReflTransGen.single ?_
      have := Step.left (M := k.machine hm h0) 0 0 ((k.mem_quads hm h0 _).mpr .endSecond)
      simpa [blankTape, hz, k.blank] using this
  | head h _ ih =>
    intro p hp
    obtain ⟨p', hs, hp'⟩ := k.step hm h0 h hp
    exact ReflTransGen.head hs (ih p' hp')

/-- Step 3, the other direction: `(0, 0)` is reached only by a new quadruple, so the Turing machine
has reached `q₀`. -/
lemma reached {p : ℕ × ℕ} (h : p ∈ H₀ (k.machine hm h0)) :
    ∀ c, k.Rep c p → ∃ T, ReflTransGen (Next δ) c (q₀, T) := by
  have zero (q : Q) (h : k.st q = 0) : False := k.ne default q (k.blank.trans h.symm)
  induction h using ReflTransGen.head_induction_on with
  | refl =>
    rintro c (h | h) <;> simp only [Prod.mk.injEq] at h
    · exact (zero c.1 (by omega)).elim
    · exact (zero c.1 (by omega)).elim
  | @head p p' hs _ ih =>
    rintro ⟨q, T⟩ hp
    by_cases hq : q = q₀
    · subst hq; exact ⟨T, .refl⟩
    rcases hδ : δ q T.head with _ | ⟨a, D, q'⟩
    · -- without an instruction there is no quadruple
      exfalso
      have none {x y : ℕ} {b : ℕ × Bool} (h : (x, y, b) ∈ (k.machine hm h0).quads)
          (hxy : (x = k.st q ∧ y = k.sym T.head) ∨ (x = k.sym T.head ∧ y = k.st q)) : False := by
        rw [mem_quads] at h
        generalize hz : ((x, y, b) : Quad) = z at h
        cases h with
        | @first r s _ _ _ h =>
          simp only [Prod.mk.injEq] at hz
          rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · obtain rfl := k.st_inj (h1.symm.trans hz.1)
            obtain e := k.sym_inj (h2.symm.trans hz.2.1)
            rw [e, h] at hδ; simp at hδ
          · exact k.ne _ _ (h1.symm.trans hz.1)
        | @second r s _ _ _ h =>
          simp only [Prod.mk.injEq] at hz
          rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact k.ne _ _ (hz.1.symm.trans h1)
          · obtain rfl := k.st_inj (h2.symm.trans hz.2.1)
            obtain e := k.sym_inj (h1.symm.trans hz.1)
            rw [e, h] at hδ; simp at hδ
        | endFirst =>
          simp only [Prod.mk.injEq] at hz
          rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hq (k.st_inj (h1.symm.trans hz.1))
          · exact k.ne _ _ (h1.symm.trans hz.1)
        | endSecond =>
          simp only [Prod.mk.injEq] at hz
          rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact zero _ (h1.symm.trans hz.1)
          · exact hq (k.st_inj (h2.symm.trans hz.2.1))
      have low {u v a b x y : ℕ} {e : ℕ × Bool} (h : (a, b, e) ∈ (k.machine hm h0).quads)
          (hx : x < m) (hy : y < m) {u' v' : ℕ}
          (e1 : (u * (k.machine hm h0).m + a, v * (k.machine hm h0).m + b) =
            (u' * m + x, v' * m + y)) : a = x ∧ b = y := by
        obtain ⟨ha, hb, -⟩ := (k.machine hm h0).bound _ h
        simp only [Prod.mk.injEq] at e1
        exact ⟨(digits (m := m) ha hx e1.1).2, (digits (m := m) hb hy e1.2).2⟩
      generalize hx : p = x at hs
      rcases hs with ⟨u, v, h⟩ | ⟨u, v, h⟩ <;> rcases hp with e | e
      · exact none h (Or.inl (low h (k.st_lt _) (k.sym_lt _) (hx.symm.trans e)))
      · exact none h (Or.inr (low h (k.sym_lt _) (k.st_lt _) (hx.symm.trans e)))
      · exact none h (Or.inl (low h (k.st_lt _) (k.sym_lt _) (hx.symm.trans e)))
      · exact none h (Or.inr (low h (k.sym_lt _) (k.st_lt _) (hx.symm.trans e)))
    · -- otherwise the pair belongs to the next configuration
      have hn : Next δ (q, T) (q', (T.write a).move D) := ⟨a, D, q', hδ, rfl⟩
      obtain ⟨p'', hs', hp'⟩ := k.step hm h0 hn hp
      obtain rfl := deterministic _ hs hs'
      obtain ⟨T', hT⟩ := ih _ hp'
      exact ⟨T', .head hn hT⟩
end Coding

/-- grp.undecidable.modular-halting.proof. There is a modular machine that stops at `(0, 0)` such
that the set `H₀(M)` is not decidable. -/
theorem modularHalting : ∃ M : Machine, StopsAtZero M ∧ ¬ ComputablePred fun p => p ∈ H₀ M := by
  obtain ⟨Γ, Q, _, _, _, δ, q₀, q₁, w, -, h0, clean, hw, undecidable⟩ := CleanTape.exists_machine
  obtain ⟨m, hm, ⟨k⟩⟩ := exists_coding (Γ := Γ) q₀
  refine ⟨k.machine hm h0, k.stops hm h0, fun h => undecidable ?_⟩
  -- the pair for the initial configuration can be computed from the input
  let p : ℕ → ℕ × ℕ := fun n => (k.st q₁, Nat.ofDigits m ((w n).map k.sym))
  have hp : Computable p := by
    have : Computable fun l : List ℕ => Nat.ofDigits m l := by
      have : Primrec fun l : List ℕ => l.foldr (fun a s => a + m * s) 0 :=
        Primrec.list_foldr Primrec.id (Primrec.const 0)
          (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
            (Primrec.nat_mul.comp (Primrec.const m) (Primrec.snd.comp Primrec.snd))).to₂
      refine this.to_comp.of_eq fun l => ?_
      induction l with
      | nil => rfl
      | cons a l ih => rw [Nat.ofDigits_cons, ← ih]; rfl
    exact (Computable.const _).pair (this.comp (hw k.sym))
  obtain ⟨d, hd⟩ := h
  refine ComputablePred.of_eq (p := fun n => p n ∈ H₀ (k.machine hm h0)) ⟨_, hd.comp hp⟩ fun n => ?_
  have hr : k.Rep (q₁, Tape.mk₁ (w n)) (p n) := by
    left
    refine Prod.ext ?_ ?_
    · change k.st q₁ = 0 * m + k.st q₁
      simp
    · exact k.num_split (ListBlank.mk (w n))
  constructor
  · exact fun h => k.reached hm h0 h _ hr
  · rintro ⟨T, hT⟩
    obtain rfl := clean n T hT
    exact k.reaches hm h0 hT _ hr

end Arche.Lessons.Undecidable.ModularHalting
