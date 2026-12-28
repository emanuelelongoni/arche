import Arche.Lessons.Next.N6Partners.Networks

/-!
Counting arrows into and out of a network of five people in two circles.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Partners.NetworksCount

open CategoryTheory Relation Networks

universe u

/-- The network consists of two circles, one of three people and one of two. -/
def ThreeTwo (X : Net.{u}) : Prop :=
  ∃ c d : C.obj X, c ≠ d ∧ (∀ e, e = c ∨ e = d) ∧
    Nat.card {x : X.people // X.circle x = c} = 3 ∧ Nat.card {x : X.people // X.circle x = d} = 2

/-- A list of the people: three in the one circle and two in the other. -/
theorem list_people {X : Net.{u}} (h : ThreeTwo X) :
    ∃ g : Fin 3 ⊕ Fin 2 ≃ X.people,
      (∀ i j, X.circle (g (.inl i)) = X.circle (g (.inl j))) ∧
      (∀ i j, X.circle (g (.inr i)) = X.circle (g (.inr j))) ∧
      ∀ i j, X.circle (g (.inl i)) ≠ X.circle (g (.inr j)) := by
  obtain ⟨c, d, ne, all, three, two⟩ := h
  have := Nat.finite_of_card_ne_zero (three.trans_ne (by decide))
  have := Nat.finite_of_card_ne_zero (two.trans_ne (by decide))
  let e := (Finite.equivFinOfCardEq three).symm
  let f := (Finite.equivFinOfCardEq two).symm
  let g : Fin 3 ⊕ Fin 2 → X.people := Sum.elim (fun i => (e i).1) (fun i => (f i).1)
  have bij : Function.Bijective g := by
    constructor
    · rintro (i | i) (j | j) h
      · exact congrArg _ (e.injective (Subtype.ext h))
      · exact absurd ((e i).2.symm.trans ((congrArg X.circle h).trans (f j).2)) ne
      · exact absurd ((e j).2.symm.trans ((congrArg X.circle h.symm).trans (f i).2)) ne
      · exact congrArg _ (f.injective (Subtype.ext h))
    · intro x
      rcases all (X.circle x) with h | h
      · exact ⟨.inl (e.symm ⟨x, h⟩), congrArg Subtype.val (e.apply_symm_apply ⟨x, h⟩)⟩
      · exact ⟨.inr (f.symm ⟨x, h⟩), congrArg Subtype.val (f.apply_symm_apply ⟨x, h⟩)⟩
  exact ⟨Equiv.ofBijective g bij, fun i j => (e i).2.trans (e j).2.symm,
    fun i j => (f i).2.trans (f j).2.symm,
    fun i j h => ne ((e i).2.symm.trans (h.trans (f j).2))⟩

theorem five_people {X : Net.{u}} (h : ThreeTwo X) : Nat.card X.people = 5 := by
  obtain ⟨g, _⟩ := list_people h
  rw [← Nat.card_congr g]
  simp

theorem two_circles {X : Net.{u}} (h : ThreeTwo X) : Nat.card (C.obj X) = 2 := by
  obtain ⟨c, d, ne, all, _⟩ := h
  exact Nat.card_eq_two_iff.2 ⟨c, d, ne, Set.eq_univ_iff_forall.2 all⟩

/-- Step 1. -/
theorem three_numbers {X : Net.{u}} (h : ThreeTwo X) (S : Type u) (hS : Nat.card S = 3) :
    Nat.card (X ⟶ D.obj S) = 3 ^ 2 ∧ Nat.card (X ⟶ K.obj S) = 3 ^ 5 ∧
      Nat.card (D.obj S ⟶ X) = 5 ^ 3 := by
  have circles := two_circles h
  have people := five_people h
  have := Nat.finite_of_card_ne_zero (circles.trans_ne (by decide))
  have := Nat.finite_of_card_ne_zero (people.trans_ne (by decide))
  have := Nat.finite_of_card_ne_zero (hS.trans_ne (by decide))
  refine ⟨?_, ?_, ?_⟩
  · rw [← Nat.card_congr (onCircles X S), Nat.card_congr TypeCat.homEquiv, Nat.card_fun, hS, circles]
  · rw [← Nat.card_congr (people_friends.homEquiv X S), Nat.card_congr TypeCat.homEquiv]
    change Nat.card (X.people → S) = _
    rw [Nat.card_fun, hS, people]
  · rw [Nat.card_congr (strangers_people.homEquiv S X), Nat.card_congr TypeCat.homEquiv]
    change Nat.card (S → X.people) = _
    rw [Nat.card_fun, hS, people]

/-- Step 2. An arrow from two friends is a pair of people who know each other. -/
theorem arrows_pairs (X : Net.{u}) (B : Type u) (hB : Nat.card B = 2) :
    Nat.card (K.obj B ⟶ X) = Nat.card {p : X.people × X.people // X.knows p.1 p.2} := by
  have := Nat.finite_of_card_ne_zero (hB.trans_ne (by decide))
  let e := (Finite.equivFinOfCardEq hB).symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun f => ⟨(f.toFun (e 0), f.toFun (e 1)), f.keeps trivial⟩) ⟨fun f f' h => ?_, ?_⟩)
  · have h := congrArg Subtype.val h
    refine hom_ext fun b => ?_
    obtain ⟨i, rfl⟩ := e.surjective b
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  · rintro ⟨⟨x, y⟩, k⟩
    have k : X.knows x y := k
    have table : ∀ i j : Fin 2, X.knows (![x, y] i) (![x, y] j) := by
      intro i j
      fin_cases i <;> fin_cases j
      exacts [X.refl x, k, X.symm k, X.refl y]
    refine ⟨⟨fun b => ![x, y] (e.symm b), fun _ => table _ _⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact congrArg ![x, y] (e.symm_apply_apply 0)
    · exact congrArg ![x, y] (e.symm_apply_apply 1)

/-- Nobody in a circle of several people is without a friend. -/
theorem friend_of_chain {X : Net.{u}} {x y : X.people} (h : ReflTransGen X.knows x y) :
    x ≠ y → ∃ z, z ≠ x ∧ X.knows x z := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact fun ne => absurd rfl ne
  | @head a c k _ ih =>
    intro ne
    by_cases e : c = a
    · subst e
      exact ih ne
    · exact ⟨c, e, k⟩

/-- Step 2. Five pairs with `x = y`, and two for each friendship; one friendship in the circle of
two, and two or three in the circle of three. -/
theorem eleven_or_thirteen {X : Net.{u}} (h : ThreeTwo X) :
    Nat.card {p : X.people × X.people // X.knows p.1 p.2} = 5 + 2 * 3 ∨
      Nat.card {p : X.people × X.people // X.knows p.1 p.2} = 5 + 2 * 4 := by
  classical
  obtain ⟨g, three, two, apart⟩ := list_people h
  let k : Fin 3 ⊕ Fin 2 → Fin 3 ⊕ Fin 2 → Prop := fun i j => X.knows (g i) (g j)
  have same : ∀ {i j}, k i j → X.circle (g i) = X.circle (g j) := fun h =>
    circle_eq.2 (.single h)
  have refl : ∀ i, k i i := fun i => X.refl _
  have symm : ∀ i j, k i j ↔ k j i := fun i j => ⟨X.symm, X.symm⟩
  have cross : ∀ i j, ¬ k (.inl i) (.inr j) := fun i j h => apart i j (same h)
  have cross' : ∀ i j, ¬ k (.inr i) (.inl j) := fun i j h => apart j i (same h).symm
  have friend : ∀ i j, i ≠ j → X.circle (g i) = X.circle (g j) → ∃ l, l ≠ i ∧ k i l := by
    intro i j ne e
    obtain ⟨z, hz, hk⟩ := friend_of_chain (circle_eq.1 e) (g.injective.ne ne)
    obtain ⟨l, rfl⟩ := g.surjective z
    exact ⟨l, fun e => hz (congrArg g e), hk⟩
  -- the friendships
  have f2 : k (.inr 0) (.inr 1) := by
    obtain ⟨l | l, ne, hl⟩ := friend (.inr 0) (.inr 1) (by simp) (two _ _)
    · exact absurd hl (cross' _ _)
    · fin_cases l
      exacts [absurd rfl ne, hl]
  have f3 : ∀ i j, i ≠ j → ∃ l, l ≠ i ∧ k (.inl i) (.inl l) := by
    intro i j ne
    obtain ⟨l | l, ne, hl⟩ := friend (.inl i) (.inl j) (by simpa using ne) (three _ _)
    · exact ⟨l, fun e => ne (congrArg _ e), hl⟩
    · exact absurd hl (cross _ _)
  have a0 : k (.inl 0) (.inl 1) ∨ k (.inl 0) (.inl 2) := by
    obtain ⟨l, ne, hl⟩ := f3 0 1 (by decide)
    fin_cases l
    exacts [absurd rfl ne, .inl hl, .inr hl]
  have a1 : k (.inl 0) (.inl 1) ∨ k (.inl 1) (.inl 2) := by
    obtain ⟨l, ne, hl⟩ := f3 1 0 (by decide)
    fin_cases l
    exacts [.inl ((symm _ _).1 hl), absurd rfl ne, .inr hl]
  have a2 : k (.inl 0) (.inl 2) ∨ k (.inl 1) (.inl 2) := by
    obtain ⟨l, ne, hl⟩ := f3 2 0 (by decide)
    fin_cases l
    exacts [.inl ((symm _ _).1 hl), .inr ((symm _ _).1 hl), absurd rfl ne]
  -- the pairs: five with equal entries, and two for each friendship
  have count : Nat.card {p : X.people × X.people // X.knows p.1 p.2} =
      5 + 2 * ((if k (.inl 0) (.inl 1) then 1 else 0) + (if k (.inl 0) (.inl 2) then 1 else 0) +
        (if k (.inl 1) (.inl 2) then 1 else 0) + 1) := by
    have move : {q : (Fin 3 ⊕ Fin 2) × (Fin 3 ⊕ Fin 2) // k q.1 q.2} ≃
        {p : X.people × X.people // X.knows p.1 p.2} :=
      (g.prodCongr g).subtypeEquiv fun _ => Iff.rfl
    rw [← Nat.card_congr move, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
      Fintype.sum_prod_type]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_two, refl, cross, cross', f2,
      (symm (.inr 0) (.inr 1)).1 f2, symm (.inl 1) (.inl 0), symm (.inl 2) (.inl 0),
      symm (.inl 2) (.inl 1), ite_true, ite_false]
    ring
  rw [count]
  clear count friend f3 symm same cross cross' refl f2 three two apart
  generalize k (.inl 0) (.inl 1) = r at a0 a1 ⊢
  generalize k (.inl 0) (.inl 2) = s at a0 a2 ⊢
  generalize k (.inl 1) (.inl 2) = t at a1 a2 ⊢
  by_cases hr : r <;> by_cases hs : s <;> by_cases ht : t <;> simp_all

/-! Both numbers occur. -/

inductive Five : Type u | a | b | c | d | e
  deriving DecidableEq, Fintype

/-- `true` for the circle `{a, b, c}` and `false` for the circle `{d, e}`. -/
def block : Five.{u} → Bool
  | .a | .b | .c => true
  | .d | .e => false

/-- Two circles `{a, b, c}` and `{d, e}`. If `full`, all in a circle know each other. Otherwise
`a` and `c` do not. -/
def sample (full : Bool) : Net.{u} where
  people := Five
  knows x y := block x = block y ∧ (full = true ∨ ¬ (x = .a ∧ y = .c) ∧ ¬ (x = .c ∧ y = .a))
  refl x := by cases x <;> simp
  symm {x y} h := ⟨h.1.symm, h.2.imp_right fun h => ⟨fun e => h.2 ⟨e.2, e.1⟩, fun e => h.1 ⟨e.2, e.1⟩⟩⟩

theorem sample_circle (full : Bool) (x y : Five.{u}) :
    (sample full).circle x = (sample full).circle y ↔ block x = block y := by
  constructor
  · intro h
    replace h := circle_eq.1 h
    induction h with
    | refl => rfl
    | tail _ k ih => exact ih.trans k.1
  · -- everybody knows `b` or `d`
    have hub : ∀ x : Five.{u}, (sample full).circle x =
        (sample full).circle (if block x = true then Five.b else Five.d) := by
      intro x
      refine circle_eq.2 (.single ?_)
      cases x <;> simp [sample, block]
    intro h
    rw [hub x, hub y, h]

theorem sample_three_two (full : Bool) : ThreeTwo (sample.{u} full) := by
  refine ⟨(sample full).circle Five.a, (sample full).circle Five.d, fun h => ?_, fun e => ?_, ?_, ?_⟩
  · exact Bool.noConfusion ((sample_circle full _ _).1 h)
  · obtain ⟨x, rfl⟩ : ∃ x, (sample full).circle x = e := Quotient.exists_rep e
    cases h : block x
    · exact .inr ((sample_circle full _ _).2 h)
    · exact .inl ((sample_circle full _ _).2 h)
  · refine (Nat.card_congr (Equiv.subtypeEquivRight fun x => sample_circle full x Five.a)).trans ?_
    rw [Nat.card_eq_fintype_card]
    decide
  · refine (Nat.card_congr (Equiv.subtypeEquivRight fun x => sample_circle full x Five.d)).trans ?_
    rw [Nat.card_eq_fintype_card]
    decide

theorem sample_pairs (full : Bool) :
    Nat.card {p : (sample.{u} full).people × (sample full).people // (sample full).knows p.1 p.2} =
      if full = true then 13 else 11 := by
  change Nat.card {p : Five.{u} × Five.{u} // block p.1 = block p.2 ∧
    (full = true ∨ ¬ (p.1 = .a ∧ p.2 = .c) ∧ ¬ (p.1 = .c ∧ p.2 = .a))} = _
  rw [Nat.card_eq_fintype_card]
  cases full <;> decide

/-- `x.cat.partners.count.solution`. (a) The numbers `9`, `243` and `125`. (b) The number of arrows
from two friends is `11` or `13`, and both occur, so it is not determined. (c) The circles of
strangers are the single people, `V` gives back the set, and friends form one circle, or none if
there is nobody. -/
theorem count :
    (∀ X : Net.{u}, ThreeTwo X → ∀ S : Type u, Nat.card S = 3 →
      Nat.card (X ⟶ D.obj S) = 9 ∧ Nat.card (X ⟶ K.obj S) = 243 ∧
        Nat.card (D.obj S ⟶ X) = 125) ∧
    (∀ B : Type u, Nat.card B = 2 →
      (∀ X : Net.{u}, ThreeTwo X →
        Nat.card (K.obj B ⟶ X) = 11 ∨ Nat.card (K.obj B ⟶ X) = 13) ∧
      (∃ X : Net.{u}, ThreeTwo X ∧ Nat.card (K.obj B ⟶ X) = 11) ∧
      ∃ X : Net.{u}, ThreeTwo X ∧ Nat.card (K.obj B ⟶ X) = 13) ∧
    ∀ S : Type u,
      Function.Bijective (fun s : S => ((D.obj S).circle s : C.obj (D.obj S))) ∧
      V.obj (D.obj S) = S ∧ V.obj (K.obj S) = S ∧
      (Nonempty S → Nat.card (C.obj (K.obj S)) = 1) ∧ (IsEmpty S → IsEmpty (C.obj (K.obj S))) := by
  refine ⟨fun X h S hS => three_numbers h S hS, fun B hB => ⟨fun X h => ?_, ?_, ?_⟩,
    fun S => ⟨⟨fun s t h => ?_, Quotient.exists_rep⟩, rfl, rfl, fun ⟨s⟩ => ?_, fun h => ⟨fun c => ?_⟩⟩⟩
  · rw [arrows_pairs X B hB]
    exact eleven_or_thirteen h
  · exact ⟨sample false, sample_three_two _, (arrows_pairs _ B hB).trans (sample_pairs false)⟩
  · exact ⟨sample true, sample_three_two _, (arrows_pairs _ B hB).trans (sample_pairs true)⟩
  · exact constant_on_chain (𝟙 (D.obj S)) (circle_eq.1 h)
  · have : Subsingleton (C.obj (K.obj S)) := ⟨friends_one_circle S⟩
    have : Nonempty (C.obj (K.obj S)) := ⟨(K.obj S).circle s⟩
    exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩
  · obtain ⟨s, _⟩ := Quotient.exists_rep c
    exact h.false s

end Arche.Lessons.Next.N6Partners.NetworksCount
