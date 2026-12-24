import Arche.Lessons.GraphMinors.Defs

/-! Auxiliary lemmas on the cycles of permutations, on components of pairs of permutations, and on
cycles written as lists. -/

open Equiv Equiv.Perm Relation
namespace Arche.Lessons.GraphMinors
variable {D : Type*} {E : Type*}

/-! ### Counting classes -/

lemma card_classes {T : Type*} (s : Setoid D) (f : D → T) (h : ∀ x y, s x y ↔ f x = f y) :
    Nat.card (Quotient s) = Nat.card (Set.range f) := by
  refine Nat.card_congr (Equiv.ofBijective
    (Quotient.lift (fun x => (⟨f x, x, rfl⟩ : Set.range f)) fun x y e => Subtype.ext ((h x y).1 e))
    ⟨?_, ?_⟩)
  · rintro ⟨x⟩ ⟨y⟩ e
    exact Quotient.sound ((h x y).2 (congrArg Subtype.val e))
  · rintro ⟨_, x, rfl⟩
    exact ⟨⟦x⟧, rfl⟩

lemma card_congr_classes {s : Setoid D} {t : Setoid E} (e : D ≃ E) (h : ∀ x y, s x y ↔ t (e x) (e y)) :
    Nat.card (Quotient s) = Nat.card (Quotient t) := Nat.card_congr (Quotient.congr e h)

/-- If two classes are joined, there is one class less. -/
lemma card_join [Finite D] {s t : Setoid D} {a b : D} (n : ¬ s a b)
    (h : ∀ x y, t x y ↔ s x y ∨ (s x a ∧ s y b) ∨ (s x b ∧ s y a)) :
    Nat.card (Quotient t) + 1 = Nat.card (Quotient s) := by
  classical
  have := Fintype.ofFinite D
  let c : D → D := fun x => (Quotient.mk s x).out
  have hc : ∀ x y, s x y ↔ c x = c y := by
    intro x y
    refine ⟨fun h => congrArg Quotient.out (Quotient.sound h), fun h => ?_⟩
    have := congrArg (Quotient.mk s) h
    simp only [c, Quotient.out_eq] at this
    exact Quotient.exact this
  have hj : ∀ x y, t x y ↔ Graphs.Genus.join c a b x = Graphs.Genus.join c a b y := by
    intro x y
    rw [h]
    simp only [hc, Graphs.Genus.join] at n ⊢
    split_ifs <;> grind
  have num : ∀ f : D → D, Nat.card (Set.range f) = Graphs.Genus.num f := by
    intro f
    rw [Graphs.Genus.num, ← Set.ncard_coe_finset, Nat.card_coe_set_eq]; simp
  rw [card_classes t _ hj, card_classes s c hc, num, num]
  exact Graphs.Genus.dropOne (fun e => n ((hc a b).2 e))

/-! ### Cycles -/

lemma cyc_eq_z [Fintype D] [DecidableEq D] (p : Perm D) : cyc p = Graphs.Genus.z p := by
  rw [cyc, card_classes _ (Graphs.Genus.rep p) (fun x y => (Graphs.Genus.same p x y).symm),
    Graphs.Genus.z, Graphs.Genus.num, ← Set.ncard_coe_finset, Nat.card_coe_set_eq]
  simp

lemma cyc_one [Finite D] : cyc (1 : Perm D) = Nat.card D := by
  classical
  have := Fintype.ofFinite D
  rw [cyc_eq_z, Graphs.Genus.oneCount, Nat.card_eq_fintype_card]

section swap
variable [Finite D] [DecidableEq D] {p : Perm D} {a b : D}

omit [Finite D] in
/-- After the exchange of the successors of `a` and `b`, two elements in one new cycle were in one
old cycle or in the cycles of `a` and `b`. -/
lemma same_swap {x y : D} (h : (swap a b * p).SameCycle x y) :
    p.SameCycle x y ∨ (p.SameCycle x a ∧ p.SameCycle y b) ∨ (p.SameCycle x b ∧ p.SameCycle y a) := by
  classical
  let c : D → D := Graphs.Genus.rep p
  have hc : ∀ x y, c x = c y ↔ p.SameCycle x y := Graphs.Genus.same p
  have hp : ∀ x, c (p x) = c x := fun x => (hc _ _).2 (SameCycle.refl p x).apply_left
  have inv : ∀ x, Graphs.Genus.join c a b ((swap a b * p) x) = Graphs.Genus.join c a b x := by
    intro x
    have := hp x
    simp only [Perm.mul_apply, Graphs.Genus.join, swap_apply_def]
    split_ifs <;> grind
  obtain ⟨i, rfl⟩ := h
  have all : ∀ i : ℤ, Graphs.Genus.join c a b (((swap a b * p) ^ i) x) =
      Graphs.Genus.join c a b x := by
    intro i
    induction i using Int.induction_on with
    | zero => simp
    | succ i ih => rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, inv, ih]
    | pred i ih =>
      rw [← ih, ← inv (((swap a b * p) ^ (-(i : ℤ) - 1)) x), ← Perm.mul_apply, ← zpow_one_add]
      congr 3; ring
  have := all i
  simp only [← hc]
  unfold Graphs.Genus.join at this
  split_ifs at this <;> grind

/-- Different cycles are joined. -/
lemma swap_join (n : ¬ p.SameCycle a b) :
    (swap a b * p).SameCycle a b ∧ cyc (swap a b * p) + 1 = cyc p ∧
    ∀ x y, (swap a b * p).SameCycle x y ↔ p.SameCycle x y ∨ (p.SameCycle x a ∧ p.SameCycle y b) ∨
      (p.SameCycle x b ∧ p.SameCycle y a) := by
  have := Fintype.ofFinite D
  -- the certificate of comb.graphs.genus multiplies from the other side
  have conj : ∀ p : Perm D, swap a b * p = p * swap (p⁻¹ a) (p⁻¹ b) := by
    intro p
    rw [Equiv.swap_apply_apply]; simp [mul_assoc]
  have count : ∀ p : Perm D, ¬ p.SameCycle a b → cyc (swap a b * p) + 1 = cyc p := by
    intro p n
    rw [cyc_eq_z, cyc_eq_z, conj]
    exact Graphs.Genus.merge p (by simpa using n)
  have ab : (swap a b * p).SameCycle a b := by
    by_contra n'
    have h1 := count p n
    have h2 := count _ n'
    rw [← mul_assoc, swap_mul_self, one_mul] at h2
    omega
  refine ⟨ab, count p n, fun x y => ⟨same_swap, ?_⟩⟩
  have step : ∀ x, (swap a b * p).SameCycle x (p x) := by
    intro x
    have h : (swap a b * p).SameCycle x (swap a b (p x)) := (SameCycle.refl _ x).apply_right
    rw [swap_apply_def] at h
    split_ifs at h with h1 h2
    · rw [h1]; exact h.trans ab.symm
    · rw [h2]; exact h.trans ab
    · exact h
  have sub : ∀ x y, p.SameCycle x y → (swap a b * p).SameCycle x y := by
    intro x y h
    obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction i with
    | zero => exact SameCycle.refl _ _
    | succ i ih => rw [pow_succ', Perm.mul_apply]; exact ih.trans (step _)
  rintro (h | ⟨h, k⟩ | ⟨h, k⟩)
  · exact sub _ _ h
  · exact ((sub _ _ h).trans ab).trans (sub _ _ k).symm
  · exact ((sub _ _ h).trans ab.symm).trans (sub _ _ k).symm

/-- A common cycle is divided. -/
lemma swap_split (ne : a ≠ b) (h : p.SameCycle a b) :
    ¬ (swap a b * p).SameCycle a b ∧ cyc (swap a b * p) = cyc p + 1 := by
  have n : ¬ (swap a b * p).SameCycle a b := by
    have := Fintype.ofFinite D
    have conj : swap a b * p = p * swap (p⁻¹ a) (p⁻¹ b) := by
      rw [Equiv.swap_apply_apply]; simp [mul_assoc]
    intro q
    rw [conj] at q
    have k := Graphs.Genus.splitArc p (a := p⁻¹ a) (b := p⁻¹ b) (by simpa using ne) (by simpa using h)
    apply k
    have e1 : (p * swap (p⁻¹ a) (p⁻¹ b)) (p⁻¹ a) = b := by simp
    have e2 : (p * swap (p⁻¹ a) (p⁻¹ b)) (p⁻¹ b) = a := by simp
    rw [← sameCycle_apply_left, ← sameCycle_apply_right, e1, e2]
    exact q.symm
  refine ⟨n, ?_⟩
  have := (swap_join n).2.1
  rw [← mul_assoc, swap_mul_self, one_mul] at this
  exact this.symm

/-- The dart `a` is taken out of its cycle and becomes a cycle of its own. The other elements stay
together as before. -/
lemma same_detach {x y : D} (hx : x ≠ a) (hy : y ≠ a) :
    (swap a (p a) * p).SameCycle x y ↔ p.SameCycle x y := by
  by_cases f : p a = a
  · rw [f, swap_self]; rfl
  have fix : (swap a (p a) * p) a = a := by simp
  have only : ∀ z, (swap a (p a) * p).SameCycle z a → z = a := by
    intro z h
    obtain ⟨i, h⟩ := h.symm
    rw [← h, zpow_apply_eq_self_of_apply_eq_self fix]
  have n := (swap_split (p := p) (a := a) (b := p a) (Ne.symm f) (SameCycle.refl _ _).apply_right).1
  have := (swap_join n).2.2 x y
  rw [← mul_assoc, swap_mul_self, one_mul] at this
  rw [this]
  refine ⟨Or.inl, ?_⟩
  rintro (h | ⟨h, _⟩ | ⟨_, h⟩)
  exacts [h, absurd (only _ h) hx, absurd (only _ h) hy]
end swap

/-! ### Components -/

/-- The components as classes of an equivalence relation. -/
def compSetoid (σ α : Perm D) : Setoid D := EqvGen.setoid fun a b => σ a = b ∨ α a = b

lemma comps_eq (σ α : Perm D) : comps σ α = Nat.card (Quotient (compSetoid σ α)) := by
  refine Nat.card_congr (Equiv.ofBijective
    (Quot.lift (fun x => Quotient.mk (compSetoid σ α) x) fun x y h => Quotient.sound (.rel _ _ h))
    ⟨?_, ?_⟩)
  · rintro ⟨x⟩ ⟨y⟩ e
    exact Quot.eqvGen_sound (Quotient.exact e)
  · rintro ⟨x⟩
    exact ⟨Quot.mk _ x, rfl⟩

namespace SameComp
variable {σ α : Perm D}
lemma refl (x : D) : SameComp σ α x x := EqvGen.refl x
lemma symm {x y : D} (h : SameComp σ α x y) : SameComp σ α y x := EqvGen.symm _ _ h
lemma trans {x y z : D} (h : SameComp σ α x y) (k : SameComp σ α y z) : SameComp σ α x z :=
  EqvGen.trans _ _ _ h k
lemma left (x : D) : SameComp σ α x (σ x) := .rel _ _ (Or.inl rfl)
lemma right (x : D) : SameComp σ α x (α x) := .rel _ _ (Or.inr rfl)

/-- A property that both permutations keep is a property of components. -/
lemma lift {r : D → D → Prop} (e : Equivalence r) (h1 : ∀ x, r x (σ x)) (h2 : ∀ x, r x (α x))
    {x y : D} (h : SameComp σ α x y) : r x y := by
  induction h with
  | rel x y h => rcases h with rfl | rfl; exacts [h1 x, h2 x]
  | refl x => exact e.refl x
  | symm _ _ _ ih => exact e.symm ih
  | trans _ _ _ _ _ i1 i2 => exact e.trans i1 i2

lemma of_cycle {x y : D} (h : σ.SameCycle x y) : SameComp σ α x y := by
  obtain ⟨i, rfl⟩ := h
  induction i using Int.induction_on with
  | zero => exact refl _
  | succ i ih => rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]; exact ih.trans (left _)
  | pred i ih =>
    refine ih.trans (symm ?_)
    have := left (σ := σ) (α := α) ((σ ^ (-(i : ℤ) - 1)) x)
    rwa [← Perm.mul_apply, ← zpow_one_add, show (1 : ℤ) + (-i - 1) = -i by ring] at this

lemma of_face {x y : D} (h : (σ * α).SameCycle x y) : SameComp σ α x y :=
  lift (σ := σ * α) (α := σ * α) ⟨refl, symm, trans⟩ (fun x => (right x).trans (left _))
    (fun x => (right x).trans (left _)) (of_cycle h)

section
variable [DecidableEq D] {a b : D}

lemma of_swap (h : SameComp σ α a b) {x y : D} (k : SameComp (swap a b * σ) α x y) :
    SameComp σ α x y := by
  refine lift ⟨refl, symm, trans⟩ (fun x => ?_) right k
  have l := left (σ := σ) (α := α) x
  rw [Perm.mul_apply, swap_apply_def]
  split_ifs with h1 h2
  · exact (h1 ▸ l).trans h
  · exact (h2 ▸ l).trans h.symm
  · exact l

lemma swap_swap : swap a b * (swap a b * σ) = σ := by
  rw [← mul_assoc, swap_mul_self, one_mul]

/-- If `a` and `b` are in one component before and after, the components stay. -/
lemma comps_same (h : SameComp σ α a b) (h' : SameComp (swap a b * σ) α a b) :
    comps (swap a b * σ) α = comps σ α := by
  rw [comps_eq, comps_eq]
  refine card_congr_classes (Equiv.refl D) fun x y => ⟨of_swap h, fun k => ?_⟩
  refine of_swap (σ := swap a b * σ) h' ?_
  rw [swap_swap]; exact k

/-- If `a` and `b` are in different components before and not after, there is one component less. -/
lemma comps_join [Finite D] (h : ¬ SameComp σ α a b) (h' : SameComp (swap a b * σ) α a b) :
    comps (swap a b * σ) α + 1 = comps σ α := by
  rw [comps_eq, comps_eq]
  refine card_join (s := compSetoid σ α) (t := compSetoid (swap a b * σ) α) (a := a) (b := b) h
    fun x y => ?_
  change SameComp (swap a b * σ) α x y ↔ SameComp σ α x y ∨ (SameComp σ α x a ∧ SameComp σ α y b) ∨
    (SameComp σ α x b ∧ SameComp σ α y a)
  have up : ∀ {x y}, SameComp σ α x y → SameComp (swap a b * σ) α x y := fun k =>
    of_swap (σ := swap a b * σ) h' (by rw [swap_swap]; exact k)
  constructor
  · intro k
    let r : D → D → Prop := fun x y => SameComp σ α x y ∨ (SameComp σ α x a ∧ SameComp σ α y b) ∨
      (SameComp σ α x b ∧ SameComp σ α y a)
    refine lift (r := r) ⟨fun x => Or.inl (refl x), ?_, ?_⟩ (fun x => ?_)
      (fun x => Or.inl (right x)) k
    · rintro x y (h | h | h)
      exacts [Or.inl h.symm, Or.inr (Or.inr h.symm), Or.inr (Or.inl h.symm)]
    · rintro x y z (h1 | h1 | h1) (h2 | h2 | h2)
      · exact Or.inl (h1.trans h2)
      · exact Or.inr (Or.inl ⟨h1.trans h2.1, h2.2⟩)
      · exact Or.inr (Or.inr ⟨h1.trans h2.1, h2.2⟩)
      · exact Or.inr (Or.inl ⟨h1.1, h2.symm.trans h1.2⟩)
      · exact absurd (h2.1.symm.trans h1.2) h
      · exact Or.inl (h1.1.trans h2.2.symm)
      · exact Or.inr (Or.inr ⟨h1.1, h2.symm.trans h1.2⟩)
      · exact Or.inl (h1.1.trans h2.2.symm)
      · exact absurd (h1.2.symm.trans h2.1) h
    · have l := left (σ := σ) (α := α) x
      change r x (swap a b (σ x))
      rw [swap_apply_def]
      split_ifs with h1 h2
      · exact Or.inr (Or.inl ⟨h1 ▸ l, refl _⟩)
      · exact Or.inr (Or.inr ⟨h2 ▸ l, refl _⟩)
      · exact Or.inl l
  · rintro (k | ⟨k, l⟩ | ⟨k, l⟩)
    · exact up k
    · exact ((up k).trans h').trans (up l).symm
    · exact ((up k).trans h'.symm).trans (up l).symm
end
end SameComp

/-! ### The inequality of comb.graphs.genus for all components together -/

lemma card_eq_two_cyc [Finite D] {α : Perm D} (sq : α * α = 1) (free : ∀ d, α d ≠ d) :
    Nat.card D = 2 * cyc α := by
  classical
  have := Fintype.ofFinite D
  rw [cyc_eq_z, Nat.card_eq_fintype_card]
  exact Graphs.Genus.pairs α (by rw [pow_two, sq]) free

/-- `V - E + F ≤ 2k`. The labels of the certificate of comb.graphs.genus, which collect all
components in one count, are constant on each component. -/
lemma euler_le [Finite D] {σ α : Perm D} (sq : α * α = 1) (free : ∀ d, α d ≠ d) :
    (cyc σ : ℤ) - cyc α + cyc (σ * α) ≤ 2 * comps σ α := by
  classical
  have := Fintype.ofFinite D
  obtain ⟨l, sl, pl, kl⟩ := Graphs.Genus.factor σ
  obtain ⟨m, sm, pm, km⟩ := Graphs.Genus.factor α
  obtain ⟨r, sr, pr, kr⟩ := Graphs.Genus.factor (σ * α)⁻¹
  have inv : cyc (σ * α)⁻¹ = cyc (σ * α) :=
    card_congr_classes (Equiv.refl D) fun x y => sameCycle_inv
  have s : Graphs.Genus.Swaps (l ++ m ++ r) := by
    intro t ht
    simp only [List.mem_append] at ht
    exact ht.elim (fun h => h.elim (sl t) (sm t)) (sr t)
  obtain ⟨c, g, h, eq⟩ := Graphs.Genus.scan _ s
  have cp : ∀ x, c (σ x) = c x := by
    rw [← pl]; exact Graphs.Genus.product fun t ht => h t (by simp [ht])
  have cq : ∀ x, c (α x) = c x := by
    rw [← pm]; exact Graphs.Genus.product fun t ht => h t (by simp [ht])
  have le : Graphs.Genus.num c ≤ comps σ α := by
    rw [comps, Graphs.Genus.num, ← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
    refine Nat.card_le_card_of_surjective (Quot.lift (fun x => ⟨c x, by simp⟩) ?_) ?_
    · rintro x y (rfl | rfl)
      exacts [Subtype.ext (cp x).symm, Subtype.ext (cq x).symm]
    · rintro ⟨_, hz⟩
      obtain ⟨x, _, rfl⟩ := by simpa using hz
      exact ⟨Quot.mk _ x, rfl⟩
  have e := card_eq_two_cyc sq free
  simp only [List.length_append, List.prod_append, pl, pm, pr, mul_inv_cancel,
    ← cyc_eq_z, cyc_one, inv, ← Nat.card_eq_fintype_card] at eq kl km kr
  omega

/-! ### Cycles as lists -/

/-- The list `l` runs once through a cycle of `p`. -/
def Cyc (p : Perm D) : List D → Prop
  | [] => False
  | a :: A => (a :: A).Nodup ∧ (a :: (A ++ [a])).IsChain fun x y => p x = y

namespace Cyc
variable {p q : Perm D} {a b : D} {A B l : List D}

lemma nodup (h : Cyc p l) : l.Nodup := by cases l with | nil => simp | cons => exact h.1
lemma ne_nil (h : Cyc p l) : l ≠ [] := by rintro rfl; exact h

lemma append_iff : Cyc p (a :: A ++ b :: B) ↔ (a :: A ++ b :: B).Nodup ∧
    (a :: (A ++ [b])).IsChain (fun x y => p x = y) ∧
    (b :: (B ++ [a])).IsChain (fun x y => p x = y) := by
  have e : a :: (A ++ b :: B ++ [a]) = (a :: A) ++ b :: (B ++ [a]) := by simp
  change (a :: (A ++ b :: B)).Nodup ∧ (a :: (A ++ b :: B ++ [a])).IsChain _ ↔ _
  rw [e, List.isChain_split]
  rfl

lemma rot (h : Cyc p (A ++ b :: B)) : Cyc p (b :: B ++ A) := by
  rcases A with _ | ⟨a, A⟩
  · simpa using h
  rw [append_iff] at h ⊢
  exact ⟨List.perm_append_comm.nodup_iff.1 h.1, h.2.2, h.2.1⟩

lemma closed (h : Cyc p l) {x : D} (hx : x ∈ l) : p x ∈ l := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hx
  have := h.rot
  have : p x ∈ B ++ A ++ [x] := by
    have c : (x :: (B ++ A ++ [x])).IsChain fun x y => p x = y := this.2
    rcases e : B ++ A ++ [x] with _ | ⟨y, C⟩
    · simp at e
    · rw [e] at c; simp [(List.isChain_cons_cons.1 c).1]
  simp at this ⊢; tauto

lemma mem_iff [Finite D] (h : Cyc p l) {x y : D} (hx : x ∈ l) : y ∈ l ↔ p.SameCycle x y := by
  constructor
  · intro hy
    have key : ∀ (A : List D) (a : D), (a :: A).IsChain (fun x y => p x = y) →
        ∀ y ∈ a :: A, p.SameCycle a y := by
      intro A
      induction A with
      | nil => intro a _ y hy; simp at hy; subst hy; exact SameCycle.refl _ _
      | cons c A ih =>
        intro a h y hy
        rw [List.isChain_cons_cons] at h
        rcases List.mem_cons.1 hy with rfl | hy
        · exact SameCycle.refl _ _
        · exact (h.1 ▸ (SameCycle.refl p a).apply_right).trans (ih c h.2 y hy)
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hx
    exact key _ x h.rot.2 y (by simp at hy ⊢; tauto)
  · intro s
    obtain ⟨i, rfl⟩ := s.exists_nat_pow_eq
    clear s
    induction i with
    | zero => simpa
    | succ i ih => rw [pow_succ', Perm.mul_apply]; exact h.closed ih

/-- Every element is the first one of such a list. -/
lemma exists_cons [Finite D] (p : Perm D) (x : D) : ∃ A, Cyc p (x :: A) := by
  have per : x ∈ Function.periodicPts p := by
    refine ⟨orderOf p, orderOf_pos p, ?_⟩
    change p^[orderOf p] x = x
    rw [← Perm.coe_pow, pow_orderOf_eq_one]; rfl
  have pos := Function.minimalPeriod_pos_of_mem_periodicPts per
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have e1 : x :: (List.range k).map (fun i => p^[i + 1] x) =
      (List.range (k + 1)).map (fun i => p^[i] x) := by
    rw [List.range_succ_eq_map]; simp [Function.comp_def]
  refine ⟨(List.range k).map fun i => p^[i + 1] x, ?_, ?_⟩
  · rw [e1]
    refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi j hj h
    refine Function.iterate_injOn_Iio_minimalPeriod (f := p) (x := x) ?_ ?_ h <;>
      simp only [List.mem_range, Set.mem_Iio] at * <;> omega
  · have per' : p^[k + 1] x = x := by
      have := Function.iterate_minimalPeriod (f := p) (x := x); rwa [hk] at this
    have e2 : x :: ((List.range k).map (fun i => p^[i + 1] x) ++ [x]) =
        (List.range (k + 2)).map (fun i => p^[i] x) := by
      rw [List.range_succ, List.map_append, ← e1]; simp only [List.map_cons, List.map_nil, per']
      rfl
    rw [e2, List.isChain_map]
    exact (List.isChain_range_succ _ _).2 fun m _ => (Function.iterate_succ_apply' p m x).symm

lemma congr (h : Cyc p l) (e : ∀ x ∈ l, q x = p x) : Cyc q l := by
  rcases l with _ | ⟨a, A⟩
  · exact h
  refine ⟨h.1, List.IsChain.imp_of_mem_imp (fun x y hx _ k => ?_) h.2⟩
  rw [e x (by simp at hx ⊢; tauto), k]

lemma map {p' : Perm E} {f : D → E} (inj : Function.Injective f) (h : ∀ x, p' (f x) = f (p x)) :
    Cyc p' (l.map f) ↔ Cyc p l := by
  rcases l with _ | ⟨a, A⟩
  · rfl
  change ((a :: A).map f).Nodup ∧ (f a :: (A.map f ++ [f a])).IsChain _ ↔ _
  have e : f a :: (A.map f ++ [f a]) = (a :: (A ++ [a])).map f := by simp
  rw [e, List.isChain_map, List.nodup_map_iff inj]
  simp only [h, inj.eq_iff]
  rfl

lemma next (h : Cyc p (a :: b :: l)) : p a = b := (List.isChain_cons_cons.1 h.2).1
lemma next_one (h : Cyc p [a]) : p a = a := by simpa using h.2

variable [DecidableEq D]

/-- A list that runs along `p` to `b` runs along `(a b) p` to `a`. -/
lemma run_swap : ∀ {A : List D} {x : D}, a ∉ A → b ∉ A →
    (x :: (A ++ [b])).IsChain (fun x y => p x = y) →
    (x :: (A ++ [a])).IsChain fun x y => (swap a b * p) x = y
  | [], x, _, _, h => by simp at h ⊢; simp [h]
  | c :: A, x, ha, hb, h => by
    simp only [List.mem_cons, not_or] at ha hb
    rw [List.cons_append, List.isChain_cons_cons] at h ⊢
    refine ⟨?_, run_swap ha.2 hb.2 h.2⟩
    rw [Perm.mul_apply, h.1, swap_apply_of_ne_of_ne (Ne.symm ha.1) (Ne.symm hb.1)]

/-- A cycle through `a` and `b` is divided. -/
lemma split (h : Cyc p (a :: A ++ b :: B)) :
    Cyc (swap a b * p) (a :: A) ∧ Cyc (swap a b * p) (b :: B) := by
  obtain ⟨n, c1, c2⟩ := append_iff.1 h
  obtain ⟨n1, n2, d⟩ := List.nodup_append.1 n
  refine ⟨⟨n1, run_swap (List.nodup_cons.1 n1).1 (fun h => d _ (List.mem_cons_of_mem _ h) b
    (List.mem_cons_self ..) rfl) c1⟩, n2, ?_⟩
  rw [swap_comm]
  exact run_swap (List.nodup_cons.1 n2).1 (fun h => d a (List.mem_cons_self ..) _
    (List.mem_cons_of_mem _ h) rfl) c2

/-- Two cycles are joined. -/
lemma join (h : Cyc p (a :: A)) (k : Cyc p (b :: B)) (d : (a :: A).Disjoint (b :: B)) :
    Cyc (swap a b * p) (a :: A ++ b :: B) := by
  have n1 : b ∉ A := fun h => d (List.mem_cons_of_mem _ h) (List.mem_cons_self ..)
  have n2 : a ∉ B := fun h => d (List.mem_cons_self ..) (List.mem_cons_of_mem _ h)
  have ha := (List.nodup_cons.1 h.1).1
  have hb := (List.nodup_cons.1 k.1).1
  refine append_iff.2 ⟨List.nodup_append.2 ⟨h.1, k.1, fun x hx y hy e => d hx (e ▸ hy)⟩, ?_,
    run_swap n2 hb k.2⟩
  rw [swap_comm]
  exact run_swap n1 ha h.2

/-- The other cycles stay. -/
lemma keep (h : Cyc p l) (ha : a ∉ l) (hb : b ∉ l) : Cyc (swap a b * p) l := by
  refine h.congr fun x hx => ?_
  have := h.closed hx
  rw [Perm.mul_apply, swap_apply_of_ne_of_ne] <;> rintro rfl <;> contradiction
end Cyc

end Arche.Lessons.GraphMinors
