import Arche.Lessons.GraphMinors.Surgery
import Arche.Lessons.GraphMinors.Shared

/-! Flat rotations on an arbitrary finite set of darts. They are the flat rotations of
comb.minors.planar up to a renaming of the darts, which makes it possible to add and to remove
darts. -/

open Equiv Equiv.Perm SimpleGraph Relation
namespace Arche.Lessons.GraphMinors
universe u v
variable {V : Type u} {D : Type*} {E : Type*}

/-- The cycles of `σ` are the vertices, and `t` names the vertex that a dart leaves. -/
def Rot {T : Type*} (σ : Perm D) (t : D → T) : Prop := ∀ x y, σ.SameCycle x y ↔ t x = t y

/-- A flat rotation of `G` whose darts are the elements of `D`. The dart `d` goes from `t d` to
`t (α d)`. -/
structure Draw (G : SimpleGraph V) (σ α : Perm D) (t : D → V) : Prop where
  flat : FlatPair σ α
  rot : Rot σ t
  simple : ∀ x y, t x = t y → t (α x) = t (α y) → x = y
  adj : ∀ a b, G.Adj a b ↔ ∃ d, t d = a ∧ t (α d) = b

lemma FlatPair.congr {σ α : Perm D} {σ' α' : Perm E} (h : FlatPair σ α) (e : D ≃ E)
    (hσ : ∀ x, σ' (e x) = e (σ x)) (hα : ∀ x, α' (e x) = e (α x)) : FlatPair σ' α' := by
  have cy : ∀ (p : Perm D) (p' : Perm E), (∀ x, p' (e x) = e (p x)) → cyc p = cyc p' := by
    intro p p' h
    have q : p' = (e.symm.trans p).trans e := by
      ext y; obtain ⟨x, rfl⟩ := e.surjective y; simp [h]
    refine card_congr_classes e fun x y => ?_
    have z : ∀ i : ℤ, (p' ^ i) (e x) = e ((p ^ i) x) := by
      have q' : p' = e.permCongr p := q
      intro i
      rw [q', ← Equiv.permCongrHom_coe, ← map_zpow]; simp
    change p.SameCycle x y ↔ p'.SameCycle (e x) (e y)
    exact exists_congr fun i => by rw [z, e.injective.eq_iff]
  have i : ∀ x, α (α x) = x := fun x => by rw [← Perm.mul_apply, h.1]; rfl
  refine ⟨?_, ?_, ?_⟩
  · ext y; obtain ⟨x, rfl⟩ := e.surjective y; simp [hα, i]
  · intro y; obtain ⟨x, rfl⟩ := e.surjective y; rw [hα]; exact e.injective.ne (h.2.1 x)
  · rw [← cy σ σ' hσ, ← cy α α' hα, ← cy (σ * α) (σ' * α') fun x => by simp [hα, hσ], h.2.2]
    congr 2
    exact Nat.card_congr (Quot.congr e fun x y => by simp [hα, hσ, e.injective.eq_iff])

instance [Finite V] (G : SimpleGraph V) : Finite G.Dart :=
  Finite.of_injective Dart.toProd Dart.toProd_injective

namespace Draw
variable {G : SimpleGraph V} {σ α : Perm D} {t : D → V}

lemma inv (h : Draw G σ α t) (x : D) : α (α x) = x := by rw [← Perm.mul_apply, h.flat.1]; rfl
lemma dart (h : Draw G σ α t) (x : D) : G.Adj (t x) (t (α x)) := (h.adj _ _).2 ⟨x, rfl, rfl⟩
/-- The dart that follows `x` in its face leaves the vertex to which `x` goes. -/
lemma tail_face (h : Draw G σ α t) (x : D) : t ((σ * α) x) = t (α x) :=
  (h.rot _ _).1 (SameCycle.refl _ _).apply_left
lemma tail_rot (h : Draw G σ α t) (x : D) : t (σ x) = t x :=
  (h.rot _ _).1 (SameCycle.refl _ _).apply_left

/-- The darts can be renamed as the pairs of neighbours. -/
lemma toDarts (h : Draw G σ α t) : ∃ (e : D ≃ G.Dart) (σ' : Perm G.Dart),
    Graphs.KFive.Rotation G σ' ∧ FlatPair σ' (Graphs.KFive.reversal G) ∧
    (∀ x, (e x).fst = t x ∧ (e x).snd = t (α x)) ∧
    ∀ l, Cyc (σ' * Graphs.KFive.reversal G) (l.map e) ↔ Cyc (σ * α) l := by
  let f : D → G.Dart := fun x => ⟨(t x, t (α x)), h.dart x⟩
  have bij : Function.Bijective f := by
    constructor
    · intro x y q
      have := congrArg Dart.toProd q
      simp only [f, Prod.mk.injEq] at this
      exact h.simple x y this.1 this.2
    · rintro ⟨⟨a, b⟩, e⟩
      obtain ⟨d, rfl, rfl⟩ := (h.adj a b).1 e
      exact ⟨d, rfl⟩
  let e : D ≃ G.Dart := Equiv.ofBijective f bij
  have hσ : ∀ x, (e.permCongr σ) (e x) = e (σ x) := by simp
  have hα : ∀ x, Graphs.KFive.reversal G (e x) = e (α x) := by
    intro x
    apply Dart.ext
    change (t (α x), t x) = (t (α x), t (α (α x)))
    rw [h.inv]
  refine ⟨e, e.permCongr σ, ?_, h.flat.congr e hσ hα, fun x => ⟨rfl, rfl⟩, fun l => ?_⟩
  · intro x y
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    change _ ↔ t x = t y
    rw [← h.rot x y]
    refine exists_congr fun i => ?_
    have z : ((e.permCongr σ) ^ i) (e x) = e ((σ ^ i) x) := by
      rw [← Equiv.permCongrHom_coe, ← map_zpow]; simp
    rw [z, e.injective.eq_iff]
  · exact Cyc.map e.injective fun x => by rw [Perm.mul_apply, hα, hσ]; rfl

lemma planar (h : Draw G σ α t) : Planar G := by
  obtain ⟨_, σ', r, f, _⟩ := h.toDarts
  exact ⟨σ', r, f⟩

/-- The rotation of comb.minors.planar in this form. -/
lemma ofRotation {σ : Perm G.Dart} (r : Graphs.KFive.Rotation G σ)
    (f : FlatPair σ (Graphs.KFive.reversal G)) :
    Draw G σ (Graphs.KFive.reversal G) (fun d => d.fst) :=
  ⟨f, r, fun x y h k => Dart.ext _ _ (Prod.ext h k),
    fun a b => ⟨fun e => ⟨⟨(a, b), e⟩, rfl, rfl⟩, by rintro ⟨d, rfl, rfl⟩; exact d.adj⟩⟩

/-- The vertices may be renamed. -/
lemma map {W : Type v} (h : Draw G σ α t) {f : V → W} (inj : Function.Injective f)
    {G' : SimpleGraph W} (hG : ∀ a b, G'.Adj a b ↔ ∃ x y, G.Adj x y ∧ f x = a ∧ f y = b) :
    Draw G' σ α (f ∘ t) := by
  refine ⟨h.flat, fun x y => ?_, fun x y q r => h.simple x y (inj q) (inj r), fun a b => ?_⟩
  · rw [h.rot]; exact inj.eq_iff.symm
  · rw [hG]
    constructor
    · rintro ⟨x, y, e, rfl, rfl⟩
      obtain ⟨d, rfl, rfl⟩ := (h.adj x y).1 e
      exact ⟨d, rfl, rfl⟩
    · rintro ⟨d, rfl, rfl⟩; exact ⟨_, _, h.dart d, rfl, rfl⟩

/-- Vertices without darts may be left out. -/
lemma comap {W : Type v} (h : Draw G σ α t) {f : W → V} (inj : Function.Injective f)
    {H : SimpleGraph W} (hG : ∀ a b, H.Adj a b ↔ G.Adj (f a) (f b)) (all : ∀ d, ∃ w, f w = t d) :
    ∃ t', Draw H σ α t' ∧ ∀ d, f (t' d) = t d := by
  choose t' ht using all
  refine ⟨t', ⟨h.flat, fun x y => ?_, fun x y q r => h.simple x y ?_ ?_, fun a b => ?_⟩, ht⟩
  · rw [h.rot, ← ht, ← ht, inj.eq_iff]
  · rw [← ht, ← ht, q]
  · rw [← ht, ← ht, r]
  · rw [hG, h.adj]
    simp only [← ht, inj.eq_iff]

/-- `G` without the edge of the dart `d`. -/
def erase (G : SimpleGraph V) (a b : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ s(x, y) ≠ s(a, b)
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma remove [Finite D] (h : Draw G σ α t) (d : D) :
    Draw (erase G (t d) (t (α d))) (Surgery.cut σ α d) (Surgery.rest h.flat.1 d)
      (fun x => t x.1) := by
  obtain ⟨f, s⟩ := Surgery.flat_cut h.flat d
  refine ⟨f, fun x y => (s x y).trans (h.rot _ _), fun x y q r => Subtype.ext (h.simple _ _ q r),
    fun a b => ⟨?_, ?_⟩⟩
  · rintro ⟨e, n⟩
    obtain ⟨c, rfl, rfl⟩ := (h.adj a b).1 e
    refine ⟨⟨c, ?_, ?_⟩, rfl, rfl⟩ <;> rintro rfl <;> apply n
    · rfl
    · rw [h.inv, Sym2.eq_swap]
  · rintro ⟨c, rfl, rfl⟩
    refine ⟨h.dart c.1, fun q => ?_⟩
    change s(t c.1, t (α c.1)) = _ at q
    rw [Sym2.eq_iff] at q
    rcases q with ⟨q, r⟩ | ⟨q, r⟩
    · exact c.2.1 (h.simple _ _ q r)
    · exact c.2.2 (h.simple _ _ q (by rw [h.inv]; exact r))
end Draw

/-! ### Two pairs of permutations side by side -/

section sum
variable [Finite D] [Finite E] {σ α : Perm D} {σ' α' : Perm E}

lemma card_sum (s : Setoid (D ⊕ E)) (s₁ : Setoid D) (s₂ : Setoid E)
    (h₁ : ∀ x y, s (.inl x) (.inl y) ↔ s₁ x y) (h₂ : ∀ x y, s (.inr x) (.inr y) ↔ s₂ x y)
    (h : ∀ x y, ¬ s (.inl x) (.inr y)) :
    Nat.card (Quotient s) = Nat.card (Quotient s₁) + Nat.card (Quotient s₂) := by
  let c : D ⊕ E → Quotient s := Quotient.mk s
  have hc : ∀ x y, s x y ↔ c x = c y := fun x y => Quotient.eq.symm
  rw [card_classes s c hc, card_classes s₁ (c ∘ .inl) fun x y => (h₁ x y).symm.trans (hc _ _),
    card_classes s₂ (c ∘ .inr) fun x y => (h₂ x y).symm.trans (hc _ _), Nat.card_coe_set_eq,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq, ← Set.ncard_union_eq _ (Set.toFinite _)
      (Set.toFinite _)]
  · congr 1
    ext z
    constructor
    · rintro ⟨x | x, rfl⟩
      exacts [Or.inl ⟨x, rfl⟩, Or.inr ⟨x, rfl⟩]
    · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩) <;> exact ⟨_, rfl⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, e⟩
    exact h x y ((hc _ _).2 e.symm)

omit [Finite D] [Finite E] in
lemma sum_cycle (p : Perm D) (q : Perm E) :
    (∀ x y, (Perm.sumCongr p q).SameCycle (.inl x) (.inl y) ↔ p.SameCycle x y) ∧
    (∀ x y, (Perm.sumCongr p q).SameCycle (.inr x) (.inr y) ↔ q.SameCycle x y) ∧
    ∀ x y, ¬ (Perm.sumCongr p q).SameCycle (.inl x) (.inr y) := by
  have z : ∀ i : ℤ, (Perm.sumCongr p q) ^ i = Perm.sumCongr (p ^ i) (q ^ i) := fun i =>
    (map_zpow (Perm.sumCongrHom D E) (p, q) i).symm
  refine ⟨fun x y => exists_congr fun i => ?_, fun x y => exists_congr fun i => ?_, ?_⟩
  · rw [z]; simp
  · rw [z]; simp
  · rintro x y ⟨i, h⟩
    rw [z] at h; simp at h

omit [Finite D] [Finite E] in
lemma sum_mul (p p' : Perm D) (q q' : Perm E) :
    Perm.sumCongr p q * Perm.sumCongr p' q' = Perm.sumCongr (p * p') (q * q') := by
  ext (x | x) <;> rfl

lemma FlatPair.sum (h : FlatPair σ α) (h' : FlatPair σ' α') :
    FlatPair (Perm.sumCongr σ σ') (Perm.sumCongr α α') := by
  have cy : ∀ (p : Perm D) (q : Perm E), cyc (Perm.sumCongr p q) = cyc p + cyc q := fun p q =>
    card_sum _ _ _ (sum_cycle p q).1 (sum_cycle p q).2.1 (sum_cycle p q).2.2
  have co : comps (Perm.sumCongr σ σ') (Perm.sumCongr α α') = comps σ α + comps σ' α' := by
    rw [comps_eq, comps_eq, comps_eq]
    let r : D ⊕ E → D ⊕ E → Prop
      | .inl x, .inl y => SameComp σ α x y
      | .inr x, .inr y => SameComp σ' α' x y
      | _, _ => False
    have er : Equivalence r := by
      refine ⟨?_, ?_, ?_⟩
      · rintro (x | x) <;> exact SameComp.refl _
      · rintro (x | x) (y | y) h
        exacts [SameComp.symm h, h.elim, h.elim, SameComp.symm h]
      · rintro (x | x) (y | y) (z | z) h k
        all_goals first | exact h.elim | exact k.elim | exact SameComp.trans h k
    have key : ∀ {x y}, SameComp (Perm.sumCongr σ σ') (Perm.sumCongr α α') x y → r x y := by
      refine fun h => SameComp.lift er ?_ ?_ h
      · rintro (x | x) <;> exact SameComp.left _
      · rintro (x | x) <;> exact SameComp.right _
    refine card_sum _ _ _ (fun x y => ⟨key, fun h => ?_⟩) (fun x y => ⟨key, fun h => ?_⟩)
      (fun x y => key)
    · exact SameComp.lift (r := fun x y => SameComp (Perm.sumCongr σ σ') (Perm.sumCongr α α')
        (.inl x) (.inl y)) ⟨fun _ => .refl _, .symm, .trans⟩ (fun x => .left (Sum.inl x))
        (fun x => .right (Sum.inl x)) h
    · exact SameComp.lift (r := fun x y => SameComp (Perm.sumCongr σ σ') (Perm.sumCongr α α')
        (.inr x) (.inr y)) ⟨fun _ => .refl _, .symm, .trans⟩ (fun x => .left (Sum.inr x))
        (fun x => .right (Sum.inr x)) h
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_mul, h.1, h'.1]; ext (x | x) <;> rfl
  · rintro (x | x) <;> simp [h.2.1, h'.2.1]
  · rw [sum_mul, cy, cy, cy, co]
    have := h.2.2; have := h'.2.2
    push_cast; omega
end sum

/-- The joining of two vertices, in the language of names of vertices. -/
lemma Rot.join [Finite D] [DecidableEq D] {T T' : Type*} {σ : Perm D} {t : D → T} (r : Rot σ t)
    {a b : D} (ne : t a ≠ t b) (t' : D → T')
    (h : ∀ x y, t' x = t' y ↔ t x = t y ∨ (t x = t a ∧ t y = t b) ∨ (t x = t b ∧ t y = t a)) :
    Rot (swap a b * σ) t' := by
  intro x y
  rw [(swap_join (fun h => ne ((r _ _).1 h))).2.2, h, r, r, r, r, r]

/-- One new edge with its two directions, which is a component of its own. -/
lemma flat_edge : FlatPair (1 : Perm Bool) (swap false true) := by
  have sq : swap false true * swap false true = (1 : Perm Bool) := swap_mul_self _ _
  have free : ∀ d, swap false true d ≠ d := by decide
  have e := card_eq_two_cyc sq free
  have o := cyc_one (D := Bool)
  have le := euler_le (σ := 1) sq free
  have k : comps (1 : Perm Bool) (swap false true) ≤ 1 := by
    rw [comps]
    refine Finite.card_le_one_iff_subsingleton.2 ⟨?_⟩
    have q : ∀ x : Bool, (Quot.mk _ x : Quot fun a b : Bool =>
        (1 : Perm Bool) a = b ∨ swap false true a = b) = Quot.mk _ true := by
      intro x; cases x
      · exact Quot.sound (Or.inr (by decide))
      · rfl
    rintro ⟨x⟩ ⟨y⟩; exact (q x).trans (q y).symm
  refine ⟨sq, free, ?_⟩
  rw [one_mul] at le ⊢
  simp only [Nat.card_eq_fintype_card, Fintype.card_bool] at e o
  omega

end Arche.Lessons.GraphMinors
