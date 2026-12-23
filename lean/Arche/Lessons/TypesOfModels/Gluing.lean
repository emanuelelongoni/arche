import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Tactic

/-! Countable dense orders with named points, cut at the names and put together again.
Used for `x.logic.types.three-models.solution`. -/

namespace Arche.Lessons.TypesOfModels.Gluing
universe u v w
variable {P : Type u} {Q : Type v} [LinearOrder P] [LinearOrder Q] {ι : Type w}

/-- `x` and `y` have the same position relative to the names. -/
def SamePos (c : ι → P) (d : ι → Q) (x : P) (y : Q) : Prop :=
  ∀ i, (c i < x ↔ d i < y) ∧ (x < c i ↔ y < d i)

/-- On both sides of a point without name there are points of the same position. -/
def Tame (c : ι → P) : Prop := ∀ x, (∀ i, c i ≠ x) →
  (∃ y < x, ∀ i, c i < x → c i < y) ∧ ∃ y > x, ∀ i, x < c i → y < c i

/-- The part of the order with a given position. -/
abbrev Part (c : ι → P) (j : ι → Prop × Prop) := {x : P // ∀ i, (c i < x ↔ (j i).1) ∧ (x < c i ↔ (j i).2)}

/-- A part without a name is a dense order without ends. -/
lemma part_dense [DenselyOrdered P] {c : ι → P} (h : Tame c) (j : ι → Prop × Prop)
    (no : ∀ x : Part c j, ∀ i, c i ≠ x) :
    DenselyOrdered (Part c j) ∧ NoMinOrder (Part c j) ∧ NoMaxOrder (Part c j) := by
  refine ⟨⟨fun x y l => ?_⟩,⟨fun x => ?_⟩,⟨fun x => ?_⟩⟩
  · obtain ⟨z,h1,h2⟩ := exists_between (Subtype.coe_lt_coe.mpr l)
    refine ⟨⟨z,fun i => ⟨⟨fun k => (y.property i).1.mp (k.trans h2),fun k =>
      ((x.property i).1.mpr k).trans h1⟩,⟨fun k => (x.property i).2.mp (h1.trans k),fun k =>
      h2.trans ((y.property i).2.mpr k)⟩⟩⟩,h1,h2⟩
  · obtain ⟨y,l,k⟩ := (h x (no x)).1
    refine ⟨⟨y,fun i => ⟨⟨fun m => (x.property i).1.mp (m.trans l),fun m =>
      k i ((x.property i).1.mpr m)⟩,⟨fun m => ?_,fun m => l.trans ((x.property i).2.mpr m)⟩⟩⟩,l⟩
    rcases lt_trichotomy (c i) x with o|o|o
    · exact absurd (k i o) m.not_gt
    · exact (no x i o).elim
    · exact (x.property i).2.mp o
  · obtain ⟨y,l,k⟩ := (h x (no x)).2
    refine ⟨⟨y,fun i => ⟨⟨fun m => ?_,fun m => ((x.property i).1.mpr m).trans l⟩,
      ⟨fun m => (x.property i).2.mp (lt_trans l m),fun m => k i ((x.property i).2.mpr m)⟩⟩⟩,l⟩
    rcases lt_trichotomy (c i) x with o|o|o
    · exact (x.property i).1.mp o
    · exact (no x i o).elim
    · exact absurd (k i o) m.not_gt

/-- The pieces of the two orders are isomorphic; put the isomorphisms together. -/
theorem glue [Countable P] [Countable Q] [DenselyOrdered P] [DenselyOrdered Q] {c : ι → P}
    {d : ι → Q} (hc : Tame c) (hd : Tame d) (fwd : ∀ x, ∃ y, SamePos c d x y)
    (back : ∀ y, ∃ x, SamePos c d x y) : ∃ e : P ≃o Q, ∀ i, e (c i) = d i := by
  classical
  have names (i) : SamePos c d (c i) (d i) := by
    obtain ⟨y,hy⟩ := fwd (c i)
    have : y = d i := le_antisymm (not_lt.mp fun l => lt_irrefl _ ((hy i).1.mpr l))
      (not_lt.mp fun l => lt_irrefl _ ((hy i).2.mpr l))
    exact this ▸ hy
  have pieces (j : ι → Prop × Prop) : Nonempty (Part c j ≃o Part d j) := by
    by_cases named : ∃ (x : Part c j) (i : ι), c i = x
    · -- a named point is alone in its part
      obtain ⟨⟨_,hx⟩,i,rfl⟩ := named
      have hy (k) : (d k < d i ↔ (j k).1) ∧ (d i < d k ↔ (j k).2) :=
        ⟨(names i k).1.symm.trans (hx k).1,(names i k).2.symm.trans (hx k).2⟩
      have one (z : Part c j) : z = ⟨c i,hx⟩ := Subtype.ext (le_antisymm
        (not_lt.mp fun l => lt_irrefl _ ((hx i).1.mpr ((z.property i).1.mp l)))
        (not_lt.mp fun l => lt_irrefl _ ((hx i).2.mpr ((z.property i).2.mp l))))
      have two (z : Part d j) : z = ⟨d i,hy⟩ := Subtype.ext (le_antisymm
        (not_lt.mp fun l => lt_irrefl _ ((hy i).1.mpr ((z.property i).1.mp l)))
        (not_lt.mp fun l => lt_irrefl _ ((hy i).2.mpr ((z.property i).2.mp l))))
      let : Unique (Part c j) := ⟨⟨⟨c i,hx⟩⟩,one⟩
      let : Unique (Part d j) := ⟨⟨⟨d i,hy⟩⟩,two⟩
      exact ⟨OrderIso.ofUnique _ _⟩
    · push Not at named
      have named' (y : Part d j) (i) : d i ≠ y := by
        intro h
        exact named ⟨c i,fun k => ⟨(names i k).1.trans (h ▸ (y.property k).1),
          (names i k).2.trans (h ▸ (y.property k).2)⟩⟩ i rfl
      obtain ⟨_,_,_⟩ := part_dense hc j named
      obtain ⟨_,_,_⟩ := part_dense hd j named'
      by_cases ne : Nonempty (Part c j)
      · have : Nonempty (Part d j) := by
          obtain ⟨x,hx⟩ := ne
          obtain ⟨y,hy⟩ := fwd x
          exact ⟨⟨y,fun i => ⟨(hy i).1.symm.trans (hx i).1,(hy i).2.symm.trans (hx i).2⟩⟩⟩
        exact Order.iso_of_countable_dense _ _
      · have : IsEmpty (Part c j) := not_nonempty_iff.mp ne
        have : IsEmpty (Part d j) := ⟨fun ⟨y,hy⟩ => by
          obtain ⟨x,hx⟩ := back y
          exact ne ⟨⟨x,fun i => ⟨(hx i).1.trans (hy i).1,(hx i).2.trans (hy i).2⟩⟩⟩⟩
        exact ⟨OrderIso.ofIsEmpty _ _⟩
  let φ (j : ι → Prop × Prop) : Part c j ≃o Part d j := (pieces j).some
  let pos (x : P) : ι → Prop × Prop := fun i => (c i < x,x < c i)
  let e (x : P) : Q := φ (pos x) ⟨x,fun i => ⟨Iff.rfl,Iff.rfl⟩⟩
  have he (x : P) : SamePos c d x (e x) := fun i =>
    ⟨((φ (pos x) ⟨x,_⟩).property i).1.symm,((φ (pos x) ⟨x,_⟩).property i).2.symm⟩
  have eval (j) (x : Part c j) : e x = φ j x := by
    obtain ⟨x,hx⟩ := x
    have : pos x = j := funext fun i => Prod.ext (propext (hx i).1) (propext (hx i).2)
    subst this; rfl
  have mono : StrictMono e := by
    intro x y l
    by_cases same : pos x = pos y
    · have hy (i) : (c i < y ↔ (pos x i).1) ∧ (y < c i ↔ (pos x i).2) := by
        rw [same]; exact ⟨Iff.rfl,Iff.rfl⟩
      have := (φ (pos x)).strictMono (show (⟨x,fun i => ⟨Iff.rfl,Iff.rfl⟩⟩ : Part c (pos x)) < ⟨y,hy⟩
        from l)
      rw [show e y = φ (pos x) ⟨y,hy⟩ from eval (pos x) ⟨y,hy⟩]
      exact this
    · -- different positions are ordered in the same way on both sides
      by_contra no
      have ge := not_lt.mp no
      apply same
      refine funext fun i => Prod.ext (propext ⟨fun h => h.trans l,fun h => ?_⟩)
        (propext ⟨fun h => ?_,fun h => l.trans h⟩)
      · exact (he x i).1.mpr (((he y i).1.mp h).trans_le ge)
      · exact (he y i).2.mpr (ge.trans_lt ((he x i).2.mp h))
  have onto : Function.Surjective e := by
    intro y
    obtain ⟨x,hx⟩ := back y
    let y' : Part d (pos x) := ⟨y,fun i => ⟨(hx i).1.symm,(hx i).2.symm⟩⟩
    refine ⟨((φ (pos x)).symm y').val,?_⟩
    rw [eval (pos x), OrderIso.apply_symm_apply]
  refine ⟨StrictMono.orderIsoOfSurjective e mono onto,fun i => ?_⟩
  change e (c i) = d i
  exact le_antisymm (not_lt.mp fun l => lt_irrefl _ ((he (c i) i).1.mpr l))
    (not_lt.mp fun l => lt_irrefl _ ((he (c i) i).2.mpr l))

section Finite
variable [DenselyOrdered P] [NoMinOrder P] [NoMaxOrder P]
variable [DenselyOrdered Q] [NoMinOrder Q] [NoMaxOrder Q] {κ : Type w} [Finite κ]

/-- Finitely many names leave room on both sides of each point. -/
lemma room (a : κ → P) (x : P) :
    (∃ y < x, ∀ i, a i < x → a i < y) ∧ ∃ y > x, ∀ i, x < a i → y < a i := by
  classical
  have := Fintype.ofFinite κ
  have : Nonempty P := ⟨x⟩
  constructor
  · obtain ⟨y,h1,h2⟩ := Order.exists_between_finsets ((Finset.univ.image a).filter (· < x)) {x}
      (by simp)
    exact ⟨y,h2 x (by simp),fun i h => h1 _ (by simp [h])⟩
  · obtain ⟨y,h1,h2⟩ := Order.exists_between_finsets {x} ((Finset.univ.image a).filter (x < ·))
      (by simp)
    exact ⟨y,h1 x (by simp),fun i h => h2 _ (by simp [h])⟩

omit [DenselyOrdered P] [NoMinOrder P] [NoMaxOrder P] in
/-- Each position relative to finitely many names occurs in the other order. -/
lemma place [Nonempty Q] {a : κ → P} {b : κ → Q} (h : ∀ i j, a i < a j ↔ b i < b j) (x : P) :
    ∃ y, SamePos a b x y := by
  classical
  have := Fintype.ofFinite κ
  by_cases named : ∃ i, a i = x
  · obtain ⟨i,rfl⟩ := named
    exact ⟨b i,fun j => ⟨h j i,h i j⟩⟩
  · push Not at named
    obtain ⟨y,h1,h2⟩ := Order.exists_between_finsets
      ((Finset.univ.filter fun i => a i < x).image b) ((Finset.univ.filter fun i => x < a i).image b)
      (by
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
        exact (h i j).mp (hi.trans hj))
    have low (i) (hi : a i < x) : b i < y := h1 _ (by simpa using ⟨i,hi,rfl⟩)
    have high (i) (hi : x < a i) : y < b i := h2 _ (by simpa using ⟨i,hi,rfl⟩)
    refine ⟨y,fun i => ⟨⟨low i,fun k => ?_⟩,⟨high i,fun k => ?_⟩⟩⟩
    · exact (lt_or_gt_of_ne (named i)).resolve_right fun o => lt_asymm k (high i o)
    · exact (lt_or_gt_of_ne (named i)).resolve_left fun o => lt_asymm k (low i o)

/-- Two countable orders with finitely many names in the same order are isomorphic. -/
theorem finite_names [Countable P] [Countable Q] [Nonempty P] [Nonempty Q] {a : κ → P} {b : κ → Q}
    (h : ∀ i j, a i < a j ↔ b i < b j) : ∃ e : P ≃o Q, ∀ i, e (a i) = b i :=
  glue (fun x _ => room a x) (fun x _ => room b x) (place h) fun y => by
    obtain ⟨x,hx⟩ := place (fun i j => (h i j).symm) y
    exact ⟨x,fun i => ⟨(hx i).1.symm,(hx i).2.symm⟩⟩
end Finite

section Sequence
/-! An increasing sequence of names, and finitely many further ones. -/
variable [DenselyOrdered P] [NoMinOrder P] [NoMaxOrder P]
variable [DenselyOrdered Q] [NoMinOrder Q] [NoMaxOrder Q] {κ : Type} [Finite κ]

/-- The elements above all members of the sequence. -/
def Above (c : ℕ → P) : Set P := {x | ∀ n, c n < x}

omit [DenselyOrdered P] [NoMinOrder P] [NoMaxOrder P] in
lemma index {c : ℕ → P} {x : P} (h : x ∉ Above c) : ∃ n, x ≤ c n := by
  simpa [Above] using h

/-- The names leave room, if each unnamed element above the sequence has a smaller one there. -/
lemma tame_sequence {c : ℕ → P} (hc : StrictMono c) (a : κ → P)
    (h : ∀ x ∈ Above c, (∀ j, a j ≠ x) → ∃ y ∈ Above c, y < x) : Tame (Sum.elim c a) := by
  intro x no
  -- the sequence alone, on both sides
  have low : ∃ y < x, ∀ n, c n < x → c n < y := by
    by_cases m : x ∈ Above c
    · obtain ⟨y,hy,l⟩ := h x m fun j => no (.inr j)
      exact ⟨y,l,fun n _ => hy n⟩
    · obtain ⟨n,hn⟩ := index m
      obtain ⟨y,l,k⟩ := (room (fun i : Fin n => c i) x).1
      exact ⟨y,l,fun i hi => k ⟨i,hc.lt_iff_lt.mp (hi.trans_le hn)⟩ hi⟩
  have high : ∃ y > x, ∀ n, x < c n → y < c n := by
    by_cases m : x ∈ Above c
    · obtain ⟨y,l⟩ := exists_gt x
      exact ⟨y,l,fun n hn => absurd (m n) hn.not_gt⟩
    · obtain ⟨n,hn⟩ := index m
      have hn := lt_of_le_of_ne hn (Ne.symm (no (.inl n)))
      obtain ⟨y,l,k⟩ := (room (fun i : Fin (n+1) => c i) x).2
      refine ⟨y,l,fun i hi => ?_⟩
      by_cases o : i < n + 1
      · exact k ⟨i,o⟩ hi
      · exact (k ⟨n,by omega⟩ hn).trans (hc (by omega : n < i))
  obtain ⟨⟨y,l,k⟩,⟨z,m,o⟩⟩ := room a x
  obtain ⟨y',l',k'⟩ := low
  obtain ⟨z',m',o'⟩ := high
  refine ⟨⟨max y y',max_lt l l',?_⟩,⟨min z z',lt_min m m',?_⟩⟩
  · rintro (n|j) hi
    · exact (k' n hi).trans_le (le_max_right _ _)
    · exact (k j hi).trans_le (le_max_left _ _)
  · rintro (n|j) hi
    · exact (min_le_right _ _).trans_lt (o' n hi)
    · exact (min_le_left _ _).trans_lt (o j hi)

omit [DenselyOrdered P] [NoMinOrder P] [NoMaxOrder P] in
/-- Each position relative to the names occurs in the other order, if the part above the sequence
is treated: there a further name is at most `x`, or the other order has a part without least
element. -/
lemma place_sequence [Nonempty Q] {c : ℕ → P} {d : ℕ → Q} (hc : StrictMono c) (hd : StrictMono d)
    {a : κ → P} {b : κ → Q}
    (h : ∀ i j, Sum.elim c a i < Sum.elim c a j ↔ Sum.elim d b i < Sum.elim d b j) (x : P)
    (up : x ∈ Above c → (∃ j, a j ∈ Above c ∧ a j ≤ x) ∨
      ((Above d).Nonempty ∧ ∀ y ∈ Above d, ∃ z ∈ Above d, z < y)) :
    ∃ y, SamePos (Sum.elim c a) (Sum.elim d b) x y := by
  classical
  have := Fintype.ofFinite κ
  have trans (j) (m : a j ∈ Above c) : b j ∈ Above d := fun n => (h (.inl n) (.inr j)).mp (m n)
  by_cases m : x ∈ Above c
  · rcases up m with ⟨j,hj,l⟩|⟨⟨t,ht⟩,down⟩
    · obtain ⟨y,hy⟩ := place (a := a) (b := b) (fun i j => h (.inr i) (.inr j)) x
      have ly : b j ≤ y := not_lt.mp fun k => absurd ((hy j).2.mpr k) l.not_gt
      refine ⟨y,?_⟩
      rintro (n|i)
      · have k := (trans j hj n).trans_le ly
        exact ⟨iff_of_true (m n) k,iff_of_false (m n).not_gt k.not_gt⟩
      · exact hy i
    · by_cases old : ∃ j, a j ∈ Above c ∧ a j ≤ x
      · obtain ⟨j,hj,l⟩ := old
        obtain ⟨y,hy⟩ := place (a := a) (b := b) (fun i j => h (.inr i) (.inr j)) x
        have ly : b j ≤ y := not_lt.mp fun k => absurd ((hy j).2.mpr k) l.not_gt
        refine ⟨y,?_⟩
        rintro (n|i)
        · have k := (trans j hj n).trans_le ly
          exact ⟨iff_of_true (m n) k,iff_of_false (m n).not_gt k.not_gt⟩
        · exact hy i
      · push Not at old
        -- below the least further name in the upper part
        have low (s : Finset κ) : ∃ y ∈ Above d, ∀ j ∈ s, a j ∈ Above c → y < b j := by
          induction s using Finset.induction_on with
          | empty => exact ⟨t,ht,by simp⟩
          | insert j s _ ih =>
            obtain ⟨y,hy,k⟩ := ih
            by_cases hj : a j ∈ Above c
            · have : min y (b j) ∈ Above d := fun n => lt_min (hy n) (trans j hj n)
              obtain ⟨z,hz,l⟩ := down _ this
              refine ⟨z,hz,fun i hi hu => ?_⟩
              rcases Finset.mem_insert.mp hi with rfl|hi
              · exact l.trans_le (min_le_right _ _)
              · exact (l.trans_le (min_le_left _ _)).trans (k i hi hu)
            · refine ⟨y,hy,fun i hi hu => ?_⟩
              rcases Finset.mem_insert.mp hi with rfl|hi
              · exact (hj hu).elim
              · exact k i hi hu
        obtain ⟨y,hy,k⟩ := low Finset.univ
        refine ⟨y,?_⟩
        rintro (n|i)
        · exact ⟨iff_of_true (m n) (hy n),iff_of_false (m n).not_gt (hy n).not_gt⟩
        · by_cases hi : a i ∈ Above c
          · have p := old i hi
            have q := k i (Finset.mem_univ _) hi
            exact ⟨iff_of_false p.not_gt q.not_gt,iff_of_true p q⟩
          · obtain ⟨n,hn⟩ := index hi
            have p := hn.trans_lt (m n)
            have q : b i < y := lt_of_le_of_lt
              (not_lt.mp fun l => absurd ((h (.inl n) (.inr i)).mpr l) hn.not_gt) (hy n)
            exact ⟨iff_of_true p q,iff_of_false p.not_gt q.not_gt⟩
  · -- finitely many names decide
    obtain ⟨n,hn⟩ := index m
    let r : Fin (n+1) ⊕ κ → ℕ ⊕ κ := Sum.map (fun i => i.val) id
    obtain ⟨y,hy⟩ := place (a := Sum.elim c a ∘ r) (b := Sum.elim d b ∘ r)
      (fun i j => h (r i) (r j)) x
    have yn : y ≤ d n := not_lt.mp fun l =>
      absurd ((hy (.inl ⟨n,n.lt_succ_self⟩)).1.mpr l) hn.not_gt
    refine ⟨y,?_⟩
    rintro (i|j)
    · by_cases o : i < n + 1
      · exact hy (.inl ⟨i,o⟩)
      · have p : x < c i := hn.trans_lt (hc (by omega))
        have q : y < d i := yn.trans_lt (hd (by omega))
        exact ⟨iff_of_false p.not_gt q.not_gt,iff_of_true p q⟩
    · exact hy (.inr j)

/-- Two countable orders with an increasing sequence and finitely many further names, in the same
order, are isomorphic, if the parts above the sequences are of the same kind: empty, or with a
named least element, or nonempty without least element. -/
theorem sequence_names [Countable P] [Countable Q] {c : ℕ → P} {d : ℕ → Q} (hc : StrictMono c)
    (hd : StrictMono d) {a : κ → P} {b : κ → Q}
    (h : ∀ i j, Sum.elim c a i < Sum.elim c a j ↔ Sum.elim d b i < Sum.elim d b j)
    (kind : (Above c = ∅ ∧ Above d = ∅) ∨ (∃ j, IsLeast (Above c) (a j) ∧ IsLeast (Above d) (b j)) ∨
      (((Above c).Nonempty ∧ ∀ y ∈ Above c, ∃ z ∈ Above c, z < y) ∧
        (Above d).Nonempty ∧ ∀ y ∈ Above d, ∃ z ∈ Above d, z < y)) :
    ∃ e : P ≃o Q, (∀ n, e (c n) = d n) ∧ ∀ j, e (a j) = b j := by
  have : Nonempty P := ⟨c 0⟩
  have : Nonempty Q := ⟨d 0⟩
  have flip {x : P} {y : Q} (h : SamePos (Sum.elim d b) (Sum.elim c a) y x) :
      SamePos (Sum.elim c a) (Sum.elim d b) x y := fun i => ⟨(h i).1.symm,(h i).2.symm⟩
  have h' i j := (h i j).symm
  suffices ∃ e : P ≃o Q, ∀ i, e (Sum.elim c a i) = Sum.elim d b i by
    obtain ⟨e,he⟩ := this
    exact ⟨e,fun n => he (.inl n),fun j => he (.inr j)⟩
  rcases kind with ⟨u,v⟩|⟨j,u,v⟩|⟨u,v⟩
  · exact glue (tame_sequence hc a (by simp [u])) (tame_sequence hd b (by simp [v]))
      (fun x => place_sequence hc hd h x (by simp [u]))
      fun y => (place_sequence hd hc h' y (by simp [v])).imp fun _ => flip
  · exact glue
      (tame_sequence hc a fun x hx no => ⟨a j,u.1,lt_of_le_of_ne (u.2 hx) (no j)⟩)
      (tame_sequence hd b fun x hx no => ⟨b j,v.1,lt_of_le_of_ne (v.2 hx) (no j)⟩)
      (fun x => place_sequence hc hd h x fun m => .inl ⟨j,u.1,u.2 m⟩)
      fun y => (place_sequence hd hc h' y fun m => .inl ⟨j,v.1,v.2 m⟩).imp fun _ => flip
  · exact glue (tame_sequence hc a fun x hx _ => u.2 x hx) (tame_sequence hd b fun x hx _ => v.2 x hx)
      (fun x => place_sequence hc hd h x fun _ => .inr v)
      fun y => (place_sequence hd hc h' y fun _ => .inr u).imp fun _ => flip
end Sequence
end Arche.Lessons.TypesOfModels.Gluing
