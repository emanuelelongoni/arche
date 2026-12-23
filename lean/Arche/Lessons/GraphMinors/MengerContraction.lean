import Arche.Lessons.GraphMinors.Defs
import Arche.Lessons.GraphMinors.SharedB

/-! Menger's theorem by contraction of an edge. The statement is the one of the certificate
`Arche.Lessons.Matchings.Menger` (paths with their sets of inner vertices, packings, separating
sets); the proof is a different one and does not use that file. -/

namespace Arche.Lessons.GraphMinors.MengerContraction
open SimpleGraph SharedB
open scoped Classical
universe u
variable {V : Type u}

/-- `Z` separates `A` from `B`: it meets every path from `A` to `B`. -/
def Sep (G : SimpleGraph V) (A B Z : Set V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ¬ Joined G.Adj Zᶜ a b

/-- There are `k` disjoint paths from `A` to `B`: `k` disjoint sets of vertices, in each of which
one can go from `A` to `B`. -/
def Linked (G : SimpleGraph V) (A B : Set V) (k : ℕ) : Prop :=
  ∃ P : Fin k → Set V, (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
    ∀ i, ∃ a ∈ A, ∃ b ∈ B, Joined G.Adj (P i) a b

/-- The statement for two sets. -/
def TwoSets (G : SimpleGraph V) (A B : Set V) (k : ℕ) : Prop :=
  (∀ Z, Sep G A B Z → k ≤ Z.ncard) → Linked G A B k

lemma pick [Finite V] {S : Set V} {k : ℕ} (h : k ≤ S.ncard) :
    ∃ f : Fin k → V, Function.Injective f ∧ ∀ i, f i ∈ S := by
  have := Fintype.ofFinite S
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin k) (β := S) (by simpa using h)
  exact ⟨fun i => f i, fun i j e => f.injective (Subtype.ext e), fun i => (f i).2⟩

/-- Step 1. The statement for two sets holds if there are no edges. -/
lemma step1 [Finite V] {G : SimpleGraph V} (h0 : ∀ x y, ¬ G.Adj x y) (A B : Set V) (k : ℕ) :
    TwoSets G A B k := by
  intro h
  obtain ⟨f, hf, hm⟩ := pick (h (A ∩ B) fun a ha b hb hj => by
    have : b = a := hj.induct (P := (· = a)) rfl fun x y _ _ hxy _ => absurd hxy (h0 x y)
    exact hj.1 ⟨ha, this ▸ hb⟩)
  exact ⟨fun i => {f i}, fun i j hij => by simpa using fun e => hij (hf e),
    fun i => ⟨f i, (hm i).1, f i, (hm i).2, .refl rfl⟩⟩

section contraction
variable {G : SimpleGraph V} {x y : V} (hxy : G.Adj x y)

/-- The map from the vertices of `G` to those of `G/xy`; `x` plays the part of the new vertex. -/
noncomputable def pr (hxy : G.Adj x y) (v : V) : {v // v ≠ y} :=
  if h : v = y then ⟨x, hxy.ne⟩ else ⟨v, h⟩

lemma pr_y : pr hxy y = ⟨x, hxy.ne⟩ := by simp [pr]
lemma pr_ne {v : V} (h : v ≠ y) : pr hxy v = ⟨v, h⟩ := by simp [pr, h]

lemma pr_adj {a b : V} (h : G.Adj a b) (hne : pr hxy a ≠ pr hxy b) :
    (contract G x y).Adj (pr hxy a) (pr hxy b) := by
  refine ⟨hne, ?_⟩
  by_cases ha : a = y
  · subst ha
    have hb : b ≠ a := h.ne'
    rw [pr_y, pr_ne hxy hb]
    exact Or.inr (Or.inl ⟨rfl, h⟩)
  · by_cases hb : b = y
    · subst hb
      rw [pr_y, pr_ne hxy ha]
      exact Or.inr (Or.inr ⟨rfl, h⟩)
    · rw [pr_ne hxy ha, pr_ne hxy hb]; exact Or.inl h

lemma adj_lift {a b : {v // v ≠ y}} (h : (contract G x y).Adj a b) :
    ∃ c d, pr hxy c = a ∧ pr hxy d = b ∧ G.Adj c d := by
  rcases h.2 with h | ⟨h, k⟩ | ⟨h, k⟩
  · exact ⟨a, b, pr_ne hxy a.2, pr_ne hxy b.2, h⟩
  · exact ⟨y, b, by rw [pr_y]; exact Subtype.ext h.symm, pr_ne hxy b.2, k⟩
  · exact ⟨a, y, pr_ne hxy a.2, by rw [pr_y]; exact Subtype.ext h.symm, k⟩

/-- The new vertex can be opened to `x`, to `y` or to the edge `xy`. -/
lemma open_fibre {P : Set {v // v ≠ y}} {a b : V} (h : pr hxy a = pr hxy b) (ha : pr hxy a ∈ P) :
    Joined G.Adj (pr hxy ⁻¹' P) a b := by
  have hb : pr hxy b ∈ P := h ▸ ha
  by_cases h1 : a = y <;> by_cases h2 : b = y
  · subst h1; subst h2; exact .refl ha
  · subst h1
    rw [pr_y, pr_ne hxy h2] at h
    obtain rfl : x = b := congrArg Subtype.val h
    exact .single ha hxy.symm hb
  · subst h2
    rw [pr_y, pr_ne hxy h1] at h
    obtain rfl : a = x := congrArg Subtype.val h
    exact .single ha hxy hb
  · rw [pr_ne hxy h1, pr_ne hxy h2] at h
    obtain rfl : a = b := congrArg Subtype.val h
    exact .refl ha

lemma lift_path {P : Set {v // v ≠ y}} {a b : V}
    (h : Joined (contract G x y).Adj P (pr hxy a) (pr hxy b)) :
    Joined G.Adj (pr hxy ⁻¹' P) a b := by
  refine h.induct (P := fun c => ∀ b, pr hxy b = c → Joined G.Adj (pr hxy ⁻¹' P) a b) ?_ ?_ b rfl
  · intro b hb; exact open_fibre hxy hb.symm h.1
  · intro c d ih hc hcd hd b hb
    obtain ⟨c', d', rfl, rfl, k⟩ := adj_lift hxy hcd
    exact ((ih c' rfl).step k hd).trans (open_fibre hxy hb.symm hd)

/-- Every path in `G` becomes a walk in `G/xy`. -/
lemma push_path {Y : Set {v // v ≠ y}} {a b : V} (h : Joined G.Adj (pr hxy ⁻¹' Y)ᶜ a b) :
    Joined (contract G x y).Adj Yᶜ (pr hxy a) (pr hxy b) := by
  refine h.induct (P := fun c => Joined (contract G x y).Adj Yᶜ (pr hxy a) (pr hxy c))
    (.refl h.1) fun c d ih _ hcd hd => ?_
  by_cases he : pr hxy c = pr hxy d
  · rwa [← he]
  · exact ih.step (pr_adj hxy hcd he) hd

include hxy in
lemma fewer_edges [Finite V] : (contract G x y).edgeSet.ncard < G.edgeSet.ncard := by
  have hsub : (contract G x y).edgeSet ⊆ Sym2.map (pr hxy) '' (G.edgeSet \ {s(x, y)}) := by
    intro e he
    induction e with | _ a b =>
    obtain ⟨c, d, rfl, rfl, h⟩ := adj_lift hxy he
    refine ⟨s(c, d), ⟨h, fun hs => ?_⟩, rfl⟩
    have hx : pr hxy x = pr hxy y := by rw [pr_y, pr_ne hxy hxy.ne]
    apply (show (contract G x y).Adj _ _ from he).ne
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hs) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hx
    · exact hx.symm
  calc _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ _ := Set.ncard_image_le (Set.toFinite _)
    _ < _ := Set.ncard_sdiff_singleton_lt_of_mem (show s(x, y) ∈ G.edgeSet from hxy)

/-- Step 2. If the statement holds for `G/xy`, and every separating set has at least `k` elements,
but there are no `k` disjoint paths, then a set with exactly `k` elements that contains `x` and `y`
separates `A` from `B`. -/
lemma step2 [Finite V] {A B : Set V} {k : ℕ}
    (ih : TwoSets (contract G x y) (pr hxy '' A) (pr hxy '' B) k)
    (hk : ∀ Z, Sep G A B Z → k ≤ Z.ncard) (hn : ¬ Linked G A B k) :
    ∃ X, Sep G A B X ∧ X.ncard = k ∧ x ∈ X ∧ y ∈ X := by
  have h1 : ¬ Linked (contract G x y) (pr hxy '' A) (pr hxy '' B) k := by
    rintro ⟨P, hd, hP⟩
    refine hn ⟨fun i => pr hxy ⁻¹' P i, fun i j hij => (hd i j hij).preimage _, fun i => ?_⟩
    obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, h⟩ := hP i
    exact ⟨a, ha, b, hb, lift_path hxy h⟩
  obtain ⟨Y, hY, hlt⟩ : ∃ Y, Sep (contract G x y) (pr hxy '' A) (pr hxy '' B) Y ∧ Y.ncard < k := by
    by_contra! h; exact h1 (ih h)
  -- `X` consists of the vertices that are mapped into `Y`
  have hX : Sep G A B (pr hxy ⁻¹' Y) := fun a ha b hb h =>
    hY _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ (push_path hxy h)
  have hval : (Subtype.val '' Y).ncard = Y.ncard :=
    Set.ncard_image_of_injective _ Subtype.val_injective
  have hve : (⟨x, hxy.ne⟩ : {v // v ≠ y}) ∈ Y := by
    by_contra hve
    have : pr hxy ⁻¹' Y ⊆ Subtype.val '' Y := by
      intro v hv
      have hvy : v ≠ y := by rintro rfl; exact hve (pr_y hxy ▸ hv)
      exact ⟨_, hv, by rw [pr_ne hxy hvy]⟩
    have := (hk _ hX).trans (Set.ncard_le_ncard this (Set.toFinite _))
    omega
  refine ⟨_, hX, le_antisymm ?_ (hk _ hX), ?_, ?_⟩
  · have : pr hxy ⁻¹' Y ⊆ insert y (Subtype.val '' Y) := by
      intro v hv
      by_cases hvy : v = y
      · exact Or.inl hvy
      · exact Or.inr ⟨_, hv, by rw [pr_ne hxy hvy]⟩
    have h2 := Set.ncard_le_ncard this (Set.toFinite _)
    have h3 := Set.ncard_insert_le y (Subtype.val '' Y)
    omega
  · change pr hxy x ∈ Y; rwa [pr_ne hxy hxy.ne]
  · change pr hxy y ∈ Y; rwa [pr_y]

end contraction

/-- The part of a path up to its first vertex in `X`. -/
lemma to_first {G : SimpleGraph V} {S X : Set V} {a b : V} (h : Joined G.Adj S a b) :
    Joined G.Adj (S \ X) a b ∨
      ∃ x ∈ X, x ∈ S ∧ (x = a ∨ ∃ c, Joined G.Adj (S \ X) a c ∧ G.Adj c x) := by
  by_cases ha : a ∈ X
  · exact Or.inr ⟨a, ha, h.1, Or.inl rfl⟩
  refine h.induct (P := fun b => Joined G.Adj (S \ X) a b ∨
      ∃ x ∈ X, x ∈ S ∧ (x = a ∨ ∃ c, Joined G.Adj (S \ X) a c ∧ G.Adj c x))
    (Or.inl (.refl ⟨h.1, ha⟩)) ?_
  rintro c d (ih | ih) hc hcd hd
  · by_cases hdX : d ∈ X
    · exact Or.inr ⟨d, hdX, hd, Or.inr ⟨c, ih, hcd⟩⟩
    · exact Or.inl (ih.step hcd ⟨hd, hdX⟩)
  · exact Or.inr ih

/-- `k` disjoint paths from `A` to a set `X` with `k` elements: each element of `X` is the end of
exactly one of them, and before its end no path meets `X`. -/
lemma arms [Finite V] {G : SimpleGraph V} {A X : Set V} {k : ℕ} (hX : X.ncard = k)
    (h : Linked G A X k) : ∃ R : V → Set V,
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (R x) (R y)) ∧
      (∀ x ∈ X, ∃ a ∈ A, Joined G.Adj (R x) a x) ∧
      ∀ x ∈ X, ∀ u ∈ R x, u = x ∨ ∃ a ∈ A, Joined G.Adj Xᶜ a u := by
  obtain ⟨P, hd, hP⟩ := h
  have h1 : ∀ i, ∃ x ∈ X, x ∈ P i ∧ ∃ a ∈ A, a ∈ P i ∧
      (x = a ∨ ∃ c, Joined G.Adj (P i \ X) a c ∧ G.Adj c x) := by
    intro i
    obtain ⟨a, ha, b, hb, h⟩ := hP i
    rcases to_first (X := X) h with h' | ⟨x, h1, h2, h3⟩
    · exact absurd hb h'.right.2
    · exact ⟨x, h1, h2, a, ha, h.1, h3⟩
  choose f hfX hfP g hgA hgP hfg using h1
  have hinj : Function.Injective f := by
    intro i j e
    by_contra hij
    exact Set.disjoint_left.mp (hd i j hij) (hfP i) (e ▸ hfP j)
  have hsurj : ∀ x ∈ X, ∃ i, f i = x := by
    have : Set.range f = X := by
      refine Set.eq_of_subset_of_ncard_le (by rintro _ ⟨i, rfl⟩; exact hfX i) ?_ (Set.toFinite _)
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, hX]; simp
    intro x hx; rw [← this] at hx; exact hx
  let Q : Fin k → Set V := fun i => {u | u = f i ∨ Joined G.Adj (P i \ X) (g i) u}
  have hQ : ∀ i, Q i ⊆ P i := by
    rintro i u (rfl | h)
    · exact hfP i
    · exact h.right.1
  refine ⟨fun x => {u | ∃ i, f i = x ∧ u ∈ Q i}, ?_, ?_, ?_⟩
  · intro x _ y _ hne
    refine Set.disjoint_left.mpr ?_
    rintro u ⟨i, hi, hu⟩ ⟨j, hj, hu'⟩
    have hij : i ≠ j := by rintro rfl; exact hne (hi.symm.trans hj)
    exact Set.disjoint_left.mp (hd i j hij) (hQ i hu) (hQ j hu')
  · intro x hx
    obtain ⟨i, rfl⟩ := hsurj x hx
    refine ⟨g i, hgA i, ?_⟩
    have hf : f i ∈ {u | ∃ j, f j = f i ∧ u ∈ Q j} := ⟨i, rfl, Or.inl rfl⟩
    rcases hfg i with h | ⟨c, hc, hcx⟩
    · rw [← h]; exact .refl hf
    · refine Joined.step (b := c) ?_ hcx hf
      -- the vertices on the way to `c` are in `Q i`
      refine (hc.induct (P := fun z => Joined G.Adj (P i \ X) (g i) z ∧
        Joined G.Adj {u | ∃ j, f j = f i ∧ u ∈ Q j} (g i) z) ⟨.refl hc.1, .refl ?_⟩ ?_).2
      · exact ⟨i, rfl, Or.inr (.refl hc.1)⟩
      · intro z w ih _ hzw hw
        exact ⟨ih.1.step hzw hw, ih.2.step hzw ⟨i, rfl, Or.inr (ih.1.step hzw hw)⟩⟩
  · rintro x hx u ⟨i, rfl, rfl | h⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨g i, hgA i, h.mono (fun _ _ k => k) fun _ hz => hz.2⟩

/-- A set that separates `A` from `X` in `G - xy` separates `A` from `B` in `G`. -/
lemma sep_of_del {G : SimpleGraph V} {A B X Z : Set V} {x y : V} (hX : Sep G A B X) (hx : x ∈ X)
    (hy : y ∈ X) (hZ : Sep (G.deleteEdges {s(x, y)}) A X Z) : Sep G A B Z := by
  intro a ha b hb h
  have hstay : ∀ {c d}, G.Adj c d → c ∉ X → (G.deleteEdges {s(x, y)}).Adj c d := by
    intro c d hcd hc
    rw [deleteEdges_adj]
    refine ⟨hcd, fun e => hc ?_⟩
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp e) with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
  rcases to_first (X := X) h with h' | ⟨u, huX, huZ, h3⟩
  · exact hX a ha b hb (h'.mono (fun _ _ k => k) fun _ hz => hz.2)
  · rcases h3 with rfl | ⟨c, hc, hcu⟩
    · exact hZ _ ha _ huX (.refl huZ)
    · refine hZ a ha u huX (Joined.step (b := c) ?_ (hstay hcu hc.right.2) huZ)
      exact hc.induct (P := fun z => Joined (G.deleteEdges {s(x, y)}).Adj Zᶜ a z) (.refl hc.1.1)
        fun z w ih hz hzw hw => ih.step (hstay hzw hz.2) hw.1

lemma Sep.symm {G : SimpleGraph V} {A B X : Set V} (h : Sep G A B X) : Sep G B A X :=
  fun b hb a ha k => h a ha b hb (k.symm fun _ _ e => e.symm)

/-- Step 3. The statement for two sets holds. -/
theorem step3 (n : ℕ) : ∀ (V : Type u) [Finite V] (G : SimpleGraph V) (A B : Set V) (k : ℕ),
    G.edgeSet.ncard = n → TwoSets G A B k := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ G A B k hn
  by_cases h0 : ∀ x y, ¬ G.Adj x y
  · exact step1 h0 A B k
  push Not at h0
  obtain ⟨x, y, hxy⟩ := h0
  intro hk
  by_contra hL
  obtain ⟨X, hX, hXk, hx, hy⟩ := step2 hxy
    (ih _ (hn ▸ fewer_edges hxy) _ (contract G x y) _ _ k rfl) hk hL
  have hlt : (G.deleteEdges {s(x, y)}).edgeSet.ncard < n := by
    rw [edgeSet_deleteEdges, ← hn]
    exact Set.ncard_sdiff_singleton_lt_of_mem (show s(x, y) ∈ G.edgeSet from hxy)
  -- `k` disjoint paths from `A` to `X`, and `k` disjoint paths from `B` to `X`
  obtain ⟨R, hR1, hR2, hR3⟩ := arms hXk (ih _ hlt _ _ A X k rfl
    fun Z hZ => hk Z (sep_of_del hX hx hy hZ))
  obtain ⟨S, hS1, hS2, hS3⟩ := arms hXk (ih _ hlt _ _ B X k rfl
    fun Z hZ => hk Z (sep_of_del hX.symm hx hy hZ).symm)
  have hle : ∀ a b, (G.deleteEdges {s(x, y)}).Adj a b → G.Adj a b := fun _ _ h =>
    deleteEdges_le _ h
  -- a path of the first kind and one of the second kind meet only in `X`
  have hRS : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → Disjoint (R u) (S v) := by
    intro u hu v hv huv
    refine Set.disjoint_left.mpr fun w hw hw' => ?_
    rcases hR3 u hu w hw with rfl | ⟨a, ha, h1⟩ <;> rcases hS3 v hv w hw' with rfl | ⟨b, hb, h2⟩
    · exact huv rfl
    · exact h2.right hu
    · exact h1.right hv
    · exact hX a ha b hb ((h1.mono hle subset_rfl).trans
        ((h2.mono hle subset_rfl).symm fun _ _ e => e.symm))
  obtain ⟨f, hf, hfX⟩ := pick hXk.ge
  refine hL ⟨fun i => R (f i) ∪ S (f i), fun i j hij => ?_, fun i => ?_⟩
  · have hne : f i ≠ f j := fun e => hij (hf e)
    rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
    exact ⟨⟨hR1 _ (hfX i) _ (hfX j) hne, hRS _ (hfX i) _ (hfX j) hne⟩,
      (hRS _ (hfX j) _ (hfX i) hne.symm).symm, hS1 _ (hfX i) _ (hfX j) hne⟩
  · obtain ⟨a, ha, h1⟩ := hR2 _ (hfX i)
    obtain ⟨b, hb, h2⟩ := hS2 _ (hfX i)
    exact ⟨a, ha, b, hb, (h1.mono hle Set.subset_union_left).trans
      ((h2.mono hle Set.subset_union_right).symm fun _ _ e => e.symm)⟩

/-! ### Two vertices instead of two sets

The definitions are those of the first certificate of Menger's theorem. -/

variable (G : SimpleGraph V) (s t : V)

/-- `p` with `x` added, if `x` is not the starting vertex. -/
noncomputable def add (s x : V) (p : Finset V) := if x = s then p else insert x p

/-- A simple path from `s` to a vertex, with its set of inner vertices. -/
inductive Path : V → Finset V → Prop
  | start : Path s ∅
  | next {x y p} : Path x p → G.Adj x y → x ≠ t → y ≠ s → y ∉ p → Path y (add s x p)

/-- `k` paths from `s` to `t` without common inner vertices, and the set of all these. -/
inductive Pack : ℕ → Finset V → Prop
  | nil : Pack 0 ∅
  | cons {k p u} : Path G s t t p → Pack k u → Disjoint p u → Pack (k + 1) (p ∪ u)

/-- `D` contains neither `s` nor `t`, and each path from `s` to `t` has an inner vertex in `D`. -/
def Separates (D : Finset V) : Prop :=
  s ∉ D ∧ t ∉ D ∧ ∀ p, Path G s t t p → ∃ v ∈ p, v ∈ D

variable {G s t}

/-- There are at most as many separate paths as vertices in a separating set. -/
lemma pack_le {k : ℕ} {u : Finset V} (h : Pack G s t k u) {D : Finset V}
    (hD : Separates G s t D) : k ≤ (D.filter (· ∈ u)).card := by
  induction h with
  | nil => simp
  | @cons k p u hp _ hd ih =>
    obtain ⟨v, hv, hvD⟩ := hD.2.2 p hp
    have h1 : 1 ≤ (D.filter (· ∈ p)).card :=
      Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvD, hv⟩⟩
    have h2 : D.filter (· ∈ p ∪ u) = D.filter (· ∈ p) ∪ D.filter (· ∈ u) := by
      ext; simp only [Finset.mem_filter, Finset.mem_union]; tauto
    rw [h2, Finset.card_union_of_disjoint]
    · omega
    · exact Finset.disjoint_left.mpr fun w h3 h4 => Finset.disjoint_left.mp hd
        (Finset.mem_filter.mp h3).2 (Finset.mem_filter.mp h4).2

/-- The inner vertices of a path from `s` lead from a neighbour of `s` to one of the end. -/
lemma inner {x : V} {p : Finset V} (h : Path G s t x p) :
    (x = s ∧ p = ∅) ∨ (x ≠ s ∧ (∀ v ∈ p, v ≠ s ∧ v ≠ t) ∧
      ((G.Adj s x ∧ p = ∅) ∨ ∃ a c, G.Adj s a ∧ G.Adj c x ∧ Joined G.Adj (p : Set V) a c)) := by
  induction h with
  | start => exact Or.inl ⟨rfl, rfl⟩
  | @next x y p _ hxy hxt hys _ ih =>
    refine Or.inr ⟨hys, ?_⟩
    rcases ih with ⟨rfl, rfl⟩ | ⟨hxs, hv, ih⟩
    · simp [add, hxy]
    · simp only [add, ite_eq_right hxs]
      refine ⟨fun v h => ?_, Or.inr ?_⟩
      · rcases Finset.mem_insert.mp h with rfl | h
        · exact ⟨hxs, hxt⟩
        · exact hv v h
      · rcases ih with ⟨h, rfl⟩ | ⟨a, c, ha, hc, h⟩
        · exact ⟨x, x, h, hxy, .refl (by simp)⟩
        · exact ⟨a, x, ha, hxy, (h.mono (fun _ _ k => k) (by simp)).step hc (by simp)⟩

lemma initial {x y : V} {p : Finset V} (h : Path G s t x p) (hy : y ∈ p) :
    ∃ q ⊆ p, Path G s t y q := by
  induction h with
  | start => simp at hy
  | @next x z p h _ _ _ _ ih =>
    have hsub : p ⊆ add s x p := by unfold add; split_ifs; exacts [subset_rfl, by simp]
    by_cases hyx : y = x
    · exact ⟨p, hsub, hyx ▸ h⟩
    · obtain ⟨q, hq, k⟩ := ih (by unfold add at hy; split_ifs at hy <;> simp_all)
      exact ⟨q, hq.trans hsub, k⟩

/-- Add `s` and `t` at the ends of a path from a neighbour of `s` to a neighbour of `t`. -/
lemma add_ends (hst : s ≠ t) {S : Set V} (hs : s ∉ S) (ht : t ∉ S) {a b : V} (ha : G.Adj s a)
    (hb : G.Adj b t) (h : Joined G.Adj S a b) : ∃ p : Finset V, (p : Set V) ⊆ S ∧ Path G s t t p := by
  have hsub : ∀ {x : V} {p : Finset V}, x ∈ S → (p : Set V) ⊆ S → ((add s x p : Finset V) : Set V) ⊆ S := by
    intro x p hx hp
    unfold add; split_ifs
    · exact hp
    · rw [Finset.coe_insert]; exact Set.insert_subset hx hp
  have key : ∃ p : Finset V, (p : Set V) ⊆ S ∧ Path G s t b p := by
    refine h.induct (P := fun b => ∃ p : Finset V, (p : Set V) ⊆ S ∧ Path G s t b p) ?_ ?_
    · refine ⟨add s s ∅, by simp [add], .next .start ha hst ?_ (by simp)⟩
      rintro rfl; exact hs h.1
    · rintro x y ⟨p, hp, k⟩ hx hxy hy
      by_cases hyp : y ∈ p
      · obtain ⟨q, hq, k'⟩ := initial k hyp
        exact ⟨q, (Finset.coe_subset.mpr hq).trans hp, k'⟩
      · exact ⟨_, hsub hx hp, .next k hxy (fun e => ht (e ▸ hx)) (fun e => hs (e ▸ hy)) hyp⟩
  obtain ⟨p, hp, k⟩ := key
  exact ⟨_, hsub h.right hp, .next k hb (fun e => ht (e ▸ h.right)) hst.symm fun e => ht (hp e)⟩

lemma pack_of_family {k : ℕ} (P : Fin k → Finset V) (hd : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hP : ∀ i, Path G s t t (P i)) : ∃ u, Pack G s t k u ∧ ∀ v ∈ u, ∃ i, v ∈ P i := by
  induction k with
  | zero => exact ⟨∅, .nil, by simp⟩
  | succ k ih =>
    obtain ⟨u, hu, hm⟩ := ih (fun i => P i.succ) (fun i j h => hd _ _ (by simpa using h))
      fun i => hP _
    refine ⟨_, .cons (hP 0) hu (Finset.disjoint_left.mpr fun v h1 h2 => ?_), fun v hv => ?_⟩
    · obtain ⟨i, hi⟩ := hm v h2
      exact Finset.disjoint_left.mp (hd 0 i.succ (Fin.succ_ne_zero i).symm) h1 hi
    · rcases Finset.mem_union.mp hv with h | h
      · exact ⟨0, h⟩
      · exact (hm v h).imp' _ fun _ h => h

/-- comb.order.menger.proof-by-contraction. Menger's theorem: for two different vertices without an
edge between them, the largest number of paths without common inner vertices is the least number of
vertices in a separating set. -/
theorem menger [Finite V] (G : SimpleGraph V) (s t : V) (ne : s ≠ t) (na : ¬ G.Adj s t) :
    ∃ k u D, Pack G s t k u ∧ Separates G s t D ∧ k = D.card ∧
      (∀ j v, Pack G s t j v → j ≤ k) ∧ ∀ T, Separates G s t T → D.card ≤ T.card := by
  have := Fintype.ofFinite V
  -- a path from `s` to `t` has inner vertices, and they lead from `A` to `B`
  have hin : ∀ p, Path G s t t p → (∀ v ∈ p, v ≠ s ∧ v ≠ t) ∧
      ∃ a c, G.Adj s a ∧ G.Adj c t ∧ Joined G.Adj (p : Set V) a c := by
    intro p hp
    rcases inner hp with ⟨h, -⟩ | ⟨-, h1, ⟨h2, -⟩ | h2⟩
    · exact absurd h.symm ne
    · exact absurd h2 na
    · exact ⟨h1, h2⟩
  -- a least separating set
  have hex : ∃ n, ∃ D, Separates G s t D ∧ D.card = n := by
    refine ⟨_, Finset.univ.filter (fun v => v ≠ s ∧ v ≠ t), ⟨by simp, by simp, fun p hp => ?_⟩, rfl⟩
    obtain ⟨h1, a, c, -, -, h⟩ := hin p hp
    exact ⟨a, h.1, by simpa using h1 a h.1⟩
  obtain ⟨D, hD, hDk⟩ := Nat.find_spec hex
  have hmin : ∀ T, Separates G s t T → D.card ≤ T.card := fun T hT =>
    hDk ▸ Nat.find_min' hex ⟨T, hT, rfl⟩
  -- remove `s` and `t`, and take their sets of neighbours
  let U : Set V := {v | v ≠ s ∧ v ≠ t}
  have hval : ∀ (P : Set U) (a b : U), Joined (G.induce U).Adj P a b →
      Joined G.Adj (Subtype.val '' P) a b := fun P a b h =>
    h.induct (P := fun b : U => Joined G.Adj (Subtype.val '' P) a b) (.refl ⟨a, h.1, rfl⟩)
      fun _ y ih _ hxy hy => ih.step hxy ⟨y, hy, rfl⟩
  have hsep : ∀ X : Set U, Sep (G.induce U) {v | G.Adj s v} {v | G.Adj v t} X →
      D.card ≤ X.ncard := by
    intro X hX
    have hc : (Finset.univ.filter (· ∈ Subtype.val '' X)).card = X.ncard := by
      rw [← Set.ncard_image_of_injective X Subtype.val_injective, ← Set.ncard_coe_finset]
      congr 1; ext; simp
    rw [← hc]
    refine hmin _ ⟨?_, ?_, fun p hp => ?_⟩
    · intro h
      obtain ⟨v, -, hv⟩ := (Finset.mem_filter.mp h).2
      exact v.2.1 hv
    · intro h
      obtain ⟨v, -, hv⟩ := (Finset.mem_filter.mp h).2
      exact v.2.2 hv
    · obtain ⟨h1, a, c, ha, hc, h⟩ := hin p hp
      by_contra! hno
      have hno' : ∀ v (hv : v ∈ p), (⟨v, h1 v hv⟩ : U) ∈ Xᶜ := fun v hv hX' =>
        hno v hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hX', rfl⟩)
      refine hX ⟨a, h1 a h.1⟩ ha ⟨c, h1 c h.right⟩ hc ?_
      have := h.induct (P := fun c => ∃ hc : c ∈ p,
          Joined (G.induce U).Adj Xᶜ ⟨a, h1 a h.1⟩ ⟨c, h1 c hc⟩)
        ⟨h.1, .refl (hno' a h.1)⟩ (fun x y ⟨hx, ih⟩ _ hxy hy => ⟨hy, ih.step hxy (hno' y hy)⟩)
      exact this.2
  obtain ⟨P, hd, hP⟩ := step3 _ U (G.induce U) {v | G.Adj s v} {v | G.Adj v t} D.card rfl hsep
  have h1 : ∀ i, ∃ p : Finset V, (p : Set V) ⊆ Subtype.val '' P i ∧ Path G s t t p := by
    intro i
    obtain ⟨a, ha, b, hb, h⟩ := hP i
    refine add_ends ne ?_ ?_ ha hb (hval _ _ _ h)
    · rintro ⟨v, -, hv⟩; exact v.2.1 hv
    · rintro ⟨v, -, hv⟩; exact v.2.2 hv
  choose p hp hpath using h1
  obtain ⟨u, hu, -⟩ := pack_of_family p (fun i j hij => by
    rw [← Finset.disjoint_coe]
    exact ((Set.disjoint_image_iff Subtype.val_injective).mpr (hd i j hij)).mono (hp i) (hp j)) hpath
  exact ⟨D.card, u, D, hu, hD, rfl,
    fun j v h => (pack_le h hD).trans (Finset.card_filter_le _ _), hmin⟩

end Arche.Lessons.GraphMinors.MengerContraction
