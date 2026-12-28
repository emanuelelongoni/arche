import Mathlib.Data.Set.Basic
import Mathlib.Tactic

/-!
# Zermelo's climb, and two sets with the same name

A subset `W` of `X` with a well-ordering is a pair of a set `W` and a strict order `r` on `X` that
relates only elements of `W`. So the equality of two pairs says: the same set with the same order.
Mathlib's ordinals and its well-ordering theorem are not used.
-/

namespace Arche.Lessons.Next.N8Choice.Climb

variable {X : Type*}

/-- `r` is a (strict) well-ordering of the subset `W`, and it relates only elements of `W`. -/
structure WellOrders (W : Set X) (r : X → X → Prop) : Prop where
  mem : ∀ x y, r x y → x ∈ W ∧ y ∈ W
  irrefl : ∀ x, ¬ r x x
  trans : ∀ x y z, r x y → r y z → r x z
  total : ∀ x ∈ W, ∀ y ∈ W, r x y ∨ x = y ∨ r y x
  least : ∀ S : Set X, S ⊆ W → S.Nonempty → ∃ m ∈ S, ∀ y ∈ S, m = y ∨ r m y

/-- The set `W_{<x}` of the elements that come before `x`. -/
def below (r : X → X → Prop) (x : X) : Set X := {y | r y x}

/-- A climb for the rule `f`: a well-ordered subset with `f (W_{<x}) = x` for each `x` in it. -/
structure IsClimb (f : Set X → X) (W : Set X) (r : X → X → Prop) : Prop
    extends WellOrders W r where
  step : ∀ x ∈ W, f (below r x) = x

/-- `(A, r)` is an initial part of `(B, s)`, with the same order: `A ⊆ B`, and for `x ∈ A` the
same elements come before `x` in both. -/
def InitialPart (A : Set X) (r : X → X → Prop) (B : Set X) (s : X → X → Prop) : Prop :=
  A ⊆ B ∧ ∀ x ∈ A, ∀ y, r y x ↔ s y x

/-- An initial part that is not everything is `A_{<a}`, with `a` the least element outside it. -/
theorem eq_below {A C : Set X} {r : X → X → Prop} (hA : WellOrders A r) (hCA : C ⊆ A)
    (hC : ∀ x ∈ C, ∀ y, r y x → y ∈ C) (hne : C ≠ A) : ∃ a ∈ A, C = below r a := by
  have hn : (A \ C).Nonempty := by
    by_contra h
    exact hne (hCA.antisymm (Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp h)))
  obtain ⟨a, ⟨haA, haC⟩, hmin⟩ := hA.least (A \ C) Set.sdiff_subset hn
  refine ⟨a, haA, Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · rcases hA.total x (hCA hx) a haA with h | h | h
    · exact h
    · exact absurd (h ▸ hx) haC
    · exact absurd (hC x hx a h) haC
  · by_contra hxC
    rcases hmin x ⟨(hA.mem _ _ hx).1, hxC⟩ with h | h
    · subst h; exact hA.irrefl _ hx
    · exact hA.irrefl _ (hA.trans _ _ _ h hx)

variable {f : Set X → X}

/-- The empty set is a climb. -/
theorem isClimb_empty : IsClimb f ∅ (fun _ _ => False) where
  mem _ _ h := h.elim
  irrefl _ h := h
  trans _ _ _ h _ := h
  total _ h := h.elim
  least _ hS hn := absurd (hn.mono hS) Set.not_nonempty_empty
  step _ h := h.elim

/-- The set `C` of Step 1: the points of `A ∩ B` with the same elements before them, on which the
two orders agree. -/
def common (A : Set X) (r : X → X → Prop) (B : Set X) (s : X → X → Prop) : Set X :=
  {x | x ∈ A ∧ x ∈ B ∧ below r x = below s x ∧
    ∀ u ∈ below r x, ∀ v ∈ below r x, (r u v ↔ s u v)}

/-- Step 1: `C` is an initial part of `A` and of `B`. -/
theorem common_down {A B : Set X} {r s : X → X → Prop} (hA : WellOrders A r)
    (hB : WellOrders B s) {x y : X} (hx : x ∈ common A r B s) (hy : r y x ∨ s y x) :
    y ∈ common A r B s := by
  obtain ⟨-, -, heq, hag⟩ := hx
  have hiff : ∀ z, r z x ↔ s z x := fun z => Set.ext_iff.mp heq z
  have hyr : r y x := hy.elim id (hiff y).mpr
  have hys : s y x := (hiff y).mp hyr
  refine ⟨(hA.mem _ _ hyr).1, (hB.mem _ _ hys).1, Set.ext fun u => ⟨fun hu => ?_, fun hu => ?_⟩, ?_⟩
  · exact (hag u (hA.trans _ _ _ hu hyr) y hyr).mp hu
  · exact (hag u ((hiff u).mpr (hB.trans _ _ _ hu hys)) y hyr).mpr hu
  · exact fun u hu v hv => hag u (hA.trans _ _ _ hu hyr) v (hA.trans _ _ _ hv hyr)

/-- Step 1: of two climbs one is an initial part of the other, with the same order. -/
theorem compare {A B : Set X} {r s : X → X → Prop} (hA : IsClimb f A r) (hB : IsClimb f B s) :
    InitialPart A r B s ∨ InitialPart B s A r := by
  have hiff : ∀ x ∈ common A r B s, ∀ y, r y x ↔ s y x :=
    fun x hx y => Set.ext_iff.mp hx.2.2.1 y
  by_cases h1 : common A r B s = A
  · left
    exact ⟨fun x hx => (h1.symm ▸ hx : x ∈ common A r B s).2.1, fun x hx => hiff x (h1.symm ▸ hx)⟩
  by_cases h2 : common A r B s = B
  · right
    exact ⟨fun x hx => (h2.symm ▸ hx : x ∈ common A r B s).1,
      fun x hx y => (hiff x (h2.symm ▸ hx) y).symm⟩
  exfalso
  obtain ⟨a, haA, hCa⟩ := eq_below hA.toWellOrders (C := common A r B s) (fun x hx => hx.1)
    (fun x hx y hy => common_down hA.toWellOrders hB.toWellOrders hx (Or.inl hy)) h1
  obtain ⟨b, hbB, hCb⟩ := eq_below hB.toWellOrders (C := common A r B s) (fun x hx => hx.2.1)
    (fun x hx y hy => common_down hA.toWellOrders hB.toWellOrders hx (Or.inr hy)) h2
  have hab : a = b := by
    rw [← hA.step a haA, ← hB.step b hbB, ← hCa, ← hCb]
  subst hab
  have haC : a ∈ common A r B s := by
    refine ⟨haA, hbB, hCa.symm.trans hCb, fun u _ v hv => ?_⟩
    have hvC : v ∈ common A r B s := by rw [hCa]; exact hv
    exact hiff v hvC u
  have : a ∈ below r a := hCa ▸ haC
  exact hA.irrefl a this

/-- The union of all climbs. -/
def top (f : Set X → X) : Set X := {x | ∃ A r, IsClimb f A r ∧ x ∈ A}

/-- The order of the union: `y` comes before `x` if it does so in some climb. -/
def topOrder (f : Set X → X) (y x : X) : Prop := ∃ A r, IsClimb f A r ∧ r y x

/-- The orders of the climbs agree, and what comes before an element of `A` lies in `A`. -/
theorem order_agree {A B : Set X} {r s : X → X → Prop} (hA : IsClimb f A r) (hB : IsClimb f B s)
    {x y : X} (hx : x ∈ A) (h : s y x) : r y x := by
  rcases compare hA hB with hi | hi
  · exact (hi.2 x hx y).mpr h
  · exact (hi.2 x (hB.mem _ _ h).2 y).mp h

/-- Step 2: every climb is an initial part of the union. -/
theorem initialPart_top {A : Set X} {r : X → X → Prop} (hA : IsClimb f A r) :
    InitialPart A r (top f) (topOrder f) :=
  ⟨fun _ hx => ⟨A, r, hA, hx⟩, fun _ hx _ =>
    ⟨fun h => ⟨A, r, hA, h⟩, fun ⟨_, _, hB, h⟩ => order_agree hA hB hx h⟩⟩

/-- Step 2: the union of all climbs is a climb. -/
theorem isClimb_top : IsClimb f (top f) (topOrder f) where
  mem := fun x y ⟨A, r, hA, h⟩ => ⟨⟨A, r, hA, (hA.mem _ _ h).1⟩, ⟨A, r, hA, (hA.mem _ _ h).2⟩⟩
  irrefl := fun x ⟨_, _, hA, h⟩ => hA.irrefl x h
  trans := by
    rintro x y z ⟨B, s, hB, hxy⟩ ⟨A, r, hA, hyz⟩
    exact ⟨A, r, hA, hA.trans _ _ _ (order_agree hA hB (hA.mem _ _ hyz).1 hxy) hyz⟩
  total := by
    rintro x ⟨A, r, hA, hx⟩ y ⟨B, s, hB, hy⟩
    have main : ∀ {D : Set X} {t : X → X → Prop}, IsClimb f D t → x ∈ D → y ∈ D →
        topOrder f x y ∨ x = y ∨ topOrder f y x := fun hD hxD hyD =>
      (hD.total x hxD y hyD).imp (fun h => ⟨_, _, hD, h⟩) (Or.imp_right fun h => ⟨_, _, hD, h⟩)
    rcases compare hA hB with hi | hi
    · exact main hB (hi.1 hx) hy
    · exact main hA hx (hi.1 hy)
  least := by
    rintro S hS ⟨s, hs⟩
    obtain ⟨A, r, hA, hsA⟩ := hS hs
    obtain ⟨m, ⟨hmS, hmA⟩, hm⟩ := hA.least (S ∩ A) Set.inter_subset_right ⟨s, hs, hsA⟩
    refine ⟨m, hmS, fun y hy => ?_⟩
    by_cases hyA : y ∈ A
    · exact (hm y ⟨hy, hyA⟩).imp_right fun h => ⟨A, r, hA, h⟩
    · -- `y` lies outside the initial part `A`, so it comes after `m`
      obtain ⟨B, t, hB, hyB⟩ := hS hy
      right
      rcases compare hA hB with hi | hi
      · rcases hB.total m (hi.1 hmA) y hyB with h | h | h
        · exact ⟨B, t, hB, h⟩
        · exact absurd (h ▸ hmA) hyA
        · exact absurd (hA.mem _ _ ((hi.2 m hmA y).mpr h)).1 hyA
      · exact absurd (hi.1 hyB) hyA
  step := by
    rintro x ⟨A, r, hA, hx⟩
    have : below (topOrder f) x = below r x :=
      Set.ext fun y => ((initialPart_top hA).2 x hx y).symm
    rw [this, hA.step x hx]

/-- Step 3: a climb `W` with `f W ∉ W` can be continued by one element, put behind all others. -/
theorem isClimb_extend {W : Set X} {r : X → X → Prop} (hW : IsClimb f W r) (hf : f W ∉ W) :
    IsClimb f (insert (f W) W) (fun y x => r y x ∨ (y ∈ W ∧ x = f W)) where
  mem := by
    rintro x y (h | ⟨hx, rfl⟩)
    · exact ⟨Or.inr (hW.mem _ _ h).1, Or.inr (hW.mem _ _ h).2⟩
    · exact ⟨Or.inr hx, Or.inl rfl⟩
  irrefl := by
    rintro x (h | ⟨hx, rfl⟩)
    · exact hW.irrefl x h
    · exact hf hx
  trans := by
    rintro x y z (h | ⟨hx, rfl⟩) (h' | ⟨hy, rfl⟩)
    · exact Or.inl (hW.trans _ _ _ h h')
    · exact Or.inr ⟨(hW.mem _ _ h).1, rfl⟩
    · exact absurd (hW.mem _ _ h').1 hf
    · exact absurd hy hf
  total := by
    rintro x (rfl | hx) y (rfl | hy)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨hy, rfl⟩))
    · exact Or.inl (Or.inr ⟨hx, rfl⟩)
    · exact (hW.total x hx y hy).imp Or.inl (Or.imp_right Or.inl)
  least := by
    intro S hS hn
    by_cases h : (S ∩ W).Nonempty
    · obtain ⟨m, ⟨hmS, hmW⟩, hm⟩ := hW.least (S ∩ W) Set.inter_subset_right h
      refine ⟨m, hmS, fun y hy => ?_⟩
      rcases hS hy with rfl | hyW
      · exact Or.inr (Or.inr ⟨hmW, rfl⟩)
      · exact (hm y ⟨hy, hyW⟩).imp_right Or.inl
    · have hall : ∀ y ∈ S, y = f W := fun y hy =>
        (hS hy).resolve_right fun hyW => h ⟨y, hy, hyW⟩
      obtain ⟨m, hm⟩ := hn
      exact ⟨m, hm, fun y hy => Or.inl ((hall m hm).trans (hall y hy).symm)⟩
  step := by
    rintro x (rfl | hx)
    · congr 1
      ext y
      exact ⟨fun h => h.elim (fun h => absurd (hW.mem _ _ h).2 hf) And.left,
        fun h => Or.inr ⟨h, rfl⟩⟩
    · have : below (fun y x => r y x ∨ (y ∈ W ∧ x = f W)) x = below r x := by
        ext y
        exact ⟨fun h => h.elim id fun h => absurd (h.2 ▸ hx) hf, Or.inl⟩
      rw [this, hW.step x hx]

/-- Step 3: the union satisfies (b). -/
theorem top_closed : f (top f) ∈ top f := by
  by_contra h
  exact h ((initialPart_top (isClimb_extend isClimb_top h)).1 (Or.inl rfl))

/-- Step 4: a climb `V` with `f V ∈ V` is the union of all climbs, with the same order. -/
theorem eq_top {V : Set X} {s : X → X → Prop} (hV : IsClimb f V s) (hb : f V ∈ V) :
    V = top f ∧ s = topOrder f := by
  have hi := initialPart_top hV
  have hset : V = top f := by
    by_contra hne
    obtain ⟨x, hx, hVx⟩ := eq_below isClimb_top.toWellOrders hi.1
      (fun x hx y hy => (hV.mem _ _ ((hi.2 x hx y).mpr hy)).1) hne
    have hfx : f V = x := by rw [hVx]; exact isClimb_top.step x hx
    rw [hfx, hVx] at hb
    exact isClimb_top.irrefl x hb
  refine ⟨hset, funext fun y => funext fun x => propext ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact (hi.2 x (hV.mem _ _ h).2 y).mp h
  · exact (hi.2 x (hset ▸ (isClimb_top.mem _ _ h).2) y).mpr h

/-- **set.choice.climb.proof**: there is exactly one subset `W` with a well-ordering `r` such that
(a) `f (W_{<x}) = x` for every `x ∈ W` and (b) `f W ∈ W`. Its first element is `f ∅`. -/
theorem climb (f : Set X → X) :
    (∃! p : Set X × (X → X → Prop), WellOrders p.1 p.2 ∧
      (∀ x ∈ p.1, f (below p.2 x) = x) ∧ f p.1 ∈ p.1) ∧
    (∀ W r, WellOrders W r → (∀ x ∈ W, f (below r x) = x) → f W ∈ W →
      f ∅ ∈ W ∧ ∀ y ∈ W, f ∅ = y ∨ r (f ∅) y) := by
  refine ⟨⟨(top f, topOrder f), ⟨isClimb_top.toWellOrders, isClimb_top.step, top_closed⟩, ?_⟩, ?_⟩
  · rintro ⟨V, s⟩ ⟨hw, hs, hb⟩
    have := eq_top (f := f) ⟨hw, hs⟩ hb
    exact Prod.ext this.1 this.2
  · intro W r hw hs hb
    obtain ⟨m, hm, hmin⟩ := hw.least W subset_rfl ⟨_, hb⟩
    have h0 : below r m = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun y hy => ?_
      rcases hmin y (hw.mem _ _ hy).1 with h | h
      · subst h; exact hw.irrefl _ hy
      · exact hw.irrefl _ (hw.trans _ _ _ h hy)
    have h1 : f ∅ = m := h0 ▸ hs m hm
    rw [h1]
    exact ⟨hm, hmin⟩

/-- **set.choice.two-sets.proof**: with `W` the set of the climb and `x = f W`, the sets
`B = W` and `A = W_{<x}` satisfy `A ⊊ B`, `f A = f B` and `f A ∈ B \ A`. So such sets exist, and
no map from the subsets of `X` to `X` is injective. -/
theorem two_sets (f : Set X → X) :
    (∀ W r, IsClimb f W r → f W ∈ W →
      below r (f W) ⊂ W ∧ f (below r (f W)) = f W ∧ f (below r (f W)) ∈ W \ below r (f W)) ∧
    (∃ A B : Set X, A ⊂ B ∧ f A = f B ∧ f A ∈ B \ A) ∧
    ¬ ∃ g : Set X → X, Function.Injective g := by
  have main : ∀ (g : Set X → X) W r, IsClimb g W r → g W ∈ W →
      below r (g W) ⊂ W ∧ g (below r (g W)) = g W ∧
        g (below r (g W)) ∈ W \ below r (g W) := by
    intro g W r hW hb
    have ha : g (below r (g W)) = g W := hW.step _ hb
    have hn : g W ∉ below r (g W) := hW.irrefl _
    exact ⟨⟨fun y hy => (hW.mem _ _ hy).1, fun h => hn (h hb)⟩, ha, by rw [ha]; exact ⟨hb, hn⟩⟩
  have ex : ∀ g : Set X → X, ∃ A B : Set X, A ⊂ B ∧ g A = g B ∧ g A ∈ B \ A := fun g =>
    ⟨_, _, main g _ _ isClimb_top top_closed⟩
  refine ⟨main f, ex f, ?_⟩
  rintro ⟨g, hg⟩
  obtain ⟨A, B, hAB, heq, -⟩ := ex g
  exact hAB.ne (hg heq)

/-- The remark in `set.choice.two-sets.proof`: the diagonal set `D` of all names `f A ∉ A`
contains its own name, and shares it with a different set `A`. -/
theorem two_sets_diagonal (f : Set X → X) :
    let D : Set X := {x | ∃ A, f A = x ∧ f A ∉ A}
    f D ∈ D ∧ ∃ A, f A = f D ∧ f D ∉ A ∧ A ≠ D := by
  intro D
  have hd : f D ∈ D := by
    by_contra h
    exact h ⟨D, rfl, h⟩
  obtain ⟨A, hA, hn⟩ := id hd
  rw [hA] at hn
  exact ⟨hd, A, hA, hn, fun h => hn (h ▸ hd)⟩

end Arche.Lessons.Next.N8Choice.Climb
