import Arche.Lessons.Species.EdgeCuts

/-!
Forests of rooted trees as sets of rooted trees, a tree with an edge removed, and a rooted tree
with the root removed. All trees are given by their parent maps.
-/

namespace Arche.Lessons.Species.RootCuts
open Shared Shared.Joyal Graphs.Pitman ParentMaps Markings EdgeCuts Molecular Function SimpleGraph
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false

variable {U V : Type} [Finite U] [Finite V]

/-! ### Sets of rooted trees -/

/-- One structure on the sets with a permitted number of elements. -/
def ofSize (D : ℕ → Prop) : Joyal := ⟨fun U _ => PLift (D (Nat.card U)),
  fun σ a => ⟨Nat.card_congr σ ▸ a.1⟩, fun _ _ => inferInstance, fun _ => rfl, fun _ _ _ => rfl⟩

/-- The forests of rooted trees with a permitted number of trees, given by parent maps. -/
def forests (D : ℕ → Prop) : Joyal where
  Str U _ := {f : U → U // Good f ∧ D {x | f x = x}.ncard}
  map σ f := ⟨σ ∘ f.1 ∘ σ.symm, good_conj σ f.2.1, by
    have : {x | (σ ∘ f.1 ∘ σ.symm) x = x} = σ '' {x | f.1 x = x} := by
      ext x
      rw [Equiv.image_eq_preimage_symm]
      exact (Equiv.eq_symm_apply σ).symm
    rw [this, Set.ncard_image_of_injective _ σ.injective]
    exact f.2.2⟩
  fin _ _ := inferInstance
  map_id _ := rfl
  map_comp _ _ _ := rfl

variable {D : ℕ → Prop}

lemma ofSize_ext (a b : (ofSize D).Str U) : a = b := by cases a; cases b; rfl

lemma point_ext (a b : point.Str U) : a = b := by cases a; cases b; rfl

/-- Rooted trees on the blocks of a partition give a parent map. -/
def blockMap (t : (comp (ofSize D) maps).Str U) (x : U) : U :=
  ((t.2.2 (Quotient.mk t.1 x)).1 ⟨x, rfl⟩).1

lemma blockMap_block (t : (comp (ofSize D) maps).Str U) {q : Quotient t.1} (x : Block t.1 q) :
    blockMap t x.1 = ((t.2.2 q).1 x).1 := by
  obtain ⟨x, rfl⟩ := x; rfl

lemma blockMap_rel (t : (comp (ofSize D) maps).Str U) (x : U) : t.1 (blockMap t x) x :=
  Quotient.exact ((t.2.2 (Quotient.mk t.1 x)).1 ⟨x, rfl⟩).2

lemma blockMap_good (t : (comp (ofSize D) maps).Str U) : Good (blockMap t) := by
  intro P base step x
  refine (top_spec (t.2.2 (Quotient.mk t.1 x))).1 (fun y => P y.1) (fun y hy => base _ ?_)
    (fun y hy ih => step _ ?_ ?_) ⟨x, rfl⟩
  · rw [blockMap_block, hy]
  · rw [blockMap_block]; exact fun e => hy (Subtype.ext e)
  · rwa [blockMap_block]

/-- Each block has one root. -/
lemma blockMap_fixed (t : (comp (ofSize D) maps).Str U) {q : Quotient t.1} (x : Block t.1 q) :
    blockMap t x.1 = x.1 ↔ x = top (t.2.2 q) := by
  rw [blockMap_block]
  exact (Subtype.ext_iff (a1 := (t.2.2 q).1 x) (a2 := x)).symm.trans ((top_spec (t.2.2 q)).2 x)

lemma blockMap_card (t : (comp (ofSize D) maps).Str U) :
    {x | blockMap t x = x}.ncard = Nat.card (Quotient t.1) := by
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_congr ⟨fun x => Quotient.mk t.1 x.1, fun q => ⟨(top (t.2.2 q)).1,
    (blockMap_fixed t _).mpr rfl⟩, fun x => ?_, fun q => (top (t.2.2 q)).2⟩
  exact Subtype.ext (congrArg Subtype.val ((blockMap_fixed t ⟨x.1, rfl⟩).mp x.2)).symm

/-- Two vertices are in one block if they have the same root. -/
lemma block_iff (t : (comp (ofSize D) maps).Str U) {r : U → U}
    (h₁ : ∀ x, blockMap t (r x) = r x) (h₂ : ∀ x, blockMap t x = x → r x = x)
    (h₃ : ∀ x, r (blockMap t x) = r x) (x y : U) : t.1 x y ↔ r x = r y := by
  have rel := blockMap_good t (fun x => t.1 (r x) x) (fun x hx => by rw [h₂ x hx])
    fun x _ ih => by rw [h₃] at ih; exact t.1.trans ih (blockMap_rel t x)
  constructor
  · intro h
    have e : Quotient.mk t.1 (r x) = Quotient.mk t.1 (r y) :=
      Quotient.sound (t.1.trans (t.1.trans (rel x) h) (t.1.symm (rel y)))
    have a := (blockMap_fixed t ⟨r x, e⟩).mp (h₁ x)
    have b := (blockMap_fixed t ⟨r y, rfl⟩).mp (h₁ y)
    exact congrArg Subtype.val (a.trans b.symm)
  · intro h
    exact t.1.trans (t.1.symm (rel x)) (h ▸ rel y)

/-- A forest is a set of rooted trees on the blocks of a partition. -/
def forestsIso (D : ℕ → Prop) : Iso (comp (ofSize D) maps) (forests D) :=
  .ofBijective (fun U _ t => ⟨blockMap t, blockMap_good t, by rw [blockMap_card]; exact t.2.1.1⟩)
    (fun σ t => rfl)
    fun U _ => by
      constructor
      · intro s t e
        have e : blockMap s = blockMap t := congrArg Subtype.val e
        obtain ⟨r, h₁, h₂, h₃⟩ := roots (blockMap_good s)
        have hs : s.1 = t.1 := Setoid.ext fun x y => (block_iff s h₁ h₂ h₃ x y).trans
          (block_iff t (e ▸ h₁) (e ▸ h₂) (e ▸ h₃) x y).symm
        obtain ⟨s, a, f⟩ := s
        obtain ⟨t, b, g⟩ := t
        obtain rfl : s = t := hs
        refine Sigma.ext rfl (heq_of_eq (Prod.ext (ofSize_ext a b) (funext fun q => ?_)))
        refine Subtype.ext (funext fun x => Subtype.ext ?_)
        exact (blockMap_block ⟨s, a, f⟩ x).symm.trans
          ((congrFun e x.1).trans (blockMap_block ⟨s, b, g⟩ x))
      · rintro ⟨f, good, hD⟩
        obtain ⟨r, h₁, h₂, h₃⟩ := roots good
        let s : Setoid U := Setoid.ker r
        have pres (q : Quotient s) (x : Block s q) : Quotient.mk s (f x.1) = q :=
          (Quotient.sound (h₃ x.1)).trans x.2
        let g (q : Quotient s) : Block s q → Block s q := fun x => ⟨f x.1, pres q x⟩
        have good' (q) : Good (g q) := fun P base step x =>
          good (fun x => ∀ hx : Quotient.mk s x = q, P ⟨x, hx⟩)
            (fun _ e _ => base _ (Subtype.ext e))
            (fun x e ih hx => step _ (fun e' => e (congrArg Subtype.val e')) (ih (pres q ⟨x, hx⟩)))
            x.1 x.2
        have one (q) : ∃ o, OneRoot (g q) o := by
          induction q using Quotient.inductionOn with
          | _ x =>
            refine ⟨⟨r x, Quotient.sound (h₂ _ (h₁ x))⟩, good' _, fun y => ⟨fun e => ?_, ?_⟩⟩
            · have e : f y.1 = y.1 := congrArg Subtype.val e
              have : r y.1 = r x := Quotient.exact y.2
              exact Subtype.ext ((h₂ _ e).symm.trans this)
            · rintro rfl; exact Subtype.ext (h₁ x)
        have t : ∀ a : (ofSize D).Str (Quotient s), ∃ t : (comp (ofSize D) maps).Str U,
            blockMap t = f ∧ t.1 = s := fun a => ⟨⟨s, a, fun q => ⟨g q, one q⟩⟩, rfl, rfl⟩
        have card : Nat.card (Quotient s) = {x | f x = x}.ncard := by
          rw [← Nat.card_coe_set_eq]
          refine Nat.card_congr ⟨Quotient.lift (fun x => ⟨r x, h₁ x⟩) fun x y h => Subtype.ext h,
            fun x => Quotient.mk s x.1, fun q => ?_, fun x => Subtype.ext (h₂ _ x.2)⟩
          induction q using Quotient.inductionOn with
          | _ x => exact Quotient.sound (h₂ _ (h₁ x))
        obtain ⟨t, ht, _⟩ := t ⟨card ▸ hD⟩
        exact ⟨t, Subtype.ext ht⟩

/-! ### Two rooted trees without an order -/

/-- Forests with two trees, together with the pair of their roots. -/
def forestPairs : Joyal where
  Str U _ := {t : (U → U) × Sym2 U // Good t.1 ∧ ¬ t.2.IsDiag ∧ ∀ x, t.1 x = x ↔ x ∈ t.2}
  map σ t := ⟨(σ ∘ t.1.1 ∘ σ.symm, t.1.2.map σ), good_conj σ t.2.1, by
      obtain ⟨⟨f, e⟩, _, h, _⟩ := t
      induction e with
      | _ x y => simpa using h, fun x => by
      refine (Equiv.eq_symm_apply σ).symm.trans ((t.2.2.2 _).trans ?_)
      rw [Sym2.mem_map]
      exact ⟨fun h => ⟨_, h, σ.apply_symm_apply x⟩, by
        rintro ⟨y, h, rfl⟩; rwa [Equiv.symm_apply_apply]⟩⟩
  fin _ _ := inferInstance
  map_id t := Subtype.ext (Prod.ext rfl (by simp))
  map_comp σ τ t := Subtype.ext (Prod.ext rfl (by simp [Sym2.map_map]))

/-- The pair of the roots is determined by the forest. -/
def forestPairsIso : Iso forestPairs (forests (· = 2)) :=
  .ofBijective (fun U _ t => ⟨t.1.1, t.2.1, by
      obtain ⟨⟨f, e⟩, _, h, fix⟩ := t
      induction e with
      | _ x y =>
        have h : x ≠ y := by simpa using h
        have : {z | f z = z} = {x, y} := by ext z; simpa using fix z
        change {z | f z = z}.ncard = 2
        rw [this, Set.ncard_pair h]⟩)
    (fun σ t => rfl)
    fun U _ => by
      constructor
      · rintro ⟨⟨f, e⟩, _, _, h⟩ ⟨⟨g, e'⟩, _, _, h'⟩ eq
        obtain rfl : f = g := congrArg Subtype.val eq
        refine Subtype.ext (Prod.ext rfl (Sym2.ext fun x => ?_))
        exact (h x).symm.trans (h' x)
      · rintro ⟨f, good, h⟩
        obtain ⟨x, y, ne, e⟩ := Set.ncard_eq_two.mp h
        refine ⟨⟨(f, s(x, y)), good, by simpa using ne, fun z => ?_⟩, rfl⟩
        have : z ∈ {x | f x = x} ↔ z ∈ ({x, y} : Set U) := by rw [e]
        simpa using this

/-- Join the two roots. -/
def link (f : U → U) : SimpleGraph U where
  Adj x y := x ≠ y ∧ (f x = y ∨ f y = x ∨ (f x = x ∧ f y = y))
  symm := ⟨fun _ _ h => ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma link_eq (t : forests₂.Str U) :
    link t.1.1 = tree (update t.1.1 t.1.2.2 t.1.2.1) := by
  obtain ⟨⟨f, u, v⟩, good, ne, fix⟩ := t
  have ne : u ≠ v := ne
  have hv : f v = v := (fix v).mpr (.inr rfl)
  have hu : f u = u := (fix u).mpr (.inl rfl)
  have fix : ∀ x, f x = x ↔ x = u ∨ x = v := fix
  ext x y
  change x ≠ y ∧ (f x = y ∨ f y = x ∨ (f x = x ∧ f y = y)) ↔ x ≠ y ∧ (update f v u x = y ∨ update f v u y = x)
  refine and_congr_right fun h => ?_
  rw [fix, fix]
  by_cases hx : x = v <;> by_cases hy : y = v
  · exact absurd (hx.trans hy.symm) h
  · subst hx
    rw [update_self, update_of_ne hy, hv]
    grind
  · subst hy
    rw [update_self, update_of_ne hx, hv]
    grind
  · rw [update_of_ne hx, update_of_ne hy]
    grind

/-- The forest with an order of its two roots. -/
def ordered {f : U → U} {x y : U} (h : Good f ∧ ¬ s(x, y).IsDiag ∧ ∀ z, f z = z ↔ z ∈ s(x, y)) :
    forests₂.Str U :=
  ⟨(f, x, y), h.1, by simpa using h.2.1, fun z => (h.2.2 z).trans Sym2.mem_iff⟩

/-- A tree with a marked edge is the same as a set of two rooted trees: remove the edge. -/
def pairsEdged : Iso forestPairs edged :=
  .ofBijective (fun U _ t => ⟨(link t.1.1, t.1.2), by
      obtain ⟨⟨f, e⟩, h⟩ := t
      induction e with
      | _ x y =>
        have a := (forestsDirected.app U (ordered h)).2
        have e : link f = tree (update f y x) := link_eq (ordered h)
        change (link f).IsTree ∧ (link f).Adj x y
        rw [e]; exact a⟩)
    (fun {U V} _ _ σ t => by
      refine Subtype.ext (Prod.ext ?_ rfl)
      obtain ⟨⟨f, e⟩, h⟩ := t
      ext x y
      change x ≠ y ∧ (σ (f (σ.symm x)) = y ∨ σ (f (σ.symm y)) = x ∨
          (σ (f (σ.symm x)) = x ∧ σ (f (σ.symm y)) = y)) ↔ σ.symm x ≠ σ.symm y ∧
        (f (σ.symm x) = σ.symm y ∨ f (σ.symm y) = σ.symm x ∨
          (f (σ.symm x) = σ.symm x ∧ f (σ.symm y) = σ.symm y))
      simp only [← Equiv.eq_symm_apply, ne_eq, EmbeddingLike.apply_eq_iff_eq])
    fun U _ => by
      constructor
      · rintro ⟨⟨f, e⟩, h⟩ ⟨⟨g, e'⟩, h'⟩ eq
        obtain ⟨e₁, e₂⟩ : link f = link g ∧ e = e' := Prod.mk.inj (congrArg Subtype.val eq)
        subst e₂
        induction e with
        | _ x y =>
          have e₁ : tree (update f y x) = tree (update g y x) :=
            (link_eq (ordered h)).symm.trans (e₁.trans (link_eq (ordered h')))
          have := (forestsDirected.app U).injective (a₁ := ordered h) (a₂ := ordered h')
            (Subtype.ext (Prod.ext e₁ rfl))
          obtain rfl : f = g := congrArg (fun t => t.1.1) this
          rfl
      · rintro ⟨⟨G, e⟩, hG, a⟩
        induction e with
        | _ x y =>
          obtain ⟨⟨⟨f, u, v⟩, h⟩, e⟩ := (forestsDirected.app U).surjective ⟨(G, x, y), hG, a⟩
          obtain ⟨e₁, e₂⟩ : tree (update f v u) = G ∧ (u, v) = (x, y) :=
            Prod.mk.inj (congrArg Subtype.val e)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₂
          refine ⟨⟨(f, s(u, v)), h.1, by simpa using h.2.1, fun z =>
            (h.2.2 z).trans Sym2.mem_iff.symm⟩, Subtype.ext (Prod.ext ?_ rfl)⟩
          exact (link_eq ⟨(f, u, v), h⟩).trans e₁

/-! ### A root and the set of the trees at its children -/

/-- Join all roots to a new root `o`. -/
def under (S : Set U) (o : U) (f : (Sᶜ : Set U) → (Sᶜ : Set U)) (x : U) : U :=
  if h : x ∈ S then o else if f ⟨x, h⟩ = ⟨x, h⟩ then o else f ⟨x, h⟩

section under
variable {S : Set U} {o : U} {f : (Sᶜ : Set U) → (Sᶜ : Set U)}

lemma under_root {x : U} (h : x ∈ S) : under S o f x = o := dite_eq_left h

lemma under_child (x : (Sᶜ : Set U)) (h : f x = x) : under S o f x = o :=
  (dite_eq_right x.2).trans (ite_eq_left h)

lemma under_inner (x : (Sᶜ : Set U)) (h : f x ≠ x) : under S o f x = f x :=
  (dite_eq_right x.2).trans (ite_eq_right h)

lemma under_oneRoot (hS : S = {o}) (hf : Good f) : OneRoot (under S o f) o := by
  have ho : o ∈ S := by rw [hS]; rfl
  refine ⟨fun P base step x => ?_, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have b : P o := base o (under_root ho)
    by_cases h : x ∈ S
    · rw [hS] at h; rwa [show x = o from h]
    · refine hf (fun x => P x.1) (fun x hx => ?_) (fun x hx ih => ?_) ⟨x, h⟩
      · refine step _ ?_ ?_ <;> rw [under_child x hx]
        · rintro rfl; exact x.2 ho
        · exact b
      · refine step _ ?_ ?_ <;> rw [under_inner x hx]
        · exact fun e => hx (Subtype.ext e)
        · exact ih
  · by_cases hx : x ∈ S
    · rw [hS] at hx; exact hx
    · by_cases c : f ⟨x, hx⟩ = ⟨x, hx⟩
      · rw [under_child ⟨x, hx⟩ c] at h; exact h.symm
      · rw [under_inner ⟨x, hx⟩ c] at h; exact absurd (Subtype.ext h) c
  · subst h; exact under_root ho
end under

/-- The element of a set with one element. -/
def the {S : Set U} (h : point.Str S) : U := (Nat.card_eq_one_iff_unique.mp h.1).2.some.1

lemma the_spec {S : Set U} (h : point.Str S) : S = {the h} := by
  have u := (Nat.card_eq_one_iff_unique.mp h.1).1
  ext x
  exact ⟨fun hx => congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : S)
      (Nat.card_eq_one_iff_unique.mp h.1).2.some),
    fun hx => by rw [show x = the h from hx]; exact Subtype.property _⟩

lemma the_mem {S : Set U} (h : point.Str S) : the h ∈ S := Subtype.property _

lemma the_eq {S : Set U} (h : point.Str S) {x : U} (hx : x ∈ S) : the h = x := by
  rw [the_spec h] at hx; exact hx.symm

/-- `X · (E ∘ A) ≅ A`: a rooted tree is a root and a set of rooted trees. -/
def rootIso : Iso (mul point (forests fun _ => True)) maps :=
  .ofBijective (fun U _ t => ⟨under t.1 (the t.2.1) t.2.2.1, _,
      under_oneRoot (the_spec t.2.1) t.2.2.2.1⟩)
    (fun {U V} _ _ σ t => by
      refine Subtype.ext (funext fun x => ?_)
      have ho : the (point.map (restrict σ t.1) t.2.1) = σ (the t.2.1) :=
        the_eq _ (by
          change σ.symm (σ _) ∈ t.1
          rw [Equiv.symm_apply_apply]
          exact the_mem t.2.1)
      change under (σ.symm ⁻¹' t.1) (the (point.map (restrict σ t.1) t.2.1)) _ x =
        σ (under t.1 (the t.2.1) t.2.2.1 (σ.symm x))
      rw [ho]
      by_cases h : σ.symm x ∈ t.1
      · exact (under_root (S := σ.symm ⁻¹' t.1) h).trans (congrArg σ (under_root h)).symm
      · by_cases c : t.2.2.1 ⟨σ.symm x, h⟩ = ⟨σ.symm x, h⟩
        · refine Eq.trans ?_ (congrArg σ (under_child ⟨σ.symm x, h⟩ c)).symm
          refine under_child (S := σ.symm ⁻¹' t.1) ⟨x, h⟩ ?_
          exact (congrArg (restrict σ t.1ᶜ) c).trans (Subtype.ext (σ.apply_symm_apply x))
        · refine Eq.trans ?_ (congrArg σ (under_inner ⟨σ.symm x, h⟩ c)).symm
          refine under_inner (S := σ.symm ⁻¹' t.1) ⟨x, h⟩ fun e => c ?_
          refine (restrict σ t.1ᶜ).injective (Eq.trans e (Subtype.ext ?_))
          exact (σ.apply_symm_apply x).symm)
    fun U _ => by
      constructor
      · rintro ⟨S, a, f⟩ ⟨T, b, g⟩ e
        have e : under S (the a) f.1 = under T (the b) g.1 := congrArg Subtype.val e
        have hS := under_oneRoot (the_spec a) f.2.1
        have hT := under_oneRoot (the_spec b) g.2.1
        have o : the a = the b := (hT.2 _).mp (by rw [← e]; exact hS.fixed)
        have : S = T := by rw [the_spec a, the_spec b, o]
        subst this
        have key {f g : (Sᶜ : Set U) → (Sᶜ : Set U)}
            (e : under S (the a) f = under S (the a) g) (x) (h : f x = x) : g x = x := by
          by_contra c
          have := congrFun e x.1
          rw [under_child x h, under_inner x c] at this
          exact (g x).2 (this ▸ the_mem a)
        rw [← o] at e
        have : f = g := by
          refine Subtype.ext (funext fun x => ?_)
          by_cases h : f.1 x = x
          · rw [h, key e x h]
          · have h' : g.1 x ≠ x := fun h' => h (key e.symm x h')
            have := congrFun e x.1
            rw [under_inner x h, under_inner x h'] at this
            exact Subtype.ext this
        subst this; rw [point_ext a b]
      · rintro ⟨f, o, hf⟩
        let g : (({o} : Set U)ᶜ : Set U) → (({o} : Set U)ᶜ : Set U) := fun x =>
          if h : f x.1 = o then x else ⟨f x.1, Set.mem_compl (mt Set.mem_singleton_iff.mp h)⟩
        have g₁ (x) (h : f x.1 = o) : g x = x := dite_eq_left h
        have g₂ (x) (h : f x.1 ≠ o) : g x = ⟨f x.1, Set.mem_compl (mt Set.mem_singleton_iff.mp h)⟩ := dite_eq_right h
        have ne (x : (({o} : Set U)ᶜ : Set U)) : f x.1 ≠ x.1 := fun e => x.2 ((hf.2 _).mp e)
        have good : Good g := fun P base step x =>
          hf.1 (fun x => ∀ h : x ∈ (({o} : Set U)ᶜ : Set U), P ⟨x, h⟩)
            (fun x e h => absurd ((hf.2 x).mp e) h) (fun x _ ih hx => by
              by_cases c : f x = o
              · exact base _ (g₁ ⟨x, hx⟩ c)
              · refine step _ ?_ ?_ <;> rw [g₂ ⟨x, hx⟩ c]
                · exact fun e => ne ⟨x, hx⟩ (congrArg Subtype.val e)
                · exact ih c) x.1 x.2
        have a : point.Str ({o} : Set U) := ⟨by simp⟩
        refine ⟨⟨{o}, a, ⟨g, good, trivial⟩⟩, Subtype.ext (funext fun x => ?_)⟩
        change under {o} (the a) g x = f x
        rw [the_eq a (x := o) rfl]
        by_cases h : x ∈ ({o} : Set U)
        · rw [under_root h, show x = o from h, hf.fixed]
        · by_cases c : f x = o
          · rw [under_child ⟨x, h⟩ (g₁ _ c), c]
          · have := g₂ ⟨x, h⟩ c
            rw [under_inner ⟨x, h⟩ (by rw [this]; exact fun e => ne ⟨x, h⟩ (congrArg Subtype.val e)),
              this]

end
end Arche.Lessons.Species.RootCuts
