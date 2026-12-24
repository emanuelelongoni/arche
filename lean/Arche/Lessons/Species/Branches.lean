import Arche.Lessons.Species.ParentMaps
import Arche.Lessons.Species.Virtual

/-!
Rooted trees in which every vertex has at most three children, and three trees at the root, some of
which can be empty.
-/

namespace Arche.Lessons.Species.Branches
open Shared Shared.Joyal Graphs.Pitman ParentMaps Function
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false

variable {U V : Type} [Finite U] [Finite V]

/-- The children of `x` for a parent map. -/
def below (f : U → U) (x : U) : Set U := {y | f y = x ∧ y ≠ x}

lemma below_conj (σ : U ≃ V) (f : U → U) (x : V) :
    below (σ ∘ f ∘ σ.symm) x = σ.symm ⁻¹' below f (σ.symm x) := by
  ext y
  simp only [below, Set.mem_ofPred_eq, Set.mem_preimage, comp_apply, ← Equiv.eq_symm_apply, ne_eq,
    EmbeddingLike.apply_eq_iff_eq]

lemma ncard_conj (σ : U ≃ V) (f : U → U) (x : V) :
    (below (σ ∘ f ∘ σ.symm) x).ncard = (below f (σ.symm x)).ncard := by
  rw [below_conj, ← Equiv.image_eq_preimage_symm, Set.ncard_image_of_injective _ σ.injective]

/-- Trees with at most one root: the rooted trees, and the empty tree on the empty set. -/
def IsBranch (f : U → U) : Prop :=
  Good f ∧ (∀ x y, f x = x → f y = y → x = y) ∧ ∀ x, (below f x).ncard ≤ 3

/-- The species `B` of the rooted trees with at most three children at each vertex, the empty tree
included. -/
def branches : Joyal where
  Str U _ := {f : U → U // IsBranch f}
  map σ f := ⟨σ ∘ f.1 ∘ σ.symm, good_conj σ f.2.1, fun x y hx hy => by
      have hx' : f.1 (σ.symm x) = σ.symm x := (Equiv.eq_symm_apply σ).mpr hx
      have hy' : f.1 (σ.symm y) = σ.symm y := (Equiv.eq_symm_apply σ).mpr hy
      exact σ.symm.injective (f.2.2.1 _ _ hx' hy'),
    fun x => (ncard_conj σ f.1 x).trans_le (f.2.2.2 _)⟩
  fin _ _ := inferInstance
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- Two structures of a species with the same unlabelled structure. -/
def Alike {F : Joyal} (a : F.Str U) (b : F.Str V) : Prop := ∃ σ : U ≃ V, F.map σ a = b

lemma Alike.symm {F : Joyal} {a : F.Str U} {b : F.Str V} : Alike a b → Alike b a := by
  rintro ⟨σ, rfl⟩; exact ⟨σ.symm, F.map_symm_map σ a⟩

lemma Alike.trans {F : Joyal} {W : Type} [Finite W] {a : F.Str U} {b : F.Str V} {c : F.Str W} :
    Alike a b → Alike b c → Alike a c := by
  rintro ⟨σ, rfl⟩ ⟨τ, rfl⟩; exact ⟨σ.trans τ, F.map_comp σ τ a⟩

lemma alike_iff {a : branches.Str U} {b : branches.Str V} :
    Alike a b ↔ ∃ σ : U ≃ V, ∀ x, σ (a.1 x) = b.1 (σ x) := by
  refine exists_congr fun σ => ⟨fun h x => ?_, fun h => Subtype.ext (funext fun x => ?_)⟩
  · subst h; exact congrArg (fun y => σ (a.1 y)) (σ.symm_apply_apply x).symm
  · exact (h _).trans (congrArg b.1 (σ.apply_symm_apply x))

/-! ### Three trees at a new root -/

section graft
variable {W W' : Fin 3 → Type} [∀ i, Finite (W i)] [∀ i, Finite (W' i)]

/-- Join the roots of three trees, some of which can be empty, to a new root. -/
def graftMap (g : ∀ i, branches.Str (W i)) : Option (Σ i, W i) → Option (Σ i, W i)
  | none => none
  | some ⟨i, x⟩ => if (g i).1 x = x then none else some ⟨i, (g i).1 x⟩

variable (g : ∀ i, branches.Str (W i)) (g' : ∀ i, branches.Str (W' i))

lemma graft_root {i} {x : W i} (h : (g i).1 x = x) : graftMap g (some ⟨i, x⟩) = none :=
  ite_eq_left h

lemma graft_inner {i} {x : W i} (h : (g i).1 x ≠ x) :
    graftMap g (some ⟨i, x⟩) = some ⟨i, (g i).1 x⟩ := ite_eq_right h

lemma graft_ne (z : Σ i, W i) : graftMap g (some z) ≠ some z := by
  obtain ⟨i, x⟩ := z
  by_cases h : (g i).1 x = x
  · rw [graft_root g h]; exact nofun
  · rw [graft_inner g h]
    intro e
    simp only [Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at e
    exact h e

lemma graft_isBranch : IsBranch (graftMap g) := by
  refine ⟨fun P base step => ?_, fun x y hx hy => ?_, fun x => ?_⟩
  · have hn : P none := base _ rfl
    rintro (_ | ⟨i, x⟩)
    · exact hn
    · refine (g i).2.1 (fun x => P (some ⟨i, x⟩)) (fun x hx => ?_) (fun x hx ih => ?_) x
      · exact step _ (graft_ne g _) (by rwa [graft_root g hx])
      · exact step _ (graft_ne g _) (by rwa [graft_inner g hx])
  · cases x with
    | some z => exact absurd hx (graft_ne g z)
    | none => cases y with
      | none => rfl
      | some z => exact absurd hy (graft_ne g z)
  · rcases x with _ | ⟨i, x⟩
    · -- one root at most from each of the three trees
      let c : Option (Σ i, W i) → Fin 3 := fun z => z.elim 0 Sigma.fst
      have inj : Set.InjOn c (below (graftMap g) none) := by
        rintro (_ | ⟨i, x⟩) ⟨hx, nx⟩ (_ | ⟨j, y⟩) ⟨hy, ny⟩ h
        · rfl
        · exact absurd rfl nx
        · exact absurd rfl ny
        · obtain rfl : i = j := h
          have hx : (g i).1 x = x := by by_contra e; rw [graft_inner g e] at hx; exact nomatch hx
          have hy : (g i).1 y = y := by by_contra e; rw [graft_inner g e] at hy; exact nomatch hy
          rw [(g i).2.2.1 x y hx hy]
      rw [← inj.ncard_image]
      exact (Set.ncard_le_card _).trans (by simp)
    · refine le_trans ?_ ((g i).2.2.2 x)
      have inj : Injective fun y : W i => (some ⟨i, y⟩ : Option (Σ i, W i)) := fun a b h => by
        simpa using h
      rw [← Set.ncard_image_of_injective _ inj]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      rintro (_ | ⟨j, y⟩) ⟨hy, ny⟩
      · exact nomatch hy
      · by_cases e : (g j).1 y = y
        · rw [graft_root g e] at hy; exact nomatch hy
        · rw [graft_inner g e] at hy
          simp only [Option.some.injEq, Sigma.mk.injEq] at hy
          obtain ⟨rfl, hy⟩ := hy
          exact ⟨y, ⟨eq_of_heq hy, fun h => e ((eq_of_heq hy).trans h.symm)⟩, rfl⟩

/-- The tree with the new root. -/
def graft : branches.Str (Option (Σ i, W i)) := ⟨graftMap g, graft_isBranch g⟩

/-- The order of the three trees does not matter, and each can be replaced by a copy. -/
lemma graft_alike (π : Equiv.Perm (Fin 3)) (h : ∀ i, Alike (g i) (g' (π i))) :
    Alike (graft g) (graft g') := by
  choose τ hτ using fun i => alike_iff.mp (h i)
  refine alike_iff.mpr ⟨Equiv.optionCongr (Equiv.sigmaCongr π τ), ?_⟩
  rintro (_ | ⟨i, x⟩)
  · rfl
  · change _ = graftMap g' (some ⟨π i, τ i x⟩)
    by_cases e : (g i).1 x = x
    · rw [graft_root g' (by rw [← hτ, e])]
      exact congrArg _ (graft_root g e)
    · rw [graft_inner g' (by rw [← hτ]; exact fun h => e ((τ i).injective h))]
      refine (congrArg _ (graft_inner g e)).trans ?_
      rw [← hτ]; rfl

variable {g g'}

/-- An isomorphism fixes the new root. -/
lemma iso_none {σ : Option (Σ i, W i) ≃ Option (Σ i, W' i)}
    (h : ∀ x, σ (graftMap g x) = graftMap g' (σ x)) : σ none = none := by
  have h' : graftMap g' (σ none) = σ none := (h none).symm
  cases e : σ none with
  | none => rfl
  | some z => rw [e] at h'; exact absurd h' (graft_ne g' z)

/-- An isomorphism carries each of the three trees into one tree. -/
lemma iso_index {σ : Option (Σ i, W i) ≃ Option (Σ i, W' i)}
    (h : ∀ x, σ (graftMap g x) = graftMap g' (σ x)) {i j : Fin 3} {r : W i} {s : W' j}
    (hr : (g i).1 r = r) (hs : σ (some ⟨i, r⟩) = some ⟨j, s⟩) :
    ∀ x : W i, ∃ y : W' j, σ (some ⟨i, x⟩) = some ⟨j, y⟩ := by
  refine (g i).2.1 _ (fun x hx => ?_) fun x hx ⟨y, hy⟩ => ?_
  · obtain rfl := (g i).2.2.1 x r hx hr
    exact ⟨s, hs⟩
  · rw [← graft_inner g hx, h] at hy
    cases e : σ (some ⟨i, x⟩) with
    | none => rw [e] at hy; exact nomatch hy
    | some z =>
      obtain ⟨k, z⟩ := z
      rw [e] at hy
      by_cases c : (g' k).1 z = z
      · rw [graft_root g' c] at hy; exact nomatch hy
      · rw [graft_inner g' c] at hy
        simp only [Option.some.injEq, Sigma.mk.injEq] at hy
        obtain ⟨rfl, _⟩ := hy
        exact ⟨z, rfl⟩

/-- A nonempty tree has a root. -/
lemma exists_root {f : U → U} (h : Good f) [Nonempty U] : ∃ r, f r = r :=
  h (fun _ => ∃ r, f r = r) (fun x hx => ⟨x, hx⟩) (fun _ _ ih => ih) (Classical.arbitrary U)

/-- The tree with the number `i`, if it is not empty, becomes one of the other three. -/
lemma iso_branch {σ : Option (Σ i, W i) ≃ Option (Σ i, W' i)}
    (h : ∀ x, σ (graftMap g x) = graftMap g' (σ x)) (i : Fin 3) [Nonempty (W i)] :
    ∃ j, Nonempty (W' j) ∧ (∀ y : W' j, ∃ x : W i, σ (some ⟨i, x⟩) = some ⟨j, y⟩) ∧ Alike (g i) (g' j) := by
  have h' : ∀ x, σ.symm (graftMap g' x) = graftMap g (σ.symm x) := fun x => by
    rw [Equiv.symm_apply_eq, h, Equiv.apply_symm_apply]
  obtain ⟨r, hr⟩ := exists_root (g i).2.1
  have hn := iso_none h
  cases e : σ (some ⟨i, r⟩) with
  | none => exact absurd (σ.injective (e.trans hn.symm)) nofun
  | some z =>
    obtain ⟨j, s⟩ := z
    have hs : (g' j).1 s = s := by
      by_contra c
      have := h (some ⟨i, r⟩)
      rw [graft_root g hr, hn, e, graft_inner g' c] at this
      exact nomatch this
    choose a ha using iso_index h hr e
    choose b hb using iso_index h' hs ((Equiv.symm_apply_eq σ).mpr e.symm)
    refine ⟨j, ⟨s⟩, fun y => ⟨b y, ((Equiv.symm_apply_eq σ).mp (hb y)).symm⟩, ?_⟩
    refine alike_iff.mpr ⟨⟨a, b, fun x => ?_, fun y => ?_⟩, fun x => ?_⟩
    · have := hb (a x)
      rw [← ha, Equiv.symm_apply_apply] at this
      simpa using this.symm
    · have := ha (b y)
      rw [← hb, Equiv.apply_symm_apply] at this
      simpa using this.symm
    · change a ((g i).1 x) = (g' j).1 (a x)
      by_cases c : (g i).1 x = x
      · obtain rfl := (g i).2.2.1 x r c hr
        have : a x = s := by have := (ha x).symm.trans e; simpa using this
        rw [c, this, hs]
      · have := h (some ⟨i, x⟩)
        rw [graft_inner g c, ha, ha] at this
        by_cases c' : (g' j).1 (a x) = a x
        · rw [graft_root g' c'] at this; exact nomatch this
        · rw [graft_inner g' c'] at this; simpa using this

/-- Two trees are copies of each other only if the three trees at the root agree up to their
order. -/
lemma alike_of_graft (h : Alike (graft g) (graft g')) :
    ∃ π : Equiv.Perm (Fin 3), ∀ i, Alike (g i) (g' (π i)) := by
  obtain ⟨σ, h⟩ := alike_iff.mp h
  replace h : ∀ x, σ (graftMap g x) = graftMap g' (σ x) := h
  have h' : ∀ x, σ.symm (graftMap g' x) = graftMap g (σ.symm x) := fun x => by
    rw [Equiv.symm_apply_eq, h, Equiv.apply_symm_apply]
  choose a ne ha same using fun i : {i // Nonempty (W i)} => have := i.2; iso_branch h i.1
  choose b ne' hb _ using fun j : {j // Nonempty (W' j)} => have := j.2; iso_branch h' j.1
  have ia : Injective fun i => (⟨a i, ne i⟩ : {j // Nonempty (W' j)}) := fun i i' e => by
    have e : a i = a i' := congrArg Subtype.val e
    obtain ⟨y⟩ := ne i
    obtain ⟨x, hx⟩ := ha i y
    obtain ⟨x', hx'⟩ : ∃ x' : W i', σ (some ⟨i', x'⟩) = some ⟨a i, y⟩ := by
      have := ha i'; rw [← e] at this; exact this y
    have := σ.injective (hx.trans hx'.symm)
    simp only [Option.some.injEq, Sigma.mk.injEq] at this
    exact Subtype.ext this.1
  have ib : Injective fun j => (⟨b j, ne' j⟩ : {i // Nonempty (W i)}) := fun j j' e => by
    have e : b j = b j' := congrArg Subtype.val e
    obtain ⟨y⟩ := ne' j
    obtain ⟨x, hx⟩ := hb j y
    obtain ⟨x', hx'⟩ : ∃ x' : W' j', σ.symm (some ⟨j', x'⟩) = some ⟨b j, y⟩ := by
      have := hb j'; rw [← e] at this; exact this y
    have := σ.symm.injective (hx.trans hx'.symm)
    simp only [Option.some.injEq, Sigma.mk.injEq] at this
    exact Subtype.ext this.1
  let e := Equiv.ofBijective _ (ia.bijective_of_nat_card_le (Nat.card_le_card_of_injective _ ib))
  refine ⟨e.extendSubtype, fun i => ?_⟩
  by_cases hi : Nonempty (W i)
  · rw [e.extendSubtype_apply_of_mem i hi]
    exact same ⟨i, hi⟩
  · -- empty trees correspond to empty trees
    have hj := e.extendSubtype_not_mem i hi
    have := not_nonempty_iff.mp hi
    have := not_nonempty_iff.mp hj
    exact alike_iff.mpr ⟨Equiv.equivOfIsEmpty _ _, fun x => isEmptyElim x⟩

end graft

/-! ### Every tree is a root with three trees -/

/-- A nonempty tree is a root with three trees, some of which can be empty. -/
lemma exists_graft [Nonempty U] (f : branches.Str U) :
    ∃ (W : Fin 3 → Type) (_ : ∀ i, Finite (W i)) (g : ∀ i, branches.Str (W i)),
      Alike (graft g) f := by
  obtain ⟨f, good, one, small⟩ := f
  obtain ⟨o, ho⟩ := exists_root good
  -- number the children of the root
  obtain ⟨ι, hι⟩ : ∃ ι : U → Fin 3, Set.InjOn ι (below f o) := by
    have := Fintype.ofFinite (below f o)
    have h : Fintype.card (below f o) ≤ Fintype.card (Fin 3) := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Fintype.card_fin]; exact small o
    obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le h
    refine ⟨fun x => if h : x ∈ below f o then j ⟨x, h⟩ else 0, fun x hx y hy e => ?_⟩
    simp only [hx, hy, dite_true] at e
    exact congrArg Subtype.val (j.injective e)
  -- cut the edges at the root
  let p : U → U := fun x => if f x = o then x else f x
  have pgood : Good p := by
    intro P base step
    refine good P (fun x hx => base x ?_) fun x hx ih => ?_
    · change ite _ _ _ = _; rw [hx, ite_self]
    · by_cases c : f x = o
      · exact base x (ite_eq_left c)
      · have e : p x = f x := ite_eq_right c
        exact step x (by rwa [e]) (by rwa [e])
  obtain ⟨r, _, hr, hr'⟩ := roots pgood
  let c : U → Fin 3 := fun x => ι (r x)
  let W : Fin 3 → Type := fun i => {x : U // x ≠ o ∧ c x = i}
  have stay {i} (x : W i) : p x.1 ≠ o ∧ c (p x.1) = i := by
    refine ⟨fun h => ?_, (congrArg ι (hr' x.1)).trans x.2.2⟩
    by_cases e : f x.1 = o
    · exact x.2.1 ((ite_eq_left e).symm.trans h)
    · exact e ((ite_eq_right e).symm.trans h)
  let g₀ (i) : W i → W i := fun x => ⟨p x.1, stay x⟩
  have fixed {i} (x : W i) : g₀ i x = x ↔ f x.1 = o := by
    refine ⟨fun h => ?_, fun h => Subtype.ext (ite_eq_left h)⟩
    by_contra e
    have h : p x.1 = x.1 := congrArg Subtype.val h
    exact x.2.1 (one _ _ ((ite_eq_right e).symm.trans h) ho)
  have g₁ (i) : IsBranch (g₀ i) := by
    refine ⟨fun P base step => ?_, fun x y hx hy => ?_, fun x => ?_⟩
    · have := pgood (fun x => ∀ h : x ≠ o ∧ c x = i, P ⟨x, h⟩)
        (fun x hx h => base _ (Subtype.ext hx))
        fun x hx ih h => step _ (fun e => hx (congrArg Subtype.val e)) (ih _)
      exact fun x => this x.1 x.2
    · have hx' := (fixed x).mp hx
      have hy' := (fixed y).mp hy
      have cx : ι x.1 = i := by
        exact (congrArg ι (hr _ (congrArg Subtype.val hx))).symm.trans x.2.2
      have cy : ι y.1 = i := by
        exact (congrArg ι (hr _ (congrArg Subtype.val hy))).symm.trans y.2.2
      exact Subtype.ext (hι ⟨hx', x.2.1⟩ ⟨hy', y.2.1⟩ (cx.trans cy.symm))
    · refine le_trans ?_ (small x.1)
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      rintro _ ⟨y, ⟨hy, ny⟩, rfl⟩
      have hy' : p y.1 = x.1 := congrArg Subtype.val hy
      refine ⟨?_, fun e => ny (Subtype.ext e)⟩
      by_cases e : f y.1 = o
      · exact absurd (Subtype.ext ((ite_eq_left e).symm.trans hy')) ny
      · exact (ite_eq_right e).symm.trans hy'
  obtain ⟨g, hg⟩ : ∃ g : ∀ i, branches.Str (W i), ∀ i x, (g i).1 x = g₀ i x :=
    ⟨fun i => ⟨g₀ i, g₁ i⟩, fun _ _ => rfl⟩
  refine ⟨W, fun i => inferInstance, g, ?_⟩
  let total : Option (Σ i, W i) → U := fun z => z.elim o fun z => z.2.1
  refine alike_iff.mpr ⟨Equiv.ofBijective total ⟨?_, fun x => ?_⟩, ?_⟩
  · rintro (_ | ⟨i, x⟩) (_ | ⟨j, y⟩) h
    · rfl
    · exact absurd h.symm y.2.1
    · exact absurd h x.2.1
    · have h : x.1 = y.1 := h
      obtain rfl : i = j := by rw [← x.2.2, ← y.2.2, h]
      rw [Subtype.ext h]
  · by_cases h : x = o
    · exact ⟨none, h.symm⟩
    · exact ⟨some ⟨c x, x, h, rfl⟩, rfl⟩
  · rintro (_ | ⟨i, x⟩)
    · exact ho.symm
    · change total (graftMap g (some ⟨i, x⟩)) = f x.1
      by_cases e : f x.1 = o
      · rw [graft_root g ((hg i x).trans ((fixed x).mpr e))]; exact e.symm
      · rw [graft_inner g fun h => e ((fixed x).mp ((hg i x).symm.trans h)), hg]
        exact ite_eq_right e

/-! ### Multisets of three unlabelled trees -/

/-- The unlabelled structures with `n` points. -/
abbrev Unlabelled (F : Joyal) (n : ℕ) : Type :=
  MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (F.Str (Fin n))

/-- The unlabelled trees with at most three children at each vertex, the empty tree included. -/
abbrev Kinds : Type := Σ n, Unlabelled branches n

/-- A tree of the given kind. -/
def model (t : Kinds) : branches.Str (Fin t.1) := Quotient.out t.2

lemma mk_eq_iff {F : Joyal} {n : ℕ} {a b : F.Str (Fin n)} :
    (Quotient.mk _ a : Unlabelled F n) = Quotient.mk _ b ↔ Alike a b := by
  rw [Quotient.eq, MulAction.orbitRel_apply]
  exact ⟨fun ⟨σ, h⟩ => Alike.symm ⟨σ, h⟩, fun h => h.symm⟩

lemma model_alike {n : ℕ} (a : branches.Str (Fin n)) :
    Alike (model ⟨n, Quotient.mk _ a⟩) a := mk_eq_iff.mp (Quotient.out_eq _)

lemma eq_of_model {s t : Kinds} (h : Alike (model s) (model t)) : s = t := by
  obtain ⟨m, s⟩ := s
  obtain ⟨n, t⟩ := t
  obtain rfl : m = n := by
    obtain ⟨σ, _⟩ := h
    simpa using Nat.card_congr σ
  refine Sigma.ext rfl (heq_of_eq ?_)
  rw [← Quotient.out_eq s, ← Quotient.out_eq t]
  exact mk_eq_iff.mpr h

lemma model_of_eq {s t : Kinds} (h : s = t) : Alike (model s) (model t) := by
  subst h; exact ⟨Equiv.refl _, branches.map_id _⟩

lemma exists_kind (f : branches.Str U) : ∃ t : Kinds, t.1 = Nat.card U ∧ Alike (model t) f :=
  ⟨⟨Nat.card U, Quotient.mk _ (branches.map (Finite.equivFin U) f)⟩, rfl,
    (model_alike _).trans (Alike.symm ⟨_, rfl⟩)⟩

/-- Triples of unlabelled trees with `n` vertices in total. -/
abbrev Triples (n : ℕ) : Type := {t : Fin 3 → Kinds // ∑ i, (t i).1 = n}

/-- The symmetric group permutes the entries. -/
instance (n : ℕ) : MulAction (Equiv.Perm (Fin 3)) (Triples n) where
  smul π t := ⟨t.1 ∘ π.symm, (Equiv.sum_comp π.symm fun i => (t.1 i).1).trans t.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

lemma smul_apply {n : ℕ} (π : Equiv.Perm (Fin 3)) (t : Triples n) (i) :
    (π • t).1 i = t.1 (π.symm i) := rfl

/-- Number the vertices, with the root. -/
lemma numbering {n : ℕ} (t : Triples n) :
    Nonempty (Option (Σ i, Fin (t.1 i).1) ≃ Fin (n + 1)) := by
  refine Finite.card_eq.mp ?_
  rw [Finite.card_option, Nat.card_sigma, Nat.card_fin]
  simp only [Nat.card_fin, t.2]

/-- The unlabelled tree with a root and the three given trees. -/
def join {n : ℕ} (t : Triples n) : Unlabelled branches (n + 1) :=
  Quotient.mk _ (branches.map (numbering t).some (graft fun i => model (t.1 i)))

lemma join_eq_iff {n : ℕ} (s t : Triples n) :
    join s = join t ↔ ∃ π : Equiv.Perm (Fin 3), π • s = t := by
  rw [join, join, mk_eq_iff]
  constructor
  · intro h
    obtain ⟨π, h⟩ := alike_of_graft ((Alike.trans ⟨_, rfl⟩ h).trans (Alike.symm ⟨_, rfl⟩))
    refine ⟨π, Subtype.ext (funext fun i => ?_)⟩
    rw [smul_apply, eq_of_model (h (π.symm i)), Equiv.apply_symm_apply]
  · rintro ⟨π, rfl⟩
    refine (Alike.trans (Alike.symm ⟨_, rfl⟩) (graft_alike _ _ π fun i => ?_)).trans ⟨_, rfl⟩
    exact model_of_eq (congrArg s.1 (Equiv.symm_apply_apply π i)).symm

lemma join_surjective (n : ℕ) : Surjective (join : Triples n → _) := by
  intro q
  induction q using Quotient.inductionOn with
  | _ f =>
    obtain ⟨W, _, g, h⟩ := exists_graft f
    choose t ht ht' using fun i => exists_kind (g i)
    have sum : ∑ i, (t i).1 = n := by
      obtain ⟨σ, _⟩ := h
      have := Nat.card_congr σ
      rw [Finite.card_option, Nat.card_sigma, Nat.card_fin] at this
      simp only [ht]
      omega
    refine ⟨⟨t, sum⟩, mk_eq_iff.mpr ?_⟩
    exact ((Alike.symm ⟨_, rfl⟩).trans (graft_alike _ _ 1 ht')).trans h

/-- Step 1. The unlabelled trees with `n + 1` vertices are the orbits of `S_3` on the triples of
unlabelled trees, some of which can be empty, with `n` vertices in total. -/
theorem card_orbits (n : ℕ) :
    Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 3)) (Triples n)) =
      Nat.card (Unlabelled branches (n + 1)) := by
  refine Nat.card_congr (Equiv.ofBijective (Quotient.lift join fun s t h => ?_) ⟨?_, ?_⟩)
  · obtain ⟨π, h⟩ := MulAction.orbitRel_apply.mp h
    exact ((join_eq_iff t s).mpr ⟨π, h⟩).symm
  · rintro ⟨s⟩ ⟨t⟩ h
    obtain ⟨π, h⟩ := (join_eq_iff s t).mp h
    exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨π⁻¹, by
      change π⁻¹ • t = s
      rw [← h, inv_smul_smul]⟩)
  · intro q
    obtain ⟨t, ht⟩ := join_surjective n q
    exact ⟨Quotient.mk _ t, ht⟩

end
end Arche.Lessons.Species.Branches
