import Arche.Lessons.Species.Markings
import Arche.Lessons.Species.Molecular

/-!
A tree with an edge removed, and a rooted tree with the root removed. The pieces are rooted trees.
All trees are given by their parent maps.
-/

namespace Arche.Lessons.Species.EdgeCuts
open Shared Shared.Joyal Graphs.Pitman ParentMaps Markings Molecular Function SimpleGraph
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false

variable {U V : Type} [Finite U] [Finite V]

/-! ### Parent maps on a part -/

/-- The restriction of a parent map to a set of vertices that it preserves. -/
def onPart (f : U → U) (S : Set U) (h : ∀ x ∈ S, f x ∈ S) : S → S := fun x => ⟨f x, h x x.2⟩

lemma onPart_good {f : U → U} (hf : Good f) (S : Set U) (h : ∀ x ∈ S, f x ∈ S) :
    Good (onPart f S h) := fun P base step x =>
  hf (fun x => ∀ hx : x ∈ S, P ⟨x, hx⟩) (fun _ e _ => base _ (Subtype.ext e))
    (fun x e ih hx => step _ (fun e' => e (congrArg Subtype.val e')) (ih (h x hx))) x.1 x.2

/-! ### Two rooted trees in an order -/

/-- Forests with two roots, the first and the second. -/
def forests₂ : Joyal where
  Str U _ := {t : (U → U) × U × U // Good t.1 ∧ t.2.1 ≠ t.2.2 ∧
    ∀ x, t.1 x = x ↔ x = t.2.1 ∨ x = t.2.2}
  map σ t := ⟨(σ ∘ t.1.1 ∘ σ.symm, σ t.1.2.1, σ t.1.2.2), good_conj σ t.2.1,
    σ.injective.ne t.2.2.1, fun x => by
      rw [← Equiv.symm_apply_eq, ← Equiv.symm_apply_eq, ← t.2.2.2]
      exact (Equiv.eq_symm_apply σ).symm⟩
  fin _ _ := inferInstance
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- Join the second root to the first. -/
lemma link_oneRoot (t : forests₂.Str U) :
    OneRoot (update t.1.1 t.1.2.2 t.1.2.1) t.1.2.1 := by
  obtain ⟨⟨f, u, v⟩, good, ne, fix⟩ := t
  obtain ⟨r, _, hr, hr'⟩ := roots good
  have hv : f v = v := (fix v).mpr (.inr rfl)
  have hu : f u = u := (fix u).mpr (.inl rfl)
  refine ⟨(insertGood good hr hr' hv ne).mpr (by rw [hr u hu]; exact ne), fun x => ?_⟩
  change update f v u x = x ↔ x = u
  by_cases h : x = v
  · subst h
    rw [update_self]
    exact ⟨fun e => e.symm, fun e => e.symm⟩
  · rw [update_of_ne h, fix]
    exact or_iff_left h

/-- A tree with a directed edge `u → v` is the same as two rooted trees with the roots `u` and `v`:
remove the edge. -/
def forestsDirected : Iso forests₂ directed :=
  .ofBijective (fun U _ t => ⟨(tree (update t.1.1 t.1.2.2 t.1.2.1), t.1.2), isTree (link_oneRoot t),
      ⟨t.2.2.1, .inr (update_self _ _ _)⟩⟩)
    (fun {U V} _ _ σ t => by
      refine Subtype.ext (Prod.ext ?_ rfl)
      refine Eq.trans ?_ (tree_conj σ (update t.1.1 t.1.2.2 t.1.2.1))
      refine congrArg tree (funext fun x => ?_)
      change update (σ ∘ t.1.1 ∘ σ.symm) (σ t.1.2.2) (σ t.1.2.1) x =
        σ (update t.1.1 t.1.2.2 t.1.2.1 (σ.symm x))
      by_cases h : x = σ t.1.2.2
      · subst h; simp
      · rw [update_of_ne h, update_of_ne (fun e => h ((Equiv.symm_apply_eq σ).mp e))]; rfl)
    fun U _ => by
      constructor
      · rintro s t e
        have e₁ := congrArg (fun z => z.1.1) e
        have e₂ : s.1.2 = t.1.2 := congrArg (fun z => z.1.2) e
        have hs := link_oneRoot s
        have ht := link_oneRoot t
        obtain ⟨⟨f, u, v⟩, good, ne, fix⟩ := s
        obtain ⟨⟨g, u', v'⟩, good', ne', fix'⟩ := t
        obtain ⟨rfl, rfl⟩ : u = u' ∧ v = v' := Prod.mk.inj e₂
        have h : update f v u = update g v u := map_unique hs ht e₁
        have : f = g := by
          funext x
          by_cases hx : x = v
          · subst hx; exact ((fix x).mpr (.inr rfl)).trans ((fix' x).mpr (.inr rfl)).symm
          · have := congrFun h x
            rwa [update_of_ne hx, update_of_ne hx] at this
        subst this; rfl
      · rintro ⟨⟨G, u, v⟩, hG, a⟩
        obtain ⟨f, hf, rfl⟩ := exists_map hG u
        have hv : f v = u := by
          rcases a.2 with e | e
          · exact absurd (hf.fixed.symm.trans e) a.1
          · exact e
        have ne : u ≠ v := a.1
        refine ⟨⟨(update f v v, u, v), eraseGood hf.1 v, ne, fun x => ?_⟩, ?_⟩
        · change update f v v x = x ↔ x = u ∨ x = v
          by_cases h : x = v
          · subst h; simp
          · rw [update_of_ne h, hf.2]; simp [h]
        · refine Subtype.ext (Prod.ext ?_ rfl)
          change tree (update (update f v v) v u) = tree f
          rw [update_idem, ← hv, update_eq_self]

/-- Two parent maps on complementary parts. -/
def paste (S : Set U) (f : S → S) (g : (Sᶜ : Set U) → (Sᶜ : Set U)) : U → U :=
  fun x => if h : x ∈ S then f ⟨x, h⟩ else g ⟨x, h⟩

lemma paste_left {S : Set U} {f : S → S} {g : (Sᶜ : Set U) → (Sᶜ : Set U)} (x : S) :
    paste S f g x = f x := dite_eq_left x.2

lemma paste_right {S : Set U} {f : S → S} {g : (Sᶜ : Set U) → (Sᶜ : Set U)} (x : (Sᶜ : Set U)) :
    paste S f g x = g x := dite_eq_right x.2

lemma paste_good {S : Set U} {f : S → S} {g : (Sᶜ : Set U) → (Sᶜ : Set U)} (hf : Good f)
    (hg : Good g) : Good (paste S f g) := by
  intro P base step x
  by_cases h : x ∈ S
  · refine hf (fun x => P x) (fun x e => base _ ?_) (fun x e ih => step _ ?_ ?_) ⟨x, h⟩
    · rw [paste_left, e]
    · rw [paste_left]; exact fun e' => e (Subtype.ext e')
    · rwa [paste_left]
  · refine hg (fun x => P x) (fun x e => base _ ?_) (fun x e ih => step _ ?_ ?_) ⟨x, h⟩
    · rw [paste_right, e]
    · rw [paste_right]; exact fun e' => e (Subtype.ext e')
    · rwa [paste_right]

lemma top_map (σ : U ≃ V) (f : maps.Str U) : top (maps.map σ f) = σ (top f) :=
  top_eq _ (by
    change σ (f.1 (σ.symm (σ (top f)))) = _
    rw [Equiv.symm_apply_apply, (top_spec f).fixed])

/-- `A · A`: two rooted trees with together the vertices `U`, in this order. -/
def productForests : Iso (mul maps maps) forests₂ :=
  .ofBijective (fun U _ t => ⟨(paste t.1 t.2.1.1 t.2.2.1, (top t.2.1 : t.1).1,
      (top t.2.2 : (t.1ᶜ : Set U)).1),
      paste_good (top_spec _).1 (top_spec _).1, fun e =>
        (top t.2.2).2 (Set.mem_of_eq_of_mem (Eq.symm e) (top t.2.1).2), fun x => by
        change paste _ _ _ x = x ↔ x = (top t.2.1 : t.1).1 ∨ x = (top t.2.2 : (t.1ᶜ : Set U)).1
        by_cases h : x ∈ t.1
        · have n : x ≠ (top t.2.2 : (t.1ᶜ : Set U)).1 := fun e => (top t.2.2).2 (e ▸ h)
          rw [or_iff_left n, paste_left ⟨x, h⟩]
          exact (Subtype.ext_iff (a1 := t.2.1.1 ⟨x, h⟩) (a2 := ⟨x, h⟩)).symm.trans
            (((top_spec t.2.1).2 _).trans Subtype.ext_iff)
        · have n : x ≠ (top t.2.1 : t.1).1 := fun e => h (e ▸ (top t.2.1).2)
          rw [or_iff_right n, paste_right ⟨x, h⟩]
          exact (Subtype.ext_iff (a1 := t.2.2.1 ⟨x, h⟩) (a2 := ⟨x, h⟩)).symm.trans
            (((top_spec t.2.2).2 _).trans Subtype.ext_iff)⟩)
    (fun {U V} _ _ σ t => by
      refine Subtype.ext (Prod.ext (funext fun x => ?_) (Prod.ext ?_ ?_))
      · change paste _ _ _ x = σ (paste _ _ _ (σ.symm x))
        by_cases h : σ.symm x ∈ t.1
        · exact (paste_left (S := σ.symm ⁻¹' t.1) ⟨x, h⟩).trans
            (congrArg σ (paste_left ⟨_, h⟩)).symm
        · exact (paste_right (S := σ.symm ⁻¹' t.1) ⟨x, h⟩).trans
            (congrArg σ (paste_right ⟨_, h⟩)).symm
      · exact congrArg Subtype.val (top_map (restrict σ t.1) t.2.1)
      · exact congrArg Subtype.val (top_map (restrict σ t.1ᶜ) t.2.2))
    fun U _ => by
      constructor
      · rintro ⟨S, f, g⟩ ⟨T, f', g'⟩ e
        have e₀ := congrArg Subtype.val e
        have e₁ : paste S f.1 g.1 = paste T f'.1 g'.1 := congrArg Prod.fst e₀
        have e₂ : ((top f : S) : U) = top f' := congrArg (fun z => z.2.1) e₀
        have e₃ : ((top g : (Sᶜ : Set U)) : U) = top g' := congrArg (fun z => z.2.2) e₀
        -- the first part contains the vertices with the first root
        have sub : S = T := by
          ext x
          refine (paste_good (top_spec f).1 (top_spec g).1) (fun x => x ∈ S ↔ x ∈ T)
            (fun x hx => ?_) (fun x _ ih => ?_) x
          · by_cases h : x ∈ S
            · rw [paste_left ⟨x, h⟩] at hx
              have : (⟨x, h⟩ : S) = top f := ((top_spec f).2 _).mp (Subtype.ext hx)
              have : x = top f' := (congrArg Subtype.val this).trans e₂
              exact iff_of_true h (this ▸ (top f').2)
            · rw [paste_right ⟨x, h⟩] at hx
              have : (⟨x, h⟩ : (Sᶜ : Set U)) = top g := ((top_spec g).2 _).mp (Subtype.ext hx)
              have : x = top g' := (congrArg Subtype.val this).trans e₃
              exact iff_of_false h (this ▸ (top g').2)
          · have hS : paste S f.1 g.1 x ∈ S ↔ x ∈ S := by
              by_cases h : x ∈ S
              · rw [paste_left ⟨x, h⟩]; exact iff_of_true (Subtype.property _) h
              · rw [paste_right ⟨x, h⟩]; exact iff_of_false (g.1 ⟨x, h⟩).2 h
            have hT : paste T f'.1 g'.1 x ∈ T ↔ x ∈ T := by
              by_cases h : x ∈ T
              · rw [paste_left ⟨x, h⟩]; exact iff_of_true (Subtype.property _) h
              · rw [paste_right ⟨x, h⟩]; exact iff_of_false (g'.1 ⟨x, h⟩).2 h
            rw [← hS, ih, e₁, hT]
        subst sub
        have hf : f = f' := Subtype.ext (funext fun x => Subtype.ext (by
          have := congrFun e₁ x; rwa [paste_left, paste_left] at this))
        have hg : g = g' := Subtype.ext (funext fun x => Subtype.ext (by
          have := congrFun e₁ x; rwa [paste_right, paste_right] at this))
        subst hf hg; rfl
      · rintro ⟨⟨f, u, v⟩, good, ne, fix⟩
        have ne : u ≠ v := ne
        have hu : f u = u := (fix u).mpr (.inl rfl)
        have hv : f v = v := (fix v).mpr (.inr rfl)
        obtain ⟨r, h₁, h₂, h₃⟩ := roots good
        have pS : ∀ x ∈ {x | r x = u}, f x ∈ {x | r x = u} := fun x hx => (h₃ x).trans hx
        have pT : ∀ x ∈ {x | r x = u}ᶜ, f x ∈ {x | r x = u}ᶜ := fun x hx e => hx ((h₃ x).symm.trans e)
        have uS : u ∈ {x | r x = u} := h₂ u hu
        have vT : v ∈ {x | r x = u}ᶜ := fun e => ne (Eq.trans (Eq.symm e) (h₂ v hv))
        let a : maps.Str {x | r x = u} := ⟨onPart f _ pS, ⟨u, uS⟩, onPart_good good _ pS, fun x => by
          refine ⟨fun e => Subtype.ext ?_, fun e => e ▸ Subtype.ext hu⟩
          have := (h₂ x.1 (congrArg Subtype.val e)).symm.trans x.2
          exact this⟩
        let b : maps.Str ({x | r x = u}ᶜ : Set U) :=
          ⟨onPart f _ pT, ⟨v, vT⟩, onPart_good good _ pT, fun x => by
          refine ⟨fun e => Subtype.ext ?_, fun e => e ▸ Subtype.ext hv⟩
          have e : f x.1 = x.1 := congrArg Subtype.val e
          rcases (fix x.1).mp e with h | h
          · exact absurd (by rw [Set.mem_ofPred_eq, h]; exact h₂ u hu) x.2
          · exact h⟩
        refine ⟨⟨{x | r x = u}, a, b⟩, Subtype.ext (Prod.ext (funext fun x => ?_) (Prod.ext ?_ ?_))⟩
        · by_cases h : x ∈ {x | r x = u}
          · exact paste_left (⟨x, h⟩ : {x | r x = u})
          · exact paste_right (⟨x, h⟩ : ({x | r x = u}ᶜ : Set U))
        · exact congrArg Subtype.val (top_eq a (x := ⟨u, uS⟩) (Subtype.ext hu))
        · exact congrArg Subtype.val (top_eq b (x := ⟨v, vT⟩) (Subtype.ext hv))

end
end Arche.Lessons.Species.EdgeCuts
