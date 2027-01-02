import Mathlib.CategoryTheory.Yoneda
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.UpperLower.Basic
import Mathlib.Tactic

/-!
# Lists without an object among the fractions

`cut` certifies `x.cat.looks.cut.solution`.

The ordered set `ℚ` is the category of Mathlib with one arrow `p ⟶ q` if `p ≤ q` and none
otherwise. A presheaf is a functor `ℚᵒᵖ ⥤ Type`, and `y(q)` is `yoneda.obj q`.
-/

namespace Arche.Lessons.Next.N6Looks.Cut

open CategoryTheory Opposite

/-- Each set of the presheaf has at most one element. -/
def Thin (P : ℚᵒᵖ ⥤ Type) : Prop := ∀ q : ℚ, Subsingleton (P.obj (op q))

/-- The set `D` of the fractions at which the presheaf is not empty. -/
def support (P : ℚᵒᵖ ⥤ Type) : Set ℚ := {q | Nonempty (P.obj (op q))}

/-! ## Step 1: lower sets -/

/-- If `p ≤ q`, then `P` gives a map from `P(q)` to `P(p)`. -/
theorem support_lower (P : ℚᵒᵖ ⥤ Type) : IsLowerSet (support P) :=
  fun _ _ hpq ⟨x⟩ => ⟨P.map (homOfLE hpq).op x⟩

/-- The presheaf with one element at each `q ∈ D` and none at the others. -/
def ofLower (D : Set ℚ) (hD : IsLowerSet D) : ℚᵒᵖ ⥤ Type where
  obj q := PLift (q.unop ∈ D)
  map f := ↾fun x => ⟨hD (leOfHom f.unop) x.down⟩
  map_id _ := by ext; exact Subsingleton.elim _ _
  map_comp _ _ := by ext; exact Subsingleton.elim _ _

theorem ofLower_thin (D : Set ℚ) (hD : IsLowerSet D) : Thin (ofLower D hD) :=
  fun q => inferInstanceAs (Subsingleton (PLift (q ∈ D)))

theorem support_ofLower (D : Set ℚ) (hD : IsLowerSet D) : support (ofLower D hD) = D :=
  Set.ext fun _ => ⟨fun ⟨x⟩ => x.down, fun h => ⟨⟨h⟩⟩⟩

/-- Two presheaves of this kind are isomorphic exactly if they have the same `D`. -/
theorem iso_iff {P P' : ℚᵒᵖ ⥤ Type} (hP : Thin P) (hP' : Thin P') :
    Nonempty (P ≅ P') ↔ support P = support P' := by
  constructor
  · rintro ⟨e⟩
    ext q
    exact ⟨fun ⟨x⟩ => ⟨e.hom.app (op q) x⟩, fun ⟨x⟩ => ⟨e.inv.app (op q) x⟩⟩
  · intro h
    have there : ∀ q : ℚᵒᵖ, P.obj q → P'.obj q := fun q x =>
      Classical.choice (show unop q ∈ support P' from h ▸ ⟨x⟩)
    have back : ∀ q : ℚᵒᵖ, P'.obj q → P.obj q := fun q x =>
      Classical.choice (show unop q ∈ support P from h ▸ ⟨x⟩)
    have : ∀ q : ℚᵒᵖ, Subsingleton (P.obj q) := fun q => hP q.unop
    have : ∀ q : ℚᵒᵖ, Subsingleton (P'.obj q) := fun q => hP' q.unop
    exact ⟨{ hom := { app := fun q => ↾(there q)
                      naturality := fun _ _ _ => by ext; exact Subsingleton.elim _ _ }
             inv := { app := fun q => ↾(back q)
                      naturality := fun _ _ _ => by ext; exact Subsingleton.elim _ _ }
             hom_inv_id := by ext; exact Subsingleton.elim _ _
             inv_hom_id := by ext; exact Subsingleton.elim _ _ }⟩

theorem yoneda_thin (q : ℚ) : Thin (yoneda.obj q) :=
  fun p => inferInstanceAs (Subsingleton (p ⟶ q))

/-- The set of `y(q)` is `{p : p ≤ q}`. -/
theorem support_yoneda (q : ℚ) : support (yoneda.obj q) = {p | p ≤ q} :=
  Set.ext fun _ => ⟨fun ⟨f⟩ => leOfHom f, fun h => ⟨homOfLE h⟩⟩

/-- A lower set is `{p : p ≤ q}` exactly if `q` is its largest element. -/
theorem eq_iff_greatest {D : Set ℚ} (hD : IsLowerSet D) (q : ℚ) :
    D = {p | p ≤ q} ↔ IsGreatest D q := by
  constructor
  · rintro rfl
    exact ⟨le_refl q, fun _ h => h⟩
  · exact fun h => Set.ext fun p => ⟨fun hp => h.2 hp, fun hp => hD hp h.1⟩

/-- `P` is isomorphic to `y(q)` exactly if `q` is the largest element of its set. -/
theorem iso_yoneda_iff {P : ℚᵒᵖ ⥤ Type} (hP : Thin P) (q : ℚ) :
    Nonempty (P ≅ yoneda.obj q) ↔ IsGreatest (support P) q := by
  rw [iso_iff hP (yoneda_thin q), support_yoneda, eq_iff_greatest (support_lower P)]

/-! ## Step 2: the border at the square root of two -/

/-- The set of part (b). -/
def rootTwo : Set ℚ := {q | q ≤ 0 ∨ q ^ 2 < 2}

theorem rootTwo_lower : IsLowerSet rootTwo := by
  intro q p hpq hq
  rcases le_or_gt p 0 with hp | hp
  · exact Or.inl hp
  · rcases hq with hq | hq
    · exact absurd (hp.trans_le hpq) (not_lt.mpr hq)
    · exact Or.inr ((pow_le_pow_left₀ hp.le hpq 2).trans_lt hq)

/-- The two equations for `q' = (2q + 2)/(q + 2)`. -/
theorem step_equations {q : ℚ} (hq : 0 < q) :
    (2 * q + 2) / (q + 2) - q = (2 - q ^ 2) / (q + 2) ∧
    ((2 * q + 2) / (q + 2)) ^ 2 - 2 = 2 * (q ^ 2 - 2) / (q + 2) ^ 2 := by
  have : q + 2 ≠ 0 := by positivity
  constructor <;> field_simp <;> ring

theorem rootTwo_no_greatest (q : ℚ) : ¬ IsGreatest rootTwo q := by
  rintro ⟨hq, hmax⟩
  rcases le_or_gt q 0 with h0 | h0
  · have h1 : (1 : ℚ) ∈ rootTwo := Or.inr (by norm_num)
    linarith [hmax h1]
  · have h2 : q ^ 2 < 2 := hq.resolve_left (not_le.mpr h0)
    obtain ⟨e1, e2⟩ := step_equations h0
    have pos : (0 : ℚ) < q + 2 := by linarith
    have larger : 0 < (2 * q + 2) / (q + 2) - q := by
      rw [e1]; exact div_pos (by linarith) pos
    have inside : ((2 * q + 2) / (q + 2)) ^ 2 - 2 < 0 := by
      rw [e2]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)
    have hmem : (2 * q + 2) / (q + 2) ∈ rootTwo := Or.inr (by linarith)
    linarith [hmax hmem]

/-! ## Step 3: the lemma -/

/-- The lemma for a presheaf of this kind: the elements of `P(q)` correspond to the natural
transformations from `y(q)`, and there is one, and then only one, exactly if every `p ≤ q` lies in
the set. -/
theorem lemma_for_sets {P : ℚᵒᵖ ⥤ Type} (hP : Thin P) (q : ℚ) :
    Nonempty (P.obj (op q) ≃ (yoneda.obj q ⟶ P)) ∧
    (Nonempty (yoneda.obj q ⟶ P) ↔ {p | p ≤ q} ⊆ support P) ∧
    Subsingleton (yoneda.obj q ⟶ P) ∧
    (q ∈ support P ↔ {p | p ≤ q} ⊆ support P) := by
  have : ∀ r : ℚᵒᵖ, Subsingleton (P.obj r) := fun r => hP r.unop
  have key : Nonempty (yoneda.obj q ⟶ P) ↔ {p | p ≤ q} ⊆ support P := by
    constructor
    · rintro ⟨α⟩ p hp
      exact ⟨α.app (op p) (homOfLE hp)⟩
    · intro h
      exact ⟨{ app := fun p => ↾fun f => Classical.choice (h (leOfHom f))
               naturality := fun _ _ _ => by ext; exact Subsingleton.elim _ _ }⟩
  refine ⟨⟨yonedaEquiv.symm⟩, key, ⟨fun α β => by ext; exact Subsingleton.elim _ _⟩, ?_⟩
  exact (yonedaEquiv (X := q) (F := P)).symm.nonempty_congr.trans key

/-! ## Step 4: real numbers -/

/-- The sets of part (d). -/
def IsCut (D : Set ℚ) : Prop :=
  D.Nonempty ∧ D ≠ Set.univ ∧ IsLowerSet D ∧ ¬ ∃ q, IsGreatest D q

theorem isCut_of_real (r : ℝ) : IsCut {q : ℚ | (q : ℝ) < r} := by
  refine ⟨exists_rat_lt r, fun h => ?_, fun q p hpq hq => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := exists_rat_gt r
    have : b ∈ {q : ℚ | (q : ℝ) < r} := h ▸ Set.mem_univ b
    exact lt_asymm hb this
  · have hq' : (q : ℝ) < r := hq
    exact (Rat.cast_le.mpr hpq).trans_lt hq'
  · rintro ⟨q, hq, hmax⟩
    obtain ⟨q', h1, h2⟩ := exists_rat_btwn (show (q : ℝ) < r from hq)
    exact absurd (hmax h2) (not_le.mpr (Rat.cast_lt.mp h1))

theorem real_of_isCut {D : Set ℚ} (hD : IsCut D) : ∃ r : ℝ, D = {q : ℚ | (q : ℝ) < r} := by
  obtain ⟨hne, huniv, hlow, hmax⟩ := hD
  obtain ⟨b, hb⟩ := (Set.ne_univ_iff_exists_notMem D).mp huniv
  -- a fraction outside `D` is larger than all elements of `D`
  have hbound : ∀ q ∈ D, q < b := fun q hq => not_le.mp fun h => hb (hlow h hq)
  -- the least upper bound
  obtain ⟨r, hr⟩ := Real.exists_isLUB (s := (fun q : ℚ => (q : ℝ)) '' D) (hne.image _)
    ⟨b, by rintro _ ⟨q, hq, rfl⟩; exact Rat.cast_le.mpr (hbound q hq).le⟩
  refine ⟨r, Set.ext fun q => ⟨fun hq => ?_, fun hq => ?_⟩⟩
  · have : ∃ q' ∈ D, q < q' := by
      by_contra h
      push Not at h
      exact hmax ⟨q, hq, h⟩
    obtain ⟨q', hq', hlt⟩ := this
    exact (Rat.cast_lt.mpr hlt).trans_le (hr.1 ⟨q', hq', rfl⟩)
  · obtain ⟨_, ⟨q', hq', rfl⟩, hlt⟩ := (lt_isLUB_iff hr).mp (show (q : ℝ) < r from hq)
    exact hlow (Rat.cast_lt.mp hlt).le hq'

/-- Certifies `x.cat.looks.cut.solution`. (a) The presheaves on `ℚ` with at most one element at each
fraction give lower sets, every lower set occurs, two of them are isomorphic exactly if the sets are
equal, and such a presheaf is `y(q)` exactly if `q` is the largest element of its set. (b) The set at
the square root of two is a lower set and belongs to no `y(q)`. (c) The lemma: `q ∈ D` exactly if
`{p : p ≤ q} ⊆ D`, by the natural transformations `y(q) ⟶ P`. (d) The sets that are not empty, not
everything, lower and without a largest element are exactly the sets `{q : q < r}` with `r` real. -/
theorem cut :
    ((∀ P : ℚᵒᵖ ⥤ Type, Thin P → IsLowerSet (support P)) ∧
      (∀ D : Set ℚ, IsLowerSet D → ∃ P : ℚᵒᵖ ⥤ Type, Thin P ∧ support P = D) ∧
      (∀ P P' : ℚᵒᵖ ⥤ Type, Thin P → Thin P' →
        (Nonempty (P ≅ P') ↔ support P = support P')) ∧
      ∀ (P : ℚᵒᵖ ⥤ Type) (q : ℚ), Thin P →
        (Nonempty (P ≅ yoneda.obj q) ↔ IsGreatest (support P) q)) ∧
    (IsLowerSet {q : ℚ | q ≤ 0 ∨ q ^ 2 < 2} ∧
      (¬ ∃ q, IsGreatest {q : ℚ | q ≤ 0 ∨ q ^ 2 < 2} q) ∧
      ∀ P : ℚᵒᵖ ⥤ Type, support P = {q : ℚ | q ≤ 0 ∨ q ^ 2 < 2} →
        ¬ ∃ q : ℚ, Nonempty (P ≅ yoneda.obj q)) ∧
    (∀ (P : ℚᵒᵖ ⥤ Type) (q : ℚ), Thin P →
      Nonempty (P.obj (op q) ≃ (yoneda.obj q ⟶ P)) ∧
      (Nonempty (yoneda.obj q ⟶ P) ↔ {p | p ≤ q} ⊆ support P) ∧
      Subsingleton (yoneda.obj q ⟶ P) ∧
      (q ∈ support P ↔ {p | p ≤ q} ⊆ support P)) ∧
    ∀ D : Set ℚ, (D.Nonempty ∧ D ≠ Set.univ ∧ IsLowerSet D ∧ ¬ ∃ q, IsGreatest D q) ↔
      ∃ r : ℝ, D = {q : ℚ | (q : ℝ) < r} := by
  refine ⟨⟨fun P _ => support_lower P,
      fun D hD => ⟨ofLower D hD, ofLower_thin D hD, support_ofLower D hD⟩,
      fun _ _ => iso_iff, fun _ q hP => iso_yoneda_iff hP q⟩,
    ⟨rootTwo_lower, fun ⟨q, hq⟩ => rootTwo_no_greatest q hq, ?_⟩,
    fun _ q hP => lemma_for_sets hP q,
    fun D => ⟨real_of_isCut, fun ⟨r, hr⟩ => hr ▸ isCut_of_real r⟩⟩
  rintro P hP ⟨q, ⟨e⟩⟩
  have thin : Thin P := fun p => ⟨fun x x' => by
    have := yoneda_thin q p
    have h := congrArg (e.inv.app (op p))
      (Subsingleton.elim (e.hom.app (op p) x) (e.hom.app (op p) x'))
    simpa using h⟩
  have := (iso_yoneda_iff thin q).mp ⟨e⟩
  rw [hP] at this
  exact rootTwo_no_greatest q this

end Arche.Lessons.Next.N6Looks.Cut
