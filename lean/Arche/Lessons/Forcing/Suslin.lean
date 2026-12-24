import Arche.Lessons.Forcing.Linked
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace Arche.Lessons.Forcing.Suslin

open Set Cardinal

universe u
variable {L : Type u} [LinearOrder L]

/-- The nonempty open intervals `(a, b)`. -/
def IsInterval (I : Set L) : Prop := I.Nonempty ∧ ∃ a b, I = Ioo a b

/-- The conditions: nonempty open intervals, ordered by inclusion. -/
abbrev Interval (L : Type u) [LinearOrder L] := {I : Set L // IsInterval I}

/-- `D` meets every nonempty open interval. -/
def MeetsAll (D : Set L) : Prop := ∀ I, IsInterval I → (D ∩ I).Nonempty

/-- A set of pairwise disjoint nonempty open intervals is always countable. -/
def DisjointCountable (L : Type u) [LinearOrder L] : Prop :=
  ∀ S : Set (Set L), (∀ I ∈ S, IsInterval I) → S.PairwiseDisjoint id → S.Countable

theorem interval [DenselyOrdered L] {a b : L} (h : a < b) : IsInterval (Ioo a b) :=
  ⟨nonempty_Ioo.mpr h, a, b, rfl⟩

/-- Step 1, the choice of `a < b < c` such that `(a, c)` contains no earlier `b`. -/
theorem choice [DenselyOrdered L] (no : ¬ ∃ D : Set L, D.Countable ∧ MeetsAll D) :
    ∃ a b c : Omega1 → L, (∀ α, a α < b α ∧ b α < c α) ∧
      ∀ ξ α, ξ < α → b ξ ∉ Ioo (a α) (c α) := by
  obtain ⟨x, hx⟩ := choose_along
    (fun (S : Set (L × L × L)) x => (x.1 < x.2.1 ∧ x.2.1 < x.2.2) ∧
      ∀ y ∈ S, y.2.1 ∉ Ioo x.1 x.2.2) (by
    intro S hS
    have : ¬ MeetsAll ((fun y : L × L × L => y.2.1) '' S) := fun h => no ⟨_, hS.image _, h⟩
    unfold MeetsAll at this
    push Not at this
    obtain ⟨_, ⟨ne, a, c, rfl⟩, h⟩ := this
    obtain ⟨b, ab, bc⟩ := ne
    exact ⟨(a, b, c), ⟨ab, bc⟩, fun y hy k => notMem_empty y.2.1 (h ▸ ⟨mem_image_of_mem _ hy, k⟩)⟩)
  exact ⟨fun α => (x α).1, fun α => (x α).2.1, fun α => (x α).2.2, fun α => (hx α).1,
    fun ξ α l => (hx α).2 _ (mem_image_of_mem x l)⟩

/-- Step 1, the two cases: one of the two pairs of sides is disjoint. -/
theorem apart {a b c a' b' c' : L} (h : b ∉ Ioo a' c') :
    Disjoint (Ioo a b) (Ioo a' b') ∨ Disjoint (Ioo b c) (Ioo b' c') := by
  rcases le_or_gt b a' with l | l
  · exact Or.inl (disjoint_left.mpr fun x hx hy => (hx.2.trans_le l).not_gt hy.1)
  · have k : c' ≤ b := not_lt.mp fun k => h ⟨l, k⟩
    exact Or.inr (disjoint_left.mpr fun x hx hy => (hy.2.trans_le k).not_gt hx.1)

/-- Step 1: part (a). The rectangles `(a, b) × (b, c)`. -/
theorem rectangles [DenselyOrdered L] (no : ¬ ∃ D : Set L, D.Countable ∧ MeetsAll D) :
    ¬ CCC (Interval L × Interval L) ∧
    ∃ R : Set (Set (L × L)), ¬ R.Countable ∧ R.PairwiseDisjoint id ∧
      ∀ r ∈ R, ∃ I J, IsInterval I ∧ IsInterval J ∧ r = I ×ˢ J := by
  obtain ⟨a, b, c, lt, new⟩ := choice no
  have sides (ξ α) (ne : ξ ≠ α) : Disjoint (Ioo (a ξ) (b ξ)) (Ioo (a α) (b α)) ∨
      Disjoint (Ioo (b ξ) (c ξ)) (Ioo (b α) (c α)) := by
    rcases lt_or_gt_of_ne ne with l | l
    · exact apart (new ξ α l)
    · exact (apart (new α ξ l)).imp (fun h => h.symm) fun h => h.symm
  constructor
  · intro ccc
    obtain ⟨ξ, α, ne, ⟨I, J⟩, ⟨i, j⟩, i', j'⟩ := ccc.exists_pair fun α =>
      ((⟨_, interval (lt α).1⟩, ⟨_, interval (lt α).2⟩) : Interval L × Interval L)
    rcases sides ξ α ne with h | h
    · obtain ⟨x, hx⟩ := I.2.1
      exact disjoint_left.mp h (i hx) (i' hx)
    · obtain ⟨x, hx⟩ := J.2.1
      exact disjoint_left.mp h (j hx) (j' hx)
  · let R (α : Omega1) : Set (L × L) := Ioo (a α) (b α) ×ˢ Ioo (b α) (c α)
    have dis (ξ α) (ne : ξ ≠ α) : Disjoint (R ξ) (R α) := disjoint_prod.mpr (sides ξ α ne)
    have full (α) : (R α).Nonempty := (interval (lt α).1).1.prod (interval (lt α).2).1
    have inj : Function.Injective R := fun ξ α e => by
      by_contra ne
      have := dis ξ α ne
      rw [e, disjoint_self] at this
      exact (full α).ne_empty this
    refine ⟨range R, fun h => ?_, ?_, ?_⟩
    · have all : R ⁻¹' range R = Set.univ := preimage_range R
      exact uncountable_omega1.not_countable (countable_univ_iff.mp (all ▸ h.preimage inj))
    · rintro _ ⟨ξ, rfl⟩ _ ⟨α, rfl⟩ ne
      exact dis ξ α fun e => ne (congrArg R e)
    · rintro _ ⟨α, rfl⟩
      exact ⟨_, _, interval (lt α).1, interval (lt α).2, rfl⟩

/-- Step 2: intervals that meet are compatible. -/
theorem compatible_of_meet [DenselyOrdered L] {I J : Interval L} (h : (I.1 ∩ J.1).Nonempty) :
    Compatible I J := by
  obtain ⟨⟨I, _, a, b, rfl⟩, ⟨J, _, c, d, rfl⟩⟩ := I, J
  exact ⟨⟨_, h, _, _, Ioo_inter_Ioo⟩, inter_subset_left, inter_subset_right⟩

theorem ccc_intervals [DenselyOrdered L] (h : DisjointCountable L) : CCC (Interval L) := by
  intro A hA
  refine countable_of_injective_of_countable_image Subtype.val_injective.injOn
    (h (Subtype.val '' A) ?_ ?_)
  · rintro _ ⟨I, _, rfl⟩
    exact I.2
  · rintro _ ⟨I, hI, rfl⟩ _ ⟨J, hJ, rfl⟩ ne
    by_contra k
    exact hA I hI J hJ (fun e => ne (congrArg _ e))
      (compatible_of_meet (not_disjoint_iff_nonempty_inter.mp k))

/-- Step 2: part (b). -/
theorem separable [DenselyOrdered L] (ma : MartinAt.{u} ℵ₁) (h : DisjointCountable L) :
    ∃ D : Set L, D.Countable ∧ MeetsAll D := by
  by_contra no
  exact (rectangles no).1 ((Linked.many_compatible ma (ccc_intervals h)).2 _ (ccc_intervals h))

/-- The remark on the real line. With a countable set `D` as in (b), no ends and suprema, `L` is
isomorphic to `ℝ`: number `D` by `ℚ` in its order (Cantor), and extend by suprema. -/
theorem real_line [DenselyOrdered L] [Nontrivial L] [NoMinOrder L] [NoMaxOrder L]
    (sup : ∀ S : Set L, S.Nonempty → BddAbove S → BddBelow S → ∃ x, IsLUB S x)
    {D : Set L} (cD : D.Countable) (hD : MeetsAll D) : Nonempty (L ≃o ℝ) := by
  have btw {x y : L} (l : x < y) : ∃ d : D, x < d ∧ (d : L) < y := by
    obtain ⟨d, hd, h⟩ := hD _ (interval l)
    exact ⟨⟨d, hd⟩, h⟩
  have := cD.to_subtype
  have below (x : L) : ∃ d : D, (d : L) < x := by
    obtain ⟨y, hy⟩ := exists_lt x
    obtain ⟨d, _, h⟩ := btw hy
    exact ⟨d, h⟩
  have above (x : L) : ∃ d : D, x < d := by
    obtain ⟨y, hy⟩ := exists_gt x
    obtain ⟨d, h, _⟩ := btw hy
    exact ⟨d, h⟩
  have : Nonempty D := (below (Classical.arbitrary L)).nonempty
  have : DenselyOrdered D := ⟨fun x y l => btw l⟩
  have : NoMinOrder D := ⟨fun x => below x⟩
  have : NoMaxOrder D := ⟨fun x => above x⟩
  obtain ⟨e⟩ := Order.iso_of_countable_dense D ℚ
  let V (x : L) : Set ℝ := (fun d : D => (e d : ℝ)) '' {d | (d : L) < x}
  let f (x : L) : ℝ := sSup (V x)
  have le_f {d : D} {x : L} (l : (d : L) < x) : (e d : ℝ) ≤ f x := by
    obtain ⟨c, hc⟩ := above x
    refine le_csSup ⟨(e c : ℝ), ?_⟩ ⟨d, l, rfl⟩
    rintro _ ⟨d', l', rfl⟩
    exact Rat.cast_le.mpr (e.monotone (le_of_lt (show (d' : L) < c from lt_trans l' hc)))
  have f_le {d : D} {x : L} (l : x ≤ d) : f x ≤ (e d : ℝ) := by
    obtain ⟨c, hc⟩ := below x
    refine csSup_le ⟨_, c, hc, rfl⟩ ?_
    rintro _ ⟨d', l', rfl⟩
    exact Rat.cast_le.mpr (e.monotone (le_of_lt (show (d' : L) < d from lt_of_lt_of_le l' l)))
  have mono : StrictMono f := by
    intro x y l
    obtain ⟨c, xc, cy⟩ := btw l
    obtain ⟨d, cd, dy⟩ := btw cy
    calc f x ≤ (e c : ℝ) := f_le xc.le
      _ < (e d : ℝ) := by exact_mod_cast e.strictMono (show c < d from cd)
      _ ≤ f y := le_f dy
  refine ⟨mono.orderIsoOfSurjective f fun r => ?_⟩
  let S : Set L := Subtype.val '' {d : D | (e d : ℝ) < r}
  obtain ⟨q₀, h₀⟩ := exists_rat_lt r
  obtain ⟨q₁, h₁⟩ := exists_rat_gt r
  have s₀ : ((e.symm q₀ : D) : L) ∈ S := ⟨_, by simpa using h₀, rfl⟩
  have up : ((e.symm q₁ : D) : L) ∈ upperBounds S := by
    rintro _ ⟨d, hd, rfl⟩
    have : e d ≤ q₁ := by
      have h : (e d : ℝ) < q₁ := lt_trans (show (e d : ℝ) < r from hd) h₁
      exact_mod_cast h.le
    exact e.le_symm_apply.mpr this
  -- a supremum of the part of `S` from a member on is a supremum of `S`
  obtain ⟨x, hx⟩ := sup (S ∩ Ici _) ⟨_, s₀, le_rfl⟩ ⟨_, fun s hs => up hs.1⟩ ⟨_, fun s hs => hs.2⟩
  have lub : IsLUB S x := by
    refine ⟨fun s hs => ?_, fun y hy => hx.2 fun s hs => hy hs.1⟩
    rcases le_total ((e.symm q₀ : D) : L) s with l | l
    · exact hx.1 ⟨hs, l⟩
    · exact l.trans (hx.1 ⟨s₀, le_rfl⟩)
  refine ⟨x, le_antisymm (not_lt.mp fun l => ?_) (not_lt.mp fun l => ?_)⟩
  · obtain ⟨_, ⟨d, dx, rfl⟩, h⟩ := exists_lt_of_lt_csSup
      (by obtain ⟨c, hc⟩ := below x; exact ⟨_, c, hc, rfl⟩) l
    obtain ⟨_, ⟨d', h', rfl⟩, k⟩ := (lt_isLUB_iff lub).mp dx
    have : (e d : ℝ) < e d' := by exact_mod_cast e.strictMono (show d < d' from k)
    exact (h.trans this).not_gt h'
  · obtain ⟨p, l₁, l₂⟩ := exists_rat_btwn l
    obtain ⟨q, l₃, l₄⟩ := exists_rat_btwn l₂
    have k : ((e.symm p : D) : L) < e.symm q := e.symm.strictMono (by exact_mod_cast l₃)
    have := le_f (k.trans_le (lub.1 ⟨_, by simpa using l₄, rfl⟩))
    rw [e.apply_symm_apply] at this
    exact l₁.not_ge this

/-- `logic.forcing.suslin.proof`. (a) without a countable set that meets all intervals there are
uncountably many disjoint rectangles; (b) under `MA` for `ℵ₁` there is such a countable set, so
there is no Suslin line; with no ends and with suprema the line is then the real line. -/
theorem suslin (L : Type u) [LinearOrder L] [Nontrivial L] [DenselyOrdered L]
    (h : DisjointCountable L) :
    ((¬ ∃ D : Set L, D.Countable ∧ MeetsAll D) →
      ¬ CCC (Interval L × Interval L) ∧
      ∃ R : Set (Set (L × L)), ¬ R.Countable ∧ R.PairwiseDisjoint id ∧
        ∀ r ∈ R, ∃ I J, IsInterval I ∧ IsInterval J ∧ r = I ×ˢ J) ∧
    (MartinAt.{u} ℵ₁ → ∃ D : Set L, D.Countable ∧ MeetsAll D) ∧
    ((∃ D : Set L, D.Countable ∧ MeetsAll D) → NoMinOrder L → NoMaxOrder L →
      (∀ S : Set L, S.Nonempty → BddAbove S → BddBelow S → ∃ x, IsLUB S x) →
      Nonempty (L ≃o ℝ)) :=
  ⟨rectangles, fun ma => separable ma h, fun ⟨_, cD, hD⟩ _ _ sup => real_line sup cD hD⟩

end Arche.Lessons.Forcing.Suslin
