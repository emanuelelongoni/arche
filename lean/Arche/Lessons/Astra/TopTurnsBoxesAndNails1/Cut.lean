import Arche.Lessons.SurfaceWords.PathValues
import Mathlib.Topology.Subpath
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false
namespace Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Cut

open Set unitInterval Arche.Lessons.SurfaceWords.PathValues

variable {X : Set ℂ} {G : Type*} [Group G] {b : X}

/-- Cut between the first two crossings of a nonempty suffix.
Each cut is in the safe region. For the last crossing continue to the endpoint. -/
private theorem suffix (γ : Path b b) (Φ : Val X G) (ts : List I) (label : I → G)
    (single : ∀ u t v : I, u < t → t < v → t ∈ ts →
      (∀ s ∈ ts, s ∈ Icc u v → s = t) → Φ.val (γ.subpath u v) = label t)
    (last : ∀ t ∈ ts, t < 1)
    (l : List I) (u : I) (ne : l ≠ []) (hs : l.Pairwise (· < ·))
    (start : ∀ t ∈ l, u < t) (rem : ∀ t, t ∈ l ↔ t ∈ ts ∧ u ≤ t) :
    Φ.val (γ.subpath u 1) = (l.map label).prod := by
  induction l generalizing u with
  | nil => contradiction
  | cons t l ih =>
    have ht := (rem t).mp (List.mem_cons_self ..)
    have hut := start t (List.mem_cons_self ..)
    obtain ⟨hl, hs⟩ := List.pairwise_cons.mp hs
    cases l with
    | nil =>
      rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      apply single u t 1 hut (last t ht.1) ht.1
      intro s hst hsu
      simpa using (rem s).mpr ⟨hst, hsu.1⟩
    | cons t' l =>
      obtain ⟨w, htw, hwt⟩ := exists_between (hl t' (List.mem_cons_self ..))
      have right : ∀ s ∈ t' :: l, w < s := by
        intro s hs'
        rcases List.mem_cons.mp hs' with rfl | hm
        · exact hwt
        · exact hwt.trans ((List.pairwise_cons.mp hs).1 _ hm)
      have left : Φ.val (γ.subpath u w) = label t := by
        apply single u t w hut htw ht.1
        intro s hst hsw
        rcases List.mem_cons.mp ((rem s).mpr ⟨hst, hsw.1⟩) with he | hm
        · exact he
        · exact (hsw.2.not_gt (right s hm)).elim
      have tail : ∀ s, s ∈ t' :: l ↔ s ∈ ts ∧ w ≤ s := by
        intro s
        constructor
        · intro hm
          exact ⟨((rem s).mp (List.mem_cons_of_mem _ hm)).1, (right s hm).le⟩
        · rintro ⟨hst, hws⟩
          have hus := (hut.trans htw).le.trans hws
          rcases List.mem_cons.mp ((rem s).mpr ⟨hst, hus⟩) with he | hm
          · exact (htw.not_ge (he ▸ hws)).elim
          · exact hm
      rw [← Φ.homotopic (Path.Homotopic.subpath_trans_subpath γ u w 1),
        Φ.trans, left, ih w (by simp) hs right tail]
      simp only [List.map_cons, List.prod_cons]

/-- Step 3. The trace of the cord is the product of the letters in crossing
order. The empty list uses only the hypothesis on safe paths. -/
theorem spell (W : Set X) (γ : Path b b) (Φ : Val X G) (ts : List I) (label : I → G)
    (hb : b ∈ W) (hs : ts.Pairwise (· < ·)) (ht : ∀ t, γ t ∉ W ↔ t ∈ ts)
    (safe : (∀ t, γ t ∈ W) → Φ.val γ = 1)
    (single : ∀ u t v : I, u < t → t < v → t ∈ ts →
      (∀ s ∈ ts, s ∈ Icc u v → s = t) → Φ.val (γ.subpath u v) = label t) :
    Φ.val γ = (ts.map label).prod := by
  by_cases ne : ts = []
  · subst ts
    apply safe
    intro t
    by_contra h
    exact List.not_mem_nil ((ht t).mp h)
  have last : ∀ t ∈ ts, t < 1 := by
    intro t hm
    exact lt_of_le_of_ne (show t ≤ 1 from t.2.2) fun he =>
      (ht t).mpr hm (by rw [he, γ.target]; exact hb)
  have start : ∀ t ∈ ts, 0 < t := by
    intro t hm
    exact lt_of_le_of_ne (show 0 ≤ t from t.2.1) fun he =>
      (ht t).mpr hm (by rw [← he, γ.source]; exact hb)
  refine Eq.trans (Φ.congr (q := γ.subpath 0 1) ?_)
    (suffix γ Φ ts label single last ts 0 ne hs start ?_)
  · intro t
    rw [Path.subpath_zero_one]
    rfl
  · intro t
    exact ⟨fun hm => ⟨hm, (start _ hm).le⟩, And.left⟩

end Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Cut
