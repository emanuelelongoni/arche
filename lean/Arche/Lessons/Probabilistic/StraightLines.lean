import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! A graph with `n` vertices that is drawn in the plane with straight edges and without crossings
has at most `3 n` edges. The proof does not use faces: each edge is given to the vertex above which
it lies directly, or to its right end if it is the highest edge arriving there, or to its left end
if it is the highest edge starting there. -/

noncomputable section
open Finset
open scoped Classical
namespace Arche.Lessons.Probabilistic.StraightLines

/-- Two lines that change their order between `a` and `b` meet there. -/
lemma meet {k c k' c' a b : ℝ} (hab : a < b) (h1 : k * a + c < k' * a + c')
    (h2 : k' * b + c' < k * b + c) : ∃ x, a < x ∧ x < b ∧ k * x + c = k' * x + c' := by
  have hk : 0 < k - k' := by
    by_contra h
    nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr (sub_nonpos.mp (not_lt.mp h)))]
  refine ⟨(c' - c) / (k - k'), ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hk]; linarith
  · rw [div_lt_iff₀ hk]; linarith
  · have := div_mul_cancel₀ (c' - c) hk.ne'
    linarith

/-- The edge `e ∈ F` is the segment from `l e` to `r e` on the line `y = k e * x + c e`. No vertex
lies inside an edge, and two edges have no common inner point. -/
theorem planar {ε : Type*} (F : Finset ε) (S : Finset (ℝ × ℝ)) (inj : Set.InjOn Prod.fst (S : Set (ℝ × ℝ)))
    (l r : ε → ℝ × ℝ) (k c : ε → ℝ) (hl : ∀ e ∈ F, l e ∈ S) (hr : ∀ e ∈ F, r e ∈ S)
    (lt : ∀ e ∈ F, (l e).1 < (r e).1)
    (el : ∀ e ∈ F, k e * (l e).1 + c e = (l e).2) (er : ∀ e ∈ F, k e * (r e).1 + c e = (r e).2)
    (H1 : ∀ e ∈ F, ∀ w ∈ S, (l e).1 < w.1 → w.1 < (r e).1 → k e * w.1 + c e ≠ w.2)
    (H2 : ∀ e ∈ F, ∀ f ∈ F, e ≠ f → ∀ x, (l e).1 < x → x < (r e).1 → (l f).1 < x → x < (r f).1 →
      k e * x + c e ≠ k f * x + c f) : F.card ≤ 3 * S.card := by
  -- `e` lies directly below the vertex `w`
  let below (e : ε) (w : ℝ × ℝ) : Prop := (l e).1 < w.1 ∧ w.1 < (r e).1 ∧ k e * w.1 + c e < w.2 ∧
    ∀ f ∈ F, (l f).1 < w.1 → w.1 < (r f).1 → k e * w.1 + c e < k f * w.1 + c f →
      w.2 ≤ k f * w.1 + c f
  let T1 (e : ε) : Prop := ∃ w ∈ S, below e w
  let T2 (e : ε) : Prop := ∀ f ∈ F, r f = r e → k e ≤ k f
  let T3 (e : ε) : Prop := ∀ f ∈ F, l f = l e → k f ≤ k e
  -- edges on different lines that are not separated at one place and at another one cross
  have cross {e f : ε} (he : e ∈ F) (hf : f ∈ F) {a b : ℝ} (hab : a < b)
      (h1 : k e * a + c e < k f * a + c f) (h2 : k f * b + c f < k e * b + c e)
      (ha : (l e).1 ≤ a) (hb : b ≤ (r e).1) (ha' : (l f).1 ≤ a) (hb' : b ≤ (r f).1) : False := by
    obtain ⟨x, h3, h4, h5⟩ := meet hab h1 h2
    refine H2 e he f hf ?_ x (by linarith) (by linarith) (by linarith) (by linarith) h5
    rintro rfl; exact lt_irrefl _ h1
  have all : ∀ e ∈ F, T1 e ∨ T2 e ∨ T3 e := by
    intro e he
    by_contra hn
    simp only [not_or] at hn
    obtain ⟨n1, n2, n3⟩ := hn
    simp only [T2, T3, not_forall, not_le] at n2 n3
    obtain ⟨h, hh, hle, hk⟩ := n3
    -- the lowest edge above `e` that arrives at the right end of `e`
    obtain ⟨g₀, hg₀, hre₀, hk₀⟩ := n2
    obtain ⟨g, hg', gmax⟩ := exists_max_image (F.filter fun f => r f = r e ∧ k f < k e) k
      ⟨g₀, mem_filter.mpr ⟨hg₀, hre₀, hk₀⟩⟩
    obtain ⟨hg, hre, hkg⟩ := mem_filter.mp hg'
    have eE := er e he
    have eG := er g hg
    rw [hre] at eG
    have lE := el e he
    have lH := el h hh
    rw [hle] at lH
    have ltE := lt e he
    -- `g` is above `e` to the left of the common end, and `h` is above `e` to the right
    have above x (hx : x < (r e).1) : k e * x + c e < k g * x + c g := by nlinarith
    have above' x (hx : (l e).1 < x) : k e * x + c e < k h * x + c h := by nlinarith
    -- the vertices between `e` and `g`
    let W := S.filter fun w => (l e).1 < w.1 ∧ w.1 < (r e).1 ∧ (l g).1 ≤ w.1 ∧
      k e * w.1 + c e < w.2 ∧ w.2 ≤ k g * w.1 + c g
    have ne : W.Nonempty := by
      rcases lt_or_ge (l e).1 (l g).1 with h1 | h1
      · have a : (l g).1 < (r e).1 := hre ▸ lt g hg
        refine ⟨l g, mem_filter.mpr ⟨hl g hg, h1, a, le_rfl, ?_, (el g hg).ge⟩⟩
        rw [← el g hg]; exact above _ a
      · have ltH : (l e).1 < (r h).1 := hle ▸ lt h hh
        have left : k h * (l e).1 + c h < k g * (l e).1 + c g := by
          rw [lH, ← lE]; exact above _ ltE
        have inside : (r h).1 < (r e).1 := by
          by_contra hc
          refine cross hh hg ltE left ?_ (by rw [hle]) (not_lt.mp hc) h1 (by rw [hre])
          rw [eG, ← eE]; exact above' _ ltE
        refine ⟨r h, mem_filter.mpr ⟨hr h hh, ltH, inside, h1.trans ltH.le, ?_, ?_⟩⟩
        · rw [← er h hh]; exact above' _ ltH
        · rw [← er h hh]
          by_contra hc
          exact cross hh hg ltH left (not_le.mp hc) (by rw [hle]) le_rfl h1 (by rw [hre]; exact inside.le)
    obtain ⟨w, hw, wmax⟩ := exists_max_image W Prod.fst ne
    obtain ⟨hwS, w1, w2, w3, w4, w5⟩ := mem_filter.mp hw
    refine n1 ⟨w, hwS, w1, w2, w4, fun f hf f1 f2 f3 => ?_⟩
    by_contra f4
    have f5 : k f * w.1 + c f < k g * w.1 + c g := (not_le.mp f4).trans_le w5
    have eF := er f hf
    rcases lt_trichotomy (r f).1 (r e).1 with d | d | d
    · -- the right end of `f` would be another vertex between `e` and `g`
      have hd : r f ∈ W := by
        refine mem_filter.mpr ⟨hr f hf, w1.trans f2, d, w3.trans f2.le, ?_, ?_⟩
        · by_contra hc
          have hne := H1 e he (r f) (hr f hf) (w1.trans f2) d
          have hlt : (r f).2 < k e * (r f).1 + c e := lt_of_le_of_ne (not_lt.mp hc) hne.symm
          rw [← eF] at hlt
          exact cross he hf f2 f3 hlt w1.le d.le f1.le le_rfl
        · by_contra hc
          rw [← eF] at hc
          exact cross hf hg f2 f5 (not_le.mp hc) f1.le le_rfl w3 (by rw [hre]; exact d.le)
      exact absurd (wmax _ hd) (not_le.mpr f2)
    · -- `f` would arrive at the same end between `e` and `g`
      have same : r f = r e := inj (hr f hf) (hr e he) d
      rw [same] at eF
      have k1 : k f < k e := by nlinarith
      have k2 : k g < k f := by nlinarith
      exact absurd (gmax f (mem_filter.mpr ⟨hf, same, k1⟩)) (not_le.mpr k2)
    · -- `f` would pass above or below the right end of `e`
      rcases lt_or_gt_of_ne (H1 f hf (r e) (hr e he) (f1.trans w2) d) with q | q
      · exact cross he hf w2 f3 (by rw [eE]; exact q) w1.le le_rfl f1.le d.le
      · exact cross hf hg w2 f5 (by rw [eG]; exact q) f1.le d.le w3 (by rw [hre])
  -- each kind of edge is counted once for each vertex
  have c1 : (F.filter T1).card ≤ S.card := by
    let w (e : ε) : ℝ × ℝ := if h : T1 e then h.choose else 0
    have hw e (h : T1 e) : w e ∈ S ∧ below e (w e) := by
      simp only [w, h, dite_true]; exact h.choose_spec
    refine card_le_card_of_injOn w (fun e he => (hw e (mem_filter.mp he).2).1) ?_
    intro e he f hf h
    obtain ⟨he, he'⟩ := mem_filter.mp he
    obtain ⟨hf, hf'⟩ := mem_filter.mp hf
    obtain ⟨_, a1, a2, a3, a4⟩ := hw e he'
    obtain ⟨_, b1, b2, b3, b4⟩ := hw f hf'
    rw [← h] at b1 b2 b3 b4
    by_contra hne
    rcases lt_or_gt_of_ne (H2 e he f hf hne _ a1 a2 b1 b2) with q | q
    · exact absurd (a4 f hf b1 b2 q) (not_le.mpr b3)
    · exact absurd (b4 e he a1 a2 q) (not_le.mpr a3)
  have c2 : (F.filter T2).card ≤ S.card := by
    refine card_le_card_of_injOn r (fun e he => hr e (mem_filter.mp he).1) ?_
    intro e he f hf h
    obtain ⟨he, he'⟩ := mem_filter.mp he
    obtain ⟨hf, hf'⟩ := mem_filter.mp hf
    have hk := le_antisymm (he' f hf h.symm) (hf' e he h)
    have hc : c e = c f := by
      have a := er e he
      have b := er f hf
      rw [← h, ← hk] at b; linarith
    by_contra hne
    obtain ⟨x, h1, h2⟩ := exists_between (max_lt (lt e he) (h ▸ lt f hf : (l f).1 < (r e).1))
    exact H2 e he f hf hne x ((le_max_left _ _).trans_lt h1) h2 ((le_max_right _ _).trans_lt h1)
      (h ▸ h2) (by rw [hk, hc])
  have c3 : (F.filter T3).card ≤ S.card := by
    refine card_le_card_of_injOn l (fun e he => hl e (mem_filter.mp he).1) ?_
    intro e he f hf h
    obtain ⟨he, he'⟩ := mem_filter.mp he
    obtain ⟨hf, hf'⟩ := mem_filter.mp hf
    have hk := le_antisymm (hf' e he h) (he' f hf h.symm)
    have hc : c e = c f := by
      have a := el e he
      have b := el f hf
      rw [← h, ← hk] at b; linarith
    by_contra hne
    obtain ⟨x, h1, h2⟩ := exists_between (lt_min (lt e he) (h ▸ lt f hf : (l e).1 < (r f).1))
    exact H2 e he f hf hne x h1 (h2.trans_le (min_le_left _ _)) (h ▸ h1)
      (h2.trans_le (min_le_right _ _)) (by rw [hk, hc])
  have cover : F ⊆ F.filter T1 ∪ (F.filter T2 ∪ F.filter T3) := by
    intro e he
    simp only [mem_union, mem_filter, he, true_and]
    exact all e he
  have := card_le_card cover
  have := card_union_le (F.filter T1) (F.filter T2 ∪ F.filter T3)
  have := card_union_le (F.filter T2) (F.filter T3)
  omega

end Arche.Lessons.Probabilistic.StraightLines
