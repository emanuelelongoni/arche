import Arche.Developments.WanderingCentre.Claim3
import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevAnaDerivTaylorWanderingCentre2.Moving

open Set Filter Topology Nat
open Arche.Developments.WanderingCentre

/-- At a strict change of sign, use a chord on each side of the centre.
The derivative at the centre need not be continuous. -/
private lemma turn {E d : ℝ → ℝ} {c : ℝ}
    (hd : ∀ᶠ t in 𝓝 c, HasDerivAt E (d t) t)
    (hs : (∀ᶠ t in 𝓝 c, (t < c → 0 < d t) ∧ (c < t → d t < 0)) ∨
          (∀ᶠ t in 𝓝 c, (t < c → d t < 0) ∧ (c < t → 0 < d t))) :
    (∀ᶠ t in 𝓝 c, t ≠ c → E t < E c) ∨ (∀ᶠ t in 𝓝 c, t ≠ c → E c < E t) := by
  have chord {u v l r : ℝ} (H : ∀ z ∈ Ioo l r, HasDerivAt E (d z) z)
      (lu : l < u) (uv : u < v) (vr : v < r) :
      ∃ z ∈ Ioo u v, E v - E u = d z * (v - u) := by
    have H' (z : ℝ) (hz : z ∈ Icc u v) :=
      H z ⟨lu.trans_le hz.1, hz.2.trans_lt vr⟩
    obtain ⟨z, hz, e⟩ := exists_hasDerivAt_eq_slope E d uv
      (fun z hz => (H' z hz).continuousAt.continuousWithinAt)
      (fun z hz => H' z (Ioo_subset_Icc_self hz))
    exact ⟨z, hz, ((eq_div_iff (sub_ne_zero.mpr uv.ne')).mp e).symm⟩
  rcases hs with s | s
  · left
    obtain ⟨l,r,⟨lc,cr⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hd.and s)
    filter_upwards [Ioo_mem_nhds lc cr] with t ht ne
    rcases ne.lt_or_gt with lt | gt
    · obtain ⟨z,hz,e⟩ := chord (fun z hz => (sub hz).1) ht.1 lt cr
      have pos := (sub (show z ∈ Ioo l r from ⟨ht.1.trans hz.1,hz.2.trans cr⟩)).2.1 hz.2
      exact sub_pos.mp (e.symm ▸ mul_pos pos (sub_pos.mpr lt))
    · obtain ⟨z,hz,e⟩ := chord (fun z hz => (sub hz).1) lc gt ht.2
      have neg := (sub (show z ∈ Ioo l r from ⟨lc.trans hz.1,hz.2.trans ht.2⟩)).2.2 hz.1
      exact sub_neg.mp (e.symm ▸ mul_neg_of_neg_of_pos neg (sub_pos.mpr gt))
  · right
    obtain ⟨l,r,⟨lc,cr⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hd.and s)
    filter_upwards [Ioo_mem_nhds lc cr] with t ht ne
    rcases ne.lt_or_gt with lt | gt
    · obtain ⟨z,hz,e⟩ := chord (fun z hz => (sub hz).1) ht.1 lt cr
      have neg := (sub (show z ∈ Ioo l r from ⟨ht.1.trans hz.1,hz.2.trans cr⟩)).2.1 hz.2
      exact sub_neg.mp (e.symm ▸ mul_neg_of_neg_of_pos neg (sub_pos.mpr lt))
    · obtain ⟨z,hz,e⟩ := chord (fun z hz => (sub hz).1) lc gt ht.2
      have pos := (sub (show z ∈ Ioo l r from ⟨lc.trans hz.1,hz.2.trans ht.2⟩)).2.2 hz.1
      exact sub_pos.mp (e.symm ▸ mul_pos pos (sub_pos.mpr gt))

/-- m11 of dev.ana.deriv.taylor.wandering-centre. A later centre t lies
between an earlier centre s and the target x, whichever way we walk. -/
theorem certificate (f : ℝ → ℝ) (n : ℕ) (I : Set ℝ) (ho : IsOpen I) (hi : I.OrdConnected)
    (h : ∀ k ≤ n, ∀ t ∈ I, DifferentiableAt ℝ (iteratedDeriv k f) t)
    (a x : ℝ) (ha : a ∈ I) (hx : x ∈ I) (ne : a ≠ x) :
    let E : ℝ → ℝ := fun t =>
      f x - ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f t / k ! * (x - t) ^ k
    let D := iteratedDeriv (n + 1) f
    let J := Ioo (min a x) (max a x)
    (((∀ t ∈ J, 0 ≤ D t) ∨ (∀ t ∈ J, D t ≤ 0)) →
        ∀ s ∈ uIcc a x, ∀ t ∈ uIcc s x, |E t| ≤ |E s|) ∧
    (∀ c ∈ J, ((∀ᶠ t in 𝓝 c, (t < c → 0 < D t) ∧ (c < t → D t < 0)) ∨
               (∀ᶠ t in 𝓝 c, (t < c → D t < 0) ∧ (c < t → 0 < D t))) →
      (∀ᶠ t in 𝓝 c, t ≠ c → E t < E c) ∨ (∀ᶠ t in 𝓝 c, t ≠ c → E c < E t)) ∧
    ((∀ t ∈ J, D t = 0) → ∀ t ∈ uIcc a x, E t = 0) := by
  intro E D J
  let g := fun t : ℝ => -((x - t) ^ n / (n ! : ℝ))
  have sub : uIcc a x ⊆ I := hi.uIcc_subset ha hx
  obtain ⟨slope, last⟩ := Claim3.certificate f n I ho hi h x hx
  have hd (t : ℝ) (ht : t ∈ uIcc a x) : HasDerivAt E (g t * D t) t := by
    apply (slope t (sub ht)).congr_deriv
    dsimp [g,D]
    ring
  -- The factor multiplying D is nonzero and keeps the same sign on J.
  have sg : (∀ t ∈ J, 0 < g t) ∨ (∀ t ∈ J, g t < 0) := by
    have fac : 0 < (n ! : ℝ) := by positivity
    rcases ne.lt_or_gt with lt | gt
    · right
      intro t ht
      have tx : t < x := by simpa [max_eq_right lt.le] using ht.2
      exact neg_neg_of_pos (div_pos (pow_pos (sub_pos.mpr tx) n) fac)
    · have tx (t : ℝ) (ht : t ∈ J) : x - t < 0 := by
        apply sub_neg.mpr
        simpa [min_eq_right gt.le] using ht.1
      rcases Nat.even_or_odd n with ev | odd
      · exact Or.inr fun t ht => neg_neg_of_pos (div_pos (ev.pow_pos (tx t ht).ne) fac)
      · exact Or.inl fun t ht => neg_pos.mpr (div_neg_of_neg_of_pos (odd.pow_neg (tx t ht)) fac)
  have cont : ContinuousOn E (uIcc a x) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have diff : DifferentiableOn ℝ E (interior (uIcc a x)) :=
    fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have up (hp : ∀ t ∈ J, 0 ≤ g t * D t) : MonotoneOn E (uIcc a x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc ..) cont diff fun t ht => ?_
    rw [(hd t (interior_subset ht)).deriv]
    exact hp t (by rwa [interior_Icc] at ht)
  have down (hn : ∀ t ∈ J, g t * D t ≤ 0) : AntitoneOn E (uIcc a x) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc ..) cont diff fun t ht => ?_
    rw [(hd t (interior_subset ht)).deriv]
    exact hn t (by rwa [interior_Icc] at ht)
  refine ⟨?_, ?_, ?_⟩
  · intro hs s hS t ht
    have mono : MonotoneOn E (uIcc a x) ∨ AntitoneOn E (uIcc a x) := by
      rcases sg with p | p <;> rcases hs with q | q
      · exact Or.inl (up fun z hz => mul_nonneg (p z hz).le (q z hz))
      · exact Or.inr (down fun z hz => mul_nonpos_of_nonneg_of_nonpos (p z hz).le (q z hz))
      · exact Or.inr (down fun z hz => mul_nonpos_of_nonpos_of_nonneg (p z hz).le (q z hz))
      · exact Or.inl (up fun z hz => mul_nonneg_of_nonpos_of_nonpos (p z hz).le (q z hz))
    have hX : x ∈ uIcc a x := right_mem_uIcc
    have hT := uIcc_subset_uIcc hS hX ht
    have mid : (E s ≤ E t ∧ E t ≤ E x) ∨ (E x ≤ E t ∧ E t ≤ E s) := by
      rcases mem_uIcc.mp ht with hst | hxt <;> rcases mono with m | m
      · exact Or.inl ⟨m hS hT hst.1, m hT hX hst.2⟩
      · exact Or.inr ⟨m hT hX hst.2, m hS hT hst.1⟩
      · exact Or.inr ⟨m hX hT hxt.1, m hT hS hxt.2⟩
      · exact Or.inl ⟨m hT hS hxt.2, m hX hT hxt.1⟩
    change E x = 0 at last
    rw [last] at mid
    rcases mid with ⟨lo,hi'⟩ | ⟨lo,hi'⟩
    · rw [abs_of_nonpos hi', abs_of_nonpos (lo.trans hi')]
      exact neg_le_neg lo
    · rw [abs_of_nonneg lo, abs_of_nonneg (lo.trans hi')]
      exact hi'
  · intro c hc hs
    have near : ∀ᶠ t in 𝓝 c, t ∈ J := Ioo_mem_nhds hc.1 hc.2
    apply turn (d := fun t => g t * D t)
      (near.mono fun t ht => hd t (Ioo_subset_Icc_self ht))
    rcases sg with p | p <;> rcases hs with q | q
    · left
      filter_upwards [near,q] with t ht H
      exact ⟨fun l => mul_pos (p t ht) (H.1 l), fun r => mul_neg_of_pos_of_neg (p t ht) (H.2 r)⟩
    · right
      filter_upwards [near,q] with t ht H
      exact ⟨fun l => mul_neg_of_pos_of_neg (p t ht) (H.1 l), fun r => mul_pos (p t ht) (H.2 r)⟩
    · right
      filter_upwards [near,q] with t ht H
      exact ⟨fun l => mul_neg_of_neg_of_pos (p t ht) (H.1 l),
        fun r => mul_pos_of_neg_of_neg (p t ht) (H.2 r)⟩
    · left
      filter_upwards [near,q] with t ht H
      exact ⟨fun l => mul_pos_of_neg_of_neg (p t ht) (H.1 l),
        fun r => mul_neg_of_neg_of_pos (p t ht) (H.2 r)⟩
  · intro zero t ht
    have m := up fun z hz => by rw [zero z hz, mul_zero]
    have a' := down fun z hz => by rw [zero z hz, mul_zero]
    have hX : x ∈ uIcc a x := right_mem_uIcc
    suffices E t = E x from this.trans last
    rcases le_total t x with le | le
    · exact le_antisymm (m ht hX le) (a' ht hX le)
    · exact le_antisymm (a' hX ht le) (m hX ht le)

end Arche.Lessons.Astra.ClaimsDevAnaDerivTaylorWanderingCentre2.Moving
