import Arche.Lessons.Astra.GeoRipplesQFlatRing1.Lengths
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Calculus.MeanValue

namespace Arche.Lessons.Astra.GeoRipplesQFlatRing1.NoCrossing

open Lengths Metric Set

def NoCross (F : Plane → Space) : Prop :=
  ∀ x y, F x = F y → ∃ z : Fin 2 → ℤ, x - y = lattice z

def Immersed (F : Plane → Space) : Prop :=
  ∀ x, Function.Injective (fderiv ℝ F x)

lemma lattice_add (u v : Fin 2 → ℤ) : lattice (u + v) = lattice u + lattice v := by
  ext i
  simp [lattice]

noncomputable def roundCoords (x : Plane) (i : Fin 2) : ℤ := round (x i)

lemma round_bound (x : Plane) : ‖x - lattice (roundCoords x)‖ ≤ 1 := by
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have bound (i : Fin 2) : ((x - lattice (roundCoords x)) i)^2 ≤ (1 / 2 : ℝ)^2 := by
    exact (sq_le_sq).2 (by simpa [lattice, roundCoords] using abs_sub_round (x i))
  have b0 := bound 0
  have b1 := bound 1
  norm_num at b0 b1 ⊢
  linarith

lemma near_round (x : Plane) (z : Fin 2 → ℤ) :
    ‖x - lattice (roundCoords x)‖ ≤ ‖x - lattice z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_le_sum fun i _ =>
    (sq_le_sq).2 (by simpa [lattice, roundCoords] using round_le (x i) (z i))

lemma local_separation {F G : Plane → Space} (hG : RingMap G)
    {x y : Plane} {m δ : ℝ} (hd : ‖y - x‖ ≤ δ)
    (hstretch : ∀ w, 3 * m * ‖w‖ ≤ ‖fderiv ℝ F x w‖)
    (hDF : ∀ z ∈ closedBall x δ, ‖fderiv ℝ F z - fderiv ℝ F x‖ ≤ m)
    (hDG : ∀ z, ‖fderiv ℝ G z - fderiv ℝ F z‖ ≤ m) :
    m * ‖y - x‖ ≤ ‖G y - G x‖ := by
  let L := fderiv ℝ F x
  let H (z : Plane) := G z - L z
  have hh (z : Plane) : HasFDerivAt H (fderiv ℝ G z - L) z :=
    ((hG.1.differentiable one_ne_zero z).hasFDerivAt).sub L.hasFDerivAt
  have hb (z : Plane) (hz : z ∈ closedBall x δ) : ‖fderiv ℝ G z - L‖ ≤ 2 * m := by
    have e : fderiv ℝ G z - L = (fderiv ℝ G z - fderiv ℝ F z) + (fderiv ℝ F z - L) := by abel
    rw [e]
    exact (norm_add_le _ _).trans (by linarith [hDG z, hDF z hz])
  have hy : y ∈ closedBall x δ := by simpa [dist_eq_norm] using hd
  have hx : x ∈ closedBall x δ := mem_closedBall_self ((norm_nonneg _).trans hd)
  have he := (convex_closedBall x δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hh z).hasFDerivWithinAt) hb hx hy
  have e : L (y - x) = (G y - G x) - (H y - H x) := by simp [H]; abel
  have ht := norm_sub_le (G y - G x) (H y - H x)
  rw [← e] at ht
  have hs := hstretch (y - x)
  change 3 * m * ‖y - x‖ ≤ ‖L (y - x)‖ at hs
  linarith

lemma translate_back {x y : Plane} (u v z : Fin 2 → ℤ)
    (he : (x - lattice u) - (y + lattice v) = lattice z) :
    x - y = lattice (z + u + v) := by
  rw [lattice_add, lattice_add, ← he]
  abel

/-- geo.ripples.no-crossing.proof. Stability with the given uniform derivative and position bounds. -/
theorem certificate (F : Plane → Space) (hF : RingMap F) (hinj : NoCross F)
    (m : ℝ) (hm : 0 < m)
    (hstretch : ∀ x w, 3 * m * ‖w‖ ≤ ‖fderiv ℝ F x w‖) :
    ∃ ν > 0, ∀ G : Plane → Space, RingMap G →
      (∀ x, ‖fderiv ℝ G x - fderiv ℝ F x‖ ≤ m) →
      (∀ x, ‖G x - F x‖ ≤ ν) →
      Immersed G ∧ NoCross G := by
  let B : Set Plane := closedBall 0 3
  have hB : IsCompact B := isCompact_closedBall _ _
  have unif := hB.uniformContinuousOn_of_continuous
    (hF.1.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨d, hd, hclose⟩ := Metric.uniformContinuousOn_iff.mp unif m hm
  let δ : ℝ := min 1 (d / 2)
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδd : δ < d := (min_le_right _ _).trans_lt (by linarith)
  let Q : Set (Plane × Plane) :=
    (B ×ˢ B) ∩ ⋂ z : Fin 2 → ℤ, {p | δ ≤ ‖p.1 - p.2 - lattice z‖}
  have closed : IsClosed (⋂ z : Fin 2 → ℤ, {p : Plane × Plane | δ ≤ ‖p.1 - p.2 - lattice z‖}) :=
    isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)
  have compactQ : IsCompact Q := (hB.prod hB).inter_right closed
  have hdist (p : Plane × Plane) (hp : p ∈ Q) : 0 < ‖F p.1 - F p.2‖ := by
    apply norm_pos_iff.mpr
    intro he
    obtain ⟨z, hz⟩ := hinj _ _ (sub_eq_zero.mp he)
    have h := mem_iInter.mp hp.2 z
    change δ ≤ ‖p.1 - p.2 - lattice z‖ at h
    rw [hz, sub_self, norm_zero] at h
    exact hδ.not_ge h
  have separated : ∃ ν > 0, ∀ p ∈ Q, 3 * ν ≤ ‖F p.1 - F p.2‖ := by
    by_cases hQ : Q.Nonempty
    · have hcont : Continuous fun p : Plane × Plane => ‖F p.1 - F p.2‖ := by
        have h := hF.1.continuous
        fun_prop
      obtain ⟨p, hp, hmin⟩ := compactQ.exists_isMinOn hQ hcont.continuousOn
      exact ⟨‖F p.1 - F p.2‖ / 3, by linarith [hdist p hp], fun q hq => by
        have h := hmin hq
        change ‖F p.1 - F p.2‖ ≤ ‖F q.1 - F q.2‖ at h
        linarith⟩
    · exact ⟨1, zero_lt_one, fun p hp => (hQ ⟨p, hp⟩).elim⟩
  obtain ⟨ν, hν, hsep⟩ := separated
  refine ⟨ν, hν, fun G hG hDG hp => ⟨?_, ?_⟩⟩
  · intro x u v huv
    let D := fderiv ℝ F x
    let E := fderiv ℝ G x
    let w := u - v
    have hzero : E w = 0 := by simp [E, w, huv]
    have hE : (E - D) w = -D w := by simp [hzero]
    have hb := (E - D).le_opNorm w
    rw [hE, norm_neg] at hb
    have h := hb.trans (mul_le_mul_of_nonneg_right (hDG x) (norm_nonneg w))
    have h' := (hstretch x w).trans h
    have hw : w = 0 := by
      by_contra hn
      have positive := mul_pos hm (norm_pos_iff.mpr hn)
      linarith
    exact sub_eq_zero.mp hw
  · intro x y he
    by_contra hn
    let u := roundCoords x
    let x' := x - lattice u
    let v := roundCoords (x' - y)
    let y' := y + lattice v
    have hx : ‖x'‖ ≤ 1 := round_bound x
    have hxy : ‖x' - y'‖ ≤ 1 := by simpa [y', v, sub_sub] using round_bound (x' - y)
    have hy : ‖y'‖ ≤ 2 := by
      have ht := norm_sub_le x' (x' - y')
      rw [sub_sub_cancel] at ht
      linarith
    have equal : G x' = G y' := by
      rw [show G x' = G x by simpa [x', sub_add_cancel] using (hG.2 x' u).symm, hG.2, he]
    rcases le_or_gt ‖y' - x'‖ δ with hdxy | hdxy
    · have hD (z : Plane) (hz : z ∈ closedBall x' δ) : ‖fderiv ℝ F z - fderiv ℝ F x'‖ ≤ m := by
        have hz' : ‖z - x'‖ ≤ δ := by simpa [dist_eq_norm] using hz
        have hzB : z ∈ B := by
          have e : z = (z - x') + x' := by abel
          have ht := norm_add_le (z - x') x'
          rw [← e] at ht
          exact (mem_closedBall_zero_iff.mpr (by linarith : ‖z‖ ≤ 3))
        have hxB : x' ∈ B := mem_closedBall_zero_iff.mpr (by linarith)
        rw [← dist_eq_norm]
        exact (hclose z hzB x' hxB (by rw [dist_eq_norm]; exact hz'.trans_lt hδd)).le
      have h := local_separation hG hdxy (hstretch x') hD hDG
      have hne : y' - x' ≠ 0 := by
        intro hz
        apply hn
        refine ⟨0 + u + v, translate_back u v 0 ?_⟩
        have e := (sub_eq_zero.mp hz).symm
        change x' - y' = lattice 0
        rw [e, sub_self]
        ext i
        simp [lattice]
      rw [equal, sub_self, norm_zero] at h
      exact (mul_pos hm (norm_pos_iff.mpr hne)).not_ge h
    · have hQ : (x', y') ∈ Q := by
        refine ⟨⟨mem_closedBall_zero_iff.mpr (by linarith), mem_closedBall_zero_iff.mpr (by linarith)⟩,
          mem_iInter.mpr fun z => ?_⟩
        have hr := near_round (x' - y) (v + z)
        rw [lattice_add] at hr
        have el : (x' - y) - lattice v = x' - y' := by dsimp [y']; abel
        have er : (x' - y) - (lattice v + lattice z) = x' - y' - lattice z := by dsimp [y']; abel
        rw [← norm_sub_rev x' y', ← el] at hdxy
        rw [er] at hr
        exact hdxy.le.trans hr
      have lower := hsep (x', y') hQ
      have htriangle := norm_sub_le (F x' - G x') (F y' - G y')
      have e : (F x' - G x') - (F y' - G y') = F x' - F y' := by rw [equal]; abel
      rw [e, norm_sub_rev (F x') (G x'), norm_sub_rev (F y') (G y')] at htriangle
      change 3 * ν ≤ ‖F x' - F y'‖ at lower
      linarith [hp x', hp y']

end Arche.Lessons.Astra.GeoRipplesQFlatRing1.NoCrossing
