import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel3.Flat

open Set Filter Topology

def bounds (V : ℝ → ℝ) (h : ℝ) := {c : ℝ | ∀ x : ℝ, |x| ≤ h → |deriv V x| ≤ c*h}
noncomputable def η (V : ℝ → ℝ) (h : ℝ) := sInf (bounds V h)

lemma least {V : ℝ → ℝ} {h : ℝ} (hp : 0 < h) (ne : (bounds V h).Nonempty) :
    IsLeast (bounds V h) (η V h) := by
  have hc : IsClosed (bounds V h) := by
    unfold bounds
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id.mul continuous_const)
  refine hc.isLeast_csInf ne ⟨0,?_⟩
  intro c hmem
  exact nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans (hmem 0 (by simpa using hp.le))) hp

lemma small {V : ℝ → ℝ} (cv : ContDiffAt ℝ 2 V 0) (hz : deriv V 0 = 0)
    (hd : deriv (deriv V) 0 = 0) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ε ∈ bounds V h := by
  have d : ContDiffAt ℝ 1 (deriv V) 0 := cv.derivWithin (by norm_num)
  have der := (d.differentiableAt one_ne_zero).hasDerivAt
  rw [hd] at der
  have near : ∀ᶠ x in 𝓝 (0:ℝ), |deriv V x| ≤ ε * |x| := by
    simpa [hz, Real.norm_eq_abs] using der.isLittleO.bound he
  obtain ⟨δ,hδ,k⟩ := Metric.eventually_nhds_iff.mp near
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with h hh
  intro x hx
  exact (k (by simpa [Real.dist_eq] using hx.trans_lt (show h < δ from hh))).trans
    (mul_le_mul_of_nonneg_left hx he.le)

lemma mono {s : ℝ} {x v : ℝ → ℝ}
    (dx : ∀ t ∈ Icc 0 s, HasDerivWithinAt x (v t) (Icc 0 s) t)
    (p : ∀ t ∈ Icc 0 s, 0 ≤ v t) : MonotoneOn x (Icc 0 s) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun t ht => (dx t ht).continuousWithinAt)
    (fun t ht => (dx t (interior_subset ht)).mono interior_subset)
    (fun t ht => p t (interior_subset ht))

lemma time {V : ℝ → ℝ} {h c s : ℝ} (hp : 0 < h) (hc : c ∈ bounds V h)
    (hs : 0 ≤ s) (x v : ℝ → ℝ)
    (dx : ∀ t ∈ Icc 0 s, HasDerivWithinAt x (v t) (Icc 0 s) t)
    (dv : ∀ t ∈ Icc 0 s, HasDerivWithinAt v (-deriv V (x t)) (Icc 0 s) t)
    (x0 : x 0 = h) (v0 : v 0 = 0) (stay : ∀ t ∈ Icc 0 s, |x t| ≤ h)
    (finish : x s = 0) : 0 < c ∧ Real.sqrt (2/c) ≤ s := by
  have vel : MonotoneOn (fun t => v t + c*h*t) (Icc 0 s) := by
    apply mono (v := fun t => -deriv V (x t) + c*h)
    · intro t ht
      simpa using! (dv t ht).add ((hasDerivWithinAt_id t (Icc 0 s)).const_mul (c*h))
    · intro t ht
      linarith [(le_abs_self _).trans (hc (x t) (stay t ht))]
  have pos : MonotoneOn (fun t => x t + c*h/2*t^2) (Icc 0 s) := by
    apply mono (v := fun t => v t + c*h*t)
    · intro t ht
      convert (dx t ht).add (((hasDerivWithinAt_id t (Icc 0 s)).pow 2).const_mul (c*h/2)) using 1
      · rfl
      norm_num; ring
    · intro t ht
      simpa [v0] using vel (left_mem_Icc.mpr hs) ht ht.1
  have dist := pos (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
  simp only [finish,x0,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,
    add_zero,zero_add] at dist
  have key : 2 ≤ c*s^2 := le_of_mul_le_mul_left (by linarith) hp
  have cp := pos_of_mul_pos_left (by linarith : 0 < c*s^2) (sq_nonneg s)
  exact ⟨cp,Real.sqrt_le_iff.mpr ⟨hs,(div_le_iff₀ cp).mpr (by linarith)⟩⟩

def Claim : Prop :=
  (∀ V : ℝ → ℝ, ContDiffAt ℝ 2 V 0 → deriv V 0 = 0 → deriv (deriv V) 0 = 0 →
    (∀ᶠ h in 𝓝[>] (0:ℝ), IsLeast (bounds V h) (η V h)) ∧
    Tendsto (η V) (𝓝[>] 0) (𝓝 0)) ∧
  ∀ (V : ℝ → ℝ) (h : ℝ), 0 < h → IsLeast (bounds V h) (η V h) →
    ∀ (s : ℝ), 0 ≤ s → ∀ x v : ℝ → ℝ,
    (∀ t ∈ Icc 0 s, HasDerivWithinAt x (v t) (Icc 0 s) t) →
    (∀ t ∈ Icc 0 s, HasDerivWithinAt v (-deriv V (x t)) (Icc 0 s) t) →
    x 0 = h → v 0 = 0 → (∀ t ∈ Icc 0 s, |x t| ≤ h) → x s = 0 →
    0 < η V h ∧ Real.sqrt (2/η V h) ≤ s

theorem certificate : Claim := by
  constructor
  · intro V cv hz hd
    have hh : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h := eventually_mem_nhdsWithin
    constructor
    · filter_upwards [hh,small cv hz hd 1 one_pos] with h hp h₁
      exact least hp ⟨_,h₁⟩
    · rw [Metric.tendsto_nhds]
      intro ε he
      filter_upwards [hh,small cv hz hd (ε/2) (half_pos he)] with h hp he'
      have hl := least hp ⟨_,he'⟩
      have hn : 0 ≤ η V h := nonneg_of_mul_nonneg_left
        ((abs_nonneg _).trans (hl.1 0 (by simpa using hp.le))) hp
      rw [Real.dist_eq,sub_zero,abs_of_nonneg hn]
      exact (hl.2 he').trans_lt (half_lt_self he)
  · intro V h hp hl s hs
    exact time hp hl.1 hs

end Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel3.Flat
