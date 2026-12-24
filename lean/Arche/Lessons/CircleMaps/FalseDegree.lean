import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Arche.Lessons.CircleMaps.Degree
import Arche.Lessons.Dynamics.Doubling
namespace Arche.Lessons.CircleMaps.FalseDegree
open Set Filter Topology Function Real Degree
open Dynamics.Doubling hiding C
noncomputable section

/-- The function of the text. -/
def F (x : ℝ) : ℝ := 2*x - 3/(4*π)*sin (2*π*x)

lemma deriv_F (x : ℝ) : HasDerivAt F (2 - 3/2*cos (2*π*x)) x := by
  have a := ((hasDerivAt_id x).const_mul (2*π)).sin.const_mul (3/(4*π))
  have b := ((hasDerivAt_id x).const_mul 2).sub a
  refine b.congr_deriv ?_
  simp only [id,mul_one]
  field_simp
  ring
lemma cont : Continuous F := by unfold F; fun_prop
lemma step (x : ℝ) : F (x+1) = F x + 2 := by
  unfold F
  rw [show 2*π*(x+1) = 2*π*x+2*π by ring,sin_add_two_pi]
  ring
/-- The derivative is at least one half. -/
lemma half (x : ℝ) : 1/2 ≤ 2 - 3/2*cos (2*π*x) := by linarith [cos_le_one (2*π*x)]
lemma mono : StrictMono F := strictMono_of_deriv_pos fun x => by
  rw [(deriv_F x).deriv]; linarith [half x]
lemma zero : F 0 = 0 := by simp [F]

/-- Near `0` the function lies between `0` and `3x/4`. -/
lemma near : ∃ e : ℝ, 0 < e ∧ e < 1/2 ∧ ∀ x, 0 < x → x ≤ e → 0 < F x ∧ F x ≤ 3/4*x := by
  have D := deriv_F 0
  rw [mul_zero,cos_zero,show (2:ℝ)-3/2*1 = 1/2 by norm_num,hasDerivAt_iff_tendsto_slope] at D
  have E := D.eventually (gt_mem_nhds (show (1/2:ℝ) < 3/4 by norm_num))
  rw [eventually_nhdsWithin_iff,Metric.eventually_nhds_iff] at E
  obtain ⟨r,r0,hr⟩ := E
  refine ⟨min (r/2) (1/4),by positivity,(min_le_right _ _).trans_lt (by norm_num),fun x p l => ?_⟩
  have q := hr (y := x) (by
    rw [Real.dist_eq,sub_zero,abs_of_pos p]
    linarith [l.trans (min_le_left _ _)]) p.ne'
  rw [slope_def_field,zero,sub_zero,sub_zero,div_lt_iff₀ p] at q
  exact ⟨by rw [← zero]; exact mono p,q.le⟩

/-- The points near `0` run into `0`. -/
lemma attracted {e : ℝ} (h : ∀ x, 0 < x → x ≤ e → 0 < F x ∧ F x ≤ 3/4*x) {x : ℝ}
    (p : 0 < x) (l : x ≤ e) : Tendsto (fun n => F^[n] x) atTop (𝓝 0) := by
  have b (n : ℕ) : 0 < F^[n] x ∧ F^[n] x ≤ (3/4)^n*x := by
    induction n with
    | zero => simpa using p
    | succ n ih =>
      have u : (3/4:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      obtain ⟨c,d⟩ := h _ ih.1 (by nlinarith [ih.2])
      rw [iterate_succ_apply',pow_succ]
      exact ⟨c,by linarith [ih.2]⟩
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3/4:ℝ)) (by norm_num)
    (by norm_num)).mul_const x
  rw [zero_mul] at t
  exact squeeze_zero (fun n => (b n).1.le) (fun n => (b n).2) t

/-- There is no homeomorphism from the map of the circle given by `F` to the doubling map. -/
theorem noConjugacy (f : C → C) (hf : ∀ x : ℝ, f x = F x) :
    ¬ ∃ φ : C ≃ₜ C, ∀ x, φ (f x) = (2:ℤ) • φ x := by
  rintro ⟨φ,e⟩
  have z : φ 0 = 0 := by
    have a := e ((0:ℝ):C)
    rw [hf,zero,two_zsmul,AddCircle.coe_zero] at a
    exact left_eq_add.mp a
  obtain ⟨r,r0,r1,hr⟩ := near
  let U : Set C := φ '' ((fun x : ℝ => (x:C)) '' Ioo 0 r)
  have opn : IsOpen U := φ.isOpenMap _ (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo)
  have ne : U.Nonempty := ((nonempty_Ioo.mpr r0).image _).image _
  have no0 : (0:C) ∉ U := by
    rintro ⟨_,⟨x,hx,rfl⟩,h⟩
    have h' : (x:C) = ((0:ℝ):C) := by rw [AddCircle.coe_zero]; exact φ.injective (h.trans z.symm)
    obtain ⟨m,hm⟩ := coe_eq.mp h'
    rw [zero_add] at hm
    have a : (0:ℝ) < m := hm ▸ hx.1
    have b : (m:ℝ) < 1 := by rw [← hm]; linarith [hx.2]
    have a' : 0 < m := by exact_mod_cast a
    have b' : m < 1 := by exact_mod_cast b
    omega
  have lim (y : C) (hy : y ∈ U) : Tendsto (fun n => D^[n] y) atTop (𝓝 0) := by
    obtain ⟨_,⟨x,hx,rfl⟩,rfl⟩ := hy
    have it (n : ℕ) : D^[n] (φ (x:C)) = φ ((F^[n] x : ℝ) : C) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [iterate_succ_apply',ih,iterate_succ_apply',← hf,e,two_zsmul,D]
    have t := ((φ.continuous.comp (AddCircle.continuous_mk' (1:ℝ))).tendsto 0).comp
      (attracted hr hx.1 hx.2.le)
    have z' : (φ ∘ fun x : ℝ => (x:C)) 0 = 0 := z
    change Tendsto _ _ (𝓝 ((φ ∘ fun x : ℝ => (x:C)) 0)) at t
    rw [z'] at t
    exact t.congr fun n => (it n).symm
  obtain ⟨y,hy,n,n0,per⟩ := periodic.inter_open_nonempty U opn ne
  have sub := (lim y hy).comp (tendsto_id.const_mul_atTop' n0)
  have cst (k : ℕ) : D^[n*k] y = y := by
    rw [iterate_mul]
    exact iterate_fixed per k
  have : y = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr fun k => (cst k).symm) sub
  exact no0 (this ▸ hy)

/-- top.circle-maps.false-degree.witness. The negation of the claim. -/
theorem falseDegree : ¬ ∀ F : ℝ → ℝ, Continuous F → StrictMono F → (∀ x, F (x+1) = F x + 2) →
    ∀ f : C → C, (∀ x : ℝ, f x = F x) → ∃ φ : C ≃ₜ C, ∀ x, φ (f x) = (2:ℤ) • φ x := by
  intro claim
  obtain ⟨f,_,hf⟩ := descend (d := 2) cont (by simpa using step)
  exact noConjugacy f hf (claim F cont mono step f hf)
end
end Arche.Lessons.CircleMaps.FalseDegree
