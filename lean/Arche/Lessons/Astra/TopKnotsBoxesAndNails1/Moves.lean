import Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Power
noncomputable section
namespace Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Moves
open Power
open scoped unitInterval NNReal
def Motion (m : I → E ≃ₜ E) : Prop := (∀ x, m 0 x = x) ∧ Continuous (fun q : I × E => m q.1 q.2)

/-- Banach's fixed point theorem supplies a preimage of every target. -/
theorem perturb (u : E → E) (h : ∀ x y, ‖u x - u y‖ ≤ ‖x-y‖/2) :
    ∃ m, Motion m ∧ ∀ (t : I) x, m t x = x + t.val • u x := by
  have hu : LipschitzWith (1/2) u := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm,dist_eq_norm]
    push_cast
    linarith [h x y]
  let g (t : I) (x : E) := x + t.val • u x
  have c : Continuous fun q : I × E => g q.1 q.2 := by
    have := hu.continuous
    unfold g;fun_prop
  have diff (t : I) (x y : E) : ‖t.val • u x - t.val • u y‖ ≤ ‖x-y‖/2 := by
    rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans (h x y)
  have lower (t : I) (x y : E) : dist x y ≤ 2 * dist (g t x) (g t y) := by
    have e : x-y = (g t x-g t y) - (t.val • u x - t.val • u y) := by unfold g; abel
    have b := norm_sub_le (g t x-g t y) (t.val • u x - t.val • u y)
    rw [←e] at b
    rw [dist_eq_norm,dist_eq_norm]
    linarith [diff t x y]
  have bij (t : I) : Function.Bijective (g t) := by
    constructor
    · intro x y e
      have b := lower t x y
      rw [e,dist_self] at b
      exact dist_le_zero.mp (by linarith)
    · intro y
      let f (x : E) := y - t.val • u x
      have cf : ContractingWith (1/2) f := by
        refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x z => ?_⟩
        unfold f
        rw [dist_sub_left,dist_eq_norm,dist_eq_norm]
        push_cast
        linarith [diff t x z]
      obtain ⟨x,hx⟩ : ∃ x, f x = x := ⟨_,cf.fixedPoint_isFixedPt⟩
      exact ⟨x,(sub_eq_iff_eq_add.mp hx).symm⟩
  let e (t : I) := Equiv.ofBijective (g t) (bij t)
  have inv (t : I) : LipschitzWith 2 (e t).symm := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have l := lower t ((e t).symm x) ((e t).symm y)
    change _ ≤ 2 * dist (e t _) (e t _) at l
    simpa using l
  let m (t : I) : E ≃ₜ E :=
    ⟨e t,c.comp (show Continuous (fun x : E => (t,x)) by fun_prop),(inv t).continuous⟩
  exact ⟨m,⟨fun x => by change x + (0:ℝ) • u x = x;simp,c⟩,fun _ _ => rfl⟩

theorem move (p v : E) (δ : ℝ) (hd : 0 < δ) (hv : ‖v‖ ≤ δ/4) :
    ∃ m, Motion m ∧ (∀ t x, δ ≤ dist x p → m t x = x) ∧
      (∀ x, dist x p ≤ δ/2 → m 1 x = x + v) := by
  let s (x : E) := max (δ - max (dist x p) (δ/2)) 0
  have bound (x y : E) : |s x - s y| ≤ dist x y := by
    apply (abs_max_sub_max_le_abs _ _ _).trans
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact (abs_max_sub_max_le_abs _ _ _).trans (abs_dist_sub_le _ _ _)
  let u (x : E) := s x • ((2/δ) • v)
  have b : ‖(2/δ) • v‖ ≤ 1/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),div_mul_eq_mul_div,
      div_le_iff₀ hd]
    linarith
  obtain ⟨m,hm,h⟩ := perturb u (by
    intro x y
    unfold u
    rw [← sub_smul,norm_smul,Real.norm_eq_abs]
    simpa [dist_eq_norm,div_eq_mul_inv] using
      mul_le_mul (bound x y) b (norm_nonneg _) dist_nonneg)
  refine ⟨m,hm,fun t x hx => ?_,fun x hx => ?_⟩
  · have e : s x = 0 := max_eq_right (sub_nonpos.mpr (hx.trans (le_max_left _ _)))
    simp [h,u,e]
  · have e : s x = δ/2 := by
      rw [show s x = max (δ - max (dist x p) (δ/2)) 0 from rfl,max_eq_right hx,
        max_eq_left (by linarith)];ring
    simp [h,u,e,smul_smul,hd.ne']

open NormedSpace

lemma rays {x y : E} {δ : ℝ} (hd : 0 < δ) (hx : δ ≤ ‖x‖) (hy : δ ≤ ‖y‖) :
    δ * ‖normalize x-normalize y‖ ≤ ‖x-y‖ := by
  have ax := norm_normalize_eq_one_iff.mpr (norm_pos_iff.mp (hd.trans_le hx))
  have ay := norm_normalize_eq_one_iff.mpr (norm_pos_iff.mp (hd.trans_le hy))
  have e : ‖x-y‖^2 = (‖x‖-‖y‖)^2 + ‖x‖*‖y‖*‖normalize x-normalize y‖^2 := by
    have l := norm_sub_sq_real (‖x‖ • normalize x) (‖y‖ • normalize y)
    rw [norm_smul_normalize,norm_smul_normalize] at l
    rw [l,norm_sub_sq_real,ax,ay]
    have r : inner ℝ x y = ‖x‖*‖y‖*inner ℝ (normalize x) (normalize y) := by
      rw [mul_assoc,←real_inner_smul_right,←real_inner_smul_left,norm_smul_normalize,
        norm_smul_normalize]
    rw [r];ring
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [e,mul_pow,sq δ]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul hx hy hd.le (norm_nonneg _))
    (sq_nonneg _)).trans (le_add_of_nonneg_left (sq_nonneg _))

def radial (A : Power.Circle) (x : E) := A.f.ker.starProjection (x-A.c)
lemma on_ring (A : Power.Circle) {x : E} (hx : x ∈ A.ring) :
    radial A x = x - A.c := Submodule.starProjection_eq_self_iff.mpr hx.1

lemma shorten (A : Power.Circle) (x y : E) : ‖radial A x - radial A y‖ ≤ ‖x-y‖ := by
  unfold radial
  rw [←map_sub,sub_sub_sub_cancel_right]
  exact (A.f.ker.starProjection.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) A.f.ker.starProjection_norm_le)

def size (A : Power.Circle) (δ : ℝ) (x : E) := max (δ - Metric.infDist x A.ring) 0

lemma size_lip (A : Power.Circle) (δ : ℝ) (x y : E) : |size A δ x - size A δ y| ≤ ‖x-y‖ := by
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  simpa [Real.dist_eq,dist_eq_norm] using (Metric.lipschitz_infDist_pt A.ring).dist_le_mul x y

lemma near (A : Power.Circle) (δ : ℝ) (hd' : δ ≤ A.r/2) (hne : A.ring.Nonempty)
    {x : E} (hx : size A δ x ≠ 0) : δ ≤ ‖radial A x‖ := by
  have hx' : Metric.infDist x A.ring < δ := by
    by_contra! n
    exact hx (max_eq_right (sub_nonpos.mpr n))
  obtain ⟨y,hy,hl⟩ := (Metric.infDist_lt_iff hne).mp hx'
  have a := (norm_sub_norm_le (radial A y) (radial A x)).trans (shorten A y x)
  rw [on_ring _ hy,hy.2,norm_sub_rev] at a
  rw [dist_eq_norm] at hl
  linarith

def field (A : Power.Circle) (δ : ℝ) (x : E) := size A δ x • normalize (radial A x)

lemma small (A : Power.Circle) (δ : ℝ) (hd : 0 < δ) (hd' : δ ≤ A.r/2)
    (hne : A.ring.Nonempty) (x y : E) :
    ‖field A δ x - field A δ y‖ ≤ 2 * ‖x-y‖ := by
  have lo (z) : 0 ≤ size A δ z := le_max_right _ _
  have hi (z) : size A δ z ≤ δ :=
    max_le (sub_le_self _ Metric.infDist_nonneg) hd.le
  have unit (z) (hz : size A δ z ≠ 0) : ‖normalize (radial A z)‖ = 1 :=
    norm_normalize_eq_one_iff.mpr (norm_pos_iff.mp (hd.trans_le (near A δ hd' hne hz)))
  have gap := size_lip A δ x y
  unfold field
  by_cases hx : size A δ x = 0
  · by_cases hy : size A δ y = 0
    · simp [hx,hy]
    rw [hx,zero_smul,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (lo y),
      unit y hy]
    rw [hx,zero_sub,abs_neg,abs_of_nonneg (lo y)] at gap
    linarith [lo y]
  by_cases hy : size A δ y = 0
  · rw [hy,zero_smul,sub_zero,norm_smul,Real.norm_eq_abs,abs_of_nonneg (lo x),
      unit x hx]
    rw [hy,sub_zero,abs_of_nonneg (lo x)] at gap
    linarith [lo x]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (size A δ x • normalize (radial A y)) _).trans
  rw [←smul_sub,←sub_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (lo x),unit y hy,mul_one,two_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_right (hi x) (norm_nonneg _)).trans
    ((rays hd (near A δ hd' hne hx) (near A δ hd' hne hy)).trans (shorten A x y))) gap

lemma point (A : Power.Circle) (v : E) (hm : v ∈ A.f.ker) (hn : ‖v‖ = 1) :
    A.c + A.r • v ∈ A.ring := by
  constructor
  · change A.c + A.r • v - A.c ∈ A.f.ker
    rw [add_sub_cancel_left]
    exact A.f.ker.smul_mem _ hm
  · rw [add_sub_cancel_left,norm_smul,hn,mul_one,Real.norm_eq_abs,abs_of_pos A.pos]

lemma extract (A : Power.Circle) {x : E} (hx : x ∈ A.ring) :
    ∃ v ∈ A.f.ker, ‖v‖ = 1 ∧ A.c + A.r • v = x := by
  have hn := norm_pos_iff.mp (show 0 < ‖x-A.c‖ by rw [hx.2];exact A.pos)
  refine ⟨normalize (x-A.c),A.f.ker.smul_mem _ hx.1,norm_normalize_eq_one_iff.mpr hn,?_⟩
  rw [←hx.2,norm_smul_normalize,add_sub_cancel]

lemma inhabited_ring (A : Power.Circle) : A.ring.Nonempty := by
  have p : Module.finrank ℝ A.f.ker = 2 := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero A.nonzero
    rw [finrank_euclideanSpace_fin] at h
    omega
  obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := A.f.ker)
    (fun e => by rw [e,finrank_bot] at p; contradiction)
  exact ⟨_,point A (normalize v) (A.f.ker.smul_mem _ hv)
    (norm_normalize_eq_one_iff.mpr hn)⟩

theorem resize (A : Power.Circle) (δ r : ℝ) (hd : 0 < δ) (hd' : δ ≤ A.r/2)
    (hr : 0 < r) (h : |r-A.r| ≤ δ/4) :
    ∃ m, Motion m ∧ (∀ t x, (∀ y ∈ A.ring, δ ≤ dist x y) → m t x = x) ∧
      (m 1 '' A.ring = ({A with r := r, pos := hr} : Power.Circle).ring) := by
  let B : Power.Circle := {A with r := r, pos := hr}
  let u (x : E) := ((r-A.r)/δ) • field A δ x
  have ne := inhabited_ring A
  obtain ⟨m,hm,he⟩ := perturb u (by
    intro x y
    have bound : |(r-A.r)/δ| ≤ 1/4 := by
      rw [abs_div,abs_of_pos hd,div_le_iff₀ hd];linarith
    unfold u
    rw [←smul_sub,norm_smul,Real.norm_eq_abs]
    have := mul_le_mul bound (small A δ hd hd' ne x y) (norm_nonneg _) (by norm_num)
    linarith)
  refine ⟨m,hm,fun t x hx => ?_,?_⟩
  · have off : δ ≤ Metric.infDist x A.ring := by
      by_contra! f
      obtain ⟨y,hy,hl⟩ := (Metric.infDist_lt_iff ne).mp f
      exact hl.not_ge (hx y hy)
    have zero : size A δ x = 0 := max_eq_right (sub_nonpos.mpr off)
    simp [he,u,field,zero]
  · have step (v : E) (hv : v ∈ A.f.ker) (hv' : ‖v‖ = 1) :
        m 1 (A.c + A.r • v) = A.c + r • v := by
      have on := point A v hv hv'
      have e : size A δ (A.c + A.r • v) = δ := by
        rw [size,Metric.infDist_zero_of_mem on,sub_zero,max_eq_left hd.le]
      rw [he,show (1:I).val = 1 from rfl,one_smul]
      unfold u
      rw [field,e,on_ring A on,add_sub_cancel_left,
        normalize_smul_of_pos A.pos,normalize_eq_self_of_norm_eq_one hv',smul_smul,
        div_mul_cancel₀ _ hd.ne',sub_smul]
      abel
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨v,hv,hn,rfl⟩ := extract A hx
      rw [step v hv hn]
      exact point B v hv hn
    · intro y hy
      obtain ⟨v,hv,hn,rfl⟩ := extract B hy
      exact ⟨_,point A v hv hn, step v hv hn⟩

end Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Moves
