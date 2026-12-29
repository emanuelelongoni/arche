import Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Shared

noncomputable section
namespace Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Angles
open Set Filter Topology
open scoped Real
open Arche.Lessons.First.W5Near.NormMetric (IsNorm)
open Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Shared

/-! The sign of a determinant detects the order of two rays in a half-turn. -/

variable {a b d : ℝ} {x y z : ℂ}

@[simp] lemma self_det (x : ℂ) : det x x = 0 := by unfold det; ring
lemma swap (x y : ℂ) : det x y = -det y x := by unfold det; ring
lemma det_left (r : ℝ) (x y : ℂ) : det (r • x) y = r * det x y := by
  simp only [det, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring
lemma det_right (r : ℝ) (x y : ℂ) : det x (r • y) = r * det x y := by
  rw [swap, det_left, swap y, mul_neg, neg_neg]

lemma dir_det (a b : ℝ) : det (dir a) (dir b) = Real.sin (b-a) := by
  simp only [det, dir_eq, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.sin_sub]
  ring

lemma pos (hx : Ray a x) (hy : Ray b y) (l : a < b) (u : b < a+π) : 0 < det x y := by
  obtain ⟨r,p,rfl⟩ := hx
  obtain ⟨s,q,rfl⟩ := hy
  rw [det_left, det_right, dir_det]
  exact mul_pos p (mul_pos q (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)))

lemma nonneg (hx : Ray a x) (hy : Ray b y) (l : a ≤ b) (u : b ≤ a+π) : 0 ≤ det x y := by
  obtain ⟨r,p,rfl⟩ := hx
  obtain ⟨s,q,rfl⟩ := hy
  rw [det_left, det_right, dir_det]
  exact mul_nonneg p.le (mul_nonneg q.le (Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith) (by linarith)))

lemma later (hx : Ray a x) (hy : Ray b y) (l : a+π ≤ b) (u : b ≤ a+2*π) : det x y ≤ 0 := by
  have t := nonneg hx.neg hy l (by linarith)
  rw [show det (-x) y = -det x y by simp only [det,Complex.neg_re,Complex.neg_im]; ring] at t
  exact neg_nonneg.mp t

lemma ray_after (a : ℝ) (hx : x ≠ 0) : ∃ t ∈ Ico a (a+2*π), Ray t x := by
  obtain ⟨k,hk,-⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos x.arg a
  refine ⟨_,hk,?_⟩
  rw [Ray, dir_per.sub_zsmul_eq k]
  exact ray_arg hx

lemma next (hx : Ray a x) (h : 0 < det x y) : ∃ b ∈ Ioo a (a+π), Ray b y := by
  obtain ⟨b,⟨l,u⟩,hb⟩ := ray_after a (x := y) (by
    rintro rfl; simp [det] at h)
  refine ⟨b,⟨l.lt_of_ne ?_,lt_of_not_ge (fun e => h.not_ge (later hx hb e u.le))⟩,hb⟩
  rintro rfl
  have e := nonneg hb hx le_rfl (by linarith [Real.pi_pos])
  rw [swap] at e
  linarith

/-- If the ray is outside a gap of less than π, at least one of the
two determinant coordinates is nonpositive. -/
lemma exterior (hx : Ray a x) (hy : Ray b y) (hz : Ray d z) (lt : a < b)
    (lo : b-2*π ≤ d) (hi : d ≤ a+2*π) (out : d ≤ a ∨ b ≤ d) :
    det z y ≤ 0 ∨ det x z ≤ 0 := by
  rcases out with h|h
  · rcases le_total (a-π) d with e|e
    · right; rw [swap]; exact neg_nonpos.mpr (nonneg hz hx h (by linarith))
    · exact Or.inl (later hz hy (by linarith) (by linarith))
  · rcases le_total d (b+π) with e|e
    · left; rw [swap]; exact neg_nonpos.mpr (nonneg hy hz h e)
    · exact Or.inr (later hx hz (by linarith) hi)

def first (x y : ℂ) : ℂ →ₗ[ℝ] ℝ where
  toFun z := det z y / det x y
  map_add' u v := by simp only [det, Complex.add_re, Complex.add_im]; ring
  map_smul' r u := by simp only [det_left, RingHom.id_apply, smul_eq_mul]; ring

def second (x y : ℂ) : ℂ →ₗ[ℝ] ℝ where
  toFun z := det x z / det x y
  map_add' u v := by simp only [det, Complex.add_re, Complex.add_im]; ring
  map_smul' r u := by simp only [det_right, RingHom.id_apply, smul_eq_mul]; ring

lemma first_apply (x y z : ℂ) : first x y z = det z y / det x y := rfl
lemma second_apply (x y z : ℂ) : second x y z = det x z / det x y := rfl

lemma basis (h : det x y ≠ 0) (z : ℂ) :
    first x y z • x + second x y z • y = z := by
  rw [first_apply, second_apply]
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
    smul_eq_mul] <;> field_simp <;> unfold det <;> ring

lemma values (h : det x y ≠ 0) : first x y x = 1 ∧ first x y y = 0 ∧
    second x y x = 0 ∧ second x y y = 1 := by
  simp [first_apply, second_apply, h]

lemma cone (hx : Ray a x) (hy : Ray b y) (hz : Ray d z)
    (l : a < b) (u : b < a+π) (ha : a ≤ d) (hb : d ≤ b) :
    0 ≤ first x y z ∧ 0 ≤ second x y z := by
  have p := (pos hx hy l u).le
  exact ⟨div_nonneg (nonneg hz hy hb (by linarith)) p,
    div_nonneg (nonneg hx hz ha (by linarith)) p⟩

lemma one_side (hx : Ray a x) (hy : Ray b y) (hz : Ray d z) (u : b < a+π)
    (ha : a ≤ d) (hb : d ≤ b) (L : ℂ →ₗ[ℝ] ℝ) (lx : L x = 1) (ly : L y = 1)
    (lz : L z = 1) : z ∈ segment ℝ x y := by
  rcases (ha.trans hb).eq_or_lt with e|lt
  · have eq := le_antisymm ha (hb.trans e.ge)
    subst b d
    obtain ⟨r,_,rfl⟩ := hx
    obtain ⟨s,_,rfl⟩ := hz
    rw [map_smul, smul_eq_mul] at lx lz
    have ne : L (dir a) ≠ 0 := by intro n; rw [n,mul_zero] at lx; exact zero_ne_one lx
    rw [mul_right_cancel₀ ne (lz.trans lx.symm)]
    exact left_mem_segment ℝ _ _
  obtain ⟨l,r⟩ := cone hx hy hz lt u ha hb
  have e := basis (pos hx hy lt u).ne' z
  have line := congrArg L e
  rw [map_add, map_smul, map_smul, lx, ly, lz, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one] at line
  exact ⟨_,_,l,r,line,e⟩

lemma through {N : ℂ → ℝ} (h : IsNorm ℝ N) (hz : z ∈ segment ℝ x y) :
    N (z-x) + N (y-z) = N (y-x) := by
  obtain ⟨r,s,hr,hs,e,rfl⟩ := hz
  have l : r • x + s • y - x = s • (y-x) := by
    rw [show r = 1-s by linarith, sub_smul, one_smul, smul_sub]; abel
  have r' : y - (r • x + s • y) = r • (y-x) := by
    rw [show s = 1-r by linarith, sub_smul, one_smul, smul_sub]; abel
  rw [l, r', homogeneous h hs, homogeneous h hr, ← add_mul, add_comm s r, e, one_mul]

/-- On a radial graph any connected arc where L ≥ 1 lies in a strict half-turn. -/
lemma narrow {X : ℝ → ℂ} (hX : Radial X) (L : ℂ →ₗ[ℝ] ℝ)
    (h : ∀ t ∈ Icc a b, 1 ≤ L (X t)) : b < a+π := by
  by_contra! hle
  have p := h a ⟨le_rfl,by linarith [Real.pi_pos]⟩
  have q := h (a+π) ⟨by linarith [Real.pi_pos],hle⟩
  obtain ⟨r,pr,e⟩ := hX.ray a
  obtain ⟨s,ps,e'⟩ := hX.ray (a+π)
  rw [e,map_smul,smul_eq_mul] at p
  rw [e',dir_pi,map_smul,map_neg,smul_eq_mul] at q
  exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos ps.le
    (neg_nonpos.mpr (nonneg_of_mul_nonneg_right (zero_le_one.trans p) pr))))
      (zero_lt_one.trans_le q)

end Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Angles
