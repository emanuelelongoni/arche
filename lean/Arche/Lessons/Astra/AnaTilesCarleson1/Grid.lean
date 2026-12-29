import Arche.Lessons.Astra.AnaTilesCarleson1.Shared

namespace Arche.Lessons.Astra.AnaTilesCarleson1.Grid
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.AnaTilesCarleson1.Shared
open scoped SchwartzMap FourierTransform ComplexConjugate
set_option maxHeartbeats 600000
open Arche.Lessons.Astra.AnaTilesCarleson1


variable {I J K : D} {x y : ℝ} {a b k : ℤ}

theorem pos (I : D) : 0 < I.len := by unfold D.len;positivity
theorem ends (I : D) : I.lo < I.hi := by unfold D.hi;linarith [pos I]
theorem left (I : D) : I.lo ∈ I.box := ⟨le_rfl,ends I⟩
theorem center (I : D) : I.mid ∈ I.box := by
  unfold D.box D.mid D.hi; constructor <;> linarith [pos I]

theorem vol (I : D) : volume.real I.box = I.len := by
  rw [D.box,Real.volume_real_Ico,D.hi,add_sub_cancel_left,max_eq_left (pos I).le]

theorem wide_vol (I : D) : volume.real I.triple = 3*I.len := by
  rw [D.triple,Real.volume_real_Ico,D.hi,max_eq_left (by linarith [pos I])];ring

theorem near (h : x ∈ I.box) : |x-I.mid| ≤ I.len/2 := by
  rw [D.box,D.hi] at h; rw [abs_le,D.mid];constructor <;> linarith [h.1,h.2]

theorem close (h : x ∈ I.box) (g : y ∈ I.box) : |x-y| ≤ I.len := by
  rw [D.box,D.hi] at h g; rw [abs_le];constructor <;> linarith [h.1,h.2,g.1,g.2]

theorem wide (h : x ∈ I.triple) (g : y ∈ I.triple) : |x-y| ≤ 3*I.len := by
  rw [D.triple,D.hi] at h g; rw [abs_le];constructor <;> linarith [h.1,h.2,g.1,g.2]

theorem in_triple (I : D) : I.box ⊆ I.triple :=
  Ico_subset_Ico (sub_le_self _ (pos I).le) (le_add_of_nonneg_right (pos I).le)

theorem far (h : x ∈ I.box) (g : y ∉ I.triple) : I.len ≤ |x-y| := by
  rw [D.triple,mem_Ico,not_and_or,not_le,not_lt] at g
  rcases g with g|g
  · linarith [h.1,le_abs_self (x-y)]
  · linarith [h.2,neg_le_abs (x-y)]

theorem sub (h : I.box ⊆ J.box) : J.lo ≤ I.lo ∧ I.hi ≤ J.hi :=
  (Ico_subset_Ico_iff (ends I)).mp h

theorem len_le (h : I.box ⊆ J.box) : I.len ≤ J.len := by
  obtain ⟨a,b⟩ := sub h;unfold D.hi at b;linarith

theorem triples (h : I.box ⊆ J.box) : I.triple ⊆ J.triple :=
  Ico_subset_Ico (sub_le_sub (sub h).1 (len_le h)) (add_le_add (sub h).2 (len_le h))

theorem le_iff : I.len ≤ J.len ↔ I.k ≤ J.k := zpow_le_zpow_iff_right₀ (by norm_num)
theorem lt_iff : I.len < J.len ↔ I.k < J.k := zpow_lt_zpow_iff_right₀ (by norm_num)

theorem twice (h : I.len < J.len) : 2*I.len ≤ J.len := by
  rw [mul_comm,D.len,← zpow_add_one₀ (by norm_num : (2:ℝ) ≠ 0)]
  exact (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mpr (by have := lt_iff.mp h;omega)

theorem four (h : 2*I.len < J.len) : 4*I.len ≤ J.len := by
  have p : I.parent.len = 2*I.len := by
    change (2:ℝ)^(I.k+1) = 2*(2:ℝ)^I.k
    rw [zpow_add_one₀ (by norm_num : (2:ℝ) ≠ 0),mul_comm]
  linarith [twice (show I.parent.len < J.len from p.trans_lt h)]

theorem level (k : ℤ) (x : ℝ) : x ∈ (D.atLevel k x).box := by
  have p : 0 < (2:ℝ)^k := by positivity
  change _ ∈ Ico ((⌊x/(2:ℝ)^k⌋ : ℝ)*(2:ℝ)^k) (_+(2:ℝ)^k)
  refine ⟨(le_div_iff₀ p).mp (Int.floor_le _),?_⟩
  simpa only [add_mul,one_mul] using! (div_lt_iff₀ p).mp (Int.lt_floor_add_one (x/2^k))

/-- The coarser grid points belong to the finer grid. -/
theorem grid (h : I.len ≤ J.len) (z : ℤ) : ∃ w : ℤ, (z:ℝ) * J.len = (w:ℝ) * I.len := by
  have b := le_iff.mp h
  let i := (J.k-I.k).toNat
  have hi : J.k = (i:ℤ)+I.k := by unfold i;omega
  refine ⟨z*2^i,?_⟩
  unfold D.len
  rw [hi,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast]
  push_cast;ring

theorem cut (z : ℤ) (h : I.lo < z * I.len) : I.hi ≤ z * I.len := by
  have p : (I.j:ℝ) < z := (mul_lt_mul_iff_left₀ (pos I)).mp h
  have a : I.j+1 ≤ z := by exact Int.add_one_le_of_lt (by exact_mod_cast p)
  have b : (I.j:ℝ)+1 ≤ z := by exact_mod_cast a
  simpa only [D.hi,D.lo,add_mul,one_mul] using mul_le_mul_of_nonneg_right b (pos I).le
end
end Arche.Lessons.Astra.AnaTilesCarleson1.Grid

