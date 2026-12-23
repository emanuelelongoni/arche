import Mathlib

namespace Arche.Lessons.CompactSpaces.Tietze
open Set Filter Topology
variable {X : Type*} [TopologicalSpace X] [NormalSpace X] {A : Set X}

private lemma third (hc : IsClosed A) (f : C(A,ℝ)) {c : ℝ} (p : 0 < c)
    (b : ∀ x, |f x| ≤ c) :
    ∃ g : C(X,ℝ), (∀ x, |g x| ≤ c/3) ∧ ∀ x : A, |f x - g x| ≤ c*(2/3) := by
  have e := hc.isClosedEmbedding_subtypeVal
  have l := e.isClosedMap _ (isClosed_Iic.preimage f.continuous (t := Iic (-(c/3))))
  have r := e.isClosedMap _ (isClosed_Ici.preimage f.continuous (t := Ici (c/3)))
  obtain ⟨g,gl,gr,gb⟩ := exists_bounded_mem_Icc_of_closed_of_le l r
    (disjoint_image_of_injective e.injective (Disjoint.preimage _
      (Iic_disjoint_Ici.mpr (by linarith)))) (show -(c/3) ≤ c/3 by linarith)
  refine ⟨⟨g,g.continuous⟩, fun x => abs_le.mpr (gb x), fun x => ?_⟩
  change |f x - g x| ≤ _
  obtain ⟨a,d⟩ := abs_le.mp (b x)
  obtain ⟨u,v⟩ := gb x
  by_cases h : f x ≤ -(c/3)
  · have t : g x = -(c/3) := gl ⟨x,h,rfl⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  by_cases k : c/3 ≤ f x
  · have t : g x = c/3 := gr ⟨x,k,rfl⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma bounded (hc : IsClosed A) (f : C(A,ℝ)) (b : ∀ x, |f x| ≤ 1) :
    ∃ F : C(X,ℝ), (∀ x, |F x| ≤ 1) ∧ ∀ x : A, F x = f x := by
  let q : ℝ := 2/3
  have qp : 0 < q := by norm_num [q]
  have qt : q < 1 := by norm_num [q]
  let R (n : ℕ) := {r : C(A,ℝ) // ∀ x, |r x| ≤ q^n}
  have step (n : ℕ) (r : R n) := third hc r.val (pow_pos qp n) r.property
  choose g bg err using step
  let r : ∀ n, R n := Nat.rec (motive := R) ⟨f, by simpa using b⟩
    (fun n t => ⟨t.val - (g n t).restrict A, err n t⟩)
  let u (n : ℕ) := g n (r n)
  have bound (n : ℕ) (x : X) : ‖u n x‖ ≤ q^n/3 := by
    rw [Real.norm_eq_abs]
    exact bg n (r n) x
  have sm := (summable_geometric_of_lt_one qp.le qt).div_const 3
  let F : C(X,ℝ) := ⟨_, continuous_tsum (fun n => (u n).continuous) sm bound⟩
  have lim (x : X) := (Summable.of_norm_bounded sm (fun n => bound n x)).hasSum.tendsto_sum_nat
  refine ⟨F, fun x => ?_, fun x => ?_⟩
  · have h (n : ℕ) : |∑ i ∈ Finset.range n, u i x| ≤ 1 - q^n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, pow_succ]
        apply (abs_add_le ..).trans
        have t := bound n x
        rw [Real.norm_eq_abs] at t
        rw [show q^n*q = q^n*(2/3) from rfl]
        linarith
    exact le_of_tendsto (lim x).abs (Eventually.of_forall fun n =>
      (h n).trans (sub_le_self _ (pow_pos qp n).le))
  · have h (n : ℕ) : f x - (∑ i ∈ Finset.range n, u i x.val) = (r n).val x := by
      induction n with
      | zero => simp [r]
      | succ n ih =>
        rw [Finset.sum_range_succ, ← sub_sub, ih]
        rfl
    have l : Tendsto (fun n => f x - ∑ i ∈ Finset.range n, u i x.val) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs, h]; exact (r n).property x)
        (tendsto_pow_atTop_nhds_zero_of_lt_one qp.le qt)
    exact (sub_eq_zero.mp (tendsto_nhds_unique (tendsto_const_nhds.sub (lim x.val)) l)).symm

/-- top.compact.tietze.proof. Both extension assertions, with interval membership as bounds. -/
theorem extensions (hc : IsClosed A) :
    (∀ f : C(A,ℝ), (∀ x, |f x| ≤ 1) →
      ∃ F : C(X,ℝ), (∀ x, |F x| ≤ 1) ∧ ∀ x : A, F x = f x) ∧
    ∀ f : C(A,ℝ), ∃ G : C(X,ℝ), ∀ x : A, G x = f x := by
  refine ⟨bounded hc, fun f => ?_⟩
  let h : C(A,ℝ) := ⟨fun x => f x / (1 + |f x|), f.continuous.div
    (continuous_const.add f.continuous.abs) (fun x => by positivity)⟩
  have small (x : A) : |h x| < 1 := by
    change |f x / (1 + |f x|)| < 1
    rw [abs_div, abs_of_pos (show 0 < 1 + |f x| by positivity)]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨F,b,e⟩ := bounded hc h (fun x => (small x).le)
  have cl := isClosed_eq F.continuous.abs (continuous_const (y := (1 : ℝ)))
  obtain ⟨u,z,o,w⟩ := exists_continuous_zero_one_of_isClosed cl hc
    (disjoint_left.mpr fun x hx ha => (small ⟨x,ha⟩).ne ((congrArg abs (e ⟨x,ha⟩)).symm.trans hx))
  let v := u * F
  have lt (x : X) : |v x| < 1 := by
    change |u x * F x| < 1
    rcases (b x).eq_or_lt with he|hl
    · have hz : u x = 0 := z he
      simp [hz]
    rw [abs_mul, abs_of_nonneg (w x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (w x).2).trans_lt hl
  refine ⟨⟨fun x => v x / (1 - |v x|), v.continuous.div
    (continuous_const.sub v.continuous.abs) (fun x => (sub_pos.mpr (lt x)).ne')⟩, fun x => ?_⟩
  have ho : u x = 1 := o x.property
  change u x * F x / (1 - |u x * F x|) = _
  rw [ho, one_mul, e]
  change f x / (1 + |f x|) / (1 - |f x / (1 + |f x|)|) = _
  have p : 0 < 1 + |f x| := by positivity
  rw [abs_div, abs_of_pos p, div_eq_iff ((sub_pos.mpr ((div_lt_one p).mpr (by linarith))).ne')]
  field_simp
  ring
end Arche.Lessons.CompactSpaces.Tietze
