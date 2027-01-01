import Arche.Developments.OneProof.Claim12

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevAnaContractBanachOneProofManySpaces1.Tents

open Set BoundedContinuousFunction
open Arche.Developments.OneProof
open Arche.Developments.OneProof.Claim12 (s s_eq s_continuous s_add_one Points)

noncomputable section

def Solves (c : ℝ) (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ (∀ x, f (x+1) = f x) ∧ ∀ x, f x = s x + c * f (2*x)

def F (c : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, c^k * s (2^k * x)

lemma half (x : ℝ) : |s x| ≤ 1/2 := by
  rw [s_eq, abs_abs]
  exact abs_sub_round x

/-- On the complete space of bounded continuous periodic functions of Claim 12. -/
def step (c : ℝ) (f : Points) : Points :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun x => s x + c * f.1 (2*x))
    (by have := s_continuous; fun_prop) (1/2 + |c| * ‖f.1‖) (fun x => by
      apply (norm_add_le _ _).trans
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact add_le_add (half x) (mul_le_mul_of_nonneg_left
        (f.1.norm_coe_le_norm (2*x)) (abs_nonneg _))), fun x => by
    change s (x+1) + c * f.1 (2*(x+1)) = s x + c * f.1 (2*x)
    rw [s_add_one, show 2*(x+1) = 2*x+1+1 by ring, f.2, f.2]⟩

lemma contract (c : ℝ) (f g : Points) :
    dist (step c f) (step c g) ≤ |c| * dist f g := by
  refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun x => ?_
  change dist (s x + c * f.1 (2*x)) (s x + c * g.1 (2*x)) ≤ |c| * dist f.1 g.1
  rw [Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, ← Real.dist_eq]
  exact mul_le_mul_of_nonneg_left (dist_coe_le_dist _) (abs_nonneg _)

def start : Points := ⟨0,fun _ => rfl⟩

lemma first (c : ℝ) : dist start (step c start) ≤ 1/2 := by
  refine (BoundedContinuousFunction.dist_le (by norm_num)).mpr fun x => ?_
  change dist (0 : ℝ) (s x + c * 0) ≤ 1/2
  simpa [Real.dist_eq] using half x

lemma walk (c : ℝ) (n : ℕ) (x : ℝ) : ((step c)^[n] start).1 x = F c n x := by
  induction n generalizing x with
  | zero => simp [start,F]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change s x + c * ((step c)^[n] start).1 (2*x) = F c (n+1) x
    rw [ih, F, F, Finset.sum_range_succ', Finset.mul_sum, add_comm]
    simp only [pow_zero, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ c, pow_succ (2 : ℝ), mul_assoc (2^k)]
    ring

theorem solution (c : ℝ) (hc : |c| < 1) :
    ∃ f, Solves c f ∧ (∀ g, Solves c g → g = f) ∧
      ∀ n x, |f x - F c n x| ≤ |c|^n / (2 * (1 - |c|)) := by
  have := Claim12.complete
  have : Nonempty Points := ⟨start⟩
  obtain ⟨f,fix,uniq,err,_⟩ := Room.banach (abs_nonneg c) hc (step c) (contract c)
  refine ⟨f.1, ⟨f.1.continuous, f.2, fun x => ?_⟩, fun g hg => ?_, fun n x => ?_⟩
  · exact (DFunLike.congr_fun (congrArg Subtype.val fix) x).symm
  · obtain ⟨C,hC⟩ := (Function.Periodic.isBounded_of_continuous (f := g) (c := 1)
      hg.2.1 one_ne_zero hg.1).exists_norm_le
    let G : Points := ⟨BoundedContinuousFunction.ofNormedAddCommGroup g hg.1 C
      (fun x => hC _ (mem_range_self x)), hg.2.1⟩
    have e : step c G = G := Subtype.ext (BoundedContinuousFunction.ext fun x => (hg.2.2 x).symm)
    exact congrArg (fun p : Points => (p.1 : ℝ → ℝ)) (uniq G e)
  · rw [← walk, ← Real.dist_eq, dist_comm]
    refine (dist_coe_le_dist x).trans ((err start n).trans ?_)
    calc
      _ ≤ (1/2) * |c|^n / (1 - |c|) := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (first c) (by positivity)) (by linarith)
      _ = _ := by rw [← div_div]; ring

lemma tent (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : s x = min x (1-x) := by
  rcases hx.2.eq_or_lt with rfl | lt
  · have h := s_add_one 0
    norm_num [s_eq] at h ⊢
  rw [s_eq, abs_sub_round_eq_min, Int.fract_eq_self.mpr ⟨hx.1,lt⟩]

/-- At the largest error on [0,1], the equation bounds the error by a quarter of itself. -/
theorem quarter (f : ℝ → ℝ) (hf : Solves (1/4) f) :
    ∀ x ∈ Icc (0 : ℝ) 1, f x = 2*x*(1-x) := by
  let gap (x : ℝ) := |f x - 2*x*(1-x)|
  have cont : Continuous gap := by have := hf.1; unfold gap; fun_prop
  obtain ⟨x,hx,maximal⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show (0 : ℝ) ≤ 1 by norm_num)) cont.continuousOn
  have scale (z : ℝ) : |1/4 * z| = 1/4 * |z| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1/4)]
  have one : ∃ y ∈ Icc (0 : ℝ) 1, gap x = 1/4 * gap y := by
    rcases le_total x (1/2) with h | h
    · refine ⟨2*x,⟨by linarith [hx.1],by linarith⟩,?_⟩
      unfold gap
      rw [hf.2.2 x, tent x hx, min_eq_left (by linarith), ← scale]
      congr 1
      ring
    · have eq : f (2*x) = f (2*x-1) := by simpa using hf.2.1 (2*x-1)
      refine ⟨2*x-1,⟨by linarith,by linarith [hx.2]⟩,?_⟩
      unfold gap
      rw [hf.2.2 x, eq, tent x hx, min_eq_right (by linarith), ← scale]
      congr 1
      ring
  obtain ⟨y,hy,e⟩ := one
  have le : gap y ≤ gap x := maximal hy
  intro z hz
  have bound : gap z ≤ gap x := maximal hz
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  change gap z = 0
  linarith [show 0 ≤ gap z from abs_nonneg _]

lemma thirds (k : ℕ) :
    s (2^k * (1/3)) = 1/3 ∧ s (2^k * (2/3)) = 1/3 := by
  induction k with
  | zero =>
    norm_num [tent _ (show (1/3 : ℝ) ∈ Icc 0 1 by norm_num),
      tent _ (show (2/3 : ℝ) ∈ Icc 0 1 by norm_num)]
  | succ k ih =>
    have p : Function.Periodic s 1 := s_add_one
    have h := p.nat_mul (2^k) (2^k * (1/3))
    push_cast at h
    rw [pow_succ, mul_assoc, mul_assoc (2^k), show (2*(1/3) : ℝ) = 2/3 by norm_num,
      show (2*(2/3) : ℝ) = 1/3 + 1 by norm_num, mul_add, h]
    exact ⟨ih.2,ih.1⟩

theorem unbounded (c : ℝ) (hc : 1 ≤ c) (R : ℝ) : ∃ n, R < F c n (1/3) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (3*R)
  refine ⟨n,?_⟩
  calc
    R < ∑ _k ∈ Finset.range n, (1/3 : ℝ) := by simp; linarith
    _ ≤ F c n (1/3) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [(thirds k).1]
      exact le_mul_of_one_le_left (by norm_num) (one_le_pow₀ hc)

/-- Claim m20. -/
theorem certificate :
    (∀ c : ℝ, |c| < 1 → ∃ f, Solves c f ∧ (∀ g, Solves c g → g = f) ∧
      ∀ n x, |f x - F c n x| ≤ |c|^n / (2 * (1 - |c|))) ∧
    (∀ f, Solves (1/4) f → ∀ x ∈ Icc (0 : ℝ) 1, f x = 2*x*(1-x)) ∧
    ∀ c : ℝ, 1 ≤ c → ∀ R : ℝ, ∃ n, R < F c n (1/3) :=
  ⟨solution,quarter,unbounded⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaContractBanachOneProofManySpaces1.Tents
