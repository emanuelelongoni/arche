import Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1.Mix
import Arche.Lessons.Astra.ProbWalksChanceAndNets1.Upper

namespace Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1.Projection
noncomputable section
open Arche.Lessons.Astra.ProbWalksChanceAndNets1 Arche.Lessons.Astra.ProbWalksChanceAndNets1.Shared Arche.Lessons.Astra.ProbWalksChanceAndNets1.Gate
open Arche.Lessons.FiniteChance
open Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1 Bounds
open Finset

def flip (u : V) : V := (u.1,-u.2)

lemma reflect (f : V → ℝ) (n : ℕ) (u : V) :
    C.P n f (flip u) = C.P n (fun v => f (flip v)) u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rcases u with ⟨x,y⟩
    rw [show flip (x,y) = (x,-y) from rfl,Cstep,Cstep]
    simp_rw [← ih]
    by_cases h : y = 0
    · simp [h,flip]; ring
    simp [h,flip,show -y+1 = -(y-1) by ring, show -y-1 = -(y+1) by ring]
    ring

def foldedPay (d : ℕ → ℕ) (x : ℤ) (i : ℕ) (y : ℤ) (j : ℕ) : ℝ :=
  if x = y ∧ i = j then 1 / d i else 0

def folds (f : V × V → ℝ) (d : ℕ → ℕ) : Prop :=
  ∀ v w : V, (f (v,w) + f (v,flip w))/2 = foldedPay d v.1 (ht v) w.1 (ht w)

lemma signs (v w : V) :
    (v.1 = w.1 ∧ ht v = ht w) ↔ v = w ∨ v = flip w := by
  simp only [Prod.ext_iff,ht,flip]
  omega

lemma fold_met : folds met Shared.side := by
  intro v w
  simp only [foldedPay,signs,met,Shared.side]
  repeat' first | split | (solve | norm_num) | (solve | simp only [Prod.ext_iff,ht,flip] at *; omega)

lemma fold_reward : folds reward Shared.tooth := by
  intro v w
  simp only [foldedPay,signs,reward,Shared.tooth,weight]
  repeat' first | split | (solve | norm_num) | (solve | norm_num; ring) |
    (solve | simp only [Prod.ext_iff,ht,flip] at *; omega)

abbrev T := ℕ × ℕ
def joint (n : ℕ) (f : T → T → ℝ) :=
  L.P n (fun a => L.P n (f a) (0,0)) (0,0)

def horizontalTie (d : ℕ → ℕ) (a b : T) : ℝ :=
  if a.1 = b.1 then Polya.u Polya.line (a.2+b.2) 0 / d a.1 else 0

lemma project_pair (n : ℕ) {f : V × V → ℝ} {d : ℕ → ℕ} (h : folds f d) :
    D.P n f (0,0) = joint n (horizontalTie d) := by
  let g (z : V × V) := foldedPay d z.1.1 (ht z.1) z.2.1 (ht z.2)
  have e : D.P n f (0,0) = D.P n g (0,0) := by
    rw [product,product]
    refine congrArg (fun u => C.P n u 0) ?_
    funext v
    have eq : (fun w => g (v,w)) = fun w => (f (v,w) + f (v,flip w))/2 :=
      funext fun w => (h v w).symm
    rw [eq, C.div n _ (fun w => f (v,w) + f (v,flip w)), Rule.add,
        ← reflect (fun w => f (v,w))]
    rw [show flip 0 = 0 from by simp [flip]]
    ring
  rw [e]
  unfold g
  rw [Upper.condition]
  suffices ∀ a b : T, S.P a.2 (fun x => S.P b.2 (fun y => foldedPay d x a.1 y b.1) 0) 0 =
      horizontalTie d a b by simp_rw [this]; rfl
  intro a b
  by_cases u : a.1 = b.1
  · have eq (x : ℤ) : (fun y => foldedPay d x a.1 y b.1) = fun y => δ x y / d a.1 := by
      funext y
      simp [foldedPay,u,δ,eq_comm (a := x),ite_div]
    simp_rw [eq, S.div b.2 _ (δ _) 0]
    rw [S.div a.2 _ (fun x => S.P b.2 (δ x) 0),difference,sub_zero,horizontalTie,ite_eq_left u]
  simp [horizontalTie,foldedPay,u,Rule.cn]

def valid (N : ℕ) (a : T) := a.1 + a.2 ≤ N ∧ (a.1 + a.2)%2 = N%2

lemma close_avg {N : ℕ} {f g : T → ℝ} {c : ℝ}
    (a : ∀ z, valid N z → |f z - g z| ≤ c)
    (n i j : ℕ) (h : i+j+n ≤ N) (e : (i+j+n)%2 = N%2) :
    |L.P n f (i,j) - L.P n g (i,j)| ≤ c := by
  induction n generalizing i j with
  | zero => exact a _ ⟨h,e⟩
  | succ n ih =>
    cases i with
    | zero =>
      rw [Lzero,Lzero,abs_le]
      have h1 := abs_le.mp (ih 1 j (by omega) (by omega))
      have h2 := abs_le.mp (ih 0 (j+1) (by omega) (by omega))
      constructor <;> linarith
    | succ i =>
      rw [Lsucc,Lsucc,abs_le]
      have h1 := abs_le.mp (ih (i+2) j (by omega) (by omega))
      have h2 := abs_le.mp (ih i j (by omega) (by omega))
      constructor <;> linarith

lemma close_joint {n : ℕ} {f g : T → T → ℝ} {c : ℝ}
    (a : ∀ u v, valid n u → valid n v → |f u v - g u v| ≤ c) :
    |joint n f - joint n g| ≤ c :=
  close_avg (N := n) (fun u hu => close_avg (N := n) (fun v hv => a u v hu hv)
    n 0 0 (by omega) (by omega)) n 0 0 (by omega) (by omega)

lemma joint_ext {n : ℕ} {f g : T → T → ℝ}
    (a : ∀ u v, valid n u → valid n v → f u v = g u v) : joint n f = joint n g := by
  suffices |joint n f - joint n g| ≤ 0 by simpa [sub_eq_zero] using this
  exact close_joint fun u v hu hv => by rw [a u v hu hv]; simp

lemma joint_sum {ι : Type} (s : Finset ι) (n : ℕ) (f : ι → T → T → ℝ) :
    joint n (fun u v => ∑ i ∈ s, f i u v) = ∑ i ∈ s, joint n (f i) := by
  unfold joint
  simp_rw [L.sum n s (fun i v => f i _ v)]
  exact L.sum n s (fun i u => L.P n (f i u) (0,0)) _

lemma joint_mul (n : ℕ) (c : ℝ) (f : T → T → ℝ) :
    joint n (fun u v => c * f u v) = c * joint n f := by
  simp only [joint,Rule.mul]

/-- The transition on the half line is symmetric. We can move the
step from the initial index to the terminal one. -/
lemma move_step (x : ℝ) (i j n : ℕ) :
    row x j (n+1) i = (row x (j+1) n i +
      if j = 0 then x * row x 0 n i else row x (j-1) n i) / 2 := by
  induction n generalizing i j with
  | zero =>
    simp only [row]
    split_ifs <;> first | omega | ring
  | succ n ih =>
    conv_lhs =>
      rw [row]
      simp only [ih]
    simp only [row]
    split_ifs <;> ring

def evalSite (x : ℝ) (k : ℕ) (u : T) := (if u.1 = k then 1 else 0 : ℝ) * x^u.2

lemma generating (x : ℝ) (k n j t : ℕ) :
    L.P n (evalSite x k) (j,t) = row x j n k * x^t := by
  induction n generalizing j t with
  | zero => simp [evalSite,row,eq_comm (a := j)]
  | succ n ih =>
    rw [move_step]
    cases j with
    | zero =>
      rw [Lzero,ih,ih,pow_succ]
      simp only [ite_true]
      ring
    | succ j =>
      rw [Lsucc,ih,ih]
      simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
      ring

def tilted (d : ℕ → ℕ) (x : ℝ) (u v : T) :=
  if u.1 = v.1 then x^(u.2+v.2) / d u.1 else 0

lemma product_site (n k : ℕ) (x : ℝ) :
    joint n (fun u v => evalSite x k u * evalSite x k v) = row x 0 n k ^ 2 := by
  simp only [joint,Rule.mul,generating,pow_zero,mul_one]
  rw [show (fun u => evalSite x k u * row x 0 n k) = fun u => row x 0 n k * evalSite x k u by
    funext; ring,Rule.mul,generating]
  ring

lemma square_sum (n N : ℕ) (hn : n < N) (d : ℕ → ℕ) (x : ℝ) :
    joint n (tilted d x) = ∑ i ∈ range N, row x 0 n i ^ 2 / d i := by
  have E : joint n (tilted d x) = joint n (fun u v => ∑ i ∈ range N,
      (1 / (d i:ℝ)) * (evalSite x i u * evalSite x i v)) := by
    apply joint_ext
    intro u v hu hv
    have mem : u.1 ∈ range N := mem_range.mpr (by unfold valid at hu; omega)
    rw [sum_eq_single_of_mem u.1 mem]
    · by_cases eq : u.1 = v.1
      · simp [eq,tilted,evalSite,pow_add]; ring
      simp [tilted,evalSite,eq,Ne.symm eq]
    intro i _ ne
    simp [evalSite,Ne.symm ne]
  rw [E,joint_sum _ _ (fun i u v => (1 / (d i:ℝ)) * (evalSite x i u * evalSite x i v))]
  apply sum_congr rfl
  intro i _
  rw [joint_mul,product_site]
  ring

open Mix

lemma compare_moment (n : ℕ) (hn : n ≤ 10000) (d : ℕ → ℕ) (hd : ∀ i, 0 < d i)
    (u v : T) (hu : valid n u) (hv : valid n v) :
    |horizontalTie d u v - mix (fun r => tilted d (param r) u v)| ≤ 0.00000004 := by
  by_cases e : u.1 = v.1
  · obtain ⟨m,hm,eq⟩ : ∃ m : ℕ, m ≤ 10000 ∧ u.2 + v.2 = 2*m := by
      unfold valid at hu hv
      exact ⟨(u.2+v.2)/2,by omega,by omega⟩
    have a : Polya.u Polya.line (2*m) 0 = Polya.a m := Polya.evenLine m
    simp only [horizontalTie,tilted,ite_eq_left e,eq,a]
    have b : mix (fun r => param r ^ (2*m) / (d u.1:ℝ)) =
        mix (fun r => param r ^ (2*m)) / d u.1 := by
      simp only [mix,← mul_div_assoc,← sum_div]
    rw [b]
    exact Bounds.weighted (moment m hm) (hd _)
  simp only [horizontalTie,tilted,ite_eq_right e,mix_const]
  norm_num

lemma at_time (n N : ℕ) (hn : n < N) (t : N ≤ 10001) (f : V × V → ℝ)
    (d : ℕ → ℕ) (hd : ∀ i, 0 < d i) (h : folds f d) :
    |D.P n f (0,0) - mix (fun r => ∑ i ∈ range N, row (param r) 0 n i ^ 2 / d i)| ≤
      0.00000004 := by
  have B := close_joint (compare_moment n (by omega) d hd)
  rw [project_pair n h]
  refine le_trans (le_of_eq ?_) B
  congr 2
  unfold mix
  rw [joint_sum data n (fun (p : ℕ × ℕ) u v => param p.2 * tilted d (param p.1) u v)]
  simp_rw [joint_mul,square_sum n N hn]

def mean (N : ℕ) (f : V × V → ℝ) := ∑ m ∈ range (N+1), D.P m f (0,0)

lemma approximate (N : ℕ) (t : N ≤ 10000) (f : V × V → ℝ)
    (d : ℕ → ℕ) (hd : ∀ i, 0 < d i) (h : folds f d)
    (val : ℕ → ℝ) (check : ∀ p ∈ data,
      |val p.1 - amount (param p.1) 0 (N+1) d| ≤ 0.0004) :
    |mean N f - mix val| ≤ 0.00081 := by
  let g (r : ℕ) := amount (param r) 0 (N+1) d
  apply (abs_sub_le _ (mix g) _).trans
  have B : |mean N f - mix g| ≤ (N+1:ℝ)*0.00000004 := by
    have E : mix g = ∑ n ∈ range (N+1), mix (fun r =>
        ∑ i ∈ range (N+1), row (param r) 0 n i ^ 2 / d i) := by
      simp only [mix,g,amount,zero_add,mul_sum]
      rw [sum_comm]
    rw [E,mean,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    simpa using sum_le_sum (s := range (N+1))
      (fun m hm => at_time m (N+1) (mem_range.mp hm) (by omega) f d hd h)
  have W := near val g 0.0004 check
  rw [abs_sub_comm (mix g) (mix val)]
  have t' : (N:ℝ) ≤ 10000 := by exact_mod_cast t
  linarith

end
end Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1.Projection
