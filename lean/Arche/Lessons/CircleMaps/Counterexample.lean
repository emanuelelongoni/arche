import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Arche.Lessons.Approximation.Kronecker
import Arche.Lessons.CircleMaps.Semiconjugacy
namespace Arche.Lessons.CircleMaps.Counterexample
open Set Filter Topology Function Shared Semiconjugacy MeasureTheory
noncomputable section

/-- The length of the interval with the number `n`. -/
def len (n : ℤ) : ℝ := 1/((|(n:ℝ)|+2)*(|(n:ℝ)|+3))
lemma len_pos (n : ℤ) : 0 < len n := by unfold len; positivity
lemma len_lt (n : ℤ) : len n < 1 := by
  unfold len
  rw [div_lt_one (by positivity)]
  nlinarith [abs_nonneg (n:ℝ)]

lemma telescope (c : ℝ) (hc : 0 < c) : HasSum (fun n : ℕ => 1/((n+c)*(n+c+1))) (1/c) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity)]
  have e (N : ℕ) : ∑ n ∈ Finset.range N, 1/((n+c)*(n+c+1)) = 1/c - 1/(N+c) := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ,ih]; push_cast; field_simp; ring
  simp only [e]
  have t : Tendsto (fun N : ℕ => 1/((N:ℝ)+c)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa using t.const_sub (1/c)

/-- The lengths have the sum `5/6`. -/
lemma len_sum : HasSum len (5/6) := by
  have a : HasSum (fun n : ℕ => len n) (1/2) := by
    convert telescope 2 two_pos using 2 with n
    unfold len
    rw [Int.cast_natCast,abs_of_nonneg (by positivity)]
    ring
  have b : HasSum (fun n : ℕ => len (-(n+1:ℤ))) (1/3) := by
    convert telescope 3 three_pos using 2 with n
    unfold len
    push_cast
    rw [abs_neg,abs_of_nonneg (by positivity)]
    ring
  have := a.of_nat_of_neg_add_one b
  norm_num at this
  exact this

variable (a : ℝ)
/-- The bracket of the text, `⌈x - n a⌉`. -/
def c (x : ℝ) (n : ℤ) : ℤ := ⌈x-n*a⌉

/-- The difference of two brackets counts the points `n a + m` between `x` and `y`. -/
lemma count {x y : ℝ} (h : x ≤ y) (n : ℤ) :
    ({m : ℤ | x ≤ n*a+m ∧ n*a+m < y}.ncard : ℤ) = c a y n - c a x n := by
  have e : {m : ℤ | x ≤ n*a+m ∧ n*a+m < y} = (Finset.Ico (c a x n) (c a y n) : Finset ℤ) := by
    ext m
    simp only [mem_ofPred_eq,Finset.coe_Ico,mem_Ico,c,Int.ceil_le,Int.lt_ceil]
    constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith
  rw [e,ncard_coe_finset,Int.card_Ico,Int.toNat_of_nonneg]
  exact sub_nonneg.mpr (Int.ceil_mono (by linarith))

lemma c_mono (n : ℤ) : Monotone fun x => c a x n := fun x y h => Int.ceil_mono (by linarith)

lemma c_sum (x y : ℝ) : Summable fun n => len n*((c a y n:ℝ)-c a x n) := by
  apply Summable.of_norm_bounded (len_sum.summable.mul_right (|y-x|+1))
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (len_pos n)]
  apply mul_le_mul_of_nonneg_left _ (len_pos n).le
  unfold c
  have h1 := Int.le_ceil (x-n*a)
  have h2 := Int.ceil_lt_add_one (x-n*a)
  have h3 := Int.le_ceil (y-n*a)
  have h4 := Int.ceil_lt_add_one (y-n*a)
  exact abs_le.mpr ⟨by linarith [neg_abs_le (y-x)],by linarith [le_abs_self (y-x)]⟩

/-- Step 1: the function with a jump at every point `n a + m`. -/
def A (x : ℝ) : ℝ := x/6 + ∑' n : ℤ, len n*((⌈x-n*a⌉:ℝ)-⌈-(n*a)⌉)

lemma A_zero : A a 0 = 0 := by simp [A]

lemma A_sub (x y : ℝ) : A a y - A a x = (y-x)/6 + ∑' n, len n*((c a y n:ℝ)-c a x n) := by
  have e (z : ℝ) : A a z = z/6 + ∑' n, len n*((c a z n:ℝ)-c a 0 n) := by simp [A,c]
  rw [e,e,show ∀ p q r s : ℝ, p+q-(r+s) = (p-r)+(q-s) by intros; ring,
    ← (c_sum a 0 y).tsum_sub (c_sum a 0 x)]
  congr 1
  · ring
  · exact tsum_congr fun n => by ring

/-- The formula of the text, with the number of integers. -/
lemma A_count {x y : ℝ} (h : x ≤ y) : A a y - A a x =
    (y-x)/6 + ∑' n : ℤ, len n*({m : ℤ | x ≤ n*a+m ∧ n*a+m < y}.ncard : ℝ) := by
  rw [A_sub]
  congr 1
  refine tsum_congr fun n => ?_
  have := count a h n
  rw [← Int.cast_sub,← this,Int.cast_natCast]

lemma A_strict : StrictMono (A a) := fun x y h => by
  have := A_count a h.le
  have p : 0 ≤ ∑' n : ℤ, len n*({m : ℤ | x ≤ n*a+m ∧ n*a+m < y}.ncard : ℝ) :=
    tsum_nonneg fun n => mul_nonneg (len_pos n).le (by positivity)
  linarith

lemma A_one (x : ℝ) : A a (x+1) = A a x + 1 := by
  have := A_sub a x (x+1)
  have e (n : ℤ) : len n*((c a (x+1) n:ℝ)-c a x n) = len n := by
    unfold c
    rw [show x+1-n*a = x-n*a+1 by ring,Int.ceil_add_one]
    push_cast
    ring
  simp only [e,len_sum.tsum_eq] at this
  linarith

/-- `A` as a monotone map of degree one. -/
def lift : CircleDeg1Lift := ⟨⟨A a,(A_strict a).monotone⟩,A_one a⟩
lemma A_int (x : ℝ) (m : ℤ) : A a (x+m) = A a x + m := (lift a).map_add_int x m

/-- Behind the point `n a + m` the function has gained more than `len n`. -/
lemma jump (n m : ℤ) {y : ℝ} (h : n*a+m < y) : A a (n*a+m) + len n < A a y := by
  have e := A_sub a (n*a+m) y
  have one : (1:ℝ) ≤ (c a y n:ℝ)-c a (n*a+m) n := by
    have x1 : c a (n*a+m) n = m := by
      unfold c; rw [show (n:ℝ)*a+m-n*a = m by ring,Int.ceil_intCast]
    have : m < c a y n := Int.lt_ceil.mpr (by linarith)
    rw [x1]
    exact_mod_cast (show 1 ≤ c a y n - m by omega)
  have t : len n*((c a y n:ℝ)-c a (n*a+m) n) ≤ ∑' k, len k*((c a y k:ℝ)-c a (n*a+m) k) :=
    (c_sum a (n*a+m) y).le_tsum n (fun k _ => mul_nonneg (len_pos k).le
      (sub_nonneg.mpr (by exact_mod_cast c_mono a k h.le)))
  nlinarith [len_pos n]

/-- The function `s (l - s)` on `[0,l]`, zero on `[l,1]`, continued with period one. -/
def bump (l s : ℝ) : ℝ := max 0 (Int.fract s*(l-Int.fract s))
lemma bump_cont {l : ℝ} (h : l < 1) : Continuous (bump l) := by
  have : ContinuousOn (fun u : ℝ => max 0 (u*(l-u))) (Icc 0 1) := by fun_prop
  exact this.comp_fract'' (by rw [zero_mul,one_mul,max_self,max_eq_left (by linarith)])
lemma bump_per (l : ℝ) : Periodic (bump l) 1 := fun s => by unfold bump; rw [Int.fract_add_one]
lemma bump_nonneg (l s : ℝ) : 0 ≤ bump l s := le_max_left _ _
lemma bump_le (l s : ℝ) : bump l s ≤ l^2/4 :=
  max_le (by positivity) (by nlinarith [sq_nonneg (l-2*Int.fract s)])
lemma bump_mem {l s : ℝ} (h : bump l s ≠ 0) : 0 < Int.fract s ∧ Int.fract s < l := by
  unfold bump at h
  have p : 0 < Int.fract s*(l-Int.fract s) := by
    by_contra q
    exact h (max_eq_left (not_lt.mp q))
  have f := Int.fract_nonneg s
  constructor
  · exact lt_of_le_of_ne f (fun e => by rw [← e] at p; simp at p)
  · by_contra q; nlinarith

/-- `∫ s (l - s) = l^3/6` over one period. -/
lemma bump_one {l : ℝ} (h0 : 0 < l) (h : l < 1) : ∫ s in (0:ℝ)..1, bump l s = l^3/6 := by
  have i (u v : ℝ) : IntervalIntegrable (bump l) volume u v := (bump_cont h).intervalIntegrable _ _
  have f {s : ℝ} (p : 0 ≤ s) (q : s < 1) : Int.fract s = s := Int.fract_eq_self.mpr ⟨p,q⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (i 0 l) (i l 1)]
  have e1 : ∫ s in (0:ℝ)..l, bump l s = ∫ s in (0:ℝ)..l, (l*s - s^2) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le h0.le] at hs
    unfold bump
    beta_reduce
    rw [f hs.1 (hs.2.trans_lt h),max_eq_right (mul_nonneg hs.1 (by linarith [hs.2]))]
    ring
  have e2 : ∫ s in l..1, bump l s = ∫ s in l..1, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le h.le] at hs
    by_contra n
    obtain ⟨u,v⟩ := bump_mem n
    rcases hs.2.lt_or_eq with q|q
    · rw [f (h0.le.trans hs.1) q] at v; linarith [hs.1]
    · rw [q,Int.fract_one] at u; exact u.false
  rw [e1,e2,intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun s : ℝ => l*s).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun s : ℝ => s^2).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,integral_id,integral_pow]
  simp
  ring

/-- The integral up to a point `v` that lies in none of the intervals `[m,m+l]`. -/
lemma bump_int {l : ℝ} (h0 : 0 < l) (h : l < 1) {v : ℝ} (N : ℤ) (u1 : N-1+l ≤ v) (u2 : v ≤ N) :
    ∫ s in (0:ℝ)..v, bump l s = N*(l^3/6) := by
  have i (u v : ℝ) : IntervalIntegrable (bump l) volume u v := (bump_cont h).intervalIntegrable _ _
  have e1 : ∫ s in v..N, bump l s = ∫ s in v..(N:ℝ), (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le u2] at hs
    by_contra n
    obtain ⟨p,q⟩ := bump_mem n
    rcases hs.2.lt_or_eq with r|r
    · have : ⌊s⌋ = N-1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hs.1],by push_cast; linarith⟩
      rw [Int.fract,this] at q
      push_cast at q
      linarith [hs.1]
    · rw [r,Int.fract_intCast] at p; exact p.false
  have e2 := (bump_per l).intervalIntegral_add_zsmul_eq N 0 (fun u v => i u v)
  rw [zero_add,zero_add,bump_one h0 h,zsmul_eq_mul,zsmul_eq_mul,mul_one] at e2
  have := intervalIntegral.integral_add_adjacent_intervals (i 0 v) (i v N)
  rw [e1,e2] at this
  simpa using this

/-- Step 2: the part of the derivative that belongs to the intervals with the number `n`. -/
def part (n : ℤ) (t : ℝ) : ℝ := 6*(len (n+1)-len n)/len n^3*bump (len n) (t-A a (n*a))
lemma part_cont (n : ℤ) : Continuous (part a n) :=
  ((bump_cont (len_lt n)).comp (continuous_id.sub continuous_const)).const_mul _
lemma part_per (n : ℤ) (t : ℝ) : part a n (t+1) = part a n t := by
  unfold part
  rw [show t+1-A a (n*a) = t-A a (n*a)+1 by ring,bump_per]

lemma ratio (n : ℤ) : |len (n+1)/len n-1| ≤ 2/(|(n:ℝ)|+1) ∧ -(1/2) ≤ len (n+1)/len n-1 := by
  unfold len
  push_cast
  rcases le_or_gt 0 n with h|h
  · have h' : (0:ℝ) ≤ n := by exact_mod_cast h
    rw [abs_of_nonneg h',abs_of_nonneg (by linarith : (0:ℝ) ≤ n+1)]
    have e : 1/(((n:ℝ)+1+2)*(n+1+3))/(1/((n+2)*(n+3)))-1 = -(2/(n+4)) := by field_simp; ring
    rw [e,abs_neg,abs_of_pos (by positivity)]
    constructor
    · gcongr; norm_num
    · rw [neg_le_neg_iff,div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  · have h' : (n:ℝ)+1 ≤ 0 := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith : (n:ℝ) ≤ 0),abs_of_nonpos h']
    have p : (0:ℝ) < -n+1 := by linarith
    have e : 1/((-((n:ℝ)+1)+2)*(-(n+1)+3))/(1/((-n+2)*(-n+3)))-1 = 2/(-n+1) := by
      have p2 : -((n:ℝ)+1)+2 ≠ 0 := by linarith
      have p3 : -((n:ℝ)+1)+3 ≠ 0 := by linarith
      have p4 : -(n:ℝ)+2 ≠ 0 := by linarith
      have p5 : -(n:ℝ)+3 ≠ 0 := by linarith
      field_simp
      ring
    rw [e,abs_of_pos (by positivity)]
    exact ⟨le_rfl,by have : 0 < 2/(-(n:ℝ)+1) := by positivity
                     linarith⟩

lemma part_eq (n : ℤ) (t : ℝ) : part a n t =
    3/2*(len (n+1)/len n-1)*(bump (len n) (t-A a (n*a))/(len n^2/4)) := by
  have := (len_pos n).ne'
  unfold part
  field_simp
  ring
lemma part_bound (n : ℤ) (t : ℝ) : |part a n t| ≤ 3/(|(n:ℝ)|+1) ∧ -(3/4) ≤ part a n t := by
  obtain ⟨u,v⟩ := ratio n
  have p := len_pos n
  have b0 : 0 ≤ bump (len n) (t-A a (n*a))/(len n^2/4) :=
    div_nonneg (bump_nonneg _ _) (by positivity)
  have b1 : bump (len n) (t-A a (n*a))/(len n^2/4) ≤ 1 :=
    (div_le_one (by positivity)).mpr (bump_le _ _)
  rw [part_eq]
  generalize bump (len n) (t-A a (n*a))/(len n^2/4) = B at *
  constructor
  · rw [abs_mul,abs_of_nonneg b0,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3/2)]
    have : 3/(|(n:ℝ)|+1) = 3/2*(2/(|(n:ℝ)|+1)) := by ring
    rw [this]
    nlinarith [abs_nonneg (len (n+1)/len n-1)]
  · nlinarith

/-- The intervals are disjoint: at each point at most one part is not zero. -/
lemma single (irr : Irrational a) {n k : ℤ} {t : ℝ} (hn : part a n t ≠ 0) (hk : part a k t ≠ 0) :
    n = k := by
  have loc {n : ℤ} (h : part a n t ≠ 0) :
      ∃ m : ℤ, A a (n*a+m) < t ∧ t < A a (n*a+m)+len n := by
    obtain ⟨u,v⟩ := bump_mem (right_ne_zero_of_mul h)
    refine ⟨⌊t-A a (n*a)⌋,?_⟩
    rw [A_int]
    unfold Int.fract at u v
    constructor <;> linarith
  obtain ⟨m,m1,m2⟩ := loc hn
  obtain ⟨j,j1,j2⟩ := loc hk
  have e : (n:ℝ)*a+m = k*a+j := by
    rcases lt_trichotomy ((n:ℝ)*a+m) (k*a+j) with h|h|h
    · linarith [jump a n m h]
    · exact h
    · linarith [jump a k j h]
  by_contra ne
  apply irr.ne_rational (j-m) (n-k)
  have : ((n:ℝ)-k) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne)
  push_cast
  field_simp
  linarith

/-- The derivative. -/
def g (t : ℝ) : ℝ := 1 + ∑' n, part a n t

lemma concentrated (irr : Irrational a) (t : ℝ) :
    ∃ n, ∀ k, k ≠ n → part a k t = 0 := by
  by_cases h : ∃ n, part a n t ≠ 0
  · obtain ⟨n,hn⟩ := h
    exact ⟨n,fun k ne => by_contra fun q => ne (single a irr q hn)⟩
  · push Not at h
    exact ⟨0,fun k _ => h k⟩

lemma part_sum (irr : Irrational a) (t : ℝ) : HasSum (fun n => part a n t) (g a t-1) := by
  obtain ⟨n,hn⟩ := concentrated a irr t
  unfold g
  rw [add_sub_cancel_left,tsum_eq_single n hn]
  exact hasSum_single n hn
lemma part_abs (irr : Irrational a) (t : ℝ) : HasSum (fun n => |part a n t|) |g a t-1| := by
  obtain ⟨n,hn⟩ := concentrated a irr t
  unfold g
  rw [add_sub_cancel_left,tsum_eq_single n hn]
  exact hasSum_single n fun k ne => by rw [hn k ne,abs_zero]

lemma g_pos (irr : Irrational a) (t : ℝ) : 1/4 ≤ g a t := by
  obtain ⟨n,hn⟩ := concentrated a irr t
  unfold g
  rw [tsum_eq_single n hn]
  linarith [(part_bound a n t).2]
lemma g_per (t : ℝ) : g a (t+1) = g a t := by unfold g; simp only [part_per]

/-- `g` is the uniform limit of continuous functions. -/
lemma g_cont (irr : Irrational a) : Continuous (g a) := by
  have unif : TendstoUniformly (fun (N : ℕ) t => 1 + ∑ n ∈ Finset.Icc (-(N:ℤ)) N, part a n t)
      (g a) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro e he
    have t : Tendsto (fun N : ℕ => 3/((N:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    filter_upwards [t.eventually (gt_mem_nhds he)] with N hN x
    obtain ⟨n,hn⟩ := concentrated a irr x
    rw [Real.dist_eq]
    unfold g
    rw [tsum_eq_single n hn,add_sub_add_left_eq_sub]
    by_cases h : n ∈ Finset.Icc (-(N:ℤ)) N
    · rw [Finset.sum_eq_single_of_mem n h fun k _ ne => hn k ne,sub_self,abs_zero]
      exact he
    · rw [Finset.sum_eq_zero fun k hk => hn k fun q => h (q ▸ hk),sub_zero]
      apply ((part_bound a n x).1.trans _).trans_lt hN
      have : (N:ℝ) ≤ |(n:ℝ)| := by
        have : (N:ℤ) ≤ |n| := by
          rw [Finset.mem_Icc,← abs_le] at h
          exact (not_le.mp h).le
        exact_mod_cast this
      gcongr
  refine unif.continuous (Frequently.of_forall fun N => ?_)
  have := part_cont a
  fun_prop

/-- The integral of one part over `[A x, A y]`: every interval with the number `n` lies between
these points or outside. -/
lemma part_int (n : ℤ) (x y : ℝ) : ∫ t in A a x..A a y, part a n t =
    (len (n+1)-len n)*((c a y n:ℝ)-c a x n) := by
  have p := len_pos n
  have key (x : ℝ) : ∫ s in (0:ℝ)..A a x-A a (n*a), bump (len n) s = c a x n*(len n^3/6) := by
    apply bump_int p (len_lt n)
    · have : (n:ℝ)*a+(c a x n-1:ℤ) < x := by
        push_cast; unfold c; linarith [Int.ceil_lt_add_one (x-n*a)]
      have := jump a n _ this
      rw [A_int] at this
      push_cast at this
      linarith
    · have : x ≤ (n:ℝ)*a+(c a x n:ℤ) := by unfold c; linarith [Int.le_ceil (x-n*a)]
      have := (A_strict a).monotone this
      rw [A_int] at this
      linarith
  have i (u v : ℝ) : IntervalIntegrable (bump (len n)) volume u v :=
    (bump_cont (len_lt n)).intervalIntegrable _ _
  unfold part
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun s => bump (len n) s),
    ← intervalIntegral.integral_interval_sub_left (i 0 _) (i 0 _),key,key]
  field_simp

/-- Step 3: the integral of `g` over `[A x, A y]`. -/
lemma g_int (irr : Irrational a) (x y : ℝ) :
    ∫ t in A a x..A a y, g a t = A a (y+a) - A a (x+a) := by
  have ci := (g_cont a irr)
  have H := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := A a x) (b := A a y) (F := fun n t => part a n t) (f := fun t => g a t-1)
    (fun n t => |part a n t|)
    (fun n => (part_cont a n).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun t _ => le_rfl)
    (Eventually.of_forall fun t _ => (part_abs a irr t).summable)
    (by simp only [(part_abs a irr _).tsum_eq]
        exact ((ci.sub continuous_const).abs).intervalIntegrable _ _)
    (Eventually.of_forall fun t _ => part_sum a irr t)
  simp only [part_int] at H
  rw [intervalIntegral.integral_sub (ci.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,mul_one] at H
  have K := H.add (c_sum a x y).hasSum
  have e : (fun n => (len (n+1)-len n)*((c a y n:ℝ)-c a x n) + len n*((c a y n:ℝ)-c a x n)) =
      (fun n => len n*((c a (y+a) n:ℝ)-c a (x+a) n)) ∘ Equiv.addRight (1:ℤ) := by
    funext n
    have q (z : ℝ) : c a (z+a) (n+1) = c a z n := by unfold c; congr 1; push_cast; ring
    simp only [comp_apply,Equiv.coe_addRight,q]
    ring
  rw [e,Equiv.hasSum_iff] at K
  have u := A_sub a x y
  have v := A_sub a (x+a) (y+a)
  rw [K.tsum_eq] at v
  linarith

/-- The map of the text. -/
def F (t : ℝ) : ℝ := A a a + ∫ u in (0:ℝ)..t, g a u
lemma F_deriv (irr : Irrational a) (t : ℝ) : HasDerivAt (F a) (g a t) t :=
  ((g_cont a irr).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _
lemma F_A (irr : Irrational a) (x : ℝ) : F a (A a x) = A a (x+a) := by
  have := g_int a irr 0 x
  rw [A_zero,zero_add] at this
  unfold F
  linarith
lemma F_one (irr : Irrational a) (t : ℝ) : F a (t+1) = F a t + 1 := by
  have i (u v : ℝ) : IntervalIntegrable (g a) volume u v := (g_cont a irr).intervalIntegrable _ _
  have e := (show Periodic (g a) 1 from g_per a).intervalIntegral_add_eq t 0
  have f := g_int a irr 0 (0+1)
  rw [A_one,add_right_comm,A_one,A_zero] at f
  have s := intervalIntegral.integral_add_adjacent_intervals (i 0 t) (i t (t+1))
  unfold F
  linarith

/-- The lift. -/
def D (irr : Irrational a) : Lift := Lift.of (F a)
  (continuous_iff_continuousAt.mpr fun t => (F_deriv a irr t).continuousAt)
  (strictMono_of_deriv_pos fun t => by
    rw [(F_deriv a irr t).deriv]; linarith [g_pos a irr t])
  (F_one a irr)

/-- Step 4: the orbit of `0`. -/
lemma orbit (irr : Irrational a) (n : ℕ) : (D a irr)^[n] 0 = A a (n*a) := by
  induction n with
  | zero => simp [A_zero]
  | succ n ih =>
    rw [iterate_succ_apply',ih]
    change F a _ = _
    rw [F_A a irr]
    congr 1; push_cast; ring

lemma A_near (x : ℝ) : |A a x-x| ≤ 1 := by
  have e : A a x - x = A a (Int.fract x) - Int.fract x := by
    have := A_int a (Int.fract x) ⌊x⌋
    rw [Int.fract_add_floor] at this
    unfold Int.fract at *
    linarith
  have p := Int.fract_nonneg x
  have q := (Int.fract_lt_one x).le
  have u := (A_strict a).monotone p
  have v := (A_strict a).monotone q
  have o := A_one a 0
  rw [zero_add,A_zero] at o
  rw [A_zero] at u
  rw [e]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma D_rho (irr : Irrational a) : (D a irr).rho = a := by
  apply (D a irr).rho_unique (x := 0)
  simp only [orbit,sub_zero]
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.dist_eq,show A a (n*a)/n-a = (A a (n*a)-n*a)/n by field_simp,abs_div,abs_of_pos p]
  exact div_le_div_of_nonneg_right (A_near a _) p.le

/-- The orbit of `0` does not enter the arc of `(0, len 0)`. -/
lemma avoid (irr : Irrational a) : ¬ DenseOrbit (D a irr) ((0:ℝ):RZ) := by
  intro h
  obtain ⟨_,⟨t,ht,e⟩,n,rfl⟩ := h.inter_open_nonempty
    ((fun t : ℝ => (t:RZ)) '' Ioo 0 (len 0)) (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo)
    ((nonempty_Ioo.mpr (len_pos 0)).image _)
  change (t:RZ) = (D a irr).circle^[n] ((0:ℝ):RZ) at e
  rw [Lift.circle_iterate,orbit,eq_comm,coe_eq] at e
  obtain ⟨m,hm⟩ := e
  rw [← A_int] at hm
  rcases le_or_gt ((n:ℝ)*a+m) 0 with h|h
  · have := (A_strict a).monotone h
    rw [A_zero] at this
    linarith [ht.1]
  · have := jump a 0 0 (y := n*a+m) (by simpa using h)
    simp only [Int.cast_zero,zero_mul,add_zero,A_zero,zero_add] at this
    linarith [ht.2]

/-- The orbits of an irrational rotation are dense, by Kronecker's theorem. -/
lemma rotation {b : ℝ} (irr : Irrational b) (z : RZ) :
    Dense (range fun n : ℕ => z + n • (b:RZ)) := by
  induction z using circle_ind with | h x =>
  rw [dense_iff_inter_open]
  rintro U hU ⟨w,hw⟩
  induction w using circle_ind with | h y =>
  obtain ⟨r,r0,hr⟩ := Metric.isOpen_iff.mp (hU.preimage (AddCircle.continuous_mk' (1:ℝ))) y hw
  obtain ⟨n,m,hn,h1,h2⟩ := Approximation.Kronecker.smallSteps irr
    (show y-x < y-x+r by linarith)
  refine ⟨_,hr (a := x+(n*b-m)) ?_,n.toNat,?_⟩
  · rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith
  · have c : ((n.toNat:ℕ):ℝ) = n := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
    change (x:RZ)+n.toNat • (b:RZ) = ((x+(n*b-m):ℝ):RZ)
    rw [← AddCircle.coe_nsmul,← AddCircle.coe_add,coe_eq,nsmul_eq_mul,c]
    exact ⟨-m,by push_cast; ring⟩

/-- A homeomorphism to a rotation carries orbits to orbits. -/
lemma carried {f : RZ ≃ₜ RZ} {φ : RZ ≃ₜ RZ} {b : RZ}
    (h : ∀ z, φ (f z) = φ z + b) (n : ℕ) (z : RZ) : φ (f^[n] z) = φ z + n • b := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply',h,ih,succ_nsmul,add_assoc]

/-- If the rotation has a dense orbit, so has the map. -/
lemma pullback {f : RZ ≃ₜ RZ} {φ : RZ ≃ₜ RZ} {b : ℝ} (irr : Irrational b)
    (h : ∀ z, φ (f z) = φ z + (b:RZ)) (z : RZ) : Dense (range fun n : ℕ => f^[n] z) := by
  have d := φ.symm.surjective.denseRange.dense_image φ.symm.continuous (rotation irr (φ z))
  rw [← range_comp] at d
  convert d using 2
  funext n
  rw [comp_apply,← carried h,φ.symm_apply_apply]

/-- top.circle-maps.counterexample.proof. For every irrational `a` there is a lift with a
continuous positive derivative and rotation number `a` such that no orbit on the circle is dense;
it is not conjugate to any rotation of the circle. -/
theorem counterexample (a : ℝ) (irr : Irrational a) : ∃ F : Lift,
    (∃ F' : ℝ → ℝ, Continuous F' ∧ (∀ x, 0 < F' x) ∧ ∀ x, HasDerivAt F (F' x) x) ∧
    F.rho = a ∧ (∀ z, ¬ DenseOrbit F z) ∧
    ¬ ∃ (b : RZ) (φ : RZ ≃ₜ RZ), ∀ z, φ (F.circle z) = φ z + b := by
  have irr' : Irrational (D a irr).rho := by rwa [D_rho]
  have none (z : RZ) : ¬ DenseOrbit (D a irr) z := by
    intro h
    obtain ⟨⟨k,ck,sk⟩,H⟩ := semiconjugacy (D a irr) irr'
    obtain ⟨_,p,q,r,_⟩ := H k ck sk
    exact avoid a irr (r (q.mp (p.mp ⟨z,h⟩)) _)
  refine ⟨D a irr,⟨g a,g_cont a irr,fun x => by linarith [g_pos a irr x],F_deriv a irr⟩,
    D_rho a irr,none,?_⟩
  rintro ⟨b,φ,h⟩
  induction b using circle_ind with | h b =>
  by_cases ib : Irrational b
  · exact none 0 (pullback ib h 0)
  · -- a rational rotation has finite order, and then the rotation number is rational
    obtain ⟨q,rfl⟩ := not_not.mp ib
    have fin : q.den • ((q:ℝ):RZ) = 0 := by
      rw [← AddCircle.coe_nsmul,nsmul_eq_mul,← AddCircle.coe_zero (p := (1:ℝ)),eq_comm,coe_eq]
      exact ⟨q.num,by rw [zero_add]; exact_mod_cast q.den_mul_eq_num⟩
    have e := carried h q.den ((0:ℝ):RZ)
    rw [fin,add_zero] at e
    have e := φ.injective e
    rw [Lift.circle_iterate,eq_comm,coe_eq] at e
    obtain ⟨m,hm⟩ := e
    apply irr'
    have t := (D a irr).toCircleDeg1Lift.translationNumber_of_map_pow_eq_add_int
      (x := 0) (n := q.den) (m := m) (by rw [Lift.base_pow,Lift.pow_apply]; exact hm) q.pos
    exact ⟨m/q.den,by push_cast; exact t.symm⟩
end
end Arche.Lessons.CircleMaps.Counterexample
