import Mathlib
open Finset Filter Real
namespace Arche.Lessons.Additive.Behrend

def enc {d : ℕ} (q : ℕ) (x : Fin d → ℕ) := ∑ i, x i * q^i.val

lemma headTail {d q : ℕ} (x : Fin (d+1) → ℕ) :
    enc q x = x 0 + q * enc q (fun i : Fin d => x i.succ) := by
  unfold enc
  rw [Fin.sum_univ_succ,mul_sum]
  simp [pow_succ,mul_comm,mul_left_comm]

lemma uniqueDigits {d q : ℕ} (x y : Fin d → ℕ)
    (hx : ∀ i, x i < q) (hy : ∀ i, y i < q) (e : enc q x = enc q y) : x=y := by
  induction d with
  | zero => exact funext fun i => Fin.elim0 i
  | succ d ih =>
    rw [headTail,headTail] at e
    have fst := congrArg (· % q) e
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hx 0),Nat.mod_eq_of_lt (hy 0)] at fst
    rw [fst] at e
    have tail := ih (fun i => x i.succ) (fun i => y i.succ) (fun i => hx _) (fun i => hy _)
      (Nat.eq_of_mul_eq_mul_left (by have := hx 0; omega) (Nat.add_left_cancel e))
    funext i
    exact Fin.cases fst (fun j => congrFun tail j) i

lemma fits {d q : ℕ} (x : Fin d → ℕ) (hx : ∀ i, x i < q) : enc q x < q^d := by
  induction d with
  | zero => simp [enc]
  | succ d ih =>
    rw [headTail,pow_succ]
    have t := ih (fun i => x i.succ) (fun i => hx _)
    nlinarith [hx 0,Nat.mul_le_mul_left q t]

abbrev Box (d m : ℕ) := Fin d → Fin m
def rad {d m : ℕ} (x : Box d m) := ∑ i, (x i).val^2
def φ {d m : ℕ} (x : Box d m) := 1 + enc (2*m) (fun i => (x i).val)

lemma sphere {d m : ℕ} {x y z : Box d m} (xy : rad x = rad y) (zy : rad z = rad y)
    (eq : φ x + φ z = 2*φ y) : x=y ∧ z=y := by
  have mid : (fun i => (x i).val + (z i).val) = (fun i => 2*(y i).val) := by
    apply uniqueDigits (q := 2*m) _ _ (by intro i; omega) (by intro i; omega)
    unfold φ enc at eq
    unfold enc
    simp only [add_mul,sum_add_distrib,mul_assoc,← mul_sum]
    linarith
  have zero : ∑ i, (((x i).val : ℤ) - (z i).val)^2 = 0 := by
    have point (i : Fin d) : (((x i).val : ℤ) - (z i).val)^2 =
        2*((x i).val:ℤ)^2 + 2*((z i).val:ℤ)^2 - 4*((y i).val:ℤ)^2 := by
      have p : ((x i).val:ℤ) + (z i).val = 2*(y i).val := by exact_mod_cast congrFun mid i
      linear_combination -(((x i).val:ℤ)+(z i).val+2*(y i).val)*p
    simp_rw [point]
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
    unfold rad at xy zy
    have X := congrArg (Nat.cast : ℕ → ℤ) xy
    have Z := congrArg (Nat.cast : ℕ → ℤ) zy
    push_cast at X Z
    linarith
  have same (i : Fin d) : (x i).val = (y i).val ∧ (z i).val = (y i).val := by
    have e := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (((x j).val:ℤ)-(z j).val))).mp zero i (mem_univ i)
    have t := sub_eq_zero.mp (sq_eq_zero_iff.mp e)
    have p := congrFun mid i
    omega
  exact ⟨funext fun i => Fin.ext (same i).1,funext fun i => Fin.ext (same i).2⟩

def Free (A : Finset ℕ) := ∀ a t : ℕ, 1 ≤ t → a ∈ A → a+t ∈ A → a+2*t ∉ A

lemma onSphere {d m r : ℕ} (S : Finset (Box d m)) (hs : ∀ x ∈ S, rad x = r) :
    #(S.image φ) = #S ∧ Free (S.image φ) := by
  constructor
  · apply card_image_of_injective
    intro x y e
    unfold φ at e
    have t := uniqueDigits _ _ (by intro i; omega) (by intro i; omega) (Nat.add_left_cancel e)
    exact funext fun i => Fin.ext (congrFun t i)
  · intro a t ht ha hb hc
    obtain ⟨x,hx,ex⟩ := mem_image.mp ha
    obtain ⟨y,hy,ey⟩ := mem_image.mp hb
    obtain ⟨z,hz,ez⟩ := mem_image.mp hc
    have e := sphere ((hs x hx).trans (hs y hy).symm) ((hs z hz).trans (hs y hy).symm) (by omega)
    rw [e.1] at ex
    omega

lemma many (d m : ℕ) (hd : 0 < d) (hm : 0 < m) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 ((2*m)^d) ∧ Free A ∧ m^d ≤ d*m^2*#A := by
  let D := d*m^2
  have pos : 0 < D := by unfold D; positivity
  have maps : ∀ x ∈ (univ : Finset (Box d m)), rad x ∈ range D := by
    intro x _
    apply mem_range.mpr
    have : NeZero d := ⟨hd.ne'⟩
    calc
      rad x < ∑ _i : Fin d, m^2 := sum_lt_sum_of_nonempty univ_nonempty
        (fun i _ => Nat.pow_lt_pow_left (x i).isLt (by decide))
      _ = D := by simp [D]
  have size : #(univ : Finset (Box d m)) = m^d := by simp [Box]
  have small : #(range D)*((m^d-1)/D) < #(univ : Finset (Box d m)) := by
    rw [size,card_range]
    have := Nat.mul_div_le (m^d-1) D
    have : 0 < m^d := by positivity
    omega
  obtain ⟨r,_,large⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps small
  let S := (univ : Finset (Box d m)).filter (fun x => rad x = r)
  obtain ⟨cnt,free⟩ := onSphere S (r := r) (fun _ hx => (mem_filter.mp hx).2)
  refine ⟨S.image φ,?_,free,?_⟩
  · intro a ha
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    have := fits (q := 2*m) (fun i => (x i).val) (by intro i; omega)
    rw [mem_Icc,φ]
    omega
  · rw [cnt,mul_comm (d*m^2)]
    have l : m^d-1 < #S*D := (Nat.div_lt_iff_lt_mul pos).mp large
    change m^d ≤ #S*D
    omega

-- Take logs of the sphere count and the two rounding inequalities.
lemma estimate {N d m k : ℕ} (hn : 0 < (N:ℝ)) (hd : 0 < (d:ℝ)) (hm : 0 < (m:ℝ))
    (x : ℝ) (hx : 6 ≤ x) (ex : x^2 = log N)
    (lo : x ≤ d) (hi : (d:ℝ) ≤ x+1)
    (lb : exp (log N / d) ≤ 4*m) (ub : (m:ℝ) ≤ exp (log N / d))
    (cnt : m^d ≤ d*m^2*k) : (N:ℝ)*exp (-12*x) ≤ k := by
  have hk : 0 < (k:ℝ) := by
    have mp : 0 < m := by exact_mod_cast hm
    by_contra! h
    have z : k = 0 := by exact_mod_cast (le_antisymm h (Nat.cast_nonneg _))
    rw [z,mul_zero] at cnt
    exact (show 0 < m^d by positivity).not_ge cnt
  have l := Real.log_le_log (Real.exp_pos _) lb
  rw [Real.log_exp,Real.log_mul (by norm_num) hm.ne'] at l
  have scale := (div_le_iff₀ hd).mp l
  have u := Real.log_le_log hm ub
  rw [Real.log_exp] at u
  have loss : log (m:ℝ) ≤ x := u.trans ((div_le_iff₀ hd).mpr (by nlinarith))
  have count := Real.log_le_log (show 0 < (m:ℝ)^d by positivity)
    (show (m:ℝ)^d ≤ (d:ℝ)*(m:ℝ)^2*k by exact_mod_cast cnt)
  rw [Real.log_pow,Real.log_mul (by positivity) hk.ne',Real.log_mul hd.ne' (by positivity),
    Real.log_pow] at count
  norm_num at count
  apply (Real.log_le_log_iff (by positivity) hk).mp
  rw [Real.log_mul hn.ne' (by positivity),Real.log_exp]
  have four : log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  linarith [Real.log_le_sub_one_of_pos hd,mul_le_mul_of_nonneg_right four hd.le]

/-- nt.additive.behrend.proof. A digit sphere gives the stated progression-free
set for all sufficiently large N, with c = 12. -/
theorem behrend : ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ (N:ℝ)*exp (-c*√(log N)) ≤ #A ∧ Free A := by
  refine ⟨12,by norm_num,?_⟩
  have large : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [large.eventually (eventually_ge_atTop 36),eventually_ge_atTop 1] with N hN hn
  change 36 ≤ log (N:ℝ) at hN
  have pos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  let x := √(log N)
  have ex : x^2 = log N := Real.sq_sqrt (by linarith)
  have hx : 6 ≤ x := by nlinarith [show 0 ≤ x from Real.sqrt_nonneg _]
  let d := ⌈x⌉₊
  have lo : x ≤ d := Nat.le_ceil _
  have hi : (d:ℝ) ≤ x+1 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ x)).le
  have hd : 0 < (d:ℝ) := by linarith
  let y := exp (log N / d)
  have hy : 4 ≤ y := by
    have e : 3 ≤ log N / (d:ℝ) := (le_div_iff₀ hd).mpr (by nlinarith)
    unfold y
    linarith [Real.add_one_le_exp (log N / d)]
  let m := ⌊y/2⌋₊
  have small : (m:ℝ) ≤ y/2 := Nat.floor_le (by linarith)
  have big : y/2 < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hm : 0 < (m:ℝ) := by linarith
  have fitsN : (2*m)^d ≤ N := by
    have e : y^d = N := by
      unfold y
      rw [← Real.exp_natCast_mul,mul_div_cancel₀ _ hd.ne',Real.exp_log pos]
    have w := pow_le_pow_left₀ (by positivity : 0 ≤ (2:ℝ)*m)
      (by linarith : (2:ℝ)*m ≤ y) d
    rw [e] at w
    exact_mod_cast w
  obtain ⟨A,sub,free,cnt⟩ := many d m (by exact_mod_cast hd) (by exact_mod_cast hm)
  exact ⟨A,fun _ ha => mem_Icc.mpr ⟨(mem_Icc.mp (sub ha)).1,
    (mem_Icc.mp (sub ha)).2.trans fitsN⟩,
    estimate pos hd hm x hx ex lo hi (by change y ≤ _; linarith)
      (by change _ ≤ y; linarith) cnt,free⟩
end Arche.Lessons.Additive.Behrend
