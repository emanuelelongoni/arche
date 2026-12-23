import Mathlib
import Arche.Lessons.Partitions.Basic

namespace Arche.Lessons.Partitions.Growth
noncomputable section

open Finset Real
open scoped BigOperators
def p (n : ℕ) : ℝ := Fintype.card (Nat.Partition n)

variable {x : ℝ} (hx : 0 < x) (h : x < 1)
include hx h
lemma kernel (k : ℕ) :
    x^(k+1)/(1-x^(k+1))/((k:ℝ)+1) ≤ x/(1-x)*(1/((k:ℝ)+1)^2) := by
  have d : 0 < 1-x^(k+1) := sub_pos.mpr (pow_lt_one₀ hx.le h (by omega))
  have b : ((k:ℝ)+1)*x^k ≤ ∑ j ∈ range (k+1), x^j := by
    calc
      _ = ∑ _j ∈ range (k+1), x^k := by simp
      _ ≤ _ := sum_le_sum fun j hj => pow_le_pow_of_le_one hx.le h.le
        (Nat.le_of_lt_succ (mem_range.mp hj))
  have e := mul_le_mul_of_nonneg_right b (sub_nonneg.mpr h.le)
  rw [geom_sum_mul_neg] at e
  have pos := sub_pos.mpr h
  field_simp
  rw [pow_succ] at e ⊢
  linarith [mul_le_mul_of_nonneg_right e hx.le]

lemma logs (M : ℕ) :
    (∑ m ∈ Icc 1 M, -log (1-x^m)) ≤ x/(1-x)*(π^2/6) := by
  have base : HasSum (fun k : ℕ => 1/((k:ℝ)+1)^2) (π^2/6) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  have logs (m : ℕ) (hm : m ∈ Icc 1 M) :
      HasSum (fun k : ℕ => (x^m)^(k+1)/((k:ℝ)+1)) (-log (1-x^m)) := by
    rw [mem_Icc] at hm
    exact hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_pos (by positivity)]; exact pow_lt_one₀ hx.le h (by omega))
  refine hasSum_le ?_ (hasSum_sum logs) (base.mul_left (x/(1-x)))
  intro k
  apply le_trans _ (kernel hx h k)
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have geo := hasSum_geometric_of_lt_one (pow_nonneg hx.le (k+1))
    (pow_lt_one₀ hx.le h (by omega))
  have g := geo.mul_left (x^(k+1))
  rw [div_eq_mul_inv]
  calc
    _ = ∑ i ∈ range M, x^(k+1)*(x^(k+1))^i := by
      rw [show Icc 1 M = Ico 1 (M+1) by ext; simp, sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel]
      apply sum_congr rfl
      intro i _
      rw [← pow_mul,mul_comm (1+i),pow_mul,pow_add,pow_one]
    _ ≤ _ := g.summable.sum_le_tsum _ (by intros; positivity) |>.trans_eq g.tsum_eq

abbrev All := Σ n : ℕ, Nat.Partition n
def cnt (u : All) (m : ℕ) := u.2.parts.count m

omit hx h in
lemma mass {M : ℕ} (u : All) (hu : u.1 ≤ M) :
    ∑ m ∈ Icc 1 M, cnt u m * m = u.1 := by
  have sub : u.2.parts.toFinset ⊆ Icc 1 M := by
    intro m hm
    rw [Multiset.mem_toFinset] at hm
    exact mem_Icc.mpr ⟨u.2.parts_pos hm,(Nat.Partition.le_of_mem_parts hm).trans hu⟩
  calc
    _ = ∑ m ∈ u.2.parts.toFinset, cnt u m * m := by
      symm
      apply sum_subset sub
      intro i _ hi
      simp [cnt,Multiset.count_eq_zero.mpr (by simpa using hi)]
    _ = _ := by simpa [cnt,sum_multiset_count] using u.2.parts_sum

lemma partialBound (M : ℕ) :
    ∑ n ∈ range M, p n*x^n ≤ exp (x/(1-x)*(π^2/6)) := by
  classical
  let S : Finset All := (range M).sigma (fun n => (univ : Finset (Nat.Partition n)))
  let I := Icc 1 M
  let T (m : ℕ) := S.image (fun u => cnt u m)
  let f (u : All) (m : ℕ) (_ : m ∈ I) := cnt u m
  have bound (u : All) (hu : u ∈ S) : u.1 ≤ M :=
    (mem_range.mp (mem_sigma.mp hu).1).le
  have inj : Set.InjOn f S := by
    intro u hu v hv e
    have same (m : ℕ) (hm : m ∈ I) : cnt u m = cnt v m := congrFun (congrFun e m) hm
    have eq : u.1 = v.1 := by
      rw [← mass u (bound u hu),← mass v (bound v hv)]
      exact sum_congr rfl fun m hm => by rw [same m hm]
    obtain ⟨n,u⟩ := u
    obtain ⟨k,v⟩ := v
    change n=k at eq
    subst k
    congr 1
    apply Nat.Partition.ext
    apply Multiset.ext.mpr
    intro m
    by_cases hm : m ∈ I
    · exact same m hm
    have hn : n ≤ M := bound _ hu
    have out (w : Nat.Partition n) : m ∉ w.parts :=
      fun g => hm (mem_Icc.mpr ⟨w.parts_pos g,(Nat.Partition.le_of_mem_parts g).trans hn⟩)
    simp [Multiset.count_eq_zero.mpr (out u),Multiset.count_eq_zero.mpr (out v)]
  have pos (m : ℕ) (hm : m ∈ I) : 0 < 1-x^m :=
    sub_pos.mpr (pow_lt_one₀ hx.le h (Nat.ne_of_gt (mem_Icc.mp hm).1))
  calc
    _ = ∑ u ∈ S, x^u.1 := by simp [S,sum_sigma,p]
    _ = ∑ r ∈ S.image f, ∏ i ∈ I.attach, x^(r i.val i.property*i.val) := by
      rw [sum_image inj]
      apply sum_congr rfl
      intro u hu
      rw [prod_pow_eq_pow_sum,show (∑ i ∈ I.attach, f u i.val i.property*i.val) = u.1 from
        (sum_attach I (fun i => cnt u i*i)).trans (mass u (bound u hu))]
    _ ≤ ∏ m ∈ I, ∑ j ∈ T m, x^(j*m) := by
      rw [prod_sum]
      apply sum_le_sum_of_subset_of_nonneg
      · intro r hr
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hr
        exact mem_pi.mpr fun m _ => mem_image.mpr ⟨u,hu,rfl⟩
      · intros; positivity
    _ ≤ ∏ m ∈ I, (1-x^m)⁻¹ := by
      apply prod_le_prod₀ (by intros; positivity)
      intro m hm
      have g := hasSum_geometric_of_lt_one (pow_nonneg hx.le m) (sub_pos.mp (pos m hm))
      simp_rw [mul_comm _ m,pow_mul]
      exact (g.summable.sum_le_tsum _ (by intros; positivity)).trans_eq g.tsum_eq
    _ ≤ _ := by
      rw [← log_le_iff_le_exp (prod_pos fun m hm => inv_pos.mpr (pos m hm)),
        Real.log_prod (fun m hm => (inv_pos.mpr (pos m hm)).ne')]
      simp_rw [log_inv]
      exact logs hx h M

lemma series :
    Summable (fun n => p n*x^n) ∧
    ∑' n, p n*x^n ≤ exp (x/(1-x)*(π^2/6)) := by
  have s := summable_of_sum_range_le (f := fun n => p n*x^n)
    (by intro n; unfold p; positivity) (partialBound hx h)
  exact ⟨s,le_of_tendsto s.hasSum.tendsto_sum_nat
    (Filter.Eventually.of_forall (partialBound hx h))⟩

omit hx h
lemma atTime (t : ℝ) (ht : 0 < t) (n : ℕ) :
    p n ≤ exp (n*t+π^2/(6*t)) := by
  have lt : exp (-t) < 1 := exp_lt_one_iff.mpr (by linarith)
  obtain ⟨s,g⟩ := series (exp_pos _) lt
  have term := s.le_tsum n (by intro i _; unfold p; positivity)
  have ratio : exp (-t)/(1-exp (-t)) ≤ 1/t := by
    rw [div_le_div_iff₀ (by linarith) ht, exp_neg]
    have := exp_pos t
    field_simp
    linarith [add_one_le_exp t]
  have e : exp (-t)/(1-exp (-t))*(π^2/6) ≤ π^2/(6*t) := by
    convert mul_le_mul_of_nonneg_right ratio (show 0 ≤ π^2/6 by positivity) using 1
    ring
  have b := term.trans (g.trans (exp_le_exp.mpr e))
  rw [exp_neg,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),← exp_natCast_mul,
    ← exp_add,add_comm] at b
  exact b

lemma upper (n : ℕ) (hn : 1 ≤ n) : p n ≤ exp (π*√(2*n/3)) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  apply (atTime (π/√(6*n)) (by positivity) n).trans_eq
  congr 1
  have e : √(2*(n:ℝ)/3) = √(6*n)/3 := by
    rw [show 2*(n:ℝ)/3 = 6*n/3^2 by ring,Real.sqrt_div (by positivity),Real.sqrt_sq (by norm_num)]
  rw [e]
  have root := Real.sq_sqrt (by positivity : 0 ≤ 6*(n:ℝ))
  have pi := Real.pi_pos
  field_simp
  rw [mul_comm 6] at root
  nlinarith

lemma lower (n k : ℕ) (hk : 1 ≤ k) (kn : k ≤ n) :
    (n-1).choose (k-1) ≤ Fintype.card (Nat.Partition n) * k.factorial := by
  classical
  let S := (univ : Finset (Fin k)).finsuppAntidiag (n-k)
  have size : #S = (n-1).choose (k-1) := by
    unfold S
    rw [card_finsuppAntidiag_nat_eq_choose,card_univ,Fintype.card_fin,
      Nat.add_sub_of_le kn,show n-k = n-1-(k-1) by omega,Nat.choose_symm (by omega)]
  let seq (f : Fin k →₀ ℕ) := List.ofFn (fun i => f i + 1)
  let orders (u : Nat.Partition n) := if u.parts.card = k then
      u.parts.toList.permutations.toFinset else ∅
  have bound (u : Nat.Partition n) : #(orders u) ≤ k.factorial := by
    unfold orders
    split
    · refine le_trans (List.toFinset_card_le _) ?_
      simp_all only [List.length_permutations,Multiset.length_toList,le_refl]
    · simp
  rw [← size]
  calc
    _ ≤ #(univ.biUnion orders) := by
      apply card_le_card_of_injOn seq
      · intro f hf
        have total : (seq f).sum = n := by
          simp [seq,List.sum_ofFn,sum_add_distrib,(mem_finsuppAntidiag.mp hf).1,kn]
        let u : Nat.Partition n := ⟨seq f,by simp [seq],by simpa using total⟩
        apply mem_biUnion.mpr
        refine ⟨u,mem_univ _,?_⟩
        have card : u.parts.card = k := by simp [u,seq]
        rw [show orders u = _ from ite_eq_left card,List.mem_toFinset,List.mem_permutations,
          ← Multiset.coe_eq_coe,Multiset.coe_toList]
      · intro f _ g _ he
        have e := List.ofFn_injective he
        ext i
        exact Nat.add_right_cancel (congrFun e i)
    _ ≤ ∑ u, #(orders u) := card_biUnion_le
    _ ≤ ∑ _u : Nat.Partition n, k.factorial := sum_le_sum fun u _ => bound u
    _ = _ := by simp

/-- comb.partitions.growth.proof, the exponential and binomial estimates. -/
theorem growth (n : ℕ) (hn : 1 ≤ n) :
    p n ≤ exp (π*√(2*n/3)) ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ((n-1).choose (k-1) : ℝ) / k.factorial ≤ p n := by
  refine ⟨upper n hn,fun k hk kn => ?_⟩
  rw [div_le_iff₀ (by positivity)]
  unfold p
  exact_mod_cast lower n k hk kn

/-- comb.partitions.growth.proof, domination of every fixed power. -/
theorem faster (r C : ℕ) : ∀ᶠ n : ℕ in Filter.atTop,
    C * n^r ≤ Fintype.card (Nat.Partition n) := by
  let k := r+1
  filter_upwards [Filter.eventually_ge_atTop (2*k),
    Filter.eventually_ge_atTop (C * (k+1).factorial * k.factorial * 2^k)] with n hn hc
  have pos : 0 < k := by unfold k; omega
  have h := lower n (k+1) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at h
  have d := Nat.pow_sub_le_descFactorial (n-1) k
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.sub_add_cancel (by omega)] at d
  apply le_of_mul_le_mul_right _ (show 0 < (k+1).factorial*k.factorial*2^k by positivity)
  calc
    _ = (C * (k+1).factorial * k.factorial * 2^k)*n^r := by ring
    _ ≤ n*n^r := Nat.mul_le_mul_right _ hc
    _ = n^k := by unfold k; rw [pow_succ]; ring
    _ ≤ ((n-k)*2)^k := Nat.pow_le_pow_left (by omega) _
    _ = (n-k)^k*2^k := mul_pow _ _ _
    _ ≤ (k.factorial*(Fintype.card (Nat.Partition n)*(k+1).factorial))*2^k :=
      Nat.mul_le_mul_right _ (d.trans (Nat.mul_le_mul_left _ h))
    _ = _ := by ring
