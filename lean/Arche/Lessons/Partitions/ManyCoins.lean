import Mathlib
import Arche.Lessons.Partitions.Recurrence

namespace Arche.Lessons.Partitions.ManyCoins
open Finset Filter Polynomial Recurrence Classical
open scoped Topology
noncomputable section
variable {k : ℕ} (a : Fin k → ℕ)
def rootsSet := univ.biUnion fun i => nthRootsFinset (a i) (1:ℂ)
abbrev Root := ↥(rootsSet a)
def mult (z : Root a) := #{i | z.val ^ a i = 1}
def Q : ℂ[X] := ∏ i, (1 - X ^ a i)

lemma splitQ (ha : ∀ i, 0 < a i) :
    den (fun z : Root a => z.val) (mult a) = Q a := by
  unfold den mult
  simp_rw [← prod_const, prod_filter]
  rw [Finset.prod_comm, Q]
  apply prod_congr rfl
  intro i _
  have sub : nthRootsFinset (a i) (1:ℂ) ⊆ rootsSet a :=
    fun z hz => mem_biUnion.mpr ⟨i,mem_univ _,hz⟩
  rw [← prod_subtype (rootsSet a) (fun _ => Iff.rfl)
    (fun z => if z ^ a i = (1:ℂ) then lin z else 1)]
  simp_rw [← mem_nthRootsFinset (ha i) (1:ℂ)]
  rw [prod_ite_mem, inter_eq_right.mpr sub]
  apply Polynomial.funext
  intro x
  simpa [eval_prod,lin] using
    ((Complex.isPrimitiveRoot_exp _ (ha i).ne').pow_sub_pow_eq_prod_sub_mul 1 x (ha i)).symm

lemma poles (ha : ∀ i, 0 < a i) (cop : ∀ d : ℕ, (∀ i, d ∣ a i) → d = 1)
    (z : Root a) :
    ‖z.val‖ = 1 ∧ 0 < mult a z ∧ mult a z ≤ k ∧ (mult a z = k → z.val = 1) := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp z.property
  have e := (mem_nthRootsFinset (ha i) _).mp hi
  refine ⟨Complex.norm_eq_one_of_pow_eq_one e (ha i).ne',
    card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩⟩, ?_, ?_⟩
  · exact (card_filter_le _ _).trans (by simp)
  intro h
  have eq := eq_of_subset_of_card_le (filter_subset (fun j => z.val ^ a j = 1) univ)
    (by simpa [mult] using h.ge)
  apply orderOf_eq_one_iff.mp
  apply cop
  intro j
  exact orderOf_dvd_of_pow_eq_one (mem_filter.mp (eq.symm ▸ mem_univ j :
    j ∈ univ.filter (fun t => z.val ^ a t = 1))).2

def count (n : ℕ) := Nat.card {x : Fin k → ℕ // ∑ i, a i * x i = n}

section
open PowerSeries
def series (ha : ∀ i, 0 < a i) : ℂ⟦X⟧ :=
  ∏ i, PowerSeries.expand (a i) (ha i).ne' (geom 1)

lemma generating (ha : ∀ i, 0 < a i) :
    (Q a : ℂ⟦X⟧) * series a ha = 1 ∧
    ∀ n, PowerSeries.coeff n (series a ha) = (count a n:ℂ) := by
  constructor
  · change coeToPowerSeries.ringHom (Q a) * _ = _
    rw [Q, map_prod, series, ← prod_mul_distrib]
    apply prod_eq_one
    intro i _
    change ((1 - Polynomial.X ^ a i : ℂ[X]) : ℂ⟦X⟧) * _ = _
    simpa [PowerSeries.expand_X] using congrArg (PowerSeries.expand (a i) (ha i).ne') (geom_inv (1:ℂ))
  intro n
  let S := (finsuppAntidiag (univ : Finset (Fin k)) n).filter
    (fun l => ∀ i, a i ∣ l i)
  have terms (l : Fin k →₀ ℕ) :
      ∏ i, PowerSeries.coeff (l i) (PowerSeries.expand (a i) (ha i).ne' (geom (1:ℂ))) =
        if ∀ i, a i ∣ l i then 1 else 0 := by
    split
    · rename_i h
      simp [PowerSeries.coeff_expand,geom,h]
    · rename_i h
      push Not at h
      obtain ⟨i,hi⟩ := h
      apply prod_eq_zero (mem_univ i)
      simp [PowerSeries.coeff_expand,hi]
  rw [series, PowerSeries.coeff_prod]
  simp_rw [terms, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  let f : {x : Fin k → ℕ // ∑ i, a i * x i = n} → ↥S := fun x =>
    ⟨Finsupp.equivFunOnFinite.symm (fun i => a i * x.val i),
      mem_filter.mpr ⟨mem_finsuppAntidiag.mpr ⟨x.property,subset_univ _⟩,fun i => dvd_mul_right _ _⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · intro x y e
      apply Subtype.ext
      funext i
      exact Nat.eq_of_mul_eq_mul_left (ha i) (congrArg (fun t : ↥S => t.val i) e)
    intro l
    obtain ⟨hl,hd⟩ := mem_filter.mp l.property
    have e (i) := Nat.mul_div_cancel' (hd i)
    refine ⟨⟨fun i => l.val i / a i, ?_⟩, ?_⟩
    · simp_rw [e]
      exact (mem_finsuppAntidiag.mp hl).1
    apply Subtype.ext
    ext i
    exact e i
  rw [count, Nat.card_congr (Equiv.ofBijective f bij), Nat.card_eq_fintype_card, Fintype.card_coe]
end

lemma growth (j : ℕ) :
    Tendsto (fun n : ℕ => ((n+j).choose j:ℂ) / (n:ℂ)^j) atTop (𝓝 (1 / (j.factorial:ℂ))) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have t : Tendsto (fun n : ℕ => 1 + ((j:ℂ)+1) * (1 / (n:ℂ))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℂ))).add
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℂ) |>.const_mul ((j:ℂ)+1))
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_comm ((j:ℂ)+1), ← div_div]
    have hn : (j:ℂ)+1 ≠ 0 := by exact_mod_cast j.succ_ne_zero
    have lim := (ih.mul t).div_const ((j:ℂ)+1)
    rw [mul_one] at lim
    apply lim.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn'
    have nz : (n:ℂ) ≠ 0 := by exact_mod_cast hn'.ne'
    have q := congrArg (Nat.cast : ℕ → ℂ) (Nat.add_one_mul_choose_eq (n+j) j)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at q
    rw [show n+j.succ = n+j+1 by omega, pow_succ]
    field_simp
    linear_combination q

def H : ℂ[X] := ∏ i, ∑ j ∈ range (a i), X^j

lemma removePole : Q a = (1-X)^k * H a := by
  unfold Q H
  simp_rw [← geom_sum_mul_neg X]
  rw [prod_mul_distrib, prod_const,card_univ,Fintype.card_fin,mul_comm]

lemma lower (z : ℂ) (hz : ‖z‖ = 1) (j r : ℕ) (h : j < r) :
    Tendsto (fun n : ℕ => ((n+j).choose j:ℂ) * z^n / (n:ℂ)^r) atTop (𝓝 0) := by
  have t := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℂ)).pow (r-j)
  rw [zero_pow (by omega : r-j ≠ 0)] at t
  have q := (growth j).mul t
  rw [mul_zero] at q
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply (tendsto_zero_iff_norm_tendsto_zero.mp q).congr
  intro n
  simp only [norm_div, norm_mul, norm_pow, hz, one_pow, mul_one, norm_one]
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_div, ← pow_add, Nat.add_sub_of_le h.le]

lemma termLimit (hk : 0 < k) (ha : ∀ i, 0 < a i)
    (cop : ∀ d : ℕ, (∀ i, d ∣ a i) → d = 1) (p : Idx (mult a)) :
    Tendsto (fun n : ℕ => ((n+p.2.val).choose p.2.val:ℂ) * p.1.val^n / (n:ℂ)^(k-1))
      atTop (𝓝 ((num Subtype.val (mult a) p).eval 1 /
        (((k-1).factorial:ℂ) * ∏ i, (a i:ℂ)))) := by
  obtain ⟨norm,_,le,unique⟩ := poles a ha cop p.1
  have hj := p.2.isLt
  have e := clear (fun z : Root a => z.val) (mult a) p
  rw [splitQ a ha,removePole] at e
  by_cases z : p.1.val = 1
  · rw [z,lin,map_one,one_mul] at e
    have nz : (1-X : ℂ[X]) ≠ 0 := by
      intro q
      simpa using congrArg (Polynomial.eval 0) q
    have en : num Subtype.val (mult a) p = (1-X)^(k-(p.2.val+1)) * H a := by
      apply mul_left_cancel₀ (pow_ne_zero (p.2.val+1) nz)
      rw [e, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.le_trans hj le)]
    rw [en,eval_mul,eval_pow,eval_sub,eval_one,eval_X,sub_self]
    by_cases top : p.2.val = k-1
    · have hp : (∏ i, (a i:ℂ)) ≠ 0 := prod_ne_zero_iff.mpr fun i _ =>
        Nat.cast_ne_zero.mpr (ha i).ne'
      have eh : (H a).eval 1 = ∏ i, (a i:ℂ) := by simp [H, eval_prod,eval_finsetSum]
      rw [top,show k-(k-1+1) = 0 by omega,pow_zero,one_mul,eh,
        show (∏ i, (a i:ℂ)) / (((k-1).factorial:ℂ) * ∏ i, (a i:ℂ)) =
          1 / ((k-1).factorial:ℂ) by field_simp]
      simpa only [z,one_pow,mul_one] using growth (k-1)
    rw [zero_pow (by omega : k-(p.2.val+1) ≠ 0),zero_mul,zero_div]
    exact lower _ norm _ _ (by omega)
  have ev := congrArg (Polynomial.eval 1) e
  rw [eval_mul,eval_pow,lin,eval_sub,eval_one,eval_mul,eval_C,eval_X,mul_one,
    eval_mul,eval_pow,eval_sub,eval_one,eval_X,sub_self,zero_pow hk.ne',zero_mul] at ev
  rw [(mul_eq_zero.mp ev).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm z))),zero_div]
  have := mt unique z
  exact lower _ norm _ _ (by omega)

/-- comb.partitions.many-coins.proof. Group the linear factors by root,
normalize each partial fraction and evaluate the cleared identity at one.
The argument also permits repeated denominations. -/
theorem limit (hk : 0 < k) (ha : ∀ i, 0 < a i)
    (cop : ∀ d : ℕ, (∀ i, d ∣ a i) → d = 1) :
    Tendsto (fun n : ℕ => (count a n:ℝ) / (n:ℝ)^(k-1)) atTop
      (𝓝 (1 / (((k-1).factorial:ℝ) * ∏ i, (a i:ℝ)))) := by
  let z : Root a := ⟨1,mem_biUnion.mpr ⟨⟨0,hk⟩,mem_univ _,
    (mem_nthRootsFinset (ha _) _).mpr (one_pow _)⟩⟩
  have pos : 0 < ∑ i, mult a i :=
    sum_pos' (fun _ _ => Nat.zero_le _) ⟨z,mem_univ _,(poles a ha cop z).2.1⟩
  have nz (i : Root a) : i.val ≠ 0 := by
    intro e
    simpa [e] using (poles a ha cop i).1
  obtain ⟨gen,coef⟩ := generating a ha
  obtain ⟨w,hw,eq⟩ := partialFractions (fun z : Root a => z.val) (mult a)
    Subtype.val_injective nz 1 (by rw [degree_one]; exact_mod_cast pos) (series a ha) (by rwa [splitQ a ha,Polynomial.coe_one])
  let D := ((k-1).factorial:ℂ) * ∏ i, (a i:ℂ)
  have sum : Tendsto (fun n : ℕ => (count a n:ℂ) / (n:ℂ)^(k-1)) atTop (𝓝 (1/D)) := by
    have t := tendsto_finsetSum univ (fun p _ => (termLimit a hk ha cop p).const_mul (w p))
    have ev := congrArg (Polynomial.eval 1) hw
    simp only [eval_finsetSum,eval_smul,smul_eq_mul,eval_one] at ev
    simp only [← mul_div_assoc, ← sum_div,ev] at t
    apply t.congr
    intro n
    rw [← coef,eq,map_sum]
    simp only [map_smul,smul_eq_mul,Recurrence.factor]
  have re := (Complex.continuous_re.tendsto _).comp sum
  convert re using 2
  · rename_i n
    change _ = (↑(count a n) / (n:ℂ)^(k-1)).re
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast n, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]
  · have d : D = Complex.ofReal (((k-1).factorial:ℝ) * ∏ i, (a i:ℝ)) := by simp [D]
    rw [d]
    rw [← Complex.ofReal_one,← Complex.ofReal_div,Complex.ofReal_re]

end
end Arche.Lessons.Partitions.ManyCoins
