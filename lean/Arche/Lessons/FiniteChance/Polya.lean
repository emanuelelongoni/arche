import Mathlib
import Arche.Lessons.FiniteChance.Space
noncomputable section
namespace Arche.Lessons.FiniteChance.Polya
open Finset Filter Topology
open scoped Classical
variable {A D : Type} [Zero A] [Fintype D] [Nonempty D] (move : A → D → A)

-- The finite path tree is evaluated backwards, averaging over the first step.
def avg (v : D → ℝ) := (∑ i, v i) / Fintype.card D
lemma avg_le (v : D → ℝ) (h : ∀ i, v i ≤ 1) : avg v ≤ 1 := by
  apply (div_le_iff₀ (by positivity : 0 < (Fintype.card D : ℝ))).mpr
  simpa using sum_le_sum (s := univ) (fun i _ => h i)
def u : ℕ → A → ℝ
  | 0,x => if x = 0 then 1 else 0
  | n+1,x => avg fun i => u n (move x i)

-- Index n represents a first hit at time n+1, excluding the starting point.
def hit : ℕ → A → ℝ
  | 0,x => avg fun i => u move 0 (move x i)
  | n+1,x => avg fun i => if move x i = 0 then 0 else hit n (move x i)
def U (n) := u move n 0
def F := ∑' n, hit move n 0

lemma prob (n) (x) : u move n x ∈ Set.Icc (0:ℝ) 1 := by
  induction n generalizing x with
  | zero => simp [u]; split <;> norm_num
  | succ n ih =>
    exact ⟨div_nonneg (sum_nonneg fun i _ => (ih _).1) (by positivity),
      avg_le _ fun i => (ih _).2⟩

lemma positive (n) (x) : 0 ≤ hit move n x := by
  induction n generalizing x with
  | zero => exact (prob move 1 x).1
  | succ n ih =>
    rw [hit, avg]
    exact div_nonneg (sum_nonneg fun i _ => by split <;> simp [ih]) (by positivity)

lemma total (n : ℕ) (x) : ∑ j ∈ range n, hit move j x ≤ 1 := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ',hit]
    simp only [hit, avg, ← sum_div, ← add_div]
    rw [sum_comm, ← sum_add_distrib]
    apply avg_le
    intro i
    by_cases h : move x i = 0
    · simp [h,u]
    · simpa [h,u] using ih (move x i)

lemma finiteHit : Summable (fun n => hit move n 0) :=
  summable_of_sum_range_le (fun n => positive move n 0) (fun n => total move n 0)

omit [Nonempty D] in
lemma renewal (n : ℕ) (x) :
    u move (n+1) x = ∑ j ∈ range (n+1), hit move j x * U move (n-j) := by
  induction n generalizing x with
  | zero => simp [U,hit,u]
  | succ n ih =>
    rw [sum_range_succ',u,hit]
    simp only [hit, avg, Nat.add_sub_add_right, div_mul_eq_mul_div, ← sum_div, ← add_div,
      sum_mul]
    rw [sum_comm, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    by_cases h : move x i = 0
    · simp [h,U,u]
    · simp only [ite_eq_right h, u, zero_mul, add_zero]
      exact ih _

def series (v : ℕ → ℝ) (s : ℝ) := ∑' n, v n * s^n
def R (s : ℝ) := s * series (fun n => hit move n 0) s
lemma geom (v : ℕ → ℝ) (hv : ∀ n, v n ∈ Set.Icc (0:ℝ) 1)
    {s : ℝ} (a : 0 ≤ s) (b : s < 1) : Summable (fun n => v n * s^n) :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (hv n).1 (pow_nonneg a _))
    (fun n => mul_le_of_le_one_left (pow_nonneg a _) (hv n).2)
    (summable_geometric_of_lt_one a b)

lemma generating {s : ℝ} (a : 0 ≤ s) (b : s < 1) :
    (1 - R move s) * series (U move) s = 1 := by
  have v := geom (U move) (fun n => prob move n 0) a b
  have w := geom (fun n => hit move n 0) (fun n => ⟨positive move n 0,
    ((finiteHit move).le_tsum n (fun j _ => positive move j 0)).trans
      (le_of_tendsto (finiteHit move).hasSum.tendsto_sum_nat
        (Eventually.of_forall fun j => total move j 0))⟩) a b
  have c := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm w.norm v.norm
  have e : R move s * series (U move) s = ∑' n : ℕ, U move (n+1) * s^(n+1) := by
    rw [R, series, series, mul_assoc, c, ← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [U, renewal, sum_mul, mul_sum]
    apply sum_congr rfl
    intro j hj
    have d : s^(n+1) = s * (s^j * s^(n-j)) := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj)),pow_succ,mul_comm]
    rw [d]; ring
  have z := v.tsum_eq_zero_add
  rw [sub_mul, one_mul,e,series,z]
  simp [U,u]

/-- prob.finite.polya.proof (a), the return criterion for a uniform step rule. -/
theorem criterion : F move = 1 ↔ ¬ Summable (U move) := by
  have t : Tendsto (R move) (𝓝[<] (1:ℝ)) (𝓝 (F move)) := by
    have l := Real.tendsto_tsum_powerSeries_nhdsWithin_lt
      (finiteHit move).hasSum.tendsto_sum_nat
    unfold R series
    simpa [F] using (tendsto_nhdsWithin_of_tendsto_nhds
      (show Tendsto id (𝓝 (1:ℝ)) (𝓝 1) from tendsto_id) (s := Set.Iio 1)).mul l
  have ev : ∀ᶠ s in 𝓝[<] (1:ℝ), 0 ≤ s ∧ s < 1 :=
    (eventually_nhdsWithin_of_eventually_nhds (eventually_ge_nhds zero_lt_one)).and
      self_mem_nhdsWithin
  constructor
  · intro e su
    have l := Real.tendsto_tsum_powerSeries_nhdsWithin_lt su.hasSum.tendsto_sum_nat
    have j := (tendsto_const_nhds (x := (1:ℝ)) |>.sub t).mul l
    have r := tendsto_nhds_unique (j.congr' (ev.mono fun s h => generating move h.1 h.2))
      tendsto_const_nhds
    simp [e] at r
  · intro div; by_contra ne
    have l := (tendsto_const_nhds (x := (1:ℝ)) |>.sub t).inv₀ (sub_ne_zero.mpr (Ne.symm ne))
    have v : Tendsto (series (U move)) (𝓝[<] (1:ℝ)) (𝓝 ((1-F move)⁻¹)) := by
      apply l.congr'
      filter_upwards [ev] with s h
      exact inv_eq_of_mul_eq_one_right (generating move h.1 h.2)
    apply div
    apply summable_of_sum_range_le (c := (1-F move)⁻¹) (fun n => (prob move n 0).1)
    intro n
    have z : Continuous (fun s : ℝ => ∑ j ∈ range n, U move j * s^j) := by fun_prop
    have a := z.continuousWithinAt (x := 1) (s := Set.Iio 1)
    have b := le_of_tendsto_of_tendsto a v (ev.mono fun s h =>
      (geom (U move) (fun j => prob move j 0) h.1 h.2).sum_le_tsum (range n)
        (fun j _ => mul_nonneg (prob move j 0).1 (pow_nonneg h.1 _)))
    simpa [U] using b

def line (x : ℤ) (i : Bool) := if i then x+1 else x-1

lemma far (n : ℕ) (x : ℤ) (h : x < -(n:ℤ)) : u line n x = 0 := by
  induction n generalizing x with
  | zero => simp [u, show x ≠ 0 by omega]
  | succ n ih =>
    rw [u,avg,sum_eq_zero]
    · simp
    intro i _
    apply ih
    unfold line; split <;> omega

lemma binomial (n k : ℕ) :
    u line n (2*k-n) = (n.choose k : ℝ) / 2^n := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [u]
    omega
  | succ n ih =>
    rw [u, avg, Fintype.sum_bool]
    simp only [line, ite_true, Bool.false_eq_true, ite_false, Fintype.card_bool, Nat.cast_ofNat]
    rw [show (2:ℤ)*k-(↑(n+1):ℤ)+1 = 2*k-n by omega, ih]
    cases k with
    | zero =>
      rw [far n _ (by omega)]
      simp [pow_succ]
      ring
    | succ k =>
      rw [show (2:ℤ)*(↑(k+1):ℤ)-(↑(n+1):ℤ)-1 = 2*k-n by omega, ih,
        Nat.choose_succ_succ, Nat.cast_add,pow_succ]
      ring

def a (n : ℕ) : ℝ := Nat.centralBinom n / (2:ℝ)^(2*n)
lemma evenLine (n : ℕ) : U line (2*n) = a n := by
  simpa [U,a,Nat.centralBinom] using binomial (2*n) n

lemma ratio (n : ℕ) : (2*(n:ℝ)+2)*a (n+1) = (2*n+1)*a n := by
  have e : ((n:ℝ)+1) * Nat.centralBinom (n+1) = 2*(2*n+1)*Nat.centralBinom n := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold a
  rw [mul_add, mul_one, pow_add]
  field_simp
  linarith


lemma lower (n : ℕ) (h : 1 ≤ n) : 1 ≤ 4 * (n:ℝ) * a n ^ 2 := by
  induction n, h using Nat.le_induction with
  | base => norm_num [a,Nat.centralBinom,Nat.choose]
  | succ n _ ih =>
    have e := congrArg (fun x : ℝ => x^2) (ratio n)
    simp only [mul_pow] at e
    have d : 0 ≤ (n:ℝ)+1 := by positivity
    have r : 4 * (n:ℝ) * a n^2 ≤ 4 * (n+1:ℝ) * a (n+1)^2 := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)+1)
      nlinarith only [e,sq_nonneg (a n)]
    push_cast
    exact ih.trans r

lemma diverge (v : ℕ → ℝ) (pos : ∀ n, 0 ≤ v n) (b : ∀ n, a n ^ 2 ≤ v (2*n)) :
    ¬ Summable v := by
  intro hv
  have t := (hv.comp_injective (show Function.Injective (fun n : ℕ => 2*n) from
    fun i j h => by dsimp at h; omega)).mul_left 4
  apply Real.not_summable_one_div_natCast
  apply Summable.of_nonneg_of_le (fun n => by positivity) _ t
  intro n
  change 1 / (n:ℝ) ≤ 4 * v (2*n)
  by_cases z : n = 0
  · simp [z,pos]
  rw [div_le_iff₀ (by positivity : (0:ℝ) < n)]
  nlinarith [lower n (by omega), mul_le_mul_of_nonneg_left (b n) (Nat.cast_nonneg (α := ℝ) n)]

/-- prob.finite.polya.proof (b), one coordinate. -/
theorem recurrentLine : F line = 1 := by
  apply (criterion line).mpr
  apply diverge _ (fun n => (prob line n 0).1)
  intro n
  rw [← evenLine, sq]
  exact mul_le_of_le_one_left (prob line _ 0).1 (prob line _ 0).2

def plane (x : ℤ × ℤ) (i : Bool × Bool) : ℤ × ℤ :=
  if i.1 then (line x.1 i.2, x.2) else (x.1, line x.2 i.2)

lemma rotated (n : ℕ) (x : ℤ × ℤ) :
    u plane n x = u line n (x.1+x.2) * u line n (x.1-x.2) := by
  induction n generalizing x with
  | zero =>
    simp [u, Prod.ext_iff]
    split_ifs <;> simp_all; omega
  | succ n ih =>
    simp only [u,avg,Fintype.sum_prod_type,Fintype.sum_bool,ih,Fintype.card_prod,
      Fintype.card_bool,plane,line,ite_true,Bool.false_eq_true,ite_false]
    norm_num
    ring_nf

/-- prob.finite.polya.proof (b), sum and difference become independent walks. -/
theorem recurrentPlane : F plane = 1 := by
  apply (criterion plane).mpr
  apply diverge _ (fun n => (prob plane n 0).1)
  intro n
  rw [← evenLine,U,rotated]
  simp [sq]
open AddMonoidAlgebra

abbrev Site := Fin 3 → ℤ
abbrev Dir := Fin 3 × Bool
def step (d : Dir) : Site := fun i => if i = d.1 then (if d.2 then 1 else -1) else 0
def space (x : Site) (d : Dir) := x - step d
def kernel : AddMonoidAlgebra ℝ Site := ∑ d : Dir, single (step d) 1

lemma count (n : ℕ) (x : Site) : u space n x = (kernel ^ n).coeff x / 6^n := by
  induction n generalizing x with
  | zero => simp [u, one_def, Finsupp.single_apply, eq_comm]
  | succ n ih =>
    rw [u, avg, pow_succ' kernel, pow_succ]
    unfold kernel
    simp only [ih, kernel, sum_mul, coeff_sum, Finsupp.finsetSum_apply,
      coeff_single_mul_apply, one_mul, ← sum_div, space, sub_eq_neg_add, div_div]
    norm_num [Dir]

def disp (k : Dir → ℕ) : Site := ∑ d, k d • step d
def paired (v : Fin 3 → ℕ) (d : Dir) := v d.1
lemma balance (k : Dir → ℕ) : disp k = 0 ↔ k = paired (fun i => k (i,true)) := by
  have e (i : Fin 3) : disp k i = (k (i,true) : ℤ) - k (i,false) := by
    simp [disp, Fintype.sum_prod_type, step, sub_eq_add_neg]
  constructor
  · intro h
    funext ⟨i,b⟩
    have q := e i
    rw [h,Pi.zero_apply] at q
    cases b <;> simp [paired]; omega
  · intro h
    funext i
    rw [e, show k (i,false) = k (i,true) from congrFun h (i,false)]
    simp

lemma expansion (n : ℕ) : U space n =
    (∑ k ∈ piAntidiag (univ : Finset Dir) n,
      if disp k = 0 then (Nat.multinomial univ k : ℝ) else 0) / 6^n := by
  have p (k : Dir → ℕ) : (∏ d, (single (step d) (1:ℝ)) ^ k d) =
      single (disp k) 1 := by
    unfold disp
    generalize (univ : Finset Dir) = s
    induction s using Finset.induction_on with
    | empty => simp [one_def]
    | insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, single_pow, single_mul_single]; simp
  rw [U,count,kernel,sum_pow_eq_sum_piAntidiag,coeff_sum,Finsupp.finsetSum_apply]
  simp only [p, coeff_natCast_mul, coeff_single, Finsupp.single_apply, mul_ite, mul_one, mul_zero]

lemma pairSum (v : Fin 3 → ℕ) : ∑ d, paired v d = 2 * ∑ i, v i := by
  simp [paired,Fintype.sum_prod_type,sum_add_distrib,two_mul]

lemma oddSpace (n : ℕ) : U space (2*n+1) = 0 := by
  rw [expansion,sum_eq_zero,zero_div]
  intro k hk
  split
  · next h =>
      have t := (mem_piAntidiag.mp hk).1
      rw [(balance k).mp h,pairSum] at t
      omega
  · rfl

def triples (n : ℕ) := piAntidiag (univ : Finset (Fin 3)) n
def weight (n : ℕ) (v : Fin 3 → ℕ) : ℝ := Nat.multinomial univ v / (3:ℝ)^n

lemma pairedCount (n : ℕ) (v : Fin 3 → ℕ) (hv : v ∈ triples n) :
    Nat.multinomial univ (paired v) = Nat.centralBinom n * Nat.multinomial univ v ^ 2 := by
  have h := (mem_piAntidiag.mp hv).1
  have e := Nat.multinomial_spec univ (paired v)
  rw [pairSum,h,show (∏ d, (paired v d).factorial) = (∏ i, (v i).factorial)^2 by
    simp [paired,Fintype.prod_prod_type,prod_mul_distrib,sq]] at e
  have b := Nat.multinomial_spec univ v
  rw [h] at b
  apply Nat.eq_of_mul_eq_mul_left (show 0 < (∏ i, (v i).factorial)^2 from
    pow_pos (prod_pos fun i _ => Nat.factorial_pos _) _)
  rw [e,mul_left_comm,← mul_pow,b,sq,← mul_assoc,Nat.centralBinom]
  simpa [two_mul] using (Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)).symm


lemma evenSpace (n : ℕ) : U space (2*n) = a n * ∑ v ∈ triples n, weight n v ^ 2 := by
  have sub : (triples n).image paired ⊆ piAntidiag univ (2*n) := by
    intro k hk
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hk
    exact mem_piAntidiag.mpr ⟨by rw [pairSum,(mem_piAntidiag.mp hv).1],fun _ _ => mem_univ _⟩
  rw [expansion,← sum_subset sub, sum_image, sum_div,mul_sum]
  · apply sum_congr rfl
    intro v hv
    rw [ite_eq_left ((balance _).mpr rfl),pairedCount n v hv,a,weight]
    push_cast
    rw [show (6:ℝ) = 2*3 by norm_num,mul_pow,div_pow]
    ring
  · exact fun v _ w _ h => funext fun i => congrFun h (i,true)
  · intro k hk hn
    rw [ite_eq_right]
    intro h
    apply hn
    have t := (mem_piAntidiag.mp hk).1
    rw [(balance k).mp h,pairSum] at t
    exact mem_image.mpr ⟨_,mem_piAntidiag.mpr ⟨Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) t,
      fun _ _ => mem_univ _⟩,((balance k).mp h).symm⟩

lemma mass (n : ℕ) : ∑ v ∈ triples n, weight n v = 1 := by
  have h := sum_pow_eq_sum_piAntidiag univ (fun _ : Fin 3 => (1:ℝ)) n
  simp at h
  unfold weight triples
  rw [← sum_div,← h,div_self (by positivity)]


-- Each factor removed above m is at least m, each factor added below m at most m.
lemma transfer (m i : ℕ) (hm : 0 < m) :
    m.factorial * m^i ≤ i.factorial * m^m := by
  rcases le_total m i with h|h
  · induction i,h using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      rw [pow_succ,← mul_assoc,Nat.factorial_succ,mul_assoc (i+1),mul_comm (i+1)]
      exact Nat.mul_le_mul ih (by omega)
  · induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih =>
      rw [pow_succ,← mul_assoc,Nat.factorial_succ,mul_assoc (i+1),mul_comm (i+1)] at ih
      exact Nat.le_of_mul_le_mul_right (ih.trans (Nat.mul_le_mul_left _ hi)) hm

def center (d m : ℕ) : ℝ :=
  ((d*m).factorial : ℝ) / ((m.factorial : ℝ)^d * (d:ℝ)^(d*m))

lemma largest (m : ℕ) (hm : 0 < m) (v : Fin 3 → ℕ) (hv : v ∈ triples (3*m)) :
    weight (3*m) v ≤ center 3 m := by
  have h := (mem_piAntidiag.mp hv).1
  have t := Finset.prod_le_prod (s := univ) (fun i _ => transfer m (v i) hm)
  rw [prod_mul_distrib,prod_mul_distrib,prod_pow_eq_pow_sum, h,prod_const,prod_const,
    card_univ,Fintype.card_fin,pow_mul' m 3 m] at t
  have b := Nat.multinomial_spec univ v
  rw [h] at b
  have l := Nat.le_of_mul_le_mul_right t (by positivity)
  have e := (Nat.mul_le_mul_right (Nat.multinomial univ v) l).trans_eq b
  unfold weight center
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity),← mul_assoc,mul_comm _ (_ ^ 3)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast e) (by positivity)


lemma squareBound (m : ℕ) (hm : 0 < m) :
    U space (6*m) ≤ center 2 (3*m) * center 3 m := by
  have ca (n : ℕ) : a n = center 2 n := by
    have e := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
    rw [show 2*n-n=n by omega] at e
    unfold a center Nat.centralBinom
    rw [← e]
    push_cast
    field_simp
  rw [show 6*m = 2*(3*m) by omega,evenSpace,ca]
  apply mul_le_mul_of_nonneg_left _ (by unfold center; positivity)
  calc
    _ ≤ ∑ v ∈ triples (3*m), weight (3*m) v * center 3 m := by
      apply sum_le_sum
      intro v hv
      rw [sq]
      exact mul_le_mul_of_nonneg_left (largest m hm v hv) (by unfold weight; positivity)
    _ = _ := by rw [← sum_mul,mass,one_mul]

open Real Stirling

def C (d : ℕ) := stirlingSeq 1 * √(2*d) / ((√π * √2)^d)

lemma stirlingBound (d m : ℕ) (hd : 0 < d) (hm : 0 < m) :
    center d m * (√m)^d ≤ C d * √m := by
  have hi : stirlingSeq (d*m) ≤ stirlingSeq 1 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show d*m ≠ 0 by positivity)
    rw [hk]
    exact stirlingSeq'_antitone (Nat.zero_le k)
  have lo := sqrt_pi_le_stirlingSeq hm.ne'
  calc
    _ = stirlingSeq (d*m) * √(2*d) / ((stirlingSeq m * √2)^d) * √m := by
      unfold center stirlingSeq
      push_cast
      rw [← mul_assoc (2:ℝ),Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity : (0:ℝ) ≤ 2) (m:ℝ),
        mul_div_assoc (d:ℝ) m (exp 1),mul_pow (d:ℝ), pow_mul' ((m:ℝ) / exp 1)]
      field_simp
      rw [← mul_pow,← mul_pow,mul_div_cancel₀ _ (by positivity)]
    _ ≤ _ := by
      unfold C
      have hp := Real.sqrt_pos.mpr Real.pi_pos
      have hs := hp.trans_le lo
      have ho : 0 < stirlingSeq 1 := stirlingSeq'_pos 0
      gcongr


lemma back (n : ℕ) : U space n ≤ 6 * U space (n+2) := by
  have b (d : Dir) : U space n / 6 ≤ u space (n+1) (space 0 d) := by
    have e : space (space 0 d) (d.1,!d.2) = 0 := by
      funext i
      simp [space,step]
      split_ifs <;> simp_all
    rw [u,avg]
    norm_num [Dir]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have h := single_le_sum (f := fun j : Dir => u space n (space (space 0 d) j))
      (fun j _ => (prob space _ _).1) (mem_univ (d.1,!d.2))
    rw [e] at h
    exact h
  have h := sum_le_sum (s := univ) fun d _ => b d
  change U space n ≤ 6 * u space (n+1+1) 0
  rw [u,avg]
  norm_num [Dir] at h ⊢
  linarith


lemma sixth (m : ℕ) (hm : 0 < m) :
    U space (6*m) * (√m)^3 ≤ C 2 * C 3 := by
  have p : 0 < stirlingSeq 1 := stirlingSeq'_pos 0
  have h2 : center 2 (3*m) * √m ≤ C 2 := by
    have e := stirlingBound 2 (3*m) (by decide) (by omega)
    rw [sq,← mul_assoc] at e
    apply le_trans _ (le_of_mul_le_mul_right e (by positivity))
    apply mul_le_mul_of_nonneg_left _ (by unfold center; positivity)
    exact Real.sqrt_le_sqrt (by exact_mod_cast (show m ≤ 3*m by omega))
  have h3 : center 3 m * (√m)^2 ≤ C 3 := by
    have e := stirlingBound 3 m (by decide) hm
    rw [pow_succ,← mul_assoc] at e
    exact le_of_mul_le_mul_right e (by positivity)
  calc
    _ ≤ center 2 (3*m) * center 3 m * (√m)^3 :=
      mul_le_mul_of_nonneg_right (squareBound m hm) (by positivity)
    _ = center 2 (3*m) * √m * (center 3 m * (√m)^2) := by ring
    _ ≤ _ := mul_le_mul h2 h3 (by unfold center; positivity) (by unfold C; positivity)

lemma nearby (k : ℕ) (hk : 0 < k) :
    ∃ m : ℕ, 0 < m ∧ 2*k ≤ 6*m ∧ U space (2*k) ≤ 36 * U space (6*m) := by
  let m := (k+2)/3
  refine ⟨m,by unfold m; omega,by unfold m; omega,?_⟩
  have p : 0 ≤ U space (6*m) := (prob space _ _).1
  have cases' : 2*k = 6*m ∨ 2*k+2 = 6*m ∨ 2*k+2+2 = 6*m := by unfold m; omega
  have h := back (2*k)
  have j := back (2*k+2)
  rcases cases' with e|e|e
  · rw [e]; linarith
  · rw [e] at h; linarith
  · rw [e] at j; linarith

lemma visitsFinite : Summable (U space) := by
  let K := 36 * (√6)^3 * (C 2 * C 3)
  have p : 0 < stirlingSeq 1 := stirlingSeq'_pos 0
  have kp : 0 ≤ K := by unfold K C; positivity
  have s := (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2)).mul_left K
  apply (summable_nat_add_iff 1).mp
  apply Summable.of_nonneg_of_le (fun n => (prob space _ _).1) _
    ((summable_nat_add_iff 1).mpr s)
  intro n
  change U space (n+1) ≤ K * (1 / (↑(n+1) : ℝ) ^ (3/2:ℝ))
  rcases Nat.even_or_odd (n+1) with ⟨k,e⟩|⟨k,e⟩
  · rw [← two_mul] at e
    obtain ⟨m,hm,le,h⟩ := nearby k (by omega)
    have hk : 0 < k := by omega
    rw [e,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    have r : (↑(2*k) : ℝ) ^ (3/2:ℝ) = (√(↑(2*k) : ℝ))^3 := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (by positivity)]
      norm_num
    rw [r]
    have pos : 0 ≤ U space (6*m) := (prob space _ _).1
    calc
      _ ≤ 36 * U space (6*m) * (√(↑(6*m) : ℝ))^3 :=
        mul_le_mul h (pow_le_pow_left₀ (by positivity)
          (Real.sqrt_le_sqrt (by exact_mod_cast le)) _) (by positivity) (by positivity)
      _ = 36 * (√6)^3 * (U space (6*m) * (√m)^3) := by
        push_cast
        rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 6)]
        ring
      _ ≤ K := mul_le_mul_of_nonneg_left (sixth m hm) (by positivity)
  · rw [e,oddSpace]
    positivity

/-- prob.finite.polya.proof (c), the six equally likely coordinate steps. -/
theorem transientSpace : F space < 1 := by
  apply lt_of_le_of_ne
  · exact le_of_tendsto (finiteHit space).hasSum.tendsto_sum_nat
      (Eventually.of_forall fun j => total space j 0)
  · exact fun h => (criterion space).mp h visitsFinite


/-- prob.finite.polya.proof (a)–(c), with the criterion for any uniform step rule. -/
theorem polya : (F move = 1 ↔ ¬ Summable (U move)) ∧ F line = 1 ∧ F plane = 1 ∧
    F space < 1 :=
  ⟨criterion move, recurrentLine, recurrentPlane, transientSpace⟩

end Arche.Lessons.FiniteChance.Polya
