import Mathlib
import Arche.Lessons.Astra.ClaimsDevAnaEndsSingularHangingChain1.Integrals

namespace Arche.Lessons.Astra.ClaimsDevAnaEndsSingularHangingChain1.Zeros
noncomputable section
open Set
open Finset (range sum_range_succ sum_range_one)
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

def term (k n : ℕ) (x : ℝ) := (-x)^n / ((n.factorial : ℝ) * (k+n).factorial)
def F (k : ℕ) (x : ℝ) := ∑' n, term k n x

lemma major (k n : ℕ) (x R : ℝ) (h : |x| ≤ R) :
    ‖term k n x‖ ≤ R^n / n.factorial := by
  rw [term, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_pos (by positivity : 0 < (n.factorial : ℝ) * (k+n).factorial)]
  exact div_le_div₀ (pow_nonneg ((abs_nonneg x).trans h) _)
    (pow_le_pow_left₀ (abs_nonneg x) h n) (by positivity)
    (le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.factorial_pos (k+n)))

lemma summ (k : ℕ) (x : ℝ) : Summable fun n => term k n x :=
  .of_norm_bounded (Real.summable_pow_div_factorial |x|) fun n => major k n x _ le_rfl

lemma diff (k : ℕ) (x : ℝ) : HasDerivAt (F k) (-F (k+1) x) x := by
  let R := |x| + 1
  have hx : x ∈ Ioo (-R) R := abs_lt.mp (by unfold R; linarith)
  have d : ∀ n : ℕ, ∀ y : ℝ, y ∈ Ioo (-R) R →
      HasDerivAt (term k (n+1)) (-term (k+1) n y) y := by
    intro n y _
    unfold term
    convert (((hasDerivAt_id' y).neg.pow (n+1)).div_const
      (((n+1).factorial : ℝ) * (k+(n+1)).factorial)) using 1
    rw [Nat.factorial_succ, show k+(n+1) = k+1+n by omega]
    push_cast
    simp only [Pi.neg_apply]
    field_simp
  have h := hasDerivAt_tsum_of_isPreconnected (Real.summable_pow_div_factorial R)
    isOpen_Ioo isPreconnected_Ioo d (fun n y hy => by
      rw [norm_neg]; exact major _ _ _ _ (abs_lt.mpr hy).le)
    hx ((summable_nat_add_iff 1).mpr (summ k x)) hx
  rw [tsum_neg] at h
  have eq : F k = fun y => 1 / (k.factorial : ℝ) + ∑' n, term k (n+1) y := by
    funext y
    rw [F, (summ k y).tsum_eq_zero_add]
    simp [term]
  rw [eq]
  exact h.const_add _

lemma cont (k : ℕ) : Continuous (F k) := continuous_iff_continuousAt.mpr
  fun x => (diff k x).continuousAt

lemma tail (k n : ℕ) {x : ℝ} (hx : |x| ≤ 35) (hn : 20 ≤ n ∨ 70 ≤ k) :
    |F k x - ∑ i ∈ range (n+1), term k i x| ≤ ‖term k n x‖ := by
  have ratio (j : ℕ) (hj : n ≤ j) : ‖term k (j+1) x‖ ≤ ‖term k j x‖ * (1/2) := by
    have w : |x| * 2 ≤ ((j:ℝ)+1) * (k+j+1 : ℝ) := by
      rcases hn with a|a
      · have b : (20:ℝ) ≤ j := by exact_mod_cast a.trans hj
        nlinarith [show 0 ≤ (k:ℝ) by positivity, show 0 ≤ (k:ℝ)*j by positivity]
      · have b : (70:ℝ) ≤ k := by exact_mod_cast a
        nlinarith [show 0 ≤ (j:ℝ) by positivity, show 0 ≤ (k:ℝ)*j by positivity]
    have e : term k (j+1) x = term k j x * (-x / (((j:ℝ)+1) * (k+j+1 : ℝ))) := by
      simp only [term, pow_succ, ← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
      field_simp
    rw [e, norm_mul]
    gcongr
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by positivity : 0 < ((j:ℝ)+1)*(k+j+1:ℝ))]
    exact (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
  have b (i : ℕ) : ‖term k (i+n) x‖ ≤ ‖term k n x‖ * (1/2:ℝ)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_add, pow_succ, ← mul_assoc]
      exact (ratio _ (by omega)).trans (mul_le_mul_of_nonneg_right ih (by norm_num))
  rw [F, ← (summ k x).sum_add_tsum_nat_add (n+1), add_sub_cancel_left, ← Real.norm_eq_abs]
  have h := (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left (‖term k n x‖ / 2)
  refine (tsum_of_norm_bounded h ?_).trans (by norm_num)
  intro i
  rw [show i+(n+1) = (i+1)+n by omega]
  exact (b (i+1)).trans (by rw [pow_succ]; exact le_of_eq (by ring))

def num (k a b : ℕ) : ℕ → ℤ
  | 0 => 1
  | n+1 => ((n:ℤ)+1)*(k+n+1)*b*num k a b n + (-(a:ℤ))^(n+1)

def den (k b n : ℕ) : ℝ := (n.factorial : ℝ) * (k+n).factorial * (b:ℝ)^n

lemma evalSum (k a b n : ℕ) (hb : 0 < b) :
    (∑ i ∈ range (n+1), term k i (a / (b:ℝ))) * den k b n = num k a b n := by
  induction n with
  | zero => simp [term, den, num, Nat.factorial_ne_zero]
  | succ n ih =>
    have e : den k b (n+1) = den k b n * (((n:ℝ)+1)*(k+n+1)*b) := by
      simp only [den, ← Nat.add_assoc, Nat.factorial_succ, pow_succ]
      push_cast
      ring
    rw [sum_range_succ, add_mul, e, ← mul_assoc, ih, ← e, num]
    push_cast
    unfold term den
    rw [← neg_div, div_pow]
    field_simp

lemma signs (k a b : ℕ) (hb : 0 < b) (ha : a ≤ 35*b) :
    ((a:ℤ)^22 < num k a b 22 → 0 < F k (a / (b:ℝ))) ∧
    (num k a b 22 < -((a:ℤ)^22) → F k (a / (b:ℝ)) < 0) := by
  have e := evalSum k a b 22 hb
  have h := tail k 22 (x := a / (b:ℝ)) (by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    exact_mod_cast ha) (.inl (by decide))
  have hd : 0 < den k b 22 := by unfold den; positivity
  have t : ‖term k 22 (a / (b:ℝ))‖ * den k b 22 = (a:ℝ)^22 := by
    rw [term, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (a:ℝ)/b),
      abs_of_pos (by positivity : 0 < ((22:ℕ).factorial:ℝ) * (k+22).factorial), div_pow]
    unfold den
    field_simp
  have l := mul_le_mul_of_nonneg_right (abs_le.mp h).1 hd.le
  have u := mul_le_mul_of_nonneg_right (abs_le.mp h).2 hd.le
  constructor
  · intro z
    have q : (a:ℝ)^22 < num k a b 22 := by exact_mod_cast z
    apply pos_of_mul_pos_left _ hd.le
    linarith
  · intro z
    have q : (num k a b 22:ℝ) < -(a:ℝ)^22 := by exact_mod_cast z
    apply neg_of_mul_neg_left _ hd.le
    linarith

lemma high : ∀ k, 8 ≤ k → k ≤ 70 → 0 < F k 35 := by
  have q : ∀ k : Fin 71, 8 ≤ k.val → (35:ℤ)^22 < num k.val 35 1 22 := by
    decide +kernel
  intro k hk h
  simpa using (signs k 35 1 (by decide) (by decide)).1 (q ⟨k,by omega⟩ hk)

lemma slope (k : ℕ) {a b : ℝ} (h : a < b) :
    ∃ c ∈ Ioo a b, F (k+1) c * (b-a) = F k a - F k b := by
  obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope (F k) (fun x => -F (k+1) x)
    h (cont k).continuousOn (fun x _ => diff k x)
  refine ⟨c,hc,?_⟩
  have v := (eq_div_iff (sub_ne_zero.mpr h.ne')).mp e
  linarith

lemma positive (k : ℕ) (hk : 8 ≤ k) (h : k ≤ 70) (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 35) :
    0 < F k x := by
  obtain ⟨c,hc,e⟩ := slope k hx.2
  have p : 0 ≤ F (k+1) c := by
    by_cases hh : k = 70
    · have q := (abs_le.mp (tail (k+1) 0 (x := c) (by
        rw [abs_of_pos (hx.1.trans hc.1)]; exact hc.2.le) (.inr (by omega)))).1
      rw [sum_range_one, Real.norm_eq_abs, abs_of_pos (by simp [term]; positivity)] at q
      linarith
    exact (positive (k+1) (by omega) (by omega) c ⟨hx.1.trans hc.1,hc.2⟩).le
  linarith [mul_nonneg p (sub_nonneg.mpr hx.2.le), high k hk h]
termination_by 70-k

/-- At least n distinct zeros strictly between a and 35. -/
def many (k : ℕ) : ℕ → ℝ → Prop
  | 0, _ => True
  | n+1, a => ∃ x ∈ Ioo a 35, F k x = 0 ∧ many k n x

lemma step {k n m : ℕ} {a : ℝ} (h : many k (n+1) a)
    (last : ∀ x < (35:ℝ), F k x = 0 → many (k+1) m x) :
    many (k+1) (m+n) a := by
  induction n generalizing a with
  | zero =>
    obtain ⟨x,hx,hz,_⟩ := h
    have t := last x hx.2 hz
    cases m with
    | zero => trivial
    | succ m =>
      obtain ⟨y,hy,he,r⟩ := t
      exact ⟨y,⟨hx.1.trans hy.1,hy.2⟩,he,r⟩
  | succ n ih =>
    obtain ⟨x,hx,hz,y,hy,he,r⟩ := h
    obtain ⟨c,hc,e⟩ := slope k hy.1
    have ec := (mul_eq_zero.mp (e.trans (by rw [hz, he, sub_self]))).resolve_right
      (sub_ne_zero.mpr hy.1.ne')
    exact ⟨c,⟨hx.1.trans hc.1,hc.2.trans hy.2⟩,ec,ih ⟨y,⟨hc.2,hy.2⟩,he,r⟩⟩

lemma dropOne {k n : ℕ} (h : many k (n+1) 0) : many (k+1) n 0 := by
  simpa using step (m := 0) h (fun _ _ _ => trivial)

lemma keep {k n : ℕ} (h : many k (n+1) 0)
    (p : (0 < F k 35 ∧ 0 < F (k+1) 35) ∨ (F k 35 < 0 ∧ F (k+1) 35 < 0)) :
    many (k+1) (n+1) 0 := by
  rw [Nat.add_comm n 1]
  apply step (m := 1) h
  intro x hx hz
  obtain ⟨c,hc,e⟩ := slope k hx
  have w : ∃ z ∈ Ioo c 35, F (k+1) z = 0 := by
    rcases p with ⟨u,v⟩|⟨u,v⟩
    · have b : F (k+1) c < 0 := neg_of_mul_neg_left (by linarith : F (k+1) c * (35-x) < 0) (by linarith)
      exact intermediate_value_Ioo hc.2.le (cont (k+1)).continuousOn ⟨b,v⟩
    · have b : 0 < F (k+1) c := pos_of_mul_pos_left (by linarith : 0 < F (k+1) c * (35-x)) (by linarith)
      exact intermediate_value_Ioo' hc.2.le (cont (k+1)).continuousOn ⟨v,b⟩
  obtain ⟨z,hz',ez⟩ := w
  exact ⟨z,⟨hc.1.trans hz'.1,hz'.2⟩,ez,trivial⟩

lemma atMost : ¬many 0 5 0 := by
  intro h
  have s1 : F 1 35 < 0 := by
    simpa using (signs 1 35 1 (by decide) (by decide)).2 (by decide +kernel)
  have s2 : F 2 35 < 0 := by
    simpa using (signs 2 35 1 (by decide) (by decide)).2 (by decide +kernel)
  have s3 : 0 < F 3 35 := by
    simpa using (signs 3 35 1 (by decide) (by decide)).1 (by decide +kernel)
  have s4 : 0 < F 4 35 := by
    simpa using (signs 4 35 1 (by decide) (by decide)).1 (by decide +kernel)
  have s5 : F 5 35 < 0 := by
    simpa using (signs 5 35 1 (by decide) (by decide)).2 (by decide +kernel)
  have s6 : F 6 35 < 0 := by
    simpa using (signs 6 35 1 (by decide) (by decide)).2 (by decide +kernel)
  have s7 : F 7 35 < 0 := by
    simpa using (signs 7 35 1 (by decide) (by decide)).2 (by decide +kernel)
  have a := keep (dropOne h) (.inr ⟨s1,s2⟩)
  have b := keep (dropOne a) (.inl ⟨s3,s4⟩)
  have c := keep (dropOne b) (.inr ⟨s5,s6⟩)
  have d := keep c (.inr ⟨s6,s7⟩)
  obtain ⟨x,hx,hz,_⟩ := dropOne d
  exact (positive 8 (by decide) (by decide) x hx).ne' hz

def B (x : ℝ) := ∑' n : ℕ, (-x)^n / (n.factorial : ℝ)^2
lemma equal : B = F 0 := by
  funext x
  simp [B,F,term,sq]

def first (a b c d : ℝ) : Prop :=
  0 < a ∧ a < b ∧ b < c ∧ c < d ∧ B a = 0 ∧ B b = 0 ∧ B c = 0 ∧ B d = 0 ∧
    ∀ x < d, B x = 0 → x = a ∨ x = b ∨ x = c

lemma ordered {a b c d : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hd : d < 35) (za : F 0 a = 0) (zb : F 0 b = 0)
    (zc : F 0 c = 0) (zd : F 0 d = 0) : first a b c d := by
  unfold first
  rw [equal]
  refine ⟨ha,hab,hbc,hcd,za,zb,zc,zd,?_⟩
  intro x hx hz
  have xp : 0 < x := by
    by_contra! q
    have h : 0 < F 0 x := by
      apply (summ 0 x).tsum_pos (i := 0)
      · intro n
        have := neg_nonneg.mpr q
        unfold term
        positivity
      · simp [term]
    exact h.ne hz.symm
  have a35 := hab.trans (hbc.trans (hcd.trans hd))
  have b35 := hbc.trans (hcd.trans hd)
  have c35 := hcd.trans hd
  have x35 := hx.trans hd
  rcases lt_trichotomy x a with h|h|h
  · exact (atMost ⟨x,⟨xp,x35⟩,hz,a,⟨h,a35⟩,za,b,⟨hab,b35⟩,zb,c,⟨hbc,c35⟩,zc,d,⟨hcd,hd⟩,zd,trivial⟩).elim
  · exact .inl h
  rcases lt_trichotomy x b with i|i|i
  · exact (atMost ⟨a,⟨ha,a35⟩,za,x,⟨h,x35⟩,hz,b,⟨i,b35⟩,zb,c,⟨hbc,c35⟩,zc,d,⟨hcd,hd⟩,zd,trivial⟩).elim
  · exact .inr (.inl i)
  rcases lt_trichotomy x c with j|j|j
  · exact (atMost ⟨a,⟨ha,a35⟩,za,b,⟨hab,b35⟩,zb,x,⟨i,x35⟩,hz,c,⟨j,c35⟩,zc,d,⟨hcd,hd⟩,zd,trivial⟩).elim
  · exact .inr (.inr j)
  exact (atMost ⟨a,⟨ha,a35⟩,za,b,⟨hab,b35⟩,zb,c,⟨hbc,c35⟩,zc,x,⟨j,x35⟩,hz,d,⟨hx,hd⟩,zd,trivial⟩).elim

lemma estimates : ∃ a b c d, first a b c d ∧
    |a-1.446| < 0.005 ∧ |b-7.618| < 0.005 ∧ |c-18.72| < 0.005 ∧ |d-34.76| < 0.005 ∧
    |1/a-0.692| < 0.0005 ∧ |1/b-0.131| < 0.0005 ∧
    |1/c-0.053| < 0.0005 ∧ |1/d-0.029| < 0.0005 ∧ 0.18 < a/b ∧ a/b < 0.20 := by
  obtain ⟨a,⟨al,au⟩,za⟩ := intermediate_value_Ioo' (f := F 0)
    (a := (14457:ℕ) / (10000:ℝ)) (b := (14459:ℕ) / (10000:ℝ)) (by norm_num)
    (cont 0).continuousOn
    (show (0:ℝ) ∈ Ioo (F 0 ((14459:ℕ) / (10000:ℝ))) (F 0 ((14457:ℕ) / (10000:ℝ))) from
      ⟨(signs 0 14459 10000 (by decide) (by decide)).2 (by decide +kernel),
       (signs 0 14457 10000 (by decide) (by decide)).1 (by decide +kernel)⟩)
  obtain ⟨b,⟨bl,bu⟩,zb⟩ := intermediate_value_Ioo (f := F 0)
    (a := (7617:ℕ) / (1000:ℝ)) (b := (7619:ℕ) / (1000:ℝ)) (by norm_num)
    (cont 0).continuousOn
    (show (0:ℝ) ∈ Ioo (F 0 ((7617:ℕ) / (1000:ℝ))) (F 0 ((7619:ℕ) / (1000:ℝ))) from
      ⟨(signs 0 7617 1000 (by decide) (by decide)).2 (by decide +kernel),
       (signs 0 7619 1000 (by decide) (by decide)).1 (by decide +kernel)⟩)
  obtain ⟨c,⟨cl,cu⟩,zc⟩ := intermediate_value_Ioo' (f := F 0)
    (a := (18720:ℕ) / (1000:ℝ)) (b := (18723:ℕ) / (1000:ℝ)) (by norm_num)
    (cont 0).continuousOn
    (show (0:ℝ) ∈ Ioo (F 0 ((18723:ℕ) / (1000:ℝ))) (F 0 ((18720:ℕ) / (1000:ℝ))) from
      ⟨(signs 0 18723 1000 (by decide) (by decide)).2 (by decide +kernel),
       (signs 0 18720 1000 (by decide) (by decide)).1 (by decide +kernel)⟩)
  obtain ⟨d,⟨dl,du⟩,zd⟩ := intermediate_value_Ioo (f := F 0)
    (a := (34759:ℕ) / (1000:ℝ)) (b := (34761:ℕ) / (1000:ℝ)) (by norm_num)
    (cont 0).continuousOn
    (show (0:ℝ) ∈ Ioo (F 0 ((34759:ℕ) / (1000:ℝ))) (F 0 ((34761:ℕ) / (1000:ℝ))) from
      ⟨(signs 0 34759 1000 (by decide) (by decide)).2 (by decide +kernel),
       (signs 0 34761 1000 (by decide) (by decide)).1 (by decide +kernel)⟩)

  norm_num at al au bl bu cl cu dl du
  refine ⟨a,b,c,d,ordered (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    za zb zc zd, ?_⟩
  have ha : 0 < a := by linarith
  have hb : 0 < b := by linarith
  have hc : 0 < c := by linarith
  have hd : 0 < d := by linarith
  simp only [abs_lt]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
  all_goals field_simp
  all_goals linarith

theorem certificate : ∃ a b c d, first a b c d ∧
    |a-1.446| < 0.005 ∧ |b-7.618| < 0.005 ∧ |c-18.72| < 0.005 ∧ |d-34.76| < 0.005 ∧
    |1/a-0.692| < 0.0005 ∧ |1/b-0.131| < 0.0005 ∧
    |1/c-0.053| < 0.0005 ∧ |1/d-0.029| < 0.0005 := by
  obtain ⟨a,b,c,d,h,u,v,w,z,i,j,k,l,_⟩ := estimates
  exact ⟨a,b,c,d,h,u,v,w,z,i,j,k,l⟩

theorem ratioAndIntegrals :
    (∃ a b c d, first a b c d ∧ 0.18 < a/b ∧ a/b < 0.20) ∧
    (type_of% Integrals.certificate) := by
  obtain ⟨a,b,c,d,h,_,_,_,_,_,_,_,_,q⟩ := estimates
  exact ⟨⟨a,b,c,d,h,q⟩,Integrals.certificate⟩
end
end Arche.Lessons.Astra.ClaimsDevAnaEndsSingularHangingChain1.Zeros

