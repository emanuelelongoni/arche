import Mathlib

namespace Arche.Lessons.Inequalities.MeansExchange

def Good (l : List ℝ) (s : ℝ) :=
  l.prod ≤ s^l.length ∧ (l.prod = s^l.length ↔ ∀ x ∈ l, x=s)

private lemma fixed {l : List ℝ} {s : ℝ} (h : ∀ x ∈ l, x=s) :
    l.prod = s^l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    rw [List.prod_cons, h.1, ih h.2, List.length_cons, pow_succ, mul_comm]

private lemma side (l : List ℝ) (s : ℝ) :
    ((∀ x ∈ l, s ≤ x) → l.length*s ≤ l.sum ∧
      (l.sum = l.length*s → ∀ x ∈ l, x=s)) ∧
    ((∀ x ∈ l, x ≤ s) → l.sum ≤ l.length*s ∧
      (l.sum = l.length*s → ∀ x ∈ l, x=s)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.mem_cons, forall_eq_or_imp, List.length_cons, Nat.cast_add, Nat.cast_one,
      List.sum_cons]
    constructor
    · rintro ⟨p,q⟩
      obtain ⟨b,e⟩ := ih.1 q
      exact ⟨by linarith, fun h => ⟨by linarith, e (by linarith)⟩⟩
    · rintro ⟨p,q⟩
      obtain ⟨b,e⟩ := ih.2 q
      exact ⟨by linarith, fun h => ⟨by linarith, e (by linarith)⟩⟩

private lemma improve {a b s : ℝ} (ha : 0 ≤ a) (lo : a < s) (hi : s < b) :
    0 ≤ a+b-s ∧ s+(a+b-s)=a+b ∧ a*b < s*(a+b-s) := by
  have gap : s*(a+b-s)-a*b = (s-a)*(b-s) := by ring
  exact ⟨by linarith, by ring, by linarith [mul_pos (sub_pos.mpr lo) (sub_pos.mpr hi)]⟩

-- With n active entries the recursion uses at most n-1 replacements.
private lemma exchange (n : ℕ) (l : List ℝ) (len : l.length=n) (s : ℝ)
    (nn : ∀ x ∈ l, 0 ≤ x) (avg : l.sum = l.length*s) : Good l s := by
  induction n generalizing l with
  | zero =>
    have := List.length_eq_zero_iff.mp len
    subst l; simp [Good]
  | succ n ih =>
    by_cases all : ∀ x ∈ l, x=s
    · exact ⟨(fixed all).le, fun _ => all, fixed⟩
    obtain ⟨a,ma,lo⟩ : ∃ a ∈ l, a < s := by
      by_contra! h
      exact all (((side l s).1 h).2 avg)
    obtain ⟨b,mb,hi⟩ : ∃ b ∈ l, s < b := by
      by_contra! h
      exact all (((side l s).2 h).2 avg)
    have pa := List.perm_cons_erase ma
    have mb' : b ∈ l.erase a := (List.mem_cons.mp (pa.mem_iff.mp mb)).resolve_left
      (ne_of_gt (lo.trans hi))
    let r := (l.erase a).erase b
    have perm : l.Perm (a :: b :: r) := pa.trans ((List.perm_cons_erase mb').cons a)
    have ps : 0 < s := (nn a ma).trans_lt lo
    obtain ⟨pc,add,inc⟩ := improve (nn a ma) lo hi
    have nr : ∀ x ∈ r, 0 ≤ x := fun x m =>
      nn x (perm.mem_iff.mpr (by simp [m]))
    let tail := (a+b-s) :: r
    have size : l.length = tail.length+1 := perm.length_eq
    have balance : tail.sum = tail.length*s := by
      rw [perm.sum_eq, size, Nat.cast_add, Nat.cast_one, List.sum_cons, List.sum_cons] at avg
      change a+b-s+r.sum = _
      linarith
    have recH := ih tail (by omega) (by simp [tail, pc]; exact nr) balance
    have step : l.prod ≤ s*tail.prod := by
      rw [perm.prod_eq, List.prod_cons, List.prod_cons, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right inc.le (List.prod_nonneg nr)).trans_eq (mul_assoc _ _ _)
    have last : l.prod < s^l.length := by
      rw [size, pow_succ']
      rcases recH.1.eq_or_lt with e|lt
      · have rest : ∀ x ∈ r, x=s := fun x m => recH.2.mp e x (List.mem_cons_of_mem _ m)
        have strict := mul_lt_mul_of_pos_right inc (show 0 < r.prod by
          rw [fixed rest]; positivity)
        rw [← e, perm.prod_eq, List.prod_cons, List.prod_cons, ← mul_assoc]
        exact strict.trans_eq (mul_assoc _ _ _)
      · exact step.trans_lt (mul_lt_mul_of_pos_left lt ps)
    exact ⟨last.le, iff_of_false last.ne all⟩

private def AtLength (m : ℕ) := ∀ l : List ℝ, l.length=m → ∀ s : ℝ,
  (∀ x ∈ l, 0 ≤ x) → l.sum = l.length*s → Good l s

private lemma double {m : ℕ} (hm : 0 < m) (ih : AtLength m) : AtLength (m+m) := by
  intro l len s nn avg
  let u := l.take m
  let v := l.drop m
  have split : u ++ v = l := List.take_append_drop _ _
  have lu : u.length = m := by simp [u, len]
  have lv : v.length = m := by simp [v, len]
  rw [← split] at nn avg ⊢
  simp only [List.mem_append] at nn
  have nu : ∀ x ∈ u, 0 ≤ x := fun x h => nn x (Or.inl h)
  have nv : ∀ x ∈ v, 0 ≤ x := fun x h => nn x (Or.inr h)
  let a := u.sum/m
  let b := v.sum/m
  have pm : (0:ℝ) < m := by exact_mod_cast hm
  have A : 0 ≤ a := div_nonneg (List.sum_nonneg nu) pm.le
  have B : 0 ≤ b := div_nonneg (List.sum_nonneg nv) pm.le
  have ua : u.sum = m*a := by unfold a; field_simp
  have vb : v.sum = m*b := by unfold b; field_simp
  have U := ih u lu a nu (by rw [lu, ua])
  have V := ih v lv b nv (by rw [lv, vb])
  rw [List.sum_append, List.length_append, lu, lv, Nat.cast_add, ua, vb] at avg
  have mean : s = (a+b)/2 := mul_left_cancel₀ pm.ne' (by linarith)
  have ps : 0 ≤ s := by rw [mean]; positivity
  have two : s^2-a*b = ((a-b)/2)^2 := by rw [mean]; ring
  have ab : a*b ≤ s^2 := by linarith [sq_nonneg ((a-b)/2)]
  unfold Good at U V ⊢
  rw [lu] at U
  rw [lv] at V
  refine ⟨?_, ?_, fixed⟩
  · rw [List.prod_append, List.length_append, lu, lv, ← two_mul, pow_mul]
    exact (mul_le_mul U.1 V.1 (List.prod_nonneg nv) (pow_nonneg A _)).trans
      (by rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg A B) ab _)
  intro eq
  rcases ps.eq_or_lt with z|p
  · apply ((side (u++v) s).1 (fun x h => by rw [← z]; exact nn x (List.mem_append.mp h))).2
    rwa [List.sum_append, List.length_append, lu, lv, Nat.cast_add, ua, vb]
  rw [List.prod_append, List.length_append, lu, lv, ← two_mul, pow_mul] at eq
  have same : a*b = s^2 := by
    apply (pow_left_inj₀ (mul_nonneg A B) (sq_nonneg s) hm.ne').mp
    apply le_antisymm (pow_le_pow_left₀ (mul_nonneg A B) ab _)
    rw [← eq, mul_pow]
    exact mul_le_mul U.1 V.1 (List.prod_nonneg nv) (pow_nonneg A _)
  have diff : (a-b)/2 = 0 := sq_eq_zero_iff.mp (by linarith)
  have ea : a=s := by linarith
  have eb : b=s := by linarith
  rw [ea] at U
  rw [eb] at V
  rw [← pow_mul, two_mul, pow_add] at eq
  have eu : u.prod = s^m := U.1.eq_of_not_lt fun lt =>
    eq.not_lt ((mul_le_mul_of_nonneg_left V.1 (List.prod_nonneg nu)).trans_lt
      (mul_lt_mul_of_pos_right lt (pow_pos p _)))
  have ev : v.prod = s^m := mul_left_cancel₀ (pow_pos p m).ne' (by rwa [eu] at eq)
  intro x h
  exact (List.mem_append.mp h).elim (U.2.mp eu x) (V.2.mp ev x)

private lemma powers (k : ℕ) : AtLength (2^k) := by
  induction k with
  | zero =>
    intro l len s _ avg
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (by simpa using len)
    simp at avg
    simp [Good, avg]
  | succ k ih =>
    rw [pow_succ, mul_two]
    exact double (by positivity) ih

private lemma pad (l : List ℝ) (s : ℝ) (nn : ∀ x ∈ l, 0 ≤ x)
    (avg : l.sum = l.length*s) (ps : 0 ≤ s) : Good l s := by
  rcases ps.eq_or_lt with z|p
  · have all := ((side l s).1 (by rwa [← z])).2 avg
    exact ⟨(fixed all).le, fun _ => all, fixed⟩
  let k := l.length
  let d := 2^k-l.length
  let r := List.replicate d s
  have len : (l++r).length = 2^k := by
    rw [List.length_append, List.length_replicate]
    exact Nat.add_sub_of_le (Nat.lt_two_pow_self (n := k)).le
  have ext := powers k (l++r) len s (by
    intro x h
    rcases List.mem_append.mp h with h|h
    · exact nn x h
    · rw [(List.mem_replicate.mp h).2]; exact p.le) (by
      simp [r, avg, add_mul])
  unfold Good at ext
  rw [List.prod_append, List.prod_replicate, List.length_append, List.length_replicate, pow_add] at ext
  exact ⟨le_of_mul_le_mul_right ext.1 (pow_pos p d), fun e x h =>
    ext.2.mp (by rw [e]) x (List.mem_append.mpr (Or.inl h)), fixed⟩

def Result (l : List ℝ) :=
  let s := l.sum/l.length
  let g := l.prod ^ ((l.length : ℝ)⁻¹)
  g ≤ s ∧ (g=s ↔ ∀ x ∈ l, x=s)

private lemma roots (l : List ℝ) (hn : 0 < l.length) (nn : ∀ x ∈ l, 0 ≤ x)
    (proof : ∀ s : ℝ, l.sum = l.length*s → 0 ≤ s → Good l s) : Result l := by
  have p : (0:ℝ) < l.length := by exact_mod_cast hn
  have pos := div_nonneg (List.sum_nonneg nn) p.le
  have h := proof (l.sum/l.length) (by field_simp) pos
  have pp := List.prod_nonneg nn
  unfold Result
  dsimp only
  rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg pp _) pos hn.ne',
    ← pow_left_inj₀ (Real.rpow_nonneg pp _) pos hn.ne', Real.rpow_inv_natCast_pow pp hn.ne']
  exact h

/-- ana.ineq.amgm.proof-doubling-and-stepping-back -/
theorem doubling (l : List ℝ) (hn : 0 < l.length) (nn : ∀ x ∈ l, 0 ≤ x) :
    Result l := roots l hn nn fun s => pad l s nn

/-- ana.ineq.amgm.proof-replacing-two-numbers -/
theorem replacing (l : List ℝ) (hn : 0 < l.length) (nn : ∀ x ∈ l, 0 ≤ x) :
    Result l := roots l hn nn fun s avg _ => exchange _ l rfl s nn avg

end Arche.Lessons.Inequalities.MeansExchange
