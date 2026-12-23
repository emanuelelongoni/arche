import Mathlib
import Arche.Lessons.RealLine.Bounds

namespace Arche.Lessons.RealLine.Sequences
open Filter Set Topology Bounds

/-- ana.line.monotone.proof — approach the supremum, then negate. -/
theorem monotoneLimits (x : ℕ → ℝ) :
    (Monotone x → BddAbove (range x) → Tendsto x atTop (𝓝 (sSup (range x)))) ∧
    (Antitone x → BddBelow (range x) → Tendsto x atTop (𝓝 (sInf (range x)))) := by
  have inc (y : ℕ → ℝ) (m : Monotone y) (b : BddAbove (range y)) :
      Tendsto y atTop (𝓝 (sSup (range y))) := by
    have hs := isLUB_csSup (range_nonempty y) b
    apply Metric.tendsto_atTop.2
    intro e he
    obtain ⟨_,⟨N,rfl⟩,lo,_⟩ := hs.exists_between (sub_lt_self _ he)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [m hn, hs.1 (mem_range_self n)]
  refine ⟨inc x, ?_⟩
  intro m b
  have hi := isGLB_csInf (range_nonempty x) b
  let y := fun n => -x n
  have lub : IsLUB (range y) (-sInf (range x)) := by
    constructor
    · rintro _ ⟨n,rfl⟩
      exact neg_le_neg (hi.1 (mem_range_self n))
    · intro a ha
      apply neg_le.2
      apply hi.2
      rintro _ ⟨n,rfl⟩
      exact neg_le.1 (ha (mem_range_self n))
  have lim := inc y (fun _ _ h => neg_le_neg (m h)) ⟨_,lub.1⟩
  rw [(isLUB_csSup (range_nonempty y) ⟨_,lub.1⟩).unique lub] at lim
  simpa [y, Function.comp_def] using lim.neg

/-- ana.line.nested.proof — compare endpoints at the larger index. -/
theorem nested (a b : ℕ → ℝ) (ne : ∀ n, a n ≤ b n)
    (nest : ∀ n, Icc (a (n+1)) (b (n+1)) ⊆ Icc (a n) (b n)) :
    ∃ s, (∀ n, s ∈ Icc (a n) (b n)) ∧
      (Tendsto (fun n => b n - a n) atTop (𝓝 0) →
        ∀ t, (∀ n, t ∈ Icc (a n) (b n)) → t = s) := by
  have ma : Monotone a := monotone_nat_of_le_succ fun n =>
    (nest n (left_mem_Icc.mpr (ne _))).1
  have mb : Antitone b := antitone_nat_of_succ_le fun n =>
    (nest n (right_mem_Icc.mpr (ne _))).2
  have ub (n : ℕ) : b n ∈ upperBounds (range a) := by
    rintro _ ⟨m,rfl⟩
    exact (ma (le_max_left m n)).trans ((ne _).trans (mb (le_max_right m n)))
  have hs := isLUB_csSup (range_nonempty a) ⟨_,ub 0⟩
  have allI (n : ℕ) : sSup (range a) ∈ Icc (a n) (b n) :=
    ⟨hs.1 (mem_range_self n), hs.2 (ub n)⟩
  refine ⟨_,allI,?_⟩
  intro h t ht
  have bound (n : ℕ) : |t - sSup (range a)| ≤ b n - a n := by
    rw [abs_le]
    constructor <;> linarith [(allI n).1,(allI n).2,(ht n).1,(ht n).2]
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto h (Eventually.of_forall bound)))

/-- ana.line.false-nested-open.witness — reciprocal intervals and closed rays. -/
theorem openGap :
    (∀ n : ℕ, 1 ≤ n → (0 : ℝ) < 1 / (n : ℝ) ∧
      Ioo (0 : ℝ) (1 / ((n+1 : ℕ) : ℝ)) ⊆ Ioo 0 (1 / (n : ℝ))) ∧
    (¬ ∃ x : ℝ, ∀ n : ℕ, 1 ≤ n → x ∈ Ioo 0 (1 / (n : ℝ))) ∧
    (∀ n : ℕ, 1 ≤ n → (0 : ℝ) ∈ Icc 0 (1 / (n : ℝ))) ∧
    (¬ ∃ x : ℝ, ∀ n : ℕ, 1 ≤ n → x ∈ Ici (n : ℝ)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro n hn
    have p : (0 : ℝ) < n := by exact_mod_cast hn
    exact ⟨by positivity, fun _ h => ⟨h.1,h.2.trans
      (one_div_lt_one_div_of_lt p (by push_cast; linarith))⟩⟩
  · rintro ⟨x,h⟩
    obtain ⟨n,hn,lt⟩ := arch.2 x (h 1 le_rfl).1
    exact lt.asymm (h n hn).2
  · exact fun _ _ => ⟨le_rfl,by positivity⟩
  · rintro ⟨x,h⟩
    obtain ⟨n,hn⟩ := arch.1 x
    have le : ((n+1 : ℕ) : ℝ) ≤ x := h (n+1) (by omega)
    push_cast at le
    linarith

noncomputable def radical : ℕ → ℝ
  | 0 => Real.sqrt 2
  | n+1 => Real.sqrt (2 + radical n)

def grow : ℕ → ℝ
  | 0 => 1
  | n+1 => 2 * grow n + 1

/-- ana.line.eg-nested-root — both recurrences, indexed from zero. -/
theorem exampleLimits :
    (∀ n, 0 ≤ radical n ∧ radical n < 2) ∧ StrictMono radical ∧
    Tendsto radical atTop (𝓝 2) ∧
    (∀ s, Tendsto grow atTop (𝓝 s) → s = -1) ∧
    (∀ n, 0 < grow n) ∧ (∀ b : ℝ, ∃ n, b < grow n) ∧
    ¬ ∃ s, Tendsto grow atTop (𝓝 s) := by
  have bounds (n : ℕ) : 0 ≤ radical n ∧ radical n < 2 := by
    induction n with
    | zero => norm_num [radical, Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]
    | succ n ih =>
      rw [radical]
      exact ⟨Real.sqrt_nonneg _, (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).2 (by linarith [ih.2])⟩
  have eq (n : ℕ) : radical (n+1)^2 = 2 + radical n := by
    rw [radical, Real.sq_sqrt (by linarith [(bounds n).1] : 0 ≤ 2 + radical n)]
  have m : StrictMono radical := by
    apply strictMono_nat_of_lt_succ
    intro n
    obtain ⟨l,u⟩ := bounds n
    have diff : 0 < (2-radical n)*(1+radical n) := mul_pos (by linarith) (by linarith)
    nlinarith [eq n,(bounds (n+1)).1]
  have ub : (2 : ℝ) ∈ upperBounds (range radical) := by
    rintro _ ⟨n,rfl⟩
    exact (bounds n).2.le
  let s := sSup (range radical)
  have lim : Tendsto radical atTop (𝓝 s) := (monotoneLimits _).1 m.monotone ⟨_,ub⟩
  have hs := isLUB_csSup (range_nonempty radical) ⟨_,ub⟩
  have loc : radical 0 ≤ s ∧ s ≤ 2 := ⟨hs.1 (mem_range_self 0),hs.2 ub⟩
  have left : Tendsto (fun n => radical (n+1)^2) atTop (𝓝 (s^2)) :=
    (lim.comp (tendsto_add_atTop_nat 1)).pow 2
  simp only [eq] at left
  have poly : s^2 = 2+s := tendsto_nhds_unique left (tendsto_const_nhds.add lim)
  have val : s = 2 := by nlinarith [loc.1, (bounds 0).1]
  have forced (t : ℝ) (h : Tendsto grow atTop (𝓝 t)) : t = -1 := by
    have shift : Tendsto (fun n => 2*grow n+1) atTop (𝓝 t) :=
      h.comp (tendsto_add_atTop_nat 1)
    have e : t = 2*t+1 := tendsto_nhds_unique shift
      ((tendsto_const_nhds.mul h).add tendsto_const_nhds)
    linarith
  have size (n : ℕ) : (n : ℝ) < grow n := by
    induction n with
    | zero => norm_num [grow]
    | succ n ih => rw [grow]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  have pos (n : ℕ) := lt_of_le_of_lt (Nat.cast_nonneg n) (size n)
  refine ⟨bounds,m,val ▸ lim,forced,pos,?_,?_⟩
  · intro b
    obtain ⟨n,hn⟩ := arch.1 b
    exact ⟨n,hn.trans (size n)⟩
  · rintro ⟨t,h⟩
    have nonneg : 0 ≤ t := ge_of_tendsto h (Eventually.of_forall fun n => (pos n).le)
    linarith [forced t h]

end Arche.Lessons.RealLine.Sequences
