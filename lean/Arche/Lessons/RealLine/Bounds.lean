import Mathlib

namespace Arche.Lessons.RealLine.Bounds
open Set

/-- ana.line.archimedean.proof — a ceiling and its translate. -/
theorem arch :
    (∀ x : ℝ, ∃ n : ℕ, x < n) ∧
    ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 1 ≤ n ∧ 1 / (n : ℝ) < ε := by
  have large (x : ℝ) : ∃ n : ℕ, x < n := by
    by_contra! h
    let S := range (fun n : ℕ => (n : ℝ))
    have hs : IsLUB S (sSup S) :=
      isLUB_csSup (range_nonempty _) ⟨x, by rintro _ ⟨n,rfl⟩; exact h n⟩
    obtain ⟨_, ⟨n,rfl⟩, hn, _⟩ := hs.exists_between (sub_lt_self _ zero_lt_one)
    have hu := hs.1 (mem_range_self (f := fun i : ℕ => (i : ℝ)) (n+1))
    push_cast at hu
    linarith
  refine ⟨large, ?_⟩
  intro ε he
  obtain ⟨n, hn⟩ := large (1/ε)
  have hp : (0 : ℝ) < n := lt_trans (by positivity) hn
  exact ⟨n, by exact_mod_cast hp, (one_div_lt hp he).2 hn⟩

lemma mark {x y : ℝ} (h : x < y) : ∃ r : ℚ, x < r ∧ (r : ℝ) < y := by
  obtain ⟨n, hn, gap⟩ := arch.2 (y-x) (by linarith)
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨l, hl⟩ := arch.1 (-(n*x))
  obtain ⟨u, hu⟩ := arch.1 (n*x)
  have ex : ∃ k : ℕ, n*x < (k : ℝ) - l := ⟨u+l, by push_cast; linarith⟩
  let k := Nat.find ex
  have above : n*x < (k : ℝ) - l := Nat.find_spec ex
  have below : (k : ℝ) - l - 1 ≤ n*x := by
    have hk : k ≠ 0 := by intro e; rw [e, Nat.cast_zero] at above; linarith
    have prev : ¬ n*x < ((k-1 : ℕ) : ℝ) - l := Nat.find_min ex (show k-1 < k by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at prev
    linarith
  refine ⟨((k : ℚ)-l)/n, ?_⟩
  push_cast
  constructor
  · exact (lt_div_iff₀ hp).2 (by linarith)
  · have g := (div_lt_iff₀ hp).1 gap
    exact (div_lt_iff₀ hp).2 (by linarith)

/-- ana.line.dense.proof — first mark and irrational translate. -/
theorem dense {x y : ℝ} (h : x < y) :
    (∃ r : ℚ, x < r ∧ (r : ℝ) < y) ∧ ∃ t : ℝ, Irrational t ∧ x < t ∧ t < y := by
  refine ⟨mark h, ?_⟩
  obtain ⟨r, hr, hy⟩ := mark (sub_lt_sub_right h (Real.sqrt 2))
  exact ⟨r + Real.sqrt 2, irrational_sqrt_two.ratCast_add r, by linarith, by linarith⟩

/-- ana.line.square-root.proof — perturb the supremum in both directions. -/
theorem root (a : ℝ) (ha : 0 ≤ a) : ∃! s : ℝ, 0 ≤ s ∧ s^2 = a := by
  let S := {x : ℝ | 0 ≤ x ∧ x^2 ≤ a}
  have hz : (0 : ℝ) ∈ S := ⟨le_rfl, by simpa⟩
  have hb : BddAbove S := by
    refine ⟨a+1, ?_⟩
    rintro x ⟨_, hx⟩
    by_contra! h
    nlinarith
  let s := sSup S
  have hs : IsLUB S s := isLUB_csSup ⟨0,hz⟩ hb
  have sp := hs.1 hz
  have lower : a ≤ s^2 := by
    by_contra! h
    let d := min 1 ((a-s^2)/(2*s+1))
    have pos : 0 < d := lt_min one_pos (div_pos (by linarith) (by linarith))
    have small : d ≤ 1 := min_le_left _ _
    have bound : d*(2*s+1) ≤ a-s^2 := (le_div_iff₀ (by linarith : 0 < 2*s+1)).1
      (min_le_right _ _)
    have est : (s+d)^2 ≤ s^2+d*(2*s+1) := by nlinarith
    exact (not_lt_of_ge (hs.1 (show s+d ∈ S from ⟨by linarith, by linarith⟩))) (by linarith)
  have upper : s^2 ≤ a := by
    by_contra! h
    have p : 0 < s := by nlinarith
    let d := (s^2-a)/(2*s)
    have dp : 0 < d := div_pos (by linarith) (by linarith)
    have de : d*(2*s) = s^2-a := div_mul_cancel₀ _ (by positivity)
    have small : d ≤ s/2 := (div_le_iff₀ (by positivity : 0 < 2*s)).2 (by nlinarith)
    have big : a < (s-d)^2 := by nlinarith [sq_pos_of_pos dp]
    have ub : s-d ∈ upperBounds S := by
      rintro x ⟨_, hx⟩
      by_contra! bad
      nlinarith
    linarith [hs.2 ub]
  refine ⟨s, ⟨sp, le_antisymm upper lower⟩, ?_⟩
  rintro t ⟨ht, eq⟩
  rcases lt_trichotomy t s with h|h|h
  · nlinarith
  · exact h
  · nlinarith

/-- x.ana.line.monotone-map.solution — the supremum of post-fixed points. -/
theorem fixed (f : ℝ → ℝ) (hf : MapsTo f (Icc 0 1) (Icc 0 1))
    (hm : MonotoneOn f (Icc 0 1)) : ∃ s ∈ Icc (0 : ℝ) 1, f s = s := by
  let S := {x ∈ Icc (0 : ℝ) 1 | x ≤ f x}
  have z : (0 : ℝ) ∈ S := ⟨left_mem_Icc.mpr zero_le_one, (hf (left_mem_Icc.mpr zero_le_one)).1⟩
  have u : (1 : ℝ) ∈ upperBounds S := fun _ h => h.1.2
  let s := sSup S
  have hs : IsLUB S s := isLUB_csSup ⟨0,z⟩ ⟨1,u⟩
  have i : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1 z, hs.2 u⟩
  have le : s ≤ f s := hs.2 fun _ h => h.2.trans (hm h.1 i (hs.1 h))
  have mem : f s ∈ S := ⟨hf i, hm i (hf i) le⟩
  exact ⟨s,i,le_antisymm (hs.1 mem) le⟩

def cut := {x : ℚ | 0 ≤ x ∧ x^2 < 2}

/-- ana.line.false-rational-supremum.witness — improve each rational bound. -/
theorem gap : 1 ∈ cut ∧ 2 ∈ upperBounds cut ∧ (¬ ∃ r, IsLUB cut r) ∧
    IsLUB ((fun q : ℚ => (q : ℝ)) '' cut) (Real.sqrt 2) := by
  have one : 1 ∈ cut := by norm_num [cut]
  have two : (2 : ℚ) ∈ upperBounds cut := by
    rintro x ⟨_, hx⟩
    nlinarith
  have sq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have p := Real.sqrt_nonneg 2
  refine ⟨one,two,?_,?_⟩
  · rintro ⟨r, hr⟩
    have low := hr.1 one
    have ne : r^2 ≠ 2 := by
      intro eq
      have e : (r : ℝ)^2 = 2 := by exact_mod_cast eq
      have l : (1 : ℝ) ≤ r := by exact_mod_cast low
      exact irrational_sqrt_two ⟨r, by nlinarith⟩
    let t := (2*r+2)/(r+2)
    have d : 0 < r+2 := by linarith
    have diff : t-r = (2-r^2)/(r+2) := by unfold t; field_simp; ring
    have diff2 : t^2-2 = 2*(r^2-2)/(r+2)^2 := by unfold t; field_simp; ring
    have tp : 0 < t := div_pos (by linarith) d
    have gt : 2 < r^2 := by
      rcases ne.lt_or_gt with h|h
      · have larger : 0 < t-r := diff.symm ▸ div_pos (by linarith) d
        have smaller : t^2-2 < 0 := by
          rw [diff2]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)
        linarith [hr.1 (show t ∈ cut from ⟨tp.le, by linarith⟩)]
      exact h
    have smaller : t-r < 0 := by rw [diff]; exact div_neg_of_neg_of_pos (by linarith) d
    have big : 0 < t^2-2 := by rw [diff2]; exact div_pos (by linarith) (by positivity)
    have ub : t ∈ upperBounds cut := by
      rintro x ⟨_, hx⟩
      by_contra! h
      nlinarith
    linarith [hr.2 ub]
  · constructor
    · rintro _ ⟨q, ⟨_, hq⟩, rfl⟩
      have h : (q : ℝ)^2 < 2 := by exact_mod_cast hq
      nlinarith
    · intro b hb
      have l : (1 : ℝ) ≤ b := by simpa using hb (mem_image_of_mem _ one)
      by_contra! h
      obtain ⟨q,hq,hu⟩ := mark h
      have mem : q ∈ cut := by
        constructor
        · exact_mod_cast (show (0 : ℝ) ≤ q by linarith)
        · exact_mod_cast (show (q : ℝ)^2 < 2 by nlinarith)
      exact hq.not_ge (hb (mem_image_of_mem _ mem))

end Arche.Lessons.RealLine.Bounds
