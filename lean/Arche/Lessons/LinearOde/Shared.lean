import Arche.Lessons.Contractions.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

/-!
Two ways to put solutions of `x' = F(t, x)` together: solutions on `[0, 0], [0, 1], [0, 2], …` that
continue each other give one on `[0, ∞)`, and two on half lines give one on the whole line. And a
solution of a linear equation that is zero at one time is zero, by the inequality of Grönwall.
-/

open Set Filter Topology
namespace Arche.Lessons.LinearOde.Shared

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Solutions on `[0, n]` for all `n` that continue each other are one solution on `[0, ∞)`. -/
theorem half_line {F : ℝ → E → E} {z : ℕ → ℝ → E}
    (hz : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) n, HasDerivWithinAt (z n) (F t (z n t)) (Icc 0 n) t)
    (agree : ∀ m n : ℕ, m ≤ n → ∀ t ∈ Icc (0 : ℝ) m, z n t = z m t) :
    ∃ x : ℝ → E, (∀ n : ℕ, EqOn x (z n) (Icc 0 n)) ∧
      ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (F t (x t)) (Ici 0) t := by
  have eq : ∀ n : ℕ, EqOn (fun t => z ⌈t⌉₊ t) (z n) (Icc 0 n) := fun n t ht =>
    (agree _ n (Nat.ceil_le.mpr ht.2) t ⟨ht.1, Nat.le_ceil t⟩).symm
  refine ⟨fun t => z ⌈t⌉₊ t, eq, fun t ht => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt t
  have mem : t ∈ Icc (0 : ℝ) n := ⟨ht, hn.le⟩
  have d := (hz n t mem).congr (eq n) (eq n mem)
  rw [← eq n mem] at d
  refine d.mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hn)] with r h h'
  exact ⟨h, le_of_lt h'⟩

/-- A solution on `[0, ∞)` and one of the reversed equation on `[0, ∞)` with the same start give a
solution on the whole line. -/
theorem whole_line {F : ℝ → E → E} {z y : ℝ → E}
    (hz : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt z (F t (z t)) (Ici 0) t)
    (hy : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y (-F (-t) (y t)) (Ici 0) t) (e : y 0 = z 0) :
    ∃ x : ℝ → E, x 0 = z 0 ∧ ∀ t, HasDerivAt x (F t (x t)) t := by
  let x : ℝ → E := fun t => if 0 ≤ t then z t else y (-t)
  have right : ∀ t, 0 ≤ t → x t = z t := fun t ht => ite_eq_left ht
  have left : ∀ t, t ≤ 0 → x t = y (-t) := by
    intro t ht
    rcases ht.eq_or_lt with rfl | ht
    · rw [right 0 le_rfl, neg_zero, e]
    · exact ite_eq_right (not_le.mpr ht)
  have dr : ∀ t, 0 ≤ t → HasDerivWithinAt x (F t (x t)) (Ici 0) t := fun t ht => by
    rw [right t ht]
    exact (hz t ht).congr right (right t ht)
  have dl : ∀ t, t ≤ 0 → HasDerivWithinAt x (F t (x t)) (Iic 0) t := fun t ht => by
    have h := HasDerivWithinAt.scomp (g₁ := y) (h := fun s : ℝ => -s) t (hy (-t) (neg_nonneg.mpr ht))
      (hasDerivAt_neg t).hasDerivWithinAt (fun s hs => mem_Ici.mpr (neg_nonneg.mpr (mem_Iic.mp hs)))
    rw [neg_smul, one_smul, neg_neg, neg_neg] at h
    rw [left t ht]
    exact h.congr left (left t ht)
  refine ⟨x, right 0 le_rfl, fun t => ?_⟩
  rcases lt_trichotomy t 0 with h | rfl | h
  · exact (dl t h.le).hasDerivAt (Iic_mem_nhds h)
  · have := (dl 0 le_rfl).union (dr 0 le_rfl)
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · exact (dr t h.le).hasDerivAt (Ici_mem_nhds h)

variable [CompleteSpace E]

private lemma vanish_after {a : ℝ → E →L[ℝ] E} (ha : Continuous a) {u : ℝ → E}
    (hu : ∀ t, HasDerivAt u (a t (u t)) t) {s t : ℝ} (h0 : u s = 0) (st : s ≤ t) : u t = 0 := by
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc s t) ha.continuousOn
  have g := Contractions.Gronwall.dependence (D := univ) (F := fun p : ℝ × E => a p.1 p.2) (L := L)
    ((ha.comp continuous_fst).clm_apply continuous_snd).continuousOn
    (fun r hr p _ q _ => by
      rw [← map_sub]
      exact ((a r).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hL r hr) (norm_nonneg _)))
    (x := u) (y := fun _ => 0) (mapsTo_univ _ _) (mapsTo_univ _ _)
    (fun r _ => (hu r).hasDerivWithinAt)
    (fun r _ => by simpa using hasDerivWithinAt_const r (Icc s t) (0 : E)) ⟨st, le_rfl⟩
  rw [h0, sub_zero, sub_zero, norm_zero, zero_mul] at g
  exact norm_le_zero_iff.mp g

/-- A solution of the linear equation `u' = a(t) u` that is zero at one time is zero always, by
ana.contract.gronwall, before that time as well as after it. -/
theorem vanish {a : ℝ → E →L[ℝ] E} (ha : Continuous a) {u : ℝ → E}
    (hu : ∀ t, HasDerivAt u (a t (u t)) t) {s : ℝ} (h0 : u s = 0) (t : ℝ) : u t = 0 := by
  rcases le_total s t with h | h
  · exact vanish_after ha hu h0 h
  · have r := vanish_after (a := fun r => -a (-r)) (u := fun r => u (-r)) (s := -s) (t := -t)
      (ha.comp continuous_neg).neg (fun r => by
        have := (hu (-r)).scomp r (hasDerivAt_neg r)
        rw [neg_smul, one_smul] at this
        exact this) (by rwa [neg_neg]) (neg_le_neg h)
    rwa [neg_neg] at r

end Arche.Lessons.LinearOde.Shared
