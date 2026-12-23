import Mathlib
import Arche.Lessons.Percolation.Number
import Arche.Lessons.Percolation.Junctions

/-! At most one infinite cluster in the grid `ℤ^d` (Burton and Keane). Step 1 is in
`Invariant` and `Number`, step 2 in `Number`, step 4 in `TreeLeaves` and `Junctions`. -/

noncomputable section
open MeasureTheory unitInterval Set Filter Topology
open scoped Classical
namespace Arche.Lessons.Percolation.Uniqueness
open Arche.Lessons.Percolation.Number
open Arche.Lessons.Percolation.Shared Arche.Lessons.Percolation.Symmetry
open Arche.Lessons.Percolation.Lattice Arche.Lessons.Percolation.Cut
open Arche.Lessons.Percolation.Junctions Arche.Lessons.Percolation.FalseMany

variable {d : ℕ} {p : I}

/-! ### Step 3: junctions are frequent -/

/-- Step 3. If `N ≥ 3` has a positive probability, some box is a junction with a positive
probability. -/
lemma junction_pos (h0 : 0 < p) (h1 : p < 1)
    (h : law (lattice d).edgeSet p {ω | AtLeast univ 3 ω} ≠ 0) :
    ∃ r : ℕ, law (lattice d).edgeSet p {ω | Junction (box r 0) ω} ≠ 0 := by
  obtain ⟨r, hr⟩ := exists_large (A := univ) (by rwa [inter_univ])
  rw [inter_univ] at hr
  refine ⟨r, fun z => hr (modify h0 h1 (inner_finite (box_finite r 0)) (fun _ => true) z ?_)⟩
  rintro ω ⟨s, card, i, n⟩
  change Junction _ (opened (box r 0) ω)
  set S : Set (Point d) := box r 0
  have sub : ∀ e : (lattice d).edgeSet, e ∈ inner S → e ∈ touch S := fun e he => by
    obtain ⟨⟨u, v⟩, a⟩ := e
    exact ⟨u, Sym2.mem_mk_left _ _, he u (Sym2.mem_mk_left _ _)⟩
  have same : cut S (opened S ω) = cut S ω := cut_congr fun e he => opened_out ω (mt (sub e) he)
  -- each of the three clusters has an infinite part outside of `S` that is joined to `S`
  have arm : ∀ v ∈ s, ∃ a, Joined S (opened S ω) a ∧ (openGraph ω).Reachable v a := by
    intro v hv
    obtain ⟨x, hx, t, ht, o, m, inf⟩ :=
      exists_arm (box_finite r 0) Lattice.neighbours_finite (i v hv).1 (i v hv).2
    refine ⟨t, ⟨ht, ⟨x, hx, o.1, (opened_out ω fun e => ht (e t (Sym2.mem_mk_right _ _))).trans o.2⟩,
      by rwa [same]⟩, m⟩
  have diff : ∀ v ∈ s, ∀ w ∈ s, v ≠ w → ∀ a b, (openGraph ω).Reachable v a →
      (openGraph ω).Reachable w b → ¬ (openGraph (cut S (opened S ω))).Reachable a b := by
    intro v hv w hw ne a b ha hb c
    rw [same] at c
    exact n v hv w hw ne ((ha.trans (c.mono (openGraph_mono (cut_le S ω)))).trans hb.symm)
  obtain ⟨u, v, w, uv, uw, vw, rfl⟩ := Finset.card_eq_three.mp card
  obtain ⟨a, ja, ra⟩ := arm u (by simp)
  obtain ⟨b, jb, rb⟩ := arm v (by simp)
  obtain ⟨c, jc, rc⟩ := arm w (by simp)
  exact ⟨fun e he => opened_in ω he, a, b, c, ⟨ja, jb, jc⟩,
    diff u (by simp) v (by simp) uv a b ra rb, diff u (by simp) w (by simp) uw a c ra rc,
    diff v (by simp) w (by simp) vw b c rb rc⟩

/-! ### Step 5: volume and border -/

/-- The centres of `(2L + 1) ^ d` disjoint boxes of the radius `r`. -/
def centre (r L : ℕ) (j : Fin d → Fin (2 * L + 1)) : Point d := fun i => (2 * r + 1) * ((j i : ℤ) - L)

lemma centre_disjoint {r L : ℕ} {i j : Fin d → Fin (2 * L + 1)} (h : i ≠ j) :
    Disjoint (box r (centre r L i)) (box r (centre r L j)) := by
  refine Set.disjoint_left.mpr fun v hi hj => h (funext fun k => Fin.ext ?_)
  have h1 := abs_le.mp (hi k)
  have h2 := abs_le.mp (hj k)
  simp only [centre] at h1 h2
  have e : (i k : ℤ) = j k := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with l | l <;> nlinarith
  exact_mod_cast e

lemma centre_subset {r L : ℕ} (j : Fin d → Fin (2 * L + 1)) :
    box r (centre r L j) ⊆ box (((2 * r + 1) * L + r + 1 : ℕ) - 1 : ℤ) 0 := by
  intro v hv k
  have h1 := abs_le.mp (hv k)
  have h2 := (j k).2
  simp only [centre] at h1
  simp only [Pi.zero_apply, sub_zero, abs_le]
  push_cast
  constructor <;> nlinarith

/-- Step 5. Junctions cannot have a positive probability. -/
lemma no_junctions (hd : 0 < d) (r : ℕ) :
    law (lattice d).edgeSet p {ω | Junction (box r 0) ω} = 0 := by
  set μ := law (lattice d).edgeSet p
  set c := μ.real {ω | Junction (box r 0) ω}
  have same : ∀ z : Point d, μ.real {ω | Junction (box r z) ω} = c := fun z => by
    have := law_pull (shift z) p (measurableSet_junction (box (r : ℤ) (0 : Point d)))
    refine (congrArg ENNReal.toReal (Eq.trans (congrArg _ ?_) this))
    ext ω
    exact (junction_pull (shift z) (fun v => by simpa using shift_mem (r := (r : ℤ)) 0 z v) ω).symm
  -- the expected number of junctions among the boxes
  have bound : ∀ L : ℕ, (2 * L + 1 : ℝ) * c ≤ 2 * d * (2 * r + 3) ^ (d - 1) := by
    intro L
    let R := (2 * r + 1) * L + r + 1
    let A : (Fin d → Fin (2 * L + 1)) → Set ((lattice d).edgeSet → Bool) :=
      fun j => {ω | Junction (box r (centre r L j)) ω}
    have mA : ∀ j, MeasurableSet (A j) := fun j => measurableSet_junction _
    have point : ∀ ω, ∑ j, (A j).indicator (fun _ => (1 : ℝ)) ω ≤ (Lattice.border d R).card := fun ω => by
      have : ∑ j, (A j).indicator (fun _ => (1 : ℝ)) ω =
          ((Finset.univ.filter fun j => ω ∈ A j).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun j _ => by by_cases h : ω ∈ A j <;> simp [h]
      rw [this]
      exact_mod_cast card_junctions (Int.natCast_nonneg r) (centre r L) (fun i j => centre_disjoint)
        centre_subset _ fun j hj => (Finset.mem_filter.mp hj).2
    have int : ∀ j, Integrable ((A j).indicator fun _ => (1 : ℝ)) μ := fun j =>
      (integrable_const _).indicator (mA j)
    have mean := integral_mono (μ := μ) (integrable_finsetSum _ fun j _ => int j)
      (integrable_const _) point
    rw [integral_finsetSum _ fun j _ => int j, integral_const, probReal_univ, one_smul] at mean
    have each : ∀ j, ∫ ω, (A j).indicator (fun _ => (1 : ℝ)) ω ∂μ = c := fun j => by
      rw [integral_indicator_const _ (mA j), smul_eq_mul, mul_one]; exact same _
    simp only [each, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul] at mean
    have b : ((Lattice.border d R).card : ℝ) ≤ 2 * d * ((2 * r + 3) * (2 * L + 1)) ^ (d - 1) := by
      have h1 := card_border d R
      have h2 : (2 * R + 1) ^ (d - 1) ≤ ((2 * r + 3) * (2 * L + 1)) ^ (d - 1) :=
        Nat.pow_le_pow_left (by simp only [R]; nlinarith) _
      exact_mod_cast h1.trans (Nat.mul_le_mul_left _ h2)
    have m := mean.trans b
    obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
    rw [Nat.add_sub_cancel] at m ⊢
    have q : (0 : ℝ) < (2 * L + 1) ^ n := by positivity
    refine le_of_mul_le_mul_right ?_ q
    push_cast at m ⊢
    calc (2 * (L : ℝ) + 1) * c * (2 * L + 1) ^ n = (2 * L + 1) ^ (n + 1) * c := by ring
      _ ≤ _ := m
      _ = _ := by rw [mul_pow]; ring
  have zero : c = 0 := by
    by_contra ne
    have pos : 0 < c := lt_of_le_of_ne measureReal_nonneg (Ne.symm ne)
    obtain ⟨L, hL⟩ := exists_nat_gt (2 * d * (2 * r + 3) ^ (d - 1) / c : ℝ)
    rw [div_lt_iff₀ pos] at hL
    have := bound L
    nlinarith
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp zero

/-! ### The theorem -/

/-- For `p = 0` all clusters are finite. -/
lemma at_zero : ∀ᵐ ω ∂law (lattice d).edgeSet 0, (infiniteClusters ω).Subsingleton := by
  have all : ∀ᵐ ω ∂law (lattice d).edgeSet 0, ∀ e, ω e = false := by
    refine ae_all_iff.mpr fun e => ?_
    have := law_open (p := 0) ({e} : Finset (lattice d).edgeSet)
    simp only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one, Icc.coe_zero,
      ENNReal.ofReal_zero] at this
    simpa [ae_iff] using this
  filter_upwards [all] with ω h
  rintro _ ⟨i, v, rfl⟩
  refine absurd ((Set.finite_singleton v).subset fun w hw => ?_) i
  rcases (SimpleGraph.reachable_iff_reflTransGen _ _).mp hw |>.cases_head with h' | ⟨x, a, -⟩
  · exact h'.symm
  · exact absurd ((h _).symm.trans a.2) Bool.false_ne_true

/-- For `p = 1` there is only one cluster, since the grid is connected. -/
lemma at_one : ∀ᵐ ω ∂law (lattice d).edgeSet 1, (infiniteClusters ω).Subsingleton := by
  have all : ∀ᵐ ω ∂law (lattice d).edgeSet 1, ∀ e, ω e = true := by
    refine ae_all_iff.mpr fun e => ?_
    have := law_closed (p := 1) ({e} : Finset (lattice d).edgeSet)
    simp only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one, Icc.coe_one,
      sub_self, ENNReal.ofReal_zero] at this
    simpa [ae_iff] using this
  filter_upwards [all] with ω h
  rintro _ ⟨-, v, rfl⟩ _ ⟨-, w, rfl⟩
  have le : lattice d ≤ openGraph ω := fun u v a => ⟨a, h _⟩
  exact cluster_eq (((connected d).preconnected v w).mono le)

/-- prob.percolation.uniqueness.proof. -/
theorem uniqueness (hd : 1 ≤ d) (p : I) :
    ∀ᵐ ω ∂law (lattice d).edgeSet p, (infiniteClusters ω).Subsingleton := by
  rcases eq_or_lt_of_le (show 0 ≤ p from p.2.1) with rfl | h0
  · exact at_zero
  rcases eq_or_lt_of_le (show p ≤ 1 from p.2.2) with rfl | h1
  · exact at_one
  suffices h : law (lattice d).edgeSet p {ω | AtLeast univ 2 ω} = 0 by
    have : ∀ᵐ ω ∂law (lattice d).edgeSet p, ¬ AtLeast univ 2 ω := by simpa [ae_iff] using h
    exact this.mono fun ω => subsingleton_of_not
  by_contra n
  have two := (constant hd 2).resolve_left n
  -- `N` is almost surely infinite, since it is not a finite number `k ≥ 2`
  have inf : ∀ k ≥ 2, law (lattice d).edgeSet p {ω | AtLeast univ k ω} = 1 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact two
    | succ k _ ih => exact (constant hd (k + 1)).resolve_left fun z => not_finite h0 h1 two ih z
  obtain ⟨r, hr⟩ := junction_pos h0 h1 (by rw [inf 3 (by norm_num)]; exact one_ne_zero)
  exact hr (no_junctions hd r)

end Arche.Lessons.Percolation.Uniqueness
