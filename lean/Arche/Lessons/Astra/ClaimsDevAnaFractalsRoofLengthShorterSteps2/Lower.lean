import Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Upper
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! A separated grid of points on the graph for 1/2 ≤ r < 1. In alternating
columns choose heights between the lower endpoint and the midpoint. This
gives a lower bound for arbitrary covers by sets of small diameter. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Lower

open Set Metric Filter Topology
open scoped ENNReal NNReal
open Arche.Lessons.Fractals.Box
open Shared Upper

variable {r : ℝ} (hr : 1/2 ≤ r) (hs : r < 1)

def bottom (r : ℝ) (n j : ℕ) := min (roof r (node n j)) (roof r (node n (j+1)))

include hr hs in
lemma heights (n j : ℕ) {y : ℝ} (h : bottom r n j ≤ y) (hy : y ≤ bottom r n j + r^n/2) :
    ∃ x ∈ Icc (node n j) (node n (j+1)), roof r x = y := by
  have h0 : 0 ≤ r := by linarith
  have t := node_lt n j
  have m := mid_node n j
  have top : y ≤ roof r (node (n+1) (2*j+1)) := by
    rw [middle h0 hs]
    unfold bottom at hy
    linarith [min_le_left (roof r (node n j)) (roof r (node n (j+1))),
      min_le_right (roof r (node n j)) (roof r (node n (j+1)))]
  have l : node n j ≤ node (n+1) (2*j+1) := by linarith
  have u : node (n+1) (2*j+1) ≤ node n (j+1) := by linarith
  have c := Shared.continuous h0 hs
  rcases min_le_iff.mp h with low | low
  · obtain ⟨x, ⟨a,b⟩, e⟩ := intermediate_value_Icc l c.continuousOn ⟨low,top⟩
    exact ⟨x, ⟨a, b.trans u⟩, e⟩
  · obtain ⟨x, ⟨a,b⟩, e⟩ := intermediate_value_Icc' u c.continuousOn ⟨low,top⟩
    exact ⟨x, ⟨l.trans a, b⟩, e⟩

def gap (q : ℕ) : ℝ := 1 / (4 * 2^q)
lemma gap_pos (q : ℕ) : 0 < gap q := by unfold gap; positivity

include hr in
lemma vertical (q : ℕ) : (2*r)^q * gap q ≤ r^(q+1)/2 := by
  have hp : 0 < r := by linarith
  rw [pow_succ, mul_pow]
  calc
    _ = r^q * (1/2) / 2 := by unfold gap; field_simp; norm_num
    _ ≤ _ := by gcongr

abbrev Grid (r : ℝ) (q : ℕ) := Fin (2^q) × Fin (⌊(2*r)^q⌋₊+1)

include hr hs
lemma sample (q : ℕ) (u : Grid r q) :
    ∃ p ∈ graph (roof r), 4*(u.1.val:ℝ)*gap q ≤ p 0 ∧
      p 0 ≤ (4*(u.1.val:ℝ)+2)*gap q ∧
      p 1 = bottom r (q+1) (2*u.1.val) + u.2.val*gap q := by
  have gv := gap_pos q
  have hp : 0 < r := by linarith
  have h : (u.2.val:ℝ) ≤ (2*r)^q :=
    le_trans (Nat.cast_le.mpr (Nat.le_of_lt_succ u.2.isLt)) (Nat.floor_le (by positivity))
  let b := bottom r (q+1) (2*u.1.val)
  obtain ⟨x, ⟨l, a⟩, e⟩ := heights hr hs (q+1) (2*u.1.val)
    (y := b + u.2.val*gap q) (le_add_of_nonneg_right (by positivity))
    (add_le_add_right ((mul_le_mul_of_nonneg_right h gv.le).trans (vertical hr q)) _)
  have eq : (2:ℝ)^(q+1) = 2^q * 2 := pow_succ _ _
  have lo : 4*(u.1.val:ℝ)*gap q ≤ x := by
    refine le_trans (le_of_eq ?_) l
    simp only [gap, node, Nat.cast_mul, Nat.cast_ofNat, eq]
    field_simp
  have hi : x ≤ (4*(u.1.val:ℝ)+2)*gap q := by
    refine a.trans_eq ?_
    simp only [gap, node, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, eq]
    field_simp
    ring
  have endpt : x ≤ 1 := by
    have e1 : (u.1.val:ℝ) + 1 ≤ 2^q := by exact_mod_cast u.1.isLt
    refine hi.trans ?_
    rw [gap, mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  exact ⟨!₂[x, roof r x], ⟨x, ⟨(by positivity : 0 ≤ 4*(u.1.val:ℝ)*gap q).trans lo,
    endpt⟩, rfl⟩, lo, hi, e⟩

/-- No cover element can contain two of the sampled points. -/
lemma separated (q : ℕ) {δ : ℝ} (hd : 0 < δ) (hg : δ < gap q) :
    (4*r)^q ≤ (N δ (graph (roof r)) : ℝ) := by
  obtain ⟨U, cov, diam⟩ := covers_N
    (covers_of_bounded (compact (Shared.continuous (by linarith : 0 ≤ r) hs)).isBounded hd)
  choose p hm hl hu hv using sample hr hs q
  choose k hk using (fun i => mem_iUnion.mp (cov (hm i)))
  have diff {u v : Grid r q} (e : k u = k v) (j : Fin 2) : p u j - p v j < gap q := by
    have mem : p u ∈ U (k v) := e ▸ hk u
    have h := (edist_le_ediam_of_mem mem (hk v)).trans (diam _)
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff hd.le] at h
    have c := (PiLp.dist_apply_le (p u) (p v) j).trans h
    rw [Real.dist_eq] at c
    exact (le_abs_self _).trans_lt (c.trans_lt hg)
  have col {u v : Grid r q} (e : k u = k v) : u.1 ≤ v.1 := by
    by_contra! h
    have inc : (v.1.val:ℝ) + 1 ≤ u.1.val := by exact_mod_cast h
    have sep := mul_le_mul_of_nonneg_right inc (gap_pos q).le
    linarith [hl u, hu v, diff e 0, gap_pos q]
  have level {u v : Grid r q} (e : k u = k v) : u.2 ≤ v.2 := by
    by_contra! h
    have inc : (v.2.val:ℝ) + 1 ≤ u.2.val := by exact_mod_cast h
    have sep := mul_le_mul_of_nonneg_right inc (gap_pos q).le
    have b := diff e 1
    rw [hv, hv, le_antisymm (col e) (col e.symm)] at b
    linarith
  have inj : Function.Injective k := fun _ _ e =>
    Prod.ext (le_antisymm (col e) (col e.symm)) (le_antisymm (level e) (level e.symm))
  have count := Fintype.card_le_of_injective k inj
  simp only [Grid, Fintype.card_prod, Fintype.card_fin] at count
  calc
    _ = (2:ℝ)^q * (2*r)^q := by rw [← mul_pow]; congr 1; ring
    _ ≤ (2:ℝ)^q * (⌊(2*r)^q⌋₊ + 1) :=
      mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le (by positivity)
    _ ≤ _ := by exact_mod_cast count

omit hr hs in
lemma scale {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/8) :
    ∃ q, δ < gap q ∧ (1:ℝ)/(16 * 2^q) < δ := by
  obtain ⟨q, a, b⟩ := exists_nat_pow_near_of_lt_one
    (show 0 < 8 * δ by positivity) (by linarith)
    (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  rw [pow_succ, div_pow, one_pow, div_mul_div_comm, div_lt_iff₀ (by positivity)] at a
  rw [div_pow, one_pow, le_div_iff₀ (by positivity)] at b
  refine ⟨q, ?_, ?_⟩
  · rw [gap, lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    linarith

omit hs in
lemma logBound : -1 ≤ Real.logb 2 r := by
  have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (by norm_num : (0:ℝ) < 1/2) hr
  have eq : Real.logb 2 (1/2) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb, div_self (Real.log_pos (by norm_num)).ne']
  exact eq ▸ h

theorem lower : ((2 + Real.logb 2 r : ℝ) : EReal) ≤ lowerBox (graph (roof r)) := by
  let a := 2 + Real.logb 2 r
  have ha : 0 < a := by unfold a; linarith [logBound hr]
  have hp : 0 < r := by linarith
  rw [← (correction a (-a*Real.log 16)).liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/8))] with δ hd hu
  have d : 0 < δ := hd
  have h : δ < 1/8 := hu
  have hlog : 0 < - Real.log δ := neg_pos.mpr (Real.log_neg d (by linarith))
  obtain ⟨q, hq, hδ⟩ := scale d h
  have l := Real.log_le_log (by positivity : 0 < 1 / (16 * (2:ℝ)^q)) hδ.le
  rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at l
  have k := Real.log_le_log (by positivity) (separated hr hs q d hq)
  rw [Real.log_pow] at k
  have eq : Real.log (4*r) = a * Real.log 2 := by
    rw [Real.log_mul (by norm_num) hp.ne']
    have b := Real.log_pow (2:ℝ) 2
    norm_num at b
    unfold a
    rw [Real.logb, add_mul, div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne', b]
  rw [eq] at k
  apply EReal.coe_le_coe_iff.mpr
  rw [le_div_iff₀ hlog, add_mul, div_mul_cancel₀ _ hlog.ne']
  linarith only [mul_le_mul_of_nonneg_left l ha.le, k]

end Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Lower
