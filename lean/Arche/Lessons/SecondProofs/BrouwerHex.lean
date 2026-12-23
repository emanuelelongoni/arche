import Arche.Lessons.SecondProofs.Board
import Arche.Lessons.SecondProofs.Hex
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UnitInterval
noncomputable section
namespace Arche.Lessons.SecondProofs.BrouwerHex
open Set Board Hex Hex.Colour

/-- The square `Q = [0,1]²`. Its distance is the maximum of the distances of the coordinates. -/
abbrev Q := unitInterval × unitInterval

/-- Moving and scaling `[-1,1]` to `[0,1]`. -/
def scale : J ≃ₜ unitInterval where
  toFun t := ⟨((t : ℝ) + 1) / 2, by have := t.2.1; have := t.2.2; constructor <;> linarith⟩
  invFun t := ⟨2 * (t : ℝ) - 1, by have := t.2.1; have := t.2.2; constructor <;> linarith⟩
  left_inv t := by ext; simp only; ring
  right_inv t := by ext; simp only; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Step 1. It is enough to find fixed points in the square. -/
lemma step1 (H : ∀ f : Q → Q, Continuous f → ∃ q, f q = q) (f : Disc → Disc)
    (hf : Continuous f) : ∃ x, f x = x :=
  transfer (stretch.trans (scale.prodCongr scale)) H f hf

/-- The point `z_c` that belongs to the cell `c`. -/
def point (n : ℕ) (c : Pt) : Q :=
  (projIcc 0 1 zero_le_one (((c.1 : ℝ) - 1) / ((n : ℝ) - 1)),
   projIcc 0 1 zero_le_one (((c.2 : ℝ) - 1) / ((n : ℝ) - 1)))

lemma coordinate {n : ℕ} (hn : 2 ≤ n) {i : ℤ} (h : 1 ≤ i ∧ i ≤ n) :
    ((projIcc 0 1 zero_le_one (((i : ℝ) - 1) / ((n : ℝ) - 1)) : unitInterval) : ℝ) =
      ((i : ℝ) - 1) / ((n : ℝ) - 1) := by
  have h1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (1 : ℝ) ≤ i := by exact_mod_cast h.1
  have h3 : (i : ℝ) ≤ n := by exact_mod_cast h.2
  rw [projIcc_of_mem zero_le_one
    ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩]

lemma point_eq {n : ℕ} (hn : 2 ≤ n) {c : Pt} (hc : c ∈ Hex.Board n) :
    ((point n c).1 : ℝ) = ((c.1 : ℝ) - 1) / ((n : ℝ) - 1) ∧
    ((point n c).2 : ℝ) = ((c.2 : ℝ) - 1) / ((n : ℝ) - 1) :=
  ⟨coordinate hn hc.1, coordinate hn hc.2⟩

/-- Neighbouring cells have points at a distance of at most `1/(n-1)`. -/
lemma near {n : ℕ} (hn : 2 ≤ n) {c c' : Pt} (hc : c ∈ Hex.Board n) (hc' : c' ∈ Hex.Board n)
    (h : Adj c c') : dist (point n c) (point n c') ≤ 1 / ((n : ℝ) - 1) := by
  have h1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have key : ∀ i j : ℤ, |i - j| ≤ 1 →
      |((i : ℝ) - 1) / ((n : ℝ) - 1) - ((j : ℝ) - 1) / ((n : ℝ) - 1)| ≤ 1 / ((n : ℝ) - 1) := by
    intro i j hij
    rw [← sub_div, abs_div, abs_of_pos (show (0 : ℝ) < n - 1 by linarith)]
    apply div_le_div_of_nonneg_right _ (by linarith)
    rw [sub_sub_sub_cancel_right]
    exact_mod_cast hij
  rw [Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
    (point_eq hn hc).1, (point_eq hn hc).2, (point_eq hn hc').1, (point_eq hn hc').2]
  rw [adj_iff] at h
  have a : |c.1 - c'.1| ≤ 1 := abs_le.mpr (by omega)
  have b : |c.2 - c'.2| ≤ 1 := abs_le.mpr (by omega)
  exact max_le (key c.1 c'.1 a) (key c.2 c'.2 b)

/-- Step 2. A colouring of a fine board. -/
lemma step2 {f : Q → Q} (cf : Continuous f) (no : ∀ q, f q ≠ q) :
    ∃ (ε : ℝ) (n : ℕ) (c : Pt → Colour), 0 < ε ∧ 2 ≤ n ∧
      (∀ p ∈ Hex.Board n, c p = red →
        ε ≤ |((f (point n p)).1 : ℝ) - ((point n p).1 : ℝ)|) ∧
      (∀ p ∈ Hex.Board n, c p = blue →
        ε ≤ |((f (point n p)).2 : ℝ) - ((point n p).2 : ℝ)|) ∧
      (∀ p ∈ Hex.Board n, ∀ q ∈ Hex.Board n, Adj p q →
        dist (point n p) (point n q) < ε ∧ dist (f (point n p)) (f (point n q)) < ε) := by
  classical
  -- The smallest value of the motion.
  have motion : Continuous fun q : Q => dist (f q) q := cf.dist continuous_id
  obtain ⟨q₀, -, hq₀⟩ := (isCompact_univ : IsCompact (univ : Set Q)).exists_isMinOn
    ⟨(0, 0), mem_univ _⟩ motion.continuousOn
  let ε := dist (f q₀) q₀
  have hε : 0 < ε := dist_pos.mpr (no q₀)
  have least : ∀ q, ε ≤ dist (f q) q := fun q => hq₀ (mem_univ q)
  -- Uniform continuity.
  obtain ⟨δ', hδ', unif⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous cf) ε hε
  let δ := min δ' ε
  have hδ : 0 < δ := lt_min hδ' hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  refine ⟨ε, k + 2, fun p => if ε ≤ |((f (point (k + 2) p)).1 : ℝ) - ((point (k + 2) p).1 : ℝ)|
    then red else blue, hε, by omega, ?_, ?_, ?_⟩
  · intro p _ h
    by_contra no
    simp [no] at h
  · intro p _ h
    have h1 : ¬ ε ≤ |((f (point (k + 2) p)).1 : ℝ) - ((point (k + 2) p).1 : ℝ)| := by
      intro h1
      simp [h1] at h
    have := least (point (k + 2) p)
    rw [Prod.dist_eq, le_max_iff, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq,
      Real.dist_eq] at this
    exact this.resolve_left h1
  · intro p hp q hq h
    have d : dist (point (k + 2) p) (point (k + 2) q) < δ := by
      refine (near (by omega) hp hq h).trans_lt ?_
      convert hk using 2
      push_cast; ring
    exact ⟨d.trans_le (min_le_right _ _), unif (d.trans_le (min_le_left _ _))⟩

/-- A sequence of numbers of absolute value at least `ε` that begins with a number `≥ 0` and
ends with one `≤ 0` has a step of at least `2ε`. -/
lemma change {ε : ℝ} (hε : 0 < ε) (u : ℕ → ℝ) (m : ℕ) (big : ∀ i ≤ m, ε ≤ |u i|)
    (h0 : 0 ≤ u 0) (h1 : u m ≤ 0) : ∃ i < m, ε ≤ u i ∧ u (i + 1) ≤ -ε := by
  by_contra! H
  have pos : ∀ i ≤ m, ε ≤ u i := by
    intro i
    induction i with
    | zero => intro h; simpa [abs_of_nonneg h0] using big 0 h
    | succ i ih =>
      intro h
      have a := H i (by omega) (ih (by omega))
      rcases le_abs.mp (big (i + 1) h) with b | b
      · exact b
      · linarith
  linarith [pos m le_rfl]

/-- Step 3. On the board of Step 2 nobody wins. Here for one of the two coordinates. -/
lemma step3 {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) {c : Pt → Colour} {k : Colour}
    {side : Pt → ℤ} {f : Q → Q} {x : Q → unitInterval}
    (near : ∀ p q, |(x p : ℝ) - x q| ≤ dist p q)
    (val : ∀ p ∈ Hex.Board n, (x (point n p) : ℝ) = ((side p : ℝ) - 1) / ((n : ℝ) - 1))
    (move : ∀ p ∈ Hex.Board n, c p = k → ε ≤ |(x (f (point n p)) : ℝ) - x (point n p)|)
    (close : ∀ p ∈ Hex.Board n, ∀ q ∈ Hex.Board n, Adj p q →
      dist (point n p) (point n q) < ε ∧ dist (f (point n p)) (f (point n q)) < ε) :
    ¬ Connects n c k side := by
  rintro ⟨m, s, hs, adj, first, last⟩
  have n1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨i, hi, a, b⟩ := change hε
    (fun i => (x (f (point n (s i))) : ℝ) - x (point n (s i))) m
    (fun i hi => move _ (hs i hi).1 (hs i hi).2)
    (by
      simp only [val _ (hs 0 (Nat.zero_le m)).1, first]
      simpa using (x (f (point n (s 0)))).2.1)
    (by
      simp only [val _ (hs m le_rfl).1, last]
      rw [Int.cast_natCast, div_self (by linarith)]
      linarith [(x (f (point n (s m)))).2.2])
  obtain ⟨d1, d2⟩ := close _ (hs i hi.le).1 _ (hs (i + 1) hi).1 (adj i hi)
  have e1 := abs_lt.mp ((near _ _).trans_lt d1)
  have e2 := abs_lt.mp ((near _ _).trans_lt d2)
  linarith [e1.1, e2.2]

/-- top.loops.brouwer.proof-by-hex. Every continuous map of the closed unit disc to itself has a
fixed point. -/
theorem brouwer (f : Disc → Disc) (hf : Continuous f) : ∃ x, f x = x := by
  -- Step 4.
  refine step1 (fun f cf => ?_) f hf
  by_contra! no
  obtain ⟨ε, n, c, hε, hn, hr, hb, close⟩ := step2 cf no
  rcases hex n (by omega) c with h | h
  · refine step3 hn hε (x := Prod.fst) (fun p q => ?_) (fun p hp => (point_eq hn hp).1) hr close h
    rw [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq]; exact le_max_left _ _
  · refine step3 hn hε (x := Prod.snd) (fun p q => ?_) (fun p hp => (point_eq hn hp).2) hb close h
    rw [Prod.dist_eq, Subtype.dist_eq (p.2), Real.dist_eq]; exact le_max_right _ _

end Arche.Lessons.SecondProofs.BrouwerHex
