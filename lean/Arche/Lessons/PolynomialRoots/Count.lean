import Mathlib
open Polynomial
namespace Arche.Lessons.PolynomialRoots.Count
noncomputable section
open Filter Topology

def bit (x : ℝ) := decide (0 < x)
def gap (a b : Bool) : ℕ := if a = b then 0 else 1
def nextSign (a : Bool) (x : ℝ) := if x = 0 then a else bit x

-- Read downwards from the leading term. A zero retains the previous sign.
def scan : ℕ → ℝ[X] → Bool × ℕ
  | 0, f => (bit (f.coeff 0), 0)
  | n+1, f =>
    let s := scan n f.divX
    let t := nextSign s.1 (f.coeff 0)
    (t, s.2 + gap s.1 t)

def V (f : ℝ[X]) := (scan f.natDegree f).2

lemma lastBit (n : ℕ) (f : ℝ[X]) (h : f.coeff 0 ≠ 0) :
    (scan n f).1 = bit (f.coeff 0) := by
  cases n <;> simp [scan, nextSign, h]

lemma parity (n : ℕ) (f : ℝ[X]) :
    (scan n f).2 % 2 = gap (bit (f.coeff n)) (scan n f).1 := by
  induction n generalizing f with
  | zero => simp [scan, gap]
  | succ n ih =>
    have e := ih f.divX
    rw [coeff_divX] at e
    simp only [scan]
    rw [Nat.add_mod, e]
    generalize bit (f.coeff (n+1)) = a
    generalize (scan n f.divX).1 = b
    generalize nextSign b (f.coeff 0) = d
    cases a <;> cases b <;> cases d <;> decide

lemma opposite {x c : ℝ} (hc : 0 < c) (hx : x ≠ 0) :
    bit (-c*x) ≠ bit x := by
  rcases lt_or_gt_of_ne hx with h | h
  · simp [bit, h.not_gt, mul_neg_of_pos_of_neg hc h]
  simp [bit, h, hc.le]

-- A change at coefficient x forces the shifted coefficient to take its sign.
lemma forced (a : Bool) (x y c : ℝ) (hc : 0 < c) (hy : y ≠ 0 → a = bit y)
    (change : a ≠ nextSign a x) : x-c*y ≠ 0 ∧ bit (x-c*y) = nextSign a x := by
  by_cases hx : x = 0
  · simp [nextSign, hx] at change
  simp only [nextSign, ite_eq_right hx] at change ⊢
  by_cases zy : y = 0
  · simp [zy, hx]
  rw [hy zy] at change
  rcases lt_or_gt_of_ne hx with u | u <;> rcases lt_or_gt_of_ne zy with v | v
  · simp [bit, u.not_gt, v.not_gt] at change
  · have l := sub_neg.mpr (u.trans (mul_pos hc v))
    simp [bit, l.ne, u.not_gt, l.not_gt]
  · have l := sub_pos.mpr ((mul_neg_of_pos_of_neg hc v).trans u)
    simp [bit, l.ne', u, l]
  simp [bit, u, v] at change

lemma distance (a b d e : Bool) (h : a ≠ d → e = d) :
    gap a d + gap d e ≤ gap a b + gap b e := by
  revert h
  cases a <;> cases b <;> cases d <;> cases e <;> decide

lemma shifted (n : ℕ) (f q : ℝ[X]) (c : ℝ) (hc : 0 < c)
    (lead : f.coeff n ≠ 0) (top : f.coeff (n+1) = 0)
    (rel : ∀ i, q.coeff i = f.coeff i - c*f.coeff (i+1)) :
    (scan n f).2 + gap (scan n f).1 (scan n q).1 ≤ (scan n q).2 ∧
    (f.coeff 0 = 0 → (scan n f).1 ≠ (scan n q).1) := by
  induction n generalizing f q with
  | zero => simp [scan, rel, top, lead, gap]
  | succ n ih =>
    obtain ⟨le, endp⟩ := ih f.divX q.divX (by simpa [coeff_divX]) (by simpa [coeff_divX])
      (fun i => by simp only [coeff_divX]; exact rel _)
    let a := (scan n f.divX).1
    let b := (scan n q.divX).1
    have prev : f.coeff 1 ≠ 0 → a = bit (f.coeff 1) := by
      intro h
      simpa [coeff_divX] using lastBit n f.divX (by simpa [coeff_divX])
    have step : a ≠ nextSign a (f.coeff 0) →
        nextSign b (q.coeff 0) = nextSign a (f.coeff 0) := by
      intro ch
      obtain ⟨nz, e⟩ := forced _ _ _ _ hc prev ch
      rw [rel, nextSign, ite_eq_right nz, e]
    have tri := distance a b _ _ step
    simp only [scan]
    constructor
    · dsimp [a,b] at tri
      omega
    intro z
    rw [rel, z, zero_sub, ← neg_mul]
    by_cases h : f.coeff 1 = 0
    · simpa [nextSign, h, coeff_divX] using endp (by simpa [coeff_divX])
    change nextSign a 0 ≠ nextSign b _
    rw [nextSign, ite_eq_left rfl, nextSign, ite_eq_right (mul_ne_zero (neg_ne_zero.mpr hc.ne') h),
      prev h]
    exact (opposite hc h).symm

lemma factor (f : ℝ[X]) (hf : f ≠ 0) (c : ℝ) (hc : 0 < c) :
    V f + 1 ≤ V ((X-C c)*f) ∧ V ((X-C c)*f) % 2 ≠ V f % 2 := by
  let g := (X-C c)*f
  have deg : g.natDegree = f.natDegree+1 := by
    unfold g
    rw [natDegree_mul (X_sub_C_ne_zero _) hf, natDegree_X_sub_C, add_comm]
  have top := coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self f.natDegree)
    (p := f)
  obtain ⟨le, ends⟩ := shifted f.natDegree f g.divX c hc (leadingCoeff_ne_zero.mpr hf)
    top (by intro i; rw [coeff_divX]; exact coeff_X_sub_C_mul)
  have diff : (scan f.natDegree f).1 ≠ (scan (f.natDegree+1) g).1 := by
    have z : g.coeff 0 = -c*f.coeff 0 := by simp [g]
    by_cases e : f.coeff 0 = 0
    · simpa [scan, nextSign, z, e] using ends e
    rw [lastBit _ _ e, lastBit _ _ (by rw [z]; exact mul_ne_zero (neg_ne_zero.mpr hc.ne') e), z]
    exact (opposite hc e).symm
  change V f + 1 ≤ V g ∧ V g % 2 ≠ V f % 2
  unfold V
  rw [deg]
  constructor
  · have t := distance (scan f.natDegree f).1 (scan f.natDegree g.divX).1
      (scan f.natDegree f).1 (scan (f.natDegree+1) g).1 (by simp)
    rw [gap, ite_eq_left rfl, zero_add, gap, ite_eq_right diff] at t
    simp only [scan] at t ⊢
    omega
  rw [parity, parity, show g.coeff (f.natDegree+1) = f.coeff f.natDegree by
    unfold g; rw [coeff_X_sub_C_mul, top, mul_zero, sub_zero]]
  exact (show ∀ a b d : Bool, b ≠ d → gap a d ≠ gap a b by decide) _ _ _ diff

lemma same (f : ℝ[X]) (hf : f ≠ 0) (none : ∀ x : ℝ, 0 < x → f.eval x ≠ 0)
    (z : f.coeff 0 ≠ 0) : bit f.leadingCoeff = bit (f.coeff 0) := by
  rw [coeff_zero_eq_eval_zero] at z ⊢
  have t := f.tendsTo_atTop_div_nhds_leadingCoeff
  rcases (leadingCoeff_ne_zero.mpr hf).lt_or_gt with l | l
  · obtain ⟨x, hx, e⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      (t.eventually (gt_mem_nhds l))).exists
    have neg : eval x f < 0 := by
      simpa using (div_lt_iff₀ (pow_pos hx f.natDegree)).mp e
    have u : f.eval 0 < 0 := by
      by_contra! h
      obtain ⟨y, hy, ey⟩ := intermediate_value_Ioo' hx.le f.continuousOn
        (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨neg, h.lt_of_ne (Ne.symm z)⟩)
      exact none y hy.1 ey
    simp [bit, l.not_gt, u.not_gt]
  obtain ⟨x, hx, e⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (t.eventually (lt_mem_nhds l))).exists
  have pos := (div_pos_iff_of_pos_right (pow_pos hx f.natDegree)).mp e
  have u : 0 < f.eval 0 := by
    by_contra! h
    obtain ⟨y, hy, ey⟩ := intermediate_value_Ioo hx.le f.continuousOn
      (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨h.lt_of_ne z, pos⟩)
    exact none y hy.1 ey
  simp [bit, l, u]

lemma noRoots (n : ℕ) (f : ℝ[X]) (deg : f.natDegree = n) (hf : f ≠ 0)
    (none : ∀ x : ℝ, 0 < x → f.eval x ≠ 0) : (scan n f).2 % 2 = 0 := by
  induction n generalizing f with
  | zero => simp [scan]
  | succ n ih =>
    by_cases z : f.coeff 0 = 0
    · have eq : X*f.divX = f := by simpa [z] using X_mul_divX_add f
      have nz : f.divX ≠ 0 := fun h => hf (by rw [← eq, h, mul_zero])
      have no : ∀ x : ℝ, 0 < x → f.divX.eval x ≠ 0 := by
        intro x hx e
        apply none x hx
        rw [← eq, eval_mul, e, mul_zero]
      simpa [scan, nextSign, z, gap] using ih f.divX
        (by rw [natDegree_divX_eq_natDegree_tsub_one, deg]; omega) nz no
    rw [parity, lastBit _ _ z, ← deg, coeff_natDegree, same f hf none z]
    simp [gap]

def P (f : ℝ[X]) := f.roots.countP (0 < ·)

/-- ring.roots.descartes.proof -/
theorem rule (f : ℝ[X]) (hf : f ≠ 0) : P f ≤ V f ∧ Even (V f - P f) := by
  induction h : P f generalizing f with
  | zero =>
    have no : ∀ x : ℝ, 0 < x → f.eval x ≠ 0 := by
      intro x hx e
      exact (Multiset.countP_eq_zero.mp h x ((mem_roots hf).mpr e)) hx
    exact ⟨Nat.zero_le _, by rw [Nat.sub_zero, Nat.even_iff]; exact noRoots _ f rfl hf no⟩
  | succ n ih =>
    obtain ⟨c, mem, hc⟩ := Multiset.countP_pos.mp (show 0 < P f by omega)
    obtain ⟨g, rfl⟩ := dvd_iff_isRoot.mpr ((mem_roots hf).mp mem)
    have hg := right_ne_zero_of_mul hf
    have eq : P g = n := by
      unfold P at *
      rw [roots_mul hf, roots_X_sub_C, Multiset.countP_add] at h
      rw [show ({c} : Multiset ℝ) = c ::ₘ 0 from rfl, Multiset.countP_cons_of_pos _ hc] at h
      simp at h
      omega
    obtain ⟨lo, ev⟩ := ih g hg eq
    obtain ⟨up, odd⟩ := factor g hg c hc
    rw [Nat.even_iff] at ev ⊢
    omega

def F : ℝ[X] := X^5 - 4*X + 2
def G : ℝ[X] := -X^5 + 4*X + 2

lemma signs : V F = 2 ∧ V G = 1 := by
  have df : F.natDegree = 5 := by unfold F; compute_degree!
  have dg : G.natDegree = 5 := by unfold G; compute_degree!
  unfold V
  rw [df,dg]
  norm_num [scan, coeff_divX, F, G, coeff_add, coeff_sub, coeff_X_pow, coeff_neg,
    nextSign, bit, gap, coeff_X, show (4 : ℝ[X]) = C 4 by rw [map_ofNat],
    show (2 : ℝ[X]) = C 2 by rw [map_ofNat], coeff_C]

def positives (p : ℝ[X]) := (p.roots.filter (0 < ·)).toFinset

lemma card (p : ℝ[X]) : (positives p).card ≤ P p := by
  rw [P, Multiset.countP_eq_card_filter]
  exact Multiset.toFinset_card_le _

lemma belongs (p : ℝ[X]) (hp : p ≠ 0) (x : ℝ) :
    x ∈ positives p ↔ eval x p = 0 ∧ 0 < x := by
  rw [positives, Multiset.mem_toFinset, Multiset.mem_filter, mem_roots hp, IsRoot]

/-- x.ring.roots.count.solution -/
theorem answer :
    ∃ x y z : ℝ, 0 < x ∧ x < 1 ∧ 1 < y ∧ y < 2 ∧ z < 0 ∧
      ∀ t, eval t F = 0 ↔ t = x ∨ t = y ∨ t = z := by
  have f0 : eval 0 F = 2 := by norm_num [F]
  have f1 : eval 1 F = -1 := by norm_num [F]
  have f2 : eval 2 F = 26 := by norm_num [F]
  have fn : F ≠ 0 := by intro e; norm_num [e] at f0
  obtain ⟨le, ev⟩ := rule F fn
  rw [signs.1] at le ev
  rw [Nat.even_iff] at ev
  obtain ⟨x, hx, ex⟩ := intermediate_value_Ioo' (show (0 : ℝ) ≤ 1 by norm_num)
    F.continuousOn (show 0 ∈ Set.Ioo (eval 1 F) (eval 0 F) by rw [f1,f0]; constructor <;> norm_num)
  have mx := (belongs F fn x).mpr ⟨ex,hx.1⟩
  have px : 0 < P F := lt_of_lt_of_le (Finset.card_pos.mpr ⟨x,mx⟩) (card F)
  have two : P F = 2 := by omega
  obtain ⟨y, hy, ey⟩ := intermediate_value_Ioo (show (1 : ℝ) ≤ 2 by norm_num)
    F.continuousOn (show 0 ∈ Set.Ioo (eval 1 F) (eval 2 F) by rw [f1,f2]; constructor <;> norm_num)
  have my := (belongs F fn y).mpr ⟨ey,zero_lt_one.trans hy.1⟩
  have pos : positives F = {x,y} := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · exact Finset.insert_subset mx (Finset.singleton_subset_iff.mpr my)
    simpa [(hx.2.trans hy.1).ne, two] using card F
  have rev (t : ℝ) : eval t G = eval (-t) F := by simp [G,F]; ring
  have gn : G ≠ 0 := by intro e; have := rev 0; norm_num [e,f0] at this
  obtain ⟨lg, eg⟩ := rule G gn
  rw [signs.2] at lg eg
  rw [Nat.even_iff] at eg
  have one : P G = 1 := by omega
  obtain ⟨z,mz,hz⟩ := Multiset.countP_pos.mp (show 0 < P G by omega)
  have ez := (mem_roots gn).mp mz
  have neg : positives G = {z} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.singleton_subset_iff.mpr ((belongs G gn z).mpr ⟨ez,hz⟩)
    simpa [one] using card G
  refine ⟨x,y,-z,hx.1,hx.2,hy.1,hy.2,neg_neg_of_pos hz, fun t => ⟨fun e => ?_, ?_⟩⟩
  · rcases lt_trichotomy t 0 with l | l | l
    · have m := (belongs G gn (-t)).mpr ⟨by rw [rev,neg_neg,e], neg_pos.mpr l⟩
      rw [neg, Finset.mem_singleton] at m
      exact Or.inr (Or.inr (by rw [← m, neg_neg]))
    · norm_num [l,f0] at e
    have m := (belongs F fn t).mpr ⟨e,l⟩
    simp [pos] at m
    tauto
  rintro (rfl | rfl | rfl)
  · exact ex
  · exact ey
  · rw [← rev]; exact ez

