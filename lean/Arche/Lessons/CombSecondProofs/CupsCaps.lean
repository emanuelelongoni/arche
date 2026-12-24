import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

open Finset
namespace Arche.Lessons.CombSecondProofs.CupsCaps

/-- The plane with its two coordinates. -/
abbrev Plane := ℝ × ℝ

/-- The slope of the line through two points. -/
noncomputable def slopeOf (p q : Plane) : ℝ := (q.2 - p.2) / (q.1 - p.1)

/-- The points `p 0, …, p (r-1)` are ordered by their first coordinates, and the slopes of the
lines through neighbours increase. The values `p i` with `r ≤ i` play no part. -/
def IsCup (r : ℕ) (p : ℕ → Plane) : Prop :=
  (∀ i, i + 1 < r → (p i).1 < (p (i+1)).1) ∧
  ∀ i, i + 2 < r → slopeOf (p i) (p (i+1)) < slopeOf (p (i+1)) (p (i+2))

/-- The same with decreasing slopes. -/
def IsCap (r : ℕ) (p : ℕ → Plane) : Prop :=
  (∀ i, i + 1 < r → (p i).1 < (p (i+1)).1) ∧
  ∀ i, i + 2 < r → slopeOf (p (i+1)) (p (i+2)) < slopeOf (p i) (p (i+1))

/-- The set `P` contains an `r`-cup. -/
def HasCup (P : Finset Plane) (r : ℕ) : Prop := ∃ p, IsCup r p ∧ ∀ i < r, p i ∈ P

/-- The set `P` contains an `r`-cap. -/
def HasCap (P : Finset Plane) (r : ℕ) : Prop := ∃ p, IsCap r p ∧ ∀ i < r, p i ∈ P

/-- Different points of `P` have different first coordinates. -/
def Spread (P : Finset Plane) : Prop := ∀ a ∈ P, ∀ b ∈ P, a.1 = b.1 → a = b

/-- No three different points of `P` are on a line. -/
def General (P : Finset Plane) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → a ≠ c → b ≠ c → ¬ Collinear ℝ ({a, b, c} : Set Plane)

/-- No point of `P` lies in the convex hull of the others. -/
def Position (P : Finset Plane) : Prop :=
  ∀ x ∈ P, x ∉ convexHull ℝ ((P : Set Plane) \ {x})

/-- If all other points lie strictly on one side of a line through `x`, then `x` is not in their
convex hull, because that side is convex. -/
lemma one_side {P : Finset Plane} {x : Plane} (a b : ℝ)
    (h : ∀ y ∈ P, y ≠ x → a * x.1 + b * x.2 < a * y.1 + b * y.2) :
    x ∉ convexHull ℝ ((P : Set Plane) \ {x}) := by
  have side : Convex ℝ {y : Plane | a * x.1 + b * x.2 < a * y.1 + b * y.2} := by
    intro y hy z hz s t hs ht e
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at *
    obtain rfl : s = 1 - t := by linarith
    rcases hs.eq_or_lt with z0 | pos
    · obtain rfl : t = 1 := by linarith
      linarith
    · nlinarith [mul_pos pos (sub_pos.mpr hy), mul_nonneg ht (sub_pos.mpr hz).le]
  intro m
  have sub : (P : Set Plane) \ {x} ⊆ {y : Plane | a * x.1 + b * x.2 < a * y.1 + b * y.2} :=
    fun y hy => h y hy.1 hy.2
  have self : a * x.1 + b * x.2 < a * x.1 + b * x.2 := convexHull_min sub side m
  exact lt_irrefl _ self

/-- The first coordinates of a chain increase from any place to any later one. -/
lemma ordered {r : ℕ} {p : ℕ → Plane} (h : ∀ i, i + 1 < r → (p i).1 < (p (i+1)).1) {i j : ℕ}
    (ij : i < j) (hj : j < r) : (p i).1 < (p j).1 := by
  induction j, ij using Nat.le_induction with
  | base => exact h i hj
  | succ j _ ih => exact (ih (by omega)).trans (h j hj)

/-- A chain of `r` points has `r` different points. -/
lemma chain_injOn {r : ℕ} {p : ℕ → Plane} (h : ∀ i, i + 1 < r → (p i).1 < (p (i+1)).1) :
    Set.InjOn p (range r : Finset ℕ) := by
  intro i hi j hj e
  have hi := mem_range.mp hi
  have hj := mem_range.mp hj
  rcases lt_trichotomy i j with l | l | l
  · exact absurd (congrArg Prod.fst e) (ordered h l hj).ne
  · exact l
  · exact absurd (congrArg Prod.fst e) (ordered h l hi).ne'

lemma Spread.sub {P Q : Finset Plane} (h : Spread P) (s : Q ⊆ P) : Spread Q :=
  fun a ha b hb => h a (s ha) b (s hb)

lemma General.sub {P Q : Finset Plane} (h : General P) (s : Q ⊆ P) : General Q :=
  fun a ha b hb c hc => h a (s ha) b (s hb) c (s hc)

/-- Three points with increasing first coordinates are on a line exactly if the two slopes
between neighbours are equal. -/
lemma collinear_iff_slope {a b c : Plane} (ab : a.1 < b.1) (bc : b.1 < c.1) :
    Collinear ℝ ({a, b, c} : Set Plane) ↔ slopeOf a b = slopeOf b c := by
  have hab : b.1 - a.1 ≠ 0 := by linarith
  have hbc : c.1 - b.1 ≠ 0 := by linarith
  rw [collinear_iff_of_mem (p₀ := b) (by simp)]
  unfold slopeOf
  rw [div_eq_div_iff hab hbc]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨s, hs⟩ := hv a (by simp)
    obtain ⟨t, ht⟩ := hv c (by simp)
    have s1 := congrArg Prod.fst hs
    have s2 := congrArg Prod.snd hs
    have t1 := congrArg Prod.fst ht
    have t2 := congrArg Prod.snd ht
    simp only [vadd_eq_add, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at s1 s2 t1 t2
    rw [s1, s2, t1, t2]
    ring
  · intro h
    refine ⟨b - a, ?_⟩
    rintro q (rfl | rfl | rfl)
    · exact ⟨-1, by ext <;> simp⟩
    · exact ⟨0, by simp⟩
    · refine ⟨(q.1 - b.1) / (b.1 - a.1), ?_⟩
      ext
      · simp only [vadd_eq_add, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
        field_simp
        ring
      · simp only [vadd_eq_add, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
        field_simp
        linarith

/-- Add a point on the right. -/
def snoc (p : ℕ → Plane) (r : ℕ) (q : Plane) : ℕ → Plane := fun i => if i < r then p i else q

/-- Add a point on the left. -/
def cons (q : Plane) (p : ℕ → Plane) : ℕ → Plane
  | 0 => q
  | i+1 => p i

/-- Two points form a cup. -/
lemma two_cup {P : Finset Plane} (hs : Spread P) (h : 2 ≤ P.card) : HasCup P 2 ∧ HasCap P 2 := by
  obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.mp h
  have key : ∃ a ∈ P, ∃ b ∈ P, a.1 < b.1 := by
    rcases lt_trichotomy a.1 b.1 with l | e | l
    · exact ⟨a, ha, b, hb, l⟩
    · exact absurd (hs a ha b hb e) ne
    · exact ⟨b, hb, a, ha, l⟩
  obtain ⟨a, ha, b, hb, l⟩ := key
  have ord : ∀ i, i + 1 < 2 → (cons a (fun _ => b) i).1 < (cons a (fun _ => b) (i+1)).1 := by
    intro i hi
    obtain rfl : i = 0 := by omega
    exact l
  have mem : ∀ i < 2, cons a (fun _ => b) i ∈ P := by
    intro i hi
    interval_cases i
    · exact ha
    · exact hb
  exact ⟨⟨_, ⟨ord, fun i hi => by omega⟩, mem⟩, ⟨_, ⟨ord, fun i hi => by omega⟩, mem⟩⟩

/-- Step 2. A cup with `m+2` points ends where a cap with `n+2` points begins. -/
lemma meet {P : Finset Plane} (hg : General P) {m n : ℕ} {p q : ℕ → Plane}
    (hp : IsCup (m+2) p) (pP : ∀ i < m+2, p i ∈ P)
    (hq : IsCap (n+2) q) (qP : ∀ i < n+2, q i ∈ P) (e : p (m+1) = q 0) :
    HasCup P (m+3) ∨ HasCap P (n+3) := by
  have l1 : (p m).1 < (q 0).1 := e ▸ hp.1 m (by omega)
  have l2 : (q 0).1 < (q 1).1 := hq.1 0 (by omega)
  have ne : slopeOf (p m) (q 0) ≠ slopeOf (q 0) (q 1) := by
    rw [Ne, ← collinear_iff_slope l1 l2]
    exact hg _ (pP m (by omega)) _ (qP 0 (by omega)) _ (qP 1 (by omega))
      (fun h => l1.ne (by rw [h])) (fun h => (l1.trans l2).ne (by rw [h]))
      (fun h => l2.ne (by rw [h]))
  rcases lt_or_gt_of_ne ne with lt | gt
  · -- the cup is prolonged by the second point of the cap
    left
    refine ⟨snoc p (m+2) (q 1), ⟨fun i hi => ?_, fun i hi => ?_⟩, fun i hi => ?_⟩
    · by_cases h : i + 1 < m + 2
      · simpa [snoc, h, show i < m + 2 by omega] using hp.1 i h
      · obtain rfl : i = m + 1 := by omega
        simpa [snoc, e] using l2
    · by_cases h : i + 2 < m + 2
      · simpa [snoc, h, show i < m + 2 by omega, show i + 1 < m + 2 by omega] using hp.2 i h
      · obtain rfl : i = m := by omega
        simpa [snoc, e] using lt
    · by_cases h : i < m + 2
      · simpa [snoc, h] using pP i h
      · simpa [snoc, h] using qP 1 (by omega)
  · -- the cap is prolonged by the last point but one of the cup
    right
    refine ⟨cons (p m) q, ⟨fun i hi => ?_, fun i hi => ?_⟩, fun i hi => ?_⟩
    · cases i with
      | zero => exact l1
      | succ i => exact hq.1 i (by omega)
    · cases i with
      | zero => exact gt
      | succ i => exact hq.2 i (by omega)
    · cases i with
      | zero => exact pP m (by omega)
      | succ i => exact qP i (by omega)

/-- Step 3, with `k = a+2` and `l = b+2`, by induction on a bound for `a+b`. -/
lemma induct (N : ℕ) : ∀ a b : ℕ, a + b ≤ N → ∀ P : Finset Plane, Spread P → General P →
    (a+b).choose a + 1 ≤ P.card → HasCup P (a+2) ∨ HasCap P (b+2) := by
  classical
  induction N with
  | zero =>
    intro a b h P hs _ hc
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    exact .inl (two_cup hs (by simpa using hc)).1
  | succ N ih =>
    intro a b h P hs hg hc
    -- Step 1
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact .inl (two_cup hs (by simpa using hc)).1
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · exact .inr (two_cup hs (by simpa using hc)).2
    obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a-1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b-1, by omega⟩
    by_contra no
    push Not at no
    obtain ⟨nocup, nocap⟩ := no
    -- the right ends of the shorter cups
    let L := P.filter fun x => ∃ p, IsCup (a+2) p ∧ (∀ i < a+2, p i ∈ P) ∧ p (a+1) = x
    have LP : L ⊆ P := filter_subset _ _
    have rest : (P \ L).card ≤ (a+(b+1)).choose a := by
      by_contra! big
      rcases ih a (b+1) (by omega) (P \ L) (hs.sub sdiff_subset) (hg.sub sdiff_subset) big
        with ⟨p, hp, pm⟩ | ⟨p, hp, pm⟩
      · have m := mem_sdiff.mp (pm (a+1) (by omega))
        exact m.2 (mem_filter.mpr ⟨m.1, p, hp, fun i hi => (mem_sdiff.mp (pm i hi)).1, rfl⟩)
      · exact nocap ⟨p, hp, fun i hi => (mem_sdiff.mp (pm i hi)).1⟩
    have pascal : (a+1+(b+1)).choose (a+1) = (a+(b+1)).choose a + (a+1+b).choose (a+1) := by
      rw [show a+1+(b+1) = (a+(b+1))+1 by omega, Nat.choose_succ_succ,
        show a+(b+1) = a+1+b by omega]
    have size := card_sdiff_add_card_eq_card LP
    have many : (a+1+b).choose (a+1) + 1 ≤ L.card := by omega
    rcases ih (a+1) b (by omega) L (hs.sub LP) (hg.sub LP) many with ⟨p, hp, pm⟩ | ⟨q, hq, qm⟩
    · exact nocup ⟨p, hp, fun i hi => LP (pm i hi)⟩
    · obtain ⟨p, hp, pP, e⟩ := (mem_filter.mp (qm 0 (by omega))).2
      rcases meet hg hp pP hq (fun i hi => LP (qm i hi)) e with h | h
      · exact nocup h
      · exact nocap h

/-- comb.second-proofs.cups-caps.proof. The right ends of the shorter cups are many and contain
a cap; at its first point a cup and a cap meet. -/
theorem cups_caps (k l : ℕ) (hk : 2 ≤ k) (hl : 2 ≤ l) (P : Finset Plane)
    (hs : Spread P) (hg : General P) (hc : (k+l-4).choose (k-2) + 1 ≤ P.card) :
    HasCup P k ∨ HasCap P l := by
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 2 := ⟨k-2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, l = b + 2 := ⟨l-2, by omega⟩
  rw [show a+2+(b+2)-4 = a+b by omega, Nat.add_sub_cancel] at hc
  exact induct (a+b) a b le_rfl P hs hg hc

end Arche.Lessons.CombSecondProofs.CupsCaps
