import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificate for the claim `m6` of `dev.geo.infinity.duality.off-the-paper`: the problem "How a program
finds a straight line".

Both sheets are `ℝ × ℝ`. On the first sheet the coordinates are `(x, y)`, on the second one `(m, c)`.
-/

namespace Arche.Developments.OffThePaper.Claim6

/-- The line `y = m₀ x + c₀` of the photograph; `q = (m₀, c₀)`. -/
def lineOf (q : ℝ × ℝ) : Set (ℝ × ℝ) := {p | p.2 = q.1 * p.1 + q.2}

/-- The line `c = v - u m` that the program draws on the second sheet for the point `p = (u, v)`. -/
def partner (p : ℝ × ℝ) : Set (ℝ × ℝ) := {q | q.2 = p.2 - p.1 * q.1}

/-- The line `a x + b y = d` (a line if `a`, `b` are not both `0`); it may be vertical. -/
def anyLine (a b d : ℝ) : Set (ℝ × ℝ) := {p | a * p.1 + b * p.2 = d}

/-- The five points of question 2. -/
def pts : Fin 5 → ℝ × ℝ := ![(0, 1), (1, 3), (2, 5), (3, 1), (4, 9)]

theorem mem_iff (p q : ℝ × ℝ) : p ∈ lineOf q ↔ q ∈ partner p := by
  change p.2 = q.1 * p.1 + q.2 ↔ q.2 = p.2 - p.1 * q.1
  constructor <;> intro h <;> linear_combination -h

theorem partner_injective : Function.Injective partner := by
  intro p p' h
  have h0 : ((0, p.2) : ℝ × ℝ) ∈ partner p' := h ▸ (by simp [partner])
  have h1 : ((1, p.2 - p.1) : ℝ × ℝ) ∈ partner p' := h ▸ (by simp [partner])
  simp only [partner, Set.mem_ofPred_eq] at h0 h1
  ext <;> linarith

/-- The partner lines of two points with different first coordinates have exactly one common
point. -/
theorem partner_inter {p p' q : ℝ × ℝ} (h : p ≠ p') (hq : q ∈ partner p) (hq' : q ∈ partner p') :
    partner p ∩ partner p' = {q} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨hq, hq'⟩, ?_⟩
  rintro r ⟨hr, hr'⟩
  simp only [partner, Set.mem_ofPred_eq] at hq hq' hr hr'
  have hu : p.1 - p'.1 ≠ 0 := by
    intro e
    have e1 : p.1 = p'.1 := sub_eq_zero.1 e
    rw [e1] at hq
    exact h (Prod.ext e1 (by linarith))
  have h1 : r.1 = q.1 := mul_left_cancel₀ hu (by linear_combination hr - hr' - hq + hq')
  ext
  · exact h1
  · rw [hr, hq, h1]

/-- If at least four of the five points lie on a line, this line is `y = 2x + 1`. -/
theorem four_points {a b d : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) {s : Finset (Fin 5)} (hs : 4 ≤ s.card)
    (h : ∀ i ∈ s, pts i ∈ anyLine a b d) : anyLine a b d = lineOf (2, 1) ∧ (3 : Fin 5) ∉ s := by
  have key : ∀ s : Finset (Fin 5), 4 ≤ s.card →
      (0 ∈ s ∧ 1 ∈ s) ∨ (0 ∈ s ∧ 2 ∈ s) ∨ (1 ∈ s ∧ 2 ∈ s) := by decide
  have e : a = -2 * b ∧ d = b := by
    rcases key s hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    · have e1 := h _ h1
      have e2 := h _ h2
      simp [pts, anyLine] at e1 e2
      constructor <;> linarith
  obtain ⟨rfl, rfl⟩ := e
  have hb : d ≠ 0 := by
    rintro rfl
    simp at hab
  constructor
  · ext p
    change -2 * d * p.1 + d * p.2 = d ↔ p.2 = 2 * p.1 + 1
    constructor
    · intro h
      exact mul_left_cancel₀ hb (by linear_combination h)
    · intro h
      rw [h]
      ring
  · intro h3
    have e3 := h _ h3
    simp [pts, anyLine] at e3
    exact hb (by linarith)

/-- A line that contains two of the four points `(0,1)`, `(1,3)`, `(2,5)`, `(4,9)` is `y = 2x + 1`. -/
theorem two_points {a b d : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) {i j : Fin 5} (hi : i ≠ 3) (hj : j ≠ 3)
    (hij : i ≠ j) (h1 : pts i ∈ anyLine a b d) (h2 : pts j ∈ anyLine a b d) :
    anyLine a b d = lineOf (2, 1) := by
  have on : ∀ i : Fin 5, i ≠ 3 → (pts i).2 = 2 * (pts i).1 + 1 := by
    intro i hi
    fin_cases i <;> first | exact absurd rfl hi | (norm_num [pts])
  have inj : (pts i).1 - (pts j).1 ≠ 0 := by
    intro h
    fin_cases i <;> fin_cases j <;> first | exact hij rfl | (norm_num [pts] at h)
  change a * (pts i).1 + b * (pts i).2 = d at h1
  change a * (pts j).1 + b * (pts j).2 = d at h2
  rw [on i hi] at h1
  rw [on j hj] at h2
  have ha : a = -2 * b := mul_right_cancel₀ inj (by linear_combination h1 - h2)
  subst ha
  obtain rfl : b = d := by linear_combination h1
  have hb : b ≠ 0 := by
    rintro rfl
    simp at hab
  ext p
  change -2 * b * p.1 + b * p.2 = b ↔ p.2 = 2 * p.1 + 1
  constructor
  · intro h
    exact mul_left_cancel₀ hb (by linear_combination h)
  · intro h
    rw [h]
    ring

open Classical in
/-- Any other line contains at most one of these four points, and at most two of the five. -/
theorem other_line {a b d : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (h : anyLine a b d ≠ lineOf (2, 1)) :
    (Finset.univ.filter fun i => i ≠ 3 ∧ pts i ∈ anyLine a b d).card ≤ 1 ∧
      (Finset.univ.filter fun i => pts i ∈ anyLine a b d).card ≤ 2 := by
  have one : (Finset.univ.filter fun i => i ≠ 3 ∧ pts i ∈ anyLine a b d).card ≤ 1 := by
    refine Finset.card_le_one.2 fun i hi j hj => by_contra fun hij => h ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact two_points hab hi.1 hj.1 hij hi.2 hj.2
  refine ⟨one, ?_⟩
  have sub : (Finset.univ.filter fun i => pts i ∈ anyLine a b d) ⊆
      insert 3 (Finset.univ.filter fun i => i ≠ 3 ∧ pts i ∈ anyLine a b d) := by
    intro i hi
    by_cases h3 : i = 3 <;> simp_all
  exact (Finset.card_le_card sub).trans ((Finset.card_insert_le _ _).trans (by omega))

open Classical in
/-- The claim `m6`. -/
theorem certificate :
    -- 1. `(u, v)` lies on `y = m₀ x + c₀` iff `(m₀, c₀)` lies on the line `c = v - u m`
    (∀ u v m₀ c₀ : ℝ, (u, v) ∈ lineOf (m₀, c₀) ↔ (m₀, c₀) ∈ partner (u, v)) ∧
    -- so the points of a set lie on a common line that is not vertical iff their lines have a common
    -- point, and each common point `(m₀, c₀)` gives such a line
    (∀ S : Set (ℝ × ℝ), (∃ q, S ⊆ lineOf q) ↔ ∃ q, ∀ p ∈ S, q ∈ partner p) ∧
    (∀ (S : Set (ℝ × ℝ)) (q : ℝ × ℝ), S ⊆ lineOf q ↔ ∀ p ∈ S, q ∈ partner p) ∧
    -- 2. `y = 2x + 1` contains `(0,1)`, `(1,3)`, `(2,5)`, `(4,9)` and not `(3,1)`
    ((0, 1) ∈ lineOf (2, 1) ∧ (1, 3) ∈ lineOf (2, 1) ∧ (2, 5) ∈ lineOf (2, 1) ∧
      (4, 9) ∈ lineOf (2, 1) ∧ (3, 1) ∉ lineOf (2, 1)) ∧
    -- no line, vertical or not, contains all five, and no other line contains four of them
    (∀ a b d : ℝ, a ≠ 0 ∨ b ≠ 0 →
      (¬ ∀ i, pts i ∈ anyLine a b d) ∧
      (4 ≤ (Finset.univ.filter fun i => pts i ∈ anyLine a b d).card →
        anyLine a b d = lineOf (2, 1))) ∧
    -- every other line, vertical or not, contains at most one of the four points `(0,1)`, `(1,3)`,
    -- `(2,5)`, `(4,9)` (the points `pts i` with `i ≠ 3`), and at most two of the five
    (∀ a b d : ℝ, a ≠ 0 ∨ b ≠ 0 → anyLine a b d ≠ lineOf (2, 1) →
      (Finset.univ.filter fun i => i ≠ 3 ∧ pts i ∈ anyLine a b d).card ≤ 1 ∧
      (Finset.univ.filter fun i => pts i ∈ anyLine a b d).card ≤ 2) ∧
    -- the four partner lines `c = 1`, `c = 3 - m`, `c = 5 - 2m`, `c = 9 - 4m` have exactly the common
    -- point `(2, 1)`, each two of them have only this one, and the fifth line does not contain it
    (partner (0, 1) = {q | q.2 = 1} ∧ partner (1, 3) = {q | q.2 = 3 - q.1} ∧
      partner (2, 5) = {q | q.2 = 5 - 2 * q.1} ∧ partner (4, 9) = {q | q.2 = 9 - 4 * q.1} ∧
      partner (0, 1) ∩ partner (1, 3) ∩ partner (2, 5) ∩ partner (4, 9) = {(2, 1)} ∧
      (∀ i j, i ≠ 3 → j ≠ 3 → i ≠ j → partner (pts i) ∩ partner (pts j) = {(2, 1)}) ∧
      (2, 1) ∉ partner (3, 1)) ∧
    -- 3. two points with the same `u` and different `v` have parallel lines: different lines without
    -- a common point, one of which is the other one moved upwards
    (∀ u v v' : ℝ, v ≠ v' → partner (u, v) ≠ partner (u, v') ∧
      partner (u, v) ∩ partner (u, v') = ∅ ∧
      partner (u, v') = (fun q : ℝ × ℝ => (q.1, q.2 + (v' - v))) '' partner (u, v)) ∧
    -- two points with different `u` have lines with exactly one common point
    (∀ p p' : ℝ × ℝ, p.1 ≠ p'.1 → ∃! q, q ∈ partner p ∩ partner p') ∧
    -- no vertical line of the second sheet is a partner line
    (∀ (p : ℝ × ℝ) (m₁ : ℝ), partner p ≠ {q | q.1 = m₁}) ∧
    -- 4. above and below are exchanged
    (∀ u v m₀ c₀ : ℝ, v > m₀ * u + c₀ ↔ c₀ < v - u * m₀) ∧
    -- 5. `k` different points on a line that is not vertical have `k` different partner lines; these
    -- form `k (k - 1) / 2` pairs, and the two lines of each pair have the same single common point
    ∀ (k : ℕ) (S : Finset (ℝ × ℝ)) (q : ℝ × ℝ), S.card = k → (S : Set (ℝ × ℝ)) ⊆ lineOf q →
      (S.image partner).card = k ∧
      ((S.image partner).powersetCard 2).card = k * (k - 1) / 2 ∧
      ∀ T ∈ (S.image partner).powersetCard 2, ⋂₀ (T : Set (Set (ℝ × ℝ))) = {q} := by
  have sets : ∀ (S : Set (ℝ × ℝ)) (q : ℝ × ℝ), S ⊆ lineOf q ↔ ∀ p ∈ S, q ∈ partner p :=
    fun S q => forall₂_congr fun p _ => mem_iff p q
  have on : ∀ i : Fin 5, i ≠ 3 → (2, 1) ∈ partner (pts i) := by
    intro i hi
    fin_cases i <;> first | exact absurd rfl hi | (norm_num [pts, partner])
  have inj : ∀ i j : Fin 5, i ≠ j → pts i ≠ pts j := by
    intro i j hij h
    have h1 := congrArg Prod.fst h
    fin_cases i <;> fin_cases j <;> first | exact hij rfl | (simp [pts] at h1)
  have two : ∀ i j : Fin 5, i ≠ 3 → j ≠ 3 → i ≠ j →
      partner (pts i) ∩ partner (pts j) = {(2, 1)} := fun i j hi hj hij =>
    partner_inter (inj i j hij) (on i hi) (on j hj)
  refine ⟨fun u v m₀ c₀ => mem_iff _ _, fun S => exists_congr (sets S), sets, ?_, ?_,
    fun a b d => other_line, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [lineOf, Set.mem_ofPred_eq]
    norm_num
  · intro a b d hab
    refine ⟨fun h => ?_, fun h => (four_points hab h fun i hi => (Finset.mem_filter.1 hi).2).1⟩
    exact (four_points hab (s := Finset.univ) (by simp) fun i _ => h i).2 (Finset.mem_univ _)
  · refine ⟨?_, ?_, ?_, ?_, ?_, two, ?_⟩
    · ext q; simp [partner]
    · ext q; simp [partner]
    · ext q; simp [partner]
    · ext q; simp [partner]
    · have h01 : partner (0, 1) ∩ partner (1, 3) = {(2, 1)} :=
        two 0 1 (by decide) (by decide) (by decide)
      have h2 : (2, 1) ∈ partner (2, 5) := on 2 (by decide)
      have h4 : (2, 1) ∈ partner (4, 9) := on 4 (by decide)
      rw [h01, Set.inter_eq_left.2 (Set.singleton_subset_iff.2 h2),
        Set.inter_eq_left.2 (Set.singleton_subset_iff.2 h4)]
    · simp only [partner, Set.mem_ofPred_eq]
      norm_num
  · intro u v v' hv
    refine ⟨fun h => hv (congrArg Prod.snd (partner_injective h)), ?_, ?_⟩
    · refine Set.eq_empty_of_forall_notMem ?_
      rintro q ⟨h1, h2⟩
      simp only [partner, Set.mem_ofPred_eq] at h1 h2
      exact hv (by linarith)
    · ext q
      simp only [partner, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · intro h
        exact ⟨(q.1, q.2 - (v' - v)), by simp only; linarith, by ext <;> simp⟩
      · rintro ⟨r, h, rfl⟩
        simp only
        linarith
  · intro p p' h
    have hu : p.1 - p'.1 ≠ 0 := sub_ne_zero.2 h
    let m : ℝ := (p.2 - p'.2) / (p.1 - p'.1)
    have hm : m * (p.1 - p'.1) = p.2 - p'.2 := div_mul_cancel₀ _ hu
    have h1 : (m, p.2 - p.1 * m) ∈ partner p := rfl
    have h2 : (m, p.2 - p.1 * m) ∈ partner p' := by
      change p.2 - p.1 * m = p'.2 - p'.1 * m
      linear_combination -hm
    rw [partner_inter (fun e => h (congrArg Prod.fst e)) h1 h2]
    exact ⟨_, rfl, fun _ hy => hy⟩
  · intro p m₁ h
    have h0 : ((m₁ + 1, p.2 - p.1 * (m₁ + 1)) : ℝ × ℝ) ∈ partner p := rfl
    rw [h] at h0
    change m₁ + 1 = m₁ at h0
    linarith
  · intro u v m₀ c₀
    constructor <;> intro h <;> linarith
  · intro k S q hk hS
    have hc : (S.image partner).card = k := by
      rw [Finset.card_image_of_injective _ partner_injective, hk]
    refine ⟨hc, by rw [Finset.card_powersetCard, hc, Nat.choose_two_right], ?_⟩
    intro T hT
    obtain ⟨hTS, hT2⟩ := Finset.mem_powersetCard.1 hT
    obtain ⟨l, l', hll, rfl⟩ := Finset.card_eq_two.1 hT2
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (hTS (Finset.mem_insert_self _ _))
    obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1
      (hTS (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    rw [Finset.coe_pair, Set.sInter_pair]
    exact partner_inter (fun e => hll (e ▸ rfl)) ((sets _ _).1 hS p hp) ((sets _ _).1 hS p' hp')

end Arche.Developments.OffThePaper.Claim6
