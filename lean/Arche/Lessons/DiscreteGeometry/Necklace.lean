import Arche.Lessons.DiscreteGeometry.BorsukUlam
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Two thieves and a necklace

The certificate for `geo.discrete.necklace.proof`. The bead `b` (counted from `0`) is the interval
`[b, b + 1]`. Cuts are given by a finite set `S` of names and a place `p j` for each name. At each
cut the owner changes; `owner S p s` is `1` if the point `s` has the same owner as the left end, and
`-1` otherwise.
-/

namespace Arche.Lessons.DiscreteGeometry.Necklace

open MeasureTheory Set intervalIntegral Metric

/-- The factor of a cut at `x`: the owner changes at `x`. -/
noncomputable def sg (x s : ℝ) : ℝ := if x < s then -1 else 1

/-- The owner of the point `s`. -/
noncomputable def owner (S : Finset ℕ) (p : ℕ → ℝ) (s : ℝ) : ℝ := ∏ j ∈ S, sg (p j) s

lemma sg_eq (x s : ℝ) : sg x s = 1 ∨ sg x s = -1 := by unfold sg; split_ifs <;> simp

lemma owner_eq (S : Finset ℕ) (p : ℕ → ℝ) (s : ℝ) : owner S p s = 1 ∨ owner S p s = -1 := by
  unfold owner
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.prod_insert hj]
    rcases ih with h | h <;> rcases sg_eq (p j) s with h' | h' <;> simp [h, h']

lemma measurable_owner (S : Finset ℕ) (p : ℕ → ℝ) : Measurable (owner S p) := by
  unfold owner
  refine Finset.measurable_fun_prod _ fun j _ => ?_
  exact Measurable.ite measurableSet_Ioi measurable_const measurable_const

lemma integrable_owner (S : Finset ℕ) (p : ℕ → ℝ) (x y : ℝ) :
    IntervalIntegrable (owner S p) volume x y := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
    (measurable_owner S p).aestronglyMeasurable (Filter.Eventually.of_forall fun s => ?_)
  rcases owner_eq S p s with h | h <;> simp [h]

/-- The part of the bead `b` for the first owner minus that for the second one. -/
noncomputable def part (S : Finset ℕ) (p : ℕ → ℝ) (b : ℕ) : ℝ := ∫ s in (b : ℝ)..(b + 1), owner S p s

/-- Integrals of functions that agree inside the interval. -/
lemma congr_inside {f g : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y) (h : ∀ s ∈ Ioo x y, f s = g s) :
    ∫ s in x..y, f s = ∫ s in x..y, g s := by
  rw [integral_of_le hxy, integral_of_le hxy, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

lemma owner_update {S : Finset ℕ} {j : ℕ} (hj : j ∈ S) (p : ℕ → ℝ) (x s : ℝ) :
    owner S (Function.update p j x) s = sg x s * owner (S.erase j) p s := by
  unfold owner
  rw [← Finset.mul_prod_erase S _ hj, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- An integer point `c` is not strictly between `b` and `b + 1`, so points of a closed bead lie on
one side of the inside of each other bead. -/
lemma other_bead {b c : ℕ} (hbc : c ≠ b) {x s : ℝ} (h1 : (b : ℝ) ≤ x) (h2 : x ≤ b + 1)
    (h3 : (c : ℝ) < s) (h4 : s < c + 1) : (x < s ↔ b < c) := by
  constructor
  · intro h
    by_contra hle
    have : c + 1 ≤ b := by omega
    have : ((c + 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast this
    push_cast at this; linarith
  · intro h
    have : ((b + 1 : ℕ) : ℝ) ≤ c := by exact_mod_cast h
    push_cast at this; linarith

/-- Moving one cut from `x` to `y ≥ x` inside the closed bead `b`, where the other cuts give the
constant owner `κ` between `x` and `y`: only the part of the bead `b` changes, by `2 κ (y - x)`. -/
lemma move_right {S : Finset ℕ} {j : ℕ} (hj : j ∈ S) (p : ℕ → ℝ) {b : ℕ} {x y κ : ℝ}
    (h1 : (b : ℝ) ≤ x) (hxy : x ≤ y) (h2 : y ≤ b + 1)
    (hκ : ∀ s ∈ Ioo x y, owner (S.erase j) p s = κ) (c : ℕ) :
    part S (Function.update p j y) c - part S (Function.update p j x) c =
      if c = b then 2 * κ * (y - x) else 0 := by
  unfold part
  rw [← integral_sub (integrable_owner _ _ _ _) (integrable_owner _ _ _ _)]
  simp only [owner_update hj, ← sub_mul]
  split_ifs with hc
  · subst hc
    have int : ∀ u v : ℝ, IntervalIntegrable
        (fun s => (sg y s - sg x s) * owner (S.erase j) p s) volume u v := by
      intro u v
      simp only [sub_mul, ← owner_update hj]
      exact (integrable_owner _ _ _ _).sub (integrable_owner _ _ _ _)
    rw [← integral_add_adjacent_intervals (int _ x) (int x _),
      ← integral_add_adjacent_intervals (int x y) (int y _)]
    have e1 : ∫ s in (c : ℝ)..x, (sg y s - sg x s) * owner (S.erase j) p s = 0 := by
      rw [congr_inside h1 (g := fun _ => 0) fun s hs => ?_]
      · simp
      · simp [sg, not_lt.2 hs.2.le, not_lt.2 (hs.2.le.trans hxy)]
    have e2 : ∫ s in x..y, (sg y s - sg x s) * owner (S.erase j) p s = 2 * κ * (y - x) := by
      rw [congr_inside hxy (g := fun _ => 2 * κ) fun s hs => ?_]
      · simp; ring
      · rw [hκ s hs]; simp only [sg, hs.1, not_lt.2 hs.2.le, ite_true, ite_false]; ring
    have e3 : ∫ s in y..(c + 1 : ℝ), (sg y s - sg x s) * owner (S.erase j) p s = 0 := by
      rw [congr_inside h2 (g := fun _ => 0) fun s hs => ?_]
      · simp
      · simp [sg, hs.1, hxy.trans_lt hs.1]
    rw [e1, e2, e3]; ring
  · rw [congr_inside (by linarith) (g := fun _ => 0) fun s hs => ?_]
    · simp
    · have a := other_bead hc h1 (hxy.trans h2) hs.1 hs.2
      have b := other_bead hc (h1.trans hxy) h2 hs.1 hs.2
      simp [sg, a, b]

/-- The same for a move in any direction. -/
lemma move {S : Finset ℕ} {j : ℕ} (hj : j ∈ S) (p : ℕ → ℝ) {b : ℕ} {y κ : ℝ}
    (h1 : p j ∈ Icc (b : ℝ) (b + 1)) (h2 : y ∈ Icc (b : ℝ) (b + 1))
    (hκ : ∀ s ∈ Ioo (min (p j) y) (max (p j) y), owner (S.erase j) p s = κ) (c : ℕ) :
    part S (Function.update p j y) c = part S p c + if c = b then 2 * κ * (y - p j) else 0 := by
  have hp : Function.update p j (p j) = p := Function.update_eq_self j p
  rcases le_total (p j) y with h | h
  · rw [min_eq_left h, max_eq_right h] at hκ
    have := move_right hj p h1.1 h h2.2 hκ c
    rw [hp] at this; linarith
  · rw [min_eq_right h, max_eq_left h] at hκ
    have := move_right hj p h2.1 h h1.2 hκ c
    rw [hp] at this
    split_ifs at this ⊢ <;> linarith

variable {n k : ℕ}

/-- The cut `x` is inside the bead `b`. -/
def In (b : ℕ) (x : ℝ) : Prop := (b : ℝ) < x ∧ x < b + 1

/-- The length of the kind `i` for the first owner minus that for the second one. -/
noncomputable def diff (c : Fin n → Fin k) (S : Finset ℕ) (p : ℕ → ℝ) (i : Fin k) : ℝ :=
  ∑ b with c b = i, part S p b

/-- The division is fair. -/
def Fair (c : Fin n → Fin k) (S : Finset ℕ) (p : ℕ → ℝ) : Prop := ∀ i, diff c S p i = 0

open Classical in
/-- The cuts inside beads. -/
noncomputable def inner (n : ℕ) (S : Finset ℕ) (p : ℕ → ℝ) : Finset ℕ :=
  S.filter fun j => ∃ b : Fin n, In b (p j)

/-- The owner is constant on an interval without cuts. -/
lemma owner_const {S : Finset ℕ} {p : ℕ → ℝ} {x y : ℝ} (h : ∀ j ∈ S, p j ≤ x ∨ y ≤ p j) :
    ∀ s ∈ Ioo x y, ∀ s' ∈ Ioo x y, owner S p s = owner S p s' := by
  intro s hs s' hs'
  refine Finset.prod_congr rfl fun j hj => ?_
  rcases h j hj with h | h
  · simp [sg, h.trans_lt hs.1, h.trans_lt hs'.1]
  · simp [sg, not_lt.2 (hs.2.le.trans h), not_lt.2 (hs'.2.le.trans h)]

/-- A bead without a cut inside belongs to one owner. -/
lemma part_whole {S : Finset ℕ} {p : ℕ → ℝ} {b : ℕ} (h : ∀ j ∈ S, ¬ In b (p j)) :
    part S p b = owner S p (b + 1 / 2) := by
  unfold part
  have h' : ∀ j ∈ S, p j ≤ b ∨ (b + 1 : ℝ) ≤ p j := fun j hj => by
    have := h j hj; unfold In at this; by_contra hc; push Not at hc; exact this hc
  rw [congr_inside (by linarith) (g := fun _ => owner S p (b + 1 / 2)) fun s hs =>
    owner_const h' s hs _ ⟨by linarith, by linarith⟩]
  simp

/-- A cut that is the only one inside a bead divides it such that the difference is less than `1`. -/
lemma part_single {S : Finset ℕ} {p : ℕ → ℝ} {b j : ℕ} (hj : j ∈ S) (hb : In b (p j))
    (h : ∀ i ∈ S, i ≠ j → ¬ In b (p i)) : |part S p b| < 1 := by
  have h' : ∀ i ∈ S.erase j, p i ≤ b ∨ (b + 1 : ℝ) ≤ p i := fun i hi => by
    have := h i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
    unfold In at this; by_contra hc; push Not at hc; exact this hc
  set κ := owner (S.erase j) p (b + 1 / 2) with hκ
  have hc : ∀ s ∈ Ioo (b : ℝ) (b + 1), owner (S.erase j) p s = κ := fun s hs =>
    owner_const h' s hs _ ⟨by linarith, by linarith⟩
  -- move the cut to the left end
  have m := move hj p (b := b) (y := b) (κ := κ) ⟨hb.1.le, hb.2.le⟩ ⟨le_rfl, by linarith⟩
    (fun s hs => hc s ⟨by simpa [min_eq_right hb.1.le] using hs.1, by
      have := hs.2; rw [max_eq_left hb.1.le] at this; exact this.trans hb.2⟩) b
  have w : part S (Function.update p j b) b = -κ := by
    rw [part_whole, owner_update hj, ← hκ]
    · simp [sg]
    · intro i hi hin
      by_cases hij : i = j
      · subst hij; rw [Function.update_self] at hin; exact lt_irrefl _ hin.1
      · rw [Function.update_of_ne hij] at hin; exact h i hi hij hin
  rw [w, ite_eq_left rfl] at m
  have m' : part S p b = κ * (2 * (p j - b) - 1) := by linarith
  have hb1 := hb.1
  have hb2 := hb.2
  rw [m', abs_mul]
  have : |κ| = 1 := by
    rcases (owner_eq (S.erase j) p (b + 1 / 2) : κ = 1 ∨ κ = -1) with h | h
    · rw [hκ, h, abs_one]
    · rw [hκ, h, abs_neg, abs_one]
  rw [this, one_mul, abs_lt]
  constructor <;> linarith

/-- An odd number of signs has no sum in `(-1, 1)`. -/
lemma odd_signs {ι : Type*} (T : Finset ι) (f : ι → ℝ) (hf : ∀ b ∈ T, f b = 1 ∨ f b = -1)
    (hT : Odd T.card) : 1 ≤ |∑ b ∈ T, f b| := by
  have : ∃ m : ℤ, ∑ b ∈ T, f b = 2 * m + T.card := by
    clear hT
    classical
    induction T using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert b T hb ih =>
      obtain ⟨m, hm⟩ := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
      rw [Finset.sum_insert hb, hm, Finset.card_insert_of_notMem hb]
      rcases hf b (Finset.mem_insert_self _ _) with h | h
      · exact ⟨m, by rw [h]; push_cast; ring⟩
      · exact ⟨m - 1, by rw [h]; push_cast; ring⟩
  obtain ⟨m, hm⟩ := this
  obtain ⟨r, hr⟩ := hT
  have e : ∑ b ∈ T, f b = ((2 * (m + r) + 1 : ℤ) : ℝ) := by rw [hm, hr]; push_cast; ring
  rw [e, ← Int.cast_abs]
  have : (1 : ℤ) ≤ |2 * (m + r) + 1| := Int.one_le_abs (by omega)
  exact_mod_cast this

/-- If there is a cut inside a bead of the kind `i`, there is a second one, since the length of this
kind for a thief is an integer. -/
lemma second_cut {c : Fin n → Fin k} (heven : ∀ i, Even (Finset.univ.filter fun b => c b = i).card)
    {S : Finset ℕ} {p : ℕ → ℝ} (hf : Fair c S p) {j : ℕ} (hj : j ∈ S) {b : Fin n}
    (hb : In b (p j)) : ∃ j' ∈ S, j' ≠ j ∧ ∃ b' : Fin n, c b' = c b ∧ In b' (p j') := by
  by_contra hno
  push Not at hno
  have hs := hf (c b)
  unfold diff at hs
  have hm : b ∈ Finset.univ.filter fun b' => c b' = c b := by simp
  rw [← Finset.add_sum_erase _ _ hm] at hs
  have h1 := part_single hj hb fun i hi hij => hno i hi hij b rfl
  have h2 := odd_signs ((Finset.univ.filter fun b' => c b' = c b).erase b) (fun b' => part S p b')
    (fun b' hb' => by
      have hb'' := Finset.mem_erase.1 hb'
      have hcb := (Finset.mem_filter.1 hb''.2).2
      rw [part_whole]
      · exact owner_eq _ _ _
      · intro i hi hin
        by_cases hij : i = j
        · subst hij
          have : ((b' : ℕ) : ℝ) < (b : ℕ) + 1 := hin.1.trans hb.2
          have h3 : ((b : ℕ) : ℝ) < (b' : ℕ) + 1 := hb.1.trans hin.2
          have h4 : (b' : ℕ) < b + 1 := by exact_mod_cast this
          have h5 : (b : ℕ) < b' + 1 := by exact_mod_cast h3
          exact hb''.1 (Fin.ext (by omega))
        · exact hno i hi hij b' hcb hin)
    (by
      rw [Finset.card_erase_of_mem hm]
      exact Nat.Even.sub_odd (Finset.card_pos.2 ⟨b, hm⟩) (heven _) odd_one)
  have : ∑ b' ∈ (Finset.univ.filter fun b' => c b' = c b).erase b, part S p b' = -part S p b := by
    linarith
  rw [this, abs_neg] at h2
  linarith

/-- The number of cuts inside beads drops if two of them move in closed beads and one of them
reaches an end. -/
lemma inner_lt {S : Finset ℕ} {p : ℕ → ℝ} {j j' : ℕ} (hj : j ∈ inner n S p) (hj' : j' ∈ inner n S p)
    {p' : ℕ → ℝ} (hp : ∀ i, i ≠ j → i ≠ j' → p' i = p i)
    (h : (∀ b : Fin n, ¬ In b (p' j)) ∨ ∀ b : Fin n, ¬ In b (p' j')) :
    (inner n S p').card < (inner n S p).card := by
  classical
  refine Finset.card_lt_card ⟨fun i hi => ?_, fun hle => ?_⟩
  · by_cases h1 : i = j
    · rwa [h1]
    by_cases h2 : i = j'
    · rwa [h2]
    simpa [inner, hp i h1 h2] using hi
  · rcases h with h | h
    · obtain ⟨b, hb⟩ := (Finset.mem_filter.1 (hle hj)).2; exact h b hb
    · obtain ⟨b, hb⟩ := (Finset.mem_filter.1 (hle hj')).2; exact h b hb

/-- The end of a bead is not inside a bead. -/
lemma not_in_nat (m : ℕ) (b : ℕ) : ¬ In b (m : ℝ) := by
  rintro ⟨h1, h2⟩
  have h1' : b < m := by exact_mod_cast h1
  have h2' : m < b + 1 := by exact_mod_cast h2
  omega

lemma In.unique {b b' : ℕ} {x : ℝ} (h : In b x) (h' : In b' x) : b = b' := by
  have h1 : (b : ℝ) < b' + 1 := h.1.trans h'.2
  have h2 : (b' : ℝ) < b + 1 := h'.1.trans h.2
  have h1' : b < b' + 1 := by exact_mod_cast h1
  have h2' : b' < b + 1 := by exact_mod_cast h2
  omega

/-- Two cuts inside one bead: take the last two and move both to the right by the same amount until
the last one reaches the end. -/
lemma same_bead {c : Fin n → Fin k} {S : Finset ℕ} {p : ℕ → ℝ} (hf : Fair c S p) {b : Fin n}
    {j j' : ℕ} (hj : j ∈ S) (hj' : j' ∈ S) (hne : j' ≠ j) (hb : In b (p j)) (hb' : In b (p j')) :
    ∃ p', Fair c S p' ∧ (inner n S p').card < (inner n S p).card := by
  classical
  -- the last cut `q` and the last but one `r`
  let T := S.filter fun i => In b (p i)
  have jT : j ∈ T := Finset.mem_filter.2 ⟨hj, hb⟩
  have jT' : j' ∈ T := Finset.mem_filter.2 ⟨hj', hb'⟩
  obtain ⟨q, hq, hqmax⟩ := T.exists_max_image p ⟨j, jT⟩
  have hT' : (T.erase q).Nonempty := by
    by_cases h : j = q
    · exact ⟨j', Finset.mem_erase.2 ⟨fun e => hne (e.trans h.symm), jT'⟩⟩
    · exact ⟨j, Finset.mem_erase.2 ⟨h, jT⟩⟩
  obtain ⟨r, hr, hrmax⟩ := (T.erase q).exists_max_image p hT'
  obtain ⟨hrq, hrT⟩ := Finset.mem_erase.1 hr
  obtain ⟨hqS, hqb⟩ := Finset.mem_filter.1 hq
  obtain ⟨hrS, hrb⟩ := Finset.mem_filter.1 hrT
  have hle := hqmax r hrT
  have hq1 := hqb.1
  have hq2 := hqb.2
  have hr1 := hrb.1
  have others : ∀ i ∈ (S.erase q).erase r, p i ≤ p r ∨ (b + 1 : ℝ) ≤ p i := by
    intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hi
    obtain ⟨h3, h4⟩ := Finset.mem_erase.1 h2
    by_cases hin : In b (p i)
    · exact Or.inl (hrmax i (Finset.mem_erase.2 ⟨h3, Finset.mem_filter.2 ⟨h4, hin⟩⟩))
    · unfold In at hin
      rcases le_or_gt (p i) b with h | h
      · exact Or.inl (h.trans hr1.le)
      · exact Or.inr (not_lt.1 fun h' => hin ⟨h, h'⟩)
  set κ := owner ((S.erase q).erase r) p ((p q + (b + 1)) / 2) with hκ
  have hconst : ∀ s ∈ Ioo (p r) (b + 1 : ℝ), owner ((S.erase q).erase r) p s = κ := fun s hs =>
    owner_const others s hs _ ⟨by linarith, by linarith⟩
  -- the last cut goes to the end; between it and the end the owner without it is `-κ`
  let p₁ := Function.update p q (b + 1)
  have m1 := move hqS p (b := b) (y := b + 1) (κ := -κ) ⟨hq1.le, hq2.le⟩ ⟨by linarith, le_rfl⟩
    (fun s hs => by
      rw [min_eq_left hq2.le, max_eq_right hq2.le] at hs
      have : owner (S.erase q) p s = sg (p r) s * owner ((S.erase q).erase r) p s :=
        (Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hrq, hrS⟩)).symm
      rw [this, hconst s ⟨hle.trans_lt hs.1, hs.2⟩]
      simp [sg, hle.trans_lt hs.1])
  -- the last but one moves by the same amount
  have pr : p₁ r = p r := Function.update_of_ne hrq _ _
  set y := p r + (b + 1 - p q) with hy
  have hy1 : p r ≤ y := by linarith
  have hy2 : y ≤ b + 1 := by linarith
  have m2 := move hrS p₁ (b := b) (y := y) (κ := κ) (by rw [pr]; exact ⟨hr1.le, by linarith⟩)
    ⟨by linarith, hy2⟩ (fun s hs => by
      rw [pr, min_eq_left hy1, max_eq_right hy1] at hs
      have : owner (S.erase r) p₁ s = sg (b + 1) s * owner ((S.erase q).erase r) p s := by
        have := owner_update (Finset.mem_erase.2 ⟨hrq.symm, hqS⟩) p (b + 1) s
        rwa [Finset.erase_right_comm] at this
      rw [this, hconst s ⟨hs.1, hs.2.trans_le hy2⟩]
      simp [sg, not_lt.2 (hs.2.le.trans hy2)])
  refine ⟨Function.update p₁ r y, fun i => ?_, inner_lt (j := q) (j' := r)
    (Finset.mem_filter.2 ⟨hqS, b, hqb⟩) (Finset.mem_filter.2 ⟨hrS, b, hrb⟩)
    (fun i h1 h2 => by simp [p₁, h1, h2]) (Or.inl fun b' => ?_)⟩
  · rw [← hf i]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [m2, m1, pr]
    split_ifs
    · rw [hy]; ring
    · ring
  · rw [Function.update_of_ne hrq.symm]
    simp only [p₁, Function.update_self]
    exact_mod_cast not_in_nat (b + 1) b'

/-- Single cuts inside two different beads of the same kind: move one to the right, and the other
one in the direction that repairs the change, until one of them reaches the end of its bead. -/
lemma two_beads {c : Fin n → Fin k} {S : Finset ℕ} {p : ℕ → ℝ} (hf : Fair c S p) {b b' : Fin n}
    (hc : c b' = c b) (hbb : b' ≠ b) {j j' : ℕ} (hj : j ∈ S) (hj' : j' ∈ S) (hne : j' ≠ j)
    (hb : In b (p j)) (hb' : In b' (p j')) (h1 : ∀ i ∈ S, i ≠ j → ¬ In b (p i))
    (h2 : ∀ i ∈ S, i ≠ j' → ¬ In b' (p i)) :
    ∃ p', Fair c S p' ∧ (inner n S p').card < (inner n S p).card := by
  have hbn : (b' : ℕ) ≠ b := fun h => hbb (Fin.ext h)
  -- the owners without the cuts that move are constant on the two beads
  have const : ∀ {i : ℕ} {a : Fin n}, (∀ l ∈ S, l ≠ i → ¬ In a (p l)) →
      ∀ s ∈ Ioo ((a : ℕ) : ℝ) ((a : ℕ) + 1), owner (S.erase i) p s =
        owner (S.erase i) p ((a : ℕ) + 1 / 2) := by
    intro i a h s hs
    refine owner_const (fun l hl => ?_) s hs _ ⟨by linarith, by linarith⟩
    have := h l (Finset.mem_of_mem_erase hl) (Finset.ne_of_mem_erase hl)
    unfold In at this; by_contra hc; push Not at hc; exact this hc
  set κ := owner (S.erase j) p ((b : ℕ) + 1 / 2) with hκ
  set κ' := owner (S.erase j') p ((b' : ℕ) + 1 / 2) with hκ'
  have hs1 : κ = 1 ∨ κ = -1 := owner_eq _ _ _
  have hs2 : κ' = 1 ∨ κ' = -1 := owner_eq _ _ _
  have hb1 := hb.1
  have hb2 := hb.2
  have hb1' := hb'.1
  have hb2' := hb'.2
  -- the two moves
  have both : ∀ y y' : ℝ, y ∈ Icc ((b : ℕ) : ℝ) ((b : ℕ) + 1) →
      y' ∈ Icc ((b' : ℕ) : ℝ) ((b' : ℕ) + 1) → κ * (y - p j) + κ' * (y' - p j') = 0 →
      Fair c S (Function.update (Function.update p j y) j' y') := by
    intro y y' hy hy' hsum
    have inside : ∀ {a : ℕ} {x z s : ℝ}, x ∈ Icc (a : ℝ) (a + 1) → z ∈ Icc (a : ℝ) (a + 1) →
        s ∈ Ioo (min x z) (max x z) → s ∈ Ioo (a : ℝ) (a + 1) := fun hx hz hs =>
      ⟨(le_min hx.1 hz.1).trans_lt hs.1, hs.2.trans_le (max_le hx.2 hz.2)⟩
    have pj : p j ∈ Icc ((b : ℕ) : ℝ) ((b : ℕ) + 1) := ⟨hb1.le, hb2.le⟩
    have pj' : p j' ∈ Icc ((b' : ℕ) : ℝ) ((b' : ℕ) + 1) := ⟨hb1'.le, hb2'.le⟩
    have e : Function.update p j y j' = p j' := Function.update_of_ne hne _ _
    have m1 := move hj p pj hy fun s hs => const h1 s (inside pj hy hs)
    have m2 := move hj' (Function.update p j y) (y := y') (κ := κ') (by rw [e]; exact pj') hy'
      fun s hs => by
        rw [e] at hs
        have hs' := inside pj' hy' hs
        rw [hκ', ← const h2 s hs']
        -- the first cut stays on the same side of the bead `b'`
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hi : i = j
        · subst hi
          rw [Function.update_self]
          have a1 := other_bead hbn hy.1 hy.2 hs'.1 hs'.2
          have a2 := other_bead hbn pj.1 pj.2 hs'.1 hs'.2
          simp only [sg, a1, a2]
        · rw [Function.update_of_ne hi]
    intro i
    have h0 := hf i
    unfold diff at h0 ⊢
    simp_rw [m2, m1, e, Fin.val_inj]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h0, Finset.sum_ite_eq',
      Finset.sum_ite_eq']
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc]
    split_ifs <;> linarith
  have fin : ∀ y y' : ℝ, ((∃ m : ℕ, y = m) ∨ ∃ m : ℕ, y' = m) →
      (inner n S (Function.update (Function.update p j y) j' y')).card < (inner n S p).card := by
    classical
    intro y y' h
    refine inner_lt (j := j) (j' := j') (Finset.mem_filter.2 ⟨hj, b, hb⟩)
      (Finset.mem_filter.2 ⟨hj', b', hb'⟩) (fun i h1 h2 => by simp [h1, h2]) ?_
    rcases h with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left; intro a; rw [Function.update_of_ne hne.symm, Function.update_self]; exact not_in_nat m a
    · right; intro a; rw [Function.update_self]; exact not_in_nat m a
  by_cases hs : κ' = κ
  · -- the second cut moves to the left
    rcases le_total ((b : ℕ) + 1 - p j) (p j' - (b' : ℕ)) with h | h
    · exact ⟨_, both ((b : ℕ) + 1) (p j' - ((b : ℕ) + 1 - p j)) ⟨by linarith, le_rfl⟩
        ⟨by linarith, by linarith⟩ (by rw [hs]; ring), fin _ _ (Or.inl ⟨b + 1, by push_cast; rfl⟩)⟩
    · exact ⟨_, both (p j + (p j' - (b' : ℕ))) (b' : ℕ) ⟨by linarith, by linarith⟩
        ⟨le_rfl, by linarith⟩ (by rw [hs]; ring), fin _ _ (Or.inr ⟨b', rfl⟩)⟩
  · -- the second cut moves to the right
    have hs' : κ' = -κ := by
      rcases hs1 with a | a <;> rcases hs2 with a' | a' <;>
        first | exact absurd (a'.trans a.symm) hs | linarith
    rcases le_total ((b : ℕ) + 1 - p j) ((b' : ℕ) + 1 - p j') with h | h
    · exact ⟨_, both ((b : ℕ) + 1) (p j' + ((b : ℕ) + 1 - p j)) ⟨by linarith, le_rfl⟩
        ⟨by linarith, by linarith⟩ (by rw [hs']; ring), fin _ _ (Or.inl ⟨b + 1, by push_cast; rfl⟩)⟩
    · exact ⟨_, both (p j + ((b' : ℕ) + 1 - p j')) ((b' : ℕ) + 1) ⟨by linarith, by linarith⟩
        ⟨by linarith, le_rfl⟩ (by rw [hs']; ring), fin _ _ (Or.inr ⟨b' + 1, by push_cast; rfl⟩)⟩

/-- **Step 2.** The cuts can be moved to places between beads: a fair division with the smallest
number of cuts inside beads has none. -/
lemma step2 {c : Fin n → Fin k} (heven : ∀ i, Even (Finset.univ.filter fun b => c b = i).card)
    {S : Finset ℕ} {p : ℕ → ℝ} (hf : Fair c S p) :
    ∃ p', Fair c S p' ∧ ∀ j ∈ S, ∀ b : Fin n, ¬ In b (p' j) := by
  classical
  have hex : ∃ m, ∃ p', Fair c S p' ∧ (inner n S p').card = m := ⟨_, p, hf, rfl⟩
  obtain ⟨q, hq, hcard⟩ := Nat.find_spec hex
  refine ⟨q, hq, fun j hj b hb => ?_⟩
  have smaller : ∃ p', Fair c S p' ∧ (inner n S p').card < (inner n S q).card := by
    by_cases hone : ∃ a : Fin n, ∃ i ∈ S, ∃ i' ∈ S, i' ≠ i ∧ In a (q i) ∧ In a (q i')
    · obtain ⟨a, i, hi, i', hi', hne, h, h'⟩ := hone
      exact same_bead hq hi hi' hne h h'
    · push Not at hone
      obtain ⟨j', hj', hne, b', hcb, hb'⟩ := second_cut heven hq hj hb
      have hbb : b' ≠ b := by rintro rfl; exact hone b' j hj j' hj' hne hb hb'
      exact two_beads hq hcb hbb hj hj' hne hb hb' (fun i hi hij => hone b j hj i hi hij hb)
        (fun i hi hij => hone b' j' hj' i hi hij hb')
  obtain ⟨p', hp', hlt⟩ := smaller
  exact Nat.find_min hex (hcard ▸ hlt) ⟨p', hp', rfl⟩

/-! ### Step 1: cuts at arbitrary places -/

/-- The length of the bead `b` to the left of `t`. -/
noncomputable def filled (b : ℕ) (t : ℝ) : ℝ := ∫ s in (b : ℝ)..(b + 1), if s ≤ t then (1 : ℝ) else 0

lemma integrable_ind (t x y : ℝ) :
    IntervalIntegrable (fun s => if s ≤ t then (1 : ℝ) else 0) volume x y := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
    (Measurable.ite measurableSet_Iic measurable_const measurable_const).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => ?_)
  change ‖(if s ≤ t then (1 : ℝ) else 0)‖ ≤ ‖(1 : ℝ)‖
  split_ifs <;> simp

lemma filled_eq (b : ℕ) (t : ℝ) : filled b t = max 0 (min (b + 1 : ℝ) t - b) := by
  have h : (fun s : ℝ => if s ≤ t then (1 : ℝ) else 0) = (Iic t).indicator 1 := by
    ext s; simp [indicator, mem_Iic]
  rw [filled, integral_of_le (by linarith), h, integral_indicator_one measurableSet_Iic,
    measureReal_restrict_apply measurableSet_Iic, inter_comm, Ioc_inter_Iic, Real.volume_real_Ioc,
    max_comm]

lemma continuous_filled (b : ℕ) : Continuous (filled b) := by
  rw [show filled b = fun t => max 0 (min (b + 1 : ℝ) t - b) from funext (filled_eq b)]
  fun_prop

/-- The first `j` lengths `n u_l²` together. -/
noncomputable def place (n : ℕ) (u : ℕ → ℝ) (j : ℕ) : ℝ := n * ∑ l ∈ Finset.range j, u l ^ 2

/-- The owner of the `j`-th piece. -/
noncomputable def sign (x : ℝ) : ℝ := if x < 0 then -1 else 1

lemma sign_eq (x : ℝ) : sign x = 1 ∨ sign x = -1 := by unfold sign; split_ifs <;> simp

lemma place_mono (n : ℕ) (u : ℕ → ℝ) : Monotone (place n u) := by
  intro i j h
  unfold place
  gcongr

/-- The owner jumps exactly where consecutive pieces have different signs, so the division into
intervals with signs is given by such cuts. -/
lemma alternate {a e : ℕ → ℝ} (ha : Monotone a) (h0 : a 0 = 0) (he : ∀ j, e j = 1 ∨ e j = -1)
    (k : ℕ) {s : ℝ} (hs : 0 < s) (hs' : s ≤ a (k + 1)) :
    owner ((Finset.range k).filter fun j => e j ≠ e (j + 1)) (fun j => a (j + 1)) s =
      e 0 * ∑ j ∈ Finset.range (k + 1),
        e j * ((if s ≤ a (j + 1) then 1 else 0) - if s ≤ a j then 1 else 0) := by
  classical
  -- the piece `J` that contains `s`
  have hex : ∃ J, s ≤ a (J + 1) := ⟨k, hs'⟩
  set J := Nat.find hex with hJ
  have hJ1 : s ≤ a (J + 1) := Nat.find_spec hex
  have hJk : J ≤ k := Nat.find_min' hex hs'
  have hJ0 : a J < s := by
    rcases Nat.eq_zero_or_pos J with h | h
    · rw [h, h0]; exact hs
    · have := Nat.find_min hex (m := J - 1) (by omega)
      rw [Nat.sub_add_cancel h] at this; exact not_le.1 this
  have sq : ∀ j, e j * e j = 1 := fun j => by rcases he j with h | h <;> simp [h]
  have tele : ∀ J, ∏ j ∈ Finset.range J, e j * e (j + 1) = e 0 * e J := by
    intro J
    induction J with
    | zero => simp [sq]
    | succ J ih =>
      rw [Finset.prod_range_succ, ih]
      linear_combination (e 0 * e (J + 1)) * sq J
  have left : owner ((Finset.range k).filter fun j => e j ≠ e (j + 1)) (fun j => a (j + 1)) s =
      ∏ j ∈ Finset.range J, e j * e (j + 1) := by
    unfold owner
    rw [Finset.prod_filter, ← Finset.prod_subset (Finset.range_mono hJk)]
    · refine Finset.prod_congr rfl fun j hj => ?_
      have h1 : a (j + 1) < s := (ha (by have := Finset.mem_range.1 hj; omega)).trans_lt hJ0
      rw [sg, ite_eq_left h1]
      rcases he j with h | h <;> rcases he (j + 1) with h' | h' <;> norm_num [h, h']
    · intro j _ hj
      have h1 : s ≤ a (j + 1) := hJ1.trans (ha
        (Nat.succ_le_succ (Nat.le_of_not_lt fun h => hj (Finset.mem_range.2 h))))
      rw [sg, ite_eq_right (not_lt.2 h1), ite_self]
  rw [left, tele, Finset.sum_eq_single J]
  · rw [ite_eq_left hJ1, ite_eq_right (not_le.2 hJ0)]; ring
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · have h1 : a (j + 1) < s := (ha (by omega)).trans_lt hJ0
      have h2 : a j < s := (ha (by omega)).trans_lt hJ0
      rw [ite_eq_right (not_le.2 h1), ite_eq_right (not_le.2 h2)]; ring
    · have h1 : s ≤ a (j + 1) := hJ1.trans (ha (by omega))
      have h2 : s ≤ a j := hJ1.trans (ha (by omega))
      rw [ite_eq_left h1, ite_eq_left h2]; ring
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- The coordinates of a point, continued by `0`. -/
noncomputable def coord (u : EuclideanSpace ℝ (Fin (k + 1))) (l : ℕ) : ℝ :=
  if h : l < k + 1 then u ⟨l, h⟩ else 0

/-- `g_i(u)`: the length of the kind `i` for the first thief minus that for the second one. -/
noncomputable def g (c : Fin n → Fin k) (u : EuclideanSpace ℝ (Fin (k + 1))) (i : Fin k) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), sign (coord u j) *
    ∑ b with c b = i, (filled b (place n (coord u) (j + 1)) - filled b (place n (coord u) j))

lemma continuous_coord (l : ℕ) :
    Continuous fun u : EuclideanSpace ℝ (Fin (k + 1)) => coord u l := by
  unfold coord
  split_ifs
  · fun_prop
  · fun_prop

/-- `g_i` is continuous: a piece whose coordinate changes its sign has the length `0` then. -/
lemma continuous_g (c : Fin n → Fin k) (i : Fin k) : Continuous fun u => g c u i := by
  refine continuous_finsetSum _ fun j _ => ?_
  have cpl : ∀ j, Continuous fun u : EuclideanSpace ℝ (Fin (k + 1)) => place n (coord u) j := by
    intro j
    have h : Continuous fun u : EuclideanSpace ℝ (Fin (k + 1)) =>
        ∑ l ∈ Finset.range j, coord u l ^ 2 := by
      refine continuous_finsetSum _ fun l _ => ?_
      have := continuous_coord (k := k) l
      fun_prop
    exact continuous_const.mul h
  have clen : Continuous fun u : EuclideanSpace ℝ (Fin (k + 1)) =>
      ∑ b with c b = i, (filled b (place n (coord u) (j + 1)) - filled b (place n (coord u) j)) :=
    continuous_finsetSum _ fun b _ =>
      ((continuous_filled b).comp (cpl _)).sub ((continuous_filled b).comp (cpl _))
  rw [continuous_iff_continuousAt]
  intro u
  by_cases h : coord u j = 0
  · have hz : ∑ b with c b = i,
        (filled b (place n (coord u) (j + 1)) - filled b (place n (coord u) j)) = 0 := by
      have : place n (coord u) (j + 1) = place n (coord u) j := by
        simp [place, Finset.sum_range_succ, h]
      simp [this]
    rw [ContinuousAt, hz, mul_zero]
    refine squeeze_zero_norm (fun v => ?_) (by
      have := (clen.norm).tendsto u
      rwa [hz, norm_zero] at this)
    rw [norm_mul]
    rcases sign_eq (coord v j) with h | h <;> simp [h]
  · refine ContinuousAt.mul ?_ clen.continuousAt
    have cj := (continuous_coord (k := k) j).continuousAt (x := u)
    rcases lt_or_gt_of_ne h with h | h
    · refine (continuousAt_const (y := (-1 : ℝ))).congr ?_
      filter_upwards [cj.eventually_lt continuousAt_const h] with v hv
      change (-1 : ℝ) = sign (coord v j)
      rw [sign, ite_eq_left hv]
    · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
      filter_upwards [continuousAt_const.eventually_lt cj h] with v hv
      change (1 : ℝ) = sign (coord v j)
      rw [sign, ite_eq_right (not_lt.2 (le_of_lt hv))]

lemma coord_neg (u : EuclideanSpace ℝ (Fin (k + 1))) (l : ℕ) : coord (-u) l = -coord u l := by
  unfold coord; split_ifs <;> simp

/-- `g_i(-u) = -g_i(u)`. -/
lemma g_neg (c : Fin n → Fin k) (u : EuclideanSpace ℝ (Fin (k + 1))) (i : Fin k) :
    g c (-u) i = -g c u i := by
  have hp : ∀ j, place n (coord (-u)) j = place n (coord u) j := fun j => by
    simp [place, coord_neg]
  unfold g
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [hp, coord_neg]
  by_cases h : coord u j = 0
  · have : place n (coord u) (j + 1) = place n (coord u) j := by
      simp [place, Finset.sum_range_succ, h]
    simp [this]
  · have : sign (-coord u j) = -sign (coord u j) := by
      rcases lt_or_gt_of_ne h with h | h
      · rw [sign, sign, ite_eq_right (by linarith), ite_eq_left h, neg_neg]
      · rw [sign, sign, ite_eq_left (by linarith), ite_eq_right (by linarith)]
    rw [this]; ring

/-- **Step 1.** One can cut the interval at most `k` times and distribute the pieces such that both
thieves obtain the same length of each kind. -/
lemma step1 (hk : 1 ≤ k) (c : Fin n → Fin k) :
    ∃ (S : Finset ℕ) (p : ℕ → ℝ), S.card ≤ k ∧ Fair c S p := by
  classical
  obtain ⟨u, hu⟩ := BorsukUlam.borsuk_ulam k hk (fun u => WithLp.toLp 2 (g c u.1))
    ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => (continuous_g c i).comp continuous_subtypeVal))
  have zero : ∀ i, g c u.1 i = 0 := by
    intro i
    have : g c u.1 i = g c (-u.1) i := congrArg (fun v : EuclideanSpace ℝ (Fin k) => v i) hu
    rw [g_neg] at this; linarith
  set v := coord u.1 with hv
  set a := place n v with ha
  set e : ℕ → ℝ := fun j => sign (v j) with he
  have a0 : a 0 = 0 := by simp [ha, place]
  have ak : a (k + 1) = n := by
    have h1 : ∑ l ∈ Finset.range (k + 1), v l ^ 2 = 1 := by
      have h2 : ‖u.1‖ = 1 := by simp
      rw [Finset.sum_range]
      have h3 := EuclideanSpace.real_norm_sq_eq u.1
      rw [h2, one_pow] at h3
      rw [h3]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [hv, coord, l.2]
    rw [ha, place, h1, mul_one]
  refine ⟨(Finset.range k).filter fun j => e j ≠ e (j + 1), fun j => a (j + 1),
    (Finset.card_filter_le _ _).trans (by simp), fun i => ?_⟩
  have key : ∀ b : Fin n, part ((Finset.range k).filter fun j => e j ≠ e (j + 1))
      (fun j => a (j + 1)) b =
      e 0 * ∑ j ∈ Finset.range (k + 1), e j * (filled b (a (j + 1)) - filled b (a j)) := by
    intro b
    unfold part
    rw [congr_inside (by linarith) (g := fun s => e 0 * ∑ j ∈ Finset.range (k + 1),
        e j * ((if s ≤ a (j + 1) then 1 else 0) - if s ≤ a j then 1 else 0)) fun s hs => ?_]
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
      · congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [intervalIntegral.integral_const_mul,
          integral_sub (integrable_ind _ _ _) (integrable_ind _ _ _)]
        rfl
      · intro j _
        exact ((integrable_ind _ _ _).sub (integrable_ind _ _ _)).const_mul _
    · refine alternate (place_mono n v) a0 (fun j => sign_eq _) k
        ((Nat.cast_nonneg _).trans_lt hs.1) ?_
      have : ((b : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast b.2
      rw [show place n v (k + 1) = n from ak]; linarith [hs.2]
  unfold diff
  simp_rw [key]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have := zero i
  unfold g at this
  simp_rw [← Finset.mul_sum]
  rw [this, mul_zero]

/-! ### The theorem -/

/-- `geo.discrete.necklace.proof` (Goldberg and West). A necklace has the beads `0, …, n - 1` of
`k ≥ 1` kinds, where `c b` is the kind of the bead `b`, and an even number of each kind. There are a
set `C` of at most `k` places between beads (`m ∈ C` is the place between the beads `m - 1` and `m`)
and a distribution to two thieves that is constant on the pieces between these cuts, such that both
obtain the same number of beads of each kind. -/
theorem necklace (hk : 1 ≤ k) (c : Fin n → Fin k)
    (heven : ∀ i, Even (Finset.univ.filter fun b => c b = i).card) :
    ∃ (C : Finset ℕ) (thief : Fin n → Bool), C ⊆ Finset.Ioo 0 n ∧ C.card ≤ k ∧
      (∀ b b' : Fin n, (b' : ℕ) = b + 1 → (b' : ℕ) ∉ C → thief b = thief b') ∧
      ∀ i, (Finset.univ.filter fun b => c b = i ∧ thief b = true).card =
        (Finset.univ.filter fun b => c b = i ∧ thief b = false).card := by
  classical
  obtain ⟨S, p, hS, hf⟩ := step1 hk c
  obtain ⟨q, hq, hin⟩ := step2 heven hf
  let C := (Finset.Ioo 0 n).filter fun m : ℕ => ∃ j ∈ S, q j = (m : ℝ)
  let o : Fin n → ℝ := fun b => owner S q ((b : ℕ) + 1 / 2)
  have ho : ∀ b, o b = 1 ∨ o b = -1 := fun b => owner_eq _ _ _
  refine ⟨C, fun b => decide (o b = 1), Finset.filter_subset _ _, ?_, fun b b' hb hC => ?_,
    fun i => ?_⟩
  · refine le_trans ?_ hS
    have : C ⊆ S.image fun j => ⌊q j⌋₊ := by
      intro m hm
      obtain ⟨j, hj, e⟩ := (Finset.mem_filter.1 hm).2
      exact Finset.mem_image.2 ⟨j, hj, by simp [e]⟩
    exact (Finset.card_le_card this).trans Finset.card_image_le
  · have hb1 : ((b' : ℕ) : ℝ) = (b : ℕ) + 1 := by exact_mod_cast hb
    have : o b = o b' := by
      -- no cut between the centres of the two beads
      refine Finset.prod_congr rfl fun j hj => ?_
      have h1 := hin j hj b
      have h2 := hin j hj b'
      have h3 : q j ≠ (b' : ℕ) := fun h => hC (Finset.mem_filter.2
        ⟨Finset.mem_Ioo.2 ⟨by omega, b'.2⟩, j, hj, h⟩)
      unfold In at h1 h2
      have h4 : q j ≤ (b : ℕ) ∨ ((b : ℕ) : ℝ) + 2 ≤ q j := by
        by_contra hcon
        push Not at hcon
        rcases lt_trichotomy (q j) (b' : ℕ) with h | h | h
        · exact h1 ⟨hcon.1, by linarith⟩
        · exact h3 h
        · exact h2 ⟨h, by linarith [hcon.2]⟩
      rcases h4 with h | h
      · simp only [sg]
        rw [ite_eq_left (by linarith), ite_eq_left (by linarith)]
      · simp only [sg]
        rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
    simp [this]
  · have h := hq i
    unfold diff at h
    have e : ∀ b : Fin n, part S q b = (if o b = 1 then 1 else 0) - if o b = 1 then 0 else 1 := by
      intro b
      rw [part_whole fun j hj => hin j hj b]
      change o b = _
      rcases ho b with h | h
      · simp [h]
      · rw [h]; norm_num
    simp_rw [e] at h
    rw [Finset.sum_sub_distrib, sub_eq_zero] at h
    have e2 : ∀ b : Fin n, (if o b = 1 then (0 : ℝ) else 1) = if ¬ o b = 1 then 1 else 0 :=
      fun b => by split_ifs <;> rfl
    simp_rw [e2] at h
    rw [Finset.sum_boole, Finset.sum_boole, Finset.filter_filter, Finset.filter_filter] at h
    simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    exact_mod_cast h

end Arche.Lessons.DiscreteGeometry.Necklace
