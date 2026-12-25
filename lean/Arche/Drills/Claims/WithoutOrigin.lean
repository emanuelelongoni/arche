import Arche.Lessons.First.G1Affine.Determined
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

set_option autoImplicit false

/-! Certificates for what the assignments in `library/inquiries/affine.yaml` assert. -/

namespace Arche.Drills.Claims.WithoutOrigin

/-! ### Three cards that go together -/

/-- A card with the properties `ι`, named by one remainder modulo `3` for each property. For the pack
of the game `ι` is `Fin 4`. -/
abbrev Card (ι : Type*) : Type _ := ι → ZMod 3

/-- The rule of the game: in each property the three cards are all equal or all different. -/
def GoTogether {ι : Type*} (x y z : Card ι) : Prop :=
  ∀ i, (x i = y i ∧ y i = z i) ∨ (x i ≠ y i ∧ y i ≠ z i ∧ x i ≠ z i)

/-- The line through `p` with the direction `v`. -/
def lineOf {ι : Type*} (p v : Card ι) : Set (Card ι) := {q | ∃ t : ZMod 3, q = p + t • v}

/-- No three different cards of the set go together. -/
def NoThree {ι : Type*} (S : Finset (Card ι)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → y ≠ z → x ≠ z → ¬ GoTogether x y z

/-- The rearrangement `σ` carries cards that go together to cards that go together. -/
def Keeps {ι : Type*} (σ : Equiv.Perm (Card ι)) : Prop :=
  ∀ x y z, x ≠ y → y ≠ z → x ≠ z → GoTogether x y z → GoTogether (σ x) (σ y) (σ z)

section Cards

variable {ι : Type*}

theorem go_iff (x y z : Card ι) : GoTogether x y z ↔ x + y + z = 0 := by
  have key : ∀ a b c : ZMod 3, (a = b ∧ b = c) ∨ (a ≠ b ∧ b ≠ c ∧ a ≠ c) ↔ a + b + c = 0 := by
    decide
  rw [funext_iff]
  exact forall_congr' fun i => key _ _ _

theorem three_zero (x : Card ι) : x + x + x = 0 := by
  funext i
  exact (by decide : ∀ a : ZMod 3, a + a + a = 0) (x i)

/-- The card that completes two different cards is different from both. -/
theorem third_ne {x y z : Card ι} (h : x + y + z = 0) (hxy : x ≠ y) : y ≠ z ∧ x ≠ z := by
  constructor
  · rintro rfl
    exact hxy (add_right_cancel (b := y) (add_right_cancel (b := y) (h.trans (three_zero y).symm)))
  · rintro rfl
    refine hxy (add_left_cancel (a := x) (add_right_cancel (b := x) ?_))
    rw [h, three_zero]

theorem go_line {x y z : Card ι} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    (GoTogether x y z ↔ ∃ p v, v ≠ 0 ∧ x ∈ lineOf p v ∧ y ∈ lineOf p v ∧ z ∈ lineOf p v) ∧
    (GoTogether x y z ↔ ∃ p v, v ≠ 0 ∧ lineOf p v = {x, y, z}) := by
  have h1 : GoTogether x y z → ∃ p v, v ≠ 0 ∧ lineOf p v = {x, y, z} := by
    intro h
    rw [go_iff] at h
    have hz : z = x + (2 : ZMod 3) • (y - x) := by
      funext i
      have := congrFun h i
      exact (by decide : ∀ a b c : ZMod 3, a + b + c = 0 → c = a + 2 * (b - a)) _ _ _ this
    refine ⟨x, y - x, sub_ne_zero.2 hxy.symm, ?_⟩
    ext q
    simp only [lineOf, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨t, rfl⟩
      rcases (by decide : ∀ t : ZMod 3, t = 0 ∨ t = 1 ∨ t = 2) t with rfl | rfl | rfl
      · simp
      · simp
      · exact Or.inr (Or.inr hz.symm)
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨2, hz⟩
  have h2 : (∃ p v, v ≠ 0 ∧ x ∈ lineOf p v ∧ y ∈ lineOf p v ∧ z ∈ lineOf p v) →
      GoTogether x y z := by
    rintro ⟨p, v, -, ⟨r, rfl⟩, ⟨s, rfl⟩, ⟨t, rfl⟩⟩
    have hrs : r ≠ s := fun h => hxy (by rw [h])
    have hst : s ≠ t := fun h => hyz (by rw [h])
    have hrt : r ≠ t := fun h => hxz (by rw [h])
    rw [go_iff]
    funext i
    exact (by decide : ∀ r s t : ZMod 3, r ≠ s → s ≠ t → r ≠ t → ∀ p v : ZMod 3,
      p + r * v + (p + s * v) + (p + t * v) = 0) r s t hrs hst hrt (p i) (v i)
  have h3 : (∃ p v, v ≠ 0 ∧ lineOf p v = {x, y, z}) →
      ∃ p v, v ≠ 0 ∧ x ∈ lineOf p v ∧ y ∈ lineOf p v ∧ z ∈ lineOf p v := by
    rintro ⟨p, v, hv, h⟩
    exact ⟨p, v, hv, by simp [h]⟩
  exact ⟨⟨fun h => h3 (h1 h), h2⟩, ⟨h1, fun h => h2 (h3 h)⟩⟩

/-- Among any five of the nine cards there are three that go together. -/
theorem five : ∀ S ∈ (Finset.univ : Finset (Card (Fin 2))).powersetCard 5,
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ x + y + z = 0 := by
  decide +kernel

/-- Four of the nine cards without three that go together. -/
def four : Finset (Card (Fin 2)) := {![0, 0], ![0, 1], ![1, 0], ![1, 1]}

theorem four_free : ∀ x ∈ four, ∀ y ∈ four, ∀ z ∈ four, x ≠ y → x + y + z ≠ 0 := by decide +kernel

/-- Twenty of the 81 cards. -/
def twenty : Finset (Card (Fin 4)) :=
  {![0, 0, 1, 0], ![0, 0, 1, 1], ![0, 0, 2, 0], ![0, 0, 2, 2], ![0, 1, 1, 2], ![0, 1, 2, 1],
    ![0, 2, 1, 2], ![0, 2, 2, 1], ![1, 0, 2, 0], ![1, 0, 2, 1], ![1, 1, 0, 1], ![1, 1, 1, 0],
    ![1, 2, 2, 0], ![1, 2, 2, 1], ![2, 0, 1, 0], ![2, 0, 1, 2], ![2, 1, 1, 0], ![2, 1, 1, 2],
    ![2, 2, 0, 2], ![2, 2, 2, 0]}

theorem twenty_free : ∀ x ∈ twenty, ∀ y ∈ twenty, x ≠ y → -(x + y) ∉ twenty := by decide +kernel

/-- Rearrangements that keep the cards that go together are the maps `x ↦ L x + b`. -/
theorem keeps_iff (σ : Equiv.Perm (Card ι)) :
    Keeps σ ↔ ∃ (L : Card ι ≃ₗ[ZMod 3] Card ι) (b : Card ι), ∀ x, σ x = L x + b := by
  constructor
  · intro h
    have h1 : ∀ x y z, x + y + z = 0 → σ x + σ y + σ z = 0 := by
      intro x y z hz
      by_cases hxy : x = y
      · subst hxy
        obtain rfl : x = z := add_left_cancel (hz.trans (three_zero x).symm) |>.symm
        exact three_zero _
      · obtain ⟨h2, h3⟩ := third_ne hz hxy
        exact (go_iff _ _ _).1 (h x y z hxy h2 h3 ((go_iff _ _ _).2 hz))
    have hneg : ∀ x, σ (-x) = -(σ x) - σ 0 := by
      intro x
      have := h1 x (-x) 0 (by simp)
      linear_combination this
    have hadd : ∀ x y, σ (x + y) = σ x + σ y - σ 0 := by
      intro x y
      have h2 := h1 x y (-(x + y)) (by simp)
      rw [hneg] at h2
      linear_combination -h2
    let g : Card ι →+ Card ι :=
      { toFun := fun x => σ x - σ 0
        map_zero' := sub_self _
        map_add' := fun x y => by rw [hadd]; abel }
    have hg : Function.Bijective (g.toZModLinearMap 3) :=
      ⟨fun x y e => σ.injective (sub_left_injective e), fun y =>
        ⟨σ.symm (y + σ 0), by simp [g]⟩⟩
    exact ⟨LinearEquiv.ofBijective _ hg, σ 0, fun x => (sub_add_cancel (σ x) (σ 0)).symm⟩
  · rintro ⟨L, b, h⟩ x y z - - - hg
    rw [go_iff] at hg ⊢
    rw [h, h, h]
    calc L x + b + (L y + b) + (L z + b) = L (x + y + z) + (b + b + b) := by
          rw [map_add, map_add]; abel
      _ = 0 := by rw [hg, map_zero, three_zero, add_zero]

theorem card_keeps : Nat.card {σ : Equiv.Perm (Card (Fin 2)) // Keeps σ} = 432 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  let φ : (Card (Fin 2) ≃ₗ[ZMod 3] Card (Fin 2)) × Card (Fin 2) →
      {σ : Equiv.Perm (Card (Fin 2)) // Keeps σ} := fun x =>
    ⟨x.1.toEquiv.trans (Equiv.addRight x.2), (keeps_iff _).2 ⟨x.1, x.2, fun _ => rfl⟩⟩
  have hφ : Function.Bijective φ := by
    constructor
    · rintro ⟨L, b⟩ ⟨L', b'⟩ h
      have h1 : ∀ x, L x + b = L' x + b' := fun x => Equiv.congr_fun (congrArg Subtype.val h) x
      have hb : b = b' := by simpa using h1 0
      subst hb
      exact Prod.ext (LinearEquiv.ext fun x => add_right_cancel (h1 x)) rfl
    · rintro ⟨σ, hσ⟩
      obtain ⟨L, b, h⟩ := (keeps_iff σ).1 hσ
      exact ⟨(L, b), Subtype.ext (Equiv.ext fun x => (h x).symm)⟩
  have h1 : Nat.card (Card (Fin 2) ≃ₗ[ZMod 3] Card (Fin 2)) = 48 := by
    rw [← Nat.card_congr (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 3)
      (Card (Fin 2))).toEquiv, ← Nat.card_congr (Matrix.GeneralLinearGroup.toLin
      (n := Fin 2) (R := ZMod 3)).toEquiv, Matrix.card_GL_field]
    simp [Fin.prod_univ_two]
  rw [← Nat.card_congr (Equiv.ofBijective φ hφ), Nat.card_prod, h1, Nat.card_eq_fintype_card]
  simp

end Cards

/-- Assignment `cards`: its questions and the first sentence of its note. For cards with any
properties of three values each: "go together" is the equation `x + y + z = 0`, and three different
cards go together exactly if they are the three points of a line. Two different cards are completed by
exactly one card, and it is different from both. With four properties there are `81` cards. With two
properties the largest number of cards without three that go together is `4`. The rearrangements that
keep the cards that go together are exactly the maps `x ↦ L x + b` with a bijective linear map `L`,
and for the nine cards there are `432` of them. With four properties there are `20` cards without three
that go together. That there are never `21` is the theorem which the note quotes; it is not proved
here. -/
theorem cards :
    (∀ (ι : Type*) (x y z : Card ι), GoTogether x y z ↔ x + y + z = 0) ∧
    (∀ (ι : Type*) (x y z : Card ι), x ≠ y → y ≠ z → x ≠ z →
      (GoTogether x y z ↔ ∃ p v, v ≠ 0 ∧ x ∈ lineOf p v ∧ y ∈ lineOf p v ∧ z ∈ lineOf p v) ∧
      (GoTogether x y z ↔ ∃ p v, v ≠ 0 ∧ lineOf p v = {x, y, z})) ∧
    (∀ (ι : Type*) (x y : Card ι), x ≠ y →
      ∃ z, GoTogether x y z ∧ z ≠ x ∧ z ≠ y ∧ ∀ z', GoTogether x y z' → z' = z) ∧
    Fintype.card (Card (Fin 4)) = 81 ∧ Fintype.card (Card (Fin 2)) = 9 ∧
    IsGreatest {n | ∃ S : Finset (Card (Fin 2)), NoThree S ∧ S.card = n} 4 ∧
    (∀ (ι : Type*) (σ : Equiv.Perm (Card ι)),
      Keeps σ ↔ ∃ (L : Card ι ≃ₗ[ZMod 3] Card ι) (b : Card ι), ∀ x, σ x = L x + b) ∧
    Nat.card {σ : Equiv.Perm (Card (Fin 2)) // Keeps σ} = 432 ∧
    ∃ S : Finset (Card (Fin 4)), NoThree S ∧ S.card = 20 := by
  refine ⟨fun ι => go_iff, fun ι x y z => go_line, fun ι x y hxy => ?_, by simp, by simp,
    ⟨⟨four, ?_, by decide⟩, ?_⟩, fun ι => keeps_iff, card_keeps, twenty, ?_, by decide +kernel⟩
  · have h : x + y + -(x + y) = 0 := by abel
    obtain ⟨h1, h2⟩ := third_ne h hxy
    refine ⟨_, (go_iff _ _ _).2 h, h2.symm, h1.symm, fun z' hz => ?_⟩
    exact add_left_cancel (((go_iff _ _ _).1 hz).trans h.symm)
  · intro x hx y hy z hz hxy _ _ h
    exact four_free x hx y hy z hz hxy ((go_iff _ _ _).1 h)
  · rintro n ⟨S, hS, rfl⟩
    by_contra! h
    obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (show 5 ≤ S.card from h)
    obtain ⟨x, hx, y, hy, z, hz, hxy, e⟩ :=
      five T (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hT⟩)
    obtain ⟨h1, h2⟩ := third_ne e hxy
    exact hS x (hTS hx) y (hTS hy) z (hTS hz) hxy h1 h2 ((go_iff _ _ _).2 e)
  · intro x hx y hy z hz hxy _ _ h
    have e := (go_iff _ _ _).1 h
    exact twenty_free x hx y hy hxy (neg_eq_of_add_eq_zero_right e ▸ hz)

/-! ### Honest formulas -/

/-- `F` is honest, in the words of the assignment: for all `a > 0` and all `b`. -/
def Honest {n : ℕ} (F : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → ∀ x, F (fun i => a * x i + b) = a * F x + b

/-- The same for all `a` that are not zero. -/
def HonestAll {n : ℕ} (F : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ a b : ℝ, a ≠ 0 → ∀ x, F (fun i => a * x i + b) = a * F x + b

theorem HonestAll.honest {n : ℕ} {F : (Fin n → ℝ) → ℝ} (h : HonestAll F) : Honest F :=
  fun a b ha => h a b ha.ne'

/-- The formula of the first degree with the weights `w` and the constant term `c`. -/
def weighted {n : ℕ} (c : ℝ) (w : Fin n → ℝ) (x : Fin n → ℝ) : ℝ := c + ∑ i, w i * x i

/-- The mean. -/
noncomputable def mean {n : ℕ} (x : Fin n → ℝ) : ℝ := (∑ i, x i) / n

/-- The largest value. -/
def largest {m : ℕ} (x : Fin (m + 1) → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty x

/-- The smallest value. -/
def smallest {m : ℕ} (x : Fin (m + 1) → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty x

/-- The middle one of an odd number of values: sort them, and take the one with as many places before
it as after it. -/
noncomputable def middle {k : ℕ} (x : Fin (2 * k + 1) → ℝ) : ℝ :=
  x (Tuple.sort x ⟨k, by omega⟩)

/-- The square root of the mean of the squares. -/
noncomputable def rootMeanSquare {n : ℕ} (x : Fin n → ℝ) : ℝ := √((∑ i, x i ^ 2) / n)

/-- The standard deviation. -/
noncomputable def deviation {n : ℕ} (x : Fin n → ℝ) : ℝ := √((∑ i, (x i - mean x) ^ 2) / n)

theorem largest_spec {m : ℕ} (x : Fin (m + 1) → ℝ) : IsGreatest (Set.range x) (largest x) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  exact ⟨⟨i, hi.symm⟩, by rintro _ ⟨j, rfl⟩; exact Finset.le_sup' x (Finset.mem_univ j)⟩

theorem smallest_spec {m : ℕ} (x : Fin (m + 1) → ℝ) : IsLeast (Set.range x) (smallest x) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
  exact ⟨⟨i, hi.symm⟩, by rintro _ ⟨j, rfl⟩; exact Finset.inf'_le x (Finset.mem_univ j)⟩

theorem extreme_scale {m : ℕ} (a b : ℝ) (x : Fin (m + 1) → ℝ) :
    (0 < a → largest (fun i => a * x i + b) = a * largest x + b ∧
      smallest (fun i => a * x i + b) = a * smallest x + b) ∧
    (a < 0 → largest (fun i => a * x i + b) = a * smallest x + b ∧
      smallest (fun i => a * x i + b) = a * largest x + b) := by
  obtain ⟨⟨i, hi⟩, h1⟩ := largest_spec x
  obtain ⟨⟨j, hj⟩, h2⟩ := smallest_spec x
  have h1 : ∀ k, x k ≤ largest x := fun k => h1 ⟨k, rfl⟩
  have h2 : ∀ k, smallest x ≤ x k := fun k => h2 ⟨k, rfl⟩
  have L := largest_spec fun i => a * x i + b
  have S := smallest_spec fun i => a * x i + b
  refine ⟨fun ha => ⟨L.unique ⟨⟨i, by simp only [hi]⟩, ?_⟩, S.unique ⟨⟨j, by simp only [hj]⟩, ?_⟩⟩,
    fun ha => ⟨L.unique ⟨⟨j, by simp only [hj]⟩, ?_⟩, S.unique ⟨⟨i, by simp only [hi]⟩, ?_⟩⟩⟩ <;>
  · rintro _ ⟨k, rfl⟩
    nlinarith [h1 k, h2 k]

theorem middle_honest {k : ℕ} : HonestAll (middle (k := k)) := by
  intro a b ha x
  have hx := Tuple.monotone_sort x
  -- the sorted list of the new values, for `a > 0` and for `a < 0`
  rcases lt_or_gt_of_ne ha with ha | ha
  · have h : Monotone ((fun i => a * x i + b) ∘ (Fin.revPerm.trans (Tuple.sort x))) := by
      intro i j hij
      have := hx (Fin.rev_le_rev.2 hij)
      simp only [Function.comp_apply, Equiv.trans_apply, Fin.revPerm_apply] at this ⊢
      nlinarith
    have e := congrFun (Tuple.comp_sort_eq_comp_iff_monotone.2 h) ⟨k, by omega⟩
    have hr : Fin.rev (⟨k, by omega⟩ : Fin (2 * k + 1)) = ⟨k, by omega⟩ := by
      ext; simp [Fin.val_rev]; omega
    simp only [Function.comp_apply, Equiv.trans_apply, Fin.revPerm_apply, hr] at e
    exact e.symm
  · have h : Monotone ((fun i => a * x i + b) ∘ Tuple.sort x) := by
      intro i j hij
      have := hx hij
      simp only [Function.comp_apply] at this ⊢
      nlinarith
    exact (congrFun (Tuple.comp_sort_eq_comp_iff_monotone.2 h) ⟨k, by omega⟩).symm

/-- A formula of the first degree is honest exactly if it has no constant term and its weights have
the sum `1`, and then it is honest for all `a ≠ 0`. -/
theorem weighted_honest {n : ℕ} (c : ℝ) (w : Fin n → ℝ) :
    (Honest (weighted c w) ↔ c = 0 ∧ ∑ i, w i = 1) ∧
    (HonestAll (weighted c w) ↔ c = 0 ∧ ∑ i, w i = 1) := by
  have h1 : Honest (weighted c w) → c = 0 ∧ ∑ i, w i = 1 := by
    intro h
    have e1 := h 2 0 (by norm_num) (fun _ => 0)
    have e2 := h 1 1 (by norm_num) (fun _ => 0)
    simp [weighted] at e1 e2
    exact ⟨by linarith, e2⟩
  have h2 : c = 0 ∧ ∑ i, w i = 1 → HonestAll (weighted c w) := by
    rintro ⟨rfl, hw⟩ a b - x
    have : ∑ i, w i * (a * x i + b) = a * ∑ i, w i * x i + (∑ i, w i) * b := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [weighted, this, hw]
    ring
  exact ⟨⟨h1, fun h => (h2 h).honest⟩, ⟨fun h => h1 h.honest, h2⟩⟩

theorem mean_eq {n : ℕ} : (mean : (Fin n → ℝ) → ℝ) = weighted 0 fun _ => 1 / (n : ℝ) := by
  funext x
  rw [mean, weighted, ← Finset.mul_sum]
  ring

theorem mean_honest {m : ℕ} : HonestAll (mean (n := m + 1)) := by
  rw [mean_eq]
  refine (weighted_honest _ _).2.2 ⟨rfl, ?_⟩
  have : ((m : ℝ) + 1) ≠ 0 := by positivity
  simp [this]

/-- Assignment `honest`, its first part. Honest are the mean, the largest value, the middle one of an
odd number of values, half of the largest plus half of the smallest, and `x₁ + x₂ - x₃`. The square
root of the mean of the squares is not honest, for no number `n ≥ 1` of values. If `a` may also be
negative, one thing changes: the largest value is not honest any more when there are at least two
values. (For one value the largest value is this value.) -/
theorem honest_list :
    (∀ m : ℕ, HonestAll (mean (n := m + 1))) ∧
    (∀ m : ℕ, Honest (largest (m := m))) ∧ (∀ m : ℕ, ¬ HonestAll (largest (m := m + 1))) ∧
    (∀ k : ℕ, HonestAll (middle (k := k))) ∧
    (∀ m : ℕ, HonestAll fun x : Fin (m + 1) → ℝ => 1 / 2 * largest x + 1 / 2 * smallest x) ∧
    (∀ m : ℕ, ¬ Honest (rootMeanSquare (n := m + 1))) ∧
    HonestAll (fun x : Fin 3 → ℝ => x 0 + x 1 - x 2) := by
  refine ⟨fun m => mean_honest, fun m a b ha x => ((extreme_scale a b x).1 ha).1, fun m h => ?_,
    fun k => middle_honest, fun m a b ha x => ?_, fun m h => ?_, fun a b _ x => by ring⟩
  · have e := h (-1) 0 (by norm_num) (fun i => if i = 0 then 1 else 0)
    rw [((extreme_scale (-1) 0 _).2 (by norm_num)).1] at e
    have h1 : largest (fun i : Fin (m + 1 + 1) => if i = 0 then (1 : ℝ) else 0) = 1 :=
      (largest_spec _).unique ⟨⟨0, by simp⟩, by rintro _ ⟨k, rfl⟩; dsimp only; split_ifs <;> norm_num⟩
    have h2 : smallest (fun i : Fin (m + 1 + 1) => if i = 0 then (1 : ℝ) else 0) = 0 :=
      (smallest_spec _).unique ⟨⟨1, by simp⟩, by rintro _ ⟨k, rfl⟩; dsimp only; split_ifs <;> norm_num⟩
    rw [h1, h2] at e
    norm_num at e
  · rcases lt_or_gt_of_ne ha with ha | ha
    · dsimp only
      rw [((extreme_scale a b x).2 ha).1, ((extreme_scale a b x).2 ha).2]
      ring
    · dsimp only
      rw [((extreme_scale a b x).1 ha).1, ((extreme_scale a b x).1 ha).2]
      ring
  · have e := h 1 (-2) one_pos (fun _ => 1)
    have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
    simp [rootMeanSquare, hm] at e
    norm_num at e

/-- Assignment `honest`, its second part. The honest formulas of the first degree are exactly the
sums `w₁x₁ + ⋯ + wₙxₙ` with weights of the sum `1` and without a constant term, and the same ones are
honest for all `a ≠ 0`. The smallest value is an honest formula; for three values it is none of these,
and none of the others on the list. -/
theorem honest_first_degree :
    (∀ (n : ℕ) (c : ℝ) (w : Fin n → ℝ), Honest (weighted c w) ↔ c = 0 ∧ ∑ i, w i = 1) ∧
    (∀ (n : ℕ) (c : ℝ) (w : Fin n → ℝ), HonestAll (weighted c w) ↔ c = 0 ∧ ∑ i, w i = 1) ∧
    (∀ m : ℕ, Honest (smallest (m := m))) ∧
    (∀ (c : ℝ) (w : Fin 3 → ℝ), smallest (m := 2) ≠ weighted c w) ∧
    smallest (m := 2) ≠ largest ∧ smallest (m := 2) ≠ middle (k := 1) ∧
    smallest (m := 2) ≠ fun x => 1 / 2 * largest x + 1 / 2 * smallest x := by
  have val : ∀ (x : Fin 3 → ℝ) (i j : Fin 3), (∀ k, x i ≤ x k ∧ x k ≤ x j) →
      smallest (m := 2) x = x i ∧ largest (m := 2) x = x j := fun x i j h =>
    ⟨(smallest_spec x).unique ⟨⟨i, rfl⟩, by rintro _ ⟨k, rfl⟩; exact (h k).1⟩,
      (largest_spec x).unique ⟨⟨j, rfl⟩, by rintro _ ⟨k, rfl⟩; exact (h k).2⟩⟩
  have v := val ![0, 1, 2] 0 2 (by intro k; fin_cases k <;> norm_num)
  refine ⟨fun n c w => (weighted_honest c w).1, fun n c w => (weighted_honest c w).2,
    fun m a b ha x => ((extreme_scale a b x).1 ha).2, fun c w h => ?_, fun h => ?_, fun h => ?_,
    fun h => ?_⟩
  · have e0 := congrFun h ![0, 0, 0]
    have e1 := congrFun h ![0, 1, 1]
    have e2 := congrFun h ![1, 0, 0]
    have e3 := congrFun h ![1, 1, 1]
    rw [(val ![0, 0, 0] 0 0 (by intro k; fin_cases k <;> norm_num)).1] at e0
    rw [(val ![0, 1, 1] 0 1 (by intro k; fin_cases k <;> norm_num)).1] at e1
    rw [(val ![1, 0, 0] 1 0 (by intro k; fin_cases k <;> norm_num)).1] at e2
    rw [(val ![1, 1, 1] 0 0 (by intro k; fin_cases k <;> norm_num)).1] at e3
    simp [weighted, Fin.sum_univ_three] at e0 e1 e2 e3
    linarith
  · have e := congrFun h ![0, 1, 2]
    rw [v.1, v.2] at e
    norm_num at e
  · have e := congrFun h ![0, 1, 2]
    have hm : Monotone (![0, 1, 2] ∘ (1 : Equiv.Perm (Fin 3)) : Fin 3 → ℝ) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    have e2 := congrFun (Tuple.comp_sort_eq_comp_iff_monotone.2 hm) 1
    have e3 : middle (k := 1) ![0, 1, 2] = 1 := by
      change (![0, 1, 2] : Fin 3 → ℝ) (Tuple.sort (![0, 1, 2] : Fin 3 → ℝ) 1) = 1
      simpa using e2.symm
    rw [v.1, e3] at e
    norm_num at e
  · have e := congrFun h ![0, 1, 2]
    rw [v.1, v.2] at e
    norm_num at e

/-- Assignment `honest`, its third part and its note. Every pair of different numbers is reached by
exactly one change of scale with `a > 0` from exactly one of the pairs `0, 1` and `1, 0`. An honest
formula for two values has `F(t, t) = t`, and it is known when `F(0, 1)` and `F(1, 0)` are. These two
numbers may be any numbers `p` and `q`: there is exactly one honest formula for them. It is of the
first degree exactly if `p + q = 1`, and exactly then it is honest for all `a ≠ 0`. -/
theorem honest_two :
    (∀ x y : ℝ, (x < y → (∃! s : ℝ × ℝ, 0 < s.1 ∧ s.1 * 0 + s.2 = x ∧ s.1 * 1 + s.2 = y) ∧
        ¬ ∃ s : ℝ × ℝ, 0 < s.1 ∧ s.1 * 1 + s.2 = x ∧ s.1 * 0 + s.2 = y) ∧
      (y < x → (∃! s : ℝ × ℝ, 0 < s.1 ∧ s.1 * 1 + s.2 = x ∧ s.1 * 0 + s.2 = y) ∧
        ¬ ∃ s : ℝ × ℝ, 0 < s.1 ∧ s.1 * 0 + s.2 = x ∧ s.1 * 1 + s.2 = y)) ∧
    (∀ F : (Fin 2 → ℝ) → ℝ, Honest F → (∀ t, F ![t, t] = t) ∧
      (∀ x y, x < y → F ![x, y] = x + (y - x) * F ![0, 1]) ∧
      (∀ x y, y < x → F ![x, y] = y + (x - y) * F ![1, 0]) ∧
      ((∃ c w, F = weighted c w) ↔ F ![0, 1] + F ![1, 0] = 1) ∧
      (HonestAll F ↔ F ![0, 1] + F ![1, 0] = 1)) ∧
    (∀ p q : ℝ, ∃! F : (Fin 2 → ℝ) → ℝ, Honest F ∧ F ![0, 1] = p ∧ F ![1, 0] = q) := by
  have vec : ∀ a b x y : ℝ, (fun i => a * (![x, y] : Fin 2 → ℝ) i + b) = ![a * x + b, a * y + b] := by
    intro a b x y
    funext i
    fin_cases i <;> rfl
  have eta : ∀ x : Fin 2 → ℝ, x = ![x 0, x 1] := fun x => by
    funext i
    fin_cases i <;> rfl
  have rules : ∀ F : (Fin 2 → ℝ) → ℝ, Honest F → (∀ t, F ![t, t] = t) ∧
      (∀ x y, x < y → F ![x, y] = x + (y - x) * F ![0, 1]) ∧
      (∀ x y, y < x → F ![x, y] = y + (x - y) * F ![1, 0]) := by
    intro F hF
    refine ⟨fun t => ?_, fun x y h => ?_, fun x y h => ?_⟩
    · have := hF 2 (-t) (by norm_num) ![t, t]
      rw [vec, show 2 * t + -t = t by ring] at this
      linarith
    · have := hF (y - x) x (sub_pos.2 h) ![0, 1]
      rw [vec, show (y - x) * 0 + x = x by ring, show (y - x) * 1 + x = y by ring] at this
      linarith
    · have := hF (x - y) y (sub_pos.2 h) ![1, 0]
      rw [vec, show (x - y) * 0 + y = y by ring, show (x - y) * 1 + y = x by ring] at this
      linarith
  refine ⟨fun x y => ⟨fun h => ⟨⟨(y - x, x), ⟨sub_pos.2 h, by ring, by ring⟩, ?_⟩, ?_⟩,
    fun h => ⟨⟨(x - y, y), ⟨sub_pos.2 h, by ring, by ring⟩, ?_⟩, ?_⟩⟩, fun F hF => ?_, fun p q => ?_⟩
  · rintro ⟨a, b⟩ ⟨-, h1, h2⟩
    simp only at h1 h2
    ext <;> simp only <;> linarith
  · rintro ⟨⟨a, b⟩, h0, h1, h2⟩
    simp only at h0 h1 h2
    linarith
  · rintro ⟨a, b⟩ ⟨-, h1, h2⟩
    simp only at h1 h2
    ext <;> simp only <;> linarith
  · rintro ⟨⟨a, b⟩, h0, h1, h2⟩
    simp only at h0 h1 h2
    linarith
  · obtain ⟨h1, h2, h3⟩ := rules F hF
    have lin : F ![0, 1] + F ![1, 0] = 1 → F = weighted 0 ![F ![1, 0], F ![0, 1]] := by
      intro h
      funext x
      rw [eta x]
      generalize x 0 = u
      generalize x 1 = v
      simp only [weighted, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rcases lt_trichotomy u v with h' | rfl | h'
      · rw [h2 u v h']
        linear_combination (-u) * h
      · rw [h1]
        linear_combination (-u) * h
      · rw [h3 u v h']
        linear_combination (-v) * h
    refine ⟨h1, h2, h3, ⟨?_, fun h => ⟨_, _, lin h⟩⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
    · rintro ⟨c, w, rfl⟩
      obtain ⟨rfl, hw⟩ := (weighted_honest c w).1.1 hF
      simp only [Fin.sum_univ_two] at hw
      simp only [weighted, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
    · have := h (-1) 1 (by norm_num) ![0, 1]
      rw [vec, show (-1 : ℝ) * 0 + 1 = 1 by ring, show (-1 : ℝ) * 1 + 1 = 0 by ring] at this
      linarith
    · rw [lin h]
      refine (weighted_honest _ _).2.2 ⟨rfl, ?_⟩
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
  · refine ⟨fun x => if x 0 ≤ x 1 then x 0 + (x 1 - x 0) * p else x 1 + (x 0 - x 1) * q,
      ⟨fun a b ha x => ?_, by norm_num, by norm_num⟩, ?_⟩
    · have e : a * x 0 + b ≤ a * x 1 + b ↔ x 0 ≤ x 1 := by
        constructor
        · intro h
          exact le_of_mul_le_mul_left (by linarith) ha
        · intro h
          nlinarith
      simp only [e]
      split_ifs <;> ring
    · rintro G ⟨hG, hp, hq⟩
      obtain ⟨h1, h2, h3⟩ := rules G hG
      funext x
      conv_lhs => rw [eta x]
      split_ifs with h
      · rcases h.lt_or_eq with h | h
        · rw [h2 _ _ h, hp]
        · rw [h, h1]; ring
      · rw [h3 _ _ (not_le.1 h), hq]

/-- Assignment `honest`, its fourth part. The standard deviation is not honest, but a change of scale
multiplies it by `|a|`, and `b` does not matter. So for `a > 0` it changes as a shift does. -/
theorem honest_deviation (m : ℕ) :
    ¬ Honest (deviation (n := m + 1)) ∧
    (∀ (a b : ℝ) (x : Fin (m + 1) → ℝ), deviation (fun i => a * x i + b) = |a| * deviation x) ∧
    ∀ (a b : ℝ), 0 < a → ∀ x : Fin (m + 1) → ℝ,
      deviation (fun i => a * x i + b) = a * deviation x := by
  have key : ∀ (a b : ℝ) (x : Fin (m + 1) → ℝ),
      deviation (fun i => a * x i + b) = |a| * deviation x := by
    intro a b x
    have h1 : mean (fun i => a * x i + b) = a * mean x + b := by
      by_cases ha : a = 0
      · subst ha
        have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
        simp [mean]
        field_simp
      · exact mean_honest a b ha x
    rw [deviation, deviation, h1, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg a)]
    congr 1
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨fun h => ?_, key, fun a b ha x => by rw [key, abs_of_pos ha]⟩
  have := h 1 1 one_pos (fun _ => 0)
  rw [key] at this
  norm_num at this

/-! ### One triangle is enough -/

open Arche.Lessons.First.G1Affine.Frames (IsAffine Independent)
open Arche.Lessons.First.G1Affine.Determined (determined hasDim_plane)

/-- The plane. -/
abbrev Plane : Type := ℝ × ℝ

/-- Three points are the corners of a triangle if they are not on one line. This is said by the vectors
from the first corner to the others: they are independent. -/
def IsTriangle (T : Fin (2 + 1) → Plane) : Prop := Independent ℝ T

theorem triangle_iff (T : Fin (2 + 1) → Plane) : IsTriangle T ↔
    ∀ a b : ℝ, a • (T 1 - T 0) + b • (T 2 - T 0) = 0 → a = 0 ∧ b = 0 := by
  rw [IsTriangle, Independent, Fintype.linearIndependent_iff]
  constructor
  · intro h a b hab
    have := h ![a, b] (by simpa [Fin.sum_univ_two] using hab)
    exact ⟨this 0, this 1⟩
  · intro h g hg
    have := h (g 0) (g 1) (by simpa [Fin.sum_univ_two] using hg)
    exact Fin.forall_fin_two.2 this

/-- An affine map of the plane is a linear map followed by a shift. -/
theorem affine_form {f : Plane → Plane} (hf : IsAffine ℝ f) :
    ∃ (L : Plane →ₗ[ℝ] Plane) (b : Plane), ∀ x, f x = L x + b := by
  obtain ⟨L, hL⟩ := hf
  exact ⟨L, f 0, fun x => by simpa using hL 0 x⟩

/-- The point `P` is on the median from the corner `i`: the line through this corner and the middle of
the two others. -/
def OnMedian (T : Fin (2 + 1) → Plane) (i : Fin (2 + 1)) (P : Plane) : Prop :=
  ∃ t : ℝ, P = T i + t • ((1 / 2 : ℝ) • (T (i + 1) + T (i + 2)) - T i)

/-- The point `P` is on the height from the corner `i`: the line through this corner at a right angle to
the line of the two others. -/
def OnHeight (T : Fin (2 + 1) → Plane) (i : Fin (2 + 1)) (P : Plane) : Prop :=
  (P - T i).1 * (T (i + 2) - T (i + 1)).1 + (P - T i).2 * (T (i + 2) - T (i + 1)).2 = 0

/-- The square of the distance of two points. -/
def dist2 (P Q : Plane) : ℝ := (P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2

/-- The mean of the three corners. -/
noncomputable def centre (T : Fin (2 + 1) → Plane) : Plane := (1 / 3 : ℝ) • (T 0 + T 1 + T 2)

theorem medians {T : Fin (2 + 1) → Plane} (hT : IsTriangle T) (P : Plane) :
    (∀ i, OnMedian T i P) ↔ P = centre T := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := h 0
    obtain ⟨s, hs⟩ := h 1
    have e : (0 : Fin (2 + 1)) + 1 = 1 ∧ (0 : Fin (2 + 1)) + 2 = 2 ∧ (1 : Fin (2 + 1)) + 1 = 2 ∧
      (1 : Fin (2 + 1)) + 2 = 0 := by decide
    rw [e.1, e.2.1] at ht
    rw [e.2.2.1, e.2.2.2] at hs
    obtain ⟨h1, h2⟩ := (triangle_iff T).1 hT (t / 2 - 1 + s) (t / 2 - s / 2) (by
      have h3 := ht.symm.trans hs
      rw [← sub_eq_zero] at h3
      rw [← h3]
      module)
    obtain rfl : t = 2 / 3 := by linarith
    rw [ht, centre]
    module
  · rintro rfl i
    refine ⟨2 / 3, ?_⟩
    rw [centre]
    fin_cases i
    · change _ = T 0 + (2 / 3 : ℝ) • ((1 / 2 : ℝ) • (T 1 + T 2) - T 0)
      module
    · change _ = T 1 + (2 / 3 : ℝ) • ((1 / 2 : ℝ) • (T 2 + T 0) - T 1)
      module
    · change _ = T 2 + (2 / 3 : ℝ) • ((1 / 2 : ℝ) • (T 0 + T 1) - T 2)
      module

/-- The heights of a triangle with three equal sides. -/
theorem heights_equal {T : Fin (2 + 1) → Plane} (h01 : T 0 ≠ T 1)
    (h1 : dist2 (T 0) (T 1) = dist2 (T 1) (T 2)) (h2 : dist2 (T 1) (T 2) = dist2 (T 2) (T 0)) :
    IsTriangle T ∧ ∀ P, (∀ i, OnHeight T i P) ↔ P = centre T := by
  have key : ∀ P, (∀ i, OnHeight T i P) ↔ OnHeight T 0 P ∧ OnHeight T 1 P ∧ OnHeight T 2 P :=
    fun P => Fin.forall_fin_succ.trans (and_congr_right fun _ => Fin.forall_fin_two)
  have o0 : ∀ P, OnHeight T 0 P ↔ (P - T 0).1 * (T 2 - T 1).1 + (P - T 0).2 * (T 2 - T 1).2 = 0 :=
    fun _ => Iff.rfl
  have o1 : ∀ P, OnHeight T 1 P ↔ (P - T 1).1 * (T 0 - T 2).1 + (P - T 1).2 * (T 0 - T 2).2 = 0 :=
    fun _ => Iff.rfl
  have o2 : ∀ P, OnHeight T 2 P ↔ (P - T 2).1 * (T 1 - T 0).1 + (P - T 2).2 * (T 1 - T 0).2 = 0 :=
    fun _ => Iff.rfl
  simp only [key, o0, o1, o2, triangle_iff, centre]
  generalize T 0 = A at *
  generalize T 1 = B at *
  generalize T 2 = C at *
  obtain ⟨a, a'⟩ := A
  obtain ⟨b, b'⟩ := B
  obtain ⟨c, c'⟩ := C
  simp only [dist2] at h1 h2
  -- the determinant of the two sides is not zero
  have hs : 0 < (b - a) ^ 2 + (b' - a') ^ 2 := by
    by_contra! h
    have e1 : b - a = 0 := by nlinarith [sq_nonneg (b - a), sq_nonneg (b' - a')]
    have e2 : b' - a' = 0 := by nlinarith [sq_nonneg (b - a), sq_nonneg (b' - a')]
    exact h01 (Prod.ext (by simp only; linarith) (by simp only; linarith))
  have hD : (b - a) * (c' - a') - (b' - a') * (c - a) ≠ 0 := by
    intro h
    have hdot : (b - a) * (c - a) + (b' - a') * (c' - a') =
        ((b - a) ^ 2 + (b' - a') ^ 2) / 2 := by linarith
    have hw : (c - a) ^ 2 + (c' - a') ^ 2 = (b - a) ^ 2 + (b' - a') ^ 2 := by linarith
    have e : ((b - a) * (c' - a') - (b' - a') * (c - a)) ^ 2 +
        ((b - a) * (c - a) + (b' - a') * (c' - a')) ^ 2 =
        ((b - a) ^ 2 + (b' - a') ^ 2) * ((c - a) ^ 2 + (c' - a') ^ 2) := by ring
    rw [h, hdot, hw] at e
    nlinarith
  refine ⟨fun r s h => ?_, fun P => ?_⟩
  · simp only [Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk_eq_zero] at h
    obtain ⟨e1, e2⟩ := h
    constructor
    · refine (mul_eq_zero.1 ?_).resolve_right hD
      linear_combination (c' - a') * e1 - (c - a) * e2
    · refine (mul_eq_zero.1 ?_).resolve_right hD
      linear_combination (b - a) * e2 - (b' - a') * e1
  · obtain ⟨x, y⟩ := P
    simp only [Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
    constructor
    · rintro ⟨-, e1, e2⟩
      have f1 : (x - 1 / 3 * (a + b + c)) * (b - a) + (y - 1 / 3 * (a' + b' + c')) * (b' - a') = 0 := by
        linarith
      have f2 : (x - 1 / 3 * (a + b + c)) * (c - a) + (y - 1 / 3 * (a' + b' + c')) * (c' - a') = 0 := by
        linarith
      constructor
      · refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_right hD)
        linear_combination (c' - a') * f1 - (b' - a') * f2
      · refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_right hD)
        linear_combination (b - a) * f2 - (c - a) * f1
    · rintro ⟨rfl, rfl⟩
      refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Assignment `one-triangle`, its first sentences and its first part, in the plane.
First: for any two triangles there is exactly one affine map that carries the corners of the first to
those of the second, in the given order, and it is bijective.
Second: so a property that is kept by all bijective affine maps holds for all triangles if it holds for
one.
Third: affine maps carry medians to medians. In every triangle there is exactly one point on all three
medians, the mean of the corners.
Fourth: if the three sides are equal, exactly one point is on all three heights, and it is the same
one.
Fifth: this does not follow for all triangles. In the triangle `(0, 0), (1, 0), (0, 1)` the only point
on all three heights is `(0, 0)`, and it is not on all medians. So bijective affine maps do not in
general carry heights to heights. -/
theorem one_triangle :
    (∀ T T' : Fin (2 + 1) → Plane, IsTriangle T → IsTriangle T' →
      ∃ f : Plane → Plane, (IsAffine ℝ f ∧ Function.Bijective f ∧ ∀ i, f (T i) = T' i) ∧
        ∀ g : Plane → Plane, IsAffine ℝ g → (∀ i, g (T i) = T' i) → g = f) ∧
    (∀ p : (Fin (2 + 1) → Plane) → Prop,
      (∀ T f, IsTriangle T → IsAffine ℝ f → Function.Bijective f → p T → p fun i => f (T i)) →
      ∀ T₀, IsTriangle T₀ → p T₀ → ∀ T, IsTriangle T → p T) ∧
    ((∀ T f i P, IsAffine ℝ f → OnMedian T i P → OnMedian (fun i => f (T i)) i (f P)) ∧
      ∀ T, IsTriangle T → ∀ P, (∀ i, OnMedian T i P) ↔ P = centre T) ∧
    (∀ T : Fin (2 + 1) → Plane, T 0 ≠ T 1 → dist2 (T 0) (T 1) = dist2 (T 1) (T 2) →
      dist2 (T 1) (T 2) = dist2 (T 2) (T 0) →
      IsTriangle T ∧ ∀ P, (∀ i, OnHeight T i P) ↔ P = centre T) ∧
    (let T : Fin (2 + 1) → Plane := ![(0, 0), (1, 0), (0, 1)];
      IsTriangle T ∧ (∀ P, (∀ i, OnHeight T i P) ↔ P = (0, 0)) ∧ centre T ≠ (0, 0) ∧
      ¬ ∀ i, OnMedian T i (0, 0)) ∧
    ¬ ∀ T f i P, IsTriangle T → IsAffine ℝ f → Function.Bijective f → OnHeight T i P →
      OnHeight (fun i => f (T i)) i (f P) := by
  have move : ∀ T T' : Fin (2 + 1) → Plane, IsTriangle T → IsTriangle T' →
      ∃ f : Plane → Plane, (IsAffine ℝ f ∧ Function.Bijective f ∧ ∀ i, f (T i) = T' i) ∧
        ∀ g : Plane → Plane, IsAffine ℝ g → (∀ i, g (T i) = T' i) → g = f := by
    intro T T' hT hT'
    obtain ⟨⟨f, ⟨hf, hfT⟩, hu⟩, h⟩ := determined hasDim_plane hT T'
    exact ⟨f, ⟨hf, (h f hf hfT).2.2.2 ⟨hT', hasDim_plane⟩, hfT⟩, fun g hg hgT => hu g ⟨hg, hgT⟩⟩
  have right : IsTriangle (![(0, 0), (1, 0), (0, 1)] : Fin (2 + 1) → Plane) := by
    rw [triangle_iff]
    intro a b h
    simpa using h
  have rightH : ∀ P, (∀ i, OnHeight (![(0, 0), (1, 0), (0, 1)] : Fin (2 + 1) → Plane) i P) ↔
      P = (0, 0) := by
    rintro ⟨x, y⟩
    constructor
    · intro h
      have h1 := h 1
      have h2 := h 2
      simp [OnHeight, show (1 : Fin (2 + 1)) + 2 = 0 from rfl, show (1 : Fin (2 + 1)) + 1 = 2 from rfl,
        show (2 : Fin (2 + 1)) + 2 = 1 from rfl, show (2 : Fin (2 + 1)) + 1 = 0 from rfl] at h1 h2
      simp [h1, h2]
    · intro h i
      rw [h]
      fin_cases i <;> simp [OnHeight, show (1 : Fin (2 + 1)) + 2 = 0 from rfl,
        show (1 : Fin (2 + 1)) + 1 = 2 from rfl, show (2 : Fin (2 + 1)) + 2 = 1 from rfl,
        show (2 : Fin (2 + 1)) + 1 = 0 from rfl]
  have rightC : centre (![(0, 0), (1, 0), (0, 1)] : Fin (2 + 1) → Plane) ≠ (0, 0) := by
    simp [centre]
  refine ⟨move, fun p hp T₀ h₀ hp₀ T hT => ?_, ⟨?_, fun T hT => medians hT⟩,
    fun T h h1 h2 => heights_equal h h1 h2, ⟨right, rightH, rightC, fun h => ?_⟩, fun h => ?_⟩
  · obtain ⟨f, ⟨hf, hb, hT'⟩, -⟩ := move T₀ T h₀ hT
    have := hp T₀ f h₀ hf hb hp₀
    rwa [funext hT'] at this
  · rintro T f i P hf ⟨t, rfl⟩
    obtain ⟨L, b, hL⟩ := affine_form hf
    refine ⟨t, ?_⟩
    simp only [hL, map_add, map_sub, map_smul]
    module
  · exact rightC ((medians right _).1 h).symm
  · let T : Fin (2 + 1) → Plane := ![(0, 0), (2, 0), (1, √3)]
    have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
    obtain ⟨hT, hP⟩ := heights_equal (T := T) (by simp [T]) (by simp [T, dist2, h3]; norm_num)
      (by simp [T, dist2, h3]; norm_num)
    obtain ⟨f, ⟨hf, hb, hT'⟩, -⟩ := move T _ hT right
    have h4 : ∀ i, OnHeight (fun i => f (T i)) i (f (centre T)) := fun i =>
      h T f i _ hT hf hb ((hP _).2 rfl i)
    rw [funext hT', rightH] at h4
    have h5 : centre T = T 0 := hb.1 (h4.trans (hT' 0).symm)
    have h6 := congrArg Prod.fst h5
    simp [T, centre] at h6
    norm_num at h6

/-! ### Four points -/

/-- `Q` is a quadrangle whose diagonals `Q₀Q₂` and `Q₁Q₃` cut each other inside, and `s : (1 - s)` and
`t : (1 - t)` are the ratios in which they do so. The corners `Q₀, Q₁, Q₂` are not on one line. -/
def Quadrangle (Q : Fin 4 → Plane) (s t : ℝ) : Prop :=
  IsTriangle ![Q 0, Q 1, Q 2] ∧ (0 < s ∧ s < 1) ∧ (0 < t ∧ t < 1) ∧
    Q 0 + s • (Q 2 - Q 0) = Q 1 + t • (Q 3 - Q 1)

/-- Assignment `one-triangle`, its note, in the plane. Three points that are not on one line can be sent
by an affine map to any three points, and by exactly one; it is bijective exactly if the others are not
on one line either. (Three different points of one line cannot be sent to the corners of a triangle.)
So the image of a fourth point is not free. For quadrangles: bijective affine maps keep the two ratios
in which the diagonals cut each other, every two ratios between `0` and `1` occur, and one quadrangle is
carried to another, corner by corner, if and only if the two ratios are the same. So one quadrangle is
not enough: none can be carried to every other by bijective affine maps, not even if the corners may be
taken in another order. -/
theorem four_points :
    (∀ T : Fin (2 + 1) → Plane, IsTriangle T → ∀ T' : Fin (2 + 1) → Plane,
      (∃! f : Plane → Plane, IsAffine ℝ f ∧ ∀ i, f (T i) = T' i) ∧
      ∀ f : Plane → Plane, IsAffine ℝ f → (∀ i, f (T i) = T' i) →
        (Function.Bijective f ↔ IsTriangle T')) ∧
    (¬ ∃ f : Plane → Plane, IsAffine ℝ f ∧ f (0, 0) = (0, 0) ∧ f (1, 0) = (1, 0) ∧
      f (2, 0) = (0, 1)) ∧
    (∀ Q s t f, IsAffine ℝ f → Function.Bijective f → Quadrangle Q s t →
      Quadrangle (fun i => f (Q i)) s t) ∧
    (∀ Q s t s' t', Quadrangle Q s t → Quadrangle Q s' t' → s = s' ∧ t = t') ∧
    (∀ s t : ℝ, 0 < s → s < 1 → 0 < t → t < 1 → ∃ Q, Quadrangle Q s t) ∧
    (∀ Q Q' s t s' t', Quadrangle Q s t → Quadrangle Q' s' t' →
      ((∃ f, IsAffine ℝ f ∧ Function.Bijective f ∧ ∀ i, f (Q i) = Q' i) ↔ s = s' ∧ t = t')) ∧
    ¬ ∃ Q s t, Quadrangle Q s t ∧ ∀ Q' s' t', Quadrangle Q' s' t' →
      ∃ (f : Plane → Plane) (σ : Equiv.Perm (Fin 4)), IsAffine ℝ f ∧
        Function.Bijective f ∧ ∀ i, f (Q i) = Q' (σ i) := by
  have ratio : ∀ Q s t s' t', Quadrangle Q s t → Quadrangle Q s' t' → s = s' ∧ t = t' := by
    rintro Q s t s' t' ⟨hT, -, ⟨ht, -⟩, h⟩ ⟨-, -, ⟨ht', -⟩, h'⟩
    -- compare `(Q₃ - Q₁)` computed in both ways
    have h1 : t' • (Q 0 + s • (Q 2 - Q 0) - Q 1) = t • (Q 0 + s' • (Q 2 - Q 0) - Q 1) := by
      rw [h, h']
      module
    have h2 := (triangle_iff _).1 hT (t - t') (t' * s - t * s') (by
      change (t - t') • (Q 1 - Q 0) + (t' * s - t * s') • (Q 2 - Q 0) = 0
      rw [← sub_eq_zero.2 h1]
      module)
    obtain rfl : t = t' := by linarith [h2.1]
    have h3 : t * (s - s') = 0 := by linarith [h2.2]
    exact ⟨sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left ht.ne'), rfl⟩
  have kept : ∀ Q s t f, IsAffine ℝ f → Function.Bijective f → Quadrangle Q s t →
      Quadrangle (fun i => f (Q i)) s t := by
    rintro Q s t f hf hb ⟨hT, hs, ht, h⟩
    refine ⟨?_, hs, ht, ?_⟩
    · exact (((determined hasDim_plane hT ![f (Q 0), f (Q 1), f (Q 2)]).2 f hf (by
        intro i; fin_cases i <;> rfl)).2.2.1 hb).1
    · obtain ⟨L, b, hL⟩ := affine_form hf
      have h1 := congrArg L h
      simp only [map_add, map_sub, map_smul] at h1
      simp only [hL, add_sub_add_right_eq_sub]
      linear_combination h1
  have square : Quadrangle ![(0, 0), (1, 0), (1, 1), (0, 1)] (1 / 2) (1 / 2) := by
    refine ⟨(triangle_iff _).2 fun a b h => ?_, by norm_num, by norm_num, by norm_num⟩
    simp at h
    exact ⟨by linarith, h.2⟩
  have trapezium : Quadrangle ![(0, 0), (2, 0), (1, 1), (0, 1)] (2 / 3) (2 / 3) := by
    refine ⟨(triangle_iff _).2 fun a b h => ?_, by norm_num, by norm_num, by norm_num⟩
    simp at h
    exact ⟨by linarith, h.2⟩
  refine ⟨fun T hT T' => ?_, ?_, kept, ratio, fun s t hs hs' ht ht' => ?_,
    fun Q Q' s t s' t' h h' => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := determined hasDim_plane hT T'
    exact ⟨h1, fun f hf hfT => (h2 f hf hfT).2.2.trans (and_iff_left hasDim_plane)⟩
  · rintro ⟨f, hf, h0, h1, h2⟩
    obtain ⟨L, b, hL⟩ := affine_form hf
    rw [hL] at h0 h1 h2
    have e0 : L ((0, 0) : Plane) = 0 := map_zero L
    have e : L ((2, 0) : Plane) = (2 : ℝ) • L (1, 0) := by rw [← map_smul]; simp
    rw [e0, zero_add] at h0
    rw [h0] at h1 h2
    rw [e] at h2
    have h3 := congrArg Prod.snd h1
    have h4 := congrArg Prod.snd h2
    simp at h3 h4
    rw [h3] at h4
    norm_num at h4
  · refine ⟨![(0, 0), (1, 0), (0, 1), (1, 0) + t⁻¹ • ((0, s) - (1, 0))],
      (triangle_iff _).2 fun a b h => ?_, ⟨hs, hs'⟩, ⟨ht, ht'⟩, ?_⟩
    · simpa using h
    · ext <;> simp [ht.ne']
  · rintro ⟨f, hf, hb, hQ⟩
    have := kept Q s t f hf hb h
    rw [funext hQ] at this
    exact ratio Q' s t s' t' this h'
  · rintro ⟨rfl, rfl⟩
    obtain ⟨hT, -, ⟨ht, -⟩, e⟩ := h
    obtain ⟨hT', -, -, e'⟩ := h'
    obtain ⟨⟨f, ⟨hf, hfT⟩, -⟩, hd⟩ := determined hasDim_plane hT ![Q' 0, Q' 1, Q' 2]
    have f0 : f (Q 0) = Q' 0 := hfT 0
    have f1 : f (Q 1) = Q' 1 := hfT 1
    have f2 : f (Q 2) = Q' 2 := hfT 2
    refine ⟨f, hf, (hd f hf hfT).2.2.2 ⟨hT', hasDim_plane⟩, ?_⟩
    -- the fourth corner is determined by the three others and the ratios
    obtain ⟨L, b, hL⟩ := affine_form hf
    have h1 := congrArg L e
    simp only [map_add, map_sub, map_smul] at h1
    have h2 : t • (f (Q 3) - Q' 3) = 0 := by
      rw [← f0, ← f1, ← f2] at e'
      simp only [hL] at e' ⊢
      have e3 := sub_eq_zero.2 e'
      have h3 := sub_eq_zero.2 h1
      have : t • (L (Q 3) + b - Q' 3) =
        (L (Q 0) + b + s • (L (Q 2) + b - (L (Q 0) + b)) -
          (L (Q 1) + b + t • (Q' 3 - (L (Q 1) + b)))) -
        (L (Q 0) + s • (L (Q 2) - L (Q 0)) - (L (Q 1) + t • (L (Q 3) - L (Q 1)))) := by module
      rw [this, e3, h3, sub_zero]
    have f3 : f (Q 3) = Q' 3 := sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_left ht.ne')
    intro i
    fin_cases i
    exacts [f0, f1, f2, f3]
  · -- two pairs of corners of the square have the same sum, but not of the trapezium
    rintro ⟨Q, s, t, -, h⟩
    obtain ⟨f, σ, hf, hb, hQ⟩ := h _ _ _ square
    obtain ⟨g, τ, hg, -, hQ'⟩ := h _ _ _ trapezium
    obtain ⟨L, b, hL⟩ := affine_form hf
    obtain ⟨M, c, hM⟩ := affine_form hg
    have hQs : ∀ j, L (Q (σ.symm j)) + b = (![(0, 0), (1, 0), (1, 1), (0, 1)] : Fin 4 → Plane) j :=
      fun j => by rw [← hL, hQ, Equiv.apply_symm_apply]
    have inj : Function.Injective L := fun x y e => hb.1 (by rw [hL, hL, e])
    have e1 : Q (σ.symm 0) + Q (σ.symm 2) = Q (σ.symm 1) + Q (σ.symm 3) := by
      apply inj
      have e2 : (L (Q (σ.symm 0)) + b) + (L (Q (σ.symm 2)) + b) =
          (L (Q (σ.symm 1)) + b) + (L (Q (σ.symm 3)) + b) := by
        rw [hQs, hQs, hQs, hQs]
        simp
      rw [map_add, map_add]
      linear_combination e2
    have e3 : g (Q (σ.symm 0)) + g (Q (σ.symm 2)) = g (Q (σ.symm 1)) + g (Q (σ.symm 3)) := by
      have e4 := congrArg M e1
      rw [map_add, map_add] at e4
      simp only [hM]
      linear_combination e4
    rw [hQ', hQ', hQ', hQ'] at e3
    have no : ∀ ρ : Equiv.Perm (Fin 4), (![0, 2, 1, 0] : Fin 4 → ℕ) (ρ 0) + ![0, 2, 1, 0] (ρ 2) ≠
        ![0, 2, 1, 0] (ρ 1) + ![0, 2, 1, 0] (ρ 3) := by decide +kernel
    have first : ∀ i, ((![(0, 0), (2, 0), (1, 1), (0, 1)] : Fin 4 → Plane) i).1 =
        (((![0, 2, 1, 0] : Fin 4 → ℕ) i : ℕ) : ℝ) := by
      intro i
      fin_cases i <;> simp
    have e5 := congrArg Prod.fst e3
    rw [Prod.fst_add, Prod.fst_add, first, first, first, first] at e5
    exact no (σ.symm.trans τ) (by exact_mod_cast e5)

end Arche.Drills.Claims.WithoutOrigin
