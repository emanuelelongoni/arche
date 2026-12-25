import Arche.Lessons.First.G1Affine.Equations
import Arche.Lessons.First.G1Affine.PlanesInFour
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.WhenFlatsMeet

/-!
Certificates for the drills of `library/drills/dev.geo.affine.meet.when-flats-meet.yaml`.

`flat P W` is the set of the points `P + w` with `w` in the subspace `W`; it comes with the theorem
on two flats from `Arche.Lessons.First.G1Affine.Meet`. A state of two ships is a vector
`x : Fin 4 → ℝ`: the first ship is at `(x 0, x 1)` and the second at `(x 2, x 3)`.
-/

open Module Arche.Lessons.First.G1Affine.Meet Arche.Lessons.First.G1Affine.Equations
  Arche.Lessons.First.G1Affine.PlanesInFour

section Tools

variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

/-- `F` is a flat of dimension `d`: `F = P + W` with a subspace `W` of dimension `d`. The space `W`
is asked to be finite-dimensional, so that `d = 0` really means a single point. -/
def HasDim (K : Type*) {V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
    (F : Set X) (d : ℕ) : Prop :=
  ∃ (P : X) (W : Submodule K V), F = flat P W ∧ FiniteDimensional K W ∧ finrank K W = d

/-- A set has at most one dimension. -/
theorem HasDim.unique {F : Set X} {d e : ℕ} (hd : HasDim K F d) (he : HasDim K F e) : d = e := by
  obtain ⟨P, U, rfl, -, rfl⟩ := hd
  obtain ⟨Q, W, h, -, rfl⟩ := he
  rw [direction_unique h]

/-- Counting free numbers: if the points of `F` are the points `P + f t` for a list `t` of `d`
numbers, and `f` is linear and injective, then `F` is a flat of dimension `d`. -/
theorem hasDim_of_free {F : Set X} {d : ℕ} (P : X) (f : (Fin d → K) →ₗ[K] V)
    (hf : Function.Injective f) (h : ∀ x, x ∈ F ↔ ∃ t, x = f t +ᵥ P) : HasDim K F d := by
  refine ⟨P, LinearMap.range f, ?_, inferInstance, ?_⟩
  · ext x
    rw [h]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨f t, ⟨t, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨t, rfl⟩
  · rw [LinearMap.finrank_range_of_inj hf, finrank_fin_fun]

/-- A single point is a flat of dimension `0`. -/
theorem hasDim_singleton (P : X) : HasDim K ({P} : Set X) 0 := by
  refine ⟨P, ⊥, ?_, inferInstance, finrank_bot K V⟩
  ext x
  rw [mem_flat, Submodule.mem_bot, vsub_eq_zero_iff_eq, Set.mem_singleton_iff]

/-- A flat contains the point `A + t(B - A)` for any two of its points `A`, `B`. -/
theorem line_mem {F : Set X} (hF : IsFlat K F) {A B : X} (hA : A ∈ F) (hB : B ∈ F) (t : K) :
    t • (B -ᵥ A) +ᵥ A ∈ F := by
  obtain ⟨P, W, rfl⟩ := hF
  rw [flat_eq_of_mem hA]
  exact ⟨_, W.smul_mem t (vsub_mem hA hB), rfl⟩

theorem HasDim.isFlat {F : Set X} {d : ℕ} (h : HasDim K F d) : IsFlat K F :=
  let ⟨P, W, e, _⟩ := h
  ⟨P, W, e⟩

/-- The smallest flat that contains `F` and `G` exists and has the dimension `d`. -/
def JoinHasDim (K : Type*) {V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
    (F G : Set X) (d : ℕ) : Prop :=
  ∃ H : Set X, IsLeast {H : Set X | IsFlat K H ∧ F ⊆ H ∧ G ⊆ H} H ∧ HasDim K H d

theorem joinHasDim {P Q : X} {U W : Submodule K V} {d : ℕ} [FiniteDimensional K U]
    [FiniteDimensional K W] (h : finrank K (joinDir P Q U W) = d) :
    JoinHasDim K (flat P U) (flat Q W) d :=
  ⟨_, join_isLeast P Q U W, P, _, rfl, finite_joinDir P Q U W, h⟩

/-- The rule for the smallest flat around two flats `P + U` and `Q + W`: add the dimensions,
subtract the dimension of `U ∩ W`, and add `1` if there is no common point. -/
theorem join_rule (P Q : X) (U W : Submodule K V) [FiniteDimensional K U] [FiniteDimensional K W] :
    ((flat P U ∩ flat Q W).Nonempty →
      JoinHasDim K (flat P U) (flat Q W) (finrank K U + finrank K W - finrank K ↥(U ⊓ W))) ∧
    (flat P U ∩ flat Q W = ∅ →
      JoinHasDim K (flat P U) (flat Q W) (finrank K U + finrank K W - finrank K ↥(U ⊓ W) + 1)) := by
  have hle : finrank K ↥(U ⊓ W) ≤ finrank K U := Submodule.finrank_mono inf_le_left
  refine ⟨fun h => joinHasDim ?_, fun h => joinHasDim ?_⟩
  · have := finrank_join_of_meet h
    omega
  · have := finrank_join_of_not_meet (Set.not_nonempty_iff_eq_empty.2 h)
    omega

end Tools

/-! ### States of two ships -/

/-- `free-numbers`: the four sets of states are flats of the dimensions 2, 3, 0 and 4. The places
of the third row are `(1, 2)` and `(1 + 3, 2)`. -/
theorem free_numbers :
    HasDim ℝ {x : Fin 4 → ℝ | x 0 = x 2 ∧ x 1 = x 3} 2 ∧
    HasDim ℝ {x : Fin 4 → ℝ | x 1 = 0} 3 ∧
    HasDim ℝ {x : Fin 4 → ℝ | (x 0 = 1 ∧ x 1 = 2) ∧ x 2 = 1 + 3 ∧ x 3 = 2} 0 ∧
    HasDim ℝ {x : Fin 4 → ℝ | (x 0 = x 0 ∧ x 1 = x 1) ∧ x 2 = x 2 ∧ x 3 = x 3} 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hasDim_of_free 0
      { toFun := fun t => ![t 0, t 1, t 0, t 1]
        map_add' := fun s t => by ext i; fin_cases i <;> simp
        map_smul' := fun a t => by ext i; fin_cases i <;> simp } (fun s t h => ?_) fun x => ?_
    · have h0 := congrFun h 0
      have h1 := congrFun h 1
      ext i; fin_cases i
      exacts [h0, h1]
    · constructor
      · rintro ⟨h0, h1⟩
        exact ⟨![x 0, x 1], by ext i; fin_cases i <;> simp [h0, h1]⟩
      · rintro ⟨t, rfl⟩
        simp
  · refine hasDim_of_free 0
      { toFun := fun t => ![t 0, 0, t 1, t 2]
        map_add' := fun s t => by ext i; fin_cases i <;> simp
        map_smul' := fun a t => by ext i; fin_cases i <;> simp } (fun s t h => ?_) fun x => ?_
    · have h0 := congrFun h 0
      have h1 := congrFun h 2
      have h2 := congrFun h 3
      ext i; fin_cases i
      exacts [h0, h1, h2]
    · constructor
      · intro h
        have h : x 1 = 0 := h
        exact ⟨![x 0, x 2, x 3], by ext i; fin_cases i <;> simp [h]⟩
      · rintro ⟨t, rfl⟩
        simp
  · convert hasDim_singleton (K := ℝ) (![1, 2, 1 + 3, 2] : Fin 4 → ℝ) using 1
    ext x
    simp [funext_iff, Fin.forall_fin_succ, and_assoc]
  · exact hasDim_of_free 0 LinearMap.id Function.injective_id fun x => by simp

/-- `one-common-state`: with the plane `E` of the states in which both ships are at the same place,
the first and the third set have exactly one common state, the state `0`. The second has none, and
the fourth has a line of them. -/
theorem one_common_state :
    let E : Set (Fin 4 → ℝ) := {x | x 0 = x 2 ∧ x 1 = x 3}
    HasDim ℝ E 2 ∧
    E ∩ {x | x 0 = 0 ∧ x 1 = 0} = {0} ∧
    E ∩ {x | x 2 = x 0 + 3 ∧ x 3 = x 1} = ∅ ∧
    E ∩ {x | x 2 = 2 * x 0 ∧ x 3 = 2 * x 1} = {0} ∧
    (E ∩ {x | x 1 = 0 ∧ x 3 = 0} = {x | ∃ s : ℝ, x = ![s, 0, s, 0]} ∧
      HasDim ℝ (E ∩ {x | x 1 = 0 ∧ x 3 = 0}) 1 ∧ ¬ ∃! x, x ∈ E ∩ {x | x 1 = 0 ∧ x 3 = 0}) := by
  intro E
  have h4 : E ∩ {x | x 1 = 0 ∧ x 3 = 0} = {x | ∃ s : ℝ, x = ![s, 0, s, 0]} := by
    ext x
    constructor
    · rintro ⟨⟨h0, h1⟩, h2, h3⟩
      exact ⟨x 0, by ext i; fin_cases i <;> simp [← h0, h2, h3]⟩
    · rintro ⟨s, rfl⟩
      simp [E]
  refine ⟨free_numbers.1, ?_, ?_, ?_, h4, ?_, ?_⟩
  · ext x
    simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, funext_iff,
      Fin.forall_fin_succ]
    constructor
    · rintro ⟨⟨h0, h1⟩, h2, h3⟩
      simp [← h0, ← h1, h2, h3]
    · simp +contextual
  · ext x
    simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨h0, -⟩, h2, -⟩
    linarith
  · ext x
    simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨h0, h1⟩, h2, h3⟩
      ext i
      fin_cases i <;> simp <;> linarith
    · rintro rfl
      simp
  · rw [h4]
    refine hasDim_of_free 0
      { toFun := fun t => ![t 0, 0, t 0, 0]
        map_add' := fun s t => by ext i; fin_cases i <;> simp
        map_smul' := fun a t => by ext i; fin_cases i <;> simp } (fun s t h => ?_) fun x => ?_
    · have h0 := congrFun h 0
      ext i; fin_cases i
      exact h0
    · constructor
      · rintro ⟨s, rfl⟩
        exact ⟨![s], by simp⟩
      · rintro ⟨t, rfl⟩
        exact ⟨t 0, by simp⟩
  · rw [h4]
    rintro ⟨x, -, hx⟩
    have h := (hx ![0, 0, 0, 0] ⟨0, rfl⟩).trans (hx ![1, 0, 1, 0] ⟨1, rfl⟩).symm
    simpa using congrFun h 0

/-! ### Flat or not? -/

/-- `which-are-flat`: the second set is a line and the fourth is the point `(0, 0)`, a flat of
dimension `0`. The other three are not flats: from the first the midpoint of `(1, 0)` and `(0, 1)`
is missing, from the third the point `(0, -1)` on the line from `(0, 1)` through `(0, 0)`, and the
last one is empty. The half-plane contains the segment between any two of its points, and it
contains the whole line exactly when the two points have the same second coordinate. -/
theorem which_are_flat :
    let half : Set (ℝ × ℝ) := {p | p.2 ≥ 0}
    (¬ IsFlat ℝ {p : ℝ × ℝ | p.1 * p.2 = 0} ∧
      {p : ℝ × ℝ | p.1 * p.2 = 0} = {p | p.1 = 0} ∪ {p | p.2 = 0} ∧
      ((1, 0) : ℝ × ℝ) + (1 / 2 : ℝ) • ((0, 1) - (1, 0)) ∉ {p : ℝ × ℝ | p.1 * p.2 = 0}) ∧
    ({p : ℝ × ℝ | ∃ t : ℝ, p = (t, 2 * t + 1)} = flat (0, 1) (ℝ ∙ ((1, 2) : ℝ × ℝ)) ∧
      HasDim ℝ {p : ℝ × ℝ | ∃ t : ℝ, p = (t, 2 * t + 1)} 1) ∧
    (¬ IsFlat ℝ half ∧ ((0, 1) : ℝ × ℝ) + (2 : ℝ) • ((0, 0) - (0, 1)) ∉ half ∧
      (∀ A ∈ half, ∀ B ∈ half, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → A + t • (B - A) ∈ half) ∧
      ∀ A ∈ half, ∀ B ∈ half, (∀ t : ℝ, A + t • (B - A) ∈ half) ↔ A.2 = B.2) ∧
    ({p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 0} = {(0, 0)} ∧
      HasDim ℝ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 0} 0) ∧
    ({p : ℝ × ℝ | p.1 + p.2 = 1 ∧ p.1 + p.2 = 2} = ∅ ∧
      ¬ IsFlat ℝ {p : ℝ × ℝ | p.1 + p.2 = 1 ∧ p.1 + p.2 = 2}) := by
  intro half
  have h2 : {p : ℝ × ℝ | ∃ t : ℝ, p = (t, 2 * t + 1)} = flat (0, 1) (ℝ ∙ ((1, 2) : ℝ × ℝ)) := by
    ext p
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t • (1, 2), Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), by
        simp [mul_comm]⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hw
      exact ⟨t, by simp [mul_comm]⟩
  have h4 : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 0} = {(0, 0)} := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · intro h
      constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
    · rintro ⟨rfl, rfl⟩
      norm_num
  have h5 : {p : ℝ × ℝ | p.1 + p.2 = 1 ∧ p.1 + p.2 = 2} = ∅ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h, h'⟩
    linarith
  refine ⟨⟨fun h => ?_, ?_, by norm_num⟩, ⟨h2, ?_⟩, ⟨fun h => ?_, by norm_num [half], ?_, ?_⟩,
    ⟨h4, ?_⟩, h5, ?_⟩
  · have := line_mem h (A := (1, 0)) (B := (0, 1)) (by simp) (by simp) (1 / 2)
    norm_num at this
  · ext p
    simp
  · rw [h2]
    exact ⟨_, _, rfl, inferInstance, finrank_span_singleton (by simp)⟩
  · have := line_mem h (A := (0, 1)) (B := (0, 0)) (by simp [half]) (by simp [half]) 2
    norm_num [half] at this
  · intro A hA B hB t h0 h1
    simp only [half, Set.mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      at hA hB ⊢
    nlinarith [mul_nonneg h0 hB, mul_nonneg (sub_nonneg.2 h1) hA]
  · intro A hA B hB
    simp only [half, Set.mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      at hA hB ⊢
    constructor
    · intro h
      by_contra hne
      have hne' : B.2 - A.2 ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
      have := h (-(A.2 + 1) / (B.2 - A.2))
      rw [div_mul_cancel₀ _ hne'] at this
      linarith
    · intro h t
      rw [h, sub_self, mul_zero, add_zero]
      exact hB
  · rw [h4]
    exact hasDim_singleton _
  · rw [h5]
    rintro ⟨P, W, h⟩
    exact Set.notMem_empty P (h ▸ self_mem_flat P W)

/-- The number of ones in a string of three digits. -/
def ones (v : Fin 3 → ZMod 2) : ℕ := (Finset.univ.filter fun i => v i = 1).card

/-- Modulo `2`, any two different points of any affine space form a line. -/
theorem two_points_line {V X : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddTorsor V X]
    {A B : X} (h : A ≠ B) : HasDim (ZMod 2) ({A, B} : Set X) 1 := by
  refine ⟨A, ZMod 2 ∙ (B -ᵥ A), ?_, inferInstance,
    finrank_span_singleton (vsub_ne_zero.2 h.symm)⟩
  ext x
  constructor
  · rintro (rfl | rfl)
    · exact self_mem_flat _ _
    · exact ⟨_, Submodule.mem_span_singleton_self _, (vsub_vadd _ _).symm⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hw
    have ht : t = 0 ∨ t = 1 := (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) t
    rcases ht with rfl | rfl
    · left; simp
    · right; simp

/-- Modulo `2`, the number of points of a flat of strings is a power of `2`. -/
theorem card_flat {F : Set (Fin 3 → ZMod 2)} (h : IsFlat (ZMod 2) F) : ∃ k, F.ncard = 2 ^ k := by
  obtain ⟨P, W, rfl⟩ := h
  refine ⟨finrank (ZMod 2) W, ?_⟩
  have h1 : flat P W = (fun w => w +ᵥ P) '' (W : Set (Fin 3 → ZMod 2)) := by
    ext Q
    exact ⟨fun ⟨w, hw, h⟩ => ⟨w, hw, h.symm⟩, fun ⟨w, hw, h⟩ => ⟨w, hw, h.symm⟩⟩
  rw [h1, Set.ncard_image_of_injective _ (fun _ _ h => vadd_right_cancel P h)]
  have := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := W)
  rwa [Nat.card_zmod] at this

/-- `two-elements`: `{000, 111}` is a line, and the strings with an odd number of ones are the plane
`100, 010, 001, 111` whose shifts from `100` are `000, 110, 101, 011`. The strings with exactly one
`1` are not a flat: the average `100 + 010 + 001 = 111`, with the weights `1, 1, 1` of sum `1`, is
missing. The strings except `000` are not a flat, because there are seven of them. -/
theorem two_elements :
    (HasDim (ZMod 2) ({![0, 0, 0], ![1, 1, 1]} : Set (Fin 3 → ZMod 2)) 1 ∧
      ∀ A B : Fin 3 → ZMod 2, A ≠ B → HasDim (ZMod 2) ({A, B} : Set (Fin 3 → ZMod 2)) 1) ∧
    (¬ IsFlat (ZMod 2) {v | ones v = 1} ∧
      {v | ones v = 1} = {![1, 0, 0], ![0, 1, 0], ![0, 0, 1]} ∧
      (1 + 1 + 1 : ZMod 2) = 1 ∧
      (![1, 0, 0] + ![0, 1, 0] + ![0, 0, 1] : Fin 3 → ZMod 2) = ![1, 1, 1] ∧
      (![1, 1, 1] : Fin 3 → ZMod 2) ∉ {v | ones v = 1}) ∧
    (HasDim (ZMod 2) {v | Odd (ones v)} 2 ∧
      {v | Odd (ones v)} = {![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1]} ∧
      ∃ W : Submodule (ZMod 2) (Fin 3 → ZMod 2),
        (W : Set (Fin 3 → ZMod 2)) = {![0, 0, 0], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]} ∧
        {v | Odd (ones v)} = flat ![1, 0, 0] W) ∧
    (¬ IsFlat (ZMod 2) {v : Fin 3 → ZMod 2 | v ≠ ![0, 0, 0]} ∧
      {v : Fin 3 → ZMod 2 | v ≠ ![0, 0, 0]}.ncard = 7 ∧
      ∀ F : Set (Fin 3 → ZMod 2), IsFlat (ZMod 2) F → ∃ k, F.ncard = 2 ^ k) := by
  have h7 : {v : Fin 3 → ZMod 2 | v ≠ ![0, 0, 0]}.ncard = 7 := by
    rw [Set.ncard_eq_toFinset_card']
    decide
  have key : ∀ v : Fin 3 → ZMod 2, Odd (ones v) ↔
      v - ![1, 0, 0] = ![0, 0, 0] ∨ v - ![1, 0, 0] = ![1, 1, 0] ∨ v - ![1, 0, 0] = ![1, 0, 1] ∨
        v - ![1, 0, 0] = ![0, 1, 1] := by decide
  refine ⟨⟨two_points_line (by decide), fun A B h => two_points_line h⟩,
    ⟨fun h => ?_, ?_, by decide, by decide, by decide⟩, ⟨?_, ?_, ?_⟩, fun h => ?_, h7,
    fun F => card_flat⟩
  · obtain ⟨P, W, e⟩ := h
    have m1 : (![1, 0, 0] : Fin 3 → ZMod 2) ∈ flat P W :=
      e ▸ (show ones ![1, 0, 0] = 1 by decide)
    have m2 : (![0, 1, 0] : Fin 3 → ZMod 2) ∈ flat P W :=
      e ▸ (show ones ![0, 1, 0] = 1 by decide)
    have m3 : (![0, 0, 1] : Fin 3 → ZMod 2) ∈ flat P W :=
      e ▸ (show ones ![0, 0, 1] = 1 by decide)
    have m : (![1, 1, 1] : Fin 3 → ZMod 2) ∈ flat P W := by
      rw [flat_eq_of_mem m1]
      exact ⟨_, W.add_mem (vsub_mem m1 m2) (vsub_mem m1 m3), by decide⟩
    rw [← e] at m
    exact absurd m (by decide)
  · ext v
    revert v
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  · refine hasDim_of_free ![1, 0, 0]
      { toFun := fun t => ![t 0 + t 1, t 0, t 1]
        map_add' := by decide
        map_smul' := by decide } (by unfold Function.Injective; decide) ?_
    simp only [Set.mem_ofPred_eq]
    decide
  · ext v
    revert v
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  · refine ⟨{ carrier := {![0, 0, 0], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]}
              zero_mem' := ?_
              add_mem' := ?_
              smul_mem' := ?_ }, rfl, ?_⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide
    · ext v
      rw [mem_flat]
      exact key v
  · obtain ⟨k, hk⟩ := card_flat h
    rw [h7] at hk
    rcases Nat.lt_or_ge k 3 with h | h
    · interval_cases k <;> omega
    · have := Nat.pow_le_pow_right (n := 2) (by norm_num) h
      omega

/-! ### Do they meet? -/

/-- `tracks-cross`: after `s` hours the first ship is where the second is after `t` hours exactly for
`s = 3` and `t = 2`, and this place is `(3, 6)`; so the tracks have exactly this common point. With
the time as height the voyages are two lines in space without a common point, and they are not
parallel. -/
theorem tracks_cross :
    (∀ s t : ℝ, (0, 0) + s • ((1, 2) : ℝ × ℝ) = (5, 0) + t • ((-1, 3) : ℝ × ℝ) ↔ s = 3 ∧ t = 2) ∧
    (0, 0) + (3 : ℝ) • ((1, 2) : ℝ × ℝ) = (3, 6) ∧
    (5, 0) + (2 : ℝ) • ((-1, 3) : ℝ × ℝ) = (3, 6) ∧
    {p | ∃ s : ℝ, p = (0, 0) + s • ((1, 2) : ℝ × ℝ)} ∩
      {p | ∃ t : ℝ, p = (5, 0) + t • ((-1, 3) : ℝ × ℝ)} = {(3, 6)} ∧
    flat (![0, 0, 0] : Fin 3 → ℝ) (ℝ ∙ ![1, 2, 1]) ∩ flat ![5, 0, 0] (ℝ ∙ ![-1, 3, 1]) = ∅ ∧
    ¬ Parallel (ℝ ∙ (![1, 2, 1] : Fin 3 → ℝ)) (ℝ ∙ ![-1, 3, 1]) := by
  have h : ∀ s t : ℝ, (0, 0) + s • ((1, 2) : ℝ × ℝ) = (5, 0) + t • ((-1, 3) : ℝ × ℝ) ↔
      s = 3 ∧ t = 2 := by
    intro s t
    simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq, smul_eq_mul]
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩
      norm_num
  have h1 : (0, 0) + (3 : ℝ) • ((1, 2) : ℝ × ℝ) = (3, 6) := by norm_num
  have h2 : (5, 0) + (2 : ℝ) • ((-1, 3) : ℝ × ℝ) = (3, 6) := by norm_num
  refine ⟨h, h1, h2, ?_, ?_, ?_⟩
  · ext p
    constructor
    · rintro ⟨⟨s, rfl⟩, t, e⟩
      rw [((h s t).1 e).1]
      exact h1
    · rintro rfl
      exact ⟨⟨3, h1.symm⟩, 2, h2.symm⟩
  · refine Set.eq_empty_of_forall_notMem ?_
    rintro _ ⟨⟨u, hu, rfl⟩, w, hw, e⟩
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hu
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hw
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    have e2 := congrFun e 2
    simp at e0 e1 e2
    linarith
  · rintro (h | h)
    all_goals
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h (Submodule.mem_span_singleton_self _))
      have e0 := congrFun hc 0
      have e2 := congrFun hc 2
      simp at e0 e2
      linarith

/-- The second line of the proof in `disjoint-parallel`. -/
theorem shift_not_mem {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
    {P Q : X} {U W : Submodule K V} (h : flat P U ∩ flat Q W = ∅) : Q -ᵥ P ∉ U ⊔ W :=
  fun hm => ((common_point_iff P Q U W).2 hm).ne_empty h

/-- `disjoint-parallel`: flats `P + U` and `Q + W` are parallel if one of `U` and `W` contains the
other (`Parallel`), so the last line of the proof is the definition. The second and the third line
follow in every space. The fourth does not: in `K³` there are two lines without a common point, for
which `U + W` is not everything, and neither direction contains the other. For any two lines with
different directions in a space of dimension `3` the space `U + W` is a plane; in a space of
dimension `2` it is everything, so there the fourth line is right. -/
theorem disjoint_parallel (K : Type*) [Field K] :
    (∀ (V X : Type*) [AddCommGroup V] [Module K V] [AddTorsor V X] (P Q : X) (U W : Submodule K V),
      (flat P U ∩ flat Q W = ∅ → Q -ᵥ P ∉ U ⊔ W) ∧ (Q -ᵥ P ∉ U ⊔ W → U ⊔ W ≠ ⊤) ∧
      (finrank K U = 1 → finrank K W = 1 → ¬ U ≤ W → ¬ W ≤ U →
        finrank K ↥(U ⊔ W) = 2 ∧ (finrank K V = 3 → U ⊔ W ≠ ⊤) ∧
        (finrank K V = 2 → U ⊔ W = ⊤))) ∧
    (∃ (P Q : Fin 3 → K) (U W : Submodule K (Fin 3 → K)), finrank K U = 1 ∧ finrank K W = 1 ∧
      flat P U ∩ flat Q W = ∅ ∧ Q -ᵥ P ∉ U ⊔ W ∧ U ⊔ W ≠ ⊤ ∧ ¬ (U ≤ W ∨ W ≤ U) ∧
      ¬ Parallel U W) := by
  refine ⟨fun V X _ _ _ P Q U W => ⟨shift_not_mem, fun h e => h (e ▸ Submodule.mem_top),
    fun hU hW h _ => ?_⟩, ?_⟩
  · have : FiniteDimensional K U := .of_finrank_pos (by omega)
    have : FiniteDimensional K W := .of_finrank_pos (by omega)
    have hlt : finrank K ↥(U ⊓ W) < finrank K U :=
      Submodule.finrank_lt_finrank_of_lt (inf_lt_left.2 h)
    have hs := finrank_sum U W
    have h2 : finrank K ↥(U ⊔ W) = 2 := by omega
    refine ⟨h2, fun h3 e => ?_, fun hV => ?_⟩
    · rw [e, finrank_top] at h2
      omega
    · have : FiniteDimensional K V := .of_finrank_pos (by omega)
      exact Submodule.eq_top_of_finrank_eq (h2.trans hV.symm)
  · obtain ⟨-, -, hd, h0, h1, -, hp, -⟩ := skew_lines K
    have hs := shift_not_mem hd
    exact ⟨_, _, _, _, h0, h1, hd, hs, fun e => hs (e ▸ Submodule.mem_top), hp, hp⟩

/-- `two-remainders`: such an `x` exists exactly when `r - s` is divisible by `5`. The other three
conditions are not equivalent to it: for `r = 0`, `s = 1` there is no `x`; for `r = 2`, `s = 7`
there is `x = 22`, but `r ≠ s` and `30` does not divide `r - s`. The sums `10m + 15n` are the
multiples of `5`. -/
theorem two_remainders :
    let Ex : ℤ → ℤ → Prop := fun r s => ∃ x : ℤ, 10 ∣ x - r ∧ 15 ∣ x - s
    (∀ r s, Ex r s ↔ 5 ∣ r - s) ∧
    (¬ ∀ r s, Ex r s) ∧ (¬ ∀ r s, Ex r s ↔ r = s) ∧ (¬ ∀ r s, Ex r s ↔ 30 ∣ r - s) ∧
    ¬ Ex 0 1 ∧ ((10 : ℤ) ∣ 22 - 2 ∧ (15 : ℤ) ∣ 22 - 7) ∧
    (∀ r s, Ex r s ↔ ∃ m n : ℤ, s - r = 10 * m + 15 * n) ∧
    (∀ k : ℤ, (∃ m n : ℤ, k = 10 * m + 15 * n) ↔ 5 ∣ k) := by
  intro Ex
  have h : ∀ r s, Ex r s ↔ 5 ∣ r - s := by
    intro r s
    constructor
    · rintro ⟨x, h1, h2⟩
      omega
    · rintro ⟨k, hk⟩
      exact ⟨r + 10 * k, by omega, by omega⟩
  have hs : ∀ k : ℤ, (∃ m n : ℤ, k = 10 * m + 15 * n) ↔ 5 ∣ k := by
    intro k
    constructor
    · rintro ⟨m, n, rfl⟩
      omega
    · rintro ⟨j, rfl⟩
      exact ⟨-j, j, by ring⟩
  have h27 : Ex 2 7 := (h 2 7).2 (by norm_num)
  have h01 : ¬ Ex 0 1 := fun e => absurd ((h 0 1).1 e) (by norm_num)
  refine ⟨h, fun H => h01 (H 0 1), fun H => absurd ((H 2 7).1 h27) (by norm_num),
    fun H => absurd ((H 2 7).1 h27) (by norm_num), h01, by norm_num, fun r s => ?_, hs⟩
  rw [h, hs, dvd_sub_comm]

/-- `plane-and-line`: `E` is the plane `z = 0`, and `L d` the line through `(0, 0, 1)` with the
direction of `d = (a, b, c) ≠ 0`. They have a common point exactly when `c ≠ 0`. None of the other
three conditions is equivalent to it: the directions `(0, 0, 1)` and `(1, 0, -1)` give a common point
and `(1, 0, 0)` gives none. In the language of shifts, `(0, 0, 1)` is the sum of a shift in `E` and a
multiple of `d` exactly when `c ≠ 0`. -/
theorem plane_and_line :
    let E : Set (Fin 3 → ℝ) := {p | p 2 = 0}
    let L : (Fin 3 → ℝ) → Set (Fin 3 → ℝ) := fun d => flat ![0, 0, 1] (ℝ ∙ d)
    (∀ a b c : ℝ, L ![a, b, c] = {p | ∃ t : ℝ, p = ![t * a, t * b, 1 + t * c]}) ∧
    (∀ a b c : ℝ, ![a, b, c] ≠ 0 → ((L ![a, b, c] ∩ E).Nonempty ↔ c ≠ 0)) ∧
    (¬ ∀ a b c : ℝ, ![a, b, c] ≠ 0 → ((L ![a, b, c] ∩ E).Nonempty ↔ c = -1)) ∧
    (¬ ∀ a b c : ℝ, ![a, b, c] ≠ 0 → ((L ![a, b, c] ∩ E).Nonempty ↔ a = 0 ∧ b = 0)) ∧
    (¬ ∀ a b c : ℝ, ![a, b, c] ≠ 0 → ((L ![a, b, c] ∩ E).Nonempty ↔ (a, b) ≠ (0, 0))) ∧
    ((L ![0, 0, 1] ∩ E).Nonempty ∧ (L ![1, 0, -1] ∩ E).Nonempty ∧ ¬ (L ![1, 0, 0] ∩ E).Nonempty) ∧
    (∀ a b c : ℝ, (∃ u : Fin 3 → ℝ, u 2 = 0 ∧ ∃ t : ℝ, ![0, 0, 1] = u + t • ![a, b, c]) ↔
      c ≠ 0) := by
  intro E L
  have hL : ∀ a b c : ℝ, L ![a, b, c] = {p | ∃ t : ℝ, p = ![t * a, t * b, 1 + t * c]} := by
    intro a b c
    ext p
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hw
      exact ⟨t, by ext i; fin_cases i <;> simp [add_comm]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t • ![a, b, c], Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), by
        ext i; fin_cases i <;> simp [add_comm]⟩
  have h : ∀ a b c : ℝ, (L ![a, b, c] ∩ E).Nonempty ↔ c ≠ 0 := by
    intro a b c
    rw [hL]
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, ht⟩ rfl
      simp [E] at ht
    · intro hc
      exact ⟨_, ⟨-c⁻¹, rfl⟩, by simp [E, hc]⟩
  have ne : ∀ {a b c : ℝ}, a ≠ 0 ∨ c ≠ 0 → ![a, b, c] ≠ 0 := by
    rintro a b c (h | h) e
    · exact h (by simpa using congrFun e 0)
    · exact h (by simpa using congrFun e 2)
  have m1 : (L ![0, 0, 1] ∩ E).Nonempty := (h _ _ _).2 one_ne_zero
  have m2 : (L ![1, 0, -1] ∩ E).Nonempty := (h _ _ _).2 (by norm_num)
  have m3 : ¬ (L ![1, 0, 0] ∩ E).Nonempty := fun e => (h _ _ _).1 e rfl
  refine ⟨hL, fun a b c _ => h a b c, fun H => ?_, fun H => ?_, fun H => ?_, ⟨m1, m2, m3⟩, ?_⟩
  · have := (H 0 0 1 (ne (by norm_num))).1 m1
    norm_num at this
  · have := (H 1 0 (-1) (ne (by norm_num))).1 m2
    norm_num at this
  · exact m3 ((H 1 0 0 (ne (by norm_num))).2 (by norm_num))
  · intro a b c
    constructor
    · rintro ⟨u, hu, t, e⟩ rfl
      have := congrFun e 2
      simp [hu] at this
    · intro hc
      exact ⟨![0, 0, 1] - c⁻¹ • ![a, b, c], by simp [hc], c⁻¹, by simp⟩

/-! ### How much room? -/

/-- `which-spaces`: over every field, two planes `P + U` and `Q + W` without a common point and with
`U ∩ W = 0` exist exactly in the spaces of dimension at least `5`; so among 3, 4, 5, 6 the answers
are 5 and 6. The smallest flat around two such planes has the dimension `5`. In four dimensions the
two directions fill the space, and the planes meet. The planes `(x, y, 0, 0, 0)` and
`(0, 0, z, w, 1)` are an example in five dimensions. -/
theorem which_spaces (K : Type*) [Field K] :
    (∀ (V X : Type*) [AddCommGroup V] [Module K V] [AddTorsor V X] [FiniteDimensional K V],
      ((∃ (P Q : X) (U W : Submodule K V), finrank K U = 2 ∧ finrank K W = 2 ∧
        flat P U ∩ flat Q W = ∅ ∧ U ⊓ W = ⊥) ↔ 5 ≤ finrank K V) ∧
      ∀ (P Q : X) (U W : Submodule K V), finrank K U = 2 → finrank K W = 2 → U ⊓ W = ⊥ →
        (flat P U ∩ flat Q W = ∅ → JoinHasDim K (flat P U) (flat Q W) 5) ∧
        (finrank K V = 4 → U ⊔ W = ⊤ ∧ (flat P U ∩ flat Q W).Nonempty)) ∧
    ∃ U W : Submodule K (Fin 5 → K), finrank K U = 2 ∧ finrank K W = 2 ∧ U ⊓ W = ⊥ ∧
      flat (0 : Fin 5 → K) U = {p | ∃ x y : K, p = ![x, y, 0, 0, 0]} ∧
      flat (![0, 0, 0, 0, 1] : Fin 5 → K) W = {p | ∃ z w : K, p = ![0, 0, z, w, 1]} ∧
      flat (0 : Fin 5 → K) U ∩ flat (![0, 0, 0, 0, 1] : Fin 5 → K) W = ∅ := by
  refine ⟨fun V X _ _ _ _ => ⟨⟨?_, fun h5 => ?_⟩, fun P Q U W hU hW hI => ⟨fun hd => ?_,
    fun hV => ?_⟩⟩, ?_⟩
  · rintro ⟨P, Q, U, W, hU, hW, hd, hI⟩
    have h := finrank_join_of_not_meet (Set.not_nonempty_iff_eq_empty.2 hd)
    rw [hI, finrank_bot, hU, hW] at h
    have := Submodule.finrank_le (joinDir P Q U W)
    omega
  · -- five vectors of a basis
    have he : LinearIndependent K fun i : Fin 5 => finBasis K V (Fin.castLE h5 i) :=
      (finBasis K V).linearIndependent.comp _ (Fin.castLE_injective h5)
    set e := fun i : Fin 5 => finBasis K V (Fin.castLE h5 i)
    have hU : finrank K (sp K e {0, 1}) = 2 := finrank_sp he _
    have hW : finrank K (sp K e {2, 3}) = 2 := finrank_sp he _
    have hI : 4 + _ = 2 + 2 := finrank_sp_inf he {0, 1} {2, 3}
    have : FiniteDimensional K ↥(sp K e {0, 1} ⊓ sp K e {2, 3}) := inferInstance
    obtain ⟨P⟩ := (inferInstance : Nonempty X)
    refine ⟨P, e 4 +ᵥ P, _, _, hU, hW, ?_, Submodule.finrank_eq_zero.1 (by omega)⟩
    rw [← Set.not_nonempty_iff_eq_empty, common_point_iff, vadd_vsub, sp_sup]
    exact he.notMem_span_image (by decide)
  · have h := (join_rule P Q U W).2 hd
    rwa [hI, finrank_bot, hU, hW] at h
  · have h := finrank_sum U W
    rw [hI, finrank_bot, hU, hW] at h
    have ht : U ⊔ W = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
    exact ⟨ht, meet_of_sup_eq_top P Q ht⟩
  · let f : (Fin 2 → K) →ₗ[K] (Fin 5 → K) :=
      { toFun := fun t => ![t 0, t 1, 0, 0, 0]
        map_add' := fun s t => by ext i; fin_cases i <;> simp
        map_smul' := fun a t => by ext i; fin_cases i <;> simp }
    let g : (Fin 2 → K) →ₗ[K] (Fin 5 → K) :=
      { toFun := fun t => ![0, 0, t 0, t 1, 0]
        map_add' := fun s t => by ext i; fin_cases i <;> simp
        map_smul' := fun a t => by ext i; fin_cases i <;> simp }
    have hf : Function.Injective f := fun s t h => by
      ext i; fin_cases i
      exacts [congrFun h 0, congrFun h 1]
    have hg : Function.Injective g := fun s t h => by
      ext i; fin_cases i
      exacts [congrFun h 2, congrFun h 3]
    have e1 : flat 0 (LinearMap.range f) = {p | ∃ x y : K, p = ![x, y, 0, 0, 0]} := by
      ext p
      constructor
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
        exact ⟨t 0, t 1, by simp [f]⟩
      · rintro ⟨x, y, rfl⟩
        exact ⟨_, ⟨![x, y], rfl⟩, by simp [f]⟩
    have e2 : flat ![0, 0, 0, 0, 1] (LinearMap.range g) =
        {p | ∃ z w : K, p = ![0, 0, z, w, 1]} := by
      ext p
      constructor
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
        exact ⟨t 0, t 1, by simp [g]⟩
      · rintro ⟨x, y, rfl⟩
        exact ⟨_, ⟨![x, y], rfl⟩, by simp [g]⟩
    refine ⟨LinearMap.range f, LinearMap.range g, ?_, ?_, ?_, e1, e2, ?_⟩
    · rw [LinearMap.finrank_range_of_inj hf, finrank_fin_fun]
    · rw [LinearMap.finrank_range_of_inj hg, finrank_fin_fun]
    · refine (Submodule.eq_bot_iff _).2 ?_
      rintro _ ⟨⟨s, rfl⟩, t, h⟩
      have h0 : 0 = s 0 := congrFun h 0
      have h1 : 0 = s 1 := congrFun h 1
      ext i
      fin_cases i <;> simp [f, ← h0, ← h1]
    · rw [e1, e2]
      refine Set.eq_empty_of_forall_notMem ?_
      rintro _ ⟨⟨x, y, rfl⟩, z, w, h⟩
      simpa using congrFun h 4

/-- `join-dimensions`: in every space of ten dimensions, over every field, the smallest flat around
the two given flats has the dimension 3, 3, 6 and 3, whichever flats of the described kind are
taken. The last part says that each of the four descriptions is met by some pair of flats. The
general rule of the explanation is `join_rule`. -/
theorem join_dimensions {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
    (hV : finrank K V = 10) :
    (∀ (P Q : X) (U W : Submodule K V),
      -- two skew lines
      (finrank K U = 1 → finrank K W = 1 → flat P U ∩ flat Q W = ∅ → ¬ Parallel U W →
        JoinHasDim K (flat P U) (flat Q W) 3) ∧
      -- a plane and a line that meet in one point
      (finrank K U = 2 → finrank K W = 1 → (∃ R, flat P U ∩ flat Q W = {R}) →
        JoinHasDim K (flat P U) (flat Q W) 3) ∧
      -- dimensions 3 and 2, no common point, directions with only zero in common
      (finrank K U = 3 → finrank K W = 2 → flat P U ∩ flat Q W = ∅ → U ⊓ W = ⊥ →
        JoinHasDim K (flat P U) (flat Q W) 6) ∧
      -- two different parallel planes
      (finrank K U = 2 → finrank K W = 2 → flat P U ≠ flat Q W → Parallel U W →
        JoinHasDim K (flat P U) (flat Q W) 3)) ∧
    ((∃ (P Q : X) (U W : Submodule K V), finrank K U = 1 ∧ finrank K W = 1 ∧
        flat P U ∩ flat Q W = ∅ ∧ ¬ Parallel U W) ∧
      (∃ (P Q : X) (U W : Submodule K V), finrank K U = 2 ∧ finrank K W = 1 ∧
        ∃ R, flat P U ∩ flat Q W = {R}) ∧
      (∃ (P Q : X) (U W : Submodule K V), finrank K U = 3 ∧ finrank K W = 2 ∧
        flat P U ∩ flat Q W = ∅ ∧ U ⊓ W = ⊥) ∧
      ∃ (P Q : X) (U W : Submodule K V), finrank K U = 2 ∧ finrank K W = 2 ∧
        flat P U ≠ flat Q W ∧ Parallel U W) := by
  have : FiniteDimensional K V := .of_finrank_pos (by omega)
  have single : ∀ (R : X), flat R (⊥ : Submodule K V) = {R} := fun R => by
    ext S
    rw [mem_flat, Submodule.mem_bot, vsub_eq_zero_iff_eq, Set.mem_singleton_iff]
  refine ⟨fun P Q U W => ⟨fun hU hW hd hp => ?_, fun hU hW ⟨R, hR⟩ => ?_, fun hU hW hd hI => ?_,
    fun hU hW hne hp => ?_⟩, ?_⟩
  · have hlt : finrank K ↥(U ⊓ W) < finrank K U :=
      Submodule.finrank_lt_finrank_of_lt (inf_lt_left.2 fun h => hp (Or.inl h))
    have h := (join_rule P Q U W).2 hd
    rwa [show finrank K U + finrank K W - finrank K ↥(U ⊓ W) + 1 = 3 by omega] at h
  · have hm : R ∈ flat P U ∩ flat Q W := hR ▸ rfl
    have hI : U ⊓ W = ⊥ := direction_unique (K := K) (P := R) (Q := R) (by
      rw [← inter_eq hm.1 hm.2, hR, single])
    have h := (join_rule P Q U W).1 ⟨R, hm⟩
    rwa [hI, finrank_bot, hU, hW] at h
  · have h := (join_rule P Q U W).2 hd
    rwa [hI, finrank_bot, hU, hW] at h
  · have e : U = W := by
      rcases hp with h | h
      · exact Submodule.eq_of_le_of_finrank_eq h (hU.trans hW.symm)
      · exact (Submodule.eq_of_le_of_finrank_eq h (hW.trans hU.symm)).symm
    subst e
    have hd : flat P U ∩ flat Q U = ∅ := by
      by_contra hc
      obtain ⟨R, h1, h2⟩ := Set.ne_empty_iff_nonempty.1 hc
      exact hne ((flat_eq_of_mem h1).trans (flat_eq_of_mem h2).symm)
    have h := (join_rule P Q U U).2 hd
    rwa [inf_idem, hU] at h
  · -- the examples, from ten independent vectors
    have he : LinearIndependent K fun i : Fin 10 => finBasis K V (Fin.cast hV.symm i) :=
      (finBasis K V).linearIndependent.comp _ (Fin.cast_injective _)
    set e := fun i : Fin 10 => finBasis K V (Fin.cast hV.symm i)
    obtain ⟨P⟩ := (inferInstance : Nonempty X)
    have dim := finrank_sp he
    have miss : ∀ (s t : Finset (Fin 10)) (i : Fin 10), i ∉ s ∪ t →
        flat P (sp K e s) ∩ flat (e i +ᵥ P) (sp K e t) = ∅ := by
      intro s t i hi
      rw [← Set.not_nonempty_iff_eq_empty, common_point_iff, vadd_vsub, sp_sup]
      exact he.notMem_span_image (by simpa using hi)
    have zero : ∀ s t : Finset (Fin 10), (s ∪ t).card = s.card + t.card →
        sp K e s ⊓ sp K e t = ⊥ := by
      intro s t h
      have := finrank_sp_inf he s t
      exact Submodule.finrank_eq_zero.1 (by omega)
    refine ⟨⟨P, e 2 +ᵥ P, sp K e {0}, sp K e {1}, dim _, dim _, miss _ _ _ (by decide), ?_⟩,
      ⟨P, P, sp K e {0, 1}, sp K e {2}, dim _, dim _, P, ?_⟩,
      ⟨P, e 5 +ᵥ P, sp K e {0, 1, 2}, sp K e {3, 4}, dim _, dim _, miss _ _ _ (by decide),
        zero _ _ (by decide)⟩,
      ⟨P, e 2 +ᵥ P, sp K e {0, 1}, sp K e {0, 1}, dim _, dim _, fun h => ?_, Or.inl le_rfl⟩⟩
    · have h0 := zero {0} {1} (by decide)
      have d0 : finrank K (sp K e {0}) = 1 := dim _
      have d1 : finrank K (sp K e {1}) = 1 := dim _
      rintro (h | h)
      · rw [inf_eq_left.2 h] at h0
        rw [h0, finrank_bot] at d0
        omega
      · rw [inf_eq_right.2 h] at h0
        rw [h0, finrank_bot] at d1
        omega
    · rw [inter_eq (self_mem_flat _ _) (self_mem_flat _ _), zero _ _ (by decide), single]
    · have hm := miss {0, 1} {0, 1} 2 (by decide)
      rw [← h, Set.inter_self] at hm
      exact Set.notMem_empty P (hm ▸ self_mem_flat P _)

/-! ### Count equations -/

/-- The linear map `v ↦ a₁v₁ + ⋯ + aₙvₙ`, the left side of one equation. -/
def leftSide {n : ℕ} (a : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun v := a ⬝ᵥ v
  map_add' := dotProduct_add a
  map_smul' c v := dotProduct_smul c a v

/-- `one-more-equation`: the solutions of a system `Ax = b` form a plane in `ℝ⁵`, and the equation
`a₁x₁ + ⋯ + a₅x₅ = c` is added. The new solutions are the same plane, a line, or nothing. For every
such system each of the three cases occurs for some new equation, and it can be chosen with
coefficients that are not all zero. A single point and a flat of dimension `3` never occur. Such
systems exist. -/
theorem one_more_equation :
    (∀ (m : ℕ) (A : Matrix (Fin m) (Fin 5) ℝ) (b : Fin m → ℝ), HasDim ℝ {x | A.mulVec x = b} 2 →
      let new : (Fin 5 → ℝ) → ℝ → Set (Fin 5 → ℝ) := fun a c => {x | A.mulVec x = b ∧ a ⬝ᵥ x = c}
      (∀ a c, new a c = {x | A.mulVec x = b} ∨ HasDim ℝ (new a c) 1 ∨ new a c = ∅) ∧
      (∃ a ≠ 0, ∃ c, new a c = {x | A.mulVec x = b}) ∧
      (∃ a ≠ 0, ∃ c, HasDim ℝ (new a c) 1) ∧
      (∃ a ≠ 0, ∃ c, new a c = ∅) ∧
      ∀ a c, ¬ HasDim ℝ (new a c) 0 ∧ ¬ HasDim ℝ (new a c) 3) ∧
    ∃ (m : ℕ) (A : Matrix (Fin m) (Fin 5) ℝ) (b : Fin m → ℝ), HasDim ℝ {x | A.mulVec x = b} 2 := by
  refine ⟨fun m A b hF => ?_, ?_⟩
  · intro new
    have hF' := hF
    obtain ⟨P, W, hS, -, hW⟩ := hF'
    have hnew : ∀ a c, new a c = {x | x ∈ flat P W ∧ a ⬝ᵥ x = c} := fun a c => by
      rw [← hS]; rfl
    -- the equation is constant on the plane
    have const : ∀ a, W ≤ LinearMap.ker (leftSide a) → ∀ x ∈ flat P W, a ⬝ᵥ x = a ⬝ᵥ P := by
      rintro a h _ ⟨w, hw, rfl⟩
      have h0 : a ⬝ᵥ w = 0 := h hw
      rw [vadd_eq_add, dotProduct_add, h0, zero_add]
    -- the equation cuts the plane
    have cut : ∀ a c, ¬ W ≤ LinearMap.ker (leftSide a) → HasDim ℝ (new a c) 1 := by
      intro a c h
      obtain ⟨w, hw, hne⟩ := not_le_iff_exists_mem_notMem.1 h
      replace hne : a ⬝ᵥ w ≠ 0 := hne
      set H := LinearMap.ker (leftSide a)
      have hR : ((c - a ⬝ᵥ P) / (a ⬝ᵥ w)) • w +ᵥ P ∈ flat P W := ⟨_, W.smul_mem _ hw, rfl⟩
      set R := ((c - a ⬝ᵥ P) / (a ⬝ᵥ w)) • w +ᵥ P with hRdef
      have hRc : a ⬝ᵥ R = c := by
        rw [hRdef, vadd_eq_add, dotProduct_add, dotProduct_smul, smul_eq_mul]
        field_simp
        ring
      refine ⟨R, W ⊓ H, ?_, inferInstance, ?_⟩
      · rw [hnew, flat_eq_of_mem hR]
        ext x
        have hx : x -ᵥ R ∈ H ↔ a ⬝ᵥ x = c := by
          change a ⬝ᵥ (x - R) = 0 ↔ _
          rw [dotProduct_sub, hRc, sub_eq_zero]
        rw [mem_flat, Submodule.mem_inf, hx]
        exact and_congr_left fun _ => mem_flat
      · have h1 := finrank_sum W H
        have h2 := Submodule.finrank_lt_finrank_of_lt (right_lt_sup.2 h)
        have h3 := Submodule.finrank_le (W ⊔ H)
        have h4 := LinearMap.finrank_range_add_finrank_ker (leftSide a)
        have h5 := Submodule.finrank_le (LinearMap.range (leftSide a))
        rw [finrank_fin_fun] at h3 h4
        rw [finrank_self] at h5
        change _ + finrank ℝ H = 5 at h4
        omega
    have three : ∀ a c, new a c = {x | A.mulVec x = b} ∨ HasDim ℝ (new a c) 1 ∨ new a c = ∅ := by
      intro a c
      by_cases h : W ≤ LinearMap.ker (leftSide a)
      · by_cases hc : a ⬝ᵥ P = c
        · left
          rw [hnew, hS]
          exact Set.ext fun x => ⟨fun hx => hx.1, fun hx => ⟨hx, (const a h x hx).trans hc⟩⟩
        · right; right
          rw [hnew]
          exact Set.eq_empty_of_forall_notMem fun x hx => hc ((const a h x hx.1).symm.trans hx.2)
      · exact Or.inr (Or.inl (cut a c h))
    -- an equation, not `0 = 0`, whose left side is `0` on the direction of the plane
    obtain ⟨a, ha, haW⟩ : ∃ a : Fin 5 → ℝ, a ≠ 0 ∧ W ≤ LinearMap.ker (leftSide a) := by
      have hlt : W < ⊤ := lt_top_iff_ne_top.2 fun h => by
        rw [h, finrank_top, finrank_fin_fun] at hW
        omega
      obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top W hlt
      have hfa : f = leftSide fun i => f (Pi.single i 1) := by
        refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
        simp [leftSide]
      refine ⟨fun i => f (Pi.single i 1), fun h => hf ?_, hfa ▸ hle⟩
      rw [hfa, h]
      ext
      simp [leftSide]
    refine ⟨three, ⟨a, ha, a ⬝ᵥ P, ?_⟩, ?_, ⟨a, ha, a ⬝ᵥ P + 1, ?_⟩, fun a c => ?_⟩
    · rw [hnew, hS]
      exact Set.ext fun x => ⟨fun hx => hx.1, fun hx => ⟨hx, const a haW x hx⟩⟩
    · obtain ⟨w, hw, h0⟩ := W.exists_mem_ne_zero_of_ne_bot fun h => by
        rw [h, finrank_bot] at hW
        omega
      exact ⟨w, h0, 0, cut w 0 fun h => h0 (dotProduct_self_eq_zero.1 (h hw))⟩
    · rw [hnew]
      refine Set.eq_empty_of_forall_notMem fun x hx => ?_
      have := (const a haW x hx.1).symm.trans hx.2
      linarith
    · have no : ∀ d, d ≠ 1 → d ≠ 2 → ¬ HasDim ℝ (new a c) d := by
        intro d h1 h2 h
        rcases three a c with e | e | e
        · exact h2 (h.unique (e ▸ hF))
        · exact h1 (h.unique e)
        · obtain ⟨Q, U, hQ, -⟩ := h
          exact Set.notMem_empty Q (e ▸ hQ ▸ self_mem_flat Q U)
      exact ⟨no 0 (by omega) (by omega), no 3 (by omega) (by omega)⟩
  · have he := (Pi.basisFun ℝ (Fin 5)).linearIndependent
    obtain ⟨A, b, h⟩ := enough_equations 0 (sp ℝ (Pi.basisFun ℝ (Fin 5)) {0, 1})
    exact ⟨_, A, b, 0, _, h.symm, inferInstance, finrank_sp he _⟩

/-- `m` linear equations with real coefficients can have exactly the solutions `F`. -/
def GivenBy {n : ℕ} (F : Set (Fin n → ℝ)) (m : ℕ) : Prop :=
  ∃ (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ), F = {x | A.mulVec x = b}

/-- A flat of dimension `d` in `ℝⁿ` needs `n - d` equations, and no fewer. -/
theorem least_equations {n d : ℕ} {F : Set (Fin n → ℝ)} (h : HasDim ℝ F d) :
    IsLeast {m | GivenBy F m} (n - d) := by
  obtain ⟨P, W, rfl, -, rfl⟩ := h
  exact ⟨enough_equations P W, fun m ⟨A, b, e⟩ => no_fewer P W A b e⟩

/-- `equations-needed`: the smallest numbers of equations are 2, 4, 4 and 0, for every line of `ℝ³`,
every line of `ℝ⁵`, every point of `ℝ⁴`, and all of `ℝ³`; in general it is `n - d`. If two equations
describe a line in `ℝ³`, then each of them describes a plane that contains the line. -/
theorem equations_needed :
    (∀ F : Set (Fin 3 → ℝ), HasDim ℝ F 1 → IsLeast {m | GivenBy F m} 2) ∧
    (∀ F : Set (Fin 5 → ℝ), HasDim ℝ F 1 → IsLeast {m | GivenBy F m} 4) ∧
    (∀ P : Fin 4 → ℝ, IsLeast {m | GivenBy {P} m} 4) ∧
    IsLeast {m | GivenBy (Set.univ : Set (Fin 3 → ℝ)) m} 0 ∧
    (∀ (n d : ℕ) (F : Set (Fin n → ℝ)), HasDim ℝ F d → IsLeast {m | GivenBy F m} (n - d)) ∧
    (∀ (A : Matrix (Fin 2) (Fin 3) ℝ) (b : Fin 2 → ℝ), HasDim ℝ {x | A.mulVec x = b} 1 →
      ∀ i, HasDim ℝ {x | A i ⬝ᵥ x = b i} 2 ∧ {x | A.mulVec x = b} ⊆ {x | A i ⬝ᵥ x = b i}) := by
  refine ⟨fun F h => least_equations h, fun F h => least_equations h,
    fun P => least_equations (hasDim_singleton P),
    ⟨⟨0, 0, ?_⟩, fun m _ => Nat.zero_le m⟩, fun n d F h => least_equations h, fun A b h i => ?_⟩
  · ext x
    simp
  · have hsub : {x | A.mulVec x = b} ⊆ {x | A i ⬝ᵥ x = b i} := fun x hx => congrFun hx i
    refine ⟨?_, hsub⟩
    obtain ⟨p, hp⟩ : ∃ p, A.mulVec p = b := by
      obtain ⟨P, W, e, -⟩ := h
      exact ⟨P, (e ▸ self_mem_flat P W : P ∈ {x | A.mulVec x = b})⟩
    -- the single equation as a system
    let B : Matrix (Fin 1) (Fin 3) ℝ := fun _ => A i
    have hB : {x | A i ⬝ᵥ x = b i} = solutions B fun _ => b i := by
      ext x
      exact ⟨fun hx => funext fun _ => hx, fun hx => congrFun hx 0⟩
    have hBf := solutions_eq_flat B (fun _ => b i) (p := p) (funext fun _ => congrFun hp i)
    have hr := finrank_nullSpace B
    have hr1 : B.rank ≤ 1 := by simpa using B.rank_le_height
    -- the left side is not zero: otherwise the other equation alone would describe the line
    have hr0 : B.rank ≠ 0 := by
      intro h0
      have hz : ∀ x, A i ⬝ᵥ x = 0 := fun x => by
        have ht : nullSpace B = ⊤ := Submodule.eq_top_of_finrank_eq (by
          rw [finrank_fin_fun]; omega)
        have hx : x ∈ nullSpace B := ht ▸ Submodule.mem_top
        exact congrFun ((mem_nullSpace B x).1 hx) 0
      obtain ⟨j, hj⟩ : ∃ j : Fin 2, ∀ k, k = i ∨ k = j :=
        (by decide : ∀ i : Fin 2, ∃ j : Fin 2, ∀ k, k = i ∨ k = j) i
      have hg : GivenBy {x | A.mulVec x = b} 1 := by
        refine ⟨fun _ => A j, fun _ => b j, Set.ext fun x => ⟨fun hx => funext fun _ =>
          congrFun hx j, fun hx => funext fun k => ?_⟩⟩
        rcases hj k with rfl | rfl
        · exact (hz x).trans ((hz p).symm.trans (congrFun hp k))
        · exact congrFun hx 0
      have := (least_equations h).2 hg
      omega
    rw [hB, hBf]
    exact ⟨p, _, rfl, inferInstance, by omega⟩

end Arche.Drills.Items.WhenFlatsMeet
