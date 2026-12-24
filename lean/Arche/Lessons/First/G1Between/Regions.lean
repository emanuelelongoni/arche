import Arche.Lessons.First.G1Between.Sides
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card

set_option autoImplicit false

/-!
The regions into which the hyperplanes `{λ_i = 0}` of a frame divide the space.

`HasDim K V n` says that the space has the dimension `n`, `Independent K P` that the `n + 1` points
`P_i` are independent, so that they form a frame, and `IsCoord P R l` that `l` is the list of the
barycentric coordinates of `R` (`G1Affine.Frames`).
-/

namespace Arche.Lessons.First.G1Between.Regions

open Arche.Lessons.First.G1Affine.Frames Sides
open Arche.Developments.PointsWithoutOrigin.Claim2 (average)

variable {K V X : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] [AddTorsor V X] {n : ℕ}

/-- The points for which every `λ_i` is not 0 and has the sign `ε_i`. Here `true` stands for `+` and
`false` for `-`. -/
def region (c : Fin (n + 1) → X → K) (ε : Fin (n + 1) → Bool) : Set X :=
  {R | ∀ i, if ε i = true then 0 < c i R else c i R < 0}

/-- Step 1: part (a). -/
theorem hull_eq {P : Fin (n + 1) → X} (hd : HasDim K V n) (hP : Independent K P)
    {c : Fin (n + 1) → X → K} (hc : ∀ R, IsCoord P R fun i => c i R) :
    hull K (Set.range P) = {R | ∀ i, 0 ≤ c i R} := by
  ext R
  rw [← Set.image_univ, mem_hull_image]
  constructor
  · rintro ⟨l, hl, -, h⟩ i
    -- there is only one list of weights
    have : l = fun i => c i R := (existsUnique_coord hd hP R).unique h (hc R)
    simpa [this] using hl i
  · exact fun h => ⟨_, h, fun i hi => absurd (Set.mem_univ i) hi, hc R⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Each `λ_i` is an affine function that is not constant, because `n ≥ 1`. -/
theorem coord_function (hn : 1 ≤ n) {P : Fin (n + 1) → X} (hd : HasDim K V n)
    (hP : Independent K P) {c : Fin (n + 1) → X → K} (hc : ∀ R, IsCoord P R fun i => c i R)
    (i : Fin (n + 1)) : ∃ f : X →ᵃ[K] K, (∀ R, f R = c i R) ∧ ∃ A B, f A ≠ f B := by
  obtain ⟨⟨L, hL⟩, h1, h0, -⟩ := (coordinates hd P).2.2 hP c hc i
  have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨j, hj⟩ := exists_ne i
  refine ⟨{ toFun := c i, linear := L, map_vadd' := hL }, fun _ => rfl, P i, P j, ?_⟩
  change c i (P i) ≠ c i (P j)
  rw [h1, h0 j hj]
  exact one_ne_zero

/-- Step 2: a region is an intersection of open sides, so it is convex. -/
theorem region_convex (hn : 1 ≤ n) {P : Fin (n + 1) → X} (hd : HasDim K V n)
    (hP : Independent K P) {c : Fin (n + 1) → X → K} (hc : ∀ R, IsCoord P R fun i => c i R)
    (ε : Fin (n + 1) → Bool) : IsConvex K (region c ε) := by
  intro A hA B hB R hR i
  obtain ⟨f, hf, hne⟩ := coord_function hn hd hP hc i
  obtain ⟨⟨⟨hpos, hneg, -, -⟩, -, -⟩, -, -⟩ := crossing f hne
  have hA := hA i
  have hB := hB i
  simp only [← hf] at hA hB ⊢
  split_ifs at hA hB ⊢
  · exact hpos A hA B hB hR
  · exact hneg A hA B hB hR

/-- Step 3, first half: numbers with the sum 1 cannot all be negative. -/
theorem region_empty {P : Fin (n + 1) → X} {c : Fin (n + 1) → X → K}
    (hc : ∀ R, IsCoord P R fun i => c i R) {ε : Fin (n + 1) → Bool} (hε : ∀ i, ε i = false) :
    region c ε = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun R hR => ?_
  have h1 : ∑ i, c i R ≤ 0 := Finset.sum_nonpos fun i _ => by
    have := hR i
    rw [hε i] at this
    exact le_of_lt (by simpa using this)
  rw [(hc R).1] at h1
  exact absurd h1 (not_le.2 one_pos)

/-- Step 3, second half: with `p ≥ 1` signs `+` and `q` signs `-` take the weights `(1 + q) / p` and
`-1`. -/
theorem region_nonempty {P : Fin (n + 1) → X} (hd : HasDim K V n) (hP : Independent K P)
    {c : Fin (n + 1) → X → K} (hc : ∀ R, IsCoord P R fun i => c i R) {ε : Fin (n + 1) → Bool}
    (hε : ∃ i, ε i = true) : (region c ε).Nonempty := by
  let p := (Finset.univ.filter fun i => ε i = true).card
  let q := (Finset.univ.filter fun i => ¬ ε i = true).card
  have hp : (0 : K) < p := by
    obtain ⟨i, hi⟩ := hε
    exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨i, by simp [hi]⟩)
  have hq : (0 : K) ≤ q := Nat.cast_nonneg _
  let l : Fin (n + 1) → K := fun i => if ε i = true then (1 + q) / p else -1
  have hl : ∑ i, l i = 1 := by
    simp only [l, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
    change (p : K) * ((1 + q) / p) + (q : K) * -1 = 1
    rw [mul_div_cancel₀ _ hp.ne']
    ring
  -- the point with these weights
  let R : X := average l P (P 0)
  have hR : IsCoord P R l := isCoord_of_origin hl (P 0) rfl
  have he : (fun i => c i R) = l := (existsUnique_coord hd hP R).unique (hc R) hR
  refine ⟨R, fun i => ?_⟩
  rw [show c i R = l i from congrFun he i]
  by_cases h : ε i = true
  · simp only [l, h, ite_true]
    exact div_pos (by linarith) hp
  · simp [l, h]

omit [IsStrictOrderedRing K] in
/-- A point lies in at most one region. -/
theorem region_unique {c : Fin (n + 1) → X → K} {ε ε' : Fin (n + 1) → Bool} {R : X}
    (h : R ∈ region c ε) (h' : R ∈ region c ε') : ε = ε' := by
  funext i
  have h := h i
  have h' := h' i
  cases hi : ε i <;> cases hi' : ε' i <;> simp only [hi, hi'] at h h' ⊢ <;>
    simp at h h' <;> exact absurd h h'.not_gt

/-- Certifies `geo.between.regions.proof`. The space has the dimension `n ≥ 1`, the points
`P_0, ..., P_n` form a frame, and `c i R` is the barycentric coordinate `λ_i(R)`. -/
theorem regions (hn : 1 ≤ n) (hd : HasDim K V n) (P : Fin (n + 1) → X) (hP : Independent K P)
    (c : Fin (n + 1) → X → K) (hc : ∀ R, IsCoord P R fun i => c i R) :
    -- (a)
    hull K (Set.range P) = {R | ∀ i, 0 ≤ c i R} ∧
    -- (b)
    (∀ ε : Fin (n + 1) → Bool, IsConvex K (region c ε) ∧
      ((∀ i, ε i = false) → region c ε = ∅) ∧
      (¬ (∀ i, ε i = false) → (region c ε).Nonempty)) ∧
    -- the regions are disjoint, together they are the points outside the hyperplanes, and
    -- `2^(n+1) - 1` of them are not empty
    (∀ ε ε', ε ≠ ε' → Disjoint (region c ε) (region c ε')) ∧
    (⋃ ε, region c ε) = {R | ∀ i, c i R ≠ 0} ∧
    {S | S.Nonempty ∧ ∃ ε, S = region c ε}.ncard = 2 ^ (n + 1) - 1 := by
  have hne : ∀ ε : Fin (n + 1) → Bool, ¬ (∀ i, ε i = false) → (region c ε).Nonempty :=
    fun ε h => region_nonempty hd hP hc (by simpa using h)
  refine ⟨hull_eq hd hP hc, fun ε => ⟨region_convex hn hd hP hc ε, region_empty hc, hne ε⟩,
    fun ε ε' h => Set.disjoint_left.2 fun R h1 h2 => h (region_unique h1 h2), ?_, ?_⟩
  · ext R
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨ε, h⟩ i
      have := h i
      split_ifs at this
      · exact this.ne'
      · exact this.ne
    · intro h
      refine ⟨fun i => decide (0 < c i R), fun i => ?_⟩
      by_cases h0 : 0 < c i R
      · simp only [h0, decide_true, ite_true]
      · simp only [h0, decide_false, Bool.false_eq_true, ite_false]
        exact lt_of_le_of_ne (not_lt.1 h0) (h i)
  · have hset : {S | S.Nonempty ∧ ∃ ε, S = region c ε} =
        region c '' ({fun _ => false}ᶜ : Set (Fin (n + 1) → Bool)) := by
      ext S
      constructor
      · rintro ⟨hS, ε, rfl⟩
        refine ⟨ε, ?_, rfl⟩
        rintro rfl
        rw [region_empty hc fun _ => rfl] at hS
        exact Set.not_nonempty_empty hS
      · rintro ⟨ε, hε, rfl⟩
        exact ⟨hne ε fun h => hε (funext h), ε, rfl⟩
    have hinj : Set.InjOn (region c) ({fun _ => false}ᶜ : Set (Fin (n + 1) → Bool)) := by
      intro ε hε ε' _ h
      obtain ⟨R, hR⟩ := hne ε fun h => hε (funext h)
      exact region_unique hR (h ▸ hR)
    rw [hset, hinj.ncard_image, Set.ncard_compl, Set.ncard_singleton,
      Nat.card_eq_fintype_card]
    simp

end Arche.Lessons.First.G1Between.Regions
