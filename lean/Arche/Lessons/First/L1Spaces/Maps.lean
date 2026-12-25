import Arche.Lessons.First.L1Spaces.Spans

/-!
# Kernels, images, solutions and the space of linear maps

Certificates of `lin.spaces.kernel-image.proof`, `lin.spaces.solutions.proof`, `lin.spaces.maps.proof` and
`lin.spaces.eg-doubling-plus-one`. A linear map is a function with the two equations of the prose.
-/

open Set Function

namespace Arche.Lessons.First.L1Spaces.Maps
open Spans (IsSubspace subspace_test)

/-- `T` is linear over `K`: `T(x+y) = T(x) + T(y)` and `T(rx) = rT(x)`. -/
def IsLin (K : Type*) {V Y : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
    (T : V → Y) : Prop :=
  (∀ x y, T (x + y) = T x + T y) ∧ ∀ (r : K) (x), T (r • x) = r • T x

variable {K V Y Z : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
  [AddCommGroup Z] [Module K Z]

/-! ### Kernel and image -/

/-- Step 1: `T(0) = T(0·0) = 0·T(0) = 0`. -/
lemma IsLin.zero {T : V → Y} (hT : IsLin K T) : T 0 = 0 := by
  calc T 0 = T ((0 : K) • 0) := by rw [zero_smul]
    _ = (0 : K) • T 0 := hT.2 0 0
    _ = 0 := zero_smul K _

/-- Step 1: `T(-v) = T((-1)v) = (-1)T(v) = -T(v)`. -/
lemma IsLin.neg {T : V → Y} (hT : IsLin K T) (v : V) : T (-v) = -T v := by
  calc T (-v) = T ((-1 : K) • v) := by rw [neg_one_smul]
    _ = (-1 : K) • T v := hT.2 _ v
    _ = -T v := neg_one_smul K _

lemma IsLin.sub {T : V → Y} (hT : IsLin K T) (v w : V) : T (v - w) = T v - T w := by
  rw [sub_eq_add_neg, hT.1, hT.neg, ← sub_eq_add_neg]

/-- Certifies `lin.spaces.kernel-image.proof`: parts (a), (b) and (c). -/
theorem kernel_image {T : V → Y} (hT : IsLin K T) :
    (T 0 = 0 ∧ ∀ v, T (-v) = -T v) ∧
    ((∀ U : Set V, IsSubspace K U → IsSubspace K (T '' U)) ∧
      (∀ X : Set Y, IsSubspace K X → IsSubspace K {v | T v ∈ X}) ∧
      IsSubspace K (range T) ∧ IsSubspace K {v | T v = 0}) ∧
    (Injective T ↔ {v | T v = 0} = {0}) := by
  -- Step 2
  have im : ∀ U : Set V, IsSubspace K U → IsSubspace K (T '' U) := by
    intro U hU
    refine subspace_test ⟨0, 0, hU.1, hT.zero⟩ ?_
    rintro _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩ r
    exact ⟨u + r • u', hU.2.1 u hu _ (hU.2.2 r u' hu'), by rw [hT.1, hT.2]⟩
  have pre : ∀ X : Set Y, IsSubspace K X → IsSubspace K {v | T v ∈ X} := by
    intro X hX
    refine subspace_test ⟨0, by rw [mem_ofPred_eq, hT.zero]; exact hX.1⟩ fun v hv v' hv' r => ?_
    rw [mem_ofPred_eq, hT.1, hT.2]
    exact hX.2.1 _ hv _ (hX.2.2 r _ hv')
  refine ⟨⟨hT.zero, hT.neg⟩, ⟨im, pre, ?_, ?_⟩, ?_, ?_⟩
  · rw [← image_univ]
    exact im univ ⟨trivial, fun _ _ _ _ => trivial, fun _ _ _ => trivial⟩
  · exact pre {0} ⟨rfl, by rintro _ rfl _ rfl; exact add_zero 0, by rintro r _ rfl; exact smul_zero r⟩
  · -- Step 3
    intro inj
    refine Subset.antisymm (fun v hv => ?_) (singleton_subset_iff.mpr hT.zero)
    exact inj ((show T v = 0 from hv).trans hT.zero.symm)
  · intro h v w e
    have m : v - w ∈ {v | T v = 0} := by rw [mem_ofPred_eq, hT.sub, e, sub_self]
    rw [h] at m
    exact sub_eq_zero.mp m

/-! ### Solutions of `T(v) = b` -/

/-- Certifies `lin.spaces.solutions.proof`: parts (a), (b) and (c), then the closing sentence: the kernel
acts on the solutions by `v ↦ v + n` (simply transitively, by (b)), and for every `b'` the solution set is
empty or the image of the kernel under an injective map `n ↦ v₁ + n`. -/
theorem solutions {T : V → Y} (hT : IsLin K T) {b : Y} {v₀ : V} (h₀ : T v₀ = b) :
    {v | T v = b} = {v | ∃ n, T n = 0 ∧ v = v₀ + n} ∧
    (∀ v v', T v = b → T v' = b → ∃! n, T n = 0 ∧ v + n = v') ∧
    ((∀ (b' : Y) (v v' : V), T v = b → T v' = b' → T (v + v') = b + b') ∧
      ∀ (r : K) (v : V), T v = b → T (r • v) = r • b) ∧
    (∀ v n, T v = b → T n = 0 → T (v + n) = b) ∧
    ∀ b' : Y, {v | T v = b'} = ∅ ∨ ∃ v₁, BijOn (fun n => v₁ + n) {n | T n = 0} {v | T v = b'} := by
  -- Step 1, for any right side and any solution
  have s1 : ∀ (b : Y) (v₀ : V), T v₀ = b → ∀ v, T v = b ↔ ∃ n, T n = 0 ∧ v = v₀ + n := by
    intro b v₀ h₀ v
    constructor
    · intro hv
      exact ⟨v - v₀, by rw [hT.sub, hv, h₀, sub_self], by abel⟩
    · rintro ⟨n, hn, rfl⟩
      rw [hT.1, h₀, hn, add_zero]
  refine ⟨Set.ext (s1 b v₀ h₀), ?_, ⟨?_, ?_⟩, fun v n hv hn => (s1 b v hv _).mpr ⟨n, hn, rfl⟩, ?_⟩
  · -- Step 2
    intro v v' hv hv'
    refine ⟨v' - v, ⟨by rw [hT.sub, hv, hv', sub_self], by abel⟩, ?_⟩
    rintro n ⟨-, rfl⟩
    abel
  · -- Step 3
    intro b' v v' hv hv'
    rw [hT.1, hv, hv']
  · intro r v hv
    rw [hT.2, hv]
  · intro b'
    rcases eq_empty_or_nonempty {v | T v = b'} with h | ⟨v₁, h₁⟩
    · exact Or.inl h
    · refine Or.inr ⟨v₁, fun n hn => (s1 b' v₁ h₁ _).mpr ⟨n, hn, rfl⟩,
        fun _ _ _ _ e => add_left_cancel e, fun v hv => ?_⟩
      obtain ⟨n, hn, e⟩ := (s1 b' v₁ h₁ v).mp hv
      exact ⟨n, hn, e.symm⟩

/-! ### The space of linear maps -/

/-- Step 1: `S + rT` is linear. -/
lemma IsLin.add_smul {S T : V → Y} (hS : IsLin K S) (hT : IsLin K T) (r : K) : IsLin K (S + r • T) := by
  constructor
  · intro v w
    simp only [Pi.add_apply, Pi.smul_apply, hS.1, hT.1, smul_add]
    abel
  · intro s v
    calc S (s • v) + r • T (s • v) = s • S v + (r * s) • T v := by rw [hS.2, hT.2, mul_smul]
      _ = s • S v + (s * r) • T v := by rw [mul_comm]
      _ = s • (S v + r • T v) := by rw [smul_add, mul_smul]

lemma isLin_zero : IsLin K (0 : V → Y) :=
  ⟨fun _ _ => (add_zero 0).symm, fun r _ => (smul_zero r).symm⟩

/-- Certifies `lin.spaces.maps.proof`: parts (a), (b) and (c). Functions are added and scaled value by
value. -/
theorem maps :
    ((∀ S T : V → Y, IsLin K S → IsLin K T → IsLin K (S + T)) ∧
      (∀ (r : K) (T : V → Y), IsLin K T → IsLin K (r • T)) ∧
      IsSubspace K {T : V → Y | IsLin K T}) ∧
    ((∀ (T : V → Y) (S : Y → Z), IsLin K T → IsLin K S → IsLin K (S ∘ T)) ∧
      ∀ (T T' : V → Y) (S S' : Y → Z) (r : K), IsLin K T → IsLin K T' → IsLin K S → IsLin K S' →
        S ∘ (T + T') = S ∘ T + S ∘ T' ∧ (S + S') ∘ T = S ∘ T + S' ∘ T ∧
        S ∘ (r • T) = r • (S ∘ T) ∧ r • (S ∘ T) = (r • S) ∘ T) ∧
    ∀ T : V → Y, IsLin K T → Bijective T →
      (∃ R : Y → V, LeftInverse R T ∧ RightInverse R T) ∧
      ∀ R : Y → V, LeftInverse R T → RightInverse R T → IsLin K R := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · -- Step 1 with `r = 1`
    intro S T hS hT
    simpa using hS.add_smul hT 1
  · -- Step 1 with `S = 0`
    intro r T hT
    simpa using isLin_zero.add_smul hT r
  · exact subspace_test ⟨0, isLin_zero⟩ fun S hS T hT r => IsLin.add_smul hS hT r
  · -- Step 2
    intro T S hT hS
    exact ⟨fun v w => by simp only [comp_apply, hT.1, hS.1], fun r v => by simp only [comp_apply, hT.2, hS.2]⟩
  · intro T T' S S' r _ _ hS _
    exact ⟨funext fun v => hS.1 (T v) (T' v), rfl, funext fun v => hS.2 r (T v), rfl⟩
  · -- Step 3
    intro T hT bij
    refine ⟨bijective_iff_has_inverse.mp bij, fun R l r => ⟨fun y y' => ?_, fun s y => ?_⟩⟩
    · have e : T (R y + R y') = y + y' := by rw [hT.1, r y, r y']
      rw [← e, l]
    · have e : T (s • R y) = s • y := by rw [hT.2, r y]
      rw [← e, l]

/-! ### Double and add one -/

/-- The map `T(a)ₙ = aₙ₊₁ - 2aₙ` on sequences, where `2 = 1 + 1`. -/
def step (K : Type*) [Field K] (a : ℕ → K) : ℕ → K := fun n => a (n + 1) - (1 + 1) * a n

lemma step_isLin : ∀ (F : Type*) [Field F], IsLin F (step F) := by
  intro F _
  refine ⟨fun a b => funext fun n => ?_, fun r a => funext fun n => ?_⟩
  · simp only [step, Pi.add_apply]; ring
  · simp only [step, Pi.smul_apply, smul_eq_mul]; ring

lemma step_eqn : ∀ (F : Type*) [Field F] (a : ℕ → F),
    (∀ n, a (n + 1) = (1 + 1) * a n + 1) ↔ step F a = fun _ => 1 := by
  intro F _ a
  rw [funext_iff]
  exact forall_congr' fun n => by rw [step, sub_eq_iff_eq_add']

lemma step_const : ∀ (F : Type*) [Field F] (c : F), step F (fun _ => c) = (fun _ => 1) ↔ c = -1 := by
  intro F _ c
  rw [← step_eqn]
  exact ⟨fun h => by linear_combination -h 0, fun h _ => by rw [h]; ring⟩

lemma step_ker : ∀ (F : Type*) [Field F] (a : ℕ → F), step F a = 0 ↔ ∀ n, a n = (1 + 1) ^ n * a 0 := by
  intro F _ a
  constructor
  · intro h n
    induction n with
    | zero => simp
    | succ n ih =>
      have : a (n + 1) = (1 + 1) * a n := sub_eq_zero.mp (congrFun h n)
      rw [this, ih]; ring
  · intro h
    funext n
    simp only [step, Pi.zero_apply]
    rw [h (n + 1), h n]; ring

/-- All solutions, from the constant one and the kernel. -/
lemma step_all : ∀ (F : Type*) [Field F] (a : ℕ → F),
    step F a = (fun _ => 1) ↔ ∃ c : F, ∀ n, a n = c * (1 + 1) ^ n - 1 := by
  intro F _ a
  have s := Set.ext_iff.mp (solutions (step_isLin F) ((step_const F (-1)).mpr rfl)).1 a
  simp only [mem_ofPred_eq] at s
  rw [s]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k 0, fun n => ?_⟩
    rw [Pi.add_apply, (step_ker F k).mp hk n]; ring
  · rintro ⟨c, hc⟩
    refine ⟨fun n => c * (1 + 1) ^ n, (step_ker F _).mpr fun n => by ring, funext fun n => ?_⟩
    rw [hc n, Pi.add_apply]; ring

lemma step_start : ∀ (F : Type*) [Field F] (a : ℕ → F) (c : F),
    (∀ n, a n = c * (1 + 1) ^ n - 1) → a 0 = c - 1 :=
  fun F _ a c h => by simpa using h 0

/-- Certifies `lin.spaces.eg-doubling-plus-one`. In order: `T` is linear; the equation is `T(a) = (1,1,…)`;
the constant solution is `-1`; the kernel; all solutions, with `a₀ = c - 1`; the start `0` over `ℚ` with its
first values; the case `1 + 1 = 0`; zero is no solution, and the solutions are no subspace; the sum of two
solutions. -/
theorem doubling_plus_one (K : Type*) [Field K] :
    IsLin K (step K) ∧
    (∀ a : ℕ → K, (∀ n, a (n + 1) = (1 + 1) * a n + 1) ↔ step K a = fun _ => 1) ∧
    (∀ c : K, step K (fun _ => c) = (fun _ => 1) ↔ c = -1) ∧
    (∀ a : ℕ → K, step K a = 0 ↔ ∀ n, a n = (1 + 1) ^ n * a 0) ∧
    (∀ a : ℕ → K, step K a = (fun _ => 1) ↔ ∃ c : K, ∀ n, a n = c * (1 + 1) ^ n - 1) ∧
    (∀ (a : ℕ → K) (c : K), (∀ n, a n = c * (1 + 1) ^ n - 1) → a 0 = c - 1) ∧
    (∀ a : ℕ → ℚ, step ℚ a = (fun _ => 1) → a 0 = 0 →
      (∀ n, a n = 2 ^ n - 1) ∧ a 1 = 1 ∧ a 2 = 3 ∧ a 3 = 7 ∧ a 4 = 15) ∧
    ((1 + 1 : K) = 0 → ∀ a : ℕ → K, step K a = (fun _ => 1) → ∀ n, 1 ≤ n → a n = 1) ∧
    (step K 0 ≠ (fun _ => 1) ∧ ¬ IsSubspace K {a : ℕ → K | step K a = fun _ => 1}) ∧
    ∀ a a' : ℕ → K, step K a = (fun _ => 1) → step K a' = (fun _ => 1) →
      ∀ n, (a + a') (n + 1) = (1 + 1) * (a + a') n + (1 + 1) := by
  have zero : step K 0 ≠ (fun _ => 1) := by
    rw [(step_isLin K).zero]
    exact fun h => zero_ne_one (congrFun h 0)
  refine ⟨step_isLin K, step_eqn K, step_const K, step_ker K, step_all K, step_start K,
    ?_, ?_, ⟨zero, fun h => zero h.1⟩, ?_⟩
  · intro a h h0
    obtain ⟨c, hc⟩ := (step_all ℚ a).mp h
    have c1 : c = 1 := by linear_combination h0 - step_start ℚ a c hc
    have f : ∀ n, a n = 2 ^ n - 1 := fun n => by rw [hc n, c1, one_add_one_eq_two, one_mul]
    refine ⟨f, ?_, ?_, ?_, ?_⟩ <;> rw [f] <;> norm_num
  · intro two a h n hn
    obtain ⟨c, hc⟩ := (step_all K a).mp h
    rw [hc n, two, zero_pow (by omega)]
    linear_combination -two
  · intro a a' h h' n
    -- part (c) of the theorem on solutions
    have s := congrFun ((solutions (step_isLin K) h).2.2.1.1 _ a a' h h') n
    simp only [step, Pi.add_apply] at s ⊢
    linear_combination s

end Arche.Lessons.First.L1Spaces.Maps
