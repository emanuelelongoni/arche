import Arche.Developments.ThreePoints.Shared
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

/-!
Certificate for the claim `m6` of `dev.geo.affine.ceva.masses-and-water`, stated in the section
"Points and lines change places".

An affine space `X` over `K` with the shifts `V` is Mathlib's `AddTorsor V X`; `v +ᵥ P` is the point
`P + v` and `Q -ᵥ P` is the shift `Q - P`. A plane is a space with `Module.finrank K V = 2`.
From earlier certificates: `average l P O = O + l_1 (P_1 - O) + ... + l_n (P_n - O)`,
`OnOneLine K A B C`, `flat P U = P + U`, and `IsAffine K h`, which says `h(P + v) = h(P) + L(v)` for
a linear map `L`.
-/

namespace Arche.Developments.MassesAndWater.Claim6

open PointsWithoutOrigin.Claim2 (average average_indep)
open PointsWithoutOrigin.Claim4 (OnOneLine exists_triple)
open Lessons.First.G1Affine.Frames (IsAffine HasLinearPart flat)
open Lessons.First.G1Affine.Determined (map_average)

section
variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

/-- The balance point of the masses `a` in `A`, `b` in `B`, `c` in `C`: with `s = a + b + c`, the
average `(a/s) A + (b/s) B + (c/s) C`, computed from the origin `O`. -/
def balance (a b c : K) (A B C O : X) : X :=
  average ![a / (a + b + c), b / (a + b + c), c / (a + b + c)] ![A, B, C] O

theorem weights {a b c : K} (hs : a + b + c ≠ 0) :
    ∑ i, ![a / (a + b + c), b / (a + b + c), c / (a + b + c)] i = 1 := by
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [← add_div, ← add_div, div_self hs]

/-- The height of the balance point is the average of the heights. -/
theorem height {h : X → K} (hh : IsAffine K h) {a b c : K} (hs : a + b + c ≠ 0) (A B C O : X) :
    h (balance a b c A B C O) = (a * h A + b * h B + c * h C) / (a + b + c) := by
  rw [balance, map_average hh _ (weights hs) O (0 : K)]
  simp only [average, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, vsub_eq_sub, sub_zero, smul_eq_mul, vadd_eq_add, add_zero]
  ring

/-- A height with three equal values at the corners of a triangle of a plane is constant. -/
theorem constant (hV : Module.finrank K V = 2) {A B C : X} (hABC : ¬ OnOneLine K A B C)
    {h : X → K} (hh : IsAffine K h) {k : K} (hA : h A = k) (hB : h B = k) (hC : h C = k) (P : X) :
    h P = k := by
  obtain ⟨a, b, c, h1, h2⟩ := exists_triple hV hABC P
  have h3 := height hh (a := a) (b := b) (c := c) (by rw [h1]; exact one_ne_zero) A B C P
  rw [balance, h1, div_one, div_one, div_one, ← h2 P, hA, hB, hC, div_one] at h3
  linear_combination h3 + k * h1

/-- The zeros of a height that is not constant form a line `P + U`, `dim U = 1`. -/
theorem zeros_line (hV : Module.finrank K V = 2) {h : X → K} (hh : IsAffine K h) {A B : X}
    (hAB : h A ≠ h B) :
    ∃ (P : X) (U : Submodule K V), Module.finrank K U = 1 ∧ {R | h R = 0} = flat P U := by
  obtain ⟨L, hL⟩ := hh
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  have hL0 : L ≠ 0 := by
    rintro rfl
    have h1 := hL B (A -ᵥ B)
    rw [vsub_vadd, LinearMap.zero_apply, zero_vadd] at h1
    exact hAB h1
  have hr : Function.Surjective L := LinearMap.surjective hL0
  obtain ⟨v, hv⟩ := hr (-h A)
  have hP : h (v +ᵥ A) = 0 := by rw [hL, hv, vadd_eq_add, neg_add_cancel]
  refine ⟨v +ᵥ A, LinearMap.ker L, ?_, ?_⟩
  · have h1 := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.2 hr, finrank_top, Module.finrank_self, hV] at h1
    omega
  · ext R
    have hR : h R = L (R -ᵥ (v +ᵥ A)) := by
      conv_lhs => rw [← vsub_vadd R (v +ᵥ A), hL, hP, vadd_eq_add, add_zero]
    constructor
    · exact fun h0 => ⟨R -ᵥ (v +ᵥ A), hR.symm.trans h0, (vsub_vadd _ _).symm⟩
    · rintro ⟨u, hu, rfl⟩
      rw [vadd_vsub] at hR
      exact hR.trans hu

end

/-- The claim `m6`. -/
theorem certificate (K V X : Type*) [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
    -- let `A`, `B`, `C` be the corners of a triangle in a plane
    (hV : Module.finrank K V = 2) (A B C : X) (hABC : ¬ OnOneLine K A B C) :
    -- let `a`, `b`, `c` be masses with `a + b + c ≠ 0`
    (∀ a b c : K, a + b + c ≠ 0 →
      -- the balance point does not depend on the origin
      (∀ O O' : X, balance a b c A B C O = balance a b c A B C O') ∧
      -- its height is the average of the heights
      (∀ h : X → K, IsAffine K h → ∀ O : X,
        h (balance a b c A B C O) = (a * h A + b * h B + c * h C) / (a + b + c)) ∧
      -- so it lies on the line `h = 0` iff `a h(A) + b h(B) + c h(C) = 0`
      (∀ h : X → K, IsAffine K h → ∀ O : X,
        (balance a b c A B C O ∈ {R | h R = 0} ↔ a * h A + b * h B + c * h C = 0)) ∧
      -- multiplying all masses by `k ≠ 0` does not change the balance point
      (∀ k : K, k ≠ 0 → k * a + k * b + k * c ≠ 0 ∧
        ∀ O : X, balance (k * a) (k * b) (k * c) A B C O = balance a b c A B C O)) ∧
    -- let `h` be an affine function
    (∀ h : X → K, IsAffine K h →
      -- if its three heights are not all equal, the points where it is 0 form a line
      (¬ (h A = h B ∧ h B = h C) →
        ∃ (P : X) (U : Submodule K V), Module.finrank K U = 1 ∧ {R | h R = 0} = flat P U) ∧
      -- multiplying it by `k ≠ 0` gives an affine function with the same zeros
      (∀ k : K, k ≠ 0 → IsAffine K (fun R => k * h R) ∧
        {R | k * h R = 0} = {R | h R = 0}) ∧
      -- if its three heights are equal, it is constant; if they are not 0, it has no zeros
      (∀ k : K, h A = k → h B = k → h C = k →
        (∀ R, h R = k) ∧ (k ≠ 0 → {R | h R = 0} = ∅)) ∧
      -- with the heights 1, 1, 1 the equation says `a + b + c = 0`
      (h A = 1 → h B = 1 → h C = 1 → ∀ a b c : K,
        (a * h A + b * h B + c * h C = 0 ↔ a + b + c = 0))) := by
  refine ⟨fun a b c hs => ⟨fun O O' => average_indep (weights hs) _ O O',
    fun h hh O => height hh hs A B C O, fun h hh O => ?_, fun k hk => ⟨?_, fun O => ?_⟩⟩,
    fun h hh => ⟨fun hn => ?_, fun k hk => ⟨?_, ?_⟩, fun k hA hB hC => ?_, ?_⟩⟩
  · rw [Set.mem_ofPred_eq, height hh hs, div_eq_zero_iff, or_iff_left hs]
  · rw [← mul_add, ← mul_add]
    exact mul_ne_zero hk hs
  · have e : ∀ x : K, k * x / (k * a + k * b + k * c) = x / (a + b + c) := fun x => by
      rw [← mul_add, ← mul_add, mul_div_mul_left _ _ hk]
    rw [balance, balance, e, e, e]
  · by_cases h1 : h A = h B
    · exact zeros_line hV hh fun h2 => hn ⟨h1, h2⟩
    · exact zeros_line hV hh h1
  · obtain ⟨L, hL⟩ := hh
    refine ⟨k • L, fun P v => ?_⟩
    simp only [hL P v, LinearMap.smul_apply, smul_eq_mul, vadd_eq_add]
    ring
  · ext R
    simp [hk]
  · have h1 := constant hV hABC hh hA hB hC
    exact ⟨h1, fun hk => Set.eq_empty_of_forall_notMem fun R hR => hk ((h1 R).symm.trans hR)⟩
  · intro hA hB hC a b c
    rw [hA, hB, hC, mul_one, mul_one, mul_one]

end Arche.Developments.MassesAndWater.Claim6
