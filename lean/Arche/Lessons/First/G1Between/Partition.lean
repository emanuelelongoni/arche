import Arche.Lessons.First.G1Affine.LinesConverse
import Mathlib.Order.Zorn
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Lessons.First.G1Between.Partition

open Arche.Lessons.First.G1Affine.LinesConverse (IsAffine)

/-!
`geo.between.partition.proof`: two convex sets without a common point can be enlarged to two convex
sets that fill the space. The space is any affine space over any ordered field.

An affine space `X` over `K` with the direction `V` is Mathlib's `AddTorsor V X`: `v +ᵥ P` is the
point `P + v`, and `Q -ᵥ P` is the shift `Q - P`.
-/

section Definitions
variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

/-- The average `(1 - t) P + t Q`, computed from the origin `P`: it is `P + t (Q - P)`. By `pt_vsub`
every other origin gives the same point. -/
def pt (t : K) (P Q : X) : X := (t • (Q -ᵥ P)) +ᵥ P

variable [LinearOrder K]

variable (K) in
/-- The segment `[P, Q]`: the points `(1 - t) P + t Q` with `0 ≤ t ≤ 1` (`geo.between.convex`). -/
def seg (P Q : X) : Set X := {R | ∃ t : K, 0 ≤ t ∧ t ≤ 1 ∧ R = pt t P Q}

variable (K) in
/-- A set is convex if it contains `[P, Q]` for all its points `P`, `Q` (`geo.between.convex`). -/
def IsConvex (C : Set X) : Prop := ∀ P ∈ C, ∀ Q ∈ C, seg K P Q ⊆ C

variable (K) in
/-- The convex hull: the intersection of all convex sets that contain `S`. -/
def conv (S : Set X) : Set X := ⋂₀ {C | IsConvex K C ∧ S ⊆ C}

variable (K) in
/-- A hyperplane separates `A` and `B` (`geo.between.sides`): some affine function `f` on `X`,
not constant, is such that one of the sets lies in the closed side `f ≤ 0` of the hyperplane `f = 0`
and the other one in the closed side `f ≥ 0`. -/
def Separated (A B : Set X) : Prop :=
  ∃ f : X → K, IsAffine K f ∧ (∃ P Q, f P ≠ f Q) ∧
    ((A ⊆ {P | f P ≤ 0} ∧ B ⊆ {P | 0 ≤ f P}) ∨ (A ⊆ {P | 0 ≤ f P} ∧ B ⊆ {P | f P ≤ 0}))

end Definitions

section Proof
variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

/-- The point `(1 - t) P + t Q` seen from any origin `O`. -/
theorem pt_vsub (t : K) (P Q O : X) :
    pt t P Q -ᵥ O = (1 - t) • (P -ᵥ O) + t • (Q -ᵥ O) := by
  rw [pt, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right Q P O]
  module

theorem pt_zero (P Q : X) : pt (0 : K) P Q = P := by simp [pt]

theorem pt_one (P Q : X) : pt (1 : K) P Q = Q := by simp [pt]

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem left_mem_seg (P Q : X) : P ∈ seg K P Q := ⟨0, le_rfl, zero_le_one, (pt_zero P Q).symm⟩

theorem right_mem_seg (P Q : X) : Q ∈ seg K P Q := ⟨1, zero_le_one, le_rfl, (pt_one P Q).symm⟩

omit [IsStrictOrderedRing K] in
theorem subset_conv (S : Set X) : S ⊆ conv K S := fun _ hP _ hC => hC.2 hP

omit [IsStrictOrderedRing K] in
theorem conv_convex (S : Set X) : IsConvex K (conv K S) := fun P hP Q hQ _ hR C hC =>
  hC.1 P (hP C hC) Q (hQ C hC) hR

/-- The case of `geo.between.join` that is needed: for a convex set `C`, not empty, the hull of `C`
and one more point `P` is the union of the segments `[P, D]` with `D` in `C`. -/
theorem join_point {C : Set X} (hC : IsConvex K C) (hne : C.Nonempty) (P : X) :
    conv K (C ∪ {P}) = {R | ∃ D ∈ C, R ∈ seg K P D} := by
  obtain ⟨D₀, hD₀⟩ := hne
  apply Set.Subset.antisymm
  · -- the union is convex and contains `C` and `P`
    refine Set.sInter_subset_of_mem ⟨?_, ?_⟩
    · rintro R ⟨D, hD, s, hs0, hs1, rfl⟩ S ⟨E, hE, t, ht0, ht1, rfl⟩ W ⟨u, hu0, hu1, rfl⟩
      have h1 : 0 ≤ (1 - u) * s := mul_nonneg (sub_nonneg.2 hu1) hs0
      have h2 : 0 ≤ u * t := mul_nonneg hu0 ht0
      -- `m` is the weight of the points of `C`
      obtain ⟨m, hm⟩ : ∃ m, m = (1 - u) * s + u * t := ⟨_, rfl⟩
      have hm1 : m ≤ 1 := by
        have h3 : (1 - u) * s ≤ (1 - u) * 1 := mul_le_mul_of_nonneg_left hs1 (sub_nonneg.2 hu1)
        have h4 : u * t ≤ u * 1 := mul_le_mul_of_nonneg_left ht1 hu0
        linarith
      rcases (add_nonneg h1 h2).eq_or_lt with h0 | h0
      · refine ⟨D, hD, 0, le_rfl, zero_le_one, vsub_left_injective P ?_⟩
        have h3 : (1 - u) * s = 0 := by linarith
        have h4 : u * t = 0 := by linarith
        simp only [pt_vsub, vsub_self, smul_zero, zero_add, smul_smul, h3, h4, zero_smul, add_zero]
      · rw [← hm] at h0
        refine ⟨pt (u * t / m) D E, hC D hD E hE ⟨_, div_nonneg h2 h0.le,
          (div_le_one h0).2 (by linarith), rfl⟩, m, h0.le, hm1, vsub_left_injective P ?_⟩
        have h3 : m * (1 - u * t / m) = (1 - u) * s := by
          rw [mul_sub, mul_div_cancel₀ _ h0.ne', hm]
          ring
        have h4 : m * (u * t / m) = u * t := mul_div_cancel₀ _ h0.ne'
        simp only [pt_vsub, vsub_self, smul_zero, zero_add, smul_add, smul_smul, h3, h4]
    · rintro R (hR | rfl)
      · exact ⟨R, hR, right_mem_seg _ _⟩
      · exact ⟨D₀, hD₀, left_mem_seg _ _⟩
  · rintro R ⟨D, hD, hR⟩
    exact conv_convex _ P (subset_conv _ (Or.inr rfl)) D (subset_conv _ (Or.inl hD)) hR

/-- A convex set contains the averages of three of its points with weights at least 0. -/
theorem three_mem {C : Set X} (hC : IsConvex K C) {R D E Z O : X} (hR : R ∈ C) (hD : D ∈ C)
    (hE : E ∈ C) {x y z : K} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h1 : x + y + z = 1)
    (hZ : Z -ᵥ O = x • (R -ᵥ O) + y • (D -ᵥ O) + z • (E -ᵥ O)) : Z ∈ C := by
  rcases (add_nonneg hx hy).eq_or_lt with h0 | h0
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    have hz1 : z = 1 := by linarith
    rw [hx0, hy0, hz1, zero_smul, zero_smul, one_smul, zero_add, zero_add] at hZ
    rwa [vsub_left_injective O hZ]
  · refine hC (pt (y / (x + y)) R D) (hC R hR D hD ⟨_, div_nonneg hy h0.le,
      (div_le_one h0).2 (by linarith), rfl⟩) E hE ⟨z, hz, by linarith, vsub_left_injective O ?_⟩
    have h2 : (1 - z) * (1 - y / (x + y)) = x := by
      rw [show 1 - z = x + y by linarith]
      field_simp
      ring
    have h3 : (1 - z) * (y / (x + y)) = y := by
      rw [show 1 - z = x + y by linarith, mul_div_cancel₀ _ h0.ne']
    simp only [pt_vsub, smul_add, smul_smul, h2, h3, hZ]

omit [IsStrictOrderedRing K] in
/-- Step 1. Among the convex sets that contain `A` and do not meet `B` there is one that is not
contained in a larger one. -/
theorem step1 {A B : Set X} (hA : IsConvex K A) (hAB : A ∩ B = ∅) :
    ∃ C : Set X, (IsConvex K C ∧ A ⊆ C ∧ C ∩ B = ∅) ∧
      ∀ C' : Set X, IsConvex K C' → A ⊆ C' → C' ∩ B = ∅ → C ⊆ C' → C' = C := by
  have hunion : ∀ c ⊆ {C : Set X | IsConvex K C ∧ A ⊆ C ∧ C ∩ B = ∅}, IsChain (· ⊆ ·) c →
      c.Nonempty → ∃ U ∈ {C : Set X | IsConvex K C ∧ A ⊆ C ∧ C ∩ B = ∅}, ∀ s ∈ c, s ⊆ U := by
    -- the union of the collection
    intro c hc hchain hne
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · -- two points of the union lie in one common set of the collection
      rintro P ⟨S, hS, hP⟩ Q ⟨T, hT, hQ⟩
      rcases hchain.total hS hT with h | h
      · exact ((hc hT).1 P (h hP) Q hQ).trans (Set.subset_sUnion_of_mem hT)
      · exact ((hc hS).1 P hP Q (h hQ)).trans (Set.subset_sUnion_of_mem hS)
    · obtain ⟨S, hS⟩ := hne
      exact (hc hS).2.1.trans (Set.subset_sUnion_of_mem hS)
    · rw [Set.eq_empty_iff_forall_notMem]
      rintro P ⟨⟨S, hS, hP⟩, hB⟩
      exact Set.eq_empty_iff_forall_notMem.1 (hc hS).2.2 P ⟨hP, hB⟩
  obtain ⟨C, -, hC, hmax⟩ := zorn_subset_nonempty _ hunion A ⟨hA, subset_rfl, hAB⟩
  exact ⟨C, hC, fun C' h1 h2 h3 h4 => (hmax ⟨h1, h2, h3⟩ h4).antisymm h4⟩

/-- Step 2. If `C` is not empty, every point outside `C` is tied to `B` by a segment that ends
in `C`. -/
theorem step2 {A B C : Set X} (hC : IsConvex K C) (hAC : A ⊆ C) (hne : C.Nonempty)
    (hmax : ∀ C' : Set X, IsConvex K C' → A ⊆ C' → C' ∩ B = ∅ → C ⊆ C' → C' = C)
    {P : X} (hP : P ∉ C) : ∃ D ∈ C, (seg K P D ∩ B).Nonempty := by
  have hsub : C ⊆ conv K (C ∪ {P}) := Set.subset_union_left.trans (subset_conv _)
  have hmeet : (conv K (C ∪ {P}) ∩ B).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    intro h0
    have h1 := hmax _ (conv_convex _) (hAC.trans hsub) h0 hsub
    exact hP (h1 ▸ subset_conv _ (Or.inr rfl))
  rw [join_point hC hne P] at hmeet
  obtain ⟨F, ⟨D, hD, hF⟩, hFB⟩ := hmeet
  exact ⟨D, hD, F, hF, hFB⟩

/-- Step 3, the computation: `Z = (a/N) F + (b/N) G` is an average of `R`, `D`, `E` with weights at
least 0. So a convex set `B` that contains `F` and `G` and a convex set `C` that contains `R`, `D`,
`E` have a common point. -/
theorem step3_point {B C : Set X} (hB : IsConvex K B) (hC : IsConvex K C) {P Q D E : X} {r s t : K}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs0 : 0 ≤ s) (hs1 : s < 1) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hR : pt r P Q ∈ C) (hD : D ∈ C) (hE : E ∈ C) (hF : pt s P D ∈ B) (hG : pt t Q E ∈ B) :
    ∃ Z, Z ∈ B ∧ Z ∈ C := by
  have hs : 0 < 1 - s := sub_pos.2 hs1
  have ht : 0 < 1 - t := sub_pos.2 ht1
  obtain ⟨a, ha⟩ : ∃ a, a = (1 - r) * (1 - t) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = r * (1 - s) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := ha ▸ mul_nonneg (sub_nonneg.2 hr1) ht.le
  have hb0 : 0 ≤ b := hb ▸ mul_nonneg hr0 hs.le
  have hN : 0 < a + b := by
    -- `r` and `1 - r` are not both 0
    rcases hr0.eq_or_lt with h | h
    · have : 0 < a := by rw [ha, ← h, sub_zero, one_mul]; exact ht
      linarith
    · have : 0 < b := hb ▸ mul_pos h hs
      linarith
  have hN' := hN.ne'
  refine ⟨pt (b / (a + b)) (pt s P D) (pt t Q E), hB _ hF _ hG ⟨_, div_nonneg hb0 hN.le,
    (div_le_one hN).2 (by linarith), rfl⟩, ?_⟩
  refine three_mem (O := P) hC hR hD hE (x := (1 - s) * (1 - t) / (a + b)) (y := a * s / (a + b))
    (z := b * t / (a + b)) (div_nonneg (mul_nonneg hs.le ht.le) hN.le)
    (div_nonneg (mul_nonneg ha0 hs0) hN.le) (div_nonneg (mul_nonneg hb0 ht0) hN.le) ?_ ?_
  · rw [← add_div, ← add_div, div_eq_one_iff_eq hN', ha, hb]
    ring
  · have h1 : 1 - b / (a + b) = a / (a + b) := by
      rw [eq_div_iff hN', sub_mul, div_mul_cancel₀ _ hN']
      ring
    -- `b (1 - t) = (1 - s) (1 - t) r`, divided by `N`
    have h2 : b / (a + b) * (1 - t) = (1 - s) * (1 - t) / (a + b) * r := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      congr 1
      rw [hb]
      ring
    have h3 : a / (a + b) * s = a * s / (a + b) := div_mul_eq_mul_div _ _ _
    have h4 : b / (a + b) * t = b * t / (a + b) := div_mul_eq_mul_div _ _ _
    simp only [pt_vsub, vsub_self, smul_zero, zero_add, smul_add, smul_smul, h1, h2, h3, h4]
    abel

/-- Step 3. The rest of the space is convex. -/
theorem step3 {A B C : Set X} (hB : IsConvex K B) (hC : IsConvex K C) (hAC : A ⊆ C)
    (hCB : C ∩ B = ∅)
    (hmax : ∀ C' : Set X, IsConvex K C' → A ⊆ C' → C' ∩ B = ∅ → C ⊆ C' → C' = C) :
    IsConvex K Cᶜ := by
  have hdis : ∀ Z, Z ∈ B → Z ∉ C := fun Z h1 h2 =>
    Set.eq_empty_iff_forall_notMem.1 hCB Z ⟨h2, h1⟩
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact fun _ _ _ _ _ _ => id
  rintro P hP Q hQ _ ⟨r, hr0, hr1, rfl⟩ hR
  obtain ⟨D, hD, _, ⟨s, hs0, hs1, rfl⟩, hF⟩ := step2 hC hAC hne hmax hP
  obtain ⟨E, hE, _, ⟨t, ht0, ht1, rfl⟩, hG⟩ := step2 hC hAC hne hmax hQ
  -- `D` and `E` are not in `B`
  have hs : s ≠ 1 := by
    rintro rfl
    rw [pt_one] at hF
    exact hdis D hF hD
  have ht : t ≠ 1 := by
    rintro rfl
    rw [pt_one] at hG
    exact hdis E hG hE
  obtain ⟨Z, hZB, hZC⟩ := step3_point hB hC hr0 hr1 hs0 (hs1.lt_of_ne hs) ht0 (ht1.lt_of_ne ht)
    hR hD hE hF hG
  exact hdis Z hZB hZC

end Proof

/-- Certificate for `geo.between.partition.proof`: the statement `geo.between.partition`. The
dimension is arbitrary, and `A` and `B` may be empty. -/
theorem certificate {K V X : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup V] [Module K V] [AddTorsor V X] (A B : Set X)
    (hA : IsConvex K A) (hB : IsConvex K B) (hAB : A ∩ B = ∅) :
    ∃ C : Set X, IsConvex K C ∧ A ⊆ C ∧ B ⊆ Cᶜ ∧ IsConvex K Cᶜ := by
  obtain ⟨C, ⟨hC, hAC, hCB⟩, hmax⟩ := step1 hA hAB
  exact ⟨C, hC, hAC, fun Z h1 h2 => Set.eq_empty_iff_forall_notMem.1 hCB Z ⟨h2, h1⟩,
    step3 hB hC hAC hCB hmax⟩

end Arche.Lessons.First.G1Between.Partition
