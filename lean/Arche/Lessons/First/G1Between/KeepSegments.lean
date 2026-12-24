import Arche.Lessons.First.G1Between.Partition
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Lessons.First.G1Between.KeepSegments

open Partition
open Arche.Lessons.First.G1Affine.Lines
open Arche.Lessons.First.G1Affine.LinesConverse (IsAffine part_c aut_real)

/-!
`x.geo.between.keep-segments.solution`: in dimension at least 2 a bijection of real affine spaces
that keeps segments is affine; in dimension 1 it need not be.
-/

/-- The image of every segment `[P, Q]` is the segment `[f(P), f(Q)]`. -/
def KeepsSegments {V V' X Y : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V X]
    [AddCommGroup V'] [Module ℝ V'] [AddTorsor V' Y] (f : X → Y) : Prop :=
  ∀ P Q : X, f '' seg ℝ P Q = seg ℝ (f P) (f Q)

/-- One of the three points lies between the other two. -/
def OneBetween {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V X] (A B C : X) : Prop :=
  C ∈ seg ℝ A B ∨ A ∈ seg ℝ B C ∨ B ∈ seg ℝ C A

section OneSpace
variable {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V X]

theorem seg_symm (P Q : X) : seg ℝ P Q = seg ℝ Q P := by
  have h : ∀ P Q : X, seg ℝ P Q ⊆ seg ℝ Q P := by
    rintro P Q _ ⟨t, h0, h1, rfl⟩
    refine ⟨1 - t, by linarith, by linarith, vsub_left_injective P ?_⟩
    simp only [pt_vsub, sub_sub_cancel]
    exact add_comm _ _
  exact (h P Q).antisymm (h Q P)

/-- On a line a point whose parameter is between those of two others lies between them. -/
theorem mem_seg_of_param (P : X) (v : V) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    (b • v) +ᵥ P ∈ seg ℝ ((a • v) +ᵥ P) ((c • v) +ᵥ P) := by
  rcases (hab.trans hbc).eq_or_lt with h | h
  · obtain rfl : a = b := hab.antisymm (h ▸ hbc)
    exact left_mem_seg _ _
  · have h1 : 0 < c - a := sub_pos.2 h
    refine ⟨(b - a) / (c - a), div_nonneg (sub_nonneg.2 hab) h1.le,
      (div_le_one h1).2 (by linarith), vsub_left_injective P ?_⟩
    simp only [pt_vsub, vadd_vsub, smul_smul, ← add_smul]
    congr 1
    field_simp
    ring

/-- `[P, Q]` lies on a line that contains `P` and `Q`. -/
theorem onOneLine_of_mem [Nontrivial V] {A B C : X} (h : C ∈ seg ℝ A B) :
    ∃ s : Set X, IsLine ℝ s ∧ A ∈ s ∧ B ∈ s ∧ C ∈ s := by
  obtain ⟨t, -, -, rfl⟩ := h
  by_cases hAB : A = B
  · subst hAB
    obtain ⟨u, hu⟩ := exists_ne (0 : V)
    exact ⟨_, ⟨A, u, hu, rfl⟩, self_mem_line _ _, self_mem_line _ _, by
      simpa [pt] using self_mem_line (K := ℝ) A u⟩
  · exact ⟨_, isLine_through hAB, self_mem_line _ _, mem_through_right _ _, t, rfl⟩

/-- Step 1. Three points lie on one line exactly when one of them lies between the other two. The
space has at least one line, that is, its direction is not 0. -/
theorem step1 [Nontrivial V] (A B C : X) : OnOneLine ℝ A B C ↔ OneBetween A B C := by
  constructor
  · -- order the points by their parameters
    rintro ⟨_, ⟨P, v, -, rfl⟩, ⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩⟩
    have key := @mem_seg_of_param V X _ _ _ P v
    rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
      rcases le_total a c with h3 | h3
    · exact Or.inr (Or.inr (seg_symm (X := X) _ _ ▸ key h1 h2))
    · exact Or.inr (Or.inr (seg_symm (X := X) _ _ ▸ key h1 h2))
    · exact Or.inl (key h3 h2)
    · exact Or.inr (Or.inl (seg_symm (X := X) _ _ ▸ key h3 h1))
    · exact Or.inr (Or.inl (key h1 h3))
    · exact Or.inl (seg_symm (X := X) _ _ ▸ key h2 h3)
    · exact Or.inr (Or.inr (key h2 h1))
    · exact Or.inr (Or.inr (key h2 h1))
  · rintro (h | h | h)
    · obtain ⟨s, hs, h1, h2, h3⟩ := onOneLine_of_mem h
      exact ⟨s, hs, h1, h2, h3⟩
    · obtain ⟨s, hs, h1, h2, h3⟩ := onOneLine_of_mem h
      exact ⟨s, hs, h3, h1, h2⟩
    · obtain ⟨s, hs, h1, h2, h3⟩ := onOneLine_of_mem h
      exact ⟨s, hs, h2, h3, h1⟩

/-- The points of the line `AB` are the points `R` such that `A`, `B`, `R` lie on one line. -/
theorem mem_through_iff {A B : X} (hAB : A ≠ B) (R : X) :
    R ∈ line ℝ A (B -ᵥ A) ↔ OnOneLine ℝ A B R :=
  ⟨fun h => ⟨_, isLine_through hAB, self_mem_line _ _, mem_through_right _ _, h⟩,
    fun ⟨_, hs, hA, hB, hR⟩ => line_unique hs hAB hA hB ▸ hR⟩

end OneSpace

section TwoSpaces
variable {V V' X Y : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V X]
  [AddCommGroup V'] [Module ℝ V'] [AddTorsor V' Y] {f : X → Y}

/-- `R` is between `P` and `Q` if and only if `f(R)` is between `f(P)` and `f(Q)`. Here it is used
that `f` is injective. -/
theorem between_iff (hf : Function.Injective f) (hs : KeepsSegments f) (P Q R : X) :
    f R ∈ seg ℝ (f P) (f Q) ↔ R ∈ seg ℝ P Q := by
  rw [← hs P Q]
  exact hf.mem_set_image

/-- Step 2, the equivalences: `f` keeps the points on one line and the points not on one line. -/
theorem onOneLine_iff [Nontrivial V] [Nontrivial V'] (hf : Function.Injective f)
    (hs : KeepsSegments f) (P Q R : X) : OnOneLine ℝ P Q R ↔ OnOneLine ℝ (f P) (f Q) (f R) := by
  rw [step1, step1, OneBetween, OneBetween, between_iff hf hs, between_iff hf hs,
    between_iff hf hs]

/-- Step 2. The image of the line `PQ` is the line through `f(P)` and `f(Q)`. -/
theorem step2 [Nontrivial V] [Nontrivial V'] (hf : Function.Bijective f) (hs : KeepsSegments f)
    {P Q : X} (hPQ : P ≠ Q) : f '' line ℝ P (Q -ᵥ P) = line ℝ (f P) (f Q -ᵥ f P) := by
  ext S
  -- `f` is surjective, so every point is some `f(R)`
  obtain ⟨R, rfl⟩ := hf.2 S
  rw [hf.1.mem_set_image, mem_through_iff hPQ, mem_through_iff (hf.1.ne hPQ),
    onOneLine_iff hf.1 hs]

/-- Step 3. So `f` sends lines to lines, and it is affine by part (c) of `geo.affine.lines`. -/
theorem part_a (hV : 2 ≤ Module.rank ℝ V) (hf : Function.Bijective f) (hs : KeepsSegments f) :
    IsAffine ℝ f := by
  have := nontrivial_of_rank hV
  obtain ⟨O⟩ : Nonempty X := inferInstance
  have : Nontrivial V' := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact ⟨_, 0, shiftMap_ne_zero (f := f) hf.1 O hv⟩
  have hK : 2 < Cardinal.mk ℝ :=
    (Cardinal.ofNat_lt_aleph0 (n := 2)).trans_le (Cardinal.aleph0_le_mk ℝ)
  refine (part_c hV hK aut_real hf).1 ?_
  rintro _ ⟨P, v, hv, rfl⟩
  have hPQ : P ≠ v +ᵥ P := fun h => hv (by simpa using (congrArg (· -ᵥ P) h).symm)
  have h1 := step2 hf hs hPQ
  rw [vadd_vsub] at h1
  rw [h1]
  exact isLine_through (hf.1.ne hPQ)

end TwoSpaces

section Cube

/-- On the line `ℝ` the segment between `p` and `q` is the interval between them. -/
theorem mem_seg_real (p q x : ℝ) : x ∈ seg ℝ p q ↔ (p ≤ x ∧ x ≤ q) ∨ (q ≤ x ∧ x ≤ p) := by
  have key : ∀ {a b c : ℝ}, a ≤ b → b ≤ c → b ∈ seg ℝ a c := fun h1 h2 => by
    simpa using mem_seg_of_param (0 : ℝ) (1 : ℝ) h1 h2
  constructor
  · rintro ⟨t, h0, h1, rfl⟩
    simp only [pt, vsub_eq_sub, vadd_eq_add, smul_eq_mul]
    rcases le_total p q with h | h
    · exact Or.inl ⟨by nlinarith, by nlinarith⟩
    · exact Or.inr ⟨by nlinarith, by nlinarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact key h1 h2
    · exact seg_symm q p ▸ key h1 h2

/-- The map `x ↦ x ^ 3`. -/
def cube (x : ℝ) : ℝ := x ^ 3

theorem cube_strictMono : StrictMono cube := Odd.strictMono_pow (by decide)

theorem cube_bijective : Function.Bijective cube := by
  refine ⟨cube_strictMono.injective, ?_⟩
  have h : Continuous cube := continuous_pow 3
  exact h.surjective (Filter.tendsto_pow_atTop (by norm_num))
    (Filter.Tendsto.congr (fun x => by simp [cube]; ring)
      (Filter.tendsto_neg_atTop_atBot.comp ((Filter.tendsto_pow_atTop (α := ℝ) (n := 3)
        (by norm_num)).comp Filter.tendsto_neg_atBot_atTop)))

/-- Step 4. A strictly increasing bijection sends the interval between `p` and `q` onto the interval
between `p ^ 3` and `q ^ 3`. -/
theorem cube_keeps : KeepsSegments cube := by
  intro p q
  ext y
  obtain ⟨x, rfl⟩ := cube_bijective.2 y
  rw [cube_bijective.1.mem_set_image, mem_seg_real, mem_seg_real, cube_strictMono.le_iff_le,
    cube_strictMono.le_iff_le, cube_strictMono.le_iff_le, cube_strictMono.le_iff_le]

/-- The cube is not affine, since `0, 1, 2` go to `0, 1, 8`. -/
theorem cube_not_affine : ¬ IsAffine ℝ cube := by
  rintro ⟨L, hL⟩
  have h1 := hL 0 1
  have h2 := hL 1 1
  simp only [vadd_eq_add, cube] at h1 h2
  norm_num at h1 h2
  linarith

end Cube

/-- Certificate for `x.geo.between.keep-segments.solution`, parts (a) and (b). The dimension of the
direction `V` of `X` is the cardinal `Module.rank ℝ V`, so in (a) it may be infinite. -/
theorem certificate :
    -- (a) in dimension at least 2 every bijection that keeps segments is affine
    (∀ (V V' X Y : Type*) [AddCommGroup V] [Module ℝ V] [AddTorsor V X] [AddCommGroup V']
      [Module ℝ V'] [AddTorsor V' Y] (f : X → Y), 2 ≤ Module.rank ℝ V → Function.Bijective f →
        KeepsSegments f → IsAffine ℝ f) ∧
    -- (b) on the line `ℝ`, of dimension 1, the cube is a bijection that keeps segments and is not
    -- affine
    Module.rank ℝ ℝ = 1 ∧ Function.Bijective cube ∧ KeepsSegments cube ∧ ¬ IsAffine ℝ cube :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ hV hf hs => part_a hV hf hs, Module.rank_self ℝ, cube_bijective,
    cube_keeps, cube_not_affine⟩

end Arche.Lessons.First.G1Between.KeepSegments
