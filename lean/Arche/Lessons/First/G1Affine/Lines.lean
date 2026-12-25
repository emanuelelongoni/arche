import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Lessons.First.G1Affine.Lines

/-!
Steps 1 to 4 of `geo.affine.lines.proof`, the fundamental theorem of affine geometry: a bijection
that sends lines to lines is affine up to an isomorphism of the fields. Steps 5 and 6 and the whole
statement are in `LinesConverse.lean`.

An affine space `X` over `K` with the direction `V` is Mathlib's `AddTorsor V X`: `v +ᵥ P` is the
point `P + v`, and `Q -ᵥ P` is the shift `Q - P`. The two spaces have different fields `K`, `K'`.
-/

section Definitions
variable (K : Type*) {V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

/-- The set `P + K v`. It is a line if `v ≠ 0`. -/
def line (P : X) (v : V) : Set X := {R | ∃ t : K, R = (t • v) +ᵥ P}

/-- A line is a set `P + K v` with `v ≠ 0`. -/
def IsLine (s : Set X) : Prop := ∃ (P : X) (v : V), v ≠ 0 ∧ s = line K P v

/-- Two lines are parallel if they have the same direction `K v`. -/
def Parallel (s t : Set X) : Prop :=
  ∃ (P Q : X) (v : V), v ≠ 0 ∧ s = line K P v ∧ t = line K Q v

/-- The three points are on one line. -/
def OnOneLine (A B C : X) : Prop := ∃ s : Set X, IsLine K s ∧ A ∈ s ∧ B ∈ s ∧ C ∈ s

/-- The plane (if `v`, `w` are independent) `P + K v + K w`. -/
def plane (P : X) (v w : V) : Set X := {R | ∃ x y : K, R = (x • v + y • w) +ᵥ P}

end Definitions

/-- The image of every line of `X` is a line of `Y`. -/
def KeepsLines (K K' : Type*) {V V' X Y : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddTorsor V X] [Field K'] [AddCommGroup V'] [Module K' V'] [AddTorsor V' Y] (f : X → Y) :
    Prop :=
  ∀ s : Set X, IsLine K s → IsLine K' (f '' s)

section OneSpace
variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

theorem self_mem_line (P : X) (v : V) : P ∈ line K P v := ⟨0, by simp⟩

theorem vadd_mem_line (P : X) (v : V) : v +ᵥ P ∈ line K P v := ⟨1, by simp⟩

/-- Every point of a line can serve as its first point. -/
theorem line_rebase {P Q : X} {v : V} (h : Q ∈ line K P v) : line K P v = line K Q v := by
  obtain ⟨t, rfl⟩ := h
  ext R
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨s - t, by rw [vadd_vadd, ← add_smul, sub_add_cancel]⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s + t, by rw [vadd_vadd, ← add_smul]⟩

/-- A multiple different from 0 spans the same direction. -/
theorem line_smul (P : X) (v : V) {c : K} (hc : c ≠ 0) : line K P (c • v) = line K P v := by
  ext R
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨s * c, by rw [mul_smul]⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s * c⁻¹, by rw [smul_smul, inv_mul_cancel_right₀ hc]⟩

/-- A line that contains two different points `A`, `B` is `A + K (B - A)`. -/
theorem line_unique {s : Set X} (hs : IsLine K s) {A B : X} (hAB : A ≠ B) (hA : A ∈ s)
    (hB : B ∈ s) : s = line K A (B -ᵥ A) := by
  obtain ⟨P, v, -, rfl⟩ := hs
  rw [line_rebase hA] at hB ⊢
  obtain ⟨t, rfl⟩ := hB
  have ht : t ≠ 0 := by
    rintro rfl
    exact hAB (by simp)
  rw [vadd_vsub, line_smul A v ht]

theorem isLine_through {A B : X} (hAB : A ≠ B) : IsLine K (line K A (B -ᵥ A)) :=
  ⟨A, B -ᵥ A, fun h => hAB (vsub_eq_zero_iff_eq.1 h).symm, rfl⟩

theorem mem_through_right (A B : X) : B ∈ line K A (B -ᵥ A) := ⟨1, by simp⟩

/-- `v`, `w` are independent iff `O`, `O + v`, `O + w` are not on one line. -/
theorem indep_iff [Nontrivial V] (O : X) (v w : V) :
    LinearIndependent K ![v, w] ↔ ¬ OnOneLine K O (v +ᵥ O) (w +ᵥ O) := by
  constructor
  · rintro h ⟨s, hs, h0, h1, h2⟩
    have hv : v ≠ 0 := h.ne_zero 0
    have h3 : O ≠ v +ᵥ O := fun e => hv (by simpa using (congrArg (· -ᵥ O) e).symm)
    rw [line_unique hs h3 h0 h1, vadd_vsub] at h2
    obtain ⟨t, ht⟩ := h2
    exact (LinearIndependent.pair_iff' hv).1 h t (vadd_right_cancel _ ht).symm
  · intro h
    by_cases hv : v = 0
    · subst hv
      exfalso
      by_cases hw : w = 0
      · subst hw
        obtain ⟨u, hu⟩ := exists_ne (0 : V)
        exact h ⟨_, ⟨O, u, hu, rfl⟩, self_mem_line _ _, by simpa using self_mem_line O u,
          by simpa using self_mem_line O u⟩
      · exact h ⟨_, ⟨O, w, hw, rfl⟩, self_mem_line _ _, by simpa using self_mem_line O w,
          vadd_mem_line _ _⟩
    · refine (LinearIndependent.pair_iff' hv).2 fun a ha => h ?_
      exact ⟨_, ⟨O, v, hv, rfl⟩, self_mem_line _ _, vadd_mem_line _ _, a, by rw [ha]⟩

/-- From `dim V ≥ 2`: outside every `K v` there is a vector. -/
theorem exists_outside (hV : 2 ≤ Module.rank K V) (v : V) : ∃ u : V, ∀ a : K, a • v ≠ u := by
  by_contra h
  push Not at h
  have h1 : Module.rank K V ≤ 1 := rank_le_one_iff.2 ⟨v, h⟩
  exact absurd (hV.trans h1) (by norm_num)

theorem nontrivial_of_rank (hV : 2 ≤ Module.rank K V) : Nontrivial V := by
  obtain ⟨u, hu⟩ := exists_outside hV 0
  exact ⟨u, 0, fun h => hu 0 (by simp [h])⟩

/-- The line through two different points of a plane is in the plane. -/
theorem plane_closed {P : X} {v w : V} {A B C : X} (hA : A ∈ plane K P v w)
    (hB : B ∈ plane K P v w) (hC : C ∈ line K A (B -ᵥ A)) : C ∈ plane K P v w := by
  obtain ⟨x, y, rfl⟩ := hA
  obtain ⟨x', y', rfl⟩ := hB
  obtain ⟨t, rfl⟩ := hC
  refine ⟨x + t * (x' - x), y + t * (y' - y), ?_⟩
  rw [vadd_vsub_vadd_cancel_right, vadd_vadd]
  congr 1
  module

/-- `geo.affine.meet` (d) for two lines of a plane: if the line `Q + K e` lies in the plane through
the line `P + K d` and the point `Q`, and the two lines have no common point, then they are
parallel. -/
theorem parallel_of_disjoint {P Q : X} {d e : V} (he : e ≠ 0)
    (hsub : line K Q e ⊆ plane K P d (Q -ᵥ P))
    (hdis : ∀ R, R ∈ line K P d → R ∉ line K Q e) :
    Parallel K (line K P d) (line K Q e) := by
  obtain ⟨x, y, hxy⟩ := hsub (vadd_mem_line Q e)
  have h1 : e = x • d + (y - 1) • (Q -ᵥ P) := by
    have h2 := congrArg (· -ᵥ P) hxy
    simp only [vadd_vsub, vadd_vsub_assoc] at h2
    rw [eq_sub_of_add_eq h2]
    module
  by_cases hy : y - 1 = 0
  · rw [hy, zero_smul, add_zero] at h1
    have hx : x ≠ 0 := by
      rintro rfl
      exact he (by rw [h1, zero_smul])
    have hd : d ≠ 0 := by
      rintro rfl
      exact he (by rw [h1, smul_zero])
    exact ⟨P, Q, d, hd, rfl, by rw [h1, line_smul Q d hx]⟩
  · -- the two directions span the plane, so there is a common point
    refine absurd ⟨-(y - 1)⁻¹, ?_⟩ (hdis ((-(y - 1)⁻¹ * x) • d +ᵥ P) ⟨_, rfl⟩)
    have h2 : -(y - 1)⁻¹ * (y - 1) = -1 := by rw [neg_mul, inv_mul_cancel₀ hy]
    rw [← vsub_left_cancel_iff (p := P), vadd_vsub, vadd_vsub_assoc, h1, smul_add, smul_smul,
      smul_smul, h2]
    module

end OneSpace

section TwoSpaces
variable {K K' V V' X Y : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
  [Field K'] [AddCommGroup V'] [Module K' V'] [AddTorsor V' Y] {f : X → Y}

/-- For `A ≠ B` the image of the line `AB` is the line through `f(A)` and `f(B)`. -/
theorem image_through (hf : Function.Injective f) (hl : KeepsLines K K' f) {A B : X}
    (hAB : A ≠ B) : f '' line K A (B -ᵥ A) = line K' (f A) (f B -ᵥ f A) :=
  line_unique (hl _ (isLine_through hAB)) (hf.ne hAB) ⟨A, self_mem_line _ _, rfl⟩
    ⟨B, mem_through_right _ _, rfl⟩

/-- Step 1. Points that are not on one line go to points that are not on one line. -/
theorem step1 [Nontrivial V] (hf : Function.Injective f) (hl : KeepsLines K K' f) {A B C : X}
    (h : ¬ OnOneLine K A B C) : ¬ OnOneLine K' (f A) (f B) (f C) := by
  have hAB : A ≠ B := by
    rintro rfl
    apply h
    by_cases hAC : A = C
    · subst hAC
      obtain ⟨u, hu⟩ := exists_ne (0 : V)
      exact ⟨_, ⟨A, u, hu, rfl⟩, self_mem_line _ _, self_mem_line _ _, self_mem_line _ _⟩
    · exact ⟨_, isLine_through hAC, self_mem_line _ _, self_mem_line _ _, mem_through_right _ _⟩
  rintro ⟨s, hs, hA, hB, hC⟩
  rw [line_unique hs (hf.ne hAB) hA hB, ← image_through hf hl hAB] at hC
  obtain ⟨D, hD, hDC⟩ := hC
  rw [hf hDC] at hD
  exact h ⟨_, isLine_through hAB, self_mem_line _ _, mem_through_right _ _, hD⟩

/-- Step 2, the main point: the image of the line `m = B + K v` lies in the plane `E'` through the
image of `ℓ = A + K v` and the point `f(B)`. Here `K` needs a third element. -/
theorem step2_plane (hK : 2 < Cardinal.mk K) (hf : Function.Injective f)
    (hl : KeepsLines K K' f) {A B : X} {v : V} (hB : B ∉ line K A v) {d : V'}
    (hd : f '' line K A v = line K' (f A) d) :
    f '' line K B v ⊆ plane K' (f A) d (f B -ᵥ f A) := by
  -- `E'` contains the line `f(AB)` and the line `f(ℓ)`
  have hAB : A ≠ B := fun h => hB (h ▸ self_mem_line A v)
  have hE1 : ∀ R ∈ line K A (B -ᵥ A), f R ∈ plane K' (f A) d (f B -ᵥ f A) := by
    intro R hR
    have h1 : f R ∈ line K' (f A) (f B -ᵥ f A) := image_through hf hl hAB ▸ ⟨R, hR, rfl⟩
    obtain ⟨t, ht⟩ := h1
    exact ⟨0, t, by rw [ht, zero_smul, zero_add]⟩
  have hE2 : ∀ R ∈ line K A v, f R ∈ plane K' (f A) d (f B -ᵥ f A) := by
    intro R hR
    have h1 : f R ∈ line K' (f A) d := hd ▸ ⟨R, hR, rfl⟩
    obtain ⟨t, ht⟩ := h1
    exact ⟨t, 0, by rw [ht, zero_smul, add_zero]⟩
  rintro _ ⟨C, ⟨x, rfl⟩, rfl⟩
  by_cases hx : x = 0
  · subst hx
    simpa using hE1 B (mem_through_right A B)
  obtain ⟨s, hs⟩ := Cardinal.exists_notMem_of_length_lt [0, x] (by simpa using hK)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hs
  obtain ⟨hs0, hsx⟩ := hs
  have hsx' : s - x ≠ 0 := sub_ne_zero.2 hsx
  -- the two points on `ℓ` and on `AB`
  set P : X := (s • v) +ᵥ A with hP
  set Q : X := ((s / (s - x)) • (B -ᵥ A)) +ᵥ A with hQ
  have hPQ : P ≠ Q := by
    intro h
    refine hB ⟨s - x, ?_⟩
    have h1 : s • v = (s / (s - x)) • (B -ᵥ A) := vadd_right_cancel _ h
    rw [eq_vadd_iff_vsub_eq]
    calc B -ᵥ A = ((s - x) / s) • ((s / (s - x)) • (B -ᵥ A)) := by
          rw [smul_smul, div_mul_div_cancel₀ hs0, div_self hsx', one_smul]
      _ = (s - x) • v := by rw [← h1, smul_smul, div_mul_cancel₀ _ hs0]
  -- `C` is on the line through them
  have hC : (x • v) +ᵥ B ∈ line K P (Q -ᵥ P) := by
    refine ⟨(s - x) / s, ?_⟩
    rw [← vsub_left_cancel_iff (p := A), hQ, hP, vadd_vsub_vadd_cancel_right, vadd_vadd, vadd_vsub,
      vadd_vsub_assoc, smul_sub, smul_smul, smul_smul, div_mul_div_cancel₀ hs0, div_self hsx',
      div_mul_cancel₀ _ hs0]
    module
  have h2 : f ((x • v) +ᵥ B) ∈ line K' (f P) (f Q -ᵥ f P) :=
    image_through hf hl hPQ ▸ ⟨_, hC, rfl⟩
  exact plane_closed (hE2 P ⟨s, rfl⟩) (hE1 Q ⟨_, rfl⟩) h2

/-- Step 2. Parallel lines go to parallel lines. -/
theorem step2 (hK : 2 < Cardinal.mk K) (hf : Function.Injective f) (hl : KeepsLines K K' f)
    {l m : Set X} (h : Parallel K l m) : Parallel K' (f '' l) (f '' m) := by
  obtain ⟨A, B, v, hv, rfl, rfl⟩ := h
  by_cases hB : B ∈ line K A v
  · -- the two lines are equal
    rw [← line_rebase hB]
    obtain ⟨P, d, hd, h⟩ := hl _ ⟨A, v, hv, rfl⟩
    exact ⟨P, P, d, hd, h, h⟩
  obtain ⟨P, d, -, h1⟩ := hl _ ⟨A, v, hv, rfl⟩
  obtain ⟨Q, e, he, h2⟩ := hl _ ⟨B, v, hv, rfl⟩
  have hA' : f A ∈ line K' P d := h1 ▸ ⟨A, self_mem_line _ _, rfl⟩
  have hB' : f B ∈ line K' Q e := h2 ▸ ⟨B, self_mem_line _ _, rfl⟩
  rw [line_rebase hA'] at h1
  rw [line_rebase hB'] at h2
  have h3 := step2_plane hK hf hl hB h1
  rw [h1, h2]
  rw [h2] at h3
  refine parallel_of_disjoint he h3 ?_
  -- no common point, because `f` is injective
  rw [← h1, ← h2]
  rintro _ ⟨R, hR, rfl⟩ ⟨S, hS, hSR⟩
  rw [hf hSR] at hS
  exact hB (by rw [line_rebase hR, ← line_rebase hS]; exact self_mem_line _ _)

/-- The map `g(v) = f(O + v) - f(O)`. -/
def shiftMap (f : X → Y) (O : X) (v : V) : V' := f (v +ᵥ O) -ᵥ f O

theorem shiftMap_zero (O : X) : shiftMap f O (0 : V) = (0 : V') := by simp [shiftMap]

theorem shiftMap_vadd (O : X) (v : V) : (shiftMap f O v : V') +ᵥ f O = f (v +ᵥ O) :=
  vsub_vadd _ _

theorem shiftMap_ne_zero (hf : Function.Injective f) (O : X) {v : V} (hv : v ≠ 0) :
    (shiftMap f O v : V') ≠ 0 := by
  intro h
  have h1 := hf (vsub_eq_zero_iff_eq.1 h)
  exact hv (by simpa using congrArg (· -ᵥ O) h1)

/-- By Step 1 the map `g` keeps independent pairs. -/
theorem shiftMap_indep [Nontrivial V] [Nontrivial V'] (hf : Function.Injective f)
    (hl : KeepsLines K K' f) (O : X) {v w : V} (h : LinearIndependent K ![v, w]) :
    LinearIndependent K' ![(shiftMap f O v : V'), shiftMap f O w] := by
  rw [indep_iff (f O), shiftMap_vadd, shiftMap_vadd]
  exact step1 hf hl ((indep_iff O v w).1 h)

/-- The line `O + K v` goes to `f(O) + K' g(v)`. -/
theorem image_line (hf : Function.Injective f) (hl : KeepsLines K K' f) (O : X) {v : V}
    (hv : v ≠ 0) : f '' line K O v = line K' (f O) (shiftMap f O v : V') := by
  have h : O ≠ v +ᵥ O := fun e => hv (by simpa using (congrArg (· -ᵥ O) e).symm)
  simpa [shiftMap] using image_through hf hl h

/-- First half of Step 3: `g(v + w) - g(w)` is a multiple of `g(v)`. -/
theorem step3_multiple (hK : 2 < Cardinal.mk K) (hf : Function.Injective f)
    (hl : KeepsLines K K' f) (O : X) {v : V} (hv : v ≠ 0) (w : V) :
    ∃ t : K', shiftMap f O (v + w) - shiftMap f O w = t • (shiftMap f O v : V') := by
  obtain ⟨P, Q, d, -, h1, h2⟩ := step2 hK hf hl
    (⟨O, w +ᵥ O, v, hv, rfl, rfl⟩ : Parallel K (line K O v) (line K (w +ᵥ O) v))
  have hO : f O ∈ line K' P d := h1 ▸ ⟨O, self_mem_line _ _, rfl⟩
  have hV : f (v +ᵥ O) ∈ line K' P d := h1 ▸ ⟨_, vadd_mem_line _ _, rfl⟩
  have hW : f (w +ᵥ O) ∈ line K' Q d := h2 ▸ ⟨_, self_mem_line _ _, rfl⟩
  have hVW : f (v +ᵥ w +ᵥ O) ∈ line K' Q d := h2 ▸ ⟨_, vadd_mem_line _ _, rfl⟩
  rw [line_rebase hO] at hV
  rw [line_rebase hW] at hVW
  obtain ⟨a, ha⟩ := hV
  obtain ⟨b, hb⟩ := hVW
  have ha' : (shiftMap f O v : V') = a • d := by rw [shiftMap, ha, vadd_vsub]
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact shiftMap_ne_zero hf O hv (by rw [ha', zero_smul])
  refine ⟨b / a, ?_⟩
  rw [ha', smul_smul, div_mul_cancel₀ _ ha0, shiftMap, shiftMap, vsub_sub_vsub_cancel_right,
    ← vadd_vadd, hb, vadd_vsub]

/-- Step 3 for independent vectors. -/
theorem step3_indep [Nontrivial V] [Nontrivial V'] (hK : 2 < Cardinal.mk K)
    (hf : Function.Injective f) (hl : KeepsLines K K' f) (O : X) {v w : V}
    (h : LinearIndependent K ![v, w]) :
    (shiftMap f O (v + w) : V') = shiftMap f O v + shiftMap f O w := by
  have hv : v ≠ 0 := h.ne_zero 0
  have hw : w ≠ 0 := h.ne_zero 1
  obtain ⟨a, ha⟩ := step3_multiple hK hf hl O hv w
  obtain ⟨b, hb⟩ := step3_multiple hK hf hl O hw v
  rw [add_comm w v] at hb
  -- `g(v + w) - g(v) - g(w)` is in `K' g(v)` and in `K' g(w)`
  have h1 : (a - 1) • (shiftMap f O v : V') + (1 - b) • shiftMap f O w = 0 := by
    rw [sub_smul, sub_smul, ← ha, ← hb]
    module
  have h2 := (LinearIndependent.pair_iff.1 (shiftMap_indep hf hl O h) _ _ h1).1
  rw [sub_eq_zero.1 h2, one_smul] at ha
  exact eq_add_of_sub_eq ha

/-- Step 3. Sums are kept. -/
theorem step3 (hV : 2 ≤ Module.rank K V) [Nontrivial V'] (hK : 2 < Cardinal.mk K)
    (hf : Function.Injective f) (hl : KeepsLines K K' f) (O : X) (v w : V) :
    (shiftMap f O (v + w) : V') = shiftMap f O v + shiftMap f O w := by
  have := nontrivial_of_rank hV
  by_cases hv : v = 0
  · rw [hv, zero_add, shiftMap_zero, zero_add]
  by_cases hw : w = 0
  · rw [hw, add_zero, shiftMap_zero, add_zero]
  by_cases hi : LinearIndependent K ![v, w]
  · exact step3_indep hK hf hl O hi
  -- `w = c v` with `c ≠ 0`; choose `u` outside `K v`
  rw [LinearIndependent.pair_iff' hv] at hi
  push Not at hi
  obtain ⟨c, rfl⟩ := hi
  have hc : c ≠ 0 := fun h => hw (by rw [h, zero_smul])
  obtain ⟨u, hu⟩ := exists_outside hV v
  have h1 : LinearIndependent K ![v, c • v + u] := (LinearIndependent.pair_iff' hv).2 fun a ha =>
    hu (a - c) (by rw [sub_smul, ha, add_sub_cancel_left])
  have h2 : LinearIndependent K ![c • v, u] := (LinearIndependent.pair_iff' hw).2 fun a ha =>
    hu (a * c) (by rw [mul_smul, ha])
  have h3 : (shiftMap f O (v + c • v + u) : V') = shiftMap f O (v + c • v) + shiftMap f O u := by
    by_cases h0 : v + c • v = 0
    · rw [h0, zero_add, shiftMap_zero, zero_add]
    · refine step3_indep hK hf hl O ((LinearIndependent.pair_iff' h0).2 fun a ha => ?_)
      exact hu (a * (1 + c)) (by rw [mul_smul, add_smul, one_smul, ha])
  apply add_right_cancel (b := shiftMap f O u)
  rw [← h3, add_assoc, step3_indep hK hf hl O h1, step3_indep hK hf hl O h2, add_assoc]

/-- Step 4, on one line: there is a bijection `σ_v` with `g(λ v) = σ_v(λ) g(v)`. -/
theorem step4_line (hf : Function.Injective f) (hl : KeepsLines K K' f) (O : X) {v : V}
    (hv : v ≠ 0) :
    ∃ s : K → K', Function.Bijective s ∧
      ∀ a : K, (shiftMap f O (a • v) : V') = s a • shiftMap f O v := by
  have himg := image_line (K' := K') (V' := V') hf hl O hv
  have hg := shiftMap_ne_zero (V' := V') hf O hv
  have h1 : ∀ a : K, ∃ b : K', (shiftMap f O (a • v) : V') = b • shiftMap f O v := by
    intro a
    have h2 : f ((a • v) +ᵥ O) ∈ line K' (f O) (shiftMap f O v : V') := himg ▸ ⟨_, ⟨a, rfl⟩, rfl⟩
    obtain ⟨b, hb⟩ := h2
    exact ⟨b, by rw [shiftMap, hb, vadd_vsub]⟩
  choose s hs using h1
  refine ⟨s, ⟨fun a b hab => ?_, fun b => ?_⟩, hs⟩
  · have h2 : (shiftMap f O (a • v) : V') = shiftMap f O (b • v) := by rw [hs, hs, hab]
    have h3 := vadd_right_cancel _ (hf (vsub_left_cancel h2))
    exact smul_left_injective K hv h3
  · have h2 : (b • (shiftMap f O v : V')) +ᵥ f O ∈ f '' line K O v := himg ▸ ⟨b, rfl⟩
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := h2
    refine ⟨a, smul_left_injective K' hg ?_⟩
    change s a • (shiftMap f O v : V') = b • shiftMap f O v
    rw [← hs, shiftMap, ha, vadd_vsub]

/-- Step 4. One isomorphism of fields serves all vectors. -/
theorem step4 (hV : 2 ≤ Module.rank K V) [Nontrivial V'] (hK : 2 < Cardinal.mk K)
    (hf : Function.Injective f) (hl : KeepsLines K K' f) (O : X) :
    ∃ σ : K ≃+* K', ∀ (a : K) (v : V), (shiftMap f O (a • v) : V') = σ a • shiftMap f O v := by
  have := nontrivial_of_rank hV
  have hadd := step3 (V' := V') hV hK hf hl O
  choose! s hbij hs using fun (v : V) (hv : v ≠ 0) => step4_line (V' := V') hf hl O hv
  -- independent vectors have the same bijection, by comparison with that of `v + w`
  have hind : ∀ v w : V, LinearIndependent K ![v, w] → s v = s w := by
    intro v w h
    have hv : v ≠ 0 := h.ne_zero 0
    have hw : w ≠ 0 := h.ne_zero 1
    have hvw : v + w ≠ 0 := fun h0 => (LinearIndependent.pair_iff' hv).1 h (-1)
      (by rw [neg_one_smul, neg_eq_of_add_eq_zero_right h0])
    funext a
    have h1 : s (v + w) a • ((shiftMap f O v : V') + shiftMap f O w)
        = s v a • shiftMap f O v + s w a • shiftMap f O w := by
      rw [← hadd, ← hs _ hvw, smul_add, hadd, hs _ hv, hs _ hw]
    have h2 : (s (v + w) a - s v a) • (shiftMap f O v : V')
        + (s (v + w) a - s w a) • shiftMap f O w = 0 := by
      rw [smul_add] at h1
      rw [sub_smul, sub_smul, sub_add_sub_comm, h1, sub_self]
    obtain ⟨h3, h4⟩ := LinearIndependent.pair_iff.1 (shiftMap_indep hf hl O h) _ _ h2
    rw [← sub_eq_zero.1 h3, sub_eq_zero.1 h4]
  have hall : ∀ v w : V, v ≠ 0 → w ≠ 0 → s v = s w := by
    intro v w hv hw
    by_cases hi : LinearIndependent K ![v, w]
    · exact hind v w hi
    rw [LinearIndependent.pair_iff' hv] at hi
    push Not at hi
    obtain ⟨c, rfl⟩ := hi
    obtain ⟨u, hu⟩ := exists_outside hV v
    rw [hind v u ((LinearIndependent.pair_iff' hv).2 hu),
      hind (c • v) u ((LinearIndependent.pair_iff' hw).2 fun a ha =>
        hu (a * c) (by rw [mul_smul, ha]))]
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hg := shiftMap_ne_zero (V' := V') hf O hv
  have hσ : ∀ (a : K) (w : V), (shiftMap f O (a • w) : V') = s v a • shiftMap f O w := by
    intro a w
    by_cases hw : w = 0
    · rw [hw, smul_zero, shiftMap_zero, smul_zero]
    · rw [hs w hw, hall w v hw hv]
  refine ⟨{ Equiv.ofBijective (s v) (hbij v hv) with
      map_mul' := fun a b => ?_, map_add' := fun a b => ?_ }, hσ⟩
  · apply smul_left_injective K' hg
    change s v (a * b) • (shiftMap f O v : V') = (s v a * s v b) • shiftMap f O v
    rw [← hσ, mul_smul, hσ, hσ, smul_smul]
  · apply smul_left_injective K' hg
    change s v (a + b) • (shiftMap f O v : V') = (s v a + s v b) • shiftMap f O v
    rw [← hσ, add_smul, hadd, hσ, hσ, add_smul]

/-- Part (a) of `geo.affine.lines`. -/
theorem part_a (hV : 2 ≤ Module.rank K V) (hK : 2 < Cardinal.mk K) (hf : Function.Bijective f)
    (hl : KeepsLines K K' f) :
    ∃ (σ : K ≃+* K') (g : V → V'), (∀ (P : X) (v : V), f (v +ᵥ P) = g v +ᵥ f P) ∧
      (∀ v w, g (v + w) = g v + g w) ∧ ∀ (a : K) (v : V), g (a • v) = σ a • g v := by
  obtain ⟨O⟩ : Nonempty X := inferInstance
  have := nontrivial_of_rank hV
  have : Nontrivial V' := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact ⟨_, 0, shiftMap_ne_zero (f := f) hf.1 O hv⟩
  have hadd := step3 (V' := V') hV hK hf.1 hl O
  obtain ⟨σ, hσ⟩ := step4 (V' := V') hV hK hf.1 hl O
  refine ⟨σ, shiftMap f O, fun P v => ?_, hadd, hσ⟩
  obtain ⟨u, rfl⟩ : ∃ u : V, P = u +ᵥ O := ⟨P -ᵥ O, (vsub_vadd P O).symm⟩
  rw [vadd_vadd, ← shiftMap_vadd (f := f) O (v + u), hadd, ← vadd_vadd, shiftMap_vadd]

end TwoSpaces

end Arche.Lessons.First.G1Affine.Lines
