import Arche.Developments.PointsWithoutOrigin.Claim4
import Arche.Lessons.First.G1Affine.Determined

set_option autoImplicit false

/-!
Lemmas for the certificates of `dev.geo.affine.determined.three-points`: triangles in a plane and
the affine maps that are given by the images of three corners.

An affine space `X` over `K` with the shifts `V` is Mathlib's `AddTorsor V X`; `v +ᵥ P` is the point
`P + v` and `Q -ᵥ P` is the shift `Q - P`. A plane is a space with `Module.finrank K V = 2`.
The definitions are those of earlier certificates: `average`, `OnOneLine`, `line` and `IsTriple` of
`dev.grp.actions.torsor.points-without-origin`, `HasLinearPart` and `IsAffine` of `Frames.lean`.
-/

namespace Arche.Developments.ThreePoints.Shared

open PointsWithoutOrigin.Claim2 (average average_indep)
open PointsWithoutOrigin.Claim4 (OnOneLine line IsTriple triple_iff indep exists_triple)
open Lessons.First.G1Affine.Frames Lessons.First.G1Affine.Determined

section
variable {K V W X Y : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
  [AddCommGroup W] [Module K W] [AddTorsor W Y]

theorem hasDim (hV : Module.finrank K V = 2) : HasDim K V 2 :=
  ⟨Module.finite_of_finrank_pos (by omega), hV⟩

/-- Three points are not on one line if and only if they are independent. -/
theorem not_onOneLine_iff {A B C : X} :
    ¬ OnOneLine K A B C ↔ Independent K (n := 2) ![A, B, C] := by
  have e : (fun i : Fin 2 => ((![A, B, C] : Fin 3 → X) i.succ -ᵥ (![A, B, C] : Fin 3 → X) 0 : V)) =
      ![(B -ᵥ A : V), C -ᵥ A] := by
    funext i
    fin_cases i <;> rfl
  have e' : Independent K (n := 2) ![A, B, C] ↔ LinearIndependent K ![(B -ᵥ A : V), C -ᵥ A] := by
    rw [← e]; rfl
  rw [e']
  refine ⟨indep, ?_⟩
  rintro h ⟨P, v, ⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩⟩
  rw [LinearIndependent.pair_iff] at h
  simp only [vadd_vsub_vadd_cancel_right] at h
  have h1 := h (c - a) (a - b) (by module)
  have hb : b = a := (sub_eq_zero.1 h1.2).symm
  subst hb
  exact one_ne_zero (h 1 0 (by module)).1

/-- The line through `A` and `B` as a flat. -/
theorem line_eq_flat (A B : X) : line K A B = flat A (Submodule.span K {(B -ᵥ A : V)}) := by
  ext R
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), rfl⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hu
    exact ⟨t, rfl⟩

theorem average_mem_line {n : ℕ} {A B : X} {l : Fin n → K} {P : Fin n → X} (hl : ∑ i, l i = 1)
    (hP : ∀ i, P i ∈ line K A B) (O : X) : average l P O ∈ line K A B := by
  rw [line_eq_flat] at hP ⊢
  exact average_mem_flat hl (fun i _ => hP i) O

theorem left_mem (A B : X) : A ∈ line K A B := ⟨0, by simp⟩

theorem right_mem (A B : X) : B ∈ line K A B := ⟨1, by simp⟩

/-- A third point is on the line through `A ≠ B` if and only if the three are on one line. -/
theorem onOneLine_iff {A B P : X} (hAB : A ≠ B) : OnOneLine K A B P ↔ P ∈ line K A B := by
  constructor
  · rintro ⟨Q, v, ⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩⟩
    have h : b - a ≠ 0 := fun h => hAB (by rw [sub_eq_zero.1 h])
    refine ⟨(c - a) / (b - a), ?_⟩
    rw [vadd_vsub_vadd_cancel_right, vadd_vadd, ← sub_smul, smul_smul, div_mul_cancel₀ _ h,
      ← add_smul, sub_add_cancel]
  · intro h
    exact ⟨A, B -ᵥ A, left_mem A B, right_mem A B, h⟩

theorem sum3 {a b c : K} (h : a + b + c = 1) : ∑ i : Fin 3, ![a, b, c] i = 1 := by
  simpa [Fin.sum_univ_three] using h

/-- Exactly one affine map has given values at three points of a plane not on one line. -/
theorem three_images (hV : Module.finrank K V = 2) {A B C : X} (h : ¬ OnOneLine K A B C)
    (A' B' C' : Y) : ∃! f : X → Y, IsAffine K f ∧ f A = A' ∧ f B = B' ∧ f C = C' := by
  have h1 := (determined (hasDim hV) (not_onOneLine_iff.1 h) (![A', B', C'] : Fin 3 → Y)).1
  simpa [Fin.forall_fin_succ] using h1

/-- An affine map keeps the three weights. -/
theorem map_triple {f : X → Y} (hf : IsAffine K f) {A B C P : X} {a b c : K}
    (hP : IsTriple A B C P a b c) : IsTriple (f A) (f B) (f C) (f P) a b c := by
  refine ⟨hP.1, fun O => ?_⟩
  rw [hP.2 A, map_average hf _ (sum3 hP.1) A O]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The affine map of a plane with given values at a triangle is bijective onto a plane if and only
if the three values are not on one line. -/
theorem bijective_iff (hV : Module.finrank K V = 2) (hW : Module.finrank K W = 2) {A B C : X}
    (h : ¬ OnOneLine K A B C) {f : X → Y} (hf : IsAffine K f) :
    Function.Bijective f ↔ ¬ OnOneLine K (f A) (f B) (f C) := by
  have h1 := ((determined (hasDim hV) (not_onOneLine_iff.1 h)
    (![f A, f B, f C] : Fin 3 → Y)).2 f hf (by simp [Fin.forall_fin_succ])).2.2
  rw [h1, not_onOneLine_iff]
  exact and_iff_left (hasDim hW)

/-- Affine maps send lines to lines. -/
theorem image_line {f : X → Y} (hf : IsAffine K f) (A B : X) :
    f '' line K A B = line K (f A) (f B) := by
  obtain ⟨L, hL⟩ := hf
  have h : L (B -ᵥ A) = f B -ᵥ f A := by rw [eq_comm, ← eq_vadd_iff_vsub_eq, ← hL, vsub_vadd]
  ext R
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, by rw [hL, map_smul, h]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, ⟨t, rfl⟩, by rw [hL, map_smul, h]⟩

/-- An affine map sends the average of two points to the average of the images. -/
theorem map_average_two {f : X → Y} (hf : IsAffine K f) {s t : K} (h : s + t = 1) (P Q O : X)
    (O' : Y) : f (average ![s, t] ![P, Q] O) = average ![s, t] ![f P, f Q] O' := by
  rw [map_average hf _ (by simpa [Fin.sum_univ_two] using h) O O']
  congr 1
  funext i
  fin_cases i <;> rfl

end

end Arche.Developments.ThreePoints.Shared
