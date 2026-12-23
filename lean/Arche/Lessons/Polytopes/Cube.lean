import Arche.Lessons.Polytopes.Shared2

/-! The faces of the cube `[0,1]^d` and the numbers of its arriving edges. -/

open Set Module
namespace Arche.Lessons.Polytopes.Cube
open Shared TwoDescriptions Walls Faces Sections DehnSommerville Shared2

variable {d : ℕ}

/-- The cube `[0,1]^d`. -/
def cube (d : ℕ) : Set (Fin d → ℝ) := {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

/-- The inequalities `-x_i ≤ 0` and `x_i ≤ 1`. -/
def wa : Fin d ⊕ Fin d → (Fin d → ℝ) →ₗ[ℝ] ℝ :=
  Sum.elim (fun i => -LinearMap.proj i) fun i => LinearMap.proj i

def wb : Fin d ⊕ Fin d → ℝ := Sum.elim (fun _ => 0) fun _ => 1

lemma cube_eq : cube d = poly wa wb := by
  ext x
  constructor
  · rintro h (i | i)
    · exact neg_nonpos.mpr (h i).1
    · exact (h i).2
  · exact fun h i => ⟨neg_nonpos.mp (h (.inl i)), h (.inr i)⟩

lemma cube_polytope : IsPolytope (cube d) := by
  refine (twoDescriptions _).1.mpr ⟨?_, by rw [cube_eq]; exact isPolyhedron_poly _ _⟩
  refine (Metric.isBounded_Icc (0 : Fin d → ℝ) 1).subset fun x hx => ?_
  exact ⟨fun i => (hx i).1, fun i => (hx i).2⟩

/-- The coordinates in `A` are free, those in `B` are fixed at `1`, and the others at `0`. -/
def part (A B : Finset (Fin d)) : Set (Fin d → ℝ) :=
  {x | x ∈ cube d ∧ ∀ i ∉ A, x i = if i ∈ B then 1 else 0}

/-- The middle of this set. -/
noncomputable def mid (A B : Finset (Fin d)) : Fin d → ℝ :=
  fun i => if i ∈ A then 1 / 2 else if i ∈ B then 1 else 0

lemma mid_cube (A B : Finset (Fin d)) : mid A B ∈ cube d := by
  intro i
  unfold mid
  split_ifs <;> norm_num

lemma mid_mem (A B : Finset (Fin d)) : mid A B ∈ part A B :=
  ⟨mid_cube A B, fun i hi => by simp [mid, hi]⟩

/-- If `x` has the free coordinates `A` and the coordinates `1` at `B`, then the equalities at `x`
describe the set `part A B`. -/
lemma part_eq_wall {A B : Finset (Fin d)} {x : Fin d → ℝ} (h0 : ∀ i, x i = 0 ↔ i ∉ A ∧ i ∉ B)
    (h1 : ∀ i, x i = 1 ↔ i ∉ A ∧ i ∈ B) : part A B = wall wa wb (tight wa wb x) := by
  ext y
  rw [part, mem_ofPred_eq, cube_eq]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro h (i | i) hi
    · obtain ⟨a, b⟩ := (h0 i).mp (neg_eq_zero.mp hi)
      exact neg_eq_zero.mpr ((h i a).trans (ite_eq_right b))
    · obtain ⟨a, b⟩ := (h1 i).mp hi
      exact (h i a).trans (ite_eq_left b)
  · intro h i a
    split_ifs with b
    · exact h (.inr i) ((h1 i).mpr ⟨a, b⟩)
    · exact neg_eq_zero.mp (h (.inl i) (neg_eq_zero.mpr ((h0 i).mpr ⟨a, b⟩)))

lemma mid_wall (A B : Finset (Fin d)) : part A B = wall wa wb (tight wa wb (mid A B)) := by
  refine part_eq_wall (fun i => ?_) fun i => ?_ <;>
  · by_cases a : i ∈ A <;> by_cases b : i ∈ B <;> simp [mid, a, b]

/-- Step 1. These sets are faces. -/
lemma part_face (A B : Finset (Fin d)) : IsFace (cube d) (part A B) := by
  have := mid_mem A B
  rw [mid_wall] at this ⊢
  rw [cube_eq]
  exact isFace_wall ⟨_, this⟩

/-- Step 1. The dimension is the number of the free coordinates. -/
lemma part_dim (A B : Finset (Fin d)) : dim (part A B) = A.card := by
  have eq : dirs wa (tight wa wb (mid A B)) =
      ⨅ i ∈ ((Aᶜ : Finset (Fin d)) : Set (Fin d)), LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i) := by
    ext v
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.proj_apply, mem_dirs]
    constructor
    · intro h i hi
      have hi : i ∉ A := by simpa using hi
      by_cases b : i ∈ B
      · exact h (.inr i) (show mid A B i = 1 by simp [mid, hi, b])
      · exact neg_eq_zero.mp (h (.inl i) (neg_eq_zero.mpr (show mid A B i = 0 by simp [mid, hi, b])))
    · rintro h (i | i) hi
      · refine neg_eq_zero.mpr (h i ?_)
        have hi : mid A B i = 0 := neg_eq_zero.mp hi
        simp only [Finset.coe_compl, mem_compl_iff, Finset.mem_coe]
        intro a
        simp [mid, a] at hi
      · refine h i ?_
        have hi : mid A B i = 1 := hi
        simp only [Finset.coe_compl, mem_compl_iff, Finset.mem_coe]
        intro a
        norm_num [mid, a] at hi
  rw [dim, mid_wall, span_wall (by rw [← cube_eq]; exact mid_cube A B), eq]
  rw [(LinearMap.iInfKerProjEquiv ℝ (fun _ : Fin d => ℝ) (I := A)
    (by rw [Finset.disjoint_coe]; exact disjoint_compl_right)
    (by rw [← Finset.coe_union, Finset.union_compl]; simp)).finrank_eq]
  simp

/-- Step 1. Each face is given by equalities, so some coordinates are fixed and the others are
free. -/
lemma face_part {F : Set (Fin d → ℝ)} (hF : IsFace (cube d) F) :
    ∃ A B : Finset (Fin d), Disjoint A B ∧ F = part A B := by
  classical
  rw [cube_eq] at hF
  obtain ⟨x, hx, eq⟩ := face_eq_wall hF
  refine ⟨Finset.univ.filter fun i => x i ≠ 0 ∧ x i ≠ 1, Finset.univ.filter fun i => x i = 1, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro i h k
    exact (Finset.mem_filter.mp h).2.2 (Finset.mem_filter.mp k).2
  · rw [eq]
    refine (part_eq_wall (fun i => ?_) fun i => ?_).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        simp [h]
      · tauto
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      tauto

lemma part_sub {A B A' B' : Finset (Fin d)} (h : part A B ⊆ part A' B') : A ⊆ A' := by
  intro i hi
  by_contra no
  have := (h (mid_mem A B)).2 i no
  rw [mid, ite_eq_left hi] at this
  split_ifs at this <;> norm_num at this

lemma part_inj {A B A' B' : Finset (Fin d)} (dis : Disjoint A B) (dis' : Disjoint A' B')
    (h : part A B = part A' B') : A = A' ∧ B = B' := by
  have eq := Finset.Subset.antisymm (part_sub h.subset) (part_sub h.symm.subset)
  subst eq
  refine ⟨rfl, Finset.ext fun i => ?_⟩
  by_cases a : i ∈ A
  · exact iff_of_false (Finset.disjoint_left.mp dis a) (Finset.disjoint_left.mp dis' a)
  · have h1 := (mid_mem A B).2 i a
    have h2 := (h ▸ mid_mem A B : mid A B ∈ part A B').2 i a
    rw [h1] at h2
    split_ifs at h2 with p q q
    · exact iff_of_true p q
    · norm_num at h2
    · norm_num at h2
    · exact iff_of_false p q

/-- Step 1. Choose the `k` free coordinates and then the set of those fixed at `1`. -/
lemma face_count (k : ℕ) : faceNumber (cube d) k = 2 ^ (d - k) * d.choose k := by
  classical
  let I : Finset (Σ _ : Finset (Fin d), Finset (Fin d)) :=
    (Finset.powersetCard k Finset.univ).sigma fun A => Aᶜ.powerset
  have mem (p) : p ∈ I ↔ p.1.card = k ∧ Disjoint p.1 p.2 := by
    simp only [I, Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_powerset]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h i hi => ?_⟩
    · exact Finset.disjoint_right.mpr fun i hi => Finset.mem_compl.mp (h hi)
    · exact Finset.mem_compl.mpr (Finset.disjoint_right.mp h hi)
  have eq : {F | IsFace (cube d) F ∧ dim F = k} = (fun p : Σ _ : Finset (Fin d), Finset (Fin d) =>
      part p.1 p.2) '' I := by
    ext F
    constructor
    · rintro ⟨hF, e⟩
      obtain ⟨A, B, dis, rfl⟩ := face_part hF
      rw [part_dim A B] at e
      exact ⟨⟨A, B⟩, (mem _).mpr ⟨e, dis⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨e, dis⟩ := (mem p).mp hp
      exact ⟨part_face _ _, (part_dim _ _).trans e⟩
  have inj : InjOn (fun p : Σ _ : Finset (Fin d), Finset (Fin d) => part p.1 p.2) I := by
    rintro ⟨A, B⟩ hp ⟨A', B'⟩ hq e
    obtain ⟨rfl, rfl⟩ := part_inj ((mem _).mp hp).2 ((mem _).mp hq).2 e
    rfl
  rw [faceNumber, eq, inj.ncard_image, ncard_coe_finset, Finset.card_sigma,
    Finset.sum_congr rfl fun A hA => by
      rw [Finset.card_powerset, Finset.card_compl, (Finset.mem_powersetCard.mp hA).2],
    Finset.sum_const, Finset.card_powersetCard, smul_eq_mul, mul_comm]
  simp

end Arche.Lessons.Polytopes.Cube
