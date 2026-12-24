import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.GroupTheory.CosetCover
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic

/-!
# Linear algebra for lines and planes

Small facts on bases of subspaces of rank 2 and 3, on linear forms and their kernels, and on
zeros of forms in two variables.
-/

namespace Arche.Lessons.ClassicalVarieties.Frames

open Module Submodule Polynomial

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem span_eq {k : ℕ} [FiniteDimensional K V] {S : Submodule K V} (h : finrank K S = k)
    {v : Fin k → V} (li : LinearIndependent K v) (hv : ∀ i, v i ∈ S) :
    S = span K (Set.range v) := by
  symm
  apply eq_of_le_of_finrank_eq
  · rw [span_le]; rintro _ ⟨i, rfl⟩; exact hv i
  · rw [finrank_span_eq_card li, h, Fintype.card_fin]

omit [AddCommGroup V] in
theorem range2 (x y : V) : Set.range ![x, y] = {x, y} := by
  simp [Matrix.range_cons, Matrix.range_empty, Set.pair_comm]

omit [AddCommGroup V] in
theorem range3 (x y z : V) : Set.range ![x, y, z] = {x, y, z} := by
  ext w
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

omit [AddCommGroup V] in
theorem range4 (x y z w : V) : Set.range ![x, y, z, w] = {x, y, z, w} := by
  ext u
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

/-- A line has a basis of two vectors. -/
theorem pair [FiniteDimensional K V] {L : Submodule K V} (h : finrank K L = 2) :
    ∃ x y : V, LinearIndependent K ![x, y] ∧ L = span K {x, y} := by
  let b := finBasisOfFinrankEq K L h
  have li : LinearIndependent K ![(b 0 : V), (b 1 : V)] := by
    have := b.linearIndependent.map' L.subtype (ker_subtype L)
    convert this using 1
    ext i; fin_cases i <;> rfl
  refine ⟨b 0, b 1, li, ?_⟩
  rw [← range2]
  exact span_eq h li (by intro i; fin_cases i <;> simp)

/-- One more independent vector in front. -/
theorem li3 {x y z : V} (h : LinearIndependent K ![x, y]) (hz : z ∉ span K {x, y}) :
    LinearIndependent K ![z, x, y] := by
  have := linearIndependent_finCons (K := K) (x := z) (v := ![x, y])
  exact this.mpr ⟨h, by rwa [range2]⟩

theorem li4 {x y z w : V} (h : LinearIndependent K ![x, y, z]) (hw : w ∉ span K {x, y, z}) :
    LinearIndependent K ![w, x, y, z] := by
  have := linearIndependent_finCons (K := K) (x := w) (v := ![x, y, z])
  exact this.mpr ⟨h, by rwa [range3]⟩

theorem finrank2 {x y : V} (h : LinearIndependent K ![x, y]) :
    finrank K (span K {x, y}) = 2 := by
  rw [← range2, finrank_span_eq_card h]; simp

theorem finrank3 {x y z : V} (h : LinearIndependent K ![x, y, z]) :
    finrank K (span K {x, y, z}) = 3 := by
  rw [← range3, finrank_span_eq_card h]; simp

/-- Four independent vectors span a space of rank 4. -/
theorem coords4 [FiniteDimensional K V] (hV : finrank K V = 4) {x y z w : V}
    (h : LinearIndependent K ![x, y, z, w]) (v : V) :
    ∃ a b c d : K, v = a • x + b • y + c • z + d • w := by
  have h1 : (⊤ : Submodule K V) = span K (Set.range ![x, y, z, w]) :=
    span_eq (by rw [finrank_top, hV]) h (fun _ => trivial)
  have h2 : v ∈ span K (Set.range ![x, y, z, w]) := h1 ▸ trivial
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun K).mp h2
  exact ⟨c 0, c 1, c 2, c 3, by rw [← hc]; simp [Fin.sum_univ_succ, add_assoc]⟩

/-- Two linear forms with the same kernel are proportional. -/
theorem proportional {l m : V →ₗ[K] K} (h : LinearMap.ker l ≤ LinearMap.ker m) :
    ∃ c : K, m = c • l := by
  have h1 : (⨅ _ : Fin 1, LinearMap.ker l) ≤ LinearMap.ker m := by simpa using h
  have h2 := mem_span_of_iInf_ker_le_ker (L := fun _ : Fin 1 => l) h1
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun K).mp h2
  exact ⟨c 0, by rw [← hc]; simp⟩

/-- If a product of three linear forms is 0 on a space over an infinite field, then one of
them is 0. -/
theorem one_zero [Infinite K] (l₁ l₂ l₃ : V →ₗ[K] K) (h : ∀ x, l₁ x * l₂ x * l₃ x = 0) :
    l₁ = 0 ∨ l₂ = 0 ∨ l₃ = 0 := by
  classical
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2, h3⟩ := hc
  refine Subspace.biUnion_ne_univ_of_top_notMem
    (s := ({LinearMap.ker l₁, LinearMap.ker l₂, LinearMap.ker l₃} : Finset (Submodule K V)))
    ?_ ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun e => h1 ?_, fun e => h2 ?_, fun e => h3 ?_⟩ <;>
      exact LinearMap.ker_eq_top.mp e.symm
  · rw [Set.eq_univ_iff_forall]
    intro x
    have := h x
    simp only [mul_eq_zero] at this
    simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_iUnion, SetLike.mem_coe,
      exists_prop]
    rcases this with (e | e) | e
    exacts [⟨_, .inl rfl, e⟩, ⟨_, .inr (.inl rfl), e⟩, ⟨_, .inr (.inr rfl), e⟩]

/-- A quadratic form in two variables has a zero. -/
theorem quad_zero [IsAlgClosed K] (A B C : K) :
    ∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧ A * a ^ 2 + B * a * b + C * b ^ 2 = 0 := by
  by_cases h : A = 0
  · exact ⟨1, 0, .inl one_ne_zero, by simp [h]⟩
  · obtain ⟨x, hx⟩ := IsAlgClosed.exists_root
      (Polynomial.C A * X ^ 2 + Polynomial.C B * X + Polynomial.C C) (by
        rw [degree_quadratic h]; decide)
    refine ⟨x, 1, .inr one_ne_zero, ?_⟩
    simp [IsRoot] at hx
    linear_combination hx

/-- A cubic form in two variables has a zero. -/
theorem cubic_zero [IsAlgClosed K] (A B C D : K) :
    ∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧ A * a ^ 3 + B * a ^ 2 * b + C * a * b ^ 2 + D * b ^ 3 = 0 := by
  by_cases h : A = 0
  · exact ⟨1, 0, .inl one_ne_zero, by simp [h]⟩
  · obtain ⟨x, hx⟩ := IsAlgClosed.exists_root
      (Polynomial.C A * X ^ 3 + Polynomial.C B * X ^ 2 + Polynomial.C C * X + Polynomial.C D) (by
        rw [degree_cubic h]; decide)
    refine ⟨x, 1, .inr one_ne_zero, ?_⟩
    simp [IsRoot] at hx
    linear_combination hx

theorem comb_ne_zero {x y : V} (h : LinearIndependent K ![x, y]) {a b : K} (n : a ≠ 0 ∨ b ≠ 0) :
    a • x + b • y ≠ 0 := by
  intro e
  have := LinearIndependent.pair_iff.mp h a b e
  tauto

end Arche.Lessons.ClassicalVarieties.Frames
