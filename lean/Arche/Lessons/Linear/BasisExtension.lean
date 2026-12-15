import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Roman I, Theorem 2.4 and applications. A basis is supplied throughout. -/

namespace Arche.BasisExtension

open Module

variable {K V Y I J : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup Y] [Module K Y]

/-- Pad the two coordinate families with zeroes, then distribute on the common support. -/
theorem existsExtension (b : Basis I K V) (w : I → Y) :
    ∃ f : V →ₗ[K] Y, (∀ i, f (b i) = w i) ∧
      ∀ v, f v = (b.repr v).sum fun i a => a • w i := by
  classical
  let T (v : V) := (b.repr v).sum fun i a => a • w i
  have pad (v : V) (s : Finset I) (h : (b.repr v).support ⊆ s) :
      T v = ∑ i ∈ s, b.repr v i • w i :=
    Finsupp.sum_of_support_subset _ h (fun i a => a • w i) (by simp)
  have mix (r t : K) (x y : V) : T (r • x + t • y) = r • T x + t • T y := by
    let s := (b.repr x).support ∪ (b.repr y).support
    have common : (b.repr (r • x + t • y)).support ⊆ s := by
      rw [map_add, map_smul, map_smul]
      exact Finsupp.support_add.trans
        (Finset.union_subset_union Finsupp.support_smul Finsupp.support_smul)
    rw [pad _ s common, pad x s Finset.subset_union_left, pad y s Finset.subset_union_right,
      Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, add_smul, smul_assoc]
  let f : V →ₗ[K] Y :=
    { toFun := T
      map_add' := fun x y => by simpa using mix 1 1 x y
      map_smul' := fun r x => by simpa using mix r 0 x x }
  refine ⟨f, ?_, fun _ => rfl⟩
  intro i
  change T (b i) = w i
  simp [T]

/-- Expand the same vector on both sides and push each map through the finite sum. -/
theorem agree (b : Basis I K V) (f g : V →ₗ[K] Y) (h : ∀ i, f (b i) = g (b i)) : f = g := by
  apply LinearMap.ext
  intro v
  rw [← b.linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [map_sum, map_smul, h]

theorem uniqueExtension (b : Basis I K V) (w : I → Y) : ∃! f : V →ₗ[K] Y, ∀ i, f (b i) = w i := by
  obtain ⟨f, hf, _⟩ := existsExtension b w
  exact ⟨f, hf, fun g hg => agree b g f fun i => (hg i).trans (hf i).symm⟩

/-- Recover a given map by uniqueness on the supplied basis. -/
theorem oneBasis (b : Basis I K V) (T : V →ₗ[K] Y) (v : V) :
    ((b.repr v).sum fun i a => a • T (b i)) = T v := by
  obtain ⟨S, h, formula⟩ := existsExtension b (T ∘ b)
  exact (formula v).symm.trans (LinearMap.congr_fun (agree b S T h) v)

/-- Change the basis, keeping both T and v fixed. -/
theorem sameMap (b : Basis I K V) (c : Basis J K V) (T : V →ₗ[K] Y) (v : V) :
    ((b.repr v).sum fun i a => a • T (b i)) = T v ∧
    ((c.repr v).sum fun j d => d • T (c j)) = T v :=
  ⟨oneBasis b T v, oneBasis c T v⟩

variable {U W : Submodule K V}

/-- Tag the two index families. Spanning uses the sum condition, independence the intersection. -/
theorem concatenate (h : IsCompl U W) (b : Basis I K U) (c : Basis J K W) :
    ∃ B : Basis (I ⊕ J) K V, (∀ i, B (.inl i) = ↑(b i)) ∧ (∀ j, B (.inr j) = ↑(c j)) := by
  let L := U.subtype ∘ b
  let R := W.subtype ∘ c
  let D := Sum.elim L R
  have leftSpan : Submodule.span K (Set.range L) = U := by
    rw [show L = U.subtype ∘ b from rfl, Set.range_comp, ← Submodule.map_span,
      b.span_eq, Submodule.map_subtype_top]
  have rightSpan : Submodule.span K (Set.range R) = W := by
    rw [show R = W.subtype ∘ c from rfl, Set.range_comp, ← Submodule.map_span,
      c.span_eq, Submodule.map_subtype_top]
  have spans : ⊤ ≤ Submodule.span K (Set.range D) := by
    rw [← h.sup_eq_top]
    exact sup_le (leftSpan.ge.trans (Submodule.span_mono
      (by rintro _ ⟨i, rfl⟩; exact ⟨.inl i, rfl⟩)))
      (rightSpan.ge.trans (Submodule.span_mono
      (by rintro _ ⟨j, rfl⟩; exact ⟨.inr j, rfl⟩)))
  have independent : LinearIndependent K D := by
    rw [linearIndependent_iff']
    intro s a zero k hk
    let x := ∑ i ∈ s.toLeft, a (.inl i) • L i
    let y := ∑ j ∈ s.toRight, a (.inr j) • R j
    have split : x + y = 0 := by
      rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight] at zero
      exact zero
    have hx : x ∈ U := U.sum_mem fun i _ => U.smul_mem _ (b i).property
    have hy : y ∈ W := W.sum_mem fun j _ => W.smul_mem _ (c j).property
    have xl : x = 0 := Submodule.disjoint_def'.mp h.disjoint x hx (-y) (W.neg_mem hy)
      (eq_neg_of_add_eq_zero_left split)
    have yr : y = 0 := by simpa [xl] using split
    cases k with
    | inl i =>
      exact linearIndependent_iff'.mp (b.linearIndependent.map' U.subtype U.ker_subtype)
        s.toLeft (fun t => a (.inl t)) xl i (Finset.mem_toLeft.mpr hk)
    | inr j =>
      exact linearIndependent_iff'.mp (c.linearIndependent.map' W.subtype W.ker_subtype)
        s.toRight (fun t => a (.inr t)) yr j (Finset.mem_toRight.mpr hk)
  exact ⟨Basis.mk independent spans, fun i => Basis.mk_apply _ _ _, fun j => Basis.mk_apply _ _ _⟩

/-- Extend on the tagged basis. Verify each restriction on its original basis. -/
theorem glue (h : IsCompl U W) (b : Basis I K U) (c : Basis J K W)
    (f : U →ₗ[K] Y) (g : W →ₗ[K] Y) :
    ∃ F : V →ₗ[K] Y, F.comp U.subtype = f ∧ F.comp W.subtype = g ∧
      (∀ (u : U) (w : W), F (↑u + ↑w) = f u + g w) ∧
      ∀ G : V →ₗ[K] Y, G.comp U.subtype = f → G.comp W.subtype = g → G = F := by
  obtain ⟨B, left, right⟩ := concatenate h b c
  obtain ⟨F, values, unique⟩ := uniqueExtension B (Sum.elim (f ∘ b) (g ∘ c))
  have onU : F.comp U.subtype = f := agree b _ _ fun i => by
    change F ↑(b i) = f (b i)
    rw [← left]
    exact values (.inl i)
  have onW : F.comp W.subtype = g := agree c _ _ fun j => by
    change F ↑(c j) = g (c j)
    rw [← right]
    exact values (.inr j)
  refine ⟨F, onU, onW, ?_, ?_⟩
  · intro u w
    rw [map_add]
    exact congrArg₂ (· + ·) (LinearMap.congr_fun onU u) (LinearMap.congr_fun onW w)
  · intro G gu gw
    apply unique
    rintro (i|j)
    · rw [left]
      exact LinearMap.congr_fun gu (b i)
    · rw [right]
      exact LinearMap.congr_fun gw (c j)

open scoped Classical in
/-- Roman I, dual vectors. In particular j can be absent from the support. -/
theorem coefficient (b : Basis I K V) (j : I) :
    ∃ φ : V →ₗ[K] K, (∀ i, φ (b i) = if i = j then 1 else 0) ∧
      (∀ v, φ v = b.repr v j) ∧
      ∀ ψ : V →ₗ[K] K, (∀ i, ψ (b i) = if i = j then 1 else 0) → ψ = φ := by
  obtain ⟨φ, values, formula⟩ := existsExtension b (fun i => if i = j then (1 : K) else 0)
  refine ⟨φ, values, ?_, fun ψ h => agree b _ _ (fun i => (h i).trans (values i).symm)⟩
  intro v
  rw [formula, Finsupp.sum]
  by_cases hj : j ∈ (b.repr v).support
  · rw [Finset.sum_eq_single_of_mem j hj]
    · simp
    · intro i _ ne
      simp [ne]
  · have zero := Finsupp.notMem_support_iff.mp hj
    rw [zero]
    exact Finset.sum_eq_zero fun i hi => by
      have ne : i ≠ j := by rintro rfl; contradiction
      simp [ne]

/-- The diagonal duplicates a walk, so the two readings would have to agree. -/
theorem obstruction :
    (∀ x y : ℚ, x • ((1, 0) : ℚ × ℚ) + y • ((0, 1) : ℚ × ℚ) = (x, y)) ∧
    ((1, 0) : ℚ × ℚ) + (0, 1) - (1, 1) = 0 ∧
    ¬ ∃ T : (ℚ × ℚ) →ₗ[ℚ] ℚ, T (1, 0) = 2 ∧ T (0, 1) = 3 ∧ T (1, 1) = 6 := by
  have diagonal : ((1, 0) : ℚ × ℚ) + (0, 1) = (1, 1) := by
    exact Prod.ext (add_zero _) (zero_add _)
  refine ⟨fun x y => ?_, sub_eq_zero.mpr diagonal, ?_⟩
  · apply Prod.ext <;> simp
  · rintro ⟨T, east, north, six⟩
    have forced : T (1, 1) = 2 + 3 := by rw [← diagonal, map_add, east, north]
    exact (by norm_num : (2 : ℚ) + 3 ≠ 6) (forced.symm.trans six)

/-- Replacing north by the diagonal changes the coordinates and the row, preserving the map. -/
theorem survey :
    ∃ T : (ℚ × ℚ) →ₗ[ℚ] ℚ, T (1, 0) = 2 ∧ T (0, 1) = 3 ∧ T (1, 1) = 5 ∧
      (∀ S : (ℚ × ℚ) →ₗ[ℚ] ℚ, S (1, 0) = 2 → S (0, 1) = 3 → S = T) ∧
      (∀ x y a b : ℚ,
        (a • ((1, 0) : ℚ × ℚ) + b • ((0, 1) : ℚ × ℚ) = (x, y) ↔ a = x ∧ b = y) ∧
        (a • ((1, 0) : ℚ × ℚ) + b • ((1, 1) : ℚ × ℚ) = (x, y) ↔ a = x - y ∧ b = y)) ∧
      (∀ x y : ℚ, T (x, y) = 2*x + 3*y ∧ T (x, y) = 2*(x-y) + 5*y) ∧
      ((1, 0) : ℚ × ℚ) + (1, 1) = (2, 1) ∧ T (2, 1) = 7 := by
  let T : (ℚ × ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun p => 2*p.1 + 3*p.2
      map_add' := by intro x y; simp; ring
      map_smul' := by intro r x; simp; ring }
  have forced (S : (ℚ × ℚ) →ₗ[ℚ] ℚ) (he : S (1, 0) = 2) (hn : S (0, 1) = 3) : S = T := by
    apply LinearMap.ext
    rintro ⟨x, y⟩
    change S (x, y) = 2*x + 3*y
    rw [← obstruction.1 x y, map_add, map_smul, map_smul, he, hn]
    simp only [smul_eq_mul]
    ring
  refine ⟨T, by norm_num [T], by norm_num [T], by norm_num [T], forced, ?_, ?_, ?_, ?_⟩
  · intro x y a b
    rw [obstruction.1]
    constructor
    · simp
    · simp [Prod.ext_iff, eq_sub_iff_add_eq]
      rintro rfl
      rfl
  · intro x y
    exact ⟨rfl, by change 2*x + 3*y = _; ring⟩
  · norm_num [Prod.ext_iff]
  · norm_num [T]

end Arche.BasisExtension
