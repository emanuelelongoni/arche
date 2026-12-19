import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Linear.RankNullity

universe u v w

variable {K : Type u} {V : Type v} {W : Type w}
  [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- grp.linear.vector-space-basis, definition used in step 1, inside the ambient space. -/
def IsBasisOf (K : Type u) [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    (S : Set V) (U : Submodule K V) : Prop :=
  LinearIndependent K ((↑) : S → V) ∧ Submodule.span K S = U

open Submodule LinearMap

/-- grp.linear.range-basis-from-kernel.proof-lift-a-relation, step 1 (split). -/
theorem split (T : V →ₗ[K] W) {B₀ B : Set V} (sub : B₀ ⊆ B)
    (ker : IsBasisOf K B₀ (ker T)) (all : IsBasisOf K B ⊤) (v : V) :
    ∃ n ∈ span K B₀, ∃ u ∈ span K (B \ B₀), v = n + u ∧ T v = T u := by
  have hv : v ∈ span K B₀ ⊔ span K (B \ B₀) := by
    rw [← span_union, Set.union_sdiff_cancel sub, all.2]
    exact mem_top
  obtain ⟨n, hn, u, hu, e⟩ := mem_sup.mp hv
  refine ⟨n, hn, u, hu, e.symm, ?_⟩
  rw [ker.2] at hn
  rw [← e, map_add, LinearMap.mem_ker.mp hn, zero_add]

/-- grp.linear.range-basis-from-kernel.proof-lift-a-relation, step 2 (spans). -/
theorem spans (T : V →ₗ[K] W) {B₀ B : Set V} (sub : B₀ ⊆ B)
    (ker : IsBasisOf K B₀ (ker T)) (all : IsBasisOf K B ⊤) :
    span K (T '' (B \ B₀)) = range T := by
  apply le_antisymm
  · exact span_le.mpr (by rintro _ ⟨a, _, rfl⟩; exact ⟨a, rfl⟩)
  rintro _ ⟨v, rfl⟩
  -- Step 1 (split) supplies the combination for this preimage.
  have decomposition := split T sub ker all v
  obtain ⟨_, _, u, hu, _, e⟩ := decomposition
  obtain ⟨c, s, hs, _, he⟩ := mem_span_iff_exists_finset_subset.mp hu
  rw [e, ← he, map_sum]
  apply Submodule.sum_mem
  intro a ha
  rw [map_smul]
  exact smul_mem _ _ (subset_span ⟨a, hs ha, rfl⟩)

/-- grp.linear.range-basis-from-kernel.proof-lift-a-relation, step 3 (independent). -/
theorem independent (T : V →ₗ[K] W) {B₀ B : Set V} (sub : B₀ ⊆ B)
    (ker : IsBasisOf K B₀ (ker T)) (all : IsBasisOf K B ⊤)
    (s : Finset V) (hs : ↑s ⊆ B \ B₀) (c : V → K)
    (zero : ∑ a ∈ s, c a • T a = 0) : ∀ a ∈ s, c a = 0 := by
  classical
  let x := ∑ a ∈ s, c a • a
  have hx : x ∈ span K B₀ := by
    rw [ker.2, LinearMap.mem_ker]
    simpa only [x, map_sum, map_smul] using zero
  obtain ⟨d, t, ht, _, hd⟩ := mem_span_iff_exists_finset_subset.mp hx
  have dis : Disjoint s t := Finset.disjoint_left.mpr fun _ ha hb => (hs ha).2 (ht hb)
  let f := fun a => if a ∈ s then c a else -d a
  have rel : ∑ a ∈ s ∪ t, f a • a = 0 := by
    rw [Finset.sum_union dis]
    have left : ∑ a ∈ s, f a • a = x :=
      Finset.sum_congr rfl fun a ha => by simp [f, ha]
    have right : ∑ a ∈ t, f a • a = -x := by
      rw [← hd, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a ha => by
        simp [f, Finset.disjoint_right.mp dis ha]
    rw [left, right, add_neg_cancel]
  have inside : ↑(s ∪ t : Finset V) ⊆ B := by
    intro a ha
    exact (Finset.mem_union.mp ha).elim (fun h => (hs h).1) (fun h => sub (ht h))
  have li : LinearIndepOn K id B := all.1
  intro a ha
  simpa [f, ha] using linearIndepOn_iff'.mp li _ f inside rel a (Finset.mem_union_left t ha)

/-- grp.linear.range-basis-from-kernel.proof-lift-a-relation, step 4 (injective). -/
theorem injective (T : V →ₗ[K] W) {B₀ B : Set V} (sub : B₀ ⊆ B)
    (ker : IsBasisOf K B₀ (ker T)) (all : IsBasisOf K B ⊤) :
    Set.InjOn T (B \ B₀) := by
  classical
  intro a ha b hb eq
  by_contra ne
  let c : V → K := fun z => if z = a then 1 else -1
  have hs : ↑({a, b} : Finset V) ⊆ B \ B₀ := by
    intro z hz
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ha
    · exact hb
  have h := independent T sub ker all {a, b} hs c (by simp [ne, c, Ne.symm ne, eq]) a
    (by simp)
  simp [c] at h

/-- grp.linear.range-basis-from-kernel, steps 1–6 of
grp.linear.range-basis-from-kernel.proof-lift-a-relation. -/
theorem range_basis (T : V →ₗ[K] W) :
    (∀ B₀ B : Set V, B₀ ⊆ B → IsBasisOf K B₀ (ker T) → IsBasisOf K B ⊤ →
      Set.InjOn T (B \ B₀) ∧ IsBasisOf K (T '' (B \ B₀)) (range T) ∧
      (ker T = ⊥ → B₀ = ∅ ∧ B \ B₀ = B ∧ IsBasisOf K (T '' B) (range T)) ∧
      (T = 0 → B \ B₀ = ∅ ∧ range T = ⊥)) ∧
    (∀ (k r : ℕ) (u : Fin k → V) (n : Fin r → V),
      LinearIndependent K (Sum.elim u n) → span K (Set.range (Sum.elim u n)) = ⊤ →
      LinearIndependent K n → span K (Set.range n) = ker T →
      LinearIndependent K (fun i => T (u i)) ∧
        span K (Set.range fun i => T (u i)) = range T) := by
  classical
  -- Step 1 (split) supplies the decomposition used in step 2.
  -- Step 2 (spans).
  have spanning {B₀ B : Set V} := spans T (B₀ := B₀) (B := B)
  -- Step 3 (independent).
  have lifted {B₀ B : Set V} := independent T (B₀ := B₀) (B := B)
  -- Step 4 (injective). Pull a finite relation back along the bijection onto the image.
  have basis : ∀ B₀ B : Set V, B₀ ⊆ B → IsBasisOf K B₀ (ker T) → IsBasisOf K B ⊤ →
      Set.InjOn T (B \ B₀) ∧ IsBasisOf K (T '' (B \ B₀)) (range T) := by
    intro B₀ B sub h₀ h
    have inj := injective T sub h₀ h
    refine ⟨inj, ?_, spanning sub h₀ h⟩
    change LinearIndepOn K id (T '' (B \ B₀))
    apply linearIndepOn_iff'.mpr
    intro t c ht eq
    let S := {a | a ∈ B \ B₀ ∧ T a ∈ t}
    have fin : S.Finite := by
      apply Set.Finite.of_finite_image (s := S) (f := T) _ (inj.mono (fun _ ha => ha.1))
      exact t.finite_toSet.subset (by rintro _ ⟨a, ha, rfl⟩; exact ha.2)
    let s := fin.toFinset
    have mem (a : V) : a ∈ s ↔ a ∈ B \ B₀ ∧ T a ∈ t := fin.mem_toFinset
    have hs : ↑s ⊆ B \ B₀ := fun a ha => ((mem a).mp ha).1
    have rel : ∑ a ∈ s, c (T a) • T a = 0 := by
      refine Eq.trans (Finset.sum_bij (fun a _ => T a) ?_ ?_ ?_ ?_) eq
      · exact fun a ha => ((mem a).mp ha).2
      · exact fun _ ha _ hb e => inj (hs ha) (hs hb) e
      · intro y hy
        obtain ⟨a, ha, rfl⟩ := ht hy
        exact ⟨a, (mem a).mpr ⟨ha, hy⟩, rfl⟩
      · exact fun _ _ => rfl
    intro y hy
    obtain ⟨a, ha, rfl⟩ := ht hy
    exact lifted sub h₀ h s hs (fun z => c (T z)) rel a ((mem a).mpr ⟨ha, hy⟩)
  -- Step 5 (ordered). The two blocks of the joint family have disjoint ranges.
  have ordered : ∀ (k r : ℕ) (u : Fin k → V) (n : Fin r → V),
      LinearIndependent K (Sum.elim u n) → span K (Set.range (Sum.elim u n)) = ⊤ →
      LinearIndependent K n → span K (Set.range n) = ker T →
      LinearIndependent K (fun i => T (u i)) ∧
        span K (Set.range fun i => T (u i)) = range T := by
    intro k r u n li sp ln sn
    let B := Set.range (Sum.elim u n)
    have sub : Set.range n ⊆ B := by
      rintro _ ⟨j, rfl⟩
      exact ⟨Sum.inr j, rfl⟩
    have added : B \ Set.range n = Set.range u := by
      ext a
      constructor
      · rintro ⟨⟨i | j, rfl⟩, ha⟩
        · exact ⟨i, rfl⟩
        · exact (ha ⟨j, rfl⟩).elim
      · rintro ⟨i, rfl⟩
        refine ⟨⟨Sum.inl i, rfl⟩, ?_⟩
        rintro ⟨j, e⟩
        have bad : (Sum.inr j : Fin k ⊕ Fin r) = Sum.inl i := li.injective e
        cases bad
    obtain ⟨inj, hi, he⟩ := basis _ B sub ⟨ln.linearIndepOn_id, sn⟩
      ⟨li.linearIndepOn_id, sp⟩
    rw [added] at inj hi he
    have img : T '' Set.range u = Set.range (fun i => T (u i)) := by rw [← Set.range_comp]; rfl
    rw [img] at hi he
    refine ⟨hi.comp (fun i => ⟨T (u i), i, rfl⟩) ?_, he⟩
    intro i j e
    have same := inj (Set.mem_range_self i) (Set.mem_range_self j) (congrArg Subtype.val e)
    have eq : (Sum.inl i : Fin k ⊕ Fin r) = Sum.inl j := li.injective same
    exact Sum.inl.inj eq
  -- Step 6 (extremes). Neither independent set can contain zero.
  refine ⟨?_, ordered⟩
  intro B₀ B sub h₀ h
  obtain ⟨inj, hb⟩ := basis B₀ B sub h₀ h
  have extremes : (ker T = ⊥ → B₀ = ∅ ∧ B \ B₀ = B ∧ IsBasisOf K (T '' B) (range T)) ∧
      (T = 0 → B \ B₀ = ∅ ∧ range T = ⊥) := by
    constructor
    · intro hk
      have empty : B₀ = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro a ha
        have hz : a ∈ span K B₀ := subset_span ha
        rw [h₀.2, hk, mem_bot] at hz
        exact h₀.1.ne_zero ⟨a, ha⟩ hz
      simpa [empty] using hb
    · intro ht
      refine ⟨?_, by rw [ht, LinearMap.range_zero]⟩
      apply Set.eq_empty_of_forall_notMem
      intro a ha
      apply hb.1.ne_zero ⟨T a, a, ha, rfl⟩
      change T a = 0
      rw [ht, LinearMap.zero_apply]
  exact ⟨inj, hb, extremes⟩

/-- grp.linear.rank-nullity, steps 1–4 of
grp.linear.rank-nullity.proof-extend-a-kernel-basis. -/
theorem count [Module.Finite K V] (T : V →ₗ[K] W) :
    Module.Finite K (ker T) ∧ Module.Finite K (range T) ∧
    Module.finrank K V = Module.finrank K (ker T) + Module.finrank K (range T) := by
  -- Step 1 (extend). Choose inside the kernel and extend in V.
  have extend : ∃ B₀ B : Set V, B₀ ⊆ B ∧ IsBasisOf K B₀ (ker T) ∧ IsBasisOf K B ⊤ := by
    obtain ⟨S, _, sp, li⟩ := exists_linearIndependent K (ker T : Set V)
    have h : LinearIndepOn K id S := li
    have sub := Set.subset_univ S
    refine ⟨S, h.extend sub, h.subset_extend sub, ⟨li, ?_⟩, h.linearIndepOn_extend sub, ?_⟩
    · rw [sp, span_eq]
    · rw [h.span_extend_eq_span sub, span_univ]
  obtain ⟨B₀, B, sub, h₀, h⟩ := extend
  -- Step 2 (finite). Basis cardinality in V and finiteness of both parts.
  have finite : B.Finite ∧ Module.finrank K V = B.ncard ∧ B₀.Finite ∧ (B \ B₀).Finite := by
    let b := Module.Basis.mk h.1 (by rw [Subtype.range_coe, h.2])
    have fb : B.Finite := Set.finite_coe_iff.mp (Module.Finite.finite_basis b)
    refine ⟨fb, ?_, fb.subset sub, fb.sdiff⟩
    rw [← finrank_span_set_eq_ncard (show LinearIndepOn K id B from h.1), h.2, finrank_top]
  obtain ⟨fb, size, f₀, fa⟩ := finite
  -- Step 3 (images). The finite image basis has one member per added vector.
  have images : Module.Finite K (range T) ∧ Module.finrank K (range T) = (B \ B₀).ncard := by
    obtain ⟨inj, hb, _⟩ := (range_basis T).1 B₀ B sub h₀ h
    rw [← hb.2]
    exact ⟨Module.Finite.span_of_finite K (fa.image T),
      (finrank_span_set_eq_ncard (show LinearIndepOn K id _ from hb.1)).trans inj.ncard_image⟩
  -- Step 4 (count). Count the two disjoint pieces of B.
  have count : B.ncard = B₀.ncard + (B \ B₀).ncard := by
    rw [add_comm, Set.ncard_sdiff_add_ncard_of_subset sub fb]
  refine ⟨?_, images.1, ?_⟩
  · rw [← h₀.2]
    exact Module.Finite.span_of_finite K f₀
  · rw [size, count, images.2, ← h₀.2,
      finrank_span_set_eq_ncard (show LinearIndepOn K id B₀ from h₀.1)]

end Arche.Lessons.Linear.RankNullity
