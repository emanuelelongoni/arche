import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# Spans, sums and unions of subspaces

Certificates of `lin.spaces.span-closure.proof`, `lin.spaces.sum.proof`, `lin.spaces.union.proof`,
`lin.spaces.false-distributive.witness`, `lin.spaces.eg-three-columns` and
`x.lin.spaces.even-odd.solution`. Subspaces are sets of vectors with the closure properties of the
prose, and the span is the set of all finite linear combinations.
-/

open Set

namespace Arche.Lessons.First.L1Spaces.Spans

section Defs
variable (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A subspace: a set that contains `0` and is closed under addition and scaling. -/
def IsSubspace (S : Set V) : Prop :=
  0 ∈ S ∧ (∀ v ∈ S, ∀ w ∈ S, v + w ∈ S) ∧ ∀ r : K, ∀ v ∈ S, r • v ∈ S

/-- The span `⟨S⟩`: all finite sums `a₁s₁ + ⋯ + aₖsₖ` with `aᵢ ∈ K` and `sᵢ ∈ S`. -/
def span (S : Set V) : Set V :=
  {v | ∃ (k : ℕ) (a : Fin k → K) (s : Fin k → V), (∀ i, s i ∈ S) ∧ v = ∑ i, a i • s i}

/-- The set `U + W` of all sums `u + w` with `u ∈ U` and `w ∈ W`. -/
def sum (U W : Set V) : Set V := {v | ∃ u ∈ U, ∃ w ∈ W, v = u + w}
end Defs

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The subspace test, as the prose cites it. -/
lemma subspace_test {S : Set V} (h0 : S.Nonempty) (h : ∀ v ∈ S, ∀ w ∈ S, ∀ r : K, v + r • w ∈ S) :
    IsSubspace K S := by
  obtain ⟨v, hv⟩ := h0
  have z : (0 : V) ∈ S := by simpa using h v hv v hv (-1)
  exact ⟨z, fun v hv w hw => by simpa using h v hv w hw 1,
    fun r v hv => by simpa using h 0 z v hv r⟩

lemma IsSubspace.sub {U : Set V} (hU : IsSubspace K U) {v w : V} (hv : v ∈ U) (hw : w ∈ U) :
    v - w ∈ U := by
  simpa [sub_eq_add_neg] using hU.2.1 v hv _ (hU.2.2 (-1) w hw)

lemma IsSubspace.neg {U : Set V} (hU : IsSubspace K U) {v : V} (hv : v ∈ U) : -v ∈ U := by
  simpa using hU.2.2 (-1) v hv

/-! ### The span is the smallest subspace -/

/-- Step 1: `x + ry` is again a finite sum of multiples, so the span is a subspace. -/
lemma span_isSubspace (S : Set V) : IsSubspace K (span K S) := by
  refine subspace_test (K := K) ⟨0, 0, Fin.elim0, Fin.elim0, fun i => i.elim0, by simp⟩ ?_
  rintro x ⟨m, a, s, hs, rfl⟩ y ⟨n, b, t, ht, rfl⟩ r
  refine ⟨m + n, Fin.append a (fun j => r * b j), Fin.append s t, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simpa using hs i
    · simpa using ht j
  · simp [Fin.sum_univ_add, Finset.smul_sum, mul_smul]

/-- Step 1: the span contains each `s = 1s`. -/
lemma subset_span (S : Set V) : S ⊆ span K S := fun s hs =>
  ⟨1, fun _ => 1, fun _ => s, fun _ => hs, by simp⟩

/-- Step 1: a subspace that contains `S` contains all multiples and all finite sums of these. -/
lemma span_subset {S U : Set V} (hU : IsSubspace K U) (h : S ⊆ U) : span K S ⊆ U := by
  rintro _ ⟨k, a, s, hs, rfl⟩
  have m : ∀ i, a i • s i ∈ U := fun i => hU.2.2 _ _ (h (hs i))
  have add : ∀ v w, v ∈ U → w ∈ U → v + w ∈ U := fun v w hv hw => hU.2.1 v hv w hw
  exact Finset.sum_induction _ (· ∈ U) add hU.1 fun i _ => m i

/-- Step 2. -/
lemma span_mono {S T : Set V} (h : S ⊆ T) : span K S ⊆ span K T :=
  span_subset (span_isSubspace T) (h.trans (subset_span T))

/-- Step 3: the smallest subspace that contains the subspace `U` is `U`. -/
lemma span_eq_self {U : Set V} (hU : IsSubspace K U) : span K U = U :=
  (span_subset hU Subset.rfl).antisymm (subset_span U)

/-- Step 4. -/
lemma span_insert {S : Set V} {v : V} (hv : v ∈ span K S) : span K (S ∪ {v}) = span K S :=
  (span_subset (span_isSubspace S) (union_subset (subset_span S) (singleton_subset_iff.mpr hv))).antisymm
    (span_mono subset_union_left)

/-- Certifies `lin.spaces.span-closure.proof`: parts (a) to (d) in this order. -/
theorem span_closure (S T : Set V) :
    (IsSubspace K (span K S) ∧ S ⊆ span K S ∧
      (∀ U : Set V, IsSubspace K U → S ⊆ U → span K S ⊆ U) ∧
      span K S = ⋂₀ {U : Set V | IsSubspace K U ∧ S ⊆ U}) ∧
    (S ⊆ T → span K S ⊆ span K T) ∧
    (span K (span K S) = span K S ∧ (IsSubspace K S ↔ span K S = S)) ∧
    ∀ v ∈ span K S, span K (S ∪ {v}) = span K S := by
  have s1 := span_isSubspace (K := K) S
  refine ⟨⟨s1, subset_span S, fun U => span_subset, ?_⟩, span_mono, ⟨span_eq_self s1, span_eq_self, ?_⟩,
    fun v => span_insert⟩
  · have h : ∀ U ∈ {U : Set V | IsSubspace K U ∧ S ⊆ U}, span K S ⊆ U := fun U hU => span_subset hU.1 hU.2
    exact (subset_sInter h).antisymm
      (sInter_subset_of_mem ⟨s1, subset_span S⟩)
  · intro h
    rw [← h]
    exact s1

/-! ### The sum of two subspaces -/

/-- Certifies `lin.spaces.sum.proof`: part (a), then the equivalence of (i), (ii) and (iii). -/
theorem sum_subspaces {U W : Set V} (hU : IsSubspace K U) (hW : IsSubspace K W) :
    (IsSubspace K (sum U W) ∧ U ⊆ sum U W ∧ W ⊆ sum U W ∧
      (∀ X : Set V, IsSubspace K X → U ⊆ X → W ⊆ X → sum U W ⊆ X) ∧ sum U W = span K (U ∪ W)) ∧
    List.TFAE [U ∩ W = {0},
      ∀ u ∈ U, ∀ w ∈ W, u + w = 0 → u = 0 ∧ w = 0,
      ∀ u ∈ U, ∀ u' ∈ U, ∀ w ∈ W, ∀ w' ∈ W, u + w = u' + w' → u = u' ∧ w = w'] := by
  constructor
  · -- Step 1
    have sub : IsSubspace K (sum U W) := by
      refine subspace_test ⟨0, 0, hU.1, 0, hW.1, (add_zero 0).symm⟩ ?_
      rintro _ ⟨u, hu, w, hw, rfl⟩ _ ⟨u', hu', w', hw', rfl⟩ r
      exact ⟨u + r • u', hU.2.1 _ hu _ (hU.2.2 r _ hu'), w + r • w', hW.2.1 _ hw _ (hW.2.2 r _ hw'),
        by rw [smul_add]; abel⟩
    have cU : U ⊆ sum U W := fun u hu => ⟨u, hu, 0, hW.1, (add_zero u).symm⟩
    have cW : W ⊆ sum U W := fun w hw => ⟨0, hU.1, w, hw, (zero_add w).symm⟩
    have small : ∀ X : Set V, IsSubspace K X → U ⊆ X → W ⊆ X → sum U W ⊆ X := by
      rintro X hX h1 h2 _ ⟨u, hu, w, hw, rfl⟩
      exact hX.2.1 u (h1 hu) w (h2 hw)
    refine ⟨sub, cU, cW, small, ?_⟩
    have c := subset_span (K := K) (U ∪ W)
    exact (small _ (span_isSubspace _) (subset_union_left.trans c) (subset_union_right.trans c)).antisymm
      (span_subset sub (union_subset cU cW))
  · tfae_have 1 → 2 := by
      -- Step 2
      intro h u hu w hw e
      have e1 : u = -w := eq_neg_of_add_eq_zero_left e
      have m : u ∈ U ∩ W := ⟨hu, e1 ▸ hW.neg hw⟩
      have u0 : u = 0 := by rwa [h] at m
      exact ⟨u0, by simpa [u0] using e⟩
    tfae_have 2 → 3 := by
      -- Step 3
      intro h u hu u' hu' w hw w' hw' e
      have e1 : (u - u') + (w - w') = 0 := by rw [sub_add_sub_comm, e, sub_self]
      obtain ⟨a, b⟩ := h _ (hU.sub hu hu') _ (hW.sub hw hw') e1
      exact ⟨sub_eq_zero.mp a, sub_eq_zero.mp b⟩
    tfae_have 3 → 1 := by
      -- Step 4
      intro h
      refine Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.mpr ⟨hU.1, hW.1⟩)
      exact (h x hx.1 0 hU.1 (-x) (hW.neg hx.2) 0 hW.1 (by simp)).1
    tfae_finish

/-! ### The union of two subspaces -/

/-- Step 2: the sum of a vector only in `U` and a vector only in `W` is in neither. -/
lemma add_notMem_union {U W : Set V} (hU : IsSubspace K U) (hW : IsSubspace K W) {u w : V}
    (hu : u ∈ U) (hu' : u ∉ W) (hw : w ∈ W) (hw' : w ∉ U) : u + w ∉ U ∪ W := by
  rintro (h | h)
  · exact hw' (by simpa using hU.sub h hu)
  · exact hu' (by simpa using hW.sub h hw)

/-- Certifies `lin.spaces.union.proof`. -/
theorem union_isSubspace_iff {U W : Set V} (hU : IsSubspace K U) (hW : IsSubspace K W) :
    IsSubspace K (U ∪ W) ↔ U ⊆ W ∨ W ⊆ U := by
  constructor
  · intro h
    by_contra n
    obtain ⟨n1, n2⟩ := not_or.mp n
    obtain ⟨u, hu, hu'⟩ := not_subset.mp n1
    obtain ⟨w, hw, hw'⟩ := not_subset.mp n2
    exact add_notMem_union hU hW hu hu' hw hw' (h.2.1 u (Or.inl hu) w (Or.inr hw))
  · -- Step 1: the union is the larger of the two
    rintro (h | h)
    · rwa [union_eq_self_of_subset_left h]
    · rwa [union_eq_self_of_subset_right h]

/-- The remark in `lin.spaces.union.proof`: the plane over the field with two elements is the union of
three subspaces, the lines spanned by its three nonzero vectors, and none of these is the plane. -/
theorem union_three : ∃ A B C : Set (ZMod 2 × ZMod 2),
    A = span (ZMod 2) {(1, 0)} ∧ B = span (ZMod 2) {(0, 1)} ∧ C = span (ZMod 2) {(1, 1)} ∧
    A ∪ B ∪ C = univ ∧ A ≠ univ ∧ B ≠ univ ∧ C ≠ univ := by
  have key : ∀ v : ZMod 2 × ZMod 2, span (ZMod 2) {v} = {0, v} := by
    intro v
    refine (span_subset (subspace_test ⟨0, by simp⟩ ?_) (by simp)).antisymm ?_
    · have two : ∀ (v x y : ZMod 2 × ZMod 2) (r : ZMod 2), x = 0 ∨ x = v → y = 0 ∨ y = v →
          x + r • y = 0 ∨ x + r • y = v := by decide
      exact fun x hx y hy r => two v x y r hx hy
    · rintro x (rfl | rfl)
      · exact (span_isSubspace _).1
      · exact subset_span _ rfl
  refine ⟨_, _, _, rfl, rfl, rfl, ?_⟩
  simp only [key, Set.ext_iff, ne_eq, mem_union, mem_insert_iff, mem_singleton_iff, mem_univ]
  decide

/-! ### Intersection does not distribute over sums -/

/-- Certifies `lin.spaces.false-distributive.witness`. In `K²` take the lines `W` of all `(x,0)`, `X` of all
`(0,y)` and `U` of all `(z,z)`. The last two parts are the paragraph "What is true". -/
theorem false_distributive (K : Type*) [Field K] :
    (∀ U W X : Set (K × K), U = {v | ∃ z, v = (z, z)} → W = {v | ∃ x, v = (x, 0)} →
      X = {v | ∃ y, v = (0, y)} →
      IsSubspace K U ∧ IsSubspace K W ∧ IsSubspace K X ∧
      sum W X = univ ∧ U ∩ sum W X = U ∧ U ∩ W = {0} ∧ U ∩ X = {0} ∧
      sum (U ∩ W) (U ∩ X) = {0} ∧ (1, 1) ∈ U ∧ ((1, 1) : K × K) ≠ 0 ∧
      U ∩ sum W X ≠ sum (U ∩ W) (U ∩ X)) ∧
    ∀ (V : Type*) [AddCommGroup V] [Module K V] (U W X : Set V),
      IsSubspace K U → IsSubspace K W → IsSubspace K X →
      sum (U ∩ W) (U ∩ X) ⊆ U ∩ sum W X ∧ (W ⊆ U → U ∩ sum W X = sum (U ∩ W) (U ∩ X)) := by
  constructor
  · rintro U W X rfl rfl rfl
    have total : sum {v : K × K | ∃ x, v = (x, 0)} {v | ∃ y, v = (0, y)} = univ :=
      eq_univ_of_forall fun v => ⟨(v.1, 0), ⟨_, rfl⟩, (0, v.2), ⟨_, rfl⟩, by simp⟩
    have i1 : {v : K × K | ∃ z, v = (z, z)} ∩ {v | ∃ x, v = (x, 0)} = {0} := by
      ext v
      constructor
      · rintro ⟨⟨z, rfl⟩, x, e⟩
        obtain ⟨-, rfl⟩ := Prod.mk.inj e
        rfl
      · rintro rfl
        exact ⟨⟨0, rfl⟩, 0, rfl⟩
    have i2 : {v : K × K | ∃ z, v = (z, z)} ∩ {v | ∃ y, v = (0, y)} = {0} := by
      ext v
      constructor
      · rintro ⟨⟨z, rfl⟩, x, e⟩
        obtain ⟨rfl, -⟩ := Prod.mk.inj e
        rfl
      · rintro rfl
        exact ⟨⟨0, rfl⟩, 0, rfl⟩
    have right : sum ({0} : Set (K × K)) {0} = {0} := by ext v; simp [sum]
    have one : ((1, 1) : K × K) ≠ 0 := by simp
    refine ⟨subspace_test ⟨0, 0, rfl⟩ ?_, subspace_test ⟨0, 0, rfl⟩ ?_, subspace_test ⟨0, 0, rfl⟩ ?_,
      total, by rw [total, inter_univ], i1, i2, by rw [i1, i2, right], ⟨1, rfl⟩, one, ?_⟩
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ r
      exact ⟨x + r * y, by simp⟩
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ r
      exact ⟨x + r * y, by simp⟩
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ r
      exact ⟨x + r * y, by simp⟩
    · rw [total, inter_univ, i1, i2, right]
      intro h
      have m : ((1, 1) : K × K) ∈ {v : K × K | ∃ z, v = (z, z)} := ⟨1, rfl⟩
      rw [h] at m
      exact one m
  · intro V _ _ U W X hU hW hX
    have le : sum (U ∩ W) (U ∩ X) ⊆ U ∩ sum W X := by
      rintro _ ⟨w, hw, x, hx, rfl⟩
      exact ⟨hU.2.1 w hw.1 x hx.1, w, hw.2, x, hx.2, rfl⟩
    refine ⟨le, fun h => Subset.antisymm ?_ le⟩
    rintro _ ⟨hu, w, hw, x, hx, rfl⟩
    have xU : x ∈ U := by simpa using hU.sub hu (h hw)
    exact ⟨w, ⟨h hw, hw⟩, x, ⟨xU, hx⟩, rfl⟩

/-! ### Three columns -/

/-- The span of two vectors consists of the vectors `xa + zb`. -/
lemma span_pair (a b : V) : span K {a, b} = {v | ∃ x z : K, v = x • a + z • b} := by
  have sub : IsSubspace K {v | ∃ x z : K, v = x • a + z • b} := by
    refine subspace_test ⟨0, 0, 0, by simp⟩ ?_
    rintro _ ⟨x, z, rfl⟩ _ ⟨x', z', rfl⟩ r
    exact ⟨x + r * x', z + r * z', by module⟩
  refine (span_subset sub ?_).antisymm ?_
  · rintro v (rfl | rfl)
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
  · rintro _ ⟨x, z, rfl⟩
    have s := span_isSubspace (K := K) {a, b}
    exact s.2.1 _ (s.2.2 x _ (subset_span _ (by simp))) _ (s.2.2 z _ (subset_span _ (by simp)))

/-- The case `1 + 1 = 0`: `c = a + b` reaches nothing new, and the span is described in two ways. -/
lemma columns_char_two {F : Type*} [Field F] {a b c : Fin 3 → F} (ha : a = ![1, 1, 0])
    (hb : b = ![0, 1, 1]) (hc : c = ![1, 0, 1]) (two : (1 + 1 : F) = 0) :
    a + b = c ∧ span F {a, b, c} = span F {a, b} ∧
    (∀ x z : F, x • a + z • b = ![x, x + z, z]) ∧
    span F {a, b} = {v | ∃ x z : F, v = ![x, x + z, z]} ∧
    span F {a, b} = {v | v 0 + v 1 + v 2 = 0} := by
  have e : a + b = c := by
    subst ha hb hc
    ext i; fin_cases i <;> simp [two]
  have comb : ∀ x z : F, x • a + z • b = ![x, x + z, z] := by
    intro x z
    subst ha hb
    ext i; fin_cases i <;> simp
  have sp : span F {a, b} = {v | ∃ x z : F, v = ![x, x + z, z]} := by
    rw [span_pair]; simp only [comb]
  refine ⟨e, ?_, comb, sp, ?_⟩
  · -- `c` reaches nothing new
    have cm : c ∈ span F {a, b} := by
      rw [span_pair]; exact ⟨1, 1, by simp [e]⟩
    have : ({a, b, c} : Set (Fin 3 → F)) = {a, b} ∪ {c} := by
      ext; simp only [mem_union, mem_insert_iff, mem_singleton_iff, or_assoc]
    rw [this, span_insert cm]
  · rw [sp]
    ext v
    constructor
    · rintro ⟨x, z, rfl⟩
      change x + (x + z) + z = 0
      linear_combination (x + z) * two
    · intro h
      change v 0 + v 1 + v 2 = 0 at h
      refine ⟨v 0, v 2, ?_⟩
      ext i; fin_cases i
      · rfl
      · change v 1 = v 0 + v 2
        linear_combination h - (v 0 + v 2) * two
      · rfl

/-- Certifies `lin.spaces.eg-three-columns`, for `a = (1,1,0)`, `b = (0,1,1)`, `c = (1,0,1)`. -/
theorem three_columns (K : Type*) [Field K] (a b c : Fin 3 → K)
    (ha : a = ![1, 1, 0]) (hb : b = ![0, 1, 1]) (hc : c = ![1, 0, 1]) :
    ((1 + 1 : K) ≠ 0 →
      (∀ h : K, h * (1 + 1) = 1 → h • (a + c - b) = ![1, 0, 0] ∧ h • (a + b - c) = ![0, 1, 0] ∧
        h • (b + c - a) = ![0, 0, 1]) ∧
      span K {a, b, c} = univ) ∧
    ((1 + 1 : K) = 0 →
      a + b = c ∧ span K {a, b, c} = span K {a, b} ∧
      (∀ x z : K, x • a + z • b = ![x, x + z, z]) ∧
      span K {a, b} = {v | ∃ x z : K, v = ![x, x + z, z]} ∧
      span K {a, b} = {v | v 0 + v 1 + v 2 = 0}) ∧
    (span (ZMod 2) {![1, 1, 0], ![0, 1, 1], ![1, 0, 1]} : Set (Fin 3 → ZMod 2)).ncard = 4 ∧
    Nat.card (Fin 3 → ZMod 2) = 8 := by
  refine ⟨fun two => ?_, columns_char_two ha hb hc, ?_, by simp⟩
  · have units : ∀ h : K, h * (1 + 1) = 1 → h • (a + c - b) = ![1, 0, 0] ∧
        h • (a + b - c) = ![0, 1, 0] ∧ h • (b + c - a) = ![0, 0, 1] := by
      intro h hh
      subst ha hb hc
      refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [hh]
    refine ⟨units, eq_univ_of_forall fun v => ?_⟩
    obtain ⟨e1, e2, e3⟩ := units _ (inv_mul_cancel₀ two)
    have s := span_isSubspace (K := K) {a, b, c}
    have ma : a ∈ span K {a, b, c} := subset_span _ (by simp)
    have mb : b ∈ span K {a, b, c} := subset_span _ (by simp)
    have mc : c ∈ span K {a, b, c} := subset_span _ (by simp)
    have m1 := e1 ▸ s.2.2 (1 + 1)⁻¹ _ (s.sub (s.2.1 _ ma _ mc) mb)
    have m2 := e2 ▸ s.2.2 (1 + 1)⁻¹ _ (s.sub (s.2.1 _ ma _ mb) mc)
    have m3 := e3 ▸ s.2.2 (1 + 1)⁻¹ _ (s.sub (s.2.1 _ mb _ mc) ma)
    have : v = v 0 • ![1, 0, 0] + v 1 • ![0, 1, 0] + v 2 • ![0, 0, 1] := by
      ext i; fin_cases i <;> simp
    rw [this]
    exact s.2.1 _ (s.2.1 _ (s.2.2 _ _ m1) _ (s.2.2 _ _ m2)) _ (s.2.2 _ _ m3)
  · obtain ⟨-, h1, -, -, h2⟩ := columns_char_two (F := ZMod 2) rfl rfl rfl (by decide)
    rw [h1, h2, ncard_eq_toFinset_card']
    decide

/-! ### Even and odd functions -/

/-- The even functions `f : X → K` for the map `τ`. -/
def even (K : Type*) {X : Type*} (τ : X → X) : Set (X → K) := {f | ∀ x, f (τ x) = f x}

/-- The odd functions `f : X → K` for the map `τ`. -/
def odd (K : Type*) [Field K] {X : Type*} (τ : X → X) : Set (X → K) := {f | ∀ x, f (τ x) = -f x}

section EvenOdd
variable {X : Type*} {τ : X → X}

/-- Step 1. -/
lemma even_isSubspace (τ : X → X) : IsSubspace K (even K τ) :=
  subspace_test ⟨0, fun _ => rfl⟩ fun f hf g hg r x => by
    simp only [Pi.add_apply, Pi.smul_apply, hf x, hg x]

/-- Step 1. -/
lemma odd_isSubspace (τ : X → X) : IsSubspace K (odd K τ) :=
  subspace_test ⟨0, fun _ => by simp⟩ fun f hf g hg r x => by
    simp only [Pi.add_apply, Pi.smul_apply, hf x, hg x, smul_eq_mul]; ring

/-- Step 2: if `1 + 1 ≠ 0`, only zero is even and odd. -/
lemma even_inter_odd (two : (1 + 1 : K) ≠ 0) : even K τ ∩ odd K τ = {0} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨(even_isSubspace τ).1, (odd_isSubspace τ).1⟩)
  rintro f ⟨he, ho⟩
  funext x
  have e : f x = -f x := (he x).symm.trans (ho x)
  have : (1 + 1) * f x = 0 := by linear_combination e
  exact (mul_eq_zero.mp this).resolve_left two

/-- Step 3: half the sum and half the difference with the mirror image. -/
lemma parts (hτ : ∀ x, τ (τ x) = x) (two : (1 + 1 : K) ≠ 0) (f : X → K) :
    (fun x => (f x + f (τ x)) / (1 + 1)) ∈ even K τ ∧ (fun x => (f x - f (τ x)) / (1 + 1)) ∈ odd K τ ∧
    f = (fun x => (f x + f (τ x)) / (1 + 1)) + fun x => (f x - f (τ x)) / (1 + 1) := by
  refine ⟨fun x => ?_, fun x => ?_, ?_⟩
  · simp only [hτ x]; ring
  · simp only [hτ x]; ring
  · funext x
    simp only [Pi.add_apply]
    field_simp
    ring

/-- Step 3: the sum is direct, so the two parts are the only ones, by the theorem on sums. -/
lemma parts_unique (hτ : ∀ x, τ (τ x) = x) (two : (1 + 1 : K) ≠ 0) (f : X → K) {g h : X → K}
    (hg : g ∈ even K τ) (hh : h ∈ odd K τ) : f = g + h ↔
      g = (fun x => (f x + f (τ x)) / (1 + 1)) ∧ h = fun x => (f x - f (τ x)) / (1 + 1) := by
  obtain ⟨p1, p2, p3⟩ := parts hτ two f
  constructor
  · intro e
    have direct := (sum_subspaces (even_isSubspace (K := K) τ) (odd_isSubspace τ)).2
    have unique := (direct.out 1 3 rfl rfl).mp (even_inter_odd two)
    exact unique g hg _ p1 h hh _ p2 (e.symm.trans p3)
  · rintro ⟨rfl, rfl⟩
    exact p3

/-- Certifies `x.lin.spaces.even-odd.solution`: parts (a), (b), the example of (b), and (c). -/
theorem even_odd :
    (∀ (K : Type*) [Field K] (X : Type*) (τ : X → X), (∀ x, τ (τ x) = x) →
      (IsSubspace K (even K τ) ∧ IsSubspace K (odd K τ)) ∧
      ((1 + 1 : K) ≠ 0 →
        sum (even K τ) (odd K τ) = univ ∧ even K τ ∩ odd K τ = {0} ∧
        ∀ f : X → K, ∀ g ∈ even K τ, ∀ h ∈ odd K τ, f = g + h ↔
          g = (fun x => (f x + f (τ x)) / (1 + 1)) ∧ h = fun x => (f x - f (τ x)) / (1 + 1)) ∧
      ((1 + 1 : K) = 0 →
        even K τ = odd K τ ∧ sum (even K τ) (odd K τ) = even K τ ∧
        (∀ f : X → K, (∃ x, f x ≠ f (τ x)) → f ∉ sum (even K τ) (odd K τ)) ∧
        (τ ≠ id → sum (even K τ) (odd K τ) ≠ univ))) ∧
    ∀ τ : {x : ℚ // x ≠ 1 ∧ x ≠ -1} → {x : ℚ // x ≠ 1 ∧ x ≠ -1}, (∀ x, (τ x : ℚ) = -x) →
      ∀ g ∈ even ℚ τ, ∀ h ∈ odd ℚ τ, (fun x : {x : ℚ // x ≠ 1 ∧ x ≠ -1} => 1 / (1 - (x : ℚ))) = g + h ↔
        g = (fun x : {x : ℚ // x ≠ 1 ∧ x ≠ -1} => 1 / (1 - (x : ℚ) ^ 2)) ∧
        h = fun x : {x : ℚ // x ≠ 1 ∧ x ≠ -1} => (x : ℚ) / (1 - (x : ℚ) ^ 2) := by
  constructor
  · intro K _ X τ hτ
    refine ⟨⟨even_isSubspace τ, odd_isSubspace τ⟩, fun two => ⟨?_, even_inter_odd two,
      fun f g hg h hh => parts_unique hτ two f hg hh⟩,
      fun two => ?_⟩
    · obtain p := parts (K := K) hτ two
      exact eq_univ_of_forall fun f => ⟨_, (p f).1, _, (p f).2.1, (p f).2.2⟩
    · -- Step 4
      have neg : ∀ a : K, -a = a := fun a => by linear_combination -a * two
      have eo : even K τ = odd K τ := by simp only [even, odd, neg]
      have se : sum (even K τ) (odd K τ) = even K τ := by
        rw [← eo]
        refine Subset.antisymm ?_ fun f hf => ⟨f, hf, 0, (even_isSubspace τ).1, (add_zero f).symm⟩
        rintro _ ⟨f, hf, g, hg, rfl⟩
        exact (even_isSubspace (K := K) τ).2.1 f hf g hg
      have out : ∀ f : X → K, (∃ x, f x ≠ f (τ x)) → f ∉ sum (even K τ) (odd K τ) := by
        rintro f ⟨x, hx⟩ hf
        rw [se] at hf
        exact hx (hf x).symm
      refine ⟨eo, se, out, fun ht h => ?_⟩
      obtain ⟨x₀, hx⟩ := Function.ne_iff.mp ht
      classical
      refine out (fun x => if x = x₀ then 1 else 0) ⟨x₀, ?_⟩ (h ▸ mem_univ _)
      have hx' : τ x₀ ≠ x₀ := hx
      simp [hx']
  · intro τ hτ g hg h hh
    have inv : ∀ x, τ (τ x) = x := fun x => Subtype.ext (by rw [hτ, hτ, neg_neg])
    rw [parts_unique inv (by norm_num) _ hg hh]
    have d : ∀ x : {x : ℚ // x ≠ 1 ∧ x ≠ -1}, 1 - (x : ℚ) ≠ 0 ∧ 1 + (x : ℚ) ≠ 0 ∧ 1 - (x : ℚ) ^ 2 ≠ 0 := by
      intro x
      have h1 : 1 - (x : ℚ) ≠ 0 := sub_ne_zero.mpr x.2.1.symm
      have h2 : 1 + (x : ℚ) ≠ 0 := fun e => x.2.2 (by linear_combination e)
      refine ⟨h1, h2, ?_⟩
      have : 1 - (x : ℚ) ^ 2 = (1 - x) * (1 + x) := by ring
      rw [this]; exact mul_ne_zero h1 h2
    have e1 : (fun x : {x : ℚ // x ≠ 1 ∧ x ≠ -1} => (1 / (1 - (x : ℚ)) + 1 / (1 - (τ x : ℚ))) / (1 + 1)) =
        fun x : {x : ℚ // x ≠ 1 ∧ x ≠ -1} => 1 / (1 - (x : ℚ) ^ 2) := by
      funext x
      obtain ⟨h1, h2, h3⟩ := d x
      rw [hτ, sub_neg_eq_add]
      field_simp
      ring
    have e2 : (fun x : {x : ℚ // x ≠ 1 ∧ x ≠ -1} => (1 / (1 - (x : ℚ)) - 1 / (1 - (τ x : ℚ))) / (1 + 1)) =
        fun x : {x : ℚ // x ≠ 1 ∧ x ≠ -1} => (x : ℚ) / (1 - (x : ℚ) ^ 2) := by
      funext x
      obtain ⟨h1, h2, h3⟩ := d x
      rw [hτ, sub_neg_eq_add]
      field_simp
      ring
    rw [e1, e2]
end EvenOdd

end Arche.Lessons.First.L1Spaces.Spans
