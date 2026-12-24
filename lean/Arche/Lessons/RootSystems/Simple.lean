import Arche.Lessons.RootSystems.Angles

noncomputable section
open scoped RealInnerProductSpace
open Arche.Lessons.RootSystems.Shared
namespace Arche.Lessons.RootSystems.Simple

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Φ : Set E} {v : E} (h : IsRootSystem Φ) (hv : Regular Φ v)

include h in
lemma finite_pos : (pos Φ v).Finite := h.finite.subset pos_subset
include h in
lemma finite_simple : (simple Φ v).Finite := h.finite.subset simple_subset

include h in
/-- Step 1, part (a): every positive root is a sum of simple roots. -/
theorem sum_of_simple {β : E} (hβ : β ∈ pos Φ v) :
    ∃ m : Multiset E, (∀ α ∈ m, α ∈ simple Φ v) ∧ m.sum = β := by
  by_contra hc
  let S := {γ | γ ∈ pos Φ v ∧ ¬ ∃ m : Multiset E, (∀ α ∈ m, α ∈ simple Φ v) ∧ m.sum = γ}
  obtain ⟨γ, ⟨hγ, hno⟩, hmin⟩ := Set.exists_min_image S (fun x => ⟪v, x⟫)
    ((finite_pos h).subset fun _ hx => hx.1) ⟨β, hβ, hc⟩
  -- the smallest exception is not simple, so it is a sum of two positive roots
  have h1 : ∃ β' ∈ pos Φ v, ∃ β'' ∈ pos Φ v, γ = β' + β'' := by
    by_contra h2
    exact hno ⟨{γ}, by simpa using ⟨hγ, h2⟩, by simp⟩
  obtain ⟨β', hβ', β'', hβ'', rfl⟩ := h1
  have h2 : ∀ δ ∈ pos Φ v, ⟪v, δ⟫ < ⟪v, β' + β''⟫ →
      ∃ m : Multiset E, (∀ α ∈ m, α ∈ simple Φ v) ∧ m.sum = δ := by
    intro δ hδ h3
    by_contra h4
    exact absurd (hmin δ ⟨hδ, h4⟩) (not_le.2 h3)
  obtain ⟨m, hm, hs⟩ := h2 β' hβ' (by rw [inner_add_right]; linarith [hβ''.2])
  obtain ⟨m', hm', hs'⟩ := h2 β'' hβ'' (by rw [inner_add_right]; linarith [hβ'.2])
  refine hno ⟨m + m', fun α hα => ?_, by simp [hs, hs']⟩
  rcases Multiset.mem_add.1 hα with h5 | h5
  exacts [hm α h5, hm' α h5]

include h hv in
/-- Step 2, first claim: two simple roots never enclose an acute angle. -/
theorem inner_nonpos {α β : E} (hα : α ∈ simple Φ v) (hβ : β ∈ simple Φ v) (hne : α ≠ β) :
    ⟪α, β⟫ ≤ 0 := by
  by_contra! h1
  have h2 : β ≠ -α := by
    rintro rfl
    have h3 := hα.1.2
    have h4 := hβ.1.2
    rw [inner_neg_right] at h4
    linarith
  have h3 := Angles.sub_mem h (simple_subset hα) (simple_subset hβ) hne.symm h2 h1
  rcases h.pos_or_neg hv h3 with h4 | h4
  · exact hα.2 ⟨α - β, h4, β, hβ.1, by abel⟩
  · exact hβ.2 ⟨-(α - β), h4, α, hα.1, by abel⟩

include h hv in
/-- Step 2, second claim: the simple roots are linearly independent. -/
theorem independent : LinearIndependent ℝ (fun α : simple Φ v => (α : E)) := by
  rw [linearIndependent_iff']
  intro t g hg i hi
  let a := fun j => max (g j) 0
  let b := fun j => max (-g j) 0
  have hab : ∀ j, g j = a j - b j := fun j => by
    simp only [a, b]; rcases le_total (g j) 0 with h1 | h1 <;> simp [h1]
  have hab0 : ∀ j, a j * b j = 0 := fun j => by
    simp only [a, b]; rcases le_total (g j) 0 with h1 | h1 <;> simp [h1]
  have a0 : ∀ j, 0 ≤ a j := fun j => le_max_right _ _
  have b0 : ∀ j, 0 ≤ b j := fun j => le_max_right _ _
  let u := ∑ j ∈ t, a j • (j : E)
  have hu : u = ∑ j ∈ t, b j • (j : E) := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hg]
    exact Finset.sum_congr rfl fun j _ => by rw [hab j, sub_smul]
  have h1 : ⟪u, u⟫ ≤ 0 := by
    nth_rw 2 [hu]
    simp only [u, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_nonpos fun j _ => Finset.sum_nonpos fun k _ => ?_
    by_cases hjk : j = k
    · subst hjk
      rw [← mul_assoc, mul_comm (b j), hab0, zero_mul]
    · have h2 := inner_nonpos h hv k.2 j.2 (fun h2 => hjk (Subtype.ext h2.symm))
      rw [← mul_assoc]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (b0 j) (a0 k)) h2
  have h2 : u = 0 := by
    by_contra h3; exact absurd (inner_self_pos h3) (not_lt.2 h1)
  have key : ∀ c : simple Φ v → ℝ, (∀ j, 0 ≤ c j) → ∑ j ∈ t, c j • (j : E) = 0 → c i = 0 := by
    intro c hc h3
    have h4 : ∑ j ∈ t, c j * ⟪v, (j : E)⟫ = 0 := by
      have := congrArg (fun x => ⟪v, x⟫) h3
      simpa [inner_sum, real_inner_smul_right] using this
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (hc j) j.2.1.2.le)).1 h4 i hi
    exact (mul_eq_zero.1 h5).resolve_right i.2.1.2.ne'
  rw [hab i, key a a0 h2, key b b0 (hu ▸ h2), sub_zero]

include h hv in
lemma span_simple : Submodule.span ℝ (Set.range fun α : simple Φ v => (α : E)) = ⊤ := by
  rw [eq_top_iff, ← h.span, Submodule.span_le, Subtype.range_coe]
  have h1 : ∀ β ∈ pos Φ v, β ∈ Submodule.span ℝ (simple Φ v) := by
    intro β hβ
    obtain ⟨m, hm, rfl⟩ := sum_of_simple h hβ
    exact multiset_sum_mem _ fun α hα => Submodule.subset_span (hm α hα)
  intro β hβ
  rcases h.pos_or_neg hv hβ with h2 | h2
  · exact h1 β h2
  · simpa using Submodule.neg_mem _ (h1 _ h2)

/-- Step 2, part (b): the simple roots as a basis of `E`. -/
def basis : Module.Basis (simple Φ v) ℝ E :=
  Module.Basis.mk (independent h hv) (span_simple h hv).ge

@[simp] lemma basis_apply (α : simple Φ v) : basis h hv α = α := by simp [basis]
lemma repr_self (α : simple Φ v) : (basis h hv).repr (α : E) = Finsupp.single α 1 := by
  rw [← basis_apply h hv α, Module.Basis.repr_self]

/-- The coordinates of a positive root are natural numbers. -/
theorem repr_nat {β : E} (hβ : β ∈ pos Φ v) (i : simple Φ v) :
    ∃ k : ℕ, (basis h hv).repr β i = k := by
  classical
  obtain ⟨m, hm, rfl⟩ := sum_of_simple h hβ
  clear hβ
  induction m using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons a m ih =>
    obtain ⟨k, hk⟩ := ih fun α hα => hm α (Multiset.mem_cons_of_mem hα)
    have h1 := repr_self h hv ⟨a, hm a (Multiset.mem_cons_self a m)⟩
    simp only at h1
    rw [Multiset.sum_cons, map_add, add_apply, hk, h1, Finsupp.single_apply]
    split_ifs
    · exact ⟨k + 1, by push_cast; ring⟩
    · exact ⟨k, by ring⟩

lemma repr_nonneg {β : E} (hβ : β ∈ pos Φ v) (i : simple Φ v) :
    0 ≤ (basis h hv).repr β i := by
  obtain ⟨k, hk⟩ := repr_nat h hv hβ i; rw [hk]; positivity

/-- All coordinates of a root are integers of one sign. -/
theorem repr_sign {β : E} (hβ : β ∈ Φ) :
    (∀ i, ∃ k : ℕ, (basis h hv).repr β i = k) ∨ (∀ i, ∃ k : ℕ, (basis h hv).repr β i = -k) := by
  rcases h.pos_or_neg hv hβ with h1 | h1
  · exact Or.inl (repr_nat h hv h1)
  · right; intro i
    obtain ⟨k, hk⟩ := repr_nat h hv h1 i
    exact ⟨k, by rw [← hk]; simp⟩

/-- A root with one positive coordinate is positive. -/
lemma pos_of_repr {β : E} (hβ : β ∈ Φ) {i : simple Φ v} (h1 : 0 < (basis h hv).repr β i) :
    β ∈ pos Φ v := by
  rcases h.pos_or_neg hv hβ with h2 | h2
  · exact h2
  · have := repr_nonneg h hv h2 i
    simp at this; linarith

lemma sum_repr [Fintype (simple Φ v)] (x : E) :
    ∑ i, (basis h hv).repr x i • (i : E) = x := by
  simpa using (basis h hv).sum_repr x

include h hv in
/-- A positive root has a positive product with some simple root. -/
lemma exists_inner_pos {β : E} (hβ : β ∈ pos Φ v) : ∃ α ∈ simple Φ v, 0 < ⟪β, α⟫ := by
  have := (finite_simple (v := v) h).fintype
  by_contra! hc
  have h1 := inner_self_pos (h.ne_zero hβ.1)
  nth_rw 2 [← sum_repr h hv β] at h1
  rw [inner_sum] at h1
  refine absurd h1 (not_lt.2 (Finset.sum_nonpos fun i _ => ?_))
  rw [real_inner_smul_right]
  exact mul_nonpos_of_nonneg_of_nonpos (repr_nonneg h hv hβ i) (hc i i.2)

/-- A positive root other than the simple root `α` has a positive coordinate elsewhere. -/
lemma exists_other {β : E} (hβ : β ∈ pos Φ v) (α : simple Φ v) (hne : β ≠ α) :
    ∃ i, i ≠ α ∧ 0 < (basis h hv).repr β i := by
  have := (finite_simple (v := v) h).fintype
  by_contra! hc
  have h1 : β = (basis h hv).repr β α • (α : E) := by
    nth_rw 1 [← sum_repr h hv β]
    refine Finset.sum_eq_single α (fun i _ hi => ?_) (by simp)
    rw [le_antisymm (hc i hi) (repr_nonneg h hv hβ i), zero_smul]
  have h2 : (basis h hv).repr β α • (α : E) ∈ Φ := h1 ▸ hβ.1
  rcases h.reduced _ (simple_subset α.2) _ h2 with h3 | h3
  · rw [h3, one_smul] at h1; exact hne h1
  · have := repr_nonneg h hv hβ α
    linarith

lemma repr_sub_smul (β : E) (c : ℝ) {i α : simple Φ v} (hi : i ≠ α) :
    (basis h hv).repr (β - c • (α : E)) i = (basis h hv).repr β i := by
  rw [map_sub, map_smul, repr_self]
  simp [hi.symm]

include h hv in
/-- Step 3, first claim of (c). -/
theorem exists_sub {β : E} (hβ : β ∈ pos Φ v) (hs : β ∉ simple Φ v) :
    ∃ α ∈ simple Φ v, β - α ∈ pos Φ v := by
  obtain ⟨α, hα, h1⟩ := exists_inner_pos h hv hβ
  have hne : β ≠ α := fun h2 => hs (h2 ▸ hα)
  have hne' : α ≠ -β := by
    rintro rfl
    have := hα.1.2; rw [inner_neg_right] at this; linarith [hβ.2]
  have h2 := Angles.sub_mem h hβ.1 (simple_subset hα) hne.symm hne' h1
  obtain ⟨i, hi, h3⟩ := exists_other h hv hβ ⟨α, hα⟩ hne
  refine ⟨α, hα, pos_of_repr h hv h2 (i := i) ?_⟩
  have := repr_sub_smul h hv β 1 hi
  rw [one_smul] at this
  rwa [this]

/-- The sum of the coordinates. -/
def height [Fintype (simple Φ v)] : E →ₗ[ℝ] ℝ where
  toFun x := ∑ i, (basis h hv).repr x i
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum]

lemma height_simple [Fintype (simple Φ v)] {α : E} (hα : α ∈ simple Φ v) :
    height h hv α = 1 := by
  classical
  have := repr_self h hv ⟨α, hα⟩
  simp only at this
  simp [height, this, Finsupp.single_apply]

lemma height_nat [Fintype (simple Φ v)] {β : E} (hβ : β ∈ pos Φ v) :
    ∃ k : ℕ, height h hv β = k := by
  choose f hf using repr_nat h hv hβ
  exact ⟨∑ i, f i, by simp [height, hf]⟩

include h hv in
/-- Induction over the positive roots along the sum of the coordinates. -/
theorem pos_induction {p : E → Prop} (h0 : ∀ α ∈ simple Φ v, p α)
    (h1 : ∀ β ∈ pos Φ v, ∀ α ∈ simple Φ v, β + α ∈ pos Φ v → p β → p (β + α))
    {β : E} (hβ : β ∈ pos Φ v) : p β := by
  have := (finite_simple (v := v) h).fintype
  obtain ⟨k, hk⟩ := height_nat h hv hβ
  induction k generalizing β with
  | zero =>
    by_cases hs : β ∈ simple Φ v
    · exact h0 β hs
    · exfalso
      obtain ⟨α, hα, h2⟩ := exists_sub h hv hβ hs
      obtain ⟨l, hl⟩ := height_nat h hv h2
      rw [map_sub, height_simple h hv hα, hk] at hl
      have : (0 : ℝ) ≤ l := by positivity
      push_cast at hl; linarith
  | succ k ih =>
    by_cases hs : β ∈ simple Φ v
    · exact h0 β hs
    · obtain ⟨α, hα, h2⟩ := exists_sub h hv hβ hs
      have h3 := ih h2 (by rw [map_sub, height_simple h hv hα, hk]; push_cast; ring)
      simpa using h1 _ h2 α hα (by simpa using hβ) h3

include h hv in
/-- Step 3, second claim of (c): adding simple roots one at a time. -/
theorem partial_sums {β : E} (hβ : β ∈ pos Φ v) :
    ∃ l : List E, (∀ α ∈ l, α ∈ simple Φ v) ∧ l.sum = β ∧
      ∀ k, 0 < k → k ≤ l.length → (l.take k).sum ∈ pos Φ v := by
  refine pos_induction h hv (p := fun β => ∃ l : List E, (∀ α ∈ l, α ∈ simple Φ v) ∧
    l.sum = β ∧ ∀ k, 0 < k → k ≤ l.length → (l.take k).sum ∈ pos Φ v) ?_ ?_ hβ
  · intro α hα
    refine ⟨[α], by simpa using hα, by simp, fun k h1 h2 => ?_⟩
    have : k = 1 := by simp at h2; omega
    subst this; simpa using hα.1
  · rintro β hβ α hα h1 ⟨l, h2, h3, h4⟩
    refine ⟨l ++ [α], ?_, by simp [h3], fun k h5 h6 => ?_⟩
    · intro γ hγ
      rcases List.mem_append.1 hγ with h7 | h7
      · exact h2 γ h7
      · rw [List.mem_singleton.1 h7]; exact hα
    · by_cases h7 : k ≤ l.length
      · rw [List.take_append_of_le_length h7]; exact h4 k h5 h7
      · rw [List.take_of_length_le (by simp at h6 ⊢; omega)]
        simpa [h3] using h1

include h hv in
/-- Step 4: a simple reflection keeps every other positive root positive. -/
theorem s_pos {α β : E} (hα : α ∈ simple Φ v) (hβ : β ∈ pos Φ v) (hne : β ≠ α) :
    s α β ∈ pos Φ v ∧ s α β ≠ α := by
  obtain ⟨i, hi, h1⟩ := exists_other h hv hβ ⟨α, hα⟩ hne
  constructor
  · apply pos_of_repr h hv (h.refl_mem α (simple_subset hα) β hβ.1) (i := i)
    rw [s_apply]
    have := repr_sub_smul h hv β (n β α) hi
    simp only at this
    rwa [this]
  · intro h2
    have h3 : β = -α := by
      rw [← s_self (h.ne_zero (simple_subset hα))]
      nth_rw 2 [← h2]; simp
    have := hα.1.2
    have h4 := hβ.2
    rw [h3, inner_neg_right] at h4
    linarith

include h hv in
/-- Step 4, part (d). -/
theorem s_bijOn {α : E} (hα : α ∈ simple Φ v) :
    Set.BijOn (s α) (pos Φ v \ {α}) (pos Φ v \ {α}) := by
  have h1 : Set.MapsTo (s α) (pos Φ v \ {α}) (pos Φ v \ {α}) :=
    fun β hβ => s_pos h hv hα hβ.1 hβ.2
  exact ⟨h1, (s α).injective.injOn, fun β hβ => ⟨s α β, h1 hβ, s_s α β⟩⟩

/-- Certifies grp.root-systems.simple.proof: a regular vector exists, and for each one
the parts (a), (b), (c), (d) hold. -/
theorem simple_roots (h : IsRootSystem Φ) : (∃ v, Regular Φ v) ∧ ∀ v, Regular Φ v →
    (∀ β ∈ pos Φ v, ∃ m : Multiset E, (∀ α ∈ m, α ∈ simple Φ v) ∧ m.sum = β) ∧
    ((∀ α ∈ simple Φ v, ∀ β ∈ simple Φ v, α ≠ β → ⟪α, β⟫ ≤ 0) ∧
      ∃ b : Module.Basis (simple Φ v) ℝ E, (∀ α, b α = α) ∧ ∀ β ∈ Φ,
        (∀ i, ∃ k : ℕ, b.repr β i = k) ∨ (∀ i, ∃ k : ℕ, b.repr β i = -k)) ∧
    ((∀ β ∈ pos Φ v, β ∉ simple Φ v → ∃ α ∈ simple Φ v, β - α ∈ pos Φ v) ∧
      ∀ β ∈ pos Φ v, ∃ l : List E, (∀ α ∈ l, α ∈ simple Φ v) ∧ l.sum = β ∧
        ∀ k, 0 < k → k ≤ l.length → (l.take k).sum ∈ Φ) ∧
    ∀ α ∈ simple Φ v, Set.BijOn (s α) (pos Φ v \ {α}) (pos Φ v \ {α}) := by
  refine ⟨h.exists_regular, fun v hv => ⟨fun β hβ => sum_of_simple h hβ,
    ⟨fun α hα β hβ => inner_nonpos h hv hα hβ,
      basis h hv, basis_apply h hv, fun β hβ => repr_sign h hv hβ⟩,
    ⟨fun β hβ => exists_sub h hv hβ, fun β hβ => ?_⟩, fun α hα => s_bijOn h hv hα⟩⟩
  obtain ⟨l, h1, h2, h3⟩ := partial_sums h hv hβ
  exact ⟨l, h1, h2, fun k h4 h5 => (h3 k h4 h5).1⟩

end Arche.Lessons.RootSystems.Simple
