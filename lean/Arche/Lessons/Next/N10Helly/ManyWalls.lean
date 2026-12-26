import Arche.Lessons.Convex.Hull

/-! Certificate for `geo.helly.many-walls.proof`: sets without a common point, and affine functions
with the sum `-1`. -/

set_option autoImplicit false

namespace Arche.Lessons.Next.N10Helly.ManyWalls
open Finset Module

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The functions `f i` are a proof that the sets `C i` have no common point. -/
def Walls (C : Fin k → Set E) (f : Fin k → E →ᵃ[ℝ] ℝ) : Prop :=
  (∀ i, ∀ x ∈ C i, 0 ≤ f i x) ∧ ∀ x, ∑ i, f i x = -1

/-- Step 1, in the form of the remark: already the sets with `f i ≠ 0` have no common point. -/
lemma step1 {C : Fin k → Set E} {f : Fin k → E →ᵃ[ℝ] ℝ} (h : Walls C f) :
    ¬ ∃ x, ∀ i, f i ≠ 0 → x ∈ C i := by
  rintro ⟨x, hx⟩
  have : 0 ≤ ∑ i, f i x := sum_nonneg fun i _ => by
    by_cases hi : f i = 0
    · simp [hi]
    · exact h.1 i x (hx i hi)
  linarith [h.2 x]

/-- Step 2. The product of the sets and the diagonal are separated in the space of all lists. -/
lemma step2 {C : Fin k → Set E} (hc : ∀ i, IsCompact (C i)) (cv : ∀ i, Convex ℝ (C i))
    (h : ¬ ∃ x, ∀ i, x ∈ C i) :
    ∃ (l : Fin k → E →L[ℝ] ℝ) (c : ℝ), c < 0 ∧ (∑ i, l i = 0) ∧
      ∀ y : Fin k → E, (∀ i, y i ∈ C i) → 0 < ∑ i, l i (y i) + c := by
  -- the product `P` and the diagonal `D`
  let P : Set (Fin k → E) := Set.univ.pi C
  let D : Submodule ℝ (Fin k → E) := LinearMap.range (LinearMap.pi fun _ => LinearMap.id)
  have diag : ∀ x : E, (fun _ => x) ∈ D := fun x => ⟨x, rfl⟩
  have closed : IsClosed (D : Set (Fin k → E)) := by
    have : (D : Set (Fin k → E)) = {y | ∀ i j, y i = y j} := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩ i j; rfl
      · intro hy
        rcases k.eq_zero_or_pos with rfl | hk
        · exact ⟨0, Subsingleton.elim _ _⟩
        · exact ⟨y ⟨0, hk⟩, funext fun i => hy _ i⟩
    rw [this]
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (continuous_apply i) (continuous_apply j)
  have disj : Disjoint (D : Set (Fin k → E)) P := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ hx
    exact h ⟨x, fun i => hx i trivial⟩
  obtain ⟨g, u, v, hD, huv, hP⟩ := geometric_hahn_banach_closed_compact D.convex closed
    (convex_pi fun i _ => cv i) (isCompact_univ_pi hc) disj
  -- the separating function is `∑ l i (y i) + c`
  let l (i : Fin k) : E →L[ℝ] ℝ := g.comp (ContinuousLinearMap.single ℝ (fun _ => E) i)
  have split (y : Fin k → E) : ∑ i, l i (y i) = g y := by
    simp only [l, ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply]
    rw [← map_sum, univ_sum_single]
  have neg (x : E) : (∑ i, l i) x + -v < 0 := by
    have := hD _ (diag x)
    rw [← split] at this
    rw [_root_.sum_apply]
    linarith
  refine ⟨l, -v, by simpa using neg 0, ?_, fun y hy => ?_⟩
  · -- a linear function that is bounded above is `0`
    ext x
    by_contra hx
    have hx : (∑ i, l i) x ≠ 0 := hx
    have := neg ((v / (∑ i, l i) x) • x)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hx] at this
    linarith
  · have := hP y fun i _ => hy i
    rw [split]
    linarith

/-- Step 3. Subtract the least values and divide by their sum. -/
lemma step3 {C : Fin k → Set E} (hc : ∀ i, IsCompact (C i)) (cv : ∀ i, Convex ℝ (C i))
    (ne : ∀ i, (C i).Nonempty) (h : ¬ ∃ x, ∀ i, x ∈ C i) :
    ∃ f : Fin k → E →ᵃ[ℝ] ℝ, Walls C f := by
  obtain ⟨l, c, hc0, sum, pos⟩ := step2 hc cv h
  choose z hz least using fun i => (hc i).exists_isMinOn (ne i) (l i).continuous.continuousOn
  let m := ∑ i, l i (z i)
  have hm : 0 < m := by linarith [pos z hz]
  refine ⟨fun i => m⁻¹ • ((l i).toLinearMap.toAffineMap - AffineMap.const ℝ E (l i (z i))),
    fun i x hx => ?_, fun x => ?_⟩
  · have : l i (z i) ≤ l i x := least i hx
    simpa using mul_nonneg (inv_pos.2 hm).le (sub_nonneg.2 this)
  · have s : ∑ i, l i x = 0 := by
      rw [← _root_.sum_apply, sum]; rfl
    have : ∑ i, m⁻¹ * (l i x - l i (z i)) = -1 := by
      rw [← mul_sum, sum_sub_distrib, s, zero_sub, mul_neg, inv_mul_cancel₀ hm.ne']
    simpa using this

/-- Step 4. The affine functions form a space of the dimension `n + 1`, so by Carathéodory's theorem
for cones at most `n + 1` of them are needed. -/
lemma step4 [FiniteDimensional ℝ E] {C : Fin k → Set E} {f : Fin k → E →ᵃ[ℝ] ℝ} (h : Walls C f) :
    ∃ g : Fin k → E →ᵃ[ℝ] ℝ, Walls C g ∧ {i | g i ≠ 0}.ncard ≤ finrank ℝ E + 1 := by
  classical
  obtain ⟨I, -, x, hx, eq, ind⟩ := Convex.Hull.cone f univ (fun _ => 1) (fun _ _ => zero_le_one)
  have card : #I ≤ finrank ℝ E + 1 := by
    have := ind.linearIndependent.fintype_card_le_finrank
    rwa [AffineMap.finrank_eq, finrank_self, mul_one, ← Nat.card_eq_fintype_card,
      Nat.card_eq_card_finite_toFinset I.finite_toSet, finite_toSet_toFinset] at this
  refine ⟨fun i => if i ∈ I then x i • f i else 0, ⟨fun i y hy => ?_, fun y => ?_⟩, ?_⟩
  · dsimp only
    split_ifs with hi
    · simpa using mul_nonneg (hx i hi) (h.1 i y hy)
    · simp
  · have value (s : Finset (Fin k)) (a : Fin k → ℝ) :
        (∑ i ∈ s, a i • f i) y = ∑ i ∈ s, a i * f i y := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih => simp [sum_insert hi, ih]
    have e := congrArg (fun g : E →ᵃ[ℝ] ℝ => g y) eq
    simp only [value, one_mul, h.2 y] at e
    have term (i : Fin k) : (if i ∈ I then x i • f i else 0 : E →ᵃ[ℝ] ℝ) y =
        if i ∈ I then x i * f i y else 0 := by split_ifs <;> simp
    simp only [term]
    rw [sum_ite_mem, univ_inter, e]
  · refine le_trans ?_ card
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun i hi => ?_) I.finite_toSet
    by_contra hn
    exact hi (ite_eq_right hn)

/-- `geo.helly.many-walls.proof`. Let `C 1, …, C k` be compact, convex and not empty in `ℝⁿ`. They
have no common point if and only if there are affine functions `f i` with `f i ≥ 0` on `C i` and with
the sum `-1` everywhere. If this holds, one can choose them such that at most `n + 1` are not `0`.
The last part is the remark: then at most `n + 1` of the sets have no common point already. -/
theorem many_walls {n : ℕ} (C : Fin k → Set (EuclideanSpace ℝ (Fin n)))
    (hc : ∀ i, IsCompact (C i)) (cv : ∀ i, Convex ℝ (C i)) (ne : ∀ i, (C i).Nonempty) :
    (⋂ i, C i = ∅ ↔ ∃ f : Fin k → EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ,
      (∀ i, ∀ x ∈ C i, 0 ≤ f i x) ∧ ∀ x, ∑ i, f i x = -1) ∧
    (⋂ i, C i = ∅ → ∃ f : Fin k → EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ,
      ((∀ i, ∀ x ∈ C i, 0 ≤ f i x) ∧ ∀ x, ∑ i, f i x = -1) ∧ {i | f i ≠ 0}.ncard ≤ n + 1) ∧
    (⋂ i, C i = ∅ → ∃ I : Finset (Fin k), #I ≤ n + 1 ∧ ⋂ i ∈ I, C i = ∅) := by
  classical
  have empty : ⋂ i, C i = ∅ ↔ ¬ ∃ x, ∀ i, x ∈ C i := by
    rw [Set.eq_empty_iff_forall_notMem]; simp
  have few (h : ⋂ i, C i = ∅) : ∃ f, Walls C f ∧ {i | f i ≠ 0}.ncard ≤ n + 1 := by
    obtain ⟨f, hf⟩ := step3 hc cv ne (empty.1 h)
    simpa using step4 hf
  refine ⟨⟨fun h => step3 hc cv ne (empty.1 h), fun ⟨f, hf⟩ => empty.2 fun ⟨x, hx⟩ =>
    step1 hf ⟨x, fun i _ => hx i⟩⟩, few, fun h => ?_⟩
  obtain ⟨f, hf, hn⟩ := few h
  refine ⟨univ.filter fun i => f i ≠ 0, ?_, ?_⟩
  · rwa [← Set.ncard_coe_finset, coe_filter_univ]
  · refine Set.eq_empty_iff_forall_notMem.2 fun x hx => step1 hf ⟨x, fun i hi => ?_⟩
    exact Set.mem_iInter₂.1 hx i (mem_filter.2 ⟨mem_univ _, hi⟩)

end Arche.Lessons.Next.N10Helly.ManyWalls
