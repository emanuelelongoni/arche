import Mathlib.Analysis.Convex.Hull
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Convex sets as an intersection-closed family, and the convex hull by convex combinations
-/

namespace Arche.Lessons.GroupProofs.Order.ConvexPlaneSets

universe u

section Definitions

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- `K` contains the segment between any two of its points. -/
def IsConvex (K : Set E) : Prop :=
  ∀ p ∈ K, ∀ q ∈ K, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • p + t • q ∈ K

/-- The convex hull: the intersection of all convex sets that contain `A`. -/
def hull (A : Set E) : Set E := ⋂₀ {K | IsConvex K ∧ A ⊆ K}

/-- The convex combinations `t₁p₁ + ⋯ + tₙpₙ` with `n ≥ 1`, `pᵢ ∈ A`, `tᵢ ≥ 0`, `∑ tᵢ = 1`. -/
def combinations (A : Set E) : Set E :=
  {x | ∃ (n : ℕ) (p : Fin n → E) (t : Fin n → ℝ), 1 ≤ n ∧ (∀ i, p i ∈ A) ∧ (∀ i, 0 ≤ t i) ∧
    ∑ i, t i = 1 ∧ x = ∑ i, t i • p i}

/-- The finitary rules `({p, q}, (1 - t)p + tq)` with `0 ≤ t ≤ 1`. -/
def Rule (F : Set E) (c : E) : Prop :=
  ∃ (p q : E) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧ F = {p, q} ∧ c = (1 - t) • p + t • q

/-- Statement 1: closure under all intersections, and the least convex superset. -/
def IntersectionPart (E : Type u) [AddCommGroup E] [Module ℝ E] : Prop :=
  (∀ 𝒦 : Set (Set E), (∀ K ∈ 𝒦, IsConvex K) → IsConvex (⋂₀ 𝒦)) ∧
  ⋂₀ (∅ : Set (Set E)) = Set.univ ∧
  ∀ A : Set E, IsLeast {K | IsConvex K ∧ A ⊆ K} (hull A)

/-- Statement 3: the hull is the set of convex combinations; the convex sets are the closed sets of
the rules, whose premises are finite; and the hull is an algebraic closure operator. -/
def CombinationPart (E : Type u) [AddCommGroup E] [Module ℝ E] : Prop :=
  (∀ A : Set E, hull A = combinations A) ∧
  hull (∅ : Set E) = ∅ ∧
  (∀ K : Set E, IsConvex K ↔ ∀ F c, Rule F c → F ⊆ K → c ∈ K) ∧
  (∀ (F : Set E) (c : E), Rule F c → F.Finite ∧ F.ncard ≤ 2) ∧
  (∀ A : Set E, A ⊆ hull A) ∧ (∀ A B : Set E, A ⊆ B → hull A ⊆ hull B) ∧
  (∀ A : Set E, hull (hull A) = hull A) ∧
  ∀ A : Set E, hull A = ⋃₀ {S | ∃ F ⊆ A, F.Finite ∧ S = hull F}

end Definitions

section General

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- Each condition mentions two points, so it survives intersection. -/
theorem convex_sInter {𝒦 : Set (Set E)} (h : ∀ K ∈ 𝒦, IsConvex K) : IsConvex (⋂₀ 𝒦) :=
  fun p hp q hq t h0 h1 K hK => h K hK p (hp K hK) q (hq K hK) t h0 h1

theorem hull_least (A : Set E) : IsLeast {K | IsConvex K ∧ A ⊆ K} (hull A) :=
  ⟨⟨convex_sInter fun _ h => h.1, fun _ ha _ h => h.2 ha⟩, fun _ h => Set.sInter_subset_of_mem h⟩

/-- `W` contains `A`: take `n = 1`. -/
theorem subset_combinations (A : Set E) : A ⊆ combinations A := fun a ha =>
  ⟨1, fun _ => a, fun _ => 1, le_rfl, fun _ => ha, fun _ => zero_le_one, by simp, by simp⟩

/-- `W` is convex: put the two lists of points side by side. -/
theorem combinations_convex (A : Set E) : IsConvex (combinations A) := by
  rintro _ ⟨n, p, s, hn, hp, hs, ss, rfl⟩ _ ⟨m, q, u, _, hq, hu, su, rfl⟩ t h0 h1
  refine ⟨n + m, Fin.append p q, Fin.append (fun i => (1 - t) * s i) (fun j => t * u j),
    by omega, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact hp i
    · rw [Fin.append_right]; exact hq j
  · intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact mul_nonneg (by linarith) (hs i)
    · rw [Fin.append_right]; exact mul_nonneg h0 (hu j)
  · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, ← Finset.mul_sum, ss, su]
    ring
  · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Finset.smul_sum, mul_smul]

/-- A convex set that contains `A` contains every convex combination, by induction on the number of
points: split off the last point and divide by the sum of the other coefficients. -/
theorem combination_mem {A K : Set E} (hK : IsConvex K) (sub : A ⊆ K) (n : ℕ) :
    ∀ (p : Fin (n + 1) → E) (t : Fin (n + 1) → ℝ), (∀ i, p i ∈ A) → (∀ i, 0 ≤ t i) →
      ∑ i, t i = 1 → ∑ i, t i • p i ∈ K := by
  induction n with
  | zero =>
    intro p t hp _ st
    have : t 0 = 1 := by simpa using st
    simpa [this] using sub (hp 0)
  | succ n ih =>
    intro p t hp ht st
    rw [Fin.sum_univ_castSucc] at st ⊢
    set last := t (Fin.last (n + 1)) with hlast
    have rest : ∀ i : Fin (n + 1), 0 ≤ t i.castSucc := fun i => ht _
    by_cases one : last = 1
    · have zero : ∑ i : Fin (n + 1), t i.castSucc = 0 := by linarith
      have each : ∀ i : Fin (n + 1), t i.castSucc = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => rest i).mp zero i (Finset.mem_univ i)
      simpa [each, one] using sub (hp (Fin.last (n + 1)))
    · have nonneg : 0 ≤ ∑ i : Fin (n + 1), t i.castSucc := Finset.sum_nonneg fun i _ => rest i
      have ne : 1 - last ≠ 0 := fun h => one (by linarith)
      have pos : 0 < 1 - last := lt_of_le_of_ne (by linarith) ne.symm
      have y := ih (fun i => p i.castSucc) (fun i => t i.castSucc / (1 - last))
        (fun i => hp _) (fun i => div_nonneg (rest i) pos.le)
        (by rw [← Finset.sum_div, div_eq_one_iff_eq ne]; linarith)
      have := hK _ y _ (sub (hp (Fin.last (n + 1)))) last (ht _) (by linarith)
      rw [Finset.smul_sum] at this
      simpa only [smul_smul, mul_div_cancel₀ _ ne] using this

theorem combinations_subset {A K : Set E} (hK : IsConvex K) (sub : A ⊆ K) :
    combinations A ⊆ K := by
  rintro _ ⟨n, p, t, hn, hp, ht, st, rfl⟩
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact combination_mem hK sub n p t hp ht st

theorem hull_eq (A : Set E) : hull A = combinations A :=
  Set.Subset.antisymm ((hull_least A).2 ⟨combinations_convex A, subset_combinations A⟩)
    (combinations_subset (hull_least A).1.1 (hull_least A).1.2)

theorem hull_mono {A B : Set E} (h : A ⊆ B) : hull A ⊆ hull B :=
  (hull_least A).2 ⟨(hull_least B).1.1, h.trans (hull_least B).1.2⟩

theorem intersection_part (E : Type u) [AddCommGroup E] [Module ℝ E] : IntersectionPart E :=
  ⟨fun _ h => convex_sInter h, Set.sInter_empty, hull_least⟩

theorem combination_part (E : Type u) [AddCommGroup E] [Module ℝ E] : CombinationPart E := by
  refine ⟨hull_eq, ?_, fun K => ⟨?_, ?_⟩, ?_, fun A => (hull_least A).1.2, fun _ _ => hull_mono,
    fun A => ?_, fun A => ?_⟩
  · -- the empty set is convex
    exact Set.subset_empty_iff.mp ((hull_least ∅).2 ⟨fun _ h => h.elim, subset_rfl⟩)
  · rintro h _ _ ⟨p, q, t, h0, h1, rfl, rfl⟩ sub
    exact h p (sub (by simp)) q (sub (by simp)) t h0 h1
  · intro h p hp q hq t h0 h1
    refine h {p, q} _ ⟨p, q, t, h0, h1, rfl, rfl⟩ ?_
    rintro x (rfl | rfl)
    exacts [hp, hq]
  · rintro _ _ ⟨p, q, t, _, _, rfl, _⟩
    exact ⟨Set.toFinite _, (Set.ncard_insert_le p {q}).trans (by rw [Set.ncard_singleton])⟩
  · exact Set.Subset.antisymm ((hull_least _).2 ⟨(hull_least A).1.1, subset_rfl⟩)
      (hull_least _).1.2
  · -- a convex combination uses finitely many points of `A`
    apply Set.Subset.antisymm
    · intro x hx
      rw [hull_eq] at hx
      obtain ⟨n, p, t, hn, hp, ht, st, rfl⟩ := hx
      refine ⟨hull (Set.range p), ⟨Set.range p, ?_, Set.finite_range p, rfl⟩, ?_⟩
      · rintro _ ⟨i, rfl⟩; exact hp i
      · rw [hull_eq]
        exact ⟨n, p, t, hn, fun i => ⟨i, rfl⟩, ht, st, rfl⟩
    · rintro x ⟨_, ⟨F, hF, _, rfl⟩, hx⟩
      exact hull_mono hF hx

end General

/-- The two coordinate axes of the plane. -/
def L₁ : Set (ℝ × ℝ) := {v | ∃ x : ℝ, v = (x, 0)}
def L₂ : Set (ℝ × ℝ) := {v | ∃ y : ℝ, v = (0, y)}

/-- Statement 2. The axes are convex; their union contains `(1,0)` and `(0,1)` but not the
midpoint. -/
theorem axes : IsConvex L₁ ∧ IsConvex L₂ ∧ ((1, 0) : ℝ × ℝ) ∈ L₁ ∪ L₂ ∧
    ((0, 1) : ℝ × ℝ) ∈ L₁ ∪ L₂ ∧ ((1 / 2, 1 / 2) : ℝ × ℝ) ∉ L₁ ∪ L₂ ∧
    (1 - 1 / 2 : ℝ) • ((1, 0) : ℝ × ℝ) + (1 / 2 : ℝ) • ((0, 1) : ℝ × ℝ) = (1 / 2, 1 / 2) ∧
    ¬ IsConvex (L₁ ∪ L₂) := by
  have mid : (1 - 1 / 2 : ℝ) • ((1, 0) : ℝ × ℝ) + (1 / 2 : ℝ) • ((0, 1) : ℝ × ℝ) =
      (1 / 2, 1 / 2) := by
    ext <;> norm_num
  have a : ((1, 0) : ℝ × ℝ) ∈ L₁ ∪ L₂ := Or.inl ⟨1, rfl⟩
  have b : ((0, 1) : ℝ × ℝ) ∈ L₁ ∪ L₂ := Or.inr ⟨1, rfl⟩
  have c : ((1 / 2, 1 / 2) : ℝ × ℝ) ∉ L₁ ∪ L₂ := by
    rintro (⟨x, h⟩ | ⟨y, h⟩)
    · have := congrArg Prod.snd h; norm_num at this
    · have := congrArg Prod.fst h; norm_num at this
  refine ⟨?_, ?_, a, b, c, mid, fun h => c ?_⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩ t _ _
    exact ⟨(1 - t) * x + t * x', by ext <;> simp⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩ t _ _
    exact ⟨(1 - t) * x + t * x', by ext <;> simp⟩
  · rw [← mid]
    exact h _ a _ b (1 / 2) (by norm_num) (by norm_num)

/-- The same in `ℝⁿ`, for two different coordinate axes. -/
theorem axes_in_dimension {n : ℕ} {i j : Fin n} (ne : i ≠ j) :
    IsConvex {v : Fin n → ℝ | ∀ k, k ≠ i → v k = 0} ∧
    IsConvex {v : Fin n → ℝ | ∀ k, k ≠ j → v k = 0} ∧
    ¬ IsConvex ({v : Fin n → ℝ | ∀ k, k ≠ i → v k = 0} ∪ {v | ∀ k, k ≠ j → v k = 0}) := by
  have conv : ∀ l : Fin n, IsConvex {v : Fin n → ℝ | ∀ k, k ≠ l → v k = 0} := by
    intro l p hp q hq t _ _ k hk
    simp [hp k hk, hq k hk]
  refine ⟨conv i, conv j, fun h => ?_⟩
  have := h (Pi.single i 1) (Or.inl fun k hk => by simp [hk])
    (Pi.single j 1) (Or.inr fun k hk => by simp [hk]) (1 / 2) (by norm_num) (by norm_num)
  rcases this with h | h
  · have := h j ne.symm
    simp [ne.symm] at this
  · have := h i ne
    simp [ne] at this
    norm_num at this

/-- `grp.order.convex-sets.proof-segments-and-combinations`. Statements 1 and 3 hold in every real
vector space, in particular in the plane and in `ℝⁿ`; statement 2 is about the axes. The hull is
found from above as an intersection and from below as the convex combinations. -/
theorem convex_sets :
    (IntersectionPart (ℝ × ℝ) ∧ CombinationPart (ℝ × ℝ)) ∧
    (IsConvex L₁ ∧ IsConvex L₂ ∧ ((1, 0) : ℝ × ℝ) ∈ L₁ ∪ L₂ ∧
      ((0, 1) : ℝ × ℝ) ∈ L₁ ∪ L₂ ∧ ((1 / 2, 1 / 2) : ℝ × ℝ) ∉ L₁ ∪ L₂ ∧
      (1 - 1 / 2 : ℝ) • ((1, 0) : ℝ × ℝ) + (1 / 2 : ℝ) • ((0, 1) : ℝ × ℝ) = (1 / 2, 1 / 2) ∧
      ¬ IsConvex (L₁ ∪ L₂)) ∧
    (∀ (E : Type u) [AddCommGroup E] [Module ℝ E], IntersectionPart E ∧ CombinationPart E) ∧
    ∀ (n : ℕ) (i j : Fin n), i ≠ j →
      IsConvex {v : Fin n → ℝ | ∀ k, k ≠ i → v k = 0} ∧
      IsConvex {v : Fin n → ℝ | ∀ k, k ≠ j → v k = 0} ∧
      ¬ IsConvex ({v : Fin n → ℝ | ∀ k, k ≠ i → v k = 0} ∪ {v | ∀ k, k ≠ j → v k = 0}) :=
  ⟨⟨intersection_part _, combination_part _⟩, axes,
    fun E _ _ => ⟨intersection_part E, combination_part E⟩, fun _ _ _ ne => axes_in_dimension ne⟩

end Arche.Lessons.GroupProofs.Order.ConvexPlaneSets
