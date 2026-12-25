import Arche.Lessons.First.G1Between.ClosedHull

set_option autoImplicit false

/-!
A closed convex set in `ℝⁿ` is the intersection of the closed half-spaces that contain it. For the
line `y = 0` and the point `(0, 1)` in the plane this intersection is larger than the convex hull.
-/

open Set Filter Topology

namespace Arche.Lessons.First.G1Between.HalfSpaces

open Arche.Lessons.First.G1Between.Separation (strict_standard affine_plane)
open Arche.Lessons.First.G1Between.ClosedHull (S top hull_eq)

/-- A closed half-space: a set `f ≥ 0` or `f ≤ 0`, where `f` is an affine function that is not
constant (geo.between.sides). -/
def IsHalfSpace {n : ℕ} (H : Set (Fin n → ℝ)) : Prop :=
  ∃ f : (Fin n → ℝ) →ᵃ[ℝ] ℝ, (∃ R S, f R ≠ f S) ∧ (H = {x | 0 ≤ f x} ∨ H = {x | f x ≤ 0})

/-- The intersection of all closed half-spaces that contain `T`. If there are none, this is the whole
space. -/
def outer {n : ℕ} (T : Set (Fin n → ℝ)) : Set (Fin n → ℝ) := ⋂₀ {H | IsHalfSpace H ∧ T ⊆ H}

theorem subset_outer {n : ℕ} (T : Set (Fin n → ℝ)) : T ⊆ outer T :=
  subset_sInter fun _ h => h.2

/-- With `-f` in the place of `f`, every closed half-space has the form `f ≥ 0`. -/
theorem IsHalfSpace.exists_nonneg {n : ℕ} {H : Set (Fin n → ℝ)} (h : IsHalfSpace H) :
    ∃ f : (Fin n → ℝ) →ᵃ[ℝ] ℝ, H = {x | 0 ≤ f x} := by
  obtain ⟨f, -, rfl | rfl⟩ := h
  · exact ⟨f, rfl⟩
  · exact ⟨-f, by ext; simp⟩

/-- The function `s x_i + c` with `s ≠ 0` is affine and not constant. -/
theorem coord_function {n : ℕ} (i : Fin n) {s : ℝ} (hs : s ≠ 0) (c : ℝ) :
    ∃ f : (Fin n → ℝ) →ᵃ[ℝ] ℝ, (∃ R S, f R ≠ f S) ∧ ∀ x, f x = s * x i + c := by
  refine ⟨(s • LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).toAffineMap +
    AffineMap.const ℝ _ c, ⟨Pi.single i 1, 0, ?_⟩, fun x => ?_⟩ <;> simp [hs]

/-- Step 1: part (a). -/
theorem outer_eq {n : ℕ} (hn : 1 ≤ n) {C : Set (Fin n → ℝ)} (hC : IsClosed C) (cC : Convex ℝ C) :
    outer C = C := by
  refine Subset.antisymm (fun P hP => ?_) (subset_outer C)
  rcases C.eq_empty_or_nonempty with rfl | nC
  · -- the half-spaces `x_1 ≥ 0` and `x_1 ≤ -1` have no common point
    let i : Fin n := ⟨0, hn⟩
    obtain ⟨f, nf, hf⟩ := coord_function i one_ne_zero 0
    obtain ⟨g, ng, hg⟩ := coord_function i one_ne_zero 1
    have h1 : 0 ≤ f P := hP _ ⟨⟨f, nf, Or.inl rfl⟩, empty_subset _⟩
    have h2 : g P ≤ 0 := hP _ ⟨⟨g, ng, Or.inr rfl⟩, empty_subset _⟩
    rw [hf] at h1
    rw [hg] at h2
    linarith
  · by_contra hPC
    obtain ⟨f, nf, h1, h2⟩ := strict_standard cC (convex_singleton P) nC (singleton_nonempty P)
      (inter_singleton_eq_empty.2 hPC) hC isCompact_singleton
    have h3 : f P ≤ 0 := hP _ ⟨⟨f, nf, Or.inr rfl⟩, fun R hR => (h1 R hR).le⟩
    exact absurd (h2 P rfl) (not_lt.2 h3)

/-- Step 2: `ax + by + c ≥ 0` contains the line `y = 0` exactly when `ax + c ≥ 0` for all `x`, that is,
when `a = 0` and `c ≥ 0`. -/
theorem contains_axis (a b c : ℝ) :
    ((∀ p : Fin 2 → ℝ, p 1 = 0 → 0 ≤ a * p 0 + b * p 1 + c) ↔ ∀ x : ℝ, 0 ≤ a * x + c) ∧
    ((∀ x : ℝ, 0 ≤ a * x + c) ↔ a = 0 ∧ 0 ≤ c) := by
  refine ⟨⟨fun h x => by simpa using h ![x, 0] rfl, fun h p hp => by simpa [hp] using h (p 0)⟩,
    fun h => ?_, ?_⟩
  · refine ⟨?_, by simpa using h 0⟩
    by_contra ha
    have := h ((-c - 1) / a)
    rw [mul_div_cancel₀ _ ha] at this
    linarith
  · rintro ⟨rfl, hc⟩ x
    simpa using hc

/-- Step 2: it contains `(0, 1)` in addition exactly when also `b + c ≥ 0`. -/
theorem contains_S (a b c : ℝ) :
    (∀ p ∈ S, 0 ≤ a * p 0 + b * p 1 + c) ↔ (a = 0 ∧ 0 ≤ c) ∧ 0 ≤ b + c := by
  rw [← (contains_axis a b c).2, ← (contains_axis a b c).1]
  constructor
  · exact fun h => ⟨fun p hp => h p (Or.inl hp), by simpa [top] using h top (Or.inr rfl)⟩
  · rintro ⟨h, h'⟩ p (hp | rfl)
    · exact h p hp
    · simpa [top] using h'

/-- Step 2: the intersection of all closed half-planes that contain `S` is the strip `0 ≤ y ≤ 1`. -/
theorem outer_S : outer S = {p | 0 ≤ p 1 ∧ p 1 ≤ 1} := by
  apply Subset.antisymm
  · intro p hp
    obtain ⟨f, nf, hf⟩ := coord_function (1 : Fin 2) one_ne_zero 0
    obtain ⟨g, ng, hg⟩ := coord_function (1 : Fin 2) (neg_ne_zero.2 one_ne_zero) 1
    have h1 : 0 ≤ f p := hp _ ⟨⟨f, nf, Or.inl rfl⟩, fun q hq => by
      have := (contains_S 0 1 0).2 (by norm_num) q hq
      change 0 ≤ f q
      rw [hf]; linarith⟩
    have h2 : 0 ≤ g p := hp _ ⟨⟨g, ng, Or.inl rfl⟩, fun q hq => by
      have := (contains_S 0 (-1) 1).2 (by norm_num) q hq
      change 0 ≤ g q
      rw [hg]; linarith⟩
    rw [hf] at h1
    rw [hg] at h2
    exact ⟨by linarith, by linarith⟩
  · rintro p ⟨h0, h1⟩ H ⟨hH, hS⟩
    obtain ⟨f, rfl⟩ := hH.exists_nonneg
    obtain ⟨a, b, c, h⟩ := affine_plane f
    obtain ⟨⟨rfl, hc⟩, hbc⟩ := (contains_S a b c).1 fun q hq => h q ▸ hS hq
    change 0 ≤ f p
    have e : f p = (1 - p 1) * c + p 1 * (b + c) := by rw [h]; ring
    rw [e]
    exact add_nonneg (mul_nonneg (by linarith) hc) (mul_nonneg h0 hbc)

/-- Step 3: the strip and the hull differ in the points `(x, 1)` with `x ≠ 0`. -/
theorem difference : outer S \ convexHull ℝ S = {p | p 1 = 1 ∧ p 0 ≠ 0} := by
  rw [outer_S, hull_eq]
  ext p
  have ht : p = top ↔ p 0 = 0 ∧ p 1 = 1 := by simp [funext_iff, Fin.forall_fin_two, top]
  simp only [Set.mem_sdiff, mem_ofPred_eq, mem_union, mem_singleton_iff, not_or, not_and, not_lt, ht]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2, h3⟩
    have := le_antisymm h1 (h2 h0)
    exact ⟨this, fun h => h3 h this⟩
  · rintro ⟨h1, h0⟩
    exact ⟨⟨by linarith, h1.le⟩, fun _ => h1.ge, fun h => absurd h h0⟩

/-- Step 3: each point `(x, 1)` is the limit of the points `(x, 1 - 1/k)` of the hull. -/
theorem limits (x : ℝ) : (∀ k : ℕ, 1 ≤ k → ![x, 1 - 1 / (k : ℝ)] ∈ convexHull ℝ S) ∧
    Tendsto (fun k : ℕ => ![x, 1 - 1 / (k : ℝ)]) atTop (𝓝 ![x, 1]) := by
  refine ⟨fun k hk => ?_, tendsto_pi_nhds.2 fun i => ?_⟩
  · have h : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [hull_eq]
    refine Or.inl ⟨?_, ?_⟩
    · simpa using inv_le_one_of_one_le₀ h
    · simpa using (by linarith : (0 : ℝ) < k)
  · fin_cases i
    · exact tendsto_const_nhds
    · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_nhds_zero_nat

/-- x.geo.between.half-spaces.solution. (a) For `n ≥ 1` a closed convex set in `ℝⁿ` is the intersection
of all closed half-spaces that contain it. (b) For the line `y = 0` with the point `(0, 1)` the
intersection is the strip `0 ≤ y ≤ 1`. The convex hull is smaller: it lacks exactly the points `(x, 1)`
with `x ≠ 0`, and these are limits of points of the hull. -/
theorem half_spaces :
    (∀ n : ℕ, 1 ≤ n → ∀ C : Set (Fin n → ℝ), IsClosed C → Convex ℝ C →
      ⋂₀ {H | IsHalfSpace H ∧ C ⊆ H} = C) ∧
    (⋂₀ {H | IsHalfSpace H ∧ S ⊆ H} = {p | 0 ≤ p 1 ∧ p 1 ≤ 1} ∧
      convexHull ℝ S = {p | 0 ≤ p 1 ∧ p 1 < 1} ∪ {![0, 1]} ∧
      convexHull ℝ S ⊂ ⋂₀ {H | IsHalfSpace H ∧ S ⊆ H} ∧
      ⋂₀ {H | IsHalfSpace H ∧ S ⊆ H} \ convexHull ℝ S = {p | p 1 = 1 ∧ p 0 ≠ 0} ∧
      ∀ x : ℝ, (∀ k : ℕ, 1 ≤ k → ![x, 1 - 1 / (k : ℝ)] ∈ convexHull ℝ S) ∧
        Tendsto (fun k : ℕ => ![x, 1 - 1 / (k : ℝ)]) atTop (𝓝 ![x, 1])) := by
  refine ⟨fun n hn C hC cC => outer_eq hn hC cC, outer_S, hull_eq, ?_, difference, limits⟩
  change convexHull ℝ S ⊂ outer S
  refine ⟨?_, fun h => ?_⟩
  · rw [outer_S, hull_eq]
    rintro p (h | rfl)
    · exact ⟨h.1, h.2.le⟩
    · simp [top]
  · have : (![1, 1] : Fin 2 → ℝ) ∈ outer S \ convexHull ℝ S := by rw [difference]; simp
    exact this.2 (h this.1)

end Arche.Lessons.First.G1Between.HalfSpaces
