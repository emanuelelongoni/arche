import Arche.Lessons.Next.N10Incidence.UnitDistances

/-! A lower bound for the number of different distances, and an upper bound for the grid. -/

noncomputable section
open Finset
open scoped Classical
namespace Arche.Lessons.Next.N10Incidence.DistinctDistances
open Shared

/-- The different distances between two different points of `M`. -/
def distances (M : Finset ℂ) : Finset ℝ := M.offDiag.image fun x => dist x.1 x.2

/-- Step 1, the plane is stretched: a distance `d > 0` becomes `1`. -/
lemma stretch (M : Finset ℂ) {d : ℝ} (hd : 0 < d) :
    ∃ M' : Finset ℂ, #M' = #M ∧ #(apart M' 1) = #(apart M d) := by
  let f : ℂ → ℂ := fun z => z / d
  have d0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have inj : Function.Injective f := fun a b h => by simpa [f, div_left_inj₀ d0] using h
  have dis (a b : ℂ) : dist (f a) (f b) = 1 ↔ dist a b = d := by
    simp only [f, dist_eq_norm, ← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hd, div_eq_iff hd.ne', one_mul]
  refine ⟨M.image f, card_image_of_injective _ inj, ?_⟩
  have : #((M.image f).offDiag.filter fun x => dist x.1 x.2 = 1) =
      #(M.offDiag.filter fun x => dist x.1 x.2 = d) := by
    symm
    refine card_nbij (Prod.map f f) ?_ ((inj.prodMap inj).injOn) ?_
    · rintro ⟨a, b⟩ h
      simp only [coe_filter, mem_offDiag, Set.mem_ofPred_eq, Prod.map_apply, dis] at h ⊢
      exact ⟨⟨mem_image_of_mem _ h.1.1, mem_image_of_mem _ h.1.2.1, inj.ne h.1.2.2⟩, h.2⟩
    · rintro ⟨a, b⟩ h
      simp only [coe_filter, mem_offDiag, Set.mem_ofPred_eq] at h
      obtain ⟨⟨ha, hb, hab⟩, h⟩ := h
      obtain ⟨a, ha', rfl⟩ := mem_image.mp ha
      obtain ⟨b, hb', rfl⟩ := mem_image.mp hb
      refine ⟨(a, b), ?_, rfl⟩
      simp only [coe_filter, mem_offDiag, Set.mem_ofPred_eq]
      exact ⟨⟨ha', hb', fun h => hab (congrArg f h)⟩, (dis a b).mp h⟩
  rw [ordered, ordered] at this
  omega

/-- Step 1. Each distance occurs for at most `9 n^(4/3)` pairs. -/
lemma frequent (fact : DrawingFact) (M : Finset ℂ) (hn : 1 ≤ #M) {d : ℝ} (hd : 0 < d) :
    (#(apart M d) : ℝ) ≤ 9 * (#M : ℝ) ^ ((4 : ℝ) / 3) := by
  obtain ⟨M', h1, h2⟩ := stretch M hd
  have h := UnitDistances.unit_distances fact M' (by omega)
  rw [h1, h2] at h
  have n0 : (1 : ℝ) ≤ #M := by exact_mod_cast hn
  have : (#M : ℝ) ≤ (#M : ℝ) ^ ((4 : ℝ) / 3) := by
    simpa using Real.rpow_le_rpow_of_exponent_le n0 (show (1 : ℝ) ≤ 4 / 3 by norm_num)
  linarith

/-- Step 1. The lower bound. -/
lemma lower (fact : DrawingFact) (M : Finset ℂ) (hn : 2 ≤ #M) :
    (#M : ℝ) ^ ((2 : ℝ) / 3) / 36 ≤ #(distances M) := by
  have n0 : (2 : ℝ) ≤ #M := by exact_mod_cast hn
  -- all pairs, sorted by their distance
  have all : (#M : ℝ) * (#M - 1) = ∑ d ∈ distances M, 2 * (#(apart M d) : ℝ) := by
    have h := card_eq_sum_card_image (fun x : ℂ × ℂ => dist x.1 x.2) M.offDiag
    simp only [ordered, offDiag_card] at h
    have h' : ((#M * #M - #M : ℕ) : ℝ) = (#M : ℝ) * (#M - 1) := by
      rw [Nat.cast_sub (Nat.le_mul_self _)]; push_cast; ring
    rw [← h', h, distances]; push_cast; rfl
  have le : ∑ d ∈ distances M, 2 * (#(apart M d) : ℝ) ≤
      #(distances M) * (2 * (9 * (#M : ℝ) ^ ((4 : ℝ) / 3))) := by
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun d hd => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
    have := frequent fact M (by omega) (dist_pos.mpr (mem_offDiag.mp hx).2.2)
    linarith
  -- `n (n - 1) / 2 ≥ n² / 4`
  have quarter : (#M : ℝ) ^ 2 / 2 ≤ (#M : ℝ) * (#M - 1) := by nlinarith
  have pow : (#M : ℝ) ^ 2 = (#M : ℝ) ^ ((2 : ℝ) / 3) * (#M : ℝ) ^ ((4 : ℝ) / 3) := by
    rw [← Real.rpow_add (by linarith), ← Real.rpow_natCast]; norm_num
  have pos : 0 < (#M : ℝ) ^ ((4 : ℝ) / 3) := by positivity
  rw [div_le_iff₀ (by norm_num)]
  refine le_of_mul_le_mul_right ?_ pos
  rw [← pow]
  linarith

/-- A square grid with `k²` points: `c` is a corner, and `s` and `i s` are the two steps. -/
def grid (c s : ℂ) (k : ℕ) : Finset ℂ :=
  (range k ×ˢ range k).image fun x => c + s * (x.1 + x.2 * Complex.I)

lemma card_grid (c : ℂ) {s : ℂ} (hs : s ≠ 0) (k : ℕ) : #(grid c s k) = k ^ 2 := by
  rw [grid, card_image_of_injective, card_product, card_range, pow_two]
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have h := mul_left_cancel₀ hs (add_left_cancel h)
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp at h1 h2
  exact Prod.ext h1 h2

/-- The pairs `(a, b)` with `0 ≤ b ≤ a ≤ k - 1`. -/
def triangle (k : ℕ) : Finset ((_ : ℕ) × ℕ) := (range k).sigma fun a => range (a + 1)

lemma card_triangle (k : ℕ) : #(triangle k) = k * (k + 1) / 2 := by
  rw [triangle, card_sigma]
  simp only [card_range]
  have h := sum_range_succ' (fun a => a) k
  rw [add_zero] at h
  rw [← h, sum_range_id, Nat.add_sub_cancel, mul_comm]

/-- Step 2. The distances of the grid are `|s| √(a² + b²)` with `(a, b) ≠ (0, 0)`. -/
lemma upper (c s : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    #(distances (grid c s k)) ≤ k * (k + 1) / 2 - 1 := by
  have zero : (⟨0, 0⟩ : (_ : ℕ) × ℕ) ∈ triangle k := by simp [triangle]; omega
  rw [← card_triangle, ← card_erase_of_mem zero]
  refine le_trans (card_le_card (t := ((triangle k).erase ⟨0, 0⟩).image fun x =>
    ‖s‖ * √((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2)) fun d hd => ?_) card_image_le
  obtain ⟨⟨z, w⟩, hx, rfl⟩ := mem_image.mp hd
  obtain ⟨hz, hw, hne⟩ := mem_offDiag.mp hx
  obtain ⟨⟨a, b⟩, h1, rfl⟩ := mem_image.mp hz
  obtain ⟨⟨a', b'⟩, h2, rfl⟩ := mem_image.mp hw
  simp only [mem_product, mem_range] at h1 h2
  -- the two differences of the coordinates
  let u := ((a : ℤ) - a').natAbs
  let v := ((b : ℤ) - b').natAbs
  have hu : (u : ℝ) ^ 2 = ((a : ℝ) - a') ^ 2 := by
    have : ((u : ℤ)) ^ 2 = ((a : ℤ) - a') ^ 2 := Int.natAbs_sq _
    exact_mod_cast this
  have hv : (v : ℝ) ^ 2 = ((b : ℝ) - b') ^ 2 := by
    have : ((v : ℤ)) ^ 2 = ((b : ℤ) - b') ^ 2 := Int.natAbs_sq _
    exact_mod_cast this
  have dis : dist (c + s * (a + b * Complex.I)) (c + s * (a' + b' * Complex.I)) =
      ‖s‖ * √((u : ℝ) ^ 2 + (v : ℝ) ^ 2) := by
    rw [dist_eq_norm, show c + s * (a + b * Complex.I) - (c + s * (a' + b' * Complex.I)) =
      s * (((a - a' : ℝ) : ℂ) + ((b - b' : ℝ) : ℂ) * Complex.I) by push_cast; ring, norm_mul,
      Complex.norm_add_mul_I, hu, hv]
  have nz : ¬ (u = 0 ∧ v = 0) := by
    rintro ⟨h, h'⟩
    have e1 : a = a' := by omega
    have e2 : b = b' := by omega
    exact hne (by rw [e1, e2])
  simp only [dis]
  rcases le_total v u with h | h
  · refine mem_image.mpr ⟨⟨u, v⟩, mem_erase.mpr ⟨?_, ?_⟩, rfl⟩
    · intro h; simp only [Sigma.mk.injEq, heq_eq_eq] at h; exact nz h
    · simp only [triangle, mem_sigma, mem_range]; omega
  · refine mem_image.mpr ⟨⟨v, u⟩, mem_erase.mpr ⟨?_, ?_⟩, by simp only [add_comm]⟩
    · intro h; simp only [Sigma.mk.injEq, heq_eq_eq] at h; exact nz h.symm
    · simp only [triangle, mem_sigma, mem_range]; omega

/-- x.geo.incidence.distinct-distances.solution. Under the fact on drawings that
`geo.incidence.unit-distances` assumes, `n ≥ 2` points of the plane have at least `n^(2/3) / 36`
different distances. A square grid with `n = k²` points, `k ≥ 2`, has at most
`k (k + 1) / 2 - 1 < n` different distances; this part does not use the fact. -/
theorem distinct_distances :
    (DrawingFact → ∀ M : Finset ℂ, 2 ≤ #M →
      (#M : ℝ) ^ ((2 : ℝ) / 3) / 36 ≤ #(distances M)) ∧
    ∀ (c s : ℂ) (k : ℕ), s ≠ 0 → 2 ≤ k → #(grid c s k) = k ^ 2 ∧
      #(distances (grid c s k)) ≤ k * (k + 1) / 2 - 1 ∧ k * (k + 1) / 2 - 1 < k ^ 2 := by
  refine ⟨lower, fun c s k hs hk => ⟨card_grid c hs k, upper c s (by omega), ?_⟩⟩
  have : k * (k + 1) ≤ 2 * k ^ 2 := by nlinarith
  have : 0 < k ^ 2 := by positivity
  omega

end Arche.Lessons.Next.N10Incidence.DistinctDistances
