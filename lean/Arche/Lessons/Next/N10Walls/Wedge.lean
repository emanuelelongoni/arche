import Arche.Lessons.Next.N10Walls.SharedC

/-! x.geo.walls.wedge.solution: a wedge and its shadow, a hexagon. -/

open Set Module
namespace Arche.Lessons.Next.N10Walls.Wedge
open Polytopes Polytopes.Shared SharedC

/-- The wedge. The coordinates are `x`, `y`, `t`. -/
def S : Set (Fin 3 → ℝ) :=
  {z | z 0 ≤ z 2 ∧ -z 0 ≤ z 2 ∧ z 1 ≤ 2 - z 2 ∧ -z 1 ≤ 2 - z 2 ∧ z 2 ≤ 1}

/-- The projection `(x, y, t) ↦ (x, y)`. -/
def shadow : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := LinearMap.funLeft ℝ ℝ Fin.castSucc

/-- The hexagon. -/
def H : Set (Fin 2 → ℝ) := {y | |y 0| ≤ 1 ∧ |y 0| + |y 1| ≤ 2}

/-- The six inequalities `x ≤ 1`, `x + y ≤ 2`, `-x + y ≤ 2`, `-x ≤ 1`, `-x - y ≤ 2`, `x - y ≤ 2`, in
the order of the sides. -/
def A : Fin 6 → Fin 2 → ℤ := ![![1, 0], ![1, 1], ![-1, 1], ![-1, 0], ![-1, -1], ![1, -1]]

def B : Fin 6 → ℤ := ![1, 2, 2, 1, 2, 2]

/-- The corners of the hexagon. The side `i` goes from `w i` to `w (i + 1)`. -/
def w : Fin 6 → Fin 2 → ℤ := ![![1, -1], ![1, 1], ![0, 2], ![-1, 1], ![-1, -1], ![0, -2]]

/-- The corners of the wedge above them. -/
def u : Fin 6 → Fin 3 → ℤ :=
  ![![1, -1, 1], ![1, 1, 1], ![0, 2, 0], ![-1, 1, 1], ![-1, -1, 1], ![0, -2, 0]]

lemma shadow_u (k : Fin 6) : shadow (pt (u k)) = pt (w k) := by
  have : ∀ k j, u k (Fin.castSucc j) = w k j := by decide
  ext j
  exact congrArg (Int.cast : ℤ → ℝ) (this k j)

lemma H_poly : H = poly (fun i => form (A i)) fun i => ((B i : ℤ) : ℝ) := by
  ext y
  simp only [H, poly, mem_ofPred_eq, form_apply, Fin.forall_fin_succ, Fin.sum_univ_two, A, B]
  simp
  constructor
  · rintro ⟨h1, h2⟩
    have := le_abs_self (y 0)
    have := neg_le_abs (y 0)
    have := le_abs_self (y 1)
    have := neg_le_abs (y 1)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    constructor
    · exact abs_le.mpr ⟨by linarith, h1⟩
    · rcases abs_cases (y 0) with ⟨e, _⟩ | ⟨e, _⟩ <;> rcases abs_cases (y 1) with ⟨e', _⟩ | ⟨e', _⟩ <;>
        rw [e, e'] <;> linarith

/-- Step 1. A number `t` between the lower bounds and the upper bounds. -/
lemma above (y : Fin 2 → ℝ) : (∃ t, (![y 0, y 1, t] : Fin 3 → ℝ) ∈ S) ↔ y ∈ H := by
  have cond (t : ℝ) : (![y 0, y 1, t] : Fin 3 → ℝ) ∈ S ↔ |y 0| ≤ t ∧ t ≤ min 1 (2 - |y 1|) := by
    rw [abs_le, le_min_iff, le_sub_comm, abs_le]
    simp only [S, mem_ofPred_eq]
    simp
    constructor
    · rintro ⟨a, b, c, d, e⟩
      refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨⟨a, b⟩, c, d, e⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  simp only [cond]
  constructor
  · rintro ⟨t, l, h⟩
    have := le_min_iff.mp (l.trans h)
    exact ⟨this.1, by linarith [this.2]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨|y 0|, le_rfl, le_min h1 (by linarith)⟩

lemma image_S : shadow '' S = H := by
  ext y
  rw [← above]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z 2, ?_⟩
    convert hz using 1
    ext j
    fin_cases j <;> rfl
  · rintro ⟨t, h⟩
    refine ⟨_, h, ?_⟩
    ext j
    fin_cases j <;> rfl

lemma S_convex : Convex ℝ S := by
  have : S = poly (![form ![1, 0, -1], form ![-1, 0, -1], form ![0, 1, 1], form ![0, -1, 1],
      form ![0, 0, 1]]) ![0, 0, 2, 2, 1] := by
    ext z
    simp only [S, poly, mem_ofPred_eq, Fin.forall_fin_succ]
    simp [form_apply, Fin.sum_univ_three]
    intro _ _
    constructor <;> rintro ⟨a, b, c⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
  rw [this]
  exact convex_poly

/-- Step 2. The section at the height `t` is a rectangle, and its corners are averages of points
with `t = 0` and `t = 1`. So the wedge is the hull of the six points. -/
lemma S_hull : S = convexHull ℝ (range fun k => pt (u k)) := by
  refine Subset.antisymm (fun z hz => ?_) (convexHull_min ?_ S_convex)
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hz
    let C := convexHull ℝ (range fun k => pt (u k))
    have cv : Convex ℝ C := convex_convexHull ℝ _
    have mem (k) : pt (u k) ∈ C := subset_convexHull ℝ _ (mem_range_self k)
    have mean (k l) : (1 - z 2) • pt (u k) + z 2 • pt (u l) ∈ C :=
      cv (mem k) (mem l) (by linarith) (by linarith) (by ring)
    have high : (![0, 2 - z 2, z 2] + z 0 • ![1, 0, 0] : Fin 3 → ℝ) ∈ C := by
      refine between cv (r := z 2) ?_ ?_ (by linarith) h1
      · convert mean 2 1 using 1
        ext j; fin_cases j <;> simp [pt, u]; ring
      · convert mean 2 3 using 1
        ext j; fin_cases j <;> simp [pt, u]; ring
    have low : (![0, z 2 - 2, z 2] + z 0 • ![1, 0, 0] : Fin 3 → ℝ) ∈ C := by
      refine between cv (r := z 2) ?_ ?_ (by linarith) h1
      · convert mean 5 0 using 1
        ext j; fin_cases j <;> simp [pt, u]; ring
      · convert mean 5 4 using 1
        ext j; fin_cases j <;> simp [pt, u]; ring
    have := between cv (z := ![z 0, 0, z 2]) (d := ![0, 1, 0]) (r := 2 - z 2) (y := z 1)
      (by convert high using 1; ext j; fin_cases j <;> simp)
      (by convert low using 1; ext j; fin_cases j <;> simp) (by linarith) h3
    convert this using 1
    ext j; fin_cases j <;> simp
  · rintro _ ⟨k, rfl⟩
    have : ∀ k, u k 0 ≤ u k 2 ∧ -u k 0 ≤ u k 2 ∧ u k 1 ≤ 2 - u k 2 ∧ -u k 1 ≤ 2 - u k 2 ∧
      u k 2 ≤ 1 := by decide
    obtain ⟨h1, h2, h3, h4, h5⟩ := this k
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [pt] <;> exact_mod_cast (by assumption)

/-- A point at which a linear function is largest, and at no other point, is a vertex. -/
lemma extreme_of_top {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E} {v : E} (hv : v ∈ P)
    (c : E →ₗ[ℝ] ℝ) (top : ∀ y ∈ P, c v ≤ c y → y = v) : v ∈ P.extremePoints ℝ := by
  refine mem_extremePoints_iff_left.mpr ⟨hv, ?_⟩
  rintro x hx y hy ⟨s, t, hs, ht, one, e⟩
  by_contra ne
  have lx : c x < c v := lt_of_not_ge fun h => ne (top x hx h)
  have ly : c y ≤ c v := by
    by_contra! h
    exact h.ne (congrArg c (top y hy h.le)).symm
  have : c v = s * c x + t * c y := by rw [← e]; simp
  have ev : c v = s * c v + t * c v := by rw [← add_mul, one, one_mul]
  have h1 := mul_lt_mul_of_pos_left lx hs
  have h2 := mul_le_mul_of_nonneg_left ly ht.le
  linarith

/-- Step 2. `y` is largest only at `(0, 2)`, and `2x + y` only at `(1, 1)`; the other four corners
in the same way. -/
lemma H_corner (k : Fin 6) : pt (w k) ∈ H.extremePoints ℝ := by
  have mem : pt (w k) ∈ H := by
    rw [H_poly]
    intro i
    rw [form_pt, Int.cast_le]
    revert k i
    decide
  refine extreme_of_top mem (form ((![![2, -1], ![2, 1], ![0, 1], ![-2, 1], ![-2, -1], ![0, -1]] :
    Fin 6 → Fin 2 → ℤ) k)) fun y hy le => ?_
  have h (i) := (H_poly ▸ hy : y ∈ poly (fun i => form (A i)) fun i => ((B i : ℤ) : ℝ)) i
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  simp [form_apply, A, B, Fin.sum_univ_two] at h0 h1 h2 h3 h4 h5
  ext j
  fin_cases k <;> fin_cases j <;> simp [form_apply, w, pt, Fin.sum_univ_two] at le ⊢ <;> linarith

lemma H_vertices : H.extremePoints ℝ = range fun k => pt (w k) := by
  refine Subset.antisymm ?_ ?_
  · have : H = convexHull ℝ (range fun k => pt (w k)) := by
      rw [← image_S, S_hull, LinearMap.image_convexHull, ← range_comp]
      simp only [Function.comp_def, shadow_u]
    rw [this]
    exact extremePoints_convexHull_subset
  · rintro _ ⟨k, rfl⟩
    exact H_corner k

/-- Step 2. The point of the wedge over each corner of the hexagon is unique. -/
lemma unique_over (k : Fin 6) {z : Fin 3 → ℝ} (hz : z ∈ S) (e : shadow z = pt (w k)) :
    z = pt (u k) := by
  have e0 : z 0 = w k 0 := congrFun e 0
  have e1 : z 1 = w k 1 := congrFun e 1
  obtain ⟨h1, h2, h3, h4, h5⟩ := hz
  ext j
  fin_cases k <;> fin_cases j <;> simp [w, u, pt] at e0 e1 ⊢ <;> linarith

lemma S_vertices : S.extremePoints ℝ = range fun k => pt (u k) := by
  refine Subset.antisymm ?_ ?_
  · nth_rw 1 [S_hull]
    exact extremePoints_convexHull_subset
  · rintro _ ⟨k, rfl⟩
    have mem : pt (u k) ∈ S := S_hull ▸ subset_convexHull ℝ _ (mem_range_self k)
    refine mem_extremePoints_iff_left.mpr ⟨mem, ?_⟩
    rintro x hx y hy hs
    refine unique_over k hx ?_
    refine (mem_extremePoints_iff_left.mp (H_corner k)).2 _ (image_S ▸ mem_image_of_mem _ hx) _
      (image_S ▸ mem_image_of_mem _ hy) ?_
    rw [← shadow_u]
    obtain ⟨s, t, hs, ht, one, e⟩ := hs
    exact ⟨s, t, hs, ht, one, by rw [← map_smul, ← map_smul, ← map_add, e]⟩

section Sides
variable {ι : Type*} [Finite ι] {a : ι → (Fin 2 → ℝ) →ₗ[ℝ] ℝ} {b : ι → ℝ}

/-- The middle of the side `i`. -/
noncomputable def middle (i : Fin 6) : Fin 2 → ℝ :=
  (1 / 2 : ℝ) • pt (w i) + (1 / 2 : ℝ) • pt (w (i + 1))

lemma form_middle (k i : Fin 6) : form (A k) (middle i) =
    1 / 2 * ((∑ j, A k j * w i j : ℤ) : ℝ) + 1 / 2 * ((∑ j, A k j * w (i + 1) j : ℤ) : ℝ) := by
  rw [middle, map_add, map_smul, map_smul, form_pt, form_pt, smul_eq_mul, smul_eq_mul]

/-- Step 3. At the middle of the side `i` one of the inequalities of any list is an equality, and
its linear function grows in the direction that leaves the hexagon. Its line contains the side. -/
lemma equality (e : H = poly a b) (i : Fin 6) : ∃ j, a j (middle i) = b j ∧
    0 < a j (pt (A i)) ∧ ∀ y ∈ segment ℝ (pt (w i)) (pt (w (i + 1))), a j y = b j := by
  have wH (k) : pt (w k) ∈ poly a b := e ▸ (H_corner k).1
  have mH : middle i ∈ poly a b :=
    convex_poly (wH i) (wH (i + 1)) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨j, hj, pos⟩ : ∃ j ∈ tight a b (middle i), 0 < a j (pt (A i)) := by
    by_contra! no
    obtain ⟨ε, pos, st⟩ := step mH no
    have out := st ε pos.le le_rfl
    rw [← e, H_poly] at out
    have out := out i
    rw [map_add, map_smul, form_middle, form_pt, smul_eq_mul] at out
    have h1 : ∀ i, ∑ j, A i j * w i j = B i ∧ ∑ j, A i j * w (i + 1) j = B i ∧
      1 ≤ ∑ j, A i j * A i j := by decide
    obtain ⟨p, q, r⟩ := h1 i
    rw [p, q] at out
    have r : (1 : ℝ) ≤ ((∑ j, A i j * A i j : ℤ) : ℝ) := by exact_mod_cast r
    nlinarith
  refine ⟨j, hj, pos, ?_⟩
  have hj : a j (middle i) = b j := hj
  have l1 := wH i j
  have l2 := wH (i + 1) j
  have s : 1 / 2 * a j (pt (w i)) + 1 / 2 * a j (pt (w (i + 1))) = b j := by
    rw [← hj, middle, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rintro _ ⟨s, t, hs, ht, one, rfl⟩
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    show a j (pt (w i)) = b j by linarith, show a j (pt (w (i + 1))) = b j by linarith, ← add_mul,
    one, one_mul]

/-- Step 3. One inequality cannot belong to two sides: the point between the middles of two sides is
in the inner part of the hexagon. -/
lemma six_needed (e : H = poly a b) : 6 ≤ Nat.card ι := by
  choose g hg pos _ using equality e
  have inj : Function.Injective g := by
    intro i i' same
    by_contra ne
    let x : Fin 2 → ℝ := (1 / 2 : ℝ) • middle i + (1 / 2 : ℝ) • middle i'
    have inner (k) : form (A k) x < B k := by
      have key : ∀ i i', i ≠ i' → ∀ k, ∑ j, A k j * w i j + ∑ j, A k j * w (i + 1) j +
          (∑ j, A k j * w i' j + ∑ j, A k j * w (i' + 1) j) < 4 * B k := by decide +kernel
      have := (Int.cast_lt (R := ℝ)).mpr (key i i' ne k)
      rw [Int.cast_add, Int.cast_add, Int.cast_add, Int.cast_mul] at this
      simp only [x]
      rw [map_add, map_smul, map_smul, form_middle, form_middle, smul_eq_mul, smul_eq_mul]
      push_cast at this ⊢
      linarith
    obtain ⟨ε, p, st⟩ := step (a := fun i => form (A i)) (b := fun i => ((B i : ℤ) : ℝ)) (x := x)
      (v := pt (A i)) (fun k => (inner k).le) fun k hk => ((inner k).ne hk).elim
    have hx := st ε p.le le_rfl
    rw [← H_poly, e] at hx
    have hx := hx (g i)
    have val : a (g i) x = b (g i) := by
      simp only [x]
      rw [map_add, map_smul, map_smul, hg i, same, hg i', smul_eq_mul]
      ring
    rw [map_add, map_smul, val, smul_eq_mul] at hx
    have := mul_pos p (pos i)
    linarith
  simpa using Nat.card_le_card_of_injective g inj

end Sides

/-- x.geo.walls.wedge.solution. (a) The points with a `t` form the hexagon, which is given by six
inequalities without `t`. (b) The vertices of the wedge and of the hexagon. (c) Six inequalities are
enough, and each list of linear inequalities for the hexagon has at least six members. -/
theorem wedge :
    ((∀ y : Fin 2 → ℝ, (∃ t, (![y 0, y 1, t] : Fin 3 → ℝ) ∈ S) ↔
        |y 0| ≤ 1 ∧ |y 0| + |y 1| ≤ 2) ∧ shadow '' S = H ∧
      ∀ y : Fin 2 → ℝ, y ∈ H ↔ (y 0 ≤ 1 ∧ -y 0 ≤ 1) ∧
        y 0 + y 1 ≤ 2 ∧ y 0 - y 1 ≤ 2 ∧ -y 0 + y 1 ≤ 2 ∧ -y 0 - y 1 ≤ 2) ∧
    (S.extremePoints ℝ =
        {![0, 2, 0], ![0, -2, 0], ![1, 1, 1], ![1, -1, 1], ![-1, 1, 1], ![-1, -1, 1]} ∧
      H.extremePoints ℝ = {![0, 2], ![0, -2], ![1, 1], ![1, -1], ![-1, 1], ![-1, -1]}) ∧
    ((∃ (a : Fin 6 → (Fin 2 → ℝ) →ₗ[ℝ] ℝ) (b : Fin 6 → ℝ), H = poly a b) ∧
      ∀ (m : ℕ) (a : Fin m → (Fin 2 → ℝ) →ₗ[ℝ] ℝ) (b : Fin m → ℝ), H = poly a b → 6 ≤ m) := by
  refine ⟨⟨above, image_S, fun y => ?_⟩, ⟨?_, ?_⟩, ⟨⟨_, _, H_poly⟩, fun m a b e => ?_⟩⟩
  · rw [H_poly]
    simp only [poly, mem_ofPred_eq, form_apply, Fin.forall_fin_succ, Fin.sum_univ_two, A, B]
    simp
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rw [S_vertices]
    have p (k) : pt (u k) = (![![1, -1, 1], ![1, 1, 1], ![0, 2, 0], ![-1, 1, 1], ![-1, -1, 1],
        ![0, -2, 0]] : Fin 6 → Fin 3 → ℝ) k := by
      ext j
      fin_cases k <;> fin_cases j <;> simp [pt, u]
    simp only [p]
    ext z
    simp only [mem_range, Fin.exists_fin_succ, mem_insert_iff, mem_singleton_iff]
    simp [eq_comm]
    tauto
  · rw [H_vertices]
    have p (k) : pt (w k) = (![![1, -1], ![1, 1], ![0, 2], ![-1, 1], ![-1, -1],
        ![0, -2]] : Fin 6 → Fin 2 → ℝ) k := by
      ext j
      fin_cases k <;> fin_cases j <;> simp [pt, w]
    simp only [p]
    ext z
    simp only [mem_range, Fin.exists_fin_succ, mem_insert_iff, mem_singleton_iff]
    simp [eq_comm]
    tauto
  · simpa using six_needed e

end Arche.Lessons.Next.N10Walls.Wedge
