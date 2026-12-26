import Arche.Lessons.Polytopes.TwoDescriptions

/-! The cross-polytope: few corners and very many walls. The space is `Fin d → ℝ`. -/

open Set
namespace Arche.Lessons.Next.N10Walls.Cross
open Polytopes.Shared

variable {d : ℕ}

/-- The sign `1` or `-1`. -/
def sgn (s : Bool) : ℝ := if s then 1 else -1

lemma sgn_sq (s : Bool) : sgn s * sgn s = 1 := by cases s <;> simp [sgn]

lemma abs_sgn (s : Bool) : |sgn s| = 1 := by cases s <;> simp [sgn]

/-- The point `e_i` or `-e_i`. -/
def corner (p : Fin d × Bool) : Fin d → ℝ := Pi.single p.1 (sgn p.2)

/-- The convex hull of the points `±e_i`. -/
def cross (d : ℕ) : Set (Fin d → ℝ) := convexHull ℝ (range corner)

/-- The linear function `x ↦ ε₁x₁ + ⋯ + ε_dx_d`. -/
def form (ε : Fin d → Bool) : (Fin d → ℝ) →ₗ[ℝ] ℝ := ∑ i, sgn (ε i) • LinearMap.proj i

lemma form_apply (ε : Fin d → Bool) (x : Fin d → ℝ) : form ε x = ∑ i, sgn (ε i) * x i := by
  simp [form]

lemma cross_polytope (d : ℕ) : IsPolytope (cross d) := ⟨_, finite_range corner, rfl⟩

lemma corner_mem (p : Fin d × Bool) : corner p ∈ cross d :=
  subset_convexHull ℝ _ (mem_range_self p)

lemma sum_corner (p : Fin d × Bool) : ∑ i, |corner p i| = 1 := by
  rw [Finset.sum_eq_single p.1]
  · simp [corner, abs_sgn]
  · intro i _ ne
    simp [corner, ne]
  · simp

/-- The sign of a number. -/
noncomputable def sg (t : ℝ) : Bool := decide (0 ≤ t)

lemma sg_mul (t : ℝ) : sgn (sg t) * t = |t| := by
  by_cases h : 0 ≤ t
  · simp [sg, sgn, h, abs_of_nonneg h]
  · simp [sg, sgn, h, abs_of_neg (not_le.mp h)]

lemma sg_abs (t : ℝ) : |t| * sgn (sg t) = t := by
  rw [← sg_mul, mul_right_comm, sgn_sq, one_mul]

/-- Step 1, first half. The points `±e_i` lie in the convex set `∑ |x_i| ≤ 1`, and a point `x` of
this set is the mean of the points `±e_i` with the weights `|x_i|` and twice `r/2`. -/
lemma cross_eq_sum (hd : 1 ≤ d) : cross d = {x | ∑ i, |x i| ≤ 1} := by
  apply Subset.antisymm
  · refine convexHull_min (range_subset_iff.mpr fun p => (sum_corner p).le) ?_
    intro x hx y hy s t hs ht one
    change ∑ i, |s * x i + t * y i| ≤ 1
    calc ∑ i, |s * x i + t * y i| ≤ ∑ i, (s * |x i| + t * |y i|) :=
          Finset.sum_le_sum fun i _ => (abs_add_le _ _).trans
            (by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht])
      _ = s * ∑ i, |x i| + t * ∑ i, |y i| := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ s * 1 + t * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hx hs) (mul_le_mul_of_nonneg_left hy ht)
      _ = 1 := by rw [mul_one, mul_one, one]
  · intro x hx
    have hx : ∑ i, |x i| ≤ 1 := hx
    let o : Fin d := ⟨0, hd⟩
    let r := 1 - ∑ i, |x i|
    let w : Fin d ⊕ Bool → ℝ := Sum.elim (fun i => |x i|) fun _ => r / 2
    let z : Fin d ⊕ Bool → Fin d → ℝ := Sum.elim (fun i => corner (i, sg (x i))) fun s => corner (o, s)
    have h := (convex_convexHull ℝ (range (corner (d := d)))).sum_mem (t := Finset.univ) (w := w)
      (z := z) (by
        rintro (i | s) _
        · exact abs_nonneg _
        · exact div_nonneg (sub_nonneg.mpr hx) two_pos.le) (by
        rw [Fintype.sum_sum_type]
        simp only [w, Sum.elim_inl, Sum.elim_inr, Fintype.sum_bool, r]
        ring) (by
        rintro (i | s) _
        · exact corner_mem _
        · exact corner_mem _)
    have e : ∑ k, w k • z k = x := by
      rw [Fintype.sum_sum_type, Fintype.sum_bool]
      have zero : (r / 2) • corner (o, true) + (r / 2) • corner (o, false) = 0 := by
        ext j
        by_cases hj : j = o
        · subst hj; simp [corner, sgn]
        · simp [corner, hj]
      change ∑ i, |x i| • corner (i, sg (x i)) +
        ((r / 2) • corner (o, true) + (r / 2) • corner (o, false)) = x
      rw [zero, add_zero]
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp [corner, sg_abs]
      · intro i _ ne
        simp [corner, ne.symm]
      · simp
    exact e ▸ h

/-- Step 1, second half. The largest value of `∑ εᵢxᵢ` over all signs is `∑ |xᵢ|`. -/
lemma largest (x : Fin d → ℝ) : IsGreatest (range fun ε : Fin d → Bool => form ε x) (∑ i, |x i|) := by
  refine ⟨⟨fun i => sg (x i), ?_⟩, ?_⟩
  · change form _ x = _
    rw [form_apply]
    exact Finset.sum_congr rfl fun i _ => sg_mul (x i)
  · rintro _ ⟨ε, rfl⟩
    change form ε x ≤ _
    rw [form_apply]
    refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
    rw [abs_mul, abs_sgn, one_mul]

lemma cross_eq_poly (hd : 1 ≤ d) : cross d = poly (form (d := d)) fun _ => 1 := by
  rw [cross_eq_sum hd]
  ext x
  constructor
  · exact fun h ε => ((largest x).2 ⟨ε, rfl⟩).trans h
  · intro h
    obtain ⟨ε, e⟩ := (largest x).1
    exact e.symm.trans_le (h ε)

lemma form_corner (ε : Fin d → Bool) (p : Fin d × Bool) :
    form ε (corner p) = sgn (ε p.1) * sgn p.2 := by
  rw [form_apply, Finset.sum_eq_single p.1]
  · simp [corner]
  · intro i _ ne
    simp [corner, ne]
  · simp

/-- Different signs give different half-spaces. -/
lemma halfspaces_injective :
    Function.Injective fun ε : Fin d → Bool => {x : Fin d → ℝ | form ε x ≤ 1} := by
  intro ε ε' h
  ext1 i
  by_contra ne
  have h : {x : Fin d → ℝ | form ε x ≤ 1} = {x | form ε' x ≤ 1} := h
  have m : (2:ℝ) • corner (i, ε i) ∈ {x : Fin d → ℝ | form ε' x ≤ 1} := by
    change form ε' _ ≤ 1
    rw [map_smul, form_corner, smul_eq_mul]
    cases h1 : ε i <;> cases h2 : ε' i <;> simp_all [sgn] <;> norm_num
  rw [← h] at m
  have m : form ε _ ≤ 1 := m
  rw [map_smul, form_corner, sgn_sq] at m
  norm_num at m

/-- Step 2. A point of `C` with `±x_i = 1` is `±e_i`. -/
lemma eq_corner {x : Fin d → ℝ} (hx : ∑ i, |x i| ≤ 1) {p : Fin d × Bool}
    (h : sgn p.2 * x p.1 = 1) : x = corner p := by
  have hp : x p.1 = sgn p.2 := by
    have := congrArg (sgn p.2 * ·) h
    simpa [← mul_assoc, sgn_sq] using this
  have rest := Finset.add_sum_erase Finset.univ (fun i => |x i|) (Finset.mem_univ p.1)
  simp only [hp, abs_sgn] at rest
  ext j
  by_cases hj : j = p.1
  · subst hj
    simp [corner, hp]
  · have := Finset.single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg _)
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    simp only [corner, Pi.single_apply, hj, ite_false]
    exact abs_nonpos_iff.mp (by linarith)

lemma corner_le {x : Fin d → ℝ} (hx : ∑ i, |x i| ≤ 1) (p : Fin d × Bool) :
    sgn p.2 * x p.1 ≤ 1 := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_sgn, one_mul]
  exact (Finset.single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg _)
    (Finset.mem_univ p.1)).trans hx

/-- Step 2. The vertices are the points `±e_i`. -/
lemma vertices (hd : 1 ≤ d) : (cross d).extremePoints ℝ = range corner := by
  refine Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨p, rfl⟩
  refine mem_extremePoints.mpr ⟨corner_mem p, ?_⟩
  rw [cross_eq_sum hd]
  rintro x hx y hy ⟨s, t, hs, ht, one, h⟩
  have bx := corner_le hx p
  have hby := corner_le hy p
  have k : s * (sgn p.2 * x p.1) + t * (sgn p.2 * y p.1) = 1 := by
    have := congrArg (fun v : Fin d → ℝ => sgn p.2 * v p.1) h
    simp only [corner, Pi.single_eq_same, sgn_sq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  exact ⟨eq_corner hx (by nlinarith), eq_corner hy (by nlinarith)⟩

lemma corner_injective : Function.Injective (corner (d := d)) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  have h1 := congrFun h i
  by_cases ij : i = j
  · subst ij
    cases s <;> cases t <;> simp [corner, sgn] at h1 ⊢ <;> norm_num at h1
  · cases s <;> simp [corner, sgn, ij] at h1

lemma vertices_card (hd : 1 ≤ d) : ((cross d).extremePoints ℝ).ncard = 2 * d := by
  rw [vertices hd, ← image_univ, ncard_image_of_injective _ corner_injective, ncard_univ,
    Nat.card_eq_fintype_card]
  simp [mul_comm]

/-- The vector `ε`. -/
def vec (ε : Fin d → Bool) : Fin d → ℝ := fun i => sgn (ε i)

lemma form_vec (ε : Fin d → Bool) : form ε (vec ε) = d := by
  simp [form_apply, vec, sgn_sq]

lemma vec_sum (ε : Fin d → Bool) : vec ε = ∑ i, corner (i, ε i) := by
  ext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [corner, vec]
  · intro i _ ne
    simp [corner, ne.symm]
  · simp

/-- Step 3. For each choice of signs `ε` some inequality of the list is `b_j ⟨ε, x⟩ ≤ b_j` with
`b_j > 0`: one that the points `(1/d + 1/k) ε` violate for infinitely many `k`. -/
lemma own_wall (hd : 1 ≤ d) {ι : Type*} [Finite ι] {a : ι → (Fin d → ℝ) →ₗ[ℝ] ℝ} {b : ι → ℝ}
    (eq : cross d = poly a b) (ε : Fin d → Bool) :
    ∃ j, 0 < b j ∧ ∀ i, a j (corner (i, ε i)) = b j := by
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  have out (k : ℕ) : ∃ j, b j < ((1:ℝ) / d + 1 / (k + 1)) * a j (vec ε) := by
    by_contra! all
    have m : ((1:ℝ) / d + 1 / (k + 1)) • vec ε ∈ cross d := by
      rw [eq]
      intro j
      rw [map_smul]
      exact all j
    rw [cross_eq_poly hd] at m
    have := m ε
    rw [map_smul, form_vec, smul_eq_mul, add_mul, one_div_mul_cancel d0.ne'] at this
    have : 0 < (1:ℝ) / (k + 1) * d := by positivity
    linarith
  choose j hj using out
  obtain ⟨i₀, inf⟩ := Finite.exists_infinite_fiber j
  have inf : (j ⁻¹' {i₀}).Infinite := infinite_coe_iff.mp inf
  let s := a i₀ (vec ε)
  have ge : b i₀ ≤ 1 / d * s := by
    by_contra! lt
    obtain ⟨n, hn⟩ := exists_nat_gt (|s| / (b i₀ - 1 / d * s))
    obtain ⟨k, hk, nk⟩ := inf.exists_gt n
    have k1 := hj k
    rw [show j k = i₀ from hk] at k1
    have pos := sub_pos.mpr lt
    have nk : (n:ℝ) < k := by exact_mod_cast nk
    have h1 := (div_lt_iff₀ pos).mp (hn.trans nk)
    have k0 : (0:ℝ) < k + 1 := by positivity
    have h2 : b i₀ - 1 / d * s < s / (k + 1) := by
      have : (1 / d + 1 / ((k:ℝ) + 1)) * s = 1 / d * s + s / (k + 1) := by ring
      change b i₀ < (1 / d + 1 / ((k:ℝ) + 1)) * s at k1
      linarith
    have h3 := (lt_div_iff₀ k0).mp h2
    have := le_abs_self s
    linarith
  have le (i) : a i₀ (corner (i, ε i)) ≤ b i₀ := by
    have : corner (i, ε i) ∈ poly a b := eq ▸ corner_mem _
    exact this i₀
  have sum : s = ∑ i, a i₀ (corner (i, ε i)) := by
    change a i₀ (vec ε) = _
    rw [vec_sum, map_sum]
  have bd : ∑ _i : Fin d, b i₀ = d * b i₀ := by simp
  have ge' : d * b i₀ ≤ s := by
    have := mul_le_mul_of_nonneg_left ge d0.le
    rwa [← mul_assoc, mul_one_div_cancel d0.ne', one_mul] at this
  have eqs : ∑ i, a i₀ (corner (i, ε i)) = ∑ _i : Fin d, b i₀ := by
    refine le_antisymm (Finset.sum_le_sum fun i _ => le i) ?_
    rw [bd, ← sum]
    exact ge'
  have each := (Finset.sum_eq_sum_iff_of_le fun i _ => le i).mp eqs
  refine ⟨i₀, ?_, fun i => each i (Finset.mem_univ i)⟩
  -- `⟨a_j, ε⟩ > 0`, because the inequality is violated further out
  obtain ⟨k, hk⟩ := inf.nonempty
  have k1 := hj k
  rw [show j k = i₀ from hk] at k1
  change b i₀ < (1 / d + 1 / ((k:ℝ) + 1)) * s at k1
  have sb : s = d * b i₀ := by rw [sum, eqs, bd]
  have e : (1 / d + 1 / ((k:ℝ) + 1)) * s = b i₀ + d / (k + 1) * b i₀ := by
    rw [sb]
    field_simp
  rw [e] at k1
  exact pos_of_mul_pos_right (by linarith : 0 < d / ((k:ℝ) + 1) * b i₀) (by positivity)

/-- Step 3. The signs can be read off from the inequality, so there are at least `2^d` of them. -/
lemma many_walls (hd : 1 ≤ d) {ι : Type*} [Fintype ι] {a : ι → (Fin d → ℝ) →ₗ[ℝ] ℝ} {b : ι → ℝ}
    (eq : cross d = poly a b) : 2 ^ d ≤ Fintype.card ι := by
  choose j pos val using own_wall hd eq
  have inj : Function.Injective j := by
    intro ε ε' h
    ext1 i
    by_contra ne
    have h1 := val ε i
    have h2 := val ε' i
    rw [← h] at h2
    have neg : corner (i, ε' i) = -corner (i, ε i) := by
      have : sgn (ε' i) = -sgn (ε i) := by
        cases e1 : ε i <;> cases e2 : ε' i <;> simp_all [sgn]
      simp [corner, this, Pi.single_neg]
    rw [neg, map_neg, h1] at h2
    linarith [pos ε]
  simpa using Fintype.card_le_of_injective j inj

/-- geo.walls.cross.proof. The parts (a), (b), (c). In (a) the `2^d` half-spaces are different. In
(c) the half-spaces are given by any finite family of inequalities, and `a j = 0` is allowed. -/
theorem cross_polytope_walls (hd : 1 ≤ d) :
    (convexHull ℝ (range fun p : Fin d × Bool => Pi.single p.1 (if p.2 then (1:ℝ) else -1)) =
        {x : Fin d → ℝ | ∑ i, |x i| ≤ 1} ∧
      {x : Fin d → ℝ | ∑ i, |x i| ≤ 1} =
        ⋂ ε : Fin d → Bool, {x | ∑ i, (if ε i then (1:ℝ) else -1) * x i ≤ 1} ∧
      (range fun ε : Fin d → Bool =>
        {x : Fin d → ℝ | ∑ i, (if ε i then (1:ℝ) else -1) * x i ≤ 1}).ncard = 2 ^ d) ∧
    ((convexHull ℝ (range fun p : Fin d × Bool =>
        (Pi.single p.1 (if p.2 then (1:ℝ) else -1) : Fin d → ℝ))).extremePoints ℝ =
        (range fun p : Fin d × Bool => Pi.single p.1 (if p.2 then (1:ℝ) else -1)) ∧
      (range fun p : Fin d × Bool =>
        (Pi.single p.1 (if p.2 then (1:ℝ) else -1) : Fin d → ℝ)).ncard = 2 * d) ∧
    ∀ (m : ℕ) (a : Fin m → (Fin d → ℝ) →ₗ[ℝ] ℝ) (b : Fin m → ℝ),
      convexHull ℝ (range fun p : Fin d × Bool => Pi.single p.1 (if p.2 then (1:ℝ) else -1)) =
        ⋂ j, {x | a j x ≤ b j} → 2 ^ d ≤ m := by
  have half (ε : Fin d → Bool) :
      {x : Fin d → ℝ | ∑ i, (if ε i then (1:ℝ) else -1) * x i ≤ 1} = {x | form ε x ≤ 1} := by
    ext x
    change _ ↔ form ε x ≤ 1
    rw [form_apply]
    rfl
  refine ⟨⟨cross_eq_sum hd, ?_, ?_⟩, ⟨vertices hd, ?_⟩, fun m a b eq => ?_⟩
  · simp only [half]
    rw [← cross_eq_sum hd, cross_eq_poly hd]
    ext x
    simp [poly]
  · simp only [half]
    rw [← image_univ, ncard_image_of_injective _ halfspaces_injective, ncard_univ,
      Nat.card_eq_fintype_card]
    simp
  · exact (congrArg ncard (vertices hd)).symm.trans (vertices_card hd)
  · have := many_walls hd (a := a) (b := b) (eq.trans (by ext x; simp [poly]))
    simpa using this

end Arche.Lessons.Next.N10Walls.Cross
