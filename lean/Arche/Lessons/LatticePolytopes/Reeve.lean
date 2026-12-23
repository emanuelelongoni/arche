import Arche.Lessons.LatticePolytopes.Leading

open Set Polynomial MeasureTheory Module Filter Topology
open scoped Pointwise Nat

noncomputable section
namespace Arche.Lessons.LatticePolytopes.Reeve
open Shared Volume Leading

/-- The vertices of Reeve's tetrahedron. -/
def vert (h : ℕ) : Fin 4 → Fin 3 → ℝ := ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![1, 1, h]]

/-- Reeve's tetrahedron. -/
def T (h : ℕ) : Set (Fin 3 → ℝ) :=
  convexHull ℝ {![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![1, 1, (h : ℝ)]}

lemma T_eq (h : ℕ) : T h = convexHull ℝ (range (vert h)) := by
  rw [T, vert]
  congr 1
  ext x
  simp
  tauto

lemma vert_lat (h : ℕ) (i : Fin 4) : vert h i ∈ lat 3 := by
  intro j
  fin_cases i <;> fin_cases j <;>
    first
    | (refine ⟨0, ?_⟩; simp [vert]; done)
    | (refine ⟨1, ?_⟩; simp [vert]; done)
    | (refine ⟨h, ?_⟩; simp [vert])

lemma lattice (h : ℕ) : IsLatticePolytope (T h) := by
  classical
  refine ⟨Finset.univ.image (vert h), ⟨vert h 0, by simp⟩, fun v hv => ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
    exact vert_lat h i
  · rw [T_eq]; congr 1; ext; simp

/-- The points of the tetrahedron are `(a + c, b + c, c h)`. -/
lemma mem_T (h : ℕ) (x : Fin 3 → ℝ) : x ∈ T h ↔ ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
    a + b + c ≤ 1 ∧ x = ![a + c, b + c, c * h] := by
  rw [T_eq, mem_hull_range]
  constructor
  · rintro ⟨m, h0, h1, rfl⟩
    rw [Fin.sum_univ_four] at h1
    refine ⟨m 1, m 2, m 3, h0 1, h0 2, h0 3, by linarith [h0 0], ?_⟩
    rw [Fin.sum_univ_four]
    ext j; fin_cases j <;> simp [vert]
  · rintro ⟨a, b, c, ha, hb, hc, hs, rfl⟩
    refine ⟨![1 - a - b - c, a, b, c], fun i => ?_, ?_, ?_⟩
    · fin_cases i
      · simpa using (by linarith : 0 ≤ 1 - a - b - c)
      · exact ha
      · exact hb
      · exact hc
    · simp [Fin.sum_univ_four]; ring
    · rw [Fin.sum_univ_four]
      ext j; fin_cases j <;> simp [vert]

/-- Step 1, part (a): the four vertices are the only lattice points. -/
theorem points (h : ℕ) : T h ∩ lat 3 = {![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![1, 1, (h : ℝ)]} := by
  ext x
  constructor
  · rintro ⟨hx, hl⟩
    obtain ⟨a, b, c, ha, hb, hc, hs, rfl⟩ := (mem_T h x).mp hx
    obtain ⟨p, hp⟩ := hl 0
    obtain ⟨q, hq⟩ := hl 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hp hq
    have unit : ∀ {m : ℤ} {r : ℝ}, (m : ℝ) = r → 0 ≤ r → r ≤ 1 → r = 0 ∨ r = 1 := by
      rintro m r rfl h0 h1
      have h0 : 0 ≤ m := by exact_mod_cast h0
      have h1 : m ≤ 1 := by exact_mod_cast h1
      interval_cases m <;> simp
    have p01 := unit hp (by linarith) (by linarith)
    have q01 := unit hq (by linarith) (by linarith)
    simp only [mem_insert_iff, mem_singleton_iff]
    rcases p01 with p0 | p1
    · -- `a = c = 0`
      have a0 : a = 0 := by linarith
      have c0 : c = 0 := by linarith
      rcases q01 with q0 | q1
      · left; rw [p0, q0, c0, zero_mul]
      · right; right; left; rw [p0, q1, c0, zero_mul]
    · rcases q01 with q0 | q1
      · have c0 : c = 0 := by linarith
        right; left; rw [p1, q0, c0, zero_mul]
      · have c1 : c = 1 := by linarith
        right; right; right; rw [p1, q1, c1, one_mul]
  · intro hx
    refine ⟨subset_convexHull ℝ _ hx, ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [vert_lat h 0, vert_lat h 1, vert_lat h 2, vert_lat h 3]

lemma points_card (h : ℕ) : pts (T h) = 4 := by
  have inj : Function.Injective (vert h) := by
    intro i j hij
    have h0 := congrFun hij 0
    have h1 := congrFun hij 1
    fin_cases i <;> fin_cases j <;> simp [vert] at h0 h1 ⊢
  have e : T h ∩ lat 3 = range (vert h) := by
    rw [points]; ext x; simp [vert]; tauto
  rw [pts, e, ← image_univ, ncard_image_of_injective _ inj, ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- The vertices, and so all lattice points, are not in the interior. -/
lemma interior_empty (h : ℕ) (hh : 1 ≤ h) : pts (interior (T h)) = 0 := by
  -- the third coordinate lies between `0` and `h`, and strictly between them in the interior
  have sub : interior (T h) ⊆ {x | 0 < x 2 ∧ x 2 < h} := by
    have h1 : T h ⊆ (fun x : Fin 3 → ℝ => x 2) ⁻¹' Icc 0 (h : ℝ) := by
      intro x hx
      obtain ⟨a, b, c, ha, hb, hc, hs, rfl⟩ := (mem_T h x).mp hx
      have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
      simp only [mem_preimage, Matrix.cons_val, mem_Icc]
      exact ⟨by positivity, mul_le_of_le_one_left hh (by linarith)⟩
    intro x hx
    have h2 := interior_mono h1 hx
    rw [← (isOpenMap_eval (2 : Fin 3)).preimage_interior_eq_interior_preimage (continuous_apply 2),
      interior_Icc] at h2
    exact h2
  rw [pts, show interior (T h) ∩ lat 3 = ∅ from ?_, ncard_empty]
  refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
  have hm : x ∈ T h ∩ lat 3 := ⟨interior_subset hx.1, hx.2⟩
  have hs := sub hx.1
  rw [points] at hm
  simp only [mem_insert_iff, mem_singleton_iff] at hm
  rcases hm with rfl | rfl | rfl | rfl <;> simp at hs

/-! ### The volume -/

/-- The corner of the cube: the tetrahedron with the vertices `0, e₁, e₂, e₃`. -/
def corner : Set (Fin 3 → ℝ) := convexHull ℝ {![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]}

lemma mem_corner (x : Fin 3 → ℝ) : x ∈ corner ↔ (∀ i, 0 ≤ x i) ∧ x 0 + x 1 + x 2 ≤ 1 := by
  have e : corner = convexHull ℝ
      (range (![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℝ)) := by
    rw [corner]; congr 1; ext x; simp; tauto
  rw [e, mem_hull_range]
  constructor
  · rintro ⟨m, h0, h1, rfl⟩
    rw [Fin.sum_univ_four] at h1
    simp only [Fin.sum_univ_four]
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [h0]
    · simp; linarith [h0 0]
  · rintro ⟨h0, h1⟩
    refine ⟨![1 - x 0 - x 1 - x 2, x 0, x 1, x 2], fun i => ?_, ?_, ?_⟩
    · fin_cases i
      · simpa using (by linarith : 0 ≤ 1 - x 0 - x 1 - x 2)
      · exact h0 0
      · exact h0 1
      · exact h0 2
    · simp [Fin.sum_univ_four]; ring
    · rw [Fin.sum_univ_four]
      ext j; fin_cases j <;> simp

/-- The volume of the corner is `1/6`: it is the limit of `binom (t+3) 3 / t³`. -/
lemma corner_volume : volume.real corner = 1 / 6 := by
  classical
  have fin : ({![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]} : Set (Fin 3 → ℝ)).Finite :=
    Set.toFinite _
  have l1 := count_tendsto (fin.isCompact_convexHull ℝ) (frontier_null fin ⟨_, mem_insert _ _⟩)
  have l2 := poly_tendsto (binPoly 3 3) 3 (natDegree_binPoly_le 3 3)
  rw [coeff_binPoly] at l2
  refine (tendsto_nhds_unique l1 (l2.congr fun t => ?_)).trans (by norm_num [Nat.factorial])
  congr 1
  rw [eval_binPoly, show (t : ℚ) + 3 = ((t + 3 : ℕ) : ℚ) by push_cast; ring, bin_nat,
    ← card_tuples (N := 4) (d := 3) Finset.univ (by simp) t, Rat.cast_natCast, Nat.cast_inj]
  -- a lattice point with coordinates `≥ 0` and the sum at most `t`, and the rest of the sum
  let f (m : Fin 4 → ℕ) : Fin 3 → ℝ := ![m 0, m 1, m 2]
  have hf : InjOn f ((Finset.univ : Finset (Fin 4)).piAntidiag t : Set (Fin 4 → ℕ)) := by
    intro a ha b hb hab
    have ha := (Finset.mem_piAntidiag.mp ha).1
    have hb := (Finset.mem_piAntidiag.mp hb).1
    rw [Fin.sum_univ_four] at ha hb
    have h0 : a 0 = b 0 := by simpa [f] using congrFun hab 0
    have h1 : a 1 = b 1 := by simpa [f] using congrFun hab 1
    have h2 : a 2 = b 2 := by simpa [f] using congrFun hab 2
    funext i
    fin_cases i
    exacts [h0, h1, h2, by simp only [Fin.reduceFinMk]; omega]
  rw [← ncard_coe_finset, ← hf.ncard_image, pts]
  congr 1
  ext x
  constructor
  · rintro ⟨m, hm, rfl⟩
    have hm := (Finset.mem_piAntidiag.mp hm).1
    rw [Fin.sum_univ_four] at hm
    have hm : (m 0 : ℝ) + m 1 + m 2 + m 3 = t := by exact_mod_cast hm
    have h3 : (0 : ℝ) ≤ m 3 := Nat.cast_nonneg _
    constructor
    · rcases t.eq_zero_or_pos with ht | ht
      · subst ht
        have p0 : (0 : ℝ) ≤ m 0 := Nat.cast_nonneg _
        have p1 : (0 : ℝ) ≤ m 1 := Nat.cast_nonneg _
        have p2 : (0 : ℝ) ≤ m 2 := Nat.cast_nonneg _
        simp only [Nat.cast_zero] at hm
        refine ⟨0, (mem_corner 0).mpr (by simp), ?_⟩
        ext i; fin_cases i <;> simp [f] <;> linarith
      · have ht : (0 : ℝ) < t := by exact_mod_cast ht
        refine ⟨(t : ℝ)⁻¹ • f m, (mem_corner _).mpr ⟨fun i => ?_, ?_⟩, smul_inv_smul₀ ht.ne' _⟩
        · fin_cases i <;> simp [f] <;> positivity
        · have : (t : ℝ)⁻¹ * (m 0 + m 1 + m 2) ≤ 1 := by
            rw [inv_mul_le_iff₀ ht]; linarith
          simpa [f, mul_add] using this
    · intro i
      fin_cases i
      exacts [⟨m 0, by simp [f]⟩, ⟨m 1, by simp [f]⟩, ⟨m 2, by simp [f]⟩]
  · rintro ⟨⟨y, hy, rfl⟩, hl⟩
    obtain ⟨h0, h1⟩ := (mem_corner y).mp hy
    choose z hz using hl
    have hz0 : ∀ i, 0 ≤ z i := fun i => by
      have : (0 : ℝ) ≤ z i := by
        rw [hz]; exact mul_nonneg (Nat.cast_nonneg t) (h0 i)
      exact_mod_cast this
    have hs : z 0 + z 1 + z 2 ≤ t := by
      have : (z 0 : ℝ) + z 1 + z 2 ≤ t := by
        rw [hz, hz, hz]
        simp only [Pi.smul_apply, smul_eq_mul]
        nlinarith [Nat.cast_nonneg (α := ℝ) t]
      exact_mod_cast this
    have a0 := hz0 0
    have a1 := hz0 1
    have a2 := hz0 2
    have cast : ∀ i, (((z i).toNat : ℕ) : ℝ) = ((t : ℝ) • y) i := fun i => by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (hz0 i)]; exact hz i
    refine ⟨![(z 0).toNat, (z 1).toNat, (z 2).toNat, (t - z 0 - z 1 - z 2).toNat], ?_, ?_⟩
    · refine Finset.mem_piAntidiag.mpr ⟨?_, fun i _ => Finset.mem_univ i⟩
      rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val]
      omega
    · ext i
      fin_cases i
      exacts [cast 0, cast 1, cast 2]

/-- Step 2, part (b): the volume is `1/6` of the determinant with the rows `(1,0,0)`, `(0,1,0)`,
`(1,1,h)`. -/
theorem volume_T (h : ℕ) : volume.real (T h) = h / 6 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 1, 1, (h : ℝ)]
  have hdet : A.det = h := by simp [A, Matrix.det_fin_three]
  have e : T h = A.transpose.mulVecLin '' corner := by
    have := (A.transpose.mulVecLin).toAffineMap.image_convexHull
      {![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]}
    simp only [LinearMap.coe_toAffineMap] at this
    rw [corner, this, T]
    congr 1
    simp only [image_insert_eq, image_singleton]
    congr 1
    · ext j; fin_cases j <;> simp [A, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]
    · congr 1
      · ext j; fin_cases j <;> simp [A, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]
      · congr 1
        · ext j; fin_cases j <;> simp [A, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]
        · congr 1
          ext j; fin_cases j <;> simp [A, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]
  rw [e, Measure.real, Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), Matrix.det_mulVecLin, Matrix.det_transpose, hdet,
    ← Measure.real, corner_volume, Nat.abs_cast]
  ring

lemma pdim_T (h : ℕ) (hh : 1 ≤ h) : pdim (T h) = 3 := by
  refine pdim_of_volume ?_
  rw [volume_T]
  positivity

/-- geo.lattice-polytopes.reeve.proof. -/
theorem reeve (h : ℕ) (hh : 1 ≤ h) :
    T h ∩ lat 3 = {![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![1, 1, (h : ℝ)]} ∧
    volume.real (T h) = h / 6 ∧
    ehr (T h) = C ((h : ℚ) / 6) * X ^ 3 + X ^ 2 + C (2 - (h : ℚ) / 6) * X + 1 ∧
    (13 ≤ h → (ehr (T h)).coeff 1 < 0) := by
  have hP := lattice h
  have hd := pdim_T h hh
  obtain ⟨-, -, -, -, hval, -, hdeg, h0⟩ := Ehrhart.ehrhart hP
  obtain ⟨c1, hc1⟩ : ∃ c, (ehr (T h)).coeff 1 = c := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c, (ehr (T h)).coeff 2 = c := ⟨_, rfl⟩
  have hc3 : (ehr (T h)).coeff 3 = (h : ℚ) / 6 := by
    have := coeff_full hP hd
    rw [volume_T] at this
    have e : (((ehr (T h)).coeff 3 : ℚ) : ℝ) = (((h : ℚ) / 6 : ℚ) : ℝ) := by
      rw [this]; push_cast; rfl
    exact Rat.cast_injective e
  have form : ehr (T h) = C ((h : ℚ) / 6) * X ^ 3 + C c2 * X ^ 2 + C c1 * X + 1 := by
    have e := (ehr (T h)).as_sum_range_C_mul_X_pow' (n := 4) (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hc1, hc2, hc3, coeff_zero_eq_eval_zero, h0] at e
    rw [e]
    simp only [map_one, pow_zero, pow_one, mul_one]; ring
  have e1 : (h : ℚ) / 6 + c2 + c1 = 3 := by
    have e := hval 1
    rw [L_one, points_card, form] at e
    simp at e
    linarith
  have e2 : -((h : ℚ) / 6) + c2 - c1 = -1 := by
    have e := Reciprocity.reciprocity hP 1 le_rfl
    rw [Linner_one hP hd, interior_empty h hh, hd, form] at e
    norm_num at e
    linarith
  have a2 : c2 = 1 := by linarith
  have a1 : c1 = 2 - (h : ℚ) / 6 := by linarith
  refine ⟨points h, volume_T h, ?_, fun h13 => ?_⟩
  · rw [form, a2, a1, map_one, one_mul]
  · have : (13 : ℚ) ≤ h := by exact_mod_cast h13
    rw [hc1, a1]; linarith

end Arche.Lessons.LatticePolytopes.Reeve
