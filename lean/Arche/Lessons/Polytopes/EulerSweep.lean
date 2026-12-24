import Arche.Lessons.Polytopes.Sections

/-! The first proof of the formula of Euler and Poincaré: planes through the vertices and between
them. -/

open Set Module
namespace Arche.Lessons.Polytopes.EulerSweep
open Shared TwoDescriptions Walls Faces Sections

/-- Finitely many real numbers in their order. Only the first `W.card` values matter. -/
private lemma index (W : Finset ℝ) :
    ∃ w : ℕ → ℝ, StrictMono w ∧ W = (Finset.range W.card).image w := by
  classical
  induction W using Finset.induction_on_max with
  | empty => exact ⟨fun n => n, Nat.strictMono_cast, by simp⟩
  | insert m W hm ih =>
    obtain ⟨w, mono, eq⟩ := ih
    have new : m ∉ W := fun h => lt_irrefl m (hm m h)
    refine ⟨fun k => if k < W.card then w k else m + (k - W.card : ℝ), ?_, ?_⟩
    · refine strictMono_nat_of_lt_succ fun k => ?_
      split_ifs with h1 h2 h2
      · exact mono (Nat.lt_succ_self k)
      · have : w k < m := hm _ (by rw [eq]; exact Finset.mem_image_of_mem w (Finset.mem_range.mpr h1))
        have : (W.card : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast not_lt.mp h2
        linarith
      · omega
      · push_cast
        linarith
    · rw [Finset.card_insert_of_notMem new, Finset.range_add_one, Finset.image_insert]
      simp only [lt_irrefl, ite_false, sub_self, add_zero]
      congr 1
      conv_lhs => rw [eq]
      exact Finset.image_congr fun k hk => by
        simp only [Finset.coe_range, mem_Iio] at hk
        simp [hk]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {P : Set E}

/-- The faces of dimension `0` are the sets `{v}` for the vertices `v`. -/
private lemma small_sum [DecidableEq E] (h : IsPolytope P) (V : Finset E)
    (hV : ∀ v, v ∈ V ↔ v ∈ P.extremePoints ℝ) (f : Set E → ℤ) :
    ∑ F ∈ faceSet P with ¬ 0 < dim F, f F = ∑ v ∈ V, f {v} := by
  classical
  rw [show (faceSet P).filter (fun F => ¬ 0 < dim F) = V.image (fun v => ({v} : Set E)) from ?_,
    Finset.sum_image fun v _ w _ e => singleton_injective e]
  ext F
  rw [Finset.mem_filter, mem_faceSet h, Nat.pos_iff_ne_zero, not_not, face_dim_zero h]
  simp only [Finset.mem_image, hV, eq_comm]

/-- Step 1. The alternating sum of the section `u = r`: the vertices in the plane, and the faces
of dimension at least `1` whose inner part meets the plane, with the opposite sign. -/
private lemma section_value [DecidableEq E] (h : IsPolytope P) {u : E →ₗ[ℝ] ℝ}
    (inj : InjOn u (P.extremePoints ℝ)) (V : Finset E)
    (hV : ∀ v, v ∈ V ↔ v ∈ P.extremePoints ℝ) (r : ℝ)
    [∀ F, Decidable (∃ x ∈ innerPart P F, u x = r)] :
    ∑ G ∈ faceSet (P ∩ {x | u x = r}), (-1 : ℤ) ^ dim G = (V.filter (fun v => u v = r)).card -
      ∑ F ∈ faceSet P with 0 < dim F, if ∃ x ∈ innerPart P F, u x = r then (-1) ^ dim F else 0 := by
  rw [section_sum h u r, Finset.sum_filter, ← Finset.sum_filter_add_sum_filter_not (faceSet P)
    (fun F => 0 < dim F), small_sum h V hV, add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hF := singleton_face h ((hV v).mp hv)
    have inner : innerPart P {v} = {v} := by
      obtain ⟨x, hx⟩ := inner_nonempty h hF
      have e : x = v := hx.1
      subst e
      exact Subset.antisymm (fun _ k => k.1) (singleton_subset_iff.mpr hx)
    have d : dim (({v} : Set E) ∩ {x | u x = r}) = 0 :=
      Nat.eq_zero_of_le_zero ((dim_mono inter_subset_left).trans_eq (dim_singleton v))
    rw [d]
    simp [inner]
  · refine Finset.sum_congr rfl fun F hF => ?_
    obtain ⟨hF, pos⟩ := Finset.mem_filter.mp hF
    have hF := (mem_faceSet h).mp hF
    split_ifs with hit
    · obtain ⟨v, hv, w, hw, ne⟩ := two_vertices (face_polytope h hF) pos
      have hv' := hv
      have hw' := hw
      rw [face_vertices hF] at hv' hw'
      rw [← section_dim h hF hit ⟨v, hv.1, w, hw.1, fun e => ne (inj hv'.1 hw'.1 e)⟩, pow_succ]
      ring
    · rfl

/-- The alternating sum over all faces, by strong induction on the dimension. -/
theorem sweep (h : IsPolytope P) (ne : P.Nonempty) : ∑ F ∈ faceSet P, (-1 : ℤ) ^ dim F = 1 := by
  classical
  induction hn : dim P using Nat.strong_induction_on generalizing P with
  | ind n ih =>
  subst hn
  obtain ⟨fin, -⟩ := (twoDescriptions P).2 h
  obtain ⟨u, inj⟩ := generic fin
  let V := fin.toFinset
  have hV (v) : v ∈ V ↔ v ∈ P.extremePoints ℝ := fin.mem_toFinset
  -- Step 1. The values at the vertices are `w 0 < ... < w N`.
  obtain ⟨w, mono, vals⟩ := index (V.image u)
  rw [Finset.card_image_of_injOn (by simpa [V] using inj)] at vals
  obtain ⟨p, hp, top⟩ := highest h ne u
  obtain ⟨N, hN⟩ : ∃ N, V.card = N + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero_of_mem ((hV p).mpr hp))
  rw [hN] at vals
  have value (v) (hv : v ∈ P.extremePoints ℝ) : ∃ k ≤ N, w k = u v := by
    have : u v ∈ V.image u := Finset.mem_image_of_mem u ((hV v).mpr hv)
    rw [vals] at this
    obtain ⟨k, hk, e⟩ := Finset.mem_image.mp this
    exact ⟨k, Finset.mem_range_succ_iff.mp hk, e⟩
  have back (k) (hk : k ≤ N) : ∃ v ∈ P.extremePoints ℝ, u v = w k := by
    have : w k ∈ V.image u := by
      rw [vals]
      exact Finset.mem_image_of_mem w (Finset.mem_range_succ_iff.mpr hk)
    obtain ⟨v, hv, e⟩ := Finset.mem_image.mp this
    exact ⟨v, (hV v).mp hv, e⟩
  -- The planes between the vertices.
  let m (j : ℕ) : ℝ := (w j + w (j + 1)) / 2
  have m1 (j) : w j < m j := by
    have := mono (Nat.lt_succ_self j)
    simp only [m]
    linarith
  have m2 (j) : m j < w (j + 1) := by
    have := mono (Nat.lt_succ_self j)
    simp only [m]
    linarith
  -- The formula for a section, by induction.
  have sec (r : ℝ) (h1 : w 0 < r) (h2 : r < w N) :
      ∑ F ∈ faceSet P with 0 < dim F, (if ∃ x ∈ innerPart P F, u x = r then (-1 : ℤ) ^ dim F else 0)
        = (V.filter (fun v => u v = r)).card - 1 := by
    obtain ⟨x, hx, ex⟩ := back 0 (Nat.zero_le N)
    obtain ⟨y, hy, ey⟩ := back N le_rfl
    have lt : u x < u y := by rw [ex, ey]; exact h1.trans h2
    have cv : Convex ℝ P := by
      obtain ⟨S, -, rfl⟩ := h
      exact convex_convexHull ℝ S
    have some : (P ∩ {x | u x = r}).Nonempty := by
      have den : 0 < u y - u x := sub_pos.mpr lt
      refine ⟨x + ((r - u x) / (u y - u x)) • (y - x), cv.add_smul_sub_mem hx.1 hy.1
        ⟨div_nonneg (by linarith) den.le, (div_le_one den).mpr (by linarith)⟩, ?_⟩
      change u _ = r
      rw [map_add, map_smul, map_sub, smul_eq_mul, div_mul_cancel₀ _ den.ne']
      ring
    have small : dim (P ∩ {x | u x = r}) < dim P := by
      refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
        (vectorSpan_mono ℝ inter_subset_left) fun e => ?_)
      have k : vectorSpan ℝ (P ∩ {x | u x = r}) ≤ LinearMap.ker u := by
        rw [vectorSpan, Submodule.span_le]
        rintro _ ⟨y, hy, z, hz, rfl⟩
        change u (y - z) = 0
        rw [map_sub, show u y = r from hy.2, show u z = r from hz.2, sub_self]
      rw [e] at k
      have := k (vsub_mem_vectorSpan ℝ hy.1 hx.1)
      rw [LinearMap.mem_ker, vsub_eq_sub, map_sub] at this
      linarith
    have one := ih _ small (section_polytope h u r) some rfl
    rw [section_value h inj V hV r] at one
    linarith
  -- Even planes contain no vertex, odd ones contain exactly one.
  have even (j) (hj : j < N) : ∑ F ∈ faceSet P with 0 < dim F,
      (if ∃ x ∈ innerPart P F, u x = m j then (-1 : ℤ) ^ dim F else 0) = -1 := by
    rw [sec _ ((mono.monotone (Nat.zero_le j)).trans_lt (m1 j))
      ((m2 j).trans_le (mono.monotone hj)), Finset.filter_eq_empty_iff.mpr]
    · simp
    · intro v hv e
      obtain ⟨k, -, ek⟩ := value v ((hV v).mp hv)
      rw [← ek] at e
      have h1 := m1 j
      have h2 := m2 j
      rw [← e] at h1 h2
      have := mono.lt_iff_lt.mp h1
      have := mono.lt_iff_lt.mp h2
      omega
  have odd (j) (hj : j ∈ Finset.Ico 1 N) : ∑ F ∈ faceSet P with 0 < dim F,
      (if ∃ x ∈ innerPart P F, u x = w j then (-1 : ℤ) ^ dim F else 0) = 0 := by
    obtain ⟨j1, j2⟩ := Finset.mem_Ico.mp hj
    rw [sec _ (mono j1) (mono j2)]
    obtain ⟨v, hv, e⟩ := back j j2.le
    rw [show V.filter (fun v => u v = w j) = {v} from ?_, Finset.card_singleton]
    · simp
    · ext x
      rw [Finset.mem_filter, Finset.mem_singleton, hV]
      constructor
      · rintro ⟨hx, ex⟩
        exact inj hx hv (ex.trans e.symm)
      · rintro rfl
        exact ⟨hv, e⟩
  -- Step 2. One face counts `b - a` even and `b - a - 1` odd planes.
  have count (F) (hF : F ∈ (faceSet P).filter (fun F => 0 < dim F)) :
      (∑ j ∈ Finset.range N, if ∃ x ∈ innerPart P F, u x = m j then (1:ℤ) else 0) -
        (∑ j ∈ Finset.Ico 1 N, if ∃ x ∈ innerPart P F, u x = w j then (1:ℤ) else 0) = 1 := by
    obtain ⟨hF, pos⟩ := Finset.mem_filter.mp hF
    have hF := (mem_faceSet h).mp hF
    have pF := face_polytope h hF
    obtain ⟨y, hy, high⟩ := highest pF hF.1 u
    obtain ⟨x, hx, low⟩ := highest pF hF.1 (-u)
    have low (z) (hz : z ∈ F) : u x ≤ u z := neg_le_neg_iff.mp (low z hz)
    have lt : u x < u y := by
      obtain ⟨p, hp, q, hq, pq⟩ := two_vertices pF pos
      refine lt_of_le_of_ne (low y hy.1) fun e => pq ?_
      have c (z) (hz : z ∈ F) : u z = u x := le_antisymm (e ▸ high z hz) (low z hz)
      have c' := (c p hp.1).trans (c q hq.1).symm
      rw [face_vertices hF] at hp hq
      exact inj hp.1 hq.1 c'
    have key := hit_iff h hF hx.1 hy.1 low high lt
    rw [face_vertices hF] at hx hy
    obtain ⟨a, ha, ea⟩ := value x hx.1
    obtain ⟨b, hb, eb⟩ := value y hy.1
    rw [← ea, ← eb] at key lt
    have ab : a < b := mono.lt_iff_lt.mp lt
    have r1 : (Finset.range N).filter (fun j => ∃ x ∈ innerPart P F, u x = m j) =
        Finset.Ico a b := by
      ext j
      rw [Finset.mem_filter, key, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨-, h1, h2⟩
        have h1 := mono.lt_iff_lt.mp (h1.trans (m2 j))
        have h2 := mono.lt_iff_lt.mp ((m1 j).trans h2)
        omega
      · rintro ⟨h1, h2⟩
        exact ⟨by omega, (mono.monotone h1).trans_lt (m1 j), (m2 j).trans_le (mono.monotone h2)⟩
    have r2 : (Finset.Ico 1 N).filter (fun j => ∃ x ∈ innerPart P F, u x = w j) =
        Finset.Ioo a b := by
      ext j
      rw [Finset.mem_filter, key, mono.lt_iff_lt, mono.lt_iff_lt, Finset.mem_Ico, Finset.mem_Ioo]
      omega
    rw [← Finset.sum_filter, ← Finset.sum_filter, r1, r2]
    simp only [Finset.sum_const, Nat.card_Ico, Nat.card_Ioo, nsmul_eq_mul, mul_one]
    omega
  -- Step 3. Exchange the two sums.
  have big : ∑ F ∈ faceSet P with 0 < dim F, (-1 : ℤ) ^ dim F = -N := by
    calc ∑ F ∈ faceSet P with 0 < dim F, (-1 : ℤ) ^ dim F
        = ∑ F ∈ faceSet P with 0 < dim F,
          ((∑ j ∈ Finset.range N, if ∃ x ∈ innerPart P F, u x = m j then (-1 : ℤ) ^ dim F else 0) -
          ∑ j ∈ Finset.Ico 1 N, if ∃ x ∈ innerPart P F, u x = w j then (-1 : ℤ) ^ dim F else 0) := by
          refine Finset.sum_congr rfl fun F hF => ?_
          have := congrArg ((-1 : ℤ) ^ dim F * ·) (count F hF)
          simp only [mul_sub, Finset.mul_sum, mul_ite, mul_one, mul_zero] at this
          exact this.symm
      _ = (∑ j ∈ Finset.range N, (-1 : ℤ)) - ∑ j ∈ Finset.Ico 1 N, (0:ℤ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_comm (t := Finset.Ico 1 N)]
          congr 1
          · exact Finset.sum_congr rfl fun j hj => even j (Finset.mem_range.mp hj)
          · exact Finset.sum_congr rfl odd
      _ = -N := by simp
  rw [← Finset.sum_filter_add_sum_filter_not (faceSet P) (fun F => 0 < dim F), big,
    small_sum h V hV]
  simp only [dim_singleton, pow_zero, Finset.sum_const, hN, nsmul_eq_mul, mul_one]
  push_cast
  ring

/-- geo.polytopes.euler.proof. The empty set is not counted as a face, and `P` is not empty.
For `d = 0` there is one vertex and no plane. For `d = 1` there is one plane, between the two
vertices, and the section is a point. The last clause speaks about `d = 3` only. -/
theorem euler (h : IsPolytope P) (ne : P.Nonempty) :
    ∑ k ∈ Finset.range (dim P + 1), (-1 : ℤ) ^ k * faceNumber P k = 1 ∧
    faceNumber P (dim P) = 1 ∧
    (dim P = 3 → (faceNumber P 0 : ℤ) - faceNumber P 1 + faceNumber P 2 = 2) :=
  face_numbers h ne (sweep h ne)

end Arche.Lessons.Polytopes.EulerSweep
