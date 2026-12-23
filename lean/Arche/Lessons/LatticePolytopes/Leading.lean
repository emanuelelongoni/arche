import Arche.Lessons.LatticePolytopes.Volume
import Arche.Lessons.LatticePolytopes.Reciprocity
import TauCeti.Analysis.Convex.Polyhedron.Facet
import Mathlib.Analysis.Convex.KreinMilman

open Module Set Polynomial Topology Filter MeasureTheory
open scoped Pointwise Nat

noncomputable section
namespace Arche.Lessons.LatticePolytopes.Leading
open Shared Volume

variable {n : ℕ} {P : Set (Fin n → ℝ)}

/-- The facets: the nonempty sets on which a linear function is largest on `P`, of the dimension
`dim P - 1`. -/
def facets (P : Set (Fin n → ℝ)) : Set (Set (Fin n → ℝ)) :=
  {F | IsExposed ℝ P F ∧ F.Nonempty ∧ pdim F + 1 = pdim P}

lemma pdim_eq (P : Set (Fin n → ℝ)) : pdim P = finrank ℝ (vectorSpan ℝ P) := by
  rw [pdim, direction_affineSpan]

lemma polyhedron (hP : IsLatticePolytope P) : TauCeti.IsConvexPolyhedron P := by
  obtain ⟨S, -, -, rfl⟩ := hP
  exact S.finite_toSet.isConvexPolyhedron_convexHull

/-- A face is a lattice polytope, since its vertices are vertices of `P`. -/
lemma face_lattice (hP : IsLatticePolytope P) {F : Set (Fin n → ℝ)} (hF : IsExposed ℝ P F)
    (hne : F.Nonempty) : IsLatticePolytope F := by
  classical
  have hc := hF.isCompact hP.compact
  have hx : F.extremePoints ℝ ⊆ P.extremePoints ℝ := hF.isExtreme.extremePoints_subset_extremePoints
  have fin : (F.extremePoints ℝ).Finite := by
    obtain ⟨S, -, -, rfl⟩ := hP
    exact S.finite_toSet.subset (hx.trans extremePoints_convexHull_subset)
  refine ⟨fin.toFinset, by simpa using hc.extremePoints_nonempty hne,
    fun v hv => vertex_lat hP (hx (fin.mem_toFinset.mp hv)), ?_⟩
  rw [fin.coe_toFinset]
  conv_lhs => rw [← closure_convexHull_extremePoints hc (hF.convex hP.convex)]
  exact (fin.isCompact_convexHull ℝ).isClosed.closure_eq

/-- A nonempty face that is contained in a different one has a smaller dimension. -/
lemma face_dim {F G : Set (Fin n → ℝ)} (hG : IsExposed ℝ P G) (hF : IsExposed ℝ P F)
    (hsub : G ⊆ F) (hne : G.Nonempty) (h : G ≠ F) : pdim G < pdim F := by
  have hGF : IsExposed ℝ F G := hG.mono hF.subset hsub
  rw [pdim, pdim, direction_affineSpan, direction_affineSpan]
  refine lt_of_le_of_ne (Submodule.finrank_mono (vectorSpan_mono ℝ hsub)) fun he => h ?_
  exact hGF.eq_of_finrank_vectorSpan_eq hne he

lemma facets_finite (hP : IsLatticePolytope P) : (facets P).Finite :=
  (polyhedron hP).finite_setOf_isExposed.subset fun _ hF => hF.1

/-- Relative interiors of multiples. -/
lemma relint_smul {t : ℝ} (ht : 0 < t) (P : Set (Fin n → ℝ)) :
    intrinsicInterior ℝ (t • P) = t • intrinsicInterior ℝ P := by
  let e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := ContinuousLinearEquiv.smulLeft (Units.mk0 t ht.ne')
  have h := ContinuousAffineEquiv.intrinsicInterior_image e.toContinuousAffineEquiv P
  exact h

/-- Step 3: `tP` is the disjoint union of its relative interior and the multiples of the facets. -/
lemma boundary_points (hP : IsLatticePolytope P) {t : ℕ} (ht : 1 ≤ t) :
    L P t = Linner P t + ((⋃ F ∈ facets P, (t : ℝ) • F) ∩ lat n).ncard := by
  have h0 : (0:ℝ) < t := by exact_mod_cast ht
  have hc := hP.compact.isClosed
  have hfr : P \ intrinsicInterior ℝ P = ⋃ F ∈ facets P, F := by
    rw [hc.sdiff_intrinsicInterior, (polyhedron hP).intrinsicFrontier_eq_sUnion_facets,
      sUnion_eq_biUnion]
    simp only [facets, pdim_eq]
  have hsp : ((t : ℝ) • P) \ ((t : ℝ) • intrinsicInterior ℝ P) = ⋃ F ∈ facets P, (t : ℝ) • F := by
    rw [← smul_set_sdiff₀ h0.ne', hfr]
    simp only [smul_set_iUnion]
  have fin : (((t : ℝ) • P) ∩ lat n).Finite := finite_lat (hP.compact.smul (t : ℝ)).isBounded
  rw [L, Linner, pts, pts, relint_smul h0, ← hsp]
  have hs : ((t : ℝ) • intrinsicInterior ℝ P) ∩ (lat n : Set (Fin n → ℝ)) ⊆ ((t : ℝ) • P) ∩ lat n :=
    inter_subset_inter_left _ (smul_set_mono intrinsicInterior_subset)
  rw [← ncard_sdiff_add_ncard_of_subset hs fin, add_comm]
  congr 2
  ext x
  simp only [Set.mem_sdiff, mem_inter_iff]
  tauto

/-- The number of points in a union of finitely many finite sets. -/
lemma card_union_bounds {α ι : Type*} [DecidableEq ι] (s : Finset ι) (A : ι → Set α)
    (hA : ∀ i ∈ s, (A i).Finite) :
    (⋃ i ∈ s, A i).ncard ≤ ∑ i ∈ s, (A i).ncard ∧
    ∑ i ∈ s, (A i).ncard ≤ (⋃ i ∈ s, A i).ncard +
      ∑ i ∈ s, ∑ j ∈ s, if i ≠ j then (A i ∩ A j).ncard else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hA i (Finset.mem_insert_of_mem hi)
    have fa := hA a (Finset.mem_insert_self a s)
    have fs : (⋃ i ∈ s, A i).Finite :=
      s.finite_toSet.biUnion fun i hi => hA i (Finset.mem_insert_of_mem hi)
    have hu := ncard_union_add_ncard_inter (A a) (⋃ i ∈ s, A i) fa fs
    have hi : (A a ∩ ⋃ i ∈ s, A i).ncard ≤ ∑ j ∈ s, (A a ∩ A j).ncard := by
      rw [inter_iUnion₂]
      exact s.set_ncard_biUnion_le _
    have e1 : ∑ j ∈ s, (if a ≠ j then (A a ∩ A j).ncard else 0) = ∑ j ∈ s, (A a ∩ A j).ncard :=
      Finset.sum_congr rfl fun j hj => ite_eq_left (fun h : a = j => ha (h.symm ▸ hj))
    have e2 : ∑ i ∈ s, ∑ j ∈ s, (if i ≠ j then (A i ∩ A j).ncard else 0) ≤
        ∑ i ∈ s, ∑ j ∈ insert a s, (if i ≠ j then (A i ∩ A j).ncard else 0) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset (Finset.subset_insert a s)
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, Finset.sum_insert ha,
      Finset.sum_insert ha, e1]
    simp only [ne_eq, not_true_eq_false, ite_false, zero_add]
    simp only [ne_eq] at e2 h2
    constructor <;> omega

/-- The counting function of a lattice polytope of a dimension at most `m`, divided by `tᵐ`. -/
lemma L_tendsto {F : Set (Fin n → ℝ)} (hF : IsLatticePolytope F) {m : ℕ} (hm : pdim F ≤ m) :
    Tendsto (fun t : ℕ => (L F t : ℝ) / (t : ℝ) ^ m) atTop (𝓝 ((ehr F).coeff m : ℝ)) := by
  obtain ⟨-, -, -, -, hval, -, hdeg, -⟩ := Ehrhart.ehrhart hF
  exact (poly_tendsto (ehr F) m (hdeg.le.trans hm)).congr fun t => by
    rw [← hval t, Rat.cast_natCast]

/-- Step 3, part (b). -/
theorem second (hP : IsLatticePolytope P) (hd : 1 ≤ pdim P) :
    ((ehr P).coeff (pdim P - 1) : ℝ) = 1 / 2 * ∑ᶠ F ∈ facets P, latVol F := by
  classical
  have fin := facets_finite hP
  obtain ⟨m, hm⟩ : ∃ m, pdim P = m + 1 := ⟨pdim P - 1, by omega⟩
  have hFl : ∀ F ∈ facets P, IsLatticePolytope F := fun F hF => face_lattice hP hF.1 hF.2.1
  have hFd : ∀ F ∈ facets P, pdim F = m := fun F hF => by have := hF.2.2; omega
  obtain ⟨-, -, -, -, hval, -, hdeg, -⟩ := Ehrhart.ehrhart hP
  let b (t : ℕ) : ℕ := ((⋃ F ∈ facets P, (t : ℝ) • F) ∩ lat n).ncard
  -- the number of boundary points is a polynomial
  let q : ℚ[X] := ehr P - C ((-1) ^ (m + 1)) * (ehr P).comp (-X)
  have hcomp : ∀ k, ((ehr P).comp (-X)).coeff k = (-1) ^ k * (ehr P).coeff k := fun k => by
    rw [show (-X : ℚ[X]) = C (-1) * X by simp, comp_C_mul_X_coeff, mul_comm]
  have hq : ∀ k, q.coeff k = (1 - (-1) ^ (m + 1) * (-1) ^ k) * (ehr P).coeff k := fun k => by
    simp only [q, coeff_sub, coeff_C_mul, hcomp]; ring
  have hqd : q.natDegree ≤ m := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [hq]
    rcases Nat.lt_or_ge (m + 1) k with h | h
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hdeg, hm]; exact h), mul_zero]
    · have : k = m + 1 := by omega
      rw [this, ← mul_pow]; simp
  have hqm : q.coeff m = 2 * (ehr P).coeff m := by
    rw [hq, pow_succ, mul_assoc, mul_comm (-1 : ℚ), ← mul_assoc, ← mul_pow]; norm_num
  have hb : ∀ t : ℕ, 1 ≤ t → (b t : ℚ) = q.eval (t : ℚ) := by
    intro t ht
    have h1 := boundary_points hP ht
    have h2 := Reciprocity.reciprocity hP t ht
    have h3 : (L P t : ℚ) = Linner P t + b t := by exact_mod_cast h1
    simp only [q, eval_sub, eval_mul, eval_C, eval_comp, eval_neg, eval_X]
    rw [← hval t, h3, h2, hm]; ring
  have limb : Tendsto (fun t : ℕ => (b t : ℝ) / (t : ℝ) ^ m) atTop
      (𝓝 (2 * ((ehr P).coeff m : ℝ))) := by
    have := poly_tendsto q m hqd
    rw [hqm] at this
    push_cast at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [← hb t ht, Rat.cast_natCast]
  -- upper and lower bound by the facets
  let S := fin.toFinset
  have hS : ∀ F, F ∈ S ↔ F ∈ facets P := fun F => fin.mem_toFinset
  have bounds : ∀ t : ℕ, 1 ≤ t → (b t : ℝ) ≤ ∑ F ∈ S, (L F t : ℝ) ∧ (∑ F ∈ S, (L F t : ℝ)) ≤ b t +
      ∑ F ∈ S, ∑ G ∈ S, if F ≠ G then (L (F ∩ G) t : ℝ) else 0 := by
    intro t ht
    have h0 : (t : ℝ) ≠ 0 := by positivity
    have := card_union_bounds S (fun F => ((t : ℝ) • F) ∩ lat n) fun F hF =>
      finite_lat ((hFl F ((hS F).mp hF)).compact.smul (t : ℝ)).isBounded
    have eU : (⋃ F ∈ S, ((t : ℝ) • F) ∩ (lat n : Set (Fin n → ℝ))) =
        (⋃ F ∈ facets P, (t : ℝ) • F) ∩ lat n := by
      ext x; simp only [mem_iUnion, mem_inter_iff, hS, exists_prop]
      constructor
      · rintro ⟨F, hF, h1, h2⟩; exact ⟨⟨F, hF, h1⟩, h2⟩
      · rintro ⟨⟨F, hF, h1⟩, h2⟩; exact ⟨F, hF, h1, h2⟩
    have eI : ∀ F G : Set (Fin n → ℝ), ((t : ℝ) • F ∩ lat n) ∩ ((t : ℝ) • G ∩ lat n) =
        (t : ℝ) • (F ∩ G) ∩ (lat n : Set (Fin n → ℝ)) := fun F G => by
      rw [smul_set_inter₀ h0, ← inter_inter_distrib_right]
    simp only [eU, eI] at this
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  -- the limit of the sum over the facets
  have lim1 : Tendsto (fun t : ℕ => (∑ F ∈ S, (L F t : ℝ)) / (t : ℝ) ^ m) atTop
      (𝓝 (∑ F ∈ S, latVol F)) := by
    simp only [Finset.sum_div]
    refine tendsto_finsetSum _ fun F hF => ?_
    have hF := (hS F).mp hF
    have := L_tendsto (hFl F hF) (hFd F hF).le
    rwa [← hFd F hF, coeff_eq_latVol (hFl F hF), hFd F hF] at this
  -- the intersections have a smaller dimension
  have lim2 : Tendsto (fun t : ℕ => (∑ F ∈ S, ∑ G ∈ S, if F ≠ G then (L (F ∩ G) t : ℝ) else 0) /
      (t : ℝ) ^ m) atTop (𝓝 0) := by
    have : (0:ℝ) = ∑ F ∈ S, ∑ G ∈ S, 0 := by simp
    rw [this]
    simp only [Finset.sum_div]
    refine tendsto_finsetSum _ fun F hF => tendsto_finsetSum _ fun G hG => ?_
    have hF := (hS F).mp hF
    have hG := (hS G).mp hG
    by_cases hne : F = G
    · simp [hne]
    simp only [ne_eq, hne, not_false_eq_true, ite_true]
    by_cases he : (F ∩ G).Nonempty
    · have hx : IsExposed ℝ P (F ∩ G) := hF.1.inter hG.1
      have hlt : pdim (F ∩ G) < m := by
        rw [← hFd F hF]
        refine face_dim hx hF.1 inter_subset_left he fun h => ?_
        -- otherwise `F ⊆ G`, and the dimensions are equal
        have hFG : F ⊆ G := inter_eq_left.mp h
        have := face_dim hF.1 hG.1 hFG hF.2.1 hne
        rw [hFd F hF, hFd G hG] at this
        exact this.false
      have hl := face_lattice hP hx he
      have := L_tendsto hl hlt.le
      obtain ⟨-, -, -, -, -, -, hdg, -⟩ := Ehrhart.ehrhart hl
      rwa [coeff_eq_zero_of_natDegree_lt (hdg ▸ hlt), Rat.cast_zero] at this
    · rw [not_nonempty_iff_eq_empty] at he
      simp [he, L, pts]
  have lim3 : Tendsto (fun t : ℕ => (b t : ℝ) / (t : ℝ) ^ m) atTop (𝓝 (∑ F ∈ S, latVol F)) := by
    have low := lim1.sub lim2
    rw [sub_zero] at low
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low lim1 ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with t ht
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith [(bounds t ht).2]) (by positivity)
    · filter_upwards [eventually_ge_atTop 1] with t ht
      exact div_le_div_of_nonneg_right (bounds t ht).1 (by positivity)
  have e := tendsto_nhds_unique limb lim3
  rw [hm, Nat.add_sub_cancel, finsum_mem_eq_finite_toFinset_sum _ fin]
  linarith

/-- geo.lattice-polytopes.leading.proof. -/
theorem leading (hP : IsLatticePolytope P) :
    (∃ v ψ, IsChoice P v ψ) ∧
    (∀ v ψ, IsChoice P v ψ →
      volume (shadow P v ψ) = ENNReal.ofReal ((ehr P).coeff (pdim P) : ℝ) ∧
      volume.real (shadow P v ψ) = ((ehr P).coeff (pdim P) : ℝ)) ∧
    ((ehr P).coeff (pdim P) : ℝ) = latVol P ∧
    (pdim P = n → latVol P = volume.real P) ∧ (pdim P = 0 → latVol P = 1) ∧
    (1 ≤ pdim P → (facets P).Finite ∧
      ((ehr P).coeff (pdim P - 1) : ℝ) = 1 / 2 * ∑ᶠ F ∈ facets P, latVol F) := by
  have a := coeff_eq_latVol hP
  refine ⟨exists_choice hP, fun v ψ h => coeff_eq_volume hP h, a, fun h => ?_, fun h => ?_,
    fun h => ⟨facets_finite hP, second hP h⟩⟩
  · rw [← a, ← coeff_full hP h, h]
  · obtain ⟨-, -, -, -, -, -, -, h0⟩ := Ehrhart.ehrhart hP
    rw [← a, h, coeff_zero_eq_eval_zero, h0, Rat.cast_one]

/-! ### Polytopes of full dimension -/

lemma span_top (hP : IsLatticePolytope P) (hd : pdim P = n) : affineSpan ℝ P = ⊤ := by
  have hne : ((affineSpan ℝ P : AffineSubspace ℝ (Fin n → ℝ)) : Set (Fin n → ℝ)).Nonempty :=
    hP.nonempty.mono (subset_affineSpan ℝ P)
  rw [← AffineSubspace.direction_eq_top_iff_of_nonempty hne]
  exact Submodule.eq_top_of_finrank_eq (by rw [finrank_fin_fun]; exact hd)

/-- For a polytope of full dimension the relative interior is the interior. -/
lemma relint_full (hP : IsLatticePolytope P) (hd : pdim P = n) :
    intrinsicInterior ℝ P = interior P := by
  ext x
  rw [Reciprocity.mem_relint, span_top hP hd, mem_interior_iff_mem_nhds]
  simp only [AffineSubspace.mem_top, true_and, true_imp_iff]
  rfl

/-- A polytope with a volume different from `0` has full dimension. -/
lemma pdim_of_volume (h : volume.real P ≠ 0) : pdim P = n := by
  have top : affineSpan ℝ P = ⊤ := by
    by_contra hn
    exact h ((measureReal_eq_zero_iff (by
      rw [measure_mono_null (subset_affineSpan ℝ P) (Measure.addHaar_affineSubspace _ _ hn)]
      exact ENNReal.zero_ne_top)).mpr
        (measure_mono_null (subset_affineSpan ℝ P) (Measure.addHaar_affineSubspace _ _ hn)))
  rw [pdim, top, AffineSubspace.direction_top, finrank_top, finrank_fin_fun]

/-- `L_P(1)` is the number of lattice points in `P`, and for full dimension `L_P(-1)`, up to the
sign, is the number of those in the interior. -/
lemma L_one (P : Set (Fin n → ℝ)) : L P 1 = pts P := by rw [L, Nat.cast_one, one_smul]

lemma Linner_one (hP : IsLatticePolytope P) (hd : pdim P = n) :
    Linner P 1 = pts (interior P) := by
  rw [Linner, Nat.cast_one, one_smul, relint_full hP hd]

/-- Lattice points in the interior and on the boundary. -/
lemma pts_split (hP : IsLatticePolytope P) : pts P = pts (interior P) + pts (frontier P) := by
  have fin : (P ∩ lat n).Finite := finite_lat hP.compact.isBounded
  rw [pts, pts, pts, hP.compact.isClosed.frontier_eq,
    ← ncard_sdiff_add_ncard_of_subset (inter_subset_inter_left _ interior_subset) fin, add_comm]
  congr 2
  ext x
  simp only [Set.mem_sdiff, mem_inter_iff]
  tauto

end Arche.Lessons.LatticePolytopes.Leading
