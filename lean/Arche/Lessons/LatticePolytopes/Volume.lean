import Arche.Lessons.LatticePolytopes.Ehrhart
import Arche.Lessons.LatticePoints.Discrete
import Arche.Lessons.MeasureTheory.Continuity
import TauCeti.Analysis.Convex.Polyhedron.MinkowskiWeyl

/-!
The first two steps of geo.lattice-polytopes.leading.proof: the lattice volume, and part (a), the
leading coefficient.
-/

open Module Set Polynomial Topology Filter MeasureTheory
open scoped Pointwise Nat ENNReal

noncomputable section
namespace Arche.Lessons.LatticePolytopes.Volume
open Shared

variable {n : ℕ}

/-- The directions `x - v` with `x` in the affine span of `P`. -/
abbrev Dir (P : Set (Fin n → ℝ)) : Submodule ℝ (Fin n → ℝ) := (affineSpan ℝ P).direction

/-- The choices in the definition of the lattice volume: `v` is a vertex, and `ψ` maps the vectors
with integer coordinates onto `ℤᵈ`. -/
def IsChoice (P : Set (Fin n → ℝ)) (v : Fin n → ℝ) (ψ : Dir P ≃ₗ[ℝ] (Fin (pdim P) → ℝ)) : Prop :=
  v ∈ P.extremePoints ℝ ∧ ψ '' {u | (u : Fin n → ℝ) ∈ lat n} = lat (pdim P)

/-- The set `ψ(P - v)`. -/
def shadow (P : Set (Fin n → ℝ)) (v : Fin n → ℝ) (ψ : Dir P ≃ₗ[ℝ] (Fin (pdim P) → ℝ)) :
    Set (Fin (pdim P) → ℝ) := ψ '' {u | v + (u : Fin n → ℝ) ∈ P}

open Classical in
/-- The lattice volume, for one of the possible choices. -/
def latVol (P : Set (Fin n → ℝ)) : ℝ :=
  if h : ∃ c : (Fin n → ℝ) × (Dir P ≃ₗ[ℝ] (Fin (pdim P) → ℝ)), IsChoice P c.1 c.2 then
    volume.real (shadow P h.choose.1 h.choose.2) else 0

/-! ### Step 1: coordinates -/

lemma vertex_lat {P : Set (Fin n → ℝ)} (hP : IsLatticePolytope P) {v : Fin n → ℝ}
    (hv : v ∈ P.extremePoints ℝ) : v ∈ lat n := by
  obtain ⟨S, -, hl, rfl⟩ := hP
  exact hl v (extremePoints_convexHull_subset hv)

/-- Step 1: such choices exist. -/
theorem exists_choice {P : Set (Fin n → ℝ)} (hP : IsLatticePolytope P) :
    ∃ v ψ, IsChoice P v ψ := by
  classical
  obtain ⟨v, hv⟩ := hP.compact.extremePoints_nonempty hP.nonempty
  -- the lattice vectors in the space of directions have a basis
  let U : Submodule ℤ (Fin n → ℝ) := lat n ⊓ (Dir P).restrictScalars ℤ
  obtain ⟨r, b, li, hb⟩ := (LatticePoints.Discrete.cert U).mp fun S hS =>
    (finite_lat hS).subset (inter_subset_inter_right S fun x hx => hx.1)
  have hbU : ∀ i, b i ∈ U := fun i => hb ▸ Submodule.subset_span (mem_range_self i)
  -- they generate this space
  have sp : Submodule.span ℝ (range b) = Dir P := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (hbU i).2
    · obtain ⟨S, -, hl, hS⟩ := hP
      have hd : Dir P = vectorSpan ℝ (S : Set (Fin n → ℝ)) := by
        rw [hS, Dir, affineSpan_convexHull, direction_affineSpan]
      rw [hd, vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      have hU : x -ᵥ y ∈ U := by
        refine ⟨(lat n).sub_mem (hl x hx) (hl y hy), ?_⟩
        change x -ᵥ y ∈ Dir P
        rw [hd]
        exact vsub_mem_vectorSpan ℝ hx hy
      rw [← hb] at hU
      exact Submodule.span_subset_span ℤ ℝ _ hU
  let B0 : Basis (Fin r) ℝ (Dir P) := (Basis.span li).map (LinearEquiv.ofEq _ _ sp)
  have hB0 : ∀ i, (B0 i : Fin n → ℝ) = b i := fun i => by
    simp [B0, Basis.span_apply]
  have hr : r = pdim P := by
    rw [pdim, finrank_eq_card_basis B0, Fintype.card_fin]
  let ψ : Dir P ≃ₗ[ℝ] (Fin (pdim P) → ℝ) := (B0.reindex (finCongr hr)).equivFun
  have hψ : ∀ u : Dir P, ((u : Fin n → ℝ)) = ∑ i, ψ u (finCongr hr i) • b i := by
    intro u
    conv_lhs => rw [← B0.sum_repr u]
    rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.coe_smul, hB0]
    simp [ψ]
  refine ⟨v, ψ, hv, ?_⟩
  ext q
  constructor
  · rintro ⟨u, hu, rfl⟩
    have : (u : Fin n → ℝ) ∈ U := ⟨hu, u.2⟩
    rw [← hb, Submodule.mem_span_range_iff_exists_fun] at this
    obtain ⟨c, hc⟩ := this
    have e : ∀ i, ψ u (finCongr hr i) = c i := by
      have h0 : ∑ i, (ψ u (finCongr hr i) - c i) • b i = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, ← hψ u, Int.cast_smul_eq_zsmul, hc, sub_self]
      exact fun i => sub_eq_zero.mp (Fintype.linearIndependent_iff.mp li _ h0 i)
    intro i
    refine ⟨c ((finCongr hr).symm i), ?_⟩
    rw [← e, Equiv.apply_symm_apply]
  · intro hq
    refine ⟨ψ.symm q, ?_, ψ.apply_symm_apply q⟩
    change ((ψ.symm q : Dir P) : Fin n → ℝ) ∈ lat n
    rw [hψ, ψ.apply_symm_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨m, hm⟩ := hq (finCongr hr i)
    rw [← hm, Int.cast_smul_eq_zsmul]
    exact (lat n).smul_mem m (hbU i).1

lemma IsChoice.lat_iff {P : Set (Fin n → ℝ)} {v : Fin n → ℝ}
    {ψ : Dir P ≃ₗ[ℝ] (Fin (pdim P) → ℝ)} (h : IsChoice P v ψ) (u : Dir P) :
    ψ u ∈ lat (pdim P) ↔ (u : Fin n → ℝ) ∈ lat n := by
  rw [← SetLike.mem_coe, ← h.2, ψ.injective.mem_set_image]
  rfl

/-- Step 1: `L_P(t)` counts the points of `ℤᵈ` in `tQ`. -/
lemma L_shadow {P : Set (Fin n → ℝ)} (hP : IsLatticePolytope P) {v : Fin n → ℝ}
    {ψ : Dir P ≃ₗ[ℝ] (Fin (pdim P) → ℝ)} (h : IsChoice P v ψ) (t : ℕ) :
    L P t = pts ((t : ℝ) • shadow P v ψ) := by
  have hv := vertex_lat hP h.1
  have htv : (t : ℝ) • v ∈ lat n := by
    have := (lat n).smul_mem (t : ℤ) hv
    rwa [← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast] at this
  let g (q : Fin (pdim P) → ℝ) : Fin n → ℝ := (t : ℝ) • v + (ψ.symm q : Fin n → ℝ)
  have hg : Function.Injective g := fun a b hab =>
    ψ.symm.injective (Subtype.ext (add_left_cancel hab))
  rw [L, pts, pts, ← ncard_image_of_injective _ hg]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hx⟩
    have hyv : y - v ∈ Dir P := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ P hy)
      (subset_affineSpan ℝ P (extremePoints_subset h.1))
    refine ⟨(t : ℝ) • ψ ⟨y - v, hyv⟩, ⟨smul_mem_smul_set ⟨⟨y - v, hyv⟩, ?_, rfl⟩, ?_⟩, ?_⟩
    · change v + (y - v) ∈ P
      rwa [add_sub_cancel]
    · rw [← map_smul, SetLike.mem_coe, h.lat_iff]
      have := (lat n).sub_mem hx htv
      simpa [smul_sub] using this
    · simp only [g, ← map_smul, ψ.symm_apply_apply]
      simp [smul_sub]
  · rintro ⟨_, ⟨⟨_, ⟨u, hu, rfl⟩, rfl⟩, hq⟩, rfl⟩
    simp only [← map_smul, SetLike.mem_coe] at hq
    refine ⟨⟨v + u, hu, ?_⟩, ?_⟩
    · simp only [g, ← map_smul, ψ.symm_apply_apply]
      simp [smul_add]
    · simp only [g, ← map_smul, ψ.symm_apply_apply]
      exact (lat n).add_mem htv ((h.lat_iff _).mp hq)

/-- `ψ(P - v)` is the convex hull of finitely many points. -/
lemma shadow_hull {P : Set (Fin n → ℝ)} (hP : IsLatticePolytope P) {v : Fin n → ℝ} (hv : v ∈ P)
    (ψ : Dir P ≃ₗ[ℝ] (Fin (pdim P) → ℝ)) :
    ∃ T : Set (Fin (pdim P) → ℝ), T.Finite ∧ shadow P v ψ = convexHull ℝ T := by
  obtain ⟨ext0, hext0⟩ := LinearMap.exists_extend (ψ : Dir P →ₗ[ℝ] (Fin (pdim P) → ℝ))
  have hext0' : ∀ u : Dir P, ext0 u = ψ u := fun u => LinearMap.congr_fun hext0 u
  let A : (Fin n → ℝ) →ᵃ[ℝ] (Fin (pdim P) → ℝ) := ext0.toAffineMap - AffineMap.const ℝ _ (ext0 v)
  have hAx : ∀ x, A x = ext0 x - ext0 v := fun x => rfl
  have hA : shadow P v ψ = A '' P := by
    ext q
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨_, hu, by rw [hAx, map_add, hext0', add_sub_cancel_left]⟩
    · rintro ⟨x, hx, rfl⟩
      have hxv : x - v ∈ Dir P := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ P hx)
        (subset_affineSpan ℝ P hv)
      refine ⟨⟨x - v, hxv⟩, ?_, ?_⟩
      · change v + (x - v) ∈ P
        rwa [add_sub_cancel]
      · rw [← hext0', hAx, ← map_sub]
  obtain ⟨S, -, -, hS⟩ := hP
  refine ⟨A '' S, S.finite_toSet.image A, ?_⟩
  rw [hA, ← AffineMap.image_convexHull]
  exact congrArg (A '' ·) hS

/-! ### Step 2: small cubes -/

section Cubes
variable {d : ℕ}

/-- The boundary of a polytope is contained in finitely many hyperplanes, so its volume is `0`. -/
lemma frontier_null {T : Set (Fin d → ℝ)} (hT : T.Finite) (hne : T.Nonempty) :
    volume (frontier (convexHull ℝ T)) = 0 := by
  obtain ⟨m, g, hg⟩ := hT.isConvexPolyhedron_convexHull
  obtain ⟨p, hp⟩ : (convexHull ℝ T).Nonempty := hne.convexHull
  have cl : IsClosed (convexHull ℝ T) := (hT.isCompact_convexHull ℝ).isClosed
  rw [hg] at hp cl ⊢
  -- the inequalities that are not constant
  let J := {i : Fin m // ∃ x, g i x ≠ g i p}
  have sub : frontier {x | ∀ i, g i x ≤ 0} ⊆ ⋃ i : J, {x | g i x = 0} := by
    intro x hx
    have hxQ := cl.frontier_subset hx
    by_contra hn
    simp only [mem_iUnion, Set.mem_ofPred_eq, not_exists] at hn
    refine hx.2 (mem_interior.mpr ⟨⋂ i : J, {y | g i y < 0}, fun y hy i => ?_,
      isOpen_iInter_of_finite fun i => isOpen_lt (g i).continuous continuous_const,
      mem_iInter.mpr fun i => lt_of_le_of_ne (hxQ i) (hn i)⟩)
    by_cases h : ∃ x, g i x ≠ g i p
    · exact le_of_lt (mem_iInter.mp hy ⟨i, h⟩)
    · push Not at h
      rw [h y]; exact hp i
  refine measure_mono_null sub ((measure_iUnion_null_iff).mpr ?_)
  rintro ⟨i, x, hx⟩
  let H : AffineSubspace ℝ (Fin d → ℝ) :=
    (AffineSubspace.mk' (0:ℝ) ⊥).comap (g i).toAffineMap
  have hH : (H : Set (Fin d → ℝ)) = {x | g i x = 0} := by
    ext y
    simp [H, AffineSubspace.mem_mk']
  rw [← hH]
  refine Measure.addHaar_affineSubspace _ H fun top => hx ?_
  have h1 : x ∈ (H : Set (Fin d → ℝ)) := by rw [top]; trivial
  have h2 : p ∈ (H : Set (Fin d → ℝ)) := by rw [top]; trivial
  rw [hH] at h1 h2
  exact h1.trans h2.symm

/-- The cube with the corner `z / t` and the width `1 / t`, and the same without some walls. -/
def cube (t : ℝ) (z : Fin d → ℤ) : Set (Fin d → ℝ) :=
  univ.pi fun i => Icc ((z i : ℝ) / t) ((z i + 1) / t)
def cell (t : ℝ) (z : Fin d → ℤ) : Set (Fin d → ℝ) :=
  univ.pi fun i => Ico ((z i : ℝ) / t) ((z i + 1) / t)

lemma cell_sub (t : ℝ) (z : Fin d → ℤ) : cell t z ⊆ cube t z :=
  pi_mono fun _ _ => Ico_subset_Icc_self

lemma cell_iff {t : ℝ} (ht : 0 < t) (z : Fin d → ℤ) (x : Fin d → ℝ) :
    x ∈ cell t z ↔ ∀ i, z i = ⌊t * x i⌋ := by
  simp only [cell, mem_univ_pi, mem_Ico]
  refine forall_congr' fun i => ?_
  rw [div_le_iff₀ ht, lt_div_iff₀ ht, mul_comm (x i), eq_comm, Int.floor_eq_iff]

lemma cell_vol {t : ℝ} (ht : 0 < t) (z : Fin d → ℤ) :
    volume (cell t z) = ENNReal.ofReal ((1 / t) ^ d) := by
  rw [cell, Real.volume_pi_Ico, ENNReal.ofReal_pow (by positivity)]
  simp [← sub_div]

lemma cells_vol {t : ℝ} (ht : 0 < t) (F : Finset (Fin d → ℤ)) :
    volume (⋃ z ∈ F, cell t z) = F.card * ENNReal.ofReal ((1 / t) ^ d) := by
  rw [measure_biUnion_finset]
  · simp [cell_vol ht]
  · intro z _ z' _ hne
    refine disjoint_left.mpr fun x h1 h2 => hne (funext fun i => ?_)
    rw [(cell_iff ht z x).mp h1 i, (cell_iff ht z' x).mp h2 i]
  · exact fun z _ => MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma cube_dist {t : ℝ} {z : Fin d → ℤ} (ht : 0 < t) {x y : Fin d → ℝ} (hx : x ∈ cube t z)
    (hy : y ∈ cube t z) : dist x y ≤ 1 / t := by
  rw [dist_pi_le_iff (by positivity)]
  intro i
  have := Real.dist_le_of_mem_Icc (hx i trivial) (hy i trivial)
  rwa [← sub_div, add_sub_cancel_left] at this

lemma corner_mem {t : ℝ} (ht : 0 < t) (z : Fin d → ℤ) : (fun i => (z i : ℝ) / t) ∈ cell t z := by
  rw [cell_iff ht]
  intro i
  rw [mul_div_cancel₀ _ ht.ne', Int.floor_intCast]

/-- A cube that meets the closed set `Q` is contained in `Q` or contains a boundary point. -/
lemma cube_or {t : ℝ} {z : Fin d → ℤ} {Q : Set (Fin d → ℝ)} (hQ : IsClosed Q)
    (h : (cube t z ∩ Q).Nonempty) : cube t z ⊆ Q ∨ (cube t z ∩ frontier Q).Nonempty := by
  by_contra! hn
  obtain ⟨h1, h2⟩ := hn
  have conn : IsPreconnected (cube t z) := (convex_pi fun _ _ => convex_Icc _ _).isPreconnected
  have hin : ∀ x ∈ cube t z, x ∈ Q → x ∈ interior Q := fun x hx hxQ => by
    by_contra hn
    have : x ∈ cube t z ∩ frontier Q := ⟨hx, subset_closure hxQ, hn⟩
    rw [h2] at this; exact this
  obtain ⟨p, hp, hpQ⟩ := h
  obtain ⟨q, hq, hqQ⟩ := not_subset.mp h1
  obtain ⟨x, -, hx1, hx2⟩ := conn (interior Q) Qᶜ isOpen_interior hQ.isOpen_compl
    (fun x hx => (em (x ∈ Q)).imp (hin x hx) id) ⟨p, hp, hin p hp hpQ⟩ ⟨q, hq, hqQ⟩
  exact hx2 (interior_subset hx1)

/-- Step 2: for a compact set whose boundary has the volume `0`, the number of lattice points in
`tQ`, divided by `tᵈ`, tends to the volume. -/
theorem count_tendsto {Q : Set (Fin d → ℝ)} (hQ : IsCompact Q) (h0 : volume (frontier Q) = 0) :
    Tendsto (fun t : ℕ => (pts ((t : ℝ) • Q) : ℝ) / (t : ℝ) ^ d) atTop (𝓝 (volume.real Q)) := by
  classical
  have hfr : IsCompact (frontier Q) := hQ.of_isClosed_subset isClosed_frontier
    hQ.isClosed.frontier_subset
  let Nt (k : ℕ) : Set (Fin d → ℝ) := Metric.cthickening (1 / ((k : ℝ) + 1)) (frontier Q)
  -- the volumes of the sets `N_t` tend to `0`
  have fin0 : volume (Nt 0) ≠ ∞ := hfr.cthickening.measure_lt_top.ne
  have anti : Antitone Nt := fun i j hij => Metric.cthickening_mono (by gcongr) _
  have hinter : ⋂ k, Nt k = frontier Q := by
    refine Subset.antisymm (fun x hx => ?_) (subset_iInter fun k =>
      Metric.self_subset_cthickening _)
    rw [← isClosed_frontier.closure_eq, Metric.closure_eq_iInter_cthickening]
    refine mem_iInter₂.mpr fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    exact Metric.cthickening_mono hk.le _ (mem_iInter.mp hx k)
  have lim := MeasureTheory.Continuity.above (μ := volume)
    (fun k => Metric.isClosed_cthickening.measurableSet) anti fin0
  rw [hinter, h0] at lim
  have lim' : Tendsto (fun k => volume.real (Nt k)) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim
    rwa [ENNReal.toReal_zero] at this
  -- the estimate for `t = k + 1`
  have key : ∀ k : ℕ, |(pts (((k + 1 : ℕ) : ℝ) • Q) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ d - volume.real Q| ≤
      volume.real (Nt k) := by
    intro k
    set t : ℝ := ((k + 1 : ℕ) : ℝ) with htdef
    have ht : 0 < t := by positivity
    have ht' : (k : ℝ) + 1 = t := by simp [htdef]
    let W : Set (Fin d → ℤ) := {z | (fun i => (z i : ℝ) / t) ∈ Q}
    let A : Set (Fin d → ℤ) := {z | cube t z ⊆ Q}
    let B : Set (Fin d → ℤ) := {z | (cube t z ∩ frontier Q).Nonempty}
    have hWpts : (((t • Q) ∩ lat d).ncard) = W.ncard := by
      have inj : Function.Injective (fun (z : Fin d → ℤ) i => (z i : ℝ)) := fun a b hab =>
        funext fun i => Int.cast_injective (congrFun hab i)
      rw [← ncard_image_of_injective W inj]
      congr 1
      ext x
      constructor
      · rintro ⟨hx, hl⟩
        choose m hm using hl
        have hm : (fun i => (m i : ℝ)) = x := funext hm
        refine ⟨m, ?_, hm⟩
        obtain ⟨y, hy, rfl⟩ := hx
        have : (fun i => (m i : ℝ) / t) = y := by
          funext i
          have := congrFun hm i
          simp only [Pi.smul_apply, smul_eq_mul] at this
          rw [this, mul_div_cancel_left₀ _ ht.ne']
        change (fun i => (m i : ℝ) / t) ∈ Q
        rwa [this]
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨_, hz, by funext i; simp [mul_div_cancel₀ _ ht.ne']⟩, fun i => ⟨z i, rfl⟩⟩
    -- all three sets are finite
    have finbd : ∀ (X : Set (Fin d → ℝ)) (_ : Bornology.IsBounded X),
        {z : Fin d → ℤ | (cube t z ∩ X).Nonempty}.Finite := by
      intro X hX
      obtain ⟨R, hR⟩ := hX.exists_norm_le
      let c := ⌈t * R + 1⌉
      refine (Set.Finite.pi fun _ : Fin d => finite_Icc (-c) c).subset ?_
      rintro z ⟨x, hx, hxX⟩ i -
      have h1 := hx i trivial
      have h2 := abs_le.mp ((norm_le_pi_norm x i).trans (hR x hxX))
      have h3 := (div_le_iff₀ ht).mp h1.1
      have h4 := (le_div_iff₀ ht).mp h1.2
      have h5 := Int.le_ceil (t * R + 1)
      have h6 : x i * t ≤ t * R := by nlinarith
      have h7 : -(t * R) ≤ x i * t := by nlinarith
      constructor
      · have : (-(c : ℝ)) ≤ z i := by linarith
        exact_mod_cast this
      · have : (z i : ℝ) ≤ c := by linarith
        exact_mod_cast this
    have corner : ∀ z : Fin d → ℤ, (fun i => (z i : ℝ) / t) ∈ cube t z := fun z =>
      cell_sub t z (corner_mem ht z)
    have fW : W.Finite := (finbd Q hQ.isBounded).subset fun z hz => ⟨_, corner z, hz⟩
    have hAW : A ⊆ W := fun z hz => hz (corner z)
    have fA := fW.subset hAW
    have fB : B.Finite := finbd _ hfr.isBounded
    have hWAB : W ⊆ A ∪ B := fun z hz => cube_or hQ.isClosed ⟨_, corner z, hz⟩
    let e := (1 / t) ^ d
    have he : 0 < e := by positivity
    have fQ : volume Q ≠ ∞ := hQ.measure_lt_top.ne
    have fN : volume (Nt k) ≠ ∞ := hfr.cthickening.measure_lt_top.ne
    have toR : ∀ F : Finset (Fin d → ℤ), volume.real (⋃ z ∈ F, cell t z) = F.card * e := by
      intro F
      rw [Measure.real, cells_vol ht, ENNReal.toReal_mul, ENNReal.toReal_ofReal he.le]
      simp
    -- `a e ≤ vol Q ≤ (a + b) e` and `b e ≤ vol N`
    have e1 : (fA.toFinset.card : ℝ) * e ≤ volume.real Q := by
      rw [← toR]
      refine measureReal_mono (iUnion₂_subset fun z hz => ?_) fQ
      exact (cell_sub t z).trans (fA.mem_toFinset.mp hz)
    have e2 : volume.real Q ≤ ((fA.toFinset ∪ fB.toFinset).card : ℝ) * e := by
      rw [← toR]
      refine measureReal_mono (fun x hx => ?_) ?_
      · have hc : x ∈ cell t (fun i => ⌊t * x i⌋) := (cell_iff ht _ x).mpr fun i => rfl
        refine mem_iUnion₂.mpr ⟨_, ?_, hc⟩
        rw [Finset.mem_union, fA.mem_toFinset, fB.mem_toFinset]
        exact cube_or hQ.isClosed ⟨x, cell_sub t _ hc, hx⟩
      · rw [cells_vol ht]; exact ENNReal.mul_ne_top (by simp) (by simp)
    have e3 : (fB.toFinset.card : ℝ) * e ≤ volume.real (Nt k) := by
      rw [← toR]
      refine measureReal_mono (iUnion₂_subset fun z hz x hx => ?_) fN
      obtain ⟨y, hy, hyf⟩ := fB.mem_toFinset.mp hz
      refine Metric.mem_cthickening_of_dist_le x y _ _ hyf ?_
      rw [ht']
      exact cube_dist ht (cell_sub t z hx) hy
    have c1 : fA.toFinset.card ≤ W.ncard := by
      rw [← ncard_eq_toFinset_card A fA]; exact ncard_le_ncard hAW fW
    have c2 : W.ncard ≤ fA.toFinset.card + fB.toFinset.card := by
      rw [← ncard_eq_toFinset_card A fA, ← ncard_eq_toFinset_card B fB]
      exact (ncard_le_ncard hWAB (fA.union fB)).trans (ncard_union_le A B)
    have c3 : (fA.toFinset ∪ fB.toFinset).card ≤ fA.toFinset.card + fB.toFinset.card :=
      Finset.card_union_le _ _
    have c1' : (fA.toFinset.card : ℝ) ≤ W.ncard := by exact_mod_cast c1
    have c2' : (W.ncard : ℝ) ≤ fA.toFinset.card + fB.toFinset.card := by exact_mod_cast c2
    have c3' : ((fA.toFinset ∪ fB.toFinset).card : ℝ) ≤ fA.toFinset.card + fB.toFinset.card := by
      exact_mod_cast c3
    have hdiv : (pts (t • Q) : ℝ) / t ^ d = W.ncard * e := by
      rw [pts, hWpts]; simp [e, div_eq_mul_inv]
    rw [hdiv, abs_le]
    constructor <;> nlinarith
  rw [← tendsto_add_atTop_iff_nat 1]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun k => by
    rw [Real.norm_eq_abs]; exact key k) lim'

end Cubes

/-- A polynomial of degree at most `m`, divided by `tᵐ`, tends to its coefficient at `m`. -/
lemma poly_tendsto (q : ℚ[X]) (m : ℕ) (hq : q.natDegree ≤ m) :
    Tendsto (fun t : ℕ => ((q.eval (t : ℚ) : ℚ) : ℝ) / (t : ℝ) ^ m) atTop (𝓝 (q.coeff m : ℝ)) := by
  have h1 : ∀ i ∈ Finset.range (m + 1), Tendsto
      (fun t : ℕ => (q.coeff i : ℝ) * (t : ℝ) ^ i / (t : ℝ) ^ m) atTop
      (𝓝 (if i = m then (q.coeff m : ℝ) else 0)) := by
    intro i hi
    split_ifs with h
    · subst h
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      have : (t : ℝ) ≠ 0 := by positivity
      field_simp
    · have hi : i < m := by have := Finset.mem_range.mp hi; omega
      have := ((tendsto_pow_div_pow_atTop_zero (𝕜 := ℝ) hi).comp
        tendsto_natCast_atTop_atTop).const_mul (q.coeff i : ℝ)
      rw [mul_zero] at this
      exact this.congr fun t => by simp [mul_div_assoc]
  have := tendsto_finsetSum _ h1
  rw [Finset.sum_ite_eq' _ _ _, ite_eq_left (Finset.self_mem_range_succ m)] at this
  refine this.congr fun t => ?_
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hq)]
  push_cast
  rw [Finset.sum_div]

/-- Step 2, part (a), for every choice. -/
theorem coeff_eq_volume {P : Set (Fin n → ℝ)} (hP : IsLatticePolytope P) {v : Fin n → ℝ}
    {ψ : Dir P ≃ₗ[ℝ] (Fin (pdim P) → ℝ)} (h : IsChoice P v ψ) :
    volume (shadow P v ψ) = ENNReal.ofReal ((ehr P).coeff (pdim P) : ℝ) ∧
    volume.real (shadow P v ψ) = ((ehr P).coeff (pdim P) : ℝ) := by
  obtain ⟨T, hT, hs⟩ := shadow_hull hP (extremePoints_subset h.1) ψ
  have hTn : T.Nonempty := by
    rw [← convexHull_nonempty_iff (𝕜 := ℝ), ← hs]
    exact ⟨ψ 0, 0, by simpa using extremePoints_subset h.1, rfl⟩
  have hc : IsCompact (shadow P v ψ) := hs ▸ hT.isCompact_convexHull ℝ
  have l1 := count_tendsto hc (by rw [hs]; exact frontier_null hT hTn)
  obtain ⟨-, -, -, -, hval, -, hdeg, -⟩ := Ehrhart.ehrhart hP
  have l2 := poly_tendsto (ehr P) (pdim P) hdeg.le
  have e := tendsto_nhds_unique l1 (l2.congr fun t => by
    rw [← hval t, L_shadow hP h t, Rat.cast_natCast])
  refine ⟨?_, e⟩
  rw [← e, Measure.real, ENNReal.ofReal_toReal hc.measure_lt_top.ne]

theorem coeff_eq_latVol {P : Set (Fin n → ℝ)} (hP : IsLatticePolytope P) :
    ((ehr P).coeff (pdim P) : ℝ) = latVol P := by
  have hex : ∃ c : (Fin n → ℝ) × (Dir P ≃ₗ[ℝ] (Fin (pdim P) → ℝ)), IsChoice P c.1 c.2 := by
    obtain ⟨v, ψ, h⟩ := exists_choice hP
    exact ⟨(v, ψ), h⟩
  rw [latVol, dite_eq_left hex]
  exact (coeff_eq_volume hP hex.choose_spec).2.symm

/-- For `d = n` the leading coefficient is the usual volume. -/
theorem coeff_full {P : Set (Fin n → ℝ)} (hP : IsLatticePolytope P) (hd : pdim P = n) :
    ((ehr P).coeff n : ℝ) = volume.real P := by
  obtain ⟨-, -, -, -, hval, -, hdeg, -⟩ := Ehrhart.ehrhart hP
  have l2 := poly_tendsto (ehr P) n (hdeg.trans hd).le
  have nul : volume (frontier P) = 0 := by
    obtain ⟨S, hS, -, rfl⟩ := hP
    exact frontier_null S.finite_toSet (Finset.coe_nonempty.mpr hS)
  refine (tendsto_nhds_unique (count_tendsto hP.compact nul) (l2.congr fun t => ?_)).symm
  rw [← hval t, Rat.cast_natCast, L]

end Arche.Lessons.LatticePolytopes.Volume
