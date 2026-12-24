import Arche.Lessons.Manifolds.BoundaryEnds
import Mathlib.Geometry.Manifold.Instances.Icc

/-! Step 3 of `geo.manifolds.one-manifolds-boundary.proof`, first half: the parameter of the inner
part is continued to the boundary points, and it is a diffeomorphism to an interval. -/

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Arche.Lessons.Manifolds.BoundaryParameter
open UnitLength OneManifolds BoundaryEnds

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]

variable (M) in
/-- A diffeomorphism from `M` to the interval `J`, with its inverse, as maps to and from `ℝ`. -/
structure Param (J : Set ℝ) where
  F : M → ℝ
  G : ℝ → M
  smooth : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ F
  smooth_inv : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ G J
  maps : ∀ x, F x ∈ J
  left : ∀ x, G (F x) = x
  right : ∀ t ∈ J, F (G t) = t

namespace Param
variable {J J' : Set ℝ}

/-- Change of the parameter. -/
def change (P : Param M J) (h k : ℝ → ℝ) (sh : ContDiffOn ℝ ∞ h J) (sk : ContDiffOn ℝ ∞ k J')
    (mh : MapsTo h J J') (mk : MapsTo k J' J) (l : LeftInvOn k h J) (r : LeftInvOn h k J') :
    Param M J' where
  F := h ∘ P.F
  G := P.G ∘ k
  smooth := sh.contMDiffOn.comp_contMDiff P.smooth P.maps
  smooth_inv := P.smooth_inv.comp sk.contMDiffOn mk
  maps := fun x => mh (P.maps x)
  left := fun x => by
    change P.G (k (h (P.F x))) = x
    rw [l (P.maps x), P.left]
  right := fun t ht => by
    change h (P.F (P.G (k t))) = t
    rw [P.right _ (mk ht), r ht]

theorem range_eq (P : Param M J) : range P.F = J := by
  ext t
  exact ⟨by rintro ⟨x, rfl⟩; exact P.maps x, fun ht => ⟨_, P.right t ht⟩⟩

theorem compact [CompactSpace M] (P : Param M J) : IsCompact J :=
  P.range_eq ▸ isCompact_range P.smooth.continuous

theorem compactSpace (P : Param M J) (h : IsCompact J) : CompactSpace M := by
  refine ⟨?_⟩
  have : P.G '' J = univ := eq_univ_of_forall fun x => ⟨_, P.maps x, P.left x⟩
  exact this ▸ h.image_of_continuousOn P.smooth_inv.continuousOn

/-- The diffeomorphism to `[0, 1]` as a manifold with boundary. -/
noncomputable def closed (P : Param M (Icc 0 1)) : M ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ Icc (0 : ℝ) 1 where
  toFun x := ⟨P.F x, P.maps x⟩
  invFun t := P.G t
  left_inv := P.left
  right_inv t := Subtype.ext (P.right t t.2)
  contMDiff_toFun := contMDiff_iff_comp_subtypeVal_Icc.mpr
    ⟨P.smooth.continuous.subtype_mk _, P.smooth⟩
  contMDiff_invFun := P.smooth_inv.comp_contMDiff contMDiff_subtypeVal_Icc fun t => t.2

end Param

/-- The interval `[0, 1)`, an open part of the manifold with boundary `[0, 1]`. -/
def halfOpen : Opens (Icc (0 : ℝ) 1) :=
  ⟨{t | (t : ℝ) < 1}, isOpen_lt continuous_subtypeVal continuous_const⟩

/-- The diffeomorphism to `[0, 1)`. -/
noncomputable def Param.half (P : Param M (Ico 0 1)) : M ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ halfOpen where
  toFun x := ⟨⟨P.F x, Ico_subset_Icc_self (P.maps x)⟩, (P.maps x).2⟩
  invFun t := P.G t.1
  left_inv := P.left
  right_inv t := Subtype.ext (Subtype.ext (P.right _ ⟨t.1.2.1, t.2⟩))
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff halfOpen _).mp
    (contMDiff_iff_comp_subtypeVal_Icc.mpr ⟨P.smooth.continuous.subtype_mk _, P.smooth⟩)
  contMDiff_invFun := P.smooth_inv.comp_contMDiff
    (contMDiff_subtypeVal_Icc.comp contMDiff_subtypeVal) fun t => ⟨t.1.2.1, t.2⟩

/-! ### Step 3: the ends are put back -/

section
variable [IsManifold (𝓡∂ 1) ∞ M] {L : Len M (𝓡∂ 1)} {C₀ : UnitChart L}

open Classical in
/-- The parameter of the inner chart, continued to the boundary points by their ends. -/
noncomputable def whole (X : ∀ p ∈ (𝓡∂ 1).boundary M, EndAt C₀ p) (x : M) : ℝ :=
  if h : x ∈ (𝓡∂ 1).boundary M then (X x h).e else C₀.σ x

variable {X : ∀ p ∈ (𝓡∂ 1).boundary M, EndAt C₀ p}

omit [IsManifold (𝓡∂ 1) ∞ M] in
theorem whole_boundary {p : M} (hp : p ∈ (𝓡∂ 1).boundary M) : whole X p = (X p hp).e :=
  dite_eq_left hp

omit [IsManifold (𝓡∂ 1) ∞ M] in
theorem whole_inner {x : M} (hx : x ∈ (𝓡∂ 1).interior M) : whole X x = C₀.σ x :=
  dite_eq_right fun h => not_both h hx

omit [IsManifold (𝓡∂ 1) ∞ M] in
/-- In the chart around the boundary point `p` the parameter is `e ± σ`. -/
theorem whole_near {p : M} (hp : p ∈ (𝓡∂ 1).boundary M) (Y : EndAt C₀ p) (hY : Y = X p hp)
    {x : M} (hx : x ∈ Y.C.U) : whole X x = Y.s * Y.C.σ x + Y.e := by
  by_cases e : x = p
  · subst e
    rw [whole_boundary hp, ← hY, Y.zero, mul_zero, zero_add]
  · have : x ∈ Y.C.U \ {p} := ⟨hx, e⟩
    rw [punctured Y.K_eq Y.mem Y.zero] at this
    obtain ⟨r, hr, h⟩ := this
    obtain ⟨n1, n2⟩ := Y.near r hr
    rw [whole_inner (Y.inner x hx e), ← h, Y.C.right (Y.K_eq ▸ ⟨hr.1.le, hr.2⟩), ← n2, C₀.right n1]

omit [IsManifold (𝓡∂ 1) ∞ M] in
theorem whole_side (hU : C₀.U = (𝓡∂ 1).interior M) {p : M} (Y : EndAt C₀ p) (x : M) :
    0 ≤ Y.s * (whole X x - Y.e) := by
  rcases (𝓡∂ 1).isInteriorPoint_or_isBoundaryPoint x with h | h
  · rw [whole_inner h]
    exact (Y.side _ (C₀.maps (hU ▸ h))).le
  · rw [whole_boundary h]
    exact Y.side_end _

omit [IsManifold (𝓡∂ 1) ∞ M] in
theorem whole_injective [T2Space M] (hU : C₀.U = (𝓡∂ 1).interior M) :
    Function.Injective (whole X) := by
  intro x y e
  rcases (𝓡∂ 1).isInteriorPoint_or_isBoundaryPoint x with h | h <;>
    rcases (𝓡∂ 1).isInteriorPoint_or_isBoundaryPoint y with h' | h'
  · rw [whole_inner h, whole_inner h'] at e
    exact C₀.left.injOn (hU ▸ h) (hU ▸ h') e
  · rw [whole_inner h, whole_boundary h'] at e
    exact ((X y h').away (e ▸ C₀.maps (hU ▸ h))).elim
  · rw [whole_boundary h, whole_inner h'] at e
    exact ((X x h).away (e ▸ C₀.maps (hU ▸ h'))).elim
  · rw [whole_boundary h, whole_boundary h'] at e
    refine (X x h).unique (X y h') ?_
    -- a small parameter at the common end lies on the positive side of both
    obtain ⟨r, r0, r1⟩ := exists_between (X x h).pos
    have a := (X y h').side _ ((X x h).near r ⟨r0, r1⟩).1
    rw [← e, add_sub_cancel_right] at a
    rcases (X x h).sign with s | s <;> rcases (X y h').sign with s' | s' <;>
      rw [s, s'] at a ⊢ <;> linarith

/-- The continued parameter is a diffeomorphism from `M` to the interval with the ends. -/
theorem whole_param [T2Space M] [Nonempty M] (hU : C₀.U = (𝓡∂ 1).interior M) (oK : IsOpen C₀.K) :
    ∃ P : Param M (range (whole X)), P.F = whole X := by
  have inj := whole_injective (X := X) hU
  let G := Function.invFun (whole X)
  have l : ∀ x, G (whole X x) = x := Function.leftInverse_invFun inj
  have r : ∀ t ∈ range (whole X), whole X (G t) = t := fun t ht => Function.invFun_eq ht
  refine ⟨⟨whole X, G, fun x => ?_, ?_, mem_range_self, l, r⟩, rfl⟩
  · rcases (𝓡∂ 1).isInteriorPoint_or_isBoundaryPoint x with h | h
    · refine ((C₀.smooth x (hU ▸ h)).contMDiffAt (C₀.openU.mem_nhds (hU ▸ h))).congr_of_eventuallyEq ?_
      filter_upwards [inner_open.mem_nhds h] with y hy using whole_inner hy
    · let Y := X x h
      have a := (Y.C.smooth x Y.mem).contMDiffAt (Y.C.openU.mem_nhds Y.mem)
      have b : ContDiff ℝ ∞ fun r => Y.s * r + Y.e := by fun_prop
      refine (b.contMDiff.contMDiffAt.comp x a).congr_of_eventuallyEq ?_
      filter_upwards [Y.C.openU.mem_nhds Y.mem] with y hy using whole_near h Y rfl hy
  · rintro _ ⟨x, rfl⟩
    rcases (𝓡∂ 1).isInteriorPoint_or_isBoundaryPoint x with h | h
    · have k : whole X x ∈ C₀.K := whole_inner (X := X) h ▸ C₀.maps (hU ▸ h)
      refine (((C₀.smooth_inv _ k).contMDiffAt (oK.mem_nhds k)).congr_of_eventuallyEq
        ?_).contMDiffWithinAt
      filter_upwards [oK.mem_nhds k] with t ht
      have := l (C₀.τ t)
      rwa [whole_inner (hU ▸ C₀.maps_inv ht), C₀.right ht] at this
    · let Y := X x h
      have wx : whole X x = Y.e := whole_boundary h
      let u : ℝ → ℝ := fun t => Y.s * (t - Y.e)
      have su : ContDiff ℝ ∞ u := by fun_prop
      have ux : u (whole X x) = 0 := by simp [u, wx]
      have k : u (whole X x) ∈ Y.C.K := by rw [ux, Y.K_eq]; exact ⟨le_rfl, Y.pos⟩
      let N : Set ℝ := range (whole X) ∩ u ⁻¹' Iio Y.δ
      have m : MapsTo u N Y.C.K := by
        rintro _ ⟨⟨y, rfl⟩, hy⟩
        rw [Y.K_eq]
        exact ⟨whole_side hU Y y, hy⟩
      have nN : N ∈ 𝓝[range (whole X)] (whole X x) :=
        inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
          ((isOpen_Iio.preimage su.continuous).mem_nhds (by rw [mem_preimage, ux]; exact Y.pos)))
      have xN : whole X x ∈ N := mem_of_mem_nhdsWithin (mem_range_self x) nN
      have c : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (Y.C.τ ∘ u) N (whole X x) :=
        (Y.C.smooth_inv.comp su.contMDiff.contMDiffOn m) _ xN
      have e : ∀ t ∈ N, G t = (Y.C.τ ∘ u) t := by
        intro t ht
        rw [← l ((Y.C.τ ∘ u) t)]
        change G t = G (whole X (Y.C.τ (u t)))
        rw [whole_near h Y rfl (Y.C.maps_inv (m ht)), Y.C.right (m ht)]
        congr 1
        simp only [u]
        linear_combination (Y.e - t) * Y.ss
      exact (c.congr e (e _ xN)).mono_of_mem_nhdsWithin nN

end

end Arche.Lessons.Manifolds.BoundaryParameter
