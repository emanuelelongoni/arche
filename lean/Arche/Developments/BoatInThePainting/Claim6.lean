import Arche.Lessons.First.G1Infinity.LinesTwo
import Arche.Lessons.First.G1Affine.LinesWitnesses

set_option autoImplicit false

namespace Arche.Developments.BoatInThePainting.Claim6

open scoped LinearAlgebra.Projectivization
open Projectivization Arche.Lessons.First.G1Infinity.Lines Arche.Lessons.First.G1Infinity.LinesTwo
open Arche.Lessons.First

/-!
Certificate for the claim `m6` of `dev.geo.infinity.frames.boat-in-the-painting`, the argument in
"What if nobody says that it is a projective map?".

The definitions and the first steps are those of the certificate of `geo.infinity.lines`: `flat U`
is the set of the points of `ℙ(W)` that lie in the subspace `U`, a line is `flat U` with
`dim U = 2`, and `KeepsLines f` says that the image of every line is a line. If `U` is the kernel of
the linear map `l` and `l(w) = 1`, then `pt u = ℝ (w + u)` for `u` in `U`.
-/

/-- A projective map comes from a linear bijection. -/
def IsProjective {K W W' : Type*} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup W']
    [Module K W'] (f : ℙ K W → ℙ K W') : Prop :=
  ∃ A : W ≃ₗ[K] W', f = Projectivization.map A.toLinearMap A.injective

/-- What is left of `ℙ(W)` without the line `ℓ = flat (ker l)` is an affine plane: `ker l` has the
dimension 2, the map `u ↦ ℝ (w + u)` is a bijection from `ker l` to the complement of `ℓ`, and the
lines of the affine plane `ker l` are exactly the lines of `ℙ(W)` other than `ℓ`, without their
points on `ℓ`. -/
def IsAffinePlane {W : Type*} [AddCommGroup W] [Module ℝ W] {l : W →ₗ[ℝ] ℝ} {w : W}
    (hlw : l w = 1) : Prop :=
  Module.finrank ℝ (LinearMap.ker l) = 2 ∧
    Set.BijOn (pt hlw) Set.univ (flat (LinearMap.ker l))ᶜ ∧
    ∀ t : Set (LinearMap.ker l), G1Affine.Lines.IsLine ℝ t ↔
      ∃ s : Set (ℙ ℝ W), IsLine ℝ s ∧ s ≠ flat (LinearMap.ker l) ∧ t = pt hlw ⁻¹' s

section OneSpace
variable {W : Type*} [AddCommGroup W] [Module ℝ W]

theorem flat_injective {U U' : Submodule ℝ W} (h : flat U = flat U') : U = U' := by
  ext x
  by_cases hx : x = 0
  · simp [hx]
  · rw [← mk_mem_flat hx, h, mk_mem_flat hx]

theorem isAffinePlane {l : W →ₗ[ℝ] ℝ} {w : W} (hlw : l w = 1)
    (hU : Module.finrank ℝ (LinearMap.ker l) = 2) : IsAffinePlane hlw := by
  refine ⟨hU, ⟨fun u _ => pt_notMem hlw u, (pt_injective hlw).injOn, fun p hp => ?_⟩, fun t => ?_⟩
  · obtain ⟨u, hu⟩ := exists_pt hlw hp
    exact ⟨u, trivial, hu⟩
  constructor
  · rintro ⟨P, d, hd, rfl⟩
    refine ⟨_, ⟨_, finrank_pair (indep_dir hlw P hd), rfl⟩, fun h => ?_, ?_⟩
    · refine pt_notMem hlw P ?_
      rw [← h, pt_mem_line]
      exact G1Affine.Lines.self_mem_line P d
    · ext u
      rw [Set.mem_preimage, pt_mem_line]
  · rintro ⟨_, ⟨S, hS, rfl⟩, hne, rfl⟩
    -- the line has a point outside `ℓ`
    obtain ⟨x, hxS, hx⟩ : ∃ x ∈ S, x ∉ LinearMap.ker l := by
      by_contra! h
      have : FiniteDimensional ℝ (LinearMap.ker l) := Module.finite_of_finrank_pos (by omega)
      exact hne (by rw [Submodule.eq_of_le_of_finrank_eq h (hS.trans hU.symm)])
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hx (Submodule.zero_mem _)
    obtain ⟨P, hP⟩ := exists_pt hlw (p := mk ℝ x hx0) (by rwa [mk_mem_flat])
    obtain ⟨d, hd, rfl⟩ := exists_dir hlw hS (P := P) (by rwa [hP, mk_mem_flat])
    refine ⟨P, d, hd, ?_⟩
    ext u
    rw [Set.mem_preimage, pt_mem_line]

/-- A plane through 0 in a space of dimension 3 is the kernel of a linear map `l`. -/
theorem exists_height (hW : Module.finrank ℝ W = 3) {U : Submodule ℝ W}
    (hU : Module.finrank ℝ U = 2) : ∃ (l : W →ₗ[ℝ] ℝ) (w : W), LinearMap.ker l = U ∧ l w = 1 := by
  have : FiniteDimensional ℝ W := Module.finite_of_finrank_pos (by omega)
  have h1 : U < ⊤ := by
    refine lt_top_iff_ne_top.2 fun h => ?_
    rw [h, finrank_top] at hU
    omega
  obtain ⟨l, hl0, hl⟩ := Submodule.exists_le_ker_of_lt_top U h1
  obtain ⟨v, hv⟩ : ∃ v, l v ≠ 0 := by
    by_contra! h
    exact hl0 (LinearMap.ext h)
  have h2 : Module.finrank ℝ (LinearMap.ker l) < 3 := by
    rw [← hW]
    refine Submodule.finrank_lt fun h => hv ?_
    rw [← LinearMap.mem_ker, h]
    trivial
  refine ⟨l, (l v)⁻¹ • v, (Submodule.eq_of_le_of_finrank_le hl (by omega)).symm, ?_⟩
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]

/-- Each point `ℝ x` of `ℓ` is the common point of `ℓ` and the line through the two points `ℝ w` and
`ℝ (w + x)` outside `ℓ`. -/
theorem common_point {l : W →ₗ[ℝ] ℝ} {w : W} (hlw : l w = 1) (u : LinearMap.ker l)
    (hu : (u : W) ≠ 0) :
    LinearIndependent ℝ ![w + ((0 : LinearMap.ker l) : W), w + (u : W)] ∧
      flat (LinearMap.ker l) ∩ flat (Submodule.span ℝ {w + ((0 : LinearMap.ker l) : W), w + (u : W)})
        = {mk ℝ (u : W) hu} := by
  constructor
  · rw [indep_iff (ne_zero_of_height hlw 0) (ne_zero_of_height hlw u)]
    exact (pt_injective hlw).ne fun e => hu (by rw [← e]; rfl)
  ext p
  induction p with | h z hz =>
  rw [Set.mem_inter_iff, mk_mem_flat, mk_mem_flat, Submodule.mem_span_pair, Set.mem_singleton_iff,
    mk_eq_mk_iff']
  constructor
  · rintro ⟨h0, a, b, rfl⟩
    rw [LinearMap.mem_ker, map_add, map_smul, map_smul, height_one hlw, height_one hlw, smul_eq_mul,
      smul_eq_mul, mul_one, mul_one] at h0
    refine ⟨b, ?_⟩
    rw [eq_neg_of_add_eq_zero_left h0, Submodule.coe_zero]
    module
  · rintro ⟨a, rfl⟩
    refine ⟨Submodule.smul_mem _ a u.2, -a, a, ?_⟩
    rw [Submodule.coe_zero]
    module

end OneSpace

section TwoSpaces
variable {W W' : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup W'] [Module ℝ W']

/-- A projective map is a bijection and sends lines to lines. -/
theorem projective_keeps {f : ℙ ℝ W → ℙ ℝ W'} (h : IsProjective f) :
    Function.Bijective f ∧ KeepsLines f := by
  obtain ⟨A, rfl⟩ := h
  refine ⟨⟨map_injective _ A.injective, fun p => ?_⟩, ?_⟩
  · induction p with | h x hx =>
    exact ⟨mk ℝ (A.symm x) (by simpa using hx), by simp [map_mk]⟩
  · rintro _ ⟨U, hU, rfl⟩
    refine ⟨U.map A.toLinearMap, (LinearEquiv.finrank_map_eq A U).trans hU, ?_⟩
    ext p
    induction p with | h x hx =>
    rw [mk_mem_flat]
    constructor
    · rintro ⟨q, hq, h⟩
      induction q with | h y hy =>
      rw [map_mk, mk_eq_mk_iff'] at h
      obtain ⟨a, ha⟩ := h
      rw [mk_mem_flat] at hq
      by_cases ha0 : a = 0
      · subst ha0
        rw [zero_smul] at ha
        exact absurd (A.injective (ha.symm.trans (map_zero _).symm)) hy
      · refine ⟨a⁻¹ • y, U.smul_mem _ hq, ?_⟩
        rw [map_smul, ← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]
    · rintro ⟨y, hy, rfl⟩
      have hy0 : y ≠ 0 := by
        rintro rfl
        simp at hx
      exact ⟨mk ℝ y hy0, (mk_mem_flat hy0).2 hy, map_mk _ _ _ _⟩

/-- Two such machines that agree outside the line `ℓ` agree on every line through two points outside
`ℓ`, and so also in the common point of `ℓ` and this line. -/
theorem agree {f g : ℙ ℝ W → ℙ ℝ W'} (hf : Function.Bijective f) (hfl : KeepsLines f)
    (hg : Function.Bijective g) (hgl : KeepsLines g) {l : W →ₗ[ℝ] ℝ} {w : W} (hlw : l w = 1)
    (h : ∀ u, f (pt hlw u) = g (pt hlw u)) :
    (∀ p ∈ flat (LinearMap.ker l), ∃ s, IsLine ℝ s ∧ flat (LinearMap.ker l) ∩ s = {p} ∧
      f '' s = g '' s) ∧ f = g := by
  have h1 : f '' (flat (LinearMap.ker l))ᶜ = g '' (flat (LinearMap.ker l))ᶜ := by
    refine Set.image_congr fun p hp => ?_
    obtain ⟨u, rfl⟩ := exists_pt hlw hp
    exact h u
  have h2 : f '' flat (LinearMap.ker l) = g '' flat (LinearMap.ker l) := by
    rwa [Set.image_compl_eq hf, Set.image_compl_eq hg, compl_inj_iff] at h1
  have h3 : ∀ p ∈ flat (LinearMap.ker l), ∃ s, IsLine ℝ s ∧ flat (LinearMap.ker l) ∩ s = {p} ∧
      f '' s = g '' s := by
    intro p hp
    induction p with | h x hx =>
    rw [mk_mem_flat] at hp
    obtain ⟨hi, hs⟩ := common_point hlw ⟨x, hp⟩ hx
    obtain ⟨a, ha, h4⟩ : ∃ a ha, f (pt hlw 0) = mk ℝ a ha := ⟨_, _, (mk_rep _).symm⟩
    obtain ⟨b, hb, h5⟩ : ∃ b hb, f (pt hlw ⟨x, hp⟩) = mk ℝ b hb := ⟨_, _, (mk_rep _).symm⟩
    refine ⟨_, ⟨_, finrank_pair hi, rfl⟩, hs, ?_⟩
    rw [(image_through hf.1 hfl hi h4 h5).2,
      (image_through hg.1 hgl hi ((h _).symm.trans h4) ((h _).symm.trans h5)).2]
  refine ⟨h3, funext fun p => ?_⟩
  by_cases hp : p ∈ flat (LinearMap.ker l)
  · obtain ⟨s, -, hs, hfg⟩ := h3 p hp
    have h4 : f '' {p} = g '' {p} := by
      rw [← hs, Set.image_inter hf.1, Set.image_inter hg.1, h2, hfg]
    simpa using h4
  · obtain ⟨u, rfl⟩ := exists_pt hlw hp
    exact h u

/-- The restriction of `f` to the affine planes is an affine bijection, and it extends to a
projective map. -/
theorem restriction (hW : Module.finrank ℝ W = 3) {f : ℙ ℝ W → ℙ ℝ W'}
    (hf : Function.Bijective f) (hl : KeepsLines f) {l : W →ₗ[ℝ] ℝ} {w : W} (hlw : l w = 1)
    {l' : W' →ₗ[ℝ] ℝ} {w' : W'} (hlw' : l' w' = 1)
    (hU : f '' flat (LinearMap.ker l) = flat (LinearMap.ker l')) :
    ∃ h : LinearMap.ker l → LinearMap.ker l', (∀ u, f (pt hlw u) = pt hlw' (h u)) ∧
      Function.Bijective h ∧ G1Affine.Lines.KeepsLines ℝ ℝ h ∧
      (∃ (g : LinearMap.ker l ≃ₗ[ℝ] LinearMap.ker l') (c : LinearMap.ker l'),
        ∀ u, h u = g u + c) ∧
      ∃ φ : ℙ ℝ W → ℙ ℝ W', IsProjective φ ∧ ∀ u, φ (pt hlw u) = pt hlw' (h u) := by
  have hrank : 3 ≤ Module.rank ℝ W := by
    have : FiniteDimensional ℝ W := Module.finite_of_finrank_pos (by omega)
    rw [← Module.finrank_eq_rank, hW]
    norm_num
  obtain ⟨c, hc⟩ := exists_pt hlw' (p := f (pt hlw 0)) (by
    rw [← hU, hf.1.mem_set_image]
    exact pt_notMem hlw 0)
  have hlw2 : l' (w' + (c : W')) = 1 := height_one hlw' c
  have hpt : ∀ v, pt hlw2 v = pt hlw' (v + c) := fun v => by
    simp only [pt, Submodule.coe_add]
    congr 1
    abel
  obtain ⟨σ, g₀, hb, hadd, hsmul, h1⟩ := step3 hrank (G1Affine.LinesWitnesses.two_lt_of_infinite ℝ)
    hf hl hlw hlw2 hU (by rw [hpt, zero_add, hc])
  rw [G1Affine.LinesConverse.aut_real σ] at hsmul
  let g : LinearMap.ker l ≃ₗ[ℝ] LinearMap.ker l' :=
    LinearEquiv.ofBijective { toFun := g₀, map_add' := hadd, map_smul' := hsmul } hb
  obtain ⟨gb, ga, gs⟩ := step4_map (w' := w' + (c : W')) hlw hlw2 (RingEquiv.refl ℝ) hb hadd hsmul
  let A : W →ₗ[ℝ] W' :=
    { toFun := bigMap hlw (w' + (c : W')) (RingEquiv.refl ℝ) g₀, map_add' := ga, map_smul' := gs }
  refine ⟨fun u => g u + c, fun u => by rw [h1, hpt]; rfl, ?_, ?_, ⟨g, c, fun _ => rfl⟩,
    _, ⟨LinearEquiv.ofBijective A gb, rfl⟩, fun u => ?_⟩
  · exact (Equiv.addRight c).bijective.comp g.bijective
  · rintro _ ⟨P, d, hd, rfl⟩
    refine ⟨g P + c, g d, fun h => hd (g.injective (h.trans (map_zero g).symm)), ?_⟩
    ext R
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨t, by simp [add_assoc]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨t, rfl⟩, by simp [add_assoc]⟩
  · change _ = pt hlw' (g₀ u + c)
    rw [← hpt]
    simp only [pt]
    rw [map_mk]
    congr 1
    have h2 := bigMap_comb (w' := w' + (c : W')) hlw (RingEquiv.refl ℝ) g₀ 1 u
    rw [one_smul, map_one, one_smul] at h2
    exact h2

end TwoSpaces

/-! ### Conjugation over the complex numbers -/

/-- Conjugation of the three coordinates, as a map of vectors. -/
noncomputable def conjVec : (Fin 3 → ℂ) →ₛₗ[starRingEnd ℂ] (Fin 3 → ℂ) where
  toFun v i := starRingEnd ℂ (v i)
  map_add' v w := by ext i; simp
  map_smul' a v := by ext i; simp

theorem conjVec_conjVec (v : Fin 3 → ℂ) : conjVec (conjVec v) = v := by
  ext i
  exact Complex.conj_conj (v i)

theorem conjVec_injective : Function.Injective conjVec := fun v w h => by
  rw [← conjVec_conjVec v, h, conjVec_conjVec]

/-- Conjugation of the coordinates, as a map of points: `[x : y : z]` goes to `[x̄ : ȳ : z̄]`. -/
noncomputable def conjPoint : ℙ ℂ (Fin 3 → ℂ) → ℙ ℂ (Fin 3 → ℂ) := Projectivization.map conjVec conjVec_injective

theorem conjPoint_conjPoint (p : ℙ ℂ (Fin 3 → ℂ)) : conjPoint (conjPoint p) = p := by
  induction p with | h x hx =>
  simp only [conjPoint, map_mk, conjVec_conjVec]

theorem conjPoint_bijective : Function.Bijective conjPoint :=
  Function.Involutive.bijective conjPoint_conjPoint

theorem conjPoint_keepsLines : KeepsLines conjPoint := by
  rintro _ ⟨U, hU, rfl⟩
  obtain ⟨v, w, h, hv, hw⟩ := exists_pair hU
  have h' : LinearIndependent ℂ ![conjVec v, conjVec w] := by
    rw [LinearIndependent.pair_iff] at h ⊢
    intro a b hab
    have h1 := congrArg conjVec hab
    rw [map_add, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, conjVec_conjVec, conjVec_conjVec,
      map_zero] at h1
    simpa using h _ _ h1
  have key : ∀ (a b x : Fin 3 → ℂ), x ∈ Submodule.span ℂ {a, b} →
      conjVec x ∈ Submodule.span ℂ {conjVec a, conjVec b} := by
    intro a b x hx
    obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.1 hx
    rw [map_add, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ]
    exact Submodule.mem_span_pair.2 ⟨_, _, rfl⟩
  refine ⟨_, finrank_pair h', ?_⟩
  rw [eq_span hU h hv hw]
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    induction q with | h x hx =>
    rw [mk_mem_flat] at hq
    rw [conjPoint, map_mk, mk_mem_flat]
    exact key _ _ _ hq
  · intro hp
    refine ⟨conjPoint p, ?_, conjPoint_conjPoint p⟩
    induction p with | h x hx =>
    rw [mk_mem_flat] at hp
    rw [conjPoint, map_mk, mk_mem_flat]
    simpa only [conjVec_conjVec] using key _ _ _ hp

/-- A linear map with the same points would send `(1,0,0)`, `(0,1,0)`, `(1,1,0)` to multiples of
themselves, and so `(1,i,0)` to a multiple of itself, and not of `(1,-i,0)`. -/
theorem conjPoint_not_projective : ¬ IsProjective conjPoint := by
  rintro ⟨A, hA⟩
  have h1 : ∀ x : Fin 3 → ℂ, x ≠ 0 → ∃ a : ℂ, a • A x = conjVec x := by
    intro x hx
    have h2 := congrFun hA (mk ℂ x hx)
    rw [conjPoint, map_mk, map_mk, mk_eq_mk_iff'] at h2
    exact h2
  obtain ⟨a, ha⟩ := h1 ![1, 0, 0] (fun h => by simpa using congrFun h 0)
  obtain ⟨b, hb⟩ := h1 ![0, 1, 0] (fun h => by simpa using congrFun h 1)
  obtain ⟨c, hc⟩ := h1 ![1, 1, 0] (fun h => by simpa using congrFun h 0)
  obtain ⟨d, hd⟩ := h1 ![1, Complex.I, 0] (fun h => by simpa using congrFun h 0)
  have e1 : (![1, 1, 0] : Fin 3 → ℂ) = ![1, 0, 0] + ![0, 1, 0] := by simp
  have e2 : (![1, Complex.I, 0] : Fin 3 → ℂ) = ![1, 0, 0] + Complex.I • ![0, 1, 0] := by simp
  rw [e1, map_add] at hc
  rw [e2, map_add, map_smul] at hd
  have a0 := congrFun ha 0
  have a1 := congrFun ha 1
  have b0 := congrFun hb 0
  have b1 := congrFun hb 1
  have c0 := congrFun hc 0
  have c1 := congrFun hc 1
  have d0 := congrFun hd 0
  have d1 := congrFun hd 1
  simp [conjVec] at a0 a1 b0 b1 c0 c1 d0 d1
  have ha0 : a ≠ 0 := by rintro rfl; simp at a0
  have hb0 : b ≠ 0 := by rintro rfl; simp at b1
  have x1 := a1.resolve_left ha0
  have y0 := b0.resolve_left hb0
  rw [y0] at c0 d0
  rw [x1] at c1 d1
  have hc0 : c ≠ 0 := by rintro rfl; simp at c0
  have hd0 : d ≠ 0 := by rintro rfl; simp at d0
  have h3 : A ![1, 0, 0] 0 = A ![0, 1, 0] 1 := by
    apply mul_left_cancel₀ hc0
    linear_combination c0 - c1
  have h4 : (2 : ℂ) * Complex.I = 0 := by
    linear_combination d1 - Complex.I * d0 + d * Complex.I * h3
  simp at h4

/-- The claim `m6`. -/
theorem certificate :
    -- `f` is a bijection between real projective spaces, the first of them a plane, and it sends
    -- lines to lines
    (∀ {W W' : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup W'] [Module ℝ W'],
      Module.finrank ℝ W = 3 → ∀ f : ℙ ℝ W → ℙ ℝ W', Function.Bijective f → KeepsLines f →
      -- for every line `ℓ = flat U` the image `ℓ' = flat U'` is a line, and what is left of the
      -- first plane goes to what is left of the second
      (∀ U : Submodule ℝ W, Module.finrank ℝ U = 2 →
        ∃ U' : Submodule ℝ W', Module.finrank ℝ U' = 2 ∧ f '' flat U = flat U' ∧
          f '' (flat U)ᶜ = (flat U')ᶜ ∧
          -- both lines can be put at infinity
          (∃ (l : W →ₗ[ℝ] ℝ) (w : W), LinearMap.ker l = U ∧ l w = 1) ∧
          (∃ (l' : W' →ₗ[ℝ] ℝ) (w' : W'), LinearMap.ker l' = U' ∧ l' w' = 1) ∧
          ∀ (l : W →ₗ[ℝ] ℝ) (w : W) (hlw : l w = 1) (l' : W' →ₗ[ℝ] ℝ) (w' : W') (hlw' : l' w' = 1),
            LinearMap.ker l = U → LinearMap.ker l' = U' →
            -- the complements are affine planes
            IsAffinePlane hlw ∧ IsAffinePlane hlw' ∧
            -- the restriction `h` of `f` is a bijection between them that sends lines to lines
            ∃ h : LinearMap.ker l → LinearMap.ker l', (∀ u, f (pt hlw u) = pt hlw' (h u)) ∧
              Function.Bijective h ∧ G1Affine.Lines.KeepsLines ℝ ℝ h ∧
              -- so it is affine
              (∃ (g : LinearMap.ker l ≃ₗ[ℝ] LinearMap.ker l') (c : LinearMap.ker l'),
                ∀ u, h u = g u + c) ∧
              -- it extends to a projective map `φ`
              ∃ φ : ℙ ℝ W → ℙ ℝ W', IsProjective φ ∧ (∀ u, φ (pt hlw u) = pt hlw' (h u)) ∧
                -- each point of `ℓ` is the common point of `ℓ` and a line with the same image under
                -- `f` and `φ`, and `f` is equal to `φ`
                (∀ p ∈ flat U, ∃ s, IsLine ℝ s ∧ flat U ∩ s = {p} ∧ f '' s = φ '' s) ∧ f = φ) ∧
      -- `f` is projective
      IsProjective f) ∧
    -- over `ℂ`, conjugation of the coordinates is a bijection of the projective plane that sends
    -- lines to lines and is not projective
    (Function.Bijective conjPoint ∧ KeepsLines conjPoint ∧ ¬ IsProjective conjPoint) := by
  refine ⟨?_, conjPoint_bijective, conjPoint_keepsLines, conjPoint_not_projective⟩
  intro W W' _ _ _ _ hW f hf hl
  have main : ∀ {l : W →ₗ[ℝ] ℝ} {w : W} (hlw : l w = 1) {l' : W' →ₗ[ℝ] ℝ} {w' : W'}
      (hlw' : l' w' = 1), f '' flat (LinearMap.ker l) = flat (LinearMap.ker l') →
      ∃ h : LinearMap.ker l → LinearMap.ker l', (∀ u, f (pt hlw u) = pt hlw' (h u)) ∧
        Function.Bijective h ∧ G1Affine.Lines.KeepsLines ℝ ℝ h ∧
        (∃ (g : LinearMap.ker l ≃ₗ[ℝ] LinearMap.ker l') (c : LinearMap.ker l'),
          ∀ u, h u = g u + c) ∧
        ∃ φ : ℙ ℝ W → ℙ ℝ W', IsProjective φ ∧ (∀ u, φ (pt hlw u) = pt hlw' (h u)) ∧
          (∀ p ∈ flat (LinearMap.ker l), ∃ s, IsLine ℝ s ∧ flat (LinearMap.ker l) ∩ s = {p} ∧
            f '' s = φ '' s) ∧ f = φ := by
    intro l w hlw l' w' hlw' hU
    obtain ⟨h, h1, h2, h3, h4, φ, h5, h6⟩ := restriction hW hf hl hlw hlw' hU
    obtain ⟨h7, h8⟩ := agree hf hl (projective_keeps h5).1 (projective_keeps h5).2 hlw
      fun u => (h1 u).trans (h6 u).symm
    exact ⟨h, h1, h2, h3, h4, φ, h5, h6, h7, h8⟩
  have second : ∀ {U : Submodule ℝ W} {U' : Submodule ℝ W'}, Module.finrank ℝ U = 2 →
      f '' flat U = flat U' → ∃ (l' : W' →ₗ[ℝ] ℝ) (w' : W'), LinearMap.ker l' = U' ∧ l' w' = 1 := by
    intro U U' hU hs
    obtain ⟨l, w, rfl, hlw⟩ := exists_height hW hU
    have hw : w ≠ 0 := by
      rintro rfl
      simp at hlw
    obtain ⟨w', hw', hww⟩ : ∃ w' hw', f (mk ℝ w hw) = mk ℝ w' hw' := ⟨_, _, (mk_rep _).symm⟩
    obtain ⟨l', hlw', h⟩ := step2 hf hl l (by rw [hlw]; exact one_ne_zero) hww
    exact ⟨l', w', flat_injective (h.symm.trans hs), hlw'⟩
  constructor
  · intro U hU
    obtain ⟨U', hU', hs⟩ := hl _ ⟨U, hU, rfl⟩
    refine ⟨U', hU', hs, by rw [Set.image_compl_eq hf, hs], exists_height hW hU, second hU hs, ?_⟩
    rintro l w hlw l' w' hlw' rfl rfl
    exact ⟨isAffinePlane hlw hU, isAffinePlane hlw' hU', main hlw hlw' hs⟩
  · obtain ⟨U, hU⟩ : ∃ U : Submodule ℝ W, Module.finrank ℝ U = 2 := by
      have : FiniteDimensional ℝ W := Module.finite_of_finrank_pos (by omega)
      let b := Module.finBasisOfFinrankEq ℝ W hW
      refine ⟨_, finrank_pair ((indep_iff (b.ne_zero 0) (b.ne_zero 1)).2 fun h => ?_)⟩
      obtain ⟨a, ha⟩ := (mk_eq_mk_iff' ℝ _ _ _ _).1 h
      have h1 := congrArg (fun x => b.repr x 0) ha
      simp at h1
    obtain ⟨U', hU', hs⟩ := hl _ ⟨U, hU, rfl⟩
    obtain ⟨l, w, rfl, hlw⟩ := exists_height hW hU
    obtain ⟨l', w', rfl, hlw'⟩ := second hU hs
    obtain ⟨-, -, -, -, -, φ, h1, -, -, h2⟩ := main hlw hlw' hs
    rwa [h2]

end Arche.Developments.BoatInThePainting.Claim6
