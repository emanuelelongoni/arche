import Arche.Lessons.RiemannSurfaces.RiemannHurwitzCount
import Arche.Lessons.RiemannSurfaces.RiemannHurwitzOctahedron
import Arche.Lessons.RiemannSurfaces.RiemannHurwitzMove
import Arche.Lessons.RiemannSurfaces.Sphere

/-! The sphere can be divided into triangles with prescribed vertices, and its Euler number is
`2`: a part of step 3 of `geo.riemann-surfaces.riemann-hurwitz.proof`. -/

namespace Arche.Lessons.RiemannSurfaces.RiemannHurwitzSphere
noncomputable section
open Set Filter Topology Polynomial
open Shared Functions Degree RiemannHurwitzTriangles RiemannHurwitzCount RiemannHurwitzOctahedron
  Sphere RiemannHurwitzMove
open scoped Manifold ContDiff

/-! ### Transport by a homeomorphism -/

section transport
variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (𝒯 : Triangulation Y) (h : Y ≃ₜ Z)

/-- The triangles are carried over by a homeomorphism. -/
def transport : Triangulation Z where
  T := 𝒯.T
  finite := 𝒯.finite
  φ t x := h (𝒯.φ t x)
  cont t := h.continuous.comp (𝒯.cont t)
  inj t := h.injective.comp (𝒯.inj t)
  cover y := by
    obtain ⟨t, x, e⟩ := 𝒯.cover (h.symm y)
    exact ⟨t, x, by rw [e, h.apply_symm_apply]⟩
  meet t t' x x' e := by
    obtain ⟨c, k⟩ := 𝒯.meet t t' x x' (h.injective e)
    refine ⟨c, ?_⟩
    have := congrArg (h '' ·) k
    simpa only [image_image] using this
  distinct t t' x x' e := 𝒯.distinct t t' x x' (h.injective e)

lemma transport_verts : (transport 𝒯 h).verts = h '' 𝒯.verts := by
  ext z
  constructor
  · rintro ⟨t, x, k, rfl⟩; exact ⟨_, ⟨t, x, k, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, x, k, rfl⟩, rfl⟩; exact ⟨t, x, k, rfl⟩

lemma transport_edges : (transport 𝒯 h).edges = (h '' ·) '' 𝒯.edges := by
  ext z
  constructor
  · rintro ⟨t, F, k, rfl⟩; exact ⟨_, ⟨t, F, k, rfl⟩, image_image _ _ _⟩
  · rintro ⟨_, ⟨t, F, k, rfl⟩, rfl⟩; exact ⟨t, F, k, (image_image h (𝒯.φ t) (face F)).symm⟩

lemma transport_χ : (transport 𝒯 h).χ = 𝒯.χ := by
  rw [Triangulation.χ, Triangulation.χ, transport_verts, transport_edges,
    ncard_image_of_injective _ h.injective, ncard_image_of_injective _ h.injective.image_injective]
  rfl

end transport

/-! ### The octahedron -/

/-- Each label except that of a point on no face occurs. -/
lemma label_exists (l : Label) (h : dim l ≠ 0) : ∃ t x, L (tr t x) = l := by
  obtain ⟨a, b, c⟩ := l
  let F : Finset (Fin 3) := Finset.univ.filter fun i => ![c, a, b] i ≠ 0
  have hF : F.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hn
    have h0 := hn (Finset.mem_univ 0)
    have h1 := hn (Finset.mem_univ 1)
    have h2 := hn (Finset.mem_univ 2)
    simp only [not_not] at h0 h1 h2
    change c = 0 at h0
    change a = 0 at h1
    change b = 0 at h2
    subst h0 h1 h2
    exact h (by decide)
  obtain ⟨x, hx⟩ := face_nonempty hF
  have z (i) : x.1 i = 0 ↔ ![c, a, b] i = 0 := by
    have := congrArg (i ∈ ·) (show supp x = F from hx)
    simp only [supp, F, Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at this
    exact not_iff_not.mp this
  let u (s : SignType) : ℤˣ := if s = -1 then -1 else 1
  have hu (s : SignType) : (if s = 0 then 0 else SignType.sign (((u s : ℤ)) : ℝ)) = s := by
    cases s
    · simp
    · simp [u]
    · simp [u]
  refine ⟨((u a, u b), decide (c = 1)), x, ?_⟩
  rw [L_tr, lab_flat]
  simp only [z]
  change (if decide (c = 1) = true then turn (if a = 0 then 0 else _, if b = 0 then 0 else _,
    if c = 0 then 0 else -1) else (if a = 0 then 0 else _, if b = 0 then 0 else _,
    if c = 0 then 0 else -1)) = _
  rw [hu, hu]
  exact (by decide : ∀ a b c : SignType, (if decide (c = 1) = true then
    turn (a, b, if c = 0 then 0 else -1) else (a, b, if c = 0 then 0 else -1)) = (a, b, c)) a b c

lemma octa_vert {y : OnePoint ℂ} : y ∈ octa.verts ↔ dim (L y) = 1 := by
  constructor
  · rintro ⟨t, x, h, rfl⟩; exact (dim_tr t x).trans h
  · intro h
    obtain ⟨t, x, rfl⟩ := octa.cover y
    exact ⟨t, x, (dim_tr t x).symm.trans h, rfl⟩

/-- Six vertices, twelve edges and eight triangles. -/
lemma octa_χ : octa.χ = 2 := by
  have v : octa.verts.ncard = 6 := by
    have e : L '' octa.verts = ((Finset.univ.filter fun l => dim l = 1 : Finset Label) : Set Label) := by
      ext l
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact octa_vert.mp hy
      · intro h
        obtain ⟨t, x, e⟩ := label_exists l (by omega)
        exact ⟨_, octa_vert.mpr (by rw [e]; exact h), e⟩
    have i : InjOn L octa.verts := by
      rintro _ ⟨t, x, h, rfl⟩ y - e
      obtain ⟨w, hw, rfl⟩ := (face_label t x).symm ▸ (show y ∈ {y | L y = L (tr t x)} from e.symm)
      exact congrArg _ (face_one h (show supp w = supp x from hw).symm)
    rw [← i.ncard_image, e, ncard_coe_finset]
    decide
  have k : octa.edges.ncard = 12 := by
    have e : octa.edges = (fun l => {y | L y = l}) ''
        ((Finset.univ.filter fun l => dim l = 2 : Finset Label) : Set Label) := by
      ext s
      simp only [Finset.coe_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, F, hF, rfl⟩
        obtain ⟨x, hx⟩ := face_nonempty (Finset.card_pos.mp (by omega : 0 < F.card))
        obtain rfl : supp x = F := hx
        exact ⟨L (tr t x), (dim_tr t x).trans hF, (face_label t x).symm⟩
      · rintro ⟨l, hl, rfl⟩
        obtain ⟨t, x, rfl⟩ := label_exists l (by rw [show dim l = 2 from hl]; omega)
        exact ⟨t, supp x, (dim_tr t x).symm.trans hl, face_label t x⟩
    have i : InjOn (fun l => {y | L y = l})
        ((Finset.univ.filter fun l => dim l = 2 : Finset Label) : Set Label) := by
      intro l hl l' _ h
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hl
      obtain ⟨t, x, e⟩ := label_exists l (by omega)
      exact e.symm.trans ((Set.ext_iff.mp h (tr t x)).mp e)
    rw [e, i.ncard_image, ncard_coe_finset]
    decide
  have t : Nat.card octa.T = 8 := by
    change Nat.card ((ℤˣ × ℤˣ) × Bool) = 8
    simp [Nat.card_eq_fintype_card]
  rw [Triangulation.χ, v, k, t]
  norm_num

/-! ### Many vertices -/

/-- The roots of unity and `∞` are vertices of a division of the sphere with Euler number `2`: lift
the octahedron by the map `z ↦ z ^ n`. -/
lemma roots {n : ℕ} (hn : n ≠ 0) : ∃ 𝒯 : Triangulation (OnePoint ℂ), 𝒯.χ = 2 ∧
    OnePoint.infty ∈ 𝒯.verts ∧ ∀ z : ℂ, z ^ n = 1 → (z : OnePoint ℂ) ∈ 𝒯.verts := by
  obtain ⟨F, hF, -, hq, -⟩ := exists_map (X ^ n) (one_ne_zero (α := ℂ[X]))
  have val (z : ℂ) : F z = ((z ^ n : ℂ) : OnePoint ℂ) := by simpa using hq.2 z (by simp)
  have nc : ¬ ∃ q, ∀ x, F x = q := by
    rintro ⟨q, h⟩
    have := (h ((0 : ℂ) : OnePoint ℂ)).trans (h ((1 : ℂ) : OnePoint ℂ)).symm
    rw [val, val, zero_pow hn, one_pow] at this
    exact zero_ne_one (OnePoint.coe_injective this)
  have hd : IsDegree F n := by simpa using degree_quotient hF nc hq (by simp)
  have inf : F OnePoint.infty = OnePoint.infty := by
    obtain ⟨-, su, -⟩ := stepTwo hF nc
    obtain ⟨x, hx⟩ := su OnePoint.infty
    induction x using OnePoint.rec with
    | infty => exact hx
    | coe z => rw [val] at hx; exact absurd hx (OnePoint.coe_ne_infty _)
  have r (z : ℂ) (hz : z ≠ 0) : ram F (z : OnePoint ℂ) = 1 := by
    refine ram_one (hF _) finChart_mem finChart_mem (by simp) (by simp [val]) ?_
    have : inCharts finChart finChart F = fun z => z ^ n := by
      ext z; simp [inCharts, val]
    rw [this, finChart_coe]
    simp [hn, hz]
  have v0 : ((0 : ℂ) : OnePoint ℂ) ∈ octa.verts := by
    rw [octa_vert, L, ite_eq_right (OnePoint.coe_ne_infty _), toC_coe]
    have : lab 0 = (0, 0, -1) := by simp [lab, size]
    rw [this]; decide
  have v1 : ((1 : ℂ) : OnePoint ℂ) ∈ octa.verts := by
    rw [octa_vert, L, ite_eq_right (OnePoint.coe_ne_infty _), toC_coe]
    have : lab 1 = (1, 0, 0) := by simp [lab, size]
    rw [this]; decide
  have vi : (OnePoint.infty : OnePoint ℂ) ∈ octa.verts := by
    rw [octa_vert, L, ite_eq_left rfl]; decide
  obtain ⟨𝒯, π, h1, -, -, h4⟩ := formula hF nc hd octa fun p hp => by
    induction p using OnePoint.rec with
    | infty => rwa [inf]
    | coe z =>
      by_cases hz : z = 0
      · rw [val, hz, zero_pow hn]; exact v0
      · rw [r z hz] at hp; exact absurd hp (lt_irrefl 1)
  have ve := verts_eq h1
  classical
  refine ⟨𝒯, ?_, ?_, fun z hz => ?_⟩
  · -- the two branch points have the index `n`
    have full (q : OnePoint ℂ) (h : F ⁻¹' {q} = {q}) : ram F q = n := by
      have := (hd q).2
      rwa [h, finsum_mem_singleton] at this
    have r0 : ram F ((0 : ℂ) : OnePoint ℂ) = n := by
      refine full _ (Set.ext fun x => ?_)
      rw [mem_preimage, mem_singleton_iff, mem_singleton_iff]
      induction x using OnePoint.rec with
      | infty => rw [inf]
      | coe z => rw [val, OnePoint.coe_eq_coe, OnePoint.coe_eq_coe, pow_eq_zero_iff hn]
    have ri : ram F OnePoint.infty = n := by
      refine full _ (Set.ext fun x => ?_)
      rw [mem_preimage, mem_singleton_iff, mem_singleton_iff]
      induction x using OnePoint.rec with
      | infty => simp [inf]
      | coe z => rw [val]; simp
    have s : ∑ᶠ p, ((ram F p : ℤ) - 1) = 2 * n - 2 := by
      rw [finsum_eq_sum_of_support_subset (s := {((0 : ℂ) : OnePoint ℂ), OnePoint.infty}) _ ?_,
        Finset.sum_pair (OnePoint.coe_ne_infty _), r0, ri]
      · ring
      · intro p hp
        rw [Finset.coe_pair]
        induction p using OnePoint.rec with
        | infty => exact .inr rfl
        | coe z =>
          by_cases hz : z = 0
          · exact .inl (by rw [hz])
          · exact absurd (by change (ram F _ : ℤ) - 1 = 0; rw [r z hz]; rfl) hp
    rw [h4, octa_χ, s]; ring
  · rw [ve, mem_preimage, inf]; exact vi
  · rw [ve, mem_preimage, val, hz]; exact v1

/-- The sphere can be divided into triangles with prescribed vertices, with Euler number `2`. -/
theorem prescribed {S : Set (OnePoint ℂ)} (hS : S.Finite) :
    ∃ 𝒯 : Triangulation (OnePoint ℂ), 𝒯.χ = 2 ∧ S ⊆ 𝒯.verts := by
  classical
  have fin : (((↑) : ℂ → OnePoint ℂ) ⁻¹' S).Finite := hS.preimage OnePoint.coe_injective.injOn
  let T : Finset ℂ := insert 0 fin.toFinset
  have n0 : T.card ≠ 0 := Finset.card_ne_zero.mpr ⟨0, Finset.mem_insert_self _ _⟩
  obtain ⟨𝒯, h2, vi, vr⟩ := roots n0
  have pr := Complex.isPrimitiveRoot_exp T.card n0
  let b : Fin T.card → ℂ := fun i => T.equivFin.symm i
  have hb : Function.Injective b := Subtype.val_injective.comp T.equivFin.symm.injective
  have ha : Function.Injective fun i : Fin T.card => Complex.exp (2 * Real.pi * Complex.I / T.card) ^ (i : ℕ) :=
    fun i j h => Fin.ext (pr.pow_inj i.2 j.2 h)
  obtain ⟨φ, hφ, -⟩ := move ha hb
  refine ⟨transport 𝒯 φ.onePointCongr, by rw [transport_χ, h2], fun s hs => ?_⟩
  rw [transport_verts]
  induction s using OnePoint.rec with
  | infty => exact ⟨_, vi, rfl⟩
  | coe z =>
    have hz : z ∈ T := Finset.mem_insert_of_mem (by simpa using hs)
    refine ⟨_, vr _ (show (Complex.exp (2 * Real.pi * Complex.I / T.card) ^
      (T.equivFin ⟨z, hz⟩ : ℕ)) ^ T.card = 1 by rw [← pow_mul, Nat.mul_comm, pow_mul, pr.pow_eq_one, one_pow]), ?_⟩
    change ((φ _ : ℂ) : OnePoint ℂ) = z
    rw [(hφ (T.equivFin ⟨z, hz⟩)).self_of_nhds]
    simp [b]

end
end Arche.Lessons.RiemannSurfaces.RiemannHurwitzSphere
