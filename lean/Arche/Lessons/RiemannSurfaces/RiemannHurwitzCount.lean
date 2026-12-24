import Arche.Lessons.RiemannSurfaces.RiemannHurwitzLifts
import Arche.Lessons.RiemannSurfaces.Degree

/-! The Riemann–Hurwitz formula for the Euler number: steps 1 and 2 of
`geo.riemann-surfaces.riemann-hurwitz.proof`. -/

namespace Arche.Lessons.RiemannSurfaces.RiemannHurwitzCount
noncomputable section
open Set Filter Topology
open Shared Degree RiemannHurwitzTriangles RiemannHurwitzLifts
open scoped Manifold ContDiff
set_option linter.unusedSectionVars false

section topology
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
  [CompactSpace X] {f : X → Y} {𝒯 : Triangulation Y} {d : ℕ} (B : Branched 𝒯 f d)
  {𝒯' : Triangulation X} {π : 𝒯'.T → 𝒯.T} (hπ : ∀ t x, f (𝒯'.φ t x) = 𝒯.φ (π t) x)

lemma edges_finite {Z : Type*} [TopologicalSpace Z] (𝒮 : Triangulation Z) : 𝒮.edges.Finite := by
  have := 𝒮.finite
  refine (finite_range fun s : 𝒮.T × Finset (Fin 3) => 𝒮.φ s.1 '' face s.2).subset ?_
  rintro _ ⟨t, F, -, rfl⟩
  exact ⟨(t, F), rfl⟩

lemma verts_finite {Z : Type*} [TopologicalSpace Z] (𝒮 : Triangulation Z) : 𝒮.verts.Finite := by
  have := 𝒮.finite
  refine (finite_iUnion fun s : 𝒮.T × Finset (Fin 3) =>
    ((show (face s.2 ∩ {x | (supp x).card = 1}).Subsingleton from fun x hx y hy =>
      face_one hx.2 (hx.1.trans hy.1.symm)).finite.image (𝒮.φ s.1))).subset ?_
  rintro _ ⟨t, x, h, rfl⟩
  exact mem_iUnion.mpr ⟨(t, supp x), x, ⟨rfl, h⟩, rfl⟩

lemma face_nonempty {F : Finset (Fin 3)} (h : F.Nonempty) : (face F).Nonempty := by
  have c : (F.card : ℝ) ≠ 0 := by simp [h.ne_empty]
  refine ⟨⟨fun i => if i ∈ F then (F.card : ℝ)⁻¹ else 0, fun i => ?_, ?_⟩, ?_⟩
  · dsimp only; split <;> positivity
  · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ c]
  · ext i
    simp [supp, c]

/-- Two open edges with a common point are equal. -/
lemma edge_eq {Z : Type*} [TopologicalSpace Z] {𝒮 : Triangulation Z} {e e' : Set Z}
    (h : e ∈ 𝒮.edges) (h' : e' ∈ 𝒮.edges) {p : Z} (hp : p ∈ e) (hp' : p ∈ e') : e = e' := by
  obtain ⟨t, F, -, rfl⟩ := h
  obtain ⟨t', F', -, rfl⟩ := h'
  obtain ⟨x, rfl, rfl⟩ := hp
  obtain ⟨x', rfl, e⟩ := hp'
  exact (𝒮.meet _ _ _ _ e.symm).2

include hπ

/-- The vertices above are the points over vertices. -/
lemma verts_eq : 𝒯'.verts = f ⁻¹' 𝒯.verts := by
  ext p
  obtain ⟨t, x, rfl⟩ := 𝒯'.cover p
  rw [mem_preimage, hπ, vert_iff, vert_iff]

include B

/-- There are `d` edges over each edge. -/
lemma edges_card : 𝒯'.edges.ncard = d * 𝒯.edges.ncard := by
  have pt (e : 𝒯.edges) : ∃ m, m ∈ e.1 := by
    obtain ⟨_, t, F, hF, rfl⟩ := e
    exact (face_nonempty (Finset.card_pos.mp (by omega))).image _
  choose m hm using pt
  have off (e : 𝒯.edges) : m e ∉ 𝒯.verts := by
    obtain ⟨t, F, hF, e'⟩ := e.2
    obtain ⟨x, hx, h⟩ := e'.symm ▸ hm e
    rw [← h]
    exact not_vert (by rw [show supp x = F from hx]; omega)
  have ex (s : Σ e : 𝒯.edges, ↥(f ⁻¹' {m e})) : ∃ e' : 𝒯'.edges, s.2.1 ∈ e'.1 := by
    obtain ⟨e, p, hp⟩ := s
    obtain ⟨t, x, rfl⟩ := 𝒯'.cover p
    obtain ⟨t₀, F, hF, e₀⟩ := e.2
    obtain ⟨x₀, hx₀, h₀⟩ := e₀.symm ▸ hm e
    have : (supp x).card = 2 := by
      rw [(𝒯.meet _ _ _ _ ((hπ t x).symm.trans (hp.trans h₀.symm))).1,
        show supp x₀ = F from hx₀, hF]
    exact ⟨⟨_, t, supp x, this, rfl⟩, x, rfl, rfl⟩
  choose Φ hΦ using ex
  have bij : Function.Bijective Φ := by
    constructor
    · rintro ⟨e, p, hp⟩ ⟨e₁, p₁, hp₁⟩ h
      have h1 := hΦ ⟨e, p, hp⟩
      have h2 := hΦ ⟨e₁, p₁, hp₁⟩
      rw [← h] at h2
      obtain ⟨t, F, hF, e'⟩ := (Φ ⟨e, p, hp⟩).2
      rw [← e'] at h1 h2
      obtain ⟨x, hx, rfl⟩ := h1
      obtain ⟨x₁, hx₁, rfl⟩ := h2
      have a1 : 𝒯.φ (π t) x = m e := (hπ _ _).symm.trans hp
      have a2 : 𝒯.φ (π t) x₁ = m e₁ := (hπ _ _).symm.trans hp₁
      have k : 𝒯.φ (π t) '' face F ∈ 𝒯.edges := ⟨_, F, hF, rfl⟩
      obtain rfl : e = e₁ := Subtype.ext ((edge_eq e.2 k (hm e) ⟨x, hx, a1⟩).trans
        (edge_eq e₁.2 k (hm e₁) ⟨x₁, hx₁, a2⟩).symm)
      obtain rfl := 𝒯.inj _ (a1.trans a2.symm)
      rfl
    · rintro ⟨e', t, F, hF, rfl⟩
      let e : 𝒯.edges := ⟨𝒯.φ (π t) '' face F, _, F, hF, rfl⟩
      obtain ⟨x, hx, h⟩ := hm e
      refine ⟨⟨e, 𝒯'.φ t x, (hπ _ _).trans h⟩, Subtype.ext ?_⟩
      exact edge_eq (Φ _).2 ⟨t, F, hF, rfl⟩ (hΦ ⟨e, 𝒯'.φ t x, (hπ _ _).trans h⟩) ⟨x, hx, rfl⟩
  have := (edges_finite 𝒯).to_subtype
  have := Fintype.ofFinite 𝒯.edges
  have (e : 𝒯.edges) := (B.fin (m e)).to_subtype
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective Φ bij), Nat.card_sigma,
    Finset.sum_congr rfl fun e _ => (Nat.card_coe_set_eq _).trans (B.card _ (off e)),
    Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq, mul_comm]

end topology

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [CompactSpace X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
  [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] {f : X → Y} {d : ℕ}

lemma local_inj (hf : Holo f) {p : X} (h : ram f p = 1) : ∃ U ∈ 𝓝 p, InjOn f U := by
  obtain ⟨c, hc, hq, c0⟩ := centred (f p)
  obtain ⟨r, hr0, H⟩ := local_form (hf p) (by omega) hc hq c0 univ_mem
  obtain ⟨u, hu, pu, -, u0, tu, k⟩ := H r hr0 le_rfl
  refine ⟨u.source, u.open_source.mem_nhds pu, fun x hx y hy e => u.injOn hx hy ?_⟩
  have h1 := (k x hx).2
  have h2 := (k y hy).2
  rw [h, pow_one] at h1 h2
  rw [← h1, ← h2, e]

/-- Outside a finite set that contains the images of the ramified points the map is a covering
with `d` sheets. -/
lemma off_finite (hf : Holo f) (hn : ¬ ∃ q, ∀ x, f x = q) (hd : IsDegree f d) {S : Set Y}
    (hS : S.Finite) (hv : ∀ p, 1 < ram f p → f p ∈ S) :
    IsCoveringMap (Sᶜ.restrictPreimage f) ∧ ∀ y ∉ S, (f ⁻¹' {y}).ncard = d := by
  have one (p) (hp : f p ∉ S) : ram f p = 1 := by
    have := ram_pos hf hn p
    by_contra h
    exact hp (hv p (by omega))
  have op := isOpenMap hf hn
  refine ⟨?_, fun y hy => ?_⟩
  · have oS : IsOpen (f ⁻¹' Sᶜ) := hS.isClosed.isOpen_compl.preimage hf.continuous
    have cl : IsClosedMap (Sᶜ.restrictPreimage f) := hf.continuous.isClosedMap.restrictPreimage _
    have lh : IsLocalHomeomorph (Sᶜ.restrictPreimage f) := by
      rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
      intro e
      obtain ⟨U, hU, iU⟩ := local_inj hf (one e.1 e.2)
      obtain ⟨V, sV, oV, mV⟩ := mem_nhds_iff.mp hU
      have oV' := oV.preimage (continuous_subtypeVal (p := (· ∈ f ⁻¹' Sᶜ)))
      refine ⟨Subtype.val ⁻¹' V, oV'.mem_nhds mV, .of_continuous_injective_isOpenMap
        (hf.continuous.restrictPreimage.comp continuous_subtypeVal) ?_
        ((op.restrictPreimage _).domRestrict oV')⟩
      rintro ⟨a, ha⟩ ⟨b, hb⟩ h
      exact Subtype.ext (Subtype.ext (iU (sV ha) (sV hb) (congrArg Subtype.val h)))
    rw [isCoveringMap_iff_isCoveringMapOn_univ]
    refine cl.isCoveringMapOn_of_isLocalHomeomorphOn (fun y _ => ?_) fun e _ => lh e
    refine ((hd y.1).1.preimage Subtype.val_injective.injOn).subset fun e he => ?_
    exact congrArg Subtype.val he
  · obtain ⟨fi, e⟩ := hd y
    rw [← e, finsum_mem_eq_finite_toFinset_sum _ fi, ncard_eq_toFinset_card _ fi,
      Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun p hp => (one p ?_).symm
    rw [show f p = y by simpa using hp]; exact hy

/-- Outside the vertices the map is a covering with `d` sheets. -/
lemma branched (hf : Holo f) (hn : ¬ ∃ q, ∀ x, f x = q) (hd : IsDegree f d) (𝒯 : Triangulation Y)
    (hv : ∀ p, 1 < ram f p → f p ∈ 𝒯.verts) : Branched 𝒯 f d :=
  have k := off_finite hf hn hd (verts_finite 𝒯) hv
  ⟨hf.continuous, isOpenMap hf hn, fun y => (hd y).1, k.1, k.2⟩

/-- Step 2: over the vertices there are `d` times as many points, less the ramification. -/
lemma verts_card (hf : Holo f) (hn : ¬ ∃ q, ∀ x, f x = q) (hd : IsDegree f d) (𝒯 : Triangulation Y)
    (hv : ∀ p, 1 < ram f p → f p ∈ 𝒯.verts) :
    ((f ⁻¹' 𝒯.verts).ncard : ℤ) = d * 𝒯.verts.ncard - ∑ᶠ p, ((ram f p : ℤ) - 1) := by
  classical
  have fS := verts_finite 𝒯
  have fX : (f ⁻¹' 𝒯.verts).Finite := fS.preimage' fun y _ => (hd y).1
  have r : ∑ᶠ p, ((ram f p : ℤ) - 1) = ∑ p ∈ fX.toFinset, ((ram f p : ℤ) - 1) := by
    refine finsum_eq_sum_of_support_subset _ fun p hp => ?_
    rw [Finite.coe_toFinset]
    refine hv p ?_
    have := ram_pos hf hn p
    have h : (ram f p : ℤ) - 1 ≠ 0 := hp
    omega
  have s : ∑ p ∈ fX.toFinset, (ram f p : ℤ) = d * 𝒯.verts.ncard := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := fS.toFinset) (g := f) (fun p hp => by simpa using hp),
      Finset.sum_congr rfl fun y hy => ?_, Finset.sum_const, nsmul_eq_mul,
      ncard_eq_toFinset_card _ fS, mul_comm]
    obtain ⟨fi, e⟩ := hd y
    rw [← e, finsum_mem_eq_finite_toFinset_sum _ fi, Nat.cast_sum]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p
    simp only [Finset.mem_filter, Finite.mem_toFinset, mem_preimage, mem_singleton_iff]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ by simpa using hy, h⟩⟩
  rw [r, Finset.sum_sub_distrib, s, ncard_eq_toFinset_card _ fX]
  simp

/-- The first claim: the preimages of the triangles divide `X` into triangles, and
`χ(X) = d χ(Y) - ∑ (e_p - 1)`. -/
theorem formula (hf : Holo f) (hn : ¬ ∃ q, ∀ x, f x = q) (hd : IsDegree f d) (𝒯 : Triangulation Y)
    (hv : ∀ p, 1 < ram f p → f p ∈ 𝒯.verts) :
    ∃ (𝒯' : Triangulation X) (π : 𝒯'.T → 𝒯.T), (∀ t x, f (𝒯'.φ t x) = 𝒯.φ (π t) x) ∧
      (∀ t, Nat.card (π ⁻¹' {t}) = d) ∧
      (∀ t, f ⁻¹' (range (𝒯.φ t)) = ⋃ t' ∈ π ⁻¹' {t}, range (𝒯'.φ t')) ∧
      𝒯'.χ = d * 𝒯.χ - ∑ᶠ p, ((ram f p : ℤ) - 1) := by
  have B := branched hf hn hd 𝒯 hv
  obtain ⟨𝒯', π, h1, h2, h3⟩ := lifts B
  refine ⟨𝒯', π, h1, h2, h3, ?_⟩
  have h2' : ∀ t, Nat.card {x // π x = t} = d := h2
  have t : Nat.card 𝒯'.T = d * Nat.card 𝒯.T := by
    have := 𝒯.finite
    have := 𝒯'.finite
    have := Fintype.ofFinite 𝒯.T
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv π), Nat.card_sigma,
      Finset.sum_congr rfl fun t _ => h2' t, Finset.sum_const, smul_eq_mul, Finset.card_univ,
      ← Nat.card_eq_fintype_card, mul_comm]
  rw [Triangulation.χ, Triangulation.χ, verts_eq h1, edges_card B h1, t, verts_card hf hn hd 𝒯 hv]
  push_cast
  ring

end
end Arche.Lessons.RiemannSurfaces.RiemannHurwitzCount
