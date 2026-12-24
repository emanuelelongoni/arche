import Arche.Lessons.InfiniteGalois.Profinite
namespace Arche.Lessons.InfiniteGalois.ProfiniteGroups
open Topology Pointwise

set_option linter.unusedSectionVars false
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The set `𝓝` of all open normal subgroups. -/
abbrev Nor := {N : Subgroup G // N.Normal ∧ IsOpen (N : Set G)}
instance (N : Nor G) : N.1.Normal := N.2.1
/-- `G/N`, with the quotient topology, is a discrete group. -/
instance (N : Nor G) : DiscreteTopology (G ⧸ N.1) := QuotientGroup.discreteTopology N.2.2

/-- The limit of the groups `G/N`, a subspace of the product. -/
def Limit : Subgroup (∀ N : Nor G, G ⧸ N.1) where
  carrier := {s | ∀ (N' N : Nor G) (h : N'.1 ≤ N.1),
    QuotientGroup.map N'.1 N.1 (MonoidHom.id G) h (s N') = s N}
  one_mem' _ _ _ := map_one _
  mul_mem' hs ht N' N h := (map_mul _ _ _).trans (congrArg₂ _ (hs N' N h) (ht N' N h))
  inv_mem' hs N' N h := (map_inv _ _).trans (congrArg _ (hs N' N h))

/-- Condition (a). -/
def A : Prop := CompactSpace G ∧ ∀ U ∈ 𝓝 (1 : G), ∃ V ∈ 𝓝 (1 : G), V ⊆ U ∧ IsClopen V
/-- Condition (b). -/
def B : Prop := CompactSpace G ∧
  ∀ U ∈ 𝓝 (1 : G), ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧ (N : Set G) ⊆ U
/-- Condition (c). -/
def C : Prop := (∀ N : Nor G, Finite (G ⧸ N.1)) ∧
  ∃ e : G ≃ₜ* Limit G, ∀ g N, (e g).1 N = (g : G ⧸ N.1)
/-- Condition (d). -/
def D : Prop := ∃ (ι : Type u) (F : ι → Type u) (_ : ∀ i, Group (F i))
  (_ : ∀ i, TopologicalSpace (F i)) (_ : ∀ i, DiscreteTopology (F i)) (_ : ∀ i, Finite (F i))
  (H : Subgroup (∀ i, F i)), IsClosed (H : Set (∀ i, F i)) ∧ Nonempty (G ≃ₜ* H)

variable {G}

/-- Step 1. An open and closed set around `1` contains an open subgroup. -/
theorem step_one [CompactSpace G] {V : Set G} (hV : IsClopen V) (one : (1 : G) ∈ V) :
    ∃ H : Subgroup G, IsOpen (H : Set G) ∧ (H : Set G) ⊆ V := by
  -- `A_v W_v ⊆ V`
  have ex (v : G) (hv : v ∈ V) : ∃ A W : Set G, IsOpen A ∧ v ∈ A ∧ W ∈ 𝓝 (1 : G) ∧ A * W ⊆ V := by
    have h : (fun p : G × G => p.1 * p.2) ⁻¹' V ∈ 𝓝 (v, (1 : G)) :=
      continuous_mul.continuousAt.preimage_mem_nhds (hV.isOpen.mem_nhds (by simpa using hv))
    obtain ⟨A, hA, W, hW, sub⟩ := mem_nhds_prod_iff.mp h
    obtain ⟨A', le, op, mem⟩ := mem_nhds_iff.mp hA
    refine ⟨A', W, op, mem, hW, ?_⟩
    rintro _ ⟨a, ha, w, hw, rfl⟩
    exact sub (Set.mk_mem_prod (le ha) hw)
  choose! A W opA memA nhW sub using ex
  obtain ⟨t, htV, fin, cov⟩ := hV.isClosed.isCompact.elim_finite_subcover_image (c := A) opA
    fun v hv => Set.mem_iUnion₂.mpr ⟨v, hv, memA v hv⟩
  let W₀ := ⋂ v ∈ t, W v
  have nh₀ : W₀ ∈ 𝓝 (1 : G) := (Filter.biInter_mem fin).mpr fun v hv => nhW v (htV hv)
  let W₁ := W₀ ∩ W₀⁻¹
  have nh₁ : W₁ ∈ 𝓝 (1 : G) := Filter.inter_mem nh₀ (inv_mem_nhds_one G nh₀)
  have sym {w : G} (hw : w ∈ W₁) : w⁻¹ ∈ W₁ := ⟨hw.2, by simpa using hw.1⟩
  have stay {v w : G} (hv : v ∈ V) (hw : w ∈ W₁) : v * w ∈ V := by
    obtain ⟨u, hu, hvu⟩ := Set.mem_iUnion₂.mp (cov hv)
    exact sub u (htV hu) ⟨v, hvu, w, Set.mem_iInter₂.mp hw.1 u hu, rfl⟩
  -- the set of all finite products
  let H : Subgroup G := { Submonoid.closure W₁ with
    inv_mem' := fun {x} hx => by
      change x⁻¹ ∈ Submonoid.closure W₁
      induction hx using Submonoid.closure_induction with
      | mem w hw => exact Submonoid.subset_closure (sym hw)
      | one => simp
      | mul x y _ _ hx hy => rw [mul_inv_rev]; exact mul_mem hy hx }
  refine ⟨H, H.isOpen_of_mem_nhds (Filter.mem_of_superset nh₁ Submonoid.subset_closure), ?_⟩
  have all {h : G} (hh : h ∈ Submonoid.closure W₁) : ∀ v ∈ V, v * h ∈ V := by
    induction hh using Submonoid.closure_induction with
    | mem w hw => exact fun v hv => stay hv hw
    | one => simp
    | mul x y _ _ hx hy => exact fun v hv => by rw [← mul_assoc]; exact hy _ (hx v hv)
  exact fun h hh => by simpa using all hh 1 one

/-- Step 2. An open subgroup has finitely many cosets, and the intersection of its finitely many
conjugates is an open normal subgroup. -/
theorem step_two [CompactSpace G] (H : Subgroup G) (hH : IsOpen (H : Set G)) :
    Finite (G ⧸ H) ∧ ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧ N ≤ H := by
  have fin := Shared.finiteCosets H hH
  refine ⟨fin, H.normalCore, inferInstance, ?_, H.normalCore_le⟩
  have eq : (H.normalCore : Set G) = ⋂ q : G ⧸ H, (fun x => q.out⁻¹ * x * q.out) ⁻¹' H := by
    ext x
    rw [Set.mem_iInter]
    constructor
    · exact fun h q => by simpa using h q.out⁻¹
    · intro h g
      obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul H g⁻¹
      have := h (g⁻¹ : G)
      rw [Set.mem_preimage, hk] at this
      have h' := H.mul_mem (H.mul_mem k.2 this) (H.inv_mem k.2)
      convert h' using 1
      group
  rw [eq]
  exact isOpen_iInter_of_finite fun q => hH.preimage (by fun_prop)

theorem a_b : A G → B G := fun ⟨c, h⟩ => ⟨c, fun U hU => by
  obtain ⟨V, nh, le, cl⟩ := h U hU
  obtain ⟨H, op, sub⟩ := step_one cl (mem_of_mem_nhds nh)
  obtain ⟨-, N, nor, opN, leN⟩ := step_two H op
  exact ⟨N, nor, opN, (Set.Subset.trans leN sub).trans le⟩⟩

variable (G) in
/-- The map `ι : g ↦ (gN)_N`. -/
def ι : G →* Limit G where
  toFun g := ⟨fun N => (g : G ⧸ N.1), fun _ _ _ => rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem ι_continuous : Continuous (ι G) :=
  Continuous.subtype_mk (continuous_pi fun _ => QuotientGroup.continuous_mk) _

/-- The limit is closed in the product: each condition concerns two coordinates. -/
theorem limit_closed : IsClosed (Limit G : Set (∀ N : Nor G, G ⧸ N.1)) := by
  have eq : (Limit G : Set (∀ N : Nor G, G ⧸ N.1)) = ⋂ (N' : Nor G) (N : Nor G) (h : N'.1 ≤ N.1),
      {s | QuotientGroup.map N'.1 N.1 (MonoidHom.id G) h (s N') = s N} := by
    ext s
    simp only [Set.mem_iInter]
    rfl
  rw [eq]
  refine isClosed_iInter fun N' => isClosed_iInter fun N => isClosed_iInter fun h => ?_
  exact isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply N')) (continuous_apply N)

/-- Step 3. (b) implies (c). -/
theorem b_c [T2Space G] : B G → C G := by
  rintro ⟨_, h⟩
  refine ⟨fun N => (step_two N.1 N.2.2).1, ?_⟩
  have inj : Function.Injective (ι G) := by
    refine (injective_iff_map_eq_one _).mpr fun g hg => ?_
    by_contra ne
    obtain ⟨N, nor, op, sub⟩ := h {g}ᶜ (isOpen_compl_singleton.mem_nhds (Ne.symm ne))
    have : (g : G ⧸ N) = 1 := congrFun (congrArg Subtype.val hg) (⟨N, nor, op⟩ : Nor G)
    exact sub ((QuotientGroup.eq_one_iff g).mp this) rfl
  have surj : Function.Surjective (ι G) := by
    classical
    intro s
    -- the cosets `g_N N` are closed and have the finite intersection property
    let T (N : Nor G) : Set G := {g | (g : G ⧸ N.1) = s.1 N}
    have cl (N : Nor G) : IsClosed (T N) :=
      (isClosed_discrete {s.1 N}).preimage (QuotientGroup.continuous_mk (N := N.1))
    have fip (t : Finset (Nor G)) : (⋂ N ∈ t, T N).Nonempty := by
      let N' : Nor G := ⟨⨅ N ∈ t, N.1, Subgroup.normal_iInf_normal fun N =>
        Subgroup.normal_iInf_normal fun _ => inferInstance, by
          simp only [Subgroup.coe_iInf]
          exact isOpen_biInter_finset fun N _ => N.2.2⟩
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (s.1 N')
      refine ⟨g, Set.mem_iInter₂.mpr fun N hN => ?_⟩
      have le : N'.1 ≤ N.1 := iInf₂_le N hN
      change (g : G ⧸ N.1) = s.1 N
      rw [← s.2 N' N le, ← hg]
      rfl
    obtain ⟨g, hg⟩ := CompactSpace.iInter_nonempty cl fip
    exact ⟨g, Subtype.ext (funext fun N => Set.mem_iInter.mp hg N)⟩
  -- closed sets are compact, so their images are compact and closed
  have closedMap : IsClosedMap (ι G) := fun X hX => (hX.isCompact.image ι_continuous).isClosed
  let e := MulEquiv.ofBijective (ι G) ⟨inj, surj⟩
  exact ⟨{ e with
    continuous_toFun := ι_continuous
    continuous_invFun := continuous_iff_isClosed.mpr fun X hX => by
      have : e.symm ⁻¹' X = ι G '' X := (e.toEquiv.image_eq_preimage_symm X).symm
      exact this ▸ closedMap X hX }, fun _ _ => rfl⟩

/-- Step 4. (c) implies (d). -/
theorem c_d : C G → D G := fun ⟨fin, e, _⟩ =>
  ⟨Nor G, fun N => G ⧸ N.1, inferInstance, inferInstance, inferInstance, fin, Limit G,
    limit_closed, ⟨e⟩⟩

/-- Step 5. (d) implies (a). -/
theorem d_a : D G → A G := by
  classical
  rintro ⟨J, F, _, _, _, _, H, cl, ⟨e⟩⟩
  have : CompactSpace (∀ i, F i) := Pi.compactSpace
  have : CompactSpace H := isCompact_iff_compactSpace.mp cl.isCompact
  refine ⟨e.symm.toHomeomorph.compactSpace, fun U hU => ?_⟩
  have hU' : e.symm ⁻¹' U ∈ 𝓝 (1 : H) :=
    e.symm.continuous_toFun.continuousAt.preimage_mem_nhds (by
      change U ∈ 𝓝 (e.symm 1)
      rwa [map_one])
  obtain ⟨P, hP, sub⟩ := mem_nhds_subtype _ _ _ |>.mp hU'
  rw [show ((1 : H) : ∀ i, F i) = 1 from rfl, nhds_pi, Filter.mem_pi] at hP
  obtain ⟨I, fin, V, hV, hI⟩ := hP
  -- finitely many conditions `x i = 1`
  let Q : Set (∀ i, F i) := ⋂ i ∈ I, (fun x => x i) ⁻¹' {1}
  have clo : IsClopen Q := fin.isClopen_biInter fun i _ =>
    (isClopen_discrete {(1 : F i)}).preimage (continuous_apply i)
  have clo' : IsClopen ((fun g : G => (e g : ∀ i, F i)) ⁻¹' Q) :=
    clo.preimage (continuous_subtypeVal.comp e.continuous_toFun)
  refine ⟨_, clo'.isOpen.mem_nhds (Set.mem_iInter₂.mpr fun i _ => ?_), fun g hg => ?_, clo'⟩
  · change (e 1 : ∀ i, F i) i = 1
    rw [map_one]; rfl
  · have : e g ∈ e.symm ⁻¹' U := sub (hI fun i hi => by
      have h : (e g : ∀ i, F i) i = 1 := Set.mem_iInter₂.mp hg i hi
      rw [h]
      exact mem_of_mem_nhds (hV i))
    simpa using this

variable (G) in
/-- fld.infinite-galois.profinite-groups.proof. -/
theorem profinite [T2Space G] : List.TFAE [A G, B G, C G, D G] := by
  tfae_have 1 → 2 := a_b
  tfae_have 2 → 3 := b_c
  tfae_have 3 → 4 := c_d
  tfae_have 4 → 1 := d_a
  tfae_finish

/-- Closing remark of the statement: Galois groups are profinite. -/
theorem galois (K L : Type*) [Field K] [Field L] [Algebra K L] [IsGalois K L] :
    A (L ≃ₐ[K] L) :=
  ⟨Profinite.profinite.2.1.1, Profinite.profinite.2.1.2 1⟩

/-- Closing remark of the statement: finite discrete groups are profinite. -/
theorem finite [Finite G] [DiscreteTopology G] : A G :=
  ⟨inferInstance, fun U hU => ⟨U, hU, subset_rfl, isClopen_discrete U⟩⟩

end Arche.Lessons.InfiniteGalois.ProfiniteGroups
