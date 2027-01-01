import Mathlib

/-! Certificate of `x.grp.series.groups-with-operators.04.solution`. Written in River Pilot, set up with DeepSeek V4.1 Flash (the run does not record its model); read against the text by two Opus 5.6 sessions. -/

namespace Arche.Lessons.EasyPieces.OperatorSimpleMinimalNormal

open scoped Pointwise

/-!
# Exercise 28

Groups with operators: minimal normal subgroups and `G`-simplicity.

## Definitions

For a group `H` with an action of `G` by group automorphisms `ρ : G →* MulAut H`,
a `G`-subgroup is a subgroup invariant under all operators, and `H` is
`G`-simple when it is nontrivial and its only `G`-subgroups are `1` and `H`.
-/

/-- A subgroup `L` of a `G`-group `H` is a `G`-subgroup if it is invariant under
every operator`g ∈ G`. -/
def IsGSubgroup {G H : Type*} [Group G] [Group H] (ρ : G →* MulAut H)
    (L : Subgroup H) : Prop :=
  ∀ g : G, ∀ x ∈ L, ρ g x ∈ L

/-- A `G`-group `H` is `G`-simple if it is nontrivial and its only normal
`G`-subgroups are `1` and `H`. -/
def IsGSimple {G H : Type*} [Group G] [Group H] (ρ : G →* MulAut H) : Prop :=
  Nontrivial H ∧ ∀ L : Subgroup H, L.Normal → IsGSubgroup ρ L → L = ⊥ ∨ L = ⊤

/-- A minimal normal subgroup of a group `G`. -/
def IsMinimalNormal {G : Type*} [Group G] (N : Subgroup G) : Prop :=
  N.Normal ∧ N ≠ ⊥ ∧ ∀ L : Subgroup G, L.Normal → L ≤ N → L = ⊥ ∨ L = N

/-- The conjugation action of `G` on `H/K`, viewed as the subgroup
`H.map (QuotientGroup.mk' K)` of `G/K`.  An element `g ∈ G` acts on the coset
`hK` as `g h g⁻¹ K`. -/
noncomputable def quotientConjHom {G : Type*} [Group G] (K H : Subgroup G)
    [K.Normal] [H.Normal] :
    G →* MulAut (H.map (QuotientGroup.mk' K)) :=
  (MulAut.conjNormal (H := H.map (QuotientGroup.mk' K))).comp
    (QuotientGroup.mk' K)

/-- The coset `hK`, as an element of `H.map (QuotientGroup.mk' K)`. -/
def cosetMK {G : Type*} [Group G] (K H : Subgroup G) [K.Normal] (h : H) :
    H.map (QuotientGroup.mk' K) :=
  ⟨QuotientGroup.mk' K (h : G), Subgroup.mem_map.mpr ⟨h, h.2, rfl⟩⟩

/-- Under the conjugation action of `G` on a normal subgroup `N`, a subgroup of
`N` is a `G`-subgroup exactly when its image in `G` is a normal subgroup of `G`. -/
lemma isGSubgroup_conjNormal_iff {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (L : Subgroup N) :
    IsGSubgroup (MulAut.conjNormal (H := N)) L ↔ (L.map N.subtype).Normal := by
  constructor
  · intro h
    constructor
    intro x hx g
    rw [Subgroup.mem_map] at hx ⊢
    obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨MulAut.conjNormal g y, h g y hy, ?_⟩
    exact MulAut.conjNormal_apply g y
  · intro h g x hx
    rw [← Subgroup.mem_map_iff_mem N.subtype_injective]
    change ((MulAut.conjNormal g x : N) : G) ∈ Subgroup.map N.subtype L
    rw [MulAut.conjNormal_apply]
    exact h.conj_mem x.val (Subgroup.mem_map.mpr ⟨x, hx, rfl⟩) g

/-- A `G`-subgroup of `N` under the conjugation action is normal in `N`. -/
lemma normal_of_isGSubgroup_conjNormal {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (L : Subgroup N) (h : IsGSubgroup (MulAut.conjNormal (H := N)) L) : L.Normal := by
  constructor
  intro n hn g
  have hmem : MulAut.conjNormal (H := N) (g : G) n ∈ L := h (g : G) n hn
  have heq : (MulAut.conjNormal (H := N) (g : G) n : N) = g * n * g⁻¹ := by
    apply Subtype.ext
    rw [MulAut.conjNormal_apply]
    rfl
  rwa [← heq]

lemma map_top_subtype_eq {G : Type*} [Group G] (N : Subgroup G) :
    (⊤ : Subgroup N).map N.subtype = N := by
  rw [Subgroup.map_top, Subgroup.range_subtype]

/-- Part (a): a normal subgroup `N` of `G` is minimal normal iff it is `G`-simple. -/
lemma isMinimalNormal_iff_isGSimple {G : Type*} [Group G] (N : Subgroup G) [N.Normal] :
    IsMinimalNormal N ↔ IsGSimple (MulAut.conjNormal (H := N)) := by
  constructor
  · rintro ⟨_, hne, hmin⟩
    refine ⟨(Subgroup.nontrivial_iff_ne_bot N).mpr hne, ?_⟩
    intro L _ hLG
    have hmapnorm : (L.map N.subtype).Normal :=
      (isGSubgroup_conjNormal_iff N L).mp hLG
    rcases hmin (L.map N.subtype) hmapnorm (Subgroup.map_subtype_le L) with hbot | htop
    · left
      exact Subgroup.map_subtype_inj.mp (by rw [hbot, Subgroup.map_bot])
    · right
      exact Subgroup.map_subtype_inj.mp (by rw [htop, map_top_subtype_eq])
  · rintro ⟨hnt, hsimple⟩
    refine ⟨inferInstance, (Subgroup.nontrivial_iff_ne_bot N).mp hnt, ?_⟩
    intro L hLnorm hLN
    let L' : Subgroup N := L.subgroupOf N
    have hmap : L'.map N.subtype = L := Subgroup.map_subgroupOf_eq_of_le hLN
    have hL'norm : L'.Normal :=
      Subgroup.Normal.of_map_subtype (K := N) (L := L') (by rw [hmap]; exact hLnorm)
    have hL'G : IsGSubgroup (MulAut.conjNormal (H := N)) L' :=
      (isGSubgroup_conjNormal_iff N L').mpr (by rw [hmap]; exact hLnorm)
    rcases hsimple L' hL'norm hL'G with hbot | htop
    · left
      rw [← hmap, hbot, Subgroup.map_bot]
    · right
      rw [← hmap, htop, map_top_subtype_eq]

lemma isGSubgroup_quotientConjHom_iff {G : Type*} [Group G]
    (K H : Subgroup G) [K.Normal] [H.Normal]
    (L : Subgroup (H.map (QuotientGroup.mk' K))) :
    IsGSubgroup (quotientConjHom K H) L ↔
      (L.map (H.map (QuotientGroup.mk' K)).subtype).Normal := by
  rw [← isGSubgroup_conjNormal_iff (H.map (QuotientGroup.mk' K)) L]
  constructor
  · intro h q x hx
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K q
    exact h g x hx
  · intro h g x hx
    exact h (QuotientGroup.mk' K g) x hx

lemma normal_of_isGSubgroup_quotientConjHom {G : Type*} [Group G]
    (K H : Subgroup G) [K.Normal] [H.Normal]
    (L : Subgroup (H.map (QuotientGroup.mk' K)))
    (h : IsGSubgroup (quotientConjHom K H) L) : L.Normal := by
  apply normal_of_isGSubgroup_conjNormal (H.map (QuotientGroup.mk' K)) L
  intro q x hx
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K q
  exact h g x hx

lemma quotientConjHom_cosetMK_val {G : Type*} [Group G]
    (K H : Subgroup G) [K.Normal] [H.Normal] (g : G) (h : H) :
    ((quotientConjHom K H) g (cosetMK K H h)).val =
      QuotientGroup.mk' K (g * (h : G) * g⁻¹) := by
  change ((MulAut.conjNormal (H := H.map (QuotientGroup.mk' K))
    (QuotientGroup.mk' K g)) (cosetMK K H h)).val = _
  rw [MulAut.conjNormal_apply]
  simp [cosetMK]

lemma quotientConjHom_eq_conjNormal {G : Type*} [Group G]
    (K H : Subgroup G) [K.Normal] [H.Normal] (g : G)
    (x : H.map (QuotientGroup.mk' K)) :
    (quotientConjHom K H) g x =
      (MulAut.conjNormal (H := H.map (QuotientGroup.mk' K))
        (QuotientGroup.mk' K g)) x := rfl

lemma isGSimple_quotientConjHom_iff {G : Type*} [Group G]
    (K H : Subgroup G) [K.Normal] [H.Normal] (hkH : K < H) :
    IsGSimple (quotientConjHom K H) ↔
      IsMinimalNormal (H.map (QuotientGroup.mk' K)) := by
  have hH'normal : (H.map (QuotientGroup.mk' K)).Normal :=
    (inferInstance : H.Normal).map _ (QuotientGroup.mk'_surjective K)
  have hH'ne : H.map (QuotientGroup.mk' K) ≠ ⊥ := by
    intro hbot
    have hle : H ≤ K := by
      have := (Subgroup.map_eq_bot_iff H).mp hbot
      rwa [QuotientGroup.ker_mk'] at this
    exact (not_le_of_gt hkH) hle
  have hcond :
      (∀ L : Subgroup (H.map (QuotientGroup.mk' K)),
        L.Normal → IsGSubgroup (quotientConjHom K H) L → L = ⊥ ∨ L = ⊤) ↔
      (∀ M : Subgroup (G ⧸ K), M.Normal → M ≤ H.map (QuotientGroup.mk' K) →
        M = ⊥ ∨ M = H.map (QuotientGroup.mk' K)) := by
    constructor
    · intro h M hMnorm hMle
      let L : Subgroup (H.map (QuotientGroup.mk' K)) :=
        M.subgroupOf (H.map (QuotientGroup.mk' K))
      have hLmap : L.map (H.map (QuotientGroup.mk' K)).subtype = M :=
        Subgroup.map_subgroupOf_eq_of_le hMle
      have hLG : IsGSubgroup (quotientConjHom K H) L :=
        (isGSubgroup_quotientConjHom_iff K H L).mpr (by rw [hLmap]; exact hMnorm)
      exact h L (normal_of_isGSubgroup_quotientConjHom K H L hLG) hLG |>.elim
        (fun hbot => Or.inl (by rw [← hLmap, hbot, Subgroup.map_bot]))
        (fun htop => Or.inr (by rw [← hLmap, htop, map_top_subtype_eq]))
    · intro h L _ hLG
      have hmapnorm : (L.map (H.map (QuotientGroup.mk' K)).subtype).Normal :=
        (isGSubgroup_quotientConjHom_iff K H L).mp hLG
      rcases h (L.map (H.map (QuotientGroup.mk' K)).subtype) hmapnorm
        (Subgroup.map_subtype_le L) with hbot | htop
      · left
        exact Subgroup.map_subtype_inj.mp (by rw [hbot, Subgroup.map_bot])
      · right
        exact Subgroup.map_subtype_inj.mp (by rw [htop, map_top_subtype_eq])
  constructor
  · rintro ⟨_, hsimple⟩
    exact ⟨hH'normal, hH'ne, hcond.mp hsimple⟩
  · rintro ⟨_, hne, hmin⟩
    exact ⟨(Subgroup.nontrivial_iff_ne_bot _).mpr hne, hcond.mpr hmin⟩

lemma isMinimalNormal_quotient_iff {G : Type*} [Group G]
    (K H : Subgroup G) [K.Normal] [H.Normal] (hkH : K < H) :
    IsMinimalNormal (H.map (QuotientGroup.mk' K)) ↔
      ∀ L : Subgroup G, L.Normal → ¬ (K < L ∧ L < H) := by
  have hH'normal : (H.map (QuotientGroup.mk' K)).Normal :=
    (inferInstance : H.Normal).map _ (QuotientGroup.mk'_surjective K)
  constructor
  · rintro ⟨_, _, hmin⟩ L hLnorm ⟨hKL, hLH⟩
    let M : Subgroup (G ⧸ K) := L.map (QuotientGroup.mk' K)
    have hMnorm : M.Normal := hLnorm.map _ (QuotientGroup.mk'_surjective K)
    have hMle : M ≤ H.map (QuotientGroup.mk' K) := Subgroup.map_mono hLH.le
    rcases hmin M hMnorm hMle with hbot | htop
    · have hleK : L ≤ K := by
        have := (Subgroup.map_eq_bot_iff L).mp hbot
        rwa [QuotientGroup.ker_mk'] at this
      exact (not_le_of_gt hKL) hleK
    · have hLH_eq : L = H := by
        have h1 : L.map (QuotientGroup.mk' K) = H.map (QuotientGroup.mk' K) := htop
        have h2 := (Subgroup.map_eq_map_iff (f := QuotientGroup.mk' K)).mp h1
        rw [QuotientGroup.ker_mk', sup_eq_left.mpr hKL.le,
          sup_eq_left.mpr hkH.le] at h2
        exact h2
      exact (ne_of_lt hLH) hLH_eq
  · intro hNo
    refine ⟨hH'normal, ?_, ?_⟩
    · intro hbot
      have hleK : H ≤ K := by
        have := (Subgroup.map_eq_bot_iff H).mp hbot
        rwa [QuotientGroup.ker_mk'] at this
      exact (not_le_of_gt hkH) hleK
    · intro M hMnorm hMle
      let L : Subgroup G := M.comap (QuotientGroup.mk' K)
      have hLnorm : L.Normal := hMnorm.comap (QuotientGroup.mk' K)
      have hKleL : K ≤ L := QuotientGroup.le_comap_mk' K M
      have hLleH : L ≤ H := by
        have h1 := Subgroup.comap_mono (f := QuotientGroup.mk' K) hMle
        rwa [QuotientGroup.comap_map_mk' K H, sup_eq_right.mpr hkH.le] at h1
      have hLK : L = K ∨ L = H := by
        by_contra hcon
        push Not at hcon
        exact hNo L hLnorm ⟨lt_of_le_of_ne hKleL hcon.1.symm,
          lt_of_le_of_ne hLleH hcon.2⟩
      have hMmap : M = (M.comap (QuotientGroup.mk' K)).map (QuotientGroup.mk' K) :=
        (Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective K) M).symm
      have hLK' : M.comap (QuotientGroup.mk' K) = K ∨
          M.comap (QuotientGroup.mk' K) = H := hLK
      rcases hLK' with hL | hL
      · left
        rw [hMmap, hL, QuotientGroup.map_mk'_self]
      · right
        rw [hMmap, hL]

theorem main :
    -- (a0) Under conjugation, the `G`-subgroups of a normal subgroup `N` are
    -- exactly the normal subgroups of `G` contained in `N`.
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal],
      ∀ L : Subgroup N,
        IsGSubgroup (MulAut.conjNormal (H := N)) L ↔
          (L.map N.subtype).Normal) ∧
    -- (a) A normal subgroup `N` of `G` is minimal normal iff `N` is `G`-simple.
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal],
      IsMinimalNormal N ↔ IsGSimple (MulAut.conjNormal (H := N))) ∧
    -- (b0) The action of `g` on `hK` is `hK ↦ g h g⁻¹ K`.
    (∀ (G : Type*) [Group G] (K H : Subgroup G) [K.Normal] [H.Normal],
      ∀ (g : G) (h : H),
        ((quotientConjHom K H) g (cosetMK K H h)).val =
          QuotientGroup.mk' K (g * (h : G) * g⁻¹)) ∧
    -- (b1) This action is the restriction of conjugation by `gK` in `G/K`.
    (∀ (G : Type*) [Group G] (K H : Subgroup G) [K.Normal] [H.Normal],
      ∀ (g : G) (x : H.map (QuotientGroup.mk' K)),
        (quotientConjHom K H) g x =
          (MulAut.conjNormal (H := H.map (QuotientGroup.mk' K))
            (QuotientGroup.mk' K g)) x) ∧
    -- (b2) A subgroup of `H/K` is a `G`-subgroup iff it is normal in `G/K`.
    (∀ (G : Type*) [Group G] (K H : Subgroup G) [K.Normal] [H.Normal],
      ∀ L : Subgroup (H.map (QuotientGroup.mk' K)),
        IsGSubgroup (quotientConjHom K H) L ↔
          (L.map (H.map (QuotientGroup.mk' K)).subtype).Normal) ∧
    -- (b3) Every `G`-subgroup of `H/K` is also normal in `H/K`.
    (∀ (G : Type*) [Group G] (K H : Subgroup G) [K.Normal] [H.Normal],
      ∀ L : Subgroup (H.map (QuotientGroup.mk' K)),
        IsGSubgroup (quotientConjHom K H) L → L.Normal) ∧
    -- (b4) `H/K`, as a `G`-group, is `G`-simple iff `H/K` is a minimal
    -- normal subgroup of `G/K`.
    (∀ (G : Type*) [Group G] (K H : Subgroup G) [K.Normal] [H.Normal],
      K < H →
        (IsGSimple (quotientConjHom K H) ↔
          IsMinimalNormal (H.map (QuotientGroup.mk' K)))) ∧
    -- (b5) By the correspondence theorem, this says that no normal subgroup of
    -- `G` lies strictly between `K` and `H` (the chief-factor condition).
    (∀ (G : Type*) [Group G] (K H : Subgroup G) [K.Normal] [H.Normal],
      K < H →
        (IsMinimalNormal (H.map (QuotientGroup.mk' K)) ↔
          ∀ L : Subgroup G, L.Normal → ¬ (K < L ∧ L < H))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G _ N _ L
    exact isGSubgroup_conjNormal_iff N L
  · intro G _ N _
    exact isMinimalNormal_iff_isGSimple N
  · intro G _ K H _ _ g h
    exact quotientConjHom_cosetMK_val K H g h
  · intro G _ K H _ _ g x
    exact quotientConjHom_eq_conjNormal K H g x
  · intro G _ K H _ _ L
    exact isGSubgroup_quotientConjHom_iff K H L
  · intro G _ K H _ _ L h
    exact normal_of_isGSubgroup_quotientConjHom K H L h
  · intro G _ K H _ _ hkH
    exact isGSimple_quotientConjHom_iff K H hkH
  · intro G _ K H _ _ hkH
    exact isMinimalNormal_quotient_iff K H hkH

end Arche.Lessons.EasyPieces.OperatorSimpleMinimalNormal
