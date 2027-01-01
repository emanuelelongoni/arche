import Mathlib

/-! Certificate of `x.grp.homs.characteristic-subgroups.06.solution`. Written in River Pilot, set up with DeepSeek V4.1 Flash (the run does not record its model); read against the text by two Opus 5.6 sessions. -/

namespace Arche.Lessons.EasyPieces.NormalOfOrderTwo

namespace Ex06

private def conjAut {G : Type*} [Group G] {N : Subgroup G} [N.Normal] (g : G) :
    MulAut N where
  toFun x :=
    ⟨g * (x : G) * g⁻¹, (inferInstance : N.Normal).conj_mem (x : G) x.property g⟩
  invFun x := ⟨g⁻¹ * (x : G) * g, by
    simpa using (inferInstance : N.Normal).conj_mem (x : G) x.property g⁻¹⟩
  left_inv x := by
    apply Subtype.ext
    simp [mul_assoc]
  right_inv x := by
    apply Subtype.ext
    simp [mul_assoc]
  map_mul' x y := by
    apply Subtype.ext
    simp [mul_assoc]

private def conjHom {G : Type*} [Group G] {N : Subgroup G} [N.Normal] :
    G →* MulAut N where
  toFun := conjAut (N := N)
  map_one' := by
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    simp [conjAut]
  map_mul' a b := by
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    simp [conjAut, mul_assoc]

private lemma conjHom_ker {G : Type*} [Group G] {N : Subgroup G} [N.Normal] :
    (conjHom (G := G) (N := N)).ker = Subgroup.centralizer (N : Set G) := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_centralizer_iff]
  constructor
  · intro h x hx
    have hg : (conjHom (G := G) (N := N) g) ⟨x, hx⟩ = ⟨x, hx⟩ := by
      simpa using congrArg (fun f : MulAut N => f ⟨x, hx⟩) h
    have hval : g * x * g⁻¹ = x := congrArg Subtype.val hg
    have hgx : g * x = x * g := by
      simpa [mul_assoc] using congrArg (fun z : G => z * g) hval
    exact hgx.symm
  · intro h
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    change g * (x : G) * g⁻¹ = (x : G)
    have hxg : (x : G) * g = g * (x : G) := h (x : G) x.property
    calc
      g * (x : G) * g⁻¹ = ((x : G) * g) * g⁻¹ := by rw [hxg.symm]
      _ = (x : G) := by simp [mul_assoc]

end Ex06

theorem main (G : Type*) [Group G] (N : Subgroup G) [N.Normal]
    (hN : Nat.card N = 2) :
    (∃ n : G, n ∈ N ∧ n ≠ 1 ∧ (N : Set G) = ({1, n} : Set G) ∧
      (∀ g : G, g * n * g⁻¹ ∈ N) ∧
      (∀ g : G, g * n * g⁻¹ ≠ 1) ∧
      (∀ g : G, g * n * g⁻¹ = n) ∧
      (∀ g : G, g * n = n * g) ∧
      n ∈ Subgroup.center G) ∧
    N ≤ Subgroup.center G ∧
    Subgroup.centralizer (N : Set G) = ⊤ ∧
    (∃ f : (G ⧸ Subgroup.centralizer (N : Set G)) →* MulAut N,
      Function.Injective f) ∧
    (∀ φ : MulAut N, φ = 1) := by
  obtain ⟨nN, hnN_ne, hnN_unique⟩ :=
    (Nat.card_eq_two_iff' (1 : N)).mp hN
  let nG : G := (nN : G)
  have hnG_ne : nG ≠ 1 := by
    intro h
    exact hnN_ne (Subtype.ext h)
  have hN_eq : (N : Set G) = ({1, nG} : Set G) := by
    ext x
    constructor
    · intro hx
      let xN : N := ⟨x, hx⟩
      by_cases hx1 : x = 1
      · simp [hx1]
      · have hxN_ne : xN ≠ 1 := by
          intro h
          apply hx1
          exact congrArg Subtype.val h
        have hxn : xN = nN := hnN_unique xN hxN_ne
        have hxeq : x = nG := congrArg Subtype.val hxn
        simp [hxeq]
    · intro hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact N.one_mem
      · exact nN.property
  have hconj_mem : ∀ g : G, g * nG * g⁻¹ ∈ N := fun g =>
    (inferInstance : N.Normal).conj_mem nG nN.property g
  have hconj_ne : ∀ g : G, g * nG * g⁻¹ ≠ 1 := by
    intro g h
    apply hnG_ne
    simpa [mul_assoc] using congrArg (fun z : G => g⁻¹ * z * g) h
  have hconj_eq : ∀ g : G, g * nG * g⁻¹ = nG := by
    intro g
    let yN : N := ⟨g * nG * g⁻¹, hconj_mem g⟩
    have hy_ne : yN ≠ 1 := by
      intro hy
      exact hconj_ne g (congrArg Subtype.val hy)
    have hy_eq : yN = nN := hnN_unique yN hy_ne
    exact congrArg Subtype.val hy_eq
  have hcomm : ∀ g : G, g * nG = nG * g := by
    intro g
    simpa [mul_assoc] using congrArg (fun z : G => z * g) (hconj_eq g)
  have hcenter_n : nG ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    exact hcomm
  have hNlecenter : N ≤ Subgroup.center G := by
    intro x hx
    let xN : N := ⟨x, hx⟩
    by_cases hx1 : xN = 1
    · have hxeq : x = 1 := congrArg Subtype.val hx1
      rw [hxeq]
      exact (Subgroup.center G).one_mem
    · have hxn : xN = nN := hnN_unique xN hx1
      have hxeq : x = nG := congrArg Subtype.val hxn
      rw [hxeq]
      exact hcenter_n
  have hCtop : Subgroup.centralizer (N : Set G) = ⊤ :=
    (Subgroup.centralizer_eq_top_iff_subset).mpr hNlecenter
  have hker : (Ex06.conjHom (G := G) (N := N)).ker =
      Subgroup.centralizer (N : Set G) := Ex06.conjHom_ker
  have hemp : ∃ f : (G ⧸ Subgroup.centralizer (N : Set G)) →* MulAut N,
      Function.Injective f := by
    let C : Subgroup G := Subgroup.centralizer (N : Set G)
    refine ⟨QuotientGroup.lift C (Ex06.conjHom (G := G) (N := N)) (by rw [hker]), ?_⟩
    rw [QuotientGroup.injective_lift_iff]
    exact hker.symm
  have haut_triv : ∀ φ : MulAut N, φ = 1 := by
    intro φ
    apply MulEquiv.ext
    intro x
    by_cases hx : x = 1
    · rw [hx]
      simp
    · have hxn : x = nN := hnN_unique x hx
      rw [hxn]
      have hφn_ne : φ nN ≠ 1 := by
        intro h
        apply hnN_ne
        apply φ.injective
        simpa using h
      have hφn_eq : φ nN = nN := hnN_unique (φ nN) hφn_ne
      simpa using hφn_eq
  refine ⟨⟨nG, nN.property, hnG_ne, hN_eq, hconj_mem, hconj_ne,
    hconj_eq, hcomm, hcenter_n⟩, hNlecenter, hCtop, hemp, haut_triv⟩

end Arche.Lessons.EasyPieces.NormalOfOrderTwo
