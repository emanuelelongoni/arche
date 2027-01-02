import Arche.Lessons.CertFour.AbDual.Shared

namespace Arche.Lessons.CertFour.AbDual.DualOfProduct
open Shared

variable {G : Type*} [Group G]

/-- Two factors: restriction to the factors is an isomorphism, with the stated inverse. -/
theorem two (A B : Subgroup G) (hA : A.Normal) (hB : B.Normal) (hAB : A ⊓ B = ⊥)
    (hgen : ∀ g : G, ∃ a ∈ A, ∃ b ∈ B, g = a * b) :
    ∃ Φ : Dual G ≃* Dual A × Dual B,
      (∀ χ, Φ χ = (res A χ, res B χ)) ∧
      ∀ (α : Dual A) (β : Dual B) (a : A) (b : B), Φ.symm (α, β) (a * b : G) = α a * β b := by
  have comm : ∀ (a : A) (b : B), (a : G) * b = b * a := fun a b =>
    Subgroup.commute_of_normal_of_disjoint A B hA hB (disjoint_iff.2 hAB) a b a.2 b.2
  have uniq : ∀ (a a' : A) (b b' : B), (a * b : G) = a' * b' → a = a' ∧ b = b' := by
    intro a a' b b' h
    have h1 : ((a' : G)⁻¹ * a) = b' * (b : G)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, h, inv_mul_cancel_left]
    have h2 : ((a' : G)⁻¹ * a) ∈ A ⊓ B :=
      ⟨A.mul_mem (A.inv_mem a'.2) a.2, h1 ▸ B.mul_mem b'.2 (B.inv_mem b.2)⟩
    rw [hAB, Subgroup.mem_bot] at h2
    have h3 : (a : G) = a' := (inv_mul_eq_one.1 h2).symm
    refine ⟨Subtype.ext h3, Subtype.ext ?_⟩
    rw [h3] at h
    exact mul_left_cancel h
  choose p hp q hq hpq using hgen
  let P : G → A := fun g => ⟨p g, hp g⟩
  let Q : G → B := fun g => ⟨q g, hq g⟩
  have hPQ : ∀ g, g = P g * Q g := hpq
  have hP : ∀ (a : A) (b : B), P (a * b) = a ∧ Q (a * b) = b := fun a b =>
    uniq _ _ _ _ (hPQ _).symm
  let Φ : Dual G →* Dual A × Dual B := (res A).prod (res B)
  have inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_one]
    intro χ hχ
    ext g
    have h1 : χ (P g) = 1 := DFunLike.congr_fun (congrArg Prod.fst hχ) (P g)
    have h2 : χ (Q g) = 1 := DFunLike.congr_fun (congrArg Prod.snd hχ) (Q g)
    rw [hPQ g, map_mul, h1, h2, mul_one, MonoidHom.one_apply]
  let Ψ : Dual A × Dual B → Dual G := fun αβ => MonoidHom.mk' (fun g => αβ.1 (P g) * αβ.2 (Q g)) (by
    intro g h
    have e : g * h = ((P g * P h : A) : G) * ((Q g * Q h : B) : G) := by
      conv_lhs => rw [hPQ g, hPQ h]
      push_cast
      rw [mul_assoc, mul_assoc, ← mul_assoc (Q g : G), ← comm, mul_assoc]
    rw [e, (hP _ _).1, (hP _ _).2, map_mul, map_mul]
    exact mul_mul_mul_comm _ _ _ _)
  have hΨ : ∀ (αβ : Dual A × Dual B) (a : A) (b : B), Ψ αβ (a * b : G) = αβ.1 a * αβ.2 b := by
    intro αβ a b
    change αβ.1 (P (a * b)) * αβ.2 (Q (a * b)) = _
    rw [(hP a b).1, (hP a b).2]
  have right : ∀ αβ, Φ (Ψ αβ) = αβ := by
    rintro ⟨α, β⟩
    refine Prod.ext (MonoidHom.ext fun a => ?_) (MonoidHom.ext fun b => ?_)
    · have := hΨ (α, β) a 1
      rw [OneMemClass.coe_one, mul_one, map_one, mul_one] at this
      exact this
    · have := hΨ (α, β) 1 b
      rw [OneMemClass.coe_one, one_mul, map_one, one_mul] at this
      exact this
  let E : Dual G ≃* Dual A × Dual B := MulEquiv.ofBijective Φ ⟨inj, fun x => ⟨Ψ x, right x⟩⟩
  refine ⟨E, fun _ => rfl, fun α β a b => ?_⟩
  have : E.symm (α, β) = Ψ (α, β) := by rw [MulEquiv.symm_apply_eq]; exact (right _).symm
  rw [this, hΨ]

/-- The multiplication map of an internal product of a list of factors, as an ordered product. -/
theorem prod_ofFn {s : ℕ} {A : Fin s → Subgroup G} (h : IsInternalProduct A) (a : ∀ i, A i) :
    Subgroup.noncommPiCoprod h.comm a = (List.ofFn fun i => (a i : G)).prod := by
  rw [Subgroup.noncommPiCoprod_apply, List.ofFn_eq_map]
  exact Multiset.noncommProd_coe ((List.finRange s).map fun i => (a i : G)) _

/-- `s` factors. -/
theorem many {s : ℕ} (A : Fin s → Subgroup G) (h : IsInternalProduct A) :
    ∃ Φ : Dual G ≃* ∀ i, Dual (A i),
      (∀ χ i, Φ χ i = res (A i) χ) ∧
      ∀ (α : ∀ i, Dual (A i)) (a : ∀ i, A i),
        Φ.symm α (List.ofFn fun i => (a i : G)).prod = ∏ i, α i (a i) := by
  let μ : (∀ i, A i) ≃* G := MulEquiv.ofBijective _ h.bijective
  have hμ : ∀ a, μ a = (List.ofFn fun i => (a i : G)).prod := prod_ofFn h
  have hsingle : ∀ i (x : A i), μ (Pi.mulSingle i x) = x := fun i x =>
    Subgroup.noncommPiCoprod_mulSingle (hcomm := h.comm) i x
  let Φ : Dual G →* ∀ i, Dual (A i) := MonoidHom.pi fun i => res (A i)
  have value : ∀ (χ : Dual G) (a : ∀ i, A i), χ (μ a) = ∏ i, χ (a i) := by
    intro χ a
    rw [hμ, map_list_prod, List.map_ofFn, List.prod_ofFn]
    rfl
  have inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_one]
    intro χ hχ
    ext g
    obtain ⟨a, rfl⟩ := μ.surjective g
    rw [value, Finset.prod_eq_one fun i _ => ?_, MonoidHom.one_apply]
    exact DFunLike.congr_fun (congrFun hχ i) (a i)
  let Ψ : (∀ i, Dual (A i)) → Dual G := fun α =>
    { toFun := fun g => ∏ i, α i (μ.symm g i)
      map_one' := by simp
      map_mul' := fun g h => by simp [Finset.prod_mul_distrib] }
  have hΨ : ∀ α a, Ψ α (μ a) = ∏ i, α i (a i) := fun α a => by
    change ∏ i, α i (μ.symm (μ a) i) = _
    rw [μ.symm_apply_apply]
  have right : ∀ α, Φ (Ψ α) = α := by
    intro α
    funext i
    ext x
    change ((Ψ α (x : G) : ℂˣ) : ℂ) = _
    rw [← hsingle i x, hΨ, Finset.prod_eq_single i, Pi.mulSingle_eq_same]
    · intro j _ hj
      rw [Pi.mulSingle_eq_of_ne hj, map_one]
    · simp
  let E : Dual G ≃* ∀ i, Dual (A i) := MulEquiv.ofBijective Φ ⟨inj, fun x => ⟨Ψ x, right x⟩⟩
  refine ⟨E, fun _ _ => rfl, fun α a => ?_⟩
  have : E.symm α = Ψ α := by rw [MulEquiv.symm_apply_eq]; exact (right _).symm
  rw [this, ← hμ, hΨ]

/-- The coordinate subgroup of an external product. -/
abbrev coord {s : ℕ} (K : Fin s → Type*) [∀ i, Group (K i)] (i : Fin s) : Subgroup (∀ i, K i) :=
  (MonoidHom.mulSingle K i).range

/-- An external product is the internal product of its coordinate subgroups. -/
theorem coord_internal {s : ℕ} (K : Fin s → Type*) [∀ i, Group (K i)] :
    IsInternalProduct (coord K) := by
  have mem : ∀ i (x : ∀ i, K i), x ∈ coord K i ↔ ∀ j, j ≠ i → x j = 1 := by
    intro i x
    constructor
    · rintro ⟨y, rfl⟩ j hj
      exact Pi.mulSingle_eq_of_ne hj y
    · intro h
      refine ⟨x i, funext fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; simp
      · simp [Pi.mulSingle_eq_of_ne hj, h j hj]
  refine ⟨fun i => ⟨fun x hx g => ?_⟩, fun i => ?_, ?_⟩
  · rw [mem] at hx ⊢
    intro j hj
    simp [hx j hj]
  · rw [Subgroup.disjoint_def]
    intro x hx hx'
    have hle : (⨆ j, ⨆ (_ : j ≠ i), coord K j) ≤ (Pi.evalMonoidHom K i).ker :=
      iSup₂_le fun j hj y hy => (mem j y).1 hy i hj.symm
    funext j
    by_cases hj : j = i
    · subst hj; exact hle hx'
    · exact (mem i x).1 hx j hj
  · rw [eq_top_iff]
    intro x _
    have hc : Pairwise fun i j : Fin s => ∀ x y : ∀ i, K i, x ∈ coord K i → y ∈ coord K j →
        Commute x y := by
      rintro i j hij _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
      exact Pi.mulSingle_commute hij x y
    rw [← Subgroup.noncommPiCoprod_range (hcomm := hc)]
    refine ⟨fun i => ⟨Pi.mulSingle i (x i), x i, rfl⟩, ?_⟩
    rw [Subgroup.noncommPiCoprod_apply]
    exact Finset.noncommProd_mulSingle x

/-- Source: `grp.abelian.dual-of-product.proof-restrict-to-the-factors`. -/
theorem dualOfProduct :
    (∀ (G : Type*) [Group G] (A B : Subgroup G), A.Normal → B.Normal → A ⊓ B = ⊥ →
      (∀ g : G, ∃ a ∈ A, ∃ b ∈ B, g = a * b) →
      ∃ Φ : Dual G ≃* Dual A × Dual B,
        (∀ χ, Φ χ = (res A χ, res B χ)) ∧
        ∀ (α : Dual A) (β : Dual B) (a : A) (b : B),
          Φ.symm (α, β) (a * b : G) = α a * β b) ∧
    (∀ (G : Type*) [Group G] (s : ℕ) (A : Fin s → Subgroup G), IsInternalProduct A →
      ∃ Φ : Dual G ≃* ∀ i, Dual (A i),
        (∀ χ i, Φ χ i = res (A i) χ) ∧
        ∀ (α : ∀ i, Dual (A i)) (a : ∀ i, A i),
          Φ.symm α (List.ofFn fun i => (a i : G)).prod = ∏ i, α i (a i)) ∧
    (∀ (s : ℕ) (K : Fin s → Type*) [∀ i, Group (K i)],
      ∃ Φ : Dual (∀ i, K i) ≃* ∀ i, Dual (K i),
        (∀ χ i (x : K i), Φ χ i x = χ (Pi.mulSingle i x)) ∧
        ∀ (α : ∀ i, Dual (K i)) (x : ∀ i, K i), Φ.symm α x = ∏ i, α i (x i)) := by
  refine ⟨fun G _ A B hA hB h1 h2 => two A B hA hB h1 h2, fun G _ s A h => many A h, ?_⟩
  intro s K _
  obtain ⟨Φ, h1, h2⟩ := many (coord K) (coord_internal K)
  -- each factor is identified with its coordinate subgroup
  let ι : ∀ i, K i ≃* coord K i := fun i => MonoidHom.ofInjective (Pi.mulSingle_injective i)
  have hι : ∀ i x, ((ι i x : coord K i) : ∀ i, K i) = Pi.mulSingle i x := fun _ _ => rfl
  let T : (∀ i, Dual (coord K i)) ≃* ∀ i, Dual (K i) :=
    MulEquiv.piCongrRight fun i => (ι i).symm.monoidHomCongrLeft
  refine ⟨Φ.trans T, fun χ i x => ?_, fun α x => ?_⟩
  · change Φ χ i (ι i x) = _
    rw [h1]
    rfl
  · have h3 := h2 (T.symm α) fun i => ι i (x i)
    have h4 : (List.ofFn fun i => ((ι i (x i) : coord K i) : ∀ i, K i)).prod = x := by
      rw [← prod_ofFn (coord_internal K), Subgroup.noncommPiCoprod_apply]
      exact Finset.noncommProd_mulSingle x
    rw [h4] at h3
    change Φ.symm (T.symm α) x = _
    rw [h3]
    refine Finset.prod_congr rfl fun i _ => ?_
    change α i ((ι i).symm (ι i (x i))) = _
    rw [MulEquiv.symm_apply_apply]

end Arche.Lessons.CertFour.AbDual.DualOfProduct
