import Arche.Lessons.CertFour.AbDual.DualOfCyclic

namespace Arche.Lessons.CertFour.AbDual.ExtensionOneElement
open Shared

variable {G : Type*} [CommGroup G]

/-- Restriction from a subgroup to a smaller one. -/
abbrev resLE {L M : Subgroup G} (h : L ≤ M) (χ : Dual M) : Dual L := χ.comp (Subgroup.inclusion h)

/-- (R): the equation `w ^ m = z` has exactly `m` solutions in `ℂˣ`. -/
theorem card_roots (m : ℕ) (hm : 0 < m) (z : ℂˣ) : Nat.card {w : ℂˣ // w ^ m = z} = m := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (z : ℂ) hm
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne'] at hc
    exact z.ne_zero hc.symm
  let w₀ : ℂˣ := Units.mk0 c hc0
  have hw : w₀ ^ m = z := Units.ext (by simpa [w₀] using hc)
  have : NeZero m := ⟨hm.ne'⟩
  refine Eq.trans (Nat.card_congr (β := rootsOfUnity m ℂ)
    { toFun := fun w => ⟨w₀⁻¹ * w, by rw [mem_rootsOfUnity, mul_pow, inv_pow, hw, w.2,
        inv_mul_cancel]⟩
      invFun := fun u => ⟨w₀ * u, by rw [mul_pow, hw, (mem_rootsOfUnity _ _).1 u.2, mul_one]⟩
      left_inv := fun w => Subtype.ext (mul_inv_cancel_left _ _)
      right_inv := fun u => Subtype.ext (inv_mul_cancel_left _ _) }) (Complex.card_rootsOfUnity m)

/-- The least positive power of `x` that lies in `L` is the index of `L` in `⟨L, x⟩`. -/
theorem exists_index [Finite G] (L : Subgroup G) (x : G) :
    ∃ m : ℕ, 0 < m ∧ (∀ t : ℤ, x ^ t ∈ L ↔ (m : ℤ) ∣ t) ∧
      L.relIndex (L ⊔ Subgroup.zpowers x) = m := by
  let q := QuotientGroup.mk' L
  refine ⟨orderOf (q x), orderOf_pos _, fun t => ?_, ?_⟩
  · rw [orderOf_dvd_iff_zpow_eq_one, ← map_zpow]
    exact (QuotientGroup.eq_one_iff _).symm
  · -- the cosets `L, L x, …` are the powers of the class of `x`
    have h1 := Subgroup.relIndex_ker (K := L ⊔ Subgroup.zpowers x) q
    rw [QuotientGroup.ker_mk'] at h1
    rw [h1, Subgroup.map_sup, QuotientGroup.map_mk'_self, bot_sup_eq, MonoidHom.map_zpowers,
      Nat.card_zpowers]

/-- Step 1: exactly `[⟨L, x⟩ : L]` characters of `⟨L, x⟩` extend a character of `L`. -/
theorem one_step [Finite G] (L : Subgroup G) (lam : Dual L) (x : G) (M : Subgroup G)
    (hM : M = L ⊔ Subgroup.zpowers x) (hLM : L ≤ M) :
    Nat.card {χ : Dual M // resLE hLM χ = lam} = L.relIndex M := by
  obtain ⟨m, hm, hT, hidx⟩ := exists_index L x
  rw [← hM] at hidx
  have hxM : x ∈ M := hM ▸ (le_sup_right : _ ≤ L ⊔ Subgroup.zpowers x) (Subgroup.mem_zpowers x)
  -- (a) the elements of `M` are the products `l x ^ j`
  have ex : ∀ y : M, ∃ (l : L) (j : ℤ), (l : G) * x ^ j = y := by
    rintro ⟨y, hy⟩
    rw [hM] at hy
    obtain ⟨l, hl, _, ⟨j, rfl⟩, h⟩ := Subgroup.mem_sup.1 hy
    exact ⟨⟨l, hl⟩, j, h⟩
  have hxm : x ^ m ∈ L := by
    have := (hT m).2 dvd_rfl
    rwa [zpow_natCast] at this
  let z : ℂˣ := lam ⟨x ^ m, hxm⟩
  -- (d) a character is determined by its value at `x`
  have value : ∀ χ : Dual M, resLE hLM χ = lam → ∀ (y : M) (l : L) (j : ℤ), (l : G) * x ^ j = y →
      χ y = lam l * χ ⟨x, hxM⟩ ^ j := by
    rintro χ rfl y l j h
    have : y = Subgroup.inclusion hLM l * (⟨x, hxM⟩ : M) ^ j := Subtype.ext (by simp [← h])
    rw [this, map_mul, map_zpow]
    rfl
  -- the formula is well defined as soon as `w ^ m = z`
  have wd : ∀ w : ℂˣ, w ^ m = z → ∀ (l l' : L) (j j' : ℤ), (l : G) * x ^ j = l' * x ^ j' →
      lam l * w ^ j = lam l' * w ^ j' := by
    intro w hw l l' j j' h
    have h1 : x ^ (j - j') = ((l⁻¹ * l' : L) : G) := by
      rw [zpow_sub, Subgroup.coe_mul, Subgroup.coe_inv, eq_inv_mul_iff_mul_eq, ← mul_assoc, h,
        mul_inv_cancel_right]
    obtain ⟨c, hc⟩ := (hT (j - j')).1 (h1 ▸ (l⁻¹ * l').2)
    have h2 : l⁻¹ * l' = (⟨x ^ m, hxm⟩ : L) ^ c := by
      apply Subtype.ext
      rw [← h1, hc, zpow_mul, zpow_natCast]
      rfl
    have h3 : w ^ (j - j') = (lam l)⁻¹ * lam l' := by
      rw [← map_inv, ← map_mul, h2, map_zpow, hc, zpow_mul, zpow_natCast, hw]
    rw [zpow_sub, ← div_eq_mul_inv, div_eq_iff_eq_mul, mul_assoc] at h3
    rw [h3, mul_inv_cancel_left]
  choose l j hlj using ex
  let ext : ∀ w : ℂˣ, w ^ m = z → Dual M := fun w hw => MonoidHom.mk' (fun y => lam (l y) * w ^ j y)
    (by
      intro y y'
      have h := wd w hw (l (y * y')) (l y * l y') (j (y * y')) (j y + j y') (by
        rw [hlj, Subgroup.coe_mul, Subgroup.coe_mul, ← hlj y, ← hlj y', zpow_add]
        exact mul_mul_mul_comm _ _ _ _)
      rw [h, map_mul, zpow_add]
      exact mul_mul_mul_comm _ _ _ _)
  have ext_val : ∀ w hw (y : M) (a : L) (i : ℤ), (a : G) * x ^ i = y → ext w hw y = lam a * w ^ i :=
    fun w hw y a i h => wd w hw _ _ _ _ ((hlj y).trans h.symm)
  have root : ∀ χ : Dual M, resLE hLM χ = lam → χ ⟨x, hxM⟩ ^ m = z := by
    intro χ hχ
    rw [← map_pow, value χ hχ (⟨x, hxM⟩ ^ m) ⟨x ^ m, hxm⟩ 0 (by simp), zpow_zero, mul_one]
  have e : {χ : Dual M // resLE hLM χ = lam} ≃ {w : ℂˣ // w ^ m = z} :=
    { toFun := fun χ => ⟨χ.1 ⟨x, hxM⟩, root χ.1 χ.2⟩
      invFun := fun w => ⟨ext w w.2, by
        refine MonoidHom.ext fun a => ?_
        change ext w w.2 (Subgroup.inclusion hLM a) = _
        rw [ext_val w w.2 _ a 0 (by simp), zpow_zero, mul_one]⟩
      left_inv := fun χ => Subtype.ext (MonoidHom.ext fun y => by
        change ext (χ.1 ⟨x, hxM⟩) (root χ.1 χ.2) y = χ.1 y
        rw [ext_val _ (root χ.1 χ.2) y (l y) (j y) (hlj y), value χ.1 χ.2 y (l y) (j y) (hlj y)])
      right_inv := fun w => Subtype.ext (by
        change ext w w.2 ⟨x, hxM⟩ = w
        rw [ext_val w w.2 _ 1 1 (by simp), map_one, one_mul, zpow_one]) }
  rw [Nat.card_congr e, card_roots m hm, hidx]

/-- Step 2: adjoin the elements of a finite set one at a time. -/
theorem induction_step [Finite G] (H : Subgroup G) (ψ : Dual H) (S : Finset G) :
    ∀ (K : Subgroup G) (hHK : H ≤ K), K = H ⊔ Subgroup.closure (S : Set G) →
      Nat.card {χ : Dual K // resLE hHK χ = ψ} = H.relIndex K := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro K hHK hK
    have : K = H := by simpa using hK
    subst this
    have : Unique {χ : Dual K // resLE hHK χ = ψ} :=
      { default := ⟨ψ, rfl⟩
        uniq := fun χ => Subtype.ext
          ((MonoidHom.ext fun _ => rfl : χ.1 = resLE hHK χ.1).trans χ.2) }
    rw [Nat.card_unique, Subgroup.relIndex_self]
  | insert x S _ ih =>
    intro K hHK hK
    set L := H ⊔ Subgroup.closure (S : Set G) with hL
    have hHL : H ≤ L := le_sup_left
    have hK' : K = L ⊔ Subgroup.zpowers x := by
      rw [hK, hL, Finset.coe_insert, Set.insert_eq, Subgroup.closure_union,
        ← Subgroup.zpowers_eq_closure, sup_assoc, sup_comm (Subgroup.zpowers x)]
    have hLK : L ≤ K := hK' ▸ le_sup_left
    -- every extension to `K` restricts to an extension to `L`
    let e : {χ : Dual K // resLE hHK χ = ψ} ≃
        Σ φ : {φ : Dual L // resLE hHL φ = ψ}, {χ : Dual K // resLE hLK χ = φ.1} :=
      { toFun := fun χ => ⟨⟨resLE hLK χ.1, χ.2⟩, ⟨χ.1, rfl⟩⟩
        invFun := fun p => ⟨p.2.1, (congrArg (resLE hHL) p.2.2).trans p.1.2⟩
        left_inv := fun _ => rfl
        right_inv := by
          rintro ⟨⟨φ, hφ⟩, ⟨χ, h⟩⟩
          have h' : resLE hLK χ = φ := h
          subst h'
          rfl }
    have h1 := ih L hHL rfl
    have : Finite {φ : Dual L // resLE hHL φ = ψ} := Nat.finite_of_card_ne_zero
      (by rw [h1]; exact (H.subgroupOf L).index_ne_zero_of_finite)
    have := Fintype.ofFinite {φ : Dual L // resLE hHL φ = ψ}
    have : ∀ φ : {φ : Dual L // resLE hHL φ = ψ}, Finite {χ : Dual K // resLE hLK χ = φ.1} :=
      fun φ => Nat.finite_of_card_ne_zero
        (by rw [one_step L φ.1 x K hK' hLK]; exact (L.subgroupOf K).index_ne_zero_of_finite)
    rw [Nat.card_congr e, Nat.card_sigma,
      Finset.sum_congr rfl fun φ _ => one_step L φ.1 x K hK' hLK, Finset.sum_const,
      Finset.card_univ, ← Nat.card_eq_fintype_card, h1, smul_eq_mul,
      Subgroup.relIndex_mul_relIndex _ _ _ hHL hLK]

variable [Finite G]

/-- Part 1, the count. -/
theorem card_extensions (H : Subgroup G) (ψ : Dual H) :
    Nat.card {χ : Dual G // res H χ = ψ} = H.index := by
  have := Fintype.ofFinite G
  have h := induction_step H ψ Finset.univ ⊤ le_top (by simp)
  rw [Subgroup.relIndex_top_right] at h
  rw [← h]
  refine Nat.card_congr
    { toFun := fun χ => ⟨χ.1.comp (⊤ : Subgroup G).subtype, χ.2⟩
      invFun := fun χ => ⟨χ.1.comp (Subgroup.topEquiv (G := G)).symm.toMonoidHom, χ.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem exists_extension (H : Subgroup G) (ψ : Dual H) : ∃ χ : Dual G, res H χ = ψ := by
  by_contra hne
  have : IsEmpty {χ : Dual G // res H χ = ψ} := ⟨fun χ => hne ⟨χ.1, χ.2⟩⟩
  have h := card_extensions H ψ
  rw [Nat.card_of_isEmpty] at h
  exact H.index_ne_zero_of_finite h.symm

theorem card_perp (H : Subgroup G) : Nat.card (perp H) = H.index := by
  rw [← card_extensions H 1, ← res_ker]
  rfl

theorem card_dual (G : Type*) [CommGroup G] [Finite G] : Nat.card (Dual G) = Nat.card G := by
  have h := card_perp (⊥ : Subgroup G)
  have : perp (⊥ : Subgroup G) = ⊤ := by
    rw [eq_top_iff]
    intro χ _ g hg
    rw [Subgroup.mem_bot.1 hg, map_one]
  rwa [this, Subgroup.card_top, Subgroup.index_bot] at h

theorem separates (g : G) (hg : g ≠ 1) : ∃ χ : Dual G, χ g ≠ 1 := by
  obtain ⟨ψ, hψ⟩ := DualOfCyclic.exists_detecting g hg
  obtain ⟨χ, rfl⟩ := exists_extension _ ψ
  exact ⟨χ, hψ⟩

/-- Source: `grp.abelian.character-extension.proof-one-element-at-a-time`. -/
theorem characterExtension (G : Type*) [CommGroup G] [Finite G] : ExtensionStatement G := by
  refine ⟨fun H ψ => ⟨exists_extension H ψ, card_extensions H ψ⟩,
    fun H => ⟨exists_extension H, res_ker H, card_perp H⟩, card_dual G, separates, ?_⟩
  intro g h hgh
  obtain ⟨χ, hχ⟩ := separates (g * h⁻¹) (fun e => hgh (mul_inv_eq_one.1 e))
  refine ⟨χ, fun e => hχ ?_⟩
  rw [map_mul, map_inv, e, mul_inv_cancel]

end Arche.Lessons.CertFour.AbDual.ExtensionOneElement
