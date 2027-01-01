import Mathlib
import Arche.Lessons.Astra.ZooDihedralGroupOfOrder1.Recognition
import Arche.Lessons.Astra.ClassificationOrdersUpTo1.Assembly
import Arche.Lessons.GroupProofs.Homomorphisms.PolygonCorners

/-!
# Solutions of exercises on dihedral groups

`DihedralGroup n` has `r 1` for the rotation and `sr 0` for the reflection; `sr k` is `σρ^k`.
-/

namespace Arche.Lessons.Sol.L8.B17

open DihedralGroup Subgroup Equiv
open Arche.Lessons.GroupProofs.Homomorphisms.PolygonCorners

/-! ### Order 8, exercise 12 -/

def K1 : Subgroup (DihedralGroup 4) where
  carrier := {x | x = 1 ∨ x = r 2 ∨ x = sr 0 ∨ x = sr 2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro a b ha hb
    have H : ∀ a b : DihedralGroup 4, (a = 1 ∨ a = r 2 ∨ a = sr 0 ∨ a = sr 2) →
      (b = 1 ∨ b = r 2 ∨ b = sr 0 ∨ b = sr 2) →
      (a*b = 1 ∨ a*b = r 2 ∨ a*b = sr 0 ∨ a*b = sr 2) := by decide
    exact H a b ha hb
  inv_mem' := by
    intro a ha
    have H : ∀ a : DihedralGroup 4, (a = 1 ∨ a = r 2 ∨ a = sr 0 ∨ a = sr 2) →
      (a⁻¹ = 1 ∨ a⁻¹ = r 2 ∨ a⁻¹ = sr 0 ∨ a⁻¹ = sr 2) := by decide
    exact H a ha

def K2 : Subgroup (DihedralGroup 4) where
  carrier := {x | x = 1 ∨ x = r 2 ∨ x = sr 3 ∨ x = sr 1}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro a b ha hb
    have H : ∀ a b : DihedralGroup 4, (a = 1 ∨ a = r 2 ∨ a = sr 3 ∨ a = sr 1) →
      (b = 1 ∨ b = r 2 ∨ b = sr 3 ∨ b = sr 1) →
      (a*b = 1 ∨ a*b = r 2 ∨ a*b = sr 3 ∨ a*b = sr 1) := by decide
    exact H a b ha hb
  inv_mem' := by
    intro a ha
    have H : ∀ a : DihedralGroup 4, (a = 1 ∨ a = r 2 ∨ a = sr 3 ∨ a = sr 1) →
      (a⁻¹ = 1 ∨ a⁻¹ = r 2 ∨ a⁻¹ = sr 3 ∨ a⁻¹ = sr 1) := by decide
    exact H a ha

instance : DecidablePred (· ∈ K1) := fun x =>
  inferInstanceAs (Decidable (x = 1 ∨ x = r 2 ∨ x = sr 0 ∨ x = sr 2))
instance : DecidablePred (· ∈ K2) := fun x =>
  inferInstanceAs (Decidable (x = 1 ∨ x = r 2 ∨ x = sr 3 ∨ x = sr 1))

def alphaFun : DihedralGroup 4 → DihedralGroup 4
  | .r i => .r i
  | .sr i => .sr (i - 1)
def alphaInv : DihedralGroup 4 → DihedralGroup 4
  | .r i => .r i
  | .sr i => .sr (i + 1)

def alpha : DihedralGroup 4 ≃* DihedralGroup 4 where
  toFun := alphaFun
  invFun := alphaInv
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide
  map_mul' := by decide

/-- x.grp.zoo.dihedral-group-of-order-8.12.solution -/
theorem ex12 :
    (center (DihedralGroup 4)).Characteristic ∧
    (∀ x : DihedralGroup 4, orderOf x = 4 ↔ x = r 1 ∨ x = r 1 ^ 3) ∧
    (∀ x : DihedralGroup 4, orderOf x = 4 → zpowers x = zpowers (r 1)) ∧
    (zpowers (r 1 : DihedralGroup 4)).Characteristic ∧
    (K1 : Set (DihedralGroup 4)) = {1, r 1 ^ 2, sr 0, r 1 ^ 2 * sr 0} ∧
    (K2 : Set (DihedralGroup 4)) = {1, r 1 ^ 2, r 1 * sr 0, r 1 ^ 3 * sr 0} ∧
    (∃ a : DihedralGroup 4 ≃* DihedralGroup 4, a (r 1) = r 1 ∧ a (sr 0) = r 1 * sr 0 ∧
      K1.map a.toMonoidHom = K2 ∧ K2.map a.symm.toMonoidHom = K1) ∧
    ¬ K1.Characteristic ∧ ¬ K2.Characteristic ∧
    K1.index = 2 ∧ K2.index = 2 ∧ K1.Normal ∧ K2.Normal := by
  have ord : ∀ x : DihedralGroup 4, orderOf x = 4 ↔ x = r 1 ∨ x = r 1 ^ 3 := by
    intro x
    have e3 : (r 1 : DihedralGroup 4) ^ 3 = r 3 := by decide
    rw [e3]
    rcases x with i | i
    · rw [orderOf_r]
      revert i
      decide
    · rw [orderOf_sr]
      revert i
      decide
  have zp : ∀ x : DihedralGroup 4, orderOf x = 4 → zpowers x = zpowers (r 1) := by
    intro x hx
    rcases (ord x).1 hx with h | h
    · rw [h]
    · apply le_antisymm
      · rw [zpowers_le, h]
        exact pow_mem (mem_zpowers _) _
      · rw [zpowers_le]
        have e : (r 1 : DihedralGroup 4) = x ^ 3 := by rw [h]; decide
        rw [e]
        exact pow_mem (mem_zpowers _) _
  have o1 : orderOf (r 1 : DihedralGroup 4) = 4 := orderOf_r_one
  have charr : (zpowers (r 1 : DihedralGroup 4)).Characteristic := by
    rw [characteristic_iff_map_eq]
    intro f
    rw [MonoidHom.map_zpowers]
    apply zp
    exact (MulEquiv.orderOf_eq f (r 1)).trans o1
  have m12 : K1.map alpha.toMonoidHom = K2 := by
    ext y
    rw [mem_map]
    revert y
    decide
  have m21 : K2.map alpha.symm.toMonoidHom = K1 := by
    ext y
    rw [mem_map]
    revert y
    decide
  have ne : K1 ≠ K2 := by
    intro h
    have : (sr 0 : DihedralGroup 4) ∈ K2 := h ▸ (show (sr 0 : DihedralGroup 4) ∈ K1 by decide)
    revert this
    decide
  have n1 : ¬ K1.Characteristic := by
    intro h
    exact ne ((characteristic_iff_map_eq.1 h alpha).symm.trans m12)
  have n2 : ¬ K2.Characteristic := by
    intro h
    exact ne (m21.symm.trans (characteristic_iff_map_eq.1 h alpha.symm))
  have idx : ∀ K : Subgroup (DihedralGroup 4), Nat.card K = 4 → K.index = 2 := by
    intro K hK
    have h := K.card_mul_index
    rw [hK, DihedralGroup.nat_card] at h
    omega
  have c1 : Nat.card K1 = 4 := by rw [Nat.card_eq_fintype_card]; decide
  have c2 : Nat.card K2 = 4 := by rw [Nat.card_eq_fintype_card]; decide
  refine ⟨inferInstance, ord, zp, charr, ?_, ?_, ⟨alpha, rfl, by decide, m12, m21⟩, n1, n2,
    idx _ c1, idx _ c2, normal_of_index_eq_two (idx _ c1), normal_of_index_eq_two (idx _ c2)⟩
  · ext x
    change (x = 1 ∨ x = r 2 ∨ x = sr 0 ∨ x = sr 2) ↔ _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x
    decide
  · ext x
    change (x = 1 ∨ x = r 2 ∨ x = sr 3 ∨ x = sr 1) ↔ _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x
    decide

/-! ### Order 8, exercise 13 -/

lemma s3_normal (N : Subgroup (Perm (Fin 3))) [hN : N.Normal] :
    N = ⊥ ∨ N = alternatingGroup (Fin 3) ∨ N = ⊤ := by
  by_cases h : ∃ g ∈ N, Perm.sign g = -1
  · obtain ⟨g, hg, sg⟩ := h
    right; right
    have key : ∀ g s : Perm (Fin 3), Perm.sign g = -1 → Perm.sign s = -1 →
        ∃ c : Perm (Fin 3), c * g * c⁻¹ = s := by decide
    rw [eq_top_iff, ← Perm.closure_isSwap, closure_le]
    intro s hs
    obtain ⟨c, hc⟩ := key g s sg hs.sign_eq
    rw [← hc]
    exact hN.conj_mem g hg c
  · have le : N ≤ alternatingGroup (Fin 3) := by
      intro g hg
      rw [Perm.mem_alternatingGroup]
      rcases Int.units_eq_one_or (Perm.sign g) with e | e
      · exact e
      · exact absurd ⟨g, hg, e⟩ h
    have c3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
      rw [Nat.card_eq_fintype_card]; decide
    have d := card_dvd_of_le le
    rw [c3] at d
    rcases (Nat.dvd_prime Nat.prime_three).1 d with h1 | h3
    · exact Or.inl (card_eq_one.1 h1)
    · exact Or.inr (Or.inl (eq_of_le_of_card_ge le (by omega)))

/-- x.grp.zoo.dihedral-group-of-order-8.13.solution -/
theorem ex13.{u} :
    (∀ (G : Type u) [Group G] [Finite G], Nat.card G < 8 → ∀ (H K : Subgroup G),
      K ≤ H → (K.subgroupOf H).Normal → H.Normal → K.Normal) ∧
    (∀ (G : Type u) [Group G] [Finite G], Nat.card G ≤ 7 → ¬ (∀ x y : G, x * y = y * x) →
      Nonempty (G ≃* Perm (Fin 3))) ∧
    (∀ (N : Subgroup (Perm (Fin 3))) [N.Normal],
      N = ⊥ ∨ N = alternatingGroup (Fin 3) ∨ N = ⊤) ∧
    Nat.card (alternatingGroup (Fin 3)) = 3 ∧
    (∀ K ≤ alternatingGroup (Fin 3), (K = ⊥ ∨ K = alternatingGroup (Fin 3)) ∧ K.Normal) ∧
    (Nat.card (DihedralGroup 4) = 8 ∧ zpowers (sr 0 : DihedralGroup 4) ≤ K1 ∧
      ((zpowers (sr 0 : DihedralGroup 4)).subgroupOf K1).Normal ∧ K1.Normal ∧
      ¬ (zpowers (sr 0 : DihedralGroup 4)).Normal) := by
  have c3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [Nat.card_eq_fintype_card]; decide
  refine ⟨?_, ?_, fun N _ => s3_normal N, c3, ?_, ?_⟩
  · intro G _ _ hG H K hKH hK hH
    by_cases h1 : K = ⊥
    · subst h1; infer_instance
    by_cases h2 : K = H
    · subst h2; exact hH
    by_cases h3 : H = ⊤
    · subst h3
      refine ⟨fun k hk g => ?_⟩
      have := hK.conj_mem ⟨k, mem_top k⟩ (by exact hk) ⟨g, mem_top g⟩
      exact this
    exfalso
    have a : 1 < Nat.card K := (one_lt_card_iff_ne_bot K).2 h1
    have step : ∀ A B : Subgroup G, A ≤ B → A ≠ B → 2 * Nat.card A ≤ Nat.card B := by
      intro A B le ne
      obtain ⟨m, hm⟩ := card_dvd_of_le le
      have pos : 0 < Nat.card B := Nat.card_pos
      rcases m with _ | _ | m
      · omega
      · exact absurd (eq_of_le_of_card_ge le (by omega)) ne
      · rw [hm, mul_comm]
        exact Nat.mul_le_mul_left _ (by omega)
    have b := step K H hKH h2
    have c := step H ⊤ le_top h3
    rw [card_top] at c
    omega
  · intro G _ _ hG na
    obtain ⟨-, -, uniq, ab, -⟩ :=
      Arche.Lessons.Astra.ClassificationOrdersUpTo1.Assembly.certificate.{u, u, u}
    obtain ⟨t, ht, -⟩ := uniq G hG
    have : t = .inr true := by
      by_contra h
      exact na ((ab G t ht).2 h)
    subst this
    exact ht
  · intro K hK
    have d := card_dvd_of_le hK
    rw [c3] at d
    rcases (Nat.dvd_prime Nat.prime_three).1 d with h1 | h3
    · have e := card_eq_one.1 h1
      exact ⟨Or.inl e, e ▸ inferInstance⟩
    · have e := eq_of_le_of_card_ge hK (by omega)
      exact ⟨Or.inr e, e ▸ inferInstance⟩
  · have c1 : Nat.card K1 = 4 := by rw [Nat.card_eq_fintype_card]; decide
    have n1 : K1.Normal := by
      have h := K1.card_mul_index
      rw [c1, DihedralGroup.nat_card] at h
      exact normal_of_index_eq_two (by omega)
    have mem : ∀ x, x ∈ zpowers (sr 0 : DihedralGroup 4) ↔ x = 1 ∨ x = sr 0 := by
      intro x
      constructor
      · rintro ⟨n, rfl⟩
        have two : (sr 0 : DihedralGroup 4) ^ (2 : ℤ) = 1 := by
          rw [zpow_ofNat, pow_two, sr_mul_self]
        rcases Int.even_or_odd n with ⟨a, ha⟩ | ⟨a, ha⟩
        · left
          change (sr 0 : DihedralGroup 4) ^ n = 1
          rw [ha, ← two_mul, zpow_mul, two, one_zpow]
        · right
          change (sr 0 : DihedralGroup 4) ^ n = sr 0
          rw [ha, zpow_add, zpow_mul, two, one_zpow, zpow_one, one_mul]
      · rintro (rfl | rfl)
        · exact one_mem _
        · exact mem_zpowers _
    refine ⟨DihedralGroup.nat_card, zpowers_le.2 (by decide), ?_, n1, ?_⟩
    · refine ⟨fun k hk g => ?_⟩
      rw [mem_subgroupOf, mem] at hk ⊢
      have H : ∀ a b : DihedralGroup 4, b ∈ K1 → (a = 1 ∨ a = sr 0) →
          (b * a * b⁻¹ = 1 ∨ b * a * b⁻¹ = sr 0) := by decide
      exact H _ _ g.2 hk
    · intro h
      have := h.conj_mem (sr 0) (mem_zpowers _) (r 1)
      rw [mem] at this
      revert this
      decide

/-! ### Order 8, exercise 14 -/

/-- x.grp.zoo.dihedral-group-of-order-8.14.solution -/
theorem ex14 (G : Type*) [Group G] (hG : Nat.card G = 8)
    (h5 : Nat.card {x : G // orderOf x = 2} = 5) : Nonempty (G ≃* DihedralGroup 4) := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype G := Fintype.ofFinite G
  have c8 : Fintype.card G = 8 := by rw [← Nat.card_eq_fintype_card, hG]
  set I : Finset G := Finset.univ.filter (fun x => orderOf x = 2) with hI
  have cI : I.card = 5 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h5
    exact h5
  have memI : ∀ x, x ∈ I ↔ orderOf x = 2 := by simp [hI]
  -- an element of order 4
  have ex4 : ∃ a : G, orderOf a = 4 := by
    have : ∃ a : G, a ∉ insert 1 I := by
      by_contra! h
      have := Finset.card_le_card (fun x (_ : x ∈ (Finset.univ : Finset G)) => h x)
      rw [Finset.card_univ, c8] at this
      have := Finset.card_insert_le (1 : G) I
      omega
    obtain ⟨a, ha⟩ := this
    rw [Finset.mem_insert, not_or, memI] at ha
    have d : orderOf a ∣ 2 ^ 3 := by
      have := orderOf_dvd_natCard a
      rwa [hG] at this
    obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 d
    have k0 : k ≠ 0 := by
      rintro rfl
      exact ha.1 (orderOf_eq_one_iff.1 (by simpa using e))
    have k1 : k ≠ 1 := by
      rintro rfl
      exact ha.2 (by simpa using e)
    have k3 : k ≠ 3 := by
      rintro rfl
      have cyc : IsCyclic G := isCyclic_of_orderOf_eq_card a (by rw [hG, e]; rfl)
      have h := IsCyclic.card_pow_eq_one_le (α := G) (n := 2) (by norm_num)
      have sub : I ⊆ Finset.univ.filter (fun x : G => x ^ 2 = 1) := by
        intro x hx
        rw [memI] at hx
        simp [← hx, pow_orderOf_eq_one]
      have := Finset.card_le_card sub
      omega
    have : k = 2 := by omega
    exact ⟨a, by rw [e, this]; rfl⟩
  obtain ⟨a, ha⟩ := ex4
  have a4 : a ^ 4 = 1 := ha ▸ pow_orderOf_eq_one a
  set A : Finset G := (Finset.range 4).image (fun i => a ^ i) with hA
  have zA : ∀ x, x ∈ zpowers a ↔ x ∈ A := by
    intro x
    rw [mem_zpowers_iff_mem_range_orderOf, ha]
  -- an involution outside
  have exb : ∃ b : G, b ^ 2 = 1 ∧ b ∉ zpowers a := by
    have : ¬ I ⊆ A := by
      intro sub
      have s : I ⊆ A.erase 1 ∩ I := by
        intro x hx
        refine Finset.mem_inter.2 ⟨Finset.mem_erase.2 ⟨?_, sub hx⟩, hx⟩
        rintro rfl
        rw [memI, orderOf_one] at hx
        omega
      have l1 := Finset.card_le_card (s.trans Finset.inter_subset_left)
      have l2 : A.card ≤ 4 := Finset.card_image_le.trans (by simp)
      have l3 := Finset.card_erase_le (a := (1 : G)) (s := A)
      omega
    obtain ⟨b, hb, nb⟩ := Finset.not_subset.1 this
    rw [memI] at hb
    exact ⟨b, hb ▸ pow_orderOf_eq_one b, fun h => nb ((zA b).1 h)⟩
  obtain ⟨b, b2, nb⟩ := exb
  have na : ¬ ∀ x y : G, x * y = y * x := by
    intro comm
    -- the solutions of x ^ 2 = 1 form a subgroup of order 6
    let E : Subgroup G :=
      { carrier := {x | x ^ 2 = 1}
        one_mem' := one_pow 2
        mul_mem' := by
          intro x y (hx : x ^ 2 = 1) (hy : y ^ 2 = 1)
          change (x * y) ^ 2 = 1
          rw [Commute.mul_pow (comm x y), hx, hy, one_mul]
        inv_mem' := by
          intro x (hx : x ^ 2 = 1)
          change (x⁻¹) ^ 2 = 1
          rw [inv_pow, hx, inv_one] }
    have e : (E : Set G) = ↑(insert (1 : G) I) := by
      ext x
      change x ^ 2 = 1 ↔ x ∈ ((insert 1 I : Finset G) : Set G)
      rw [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, memI]
      constructor
      · intro h
        by_cases h1 : x = 1
        · exact Or.inl h1
        · exact Or.inr (orderOf_eq_prime h h1)
      · rintro (rfl | h)
        · exact one_pow 2
        · exact h ▸ pow_orderOf_eq_one x
    have c6 : Nat.card E = 6 := by
      change Nat.card (E : Set G) = 6
      rw [e, Nat.card_coe_set_eq, Set.ncard_coe_finset,
        Finset.card_insert_of_notMem (by rw [memI, orderOf_one]; omega), cI]
    have d := card_subgroup_dvd_card E
    rw [c6, hG] at d
    omega
  obtain ⟨f, -⟩ := Arche.Lessons.Astra.ZooDihedralGroupOfOrder1.Recognition.certificate
    hG ha nb b2 (.inr na)
  exact ⟨f.symm⟩

/-! ### Dihedral groups, exercise 1 -/

/-- x.grp.zoo.dihedral-groups.01.solution -/
theorem dn01 :
    let ρ : DihedralGroup 7 := r 1
    let σ : DihedralGroup 7 := sr 0
    ρ ^ 3 * σ = σ * ρ ^ 4 ∧
    (σ * ρ ^ 3) * (σ * ρ ^ 5) = ρ ^ 2 ∧
    (σ * ρ ^ 2)⁻¹ = σ * ρ ^ 2 ∧
    ρ ^ 5 * σ * ρ ^ 3 * σ * ρ * σ = σ * ρ ^ 4 ∧
    (σ * ρ ^ 4) * ρ ^ 6 * (σ * ρ ^ 4) = ρ ∧
    (σ * ρ ^ 4) * ρ⁻¹ * (σ * ρ ^ 4) = ρ := by
  decide

/-! ### Dihedral groups, exercise 2 -/

/-- x.grp.zoo.dihedral-groups.02.solution -/
theorem dn02 :
    let ρ := cornerMap 8 (rot 8)
    let σ := cornerMap 8 (Arche.Lessons.GroupProofs.Homomorphisms.PolygonCorners.refl 8)
    ρ = c[(0 : ZMod 8), 1, 2, 3, 4, 5, 6, 7] ∧
    σ = swap (1 : ZMod 8) 7 * swap 2 6 * swap 3 5 ∧
    cornerMap 8 (Arche.Lessons.GroupProofs.Homomorphisms.PolygonCorners.refl 8 * rot 8) =
      swap (0 : ZMod 8) 7 * swap 1 6 * swap 2 5 * swap 3 4 ∧
    cornerMap 8 (rot 8 * Arche.Lessons.GroupProofs.Homomorphisms.PolygonCorners.refl 8) =
      swap (0 : ZMod 8) 1 * swap 2 7 * swap 3 6 * swap 4 5 ∧
    rot 8 * Arche.Lessons.GroupProofs.Homomorphisms.PolygonCorners.refl 8 = Arche.Lessons.GroupProofs.Homomorphisms.PolygonCorners.refl 8 * rot 8 ^ 7 ∧
    {x | σ x = x} = {0, 4} ∧ {x | σ x = x + 1 ∧ σ (x + 1) = x} = ∅ ∧
    {x | (σ * ρ) x = x} = ∅ ∧ {x | (σ * ρ) x = x + 1 ∧ (σ * ρ) (x + 1) = x} = {7, 3} ∧
    {x | (ρ * σ) x = x} = ∅ ∧ {x | (ρ * σ) x = x + 1 ∧ (ρ * σ) (x + 1) = x} = {0, 4} := by
  intro ρ σ
  have hr : ∀ x : ZMod 8, ρ x = x + 1 := fun x => cornerMap_rot x
  have hs : ∀ x : ZMod 8, σ x = -x := fun x => cornerMap_refl x
  have hsr : ∀ x : ZMod 8, (σ * ρ) x = -(x + 1) := fun x => by
    rw [Perm.mul_apply, hr, hs]
  have hrs : ∀ x : ZMod 8, (ρ * σ) x = -x + 1 := fun x => by
    rw [Perm.mul_apply, hs, hr]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Equiv.ext fun x => ?_
    rw [hr]; revert x; decide
  · refine Equiv.ext fun x => ?_
    rw [hs]; revert x; decide
  · rw [map_mul]
    refine Equiv.ext fun x => ?_
    rw [hsr]; revert x; decide
  · rw [map_mul]
    refine Equiv.ext fun x => ?_
    rw [hrs]; revert x; decide
  · apply cornerMap_injective (n := 8) (by norm_num)
    refine Equiv.ext fun x => ?_
    rw [map_mul, map_mul, Perm.mul_apply, Perm.mul_apply, cornerMap_refl, cornerMap_rot,
      cornerMap_refl, cornerMap_rot_pow]
    revert x; decide
  all_goals
    ext x
    simp only [Set.mem_ofPred_eq, hs, hsr, hrs, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_empty_iff_false]
    revert x
    decide

/-! ### Dihedral groups, exercise 3 -/

/-- x.grp.zoo.dihedral-groups.03.solution -/
theorem dn03 :
    (∀ n, 3 ≤ n → ∃ k, (r 1 * sr 0 : DihedralGroup n) = sr k ∧
      (r 1 * sr 0 : DihedralGroup n) = sr 0 * r 1 ^ (n - 1)) ∧
    (∀ n, 3 ≤ n → (r 1 * sr 0 : DihedralGroup n) ≠ sr 0 * r 1) ∧
    (∀ n, 3 ≤ n → ((r 1 : DihedralGroup n) ^ 2 * sr 0) ^ 2 = 1) ∧
    (∀ n, 3 ≤ n → ∀ k : ℤ,
      (sr 0 : DihedralGroup n) * r 1 ^ k * sr 0 = r 1 ^ (-k)) ∧
    (∀ n, 3 ≤ n → ∀ a b c : ZMod n, ∃ d, (sr a * sr b * sr c : DihedralGroup n) = sr d) ∧
    (¬ ∀ n, 3 ≤ n → orderOf ((r 1 : DihedralGroup n) ^ 2) = n) ∧
    orderOf ((r 1 : DihedralGroup 4) ^ 2) = 2 ∧
    (∀ n, 3 ≤ n → orderOf ((r 1 : DihedralGroup n) ^ 2) = n / Nat.gcd n 2 ∧
      (orderOf ((r 1 : DihedralGroup n) ^ 2) = n ↔ Odd n)) := by
  have ord : ∀ n, 3 ≤ n → orderOf ((r 1 : DihedralGroup n) ^ 2) = n / Nat.gcd n 2 := by
    intro n hn
    have : NeZero n := ⟨by omega⟩
    rw [orderOf_pow' _ two_ne_zero, orderOf_r_one]
  have o4 : orderOf ((r 1 : DihedralGroup 4) ^ 2) = 2 := by
    rw [ord 4 (by norm_num)]; decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, o4, ?_⟩
  · intro n hn
    have : NeZero n := ⟨by omega⟩
    refine ⟨0 - 1, r_mul_sr _ _, ?_⟩
    rw [r_mul_sr, r_one_pow, sr_mul_r, Nat.cast_sub (by omega : 1 ≤ n), ZMod.natCast_self,
      Nat.cast_one, zero_add]
  · intro n hn h
    rw [r_mul_sr, sr_mul_r] at h
    have e : (0 : ZMod n) - 1 = 0 + 1 := by injection h
    have two : ((2 : ℕ) : ZMod n) = 0 := by
      push_cast
      linear_combination -e
    rw [ZMod.natCast_eq_zero_iff] at two
    have := Nat.le_of_dvd (by norm_num) two
    omega
  · intro n _
    rw [pow_two (r 1 : DihedralGroup n), r_mul_r, r_mul_sr, pow_two, sr_mul_self]
  · intro n _ k
    rw [r_one_zpow, r_one_zpow, sr_mul_r, sr_mul_sr]
    simp
  · intro n _ a b c
    exact ⟨c - (b - a), by rw [sr_mul_sr, r_mul_sr]⟩
  · intro h
    have := h 4 (by norm_num)
    omega
  · intro n hn
    refine ⟨ord n hn, ?_⟩
    rw [ord n hn]
    constructor
    · intro h
      rcases Nat.even_or_odd n with ⟨m, hm⟩ | o
      · have g : Nat.gcd n 2 = 2 := Nat.gcd_eq_right ⟨m, by omega⟩
        rw [g] at h
        omega
      · exact o
    · intro o
      have g : Nat.gcd n 2 = 1 := Nat.coprime_two_right.2 o
      rw [g, Nat.div_one]

/-! ### Dihedral groups, exercise 4 -/

/-- x.grp.zoo.dihedral-groups.04.solution -/
theorem dn04 (G : Type*) [Group G] (ρ s : G) (hs : s ^ 2 = 1) (h : s * ρ * s = ρ⁻¹) (k : ℕ) :
    s * ρ ^ (k + 1) * s = (s * ρ ^ k) * (ρ * s) ∧
    (s * ρ ^ k) * (ρ * s) = (s * ρ ^ k * s) * (s * ρ * s) ∧
    (s * ρ ^ k * s = ρ ^ (-(k : ℤ)) →
      (s * ρ ^ k * s) * (s * ρ * s) = ρ ^ (-(k : ℤ)) * ρ⁻¹ ∧
      ρ ^ (-(k : ℤ)) * ρ⁻¹ = ρ ^ (-((k + 1 : ℕ) : ℤ))) := by
  have ss : s * s = 1 := by rw [← pow_two, hs]
  refine ⟨?_, ?_, fun ih => ⟨by rw [ih, h], ?_⟩⟩
  · rw [pow_succ]
    simp only [mul_assoc]
  · simp only [mul_assoc]
    rw [← mul_assoc s s, ss, one_mul]
  · rw [← zpow_neg_one, ← zpow_add]
    congr 1
    push_cast
    ring

/-! ### Dihedral groups, exercise 5 -/

/-- x.grp.zoo.dihedral-groups.05.solution -/
theorem dn05 :
    (∀ n, 3 ≤ n → Function.Injective (fun p : Bool × Fin n => fun x : ZMod n =>
      if p.1 then -x - (p.2.val : ZMod n) else x + (p.2.val : ZMod n))) ∧
    (∀ n, 3 ≤ n → (1 : ZMod n) ≠ -1) ∧
    (∀ (n : ℕ) [NeZero n], 3 ≤ n →
      (∀ g h : Dih n, cornerMap n (g * h) = cornerMap n g * cornerMap n h) ∧
      (∀ (k : ℕ) (x : ZMod n), cornerMap n (rot n ^ k) x = x + k ∧
        cornerMap n (Arche.Lessons.GroupProofs.Homomorphisms.PolygonCorners.refl n * rot n ^ k) x = -x - k) ∧
      Function.Injective (fun p : Bool × Fin n =>
        if p.1 then Arche.Lessons.GroupProofs.Homomorphisms.PolygonCorners.refl n * rot n ^ p.2.val else rot n ^ p.2.val)) ∧
    ((1 : ZMod 2) = -1 ∧ (fun x : ZMod 2 => -x) = id ∧
      (Set.range (fun p : Bool × Fin 2 => fun x : ZMod 2 =>
        if p.1 then -x - (p.2.val : ZMod 2) else x + (p.2.val : ZMod 2)))
        = {fun x => x, fun x => x + 1} ∧
      (fun x : ZMod 2 => x) ≠ (fun x => x + 1) ∧
      Nat.card (DihedralGroup 2) = 4 ∧
      ∀ f : DihedralGroup 2 →* Perm (ZMod 2), ¬ Function.Injective f) := by
  have ne : ∀ n, 3 ≤ n → (1 : ZMod n) ≠ -1 := by
    intro n hn h
    have two : ((2 : ℕ) : ZMod n) = 0 := by
      push_cast
      linear_combination h
    rw [ZMod.natCast_eq_zero_iff] at two
    have := Nat.le_of_dvd (by norm_num) two
    omega
  have inj : ∀ n, 3 ≤ n → Function.Injective (fun p : Bool × Fin n => fun x : ZMod n =>
      if p.1 then -x - (p.2.val : ZMod n) else x + (p.2.val : ZMod n)) := by
    intro n hn
    rintro ⟨b, k⟩ ⟨c, l⟩ h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have cast : (k.val : ZMod n) = (l.val : ZMod n) → k = l := by
      intro e
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt k.2, Nat.mod_eq_of_lt l.2] at e
      exact Fin.ext e
    cases b <;> cases c <;> simp only [Bool.false_eq_true, ite_false, ite_true, neg_zero,
      zero_sub, zero_add] at h0 h1
    · rw [cast h0]
    · exact absurd (show (1 : ZMod n) = -1 by linear_combination h1 - h0) (ne n hn)
    · exact absurd (show (1 : ZMod n) = -1 by linear_combination h0 - h1) (ne n hn)
    · rw [cast (neg_injective h0)]
  refine ⟨inj, ne, ?_, ?_⟩
  · intro n _ hn
    have act : ∀ (k : ℕ) (x : ZMod n), cornerMap n (rot n ^ k) x = x + k ∧
        cornerMap n (Arche.Lessons.GroupProofs.Homomorphisms.PolygonCorners.refl n * rot n ^ k) x = -x - k := by
      intro k x
      refine ⟨cornerMap_rot_pow k x, ?_⟩
      rw [map_mul, Perm.mul_apply, cornerMap_rot_pow, cornerMap_refl, neg_add, sub_eq_add_neg]
    refine ⟨fun g h => map_mul _ g h, act, fun p q h => inj n hn (funext fun x => ?_)⟩
    have key : ∀ p : Bool × Fin n, cornerMap n
        (if p.1 then Arche.Lessons.GroupProofs.Homomorphisms.PolygonCorners.refl n * rot n ^ p.2.val else rot n ^ p.2.val) x =
        if p.1 then -x - (p.2.val : ZMod n) else x + (p.2.val : ZMod n) := by
      rintro ⟨b, k⟩
      cases b
      · exact (act k.val x).1
      · exact (act k.val x).2
    have e := congrArg (fun g => cornerMap n g x) h
    simpa only [key] using e
  · refine ⟨by decide, funext (by decide), ?_, fun h => absurd (congrFun h 0) (by decide),
      DihedralGroup.nat_card, ?_⟩
    · ext f
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨p, rfl⟩
        revert p
        decide
      · rintro (rfl | rfl)
        · exact ⟨(false, 0), by decide⟩
        · exact ⟨(false, 1), by decide⟩
    · intro f hf
      have h := Nat.card_le_card_of_injective f hf
      have c : Nat.card (Perm (ZMod 2)) = 2 := by
        rw [Nat.card_eq_fintype_card]; decide
      rw [c, DihedralGroup.nat_card] at h
      omega

end Arche.Lessons.Sol.L8.B17
