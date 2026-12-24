import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.Ext
import Mathlib.Tactic

/-!
The theorem of Brauer and Fowler. The products of two conjugates of an involution are counted,
which gives an element with a large centraliser. A simple group acts faithfully on its cosets.
-/

namespace Arche.Lessons.CountingInvolutions.BrauerFowler

open Subgroup MulAction

variable {G : Type*} [Group G]

/-- The conjugacy class `K` of `t`. -/
def K (t : G) : Set G := Set.range fun g : G => g * t * g⁻¹

lemma K_sq {t : G} (ht : t * t = 1) {x : G} (hx : x ∈ K t) : x⁻¹ = x := by
  obtain ⟨g, rfl⟩ := hx
  apply inv_eq_of_mul_eq_one_left
  calc g * t * g⁻¹ * (g * t * g⁻¹) = g * (t * t) * g⁻¹ := by group
    _ = 1 := by rw [ht]; group

/-- `|K| · |C(t)| = |G|`. -/
lemma card_K (t : G) : Nat.card (K t) * Nat.card (centralizer {t}) = Nat.card G := by
  have h := Subgroup.index_mul_card (centralizer ({t} : Set G))
  rw [← h]
  congr 1
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (Quotient.lift (fun g : G => (⟨g * t * g⁻¹, g, rfl⟩ : K t)) ?_) ⟨?_, ?_⟩)
  · intro a b hab
    have := mem_centralizer_singleton_iff.mp (QuotientGroup.leftRel_apply.mp hab)
    apply Subtype.ext
    show a * t * a⁻¹ = b * t * b⁻¹
    calc a * t * a⁻¹ = a * (t * (a⁻¹ * b)) * b⁻¹ := by group
      _ = a * (a⁻¹ * b * t) * b⁻¹ := by rw [this]
      _ = _ := by group
  · rintro ⟨a⟩ ⟨b⟩ hab
    have e : a * t * a⁻¹ = b * t * b⁻¹ := congrArg Subtype.val hab
    apply Quotient.sound
    apply QuotientGroup.leftRel_apply.mpr
    apply mem_centralizer_singleton_iff.mpr
    calc a⁻¹ * b * t = a⁻¹ * (b * t * b⁻¹) * b := by group
      _ = a⁻¹ * (a * t * a⁻¹) * b := by rw [e]
      _ = _ := by group
  · rintro ⟨_, g, rfl⟩
    exact ⟨Quotient.mk _ g, rfl⟩

/-- Step 1. If `xy = g` with `x, y` in the class, then `x` conjugates `g` to its inverse. -/
lemma inverts {t : G} (ht : t * t = 1) {x y g : G} (hx : x ∈ K t) (hy : y ∈ K t)
    (h : x * y = g) : x⁻¹ * g * x = g⁻¹ := by
  rw [← h, mul_inv_rev, K_sq ht hx, K_sq ht hy, ← mul_assoc]
  nth_rewrite 2 [← K_sq ht hx]
  group

/-- Step 1. At most `|C(g)|` pairs in the class have the product `g`. -/
lemma pairs_le [Finite G] {t : G} (ht : t * t = 1) (g : G) :
    Nat.card {p : K t × K t // p.1.1 * p.2.1 = g} ≤ Nat.card (centralizer {g}) := by
  rcases isEmpty_or_nonempty {p : K t × K t // p.1.1 * p.2.1 = g} with h | ⟨⟨q, hq⟩⟩
  · simp
  have com (p : {p : K t × K t // p.1.1 * p.2.1 = g}) :
      p.1.1.1 * q.1.1⁻¹ ∈ centralizer {g} := by
    have h1 := inverts ht p.1.1.2 p.1.2.2 p.2
    have h2 := inverts ht q.1.2 q.2.2 hq
    apply mem_centralizer_singleton_iff.mpr
    have e : p.1.1.1⁻¹ * g * p.1.1.1 = q.1.1⁻¹ * g * q.1.1 := h1.trans h2.symm
    calc p.1.1.1 * q.1.1⁻¹ * g = p.1.1.1 * (q.1.1⁻¹ * g * q.1.1) * q.1.1⁻¹ := by group
      _ = p.1.1.1 * (p.1.1.1⁻¹ * g * p.1.1.1) * q.1.1⁻¹ := by rw [e]
      _ = _ := by group
  apply Nat.card_le_card_of_injective (fun p => (⟨_, com p⟩ : centralizer {g}))
  intro p p' h
  have hx : p.1.1.1 = p'.1.1.1 := mul_right_cancel (congrArg Subtype.val h)
  have hy : p.1.2.1 = p'.1.2.1 := by
    have := p.2.trans p'.2.symm
    rw [hx] at this
    exact mul_left_cancel this
  exact Subtype.ext (Prod.ext (Subtype.ext hx) (Subtype.ext hy))

/-- Step 2. Part (a). -/
theorem large_centraliser [Finite G] (t : G) (ht : orderOf t = 2) (nc : t ∉ center G) :
    ∃ g : G, g ≠ 1 ∧ (centralizer {g}).index < 2 * Nat.card (centralizer {t}) ^ 2 := by
  classical
  have := Fintype.ofFinite G
  have tt : t * t = 1 := by rw [← pow_two, ← ht, pow_orderOf_eq_one]
  have t1 : t ≠ 1 := fun h => nc (h ▸ one_mem _)
  -- the class has at least two elements
  have two : 2 ≤ Nat.card (K t) := by
    have : ∃ g : G, g * t * g⁻¹ ≠ t := by
      by_contra! h
      exact nc (mem_center_iff.mpr fun g => mul_inv_eq_iff_eq_mul.mp (h g))
    obtain ⟨g, hg⟩ := this
    have : Nontrivial (K t) := ⟨⟨_, g, rfl⟩, ⟨t, 1, by simp⟩, fun h => hg (congrArg Subtype.val h)⟩
    exact Finite.one_lt_card
  -- the greatest centraliser of an element other than 1
  obtain ⟨g, hg, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun g : G => g ≠ 1)
    (fun g => Nat.card (centralizer {g})) ⟨t, by simp [t1]⟩
  have hg1 : g ≠ 1 := by simpa using hg
  refine ⟨g, hg1, ?_⟩
  set n := Nat.card (K t)
  set m := Nat.card (centralizer {t})
  set c := Nat.card (centralizer {g})
  -- pairs of different elements, sorted by their product
  let D : Finset (K t × K t) := Finset.univ.offDiag
  have hD : D.card = n * n - n := by
    simp [D, Finset.offDiag_card, n, Nat.card_eq_fintype_card]
  have maps : ∀ p ∈ D, p.1.1 * p.2.1 ∈ Finset.univ.filter fun g : G => g ≠ 1 := by
    intro p hp
    have ne : p.1 ≠ p.2 := by simpa [D] using hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro h
    exact ne (Subtype.ext ((eq_inv_of_mul_eq_one_left h).trans (K_sq tt p.2.2)))
  have count : D.card ≤ c * (Fintype.card G - 1) := by
    have e : (Finset.univ.filter fun g : G => g ≠ 1).card = Fintype.card G - 1 := by
      rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    rw [← e]
    apply Finset.card_le_mul_card_image_of_maps_to maps
    intro y hy
    refine le_trans ?_ (hmax y hy)
    refine le_trans ?_ (pairs_le tt y)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  have cpos : 0 < c := Nat.card_pos
  have mpos : 0 < m := Nat.card_pos
  have hN : n * m = Nat.card G := card_K t
  have hc : (centralizer {g}).index * c = Nat.card G := Subgroup.index_mul_card _
  rw [← Nat.card_eq_fintype_card, hD] at count
  have Npos : 0 < Nat.card G := Nat.card_pos
  generalize Nat.card G = N at *
  generalize (centralizer {g}).index = k at *
  clear_value n m c
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
  have e1 : (r+2)*(r+2) - (r+2) = (r+2)*(r+1) := by
    rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring
  rw [e1] at count
  have lt : (r+2)*(r+1) < N * c := by
    refine lt_of_le_of_lt count ?_
    rw [mul_comm]
    exact Nat.mul_lt_mul_of_pos_right (by omega) cpos
  -- |G|² = m²n² ≤ 2m² n(n-1) < 2m² |G| c
  have big : N * N < N * (2 * m^2 * c) := by
    calc N * N = m^2 * ((r+2)*(r+2)) := by rw [← hN]; ring
      _ ≤ m^2 * (2 * ((r+2)*(r+1))) := Nat.mul_le_mul_left _ (by nlinarith)
      _ < m^2 * (2 * (N * c)) := by
        apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
        omega
      _ = _ := by ring
  have := lt_of_mul_lt_mul_left big (Nat.zero_le _)
  rw [← hc] at this
  exact lt_of_mul_lt_mul_right this (Nat.zero_le _)

/-- Step 3. Part (b): the action on the cosets of the centraliser from (a) is faithful. -/
theorem order_bound [Finite G] [IsSimpleGroup G] (t : G) (ht : orderOf t = 2)
    (nc : t ∉ center G) :
    Nat.card G ≤ (2 * Nat.card (centralizer {t}) ^ 2 - 1).factorial := by
  obtain ⟨g, g1, hg⟩ := large_centraliser t ht nc
  have ztriv : center G = ⊥ :=
    (inferInstance : (center G).Normal).eq_bot_or_eq_top.resolve_right
      fun h => nc (h ▸ mem_top t)
  have proper : centralizer {g} ≠ ⊤ := by
    intro h
    apply g1
    have : g ∈ center G := mem_center_iff.mpr fun x =>
      mem_centralizer_singleton_iff.mp (h ▸ mem_top x)
    rwa [ztriv, mem_bot] at this
  let ρ := MulAction.toPermHom G (G ⧸ centralizer {g})
  have ker_le : ρ.ker ≤ centralizer {g} := by
    intro x hx
    have : x • ((1 : G) : G ⧸ centralizer {g}) = ((1 : G) : G ⧸ centralizer {g}) :=
      congrArg (fun σ : Equiv.Perm (G ⧸ centralizer {g}) => σ ((1 : G) : G ⧸ centralizer {g})) hx
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one] at this
    simpa using QuotientGroup.eq.mp this.symm
  have triv : ρ.ker = ⊥ := (inferInstance : ρ.ker.Normal).eq_bot_or_eq_top.resolve_right
    fun h => proper (top_le_iff.mp (h ▸ ker_le))
  calc Nat.card G ≤ Nat.card (Equiv.Perm (G ⧸ centralizer {g})) :=
        Nat.card_le_card_of_injective ρ ((MonoidHom.ker_eq_bot_iff ρ).mp triv)
    _ = (centralizer {g}).index.factorial := Nat.card_perm
    _ ≤ _ := Nat.factorial_le (by omega)

/-- A simple group with a central involution has the order two. -/
lemma central_case [Finite G] [IsSimpleGroup G] (t : G) (ht : orderOf t = 2)
    (c : t ∈ center G) : Nat.card G = 2 := by
  have nor : (zpowers t).Normal := ⟨fun x hx g => by
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hx
    have : t ^ k ∈ center G := zpow_mem c k
    rw [mem_center_iff.mp this g]
    simp⟩
  have top : zpowers t = ⊤ := nor.eq_bot_or_eq_top.resolve_left fun h => by
    rw [zpowers_eq_bot] at h
    rw [h, orderOf_one] at ht
    omega
  rw [← ht, ← Nat.card_zpowers, top, Subgroup.card_top]

/-- grp.small-simple.brauer-fowler.proof. Parts (a) and (b), and for each finite group `C` a finite
list of groups that contains, up to isomorphism, every finite simple group with an involution whose
centraliser is isomorphic to `C`. -/
theorem brauerFowler :
    (∀ (G : Type*) [Group G] [Finite G] (t : G), orderOf t = 2 → t ∉ center G →
      (∃ g : G, g ≠ 1 ∧ (centralizer {g}).index < 2 * Nat.card (centralizer {t}) ^ 2) ∧
      (IsSimpleGroup G → Nat.card G ≤ (2 * Nat.card (centralizer {t}) ^ 2 - 1).factorial)) ∧
    (∀ (C : Type*) [Group C] [Finite C], ∃ L : Set (Σ n : ℕ, Group (Fin n)), L.Finite ∧
      ∀ (G : Type*) [Group G] [Finite G] [IsSimpleGroup G] (t : G), orderOf t = 2 →
        Nonempty (centralizer {t} ≃* C) →
        ∃ S ∈ L, Nonempty (@MulEquiv G (Fin S.1) _ S.2.toMul)) := by
  refine ⟨fun G _ _ t ht nc => ⟨large_centraliser t ht nc, fun _ => order_bound t ht nc⟩, ?_⟩
  intro C _ _
  let N := max 2 (2 * Nat.card C ^ 2 - 1).factorial
  have fin (n : ℕ) : Finite (Group (Fin n)) :=
    Finite.of_injective (fun g : Group (Fin n) => g.mul) fun a b h => Group.ext (by
      funext x y; exact congrFun (congrFun h x) y)
  refine ⟨(Set.Iic N).sigma fun _ => Set.univ,
    (Set.finite_Iic N).sigma fun _ _ => Set.toFinite _, ?_⟩
  intro G _ _ _ t ht ⟨e⟩
  have le : Nat.card G ≤ N := by
    by_cases c : t ∈ center G
    · exact (central_case t ht c).le.trans (le_max_left _ _)
    · have := order_bound t ht c
      rw [Nat.card_congr e.toEquiv] at this
      exact this.trans (le_max_right _ _)
  let f : Fin (Nat.card G) ≃ G := (Finite.equivFin G).symm
  exact ⟨⟨Nat.card G, f.group⟩, ⟨le, trivial⟩, ⟨@MulEquiv.symm _ _ f.group.toMul _ (@Equiv.mulEquiv _ _ f _)⟩⟩

end Arche.Lessons.CountingInvolutions.BrauerFowler
