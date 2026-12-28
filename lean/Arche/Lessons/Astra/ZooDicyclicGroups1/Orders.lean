import Arche.Lessons.Astra.ZooDicyclicGroups1.Forms
import Arche.Lessons.PGroups.QuaternionQuotient

namespace Arche.Lessons.Astra.ZooDicyclicGroups1.Orders

open Subgroup Arche.Lessons.GroupProofs.FreePresentations1.DicyclicMatrices Forms
open Arche.Lessons.Next.N11Portraits.ReversedHalf hiding IsDicyclic
open Arche.Lessons.PGroups.QuaternionQuotient

variable {G : Type*} [Group G] {n : ℕ} {a b : G}

lemma inside [Finite G] (a : G) (d : ℕ) :
    {g : G | g ∈ zpowers a ∧ orderOf g = d}.ncard =
      if d ∣ orderOf a then d.totient else 0 := by
  classical
  split_ifs with hd
  · let _ := Fintype.ofFinite (zpowers a)
    have eq : {g : G | g ∈ zpowers a ∧ orderOf g = d} =
        Subtype.val '' {g : zpowers a | orderOf g = d} := by
      ext g
      constructor
      · rintro ⟨hg,ho⟩
        exact ⟨⟨g,hg⟩, (Subgroup.orderOf_mk g hg).trans ho,rfl⟩
      rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,(Subgroup.orderOf_coe y).trans hy⟩
    rw [eq, Set.ncard_image_of_injective _ Subtype.val_injective]
    change Nat.card {g : zpowers a // orderOf g = d} = _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact IsCyclic.card_orderOf_eq_totient (by rwa [← Nat.card_eq_fintype_card, Nat.card_zpowers])
  · have eq : {g : G | g ∈ zpowers a ∧ orderOf g = d} = ∅ :=
      Set.eq_empty_of_forall_notMem fun g h => hd (h.2 ▸ orderOf_dvd_of_mem_zpowers h.1)
    rw [eq,Set.ncard_empty]

theorem certificate (hn : 1 ≤ n) (h : IsDicyclic n a b) :
    (∀ i : ℤ, (a^i*b)^2 = a^n ∧ (a^i*b)⁻¹ = a^(i+n)*b) ∧
    ((zpowers a : Set G)ᶜ).ncard = 2*n ∧
    (∀ g : G, g ∉ zpowers a → orderOf g = 4) ∧
    (∀ g : G, orderOf g = 2 ↔ g = a^n) ∧
    (∀ d : ℕ, d ≠ 4 → {g : G | orderOf g = d}.ncard =
      if d ∣ 2*n then d.totient else 0) ∧
    {g : G | orderOf g = 4}.ncard = (if Even n then 2*n+2 else 2*n) ∧
    (2 ≤ n → ¬ IsMulCommutative G ∧ (center G : Set G) = {1,a^n} ∧
      Nat.card (G ⧸ center G) = 2*n ∧ Nonempty ((G ⧸ center G) ≃* DihedralGroup n) ∧
      (n = 2 → Nonempty ((G ⧸ center G) ≃* Multiplicative (ZMod 2 × ZMod 2)))) := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [h.card]; omega)
  obtain ⟨idx,out⟩ := half hn h
  have four (g : G) (hg : g ∉ zpowers a) : orderOf g = 4 := by
    have s := same_square idx out h.invert hg
    have ne : b^2 ≠ 1 := fun e => by
      have := orderOf_dvd_of_pow_eq_one e
      rw [h.order_b] at this
      omega
    apply orderOf_eq_prime_pow (p := 2) (n := 1)
    · rw [pow_one,s]; exact ne
    · change g^4 = 1
      rw [show 4 = 2*2 by decide,pow_mul,s,← pow_mul,← show orderOf b = 2*2 from h.order_b,
        pow_orderOf_eq_one]
  have count : ((zpowers a : Set G)ᶜ).ncard = 2*n := by
    have t := Set.ncard_add_ncard_compl (zpowers a : Set G)
    change Nat.card (zpowers a) + _ = Nat.card G at t
    rw [Nat.card_zpowers,h.order_a,h.card] at t
    omega
  refine ⟨fun i => ⟨(square_outside h.invert i).trans (h.square hn),?_⟩,count,four,?_,?_,?_,?_⟩
  · apply inv_eq_of_mul_eq_one_right
    rw [product hn h, show i - (i + n) + n = (0:ℤ) by ring, zpow_zero]
  · intro g
    rw [← in_half hn h.order_a]
    exact ⟨fun e => ⟨by by_contra ng; have := four g ng; omega,e⟩,And.right⟩
  · intro d ne
    have eq : {g : G | orderOf g = d} = {g : G | g ∈ zpowers a ∧ orderOf g = d} :=
      Set.ext fun g => ⟨fun e => ⟨by
        by_contra ng
        exact ne ((show orderOf g = d from e).symm.trans (four g ng)),e⟩,And.right⟩
    rw [eq,inside,h.order_a]
  · have eq : {g : G | orderOf g = 4} =
        {g : G | g ∈ zpowers a ∧ orderOf g = 4} ∪ (zpowers a : Set G)ᶜ := by
      ext g
      by_cases hg : g ∈ zpowers a
      · simp [hg]
      · simp [hg,four g hg]
    have dis : Disjoint {g : G | g ∈ zpowers a ∧ orderOf g = 4} (zpowers a : Set G)ᶜ :=
      Set.disjoint_left.mpr fun _ h1 h2 => h2 h1.1
    rw [eq,Set.ncard_union_eq dis,inside,h.order_a,count]
    simp only [show 4 ∣ 2*n ↔ Even n by
      rw [even_iff_two_dvd]; omega, show Nat.totient 4 = 2 by decide]
    split <;> omega
  · intro large
    obtain ⟨e,ea,_⟩ := model hn h
    obtain ⟨mem,sz,di,kl⟩ := centreAndQuotient large
    let q := QuotientGroup.congr _ _ e (map_center_eq e)
    refine ⟨fun ab => ?_,?_, (Nat.card_congr q.toEquiv).trans sz,
      di.map (fun v => q.trans v), fun t => (kl t).map (fun v => q.trans v)⟩
    · have t := h.invert
      rw [ab.is_comm.comm b a, mul_inv_cancel_right] at t
      have d := orderOf_dvd_of_pow_eq_one (show a^2 = 1 by rw [sq,← eq_inv_iff_mul_eq_one]; exact t)
      rw [h.order_a] at d
      have := Nat.le_of_dvd (by decide : 0 < 2) d
      omega
    · ext g
      have m : e g ∈ center (QuaternionGroup n) ↔ g ∈ center G := by
        rw [← map_center_eq e]
        exact ⟨fun ⟨x,hx,t⟩ => e.injective t ▸ hx, fun hg => ⟨g,hg,rfl⟩⟩
      rw [SetLike.mem_coe,← m,mem,Set.mem_insert_iff,Set.mem_singleton_iff,
        ← e.injective.eq_iff (a := g) (b := 1), ← e.injective.eq_iff (a := g) (b := a^n),
        map_one,map_pow,ea,QuaternionGroup.a_one_pow]

end Arche.Lessons.Astra.ZooDicyclicGroups1.Orders
