import Mathlib

namespace Arche.Lessons.Astra.ClassificationOrder1.Centre

open Subgroup
variable {G : Type*} [Group G]

lemma exponent_two (h : ∀ x : G, x^2 = 1) (x y : G) : x*y = y*x := by
  have inv (g : G) : g⁻¹ = g := by
    rw [inv_eq_iff_mul_eq_one,← pow_two,h]
  rw [← inv (x*y),mul_inv_rev,inv,inv]

lemma sizes (n : Nat.card G = 8) (nc : ¬ ∀ x y : G, x*y = y*x) :
    Nat.card (center G) = 2 ∧ Nat.card (G ⧸ center G) = 4 ∧
    ∀ x : G ⧸ center G, x^2 = 1 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have no : ¬IsCyclic (G ⧸ center G) :=
    fun h => nc (isMulCommutative_of_isCyclic_quotient_center_self G).is_comm.comm
  obtain ⟨k,hk,hz⟩ := IsPGroup.card_center_eq_prime_pow (p := 2) (n := 3) n (by decide)
  have hc := (center G).card_eq_card_quotient_mul_card_subgroup
  rw [n,hz] at hc
  have one : k = 1 := by
    by_contra hn
    have div : Nat.card (G ⧸ center G) ∣ 2 := by
      apply (mul_dvd_mul_iff_right (by decide : (2:ℕ)^2 ≠ 0)).mp
      rw [show (2:ℕ)*2^2 = 8 by decide,hc]
      exact Nat.mul_dvd_mul_left _ (pow_dvd_pow 2 (by omega))
    exact no (isCyclic_of_card_dvd_prime div)
  rw [one,pow_one] at hz hc
  have q : Nat.card (G ⧸ center G) = 4 := by omega
  refine ⟨hz,q,fun x => ?_⟩
  have d := orderOf_dvd_natCard x
  have h : orderOf x ≠ Nat.card (G ⧸ center G) := fun e => no (isCyclic_of_orderOf_eq_card x e)
  rw [q] at d h
  exact orderOf_dvd_iff_pow_eq_one.mp ((Nat.dvd_prime_pow Nat.prime_two).mp
    (show orderOf x ∣ 2^2 from d) |>.elim fun k ⟨hk,e⟩ => by
      have : k ≤ 1 := by
        by_contra hn
        rw [show k = 2 by omega] at e
        exact h e
      rw [e]; exact pow_dvd_pow 2 this)

lemma four_cosets {T : Type*} [Group T] (n : Nat.card T = 4) (sq : ∀ x : T, x^2 = 1)
    (u v : T) (hu : u ≠ 1) (hv : v ≠ 1) (hne : v ≠ u) :
    ∀ x : T, x = 1 ∨ x = u ∨ x = v ∨ x = u*v := by
  have : Finite T := Nat.finite_of_card_ne_zero (by omega)
  have h : u * v ≠ 1 := by
    intro e
    exact hne (mul_left_cancel (e.trans (by rw [← pow_two,sq])))
  have e : ({1,u,v,u*v} : Set T) = Set.univ := by
    rw [Set.eq_univ_iff_ncard,n,Set.ncard_insert_of_notMem,Set.ncard_insert_of_notMem,
      Set.ncard_pair]
    · simp [hu]
    · simp [hne.symm,hv]
    · simp [hu.symm,hv.symm,h.symm]
  intro x
  exact (show x ∈ ({1,u,v,u*v} : Set T) from e.symm ▸ Set.mem_univ _)

lemma central_square (size : Nat.card (center G) = 2) {y : G} (hy : y ∈ center G) : y^2 = 1 := by
  have h : (⟨y,hy⟩ : center G)^2 = 1 := by rw [← size]; exact pow_card_eq_one'
  exact congrArg Subtype.val h

lemma constant (size : Nat.card (center G) = 2) (g t : G)
    (e : QuotientGroup.mk' (center G) t = QuotientGroup.mk' (center G) g) : g^2 = t^2 := by
  have hy : t⁻¹ * g ∈ center G := QuotientGroup.eq.mp e
  have comm : Commute t (t⁻¹*g) := mem_center_iff.mp hy t
  have h := comm.mul_pow 2
  rw [mul_inv_cancel_left,central_square size hy,mul_one] at h
  exact h

theorem core (n : Nat.card G = 8) (nc : ¬ ∀ x y : G, x*y = y*x) :
    (∃ a : G, orderOf a = 4) ∧ ∀ a : G, orderOf a = 4 → ∀ b : G, b ∉ zpowers a →
      b*a*b⁻¹ = a⁻¹ ∧ (b^2 = 1 ∨ b^2 = a^2) ∧ ∀ c : G, c ∉ zpowers a → c^2 = b^2 := by
  obtain ⟨size,qsize,qsq⟩ := sizes n nc
  let q := QuotientGroup.mk' (center G)
  have ker (x : G) : q x = 1 ↔ x ∈ center G := QuotientGroup.eq_one_iff _
  have sq (x : G) : x^2 ∈ center G := (ker _).mp (by rw [map_pow,qsq])
  constructor
  · obtain ⟨x,hx⟩ := not_forall.mp (show ¬ ∀ x : G, x^2 = 1 from fun e => nc (exponent_two e))
    exact ⟨x,orderOf_eq_prime_pow (p := 2) (n := 1) hx
      (show x^4 = 1 by rw [show (4:ℕ) = 2*2 from rfl,pow_mul,central_square size (sq x)])⟩
  intro a ha b hb
  have a2 : a^2 ≠ 1 := fun e => by
    have := orderOf_dvd_of_pow_eq_one e
    rw [ha] at this
    contradiction
  have z : (center G : Set G) = {1,a^2} := by
    have : Finite (center G) := Nat.finite_of_card_ne_zero (by omega)
    apply Set.eq_of_subset_of_ncard_le (s := {1,a^2}) _ _ |>.symm
    · rintro _ (rfl|rfl)
      · exact one_mem _
      · exact sq _
    · rw [Set.ncard_pair a2.symm]
      exact size.le
  have inside {x : G} (h : x ∈ center G) : x ∈ zpowers a := by
    change x ∈ (center G : Set G) at h
    rw [z] at h
    rcases h with rfl|rfl
    · exact one_mem _
    · exact pow_mem (mem_zpowers _) _
  have outside {x : G} (h : x ∉ zpowers a) : q x ≠ 1 ∧ q x ≠ q a := by
    refine ⟨fun e => h (inside ((ker _).mp e)),fun e => ?_⟩
    have h' : a⁻¹*x ∈ center G := QuotientGroup.eq.mp e.symm
    apply h
    simpa using mul_mem (mem_zpowers a) (inside h')
  have qa : q a ≠ 1 := fun e => a2 (central_square size ((ker a).mp e))
  have all := four_cosets qsize qsq (q a) (q b) qa (outside hb).1 (outside hb).2
  -- If a commuted with b, all four cosets would centralize a.
  have noncomm : ¬ Commute b a := by
    intro h
    apply qa
    apply (ker _).mpr
    rw [mem_center_iff]
    intro x
    have step (t : G) (ht : Commute t a) (e : q x = q t) : x*a = a*x := by
      have hy : t⁻¹*x ∈ center G := QuotientGroup.eq.mp e.symm
      have cy : Commute a (t⁻¹*x) := mem_center_iff.mp hy a
      simpa using (ht.mul_left cy.symm).eq
    rcases all (q x) with e|e|e|e
    · exact step 1 (Commute.one_left _) (e.trans (map_one q).symm)
    · exact step a (Commute.refl _) e
    · exact step b h e
    · exact step (a*b) ((Commute.refl a).mul_left h) (e.trans (map_mul q a b).symm)
  have comm : b*a*b⁻¹*a⁻¹ ∈ center G := by
    apply (ker _).mp
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,exponent_two qsq (q b) (q a),
      mul_inv_cancel_right,mul_inv_cancel]
  change b*a*b⁻¹*a⁻¹ ∈ (center G : Set G) at comm
  rw [z] at comm
  have val : b*a*b⁻¹*a⁻¹ = a^2 := by
    rcases comm with e|e
    · exact (noncomm (commutatorElement_eq_one_iff_commute.mp e)).elim
    · exact e
  have prod : b*a = a^2*a*b := by rw [← val]; group
  have sqz := central_square size (sq a)
  have product_square : (a*b)^2 = a^2 * a^2 * b^2 := by
    calc
      _ = a * (b*a) * b := by simp only [pow_two,mul_assoc]
      _ = a * (a^2*a*b) * b := by rw [prod]
      _ = _ := by simp only [pow_two,mul_assoc]
  refine ⟨?_,?_,?_⟩
  · rw [eq_inv_iff_mul_eq_one,prod,mul_inv_cancel_right, mul_assoc (a^2),← pow_two,← pow_two]
    exact sqz
  · have h : b^2 ∈ (center G : Set G) := sq b
    rwa [z] at h
  · intro c hc
    rcases all (q c) with e|e|e|e
    · exact ((outside hc).1 e).elim
    · exact ((outside hc).2 e).elim
    · exact constant size c b e.symm
    · rw [constant size c (a*b) ((map_mul q a b).trans e.symm),product_square,← pow_two,sqz,one_mul]

end Arche.Lessons.Astra.ClassificationOrder1.Centre
