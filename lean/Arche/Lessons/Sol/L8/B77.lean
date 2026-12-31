import Mathlib
import Arche.Lessons.Astra.ZooSymmetricGroupS41.Census
import Arche.Lessons.Nilpotent.Fitting
import Arche.Lessons.CertFour.PermSmall.S4ModV

/-!
Solutions of exercises on lifting from a quotient and passing through a characteristic subgroup.
-/

namespace Arche.Lessons.Sol.L8.B77

universe u

open Equiv Equiv.Perm Subgroup DihedralGroup Matrix

/-! ### `SL₂(𝔽₃)` has no subgroup of order 12 -/

abbrev S := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)

def u : S := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two_of]⟩
def w : S := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two_of]⟩

def words : List S :=
  let l : List S := [1, u, w, u ^ 2, w ^ 2]
  let l2 := (l.flatMap fun x => l.map fun y => x * y).dedup
  (l2.flatMap fun x => l2.map fun y => x * y).dedup

lemma words_all : ∀ g : S, g ∈ words := by decide +kernel

lemma card_S : Nat.card S = 24 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

/-- The elements of orders 1, 2 and 4. -/
def Q : Subgroup S where
  carrier := {g | g ^ 4 = 1}
  one_mem' := one_pow _
  mul_mem' := by
    intro x y hx hy
    exact (show ∀ x y : S, x ^ 4 = 1 → y ^ 4 = 1 → (x * y) ^ 4 = 1 by decide +kernel) x y hx hy
  inv_mem' := by
    intro x hx
    change x⁻¹ ^ 4 = 1
    rw [inv_pow, show x ^ 4 = 1 from hx, inv_one]

instance : DecidablePred (· ∈ Q) := fun g => inferInstanceAs (Decidable (g ^ 4 = 1))

lemma card_Q : Nat.card Q = 8 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

/-- `x.tech.lift-from-a-quotient.14.solution` -/
theorem sl2_no_twelve :
    (¬ ∃ H : Subgroup S, Nat.card H = 12) ∧
    Nat.card S = 24 ∧ Q.Normal ∧ Nat.card Q = 8 ∧
    (∀ K : Subgroup S, Q ≤ K → Nat.card K = 8 ∨ Nat.card K = 24) := by
  refine ⟨?_, card_S, ?_, card_Q, ?_⟩
  · rintro ⟨H, h⟩
    have hi : H.index = 2 := by
      have := H.index_mul_card
      rw [h, card_S] at this
      omega
    have h3 : ∀ y : S, y ^ 3 = 1 → y ∈ H := by
      intro y hy
      have e : y = (y ^ 2) ^ 2 := by
        rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_add, hy, one_mul, pow_one]
      rw [e]
      exact sq_mem_of_index_two hi _
    have hu : u ∈ H := h3 u (by decide +kernel)
    have hw : w ∈ H := h3 w (by decide +kernel)
    have hl : ∀ x ∈ ([1, u, w, u ^ 2, w ^ 2] : List S), x ∈ H := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      exacts [one_mem _, hu, hw, pow_mem hu 2, pow_mem hw 2]
    have mulList : ∀ l : List S, (∀ x ∈ l, x ∈ H) →
        ∀ z ∈ (l.flatMap fun x => l.map fun y => x * y).dedup, z ∈ H := by
      intro l hl z hz
      simp only [List.mem_dedup, List.mem_flatMap, List.mem_map] at hz
      obtain ⟨x, hx, y, hy, rfl⟩ := hz
      exact mul_mem (hl x hx) (hl y hy)
    have top : H = ⊤ := by
      rw [eq_top_iff]
      intro g _
      exact mulList _ (mulList _ hl) g (words_all g)
    rw [top, card_top, card_S] at h
    omega
  · constructor
    intro x hx g
    change (g * x * g⁻¹) ^ 4 = 1
    rw [conj_pow, show x ^ 4 = 1 from hx, mul_one, mul_inv_cancel]
  · intro K hK
    have h1 := card_dvd_of_le hK
    have h2 := K.card_subgroup_dvd_card
    rw [card_Q] at h1
    rw [card_S] at h2
    have := Nat.le_of_dvd (by decide : 0 < 24) h2
    interval_cases Nat.card K <;> omega

/-! ### Counting subgroups through a quotient -/

section Lift

variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]

lemma card_comap [Finite G] (K : Subgroup (G ⧸ N)) :
    Nat.card (K.comap (QuotientGroup.mk' N)) = Nat.card K * Nat.card N := by
  have h1 := (K.comap (QuotientGroup.mk' N)).index_mul_card
  rw [index_comap_of_surjective K (QuotientGroup.mk'_surjective N)] at h1
  have h2 := K.index_mul_card
  have h3 : Nat.card (G ⧸ N) * Nat.card N = Nat.card G := by
    rw [← index_eq_card]; exact N.index_mul_card
  have : K.index ≠ 0 := K.index_ne_zero_of_finite
  apply mul_left_cancel₀ this
  rw [h1, ← mul_assoc, h2, h3]

variable [Finite G]

lemma b_count (d : ℕ) :
    Nat.card {K : Subgroup (G ⧸ N) // Nat.card K = d} =
      Nat.card {H : Subgroup G // Nat.card H = d * Nat.card N ∧ N ≤ H} := by
  have le : ∀ K : Subgroup (G ⧸ N), N ≤ K.comap (QuotientGroup.mk' N) := by
    intro K x hx
    rw [mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
    exact one_mem _
  apply Nat.card_congr
  refine Equiv.ofBijective (fun K => ⟨K.1.comap (QuotientGroup.mk' N),
    by rw [card_comap, K.2], le _⟩) ⟨?_, ?_⟩
  · intro K L h
    apply Subtype.ext
    exact comap_injective (QuotientGroup.mk'_surjective N) (congrArg Subtype.val h)
  · rintro ⟨H, hH, hN⟩
    have e : (H.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = H :=
      comap_map_eq_self (by rwa [QuotientGroup.ker_mk'])
    refine ⟨⟨H.map (QuotientGroup.mk' N), ?_⟩, Subtype.ext e⟩
    have := card_comap N (H.map (QuotientGroup.mk' N))
    rw [e, hH] at this
    exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos this).symm

lemma a_split (d : ℕ) :
    Nat.card {H : Subgroup G // Nat.card H = d * Nat.card N} =
      Nat.card {K : Subgroup (G ⧸ N) // Nat.card K = d} +
      Nat.card {H : Subgroup G // Nat.card H = d * Nat.card N ∧ ¬ N ≤ H} := by
  classical
  rw [b_count, ← Nat.card_sum]
  refine Nat.card_congr ((Equiv.sumCompl (fun H : {H : Subgroup G // Nat.card H = d * Nat.card N}
    => N ≤ H.1)).symm.trans (Equiv.sumCongr ?_ ?_))
  · exact Equiv.subtypeSubtypeEquivSubtypeInter _ _
  · exact Equiv.subtypeSubtypeEquivSubtypeInter _ (fun H => ¬ N ≤ H)

lemma a_eq_b (d : ℕ) :
    Nat.card {H : Subgroup G // Nat.card H = d * Nat.card N} =
        Nat.card {K : Subgroup (G ⧸ N) // Nat.card K = d} ↔
      ∀ H : Subgroup G, Nat.card H = d * Nat.card N → N ≤ H := by
  rw [a_split N d, Nat.add_eq_left, Finite.card_eq_zero_iff, isEmpty_subtype]
  simp

lemma coprime_le (hc : (Nat.card N).Coprime N.index) (d : ℕ)
    (H : Subgroup G) (hH : Nat.card H = d * Nat.card N) : N ≤ H := by
  have ht : Nat.card (H ⊓ N : Subgroup G) * N.relIndex H = d * Nat.card N := by
    have := relIndex_mul_relIndex ⊥ (H ⊓ N) H bot_le inf_le_left
    rw [relIndex_bot_left, relIndex_bot_left, inf_relIndex_left, hH] at this
    exact this
  have hs : Nat.card (H ⊓ N : Subgroup G) * H.relIndex N = Nat.card N := by
    have := relIndex_mul_relIndex ⊥ (H ⊓ N) N bot_le inf_le_right
    rwa [relIndex_bot_left, relIndex_bot_left, inf_relIndex_right] at this
  have e : N.relIndex H = d * H.relIndex N := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := (H ⊓ N : Subgroup G)))
    rw [ht, mul_left_comm, hs]
  have h3 : Nat.card N * N.relIndex H = Nat.card (H ⊔ N : Subgroup G) := by
    have := relIndex_mul_relIndex ⊥ N (H ⊔ N) bot_le le_sup_right
    rwa [relIndex_bot_left, relIndex_bot_left, relIndex_sup_right] at this
  have h4 := (H ⊔ N).card_subgroup_dvd_card
  rw [← h3, ← N.index_mul_card, mul_comm N.index] at h4
  have h5 : N.relIndex H ∣ N.index := Nat.dvd_of_mul_dvd_mul_left Nat.card_pos h4
  have h6 : H.relIndex N ∣ N.index := (Dvd.intro_left d e.symm).trans h5
  have h7 : H.relIndex N ∣ Nat.card N := Dvd.intro_left _ hs
  exact relIndex_eq_one.mp (Nat.eq_one_of_dvd_coprimes hc h7 h6)

end Lift

/-! #### `S₄` with `V₄` -/

open Arche.Lessons.CertFour.PermSmall.Shared
open Arche.Lessons.Astra.ZooSymmetricGroupS41

lemma S4_a (n : ℕ) : Nat.card {H : Subgroup (Perm (Fin 4)) // Nat.card H = n} =
    ∑ i : Fin 11, if Census.orders i = n then Census.sizes i else 0 :=
  Census.count_if (fun m => m = n)


lemma card_zp {G : Type*} [Group G] (g : G) (h1 : g ≠ 1) (h2 : g ^ 2 = 1) :
    Nat.card (zpowers g) = 2 := by
  rw [Nat.card_zpowers]; exact orderOf_eq_prime h2 h1

lemma mem_zp2 {G : Type*} [Group G] {g x : G} (h2 : g ^ 2 = 1) (h : x ∈ zpowers g) :
    x = 1 ∨ x = g := by
  obtain ⟨n, rfl⟩ := h
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · left
    change g ^ (k + k) = 1
    rw [← two_mul, _root_.zpow_mul, zpow_ofNat, h2, _root_.one_zpow]
  · right
    change g ^ (2 * k + 1) = g
    rw [_root_.zpow_add_one, _root_.zpow_mul, zpow_ofNat, h2, _root_.one_zpow, one_mul]

lemma two_param {G : Type*} [Group G] [Finite G] (H : Subgroup G) (h : Nat.card H = 2) :
    ∃ g : G, g ≠ 1 ∧ g ^ 2 = 1 ∧ H = zpowers g := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H) 2 (by rw [h])
  have o : orderOf (x : G) = 2 := by rw [orderOf_coe, hx]
  refine ⟨x, ?_, ?_, (eq_of_le_of_card_ge (zpowers_le.mpr x.2)
    (by rw [Nat.card_zpowers, o, h])).symm⟩
  · intro e; rw [e, orderOf_one] at o; omega
  · rw [← o]; exact pow_orderOf_eq_one _

/-! #### Counting in small groups -/

lemma count_sub {G : Type*} [Group G] [Fintype G] [DecidableEq G] (n : ℕ)
    (P : Finset G → Prop) [DecidablePred P] [∀ H : Subgroup G, DecidablePred (· ∈ H)] :
    Nat.card {H : Subgroup G // Nat.card H = n ∧ P (Finset.univ.filter (· ∈ H))} =
      ((Finset.univ.powersetCard n).filter fun s : Finset G =>
        (1 ∈ s ∧ ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) ∧ P s).card := by
  classical
  have size : ∀ H : Subgroup G, Nat.card H = (Finset.univ.filter (· ∈ H)).card := by
    intro H
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have mk : ∀ s : Finset G, 1 ∈ s → (∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) →
      ∃ H : Subgroup G, Finset.univ.filter (· ∈ H) = s := by
    intro s h1 hm
    let M : Submonoid G := { carrier := s, one_mem' := h1, mul_mem' := fun ha hb => hm _ ha _ hb }
    refine ⟨{ M with inv_mem' := fun {x} hx => ?_ }, ?_⟩
    · have hp : x⁻¹ ∈ Submonoid.powers x :=
        (isOfFinOrder_of_finite x).mem_powers_iff_mem_zpowers.mpr
          (inv_mem (Subgroup.mem_zpowers x))
      obtain ⟨k, hk⟩ := hp
      rw [← hk]
      exact pow_mem (show x ∈ M from hx) k
    · ext x
      rw [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.ofBijective (fun H => ⟨Finset.univ.filter (· ∈ H.1), ?_⟩) ⟨?_, ?_⟩)
  · rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, (size H.1).symm.trans H.2.1⟩, ⟨?_, ?_⟩, H.2.2⟩
    · simp [one_mem]
    · intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
      exact mul_mem ha hb
  · intro H K h
    apply Subtype.ext
    ext x
    have := congrArg (fun s : Finset G => x ∈ s) (congrArg Subtype.val h)
    simpa using this
  · rintro ⟨s, hs⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hs
    obtain ⟨⟨-, hn⟩, ⟨h1, hm⟩, hP⟩ := hs
    obtain ⟨H, hH⟩ := mk s h1 hm
    refine ⟨⟨H, by rw [size, hH]; exact hn, by rwa [hH]⟩, Subtype.ext ?_⟩
    change Finset.univ.filter (· ∈ H) = s
    exact hH

lemma S4_V (d : ℕ) (hd : d = 2 ∨ d = 3 ∨ d = 6) (H : Subgroup (Perm (Fin 4)))
    (h : Nat.card H = d * 4) : V ≤ H := by
  rcases hd with rfl | rfl | rfl
  · obtain ⟨p, rfl⟩ := (Sylow.order_eight H).mp h
    have cop : (Nat.card V).Coprime 3 := by rw [card_V]; decide
    intro x hx
    have h4 : ∀ y : Perm (Fin 4), y ∈ V → ∀ p : Pairing, y • p = p := by decide +kernel
    exact h4 x hx p
  · rw [Census.order12 h]; exact V_le
  · rw [eq_top_of_card_eq H (h.trans card_S4.symm)]; exact le_top

lemma S4_b (d : ℕ) : Nat.card {K : Subgroup (Perm (Fin 4) ⧸ V) // Nat.card K = d} =
    Nat.card {H : Subgroup (Perm (Fin 4)) // Nat.card H = d * 4 ∧ V ≤ H} := by
  rw [b_count, card_V]

lemma S4_b1 : Nat.card {K : Subgroup (Perm (Fin 4) ⧸ V) // Nat.card K = 1} = 1 := by
  rw [S4_b, Nat.card_eq_one_iff_exists]
  refine ⟨⟨V, card_V, le_rfl⟩, fun ⟨H, h, le⟩ => Subtype.ext ?_⟩
  exact (eq_of_le_of_card_ge le (by rw [h, card_V])).symm

lemma S4_beq (d : ℕ) (hd : d = 2 ∨ d = 3 ∨ d = 6) :
    Nat.card {K : Subgroup (Perm (Fin 4) ⧸ V) // Nat.card K = d} =
      Nat.card {H : Subgroup (Perm (Fin 4)) // Nat.card H = d * 4} := by
  rw [S4_b]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun H =>
    ⟨fun h => h.1, fun h => ⟨h, S4_V d hd H h⟩⟩)

lemma S4_values :
    Nat.card {H : Subgroup (Perm (Fin 4)) // Nat.card H = 4} = 7 ∧
    Nat.card {H : Subgroup (Perm (Fin 4)) // Nat.card H = 8} = 3 ∧
    Nat.card {H : Subgroup (Perm (Fin 4)) // Nat.card H = 12} = 1 ∧
    Nat.card {H : Subgroup (Perm (Fin 4)) // Nat.card H = 24} = 1 := by
  simp only [S4_a]
  decide +kernel

/-- The orders `4`: three cyclic ones generated by `4`-cycles and four four-groups. -/
lemma S4_four :
    Nat.card {H : Subgroup (Perm (Fin 4)) // Nat.card H = 4 ∧ IsCyclic H} = 3 ∧
    (∀ H : Subgroup (Perm (Fin 4)), Nat.card H = 4 → IsCyclic H →
      ∃ c : Perm (Fin 4), c.cycleType = {4} ∧ H = zpowers c) ∧
    Nat.card (Census.C (swap 0 1)) = 4 ∧ IsKleinFour (Census.C (swap 0 1)) ∧
    Census.C (swap 0 1) ≠ V ∧
    (∀ x : Perm (Fin 4), x ∈ Census.C (swap 0 1) ↔
      x = 1 ∨ x = swap 0 1 ∨ x = swap 2 3 ∨ x = swap 0 1 * swap 2 3) := by
  have mem : ∀ x : Perm (Fin 4), x ∈ Census.C (swap 0 1) ↔
      x = 1 ∨ x = swap 0 1 ∨ x = swap 2 3 ∨ x = swap 0 1 * swap 2 3 := by
    intro x
    rw [Census.cmem]
    revert x
    decide +kernel
  have cyc : ∀ H : Subgroup (Perm (Fin 4)), Nat.card H = 4 → IsCyclic H →
      ∃ c : Perm (Fin 4), c.cycleType = {4} ∧ H = zpowers c := by
    intro H h hc
    obtain ⟨x, hx⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hc
    refine ⟨x.val, ?_, (eq_of_le_of_card_ge (zpowers_le.mpr x.property)
      (by rw [Nat.card_zpowers, orderOf_coe, hx])).symm⟩
    refine (show ∀ y : Perm (Fin 4), y.cycleType.lcm = 4 → y.cycleType = {4} by decide +kernel) _ ?_
    rw [lcm_cycleType, orderOf_coe, hx, h]
  have notcyc : ∀ H : Subgroup (Perm (Fin 4)), IsKleinFour H → ¬ IsCyclic H := by
    intro H k hc
    obtain ⟨x, hx⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hc
    have h2 : orderOf x ∣ 2 := by
      rw [← k.exponent_two]; exact Monoid.order_dvd_exponent x
    rw [hx, k.card_four] at h2
    omega
  refine ⟨?_, cyc, Census.csize, Census.klein_types.2, ?_, mem⟩
  · have key : ∀ H : Subgroup (Perm (Fin 4)), (Nat.card H = 4 ∧ IsCyclic H) ↔
        H ∈ Census.O (zpowers c[(0 : Fin 4), 1, 2, 3]) := by
      intro H
      constructor
      · rintro ⟨h, hc⟩
        rcases Census.order4 h with q | rfl | q
        · exact q
        · exact (notcyc _ Census.klein_types.1 hc).elim
        · obtain ⟨g, rfl⟩ := q
          have k := Census.klein_types.2
          exfalso
          apply notcyc _ k
          have : IsCyclic ((Census.C (swap 0 1)).map
              (MulAut.conj (ConjAct.ofConjAct g)).toMonoidHom) := hc
          let f := (Census.C (swap 0 1)).equivMapOfInjective
            (MulAut.conj (ConjAct.ofConjAct g)).toMonoidHom (MulAut.conj _).injective
          exact isCyclic_of_surjective f.symm.toMonoidHom f.symm.surjective
      · intro hH
        refine ⟨?_, ?_⟩
        · rw [Census.orbit_card hH]; exact (Census.table 4).1
        · obtain ⟨g, rfl⟩ := hH
          change IsCyclic ((zpowers c[(0 : Fin 4), 1, 2, 3]).map
            (MulAut.conj (ConjAct.ofConjAct g)).toMonoidHom)
          rw [MonoidHom.map_zpowers]
          infer_instance
    rw [Nat.card_congr (Equiv.subtypeEquivRight key)]
    exact Census.cyclic_counts.2.2.2
  · intro h
    have : swap (0 : Fin 4) 1 ∈ Census.C (swap 0 1) := (mem _).mpr (Or.inr (Or.inl rfl))
    rw [h] at this
    exact absurd this (by decide)

/-! #### `D₄` modulo its centre -/

abbrev D := DihedralGroup 4
abbrev Z : Subgroup D := center D

lemma mem_Z (x : D) : x ∈ Z ↔ x = 1 ∨ x = r 2 := by
  rw [mem_center_iff]
  revert x
  decide

lemma card_Z : Nat.card Z = 2 := by
  have e : ∀ x : D, x ∈ Z ↔ x ∈ ({1, r 2} : Finset D) := fun x => by rw [mem_Z]; simp
  rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_finsetCard]
  decide

lemma Z_le (H : Subgroup D) : Z ≤ H ↔ r 2 ∈ H := by
  constructor
  · exact fun h => h ((mem_Z _).mpr (Or.inr rfl))
  · intro h x hx
    rcases (mem_Z x).mp hx with rfl | rfl
    exacts [one_mem _, h]

open Classical in
lemma D_a (n m : ℕ) (h : ((Finset.univ.powersetCard n).filter fun s : Finset D =>
    (1 ∈ s ∧ ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) ∧ True).card = m) :
    Nat.card {H : Subgroup D // Nat.card H = n} = m := by
  have := count_sub (G := D) n (fun _ => True)
  simp only [and_true] at this h
  rw [this]; convert h

open Classical in
lemma D_c (n m : ℕ) (h : ((Finset.univ.powersetCard n).filter fun s : Finset D =>
    (1 ∈ s ∧ ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) ∧ r 2 ∈ s).card = m) :
    Nat.card {H : Subgroup D // Nat.card H = n ∧ Z ≤ H} = m := by
  have key : ∀ H : Subgroup D, (Nat.card H = n ∧ Z ≤ H) ↔
      (Nat.card H = n ∧ r 2 ∈ Finset.univ.filter (· ∈ H)) := fun H => by
    rw [Z_le]; simp
  rw [Nat.card_congr (Equiv.subtypeEquivRight key), count_sub (G := D) n (fun s => r 2 ∈ s)]
  convert h

lemma D_values :
    Nat.card {H : Subgroup D // Nat.card H = 2} = 5 ∧
    Nat.card {H : Subgroup D // Nat.card H = 4} = 3 ∧
    Nat.card {H : Subgroup D // Nat.card H = 8} = 1 ∧
    Nat.card {K : Subgroup (D ⧸ Z) // Nat.card K = 1} = 1 ∧
    Nat.card {K : Subgroup (D ⧸ Z) // Nat.card K = 2} = 3 ∧
    Nat.card {K : Subgroup (D ⧸ Z) // Nat.card K = 4} = 1 := by
  refine ⟨D_a 2 5 (by decide +kernel), D_a 4 3 (by decide +kernel), D_a 8 1 (by decide +kernel),
    ?_, ?_, ?_⟩ <;> rw [b_count, card_Z]
  · exact D_c 2 1 (by decide +kernel)
  · exact D_c 4 3 (by decide +kernel)
  · exact D_c 8 1 (by decide +kernel)

lemma D_quot : IsKleinFour (D ⧸ Z) := by
  have c : Nat.card (D ⧸ Z) = 4 := by
    have h := (Z).index_mul_card
    rw [card_Z, index_eq_card, Nat.card_eq_fintype_card (α := D), DihedralGroup.card] at h
    omega
  refine ⟨c, Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one ?_) ?_⟩
  · intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem_Z]
    revert x
    decide
  · have : Nontrivial (D ⧸ Z) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨x, hx⟩ := exists_ne (1 : D ⧸ Z)
    have sq : x ^ 2 = 1 := by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem_Z]
      clear hx
      revert y
      decide
    have he : orderOf x = 2 := orderOf_eq_prime sq hx
    exact he ▸ Monoid.order_dvd_exponent x

lemma D_frattini : Z ≤ frattini D := by
  rw [frattini, Order.radical]
  refine le_iInf₂ fun M hM => ?_
  rw [Z_le]
  by_contra h
  have hM' : IsCoatom M := hM
  have sq : ∀ x : D, x ^ 2 = 1 ∨ x ^ 2 = r 2 := by decide
  have sqM : ∀ x ∈ M, x ^ 2 = 1 := fun x hx =>
    (sq x).resolve_right fun e => h (e ▸ pow_mem hx 2)
  have top : M ⊔ Z = ⊤ := hM'.2 _ (lt_of_le_of_ne le_sup_left fun e =>
    h (e ▸ (le_sup_right : Z ≤ M ⊔ Z) ((mem_Z _).mpr (Or.inr rfl))))
  have : (r 1 : D) ∈ M ⊔ Z := by rw [top]; trivial
  obtain ⟨m, hm, z, hz, e⟩ := mem_sup_of_normal_right.mp this
  have comm : Commute m z := mem_center_iff.mp hz m
  have z2 : z ^ 2 = 1 := by
    rcases (mem_Z z).mp hz with rfl | rfl <;> decide
  have : (r 1 : D) ^ 2 = 1 := by rw [← e, comm.mul_pow, sqM m hm, z2, one_mul]
  exact absurd this (by decide)

/-! #### The three examples of coprime order and index -/

/-- The maps `x ↦ αx + β` of `𝔽₅` with `α ≠ 0`. -/
def Aff : Subgroup (Perm (ZMod 5)) where
  carrier := {σ | ∃ α β : ZMod 5, α ≠ 0 ∧ ∀ x, σ x = α * x + β}
  one_mem' := ⟨1, 0, by decide, fun x => by simp⟩
  mul_mem' := by
    rintro σ τ ⟨a, b, ha, h⟩ ⟨c, d, hc, h'⟩
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact ⟨a * c, a * d + b, mul_ne_zero ha hc, fun x => by rw [Perm.mul_apply, h', h]; ring⟩
  inv_mem' := by
    intro σ hσ
    exact (show ∀ σ : Perm (ZMod 5), (∃ α β : ZMod 5, α ≠ 0 ∧ ∀ x, σ x = α * x + β) →
      ∃ α β : ZMod 5, α ≠ 0 ∧ ∀ x, σ⁻¹ x = α * x + β by decide +kernel) σ hσ

instance : DecidablePred (· ∈ Aff) := fun σ =>
  inferInstanceAs (Decidable (∃ α β : ZMod 5, α ≠ 0 ∧ ∀ x, σ x = α * x + β))

/-- The translations. -/
def Tr : Subgroup Aff where
  carrier := {σ | ∃ β : ZMod 5, ∀ x, σ.1 x = x + β}
  one_mem' := ⟨0, fun x => by simp⟩
  mul_mem' := by
    rintro σ τ ⟨b, h⟩ ⟨d, h'⟩
    exact ⟨d + b, fun x => by
      change σ.1 (τ.1 x) = _
      rw [h', h, add_assoc]⟩
  inv_mem' := by
    rintro σ ⟨b, h⟩
    refine ⟨-b, fun x => ?_⟩
    change σ.1.symm x = x + -b
    rw [Equiv.symm_apply_eq, h, neg_add_cancel_right]

instance : DecidablePred (· ∈ Tr) := fun σ =>
  inferInstanceAs (Decidable (∃ β : ZMod 5, ∀ x, σ.1 x = x + β))

lemma card_Aff : Nat.card Aff = 20 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

lemma card_Tr : Nat.card Tr = 5 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

lemma Tr_normal : Tr.Normal := by
  constructor
  rintro n ⟨b, h⟩ g
  obtain ⟨α, β, -, hg⟩ := g.2
  refine ⟨α * b, fun x => ?_⟩
  change g.1 (n.1 (g.1.symm x)) = x + α * b
  have hx : g.1 (g.1.symm x) = x := g.1.apply_symm_apply x
  rw [hg] at hx
  rw [h, hg]
  linear_combination hx

lemma examples :
    (∃ N : Subgroup (Perm (Fin 3)), N = alternatingGroup (Fin 3) ∧ N.Normal ∧
      (Nat.card N).Coprime N.index) ∧
    (VA.Normal ∧ (Nat.card VA).Coprime VA.index) ∧
    (Nat.card Aff = 20 ∧ Tr.Normal ∧ Nat.card Tr = 5 ∧ (Nat.card Tr).Coprime Tr.index) := by
  refine ⟨⟨_, rfl, inferInstance, ?_⟩, ⟨Arche.Lessons.CertFour.PermSmall.S4ModV.VA_normal, ?_⟩,
    card_Aff, Tr_normal, card_Tr, ?_⟩
  · have h : Nat.card (alternatingGroup (Fin 3)) = 3 := by
      rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
    rw [h, alternatingGroup.index_eq_two]; decide
  · have h := VA.index_mul_card
    rw [card_VA, card_A4] at h
    rw [card_VA, show VA.index = 3 by omega]; decide
  · have h := Tr.index_mul_card
    rw [card_Tr, card_Aff] at h
    rw [card_Tr, show Tr.index = 4 by omega]; decide

lemma S4_more :
    Nat.card {H : Subgroup (Perm (Fin 4)) // Nat.card H = 4 ∧ IsKleinFour H} = 4 ∧
    (∀ H : Subgroup (Perm (Fin 4)), Nat.card H = 4 → IsCyclic H ∨ IsKleinFour H) ∧
    (∀ H : Subgroup (Perm (Fin 4)), Nat.card H = 12 → H = A 4) := by
  have excl : ∀ H : Subgroup (Perm (Fin 4)), IsKleinFour H → ¬ IsCyclic H := by
    intro H k hc
    obtain ⟨x, hx⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hc
    have h2 : orderOf x ∣ 2 := by
      rw [← k.exponent_two]; exact Monoid.order_dvd_exponent x
    rw [hx, k.card_four] at h2
    omega
  have dich : ∀ H : Subgroup (Perm (Fin 4)), Nat.card H = 4 → IsCyclic H ∨ IsKleinFour H := by
    intro H h
    by_cases hc : IsCyclic H
    · exact Or.inl hc
    refine Or.inr ⟨h, ?_⟩
    have sq : ∀ x : H, x ^ 2 = 1 := by
      intro x
      have ne : orderOf x ≠ Nat.card H := fun e => hc
        (isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨x, e⟩)
      have d := orderOf_dvd_natCard x
      rw [h] at d ne
      apply orderOf_dvd_iff_pow_eq_one.mp
      have := Nat.le_of_dvd (by decide : 0 < 4) d
      interval_cases orderOf x <;> omega
    refine Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one sq) ?_
    have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨x, hx⟩ := exists_ne (1 : H)
    have he := orderOf_eq_prime (sq x) hx
    exact he ▸ Monoid.order_dvd_exponent x
  refine ⟨?_, dich, fun H h => Census.order12 h⟩
  have split : Nat.card {H : Subgroup (Perm (Fin 4)) // Nat.card H = 4} =
      Nat.card {H : Subgroup (Perm (Fin 4)) // Nat.card H = 4 ∧ IsCyclic H} +
      Nat.card {H : Subgroup (Perm (Fin 4)) // Nat.card H = 4 ∧ IsKleinFour H} := by
    classical
    rw [← Nat.card_sum]
    refine Nat.card_congr ((Equiv.sumCompl (fun H : {H : Subgroup (Perm (Fin 4)) // Nat.card H = 4}
      => IsCyclic H.1)).symm.trans (Equiv.sumCongr ?_ ?_))
    · exact Equiv.subtypeSubtypeEquivSubtypeInter (fun H : Subgroup (Perm (Fin 4)) =>
        Nat.card H = 4) (fun H => IsCyclic H)
    · refine (Equiv.subtypeSubtypeEquivSubtypeInter (fun H : Subgroup (Perm (Fin 4)) =>
        Nat.card H = 4) (fun H => ¬ IsCyclic H)).trans (Equiv.subtypeEquivRight fun H => ?_)
      exact ⟨fun h => ⟨h.1, (dich H h.1).resolve_left h.2⟩, fun h => ⟨h.1, excl H h.2⟩⟩
  rw [S4_values.1, S4_four.1] at split
  omega

lemma D_more :
    (∀ H : Subgroup D, Nat.card H = 2 → (¬ Z ≤ H ↔ ∃ k : ZMod 4, H = zpowers (sr k))) ∧
    (∀ H : Subgroup D, Nat.card H = 4 ∨ Nat.card H = 8 → Z ≤ H) := by
  constructor
  · intro H h
    obtain ⟨g, g1, g2, rfl⟩ := two_param H h
    rw [Z_le]
    have key : ∀ g : D, g ≠ 1 → g ^ 2 = 1 → g = r 2 ∨ ∃ k : ZMod 4, g = sr k := by decide
    constructor
    · intro n
      rcases key g g1 g2 with rfl | ⟨k, rfl⟩
      · exact (n (mem_zpowers _)).elim
      · exact ⟨k, rfl⟩
    · rintro ⟨k, e⟩ m
      have s2 : ∀ k : ZMod 4, (sr k : D) ^ 2 = 1 ∧ (r 2 : D) ≠ 1 ∧ (r 2 : D) ≠ sr k := by decide
      rw [e] at m
      rcases mem_zp2 (s2 k).1 m with x | x
      exacts [(s2 k).2.1 x, (s2 k).2.2 x]
  · intro H h
    have eq : ∀ d, (d = 2 ∨ d = 4) → Nat.card H = d * Nat.card Z → Z ≤ H := by
      intro d hd hc
      have v := D_values
      refine (a_eq_b Z d).mp ?_ H hc
      rw [card_Z]
      rcases hd with rfl | rfl
      · rw [v.2.2.2.2.1]; exact v.2.1
      · rw [v.2.2.2.2.2]; exact v.2.2.1
    rcases h with h | h
    · exact eq 2 (Or.inl rfl) (by rw [card_Z, h])
    · exact eq 4 (Or.inr rfl) (by rw [card_Z, h])

/-- `x.tech.lift-from-a-quotient.15.solution` -/
theorem subgroup_counts :
    -- (a) `S₄` and `V₄`
    (Nonempty (Perm (Fin 4) ⧸ V ≃* Perm (Fin 3)) ∧
      Nat.card {H : Subgroup (Perm (Fin 4)) // Nat.card H = 1 * Nat.card V} = 7 ∧
      Nat.card {K : Subgroup (Perm (Fin 4) ⧸ V) // Nat.card K = 1} = 1 ∧
      Nat.card {H : Subgroup (Perm (Fin 4)) // Nat.card H = 2 * Nat.card V} = 3 ∧
      Nat.card {K : Subgroup (Perm (Fin 4) ⧸ V) // Nat.card K = 2} = 3 ∧
      Nat.card {H : Subgroup (Perm (Fin 4)) // Nat.card H = 3 * Nat.card V} = 1 ∧
      Nat.card {K : Subgroup (Perm (Fin 4) ⧸ V) // Nat.card K = 3} = 1 ∧
      Nat.card {H : Subgroup (Perm (Fin 4)) // Nat.card H = 6 * Nat.card V} = 1 ∧
      Nat.card {K : Subgroup (Perm (Fin 4) ⧸ V) // Nat.card K = 6} = 1) ∧
    -- the subgroups of order `4` of `S₄`
    (Nat.card {H : Subgroup (Perm (Fin 4)) // Nat.card H = 4 ∧ IsCyclic H} = 3 ∧
      (∀ H : Subgroup (Perm (Fin 4)), Nat.card H = 4 → IsCyclic H →
        ∃ c : Perm (Fin 4), c.cycleType = {4} ∧ H = zpowers c) ∧
      (∃ W : Subgroup (Perm (Fin 4)), Nat.card W = 4 ∧ IsKleinFour W ∧ W ≠ V ∧
        ∀ x : Perm (Fin 4), x ∈ W ↔
          x = 1 ∨ x = swap 0 1 ∨ x = swap 2 3 ∨ x = swap 0 1 * swap 2 3)) ∧
    -- (a) `D₄` and its centre
    (IsKleinFour (D ⧸ Z) ∧
      Nat.card {H : Subgroup D // Nat.card H = 1 * Nat.card Z} = 5 ∧
      Nat.card {K : Subgroup (D ⧸ Z) // Nat.card K = 1} = 1 ∧
      Nat.card {H : Subgroup D // Nat.card H = 2 * Nat.card Z} = 3 ∧
      Nat.card {K : Subgroup (D ⧸ Z) // Nat.card K = 2} = 3 ∧
      Nat.card {H : Subgroup D // Nat.card H = 4 * Nat.card Z} = 1 ∧
      Nat.card {K : Subgroup (D ⧸ Z) // Nat.card K = 4} = 1) ∧
    -- (b) and (c), for every finite group and normal subgroup
    (∀ (G : Type u) [Group G] [Finite G] (N : Subgroup G) [N.Normal] (d : ℕ),
      Nat.card {K : Subgroup (G ⧸ N) // Nat.card K = d} ≤
          Nat.card {H : Subgroup G // Nat.card H = d * Nat.card N} ∧
      Nat.card {K : Subgroup (G ⧸ N) // Nat.card K = d} =
          Nat.card {H : Subgroup G // Nat.card H = d * Nat.card N ∧ N ≤ H} ∧
      Nat.card {H : Subgroup G // Nat.card H = d * Nat.card N} =
          Nat.card {K : Subgroup (G ⧸ N) // Nat.card K = d} +
          Nat.card {H : Subgroup G // Nat.card H = d * Nat.card N ∧ ¬ N ≤ H} ∧
      (Nat.card {H : Subgroup G // Nat.card H = d * Nat.card N} =
          Nat.card {K : Subgroup (G ⧸ N) // Nat.card K = d} ↔
        ∀ H : Subgroup G, Nat.card H = d * Nat.card N → N ≤ H) ∧
      ((Nat.card N).Coprime N.index →
        Nat.card {H : Subgroup G // Nat.card H = d * Nat.card N} =
          Nat.card {K : Subgroup (G ⧸ N) // Nat.card K = d} ∧
        (∀ H : Subgroup G, Nat.card H = Nat.card N → H = N))) ∧
    -- the examples of (c)
    ((∃ N : Subgroup (Perm (Fin 3)), N = alternatingGroup (Fin 3) ∧ N.Normal ∧
        (Nat.card N).Coprime N.index) ∧
      (VA.Normal ∧ (Nat.card VA).Coprime VA.index) ∧
      (Nat.card Aff = 20 ∧ Tr.Normal ∧ Nat.card Tr = 5 ∧ (Nat.card Tr).Coprime Tr.index)) ∧
    -- more on the lists of subgroups
    ((Nat.card {H : Subgroup (Perm (Fin 4)) // Nat.card H = 4 ∧ IsKleinFour H} = 4 ∧
        (∀ H : Subgroup (Perm (Fin 4)), Nat.card H = 4 → IsCyclic H ∨ IsKleinFour H) ∧
        (∀ H : Subgroup (Perm (Fin 4)), Nat.card H = 12 → H = A 4)) ∧
      ((∀ H : Subgroup D, Nat.card H = 2 → (¬ Z ≤ H ↔ ∃ k : ZMod 4, H = zpowers (sr k))) ∧
        (∀ H : Subgroup D, Nat.card H = 4 ∨ Nat.card H = 8 → Z ≤ H))) ∧
    -- preimages: the correspondence used in (b)
    (∀ (G : Type u) [Group G] [Finite G] (N : Subgroup G) [N.Normal],
      Function.Injective (comap (QuotientGroup.mk' N)) ∧
      (∀ K : Subgroup (G ⧸ N), N ≤ K.comap (QuotientGroup.mk' N) ∧
        Nat.card (K.comap (QuotientGroup.mk' N)) = Nat.card K * Nat.card N) ∧
      (∀ H : Subgroup G, N ≤ H → ∃ K : Subgroup (G ⧸ N), K.comap (QuotientGroup.mk' N) = H)) ∧
    -- the closing remarks
    (¬ (Nat.card V).Coprime V.index ∧ ¬ (Nat.card Z).Coprime Z.index ∧ Z ≤ frattini D) := by
  obtain ⟨s4, s8, s12, s24⟩ := S4_values
  obtain ⟨d2, d4, d8, e1, e2, e4⟩ := D_values
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := S4_four
  refine ⟨?_, ⟨f1, f2, _, f3, f4, f5, f6⟩, ?_, ?_, examples, ⟨S4_more, D_more⟩, ?_, ?_, ?_, D_frattini⟩
  · obtain ⟨g⟩ := Arche.Lessons.CertFour.PermSmall.S4ModV.symPairing
    refine ⟨⟨Arche.Lessons.CertFour.PermSmall.S4ModV.e.trans g⟩, ?_, S4_b1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [card_V]; exact s4
    · rw [card_V]; exact s8
    · rw [S4_beq 2 (by simp)]; exact s8
    · rw [card_V]; exact s12
    · rw [S4_beq 3 (by simp)]; exact s12
    · rw [card_V]; exact s24
    · rw [S4_beq 6 (by simp)]; exact s24
  · refine ⟨D_quot, ?_, e1, ?_, e2, ?_, e4⟩
    · rw [card_Z]; exact d2
    · rw [card_Z]; exact d4
    · rw [card_Z]; exact d8
  · intro G _ _ N _ d
    refine ⟨?_, b_count N d, a_split N d, a_eq_b N d, fun hc => ⟨?_, fun H hH => ?_⟩⟩
    · rw [a_split N d]; exact Nat.le_add_right _ _
    · exact (a_eq_b N d).mpr fun H hH => coprime_le N hc d H hH
    · have := coprime_le N hc 1 H (by rw [one_mul]; exact hH)
      exact (eq_of_le_of_card_ge this hH.le).symm
  · intro G _ _ N _
    refine ⟨comap_injective (QuotientGroup.mk'_surjective N), fun K => ⟨fun x hx => ?_,
      card_comap N K⟩, fun H hN => ⟨H.map (QuotientGroup.mk' N),
      comap_map_eq_self (by rwa [QuotientGroup.ker_mk'])⟩⟩
    rw [mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
    exact one_mem _
  · have h := V.index_mul_card
    rw [card_V, card_S4] at h
    rw [card_V, show V.index = 6 by omega]; decide
  · have h := (Z).index_mul_card
    rw [card_Z, Nat.card_eq_fintype_card (α := D), DihedralGroup.card] at h
    rw [card_Z, show (Z).index = 4 by omega]; decide


/-! ### The dihedral group of order `24` -/

abbrev D12 := DihedralGroup 12
abbrev R : Subgroup D12 := zpowers (r 1)

lemma mem_R (x : D12) : x ∈ R ↔ ∃ k, x = r k := by
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, r_one_zpow n⟩
  · rintro ⟨k, rfl⟩
    refine ⟨(k.val : ℤ), ?_⟩
    change (r 1 : D12) ^ (k.val : ℤ) = r k
    rw [r_one_zpow]; simp

instance : DecidablePred (· ∈ R) := fun x => decidable_of_iff _ (mem_R x).symm

lemma R_le (H : Subgroup D12) (h : H ≤ R) (n : ℕ) (hn : n ∣ 12) (hc : Nat.card H = n) :
    H = zpowers (r ((12 / n : ℕ) : ZMod 12)) := by
  classical
  have small : ∀ n ∈ Nat.divisors 12,
      (Finset.univ.filter fun x : D12 => x ∈ R ∧ x ^ n = 1).card = n ∧
      orderOf (r ((12 / n : ℕ) : ZMod 12)) = n ∧
      r ((12 / n : ℕ) : ZMod 12) ∈ R ∧ (r ((12 / n : ℕ) : ZMod 12) : D12) ^ n = 1 := by
    intro n hn
    have e : ∀ k : ZMod 12, orderOf (r k : D12) = 12 / Nat.gcd 12 k.val := fun k => orderOf_r k
    rw [e]
    revert n
    decide +kernel
  obtain ⟨c, o, m, q⟩ := small n (Nat.mem_divisors.mpr ⟨hn, by decide⟩)
  have le : ∀ K : Subgroup D12, K ≤ R → Nat.card K = n →
      ∀ x, x ∈ K ↔ x ∈ R ∧ x ^ n = 1 := by
    intro K hK hKc x
    have sub : Finset.univ.filter (· ∈ K) ⊆ Finset.univ.filter fun x : D12 => x ∈ R ∧ x ^ n = 1 := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      refine ⟨hK hy, ?_⟩
      have : (⟨y, hy⟩ : K) ^ n = 1 := hKc ▸ pow_card_eq_one'
      exact congrArg Subtype.val this
    have eq := Finset.eq_of_subset_of_card_le sub (by
      rw [c, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hKc])
    have := Finset.ext_iff.mp eq x
    simpa using this
  ext x
  rw [le H h hc, le _ (zpowers_le.mpr m) (by rw [Nat.card_zpowers, o])]

lemma R_normal_sub (H : Subgroup D12) (h : H ≤ R) : H.Normal := by
  have hc : Nat.card H ∣ 12 := by
    have := card_dvd_of_le h
    have o : Nat.card R = 12 := by rw [Nat.card_zpowers, orderOf_r_one]
    rwa [o] at this
  rw [R_le H h _ hc rfl]
  constructor
  intro x hx g
  obtain ⟨m, rfl⟩ := hx
  rw [← conj_zpow]
  apply zpow_mem
  have key : ∀ (k : ZMod 12) (g : D12), g * r k * g⁻¹ = r k ∨ g * r k * g⁻¹ = (r k)⁻¹ := by
    decide
  rcases key ((12 / Nat.card H : ℕ) : ZMod 12) g with e | e <;> rw [e]
  exacts [mem_zpowers _, inv_mem (mem_zpowers _)]

lemma normal_zp2 {G : Type*} [Group G] (g : G) (h1 : g ≠ 1) (h2 : g ^ 2 = 1) :
    (zpowers g).Normal ↔ ∀ x : G, x * g * x⁻¹ = g := by
  constructor
  · intro n x
    rcases mem_zp2 h2 (n.conj_mem g (mem_zpowers g) x) with e | e
    · exact (h1 (conj_eq_one_iff.mp e)).elim
    · exact e
  · intro h
    constructor
    intro y hy x
    rcases mem_zp2 h2 hy with rfl | rfl
    · simp
    · rw [h]; exact mem_zpowers _

lemma count_two {G : Type*} [Group G] [Fintype G] [DecidableEq G] (P : Subgroup G → Prop)
    (Q : G → Prop) [DecidablePred Q] (hPQ : ∀ g : G, g ≠ 1 → g ^ 2 = 1 → (P (zpowers g) ↔ Q g)) :
    Nat.card {H : Subgroup G // Nat.card H = 2 ∧ P H} =
      (Finset.univ.filter fun g : G => g ≠ 1 ∧ g ^ 2 = 1 ∧ Q g).card := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun g => ⟨zpowers g.1,
    card_zp _ g.2.1 g.2.2.1, (hPQ _ g.2.1 g.2.2.1).mpr g.2.2.2⟩) ⟨?_, ?_⟩)
  · intro a b hab
    have h' : zpowers a.1 = zpowers b.1 := congrArg Subtype.val hab
    have : a.1 ∈ zpowers b.1 := h' ▸ mem_zpowers a.1
    exact Subtype.ext ((mem_zp2 b.2.2.1 this).resolve_left a.2.1)
  · rintro ⟨H, h, hp⟩
    obtain ⟨g, g1, g2, rfl⟩ := two_param H h
    exact ⟨⟨g, g1, g2, (hPQ _ g1 g2).mp hp⟩, rfl⟩

/-- `x.tech.pass-through-a-characteristic-subgroup.01.solution` -/
theorem d12_counts :
    Nat.card D12 = 24 ∧
    -- (a)
    Nat.card {H : Subgroup D12 // H ≤ R ∧ H.Normal} = 6 ∧
    R.index = 2 ∧ R.Normal ∧ IsCyclic R ∧ Nat.card R = 12 ∧
    (∀ d, d ∣ 12 → ∃! H : Subgroup D12, H ≤ R ∧ Nat.card H = d) ∧
    (∀ H : Subgroup D12, H ≤ R → (H.subgroupOf R).Characteristic ∧ H.Normal) ∧
    -- (b)
    Nat.card {H : Subgroup D12 // Nat.card H = 2} = 13 ∧
    Nat.card {H : Subgroup D12 // Nat.card H = 2 ∧ ¬ H.Normal} = 12 ∧
    (∀ x : D12, orderOf x = 2 ↔ x = r 6 ∨ ∃ k : ZMod 12, x = sr k) ∧
    (zpowers (r 6 : D12)).Normal ∧
    (∀ k : ZMod 12, r 1 * (r k * sr 0) * (r 1)⁻¹ = (r (k + 2) * sr 0 : D12) ∧
      r (k + 2) * sr 0 ≠ (r k * sr 0 : D12) ∧ ¬ (zpowers (r k * sr 0 : D12)).Normal) ∧
    -- the direct check, and the remarks on reflections
    closure {(r 1 : D12), sr 0} = ⊤ ∧
    (∀ d : ℕ, Commute (r 1 : D12) (r 1 ^ d) ∧ sr 0 * (r 1 : D12) ^ d * (sr 0)⁻¹ = (r 1 ^ d)⁻¹) ∧
    (∀ H : Subgroup D12, H ≤ R → ∃ d : ℕ, d ∣ 12 ∧ H = zpowers ((r 1 : D12) ^ d)) ∧
    (∀ N : Subgroup D12, IsCyclic N → N.Normal → ∀ k : ZMod 12, sr k ∉ N) := by
  have cR : Nat.card R = 12 := by rw [Nat.card_zpowers, orderOf_r_one]
  have cD : Nat.card D12 = 24 := by rw [Nat.card_eq_fintype_card, DihedralGroup.card]
  have iR : R.index = 2 := by
    have := R.index_mul_card
    rw [cR, cD] at this
    omega
  have ex : ∀ d, d ∣ 12 → zpowers (r ((12 / d : ℕ) : ZMod 12)) ≤ R ∧
      Nat.card (zpowers (r ((12 / d : ℕ) : ZMod 12) : D12)) = d := by
    intro d hd
    refine ⟨zpowers_le.mpr ((mem_R _).mpr ⟨_, rfl⟩), ?_⟩
    have : ∀ d ∈ Nat.divisors 12, 12 / Nat.gcd 12 (((12 / d : ℕ) : ZMod 12)).val = d := by
      decide +kernel
    rw [Nat.card_zpowers, orderOf_r]
    exact this d (Nat.mem_divisors.mpr ⟨hd, by decide⟩)
  have uniq : ∀ d, d ∣ 12 → ∃! H : Subgroup D12, H ≤ R ∧ Nat.card H = d := fun d hd =>
    ⟨_, ex d hd, fun H h => R_le H h.1 d hd h.2⟩
  have dv : ∀ H : Subgroup D12, H ≤ R → Nat.card H ∣ 12 := fun H h => by
    have := card_dvd_of_le h
    rwa [cR] at this
  have six : Nat.card {H : Subgroup D12 // H ≤ R ∧ H.Normal} = 6 := by
    have e : Nat.card (Nat.divisors 12) = 6 := by
      rw [Nat.card_eq_finsetCard]; decide
    rw [← e]
    symm
    refine Nat.card_congr (Equiv.ofBijective (fun d =>
      ⟨zpowers (r ((12 / d.1 : ℕ) : ZMod 12)),
        (ex d.1 (Nat.dvd_of_mem_divisors d.2)).1,
        R_normal_sub _ (ex d.1 (Nat.dvd_of_mem_divisors d.2)).1⟩) ⟨?_, ?_⟩)
    · intro a b h
      have h' := congrArg (fun H : {H : Subgroup D12 // H ≤ R ∧ H.Normal} => Nat.card H.1) h
      simp only at h'
      rw [(ex a.1 (Nat.dvd_of_mem_divisors a.2)).2, (ex b.1 (Nat.dvd_of_mem_divisors b.2)).2] at h'
      exact Subtype.ext h'
    · rintro ⟨H, h, -⟩
      refine ⟨⟨Nat.card H, Nat.mem_divisors.mpr ⟨dv H h, by decide⟩⟩, Subtype.ext ?_⟩
      exact (R_le H h _ (dv H h) rfl).symm
  have chars : ∀ H : Subgroup D12, H ≤ R → (H.subgroupOf R).Characteristic ∧ H.Normal := by
    intro H h
    refine ⟨characteristic_iff_map_eq.mpr fun φ => ?_, R_normal_sub H h⟩
    apply map_subtype_inj.mp
    have c : Nat.card (((H.subgroupOf R).map φ.toMonoidHom).map R.subtype) = Nat.card H := by
      rw [card_map_of_injective R.subtype_injective, card_map_of_injective φ.injective]
      exact Nat.card_congr (subgroupOfEquivOfLe h).toEquiv
    rw [map_subgroupOf_eq_of_le h]
    exact (uniq _ (dv H h)).unique ⟨map_subtype_le _, c⟩ ⟨h, rfl⟩
  have two : Nat.card {H : Subgroup D12 // Nat.card H = 2} = 13 := by
    have h := count_two (G := D12) (fun _ => True) (fun _ => True) (fun _ _ _ => Iff.rfl)
    simp only [and_true] at h
    rw [h]; decide +kernel
  have nn : Nat.card {H : Subgroup D12 // Nat.card H = 2 ∧ ¬ H.Normal} = 12 := by
    rw [count_two (G := D12) (fun H => ¬ H.Normal) (fun g => ¬ ∀ x : D12, x * g * x⁻¹ = g)
      (fun g g1 g2 => not_congr (normal_zp2 g g1 g2))]
    decide +kernel
  have ord : ∀ x : D12, orderOf x = 2 ↔ x = r 6 ∨ ∃ k : ZMod 12, x = sr k := by
    intro x
    rw [orderOf_eq_prime_iff]
    revert x
    decide +kernel
  have r6 : (zpowers (r 6 : D12)).Normal := by
    rw [normal_zp2 _ (by decide) (by decide)]
    decide
  refine ⟨cD, six, iR, normal_of_index_eq_two iR, inferInstance, cR, uniq, chars, two, nn, ord, r6,
    fun k => ?_, ?_, ?_, ?_, ?_⟩
  rotate_left
  · have h1 : (r 1 : D12) ∈ closure {(r 1 : D12), sr 0} := subset_closure (by simp)
    have h2 : (sr 0 : D12) ∈ closure {(r 1 : D12), sr 0} := subset_closure (by simp)
    have rot : ∀ k : ZMod 12, (r k : D12) ∈ closure {(r 1 : D12), sr 0} := by
      intro k
      have e : (r 1 : D12) ^ k.val = r k := by rw [r_one_pow]; simp
      rw [← e]; exact pow_mem h1 _
    rw [eq_top_iff]
    rintro (k | k) -
    · exact rot k
    · have e : (sr k : D12) = sr 0 * r k := by rw [sr_mul_r, zero_add]
      rw [e]; exact mul_mem h2 (rot k)
  · intro d
    refine ⟨Commute.self_pow _ _, ?_⟩
    rw [← conj_pow, ← inv_pow]
    congr 1
  · intro H h
    have hd := dv H h
    refine ⟨12 / Nat.card H, Nat.div_dvd_of_dvd hd, ?_⟩
    rw [r_one_pow]; exact R_le H h _ hd rfl
  · intro N hc hn k hk
    have hk' := hn.conj_mem _ hk (r 1)
    have facts : ∀ k : ZMod 12, (r 1 * sr k * (r 1)⁻¹ : D12) ^ 2 = 1 ∧
        r 1 * sr k * (r 1)⁻¹ ≠ (1 : D12) ∧ r 1 * sr k * (r 1)⁻¹ ≠ (sr k : D12) ∧
        (sr k : D12) ^ 2 = 1 ∧ (sr k : D12) ≠ 1 := by decide +kernel
    obtain ⟨a2, a1, ne, b2, b1⟩ := facts k
    have le : ∀ x : D12, x ∈ N → x ^ 2 = 1 → x ≠ 1 → zpowers x = zpowers (sr k) := by
      intro x hx x2 x1
      have c : ∀ y : D12, ∀ hy : y ∈ N, y ^ 2 = 1 → y ≠ 1 →
          Nat.card (zpowers (⟨y, hy⟩ : N)) = 2 := fun y hy y2 y1 =>
        card_zp _ (fun e => y1 (congrArg Subtype.val e)) (Subtype.ext y2)
      have : IsCyclic N := hc
      have u : zpowers (⟨x, hx⟩ : N) = zpowers ⟨sr k, hk⟩ := by
        classical
        have set : ∀ K : Subgroup N, Nat.card K = 2 →
            Finset.univ.filter (· ∈ K) = Finset.univ.filter fun z : N => z ^ 2 = 1 := by
          intro K hK
          refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) ?_
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
            have : (⟨z, hz⟩ : K) ^ 2 = 1 := hK ▸ pow_card_eq_one'
            exact congrArg Subtype.val this
          · rw [← Fintype.card_subtype (· ∈ K), ← Nat.card_eq_fintype_card, hK]
            exact IsCyclic.card_pow_eq_one_le (by decide)
        ext z
        have e := (set _ (c x hx x2 x1)).trans (set _ (c (sr k) hk b2 b1)).symm
        have := Finset.ext_iff.mp e z
        simpa using this
      have := congrArg (map N.subtype) u
      simpa only [MonoidHom.map_zpowers, coe_subtype] using this
    have e := le _ hk' a2 a1
    have m : r 1 * sr k * (r 1)⁻¹ ∈ zpowers (sr k : D12) := e ▸ mem_zpowers _
    rcases mem_zp2 b2 m with h | h
    exacts [a1 h, ne h]
  have facts : ∀ k : ZMod 12, r 1 * (r k * sr 0) * (r 1)⁻¹ = (r (k + 2) * sr 0 : D12) ∧
      r (k + 2) * sr 0 ≠ (r k * sr 0 : D12) ∧ (r k * sr 0 : D12) ≠ 1 ∧
      (r k * sr 0 : D12) ^ 2 = 1 := by decide +kernel
  obtain ⟨e, ne, n1, n2⟩ := facts k
  refine ⟨e, ne, fun hn => ?_⟩
  rw [normal_zp2 _ n1 n2] at hn
  exact ne (e.symm.trans (hn (r 1)))

/-! ### Order `45` -/

/-- `x.tech.pass-through-a-characteristic-subgroup.02.solution` -/
theorem order45 (G : Type*) [Group G] (hG : Nat.card G = 45) :
    Nat.card (Sylow 5 G) = 1 ∧ ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 5 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨P⟩ := (Sylow.nonempty (p := 5) (G := G))
  have cP : Nat.card P = 5 := by
    have f : (45 : ℕ).factorization 5 = 1 := by
      rw [show (45 : ℕ) = 5 ^ 1 * 9 from rfl, Nat.factorization_mul (by norm_num) (by norm_num),
        _root_.add_apply, Nat.Prime.factorization_pow (by decide : Nat.Prime 5),
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 9)]
      simp
    rw [P.card_eq_multiplicity, hG, f, pow_one]
  have idx : (P : Subgroup G).index = 9 := by
    have := (P : Subgroup G).index_mul_card
    rw [show Nat.card (P : Subgroup G) = 5 from cP, hG] at this
    omega
  have dv : Nat.card (Sylow 5 G) ∣ 9 := idx ▸ P.card_dvd_index
  have md : Nat.card (Sylow 5 G) % 5 = 1 := card_sylow_modEq_one 5 G
  have one : Nat.card (Sylow 5 G) = 1 := by
    have h9 := Nat.le_of_dvd (by decide : 0 < 9) dv
    interval_cases h : Nat.card (Sylow 5 G) <;> omega
  have : Subsingleton (Sylow 5 G) := (Nat.card_eq_one_iff_unique.mp one).1
  exact ⟨one, P, P.normal_of_subsingleton, cP⟩

/-! ### The wrong step -/

/-- `{e, r², s, r²s}`. -/
def K : Subgroup D where
  carrier := {x | x = 1 ∨ x = r 2 ∨ x = sr 0 ∨ x = sr 2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro a b ha hb
    exact (show ∀ a b : D, (a = 1 ∨ a = r 2 ∨ a = sr 0 ∨ a = sr 2) →
      (b = 1 ∨ b = r 2 ∨ b = sr 0 ∨ b = sr 2) →
      (a * b = 1 ∨ a * b = r 2 ∨ a * b = sr 0 ∨ a * b = sr 2) by decide) a b ha hb
  inv_mem' := by
    intro a ha
    exact (show ∀ a : D, (a = 1 ∨ a = r 2 ∨ a = sr 0 ∨ a = sr 2) →
      (a⁻¹ = 1 ∨ a⁻¹ = r 2 ∨ a⁻¹ = sr 0 ∨ a⁻¹ = sr 2) by decide) a ha

instance : DecidablePred (· ∈ K) := fun x =>
  inferInstanceAs (Decidable (x = 1 ∨ x = r 2 ∨ x = sr 0 ∨ x = sr 2))

/-- `x.tech.pass-through-a-characteristic-subgroup.03.solution` -/
theorem wrong_step :
    -- step 1
    (K.index = 2 ∧ K.Normal) ∧
    -- step 2
    (IsMulCommutative K ∧ (∀ x : D, Commute (r 2) x) ∧ K = closure {r 2, sr 0}) ∧
    -- step 3
    ((zpowers (sr 0 : D)).subgroupOf K).Normal ∧
    (∀ (A : Type u) [CommGroup A] (H : Subgroup A), H.Normal) ∧
    -- step 4 is false
    (IsKleinFour K ∧
      (∀ σ : Perm K, σ 1 = 1 → ∀ a b : K, σ (a * b) = σ a * σ b) ∧
      (∃ φ : MulAut K, (∀ x : K, (φ x : D) = (r 1 : D) * (x : D) * (r 1 : D)⁻¹) ∧
        ((zpowers (sr 0 : D)).subgroupOf K).map φ.toMonoidHom = (zpowers (sr 2 : D)).subgroupOf K ∧
        (zpowers (sr 2 : D)).subgroupOf K ≠ (zpowers (sr 0 : D)).subgroupOf K ∧
        ∀ g : K, φ ≠ MulAut.conj g) ∧
      ¬ ((zpowers (sr 0 : D)).subgroupOf K).Characteristic) ∧
    -- the conclusion is false
    ¬ (zpowers (sr 0 : D)).Normal ∧
    -- the reasons given
    ((∀ x ∈ ({r 2, sr 0, r 2 * sr 0} : Finset D), orderOf x = 2) ∧
      (r 2 * sr 0 : D) = sr 2 ∧ (r 2 * (r 2 * sr 0) : D) = sr 0 ∧
      (sr 0 * (r 2 * sr 0) : D) = r 2 ∧ r 1 * sr 0 * (r 1)⁻¹ = (r 2 * sr 0 : D) ∧
      Commute (r 1 : D) (r 2) ∧
      (∀ (A : Type u) [CommGroup A] (g : A), MulAut.conj g = 1)) ∧
    -- step 5 is a valid inference
    (∀ (G : Type u) [Group G] (N : Subgroup G) [N.Normal] (H : Subgroup N) [H.Characteristic],
      (H.map N.subtype).Normal) := by
  have cK : Nat.card K = 4 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have iK : K.index = 2 := by
    have := K.index_mul_card
    rw [cK, Nat.card_eq_fintype_card (α := D), DihedralGroup.card] at this
    omega
  have nK : K.Normal := normal_of_index_eq_two iK
  have comm : ∀ a b : K, a * b = b * a := by decide +kernel
  have mc : IsMulCommutative K := ⟨⟨comm⟩⟩
  have gen : K = closure {r 2, sr 0} := by
    have a : (r 2 : D) ∈ closure ({r 2, sr 0} : Set D) := subset_closure (by simp)
    have b : (sr 0 : D) ∈ closure ({r 2, sr 0} : Set D) := subset_closure (by simp)
    apply le_antisymm
    · rintro x (rfl | rfl | rfl | rfl)
      · exact one_mem _
      · exact a
      · exact b
      · have e : (sr 2 : D) = sr 0 * r 2 := by decide
        rw [e]; exact mul_mem b a
    · rw [closure_le]
      rintro x (rfl | hx)
      · exact Or.inr (Or.inl rfl)
      · rw [Set.mem_singleton_iff] at hx
        exact Or.inr (Or.inr (Or.inl hx))
  have klein : IsKleinFour K := by
    have sq : ∀ x : K, x ^ 2 = 1 := by decide +kernel
    refine ⟨cK, Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one sq) ?_⟩
    have ne : (⟨sr 0, Or.inr (Or.inr (Or.inl rfl))⟩ : K) ≠ 1 := by decide
    have he := orderOf_eq_prime (sq _) ne
    exact he ▸ Monoid.order_dvd_exponent _
  have mz : ∀ (k : ZMod 4) (x : K), x ∈ (zpowers (sr k : D)).subgroupOf K ↔
      (x : D) = 1 ∨ (x : D) = sr k := by
    intro k x
    rw [mem_subgroupOf]
    constructor
    · exact mem_zp2 (by rw [sq, sr_mul_self])
    · rintro (h | h) <;> rw [h]
      exacts [one_mem _, mem_zpowers _]
  let φ : MulAut K := MulAut.conjNormal (r 1 : D)
  have hφ : ∀ x : K, (φ x : D) = (r 1 : D) * (x : D) * (r 1 : D)⁻¹ := fun x => MulAut.conjNormal_apply _ _
  have img : ((zpowers (sr 0 : D)).subgroupOf K).map φ.toMonoidHom =
      (zpowers (sr 2 : D)).subgroupOf K := by
    ext y
    rw [mem_map_equiv, mz, mz]
    have h : (y : D) = r 1 * (φ.symm y : D) * (r 1)⁻¹ := by
      rw [← hφ, MulEquiv.apply_symm_apply]
    have key : ∀ z : D, (z = 1 ∨ z = sr 0) ↔
        (r 1 * z * (r 1)⁻¹ = 1 ∨ r 1 * z * (r 1)⁻¹ = sr 2) := by decide
    rw [h]; exact key _
  have ne : (zpowers (sr 2 : D)).subgroupOf K ≠ (zpowers (sr 0 : D)).subgroupOf K := by
    intro h
    have : (⟨sr 2, Or.inr (Or.inr (Or.inr rfl))⟩ : K) ∈ (zpowers (sr 0 : D)).subgroupOf K :=
      h ▸ (mz 2 _).mpr (Or.inr rfl)
    rw [mz] at this
    exact absurd this (by decide)
  have notconj : ∀ g : K, φ ≠ MulAut.conj g := by
    intro g h
    have e : (MulAut.conj g).toMonoidHom = MonoidHom.id K := by
      ext x
      simp [MulAut.conj_apply, comm g x]
    apply ne
    rw [← img, h, e, Subgroup.map_id]
  have nnorm : ¬ (zpowers (sr 0 : D)).Normal := by
    rw [normal_zp2 _ (by decide) (by decide)]
    intro h
    exact absurd (h (r 1)) (by decide)
  refine ⟨⟨iK, nK⟩, ⟨mc, by unfold Commute SemiconjBy; decide, gen⟩, inferInstance, fun A _ H => inferInstance,
    ⟨klein, by decide +kernel, ⟨φ, hφ, img, ne, notconj⟩, ?_⟩, nnorm,
    ⟨?_, by decide, by decide, by decide, by decide, by unfold Commute SemiconjBy; decide,
      fun A _ g => by ext x; simp [MulAut.conj_apply, mul_comm g x]⟩,
    fun G _ N _ H _ => inferInstance⟩
  swap
  · intro x hx
    rw [orderOf_eq_prime_iff]
    revert x
    decide
  intro hc
  exact ne (img.symm.trans (characteristic_iff_map_eq.mp hc φ))

/-! ### A normal Sylow subgroup of a normal subgroup -/

/-- `x.tech.pass-through-a-characteristic-subgroup.04.solution` -/
theorem no_example :
    (∀ (G : Type*) [Group G] [Finite G] (N : Subgroup G) [N.Normal] (p : ℕ) [Fact p.Prime]
      (P : Sylow p N), (P : Subgroup N).Normal →
        Subsingleton (Sylow p N) ∧
        (∀ Q : Subgroup N, Nat.card Q = Nat.card P → Q = P) ∧
        (P : Subgroup N).Characteristic ∧ ((P : Subgroup N).map N.subtype).Normal) ∧
    -- without normality of `P` in `N` there are examples
    (∃ (N : Subgroup (Perm (Fin 3))) (P : Sylow 2 N), N.Normal ∧
      ¬ ((P : Subgroup N).map N.subtype).Normal) := by
  constructor
  · intro G _ _ N _ p _ P hP
    have sub : Subsingleton (Sylow p N) := by
      have := Sylow.unique_of_normal P hP
      infer_instance
    have ch := P.characteristic_of_normal hP
    refine ⟨sub, fun Q hQ => ?_, ch, inferInstance⟩
    have S : Sylow p N := Sylow.ofCard Q (hQ.trans P.card_eq_multiplicity)
    have e : (Sylow.ofCard Q (hQ.trans P.card_eq_multiplicity)) = P := Subsingleton.elim _ _
    exact congrArg (fun S : Sylow p N => (S : Subgroup N)) e
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let H : Subgroup (⊤ : Subgroup (Perm (Fin 3))) := (zpowers (swap 0 1)).subgroupOf ⊤
    have cH : Nat.card H = 2 := by
      rw [Nat.card_congr (subgroupOfEquivOfLe le_top).toEquiv]
      exact card_zp _ (by decide) (by decide)
    have cT : Nat.card (⊤ : Subgroup (Perm (Fin 3))) = 6 := by
      rw [card_top, Nat.card_perm, Nat.card_fin]; rfl
    have f : (6 : ℕ).factorization 2 = 1 := by
      rw [show (6 : ℕ) = 2 ^ 1 * 3 from rfl, Nat.factorization_mul (by norm_num) (by norm_num),
        _root_.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
      simp
    refine ⟨⊤, Sylow.ofCard H (by rw [cH, cT, f, pow_one]), inferInstance, ?_⟩
    change ¬ (H.map (⊤ : Subgroup (Perm (Fin 3))).subtype).Normal
    rw [map_subgroupOf_eq_of_le le_top, normal_zp2 _ (by decide) (by decide)]
    intro h
    exact absurd (h (swap 1 2)) (by decide)

/-! ### The largest normal subgroup of `S₄` inside a Sylow `2`-subgroup -/

lemma sylow_card (P : Sylow 2 (Perm (Fin 4))) : Nat.card P = 8 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have f : (24 : ℕ).factorization 2 = 3 := by
    rw [show (24 : ℕ) = 2 ^ 3 * 3 from rfl, Nat.factorization_mul (by norm_num) (by norm_num),
      _root_.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
    simp
  rw [P.card_eq_multiplicity, card_S4, f]; rfl

/-- `x.tech.pass-through-a-characteristic-subgroup.05.solution` -/
theorem s4_core (P : Sylow 2 (Perm (Fin 4))) :
    -- the answer
    (V.Normal ∧ V ≤ P ∧ ∀ H : Subgroup (Perm (Fin 4)), H ≤ P → H.Normal → H ≤ V) ∧
    -- conjugates
    (Nat.card P = 8 ∧ Nat.card (Sylow 2 (Perm (Fin 4))) = 3 ∧
      (∀ Q : Sylow 2 (Perm (Fin 4)), ∃ g : Perm (Fin 4), g • P = Q) ∧
      (P : Subgroup (Perm (Fin 4))).normalCore = V ∧
      (⨅ Q : Sylow 2 (Perm (Fin 4)), (Q : Subgroup (Perm (Fin 4)))) = V) ∧
    -- the explicit conjugate
    (let A1 : Subgroup (Perm (Fin 4)) := closure {c[0, 1, 2, 3], swap 0 2}
     let A2 : Subgroup (Perm (Fin 4)) := closure {c[0, 2, 3, 1], swap 1 2}
     A1.map (MulAut.conj (swap (0 : Fin 4) 1)).toMonoidHom = A2 ∧
      Nat.card A1 = 8 ∧ Nat.card A2 = 8 ∧ swap 1 2 ∈ A2 ∧ swap 1 2 ∉ A1) ∧
    -- the route without conjugates
    (¬ (P : Subgroup (Perm (Fin 4))) ≤ A 4 ∧
      Nat.card ((P : Subgroup (Perm (Fin 4))) ⊓ A 4 : Subgroup (Perm (Fin 4))) = 4 ∧
      (P : Subgroup (Perm (Fin 4))) ⊓ A 4 = V ∧
      (∀ H : Subgroup (Perm (Fin 4)), H ≤ A 4 → Nat.card H = 4 → H = V) ∧
      VA.Characteristic) ∧
    -- the reasons given on the way
    ((∀ Q Q' : Sylow 2 (Perm (Fin 4)), Q ≠ Q' →
        Nat.card ((Q : Subgroup (Perm (Fin 4))) ⊓ Q' : Subgroup (Perm (Fin 4))) ≤ 4) ∧
      (∀ x y : Perm (Fin 4), IsConj x y ↔ x.cycleType = y.cycleType) ∧
      Nat.card ((P : Subgroup (Perm (Fin 4))) ⊔ A 4 : Subgroup (Perm (Fin 4))) = 24 ∧
      (∀ H : Subgroup (Perm (Fin 4)), H.Normal →
        (∀ x ∈ H, x.cycleType = {2} →
          (∀ y : Perm (Fin 4), y.cycleType = {2} → y ∈ H) ∧ H = ⊤) ∧
        (∀ x ∈ H, x.cycleType = {4} →
          (∀ y : Perm (Fin 4), y.cycleType = {4} → y ∈ H ∧ y ^ 2 ∈ H) ∧ 10 ≤ Nat.card H) ∧
        (H ≤ P → H ≤ (P : Subgroup (Perm (Fin 4))) ⊓ A 4))) := by
  have cP := sylow_card P
  have VP : ∀ Q : Sylow 2 (Perm (Fin 4)), V ≤ Q := fun Q =>
    S4_V 2 (Or.inl rfl) Q (sylow_card Q)
  have nV : V.Normal := inferInstance
  have largest : ∀ H : Subgroup (Perm (Fin 4)), H ≤ P → H.Normal → H ≤ V := by
    intro H le n
    have d := card_dvd_of_le le
    rw [show Nat.card (P : Subgroup (Perm (Fin 4))) = 8 from cP] at d
    rcases Arche.Lessons.CertFour.PermSmall.NormalS4.sumsS H n with rfl | rfl | rfl | rfl
    · exact bot_le
    · exact le_rfl
    · rw [card_A4] at d; omega
    · rw [card_top, card_S4] at d; omega
  have three : Nat.card (Sylow 2 (Perm (Fin 4))) = 3 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [← S4_values.2.1]
    refine Nat.card_congr (Equiv.ofBijective
      (fun Q => ⟨(Q : Subgroup (Perm (Fin 4))), sylow_card Q⟩) ⟨?_, ?_⟩)
    · intro a b h
      exact Sylow.ext (congrArg Subtype.val h)
    · rintro ⟨H, h⟩
      have f := (P.card_eq_multiplicity).symm.trans cP
      exact ⟨Sylow.ofCard H (h.trans f.symm), rfl⟩
  have core : (P : Subgroup (Perm (Fin 4))).normalCore = V :=
    le_antisymm (largest _ (normalCore_le _) inferInstance)
      (normal_le_normalCore.mpr (VP P))
  have inter : (⨅ Q : Sylow 2 (Perm (Fin 4)), (Q : Subgroup (Perm (Fin 4)))) = V := by
    refine le_antisymm ?_ (le_iInf VP)
    have : Nontrivial (Sylow 2 (Perm (Fin 4))) :=
      Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨Q, hQ⟩ := exists_ne P
    have d := card_dvd_of_le (inf_le_left : (P : Subgroup (Perm (Fin 4))) ⊓ Q ≤ P)
    have e := card_dvd_of_le (le_inf (VP P) (VP Q))
    rw [show Nat.card (P : Subgroup (Perm (Fin 4))) = 8 from cP] at d
    rw [card_V] at e
    have n8 : Nat.card ((P : Subgroup (Perm (Fin 4))) ⊓ Q : Subgroup (Perm (Fin 4))) ≠ 8 := by
      intro h
      have h1 : (P : Subgroup (Perm (Fin 4))) ⊓ Q = P :=
        eq_of_le_of_card_ge inf_le_left (by rw [h]; exact cP.le)
      have h2 : (P : Subgroup (Perm (Fin 4))) ≤ Q := h1 ▸ inf_le_right
      exact hQ (Sylow.ext (eq_of_le_of_card_ge h2
        (le_of_eq ((sylow_card Q).trans cP.symm))).symm)
    have le4 : Nat.card ((P : Subgroup (Perm (Fin 4))) ⊓ Q : Subgroup (Perm (Fin 4))) ≤ 4 := by
      have := Nat.le_of_dvd (by decide : 0 < 8) d
      interval_cases h : Nat.card ((P : Subgroup (Perm (Fin 4))) ⊓ Q : Subgroup (Perm (Fin 4)))
        <;> omega
    have eq : V = (P : Subgroup (Perm (Fin 4))) ⊓ Q :=
      eq_of_le_of_card_ge (le_inf (VP P) (VP Q)) (by rw [card_V]; exact le4)
    rw [eq]
    exact le_inf (iInf_le (fun Q : Sylow 2 (Perm (Fin 4)) => (Q : Subgroup (Perm (Fin 4)))) P)
      (iInf_le (fun Q : Sylow 2 (Perm (Fin 4)) => (Q : Subgroup (Perm (Fin 4)))) Q)
  have trans : ∀ Q : Sylow 2 (Perm (Fin 4)), ∃ g : Perm (Fin 4), g • P = Q := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact fun Q => MulAction.exists_smul_eq _ P Q
  have expl : (closure {c[0, 1, 2, 3], swap (0 : Fin 4) 2}).map
        (MulAut.conj (swap (0 : Fin 4) 1)).toMonoidHom =
          closure {c[0, 2, 3, 1], swap (1 : Fin 4) 2} ∧
      Nat.card (closure {c[0, 1, 2, 3], swap (0 : Fin 4) 2}) = 8 ∧
      Nat.card (closure {c[0, 2, 3, 1], swap (1 : Fin 4) 2}) = 8 ∧
      swap 1 2 ∈ closure {c[0, 2, 3, 1], swap (1 : Fin 4) 2} ∧
      swap 1 2 ∉ closure {c[0, 1, 2, 3], swap (0 : Fin 4) 2} := by
    have m : (closure {c[0, 1, 2, 3], swap (0 : Fin 4) 2}).map
        (MulAut.conj (swap (0 : Fin 4) 1)).toMonoidHom =
          closure {c[0, 2, 3, 1], swap (1 : Fin 4) 2} := by
      rw [MonoidHom.map_closure, Set.image_pair]
      have e1 : (MulAut.conj (swap (0 : Fin 4) 1)).toMonoidHom c[0, 1, 2, 3] = c[0, 2, 3, 1] := by
        change swap (0 : Fin 4) 1 * c[0, 1, 2, 3] * (swap 0 1)⁻¹ = _
        decide
      have e2 : (MulAut.conj (swap (0 : Fin 4) 1)).toMonoidHom (swap 0 2) = swap 1 2 := by
        change swap (0 : Fin 4) 1 * swap 0 2 * (swap 0 1)⁻¹ = _
        decide
      rw [e1, e2]
    obtain ⟨p, hb, hs, hn⟩ : ∃ p : Pairing, (c[0, 1, 2, 3] : Perm (Fin 4)) • p = p ∧
        swap (0 : Fin 4) 2 • p = p ∧ swap (1 : Fin 4) 2 • p ≠ p := by
      let p : Pairing := ⟨{{0, 2}, {1, 3}}, by decide +kernel⟩
      exact ⟨p, Subtype.ext (by change Finset.image _ _ = _; decide +kernel),
        Subtype.ext (by change Finset.image _ _ = _; decide +kernel),
        fun h => absurd (congrArg Subtype.val h)
          (by change ¬ Finset.image _ _ = _; decide +kernel)⟩
    have le : closure {c[0, 1, 2, 3], swap (0 : Fin 4) 2} ≤
        MulAction.stabilizer (Perm (Fin 4)) p := by
      rw [closure_le]
      rintro x (rfl | hx)
      · exact hb
      · rw [Set.mem_singleton_iff] at hx
        rw [hx]; exact hs
    have c1 : Nat.card (closure {c[0, 1, 2, 3], swap (0 : Fin 4) 2}) = 8 := by
      have d8 := card_dvd_of_le le
      rw [Sylow.eight p] at d8
      have d4 := card_dvd_of_le (zpowers_le.mpr (subset_closure
        (show (c[0, 1, 2, 3] : Perm (Fin 4)) ∈ ({c[0, 1, 2, 3], swap 0 2} : Set _) by simp)))
      have o4 : Nat.card (zpowers (c[0, 1, 2, 3] : Perm (Fin 4))) = 4 := by
        rw [Nat.card_zpowers]; exact Census.lengths.2.2.2
      rw [o4] at d4
      have n4 : Nat.card (closure {c[0, 1, 2, 3], swap (0 : Fin 4) 2}) ≠ 4 := by
        intro h
        have e : zpowers (c[0, 1, 2, 3] : Perm (Fin 4)) =
            closure {c[0, 1, 2, 3], swap (0 : Fin 4) 2} :=
          eq_of_le_of_card_ge (zpowers_le.mpr (subset_closure (by simp))) (by rw [o4, h])
        have : swap (0 : Fin 4) 2 ∈ zpowers (c[0, 1, 2, 3] : Perm (Fin 4)) :=
          e ▸ subset_closure (by simp)
        rw [(isOfFinOrder_of_finite _).mem_zpowers_iff_mem_range_orderOf,
          Census.lengths.2.2.2] at this
        exact absurd this (by decide +kernel)
      have := Nat.le_of_dvd (by decide : 0 < 8) d8
      interval_cases h : Nat.card (closure {c[0, 1, 2, 3], swap (0 : Fin 4) 2}) <;> omega
    refine ⟨m, c1, ?_, subset_closure (by simp), fun h => hn (le h)⟩
    rw [← m, card_map_of_injective (MulAut.conj (swap (0 : Fin 4) 1)).injective, c1]
  have notA : ¬ (P : Subgroup (Perm (Fin 4))) ≤ A 4 := by
    intro h
    have d := card_dvd_of_le h
    rw [show Nat.card (P : Subgroup (Perm (Fin 4))) = 8 from cP, card_A4] at d
    omega
  have c4 : Nat.card ((P : Subgroup (Perm (Fin 4))) ⊓ A 4 : Subgroup (Perm (Fin 4))) = 4 := by
    have d := card_dvd_of_le (inf_le_left : (P : Subgroup (Perm (Fin 4))) ⊓ A 4 ≤ P)
    have d' := card_dvd_of_le (inf_le_right : (P : Subgroup (Perm (Fin 4))) ⊓ A 4 ≤ A 4)
    have e := card_dvd_of_le (le_inf (VP P) V_le)
    rw [show Nat.card (P : Subgroup (Perm (Fin 4))) = 8 from cP] at d
    rw [card_A4] at d'
    rw [card_V] at e
    have := Nat.le_of_dvd (by decide : 0 < 8) d
    interval_cases h : Nat.card ((P : Subgroup (Perm (Fin 4))) ⊓ A 4 : Subgroup (Perm (Fin 4)))
      <;> omega
  have uniqA : ∀ H : Subgroup (Perm (Fin 4)), H ≤ A 4 → Nat.card H = 4 → H = V := by
    intro H le h
    have odd : ∀ (x : Perm (Fin 4)), x ∉ A 4 → ∀ g : Perm (Fin 4),
        (MulAut.conj g).toMonoidHom x ∉ A 4 := by
      intro x hx g hm
      apply hx
      have hm' : g * x * g⁻¹ ∈ A 4 := hm
      have := (inferInstance : (A 4).Normal).conj_mem _ hm' g⁻¹
      simpa [mul_assoc] using this
    rcases Census.order4 h with q | rfl | q
    · obtain ⟨g, rfl⟩ := q
      exfalso
      refine odd c[0, 1, 2, 3] (by rw [mem_alternatingGroup]; decide) (ConjAct.ofConjAct g)
        (le ?_)
      exact mem_map_of_mem _ (mem_zpowers _)
    · rfl
    · obtain ⟨g, rfl⟩ := q
      exfalso
      refine odd (swap 0 1) (by rw [mem_alternatingGroup]; decide) (ConjAct.ofConjAct g) (le ?_)
      exact mem_map_of_mem _ ((Census.cmem _ _).mpr rfl)
  have PA := uniqA _ inf_le_right c4
  have char : VA.Characteristic := by
    refine characteristic_iff_map_eq.mpr fun φ => ?_
    apply map_subtype_inj.mp
    rw [map_subgroupOf_eq_of_le V_le]
    refine uniqA _ (map_subtype_le _) ?_
    rw [card_map_of_injective (A 4).subtype_injective, card_map_of_injective φ.injective, card_VA]
  have meet : ∀ Q Q' : Sylow 2 (Perm (Fin 4)), Q ≠ Q' →
      Nat.card ((Q : Subgroup (Perm (Fin 4))) ⊓ Q' : Subgroup (Perm (Fin 4))) ≤ 4 := by
    intro Q Q' ne
    have d := card_dvd_of_le (inf_le_left : (Q : Subgroup (Perm (Fin 4))) ⊓ Q' ≤ Q)
    rw [show Nat.card (Q : Subgroup (Perm (Fin 4))) = 8 from sylow_card Q] at d
    have n8 : Nat.card ((Q : Subgroup (Perm (Fin 4))) ⊓ Q' : Subgroup (Perm (Fin 4))) ≠ 8 := by
      intro h
      have h1 : (Q : Subgroup (Perm (Fin 4))) ⊓ Q' = Q :=
        eq_of_le_of_card_ge inf_le_left (by rw [h]; exact (sylow_card Q).le)
      have h2 : (Q : Subgroup (Perm (Fin 4))) ≤ Q' := h1 ▸ inf_le_right
      exact ne (Sylow.ext (eq_of_le_of_card_ge h2
        (le_of_eq ((sylow_card Q').trans (sylow_card Q).symm))))
    have := Nat.le_of_dvd (by decide : 0 < 8) d
    interval_cases h : Nat.card ((Q : Subgroup (Perm (Fin 4))) ⊓ Q' : Subgroup (Perm (Fin 4)))
      <;> omega
  have sup : Nat.card ((P : Subgroup (Perm (Fin 4))) ⊔ A 4 : Subgroup (Perm (Fin 4))) = 24 := by
    have d1 := card_dvd_of_le (le_sup_right : A 4 ≤ (P : Subgroup (Perm (Fin 4))) ⊔ A 4)
    have d2 := card_dvd_of_le (le_sup_left : (P : Subgroup (Perm (Fin 4))) ≤ (P : Subgroup (Perm (Fin 4))) ⊔ A 4)
    have d3 := ((P : Subgroup (Perm (Fin 4))) ⊔ A 4).card_subgroup_dvd_card
    rw [card_A4] at d1
    rw [show Nat.card (P : Subgroup (Perm (Fin 4))) = 8 from cP] at d2
    rw [card_S4] at d3
    have := Nat.le_of_dvd (by decide : 0 < 24) d3
    have := Nat.card_pos (α := ((P : Subgroup (Perm (Fin 4))) ⊔ A 4 : Subgroup (Perm (Fin 4))))
    omega
  have classes : ∀ H : Subgroup (Perm (Fin 4)), H.Normal → ∀ x ∈ H, ∀ y : Perm (Fin 4),
      x.cycleType = y.cycleType → y ∈ H := by
    intro H n x hx y h
    obtain ⟨g, rfl⟩ := isConj_iff.mp (isConj_iff_cycleType_eq.mpr h)
    exact n.conj_mem x hx g
  have reasons : ∀ H : Subgroup (Perm (Fin 4)), H.Normal →
      (∀ x ∈ H, x.cycleType = {2} →
        (∀ y : Perm (Fin 4), y.cycleType = {2} → y ∈ H) ∧ H = ⊤) ∧
      (∀ x ∈ H, x.cycleType = {4} →
        (∀ y : Perm (Fin 4), y.cycleType = {4} → y ∈ H ∧ y ^ 2 ∈ H) ∧ 10 ≤ Nat.card H) ∧
      (H ≤ P → H ≤ (P : Subgroup (Perm (Fin 4))) ⊓ A 4) := by
    intro H n
    refine ⟨fun x hx h => ?_, fun x hx h => ?_, fun le => le_inf le ((largest H le n).trans V_le)⟩
    · have all : ∀ y : Perm (Fin 4), y.cycleType = {2} → y ∈ H := fun y hy =>
        classes H n x hx y (h.trans hy.symm)
      refine ⟨all, ?_⟩
      rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, closure_le]
      intro y hy
      exact all y (Equiv.Perm.card_supportFinset_eq_two.mpr hy |> fun c =>
        (show ∀ y : Perm (Fin 4), y.supportFinset.card = 2 → y.cycleType = {2} by decide +kernel) y c)
    · have all : ∀ y : Perm (Fin 4), y.cycleType = {4} → y ∈ H ∧ y ^ 2 ∈ H := fun y hy =>
        have m := classes H n x hx y (h.trans hy.symm)
        ⟨m, pow_mem m 2⟩
      refine ⟨all, ?_⟩
      classical
      let T : Finset (Perm (Fin 4)) := Finset.univ.filter fun y => y.cycleType = {4}
      have sub : insert 1 (T ∪ T.image (· ^ 2)) ⊆ Finset.univ.filter (· ∈ H) := by
        intro z hz
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact one_mem _
        rcases Finset.mem_union.mp hz with hz | hz
        · exact (all z (Finset.mem_filter.mp hz).2).1
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
          exact (all y (Finset.mem_filter.mp hy).2).2
      have ten : (insert 1 (T ∪ T.image (· ^ 2))).card = 10 := by
        simp only [T]; decide +kernel
      have := Finset.card_le_card sub
      rw [ten, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card] at this
      exact this
  exact ⟨⟨nV, VP P, largest⟩, ⟨cP, three, trans, core, inter⟩, expl,
    ⟨notA, c4, PA, uniqA, char⟩, meet, fun x y => isConj_iff_cycleType_eq, sup, reasons⟩

/-! ### The Fitting subgroup of a normal subgroup -/

open Arche.Lessons.Nilpotent.Fitting

/-- `x.tech.pass-through-a-characteristic-subgroup.06.solution` -/
theorem fitting_normal (G : Type u) [Group G] [Finite G] (N : Subgroup G) [N.Normal] :
    -- `F(X)` is the largest nilpotent normal subgroup
    (∀ (X : Type u) [Group X] [Finite X], (fittingSubgroup X).Normal ∧
      Group.IsNilpotent (fittingSubgroup X) ∧
      ∀ H : Subgroup X, H.Normal → Group.IsNilpotent H → H ≤ fittingSubgroup X) ∧
    (fittingSubgroup N).Characteristic ∧
    (fittingSubgroup N).map N.subtype = fittingSubgroup G ⊓ N := by
  have largest : ∀ (X : Type u) [Group X] [Finite X], (fittingSubgroup X).Normal ∧
      Group.IsNilpotent (fittingSubgroup X) ∧
      ∀ H : Subgroup X, H.Normal → Group.IsNilpotent H → H ≤ fittingSubgroup X := by
    intro X _ _
    have := fittingSubgroup_characteristic (G := X)
    exact ⟨inferInstance, fittingSubgroup_isNilpotent, le_fittingSubgroup⟩
  have chN := fittingSubgroup_characteristic (G := N)
  refine ⟨largest, chN, le_antisymm (le_inf ?_ (map_subtype_le _)) ?_⟩
  · have nil : Group.IsNilpotent (fittingSubgroup N) := fittingSubgroup_isNilpotent
    refine le_fittingSubgroup _ inferInstance ?_
    let f := (fittingSubgroup N).equivMapOfInjective N.subtype N.subtype_injective
    exact Group.nilpotent_of_mulEquiv f
  · have nil : Group.IsNilpotent (fittingSubgroup G) := fittingSubgroup_isNilpotent
    have nG : (fittingSubgroup G).Normal := (largest G).1
    have le : (fittingSubgroup G).subgroupOf N ≤ fittingSubgroup N := by
      refine le_fittingSubgroup _ inferInstance ?_
      let f : (fittingSubgroup G).subgroupOf N →* fittingSubgroup G :=
        (N.subtype.comp ((fittingSubgroup G).subgroupOf N).subtype).codRestrict
          (fittingSubgroup G) (fun x => mem_subgroupOf.mp x.2)
      have inj : Function.Injective f := fun a b h =>
        Subtype.ext (Subtype.ext (congrArg (fun z : fittingSubgroup G => (z : G)) h))
      refine isNilpotent_of_ker_le_center f ?_
      rw [(MonoidHom.ker_eq_bot_iff f).mpr inj]
      exact bot_le
    intro x hx
    exact ⟨⟨x, hx.2⟩, le (mem_subgroupOf.mpr hx.1), rfl⟩

end Arche.Lessons.Sol.L8.B77
