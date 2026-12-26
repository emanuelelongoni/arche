import Arche.Lessons.Astra.ClaimsGrpSylowCounting2.Elements
import Mathlib.GroupTheory.SpecificGroups.Dihedral

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsGrpSylowCounting2.Orders

open Subgroup DihedralGroup

variable {G : Type*} [Group G]

private lemma size [Finite G] {p a m : ℕ} [Fact p.Prime]
    (h : Nat.card G = p ^ a * m) (hm : ¬ p ∣ m) (P : Sylow p G) :
    Nat.card P = p ^ a := by
  have hp : p.Prime := Fact.out
  rw [P.card_eq_multiplicity, h, Nat.factorization_mul (pow_pos hp.pos a).ne'
    (by rintro rfl; exact hm (dvd_zero p)), add_apply,
    hp.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hm, add_zero, Finsupp.single_eq_same]

private lemma sieve [Finite G] {p a m : ℕ} [Fact p.Prime]
    (h : Nat.card G = p ^ a * m) (hm : ¬ p ∣ m) (S : List ℕ)
    (test : ∀ i ∈ List.range (m+1), i ∣ m → i % p = 1 → i ∈ S) :
    Nat.card (Sylow p G) ∈ S := by
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
  have idx : P.toSubgroup.index = m := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := P))
    rw [card_mul_index, size h hm P, h]
  have dvd := P.card_dvd_index
  rw [idx] at dvd
  have pos : 0 < m := Nat.pos_of_ne_zero (fun e => hm (e.symm ▸ dvd_zero p))
  have mod : Nat.card (Sylow p G) % p = 1 % p := card_sylow_modEq_one p G
  rw [Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt] at mod
  exact test _ (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd pos dvd))) dvd mod

private lemma alternatives (h : Nat.card G = 40) :
    Nat.card (Sylow 5 G) = 1 ∧ (Nat.card (Sylow 2 G) = 1 ∨ Nat.card (Sylow 2 G) = 5) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  constructor
  · simpa using sieve (G := G) (p := 5) (a := 1) (m := 8) h (by decide) [1] (by decide)
  · simpa using sieve (G := G) (p := 2) (a := 3) (m := 5) h (by decide) [1,5] (by decide)

/-- Every reflection lies in some Sylow 2-subgroup. A single such subgroup of order
eight could not accommodate all twenty distinct reflections. -/
private lemma polygon : Nat.card (Sylow 2 (DihedralGroup 20)) = 5 := by
  have h : Nat.card (DihedralGroup 20) = 40 := DihedralGroup.nat_card
  refine (alternatives h).2.resolve_left fun one => ?_
  have := (Nat.card_eq_one_iff_unique.mp one).1
  obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := DihedralGroup 20)
  have all (i : ZMod 20) : sr i ∈ P := by
    have order : Nat.card (zpowers (sr i)) = 2 ^ 1 := by rw [Nat.card_zpowers,orderOf_sr,pow_one]
    obtain ⟨Q,hQ⟩ := (IsPGroup.of_card order).exists_le_sylow
    rw [Subsingleton.elim Q P] at hQ
    exact hQ (mem_zpowers _)
  let f : ZMod 20 → P := fun i => ⟨sr i,all i⟩
  have inj : Function.Injective f := fun _ _ he => DihedralGroup.sr.inj (congrArg Subtype.val he)
  have le := Nat.card_le_card_of_injective f inj
  rw [Nat.card_zmod] at le
  have he : Nat.card P = 8 := size (p := 2) (a := 3) (m := 5) h (by decide) P
  exact absurd (le.trans_eq he) (by decide)

/-- Both possible counts occur, in the cyclic and regular 20-gon symmetry groups. -/
theorem forty :
    (∀ (G : Type*) [Group G], Nat.card G = 40 →
      Nat.card (Sylow 5 G) = 1 ∧ (Nat.card (Sylow 2 G) = 1 ∨ Nat.card (Sylow 2 G) = 5)) ∧
    (IsCyclic (Multiplicative (ZMod 40)) ∧ Nat.card (Multiplicative (ZMod 40)) = 40 ∧
      Nat.card (Sylow 2 (Multiplicative (ZMod 40))) = 1) ∧
    (Nat.card (DihedralGroup 20) = 40 ∧ Nat.card (Sylow 2 (DihedralGroup 20)) = 5) := by
  refine ⟨fun _ _ => alternatives, ⟨inferInstance, ?_, ?_⟩, DihedralGroup.nat_card, polygon⟩
  · exact Nat.card_zmod 40
  · obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := Multiplicative (ZMod 40))
    have := P.unique_of_normal (by infer_instance)
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩

/-- If all eight Sylow 7-subgroups occur, exactly eight places remain. Every Sylow
2-subgroup fills those places, hence all of them coincide. -/
theorem fifty_six (h : Nat.card G = 56) :
    ∃ H : Subgroup G, H.Normal ∧ (Nat.card H = 7 ∨ Nat.card H = 8) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have opts : Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 8 := by
    simpa using sieve (G := G) (p := 7) (a := 1) (m := 8) h (by decide) [1,8] (by decide)
  rcases opts with one | eight
  · have := (Nat.card_eq_one_iff_unique.mp one).1
    obtain ⟨P⟩ := Sylow.nonempty (p := 7) (G := G)
    exact ⟨P,P.normal_of_subsingleton,.inl (size (p := 7) (a := 1) (m := 8) h (by decide) P)⟩
  have e7 : {g : G | orderOf g = 7}.ncard = 48 := by
    rw [← Nat.card_coe_set_eq]
    change Nat.card {g : G // orderOf g = 7} = 48
    rw [Elements.elements (G := G) 7 (by rw [h]; decide)
      (by rw [h]; decide), eight]
  have rest : {g : G | orderOf g ≠ 7}.ncard = 8 := by
    have eq := Set.ncard_add_ncard_compl {g : G | orderOf g = 7}
    rw [h,e7] at eq
    change {g : G | orderOf g = 7}ᶜ.ncard = 8
    omega
  have c2 (P : Sylow 2 G) : Nat.card P = 8 := size (p := 2) (a := 3) (m := 7) h (by decide) P
  have fill (P : Sylow 2 G) : (P : Set G) = {g : G | orderOf g ≠ 7} := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · intro g hg he
      have d : orderOf (⟨g,hg⟩ : P) ∣ Nat.card P := orderOf_dvd_natCard _
      rw [c2 P, ← Subgroup.orderOf_coe] at d
      change orderOf g ∣ 8 at d
      rw [he] at d
      exact absurd d (by decide)
    · rw [rest, ← Nat.card_coe_set_eq]
      exact (c2 P).ge
  have : Subsingleton (Sylow 2 G) :=
    ⟨fun P Q => SetLike.coe_injective ((fill P).trans (fill Q).symm)⟩
  obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := G)
  exact ⟨P,P.normal_of_subsingleton,.inr (c2 P)⟩

end Arche.Lessons.Astra.ClaimsGrpSylowCounting2.Orders
