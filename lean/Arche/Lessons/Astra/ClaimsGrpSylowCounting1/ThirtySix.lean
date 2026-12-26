import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsGrpSylowCounting1.ThirtySix
open Equiv Subgroup

variable {G : Type*} [Group G] [Finite G]

private theorem size3 (hG : Nat.card G = 36) (P : Sylow 3 G) :
    Nat.card (P : Subgroup G) = 9 := by
  rw [P.card_eq_multiplicity, hG]
  have a := (Nat.prime_three.pow_dvd_iff_le_factorization (n := 36) (k := 2) (by decide)).1 (by decide)
  have b := mt (Nat.prime_three.pow_dvd_iff_le_factorization (n := 36) (k := 3) (by decide)).2 (by decide)
  rw [show (36 : ℕ).factorization 3 = 2 by omega]
  rfl

private theorem size2 (hG : Nat.card G = 36) (P : Sylow 2 G) :
    Nat.card (P : Subgroup G) = 4 := by
  rw [P.card_eq_multiplicity, hG]
  have a := (Nat.prime_two.pow_dvd_iff_le_factorization (n := 36) (k := 2) (by decide)).1 (by decide)
  have b := mt (Nat.prime_two.pow_dvd_iff_le_factorization (n := 36) (k := 3) (by decide)).2 (by decide)
  rw [show (36 : ℕ).factorization 2 = 2 by omega]
  rfl

omit [Finite G] in
private theorem pow_in {H : Subgroup G} {x : G} {n : ℕ} (hx : x ∈ H) (h : Nat.card H = n) :
    x ^ n = 1 := by
  subst n
  exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨x, hx⟩ : H)))

private theorem in_sylow (x : G) (hx : x ^ 9 = 1) : ∃ P : Sylow 3 G, x ∈ (P : Subgroup G) := by
  have hp : IsPGroup 3 (zpowers x) := isPGroup_iff_card_dvd_pow.mpr
    ⟨2, by rw [Nat.card_zpowers]; exact orderOf_dvd_of_pow_eq_one hx⟩
  obtain ⟨P, hP⟩ := hp.exists_le_sylow
  exact ⟨P, hP (mem_zpowers x)⟩

abbrev A := alternatingGroup (Fin 4)
abbrev C := Multiplicative (ZMod 3)
abbrev W := A × C

theorem example_size : Nat.card W = 36 := by
  rw [Nat.card_prod, alternatingGroup.card_of_card_eq_four (Nat.card_fin 4)]
  simp [C]

/-- Every element of the second factor lies in every Sylow 3-subgroup. -/
theorem common (P : Sylow 3 W) (y : C) : ((1, y) : W) ∈ (P : Subgroup W) := by
  let f := MonoidHom.fst A C
  have card : Nat.card f.ker = 3 ^ 1 := by
    have e := card_ker_mul_card_of_surjective (f := f) (fun a => ⟨(a, 1), rfl⟩)
    rw [alternatingGroup.card_of_card_eq_four (Nat.card_fin 4), example_size] at e
    omega
  exact (IsPGroup.of_card card).le_sylow_of_normal P (show ((1, y) : W) ∈ f.ker from rfl)

theorem union_count :
    {x : W | ∃ P : Sylow 3 W, x ∈ (P : Subgroup W)}.ncard = 27 := by
  let T := Finset.univ.filter (fun x : A => x ^ 9 = 1)
  have hc : T.card = 9 := by decide +kernel
  have eq : {x : W | ∃ P : Sylow 3 W, x ∈ (P : Subgroup W)} = (T : Set A) ×ˢ (Set.univ : Set C) := by
    ext x
    simp only [Set.mem_ofPred, Set.mem_prod, Finset.mem_coe, Set.mem_univ, and_true, T,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨P, hx⟩
      exact congrArg Prod.fst (pow_in hx (size3 example_size P))
    · intro hx
      apply in_sylow
      refine Prod.ext hx ?_
      change x.2 ^ 9 = 1
      have h : x.2 ^ 3 = 1 := by
        simpa [C] using (pow_card_eq_one' (x := x.2))
      rw [show 9 = 3 * 3 by decide, pow_mul, h, one_pow]
  rw [eq, Set.ncard_prod, Set.ncard_coe_finset, hc, Set.ncard_univ]
  simp [C]

theorem example_four : Nat.card (Sylow 3 W) = 4 := by
  let P : Sylow 3 W := default
  have i := (P : Subgroup W).index_mul_card
  rw [size3 example_size, example_size] at i
  have d : Nat.card (Sylow 3 W) ∣ 4 :=
    P.card_dvd_index.trans (dvd_of_eq (by omega))
  have m : Nat.card (Sylow 3 W) % 3 = 1 := card_sylow_modEq_one 3 W
  have upper := Nat.le_of_dvd (by decide) d
  by_contra hn
  have one : Nat.card (Sylow 3 W) = 1 := by omega
  have := (Nat.card_eq_one_iff_unique.mp one).1
  have e : {x : W | ∃ Q : Sylow 3 W, x ∈ (Q : Subgroup W)} = (P : Set W) := by
    ext x
    exact ⟨fun ⟨Q, hQ⟩ => Subsingleton.elim Q P ▸ hQ, fun h => ⟨P, h⟩⟩
  have h := union_count
  rw [e, ← Nat.card_coe_set_eq] at h
  exact absurd ((size3 example_size P).symm.trans h) (by decide)

/-- The four Sylow subgroups together generate the whole group: a subgroup containing
them has at least four Sylow subgroups of its own, each of order 9. -/
private theorem generate (hG : Nat.card G = 36) (h4 : Nat.card (Sylow 3 G) = 4)
    (H : Subgroup G) (hH : ∀ P : Sylow 3 G, (P : Subgroup G) ≤ H) : H = ⊤ := by
  let j : Sylow 3 G → Sylow 3 H := fun P => P.subtype (hH P)
  have hj : Function.Injective j := fun _ _ he => Sylow.subtype_injective he
  have lower := Nat.card_le_card_of_injective _ hj
  rw [h4] at lower
  let P : Sylow 3 G := default
  have pc : Nat.card (j P : Subgroup H) = 9 :=
    (Nat.card_congr (subgroupOfEquivOfLe (hH P)).toEquiv).trans (size3 hG P)
  have bound := Nat.le_of_dvd (j P : Subgroup H).index_pos (j P).card_dvd_index
  have e := (j P : Subgroup H).index_mul_card
  rw [pc] at e
  have t := Subgroup.card_le_card_group H
  exact H.eq_top_of_card_eq (by omega)

/-- The action on the four Sylow subgroups has a central kernel of size three.
Its image has index two in the symmetric group, so is the alternating group. -/
theorem normal_two (hG : Nat.card G = 36) (h4 : Nat.card (Sylow 3 G) = 4)
    (Q : Sylow 2 G) : (Q : Subgroup G).Normal := by
  classical
  let : Fintype (Sylow 3 G) := Fintype.ofFinite _
  let f := MulAction.toPermHom G (Sylow 3 G)
  have le (P : Sylow 3 G) : f.ker ≤ (P : Subgroup G) := by
    have self : normalizer (P : Set G) = (P : Subgroup G) := by
      refine (eq_of_le_of_card_ge le_normalizer ?_).symm
      have := (normalizer (P : Set G)).index_mul_card
      rw [← P.card_eq_index_normalizer, h4, hG] at this
      rw [size3 hG]
      change Nat.card (normalizer (P : Set G)) ≤ 9
      omega
    intro g hg
    rw [← self, ← Sylow.smul_eq_iff_mem_normalizer]
    exact congrArg (fun σ : Perm (Sylow 3 G) => σ P) (show f g = 1 from hg)
  have cen : centralizer (f.ker : Set G) = ⊤ := by
    apply generate hG h4
    intro P x hx
    refine mem_centralizer_iff.mpr fun k hk => ?_
    have comm : IsMulCommutative (P : Subgroup G) :=
      IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) (size3 hG P)
    exact congrArg Subtype.val (comm.is_comm.comm (⟨k, le P hk⟩ : (P : Subgroup G)) ⟨x, hx⟩)
  have cards : Nat.card f.ker = 3 ∧ Nat.card f.range = 12 := by
    let P : Sylow 3 G := default
    have d := card_dvd_of_le (le P)
    rw [size3 hG] at d
    have e := card_ker_mul_card_range f
    rw [hG] at e
    have l := Subgroup.card_le_card_group f.range
    rw [Nat.card_perm, h4, show Nat.factorial 4 = 24 from rfl] at l
    have ne : Nat.card f.ker ≠ 9 := by
      intro hk
      have all (R : Sylow 3 G) : f.ker = (R : Subgroup G) :=
        eq_of_le_of_card_ge (le R) (by rw [hk, size3 hG])
      have : Subsingleton (Sylow 3 G) := ⟨fun R S => Sylow.ext ((all R).symm.trans (all S))⟩
      have := Finite.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton (Sylow 3 G))
      omega
    have cases : Nat.card f.ker = 1 ∨ Nat.card f.ker = 3 ∨ Nat.card f.ker = 9 := by
      have dd := Nat.mem_divisors.mpr ⟨d, by decide⟩
      exact (by decide : ∀ v ∈ Nat.divisors 9, v = 1 ∨ v = 3 ∨ v = 9) _ dd
    rcases cases with h | h | h <;> rw [h] at e <;> omega
  have ind : f.range.index = 2 := by
    have := f.range.index_mul_card
    rw [cards.2, Nat.card_perm, h4, show Nat.factorial 4 = 24 from rfl] at this
    omega
  have : Subsingleton (Sylow 2 f.range) := by
    rw [Perm.eq_alternatingGroup_of_index_eq_two ind]
    exact alternatingGroup.subsingleton_two_sylow h4
  -- Two lifts of the same permutation whose fourth powers are one differ by
  -- a central element whose third and fourth powers are both one.
  have : Subsingleton (Sylow 2 G) := by
    suffices ∀ R S : Sylow 2 G, (R : Subgroup G) ≤ S from
      ⟨fun R S => Sylow.ext (le_antisymm (this R S) (this S R))⟩
    intro R S x hx
    have eq := Subsingleton.elim (R.mapSurjective f.rangeRestrict_surjective)
      (S.mapSurjective f.rangeRestrict_surjective)
    have mem : f.rangeRestrict x ∈ (S.mapSurjective f.rangeRestrict_surjective : Subgroup f.range) := by
      rw [← eq]
      exact ⟨x, hx, rfl⟩
    obtain ⟨y, hy, he⟩ := mem
    have ey : f y = f x := congrArg Subtype.val he
    have hk : y * x⁻¹ ∈ f.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, ey, mul_inv_cancel]
    have three := pow_in hk cards.1
    have cm : Commute (y * x⁻¹) x :=
      mem_centralizer_iff.mp (by rw [cen]; exact mem_top x : x ∈ centralizer (f.ker : Set G)) _ hk
    have a := cm.mul_pow 4
    rw [inv_mul_cancel_right, pow_in hy (size2 hG S), pow_in hx (size2 hG R), mul_one,
      show 4 = 3 + 1 by decide, pow_succ, three, one_mul] at a
    rwa [← mul_inv_eq_one.mp a.symm]
  exact Q.normal_of_subsingleton

theorem shared_three (P R : Sylow 3 W) (hne : P ≠ R) :
    Nat.card ((P : Subgroup W) ⊓ (R : Subgroup W) : Subgroup W) = 3 := by
  let I := (P : Subgroup W) ⊓ (R : Subgroup W)
  have lower : 3 ≤ Nat.card I := by
    let j : C → I := fun y => ⟨(1, y), common P y, common R y⟩
    have inj : Function.Injective j := fun _ _ h => congrArg (fun x : I => x.val.2) h
    simpa [C] using Nat.card_le_card_of_injective j inj
  have div : Nat.card I ∣ 9 := (card_dvd_of_le (show I ≤ (P : Subgroup W) from inf_le_left)).trans
    (dvd_of_eq (size3 example_size P))
  have dd := Nat.mem_divisors.mpr ⟨div, by decide⟩
  have cases := (by decide : ∀ v ∈ Nat.divisors 9, v = 1 ∨ v = 3 ∨ v = 9) _ dd
  have ne : Nat.card I ≠ 9 := by
    intro eq
    have a : I = (P : Subgroup W) := eq_of_le_of_card_ge inf_le_left (by rw [eq, size3 example_size])
    have b : I = (R : Subgroup W) := eq_of_le_of_card_ge inf_le_right (by rw [eq, size3 example_size])
    exact hne (Sylow.ext (a.symm.trans b))
  change Nat.card I = 3
  omega

/-- Drill thirty-six. The first two lines hold. The third counts with multiplicity:
in the stated example there are 26 distinct nonidentity elements in the union.
The desired normality still follows from the conjugation action. -/
theorem certificate :
    (∀ (H : Type*) [Group H], Nat.card H = 36 → Nat.card (Sylow 3 H) = 4 →
      (∀ P : Sylow 3 H, Nat.card (P : Subgroup H) = 9 ∧ ((P : Set H) \ {1}).ncard = 8) ∧
      (∀ Q : Sylow 2 H, Nat.card (Q : Subgroup H) = 4 ∧ (Q : Subgroup H).Normal)) ∧
    Nat.card W = 36 ∧ Nat.card (Sylow 3 W) = 4 ∧
    (∀ P : Sylow 3 W, ∀ y : C, ((1, y) : W) ∈ (P : Subgroup W)) ∧
    (∀ P R : Sylow 3 W, P ≠ R →
      Nat.card ((P : Subgroup W) ⊓ (R : Subgroup W) : Subgroup W) = 3) ∧
    ({x : W | ∃ P : Sylow 3 W, x ∈ (P : Subgroup W)} \ {1}).ncard = 26 := by
  refine ⟨fun H _ h h4 => ?_, example_size, example_four, common, shared_three, ?_⟩
  · have : Finite H := Nat.finite_of_card_ne_zero (by omega)
    refine ⟨fun P => ⟨size3 h P, ?_⟩, fun Q => ⟨size2 h Q, normal_two h h4 Q⟩⟩
    rw [Set.ncard_sdiff_singleton_of_mem (show (1 : H) ∈ (P : Set H) from P.one_mem),
      ← Nat.card_coe_set_eq]
    exact congrArg (· - 1) (size3 h P)
  · rw [Set.ncard_sdiff_singleton_of_mem, union_count]
    · exact ⟨default, (default : Sylow 3 W).one_mem⟩

end Arche.Lessons.Astra.ClaimsGrpSylowCounting1.ThirtySix
