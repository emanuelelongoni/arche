import Arche.Lessons.Solvable.HallInduction
import Arche.Lessons.Solvable.HallFromComplements

/-! Simultaneous conjugacy of complement families, part (c) of the Sylow systems proof. -/

namespace Arche.Lessons.Astra.SolvableHallTheorems1.Conjugacy

open Subgroup Arche.Lessons.Solvable
open ClimbAChiefSeries HallInduction HallFromComplements

variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
private lemma fixes {H : Subgroup G} {u : G} (hu : u ∈ H) : conj u H = H :=
  mem_normalizer_iff_map_conj_eq.mp (le_normalizer hu)

/-- Once the images agree, Schur–Zassenhaus inside the common preimage gives a
conjugator. Its component in the normal subgroup suffices. -/
private lemma adjust {N : Subgroup G} [N.Normal] [IsMulCommutative N] {p : ℕ}
    (hp : p.Prime) (hn : IsPGroup p N) {A B : Subgroup G}
    (ha : IsComplementAt p A) (hb : IsComplementAt p B) (e : A ⊔ N = B ⊔ N) :
    ∃ u ∈ N, conj u A = B := by
  let L := A ⊔ N
  have h1 : A ≤ L := le_sup_left
  have h2 : B ≤ L := le_sup_left.trans e.ge
  have : IsMulCommutative (N.subgroupOf L) :=
    ⟨⟨fun a b => Subtype.ext (Subtype.ext (congrArg (Subtype.val : N → G)
      (mul_comm' (⟨a, a.2⟩ : N) ⟨b, b.2⟩)))⟩⟩
  have good : Good {p}ᶜ L := by
    refine layer hp (N.subgroupOf L) (hn.comap_of_injective _ (subtype_injective _)) ?_
    intro q h hd
    change q ∣ N.relIndex (A ⊔ N) at hd
    rw [relIndex_sup_right] at hd
    exact ha.1 q h (hd.trans (N.subgroupOf A).index_dvd_card)
  obtain ⟨l, hl⟩ := good.2 _ _ (HallInduction.IsHall.subgroupOf ha h1)
    (HallInduction.IsHall.subgroupOf hb h2)
  have eq : conj (l : G) A = B := by
    have h := congrArg (Subgroup.map L.subtype) hl
    rw [subgroupOf_map_subtype, inf_eq_left.mpr h2] at h
    refine Eq.trans ?_ h
    have h3 : A = (A.subgroupOf L).map L.subtype := by
      rw [subgroupOf_map_subtype, inf_eq_left.mpr h1]
    refine (congrArg (conj (l : G)) h3).trans ?_
    rw [conj, conj, Subgroup.map_map, Subgroup.map_map]
    rfl
  have hl' : (l : G) ∈ N ⊔ A := by rw [sup_comm]; exact l.2
  obtain ⟨u, hu, a, ha', he⟩ := mem_sup_of_normal_left.mp hl'
  rw [← he, ← conj_conj, fixes ha'] at eq
  exact ⟨u, hu, eq⟩

/-- Keep the same indexing set throughout the induction, even if some primes
cease to divide the order after quotienting. -/
private theorem simultaneous (P : Finset ℕ) (G : Type*) [Group G] [Finite G]
    [Group.IsSolvable G] (H K : ℕ → Subgroup G)
    (hH : ∀ q ∈ P, IsComplementAt q (H q)) (hK : ∀ q ∈ P, IsComplementAt q (K q)) :
    ∃ g : G, ∀ q ∈ P, conj g (H q) = K q := by
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  subst hn
  rcases subsingleton_or_nontrivial G with hG | hG
  · exact ⟨1, fun _ _ => Subsingleton.elim _ _⟩
  obtain ⟨N, -, nor, hne, hmin⟩ := Arche.Lessons.Nilpotent.FittingSolvable.minimalNormalBelow
    (⊤ : Subgroup G) inferInstance top_ne_bot
  obtain ⟨ab, p, a, hp, hc, -⟩ :=
    Arche.Lessons.Nilpotent.FittingSolvable.minimalNormalOfSolvable N nor hne hmin
  have hn : IsPGroup p N := IsPGroup.of_card hc
  have lt : Nat.card (G ⧸ N) < Nat.card G := by
    rw [← N.card_mul_index]
    exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero FiniteIndex.index_ne_zero)
      (N.one_lt_card_iff_ne_bot.mpr hne)
  have hs := QuotientGroup.mk'_surjective N
  obtain ⟨g₀, hg₀⟩ := ih _ lt (G ⧸ N) (fun q => (H q).map (QuotientGroup.mk' N))
    (fun q => (K q).map (QuotientGroup.mk' N))
    (fun q h => IsHall.image (hH q h) _ hs) (fun q h => IsHall.image (hK q h) _ hs) rfl
  obtain ⟨g, rfl⟩ := hs g₀
  have ha (q) (hq : q ∈ P) : IsComplementAt q (conj g (H q)) :=
    IsHall.of_card_eq (hH q hq) (card_conj g _)
  have eq (q) (hq : q ∈ P) : conj g (H q) ⊔ N = K q ⊔ N := by
    have he : (conj g (H q)).map (QuotientGroup.mk' N) = (K q).map (QuotientGroup.mk' N) := by
      rw [← hg₀ q hq, conj, conj, Subgroup.map_map, Subgroup.map_map]
      congr 1
    have := congrArg (Subgroup.comap (QuotientGroup.mk' N)) he
    rwa [comap_map_eq, comap_map_eq, QuotientGroup.ker_mk'] at this
  have corr : ∃ u ∈ N, p ∈ P → conj u (conj g (H p)) = K p := by
    by_cases h : p ∈ P
    · obtain ⟨u, hu, he⟩ := adjust hp hn (ha p h) (hK p h) (eq p h)
      exact ⟨u, hu, fun _ => he⟩
    · exact ⟨1, N.one_mem, fun h' => (h h').elim⟩
  obtain ⟨u, hu, he⟩ := corr
  refine ⟨u * g, fun q hq => ?_⟩
  rw [← conj_conj]
  by_cases e : q = p
  · subst q; exact he hq
  have small : ∀ r, Nat.Prime r → r ∣ Nat.card N → r ∈ ({q}ᶜ : Set ℕ) :=
    fun r hr hd h => e ((show r = q from h).symm.trans (prime_of_dvd hp hn hr hd))
  have h1 := le_of_isHall small (ha q hq)
  have h2 := le_of_isHall small (hK q hq)
  rw [fixes (h1 hu)]
  simpa only [sup_eq_left.mpr h1, sup_eq_left.mpr h2] using eq q hq

theorem conjugacy (G : Type*) [Group G] [Finite G] [Group.IsSolvable G]
    (H K : ℕ → Subgroup G)
    (hH : ∀ p ∈ (Nat.card G).primeFactors, IsComplementAt p (H p))
    (hK : ∀ p ∈ (Nat.card G).primeFactors, IsComplementAt p (K p)) :
    ∃ g : G, ∀ p ∈ (Nat.card G).primeFactors,
      (H p).map (MulAut.conj g).toMonoidHom = K p :=
  simultaneous _ G H K hH hK

end Arche.Lessons.Astra.SolvableHallTheorems1.Conjugacy
