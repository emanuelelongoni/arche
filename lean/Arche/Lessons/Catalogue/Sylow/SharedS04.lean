import Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared
import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Tactic

/-! Lemmas for groups of order 12, 15, 30 and 60. -/

namespace Arche.Lessons.Catalogue.Sylow.SharedS04

open Subgroup Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared

instance : Fact (Nat.Prime 5) := ⟨by decide⟩

variable {G : Type*} [Group G] [Finite G]

/-- The values that the counting theorem allows, for a given order. -/
lemma values {p : ℕ} [Fact p.Prime] {n : ℕ} (hG : Nat.card G = n) (hn : 0 < n) (q : ℕ → Prop)
    (key : ∀ k ∈ List.range (n + 1), k ∣ n → k % p = 1 → q k) : q (Nat.card (Sylow p G)) := by
  have a := allowed (p := p) (G := G)
  rw [hG] at a
  exact key _ (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hn a.1))) a.1 a.2

/-- A Sylow subgroup is the only subgroup of its order when there is one Sylow subgroup. -/
lemma eqOfCard {p : ℕ} [Fact p.Prime] {k : ℕ} (hc : ∀ P : Sylow p G, Nat.card P = p ^ k)
    (H : Subgroup G) (hH : Nat.card H = p ^ k) : ∃ P : Sylow p G, P.toSubgroup = H := by
  obtain ⟨P, hP⟩ := (IsPGroup.of_card hH).exists_le_sylow
  exact ⟨P, (eq_of_le_of_card_ge hP (by rw [hH]; exact (hc P).le)).symm⟩

/-- Every group of order `15` is cyclic: both Sylow subgroups are normal and meet in the identity. -/
lemma cyclicFifteen (hG : Nat.card G = 15) : IsCyclic G := by
  have n3 : Nat.card (Sylow 3 G) = 1 := values hG (by decide) (· = 1) (by decide)
  have n5 : Nat.card (Sylow 5 G) = 1 := values hG (by decide) (· = 1) (by decide)
  obtain ⟨P⟩ := Sylow.nonempty (p := 3) (G := G)
  obtain ⟨Q⟩ := Sylow.nonempty (p := 5) (G := G)
  have nP := normalOfOne n3 P
  have nQ := normalOfOne n5 Q
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := G) 3 (by rw [hG]; decide)
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := G) 5 (by rw [hG]; decide)
  have aP : a ∈ P.toSubgroup := memOnly n3 P (k := 1) (by simpa using ha)
  have bQ : b ∈ Q.toSubgroup := memOnly n5 Q (k := 1) (by simpa using hb)
  have cop : (Nat.card P).Coprime (Nat.card Q) := by
    rw [sylowCard (p := 3) (n := 1) (m := 5) (by rw [hG]; rfl) (by decide) P,
      sylowCard (p := 5) (n := 1) (m := 3) (by rw [hG]; rfl) (by decide) Q]
    decide
  have c : Commute a b := commute_of_normal_of_disjoint _ _ nP nQ
    (disjoint_of_coprime_natCard cop) a b aP bQ
  apply isCyclic_of_orderOf_eq_card (a * b)
  rw [c.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ha, hb]; decide), ha, hb, hG]

/-- In a cyclic group each subgroup is characteristic, being the only one of its order. -/
lemma characteristicInCyclic [IsCyclic G] (K : Subgroup G) : K.Characteristic := by
  rw [characteristic_iff_comap_eq]
  intro φ
  rw [IsCyclic.subgroup_eq_iff_card_eq]
  exact Nat.card_congr (φ.toEquiv.subtypeEquiv fun _ => Iff.rfl)

/-- The conjugation action of `G` on a set with four elements numbered by `e`. -/
noncomputable def numbered {G X : Type*} [Group G] [MulAction G X] (e : X ≃ Fin 4) :
    G →* Equiv.Perm (Fin 4) :=
  (e.permCongrHom : Equiv.Perm X →* Equiv.Perm (Fin 4)).comp (MulAction.toPermHom G X)

omit [Finite G] in
lemma numbered_apply {X : Type*} [MulAction G X] (e : X ≃ Fin 4) (g : G) (i : Fin 4) :
    numbered e g i = e (g • e.symm i) := rfl

omit [Finite G] in
/-- A faithful action of a group of order `12` on four points has image `A₄`. -/
lemma imageA4 (hG : Nat.card G = 12) (f : G →* Equiv.Perm (Fin 4)) (hf : Function.Injective f) :
    f.range = alternatingGroup (Fin 4) := by
  apply Equiv.Perm.eq_alternatingGroup_of_index_eq_two
  have c : Nat.card f.range = 12 := by
    rw [← hG]; exact (Nat.card_congr (MonoidHom.ofInjective hf).toEquiv).symm
  have m := card_mul_index f.range
  rw [c, Nat.card_perm, Nat.card_fin, show Nat.factorial 4 = 24 from rfl] at m
  omega

/-- `A₄` has one Sylow `2`-subgroup, so a group isomorphic to it has one. -/
lemma oneSylowTwo (e : G ≃* alternatingGroup (Fin 4)) : Nat.card (Sylow 2 G) = 1 := by
  have sub := alternatingGroup.subsingleton_two_sylow (α := Fin 4) (by simp)
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun S T => ?_⟩, Sylow.nonempty⟩
  have h : S.mapSurjective (f := e.toMonoidHom) e.surjective =
    T.mapSurjective (f := e.toMonoidHom) e.surjective := Subsingleton.elim _ _
  exact Sylow.ext (map_injective e.injective (congrArg Sylow.toSubgroup h))

end Arche.Lessons.Catalogue.Sylow.SharedS04
