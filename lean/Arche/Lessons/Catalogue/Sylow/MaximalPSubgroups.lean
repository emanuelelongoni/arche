import Arche.Lessons.Sylow.ConjugateAndCounted
import Mathlib.Tactic

/-! Sylow subgroups defined by maximality: the four first facts, and the theorem that a maximal
`p`-subgroup has the full order. -/

namespace Arche.Lessons.Catalogue.Sylow.MaximalPSubgroups

open Subgroup MulAction

variable {G : Type*} [Group G] {p n m : ℕ}

/-- A `p`-subgroup: a subgroup whose order is a power of `p`. -/
def PowerOrder (p : ℕ) (H : Subgroup G) : Prop := ∃ k, Nat.card H = p ^ k

/-- A Sylow `p`-subgroup, formulation A of `grp.sylow.sylow-subgroup`: a `p`-subgroup contained in
no larger `p`-subgroup. -/
def IsSylow (p : ℕ) (P : Subgroup G) : Prop :=
  PowerOrder p P ∧ ∀ Q : Subgroup G, PowerOrder p Q → P ≤ Q → Q = P

/-- Fact (a). -/
lemma exists_above [Finite G] (T : Subgroup G) (hT : PowerOrder p T) :
    ∃ P : Subgroup G, IsSylow p P ∧ T ≤ P := by
  -- the finite family of the `p`-subgroups above `T`, and a member of largest order
  obtain ⟨P, ⟨hP, hTP⟩, max⟩ := Set.exists_max_image
    {Q : Subgroup G | PowerOrder p Q ∧ T ≤ Q} (fun Q => Nat.card Q) (Set.toFinite _)
    ⟨T, hT, le_rfl⟩
  exact ⟨P, ⟨hP, fun Q hQ le =>
    (eq_of_le_of_card_ge le (max Q ⟨hQ, hTP.trans le⟩)).symm⟩, hTP⟩

lemma card_image (φ : G ≃* G) (H : Subgroup G) :
    Nat.card (H.map φ.toMonoidHom) = Nat.card H :=
  Nat.card_congr (H.equivMapOfInjective φ.toMonoidHom φ.injective).symm.toEquiv

/-- Fact (b) for an automorphism. -/
lemma image (φ : G ≃* G) {P : Subgroup G} (hP : IsSylow p P) :
    IsSylow p (P.map φ.toMonoidHom) := by
  have back (H : Subgroup G) : (H.map φ.symm.toMonoidHom).map φ.toMonoidHom = H := by
    ext x; simp
  have forth (H : Subgroup G) : (H.map φ.toMonoidHom).map φ.symm.toMonoidHom = H := by
    ext x; simp
  have power (ψ : G ≃* G) {H : Subgroup G} (h : PowerOrder p H) :
      PowerOrder p (H.map ψ.toMonoidHom) := by
    obtain ⟨k, hk⟩ := h
    exact ⟨k, (card_image ψ H).trans hk⟩
  refine ⟨power φ hP.1, fun Q hQ le => ?_⟩
  have h : P ≤ Q.map φ.symm.toMonoidHom := by
    rw [← forth P]; exact map_mono le
  rw [← hP.2 _ (power φ.symm hQ) h, back]

/-- Fact (c). -/
lemma of_card [Finite G] (hp : p.Prime) (hG : Nat.card G = p ^ n * m) (hm : ¬ p ∣ m)
    {S : Subgroup G} (hS : Nat.card S = p ^ n) : IsSylow p S := by
  refine ⟨⟨n, hS⟩, ?_⟩
  rintro Q ⟨k, hk⟩ le
  have d : p ^ k ∣ p ^ n * m := by rw [← hk, ← hG]; exact Q.card_subgroup_dvd_card
  have d' : p ^ k ∣ p ^ n :=
    (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm)).dvd_of_dvd_mul_right d
  refine (eq_of_le_of_card_ge le ?_).symm
  rw [hk, hS]
  exact Nat.le_of_dvd (pow_pos hp.pos n) d'

/-- Fact (d). -/
lemma inside {P H : Subgroup G} (hP : IsSylow p P) (le : P ≤ H) :
    IsSylow p (P.subgroupOf H) := by
  constructor
  · obtain ⟨k, hk⟩ := hP.1
    exact ⟨k, (Nat.card_congr (subgroupOfEquivOfLe le).toEquiv).trans hk⟩
  · rintro Q ⟨k, hk⟩ hPQ
    have hQ : PowerOrder p (Q.map H.subtype) :=
      ⟨k, (Nat.card_congr
        (Q.equivMapOfInjective H.subtype H.subtype_injective).symm.toEquiv).trans hk⟩
    have h : P ≤ Q.map H.subtype := by
      intro x hx
      exact ⟨⟨x, le hx⟩, hPQ (mem_subgroupOf.mpr hx), rfl⟩
    have e := hP.2 _ hQ h
    ext x
    rw [mem_subgroupOf, ← e]
    constructor
    · exact fun hx => ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      rwa [← Subtype.ext hyx]

/-- The four first facts about maximal `p`-subgroups.
Atom: `grp.sylow.first-facts.proof-largest-in-a-finite-family`. -/
theorem first_facts [Finite G] (hp : p.Prime) (hG : Nat.card G = p ^ n * m) (hm : ¬ p ∣ m) :
    -- (a)
    ((∀ T : Subgroup G, PowerOrder p T → ∃ P : Subgroup G, IsSylow p P ∧ T ≤ P) ∧
      1 ≤ Nat.card {P : Subgroup G // IsSylow p P}) ∧
    -- (b)
    ((∀ P : Subgroup G, IsSylow p P → ∀ φ : G ≃* G, IsSylow p (P.map φ.toMonoidHom)) ∧
      (∀ P : Subgroup G, IsSylow p P → ∀ g : G, IsSylow p (P.map (MulAut.conj g).toMonoidHom)) ∧
      ∃ act : MulAction G {P : Subgroup G // IsSylow p P}, ∀ (g : G)
        (P : {P : Subgroup G // IsSylow p P}),
        ((act.smul g P : {P : Subgroup G // IsSylow p P}) : Subgroup G) =
          (P : Subgroup G).map (MulAut.conj g).toMonoidHom) ∧
    -- (c)
    (∀ S : Subgroup G, Nat.card S = p ^ n → IsSylow p S) ∧
    -- (d)
    (∀ P H : Subgroup G, IsSylow p P → P ≤ H → IsSylow p (P.subgroupOf H)) := by
  refine ⟨⟨exists_above, ?_⟩, ⟨fun P hP φ => image φ hP, fun P hP g => image _ hP, ?_⟩,
    fun S hS => of_card hp hG hm hS, fun P H hP le => inside hP le⟩
  · obtain ⟨P, hP, -⟩ := exists_above (p := p) (⊥ : Subgroup G) ⟨0, by simp⟩
    have : Nonempty {P : Subgroup G // IsSylow p P} := ⟨⟨P, hP⟩⟩
    exact Nat.card_pos
  · refine ⟨{ smul := fun g P => ⟨P.1.map (MulAut.conj g).toMonoidHom, image _ P.2⟩
              one_smul := fun P => Subtype.ext ?_
              mul_smul := fun g h P => Subtype.ext ?_ }, fun g P => rfl⟩
    · change P.1.map (MulAut.conj (g * h)).toMonoidHom =
        (P.1.map (MulAut.conj h).toMonoidHom).map (MulAut.conj g).toMonoidHom
      rw [map_map]
      congr 1
      ext x; simp
    · change P.1.map (MulAut.conj (1 : G)).toMonoidHom = P.1
      ext x; simp

/-- Mathlib's bundled Sylow subgroups are the same subgroups. -/
lemma isSylow_iff [Finite G] [Fact p.Prime] (S : Subgroup G) :
    IsSylow p S ↔ ∃ P : Sylow p G, (P : Subgroup G) = S := by
  constructor
  · rintro ⟨h, max⟩
    exact ⟨⟨S, IsPGroup.iff_card.mpr h, fun Q hQ le => (max Q (IsPGroup.iff_card.mp hQ) le).le⟩,
      rfl⟩
  · rintro ⟨P, rfl⟩
    exact ⟨IsPGroup.iff_card.mp P.isPGroup, fun Q hQ le =>
      P.maximal_isPGroup.eq_of_ge (IsPGroup.iff_card.mpr hQ) le⟩

/-- `p` does not divide the index of a maximal `p`-subgroup: the index is the number of conjugates
times the index in the normaliser. -/
lemma index_prime_to_p [Finite G] [hp : Fact p.Prime] (S : Sylow p G) :
    ¬ p ∣ (S : Subgroup G).index := by
  -- the conjugates of `S` are as many as the index of its normaliser
  have count : Nat.card (orbit G S) = (normalizer (S : Set G)).index := by
    rw [← S.stabilizer_eq_normalizer, index_eq_card,
      Nat.card_congr (orbitEquivQuotientStabilizer G S)]
  -- `S` acts on them and fixes only itself
  have fixed : fixedPoints S.toSubgroup (orbit G S) = {⟨S, mem_orbit_self S⟩} := by
    ext R
    have h : R ∈ fixedPoints S.toSubgroup (orbit G S) ↔
        (R : Sylow p G) ∈ fixedPoints S.toSubgroup (Sylow p G) :=
      forall_congr' fun s => Subtype.ext_iff
    rw [h, Subgroup.sylow_mem_fixedPoints_iff, Set.mem_singleton_iff, Subtype.ext_iff]
    constructor
    · intro le
      have := (Arche.Lessons.Sylow.ConjugateAndCounted.normaliser (R : Sylow p G)).1
        S.toSubgroup S.isPGroup le
      exact Sylow.ext (S.maximal_isPGroup.eq_of_ge (R : Sylow p G).isPGroup this)
    · intro e
      rw [e]; exact le_normalizer
  have one : Nat.card (orbit G S) ≡ 1 [MOD p] := by
    have c : Nat.card (fixedPoints S.toSubgroup (orbit G S)) = 1 := by
      rw [fixed]; exact Nat.card_unique
    exact c ▸ S.isPGroup.card_modEq_card_fixedPoints (orbit G S)
  have first : ¬ p ∣ (normalizer (S : Set G)).index := by
    rw [← count]
    intro d
    exact hp.out.one_lt.ne' (Nat.dvd_one.mp ((one.dvd_iff dvd_rfl).mp d))
  have second := (Arche.Lessons.Sylow.ConjugateAndCounted.normaliser S).2.2.1
  rw [← relIndex_mul_index (le_normalizer (H := S.toSubgroup)), hp.out.dvd_mul]
  exact not_or.mpr ⟨second, first⟩

/-- A maximal `p`-subgroup has the full order `p ^ n`, and so the two formulations agree.
Atom: `grp.sylow.maximal-has-full-order.proof-index-factorisation`. -/
theorem full_order [Finite G] (hp : p.Prime) (hG : Nat.card G = p ^ n * m) (hm : ¬ p ∣ m) :
    (∀ S : Subgroup G, IsSylow p S → Nat.card S = p ^ n) ∧
    ∀ S : Subgroup G, IsSylow p S ↔ Nat.card S = p ^ n := by
  have := Fact.mk hp
  have main : ∀ S : Subgroup G, IsSylow p S → Nat.card S = p ^ n := by
    intro S hS
    obtain ⟨P, rfl⟩ := (isSylow_iff S).mp hS
    obtain ⟨k, hk⟩ := hS.1
    have nd := index_prime_to_p P
    -- compare the powers of `p` in `p ^ k * [G : S] = p ^ n * m`
    have e : p ^ k * (P : Subgroup G).index = p ^ n * m := by rw [← hk, card_mul_index, hG]
    have a : p ^ k ∣ p ^ n :=
      (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm)).dvd_of_dvd_mul_right
        (Dvd.intro _ e)
    have b : p ^ n ∣ p ^ k :=
      (Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd hp).mpr nd)).dvd_of_dvd_mul_right
        (Dvd.intro _ e.symm)
    rw [hk, Nat.dvd_antisymm a b]
  exact ⟨main, fun S => ⟨main S, of_card hp hG hm⟩⟩

end Arche.Lessons.Catalogue.Sylow.MaximalPSubgroups
