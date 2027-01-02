import Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Tactic

/-! # `A₅` is simple, because it has more than one subgroup of order `5`

General lemmas on Sylow counts come from the module shared by the readings on simple orders. -/

namespace Arche.Lessons.Catalogue.Sylow.AlternatingFiveBySylow

open Subgroup
open scoped Cycle
open Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared
  (allowed sylowCard normalOfOne memOnly elementsOfOrder)

instance : Fact (Nat.Prime 5) := ⟨by decide⟩

variable {G : Type*} [Group G] [Finite G]

/-- A normal subgroup of order divisible by `p` contains every element of order `p`, when the Sylow
`p`-subgroups have order `p`. So its order is at least `n_p (p - 1) + 1`. -/
lemma contains {p : ℕ} [Fact p.Prime] (hc : ∀ P : Sylow p G, Nat.card P = p) (N : Subgroup G)
    [N.Normal] (d : p ∣ Nat.card N) :
    (∀ x : G, orderOf x = p → x ∈ N) ∧ Nat.card (Sylow p G) * (p - 1) + 1 ≤ Nat.card N := by
  have hp : p.Prime := Fact.out
  have all : ∀ x : G, orderOf x = p → x ∈ N := by
    obtain ⟨⟨n, hn⟩, ho⟩ := exists_prime_orderOf_dvd_card' (G := N) p d
    have ho' : orderOf n = p := by rw [← ho, ← Subgroup.orderOf_coe]
    have some (y : G) (hy : orderOf y = p) : ∃ P : Sylow p G, zpowers y = P := by
      obtain ⟨P, hP⟩ := (IsPGroup.of_card (p := p) (n := 1) (G := zpowers y)
        (by rw [Nat.card_zpowers, hy, pow_one])).exists_le_sylow
      exact ⟨P, eq_of_le_of_card_ge hP (by rw [Nat.card_zpowers, hy]; exact (hc P).le)⟩
    intro x hx
    obtain ⟨P, hP⟩ := some n ho'
    obtain ⟨Q, hQ⟩ := some x hx
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G P Q
    have h : x ∈ (g • P : Sylow p G) := by
      change x ∈ ((g • P : Sylow p G) : Subgroup G)
      rw [← hQ]; exact mem_zpowers x
    obtain ⟨y, hy, rfl⟩ := h
    have hyN : y ∈ N := by
      have : y ∈ zpowers n := by rw [hP]; exact hy
      exact (zpowers_le.mpr hn) this
    exact ‹N.Normal›.conj_mem y hyN g
  refine ⟨all, ?_⟩
  rw [← elementsOfOrder hc]
  have one : (1 : G) ∉ {g : G | orderOf g = p} := fun h => hp.one_lt.ne (by
    rwa [Set.mem_ofPred_eq, orderOf_one] at h)
  rw [← Set.ncard_insert_of_notMem one (Set.toFinite _)]
  change _ ≤ Nat.card (N : Set G)
  rw [Nat.card_coe_set_eq]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro x (rfl | hx)
  · exact N.one_mem
  · exact all x hx

lemma card5 {m : ℕ} (hG : Nat.card G = 5 * m) (hm : ¬ 5 ∣ m) (P : Sylow 5 G) :
    Nat.card P = 5 := by
  simpa using sylowCard (p := 5) (n := 1) (m := m) (by rw [hG]; rfl) hm P

/-- Orders `10`, `15` and `20` leave room for one subgroup of order `5` only. -/
lemma one_small (hG : Nat.card G = 10 ∨ Nat.card G = 15 ∨ Nat.card G = 20) :
    Nat.card (Sylow 5 G) = 1 := by
  obtain ⟨a, b⟩ := allowed (p := 5) (G := G)
  have k1 : ∀ k ∈ List.range 21, k ∣ 10 → k % 5 = 1 → k = 1 := by decide
  have k2 : ∀ k ∈ List.range 21, k ∣ 15 → k % 5 = 1 → k = 1 := by decide
  have k3 : ∀ k ∈ List.range 21, k ∣ 20 → k % 5 = 1 → k = 1 := by decide
  rcases hG with h | h | h <;> rw [h] at a <;> have := Nat.le_of_dvd (by decide) a
  · exact k1 _ (List.mem_range.mpr (by omega)) a b
  · exact k2 _ (List.mem_range.mpr (by omega)) a b
  · exact k3 _ (List.mem_range.mpr (by omega)) a b

/-- The preimage of a normal subgroup of order `5` of `G / N` is normal of order `5 |N|`. -/
lemma pull {m : ℕ} (N : Subgroup G) [N.Normal] (hQ : Nat.card (G ⧸ N) = 5 * m) (hm : ¬ 5 ∣ m)
    (one : Nat.card (Sylow 5 (G ⧸ N)) = 1) :
    ∃ L : Subgroup G, L.Normal ∧ Nat.card L = 5 * Nat.card N := by
  obtain ⟨P⟩ := Sylow.nonempty (p := 5) (G := G ⧸ N)
  have nP := normalOfOne one P
  refine ⟨(P : Subgroup (G ⧸ N)).comap (QuotientGroup.mk' N), inferInstance, ?_⟩
  have a := (P : Subgroup (G ⧸ N)).card_mul_index
  have b := ((P : Subgroup (G ⧸ N)).comap (QuotientGroup.mk' N)).card_mul_index
  rw [index_comap_of_surjective _ (QuotientGroup.mk'_surjective N),
    N.card_eq_card_quotient_mul_card_subgroup, ← a, card5 hQ hm P, mul_right_comm] at b
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero index_ne_zero_of_finite) b

/-- A group of order `30` has one subgroup of order `5`. -/
lemma one_thirty (hG : Nat.card G = 30) : Nat.card (Sylow 5 G) = 1 := by
  have c5 : ∀ P : Sylow 5 G, Nat.card P = 5 := card5 (m := 6) (by rw [hG]) (by decide)
  have c3 : ∀ P : Sylow 3 G, Nat.card P = 3 := fun P => by
    simpa using sylowCard (p := 3) (n := 1) (m := 10) (by rw [hG]; rfl) (by decide) P
  obtain ⟨a5, b5⟩ := allowed (p := 5) (G := G)
  obtain ⟨a3, b3⟩ := allowed (p := 3) (G := G)
  rw [hG] at a5 a3
  have l5 := Nat.le_of_dvd (by decide) a5
  have l3 := Nat.le_of_dvd (by decide) a3
  have k5 : ∀ k ∈ List.range 31, k ∣ 30 → k % 5 = 1 → k = 1 ∨ k = 6 := by decide
  have k3 : ∀ k ∈ List.range 31, k ∣ 30 → k % 3 = 1 → k = 1 ∨ k = 10 := by decide
  refine (k5 _ (List.mem_range.mpr (by omega)) a5 b5).resolve_right fun six => ?_
  rcases k3 _ (List.mem_range.mpr (by omega)) a3 b3 with h | h
  · -- a normal subgroup of order `3` gives one of order `15`, too small for `24` elements
    obtain ⟨T⟩ := Sylow.nonempty (p := 3) (G := G)
    have nT := normalOfOne h T
    have cQ : Nat.card (G ⧸ (T : Subgroup G)) = 5 * 2 := by
      have := (T : Subgroup G).card_eq_card_quotient_mul_card_subgroup
      rw [hG, c3 T] at this
      omega
    obtain ⟨L, nL, cL⟩ := pull (T : Subgroup G) cQ (by decide) (one_small (Or.inl cQ))
    rw [c3 T] at cL
    have := (contains c5 L (by rw [cL]; decide)).2
    omega
  · -- otherwise there are `24` elements of order `5` and `20` of order `3`
    have e5 := elementsOfOrder c5
    have e3 := elementsOfOrder c3
    have dis : Disjoint {g : G | orderOf g = 5} {g : G | orderOf g = 3} := by
      rw [Set.disjoint_left]
      intro x hx hy
      have : (5 : ℕ) = 3 := (show orderOf x = 5 from hx).symm.trans hy
      omega
    have u := Set.ncard_union_eq dis (Set.toFinite _) (Set.toFinite _)
    have le := Set.ncard_le_card ({g : G | orderOf g = 5} ∪ {g : G | orderOf g = 3})
    rw [hG] at le
    omega

/-- A group of order `12` has a normal Sylow `2`-subgroup or a normal Sylow `3`-subgroup, the only
one for its prime. -/
lemma one_twelve (hG : Nat.card G = 12) :
    Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 2 G) = 1 := by
  have c3 : ∀ P : Sylow 3 G, Nat.card P = 3 := fun P => by
    simpa using sylowCard (p := 3) (n := 1) (m := 4) (by rw [hG]; rfl) (by decide) P
  have c2 : ∀ P : Sylow 2 G, Nat.card P = 4 := fun P => by
    simpa using sylowCard (p := 2) (n := 2) (m := 3) (by rw [hG]; rfl) (by decide) P
  obtain ⟨a3, b3⟩ := allowed (p := 3) (G := G)
  rw [hG] at a3
  have l3 := Nat.le_of_dvd (by decide) a3
  have k3 : ∀ k ∈ List.range 13, k ∣ 12 → k % 3 = 1 → k = 1 ∨ k = 4 := by decide
  refine (k3 _ (List.mem_range.mpr (by omega)) a3 b3).imp_right fun four => ?_
  -- eight elements of order `3` leave four, which fill the only Sylow `2`-subgroup
  have e3 := elementsOfOrder c3
  have rest : ({g : G | orderOf g = 3}ᶜ).ncard = 4 := by
    have := Set.ncard_add_ncard_compl {g : G | orderOf g = 3}
    rw [hG] at this
    omega
  have fill (P : Sylow 2 G) : (P : Set G) = {g : G | orderOf g = 3}ᶜ := by
    refine Set.eq_of_subset_of_ncard_le (fun x hx h3 => ?_) ?_ (Set.toFinite _)
    · have d : orderOf x ∣ 4 := c2 P ▸ orderOf_dvd_natCard (P : Subgroup G) hx
      rw [show orderOf x = 3 from h3] at d
      exact absurd d (by decide)
    · rw [rest]
      exact (c2 P).ge
  have : Subsingleton (Sylow 2 G) :=
    ⟨fun P Q => SetLike.coe_injective ((fill P).trans (fill Q).symm)⟩
  exact Nat.card_unique

/-- A group of order `60` with more than one Sylow `5`-subgroup has six of them and is simple. -/
theorem several (hG : Nat.card G = 60) (many : Nat.card (Sylow 5 G) ≠ 1) :
    Nat.card (Sylow 5 G) = 6 ∧ IsSimpleGroup G := by
  have c5 : ∀ P : Sylow 5 G, Nat.card P = 5 := card5 (m := 12) (by rw [hG]) (by decide)
  have six : Nat.card (Sylow 5 G) = 6 := by
    obtain ⟨a, b⟩ := allowed (p := 5) (G := G)
    rw [hG] at a
    have := Nat.le_of_dvd (by decide) a
    have k : ∀ k ∈ List.range 61, k ∣ 60 → k % 5 = 1 → k = 1 ∨ k = 6 := by decide
    exact (k _ (List.mem_range.mpr (by omega)) a b).resolve_left many
  refine ⟨six, ?_⟩
  have quotient (N : Subgroup G) : Nat.card (G ⧸ N) * Nat.card N = 60 := by
    rw [← N.card_eq_card_quotient_mul_card_subgroup, hG]
  -- Step 1: the order of a proper normal subgroup is not divisible by `5`
  have step1 (N : Subgroup G) (nN : N.Normal) (ne : Nat.card N ≠ 60) : ¬ 5 ∣ Nat.card N := by
    intro d
    obtain ⟨all, big⟩ := contains c5 N d
    rw [six] at big
    have dvd : Nat.card N ∣ 60 := ⟨_, by rw [mul_comm]; exact (quotient N).symm⟩
    have le := Nat.le_of_dvd (by decide) dvd
    have thirty : Nat.card N = 30 := by
      have k : ∀ k ∈ List.range 61, k ∣ 60 → 5 ∣ k → 25 ≤ k → k ≠ 60 → k = 30 := by decide
      exact k _ (List.mem_range.mpr (by omega)) dvd d (by omega) ne
    -- `N` would have `24` elements of order `5`, but it has one subgroup of order `5`
    have few := elementsOfOrder (G := N) (card5 (m := 6) (by rw [thirty]) (by decide))
    rw [one_thirty thirty] at few
    have e := elementsOfOrder c5
    rw [six] at e
    have img : {g : G | orderOf g = 5} = N.subtype '' {g : N | orderOf g = 5} := by
      ext x
      constructor
      · intro hx
        exact ⟨⟨x, all x hx⟩, by
          change orderOf (⟨x, all x hx⟩ : N) = 5
          rw [← Subgroup.orderOf_coe]; exact hx, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        change orderOf (y : G) = 5
        rw [Subgroup.orderOf_coe]; exact hy
    rw [img, Set.ncard_image_of_injective _ N.subtype_injective] at e
    omega
  -- Step 3: no normal subgroup of order `2`, `3`, `4` or `6`
  have step3 (N : Subgroup G) (nN : N.Normal)
      (h : Nat.card N = 2 ∨ Nat.card N = 3 ∨ Nat.card N = 4 ∨ Nat.card N = 6) : False := by
    have q := quotient N
    obtain ⟨L, nL, cL⟩ : ∃ L : Subgroup G, L.Normal ∧ Nat.card L = 5 * Nat.card N := by
      rcases h with h | h | h | h <;> rw [h] at q
      · have c : Nat.card (G ⧸ N) = 30 := by omega
        exact pull (m := 6) N c (by decide) (one_thirty c)
      · have c : Nat.card (G ⧸ N) = 20 := by omega
        exact pull (m := 4) N c (by decide) (one_small (by omega))
      · have c : Nat.card (G ⧸ N) = 15 := by omega
        exact pull (m := 3) N c (by decide) (one_small (by omega))
      · have c : Nat.card (G ⧸ N) = 10 := by omega
        exact pull (m := 2) N c (by decide) (one_small (by omega))
    exact step1 L nL (by omega) ⟨_, cL⟩
  -- Step 2: no normal subgroup of order `12`
  have step2 (N : Subgroup G) (nN : N.Normal) (h : Nat.card N = 12) : False := by
    have move {p : ℕ} [Fact p.Prime] (one : Nat.card (Sylow p N) = 1) (P : Sylow p N) :
        ((P : Subgroup N).map N.subtype).Normal := by
      have := (Nat.card_eq_one_iff_unique.mp one).1
      have : (P : Subgroup N).Characteristic := P.characteristic_of_subsingleton
      infer_instance
    rcases one_twelve h with one | one
    · obtain ⟨P⟩ := Sylow.nonempty (p := 3) (G := N)
      refine step3 _ (move one P) (Or.inr (Or.inl ?_))
      rw [card_map_of_injective N.subtype_injective]
      simpa using sylowCard (p := 3) (n := 1) (m := 4) (by rw [h]; rfl) (by decide) P
    · obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := N)
      refine step3 _ (move one P) (Or.inr (Or.inr (Or.inl ?_)))
      rw [card_map_of_injective N.subtype_injective]
      simpa using sylowCard (p := 2) (n := 2) (m := 3) (by rw [h]; rfl) (by decide) P
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨fun N nN => ?_⟩
  have dvd : Nat.card N ∣ 60 := ⟨_, by rw [mul_comm]; exact (quotient N).symm⟩
  have le := Nat.le_of_dvd (by decide) dvd
  have k : ∀ k ∈ List.range 61, k ∣ 60 →
      k = 1 ∨ k = 60 ∨ 5 ∣ k ∨ k = 12 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 6 := by decide
  by_cases whole : Nat.card N = 60
  · exact Or.inr (N.eq_top_of_card_eq (whole.trans hG.symm))
  rcases k _ (List.mem_range.mpr (by omega)) dvd with h | h | h | h | h
  · exact Or.inl (card_eq_one.mp h)
  · exact absurd h whole
  · exact absurd h (step1 N nN whole)
  · exact (step2 N nN h).elim
  · exact (step3 N nN h).elim

/-- The alternating group of degree `5`. -/
abbrev A₅ : Subgroup (Equiv.Perm (Fin 5)) := alternatingGroup (Fin 5)

/-- The cycle `(1 2 3 4 5)`, on the points `0, …, 4`. -/
def c₁ : A₅ := ⟨c[0, 1, 2, 3, 4], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

/-- The cycle `(1 2 3 5 4)`, on the points `0, …, 4`. -/
def c₂ : A₅ := ⟨c[0, 1, 2, 4, 3], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

lemma order_c₁ : orderOf c₁ = 5 := orderOf_eq_prime (by decide) (by decide)
lemma order_c₂ : orderOf c₂ = 5 := orderOf_eq_prime (by decide) (by decide)

/-- The first cyclic subgroup does not contain the second cycle. -/
lemma different : c₂ ∉ zpowers c₁ := by
  rw [mem_zpowers_iff_mem_range_orderOf, order_c₁]
  decide

/-- `A₅` has order `60` and more than one Sylow `5`-subgroup (in fact six), and it is simple: it is
not trivial and its only normal subgroups are the trivial one and the whole group.
Atom: `grp.permutations.a5-simple.proof-six-sylow-5-subgroups`. -/
theorem certificate :
    Nat.card A₅ = 60 ∧ Nat.card (Sylow 5 A₅) = 6 ∧
    (∀ N : Subgroup A₅, N.Normal ↔ N = ⊥ ∨ N = ⊤) ∧ IsSimpleGroup A₅ := by
  have card : Nat.card A₅ = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
  have many : Nat.card (Sylow 5 A₅) ≠ 1 := by
    intro one
    obtain ⟨P⟩ := Sylow.nonempty (p := 5) (G := A₅)
    have h1 : c₁ ∈ P := memOnly one P (k := 1) (by rw [order_c₁, pow_one])
    have h2 : c₂ ∈ P := memOnly one P (k := 1) (by rw [order_c₂, pow_one])
    have e : zpowers c₁ = P := eq_of_le_of_card_ge (zpowers_le.mpr h1) (by
      rw [Nat.card_zpowers, order_c₁]
      exact (card5 (m := 12) (by rw [card]) (by decide) P).le)
    exact different (e ▸ h2)
  obtain ⟨six, simple⟩ := several card many
  refine ⟨card, six, fun N => ⟨fun h => h.eq_bot_or_eq_top, ?_⟩, simple⟩
  rintro (rfl | rfl) <;> infer_instance

end Arche.Lessons.Catalogue.Sylow.AlternatingFiveBySylow
