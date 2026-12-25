import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Tactic

/-!
# Joining the members of a list in pairs

A list without order is a multiset, and a pair is a multiset with two members, perhaps equal. The
file counts the pairings of `2n` different points and says when there is only one pairing. It is
used for the factorisations of a function on the circle.
-/

namespace Arche.Lessons.Next.N1Circle.Pairings

open Multiset

variable {α : Type*}

/-- The ways of joining the members of the list `S` in pairs. Equal members are not told apart,
and neither are equal pairs. -/
def Joinings (S : Multiset α) : Set (Multiset (Multiset α)) :=
  {P | (∀ p ∈ P, card p = 2) ∧ P.sum = S}

theorem mem_sum_iff {s : Multiset (Multiset α)} {a : α} : a ∈ s.sum ↔ ∃ t ∈ s, a ∈ t := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons p P ih => simp [ih]

theorem card_pairing {S : Multiset α} {P} (h : P ∈ Joinings S) : card S = 2 * card P := by
  obtain ⟨h, rfl⟩ := h
  induction P using Multiset.induction_on with
  | empty => simp
  | cons p P ih =>
    rw [sum_cons, card_add, h p (by simp), ih fun q hq => h q (by simp [hq]), card_cons]
    ring

theorem cons_mem {S : Multiset α} {P} (a b : α) (h : P ∈ Joinings S) :
    ({a, b} : Multiset α) ::ₘ P ∈ Joinings (a ::ₘ b ::ₘ S) := by
  obtain ⟨h, rfl⟩ := h
  refine ⟨fun p hp => ?_, by simp⟩
  rcases mem_cons.mp hp with rfl | hp
  · simp
  · exact h p hp

theorem exists_pairing (n : ℕ) : ∀ S : Multiset α, card S = 2 * n → ∃ P, P ∈ Joinings S := by
  induction n with
  | zero => exact fun S h => ⟨0, by simp, (card_eq_zero.mp (by simpa using h)).symm⟩
  | succ n ih =>
    intro S h
    obtain ⟨a, S, rfl⟩ := (card_pos_iff_exists_mem.mp (by omega : 0 < card S)).imp
      fun a ha => exists_cons_of_mem ha
    obtain ⟨b, S, rfl⟩ := (card_pos_iff_exists_mem.mp
      (by simp at h; omega : 0 < card S)).imp fun a ha => exists_cons_of_mem ha
    obtain ⟨P, hP⟩ := ih S (by simp at h; omega)
    exact ⟨_, cons_mem a b hP⟩

theorem pair_inj {a b c : α} (h : ({a, b} : Multiset α) = {a, c}) : b = c := by
  simpa using (cons_inj_right a).mp h

variable [DecidableEq α]

/-- The partner `w` of a member `z`, and a pairing of the other members. -/
theorem partner {z : α} {S : Multiset α} {P} (h : P ∈ Joinings (z ::ₘ S)) :
    ∃ w ∈ S, ∃ Q ∈ Joinings (S.erase w), P = {z, w} ::ₘ Q := by
  obtain ⟨h2, h⟩ := h
  have hz0 : z ∈ P.sum := by rw [h]; simp
  obtain ⟨p, hp, hz⟩ := mem_sum_iff.mp hz0
  obtain ⟨Q, rfl⟩ := exists_cons_of_mem hp
  obtain ⟨w, rfl⟩ : ∃ w, p = {z, w} := by
    obtain ⟨t, ht⟩ := exists_cons_of_mem hz
    have := h2 _ hp
    rw [ht, card_cons] at this
    obtain ⟨w, rfl⟩ := card_eq_one.mp (by omega : card t = 1)
    exact ⟨w, ht⟩
  have h3 : w ::ₘ Q.sum = S := by simpa using h
  exact ⟨w, by simp [← h3], Q, ⟨fun p hp => h2 p (by simp [hp]), by simp [← h3]⟩, rfl⟩

/-- `2n` different points can be joined in pairs in `1 · 3 · 5 ⋯ (2n - 1)` ways: for the partner of
the first point there are `2n - 1` choices, and then `2n - 2` points remain. -/
theorem count_pairings (n : ℕ) : ∀ S : Multiset α, S.Nodup → card S = 2 * n →
    ∃ F : Finset (Multiset (Multiset α)), (F : Set _) = Joinings S ∧
      F.card = ∏ i ∈ Finset.range n, (2 * i + 1) := by
  induction n with
  | zero =>
    intro S _ h
    obtain rfl : S = 0 := by simpa using h
    refine ⟨{0}, ?_, by simp⟩
    ext P
    rw [Finset.coe_singleton, Set.mem_singleton_iff]
    constructor
    · rintro rfl
      exact ⟨by simp, rfl⟩
    · intro h
      simpa using card_pairing h
  | succ n ih =>
    intro S hS h
    obtain ⟨z, S, rfl⟩ := (card_pos_iff_exists_mem.mp (by omega : 0 < card S)).imp
      fun a ha => exists_cons_of_mem ha
    rw [nodup_cons] at hS
    have hc : card S = 2 * n + 1 := by simp at h; omega
    have key : ∀ w ∈ S, ∃ F : Finset (Multiset (Multiset α)), (F : Set _) = Joinings (S.erase w) ∧
        F.card = ∏ i ∈ Finset.range n, (2 * i + 1) := fun w hw =>
      ih _ (hS.2.erase w) (by rw [card_erase_of_mem hw, hc]; rfl)
    choose! F hF hFc using key
    refine ⟨S.toFinset.biUnion fun w => (F w).image (({z, w} : Multiset α) ::ₘ ·), ?_, ?_⟩
    · ext P
      simp only [Finset.coe_biUnion, Finset.coe_image, Set.mem_iUnion, Set.mem_image]
      constructor
      · rintro ⟨w, hw, Q, hQ, rfl⟩
        have hw : w ∈ S := by simpa using hw
        rw [hF w hw] at hQ
        have := cons_mem z w hQ
        rwa [cons_erase hw] at this
      · intro hP
        obtain ⟨w, hw, Q, hQ, rfl⟩ := partner hP
        exact ⟨w, by simpa using hw, Q, by rw [hF w hw]; exact hQ, rfl⟩
    · rw [Finset.card_biUnion]
      · rw [Finset.sum_congr rfl (g := fun _ => ∏ i ∈ Finset.range n, (2 * i + 1))]
        · rw [Finset.sum_const, toFinset_card_of_nodup hS.2, hc, Finset.prod_range_succ,
            smul_eq_mul, mul_comm]
        · intro w hw
          rw [Finset.card_image_of_injective _ (fun _ _ h => (cons_inj_right _).mp h),
            hFc w (by simpa using hw)]
      · -- different partners give different pairings, since `z` occurs only once
        intro w hw v hv hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro P h1 h2
        obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨R, hR, h⟩ := Finset.mem_image.mp h2
        have hw : w ∈ S := by simpa using hw
        have hQ : Q ∈ Joinings (S.erase w) := by rw [← hF w hw]; exact hQ
        have hm : ({z, v} : Multiset α) ∈ Q := by
          have : ({z, v} : Multiset α) ∈ ({z, w} : Multiset α) ::ₘ Q := by rw [← h]; simp
          exact (mem_cons.mp this).resolve_left fun h => hne (pair_inj h).symm
        have hz : z ∈ S.erase w := by
          rw [← hQ.2, mem_sum_iff]
          exact ⟨_, hm, by simp⟩
        exact hS.1 (mem_of_mem_erase hz)

/-! ## When is there only one pairing? -/

omit [DecidableEq α] in
theorem two_pairings {S : Multiset α} {a b c d : α}
    (hP : ({a, b} : Multiset α) ≠ {a, c} ∧ ({a, b} : Multiset α) ≠ {b, d})
    (h : a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0 ≤ S) (hS : Even (card S)) :
    ∃ P ∈ Joinings S, ∃ Q ∈ Joinings S, P ≠ Q := by
  obtain ⟨R, rfl⟩ := Multiset.le_iff_exists_add.mp h
  obtain ⟨n, hn⟩ : ∃ n, card R = 2 * n := by
    obtain ⟨k, hk⟩ := hS
    simp at hk
    exact ⟨k - 2, by omega⟩
  -- join the remaining members in the same way
  obtain ⟨P, hP'⟩ := exists_pairing n R hn
  refine ⟨_, by simpa using cons_mem a b (cons_mem c d hP'),
    ({a, c} : Multiset α) ::ₘ {b, d} ::ₘ P, ?_, ?_⟩
  · have := cons_mem a c (cons_mem b d hP')
    rw [cons_swap c b] at this
    simpa using this
  · intro h
    have h : ({{a, b}, {c, d}} : Multiset (Multiset α)) + P = {{a, c}, {b, d}} + P := by
      simpa using h
    have h1 : ({a, b} : Multiset α) ∈ ({{a, c}, {b, d}} : Multiset (Multiset α)) := by
      rw [← add_right_cancel h]
      simp
    simp only [insert_eq_cons, mem_cons, mem_singleton] at h1
    exact h1.elim hP.1 hP.2

omit [DecidableEq α] in
theorem ne_of_mem {a : α} {s t : Multiset α} (h : a ∈ s) (h' : a ∉ t) : s ≠ t := fun e => h' (e ▸ h)

/-- If at least two members are different from the most frequent one, there are two pairings. -/
theorem not_unique [Nonempty α] {S : Multiset α} (hS : Even (card S))
    (h : ¬ ∃ p, card (S.filter (· ≠ p)) ≤ 1) : ∃ P ∈ Joinings S, ∃ Q ∈ Joinings S, P ≠ Q := by
  push Not at h
  have hne : S.toFinset.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h0
    rw [toFinset_eq_empty] at h0
    subst h0
    have := h (Classical.arbitrary α)
    simp at this
  obtain ⟨p, hp, hmax⟩ := S.toFinset.exists_max_image (fun a => S.count a) hne
  have h2 := h p
  obtain ⟨q, F, hF⟩ := (card_pos_iff_exists_mem.mp (by omega : 0 < card (S.filter (· ≠ p)))).imp
    fun a ha => exists_cons_of_mem ha
  obtain ⟨r, F, rfl⟩ := (card_pos_iff_exists_mem.mp
    (by rw [hF] at h2; simp at h2; omega : 0 < card F)).imp fun a ha => exists_cons_of_mem ha
  have hpS : p ∈ S := by simpa using hp
  have hq : q ∈ S ∧ q ≠ p := by
    have : q ∈ S.filter (· ≠ p) := by rw [hF]; simp
    simpa using this
  have hr : r ∈ S ∧ r ≠ p := by
    have : r ∈ S.filter (· ≠ p) := by rw [hF]; simp
    simpa using this
  have hcp : 1 ≤ S.count p := one_le_count_iff_mem.mpr hpS
  have hcq : 1 ≤ S.count q := one_le_count_iff_mem.mpr hq.1
  have hcr : 1 ≤ S.count r := one_le_count_iff_mem.mpr hr.1
  by_cases hqr : q = r
  · -- `p, p, q, q`
    subst hqr
    have hc2 : 2 ≤ S.count q := by
      have h1 : 2 ≤ (S.filter (· ≠ p)).count q := by rw [hF]; simp
      rwa [count_filter_of_pos (p := (· ≠ p)) hq.2] at h1
    have hc3 := hmax q (by simpa using hq.1)
    have hne' := fun h : ({p, p} : Multiset α) = {p, q} => hq.2 (pair_inj h).symm
    refine two_pairings (a := p) (b := p) (c := q) (d := q) ⟨hne', hne'⟩ ?_ hS
    rw [Multiset.le_iff_count]
    intro x
    simp only [count_cons, count_zero]
    have := hq.2
    split_ifs <;> subst_vars <;> first | omega | contradiction
  · by_cases hp2 : 2 ≤ S.count p
    · -- `p, p, q, r`
      refine two_pairings (a := p) (b := p) (c := q) (d := r)
        ⟨fun h => hq.2 (pair_inj h).symm, fun h => hr.2 (pair_inj h).symm⟩ ?_ hS
      rw [Multiset.le_iff_count]
      intro x
      simp only [count_cons, count_zero]
      have := hq.2
      have := hr.2
      split_ifs <;> subst_vars <;> first | omega | contradiction
    · -- all members are different, and there is a fourth one, `s`
      have hnd : ∀ a, S.count a ≤ 1 := by
        intro a
        by_cases ha : a ∈ S
        · have := hmax a (by simpa using ha); omega
        · simp [count_eq_zero_of_notMem ha]
      have hle : p ::ₘ q ::ₘ r ::ₘ 0 ≤ S := by
        rw [Multiset.le_iff_count]
        intro x
        simp only [count_cons, count_zero]
        have := hq.2
        have := hr.2
        split_ifs <;> subst_vars <;> first | omega | contradiction
      obtain ⟨R, hR⟩ := Multiset.le_iff_exists_add.mp hle
      obtain ⟨s, hs⟩ : ∃ s, s ∈ R := by
        rw [← card_pos_iff_exists_mem]
        rw [hR] at hS
        obtain ⟨k, hk⟩ := hS
        simp at hk
        omega
      have hsS : p ::ₘ q ::ₘ r ::ₘ s ::ₘ 0 ≤ S := by
        obtain ⟨R', rfl⟩ := exists_cons_of_mem hs
        rw [hR, Multiset.le_iff_exists_add]
        exact ⟨R', by
          simp only [cons_add, zero_add]⟩
      have hsp : p ≠ s := by
        rintro rfl
        have h1 := count_le_of_le p hsS
        have h2 := hnd p
        simp [count_cons] at h1
        omega
      refine two_pairings (a := p) (b := q) (c := r) (d := s)
        ⟨fun h => hqr (pair_inj h), ?_⟩ hsS hS
      exact ne_of_mem (a := p) (by simp) (by simp [hq.2.symm, hsp])

omit [DecidableEq α] in
theorem unique_of_replicate {p : α} {n : ℕ} {P} (h : P ∈ Joinings (replicate n p)) :
    P = replicate (n / 2) {p, p} := by
  have hc := card_pairing h
  rw [card_replicate] at hc
  rw [eq_replicate]
  refine ⟨by omega, fun e he => ?_⟩
  have h1 : e = replicate 2 p := by
    rw [eq_replicate]
    refine ⟨h.1 e he, fun x hx => ?_⟩
    have : x ∈ replicate n p := by
      rw [← h.2, mem_sum_iff]
      exact ⟨e, he, hx⟩
    exact eq_of_mem_replicate this
  rw [h1]
  rfl

/-- If all members except at most one are equal to `p`, there is only one pairing. -/
theorem unique_pairing {S : Multiset α} {p : α} (h : card (S.filter (· ≠ p)) ≤ 1)
    {P Q} (hP : P ∈ Joinings S) (hQ : Q ∈ Joinings S) : P = Q := by
  have hS : S = S.filter (· ≠ p) + replicate (S.count p) p := by
    conv_lhs => rw [← filter_add_not (· ≠ p) S]
    simp [filter_eq']
  generalize S.count p = n at hS
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h | h
  · rw [card_eq_zero.mp h, zero_add] at hS
    subst hS
    rw [unique_of_replicate hP, unique_of_replicate hQ]
  · obtain ⟨q, hq⟩ := card_eq_one.mp h
    rw [hq, singleton_add] at hS
    subst hS
    obtain ⟨w, hw, P, hP', rfl⟩ := partner hP
    obtain ⟨v, hv, Q, hQ', rfl⟩ := partner hQ
    obtain rfl := eq_of_mem_replicate hw
    obtain rfl := eq_of_mem_replicate hv
    rw [show (replicate n v).erase v = replicate (n - 1) v by
      cases n <;> simp [replicate_succ]] at hP' hQ'
    rw [unique_of_replicate hP', unique_of_replicate hQ']

theorem unique_iff [Nonempty α] {S : Multiset α} (hS : Even (card S)) :
    (∃! P, P ∈ Joinings S) ↔ ∃ p, card (S.filter (· ≠ p)) ≤ 1 := by
  constructor
  · rintro ⟨P, -, h⟩
    by_contra h1
    obtain ⟨P₁, h2, P₂, h3, h4⟩ := not_unique hS h1
    exact h4 ((h P₁ h2).trans (h P₂ h3).symm)
  · rintro ⟨p, hp⟩
    obtain ⟨n, hn⟩ := hS
    obtain ⟨P, hP⟩ := exists_pairing n S (by omega)
    exact ⟨P, hP, fun Q hQ => unique_pairing hp hQ hP⟩

end Arche.Lessons.Next.N1Circle.Pairings
