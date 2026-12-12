import Mathlib

namespace Arche.Lessons.Permutations.TransitiveThreeCycles

open Equiv Equiv.Perm Subgroup

variable {α : Type*} [DecidableEq α] {H : Subgroup (Perm α)} {a b x y z : α}

/-- Source: grp.permutations.transitive-group-generated-by-3-cycles.proof-grow-a-full-set.
For distinct anchors a,b this is the largest full set containing them.
Repeated endpoints give the identity, so only b needs a separate exception. -/
private def region (H : Subgroup (Perm α)) (a b : α) : Set α :=
  {x | x ≠ b → swap a b * swap b x ∈ H}

/-- Source: grp.permutations.transitive-group-generated-by-3-cycles.proof-grow-a-full-set. -/
private theorem left_mem : a ∈ region H a b := by
  intro _
  rw [swap_comm b a, swap_mul_self]
  exact H.one_mem

/-- Source: grp.permutations.transitive-group-generated-by-3-cycles.proof-grow-a-full-set. -/
private theorem right_mem : b ∈ region H a b := fun h => (h rfl).elim

/-- Source: grp.permutations.transitive-group-generated-by-3-cycles.proof-grow-a-full-set.
Exchanging the anchors reverses the orientation of a triple. -/
private theorem flip_mem (hx : x ∈ region H a b) : x ∈ region H b a := by
  intro hxa
  by_cases hxb : x = b
  · subst x
    exact left_mem hxa
  have he : swap b a * swap a x = (swap a b * swap b x)⁻¹ := by
    rw [mul_inv_rev, swap_inv, swap_inv, swap_comm b a, mul_swap_eq_swap_mul,
      swap_apply_left, swap_apply_of_ne_of_ne hxa hxb]
  rw [he]
  exact H.inv_mem (hx hxb)

/-- Source: grp.permutations.transitive-group-generated-by-3-cycles.proof-grow-a-full-set.
Cancel the common swap to change the first anchor. -/
private theorem change_first (hx : x ∈ region H a b) (hxb : x ≠ b) :
    region H a b ⊆ region H x b := by
  intro y hy hyb
  have h := H.mul_mem (H.inv_mem (hx hxb)) (hy hyb)
  rw [mul_inv_rev, swap_inv, swap_inv, mul_assoc, swap_mul_self_mul, swap_comm b x] at h
  exact h

/-- Source: grp.permutations.transitive-group-generated-by-3-cycles.proof-grow-a-full-set.
This proves the fixed-pair generation step directly, without renumbering.
Any two distinct points of the region can serve as anchors. -/
private theorem reanchor (hx : x ∈ region H a b) (hy : y ∈ region H a b)
    (hxy : x ≠ y) : region H a b ⊆ region H x y := by
  by_cases hxb : x = b
  · subst x
    exact fun _ hz => flip_mem (change_first hy hxy.symm hz)
  have sub := change_first hx hxb
  exact fun _ hz => flip_mem (change_first (flip_mem (sub hy)) hxy.symm (flip_mem (sub hz)))

/-- Source: grp.permutations.transitive-group-generated-by-3-cycles.proof-grow-a-full-set.
Step 2. A triple on two internal points cannot take us outside this region. -/
private theorem absorb (hab : a ≠ b) (hx : x ∈ region H a b) (hy : y ∈ region H a b)
    (hxy : x ≠ y) (hz : z ∈ region H x y) : z ∈ region H a b := by
  have sub := reanchor hx hy hxy
  exact reanchor (sub left_mem) (sub right_mem) hab hz

variable [Fintype α]

/-- Source: grp.permutations.transitive-group-generated-by-3-cycles.proof-grow-a-full-set.
Step 3. Instead of multiplying two exterior cycles, conjugate an internal
cycle by the crossing generator. It fixes both other internal points. -/
private theorem preserve (hab : a ≠ b) {c : α} (hc : c ∈ region H a b)
    (hca : c ≠ a) (hcb : c ≠ b) {t : Perm α} (ht : t.IsThreeCycle) (hm : t ∈ H)
    (hx : x ∈ region H a b) : t x ∈ region H a b := by
  by_contra hout
  have htx : t x ≠ x := fun e => hout (e.symm ▸ hx)
  let y := t⁻¹ x
  have ty : t y = x := by simp [y]
  have hyx : y ≠ x := fun e => htx (e ▸ ty : t x = x)
  have hy : y ∈ t.support := mem_support.mpr (by rw [ty]; exact hyx.symm)
  by_cases hin : y ∈ region H a b
  · -- Two points inside: t = (y x (t x)).
    apply hout
    apply absorb hab hin hx hyx
    intro _
    have eq := ht.eq_swap_mul_swap_iff_mem_support.mpr hy
    rw [ty] at eq
    exact eq ▸ hm
  have fixpoint : ∀ p ∈ region H a b, p ≠ x → t p = p := by
    intro p hp hpx
    by_contra h
    have hs := mem_support.mpr h
    rw [ht.support_eq_iff_mem_support.mpr hy, ty] at hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with e | e | e
    · exact hin (e ▸ hp)
    · exact hpx e
    · exact hout (e ▸ hp)
  obtain ⟨p, q, hp, hq, hpq, hpx, hqx⟩ :
      ∃ p q, p ∈ region H a b ∧ q ∈ region H a b ∧ p ≠ q ∧ p ≠ x ∧ q ≠ x := by
    by_cases ha : a = x
    · exact ⟨b, c, right_mem, hc, hcb.symm, ha ▸ hab.symm, ha ▸ hca⟩
    by_cases hb : b = x
    · exact ⟨a, c, left_mem, hc, hca.symm, ha, hb ▸ hcb⟩
    exact ⟨a, b, left_mem, right_mem, hab, ha, hb⟩
  apply hout
  apply absorb hab hp hq hpq
  intro _
  have h := H.mul_mem (H.mul_mem hm (reanchor hp hq hpq hx hqx.symm)) (H.inv_mem hm)
  rw [← mul_assoc, mul_swap_eq_swap_mul t p q, mul_assoc _ t (swap q x),
    mul_swap_eq_swap_mul t q x,
    ← mul_assoc, mul_inv_cancel_right, fixpoint p hp hpx, fixpoint q hq hqx] at h
  exact h


/-- Source: grp.permutations.transitive-group-generated-by-3-cycles.proof-grow-a-full-set.
Step 1. The largest full set through two points of a generator is invariant
under every word in the generators, so transitivity fills the whole type. -/
private theorem region_univ {T : Set (Perm α)} (hT : ∀ t ∈ T, IsThreeCycle t)
    (htr : MulAction.IsPretransitive (closure T) α) {t : Perm α} (ht : t ∈ T)
    (ha : a ∈ t.support) : region (closure T) a (t a) = Set.univ := by
  have hn := (hT t ht).nodup_iff_mem_support.mpr ha
  simp at hn
  have hc : t (t a) ∈ region (closure T) a (t a) := by
    intro _
    rw [← (hT t ht).eq_swap_mul_swap_iff_mem_support.mpr ha]
    exact subset_closure ht
  have stable : ∀ g ∈ closure T, ∀ x, g x ∈ region (closure T) a (t a) ↔
      x ∈ region (closure T) a (t a) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem u hu =>
      intro x
      have step {v : Perm α} (hv : v.IsThreeCycle) (hm : v ∈ closure T) {p : α}
          (hp : p ∈ region (closure T) a (t a)) : v p ∈ region (closure T) a (t a) :=
        preserve (mem_support.mp ha).symm hc (by grind)
          (mem_support.mp (apply_mem_support.mpr ha)) hv hm hp
      constructor
      · intro hx
        simpa using step (hT u hu).inv ((closure T).inv_mem (subset_closure hu)) hx
      · exact step (hT u hu) (subset_closure hu)
    | one => exact fun _ => Iff.rfl
    | mul u v _ _ ihu ihv => exact fun x => (ihu (v x)).trans (ihv x)
    | inv u _ ihu =>
      intro x
      simpa using (ihu (u⁻¹ x)).symm
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨g, hg⟩ := htr.exists_smul_eq a x
  change (g : Perm α) a = x at hg
  rw [← hg]
  exact (stable g g.property a).mpr left_mem

/-- Source: grp.permutations.transitive-group-generated-by-3-cycles.
No lower bound on cardinality is needed. A putative 3-cycle in the target
already provides distinct points, so transitivity forces a generator. -/
theorem closure_eq_alternatingGroup (T : Set (Perm α)) (hT : ∀ t ∈ T, IsThreeCycle t)
    (htr : MulAction.IsPretransitive (closure T) α) :
    closure T = alternatingGroup α := by
  apply le_antisymm
  · rw [closure_le]
    exact fun t ht => (hT t ht).mem_alternatingGroup
  rw [← closure_three_cycles_eq_alternating, closure_le]
  intro g hg
  change IsThreeCycle g at hg
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < g.support.card by rw [hg.card_support]; decide)
  have hne : T.Nonempty := by
    by_contra he
    obtain ⟨u, hu⟩ := htr.exists_smul_eq x (g x)
    have hb : closure T = ⊥ := by rw [Set.not_nonempty_iff_eq_empty.mp he, Subgroup.closure_empty]
    have hm : (u : Perm α) = 1 := Subgroup.mem_bot.mp (hb ▸ u.property : (u : Perm α) ∈ (⊥ : Subgroup (Perm α)))
    change (u : Perm α) x = g x at hu
    rw [hm, Perm.one_apply] at hu
    exact mem_support.mp hx hu.symm
  obtain ⟨t, ht⟩ := hne
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < t.support.card by
    rw [(hT t ht).card_support]; decide)
  have allmem : ∀ p, p ∈ region (closure T) a (t a) := by
    intro p
    rw [region_univ hT htr ht ha]
    trivial
  rw [hg.eq_swap_mul_swap_iff_mem_support.mpr hx]
  exact reanchor (allmem x) (allmem (g x)) (mem_support.mp hx).symm
    (allmem (g (g x))) (mem_support.mp (apply_mem_support.mpr hx))

end Arche.Lessons.Permutations.TransitiveThreeCycles
