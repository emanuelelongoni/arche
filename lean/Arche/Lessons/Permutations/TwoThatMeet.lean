import Mathlib

/-!
grp.permutations.transitive-group-generated-by-3-cycles.proof-two-that-meet.

Two 3-cycles with a common point give every 3-cycle on the points they move. So "equal, or moved by a
common 3-cycle of the group" is an equivalence relation, and a transitive group has one class.
Steps 1 to 4 are proved for any set of points, finite or not. Finiteness enters only when the
alternating group is named.
-/

namespace Arche.Lessons.Permutations.TwoThatMeet

open Equiv Equiv.Perm Subgroup

variable {α : Type*} [DecidableEq α]

/-- The 3-cycle `(a b c)`, sending `a` to `b`, `b` to `c` and `c` to `a`. -/
def cyc (a b c : α) : Perm α := swap a b * swap b c

/-- A 3-cycle on any set of points, finite or not. -/
def IsCyc (g : Perm α) : Prop := ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ g = cyc a b c

theorem rotate {a b c : α} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : cyc a b c = cyc b c a := by
  ext p
  simp only [cyc, Perm.mul_apply, swap_apply_def]
  grind

theorem inverse {a b c : α} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (cyc a b c)⁻¹ = cyc a c b := by
  rw [inv_eq_iff_mul_eq_one]
  ext p
  simp only [cyc, Perm.mul_apply, swap_apply_def, Perm.one_apply]
  grind

variable {H : Subgroup (Perm α)}

/-- All cycles `(a b y)` with `y` in `U` lie in `H`. -/
def Star (H : Subgroup (Perm α)) (U : Set α) (a b : α) : Prop :=
  ∀ y ∈ U, y ≠ a → y ≠ b → cyc a b y ∈ H

/-- Every 3-cycle whose three points lie in `U` belongs to `H`. -/
def Full (H : Subgroup (Perm α)) (U : Set α) : Prop :=
  ∀ i ∈ U, ∀ j ∈ U, ∀ k ∈ U, i ≠ j → i ≠ k → j ≠ k → cyc i j k ∈ H

theorem Star.flip {U : Set α} {a b : α} (ab : a ≠ b) (s : Star H U a b) : Star H U b a := by
  intro y hy yb ya
  have h := H.inv_mem (s y hy ya yb)
  rwa [inverse ab ya.symm yb.symm, rotate ya.symm ab yb, rotate yb ya ab.symm] at h

/-- `(a c y) = (a b y)(a b c)⁻¹`. -/
theorem Star.change {U : Set α} {a b c : α} (ab : a ≠ b) (hc : c ∈ U) (ca : c ≠ a)
    (s : Star H U a b) : Star H U a c := by
  by_cases cb : c = b
  · exact cb ▸ s
  intro y hy ya yc
  have h := s c hc ca cb
  by_cases yb : y = b
  · subst y
    rw [← inverse ab ca.symm (Ne.symm cb)]
    exact H.inv_mem h
  have e : cyc a c y = cyc a b y * (cyc a b c)⁻¹ := by
    rw [inverse ab ca.symm (Ne.symm cb)]
    ext p
    simp only [cyc, Perm.mul_apply, swap_apply_def]
    grind
  rw [e]
  exact H.mul_mem (s y hy ya yb) (H.inv_mem h)

/-- Part 1 of grp.permutations.smaller-generating-sets-of-an, read on the set `U`: the cycles
`(a b y)` give every 3-cycle on `U`. -/
theorem Star.full {U : Set α} {a b : α} (ab : a ≠ b)
    (s : Star H U a b) : Full H U := by
  intro i hi j hj k hk ij ik jk
  by_cases ia : i = a
  · subst i
    exact s.change ab hj ij.symm k hk ik.symm jk.symm
  · exact ((s.change ab hi ia).flip (Ne.symm ia)).change ia hj ij.symm k hk ik.symm jk.symm

/-- Step 1. Two 3-cycles `(a b c)` and `(a x y)` give every 3-cycle on the points they move. The
first four cases have two or three common points. In the last case `a` is the only one. -/
theorem twoThatMeet {a b c x y : α} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ax : a ≠ x) (ay : a ≠ y) (xy : x ≠ y) (hs : cyc a b c ∈ H) (ht : cyc a x y ∈ H) :
    Full H {a, b, c, x, y} := by
  have hs' : cyc a c b ∈ H := inverse ab ac bc ▸ H.inv_mem hs
  have ht' : cyc a y x ∈ H := inverse ax ay xy ▸ H.inv_mem ht
  by_cases xb : x = b
  · subst x
    refine Star.full (a := a) (b := b) ab ?_
    rintro p (rfl | rfl | rfl | rfl | rfl) pa pb <;> first | contradiction | assumption
  by_cases xc : x = c
  · subst x
    refine Star.full (a := a) (b := c) ac ?_
    rintro p (rfl | rfl | rfl | rfl | rfl) pa pb <;> first | contradiction | assumption
  by_cases yb : y = b
  · subst y
    refine Star.full (a := a) (b := b) ab ?_
    rintro p (rfl | rfl | rfl | rfl | rfl) pa pb <;> first | contradiction | assumption
  by_cases yc : y = c
  · subst y
    refine Star.full (a := a) (b := c) ac ?_
    rintro p (rfl | rfl | rfl | rfl | rfl) pa pb <;> first | contradiction | assumption
  -- `t (s t s⁻¹)⁻¹ = (a x b)`, for `t = (a x y)` and for its inverse
  have key : ∀ u v, a ≠ u → a ≠ v → u ≠ v → u ≠ b → u ≠ c → v ≠ b → v ≠ c → cyc a u v ∈ H →
      cyc a b u ∈ H := by
    intro u v au av uv ub uc vb vc h
    have e : cyc a u v * (cyc a b c * cyc a u v * (cyc a b c)⁻¹)⁻¹ = cyc a u b := by
      have c1 : cyc a b c * cyc a u v * (cyc a b c)⁻¹ = cyc b u v := by
        rw [mul_inv_eq_iff_eq_mul]
        ext p
        simp only [cyc, Perm.mul_apply, swap_apply_def]
        grind
      rw [c1, inverse ub.symm vb.symm uv]
      ext p
      simp only [cyc, Perm.mul_apply, swap_apply_def]
      grind
    have m : cyc a u b ∈ H :=
      e ▸ H.mul_mem h (H.inv_mem (H.mul_mem (H.mul_mem hs h) (H.inv_mem hs)))
    rw [← inverse au ab ub]
    exact H.inv_mem m
  have hx := key x y ax ay xy xb xc yb yc ht
  have hy := key y x ay ax xy.symm yb yc xb xc ht'
  refine Star.full (a := a) (b := b) ab ?_
  rintro p (rfl | rfl | rfl | rfl | rfl) pa pb <;> first | contradiction | assumption

/-- Step 2. `i ∼ j` if `i = j` or some 3-cycle in `H` moves both. -/
def Rel (H : Subgroup (Perm α)) (i j : α) : Prop :=
  i = j ∨ ∃ k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ cyc i j k ∈ H

theorem Rel.symm {i j : α} : Rel H i j → Rel H j i := by
  rintro (rfl | ⟨k, ij, ik, jk, h⟩)
  · exact Or.inl rfl
  · refine Or.inr ⟨k, ij.symm, jk, ik, ?_⟩
    rw [← rotate jk.symm ik.symm ij.symm, ← rotate ik ij jk.symm, ← inverse ij ik jk]
    exact H.inv_mem h

theorem Rel.trans {i j k : α} : Rel H i j → Rel H j k → Rel H i k := by
  intro h₁ h₂
  by_cases ik : i = k
  · exact Or.inl ik
  rcases h₁.symm with rfl | ⟨p, ji, jp, ip, h⟩
  · exact h₂
  rcases h₂ with rfl | ⟨q, jk, jq, kq, h'⟩
  · exact h₁
  exact Or.inr ⟨j, ik, ji.symm, jk.symm,
    twoThatMeet ji jp ip jk jq kq h h' i (by simp) k (by simp) j (by simp) ik ji.symm jk.symm⟩

theorem relEquivalence (H : Subgroup (Perm α)) : Equivalence (Rel H) :=
  ⟨fun _ => Or.inl rfl, Rel.symm, Rel.trans⟩

/-- A 3-cycle of `H` moves each point within its class. -/
theorem staysInClass {t : Perm α} (ht : IsCyc t) (hm : t ∈ H) (i : α) : Rel H (t i) i := by
  obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := ht
  have h₁ := rotate ab ac bc ▸ hm
  have h₂ := rotate bc ab.symm ac.symm ▸ h₁
  by_cases ia : i = a
  · subst i
    rw [show cyc a b c a = b by simp [cyc, swap_apply_def, ab, ac]]
    exact Rel.symm (Or.inr ⟨c, ab, ac, bc, hm⟩)
  by_cases ib : i = b
  · subst i
    rw [show cyc a b c b = c by simp [cyc, swap_apply_def, ac.symm, bc.symm]]
    exact Rel.symm (Or.inr ⟨a, bc, ab.symm, ac.symm, h₁⟩)
  by_cases ic : i = c
  · subst i
    rw [show cyc a b c c = a by simp [cyc]]
    exact Rel.symm (Or.inr ⟨b, ac.symm, bc.symm, ab, h₂⟩)
  exact Or.inl (by simp [cyc, swap_apply_def, ia, ib, ic])

/-- Step 3. If 3-cycles generate a transitive group, there is only one class. -/
theorem oneClass {T : Set (Perm α)} (hT : ∀ t ∈ T, IsCyc t)
    (htr : MulAction.IsPretransitive (closure T) α) (i j : α) : Rel (closure T) i j := by
  have stays : ∀ g ∈ closure T, ∀ p, Rel (closure T) (g p) p := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem t ht => exact staysInClass (hT t ht) (subset_closure ht)
    | one => exact fun _ => Or.inl rfl
    | mul u v _ _ hu hv => exact fun p => (hu (v p)).trans (hv p)
    | inv u _ hu => exact fun p => Rel.symm (by simpa using hu (u⁻¹ p))
  obtain ⟨g, hg⟩ := htr.exists_smul_eq j i
  have h := stays g g.property j
  rwa [show (g : Perm α) j = i from hg] at h

/-- Step 4, on any set of points: a transitive group generated by 3-cycles contains all of them. -/
theorem containsAll {T : Set (Perm α)} (hT : ∀ t ∈ T, IsCyc t)
    (htr : MulAction.IsPretransitive (closure T) α) {g : Perm α} (hg : IsCyc g) :
    g ∈ closure T := by
  obtain ⟨i, j, k, ij, ik, jk, rfl⟩ := hg
  obtain ⟨p, ji, jp, ip, h⟩ := (oneClass hT htr j i).resolve_left ij.symm
  obtain ⟨q, -, jq, kq, h'⟩ := (oneClass hT htr j k).resolve_left jk
  exact twoThatMeet ji jp ip jk jq kq h h' i (by simp) j (by simp) k (by simp) ij ik jk

variable [Fintype α]

/-- On finitely many points these are the 3-cycles of Mathlib. -/
theorem isCyc_iff {g : Perm α} : IsCyc g ↔ g.IsThreeCycle := by
  constructor
  · rintro ⟨a, b, c, ab, ac, bc, rfl⟩
    rw [cyc, swap_comm a b]
    exact isThreeCycle_swap_mul_swap_same ab.symm bc ac
  · intro h
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < g.supportFinset.card by
      rw [h.card_supportFinset]; decide)
    have d := h.nodup_iff_mem_supportFinset.mpr ha
    simp at d
    exact ⟨a, g a, g (g a), by grind, by grind,
      fun e => absurd (g.injective e) (by grind), h.eq_swap_mul_swap_iff_mem_supportFinset.mpr ha⟩

/-- grp.permutations.transitive-group-generated-by-3-cycles, by
grp.permutations.transitive-group-generated-by-3-cycles.proof-two-that-meet. The second part is the
converse in the statement: `A_n` is generated by 3-cycles and is transitive. -/
theorem transitiveByTwoThatMeet (hn : 3 ≤ Fintype.card α) :
    (∀ T : Set (Perm α), (∀ t ∈ T, t.IsThreeCycle) → MulAction.IsPretransitive (closure T) α →
      closure T = alternatingGroup α) ∧
    closure {t : Perm α | t.IsThreeCycle} = alternatingGroup α ∧
    MulAction.IsPretransitive (alternatingGroup α) α := by
  refine ⟨fun T hT htr => ?_, closure_three_cycles_eq_alternating, ⟨fun i j => ?_⟩⟩
  · apply le_antisymm
    · rw [closure_le]
      exact fun t ht => (hT t ht).mem_alternatingGroup
    · rw [← closure_three_cycles_eq_alternating, closure_le]
      exact fun g hg => containsAll (fun t ht => isCyc_iff.mpr (hT t ht)) htr (isCyc_iff.mpr hg)
  · by_cases ij : i = j
    · exact ⟨1, by rw [one_smul, ij]⟩
    obtain ⟨k, hk⟩ : ∃ k, k ∉ ({i, j} : Finset α) := by
      by_contra! h
      have := Finset.card_le_card (fun x _ => h x : (Finset.univ : Finset α) ⊆ {i, j})
      have := Finset.card_le_two (a := i) (b := j)
      rw [Finset.card_univ] at *
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    refine ⟨⟨cyc i j k, (isCyc_iff.mp
      ⟨i, j, k, ij, Ne.symm hk.1, Ne.symm hk.2, rfl⟩).mem_alternatingGroup⟩, ?_⟩
    change cyc i j k i = j
    simp [cyc, swap_apply_def, ij, Ne.symm hk.1]

end Arche.Lessons.Permutations.TwoThatMeet
