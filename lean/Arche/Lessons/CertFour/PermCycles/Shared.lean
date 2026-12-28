import Mathlib

/-! Common definitions and auxiliary lemmas of the batch on cycles of permutations. -/

namespace Arche.Lessons.CertFour.PermCycles.Shared

open Equiv Equiv.Perm

/-- The set of moved points. -/
def supp {X : Type*} (σ : Perm X) : Set X := {x | σ x ≠ x}

/-- A permutation maps its support to itself. -/
theorem apply_mem_supp {X : Type*} {σ : Perm X} {x : X} (h : x ∈ supp σ) : σ x ∈ supp σ :=
  fun e => h (σ.injective e)

/-- `c` is the cycle `(a 0  a 1 … a (k-1))`: it sends each listed point to the next one, the last
one to the first, and fixes every other point. For `k = 1` this is the identity. The points are
listed without repetition exactly when `a` is injective on the indices below `k`. -/
def Spells {X : Type*} (k : ℕ) (a : ℕ → X) (c : Perm X) : Prop :=
  (∀ i < k, c (a i) = a ((i + 1) % k)) ∧ ∀ x, (∀ i < k, a i ≠ x) → c x = x

theorem Spells.unique {X : Type*} {k : ℕ} {a : ℕ → X} {c d : Perm X}
    (hc : Spells k a c) (hd : Spells k a d) : c = d := by
  ext x
  by_cases h : ∃ i < k, a i = x
  · obtain ⟨i, hi, rfl⟩ := h
    rw [hc.1 i hi, hd.1 i hi]
  · push Not at h
    rw [hc.2 x h, hd.2 x h]

theorem nodup_word {X : Type*} {k : ℕ} {a : ℕ → X} (ha : Set.InjOn a (Set.Iio k)) :
    ((List.range k).map a).Nodup :=
  List.Nodup.map_on (fun x hx y hy h => ha (by simpa using hx) (by simpa using hy) h)
    List.nodup_range

/-- The cycle with given distinct entries exists. -/
theorem spells_formPerm {X : Type*} [DecidableEq X] {k : ℕ} {a : ℕ → X}
    (ha : Set.InjOn a (Set.Iio k)) : Spells k a ((List.range k).map a).formPerm := by
  constructor
  · intro i hi
    have h := List.formPerm_apply_getElem _ (nodup_word ha) i (by simpa using hi)
    simpa using h
  · intro x hx
    apply List.formPerm_apply_of_notMem
    simpa using hx

/-- The number of cycles of `σ`, fixed points included: the number of its orbits. -/
noncomputable def numCycles {X : Type*} (σ : Perm X) : ℕ :=
  Nat.card (Quotient (SameCycle.setoid σ))

section Weight

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The sum of `k - 1` over the lengths `k` of the cycles. -/
def weight (σ : Perm X) : ℕ := (σ.cycleType.map (· - 1)).sum

theorem weight_one : weight (1 : Perm X) = 0 := by simp [weight]

theorem weight_mul {σ τ : Perm X} (h : σ.Disjoint τ) : weight (σ * τ) = weight σ + weight τ := by
  simp [weight, h.cycleType_mul]

theorem weight_formPerm {l : List X} (hl : l.Nodup) : weight l.formPerm = l.length - 1 := by
  by_cases h : 2 ≤ l.length
  · have hs := List.supportFinset_formPerm_of_nodup l hl (fun x e => by simp [e] at h)
    simp [weight, (List.isCycle_formPerm hl h).cycleType, hs, List.toFinset_card_of_nodup hl]
  · rw [(List.formPerm_eq_one_iff _ hl).mpr (by omega), weight_one]
    omega

/-- Orbits with at least two points correspond to the cycles, the others to the fixed points. -/
theorem numCycles_eq (σ : Perm X) :
    numCycles σ = Multiset.card σ.cycleType + Fintype.card {x // σ x = x} := by
  classical
  let f : Quotient (SameCycle.setoid σ) → σ.cycleFactorsFinset ⊕ {x // σ x = x} :=
    Quotient.lift (fun x => if h : σ x = x then Sum.inr ⟨x, h⟩ else
      Sum.inl ⟨σ.cycleOf x, cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_supportFinset_iff.mpr h)⟩)
      (by
        intro x y hxy
        have hxy : σ.SameCycle x y := hxy
        by_cases h : σ x = x
        · obtain rfl := hxy.eq_of_left h
          rfl
        · have h' : σ y ≠ y := fun e => h (hxy.apply_eq_self_iff.mpr e)
          simp only [h, h', dite_false]
          congr 2
          exact hxy.cycleOf_eq)
  have hf : Function.Bijective f := by
    constructor
    · intro p q
      induction p using Quotient.inductionOn with | _ x => ?_
      induction q using Quotient.inductionOn with | _ y => ?_
      intro h
      apply Quotient.sound
      change (if h : σ x = x then _ else _) = (if h : σ y = y then _ else _) at h
      change σ.SameCycle x y
      by_cases hx : σ x = x <;> by_cases hy : σ y = y
      · simp only [hx, hy, dite_true, Sum.inr.injEq, Subtype.mk.injEq] at h
        exact h ▸ SameCycle.refl σ x
      · simp [hx, hy] at h
      · simp [hx, hy] at h
      · simp only [hx, hy, dite_false, Sum.inl.injEq, Subtype.mk.injEq] at h
        exact (sameCycle_iff_cycleOf_eq_of_mem_supportFinset (mem_supportFinset_iff.mpr hx)
          (mem_supportFinset_iff.mpr hy)).mpr h
    · rintro (⟨c, hc⟩ | ⟨x, hx⟩)
      · obtain ⟨x, hx⟩ := ((mem_cycleFactorsFinset_iff.mp hc).1).nonempty_supportFinset
        have e := cycle_is_cycleOf hx hc
        have m : σ x ≠ x := by
          rw [← (mem_cycleFactorsFinset_iff.mp hc).2 x hx]
          exact mem_supportFinset_iff.mp hx
        refine ⟨Quotient.mk'' x, ?_⟩
        change (if h : σ x = x then _ else _) = _
        simp only [m, dite_false]
        congr 2
        exact e.symm
      · refine ⟨Quotient.mk'' x, ?_⟩
        change (if h : σ x = x then _ else _) = _
        simp only [hx, dite_true]
  rw [numCycles, Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sum, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_coe, cycleType_def]
  simp

/-- The lengths of all cycles add up to the number of points. -/
theorem numCycles_add_weight (σ : Perm X) : numCycles σ + weight σ = Fintype.card X := by
  have h1 : weight σ + Multiset.card σ.cycleType = σ.cycleType.sum := by
    have key : ∀ s : Multiset ℕ, (∀ k ∈ s, 1 ≤ k) →
        (s.map (· - 1)).sum + Multiset.card s = s.sum := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons k s ih =>
        intro h
        have a := ih fun j hj => h j (Multiset.mem_cons_of_mem hj)
        have b := h k (Multiset.mem_cons_self k s)
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
        omega
    exact key _ fun k hk => (one_lt_of_mem_cycleType hk).le
  have h2 : Fintype.card {x // σ x = x} + σ.supportFinset.card = Fintype.card X := by
    rw [Fintype.card_subtype]
    have : σ.supportFinset = Finset.univ.filter fun x => ¬ σ x = x := by
      ext x; simp
    rw [this]
    exact Finset.card_filter_add_card_filter_not _
  rw [numCycles_eq]
  rw [sum_cycleType] at h1
  omega

/-- The cycle through `x`, written so that it starts at `x`; a fixed point gives a list with one
entry. -/
theorem exists_word (σ : Perm X) (x : X) :
    ∃ t : List X, (x :: t).Nodup ∧ (x :: t).formPerm = σ.cycleOf x ∧
      ∀ y, y ∈ x :: t ↔ σ.SameCycle x y := by
  by_cases h : σ x = x
  · refine ⟨[], by simp, by simp [(cycleOf_eq_one_iff σ).mpr h], fun y => ?_⟩
    simp only [List.mem_singleton]
    exact ⟨fun e => e ▸ SameCycle.refl σ y, fun e => (e.eq_of_left h).symm⟩
  · have hs := mem_supportFinset_iff.mpr h
    obtain ⟨z, t, e⟩ := List.exists_cons_of_length_pos (length_toList_pos_of_mem_supportFinset _ _ hs)
    have hz : z = x := by
      have := toList_getElem_zero _ _ hs
      simpa [e] using this
    subst hz
    refine ⟨t, e ▸ nodup_toList σ z, e ▸ formPerm_toList σ z, fun y => ?_⟩
    rw [← e, mem_toList_iff]
    exact ⟨fun p => p.1, fun p => ⟨p, hs⟩⟩

/-- Split off the cycle through `x`; a fixed point has the trivial cycle. -/
theorem split_cycle (σ : Perm X) (x : X) :
    ∃ μ : Perm X, σ = σ.cycleOf x * μ ∧ (σ.cycleOf x).Disjoint μ ∧
      (∀ y, σ.SameCycle x y → μ y = y) ∧ ∀ y, ¬ σ.SameCycle x y → μ y = σ y := by
  have on : ∀ y, σ.SameCycle x y → ((σ.cycleOf x)⁻¹ * σ) y = y := fun y hy => by
    rw [Perm.mul_apply, Perm.inv_eq_iff_eq, hy.cycleOf_apply]
  have off : ∀ y, ¬ σ.SameCycle x y → ((σ.cycleOf x)⁻¹ * σ) y = σ y := fun y hy => by
    rw [Perm.mul_apply, Perm.inv_eq_iff_eq,
      cycleOf_apply_of_not_sameCycle (fun h => hy (sameCycle_apply_right.mp h))]
  refine ⟨(σ.cycleOf x)⁻¹ * σ, by group, fun y => ?_, on, off⟩
  by_cases hy : σ.SameCycle x y
  · exact Or.inr (on y hy)
  · exact Or.inl (cycleOf_apply_of_not_sameCycle hy)

end Weight

end Arche.Lessons.CertFour.PermCycles.Shared
