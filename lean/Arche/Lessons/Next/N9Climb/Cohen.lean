import Mathlib.Order.Zorn
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic

/-!
# It is enough to look at the prime ideals

Certificate for `ring.climb.cohen.proof`.  An ideal that is maximal among those without a finite list
of generators is prime.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Climb.Cohen

variable {R : Type*} [CommRing R]

/-- The union of a nonempty chain of ideals, as an ideal. -/
def union (c : Set (Ideal R)) (hc : IsChain (· ≤ ·) c) (I₀ : Ideal R) (h₀ : I₀ ∈ c) : Ideal R where
  carrier := {x | ∃ I ∈ c, x ∈ I}
  zero_mem' := ⟨I₀, h₀, I₀.zero_mem⟩
  add_mem' := by
    rintro x y ⟨I, hI, hx⟩ ⟨J, hJ, hy⟩
    rcases hc.total hI hJ with h | h
    · exact ⟨J, hJ, J.add_mem (h hx) hy⟩
    · exact ⟨I, hI, I.add_mem hx (h hy)⟩
  smul_mem' := by
    rintro r x ⟨I, hI, hx⟩
    exact ⟨I, hI, I.mul_mem_left r hx⟩

/-- A finite part of the union lies in one member of the chain. -/
theorem one_member (c : Set (Ideal R)) (hc : IsChain (· ≤ ·) c) (I₀ : Ideal R) (h₀ : I₀ ∈ c)
    (s : Finset R) (hs : (s : Set R) ⊆ union c hc I₀ h₀) : ∃ I ∈ c, (s : Set R) ⊆ I := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨I₀, h₀, by simp⟩
  | insert x s _ ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hs
    obtain ⟨I, hI, hx⟩ := hs.1
    obtain ⟨J, hJ, hs'⟩ := ih hs.2
    rw [Finset.coe_insert]
    rcases hc.total hI hJ with h | h
    · exact ⟨J, hJ, Set.insert_subset (h hx) hs'⟩
    · exact ⟨I, hI, Set.insert_subset hx (hs'.trans h)⟩

/-- Step 1.  If some ideal is not finitely generated, then among the ideals that are not finitely
generated there is one that lies in no larger one. -/
theorem largest {I : Ideal R} (hI : ¬ I.FG) :
    ∃ M : Ideal R, ¬ M.FG ∧ ∀ N : Ideal R, M < N → N.FG := by
  obtain ⟨M, -, hM⟩ := zorn_le_nonempty₀ {N : Ideal R | ¬ N.FG} (by
    intro c hc hchain I₀ h₀
    refine ⟨union c hchain I₀ h₀, ?_, fun N hN x hx => ⟨N, hN, hx⟩⟩
    rintro ⟨s, hs⟩
    -- all generators of the union `U` lie in one `N` of the chain, and then `N = U`
    obtain ⟨N, hN, hsN⟩ := one_member c hchain I₀ h₀ s (hs ▸ Ideal.subset_span)
    refine hc hN ⟨s, le_antisymm (Ideal.span_le.mpr hsN) ?_⟩
    intro x hx
    have : x ∈ union c hchain I₀ h₀ := ⟨N, hN, hx⟩
    rwa [← hs] at this) I hI
  refine ⟨M, hM.prop, fun N hN => ?_⟩
  by_contra bad
  exact hN.not_ge (hM.le_of_ge bad hN.le)

/-- If `M + (a)` is finitely generated, then `M + (a) = (m₁, …, m_k, a)` with `m₁, …, m_k` in `M`. -/
theorem list_with_a {M : Ideal R} {a : R} (h : (M ⊔ Ideal.span {a}).FG) :
    ∃ s : Finset R, (s : Set R) ⊆ M ∧ M ⊔ Ideal.span {a} = Ideal.span s ⊔ Ideal.span {a} := by
  classical
  obtain ⟨t, ht⟩ := h
  -- the generators are `m i + r i * a`
  have split : ∀ x : t, ∃ m ∈ M, ∃ r : R, m + r * a = x := by
    intro x
    have hx : (x : R) ∈ M ⊔ Ideal.span {a} := ht ▸ Ideal.subset_span x.2
    obtain ⟨m, hm, y, hy, e⟩ := Submodule.mem_sup.mp hx
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    exact ⟨m, hm, r, e⟩
  choose m hm r e using split
  have sub : ((Finset.univ.image m : Finset R) : Set R) ⊆ M := by
    intro y hy
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact hm x
  refine ⟨Finset.univ.image m, sub, le_antisymm ?_ (sup_le_sup_right (Ideal.span_le.mpr sub) _)⟩
  rw [← ht]
  refine Ideal.span_le.mpr fun x hx => ?_
  rw [SetLike.mem_coe, show x = _ from (e ⟨x, hx⟩).symm]
  exact add_mem (Ideal.mem_sup_left (Ideal.subset_span (by simp)))
    (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self a)))

/-- The ideal `J = {r | r a ∈ M}`. -/
def quot (M : Ideal R) (a : R) : Ideal R where
  carrier := {r | r * a ∈ M}
  zero_mem' := by simp
  add_mem' := by
    intro r s hr hs
    simpa [add_mul] using M.add_mem hr hs
  smul_mem' := by
    intro c r hr
    simpa [mul_assoc] using M.mul_mem_left c hr

/-- Step 2.  Such an ideal is prime. -/
theorem prime {M : Ideal R} (bad : ¬ M.FG) (top : ∀ N : Ideal R, M < N → N.FG) : M.IsPrime := by
  classical
  refine ⟨?_, ?_⟩
  · -- the whole ring is `(1)`
    rintro rfl
    exact bad ⟨{1}, by simp⟩
  · intro a b hab
    by_contra hout
    obtain ⟨ha, hb⟩ := not_or.mp hout
    -- `M + (a)` is larger than `M`
    have big : M < M ⊔ Ideal.span {a} := lt_of_le_not_ge le_sup_left fun h =>
      ha (h (Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)))
    obtain ⟨s, hsM, hs⟩ := list_with_a (top _ big)
    -- `J` contains `M` and `b`
    have bigJ : M < quot M a := lt_of_le_not_ge (fun x hx => M.mul_mem_right a hx) fun h =>
      hb (h (show b * a ∈ M by rwa [mul_comm]))
    obtain ⟨j, hj⟩ := top _ bigJ
    -- `M = (m₁, …, m_k, j₁ a, …, j_l a)`
    refine bad ⟨s ∪ j.image (· * a), le_antisymm (Ideal.span_le.mpr ?_) ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with h | h
      · exact hsM h
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
        exact (hj ▸ Ideal.subset_span hr : r ∈ quot M a)
    · intro x hx
      have hx' : x ∈ Ideal.span (s : Set R) ⊔ Ideal.span {a} := hs ▸ Ideal.mem_sup_left hx
      obtain ⟨m, hm, y, hy, rfl⟩ := Submodule.mem_sup.mp hx'
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
      -- `r a ∈ M`, so `r ∈ J`
      have hr : r ∈ quot M a := (M.add_mem_iff_right (Ideal.span_le.mpr hsM hm)).mp hx
      rw [← hj] at hr
      refine add_mem (Ideal.span_mono (by simp) hm) ?_
      refine Submodule.span_induction (p := fun r _ => r * a ∈
        Ideal.span ((s ∪ j.image (· * a) : Finset R) : Set R)) ?_ (by simp) ?_ ?_ hr
      · intro t ht
        exact Ideal.subset_span (Finset.mem_coe.mpr
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)))
      · intro t u _ _ ht hu
        rw [add_mul]
        exact add_mem ht hu
      · intro c t _ ht
        rw [smul_eq_mul, mul_assoc]
        exact Ideal.mul_mem_left _ c ht

/-- `ring.climb.cohen.proof`.  If every prime ideal of a commutative ring is finitely generated, then
every ideal is. -/
theorem cohen (R : Type*) [CommRing R] (h : ∀ P : Ideal R, P.IsPrime → P.FG) (I : Ideal R) :
    I.FG := by
  by_contra hI
  obtain ⟨M, bad, top⟩ := largest hI
  exact bad (h M (prime bad top))

end Arche.Lessons.Next.N9Climb.Cohen
