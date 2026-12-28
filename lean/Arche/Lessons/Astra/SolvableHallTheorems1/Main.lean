import Arche.Lessons.Astra.SolvableHallTheorems1.Systems
import Arche.Lessons.Astra.SolvableHallTheorems1.Conjugacy
import Arche.Lessons.Solvable.HallConverse

namespace Arche.Lessons.Astra.SolvableHallTheorems1.Main
open scoped Pointwise
open Arche.Lessons.Solvable ClimbAChiefSeries HallFromComplements Shared
noncomputable section
variable {G : Type*} [Group G] [Finite G]

open Systems

lemma existence (G : Type*) [Group G] [Finite G] [Group.IsSolvable G] :
    ∃ S : ℕ → Subgroup G, System S := by
  choose K hK using fun p : ℕ => (HallInduction.hall_by_schurZassenhaus G {p}ᶜ).1
  let H : ℕ → Subgroup G := fun p => if p ∈ primes G then K p else ⊥
  have h : Family H := ⟨fun p hp => by simpa only [H,ite_eq_left hp] using hK p,fun _ hp => ite_eq_right hp⟩
  exact ⟨forward H,makeSystem h⟩

lemma allPrimes {S : ℕ → Subgroup G} (h : System S) :
    ∀ p : ℕ, p.Prime → ∃ H : Subgroup G, IsComplementAt p H := by
  intro p hp
  by_cases e : p ∈ primes G
  · exact ⟨_,(makeFamily h).1 p e⟩
  refine ⟨⊤,fun q hq hd he => ?_,fun q hq hd => ?_⟩
  · change q = p at he
    subst q
    rw [Subgroup.card_top] at hd
    exact e (Nat.mem_primeFactors.mpr ⟨hp,hd,Nat.card_pos.ne'⟩)
  · rw [Subgroup.index_top] at hd
    exact False.elim (hq.not_dvd_one hd)

lemma simultaneous [Group.IsSolvable G] (H K : ℕ → Subgroup G)
    (h : Family H) (k : Family K) : ∃ g, move g H = K := by
  obtain ⟨g,hg⟩ := Conjugacy.conjugacy G H K h.1 k.1
  refine ⟨g,?_⟩
  funext i
  by_cases hi : i ∈ primes G
  · exact hg i hi
  · simp [move,ClimbAChiefSeries.conj,h.2 i hi,k.2 i hi]

/-- All orders of multiplication are represented by duplicate-free lists.
The two subtypes use trivial padding outside the prime divisors. -/
theorem certificate (G : Type*) [Group G] [Finite G] :
    (∀ H : ℕ → Subgroup G, Family H →
      System (forward H) ∧ (∀ p ∈ primes G, ∃ Q : Sylow p G, Q.toSubgroup = forward H p) ∧
      backward (forward H) = H ∧
      ∀ s ⊆ primes G, IsHall (s : Set ℕ) (meet H s) ∧
        ∀ l : List ℕ, l.Nodup → l.toFinset = s →
          (l.map (fun i => (forward H i : Set G))).prod = ↑(meet H s)) ∧
    (∀ S : ℕ → Subgroup G, System S →
      Family (backward S) ∧ forward (backward S) = S ∧
      ∀ p ∈ primes G, ∀ l : List ℕ, l.Nodup → l.toFinset = primes G \ {p} →
        (l.map (fun i => (S i : Set G))).prod = ↑(backward S p)) ∧
    (∃ e : {H : ℕ → Subgroup G // Family H} ≃ {S : ℕ → Subgroup G // System S},
      (∀ H, (e H).val = forward H.val) ∧ (∀ S, (e.symm S).val = backward S.val)) ∧
    (∀ (g : G) S, forward (move g S) = move g (forward S) ∧
      backward (move g S) = move g (backward S)) ∧
    (Group.IsSolvable G ↔ ∃ S : ℕ → Subgroup G, System S) ∧
    ((∃ S : ℕ → Subgroup G, System S) ↔
      ∀ p : ℕ, p.Prime → ∃ H : Subgroup G, IsComplementAt p H) ∧
    (Group.IsSolvable G → (∀ H K : ℕ → Subgroup G, Family H → Family K → ∃ g, move g H = K) ∧
      ∀ S T : ℕ → Subgroup G, System S → System T → ∃ g, move g S = T) := by
  refine ⟨?_,?_,⟨bijection G,fun _ => rfl,fun _ => rfl⟩,equivariant,?_,?_,?_⟩
  · intro H h
    refine ⟨makeSystem h,fun _ hp => sylow (makeSystem h) hp,left_inv h,fun s hs => ⟨?_,?_⟩⟩
    · exact isHall_iInf _ H _ (fun p => Finset.mem_sdiff) fun p hp =>
        h.1 p (Finset.mem_sdiff.mp hp).1
    · intro l nd e
      rw [(product_formula (makeSystem h) hs l nd e).1,join_meet h hs]
  · intro S h
    refine ⟨makeFamily h,right_inv h,fun p hp l nd e => ?_⟩
    rw [backward,ite_eq_left hp]
    exact (product_formula h Finset.sdiff_subset l nd e).1
  · exact ⟨fun _ => existence G,fun ⟨_,h⟩ => HallConverse.hall_converse G (allPrimes h)⟩
  · refine ⟨fun ⟨_,h⟩ => allPrimes h,fun h => ?_⟩
    have := HallConverse.hall_converse G h
    exact existence G
  · intro solv
    refine ⟨simultaneous,fun S T h k => ?_⟩
    obtain ⟨g,hg⟩ := simultaneous _ _ (makeFamily h) (makeFamily k)
    refine ⟨g,?_⟩
    have e := congrArg forward hg
    rwa [(equivariant g _).1,right_inv h,right_inv k] at e

end
end Arche.Lessons.Astra.SolvableHallTheorems1.Main

