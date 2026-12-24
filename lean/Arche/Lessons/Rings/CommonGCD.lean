import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Int.GCD
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Fintype.Basic

namespace Arche.CommonGCD
open Set
def fibre (S : Set ℤ) (p : ℕ) := {a ∈ S | p ∣ a.natAbs}

theorem avoid (S : Set ℤ) (hi : S.Infinite) (hz : ∀ a ∈ S, a ≠ 0)
    (hf : ∀ p : ℕ, p.Prime → (fibre S p).Finite) :
    ∃ T ⊆ S, T.Infinite ∧ ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Int.gcd a b = 1 := by
  classical
  have step (s : Finset ℤ) (hs : ∀ a ∈ s, a ∈ S) :
      ∃ b ∈ S, ∀ a ∈ s, a ≠ b ∧ Int.gcd a b = 1 := by
    let bad (a : ℤ) := ⋃ p ∈ a.natAbs.primeFactorsList.toFinset, fibre S p
    have hb (a : ℤ) : (bad a).Finite := by
      apply Finset.finite_toSet _ |>.biUnion
      intro p hp
      exact hf p (Nat.prime_of_mem_primeFactorsList (List.mem_toFinset.mp hp))
    have fin := s.finite_toSet.union (s.finite_toSet.biUnion fun a _ => hb a)
    obtain ⟨b,hbS,out⟩ := hi.exists_notMem_finite fin
    refine ⟨b,hbS,fun a ha => ⟨fun e => out (Or.inl (e ▸ ha)),?_⟩⟩
    change a.natAbs.Coprime b.natAbs
    by_contra hn
    obtain ⟨p,hp,pa,pb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have pm := (Nat.mem_primeFactorsList (Int.natAbs_ne_zero.mpr (hz a (hs a ha)))).mpr ⟨hp,pa⟩
    exact out (Or.inr (mem_biUnion ha (mem_biUnion (List.mem_toFinset.mpr pm) ⟨hbS,pb⟩)))
  obtain ⟨f,hfS,hf⟩ := exists_seq_of_forall_finset_exists (· ∈ S)
    (fun a b => a ≠ b ∧ Int.gcd a b = 1) step
  have inj : Function.Injective f := by
    intro i j e
    exact le_antisymm (le_of_not_gt fun h => (hf _ _ h).1 e.symm)
      (le_of_not_gt fun h => (hf _ _ h).1 e)
  refine ⟨range f,range_subset_iff.mpr hfS,infinite_range_of_injective inj,?_⟩
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ h
  rcases lt_or_gt_of_ne (ne_of_apply_ne f h) with l | l
  · exact (hf _ _ l).2
  · rw [Int.gcd_comm]; exact (hf _ _ l).2

theorem bounded (n : ℕ) (S : Set ℤ) (hi : S.Infinite) (hz : ∀ a ∈ S, a ≠ 0)
    (bound : ∀ a ∈ S, a.natAbs.primeFactorsList.length ≤ n) :
    ∃ T ⊆ S, T.Infinite ∧ ∃ d : ℕ, ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Int.gcd a b = d := by
  induction n generalizing S with
  | zero =>
    exfalso
    apply hi
    apply (show ({-1,1} : Set ℤ).Finite by simp).subset
    intro a ha
    have h := (Nat.primeFactorsList_eq_nil _).mp
      (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (bound a ha)))
    simp only [mem_insert_iff, mem_singleton_iff]
    have := hz a ha
    omega
  | succ n ih =>
    by_cases h : ∃ p : ℕ, p.Prime ∧ (fibre S p).Infinite
    · obtain ⟨p,hp,inf⟩ := h
      let U := {a : ℤ | (p:ℤ)*a ∈ S}
      have pp : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have ui : U.Infinite := by
        apply Infinite.of_image (fun a => (p:ℤ)*a)
        apply inf.mono
        rintro a ⟨ha,pa⟩
        obtain ⟨b,rfl⟩ := Int.natCast_dvd.mpr pa
        exact ⟨b,ha,rfl⟩
      have uz : ∀ a ∈ U, a ≠ 0 := fun a ha => fun e => hz ((p:ℤ)*a) ha (by rw [e,Int.mul_zero])
      have ub : ∀ a ∈ U, a.natAbs.primeFactorsList.length ≤ n := by
        intro a ha
        have h1 := bound ((p:ℤ)*a) ha
        rw [Int.natAbs_mul,Int.natAbs_natCast] at h1
        have e := (Nat.perm_primeFactorsList_mul hp.ne_zero
          (Int.natAbs_ne_zero.mpr (uz a ha))).length_eq
        rw [Nat.primeFactorsList_prime hp, List.length_append, List.length_singleton] at e
        omega
      obtain ⟨T,ts,ti,d,hd⟩ := ih U ui uz ub
      refine ⟨(fun a => (p:ℤ)*a) '' T,image_subset_iff.mpr ts,
        ti.image (fun _ _ _ _ e => mul_left_cancel₀ pp e),p*d,?_⟩
      rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ hne
      change Nat.gcd ((p:ℤ)*a).natAbs ((p:ℤ)*b).natAbs = _
      rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Nat.gcd_mul_left]
      exact congrArg (p * ·) (hd _ ha _ hb (ne_of_apply_ne (fun a => (p:ℤ)*a) hne))
    · obtain ⟨T,ts,ti,ht⟩ := avoid S hi hz
        fun p hp => not_infinite.mp fun inf => h ⟨p,hp,inf⟩
      exact ⟨T,ts,ti,1,ht⟩

theorem positive (n : ℕ) (S : Set ℤ) (hi : S.Infinite) (hz : ∀ a ∈ S, a ≠ 0)
    (bound : ∀ a ∈ S, a.natAbs.primeFactorsList.length ≤ n) :
    ∃ T ⊆ S, T.Infinite ∧ ∃ d : ℕ, 0 < d ∧ ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Int.gcd a b = d := by
  obtain ⟨T,ts,ti,d,h⟩ := bounded n S hi hz bound
  obtain ⟨a,ha⟩ := ti.nonempty
  obtain ⟨b,hb,ne⟩ := ti.exists_notMem_finite (Set.finite_singleton a)
  refine ⟨T,ts,ti,d,?_,h⟩
  rw [← h b hb a ha (fun e => ne e)]
  exact Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr (hz b (ts hb)))
end Arche.CommonGCD
