import Mathlib

namespace Arche.Lessons.Primes.Furstenberg

open Set

def progression (a d : ℤ) := range fun t : ℤ => a + d * t

-- Step 1. This local instance replaces the usual topology on the integers.
local instance progressionTopology : TopologicalSpace ℤ where
  IsOpen U := ∀ a ∈ U, ∃ d : ℤ, 0 < d ∧ progression a d ⊆ U
  isOpen_univ := fun _ _ => ⟨1, by decide, subset_univ _⟩
  isOpen_inter := by
    intro U V hu hv a ha
    obtain ⟨d, hd, su⟩ := hu a ha.1
    obtain ⟨e, he, sv⟩ := hv a ha.2
    refine ⟨d * e, mul_pos hd he, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact ⟨su ⟨e * t, by ring⟩, sv ⟨d * t, by ring⟩⟩
  isOpen_sUnion := by
    intro S h a ha
    obtain ⟨U, hu, mem⟩ := mem_sUnion.mp ha
    obtain ⟨d, hd, sub⟩ := h U hu a mem
    exact ⟨d, hd, sub.trans (subset_sUnion_of_mem hu)⟩

-- Step 2. Translate the centre, then partition the complement by remainders.
private lemma translate (a d t : ℤ) :
    progression (a + d * t) d = progression a d := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨t + s, by ring⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s - t, by ring⟩

private lemma openProgression (a d : ℤ) (hd : 0 < d) : IsOpen (progression a d) := by
  rintro _ ⟨t, rfl⟩
  exact ⟨d, hd, (translate a d t).subset⟩

private lemma closedProgression (a d : ℤ) (hd : 0 < d) : IsClosed (progression a d) := by
  have partition : (progression a d)ᶜ =
      ⋃ r ∈ Ioo (0 : ℤ) d, progression (a + r) d := by
    ext x
    simp only [mem_compl_iff, mem_iUnion, mem_Ioo]
    constructor
    · intro out
      let r := (x - a) % d
      have decomp : a + r + d * ((x - a) / d) = x := by
        unfold r
        linarith [Int.emod_add_mul_ediv (x - a) d]
      have nz : r ≠ 0 := by
        intro eq
        exact out ⟨(x - a) / d, by rw [eq, add_zero] at decomp; exact decomp⟩
      exact ⟨r, ⟨lt_of_le_of_ne (Int.emod_nonneg _ hd.ne') (Ne.symm nz),
        Int.emod_lt_of_pos _ hd⟩, (x - a) / d, decomp⟩
    · rintro ⟨r, ⟨hr, lt⟩, t, rfl⟩ ⟨s, eq⟩
      change a + d * s = a + r + d * t at eq
      have dv : d ∣ r := ⟨s - t, by linear_combination -eq⟩
      exact lt.not_ge (Int.le_of_dvd hr dv)
  constructor
  rw [partition]
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => openProgression _ _ hd

-- Step 3.
private lemma infiniteOpen (U : Set ℤ) (hu : IsOpen U) (hne : U.Nonempty) :
    U.Infinite := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨d, hd, sub⟩ := hu a ha
  have inj : Function.Injective (fun t : ℤ => a + d * t) :=
    fun _ _ eq => mul_left_cancel₀ hd.ne' (add_left_cancel eq)
  exact (infinite_range_of_injective inj).mono sub

-- Step 4.
private lemma multiples (x : ℤ) :
    (∃ p : ℕ, p.Prime ∧ x ∈ progression 0 p) ↔ x ≠ 1 ∧ x ≠ -1 := by
  have mem (p : ℕ) : x ∈ progression 0 p ↔ p ∣ x.natAbs := by
    rw [← Int.natCast_dvd]
    simp [progression, dvd_def, eq_comm]
  constructor
  · rintro ⟨p, hp, hx⟩
    have dv := (mem p).mp hx
    constructor <;> intro eq <;> subst x <;> exact hp.not_dvd_one (by simpa using dv)
  · rintro ⟨h₁, h₂⟩
    by_cases zero : x = 0
    · exact ⟨2, Nat.prime_two, (mem 2).mpr (by simp [zero])⟩
    obtain ⟨p, hp, dv⟩ := Nat.exists_prime_and_dvd (show x.natAbs ≠ 1 by omega)
    exact ⟨p, hp, (mem p).mpr dv⟩

/-- nt.primes.infinite.proof-topology-on-the-integers -/
theorem topologyPrimes : Set.Infinite {p : ℕ | p.Prime} := by
  intro fin
  have h : IsOpen (⋂ p ∈ {p : ℕ | p.Prime}, (progression 0 p)ᶜ) :=
    fin.isOpen_biInter fun p hp =>
      (closedProgression 0 p (by exact_mod_cast (show Nat.Prime p from hp).pos)).isOpen_compl
  have eq : (⋂ p ∈ {p : ℕ | p.Prime}, (progression 0 p)ᶜ) = ({1, -1} : Set ℤ) := by
    ext x
    simp only [mem_iInter, mem_ofPred_eq, mem_compl_iff, mem_insert_iff, mem_singleton_iff]
    have := multiples x
    grind
  rw [eq] at h
  exact infiniteOpen _ h ⟨1, by simp⟩ (by simp)

end Arche.Lessons.Primes.Furstenberg
