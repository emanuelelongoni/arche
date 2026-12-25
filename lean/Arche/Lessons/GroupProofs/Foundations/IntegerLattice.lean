import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Tactic

/-!
# The lattice of subgroups of the integers

Two proofs. The first reads the greatest common divisor and the least common multiple off the
generators of `mℤ + nℤ` and `mℤ ∩ nℤ`. The second computes them from prime factorisations and
carries them across the order isomorphism `n ↦ nℤ`.
-/

namespace Arche.Lessons.GroupProofs.Foundations.IntegerLattice

/-- The subgroup `nℤ` of the integers. -/
def multiples (n : ℕ) : AddSubgroup ℤ := AddSubgroup.zmultiples (n : ℤ)

/-- `x` lies in `nℤ` exactly when `n` divides `x`. -/
theorem mem_multiples {n : ℕ} {x : ℤ} : x ∈ multiples n ↔ (n : ℤ) ∣ x :=
  Int.mem_zmultiples_iff

/-- Part 1: containment is divisibility. -/
theorem multiples_le_iff (m n : ℕ) : multiples m ≤ multiples n ↔ n ∣ m := by
  constructor
  · intro h
    exact Int.natCast_dvd_natCast.mp (mem_multiples.mp (h (mem_multiples.mpr dvd_rfl)))
  · rintro ⟨k, rfl⟩ x hx
    obtain ⟨j, rfl⟩ := mem_multiples.mp hx
    exact mem_multiples.mpr ⟨k * j, by push_cast; ring⟩

/-- The classification of the subgroups of the integers, which the proofs cite. -/
theorem existsUnique_multiples (A : AddSubgroup ℤ) : ∃! n : ℕ, A = multiples n := by
  obtain ⟨a, ha⟩ :=
    (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq A).mp (AddSubgroup.isAddCyclic A)
  have h : A = multiples a.natAbs := by
    ext x
    rw [mem_multiples, Int.natAbs_dvd, ← ha, Int.mem_zmultiples_iff]
  refine ⟨_, h, fun n hn => ?_⟩
  have e : multiples n = multiples a.natAbs := hn.symm.trans h
  exact Nat.dvd_antisymm ((multiples_le_iff _ _).mp e.ge) ((multiples_le_iff _ _).mp e.le)

/-- `d` is the greatest common divisor of `m` and `n` in the sense of the statement. -/
def IsGcdOf (m n d : ℕ) : Prop :=
  (m = 0 ∧ n = 0 → d = 0) ∧
    (¬ (m = 0 ∧ n = 0) → IsGreatest {c : ℤ | c ∣ m ∧ c ∣ n} d)

/-- `l` is the least common multiple of `m` and `n` in the sense of the statement. -/
def IsLcmOf (m n l : ℕ) : Prop :=
  (m = 0 ∨ n = 0 → l = 0) ∧
    (0 < m ∧ 0 < n → IsLeast {c : ℕ | 0 < c ∧ m ∣ c ∧ n ∣ c} l)

theorem IsGcdOf.unique {m n d d' : ℕ} (h : IsGcdOf m n d) (h' : IsGcdOf m n d') : d = d' := by
  by_cases h0 : m = 0 ∧ n = 0
  · rw [h.1 h0, h'.1 h0]
  · exact_mod_cast (h.2 h0).unique (h'.2 h0)

theorem IsLcmOf.unique {m n l l' : ℕ} (h : IsLcmOf m n l) (h' : IsLcmOf m n l') : l = l' := by
  by_cases h0 : m = 0 ∨ n = 0
  · rw [h.1 h0, h'.1 h0]
  · have hp : 0 < m ∧ 0 < n := by omega
    exact (h.2 hp).unique (h'.2 hp)

/-- The least common multiple is the generator of the intersection. -/
theorem isLcmOf_of_inf {m n l : ℕ} (h : multiples m ⊓ multiples n = multiples l) :
    IsLcmOf m n l ∧ ∀ c : ℤ, (m : ℤ) ∣ c ∧ (n : ℤ) ∣ c ↔ (l : ℤ) ∣ c := by
  have key : ∀ c : ℤ, (m : ℤ) ∣ c ∧ (n : ℤ) ∣ c ↔ (l : ℤ) ∣ c := by
    intro c
    rw [← mem_multiples, ← mem_multiples, ← mem_multiples, ← h, AddSubgroup.mem_inf]
  have hl : m ∣ l ∧ n ∣ l := by exact_mod_cast (key l).mpr dvd_rfl
  refine ⟨⟨?_, fun hp => ⟨⟨?_, hl⟩, ?_⟩⟩, key⟩
  · rintro (rfl | rfl)
    · exact Nat.eq_zero_of_zero_dvd hl.1
    · exact Nat.eq_zero_of_zero_dvd hl.2
  · have hmn : l ∣ m * n := by
      exact_mod_cast (key (m * n)).mp ⟨dvd_mul_right _ _, dvd_mul_left _ _⟩
    exact Nat.pos_of_dvd_of_pos hmn (Nat.mul_pos hp.1 hp.2)
  · rintro c ⟨hc, hmc, hnc⟩
    have hlc : l ∣ c := by
      exact_mod_cast (key c).mp ⟨Int.natCast_dvd_natCast.mpr hmc, Int.natCast_dvd_natCast.mpr hnc⟩
    exact Nat.le_of_dvd hc hlc

/-- The subgroup `mℤ + nℤ` of all `a * m + b * n`, closed under differences. -/
def combinations (m n : ℕ) : AddSubgroup ℤ :=
  AddSubgroup.ofSub {x | ∃ a b : ℤ, x = a * m + b * n} ⟨0, 0, 0, by ring⟩ (by
    rintro _ ⟨a, b, rfl⟩ _ ⟨a', b', rfl⟩
    exact ⟨a - a', b - b', by ring⟩)

theorem mem_combinations {m n : ℕ} {x : ℤ} :
    x ∈ combinations m n ↔ ∃ a b : ℤ, x = a * m + b * n := Iff.rfl

/-- The sum is the smallest subgroup that contains both, that is, the join. -/
theorem sup_eq_combinations (m n : ℕ) : multiples m ⊔ multiples n = combinations m n := by
  apply le_antisymm
  · refine sup_le (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨a, rfl⟩ := mem_multiples.mp hx
      exact ⟨a, 0, by ring⟩
    · obtain ⟨b, rfl⟩ := mem_multiples.mp hx
      exact ⟨0, b, by ring⟩
  · rintro x ⟨a, b, rfl⟩
    exact add_mem (AddSubgroup.mem_sup_left (mem_multiples.mpr (dvd_mul_left _ _)))
      (AddSubgroup.mem_sup_right (mem_multiples.mpr (dvd_mul_left _ _)))

/-- The greatest common divisor is the generator of the sum. -/
theorem isGcdOf_of_combinations {m n d : ℕ} (h : combinations m n = multiples d) :
    IsGcdOf m n d ∧ (∃ a b : ℤ, (d : ℤ) = a * m + b * n) ∧
      ∀ c : ℤ, c ∣ m → c ∣ n → c ∣ d := by
  have hm : (d : ℤ) ∣ m := by
    rw [← mem_multiples, ← h]; exact ⟨1, 0, by ring⟩
  have hn : (d : ℤ) ∣ n := by
    rw [← mem_multiples, ← h]; exact ⟨0, 1, by ring⟩
  have bezout : ∃ a b : ℤ, (d : ℤ) = a * m + b * n := by
    rw [← mem_combinations, h]; exact mem_multiples.mpr dvd_rfl
  have hdiv : ∀ c : ℤ, c ∣ m → c ∣ n → c ∣ d := by
    intro c hcm hcn
    obtain ⟨a, b, hab⟩ := bezout
    rw [hab]
    exact dvd_add (hcm.mul_left a) (hcn.mul_left b)
  refine ⟨⟨?_, fun h0 => ⟨⟨hm, hn⟩, fun c hc => ?_⟩⟩, bezout, hdiv⟩
  · rintro ⟨rfl, rfl⟩
    obtain ⟨a, b, hab⟩ := bezout
    simpa using hab
  · have hd : 0 < (d : ℤ) := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · exact absurd ⟨by simpa using hm, by simpa using hn⟩ h0
      · exact_mod_cast hd
    exact Int.le_of_dvd hd (hdiv c hc.1 hc.2)

/-- Mathlib's `gcd` and `lcm` are the numbers described in the statement. -/
theorem natGcd_natLcm (m n : ℕ) : IsGcdOf m n (Nat.gcd m n) ∧ IsLcmOf m n (Nat.lcm m n) := by
  refine ⟨⟨?_, fun h0 => ⟨⟨?_, ?_⟩, fun c hc => ?_⟩⟩, ?_, fun hp => ⟨⟨?_, ?_, ?_⟩, fun c hc => ?_⟩⟩
  · rintro ⟨rfl, rfl⟩; rfl
  · exact_mod_cast Nat.gcd_dvd_left m n
  · exact_mod_cast Nat.gcd_dvd_right m n
  · have hpos : 0 < Nat.gcd m n := Nat.pos_of_ne_zero fun h => h0 (Nat.gcd_eq_zero_iff.mp h)
    exact Int.le_of_dvd (by exact_mod_cast hpos) (Int.dvd_coe_gcd hc.1 hc.2)
  · rintro (rfl | rfl)
    · exact Nat.lcm_zero_left n
    · exact Nat.lcm_zero_right m
  · exact Nat.lcm_pos hp.1 hp.2
  · exact Nat.dvd_lcm_left m n
  · exact Nat.dvd_lcm_right m n
  · exact Nat.le_of_dvd hc.1 (Nat.lcm_dvd hc.2.1 hc.2.2)

/-- Atom `grp.foundations.lattice-of-z.proof-containment-is-divisibility`.
The generators of `mℤ ∩ nℤ` and `mℤ + nℤ` are shown to be the least common multiple and the
greatest common divisor; Bézout's identity is read off from the second. -/
theorem latticeOfZ :
    (∀ m n : ℕ, IsGcdOf m n (Nat.gcd m n) ∧ IsLcmOf m n (Nat.lcm m n)) ∧
    (∀ m n : ℕ, multiples m ≤ multiples n ↔ n ∣ m) ∧
    (∀ m n : ℕ, multiples m ⊓ multiples n = multiples (Nat.lcm m n)) ∧
    (∀ m n : ℕ, multiples m ⊔ multiples n = multiples (Nat.gcd m n) ∧
      ((multiples m ⊔ multiples n : AddSubgroup ℤ) : Set ℤ) = {x | ∃ a b : ℤ, x = a * m + b * n}) ∧
    (∀ m n : ℕ, (∃ a b : ℤ, (Nat.gcd m n : ℤ) = a * m + b * n) ∧
      (∀ c : ℤ, c ∣ m → c ∣ n → c ∣ Nat.gcd m n) ∧
      ∀ c : ℤ, (m : ℤ) ∣ c → (n : ℤ) ∣ c → (Nat.lcm m n : ℤ) ∣ c) ∧
    (Function.Bijective multiples ∧ ∀ m n : ℕ, n ∣ m ↔ multiples n ≥ multiples m) := by
  have hinf : ∀ m n : ℕ, multiples m ⊓ multiples n = multiples (Nat.lcm m n) := by
    intro m n
    obtain ⟨l, hl, -⟩ := existsUnique_multiples (multiples m ⊓ multiples n)
    rw [hl, (isLcmOf_of_inf hl).1.unique (natGcd_natLcm m n).2]
  have hsum : ∀ m n : ℕ, combinations m n = multiples (Nat.gcd m n) := by
    intro m n
    obtain ⟨d, hd, -⟩ := existsUnique_multiples (combinations m n)
    rw [hd, (isGcdOf_of_combinations hd).1.unique (natGcd_natLcm m n).1]
  refine ⟨natGcd_natLcm, multiples_le_iff, hinf, fun m n => ⟨?_, ?_⟩, fun m n => ?_, ⟨?_, ?_⟩,
    fun m n => (multiples_le_iff m n).symm⟩
  · rw [sup_eq_combinations, hsum]
  · rw [sup_eq_combinations]; rfl
  · obtain ⟨-, bezout, hdiv⟩ := isGcdOf_of_combinations (hsum m n)
    exact ⟨bezout, hdiv, fun c hm hn => ((isLcmOf_of_inf (hinf m n)).2 c).mp ⟨hm, hn⟩⟩
  · intro m n h
    exact (existsUnique_multiples (multiples m)).unique rfl h
  · intro A
    obtain ⟨n, hn, -⟩ := existsUnique_multiples A
    exact ⟨n, hn.symm⟩

/-! ### Transport of the greatest common divisor and the least common multiple -/

/-- The non-negative integers, to be ordered by divisibility. -/
structure DivNat where
  /-- The underlying non-negative integer. -/
  val : ℕ

/-- The divisibility order. -/
instance : PartialOrder DivNat where
  le a b := a.val ∣ b.val
  le_refl a := dvd_rfl
  le_trans _ _ _ := dvd_trans
  le_antisymm a b h h' := by
    cases a; cases b; exact congrArg DivNat.mk (Nat.dvd_antisymm h h')

/-- The product of the prime powers `p ^ min (a_p) (b_p)`, for the exponents of `m` and `n`. -/
noncomputable def minProduct (m n : ℕ) : ℕ :=
  (m.factorization ⊓ n.factorization).prod (· ^ ·)

/-- The product of the prime powers `p ^ max (a_p) (b_p)`, for the exponents of `m` and `n`. -/
noncomputable def maxProduct (m n : ℕ) : ℕ :=
  (m.factorization ⊔ n.factorization).prod (· ^ ·)

/-- A number built from prime powers is positive and has the exponents it was built from. -/
theorem prod_pow_spec (f : ℕ →₀ ℕ) (hf : ∀ p, f p ≠ 0 → p.Prime) :
    f.prod (· ^ ·) ≠ 0 ∧ (f.prod (· ^ ·)).factorization = f := by
  have hf' : ∀ p ∈ f.support, p.Prime := fun p hp => hf p (Finsupp.mem_support_iff.mp hp)
  refine ⟨?_, Nat.factorization_prod_pow_eq_self hf'⟩
  rw [Finsupp.prod, Finset.prod_ne_zero_iff]
  exact fun p hp => pow_ne_zero _ (hf' p hp).ne_zero

theorem prime_of_factorization_ne_zero {m p : ℕ} (h : m.factorization p ≠ 0) : p.Prime := by
  by_contra hp
  exact h (Nat.factorization_eq_zero_of_not_prime m hp)

/-- For positive `m`, `n` the meet for divisibility has the smaller exponents. -/
theorem isGLB_minProduct {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    IsGLB {DivNat.mk m, DivNat.mk n} (DivNat.mk (minProduct m n)) := by
  obtain ⟨h0, hfac⟩ := prod_pow_spec (m.factorization ⊓ n.factorization) (by
    intro p hp
    apply prime_of_factorization_ne_zero (m := m)
    intro h
    exact hp (by simp [h]))
  change minProduct m n ≠ 0 at h0
  change (minProduct m n).factorization = _ at hfac
  constructor
  · rintro _ (rfl | rfl)
    · exact (Nat.factorization_le_iff_dvd h0 hm).mp (hfac.trans_le inf_le_left)
    · exact (Nat.factorization_le_iff_dvd h0 hn).mp (hfac.trans_le inf_le_right)
  · rintro ⟨c⟩ hc
    have hcm : c ∣ m := hc (Set.mem_insert _ _)
    have hcn : c ∣ n := hc (Set.mem_insert_of_mem _ rfl)
    have hc0 : c ≠ 0 := fun h => hm (Nat.eq_zero_of_zero_dvd (h ▸ hcm))
    refine (Nat.factorization_le_iff_dvd hc0 h0).mp (le_of_le_of_eq (le_inf ?_ ?_) hfac.symm)
    · exact (Nat.factorization_le_iff_dvd hc0 hm).mpr hcm
    · exact (Nat.factorization_le_iff_dvd hc0 hn).mpr hcn

/-- For positive `m`, `n` the join for divisibility has the larger exponents. -/
theorem isLUB_maxProduct {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    IsLUB {DivNat.mk m, DivNat.mk n} (DivNat.mk (maxProduct m n)) := by
  obtain ⟨h0, hfac⟩ := prod_pow_spec (m.factorization ⊔ n.factorization) (by
    intro p hp
    by_cases h : m.factorization p = 0
    · apply prime_of_factorization_ne_zero (m := n)
      intro h'
      exact hp (by simp [h, h'])
    · exact prime_of_factorization_ne_zero h)
  change maxProduct m n ≠ 0 at h0
  change (maxProduct m n).factorization = _ at hfac
  constructor
  · rintro _ (rfl | rfl)
    · exact (Nat.factorization_le_iff_dvd hm h0).mp (le_sup_left.trans_eq hfac.symm)
    · exact (Nat.factorization_le_iff_dvd hn h0).mp (le_sup_right.trans_eq hfac.symm)
  · rintro ⟨c⟩ hc
    have hmc : m ∣ c := hc (Set.mem_insert _ _)
    have hnc : n ∣ c := hc (Set.mem_insert_of_mem _ rfl)
    by_cases hc0 : c = 0
    · subst hc0; exact dvd_zero (maxProduct m n)
    refine (Nat.factorization_le_iff_dvd h0 hc0).mp (hfac.trans_le (sup_le ?_ ?_))
    · exact (Nat.factorization_le_iff_dvd hm hc0).mpr hmc
    · exact (Nat.factorization_le_iff_dvd hn hc0).mpr hnc

/-- The meet for divisibility is the greatest common divisor, with `0` as greatest element. -/
theorem isGLB_gcd (m n : ℕ) : IsGLB {DivNat.mk m, DivNat.mk n} (DivNat.mk (Nat.gcd m n)) := by
  by_cases hm : m = 0
  · subst hm
    rw [Nat.gcd_zero_left]
    exact ⟨by rintro _ (rfl | rfl); exacts [dvd_zero n, dvd_refl n],
      fun c hc => hc (Set.mem_insert_of_mem _ rfl)⟩
  by_cases hn : n = 0
  · subst hn
    rw [Nat.gcd_zero_right]
    exact ⟨by rintro _ (rfl | rfl); exacts [dvd_refl m, dvd_zero m],
      fun c hc => hc (Set.mem_insert _ _)⟩
  have h := isGLB_minProduct hm hn
  have hgcd : IsGcdOf m n (minProduct m n) := by
    refine ⟨fun h0 => absurd h0.1 hm, fun _ => ⟨⟨?_, ?_⟩, fun c hc => ?_⟩⟩
    · exact Int.natCast_dvd_natCast.mpr (h.1 (Set.mem_insert _ _))
    · exact Int.natCast_dvd_natCast.mpr (h.1 (Set.mem_insert_of_mem _ rfl))
    · have hc' : c.natAbs ∣ minProduct m n := by
        have hlow : DivNat.mk c.natAbs ∈ lowerBounds {DivNat.mk m, DivNat.mk n} := by
          rintro _ (rfl | rfl)
          · exact Int.natAbs_dvd_natAbs.mpr hc.1
          · exact Int.natAbs_dvd_natAbs.mpr hc.2
        exact h.2 hlow
      have hpos : 0 < minProduct m n := Nat.pos_of_ne_zero fun h0 => by
        have h1 : minProduct m n ∣ m := h.1 (Set.mem_insert _ _)
        exact hm (Nat.eq_zero_of_zero_dvd (h0 ▸ h1))
      have := Nat.le_of_dvd hpos hc'
      omega
  rwa [hgcd.unique (natGcd_natLcm m n).1] at h

/-- The join for divisibility is the least common multiple, with `0` as greatest element. -/
theorem isLUB_lcm (m n : ℕ) : IsLUB {DivNat.mk m, DivNat.mk n} (DivNat.mk (Nat.lcm m n)) := by
  by_cases hm : m = 0
  · subst hm
    rw [Nat.lcm_zero_left]
    exact ⟨by rintro _ (rfl | rfl); exacts [dvd_refl 0, dvd_zero n],
      fun c hc => hc (Set.mem_insert _ _)⟩
  by_cases hn : n = 0
  · subst hn
    rw [Nat.lcm_zero_right]
    exact ⟨by rintro _ (rfl | rfl); exacts [dvd_zero m, dvd_refl 0],
      fun c hc => hc (Set.mem_insert_of_mem _ rfl)⟩
  have h := isLUB_maxProduct hm hn
  have hmem : ∀ c : ℕ, m ∣ c → n ∣ c → maxProduct m n ∣ c := by
    intro c h1 h2
    have hup : DivNat.mk c ∈ upperBounds {DivNat.mk m, DivNat.mk n} := by
      rintro _ (rfl | rfl)
      exacts [h1, h2]
    exact h.2 hup
  have hlcm : IsLcmOf m n (maxProduct m n) := by
    refine ⟨fun h0 => absurd h0 (by tauto), fun hp => ⟨⟨?_, ?_, ?_⟩, fun c hc => ?_⟩⟩
    · exact Nat.pos_of_dvd_of_pos (hmem (m * n) (dvd_mul_right _ _) (dvd_mul_left _ _))
        (Nat.mul_pos hp.1 hp.2)
    · exact h.1 (Set.mem_insert _ _)
    · exact h.1 (Set.mem_insert_of_mem _ rfl)
    · exact Nat.le_of_dvd hc.1 (hmem c hc.2.1 hc.2.2)
  rwa [hlcm.unique (natGcd_natLcm m n).2] at h

/-- The order isomorphism `n ↦ nℤ` onto the subgroups ordered by reverse inclusion. -/
noncomputable def multiplesIso : DivNat ≃o (AddSubgroup ℤ)ᵒᵈ where
  toEquiv := Equiv.ofBijective (fun n => OrderDual.toDual (multiples n.val)) (by
    constructor
    · rintro ⟨m⟩ ⟨n⟩ h
      exact congrArg DivNat.mk ((existsUnique_multiples (multiples m)).unique rfl h)
    · intro A
      obtain ⟨n, hn, -⟩ := existsUnique_multiples (OrderDual.ofDual A)
      exact ⟨⟨n⟩, hn.symm⟩)
  map_rel_iff' := fun {a b} => multiples_le_iff b.val a.val

/-- Order isomorphisms carry greatest lower bounds to greatest lower bounds. -/
theorem isGLB_transport {P Q : Type*} [PartialOrder P] [PartialOrder Q] (φ : P ≃o Q) {a b c : P}
    (h : IsGLB {a, b} c) : IsGLB {φ a, φ b} (φ c) := by
  constructor
  · rintro _ (rfl | rfl)
    · exact φ.monotone (h.1 (Set.mem_insert _ _))
    · exact φ.monotone (h.1 (Set.mem_insert_of_mem _ rfl))
  · intro q hq
    rw [← φ.symm_apply_le]
    refine h.2 ?_
    rintro _ (rfl | rfl)
    · exact φ.symm_apply_le.mpr (hq (Set.mem_insert _ _))
    · exact φ.symm_apply_le.mpr (hq (Set.mem_insert_of_mem _ rfl))

/-- Atom `grp.foundations.lattice-of-z.proof-transport-gcd-and-lcm`.
Prime exponents give the meet and join for divisibility, and `n ↦ nℤ` carries them to the join
and the meet of the subgroups, because it reverses inclusion. -/
theorem latticeOfZ_transport (m n : ℕ) :
    (IsGLB {multiples m, multiples n} (multiples (Nat.lcm m n)) ∧
      multiples m ⊓ multiples n = multiples (Nat.lcm m n)) ∧
    (IsLUB {multiples m, multiples n} (multiples (Nat.gcd m n)) ∧
      multiples m ⊔ multiples n = multiples (Nat.gcd m n)) ∧
    IsGcdOf m n (Nat.gcd m n) ∧ IsLcmOf m n (Nat.lcm m n) ∧
    Nat.gcd 0 0 = 0 ∧ Nat.lcm m 0 = 0 ∧ Nat.lcm 0 m = 0 := by
  have hgcd : IsLUB {multiples m, multiples n} (multiples (Nat.gcd m n)) :=
    isGLB_transport multiplesIso (isGLB_gcd m n)
  -- the same transport for the reversed orders
  have hlcm : IsGLB {multiples m, multiples n} (multiples (Nat.lcm m n)) :=
    isGLB_transport multiplesIso.dual (a := OrderDual.toDual (DivNat.mk m))
      (b := OrderDual.toDual (DivNat.mk n)) (c := OrderDual.toDual (DivNat.mk (Nat.lcm m n)))
      (isLUB_lcm m n)
  exact ⟨⟨hlcm, isGLB_pair.unique hlcm⟩, ⟨hgcd, isLUB_pair.unique hgcd⟩, (natGcd_natLcm m n).1,
    (natGcd_natLcm m n).2, rfl, Nat.lcm_zero_right m, Nat.lcm_zero_left m⟩

end Arche.Lessons.GroupProofs.Foundations.IntegerLattice
