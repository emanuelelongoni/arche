import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Ruzsa's model lemma: a large part of a set with few sums is a copy of a set of residues. -/

noncomputable section
open Finset
open scoped Pointwise Classical
namespace Arche.Lessons.Sumsets.Model

/-- Differences of sums of s members lie in sA-sA. -/
lemma sum_sub_sum_mem (A : Finset ℤ) (s : ℕ) (a a' : Fin s → ℤ) (h : ∀ i, a i ∈ A)
    (h' : ∀ i, a' i ∈ A) : ∑ i, a i - ∑ i, a' i ∈ s • A - s • A := by
  refine sub_mem_sub ?_ ?_
  · exact mem_nsmul.mpr ⟨fun i => ⟨a i, h i⟩, by rw [List.sum_ofFn]⟩
  · exact mem_nsmul.mpr ⟨fun i => ⟨a' i, h' i⟩, by rw [List.sum_ofFn]⟩

/-- At most (p-1)/N factors q are bad for one d that p does not divide. -/
lemma few_bad (p N : ℕ) (pr : p.Prime) (d : ℤ) (h : ¬ (p : ℤ) ∣ d) :
    #{q ∈ Ioc 0 (p - 1) | (N : ℤ) ∣ ((q : ℕ) : ℤ) * d % p} ≤ (p - 1) / N := by
  have pp : (0 : ℤ) < p := by exact_mod_cast pr.pos
  have hp := Nat.prime_iff_prime_int.mp pr
  rw [← Nat.Ioc_filter_dvd_card_eq_div]
  have val (q : ℕ) : (((q : ℤ) * d % p).toNat : ℤ) = (q : ℤ) * d % p :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ pp.ne')
  refine card_le_card_of_injOn (fun q => ((q : ℤ) * d % p).toNat) (fun q hq => ?_) ?_
  · obtain ⟨hq, dv⟩ := mem_filter.mp hq
    obtain ⟨q0, q1⟩ := mem_Ioc.mp hq
    have lt := Int.emod_lt_of_pos ((q : ℤ) * d) pp
    have ge := Int.emod_nonneg ((q : ℤ) * d) pp.ne'
    have nz : (q : ℤ) * d % p ≠ 0 := fun z => by
      obtain c | c := hp.dvd_or_dvd (Int.dvd_of_emod_eq_zero z)
      · have := Nat.le_of_dvd q0 (Int.natCast_dvd_natCast.mp c)
        omega
      · exact h c
    have p1 := pr.one_lt
    have range : 0 < ((q : ℤ) * d % p).toNat ∧ ((q : ℤ) * d % p).toNat ≤ p - 1 := by
      generalize (q : ℤ) * d % p = w at lt ge nz ⊢
      omega
    refine mem_filter.mpr ⟨mem_Ioc.mpr range, ?_⟩
    refine Int.natCast_dvd_natCast.mp ?_
    rw [val]; exact dv
  · intro q hq q' hq' e
    have e' : (q : ℤ) * d % p = (q' : ℤ) * d % p := by
      have := congrArg (Nat.cast : ℕ → ℤ) e
      simpa only [val] using this
    have dv : (p : ℤ) ∣ (q' - q : ℤ) * d := by
      rw [sub_mul]; exact Int.ModEq.dvd e'
    obtain c | c := hp.dvd_or_dvd dv
    · have b := mem_Ioc.mp (mem_filter.mp hq).1
      have b' := mem_Ioc.mp (mem_filter.mp hq').1
      have := Int.eq_zero_of_abs_lt_dvd c (by rw [abs_lt]; constructor <;> omega)
      omega
    · exact absurd c h

/-- Step 1. A factor q for which no ⟨qd⟩ with d≠0 is divisible by N. -/
lemma good_factor (D : Finset ℤ) (z : 0 ∈ D) (N p : ℕ) (hN : #D ≤ N) (pr : p.Prime)
    (big : ∀ d ∈ D, |d| < p) :
    ∃ q ∈ Ioc 0 (p - 1), ∀ d ∈ D, (N : ℤ) ∣ (q : ℤ) * d % p → d = 0 := by
  by_contra! c
  have cover : Ioc 0 (p - 1) ⊆ (D.erase 0).biUnion fun d =>
      {q ∈ Ioc 0 (p - 1) | (N : ℤ) ∣ ((q : ℕ) : ℤ) * d % p} := by
    intro q hq
    obtain ⟨d, hd, dv, nz⟩ := c q hq
    exact mem_biUnion.mpr ⟨d, mem_erase.mpr ⟨nz, hd⟩, mem_filter.mpr ⟨hq, dv⟩⟩
  have count := (card_le_card cover).trans (card_biUnion_le_card_mul _ _ ((p - 1) / N) fun d hd => by
    obtain ⟨nz, hd⟩ := mem_erase.mp hd
    exact few_bad p N pr d fun dv => nz (Int.eq_zero_of_abs_lt_dvd dv (big d hd)))
  rw [Nat.card_Ioc, card_erase_of_mem z, Nat.sub_zero] at count
  have p2 := pr.two_le
  have D1 := card_pos.mpr ⟨0, z⟩
  have m := Nat.mul_div_le (p - 1) N
  have : (#D - 1) * ((p - 1) / N) ≤ (N - 1) * ((p - 1) / N) := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.sub_mul N, one_mul] at this
  rcases Nat.eq_zero_or_pos ((p - 1) / N) with e | e
  · rw [e] at count; omega
  · omega

/-- Step 2. A large part of A whose remainders lie in an interval of length p/s. -/
lemma close (A : Finset ℤ) (s : ℕ) (hs : 0 < s) (p : ℕ) (pp : 0 < p) (q : ℤ) :
    ∃ A' ⊆ A, (#A : ℝ) / s ≤ #A' ∧
      ∀ a ∈ A', ∀ a' ∈ A', s * |q * a % p - q * a' % p| < p := by
  have p0 : (0 : ℤ) < p := by exact_mod_cast pp
  have ps : (0 : ℝ) < s := by exact_mod_cast hs
  let f (a : ℤ) : ℕ := (s * (q * a % p) / p).toNat
  have nn (a : ℤ) : 0 ≤ s * (q * a % p) / p :=
    Int.ediv_nonneg (mul_nonneg (by positivity) (Int.emod_nonneg _ p0.ne')) p0.le
  have maps : ∀ a ∈ A, f a ∈ range s := by
    intro a _
    refine mem_range.mpr ?_
    have : s * (q * a % p) / p < s := by
      refine Int.ediv_lt_of_lt_mul p0 ?_
      exact mul_lt_mul_of_pos_left (Int.emod_lt_of_pos _ p0) (by exact_mod_cast hs)
    have := nn a
    simp only [f]; omega
  obtain ⟨j, -, hj⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to (b := (#A : ℝ) / s) maps
    ⟨0, mem_range.mpr hs⟩ (by rw [card_range, nsmul_eq_mul]; field_simp; rfl)
  refine ⟨{a ∈ A | f a = j}, filter_subset _ _, hj, fun a ha a' ha' => ?_⟩
  have e : s * (q * a % p) / p = s * (q * a' % p) / p := by
    have h := (mem_filter.mp ha).2.trans (mem_filter.mp ha').2.symm
    have h1 := nn a
    have h2 := nn a'
    simp only [f] at h; omega
  have u := Int.mul_ediv_self_le (x := s * (q * a % p)) p0.ne'
  have v := Int.lt_mul_ediv_self_add (x := s * (q * a % p)) p0
  have u' := Int.mul_ediv_self_le (x := s * (q * a' % p)) p0.ne'
  have v' := Int.lt_mul_ediv_self_add (x := s * (q * a' % p)) p0
  rw [e] at u v
  rw [show (s : ℤ) * |q * a % p - q * a' % p| = |s * (q * a % p - q * a' % p)| by
    rw [abs_mul, Nat.abs_cast], mul_sub, abs_lt]
  constructor <;> linarith

/-- Step 3. For members of A' the sums of the remainders decide equality. -/
lemma respects (A A' : Finset ℤ) (sub : A' ⊆ A) (s N p : ℕ) (hs : 0 < s) (pp : 0 < p) (q : ℤ)
    (good : ∀ d ∈ s • A - s • A, (N : ℤ) ∣ q * d % p → d = 0)
    (near : ∀ a ∈ A', ∀ a' ∈ A', s * |q * a % p - q * a' % p| < p)
    (a a' : Fin s → ℤ) (h : ∀ i, a i ∈ A') (h' : ∀ i, a' i ∈ A') :
    ∑ i, a i = ∑ i, a' i ↔
      ∑ i, ((q * a i % p : ℤ) : ZMod N) = ∑ i, ((q * a' i % p : ℤ) : ZMod N) := by
  have p0 : (0 : ℤ) < p := by exact_mod_cast pp
  have s0 : (0 : ℤ) < s := by exact_mod_cast hs
  let σ : ℤ := ∑ i, q * a i % p - ∑ i, q * a' i % p
  have small : |σ| < p := by
    refine lt_of_mul_lt_mul_left ?_ s0.le
    calc s * |σ| = s * |∑ i, (q * a i % p - q * a' i % p)| := by rw [sum_sub_distrib]
      _ ≤ s * ∑ i, |q * a i % p - q * a' i % p| := by gcongr; exact abs_sum_le_sum_abs _ _
      _ = ∑ i, s * |q * a i % p - q * a' i % p| := mul_sum ..
      _ < ∑ _i : Fin s, (p : ℤ) := sum_lt_sum_of_nonempty ⟨⟨0, hs⟩, mem_univ _⟩
          fun i _ => near _ (h i) _ (h' i)
      _ = s * p := by simp
  have cong : σ ≡ q * (∑ i, a i - ∑ i, a' i) [ZMOD p] := by
    refine (ZMod.intCast_eq_intCast_iff _ _ _).mp ?_
    simp only [σ, Int.cast_sub, Int.cast_sum, Int.cast_mul, ZMod.intCast_mod, mul_sub, mul_sum]
  have reduce : ∑ i, ((q * a i % p : ℤ) : ZMod N) = ∑ i, ((q * a' i % p : ℤ) : ZMod N) ↔
      (N : ℤ) ∣ σ := by
    rw [← sub_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [σ, Int.cast_sub, Int.cast_sum]
  rw [reduce]
  have mem := sum_sub_sum_mem A s a a' (fun i => sub (h i)) fun i => sub (h' i)
  have mem' := sum_sub_sum_mem A s a' a (fun i => sub (h' i)) fun i => sub (h i)
  constructor
  · intro e
    rw [e, sub_self, mul_zero] at cong
    rw [Int.eq_zero_of_abs_lt_dvd (Int.modEq_zero_iff_dvd.mp cong) small]
    exact dvd_zero _
  · intro dv
    rw [abs_lt] at small
    rcases le_or_gt 0 σ with pos | neg
    · have e : σ = q * (∑ i, a i - ∑ i, a' i) % p :=
        (Int.emod_eq_of_lt pos small.2).symm.trans cong
      rw [e] at dv
      exact sub_eq_zero.mp (good _ mem dv)
    · have e : -σ = q * (∑ i, a' i - ∑ i, a i) % p := by
        refine (Int.emod_eq_of_lt (a := -σ) (b := p) (by linarith) (by linarith)).symm.trans ?_
        rw [show q * (∑ i, a' i - ∑ i, a i) = -(q * (∑ i, a i - ∑ i, a' i)) by ring]
        exact cong.neg
      rw [← dvd_neg, e] at dv
      exact (sub_eq_zero.mp (good _ mem' dv)).symm

/-- nt.sumsets.model.proof -/
theorem model (s : ℕ) (hs : 2 ≤ s) (A : Finset ℤ) (ne : A.Nonempty) (N : ℕ)
    (hN : #(s • A - s • A) ≤ N) :
    ∃ A' ⊆ A, (#A : ℝ) / s ≤ #A' ∧ ∃ φ : ℤ → ZMod N,
      (∀ a a' : Fin s → ℤ, (∀ i, a i ∈ A') → (∀ i, a' i ∈ A') →
        (∑ i, a i = ∑ i, a' i ↔ ∑ i, φ (a i) = ∑ i, φ (a' i))) ∧
      Set.InjOn φ A' := by
  have s0 : 0 < s := by omega
  obtain ⟨x, hx⟩ := ne
  have z : 0 ∈ s • A - s • A := by
    simpa using sum_sub_sum_mem A s (fun _ => x) (fun _ => x) (fun _ => hx) fun _ => hx
  obtain ⟨p, le, pr⟩ := Nat.exists_infinite_primes ((s • A - s • A).sup Int.natAbs + 1)
  have big : ∀ d ∈ s • A - s • A, |d| < p := by
    intro d hd
    have := le_sup (f := Int.natAbs) hd
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (by omega : d.natAbs < p)
  obtain ⟨q, -, good⟩ := good_factor _ z N p hN pr big
  obtain ⟨A', sub, size, near⟩ := close A s s0 p pr.pos q
  have main := respects A A' sub s N p s0 pr.pos q good near
  refine ⟨A', sub, size, fun a => ((q * a % p : ℤ) : ZMod N), main, fun a ha a' ha' e => ?_⟩
  have h := (main (fun i => if i = ⟨0, s0⟩ then a else a) (fun i => if i = ⟨0, s0⟩ then a' else a)
    (fun i => by split_ifs <;> exact ha) fun i => by split_ifs <;> assumption).mpr
      (sum_congr rfl fun i _ => by split_ifs <;> [exact e; rfl])
  rw [← sub_eq_zero, ← sum_sub_distrib, Fintype.sum_eq_single ⟨0, s0⟩ fun i hi => by simp [hi]] at h
  simpa [sub_eq_zero] using h
end Arche.Lessons.Sumsets.Model
