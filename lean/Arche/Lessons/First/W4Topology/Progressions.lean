import Arche.Lessons.First.W4Topology.Bases
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-! The topology on the integers with the arithmetic progressions as a base. -/

namespace Arche.Lessons.First.W4Topology.Progressions

open Set Topology Bases

/-- The progression `P(a,n) = {a + k n : k ∈ ℤ}`. -/
def P (a n : ℤ) : Set ℤ := {x | ∃ k : ℤ, x = a + k * n}

/-- The family of all `P(a,n)` with `n ≥ 1`. -/
def progs : Set (Set ℤ) := {B | ∃ a n : ℤ, 1 ≤ n ∧ B = P a n}

theorem mem_P {a n x : ℤ} : x ∈ P a n ↔ n ∣ x - a :=
  ⟨fun ⟨k, h⟩ => ⟨k, by rw [h]; ring⟩, fun ⟨k, h⟩ => ⟨k, by linarith [mul_comm n k]⟩⟩

theorem self_mem (a n : ℤ) : a ∈ P a n := ⟨0, by ring⟩

/-- A progression may be started at any of its members. -/
theorem P_eq {a n x : ℤ} (h : x ∈ P a n) : P a n = P x n := by
  ext y
  rw [mem_P] at h
  rw [mem_P, mem_P, show y - a = (y - x) + (x - a) by ring]
  exact dvd_add_left h

theorem P_mul_subset (x m n : ℤ) : P x (m * n) ⊆ P x m ∩ P x n := by
  rintro _ ⟨k, rfl⟩
  exact ⟨⟨k * n, by ring⟩, ⟨k * m, by ring⟩⟩

theorem covers : Covers progs := fun a => ⟨P a 1, ⟨a, 1, le_rfl, rfl⟩, self_mem a 1⟩

theorem room : Room progs := by
  rintro _ ⟨a, m, hm, rfl⟩ _ ⟨b, n, hn, rfl⟩ x ⟨ha, hb⟩
  refine ⟨P x (m * n), ⟨x, m * n, one_le_mul_of_one_le_of_one_le hm hn, rfl⟩, self_mem _ _, ?_⟩
  rw [P_eq ha, P_eq hb]
  exact P_mul_subset x m n

theorem P_infinite (a : ℤ) {n : ℤ} (hn : 1 ≤ n) : (P a n).Infinite := by
  refine infinite_of_injective_forall_mem (f := fun k : ℤ => a + k * n) ?_ fun k => ⟨k, rfl⟩
  intro k l h
  exact mul_right_cancel₀ (by omega : n ≠ 0) (add_left_cancel h)

/-- The complement of `P(a,n)` is the union of `P(a+1,n), …, P(a+n-1,n)`. -/
theorem compl_P (a : ℤ) {n : ℤ} (hn : 1 ≤ n) :
    (P a n)ᶜ = ⋃ j ∈ Ico (1 : ℤ) n, P (a + j) n := by
  ext x
  simp only [mem_compl_iff, mem_iUnion, mem_P, exists_prop, mem_Ico]
  constructor
  · intro h
    have h0 := Int.emod_nonneg (x - a) (by omega : n ≠ 0)
    have h1 := Int.emod_lt_of_pos (x - a) (by omega : 0 < n)
    have h2 : (x - a) % n ≠ 0 := fun e => h (Int.dvd_of_emod_eq_zero e)
    refine ⟨(x - a) % n, ⟨by omega, h1⟩, ?_⟩
    rw [show x - (a + (x - a) % n) = (x - a) - (x - a) % n by ring]
    exact Int.dvd_self_sub_emod
  · rintro ⟨j, ⟨h1, h2⟩, h⟩ h'
    have : n ∣ j := by
      have := dvd_sub h' h
      rwa [show x - a - (x - (a + j)) = j by ring] at this
    exact absurd (Int.le_of_dvd (by omega) this) (by omega)

/-- For `n ≥ m ≥ 1` the number `n!` is a multiple of `m`. -/
theorem dvd_fact {m : ℤ} (hm : 1 ≤ m) {n : ℕ} (h : m.toNat ≤ n) : m ∣ (n.factorial : ℤ) := by
  have := Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (by omega : 0 < m.toNat) h)
  rwa [Int.toNat_of_nonneg (by omega)] at this

/-- The sequence `s` converges to `x` in the topology `T`. -/
def ConvergesTo (T : TopologicalSpace ℤ) (s : ℕ → ℤ) (x : ℤ) : Prop :=
  ∀ U, IsOpen[T] U → x ∈ U → ∃ N, ∀ n ≥ N, s n ∈ U

theorem shift_preimage (a n t : ℤ) : (fun x => x + t) ⁻¹' P a n = P (a - t) n := by
  ext x
  rw [mem_preimage, mem_P, mem_P, show x + t - a = x - (a - t) by ring]

theorem shift_image (a n t : ℤ) : (fun x => x + t) '' P a n = P (a + t) n := by
  ext x
  constructor
  · rintro ⟨y, ⟨k, rfl⟩, rfl⟩
    exact ⟨k, by ring⟩
  · rintro ⟨k, rfl⟩
    exact ⟨a + k * n, ⟨k, rfl⟩, by ring⟩

theorem shift_continuous {T : TopologicalSpace ℤ} (hT : IsBase T progs) (t : ℤ) :
    Continuous[T, T] (fun x => x + t) := by
  refine ⟨fun U hU => ?_⟩
  obtain ⟨𝓒, h𝓒, rfl⟩ := (hT.isOpen_iff U).1 hU
  rw [preimage_sUnion]
  refine isOpen_biUnion fun B hB => ?_
  obtain ⟨a, n, hn, rfl⟩ := h𝓒 hB
  rw [shift_preimage]
  exact hT.1 _ ⟨a - t, n, hn, rfl⟩

/-- Certifies `top.nearness.eg-progressions`: the progressions are a base of a topology, and in
this topology nonempty open sets are infinite, each progression is open and closed, the
factorials converge to `0` and to nothing else, and each shift is a homeomorphism that sends
`P(a,n)` to `P(a+t,n)`. -/
theorem progressions :
    (∃ T : TopologicalSpace ℤ, IsBase T progs) ∧
    ∀ T : TopologicalSpace ℤ, IsBase T progs →
      (∀ U, IsOpen[T] U → U.Nonempty → U.Infinite) ∧
      (∀ a n : ℤ, 1 ≤ n → (P a n)ᶜ = ⋃ j ∈ Ico (1 : ℤ) n, P (a + j) n ∧
        IsOpen[T] (P a n) ∧ IsClosed[T] (P a n)) ∧
      (∀ x, ConvergesTo T (fun n => (n.factorial : ℤ)) x ↔ x = 0) ∧
      ∀ t : ℤ, ∃ e : @Homeomorph ℤ ℤ T T, (∀ x, e x = x + t) ∧ (∀ x, e.symm x = x - t) ∧
        ∀ a n, e '' P a n = P (a + t) n := by
  refine ⟨(base_criterion progs).1.2 ⟨covers, room⟩, fun T hT => ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro U hU ⟨x, hx⟩
    obtain ⟨_, ⟨a, n, hn, rfl⟩, _, h⟩ := hT.2 U hU x hx
    exact (P_infinite a hn).mono h
  · intro a n hn
    refine ⟨compl_P a hn, hT.1 _ ⟨a, n, hn, rfl⟩, ⟨?_⟩⟩
    rw [compl_P a hn]
    exact isOpen_biUnion fun j _ => hT.1 _ ⟨a + j, n, hn, rfl⟩
  · intro x
    constructor
    · intro h
      by_contra hx
      have hpos : 0 < |x| := abs_pos.2 hx
      obtain ⟨N, hN⟩ := h (P x (|x| + 1)) (hT.1 _ ⟨x, |x| + 1, by omega, rfl⟩) (self_mem _ _)
      have h1 := mem_P.1 (hN (max N (|x| + 1).toNat) (le_max_left _ _))
      have h2 := dvd_fact (by omega : 1 ≤ |x| + 1) (le_max_right N (|x| + 1).toNat)
      have h3 : |x| + 1 ∣ x := (dvd_sub_right h2).1 h1
      have h4 := Int.le_of_dvd hpos ((dvd_abs _ _).2 h3)
      omega
    · rintro rfl U hU h0
      obtain ⟨_, ⟨a, m, hm, rfl⟩, h0', h⟩ := hT.2 U hU 0 h0
      rw [P_eq h0'] at h
      refine ⟨m.toNat, fun n hn => h (mem_P.2 ?_)⟩
      rw [sub_zero]
      exact dvd_fact hm hn
  · intro t
    let _ := T
    refine ⟨⟨⟨fun x => x + t, fun x => x - t, fun x => by simp, fun x => by simp⟩,
      shift_continuous hT t, ?_⟩, fun _ => rfl, fun _ => rfl, fun a n => shift_image a n t⟩
    simpa only [sub_eq_add_neg] using shift_continuous hT (-t)

end Arche.Lessons.First.W4Topology.Progressions
