import Arche.Developments.SequencesSee.Claim2
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

namespace Arche.Developments.SequencesSee.Claim4

/-!
Certificate for the claim `m4` of `dev.top.filters.first-countable.a-lamp-for-every-number`, stated
in the problems "A star with infinitely many arms" and "Finitely many lamps".
-/

open Set Topology
open Arche.Lessons.First.W4Topology.Products (ConvergesTo)
open Arche.Lessons.First.W4Topology.SequencesSuffice (HasCountableLocalBase mem_closure_of_seq)
open Arche.Lessons.First.W4Topology.ManyCoordinates (A limit_mem)
open Arche.Lessons.First.W4Topology.CountableComplements (converges_of_eq)
open Claim1 Claim2

/-! ### The star -/

/-- The set of the numbers 0, 1, 1/2, 1/3, ..., as a part of the line. -/
def S : Set ℝ := {x | x = 0 ∨ ∃ n : ℕ+, x = 1 / (n : ℝ)}

/-- The number 0 in `S`. -/
def zero : S := ⟨0, .inl rfl⟩

/-- The number `1/n` in `S`. -/
noncomputable def frac (n : ℕ+) : S := ⟨1 / (n : ℝ), .inr ⟨n, rfl⟩⟩

theorem frac_pos (n : ℕ+) : (0 : ℝ) < 1 / (n : ℝ) :=
  one_div_pos.2 (Nat.cast_pos.2 n.pos)

theorem frac_ne_zero (n : ℕ+) : frac n ≠ zero := fun h =>
  (frac_pos n).ne' (congrArg Subtype.val h)

theorem frac_injective : Function.Injective frac := fun m n h => by
  have h1 : 1 / (m : ℝ) = 1 / (n : ℝ) := congrArg Subtype.val h
  rw [one_div, one_div, inv_inj] at h1
  exact PNat.coe_injective (Nat.cast_injective h1)

theorem S_cases (x : S) : x = zero ∨ ∃ n, x = frac n := by
  rcases x with ⟨x, rfl | ⟨n, rfl⟩⟩
  · exact .inl rfl
  · exact .inr ⟨n, rfl⟩

/-- All but finitely many of the numbers `1/n` are smaller than a given positive number. -/
theorem finite_large {r : ℝ} (hr : 0 < r) : {n : ℕ+ | r ≤ 1 / (n : ℝ)}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
  refine (Set.finite_Icc (1 : ℕ+) (Nat.succPNat N)).subset fun n hn => ⟨n.pos, ?_⟩
  have hn' : r ≤ 1 / (n : ℝ) := hn
  have h0 : (0 : ℝ) < n := Nat.cast_pos.2 n.pos
  have h1 : (n : ℝ) ≤ 1 / r := by rwa [le_div_comm₀ h0 hr]
  have h2 : (n : ℕ) < N := by exact_mod_cast h1.trans_lt hN
  exact PNat.coe_le_coe _ _ |>.1 (h2.le.trans (Nat.le_succ N))

/-- Each point `1/n` is open in `S`. -/
theorem isOpen_frac (n : ℕ+) : IsOpen ({frac n} : Set S) := by
  have h0 := frac_pos n
  refine isOpen_singleton_of_finite_mem_nhds (s := {x : S | 1 / (n : ℝ) / 2 < x.1}) (frac n)
    ((isOpen_lt continuous_const continuous_subtypeVal).mem_nhds (half_lt_self h0)) ?_
  refine ((finite_large (half_pos h0)).image frac).subset fun x hx => ?_
  have hx' : 1 / (n : ℝ) / 2 < x.1 := hx
  rcases S_cases x with rfl | ⟨m, rfl⟩
  · exact absurd hx' (not_lt.2 (half_pos h0).le)
  · exact ⟨m, hx'.le, rfl⟩

/-- The open sets of `S`. -/
theorem isOpen_S (V : Set S) :
    (zero ∉ V → IsOpen V) ∧ (zero ∈ V → (IsOpen V ↔ {n | frac n ∉ V}.Finite)) := by
  have key : ∀ V : Set S, zero ∉ V → IsOpen V := fun V h => by
    rw [← biUnion_of_singleton V]
    refine isOpen_biUnion fun x hx => ?_
    rcases S_cases x with rfl | ⟨n, rfl⟩
    · exact absurd hx h
    · exact isOpen_frac n
  refine ⟨key V, fun h => ⟨fun hV => ?_, fun hf => ?_⟩⟩
  · obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.1 hV zero h
    refine (finite_large hr).subset fun n hn => ?_
    by_contra hlt
    refine hn (hs ?_)
    change |1 / (n : ℝ) - 0| < r
    rw [sub_zero, abs_of_pos (frac_pos n)]
    exact not_le.1 hlt
  · have : Vᶜ = frac '' {n | frac n ∉ V} := by
      ext x
      constructor
      · intro hx
        rcases S_cases x with rfl | ⟨n, rfl⟩
        · exact absurd h hx
        · exact ⟨n, hx, rfl⟩
      · rintro ⟨n, hn, rfl⟩
        exact hn
    rw [← isClosed_compl_iff, this]
    exact (hf.image frac).isClosed

/-- The copies `S_1, S_2, ...` side by side. -/
abbrev Arms : Type := Σ _ : ℕ+, S

/-- Two points become one if they are equal or both are a zero. -/
def glue : Setoid Arms where
  r a b := a = b ∨ (a.2 = zero ∧ b.2 = zero)
  iseqv :=
    { refl := fun _ => .inl rfl
      symm := by
        rintro a b (h | h)
        · exact .inl h.symm
        · exact .inr h.symm
      trans := by
        rintro a b c (rfl | h) (rfl | k)
        · exact .inl rfl
        · exact .inr k
        · exact .inr h
        · exact .inr ⟨h.1, k.2⟩ }

/-- The star, with the quotient topology of the sum of the arms. -/
abbrev Star : Type := Quotient glue

/-- The point of the star that comes from the point `x` of the `k`-th arm. -/
def pt (k : ℕ+) (x : S) : Star := Quotient.mk glue ⟨k, x⟩

/-- The point to which all zeros are glued. -/
def p : Star := pt 1 zero

theorem pt_eq_iff {k l : ℕ+} {x y : S} :
    pt k x = pt l y ↔ (k = l ∧ x = y) ∨ (x = zero ∧ y = zero) := by
  constructor
  · intro h
    rcases Quotient.exact h with h | h
    · cases h
      exact .inl ⟨rfl, rfl⟩
    · exact .inr h
  · rintro (⟨rfl, rfl⟩ | h)
    · rfl
    · exact Quotient.sound (.inr h)

theorem pt_zero (k : ℕ+) : pt k zero = p := pt_eq_iff.2 (.inr ⟨rfl, rfl⟩)

theorem pt_frac_ne (k n : ℕ+) : pt k (frac n) ≠ p := fun h => by
  rcases pt_eq_iff.1 h with h | h
  · exact frac_ne_zero n h.2
  · exact frac_ne_zero n h.1

theorem pt_frac_inj {k l m n : ℕ+} : pt k (frac m) = pt l (frac n) ↔ k = l ∧ m = n := by
  rw [pt_eq_iff]
  constructor
  · rintro (h | h)
    · exact ⟨h.1, frac_injective h.2⟩
    · exact absurd h.1 (frac_ne_zero m)
  · rintro ⟨rfl, rfl⟩
    exact .inl ⟨rfl, rfl⟩

theorem star_cases (x : Star) : x = p ∨ ∃ k n, x = pt k (frac n) := by
  obtain ⟨⟨k, s⟩, rfl⟩ := Quotient.exists_rep x
  rcases S_cases s with rfl | ⟨n, rfl⟩
  · exact .inl (pt_zero k)
  · exact .inr ⟨k, n, rfl⟩

/-- A set is open in the star if and only if its part in each arm is open. -/
theorem isOpen_star (U : Set Star) : IsOpen U ↔ ∀ k, IsOpen (pt k ⁻¹' U) :=
  isOpen_sigma_iff (s := Quotient.mk glue ⁻¹' U)

theorem isOpen_of_mem {U : Set Star} (h : p ∈ U) :
    IsOpen U ↔ ∀ k, {n | pt k (frac n) ∉ U}.Finite := by
  rw [isOpen_star]
  exact forall_congr' fun k => (isOpen_S _).2 (by rw [mem_preimage, pt_zero]; exact h)

theorem isOpen_of_notMem {U : Set Star} (h : p ∉ U) : IsOpen U :=
  (isOpen_star U).2 fun k => (isOpen_S _).1 (by rw [mem_preimage, pt_zero]; exact h)

/-- Take one point out of the `k`-th set, in the `k`-th arm. -/
theorem star_no_local_base : ¬ HasCountableLocalBase inferInstance p := by
  intro h
  obtain ⟨B, hB, hU⟩ := (listed p).1 h
  have hex : ∀ k : ℕ, ∃ n, pt (Nat.succPNat k) (frac n) ∈ B k := fun k => by
    by_contra! hno
    obtain ⟨ho, hp⟩ := hB _ ⟨k, rfl⟩
    exact infinite_univ (((isOpen_of_mem hp).1 ho (Nat.succPNat k)).subset fun n _ => hno n)
  choose c hc using hex
  have hp : p ∈ {x | ∀ k, x ≠ pt (Nat.succPNat k) (frac (c k))} := fun k => (pt_frac_ne _ _).symm
  have ho : IsOpen {x | ∀ k, x ≠ pt (Nat.succPNat k) (frac (c k))} := by
    refine (isOpen_of_mem hp).2 fun l => (finite_singleton (c l.natPred)).subset fun n hn => ?_
    simp only [mem_ofPred_eq, not_forall, not_not] at hn
    obtain ⟨k, hk⟩ := hn
    obtain ⟨rfl, rfl⟩ := pt_frac_inj.1 hk
    simp
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hU _ ho hp
  exact hk (hc k) k rfl

/-- Infinitely many points of one arm contain a sequence that converges to `p`. -/
theorem star_seq {B : Set Star} {x : Star} (hx : x ∈ closure B) :
    ∃ a : ℕ → Star, (∀ n, a n ∈ B) ∧ ConvergesTo a x := by
  by_cases hB : x ∈ B
  · exact ⟨fun _ => x, fun _ => hB, converges_of_eq _ ⟨0, fun _ _ => rfl⟩⟩
  have touch := (mem_closure_iff_open B x).1 hx
  obtain rfl : x = p := by
    by_contra hne
    obtain ⟨y, rfl, hy⟩ := touch {x} (isOpen_of_notMem fun h => hne h.symm) rfl
    exact hB hy
  obtain ⟨k, hk⟩ : ∃ k, {n | pt k (frac n) ∈ B}.Infinite := by
    by_contra! hno
    obtain ⟨y, hy, hyB⟩ := touch Bᶜ ((isOpen_of_mem hB).2 fun k => by
      simpa using hno k) hB
    exact hy hyB
  have hlarge : ∀ j : ℕ, ∃ n : ℕ+, j < (n : ℕ) ∧ pt k (frac n) ∈ B := fun j => by
    obtain ⟨n, hn, hj⟩ := hk.exists_notMem_finite (finite_Icc 1 (Nat.succPNat j))
    refine ⟨n, ?_, hn⟩
    by_contra hle
    exact hj ⟨n.pos, PNat.coe_le_coe _ _ |>.1 ((not_lt.1 hle).trans (Nat.le_succ j))⟩
  choose c hc hcB using hlarge
  refine ⟨fun j => pt k (frac (c j)), hcB, fun U hU hp => ?_⟩
  obtain ⟨M, hM⟩ := (((isOpen_of_mem hp).1 hU k).image fun n : ℕ+ => (n : ℕ)).bddAbove
  refine ⟨M, fun j hj => ?_⟩
  by_contra hout
  exact absurd (hM ⟨c j, hout, rfl⟩) (not_le.2 (hj.trans_lt (hc j)))

/-! ### Finitely many lamps -/

/-- The pictures with finitely many lamps on. -/
def F : Set (ℝ → Bool) := {x | {t | x t = true}.Finite}

/-- The set of all limits of sequences in `B`. -/
def limits {X : Type*} [TopologicalSpace X] (B : Set X) : Set X :=
  {x | ∃ a : ℕ → X, (∀ n, a n ∈ B) ∧ ConvergesTo a x}

theorem F_subset : F ⊆ A := fun _ hx => Set.Finite.countable hx

theorem subset_limits {X : Type*} [TopologicalSpace X] (B : Set X) : B ⊆ limits B :=
  fun x hx => ⟨fun _ => x, fun _ => hx, converges_of_eq _ ⟨0, fun _ _ => rfl⟩⟩

theorem closure_F : closure F = univ := by
  refine eq_univ_of_forall fun x => (mem_closure_iff_open F x).2 fun U hU hx => ?_
  obtain ⟨s, hs⟩ := (isOpen_iff U).1 hU x hx
  refine ⟨picture fun t => t ∈ s ∧ x t = true, hs _ fun t ht => ?_, ?_⟩
  · rw [Bool.eq_iff_iff, picture_true]
    exact and_iff_right ht
  · exact s.finite_toSet.subset fun t ht => (picture_true.1 ht).1

theorem limits_A : limits A = A :=
  Subset.antisymm (fun _ ⟨_, ha, hx⟩ => limit_mem ha hx) (subset_limits A)

/-- Switch on the lamps of a list one after the other. -/
theorem A_subset : A ⊆ limits F := by
  intro x hx
  rcases eq_empty_or_nonempty {t | x t = true} with h | h
  · exact subset_limits F (show {t | x t = true}.Finite from h ▸ finite_empty)
  obtain ⟨e, he⟩ := Set.Countable.exists_eq_range hx h
  refine ⟨fun n => picture fun t => ∃ k ≤ n, e k = t, fun n => ?_,
    (converges_iff _ _).2 fun t => ?_⟩
  · refine ((finite_Iic n).image e).subset fun t ht => ?_
    obtain ⟨k, hk, hkt⟩ := picture_true.1 ht
    exact ⟨k, hk, hkt⟩
  · by_cases ht : x t = true
    · obtain ⟨k, hk⟩ : t ∈ range e := he ▸ ht
      exact ⟨k, fun n hn => (picture_true.2 ⟨k, hn, hk⟩).trans ht.symm⟩
    · refine ⟨0, fun n _ => (picture_false.2 ?_).trans (Bool.eq_false_iff.2 ht).symm⟩
      rintro ⟨k, _, rfl⟩
      exact ht (he.symm.subset ⟨k, rfl⟩)

theorem limits_F : limits F = A :=
  Subset.antisymm (fun _ ⟨_, ha, hx⟩ => limit_mem (fun n => F_subset (ha n)) hx) A_subset

/-- The claim `m4`. -/
theorem certificate :
    -- (1) all zeros become the point `p`, and no other points are glued
    ((∀ k, pt k zero = p) ∧ (∀ x, x = p ∨ ∃ k n, x = pt k (frac n)) ∧
      (∀ k n, pt k (frac n) ≠ p) ∧
      ∀ k l m n, pt k (frac m) = pt l (frac n) ↔ k = l ∧ m = n) ∧
    -- the open sets of the star
    (∀ U : Set Star, (p ∈ U → (IsOpen U ↔ ∀ k, {n | pt k (frac n) ∉ U}.Finite)) ∧
      (p ∉ U → IsOpen U)) ∧
    -- `p` has no countable local base, and still sequences find every closure
    ¬ HasCountableLocalBase inferInstance p ∧
    (∀ (B : Set Star) (x : Star),
      x ∈ closure B ↔ ∃ a : ℕ → Star, (∀ n, a n ∈ B) ∧ ConvergesTo a x) ∧
    -- (2) finitely many lamps
    closure F = univ ∧ limits F = A ∧ limits A = A :=
  ⟨⟨pt_zero, star_cases, pt_frac_ne, fun _ _ _ _ => pt_frac_inj⟩,
    fun _ => ⟨isOpen_of_mem, isOpen_of_notMem⟩, star_no_local_base,
    fun _ _ => ⟨star_seq, fun ⟨_, ha, hx⟩ => mem_closure_of_seq ha hx⟩,
    closure_F, limits_F, limits_A⟩

end Arche.Developments.SequencesSee.Claim4
