import Arche.Lessons.First.G1Affine.Meet
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

set_option autoImplicit false

namespace Arche.Developments.WhenFlatsMeet.Claim9

/-!
Certificate for the claim `m9` of `dev.geo.affine.meet.when-flats-meet`, the problem "Two by two is not
enough". `flat P W` is the flat `P + W`, defined in the certificate of `geo.affine.meet`.
-/

open Module Arche.Lessons.First.G1Affine.Meet

section Remainders

/-- The rule about `gcd` and `lcm`, checked for each prime. It holds also if some of the numbers
are 0. -/
theorem gcd_lcm (a b c : ℕ) :
    Nat.gcd (Nat.lcm a b) c = Nat.lcm (Nat.gcd a c) (Nat.gcd b c) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [Nat.lcm_eq_left (Nat.gcd_dvd_right b c)]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [Nat.lcm_eq_right (Nat.gcd_dvd_right a c)]
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  have h1 := (Nat.lcm_pos ha hb).ne'
  have h2 := (Nat.gcd_pos_of_pos_left c ha).ne'
  have h3 := (Nat.gcd_pos_of_pos_left c hb).ne'
  refine Nat.eq_of_factorization_eq (Nat.gcd_pos_of_pos_right _ hc).ne' (Nat.lcm_ne_zero h2 h3) ?_
  intro p
  rw [Nat.factorization_gcd h1 hc.ne', Nat.factorization_lcm ha.ne' hb.ne',
    Nat.factorization_lcm h2 h3, Nat.factorization_gcd ha.ne' hc.ne',
    Nat.factorization_gcd hb.ne' hc.ne']
  exact inf_sup_right _ _ _

/-- A number divisible by `gcd(a, c)` and by `gcd(b, c)` is divisible by `gcd(lcm(a, b), c)`. -/
theorem gcd_lcm_dvd {a b c z : ℤ} (h1 : (a.gcd c : ℤ) ∣ z) (h2 : (b.gcd c : ℤ) ∣ z) :
    (((a.lcm b : ℕ) : ℤ).gcd c : ℤ) ∣ z := by
  have h := gcd_lcm a.natAbs b.natAbs c.natAbs
  have e : ((a.lcm b : ℕ) : ℤ).gcd c = Nat.lcm (a.gcd c) (b.gcd c) := h
  rw [e, Int.natCast_dvd]
  exact Nat.lcm_dvd (Int.natCast_dvd.1 h1) (Int.natCast_dvd.1 h2)

/-- For subgroups of the whole numbers the sum distributes over the intersection. -/
theorem distrib (U W Z : AddSubgroup ℤ) : (U ⊓ W) ⊔ Z = (U ⊔ Z) ⊓ (W ⊔ Z) := by
  obtain ⟨a, rfl⟩ := U.isAddCyclic_iff_exists_zmultiples_eq.1 U.isAddCyclic
  obtain ⟨b, rfl⟩ := W.isAddCyclic_iff_exists_zmultiples_eq.1 W.isAddCyclic
  obtain ⟨c, rfl⟩ := Z.isAddCyclic_iff_exists_zmultiples_eq.1 Z.isAddCyclic
  refine le_antisymm (le_inf (sup_le_sup_right inf_le_left _) (sup_le_sup_right inf_le_right _)) ?_
  intro z hz
  obtain ⟨h1, h2⟩ := AddSubgroup.mem_inf.1 hz
  rw [Int.zmultiples_sup, Int.mem_zmultiples_iff] at h1 h2
  rw [Int.zmultiples_inf, Int.zmultiples_sup, Int.mem_zmultiples_iff]
  exact gcd_lcm_dvd h1 h2

/-- The set `r + aℤ`. -/
def progression (r a : ℤ) : Set ℤ := {x | ∃ k : ℤ, x = r + a * k}

theorem mem_progression {r a x : ℤ} : x ∈ progression r a ↔ a ∣ x - r :=
  exists_congr fun k => by rw [sub_eq_iff_eq_add']

/-- `r + aℤ` and `t + cℤ` have a common element only if `gcd(a, c)` divides `r - t`. -/
theorem gcd_dvd_of_meet {r t a c : ℤ} (h : (progression r a ∩ progression t c).Nonempty) :
    (a.gcd c : ℤ) ∣ r - t := by
  obtain ⟨x, h1, h2⟩ := h
  have h3 := dvd_sub ((Int.gcd_dvd_right a c).trans (mem_progression.1 h2))
    ((Int.gcd_dvd_left a c).trans (mem_progression.1 h1))
  rwa [sub_sub_sub_cancel_left] at h3

/-- The solution of part 2: let `x` be a common element of the first two sets, with the intersection
`x + mℤ`, `m = lcm(a, b)`. It meets `t + cℤ`, because `gcd(m, c)` divides `x - t`. -/
theorem three_meet {a b c r s t : ℤ} (hAB : (progression r a ∩ progression s b).Nonempty)
    (hAC : (progression r a ∩ progression t c).Nonempty)
    (hBC : (progression s b ∩ progression t c).Nonempty) :
    (progression r a ∩ progression s b ∩ progression t c).Nonempty := by
  obtain ⟨x, hxA, hxB⟩ := hAB
  have h1 : (a.gcd c : ℤ) ∣ x - t := gcd_dvd_of_meet (by
    obtain ⟨y, hy, hy'⟩ := hAC
    refine ⟨y, mem_progression.2 ?_, hy'⟩
    simpa using dvd_sub (mem_progression.1 hy) (mem_progression.1 hxA))
  have h2 : (b.gcd c : ℤ) ∣ x - t := gcd_dvd_of_meet (by
    obtain ⟨y, hy, hy'⟩ := hBC
    refine ⟨y, mem_progression.2 ?_, hy'⟩
    simpa using dvd_sub (mem_progression.1 hy) (mem_progression.1 hxB))
  have h3 := gcd_lcm_dvd h1 h2
  -- so `x - t = m i + c j`
  rw [← Int.mem_zmultiples_iff, ← Int.zmultiples_sup, AddSubgroup.mem_sup] at h3
  obtain ⟨u, hu, v, hv, huv⟩ := h3
  rw [Int.mem_zmultiples_iff] at hu hv
  have ha : a ∣ u := (Int.dvd_lcm_left a b).trans hu
  have hb : b ∣ u := (Int.dvd_lcm_right a b).trans hu
  refine ⟨x - u, ⟨mem_progression.2 ?_, mem_progression.2 ?_⟩, mem_progression.2 ?_⟩
  · rw [sub_right_comm]; exact dvd_sub (mem_progression.1 hxA) ha
  · rw [sub_right_comm]; exact dvd_sub (mem_progression.1 hxB) hb
  · rwa [sub_right_comm, ← huv, add_sub_cancel_left]

end Remainders

section Lines

/-- Two different lines through 0 in a plane meet only in 0 and span the plane. -/
theorem two_lines {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (hV : finrank K V = 2)
    {U W : Submodule K V} (hU : finrank K U = 1) (hW : finrank K W = 1) (h : U ≠ W) :
    U ⊓ W = ⊥ ∧ U ⊔ W = ⊤ := by
  have : FiniteDimensional K V := .of_finrank_pos (by omega)
  have h1 := Submodule.finrank_lt_finrank_of_lt (right_lt_sup.2 fun hle : U ≤ W =>
    h (Submodule.eq_of_le_of_finrank_eq hle (hU.trans hW.symm)))
  have h2 := Submodule.finrank_le (U ⊔ W)
  have h3 := finrank_sum U W
  exact ⟨Submodule.finrank_eq_zero.1 (by omega), Submodule.eq_top_of_finrank_eq (by omega)⟩

/-- A line of the real plane: a flat of dimension 1. -/
def IsLine (F : Set (ℝ × ℝ)) : Prop :=
  ∃ (P : ℝ × ℝ) (W : Submodule ℝ (ℝ × ℝ)), finrank ℝ W = 1 ∧ F = flat P W

theorem isLine_of {F : Set (ℝ × ℝ)} (P v : ℝ × ℝ) (hv : v ≠ 0)
    (h : ∀ p, p ∈ F ↔ ∃ t : ℝ, t • v = p - P) : IsLine F := by
  refine ⟨P, ℝ ∙ v, finrank_span_singleton hv, ?_⟩
  ext p
  rw [h, mem_flat, Submodule.mem_span_singleton]
  rfl

/-- The sides of the triangle with the corners `(0, 0)`, `(1, 0)`, `(0, 1)`, continued to lines. -/
theorem triangle : ∃ A B C : Set (ℝ × ℝ), IsLine A ∧ IsLine B ∧ IsLine C ∧
    (A ∩ B).Nonempty ∧ (A ∩ C).Nonempty ∧ (B ∩ C).Nonempty ∧ A ∩ B ∩ C = ∅ := by
  refine ⟨{p | p.1 = 0}, {p | p.2 = 0}, {p | p.1 + p.2 = 1},
    isLine_of (0, 0) (0, 1) (by simp) ?_, isLine_of (0, 0) (1, 0) (by simp) ?_,
    isLine_of (1, 0) (-1, 1) (by simp) ?_,
    ⟨(0, 0), rfl, rfl⟩, ⟨(0, 1), rfl, zero_add 1⟩, ⟨(1, 0), rfl, add_zero 1⟩, ?_⟩
  · rintro ⟨x, y⟩
    simp [eq_comm]
  · rintro ⟨x, y⟩
    simp [eq_comm]
  · rintro ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk, Prod.mk.injEq]
    exact ⟨fun h => ⟨y, by linarith, by ring⟩, by rintro ⟨t, h1, h2⟩; linarith⟩
  · refine Set.eq_empty_of_forall_notMem ?_
    rintro ⟨x, y⟩ ⟨⟨h1, h2⟩, h3⟩
    simp only [Set.mem_ofPred_eq] at h1 h2 h3
    linarith

end Lines

/-- The claim `m9`. -/
theorem certificate :
    -- three lines in the real plane, any two with a common point, but not all three
    (∃ A B C : Set (ℝ × ℝ), IsLine A ∧ IsLine B ∧ IsLine C ∧
      (A ∩ B).Nonempty ∧ (A ∩ C).Nonempty ∧ (B ∩ C).Nonempty ∧ A ∩ B ∩ C = ∅) ∧
    -- the sets `r + aℤ`, `s + bℤ`, `t + cℤ`
    (∀ a b c r s t : ℤ, 0 < a → 0 < b → 0 < c →
      (progression r a ∩ progression s b).Nonempty →
      (progression r a ∩ progression t c).Nonempty →
      (progression s b ∩ progression t c).Nonempty →
      (progression r a ∩ progression s b ∩ progression t c).Nonempty) ∧
    (∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      Nat.gcd (Nat.lcm a b) c = Nat.lcm (Nat.gcd a c) (Nat.gcd b c)) ∧
    (∀ U W Z : AddSubgroup ℤ, (U ⊓ W) ⊔ Z = (U ⊔ Z) ⊓ (W ⊔ Z)) ∧
    -- three different lines through 0 in a plane over any field
    ∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V], finrank K V = 2 →
      ∀ U W Z : Submodule K V, finrank K U = 1 → finrank K W = 1 → finrank K Z = 1 →
        U ≠ W → U ≠ Z → W ≠ Z → (U ⊓ W) ⊔ Z = Z ∧ (U ⊔ Z) ⊓ (W ⊔ Z) = ⊤ ∧ Z ≠ ⊤ := by
  refine ⟨triangle, fun a b c r s t _ _ _ => three_meet, fun a b c _ _ _ => gcd_lcm a b c, distrib,
    fun K V _ _ _ hV U W Z hU hW hZ h1 h2 h3 => ⟨?_, ?_, ?_⟩⟩
  · rw [(two_lines hV hU hW h1).1, bot_sup_eq]
  · rw [(two_lines hV hU hZ h2).2, (two_lines hV hW hZ h3).2, inf_top_eq]
  · rintro rfl
    rw [finrank_top] at hZ
    omega

end Arche.Developments.WhenFlatsMeet.Claim9
