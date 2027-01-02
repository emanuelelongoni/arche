import Mathlib.GroupTheory.FreeGroup.Center
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.Tactic
import TauCeti.GroupTheory.FreeGroup.MaximalRoot.Basic

/-! # A free group with a central element

Certificate for `grp.letters.central-element`, a proof of `grp.free.centralisers-cyclic`. An element
is a proper power if it is `h^k` with `k ≥ 2`; this is `TauCeti.IsProperPower`. The existence and
uniqueness of roots, part 1 of `grp.free.roots-in-free-groups`, is taken from TauCeti, whose
own proof goes by way of centralisers. The theorems on centralisers in that module and in Mathlib are
not used here. -/

namespace Arche.Lessons.Next.N2Letters.CentralElement
open Function Subgroup TauCeti

variable {F : Type*} [Group F]

/-- `r` is the root of `g`: it is not a proper power, and `g = r^k` with `k ≥ 1`. -/
def IsRoot (r g : F) : Prop := ¬IsProperPower r ∧ ∃ k : ℕ, 1 ≤ k ∧ g = r ^ k

/-- The powers of `t` are all the elements, and they are different: the group is infinite cyclic
with the generator `t`. -/
def Generates {C : Type*} [Group C] (t : C) : Prop := Bijective fun n : ℤ => t ^ n

/-- Step 1. A free group with a central element other than `e` has rank `1`. -/
lemma rank_one {C : Type*} [Group C] [IsFreeGroup C] {g : C} (hg : g ≠ 1) (cen : g ∈ center C) :
    ∃ t : C, Generates t := by
  classical
  let b := IsFreeGroup.basis C
  -- The rank is not `0`, since `C` is not trivial.
  have pos : Nonempty (IsFreeGroup.Generators C) := by
    by_contra c
    rw [not_nonempty_iff] at c
    exact hg (b.repr.injective (Subsingleton.elim _ _))
  -- The rank is not `2` or more, since then the centre would be trivial.
  have one : Subsingleton (IsFreeGroup.Generators C) := by
    rw [← not_nontrivial_iff_subsingleton]
    intro many
    have cen' : b.repr g ∈ center (FreeGroup (IsFreeGroup.Generators C)) := by
      rw [mem_center_iff] at cen ⊢
      intro x
      obtain ⟨y, rfl⟩ := b.repr.surjective x
      rw [← map_mul, ← map_mul, cen y]
    rw [FreeGroup.center_eq_bot_of_nontrivial, mem_bot] at cen'
    exact hg (b.repr.injective (cen'.trans (map_one _).symm))
  obtain ⟨x⟩ := pos
  have all (w : FreeGroup (IsFreeGroup.Generators C)) : w ∈ zpowers (FreeGroup.of x) := by
    have : closure (Set.range FreeGroup.of) ≤ zpowers (FreeGroup.of x) := by
      rw [closure_le]
      rintro _ ⟨y, rfl⟩
      rw [Subsingleton.elim y x]
      exact mem_zpowers _
    exact this (FreeGroup.closure_range_of (IsFreeGroup.Generators C) ▸ mem_top w)
  refine ⟨b.repr.symm (FreeGroup.of x), fun m n h => ?_, fun c => ?_⟩
  · simp only [← map_zpow] at h
    have e := b.repr.symm.injective h
    have : FreeGroup.of x ^ (m - n) = 1 := by rw [zpow_sub, e, mul_inv_cancel]
    have := congrArg FreeGroup.norm this
    rw [FreeGroup.norm_of_zpow, FreeGroup.norm_one] at this
    omega
  · obtain ⟨n, hn⟩ := mem_zpowers_iff.1 (all (b.repr c))
    exact ⟨n, by simp only [← map_zpow]; rw [hn, MulEquiv.symm_apply_apply]⟩

variable [IsFreeGroup F]

/-- Part 1 of the theorem on roots, cited. -/
lemma root_unique {g : F} (hg : g ≠ 1) : ∃! r, IsRoot r g := by
  obtain ⟨⟨r, k⟩, ⟨hk, e, np⟩, uniq⟩ := IsFreeGroup.exists_maximalRoot hg
  refine ⟨r, ⟨np, k, Nat.one_le_iff_ne_zero.2 hk, e.symm⟩, ?_⟩
  rintro s ⟨ns, l, hl, h⟩
  exact congrArg Prod.fst (uniq (s, l) ⟨Nat.one_le_iff_ne_zero.1 hl, h.symm, ns⟩)

/-- Step 1. The centraliser of `g ≠ e` is infinite cyclic. -/
lemma centraliser_cyclic {g : F} (hg : g ≠ 1) :
    ∃ t : F, (∀ x : F, x ∈ centralizer {g} ↔ ∃ n : ℤ, x = t ^ n) ∧
      Injective fun n : ℤ => t ^ n := by
  let c : centralizer {g} := ⟨g, mem_centralizer_singleton_iff.2 rfl⟩
  have hc : c ≠ 1 := fun e => hg (congrArg Subtype.val e)
  have cen : c ∈ center (centralizer {g}) := mem_center_iff.2 fun x =>
    Subtype.ext (mem_centralizer_singleton_iff.1 x.2)
  obtain ⟨t, inj, sur⟩ := rank_one hc cen
  refine ⟨t, fun x => ⟨fun hx => ?_, ?_⟩, fun m n h => inj (Subtype.ext (by simpa using h))⟩
  · obtain ⟨n, hn⟩ := sur ⟨x, hx⟩
    exact ⟨n, by simpa using (congrArg Subtype.val hn).symm⟩
  · rintro ⟨n, rfl⟩
    exact zpow_mem t.2 n

omit [IsFreeGroup F] in
/-- Step 2, for a generator `t` of the centraliser with `g = t^k` and `k ≥ 1`: the generator is not
a proper power, so it is the root of `g`. -/
lemma generator_root {g t : F} (all : ∀ x : F, x ∈ centralizer {g} ↔ ∃ n : ℤ, x = t ^ n)
    (inj : Injective fun n : ℤ => t ^ n) {k : ℕ} (hk : 1 ≤ k) (h : g = t ^ k) : IsRoot t g := by
  refine ⟨?_, k, hk, h⟩
  rintro ⟨s, m, hm, e⟩
  have com : s * g = g * s := by
    rw [h, e, ← pow_mul]
    exact (Commute.self_pow s _).eq
  obtain ⟨j, hj⟩ := (all s).1 (mem_centralizer_singleton_iff.2 com)
  have : (j * m : ℤ) = 1 := inj (by
    change t ^ (j * m : ℤ) = t ^ (1 : ℤ)
    rw [zpow_mul, ← hj, zpow_natCast, ← e, zpow_one])
  have : (m : ℤ) ∣ 1 := ⟨j, by rw [mul_comm]; exact this.symm⟩
  have := Int.le_of_dvd one_pos this
  omega

/-- Step 2. The centraliser of `g` consists of the different powers of its root. -/
theorem centraliser {g r : F} (hg : g ≠ 1) (hr : IsRoot r g) :
    (∀ x : F, x ∈ centralizer {g} ↔ ∃ n : ℤ, x = r ^ n) ∧ Injective fun n : ℤ => r ^ n := by
  obtain ⟨t, all, inj⟩ := centraliser_cyclic hg
  obtain ⟨k, hk⟩ := (all g).1 (mem_centralizer_singleton_iff.2 rfl)
  have ne : k ≠ 0 := by rintro rfl; exact hg (by simpa using hk)
  -- After replacing `t` by `t⁻¹` if necessary, `k ≥ 1`.
  obtain ⟨t, all, inj, k, hk, h⟩ : ∃ t : F, (∀ x : F, x ∈ centralizer {g} ↔ ∃ n : ℤ, x = t ^ n) ∧
      (Injective fun n : ℤ => t ^ n) ∧ ∃ k : ℕ, 1 ≤ k ∧ g = t ^ k := by
    rcases lt_or_gt_of_ne ne with neg | pos
    · refine ⟨t⁻¹, fun x => (all x).trans ⟨?_, ?_⟩, fun m n e => ?_, k.natAbs, by omega, ?_⟩
      · rintro ⟨n, rfl⟩; exact ⟨-n, by simp⟩
      · rintro ⟨n, rfl⟩; exact ⟨-n, by simp⟩
      · have : -m = -n := inj (by simpa [zpow_neg, inv_zpow] using e)
        omega
      · rw [← zpow_natCast, inv_zpow', hk]
        congr 1; omega
    · refine ⟨t, all, inj, k.natAbs, by omega, ?_⟩
      rw [← zpow_natCast, hk]
      congr 1; omega
  obtain rfl := (root_unique hg).unique hr (generator_root all inj hk h)
  exact ⟨all, inj⟩

omit [IsFreeGroup F] in
/-- Step 3. If `r` is not a proper power, neither is `r⁻¹`. -/
lemma inverse {r : F} (h : ¬IsProperPower r) : ¬IsProperPower r⁻¹ := by
  rintro ⟨s, m, hm, e⟩
  exact h ⟨s⁻¹, m, hm, by rw [inv_pow, ← e, inv_inv]⟩

/-- Step 3, consequence 1. -/
theorem commute_iff {u v r s : F} (hu : u ≠ 1) (hv : v ≠ 1) (hr : IsRoot r u) (hs : IsRoot s v) :
    u * v = v * u ↔ s = r ∨ s = r⁻¹ := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := ((centraliser hu hr).1 v).1 (mem_centralizer_singleton_iff.2 h.symm)
    have ne : j ≠ 0 := by rintro rfl; exact hv (by simpa using hj)
    rcases lt_or_gt_of_ne ne with neg | pos
    · refine .inr ((root_unique hv).unique hs ⟨inverse hr.1, j.natAbs, by omega, ?_⟩)
      rw [← zpow_natCast, inv_zpow', hj]
      congr 1; omega
    · refine .inl ((root_unique hv).unique hs ⟨hr.1, j.natAbs, by omega, ?_⟩)
      rw [← zpow_natCast, hj]
      congr 1; omega
  · obtain ⟨-, k, -, rfl⟩ := hr
    obtain ⟨-, l, -, rfl⟩ := hs
    rintro (rfl | rfl)
    · exact ((Commute.refl s).pow_pow k l).eq
    · exact ((Commute.refl r).inv_right.pow_pow k l).eq

/-- Step 3. The relation that the root of `v` is the root of `u` or its inverse. -/
def SameRoot (u v : {x : F // x ≠ 1}) : Prop :=
  ∃ r s, IsRoot r u.1 ∧ IsRoot s v.1 ∧ (s = r ∨ s = r⁻¹)

lemma sameRoot_equivalence : Equivalence (SameRoot (F := F)) where
  refl u := by
    obtain ⟨r, hr, -⟩ := root_unique u.2
    exact ⟨r, r, hr, hr, .inl rfl⟩
  symm := by
    rintro u v ⟨r, s, hr, hs, h⟩
    exact ⟨s, r, hs, hr, h.imp Eq.symm fun e => by rw [e, inv_inv]⟩
  trans := by
    rintro u v w ⟨r, s, hr, hs, h⟩ ⟨s', q, hs', hq, h'⟩
    obtain rfl := (root_unique v.2).unique hs hs'
    refine ⟨r, q, hr, hq, ?_⟩
    rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp

/-- `grp.letters.central-element`, which proves `grp.free.centralisers-cyclic`. In a free group every
`g ≠ e` has exactly one root `r`, and the centraliser of `g` is `⟨r⟩`, the set of the powers of `r`,
an infinite cyclic group. Two elements other than `e` commute if and only if the root of one is the
root of the other or its inverse. Commuting is an equivalence relation on the elements other than
`e`. -/
theorem centralisers_cyclic (F : Type*) [Group F] [IsFreeGroup F] :
    (∀ g : F, g ≠ 1 → (∃! r, IsRoot r g) ∧ ∀ r, IsRoot r g →
      centralizer {g} = zpowers r ∧ (centralizer {g} : Set F) = {x | ∃ i : ℤ, x = r ^ i} ∧
        ∃ e : Multiplicative ℤ ≃* centralizer {g}, ∀ i : ℤ, (e (.ofAdd i) : F) = r ^ i) ∧
    (∀ u v r s : F, u ≠ 1 → v ≠ 1 → IsRoot r u → IsRoot s v →
      (u * v = v * u ↔ r = s ∨ r = s⁻¹)) ∧
    Equivalence fun u v : {x : F // x ≠ 1} => u.1 * v.1 = v.1 * u.1 := by
  refine ⟨fun g hg => ⟨root_unique hg, fun r hr => ?_⟩, fun u v r s hu hv hr hs => ?_, ?_⟩
  · obtain ⟨all, inj⟩ := centraliser hg hr
    refine ⟨?_, Set.ext all, ?_⟩
    · ext x
      rw [all, mem_zpowers_iff]
      exact exists_congr fun _ => eq_comm
    · let f : Multiplicative ℤ →* centralizer {g} :=
        (zpowersHom F r).codRestrict _ fun i => (all _).2 ⟨i.toAdd, rfl⟩
      have hf : Bijective f := by
        refine ⟨fun m n h => ?_, fun x => ?_⟩
        · exact Multiplicative.toAdd.injective (inj (congrArg Subtype.val h))
        · obtain ⟨n, hn⟩ := (all x).1 x.2
          exact ⟨.ofAdd n, Subtype.ext hn.symm⟩
      exact ⟨MulEquiv.ofBijective f hf, fun i => rfl⟩
  · rw [eq_comm, commute_iff hv hu hs hr]
  · have same : (fun u v : {x : F // x ≠ 1} => u.1 * v.1 = v.1 * u.1) = SameRoot := by
      ext u v
      obtain ⟨r, hr, ur⟩ := root_unique u.2
      obtain ⟨s, hs, us⟩ := root_unique v.2
      rw [commute_iff u.2 v.2 hr hs]
      constructor
      · exact fun h => ⟨r, s, hr, hs, h⟩
      · rintro ⟨r', s', hr', hs', h⟩
        rwa [ur r' hr', us s' hs'] at h
    rw [same]
    exact sameRoot_equivalence

end Arche.Lessons.Next.N2Letters.CentralElement
