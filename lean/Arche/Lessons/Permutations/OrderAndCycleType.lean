import Mathlib
import Arche.Lessons.Permutations.Cycles
import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes

namespace Arche.Lessons.Permutations.OrderAndCycleType

section

open Equiv

section CycleCoordinates

variable {X : Type*} {k : ℕ}
variable (c : Perm X) (a : ZMod k ↪ X)
variable (advance : ∀ i, c (a i) = a (i + 1))

include advance in
theorem orderCycleTypeNatPowerAtEntry (j : ℕ) (i : ZMod k) :
    (c ^ j) (a i) = a (i + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Perm.mul_apply, ih, advance, Nat.cast_succ, add_assoc]

include advance in
theorem orderCycleTypeZPowerAtEntry (j : ℤ) (i : ZMod k) :
    (c ^ j) (a i) = a (i + j) := by
  obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg j
  · rw [hn, zpow_natCast, Int.cast_natCast, orderCycleTypeNatPowerAtEntry c a advance]
  · rw [hn, zpow_neg, zpow_natCast, Int.cast_neg, Int.cast_natCast]
    apply (c ^ n).injective
    change (c ^ n) ((c ^ n).symm (a i)) = (c ^ n) (a (i + -(n : ZMod k)))
    rw [Equiv.apply_symm_apply, orderCycleTypeNatPowerAtEntry c a advance]
    congr 1
    abel

theorem orderCycleTypeZPowerOutside (x : X) (outside : x ∉ Set.range a)
    (fixes : ∀ z ∉ Set.range a, c z = z) (j : ℤ) : (c ^ j) x = x := by
  have mem : c ∈ MulAction.stabilizer (Perm X) x := fixes x outside
  exact (MulAction.stabilizer (Perm X) x).zpow_mem mem j

include advance in
theorem orderCycleTypeZPowerOneIff (fixes : ∀ z ∉ Set.range a, c z = z) (j : ℤ) :
    c ^ j = 1 ↔ (k : ℤ) ∣ j := by
  constructor
  · intro h
    have e := congrArg (fun p : Perm X => p (a 0)) h
    rw [orderCycleTypeZPowerAtEntry c a advance] at e
    have z : (j : ZMod k) = 0 := by
      exact a.injective (by simpa only [zero_add, Perm.one_apply] using e)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd j k).mp z
  · intro h
    have z := (ZMod.intCast_zmod_eq_zero_iff_dvd j k).mpr h
    apply Equiv.ext
    intro x
    by_cases hx : x ∈ Set.range a
    · obtain ⟨i, rfl⟩ := hx
      rw [orderCycleTypeZPowerAtEntry c a advance, z, add_zero]
      rfl
    · exact orderCycleTypeZPowerOutside c a x hx fixes j

include advance in
theorem orderCycleTypeLengthIsOrder [NeZero k] (fixes : ∀ z ∉ Set.range a, c z = z) :
    orderOf c = k := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  apply (orderOf_eq_iff hk).mpr
  constructor
  · rw [← zpow_natCast]
    exact (orderCycleTypeZPowerOneIff c a advance fixes k).mpr dvd_rfl
  · intro n lt positive h
    have z : c ^ (n : ℤ) = 1 := by rwa [zpow_natCast]
    have divides := (orderCycleTypeZPowerOneIff c a advance fixes n).mp z
    exact (Nat.not_dvd_of_pos_of_lt positive lt) (Int.natCast_dvd_natCast.mp divides)

end CycleCoordinates

section CyclicResidues

variable (k : ℕ) [NeZero k] (m : ℤ)

def orderCycleTypeGcd : ℕ := (k : ℤ).gcd m

theorem orderCycleTypeGcdPos : 0 < orderCycleTypeGcd k m :=
  Int.gcd_pos_of_ne_zero_left m (by exact_mod_cast NeZero.ne k)

omit [NeZero k] in
theorem orderCycleTypeGcdDvd : orderCycleTypeGcd k m ∣ k :=
  Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left k m)

omit [NeZero k] in
/-- The two subgroup inclusions use divisibility and the integer Bézout identity. -/
theorem orderCycleTypeZMultiplesGcd :
    AddSubgroup.zmultiples (m : ZMod k) =
      AddSubgroup.zmultiples (orderCycleTypeGcd k m : ZMod k) := by
  apply le_antisymm
  · rw [AddSubgroup.zmultiples_le]
    obtain ⟨q, hq⟩ := Int.gcd_dvd_right (k : ℤ) m
    apply AddSubgroup.mem_zmultiples_iff.mpr
    refine ⟨q, ?_⟩
    have eq := congrArg (fun x : ℤ => (x : ZMod k)) hq
    simpa [orderCycleTypeGcd, zsmul_eq_mul, mul_comm] using eq.symm
  · rw [AddSubgroup.zmultiples_le]
    have identity := congrArg (fun x : ℤ => (x : ZMod k)) (Int.gcd_eq_gcd_ab (k : ℤ) m)
    have h : (orderCycleTypeGcd k m : ZMod k) = (Int.gcdB (k : ℤ) m) • (m : ZMod k) := by
      simpa [orderCycleTypeGcd, mul_comm, zsmul_eq_mul] using identity
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨_, h.symm⟩

/-- Cancel the gcd from both factors, then use the reduced Bézout identity. -/
theorem orderCycleTypeDividesMultiple (j : ℤ) :
    (k : ℤ) ∣ j * m ↔ ((k / orderCycleTypeGcd k m : ℕ) : ℤ) ∣ j := by
  let d : ℤ := orderCycleTypeGcd k m
  let K : ℤ := (k / orderCycleTypeGcd k m : ℕ)
  let M : ℤ := m / d
  have hd : d ≠ 0 := by
    dsimp [d]
    exact_mod_cast (orderCycleTypeGcdPos k m).ne'
  have hk : d * K = (k : ℤ) := by
    rw [mul_comm]
    dsimp [K, d]
    exact_mod_cast Nat.div_mul_cancel (orderCycleTypeGcdDvd k m)
  have hm : d * M = m := (mul_comm _ _).trans (Int.ediv_mul_cancel (Int.gcd_dvd_right k m))
  have red : IsCoprime K M := by
    refine ⟨Int.gcdA k m, Int.gcdB k m, ?_⟩
    apply mul_left_cancel₀ hd
    calc
      d * ((Int.gcdA k m) * K + (Int.gcdB k m) * M) =
          d * K * Int.gcdA k m + d * M * Int.gcdB k m := by ring
      _ = d * 1 := by rw [hk, hm, mul_one]; exact (Int.gcd_eq_gcd_ab k m).symm
  change (k : ℤ) ∣ j * m ↔ K ∣ j
  rw [← hk, ← hm, show j * (d * M) = d * (j * M) by ring, Int.mul_dvd_mul_iff_left hd]
  exact ⟨fun h => red.dvd_of_dvd_mul_right h, fun h => dvd_mul_of_dvd_left h M⟩

theorem orderCycleTypeTranslateReturn (i : ZMod k) (j : ℤ) :
    i + (j : ZMod k) * (m : ZMod k) = i ↔ ((k / orderCycleTypeGcd k m : ℕ) : ℤ) ∣ j := by
  have cancels (x : ZMod k) : i + x = i ↔ x = 0 := by
    constructor
    · intro h
      exact add_left_cancel (h.trans (add_zero i).symm)
    · rintro rfl
      exact add_zero i
  rw [cancels, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact orderCycleTypeDividesMultiple k m j

end CyclicResidues

end

section

open Equiv

section ResidueBlocks

variable (k : ℕ) [NeZero k] (m : ℤ)

def orderCycleTypeBlockLength : ℕ := k / orderCycleTypeGcd k m

theorem orderCycleTypeBlockLengthPos : 0 < orderCycleTypeBlockLength k m :=
  Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne k)) (orderCycleTypeGcdDvd k m))
    (orderCycleTypeGcdPos k m)

private def cycleResidueProjection :
    ZMod k →+* ZMod (orderCycleTypeGcd k m) :=
  ZMod.castHom (orderCycleTypeGcdDvd k m) _

omit [NeZero k] in
private theorem cycleResidueProjectionEqual (x y : ZMod k) :
    cycleResidueProjection k m y = cycleResidueProjection k m x ↔
      y - x ∈ AddSubgroup.zmultiples (m : ZMod k) := by
  rw [orderCycleTypeZMultiplesGcd, ← sub_eq_zero, ← map_sub]
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective (y - x)
  rw [← hz, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨q, hq⟩
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨q, ?_⟩
    have eq := congrArg (fun x : ℤ => (x : ZMod k)) hq
    simpa [zsmul_eq_mul, mul_comm] using eq.symm
  · rintro ⟨q, hq⟩
    have eq := congrArg (cycleResidueProjection k m) hq
    simp at eq
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd z _).mp eq.symm

def orderCycleTypeBlockEntry (x : Fin (orderCycleTypeGcd k m))
    (j : Fin (orderCycleTypeBlockLength k m)) : ZMod k :=
  x.val + (j.val : ZMod k) * (m : ZMod k)

theorem orderCycleTypeBlockEntryInjective (x : Fin (orderCycleTypeGcd k m)) :
    Function.Injective (orderCycleTypeBlockEntry k m x) := by
  intro i j h
  have he : (x.val : ZMod k) + ((i.val : ℤ) - j.val : ℤ) * (m : ZMod k) = x.val := by
    change (x.val : ZMod k) + (i.val : ZMod k) * (m : ZMod k) =
      (x.val : ZMod k) + (j.val : ZMod k) * (m : ZMod k) at h
    push_cast
    rw [sub_mul, ← add_sub_assoc, h, add_sub_cancel_right]
  obtain ⟨q, hq⟩ := (orderCycleTypeTranslateReturn k m x.val ((i.val : ℤ) - j.val)).mp he
  have hi : (i.val : ℤ) < (orderCycleTypeBlockLength k m : ℤ) := by exact_mod_cast i.isLt
  have hj : (j.val : ℤ) < (orderCycleTypeBlockLength k m : ℤ) := by exact_mod_cast j.isLt
  have hL : 0 < (orderCycleTypeBlockLength k m : ℤ) := by
    exact_mod_cast orderCycleTypeBlockLengthPos k m
  change (i.val : ℤ) - j.val = (orderCycleTypeBlockLength k m : ℤ) * q at hq
  have qzero : q = 0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · have hsmall := mul_le_mul_of_nonneg_left (show q ≤ -1 by omega) hL.le
      linarith
    · have hbig := mul_le_mul_of_nonneg_left (show 1 ≤ q by omega) hL.le
      linarith
  apply Fin.ext
  rw [qzero, mul_zero] at hq
  omega

omit [NeZero k] in
private theorem cycleResidueBlockEntryProjection (x : Fin (orderCycleTypeGcd k m))
    (j : Fin (orderCycleTypeBlockLength k m)) :
    cycleResidueProjection k m (orderCycleTypeBlockEntry k m x j) = x.val := by
  have zero : (m : ZMod (orderCycleTypeGcd k m)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd m _).mpr (Int.gcd_dvd_right k m)
  simp [orderCycleTypeBlockEntry, zero]

omit [NeZero k] in
private theorem cycleResidueBlockLabelInjective :
    Function.Injective (fun x : Fin (orderCycleTypeGcd k m) =>
      (x.val : ZMod (orderCycleTypeGcd k m))) := by
  intro x y he
  have eq := congrArg ZMod.val he
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at eq
  exact Fin.ext eq

/-- The representatives 0 through d-1 label disjoint blocks of k/d entries. -/
noncomputable def orderCycleTypeResidueBlocks :
    (Fin (orderCycleTypeGcd k m) × Fin (orderCycleTypeBlockLength k m)) ≃ ZMod k :=
  Equiv.ofBijective (fun p => orderCycleTypeBlockEntry k m p.1 p.2) (by
    constructor
    · rintro ⟨x, i⟩ ⟨y, j⟩ he
      change orderCycleTypeBlockEntry k m x i = orderCycleTypeBlockEntry k m y j at he
      have proj := congrArg (cycleResidueProjection k m) he
      rw [cycleResidueBlockEntryProjection, cycleResidueBlockEntryProjection] at proj
      have xy := cycleResidueBlockLabelInjective k m proj
      subst y
      exact congrArg (Prod.mk x) (orderCycleTypeBlockEntryInjective k m x he)
    · intro y
      let : NeZero (orderCycleTypeGcd k m) := ⟨(orderCycleTypeGcdPos k m).ne'⟩
      let r := cycleResidueProjection k m y
      let x : Fin (orderCycleTypeGcd k m) := ⟨r.val, ZMod.val_lt r⟩
      have hproj : cycleResidueProjection k m y = cycleResidueProjection k m (x.val : ZMod k) := by
        change r = cycleResidueProjection k m (r.val : ZMod k)
        rw [map_natCast, ZMod.natCast_zmod_val]
      obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp
        ((cycleResidueProjectionEqual k m (x.val : ZMod k) y).mp hproj)
      let L : ℤ := orderCycleTypeBlockLength k m
      have pos : 0 < L := by
        dsimp [L]
        exact_mod_cast orderCycleTypeBlockLengthPos k m
      have lo : 0 ≤ z % L := Int.emod_nonneg _ pos.ne'
      have hi : z % L < L := Int.emod_lt_of_pos _ pos
      have nat : ((z % L).toNat : ℤ) = z % L := Int.toNat_of_nonneg lo
      have bound : (z % L).toNat < orderCycleTypeBlockLength k m := by
        change z % L < (orderCycleTypeBlockLength k m : ℤ) at hi
        rw [← nat] at hi
        exact_mod_cast hi
      have wrap : (L : ZMod k) * (m : ZMod k) = 0 := by
        have h := (orderCycleTypeTranslateReturn k m 0 L).mpr dvd_rfl
        simpa only [zero_add] using h
      have normalized : (z : ZMod k) * (m : ZMod k) =
          ((z % L : ℤ) : ZMod k) * (m : ZMod k) := by
        have he := congrArg (fun x : ℤ => (x : ZMod k)) (Int.emod_add_mul_ediv z L)
        push_cast at he
        rw [← he, add_mul, mul_right_comm (L : ZMod k), wrap, zero_mul, add_zero]
      refine ⟨⟨x, (⟨(z % L).toNat, bound⟩ : Fin _)⟩, ?_⟩
      change (x.val : ZMod k) + ((z % L).toNat : ZMod k) * (m : ZMod k) = y
      have castNat : ((z % L).toNat : ZMod k) = ((z % L : ℤ) : ZMod k) := by
        exact (Int.cast_natCast _).symm.trans (congrArg (fun z : ℤ => (z : ZMod k)) nat)
      rw [castNat, ← normalized, ← zsmul_eq_mul, hz, add_sub_cancel])

end ResidueBlocks

end

section

open Equiv

section OrderByFactors

variable {X : Type*}

theorem orderCycleTypePowerDisjointProduct (cs : List (Perm X)) (pairwise : cs.Pairwise Perm.Disjoint)
    (j : ℤ) : cs.prod ^ j = (cs.map (fun c => c ^ j)).prod := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨h, rest⟩ := List.pairwise_cons.mp pairwise
    rw [List.prod_cons, (Perm.disjoint_prod_right _ h).commute.mul_zpow, ih rest]
    rfl

theorem orderCycleTypeProductFixesIffEach (cs : List (Perm X))
    (pairwise : cs.Pairwise Perm.Disjoint) (x : X) :
    cs.prod x = x ↔ ∀ c ∈ cs, c x = x := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨h, rest⟩ := List.pairwise_cons.mp pairwise
    rw [List.prod_cons, (Perm.disjoint_prod_right _ h).mul_apply_eq_iff, ih rest]
    exact ⟨fun ⟨hc, ht⟩ b hb => (List.mem_cons.mp hb).elim (fun h => h ▸ hc) (ht b),
      fun h => ⟨h c List.mem_cons_self, fun b hb => h b (List.mem_cons_of_mem _ hb)⟩⟩

theorem orderCycleTypeProductOneIffFactors (cs : List (Perm X))
    (pairwise : cs.Pairwise Perm.Disjoint) : cs.prod = 1 ↔ ∀ c ∈ cs, c = 1 := by
  constructor
  · intro h c hc
    ext x
    exact (orderCycleTypeProductFixesIffEach cs pairwise x).mp (by rw [h]; rfl) c hc
  · intro h
    ext x
    exact (orderCycleTypeProductFixesIffEach cs pairwise x).mpr (fun c hc => by rw [h c hc]; rfl)

theorem orderCycleTypePoweredProductOneIffFactors (cs : List (Perm X))
    (pairwise : cs.Pairwise Perm.Disjoint) (j : ℤ) :
    cs.prod ^ j = 1 ↔ ∀ c ∈ cs, c ^ j = 1 := by
  rw [orderCycleTypePowerDisjointProduct cs pairwise]
  have dpair : (cs.map (fun c => c ^ j)).Pairwise Perm.Disjoint := by
    rw [List.pairwise_map]
    exact pairwise.imp fun h => h.zpow_disjoint_zpow j j
  rw [orderCycleTypeProductOneIffFactors _ dpair]
  exact ⟨fun h c hc => h _ (List.mem_map_of_mem hc),
    fun h d hd => by obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd; exact h c hc⟩

end OrderByFactors

section OrderByCycles

variable {X : Type*}

/-- A block of cycle entries, retaining a designated point for a length-one cycle. -/
structure OrderCycleTypeSpelledCycle (X : Type*) where
  length : ℕ
  positive : 0 < length
  entry : ZMod length ↪ X
  perm : Perm X
  step : ∀ i, perm (entry i) = entry (i + 1)
  outside : ∀ x ∉ Set.range entry, perm x = x

private theorem orderCycleTypeOrderFromMultiples (σ : Perm X) (lengths : List ℕ)
    (h : ∀ j : ℤ, σ ^ j = 1 ↔ ∀ k ∈ lengths, (k : ℤ) ∣ j) :
    orderOf σ = (lengths : Multiset ℕ).lcm := by
  have nh (j : ℕ) : σ ^ j = 1 ↔ (lengths : Multiset ℕ).lcm ∣ j := by
    rw [← zpow_natCast, h, Multiset.lcm_dvd]
    exact ⟨fun hp k hk => Int.natCast_dvd_natCast.mp (hp k hk),
      fun hp k hk => Int.natCast_dvd_natCast.mpr (hp k hk)⟩
  apply Nat.dvd_antisymm
  · exact orderOf_dvd_iff_pow_eq_one.mpr ((nh _).mpr dvd_rfl)
  · exact (nh _).mp (pow_orderOf_eq_one σ)

/-- Proof A powers the commuting factors and reads off when each factor is the identity. -/
theorem orderCycleTypeFromPoweringFactors (cs : List (OrderCycleTypeSpelledCycle X))
    (disjoint : (cs.map OrderCycleTypeSpelledCycle.perm).Pairwise Perm.Disjoint) :
    orderOf (cs.map OrderCycleTypeSpelledCycle.perm).prod =
      ((cs.map OrderCycleTypeSpelledCycle.length : List ℕ) : Multiset ℕ).lcm := by
  apply orderCycleTypeOrderFromMultiples
  intro j
  rw [orderCycleTypePoweredProductOneIffFactors _ disjoint]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact forall_congr' fun c => forall_congr' fun _ =>
    orderCycleTypeZPowerOneIff c.perm c.entry c.step c.outside j

/-- Proof B runs induction on the original permutation at a point in one cycle. -/
theorem orderCycleTypePointReturnByOriginalPermutation (σ : Perm X)
    (c : OrderCycleTypeSpelledCycle X) (agrees : ∀ i, σ (c.entry i) = c.entry (i + 1))
    (i : ZMod c.length) (j : ℤ) :
    (σ ^ j) (c.entry i) = c.entry i ↔ (c.length : ℤ) ∣ j := by
  rw [orderCycleTypeZPowerAtEntry σ c.entry agrees, c.entry.injective.eq_iff]
  constructor
  · intro h
    have e : (j : ZMod c.length) = 0 := add_left_cancel (h.trans (add_zero i).symm)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd j c.length).mp e
  · intro h
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd j c.length).mpr h, add_zero]

theorem orderCycleTypeFromPointReturns (σ : Perm X) (cs : List (OrderCycleTypeSpelledCycle X))
    (agrees : ∀ c ∈ cs, ∀ i, σ (c.entry i) = c.entry (i + 1))
    (covers : ∀ x : X, ∃ c ∈ cs, x ∈ Set.range c.entry) :
    orderOf σ = ((cs.map OrderCycleTypeSpelledCycle.length : List ℕ) : Multiset ℕ).lcm := by
  apply orderCycleTypeOrderFromMultiples
  intro j
  constructor
  · intro power k hk
    obtain ⟨c, h, rfl⟩ := List.mem_map.mp hk
    apply (orderCycleTypePointReturnByOriginalPermutation σ c (agrees c h) 0 j).mp
    rw [power]
    rfl
  · intro divides
    ext x
    obtain ⟨c, hc, i, rfl⟩ := covers x
    exact (orderCycleTypePointReturnByOriginalPermutation σ c (agrees c hc) i j).mpr
      (divides c.length (List.mem_map_of_mem hc))

end OrderByCycles

end

section

open Equiv Equiv.Perm
open Arche.Lessons.Permutations.Cycles

section OrbitSizesBeyondFiniteSets

variable {X : Type*} (p : Perm X)

theorem orderCycleTypeNonreturningPointGivesInfiniteOrder (x : X)
    (never : ¬∃ n : ℕ, 0 < n ∧ (p ^ n) x = x) : orderOf p = 0 := by
  by_contra hn
  have he := pow_orderOf_eq_one p
  apply never
  exact ⟨orderOf p, Nat.pos_of_ne_zero hn, by rw [he]; rfl⟩

theorem orderCycleTypeAllOrbitsHaveBoundUnderFiniteOrder
    (returns : ∀ x : X, ∃ n : ℕ, 0 < n ∧ (p ^ n) x = x) (positive : 0 < orderOf p)
    (x : X) : cyclesLeastReturn p x (returns x) ≤ orderOf p := by
  classical
  exact Nat.find_min' (returns x) ⟨positive, by rw [pow_orderOf_eq_one]; rfl⟩

theorem orderCycleTypeUnboundedOrbitsGiveInfiniteOrder
    (returns : ∀ x : X, ∃ n : ℕ, 0 < n ∧ (p ^ n) x = x)
    (unbounded : ∀ M : ℕ, ∃ x : X, M < cyclesLeastReturn p x (returns x)) :
    orderOf p = 0 := by
  by_contra hn
  obtain ⟨x, hx⟩ := unbounded (orderOf p)
  exact (not_le_of_gt hx)
    (orderCycleTypeAllOrbitsHaveBoundUnderFiniteOrder p returns (Nat.pos_of_ne_zero hn) x)

noncomputable def orderCycleTypeSizesUpTo
    (returns : ∀ x : X, ∃ n : ℕ, 0 < n ∧ (p ^ n) x = x) (bound : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (bound + 1)).filter (fun n => ∃ x : X, cyclesLeastReturn p x (returns x) = n)

theorem orderCycleTypeBoundedOrbitLengthsLcm
    (returns : ∀ x : X, ∃ n : ℕ, 0 < n ∧ (p ^ n) x = x) (bound : ℕ)
    (bounded : ∀ x : X, cyclesLeastReturn p x (returns x) ≤ bound) :
    orderOf p = (orderCycleTypeSizesUpTo p returns bound).lcm id := by
  classical
  have mem (x : X) : cyclesLeastReturn p x (returns x) ∈ orderCycleTypeSizesUpTo p returns bound := by
    rw [orderCycleTypeSizesUpTo, Finset.mem_filter]
    exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (bounded x)), ⟨x,rfl⟩⟩
  have returnsIff (x : X) (j : ℕ) :
      (p ^ j) x = x ↔ cyclesLeastReturn p x (returns x) ∣ j := by
    simpa only [zpow_natCast, Int.natCast_dvd_natCast] using
      cyclesReturnExponentsExactlyMultiples p x (returns x) (j : ℤ)
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_iff_pow_eq_one.mpr
    apply Equiv.ext
    intro x
    exact (returnsIff x _).mpr (Finset.dvd_lcm (f := id) (mem x))
  · apply Finset.lcm_dvd
    intro n hn
    rw [orderCycleTypeSizesUpTo, Finset.mem_filter] at hn
    obtain ⟨x, rfl⟩ := hn.2
    exact (returnsIff x _).mp (by rw [pow_orderOf_eq_one]; rfl)

theorem orderCycleTypeFaithfulActionDetectsPowers {G : Type*} [Group G] [MulAction G X]
    [FaithfulSMul G X] (g : G) : orderOf (MulAction.toPermHom G X g) = orderOf g :=
  orderOf_injective (MulAction.toPermHom G X) (MulAction.toPerm_injective) g

end OrbitSizesBeyondFiniteSets

end

section

open Equiv Equiv.Perm

section PowerWords

variable {X : Type*} [DecidableEq X] {k : ℕ} [NeZero k]
variable (a : ZMod k ↪ X) (m : ℤ)
local notation "d" => orderCycleTypeGcd k m
local notation "L" => orderCycleTypeBlockLength k m

def orderCycleTypePowerWord (x : Fin d) : List X :=
  List.ofFn (fun j : Fin L => a (orderCycleTypeBlockEntry k m x j))

omit [DecidableEq X] [NeZero k] in
theorem orderCycleTypePowerWordLength (x : Fin d) : (orderCycleTypePowerWord a m x).length = L :=
  List.length_ofFn

omit [DecidableEq X] in
theorem orderCycleTypePowerWordNodup (x : Fin d) : (orderCycleTypePowerWord a m x).Nodup :=
  List.nodup_ofFn_ofInjective (a.injective.comp (orderCycleTypeBlockEntryInjective k m x))

private theorem orderCycleTypeBlockStep (x : Fin d) (j : Fin L) :
    orderCycleTypeBlockEntry k m x j + (m : ZMod k) =
      orderCycleTypeBlockEntry k m x ⟨(j.val + 1) % L,
        Nat.mod_lt _ (orderCycleTypeBlockLengthPos k m)⟩ := by
  by_cases next : j.val + 1 < L
  · simp only [orderCycleTypeBlockEntry, Nat.mod_eq_of_lt next, Nat.cast_add, Nat.cast_one]
    ring
  · have last : j.val + 1 = L := by have := j.isLt; omega
    have wrap : (L : ZMod k) * (m : ZMod k) = 0 := by
      have h := (orderCycleTypeTranslateReturn k m 0 (L : ℤ)).mpr dvd_rfl
      simpa only [zero_add, Int.cast_natCast] using h
    have wrap' : ((j.val : ZMod k) + 1) * (m : ZMod k) = 0 := by
      have he := congrArg (fun n : ℕ => (n : ZMod k)) last
      push_cast at he
      rw [he]
      exact wrap
    simp only [orderCycleTypeBlockEntry, last, Nat.mod_self, Nat.cast_zero, zero_mul, add_zero]
    have hf : (j.val : ZMod k) * (m : ZMod k) + (m : ZMod k) = 0 := by
      simpa only [add_mul, one_mul] using wrap'
    rw [add_assoc, hf, add_zero]

theorem orderCycleTypePowerWordAtEntry (c : Perm X) (step : ∀ i, c (a i) = a (i + 1))
    (x : Fin d) (j : Fin L) :
    (orderCycleTypePowerWord a m x).formPerm (a (orderCycleTypeBlockEntry k m x j)) =
      (c ^ m) (a (orderCycleTypeBlockEntry k m x j)) := by
  rw [orderCycleTypeZPowerAtEntry c a step, orderCycleTypeBlockStep m x j]
  have hi : j.val < (orderCycleTypePowerWord a m x).length := by simp [orderCycleTypePowerWord]
  have he := List.formPerm_apply_getElem _ (orderCycleTypePowerWordNodup a m x) j.val hi
  simpa only [orderCycleTypePowerWord, List.getElem_ofFn, List.length_ofFn] using he

omit [DecidableEq X] in
theorem orderCycleTypePowerWordsDisjoint (x y : Fin d) (ne : x ≠ y) :
    (orderCycleTypePowerWord a m x).Disjoint (orderCycleTypePowerWord a m y) := by
  intro z hz hx
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hz
  obtain ⟨j, eq⟩ := (List.mem_ofFn' _ _).mp hx
  have e : (orderCycleTypeResidueBlocks k m) (y, j) =
      (orderCycleTypeResidueBlocks k m) (x, i) := a.injective eq
  have h := (orderCycleTypeResidueBlocks k m).injective e
  exact ne (congrArg Prod.fst h).symm

omit [DecidableEq X] in
private theorem listProdFixesPointForPowerWords (cs : List (Perm X)) (x : X)
    (fixes : ∀ c ∈ cs, c x = x) : cs.prod x = x := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.prod_cons, Perm.mul_apply, ih (fun c hc => fixes c (List.mem_cons_of_mem _ hc)),
      fixes c List.mem_cons_self]

theorem orderCycleTypePowerWordFactorsDisjoint :
    (List.ofFn (fun x : Fin d => (orderCycleTypePowerWord a m x).formPerm)).Pairwise Perm.Disjoint := by
  let cs := List.ofFn (fun x : Fin d => (orderCycleTypePowerWord a m x).formPerm)
  change cs.Pairwise Perm.Disjoint
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt z
  let x : Fin d := ⟨i, by simpa [cs] using hi⟩
  let y : Fin d := ⟨j, by simpa [cs] using hj⟩
  simp only [cs, List.getElem_ofFn]
  change (orderCycleTypePowerWord a m x).formPerm z = z ∨ (orderCycleTypePowerWord a m y).formPerm z = z
  by_cases hz : z ∈ orderCycleTypePowerWord a m x
  · have hxy : x ≠ y := fun h => (Nat.ne_of_lt lt) (congrArg Fin.val h)
    exact Or.inr (List.formPerm_apply_of_notMem (orderCycleTypePowerWordsDisjoint a m x y hxy hz))
  · exact Or.inl (List.formPerm_apply_of_notMem hz)

theorem orderCycleTypePowerWordProduct [Fintype X] (c : Perm X)
    (step : ∀ i, c (a i) = a (i + 1)) (outside : ∀ x ∉ Set.range a, c x = x) :
    (List.ofFn (fun x : Fin d => (orderCycleTypePowerWord a m x).formPerm)).prod = c ^ m := by
  let cs := List.ofFn (fun x : Fin d => (orderCycleTypePowerWord a m x).formPerm)
  have every (u : Perm X) : u ∈ cs ↔ ∃ x : Fin d, (orderCycleTypePowerWord a m x).formPerm = u :=
    List.mem_ofFn' _ _
  have split := orderCycleTypePowerWordFactorsDisjoint a m
  apply Perm.ext
  intro z
  by_cases inside : z ∈ Set.range a
  · obtain ⟨u, rfl⟩ := inside
    obtain ⟨⟨x, i⟩, rfl⟩ := (orderCycleTypeResidueBlocks k m).surjective u
    let z := a (orderCycleTypeBlockEntry k m x i)
    let w := (orderCycleTypePowerWord a m x).formPerm
    change cs.prod z = (c ^ m) z
    have own : w z = (c ^ m) z := orderCycleTypePowerWordAtEntry a m c step x i
    have rest (y : Fin d) (ne : x ≠ y) :
        (orderCycleTypePowerWord a m y).formPerm z = z := by
      apply List.formPerm_apply_of_notMem
      exact orderCycleTypePowerWordsDisjoint a m x y ne ((List.mem_ofFn' _ _).mpr ⟨i, rfl⟩)
    by_cases moves : w z = z
    · rw [← own, moves]
      apply listProdFixesPointForPowerWords
      intro v hv
      obtain ⟨y, rfl⟩ := (every v).mp hv
      by_cases h : x = y
      · subst y
        exact moves
      · exact rest y h
    · have mem : w ∈ cs := (every w).mpr ⟨x, rfl⟩
      exact (eq_on_supportFinset_mem_disjoint mem split z (mem_supportFinset_iff.mpr moves)).symm.trans own
  · rw [orderCycleTypeZPowerOutside c a z inside outside m]
    apply listProdFixesPointForPowerWords
    intro v hv
    obtain ⟨y, rfl⟩ := (every v).mp hv
    apply List.formPerm_apply_of_notMem
    intro hz
    obtain ⟨j, eq⟩ := (List.mem_ofFn' _ _).mp hz
    exact inside ⟨orderCycleTypeBlockEntry k m y j, eq⟩

end PowerWords

end

section

open Equiv Equiv.Perm
open Arche.Lessons.Permutations.Cycles

section OrbitSymmetry

variable {X : Type*}

private noncomputable def cyclePowerOrbitTransport (c h : Perm X) (commutes : Commute c h)
    (x : X) (j : ℤ) :
    {y : X // h.SameCycle x y} ≃ {y : X // h.SameCycle ((c ^ j) x) y} where
  toFun := fun y => ⟨(c ^ j) y.val, by
    obtain ⟨i, hi⟩ := y.property
    exact ⟨i, by rw [← Perm.mul_apply, ← (commutes.zpow_zpow j i).eq, Perm.mul_apply, hi]⟩⟩
  invFun := fun y => ⟨(c ^ j).symm y.val, by
    obtain ⟨i, hi⟩ := y.property
    refine ⟨i, ?_⟩
    apply (c ^ j).injective
    rw [apply_symm_apply, ← Perm.mul_apply, (commutes.zpow_zpow j i).eq, Perm.mul_apply, hi]⟩
  left_inv := fun y => Subtype.ext ((c ^ j).symm_apply_apply y.val)
  right_inv := fun y => Subtype.ext ((c ^ j).apply_symm_apply y.val)

theorem orderCycleTypeCommutingTransitiveOrbitSizes (c h : Perm X) (commutes : Commute c h)
    {A : Set X} (transitive : ∀ x ∈ A, ∀ y ∈ A, c.SameCycle x y)
    (x y : X) (hx : x ∈ A) (hy : y ∈ A) :
    Nat.card {z : X // h.SameCycle x z} = Nat.card {z : X // h.SameCycle y z} := by
  obtain ⟨j, rfl⟩ := transitive x hx y hy
  exact Nat.card_congr (cyclePowerOrbitTransport c h commutes x j)

variable [Finite X] {k : ℕ} [NeZero k]
variable (c : Perm X) (a : ZMod k ↪ X)
variable (step : ∀ i, c (a i) = a (i + 1))

omit [Finite X] [NeZero k] in
include step in
theorem orderCycleTypePowerOrbitSizesEqual (m : ℤ) (i : ZMod k) :
    Nat.card {z : X // (c ^ m).SameCycle (a i) z} =
      Nat.card {z : X // (c ^ m).SameCycle (a 0) z} := by
  obtain ⟨j, hj⟩ := ZMod.intCast_surjective i
  have move : (c ^ j) (a 0) = a i := by
    rw [orderCycleTypeZPowerAtEntry c a step, zero_add, hj]
  rw [← move]
  exact (Nat.card_congr
    (cyclePowerOrbitTransport c (c ^ m) ((Commute.refl c).zpow_right m) (a 0) j)).symm

include step in
theorem orderCycleTypePowerCommonOrbitSizeIsOrder
    (fixes : ∀ z ∉ Set.range a, c z = z) (m : ℤ) :
    orderOf (c ^ m) = Nat.card {z : X // (c ^ m).SameCycle (a 0) z} := by
  let h := c ^ m
  let L := Nat.card {z : X // h.SameCycle (a 0) z}
  have returns (x : X) := cyclesFiniteSetHasPositiveReturn h x
  have counts (x : X) :
      cyclesLeastReturn h x (returns x) = Nat.card {z : X // h.SameCycle x z} := by
    simpa using Nat.card_congr (cyclesOrbitPeriodCoordinates h x (returns x))
  have pos : 0 < L := by
    dsimp [L]
    rw [← counts (a 0)]
    exact (cyclesLeastReturnSpec h (a 0) (returns _)).1
  apply (orderOf_eq_iff pos).mpr
  constructor
  · ext x
    by_cases inside : x ∈ Set.range a
    · obtain ⟨i, rfl⟩ := inside
      have count : cyclesLeastReturn h (a i) (returns _) = L :=
        (counts (a i)).trans (orderCycleTypePowerOrbitSizesEqual c a step m i)
      change (h ^ L) (a i) = a i
      rw [← count]
      exact (cyclesLeastReturnSpec h (a i) (returns _)).2
    · change (h ^ L) x = x
      exact Perm.pow_apply_eq_self_of_apply_eq_self (orderCycleTypeZPowerOutside c a x inside fixes m) L
  · intro j lt positive ej
    have d : ((cyclesLeastReturn h (a 0) (returns _) : ℕ) : ℤ) ∣ (j : ℤ) := by
      apply (cyclesReturnExponentsExactlyMultiples h (a 0) (returns _) j).mp
      rw [zpow_natCast, ej]
      rfl
    rw [counts (a 0)] at d
    exact (Nat.not_dvd_of_pos_of_lt positive lt) (Int.natCast_dvd_natCast.mp d)

include step in
theorem orderCycleTypePowerOrbitLengthBySymmetry
    (fixes : ∀ z ∉ Set.range a, c z = z) (m : ℤ) (i : ZMod k) :
    Nat.card {z : X // (c ^ m).SameCycle (a i) z} = orderCycleTypeBlockLength k m := by
  rw [orderCycleTypePowerOrbitSizesEqual c a step m i, ← orderCycleTypePowerCommonOrbitSizeIsOrder c a step fixes m,
    orderOf_zpow, orderCycleTypeLengthIsOrder c a step fixes, orderCycleTypeBlockLength, orderCycleTypeGcd,
    Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast]

def orderCycleTypePowerOrbitSetoid (m : ℤ) : Setoid (ZMod k) where
  r i j := (c ^ m).SameCycle (a i) (a j)
  iseqv :=
    ⟨fun _ => (cyclesOrbitRelationIsEquivalence (c ^ m)).refl _,
      fun h => (cyclesOrbitRelationIsEquivalence (c ^ m)).symm h,
      fun h t => (cyclesOrbitRelationIsEquivalence (c ^ m)).trans h t⟩

include step in
theorem orderCycleTypePowerOrbitCountBySymmetry
    (fixes : ∀ z ∉ Set.range a, c z = z) (m : ℤ) :
    Nat.card (Quotient (orderCycleTypePowerOrbitSetoid c a m)) = orderCycleTypeGcd k m := by
  classical
  let Q := Quotient (orderCycleTypePowerOrbitSetoid c a m)
  let orbit : ZMod k → Q := Quotient.mk''
  let : Finite Q := Finite.of_surjective orbit (fun q => Quotient.inductionOn q (fun i => ⟨i,rfl⟩))
  let : Fintype Q := Fintype.ofFinite Q
  have orbitSize (q : Q) : Nat.card {i // orbit i = q} = orderCycleTypeBlockLength k m := by
    induction q using Quotient.inductionOn with
    | _ i =>
      let toOrbit (u : {j // orbit j = orbit i}) : {z // (c ^ m).SameCycle (a i) z} :=
        ⟨a u.val, Quotient.exact u.property.symm⟩
      have bij : Function.Bijective toOrbit := by
        constructor
        · intro u v e
          exact Subtype.ext (a.injective (congrArg Subtype.val e))
        · rintro ⟨z, j, hj⟩
          rw [← zpow_mul, orderCycleTypeZPowerAtEntry c a step] at hj
          refine ⟨⟨i + (↑(m*j) : ZMod k), ?_⟩, Subtype.ext hj⟩
          apply Quotient.sound
          apply (cyclesOrbitRelationIsEquivalence (c ^ m)).symm
          exact ⟨j, by rw [← zpow_mul, orderCycleTypeZPowerAtEntry c a step]⟩
      exact (Nat.card_congr (Equiv.ofBijective toOrbit bij)).trans
        (orderCycleTypePowerOrbitLengthBySymmetry c a step fixes m i)
  have size := Nat.card_congr (Equiv.sigmaFiberEquiv orbit)
  rw [Nat.card_sigma, Nat.card_zmod] at size
  simp only [orbitSize, Finset.sum_const, nsmul_eq_mul] at size
  change Fintype.card Q * orderCycleTypeBlockLength k m = k at size
  rw [← Nat.card_eq_fintype_card] at size
  have exactBlock : orderCycleTypeGcd k m * orderCycleTypeBlockLength k m = k := by
    rw [orderCycleTypeBlockLength, mul_comm, Nat.div_mul_cancel (orderCycleTypeGcdDvd k m)]
  exact Nat.mul_right_cancel (orderCycleTypeBlockLengthPos k m) (size.trans exactBlock.symm)

end OrbitSymmetry

end

section

open Equiv Equiv.Perm

section Lists

variable {X : Type*} [DecidableEq X]

omit [DecidableEq X] in
private theorem cycleTypeEntryInBounds (l : List X) (pos : 0 < l.length) (i : ZMod l.length) :
    i.val < l.length := by
  let : NeZero l.length := ⟨pos.ne'⟩
  exact ZMod.val_lt i

def orderCycleTypeEntries (l : List X) (nodup : l.Nodup) (pos : 0 < l.length) :
    ZMod l.length ↪ X where
  toFun i := l[i.val]'(cycleTypeEntryInBounds l pos i)
  inj' := by
    intro i j h
    let : NeZero l.length := ⟨pos.ne'⟩
    exact ZMod.val_injective l.length (nodup.getElem_inj_iff.mp h)

theorem orderCycleTypeEntriesStep (l : List X) (nodup : l.Nodup) (pos : 0 < l.length)
    (i : ZMod l.length) :
    l.formPerm (orderCycleTypeEntries l nodup pos i) = orderCycleTypeEntries l nodup pos (i + 1) := by
  let : NeZero l.length := ⟨pos.ne'⟩
  have move : (i + 1).val = (i.val + 1) % l.length := by
    have h : ((i.val + 1 : ℕ) : ZMod l.length) = i + 1 := by rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
    rw [← h, ZMod.val_natCast]
  have hi := cycleTypeEntryInBounds l pos i
  calc
    l.formPerm (orderCycleTypeEntries l nodup pos i) =
        l.get ⟨(i.val + 1) % l.length, Nat.mod_lt _ pos⟩ := by
      change l.formPerm (l.get ⟨i.val, hi⟩) = _
      simpa only [List.get_eq_getElem] using List.formPerm_apply_getElem l nodup i.val hi
    _ = orderCycleTypeEntries l nodup pos (i + 1) := by
      change l.get _ = l.get ⟨(i + 1).val, _⟩
      exact congrArg l.get (Fin.ext move.symm)

omit [DecidableEq X] in
theorem orderCycleTypeEntriesRange (l : List X) (nodup : l.Nodup) (pos : 0 < l.length) :
    Set.range (orderCycleTypeEntries l nodup pos) = {x | x ∈ l} := by
  let : NeZero l.length := ⟨pos.ne'⟩
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact List.getElem_mem (cycleTypeEntryInBounds l pos i)
  · intro hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    refine ⟨i, ?_⟩
    have e : (i : ZMod l.length).val = i := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi]
    change l.get ⟨(i : ZMod l.length).val, _⟩ = l.get ⟨i, hi⟩
    exact congrArg l.get (Fin.ext e)

theorem orderCycleTypeEntriesOutside (l : List X) (nodup : l.Nodup) (pos : 0 < l.length)
    (x : X) (outside : x ∉ Set.range (orderCycleTypeEntries l nodup pos)) :
    l.formPerm x = x :=
  List.formPerm_apply_of_notMem (by rwa [orderCycleTypeEntriesRange] at outside)

variable [Fintype X]

theorem orderCycleTypeIsCycleHasWord (c : Perm X) (cyclic : c.IsCycle) :
    ∃ l : List X, l.Nodup ∧ l.length = c.supportFinset.card ∧ l.formPerm = c ∧
      ∀ x, x ∈ l ↔ x ∈ c.supportFinset := by
  obtain ⟨x, moved, _⟩ := cyclic
  have old : c.IsCycle := ⟨x, moved, ‹_›⟩
  have orbit : c.cycleOf x = c := old.cycleOf_eq moved
  refine ⟨c.toList x, nodup_toList c x, (length_toList c x).trans (congrArg (fun p : Perm X => p.supportFinset.card) orbit),
    (formPerm_toList c x).trans orbit, ?_⟩
  intro y
  rw [mem_toList_iff]
  exact ⟨fun ⟨same, _⟩ => same.mem_supportFinset_iff.mp (mem_supportFinset_iff.mpr moved),
    fun hy => ⟨old.sameCycle moved (mem_supportFinset_iff.mp hy), mem_supportFinset_iff.mpr moved⟩⟩

end Lists

end

section

open Equiv Equiv.Perm

def orderCycleTypeExpandLength (m : ℤ) (k : ℕ) : Multiset ℕ :=
  Multiset.replicate (orderCycleTypeGcd k m) (orderCycleTypeBlockLength k m)

def orderCycleTypeExpandMoved (m : ℤ) (k : ℕ) : Multiset ℕ :=
  if 1 < orderCycleTypeBlockLength k m then orderCycleTypeExpandLength m k else 0

section FromCycleWords

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem orderCycleTypePowerOfCycleWord (l : List X) (nodup : l.Nodup)
    (pos : 0 < l.length) (m : ℤ) :
    (l.formPerm ^ m).cycleType = orderCycleTypeExpandMoved m l.length := by
  let k := l.length
  let : NeZero k := ⟨pos.ne'⟩
  let a := orderCycleTypeEntries l nodup pos
  let d := orderCycleTypeGcd k m
  let L := orderCycleTypeBlockLength k m
  let cs := List.ofFn (fun x : Fin d => (orderCycleTypePowerWord a m x).formPerm)
  have he : cs.prod = l.formPerm ^ m :=
    orderCycleTypePowerWordProduct a m l.formPerm (orderCycleTypeEntriesStep l nodup pos)
      (orderCycleTypeEntriesOutside l nodup pos)
  change (l.formPerm ^ m).cycleType = if 1 < L then Multiset.replicate d L else 0
  split_ifs with hl
  · have ccs : ∀ c ∈ cs, c.IsCycle ∧ c.supportFinset.card = L := by
      intro c hc
      obtain ⟨x, rfl⟩ := (List.mem_ofFn' _ _).mp hc
      let w := orderCycleTypePowerWord a m x
      have hw : w.length = L := orderCycleTypePowerWordLength a m x
      have wn : w.Nodup := orderCycleTypePowerWordNodup a m x
      have neq (y : X) : w ≠ [y] := by
        intro h
        rw [h] at hw
        change 1 = L at hw
        omega
      refine ⟨List.isCycle_formPerm wn (hw ▸ hl), ?_⟩
      change w.formPerm.supportFinset.card = L
      rw [List.supportFinset_formPerm_of_nodup _ wn neq, List.card_toFinset, List.dedup_eq_self.mpr wn, hw]
    rw [Perm.cycleType_eq cs he (fun c hc => (ccs c hc).1) (orderCycleTypePowerWordFactorsDisjoint a m)]
    change ((cs.map (fun x => x.supportFinset.card) : List ℕ) : Multiset ℕ) =
      Multiset.replicate d L
    congr 1
    apply List.ext_getElem
    · simp [cs]
    · intro i hi hj
      rw [List.getElem_map, List.getElem_replicate]
      have hi' : i < cs.length := by simpa only [List.length_map] using hi
      exact (ccs _ (List.getElem_mem hi')).2
  · have one : ∀ c ∈ cs, c = 1 := by
      intro c hc
      obtain ⟨x, rfl⟩ := (List.mem_ofFn' _ _).mp hc
      exact (List.formPerm_eq_one_iff _ (orderCycleTypePowerWordNodup a m x)).mpr
        (by rw [orderCycleTypePowerWordLength]; change L ≤ 1; omega)
    rw [← he, List.prod_eq_one one, Perm.cycleType_one]

theorem orderCycleTypePowerOfSingleCycle (c : Perm X) (hc : c.IsCycle) (m : ℤ) :
    (c ^ m).cycleType = orderCycleTypeExpandMoved m c.supportFinset.card := by
  obtain ⟨l, nodup, length, he, _⟩ := orderCycleTypeIsCycleHasWord c hc
  have pos : 0 < l.length := length ▸ lt_of_lt_of_le Nat.zero_lt_two hc.two_le_card_supportFinset
  rw [← length, ← he]
  exact orderCycleTypePowerOfCycleWord l nodup pos m

/-- Power the disjoint cycles separately, then combine their disjoint cycle types. -/
theorem orderCycleTypePowerDecomposition (σ : Perm X) (m : ℤ) :
    (σ ^ m).cycleType = σ.cycleType.bind (orderCycleTypeExpandMoved m) := by
  induction σ using Perm.cycle_induction_on with
  | base_one => simp
  | base_cycles c hc => rw [orderCycleTypePowerOfSingleCycle c hc, hc.cycleType, Multiset.singleton_bind]
  | induction_disjoint c τ dj _ ihc ihτ =>
    rw [dj.commute.mul_zpow, (dj.zpow_disjoint_zpow m m).cycleType_mul, dj.cycleType_mul,
      Multiset.add_bind, ihc, ihτ]

end FromCycleWords

end

section

open Equiv Equiv.Perm

theorem orderCycleTypePartsFromWeightAndNonones (s t : Multiset ℕ)
    (ps : ∀ a ∈ s, 0 < a) (pt : ∀ a ∈ t, 0 < a) (total : s.sum = t.sum)
    (moved : s.filter (fun x => 2 ≤ x) = t.filter (fun x => 2 ≤ x)) : s = t := by
  let fixedS := s.filter (fun x => ¬ 2 ≤ x)
  let fixedT := t.filter (fun x => ¬ 2 ≤ x)
  have es : fixedS = Multiset.replicate fixedS.card 1 := by
    apply Multiset.eq_replicate_card.mpr
    intro x h
    obtain ⟨hx, h2⟩ := Multiset.mem_filter.mp h
    have := ps x hx
    omega
  have et : fixedT = Multiset.replicate fixedT.card 1 := by
    apply Multiset.eq_replicate_card.mpr
    intro x h
    obtain ⟨hx, h2⟩ := Multiset.mem_filter.mp h
    have := pt x hx
    omega
  have splitS : s.filter (fun x => 2 ≤ x) + fixedS = s := Multiset.filter_add_not _ _
  have splitT : t.filter (fun x => 2 ≤ x) + fixedT = t := Multiset.filter_add_not _ _
  have sfix : fixedS.sum = fixedS.card := by
    conv_lhs => rw [es]
    simp
  have tfix : fixedT.sum = fixedT.card := by
    conv_lhs => rw [et]
    simp
  have c : fixedS.card = fixedT.card := by
    rw [← splitS, ← splitT, Multiset.sum_add, Multiset.sum_add, moved, sfix, tfix] at total
    exact Nat.add_left_cancel total
  rw [← splitS, ← splitT, moved, es, et, c]

theorem orderCycleTypeExpansionPositive (k : ℕ) (pos : 0 < k) (m : ℤ)
    (x : ℕ) (hx : x ∈ orderCycleTypeExpandLength m k) : 0 < x := by
  let : NeZero k := ⟨pos.ne'⟩
  have same := Multiset.eq_of_mem_replicate hx
  exact same ▸ orderCycleTypeBlockLengthPos k m

theorem orderCycleTypeExpansionWeight (k : ℕ) (m : ℤ) :
    (orderCycleTypeExpandLength m k).sum = k := by
  rw [orderCycleTypeExpandLength, Multiset.sum_replicate, smul_eq_mul, orderCycleTypeBlockLength, mul_comm]
  exact Nat.div_mul_cancel (orderCycleTypeGcdDvd k m)

private theorem cycleTypeExpandedMoveFilter (s : Multiset ℕ) (m : ℤ) :
    (s.bind (orderCycleTypeExpandLength m)).filter (fun k => 2 ≤ k) =
      s.bind (orderCycleTypeExpandMoved m) := by
  rw [Multiset.filter_bind]
  congr 1
  funext k
  rw [orderCycleTypeExpandMoved]
  split_ifs with h
  · apply Multiset.filter_eq_self.mpr
    intro x hx
    exact Multiset.eq_of_mem_replicate hx ▸ h
  · apply Multiset.filter_eq_nil.mpr
    intro x hx
    exact Multiset.eq_of_mem_replicate hx ▸ h

theorem orderCycleTypePowerFullPartition {X : Type*} [Fintype X] [DecidableEq X] (σ : Perm X) (m : ℤ) :
    (σ ^ m).partition.parts = σ.partition.parts.bind (orderCycleTypeExpandLength m) := by
  apply orderCycleTypePartsFromWeightAndNonones
  · intro a ha
    exact (σ ^ m).partition.parts_pos ha
  · intro a ha
    obtain ⟨k, hk, ha⟩ := Multiset.mem_bind.mp ha
    exact orderCycleTypeExpansionPositive k (σ.partition.parts_pos hk) m a ha
  · rw [(σ ^ m).partition.parts_sum, Multiset.sum_bind]
    have e : σ.partition.parts.map (fun k => (orderCycleTypeExpandLength m k).sum) =
        σ.partition.parts := by simp [orderCycleTypeExpansionWeight]
    rw [e, σ.partition.parts_sum]
  · rw [Perm.filter_parts_partition_eq_cycleType, orderCycleTypePowerDecomposition, cycleTypeExpandedMoveFilter]
    have remove (k : ℕ) (h : ¬ 2 ≤ k) (positive : 0 < k) :
        orderCycleTypeExpandMoved m k = 0 := by
      have eq : k = 1 := by omega
      subst k
      have width : orderCycleTypeBlockLength 1 m = 1 := by
        have gcd : orderCycleTypeGcd 1 m = 1 := by simp [orderCycleTypeGcd]
        simp [orderCycleTypeBlockLength, gcd]
      simp [orderCycleTypeExpandMoved, width]
    have e := Multiset.filter_add_not (fun x : ℕ => 2 ≤ x) σ.partition.parts
    conv_rhs => rw [← e, Multiset.add_bind, Perm.filter_parts_partition_eq_cycleType]
    have zero : ((σ.partition.parts.filter (fun x => ¬ 2 ≤ x)).bind
        (orderCycleTypeExpandMoved m)) = 0 := by
      calc
        _ = (σ.partition.parts.filter (fun x => ¬ 2 ≤ x)).bind (fun _ => 0) :=
          Multiset.bind_congr fun k hk =>
            remove k (Multiset.mem_filter.mp hk).2 (σ.partition.parts_pos (Multiset.mem_filter.mp hk).1)
        _ = 0 := Multiset.bind_zero _
    rw [zero, add_zero]

end

section

open Equiv Equiv.Perm
open Arche.Lessons.Permutations.Cycles

section Interleave

variable {X : Type*} {k : ℕ}

private def squareInterleaveSteps (k : ℕ) : Perm (ZMod k × Bool) where
  toFun p := if p.2 then (p.1 + 1, false) else (p.1, true)
  invFun p := if p.2 then (p.1, false) else (p.1 - 1, true)
  left_inv := by rintro ⟨i, _ | _⟩ <;> simp
  right_inv := by rintro ⟨i, _ | _⟩ <;> simp

variable (a b : ZMod k ↪ X) (disjoint : Disjoint (Set.range a) (Set.range b))

private def squareInterleaveEntries : ZMod k × Bool ↪ X where
  toFun p := if p.2 then b p.1 else a p.1
  inj' := by
    rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ h
    · exact congrArg (fun x => (x, false)) (a.injective h)
    · exact (Set.disjoint_left.mp disjoint ⟨i, rfl⟩ ⟨j, h.symm⟩).elim
    · exact (Set.disjoint_left.mp disjoint ⟨j, h.symm⟩ ⟨i, rfl⟩).elim
    · exact congrArg (fun x => (x, true)) (b.injective h)

include disjoint in
private theorem squareInterleaveEntriesRange :
    Set.range (squareInterleaveEntries a b disjoint) = Set.range a ∪ Set.range b := by
  ext x
  constructor
  · rintro ⟨⟨j, _ | _⟩, rfl⟩
    · exact Or.inl ⟨j, rfl⟩
    · exact Or.inr ⟨j, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨(i, false), rfl⟩
    · exact ⟨(i, true), rfl⟩

/-- The alternating cycle a₀,b₀,a₁,b₁,… puts the second step back in the same word. -/
noncomputable def orderCycleTypeInterleavedCycle : Perm X := by
  classical
  let e := Equiv.ofInjective _ (squareInterleaveEntries a b disjoint).injective
  exact Perm.ofSubtype (cyclesRelabelPermutation e (squareInterleaveSteps k))

private theorem squareInterleavedAt (i : ZMod k × Bool) :
    orderCycleTypeInterleavedCycle a b disjoint (squareInterleaveEntries a b disjoint i) =
      squareInterleaveEntries a b disjoint (squareInterleaveSteps k i) := by
  classical
  let e := Equiv.ofInjective _ (squareInterleaveEntries a b disjoint).injective
  change Perm.ofSubtype (cyclesRelabelPermutation e (squareInterleaveSteps k)) (e i).val = _
  rw [Perm.ofSubtype_apply_coe, cyclesRelabelPermutationAtImage]
  rfl

theorem orderCycleTypeInterleavedStepA (i : ZMod k) :
    orderCycleTypeInterleavedCycle a b disjoint (a i) = b i :=
  squareInterleavedAt a b disjoint (i, false)

theorem orderCycleTypeInterleavedStepB (i : ZMod k) :
    orderCycleTypeInterleavedCycle a b disjoint (b i) = a (i + 1) :=
  squareInterleavedAt a b disjoint (i, true)

theorem orderCycleTypeInterleavedOutside (x : X) (outside : x ∉ Set.range a ∪ Set.range b) :
    orderCycleTypeInterleavedCycle a b disjoint x = x := by
  classical
  apply Perm.ofSubtype_apply_of_not_mem
  rwa [squareInterleaveEntriesRange]

theorem orderCycleTypeInterleavedSquare (c e : Perm X)
    (stepA : ∀ i, c (a i) = a (i + 1)) (stepB : ∀ i, e (b i) = b (i + 1))
    (offA : ∀ x ∉ Set.range a, c x = x) (offB : ∀ x ∉ Set.range b, e x = x) :
    (orderCycleTypeInterleavedCycle a b disjoint) ^ 2 = c * e := by
  ext x
  simp only [pow_two, Perm.mul_apply]
  by_cases ha : x ∈ Set.range a
  · obtain ⟨i, rfl⟩ := ha
    rw [orderCycleTypeInterleavedStepA, orderCycleTypeInterleavedStepB, offB _ _, stepA]
    exact fun hb => Set.disjoint_left.mp disjoint ⟨i, rfl⟩ hb
  · by_cases hb : x ∈ Set.range b
    · obtain ⟨i, rfl⟩ := hb
      rw [orderCycleTypeInterleavedStepB, orderCycleTypeInterleavedStepA, stepB, offA]
      exact fun ha' => Set.disjoint_left.mp disjoint ha' ⟨i+1, rfl⟩
    · have off := orderCycleTypeInterleavedOutside a b disjoint x (fun h => h.elim ha hb)
      rw [off, off, offB _ hb, offA _ ha]

end Interleave

end

section

open Equiv Equiv.Perm

private theorem cycleTypeSquareGcdTwo (k : ℕ) :
    orderCycleTypeGcd k 2 = if Even k then 2 else 1 := by
  have eq : orderCycleTypeGcd k 2 = k.gcd 2 := by
    simp [orderCycleTypeGcd, Int.gcd_eq_natAbs_gcd_natAbs]
  rw [eq]
  split_ifs with h
  · exact Nat.gcd_eq_right (even_iff_two_dvd.mp h)
  · rcases (Nat.dvd_prime Nat.prime_two).mp (Nat.gcd_dvd_right k 2) with one | two
    · exact one
    · have dd := Nat.gcd_dvd_left k 2
      rw [two] at dd
      exact (h (even_iff_two_dvd.mpr dd)).elim

private theorem cycleTypeSquareEvenContribution (k ℓ : ℕ) (pos : 0 < ℓ) (even : Even ℓ) :
    (orderCycleTypeExpandMoved 2 k).count ℓ = if k = 2 * ℓ then 2 else 0 := by
  have ℓtwo : 1 < ℓ := by rw [Nat.even_iff] at even; omega
  by_cases hk : Even k
  · have hg : orderCycleTypeGcd k 2 = 2 := by simp [cycleTypeSquareGcdTwo, hk]
    have hL : orderCycleTypeBlockLength k 2 = k / 2 := by simp [orderCycleTypeBlockLength, hg]
    have hhalf : k / 2 = ℓ ↔ k = 2 * ℓ := by
      rw [Nat.even_iff] at hk
      omega
    by_cases large : 1 < k / 2
    · rw [orderCycleTypeExpandMoved, hL]
      simp only [large, ite_true, orderCycleTypeExpandLength, hg, hL, Multiset.count_replicate, hhalf]
    · have hn : k ≠ 2 * ℓ := fun h => large ((hhalf.mpr h).symm ▸ ℓtwo)
      simp [orderCycleTypeExpandMoved, hL, large, hn]
  · have hn : k ≠ 2 * ℓ := fun h => hk (even_iff_two_dvd.mpr ⟨ℓ, h⟩)
    have hnot : k ≠ ℓ := fun h => hk (h ▸ even)
    have hg : orderCycleTypeGcd k 2 = 1 := by simp [cycleTypeSquareGcdTwo, hk]
    have hL : orderCycleTypeBlockLength k 2 = k := by simp [orderCycleTypeBlockLength, hg]
    rw [orderCycleTypeExpandMoved, hL]
    simp only [hn, ite_false]
    split_ifs with large
    · simp only [orderCycleTypeExpandLength, hg, hL, Multiset.count_replicate, hnot, ite_false]
    · rfl

section SquareParity

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem orderCycleTypeSquareEvenLengthCount (τ : Perm X) (ℓ : ℕ) (pos : 0 < ℓ) (even : Even ℓ) :
    (τ ^ 2).cycleType.count ℓ = 2 * τ.cycleType.count (2 * ℓ) := by
  have h := orderCycleTypePowerDecomposition τ (2 : ℤ)
  rw [zpow_ofNat] at h
  rw [h, Multiset.count_bind]
  induction τ.cycleType using Multiset.induction_on with
  | empty => simp
  | @cons k ks ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.count_cons, cycleTypeSquareEvenContribution k ℓ pos even, ih]
    split_ifs with he <;> omega

theorem orderCycleTypeSquareNecessity (τ : Perm X) (ℓ : ℕ) (even : Even ℓ) :
    Even ((τ ^ 2).cycleType.count ℓ) := by
  by_cases pos : 0 < ℓ
  · rw [orderCycleTypeSquareEvenLengthCount τ ℓ pos even, even_iff_two_dvd]
    exact dvd_mul_right 2 _
  · have zero : ℓ = 0 := by omega
    have mem : ℓ ∉ (τ ^ 2).cycleType := fun h => by
      have := Perm.one_lt_of_mem_cycleType h
      omega
    rw [Multiset.count_eq_zero.mpr mem]
    norm_num

end SquareParity

end

section

open Equiv Equiv.Perm
open Arche.Lessons.Permutations.Cycles

section FiniteSquareConstruction

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem orderCycleTypeOddCycleRoot (c : Perm X) (cyclic : c.IsCycle) (odd : Odd c.supportFinset.card) :
    ∃ r : Perm X, r ^ 2 = c ∧ ∀ x, c x = x → r x = x := by
  let L := c.supportFinset.card
  let u := (L + 1) / 2
  have two : u * 2 = L + 1 := by
    obtain ⟨j, hj⟩ := odd
    change L = 2 * j + 1 at hj
    dsimp [u]
    omega
  refine ⟨c ^ u, ?_, fun x hx => Perm.pow_apply_eq_self_of_apply_eq_self hx u⟩
  rw [← pow_mul, two]
  change c ^ (c.supportFinset.card + 1) = c
  rw [← cyclic.orderOf, pow_succ, pow_orderOf_eq_one, one_mul]

theorem orderCycleTypePairCycleRoot (c e : Perm X) (hc : c.IsCycle) (he : e.IsCycle)
    (dj : c.Disjoint e) (same : c.supportFinset.card = e.supportFinset.card) :
    ∃ r : Perm X, r ^ 2 = c * e ∧ ∀ x, c x = x → e x = x → r x = x := by
  obtain ⟨l, hl, lc, rfl, meml⟩ := orderCycleTypeIsCycleHasWord c hc
  obtain ⟨t, ht, te, rfl, memt⟩ := orderCycleTypeIsCycleHasWord e he
  have hlpos : 0 < l.length := lc.symm ▸ (lt_of_lt_of_le Nat.zero_lt_two hc.two_le_card_supportFinset)
  have htpos : 0 < t.length := te.symm ▸ (lt_of_lt_of_le Nat.zero_lt_two he.two_le_card_supportFinset)
  have length : l.length = t.length := lc.trans (same.trans te.symm)
  let a := orderCycleTypeEntries l hl hlpos
  let f := ZMod.ringEquivCongr length
  let b' := orderCycleTypeEntries t ht htpos
  let b := f.toEquiv.toEmbedding.trans b'
  have image : Set.range b = Set.range b' := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨f i, rfl⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨j, rfl⟩ := f.surjective i
      exact ⟨j, rfl⟩
  have du : Disjoint (Set.range a) (Set.range b) := by
    rw [image, orderCycleTypeEntriesRange, orderCycleTypeEntriesRange]
    apply Set.disjoint_left.mpr
    intro x h hx
    rcases dj x with fix | fix
    · exact (mem_supportFinset_iff.mp ((meml x).mp h)) fix
    · exact (mem_supportFinset_iff.mp ((memt x).mp hx)) fix
  refine ⟨orderCycleTypeInterleavedCycle a b du, ?_, ?_⟩
  · apply orderCycleTypeInterleavedSquare a b du l.formPerm t.formPerm
    · exact orderCycleTypeEntriesStep l hl hlpos
    · intro i
      change t.formPerm (b' (f i)) = b' (f (i + 1))
      rw [map_add, map_one]
      exact orderCycleTypeEntriesStep t ht htpos (f i)
    · exact orderCycleTypeEntriesOutside l hl hlpos
    · intro x hx
      rw [image] at hx
      exact orderCycleTypeEntriesOutside t ht htpos x hx
  · intro x fixA fixB
    apply orderCycleTypeInterleavedOutside
    rw [image, orderCycleTypeEntriesRange, orderCycleTypeEntriesRange]
    rintro (ha | hb)
    · exact (mem_supportFinset_iff.mp ((meml x).mp ha)) fixA
    · exact (mem_supportFinset_iff.mp ((memt x).mp hb)) fixB

private theorem squareFromDisjointCycleList (cs : List (Perm X))
    (cycles : ∀ c ∈ cs, c.IsCycle) (dj : cs.Pairwise Perm.Disjoint)
    (counts : ∀ ℓ : ℕ, Even ℓ → Even ((cs.map (fun c => c.supportFinset.card)).count ℓ)) :
    ∃ r : Perm X, r ^ 2 = cs.prod ∧ ∀ x, (∀ c ∈ cs, c x = x) → r x = x := by
  cases cs with
  | nil => exact ⟨1, by simp, fun _ _ => rfl⟩
  | cons c tail =>
    have cc := cycles c List.mem_cons_self
    by_cases even : Even c.supportFinset.card
    · have hcount := counts c.supportFinset.card even
      simp only [List.map_cons, List.count_cons_self] at hcount
      have positive : 0 < (tail.map (fun c => c.supportFinset.card)).count c.supportFinset.card := by
        rw [Nat.even_iff] at hcount
        omega
      obtain ⟨e, he, same⟩ := List.mem_map.mp (List.count_pos_iff.mp positive)
      obtain ⟨pre, post, ht⟩ := List.append_of_mem he
      let rest := pre ++ post
      have p : (c :: tail).Perm (c :: e :: rest) := (ht ▸ List.perm_middle).cons c
      have dj' := (p.pairwise_iff (fun h => h.symm)).mp dj
      obtain ⟨fstDj, repeatedDj⟩ := List.pairwise_cons.mp dj'
      obtain ⟨sndDj, restDj⟩ := List.pairwise_cons.mp repeatedDj
      have ec := cycles e (List.mem_cons_of_mem _ he)
      obtain ⟨rootPair, pairSq, pairFix⟩ := orderCycleTypePairCycleRoot c e cc ec
        (fstDj e List.mem_cons_self) same.symm
      have kept (u : Perm X) (hu : u ∈ rest) : u ∈ c :: tail :=
        p.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))
      have countRest (ℓ : ℕ) (evenℓ : Even ℓ) :
          Even ((rest.map (fun c => c.supportFinset.card)).count ℓ) := by
        have h := counts ℓ evenℓ
        rw [(p.map (fun c => c.supportFinset.card)).count_eq ℓ] at h
        simp only [List.map_cons, List.count_cons, same] at h
        rw [Nat.even_iff] at h ⊢
        split_ifs at h <;> omega
      have short : rest.length < (c :: tail).length := by simp [ht, rest]
      obtain ⟨rt, rtsq, rtfix⟩ := squareFromDisjointCycleList rest
        (fun u hu => cycles u (kept u hu)) restDj countRest
      have droot : rootPair.Disjoint rt := by
        intro x
        by_cases f : rootPair x = x
        · exact Or.inl f
        · refine Or.inr (rtfix x ?_)
          intro u hu
          rcases fstDj u (List.mem_cons_of_mem _ hu) x with hc | hu'
          · rcases sndDj u hu x with he | hu'
            · exact (f (pairFix x hc he)).elim
            · exact hu'
          · exact hu'
      refine ⟨rootPair * rt, ?_, ?_⟩
      · rw [droot.commute.mul_pow, pairSq, rtsq, List.Perm.prod_eq' p (dj.imp Perm.Disjoint.commute)]
        simp only [List.prod_cons, mul_assoc]
      · intro x hf
        rw [Perm.mul_apply, rtfix x (fun u hu => hf u (kept u hu)),
          pairFix x (hf c List.mem_cons_self) (hf e (List.mem_cons_of_mem _ he))]
    · obtain ⟨r, rsq, rfix⟩ := orderCycleTypeOddCycleRoot c cc (Nat.not_even_iff_odd.mp even)
      obtain ⟨h, djTail⟩ := List.pairwise_cons.mp dj
      have tailCounts (ℓ : ℕ) (evenℓ : Even ℓ) :
          Even ((tail.map (fun c => c.supportFinset.card)).count ℓ) := by
        have neq : c.supportFinset.card ≠ ℓ := fun he => even (he ▸ evenℓ)
        simpa [List.count_cons, neq] using counts ℓ evenℓ
      obtain ⟨rt, rtsq, rtfix⟩ := squareFromDisjointCycleList tail
        (fun u hu => cycles u (List.mem_cons_of_mem _ hu)) djTail tailCounts
      have droot : r.Disjoint rt := by
        intro x
        by_cases f : c x = x
        · exact Or.inl (rfix x f)
        · exact Or.inr (rtfix x (fun u hu => ((h u hu) x).resolve_left f))
      refine ⟨r * rt, ?_, ?_⟩
      · rw [droot.commute.mul_pow, rsq, rtsq, List.prod_cons]
      · intro x hf
        rw [Perm.mul_apply, rtfix x (fun u hu => hf u (List.mem_cons_of_mem _ hu)),
          rfix x (hf c List.mem_cons_self)]
termination_by cs.length
decreasing_by
  all_goals simp_wf
  all_goals subst_vars
  · simpa only [rest, List.length_append] using short
  · exact Nat.lt_succ_self _

theorem orderCycleTypeSquareSufficiency (σ : Perm X)
    (even : ∀ ℓ : ℕ, Even ℓ → Even (σ.cycleType.count ℓ)) :
    ∃ r : Perm X, r ^ 2 = σ := by
  obtain ⟨cs, _, hp, hc, hd⟩ := cyclesDecompositionFromOrbitFactors σ
  have count : ∀ ℓ : ℕ, Even ℓ → Even ((cs.map (fun c => c.supportFinset.card)).count ℓ) := by
    intro ℓ h
    have e := even ℓ h
    rw [Perm.cycleType_eq cs hp hc hd] at e
    simpa only [Multiset.coe_count, Function.comp_def] using e
  obtain ⟨r, sq, _⟩ := squareFromDisjointCycleList cs hc hd count
  exact ⟨r, sq.trans hp⟩

end FiniteSquareConstruction

end

section

section NamedPowers

open Equiv

private abbrev orderNamedCycle {n : ℕ} (entries : List (Fin n)) : Perm (Fin n) := entries.formPerm

private def orderNamedSigma : Perm (Fin 5) := orderNamedCycle [0,1,2] * orderNamedCycle [3,4]
private def orderNamedTau : Perm (Fin 6) := orderNamedCycle [0,1,2,3] * orderNamedCycle [4,5]
private def orderNamedSixCycle : Perm (Fin 6) := orderNamedCycle [0,1,2,3,4,5]

theorem orderNamedSigmaSuccessivePowers :
    orderNamedSigma ^ 2 = orderNamedCycle [0,2,1] ∧
    orderNamedSigma ^ 3 = orderNamedCycle [3,4] ∧
    orderNamedSigma ^ 4 = orderNamedCycle [0,1,2] ∧
    orderNamedSigma ^ 5 = orderNamedCycle [0,2,1] * orderNamedCycle [3,4] ∧
    orderNamedSigma ^ 6 = 1 := by
  have second : orderNamedSigma * orderNamedSigma = orderNamedCycle [0,2,1] := by decide
  have third : orderNamedCycle [0,2,1] * orderNamedSigma = orderNamedCycle [3,4] := by decide
  have fourth : orderNamedCycle [3,4] * orderNamedSigma = orderNamedCycle [0,1,2] := by decide
  have fifth : orderNamedCycle [0,1,2] * orderNamedSigma =
      orderNamedCycle [0,2,1] * orderNamedCycle [3,4] := by decide
  have sixth : (orderNamedCycle [0,2,1] * orderNamedCycle [3,4]) * orderNamedSigma = 1 := by decide
  have h2 : orderNamedSigma ^ 2 = _ := (pow_two _).trans second
  have h3 : orderNamedSigma ^ 3 = orderNamedCycle [3,4] := by rw [pow_succ, h2, third]
  have h4 : orderNamedSigma ^ 4 = orderNamedCycle [0,1,2] := by rw [pow_succ, h3, fourth]
  have h5 : orderNamedSigma ^ 5 = orderNamedCycle [0,2,1] * orderNamedCycle [3,4] := by rw [pow_succ, h4, fifth]
  exact ⟨h2, h3, h4, h5, by rw [pow_succ, h5, sixth]⟩

theorem orderNamedTauSuccessivePowers :
    orderNamedTau ^ 2 = orderNamedCycle [0,2] * orderNamedCycle [1,3] ∧
    orderNamedTau ^ 3 = orderNamedCycle [0,3,2,1] * orderNamedCycle [4,5] ∧
    orderNamedTau ^ 4 = 1 := by
  have second : orderNamedTau * orderNamedTau = orderNamedCycle [0,2] * orderNamedCycle [1,3] := by decide
  have third : (orderNamedCycle [0,2] * orderNamedCycle [1,3]) * orderNamedTau =
      orderNamedCycle [0,3,2,1] * orderNamedCycle [4,5] := by decide
  have fourth : (orderNamedCycle [0,3,2,1] * orderNamedCycle [4,5]) * orderNamedTau = 1 := by decide
  have h2 : orderNamedTau ^ 2 = _ := (pow_two _).trans second
  have h3 : orderNamedTau ^ 3 = orderNamedCycle [0,3,2,1] * orderNamedCycle [4,5] := by rw [pow_succ, h2, third]
  exact ⟨h2, h3, by rw [pow_succ, h3, fourth]⟩

private theorem orderNamedPointPeriod {n k : ℕ} (p : Perm (Fin n)) (x : Fin n)
    (moves : p x ≠ x) (card : (p.cycleOf x).supportFinset.card = k) (m : ℕ) :
    (p ^ m) x = x ↔ k ∣ m := by
  have cyc : (p.cycleOf x).IsCycle := Perm.isCycle_cycleOf p moves
  rw [← card, ← cyc.orderOf, orderOf_dvd_iff_pow_eq_one,
    ← Perm.cycleOf_pow_apply_self p]
  constructor
  · intro returns
    apply Equiv.ext
    intro y
    by_cases inCycle : p.SameCycle x y
    · obtain ⟨a, ha⟩ := inCycle
      rw [← Perm.cycleOf_zpow_apply_self] at ha
      rw [← ha, ← Perm.mul_apply, ((Commute.refl (p.cycleOf x)).pow_left m |>.zpow_right a).eq,
        Perm.mul_apply, returns]
      rfl
    · have fixed : p.cycleOf x y = y := by simp [Perm.cycleOf_apply, inCycle]
      exact Perm.pow_apply_eq_self_of_apply_eq_self fixed m
  · intro id
    rw [id]
    rfl

theorem orderNamedSigmaPointReturns (m : ℕ) (x : Fin 5) :
    (orderNamedSigma ^ m) x = x ↔ (if x.val < 3 then 3 else 2) ∣ m :=
  orderNamedPointPeriod orderNamedSigma x ((by decide : ∀ i, orderNamedSigma i ≠ i) x)
    ((by decide : ∀ i : Fin 5, (orderNamedSigma.cycleOf i).supportFinset.card = if i.val < 3 then 3 else 2) x) m

theorem orderNamedTauPointReturns (m : ℕ) (x : Fin 6) :
    (orderNamedTau ^ m) x = x ↔ (if x.val < 4 then 4 else 2) ∣ m :=
  orderNamedPointPeriod orderNamedTau x ((by decide : ∀ i, orderNamedTau i ≠ i) x)
    ((by decide : ∀ i : Fin 6, (orderNamedTau.cycleOf i).supportFinset.card = if i.val < 4 then 4 else 2) x) m

theorem orderNamedOpeningOrdersByPointPeriods : orderOf orderNamedSigma = 6 ∧ orderOf orderNamedTau = 4 := by
  constructor
  · apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one orderNamedSigmaSuccessivePowers.2.2.2.2)
    have id := pow_orderOf_eq_one orderNamedSigma
    have a := (orderNamedSigmaPointReturns (orderOf orderNamedSigma) 0).mp (congrArg (fun p : Perm (Fin 5) => p 0) id)
    have b := (orderNamedSigmaPointReturns (orderOf orderNamedSigma) 3).mp (congrArg (fun p : Perm (Fin 5) => p 3) id)
    exact Nat.lcm_dvd a b
  · apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one orderNamedTauSuccessivePowers.2.2)
    have id := pow_orderOf_eq_one orderNamedTau
    exact (orderNamedTauPointReturns (orderOf orderNamedTau) 0).mp (congrArg (fun p : Perm (Fin 6) => p 0) id)

theorem orderNamedSixCyclePowerWords :
    orderNamedSixCycle ^ 2 = orderNamedCycle [0,2,4] * orderNamedCycle [1,3,5] ∧
    orderNamedSixCycle ^ 3 = orderNamedCycle [0,3] * orderNamedCycle [1,4] * orderNamedCycle [2,5] ∧
    orderNamedSixCycle ^ 4 = orderNamedCycle [0,4,2] * orderNamedCycle [1,5,3] ∧
    orderNamedSixCycle ^ 5 = orderNamedCycle [0,5,4,3,2,1] ∧ orderNamedSixCycle ^ 6 = 1 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem orderNamedSixCyclePowerShapes :
    (∀ m : Fin 6, Nat.gcd 6 (m.val + 1) = (![1,2,3,2,1,6] : Fin 6 → ℕ) m) ∧
    (∀ m : Fin 6, (orderNamedSixCycle ^ (m.val + 1)).cycleType =
      (![({6} : Multiset ℕ),{3,3},{2,2,2},{3,3},{6},0] : Fin 6 → Multiset ℕ) m) ∧
    (orderNamedSixCycle ^ 6).supportFinset = ∅ ∧ orderNamedSixCycle ^ 5 = orderNamedSixCycle⁻¹ := by decide

end NamedPowers

end

section

section NamedLandau

open Equiv

/-- List all possible ordered spellings of a partition, choosing its positive first part. -/
private def orderNamedPartitions : ℕ → ℕ → List (List ℕ)
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | fuel + 1, n + 1 => (List.range (n + 1)).flatMap fun k =>
    (orderNamedPartitions fuel (n - k)).map fun tail => (k + 1) :: tail

private theorem orderNamedPartitionsIncludes (w : List ℕ)
    (positive : ∀ a ∈ w, 0 < a) (fuel : ℕ) (fits : w.length ≤ fuel) :
    w ∈ orderNamedPartitions fuel w.sum := by
  induction w generalizing fuel with
  | nil => cases fuel <;> simp [orderNamedPartitions]
  | cons a w ih =>
    have apos := positive a List.mem_cons_self
    have tailpos : ∀ b ∈ w, 0 < b := fun b h => positive b (List.mem_cons_of_mem _ h)
    cases a with
    | zero => omega
    | succ k =>
      cases fuel with
      | zero => simp at fits
      | succ fuel =>
        have hlength : w.length ≤ fuel := by simpa using fits
        have hs : ((k + 1) :: w).sum = (k + w.sum) + 1 := by simp; omega
        rw [hs, orderNamedPartitions, List.mem_flatMap]
        refine ⟨k, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨w, ?_, rfl⟩⟩
        simpa using ih tailpos fuel hlength

private theorem orderNamedLengthLeSum (w : List ℕ) (positive : ∀ a ∈ w, 0 < a) :
    w.length ≤ w.sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have ha := positive a List.mem_cons_self
    have hw := ih (fun b h => positive b (List.mem_cons_of_mem _ h))
    simp
    omega

private def orderNamedG (n : ℕ) : ℕ := [1,1,2,3,4,6,6,12,15,20,30,30,60][n]?.getD 0

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem orderNamedPartitionArithmetic :
    ∀ n : Fin 13, (orderNamedPartitions n.val n.val).all
      (fun w => decide ((w : Multiset ℕ).lcm ≤ orderNamedG n.val)) = true := by decide

theorem orderNamedPartitionBound (n : Fin 13) (p : n.val.Partition) : p.parts.lcm ≤ orderNamedG n.val := by
  revert p
  intro p
  obtain ⟨w, hw⟩ := Quotient.exists_rep p.parts
  have positive : ∀ a ∈ w, 0 < a := by
    intro a ha
    exact p.parts_pos (hw ▸ ha)
  have he : w.sum = n.val := by
    simpa [← hw] using p.parts_sum
  have hm := orderNamedPartitionsIncludes w positive n.val (he ▸ orderNamedLengthLeSum w positive)
  rw [he] at hm
  rw [← hw]
  exact of_decide_eq_true (List.all_eq_true.mp (orderNamedPartitionArithmetic n) w hm)

private def orderNamedWitness (n : Fin 13) : List ℕ :=
  (![[],[1],[2],[3],[4],[3,2],[6],[4,3],[5,3],[5,4],[5,3,2],[6,5],[5,4,3]] : Fin 13 → List ℕ) n

theorem orderNamedPartitionWitnesses (n : Fin 13) :
    ∃ p : n.val.Partition, p.parts = (orderNamedWitness n : Multiset ℕ) ∧ p.parts.lcm = orderNamedG n.val := by
  have sums : ∀ n : Fin 13, (orderNamedWitness n).sum = n.val := by decide
  have pos : ∀ n : Fin 13, ∀ a ∈ orderNamedWitness n, 0 < a := by
    decide
  have maximal : ∀ n : Fin 13, ((orderNamedWitness n : Multiset ℕ)).lcm = orderNamedG n.val := by decide
  exact ⟨⟨orderNamedWitness n, fun {a} ha => pos n a ha, sums n⟩, rfl, maximal n⟩

theorem orderNamedOtherMaximalPartitions :
    (([3,2,1] : List ℕ) : Multiset ℕ).sum = 6 ∧
    (([3,2,1] : List ℕ) : Multiset ℕ).lcm = orderNamedG 6 ∧
    (([5,3,2,1] : List ℕ) : Multiset ℕ).sum = 11 ∧
    (([5,3,2,1] : List ℕ) : Multiset ℕ).lcm = orderNamedG 11 := by decide

theorem orderNamedLandauPlateaus : orderNamedG 5 = orderNamedG 6 ∧ orderNamedG 10 = orderNamedG 11 := by decide

end NamedLandau

end

section

section NamedCensus

open Equiv

private def orderNamedTypes4 : Finset (Multiset ℕ) := {0,{2},{2,2},{3},{4}}
private def orderNamedTypes5 : Finset (Multiset ℕ) := {0,{2},{2,2},{3},{2,3},{4},{5}}

/-- The nontrivial lengths plus one for every unused point give the full partition. -/
theorem orderNamedTypeAndFixedPoints {n : ℕ} (p : Perm (Fin n)) (t : Multiset ℕ)
    (shape : p.cycleType = t) :
    p.supportFinset.card = t.sum ∧ p.partition.parts = t + Multiset.replicate (n - t.sum) 1 := by
  have h : p.supportFinset.card = t.sum := p.sum_cycleType.symm.trans (congrArg Multiset.sum shape)
  exact ⟨h, by rw [Perm.parts_partition, Fintype.card_fin, shape, h]⟩

private theorem orderNamedPartitionsGiveTypes4 :
    ∀ w ∈ orderNamedPartitions 4 4, ((w : Multiset ℕ).filter (fun a => 2 ≤ a)) ∈ orderNamedTypes4 := by decide

private theorem orderNamedPartitionsGiveTypes5 :
    ∀ w ∈ orderNamedPartitions 5 5, ((w : Multiset ℕ).filter (fun a => 2 ≤ a)) ∈ orderNamedTypes5 := by decide

private theorem orderNamedTypeFromParts {n : ℕ} (p : Perm (Fin n)) (shapes : Finset (Multiset ℕ))
    (enumeration : ∀ w ∈ orderNamedPartitions n n,
      ((w : Multiset ℕ).filter (fun a => 2 ≤ a)) ∈ shapes) : p.cycleType ∈ shapes := by
  obtain ⟨w, hw⟩ := Quotient.exists_rep p.partition.parts
  have positive : ∀ a ∈ w, 0 < a := fun a ha => p.partition.parts_pos (hw ▸ ha)
  have he : w.sum = n := by simpa [← hw] using p.partition.parts_sum
  have hm := orderNamedPartitionsIncludes w positive n (he ▸ orderNamedLengthLeSum w positive)
  rw [he] at hm
  have h := enumeration w hm
  change (Multiset.filter _ (↑w : Multiset ℕ)) ∈ shapes at h
  have heq : (w : Multiset ℕ) = p.partition.parts := hw
  rwa [heq, Perm.filter_parts_partition_eq_cycleType] at h

theorem orderNamedAllTypes4 (p : Perm (Fin 4)) : p.cycleType ∈ orderNamedTypes4 :=
  orderNamedTypeFromParts p _ orderNamedPartitionsGiveTypes4

theorem orderNamedAllTypes5 (p : Perm (Fin 5)) : p.cycleType ∈ orderNamedTypes5 :=
  orderNamedTypeFromParts p _ orderNamedPartitionsGiveTypes5

private def orderNamedCardType (n : ℕ) (s : Multiset ℕ) : ℕ :=
  (Finset.univ.filter fun p : Perm (Fin n) => p.cycleType = s).card

private def orderNamedDenominator (n : ℕ) (s : Multiset ℕ) : ℕ :=
  (n - s.sum).factorial * s.prod * ∏ k ∈ s.toFinset, (s.count k).factorial

private theorem orderNamedCardTypeByDenominator (n : ℕ) (s : Multiset ℕ)
    (fits : s.sum ≤ n) (nontrivial : ∀ a ∈ s, 2 ≤ a) :
    orderNamedCardType n s = n.factorial / orderNamedDenominator n s := by
  unfold orderNamedCardType orderNamedDenominator
  rw [Perm.card_of_cycleType (Fin n), Fintype.card_fin, ite_eq_left ⟨fits, nontrivial⟩]

private def orderNamedShape4 (i : Fin 5) : Multiset ℕ := ![0,{2},{2,2},{3},{4}] i
private def orderNamedShape5 (i : Fin 7) : Multiset ℕ := ![0,{2},{2,2},{3},{2,3},{4},{5}] i

theorem orderNamedCensus4 (i : Fin 5) :
    let t := orderNamedShape4 i
    orderNamedDenominator 4 t = (![24,4,8,3,4] : Fin 5 → ℕ) i ∧
    orderNamedCardType 4 t = (![1,6,3,8,6] : Fin 5 → ℕ) i ∧
    t.lcm = (![1,2,2,3,4] : Fin 5 → ℕ) i := by
  dsimp only
  rw [orderNamedCardTypeByDenominator 4 _
    ((by decide : ∀ j, (orderNamedShape4 j).sum ≤ 4) i)
    ((by decide : ∀ j, ∀ a ∈ orderNamedShape4 j, 2 ≤ a) i)]
  revert i
  decide

theorem orderNamedCensus5 (i : Fin 7) :
    let t := orderNamedShape5 i
    orderNamedDenominator 5 t = (![120,12,8,6,6,4,5] : Fin 7 → ℕ) i ∧
    orderNamedCardType 5 t = (![1,10,15,20,20,30,24] : Fin 7 → ℕ) i ∧
    t.lcm = (![1,2,2,3,6,4,5] : Fin 7 → ℕ) i := by
  dsimp only
  rw [orderNamedCardTypeByDenominator 5 _
    ((by decide : ∀ j, (orderNamedShape5 j).sum ≤ 5) i)
    ((by decide : ∀ j, ∀ a ∈ orderNamedShape5 j, 2 ≤ a) i)]
  revert i
  decide

private theorem orderNamedCardAtOrderByType (n : ℕ) (shapes : Finset (Multiset ℕ))
    (complete : ∀ p : Perm (Fin n), p.cycleType ∈ shapes) (k : ℕ) :
    (Finset.univ.filter fun p : Perm (Fin n) => orderOf p = k).card =
      ∑ s ∈ shapes.filter (fun t => t.lcm = k), orderNamedCardType n s := by
  classical
  let cell (t : Multiset ℕ) := Finset.univ.filter fun p : Perm (Fin n) => p.cycleType = t
  have fibres : (Finset.univ.filter fun p : Perm (Fin n) => orderOf p = k) =
      (shapes.filter (fun t => t.lcm = k)).biUnion cell := by
    ext p
    simp only [cell, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← Perm.lcm_cycleType]
    constructor
    · intro h
      exact ⟨p.cycleType, ⟨complete p, h⟩, rfl⟩
    · rintro ⟨t, ⟨_, h⟩, rfl⟩
      exact h
  rw [fibres, Finset.card_biUnion]
  · rfl
  · intro t _ s _ ht
    apply Finset.disjoint_left.mpr
    intro p hpt hps
    exact ht ((Finset.mem_filter.mp hpt).2.symm.trans (Finset.mem_filter.mp hps).2)

private theorem orderNamedCardAtOrderNumerically (n : ℕ) (shapes : Finset (Multiset ℕ))
    (complete : ∀ p : Perm (Fin n), p.cycleType ∈ shapes)
    (valid : ∀ s ∈ shapes, s.sum ≤ n ∧ ∀ a ∈ s, 2 ≤ a) (k : ℕ) :
    (Finset.univ.filter fun p : Perm (Fin n) => orderOf p = k).card =
      ∑ s ∈ shapes.filter (fun t => t.lcm = k), n.factorial / orderNamedDenominator n s := by
  rw [orderNamedCardAtOrderByType n shapes complete]
  refine Finset.sum_congr rfl fun s sm => ?_
  obtain ⟨fits, nontrivial⟩ := valid s (Finset.mem_filter.mp sm).1
  exact orderNamedCardTypeByDenominator n s fits nontrivial

private theorem orderNamedTypes4Valid : ∀ s ∈ orderNamedTypes4, s.sum ≤ 4 ∧ ∀ a ∈ s, 2 ≤ a := by decide
private theorem orderNamedTypes5Valid : ∀ s ∈ orderNamedTypes5, s.sum ≤ 5 ∧ ∀ a ∈ s, 2 ≤ a := by decide

theorem orderNamedTotals4 (i : Fin 4) :
    (Finset.univ.filter fun p : Perm (Fin 4) => orderOf p = i.val + 1).card =
      (![1,9,8,6] : Fin 4 → ℕ) i := by
  rw [orderNamedCardAtOrderNumerically 4 orderNamedTypes4 orderNamedAllTypes4 orderNamedTypes4Valid]
  revert i
  decide

theorem orderNamedTotals5 (i : Fin 6) :
    (Finset.univ.filter fun p : Perm (Fin 5) => orderOf p = i.val + 1).card =
      (![1,25,20,30,24,20] : Fin 6 → ℕ) i := by
  rw [orderNamedCardAtOrderNumerically 5 orderNamedTypes5 orderNamedAllTypes5 orderNamedTypes5Valid]
  revert i
  decide

theorem orderNamedS5OrderSixType (p : Perm (Fin 5)) : orderOf p = 6 ↔ p.cycleType = {2,3} := by
  have catalogue := orderNamedAllTypes5 p
  rw [← Perm.lcm_cycleType]
  exact (by decide : ∀ s ∈ orderNamedTypes5, s.lcm = 6 ↔ s = {2,3}) _ catalogue

theorem orderNamedS4Orders (p : Perm (Fin 4)) : orderOf p ∈ ({1,2,3,4} : Finset ℕ) := by
  rw [← Perm.lcm_cycleType]
  exact (by decide : ∀ s ∈ orderNamedTypes4, s.lcm ∈ ({1,2,3,4} : Finset ℕ)) _
    (orderNamedAllTypes4 p)

theorem orderNamedS4NoOrderSix :
    6 ∣ Fintype.card (Perm (Fin 4)) ∧ ∀ p : Perm (Fin 4), orderOf p ≠ 6 := by
  constructor
  · rw [Fintype.card_perm, Fintype.card_fin]
    decide
  · intro p h
    have h' := orderNamedS4Orders p
    rw [h] at h'
    exact (by decide : 6 ∉ ({1,2,3,4} : Finset ℕ)) h'

end NamedCensus

end

section

section NamedSquares

open Equiv

private def orderNamedDoubleTransposition : Perm (Fin 4) := orderNamedCycle [0,1] * orderNamedCycle [2,3]
private def orderNamedSquareInterleaveA : Perm (Fin 4) := orderNamedCycle [0,2,1,3]
private def orderNamedSquareInterleaveB : Perm (Fin 4) := orderNamedCycle [0,3,1,2]

theorem orderNamedSquareInterleavings :
    orderNamedSquareInterleaveA ^ 2 = orderNamedDoubleTransposition ∧
    orderNamedSquareInterleaveB ^ 2 = orderNamedDoubleTransposition ∧
    orderNamedSquareInterleaveA ≠ orderNamedSquareInterleaveB := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem orderNamedSquareExactlyTwoInterleavings (p : Perm (Fin 4)) :
    p ^ 2 = orderNamedDoubleTransposition ↔
      p = orderNamedSquareInterleaveA ∨ p = orderNamedSquareInterleaveB := by
  revert p
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem orderNamedS4SixFourCycleSquares :
    (orderNamedCycle [0,1,2,3] : Perm (Fin 4)) ^ 2 = orderNamedCycle [0,2] * orderNamedCycle [1,3] ∧
    (orderNamedCycle [0,3,2,1] : Perm (Fin 4)) ^ 2 = orderNamedCycle [0,2] * orderNamedCycle [1,3] ∧
    (orderNamedCycle [0,1,3,2] : Perm (Fin 4)) ^ 2 = orderNamedCycle [0,3] * orderNamedCycle [1,2] ∧
    (orderNamedCycle [0,2,3,1] : Perm (Fin 4)) ^ 2 = orderNamedCycle [0,3] * orderNamedCycle [1,2] ∧
    (∀ p : Perm (Fin 4), orderOf p = 1 ∨ orderOf p = 2 ∨ orderOf p = 3 →
      orderOf (p ^ 2) = 1 ∨ orderOf (p ^ 2) = 3) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro p h
  rw [orderOf_pow]
  rcases h with hp | hp | hp
  · left
    rw [hp]
    decide
  · left
    rw [hp]
    decide
  · right
    rw [hp]
    decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem orderNamedS4SquaresByType (p : Perm (Fin 4)) :
    (∃ q : Perm (Fin 4), q ^ 2 = p) ↔ p.cycleType ∈ ({0,{3},{2,2}} : Finset (Multiset ℕ)) := by
  revert p
  decide

theorem orderNamedS2AllSquaresIdentity : ∀ p : Perm (Fin 2), p ^ 2 = 1 := by decide

theorem orderNamedS2TranspositionHasNoRoot :
    ¬ ∃ p : Perm (Fin 2), p ^ 2 = orderNamedCycle [0,1] := by
  rintro ⟨p,hp⟩
  rw [orderNamedS2AllSquaresIdentity p] at hp
  exact (by decide : (1 : Perm (Fin 2)) ≠ orderNamedCycle [0,1]) hp

private def orderNamedThreeTranspositions : Perm (Fin 6) :=
  orderNamedCycle [0,1] * orderNamedCycle [2,3] * orderNamedCycle [4,5]

private def orderNamedFinSubset (n : ℕ) (large : 6 ≤ n) : Fin 6 ≃ {i : Fin n // i.val < 6} where
  toFun i := ⟨Fin.castLE large i, i.isLt⟩
  invFun i := ⟨i.val.val, i.property⟩
  left_inv _ := Fin.ext rfl
  right_inv _ := Subtype.ext (Fin.ext rfl)

def orderNamedExtendThreeTranspositions (n : ℕ) (large : 6 ≤ n) : Perm (Fin n) :=
  orderNamedThreeTranspositions.extendDomain (orderNamedFinSubset n large)

theorem orderNamedExtendThreeTranspositionsFixesExtra (n : ℕ) (large : 6 ≤ n) (i : Fin n)
    (extra : 6 ≤ i.val) : orderNamedExtendThreeTranspositions n large i = i :=
  Perm.extendDomain_apply_not_subtype _ _ (by omega)

theorem orderNamedExtendThreeTranspositionsType (n : ℕ) (large : 6 ≤ n) :
    (orderNamedExtendThreeTranspositions n large).cycleType = {2,2,2} := by
  rw [orderNamedExtendThreeTranspositions, Perm.cycleType_extendDomain]
  decide

theorem orderNamedExtendThreeTranspositionsOddCount (n : ℕ) (large : 6 ≤ n) :
    ((orderNamedExtendThreeTranspositions n large).cycleType.count 2) = 3 := by
  rw [orderNamedExtendThreeTranspositionsType]
  decide

theorem orderNamedFourTranspositionsSquare :
    (orderNamedCycle [0,2,1,3] * orderNamedCycle [4,6,5,7] : Perm (Fin 8)) ^ 2 =
      orderNamedCycle [0,1] * orderNamedCycle [2,3] * orderNamedCycle [4,5] * orderNamedCycle [6,7] := by decide

end NamedSquares

end

section

section NamedLinks

open Equiv

private theorem orderNamedLcmIgnoresOnes (w : Multiset ℕ) (positive : ∀ a ∈ w, 0 < a) :
    (w.filter fun a => 2 ≤ a).lcm = w.lcm := by
  apply Nat.dvd_antisymm
  · exact Multiset.lcm_mono fun a ha => (Multiset.mem_filter.mp ha).1
  · apply Multiset.lcm_dvd.mpr
    intro a ha
    by_cases large : 2 ≤ a
    · exact Multiset.dvd_lcm (Multiset.mem_filter.mpr ⟨ha, large⟩)
    · have hpos := positive a ha
      have aOne : a = 1 := by omega
      simp [aOne]

private theorem orderNamedOrderIsPartitionLcm {n : ℕ} (p : Perm (Fin n)) :
    orderOf p = p.partition.parts.lcm := by
  rw [← Perm.lcm_cycleType, ← Perm.filter_parts_partition_eq_cycleType]
  exact orderNamedLcmIgnoresOnes _ fun _ h => p.partition.parts_pos h

theorem orderNamedLandauPermutationBound (n : Fin 13) (p : Perm (Fin n.val)) :
    orderOf p ≤ orderNamedG n.val := by
  rw [orderNamedOrderIsPartitionLcm]
  let q : n.val.Partition := ⟨p.partition.parts, fun ha => p.partition.parts_pos ha,
    (p.partition.parts_sum.trans (Fintype.card_fin n.val))⟩
  exact orderNamedPartitionBound n q

theorem orderNamedLandauPermutationWitness (n : Fin 13) :
    ∃ p : Perm (Fin n.val), orderOf p = orderNamedG n.val := by
  obtain ⟨w, _, max⟩ := orderNamedPartitionWitnesses n
  let t := w.parts.filter fun a => 2 ≤ a
  have admissible : t.sum ≤ Fintype.card (Fin n.val) ∧ ∀ a ∈ t, 2 ≤ a := by
    constructor
    · rw [Fintype.card_fin, ← w.parts_sum]
      have h := Multiset.filter_le (p := fun a => 2 ≤ a) w.parts
      obtain ⟨rest, hr⟩ := Multiset.le_iff_exists_add.mp h
      rw [hr, Multiset.sum_add]
      exact Nat.le_add_right _ _
    · exact fun a ha => (Multiset.mem_filter.mp ha).2
  obtain ⟨p, hp⟩ := (Perm.exists_with_cycleType_iff (Fin n.val)).mpr admissible
  refine ⟨p, ?_⟩
  rw [← Perm.lcm_cycleType, hp, orderNamedLcmIgnoresOnes _ (fun _ ha => w.parts_pos ha), max]

/-- The order divides the product because every part divides it. -/
theorem orderNamedOrderDvdProductOfLengths {n : ℕ} (p : Perm (Fin n)) : orderOf p ∣ p.cycleType.prod := by
  rw [← Perm.lcm_cycleType, Multiset.lcm_dvd]
  exact fun _ h => Multiset.dvd_prod h

theorem orderNamedDoubleTranspositionProductFails :
    orderNamedDoubleTransposition.cycleType = {2,2} ∧
    orderNamedDoubleTransposition ^ 2 = 1 ∧ orderOf orderNamedDoubleTransposition = 2 := by
  have ha : Commute (orderNamedCycle [0,1] : Perm (Fin 4)) (orderNamedCycle [2,3]) := by
    show (orderNamedCycle [0,1] : Perm (Fin 4)) * orderNamedCycle [2,3] =
      orderNamedCycle [2,3] * orderNamedCycle [0,1]
    decide
  have hsq : orderNamedDoubleTransposition ^ 2 = 1 := by
    rw [orderNamedDoubleTransposition, ha.mul_pow]
    decide
  have htype : orderNamedDoubleTransposition.cycleType = {2,2} := by decide
  exact ⟨htype, hsq, by rw [← Perm.lcm_cycleType, htype]; decide⟩

theorem orderNamedSizeBoundFailsAtFive : orderOf orderNamedSigma > 5 :=
  orderNamedOpeningOrdersByPointPeriods.1.symm ▸ (by decide : 6 > 5)

theorem orderNamedSizeBoundSmallAndSix (n : Fin 13) (positive : 0 < n.val)
    (small : n.val ≤ 4 ∨ n.val = 6)
    (p : Perm (Fin n.val)) : orderOf p ≤ n.val := by
  have h : ∀ j : Fin 13, 0 < j.val → j.val ≤ 4 ∨ j.val = 6 → orderNamedG j.val ≤ j.val := by decide
  exact (orderNamedLandauPermutationBound n p).trans (h n positive small)

theorem orderNamedOverlappingCycles :
    let a : Perm (Fin 3) := orderNamedCycle [0,1]
    let b : Perm (Fin 3) := orderNamedCycle [1,2]
    (∀ i, b i = (![0,2,1] : Fin 3 → Fin 3) i) ∧
    (∀ i, a (b i) = (![1,2,0] : Fin 3 → Fin 3) i) ∧
    a * b = orderNamedCycle [0,1,2] ∧ orderOf (a * b) = 3 ∧ a * b ≠ b * a ∧
    (a * b) 1 ≠ a 1 ∧
    (orderNamedCycle [0,1,2] * orderNamedCycle [2,3,4] : Perm (Fin 5)) = orderNamedCycle [0,1,2,3,4] ∧
    orderOf (orderNamedCycle [0,1,2] * orderNamedCycle [2,3,4] : Perm (Fin 5)) = 5 := by
  dsimp only
  rw [← Perm.lcm_cycleType, ← Perm.lcm_cycleType]
  decide

theorem orderNamedSameOrderDifferentType :
    let a : Perm (Fin 4) := orderNamedCycle [0,1]
    orderOf a = 2 ∧ orderOf orderNamedDoubleTransposition = 2 ∧
    a.partition.parts = {1,1,2} ∧ orderNamedDoubleTransposition.partition.parts = {2,2} ∧
    ¬ IsConj a orderNamedDoubleTransposition := by
  dsimp only
  rw [← Perm.lcm_cycleType, Perm.isConj_iff_cycleType_eq]
  exact ⟨by decide, orderNamedDoubleTranspositionProductFails.2.2, by decide, by decide, by decide⟩

theorem orderNamedOrderDeterminesTypeBelowFour (n : Fin 4) (p q : Perm (Fin n.val)) :
    orderOf p = orderOf q → p.cycleType = q.cycleType := by
  rw [← Perm.lcm_cycleType, ← Perm.lcm_cycleType]
  let a := p.partition
  let b := q.partition
  obtain ⟨u, hu⟩ := Quotient.exists_rep a.parts
  obtain ⟨v, hv⟩ := Quotient.exists_rep b.parts
  have pus : u.sum = n.val := by simpa [← hu] using a.parts_sum
  have pvs : v.sum = n.val := by simpa [← hv] using b.parts_sum
  have posU : ∀ x ∈ u, 0 < x := fun x hx => a.parts_pos (hu ▸ hx)
  have posV : ∀ x ∈ v, 0 < x := fun x hx => b.parts_pos (hv ▸ hx)
  have um := orderNamedPartitionsIncludes u posU n.val (pus ▸ orderNamedLengthLeSum u posU)
  have vm := orderNamedPartitionsIncludes v posV n.val (pvs ▸ orderNamedLengthLeSum v posV)
  rw [pus] at um
  rw [pvs] at vm
  have finite : ∀ j : Fin 4, ∀ w ∈ orderNamedPartitions j.val j.val,
      ∀ z ∈ orderNamedPartitions j.val j.val,
        ((w : Multiset ℕ).filter (fun a => 2 ≤ a)).lcm = ((z : Multiset ℕ).filter (fun a => 2 ≤ a)).lcm →
        ((w : Multiset ℕ).filter (fun a => 2 ≤ a)) = ((z : Multiset ℕ).filter (fun a => 2 ≤ a)) := by decide
  have eU : (u : Multiset ℕ) = p.partition.parts := hu
  have eV : (v : Multiset ℕ) = q.partition.parts := hv
  simpa only [eU, eV, Perm.filter_parts_partition_eq_cycleType] using finite n u um v vm

theorem orderNamedFourCycleSplits :
    (orderNamedCycle [0,1,2,3] : Perm (Fin 4)) ^ 2 = orderNamedCycle [0,2] * orderNamedCycle [1,3] ∧
    ((orderNamedCycle [0,1,2,3] : Perm (Fin 4)) ^ 2).cycleType = {2,2} := by decide

theorem orderNamedPrimeCyclePowerEither {X : Type*} [Fintype X] [DecidableEq X]
    (c : Perm X) (cyclic : c.IsCycle) (prime : (orderOf c).Prime) (m : ℕ) :
    (c ^ m).IsCycle ∨ c ^ m = 1 := by
  rw [← pow_mod_orderOf c m]
  by_cases zero : m % orderOf c = 0
  · right
    rw [zero, pow_zero]
  · exact Or.inl (cyclic.isCycle_pow_pos_of_lt_prime_order prime _
      (Nat.pos_of_ne_zero zero) (Nat.mod_lt _ prime.pos))

theorem orderNamedOddOrderSquareInsidePowers {G : Type*} [Group G] (g : G) (odd : Odd (orderOf g)) :
    ∃ k : ℕ, (g ^ k) ^ 2 = g := by
  obtain ⟨k, hk⟩ := odd
  refine ⟨k + 1, ?_⟩
  rw [← pow_mul, show (k + 1) * 2 = orderOf g + 1 by omega, pow_succ,
    pow_orderOf_eq_one, one_mul]

end NamedLinks

end

section

section NamedDefinition

open Equiv

private def orderNamedS12Sample : Perm (Fin 12) :=
  orderNamedCycle [0,6,2,8] * orderNamedCycle [1,4] * orderNamedCycle [3,7] * orderNamedCycle [5,10,9]

set_option maxRecDepth 8192 in
theorem orderNamedCycleTypeDefinitionExample :
    (∀ i : Fin 12, orderNamedS12Sample i = i ↔ i = 11) ∧
    orderNamedS12Sample.cycleType = {4,3,2,2} ∧
    orderNamedS12Sample.partition.parts = {4,3,2,2,1} ∧
    (∀ i : Fin 4, orderNamedS12Sample.partition.parts.count (i.val + 1) =
      (![1,2,1,1] : Fin 4 → ℕ) i) := by decide

theorem orderNamedTypeIdentity {n : ℕ} :
    (1 : Perm (Fin n)).partition.parts = Multiset.replicate n 1 := by
  simp [Perm.parts_partition]

theorem orderNamedTypeSingleCycle {n : ℕ} (p : Perm (Fin n)) (cycle : p.IsCycle) :
    p.partition.parts = {p.supportFinset.card} + Multiset.replicate (n - p.supportFinset.card) 1 := by
  rw [Perm.parts_partition, Fintype.card_fin, cycle.cycleType]

theorem orderNamedTypeMultiplicityWeightedSum {n : ℕ} (p : Perm (Fin n)) :
    ∑ i ∈ p.partition.parts.toFinset, i * p.partition.parts.count i = n := by
  simpa [nsmul_eq_mul, Nat.mul_comm, p.partition.parts_sum] using
    (Finset.sum_multiset_map_count p.partition.parts id).symm

end NamedDefinition

end

section

section NamedRouteAdditions

open Equiv

private theorem orderNamedPrimeDvdSomePart {q : ℕ} (p : q.Prime) (s : Multiset ℕ)
    (dividesLcm : q ∣ s.lcm) : ∃ k ∈ s, q ∣ k := by
  induction s using Multiset.induction_on with
  | empty => exact (p.not_dvd_one (by simpa using dividesLcm)).elim
  | cons a t ih =>
    rw [Multiset.lcm_cons] at dividesLcm
    rcases p.dvd_or_dvd_of_dvd_lcm dividesLcm with ha | ht
    · exact ⟨a, Multiset.mem_cons_self _ _, ha⟩
    · obtain ⟨k, kt, kd⟩ := ih ht
      exact ⟨k, Multiset.mem_cons_of_mem kt, kd⟩

/-- The factor 3 and the even part cannot both be supported on four points. -/
theorem orderNamedS4NoOrderSixBySupport (p : Perm (Fin 4)) : orderOf p ≠ 6 := by
  intro h
  have hl : p.cycleType.lcm = 6 := p.lcm_cycleType.trans h
  have d3 : 3 ∣ p.cycleType.lcm := hl.symm ▸ (by decide : 3 ∣ 6)
  have d2 : 2 ∣ p.cycleType.lcm := hl.symm ▸ (by decide : 2 ∣ 6)
  obtain ⟨a, ha, a3⟩ := orderNamedPrimeDvdSomePart (by decide) _ d3
  obtain ⟨b, hb, b2⟩ := orderNamedPrimeDvdSomePart (by decide) _ d2
  have total : p.cycleType.sum ≤ 4 := p.sum_cycleType_le.trans (Fintype.card_fin 4).le
  have boundA := (Multiset.le_sum_of_mem ha).trans total
  have minA := Perm.two_le_of_mem_cycleType ha
  have minB := Perm.two_le_of_mem_cycleType hb
  have aEq : a = 3 := by omega
  subst a
  have bNe : b ≠ 3 := by omega
  have bl : b ∈ p.cycleType.erase 3 := (Multiset.mem_erase_of_ne bNe).mpr hb
  have lower := Multiset.le_sum_of_mem bl
  rw [← Multiset.cons_erase ha, Multiset.sum_cons] at total
  omega

theorem orderNamedS4NumberOfSquareTypes :
    orderNamedCardType 4 0 = 1 ∧ orderNamedCardType 4 {3} = 8 ∧ orderNamedCardType 4 {2,2} = 3 ∧
      orderNamedCardType 4 {2} = 6 ∧ orderNamedCardType 4 {4} = 6 := by
  exact ⟨(orderNamedCensus4 0).2.1, (orderNamedCensus4 3).2.1, (orderNamedCensus4 2).2.1,
    (orderNamedCensus4 1).2.1, (orderNamedCensus4 4).2.1⟩

end NamedRouteAdditions

end

section

section OrderCycleTypeTemplateSlots

open Equiv Equiv.Perm
open scoped BigOperators Nat

/-- The nonzero bracket lengths are indexed by their predecessors. -/
def orderCycleTemplateSlots {n : ℕ} (m : Fin n → ℕ) :=
  Σ i : Fin n, Fin (m i) × ZMod (i.val+1)

instance {n : ℕ} (m : Fin n → ℕ) : Fintype (orderCycleTemplateSlots m) :=
  inferInstanceAs (Fintype (Σ i : Fin n, Fin (m i) × ZMod (i.val+1)))

instance {n : ℕ} (m : Fin n → ℕ) : DecidableEq (orderCycleTemplateSlots m) :=
  inferInstanceAs (DecidableEq (Σ i : Fin n, Fin (m i) × ZMod (i.val+1)))

private abbrev octSlot {n : ℕ} {m : Fin n → ℕ} (i : Fin n) (j : Fin (m i))
    (x : ZMod (i.val+1)) : orderCycleTemplateSlots m := Sigma.mk i (j,x)

theorem orderCycleTemplateSlotCount {n : ℕ} (m : Fin n → ℕ) :
    Fintype.card (orderCycleTemplateSlots m) = ∑ i, (i.val+1)*m i := by
  change Fintype.card (Σ i : Fin n, Fin (m i) × ZMod (i.val+1)) = _
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.card_prod, Fintype.card_fin, ZMod.card, mul_comm]

/-- Reading a bracket advances one slot, wrapping at the end. -/
def orderCycleTemplateShift {n : ℕ} (m : Fin n → ℕ) : Perm (orderCycleTemplateSlots m) :=
  Equiv.sigmaCongrRight fun i => (Equiv.refl (Fin (m i))).prodCongr (Equiv.addRight 1)

private theorem octShiftApply {n : ℕ} (m : Fin n → ℕ) (i : Fin n) (j : Fin (m i))
    (x : ZMod (i.val+1)) :
    orderCycleTemplateShift m (octSlot i j x) = octSlot i j (x+1) := rfl

theorem orderCycleTemplateShiftPower {n : ℕ} (m : Fin n → ℕ) (i : Fin n) (j : Fin (m i))
    (x : ZMod (i.val+1)) (k : ℕ) :
    ((orderCycleTemplateShift m)^k) (octSlot i j x) = octSlot i j (x+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih,octShiftApply,Nat.cast_succ,add_assoc]

private theorem octSlotInj {n : ℕ} {m : Fin n → ℕ} {i : Fin n} {a b : Fin (m i)}
    {x y : ZMod (i.val+1)} (h : octSlot i a x = octSlot i b y) : (a,x)=(b,y) :=
  (Sigma.mk.inj_iff.mp h).2.eq

theorem orderCycleTemplateReturns {n : ℕ} (m : Fin n → ℕ) (i : Fin n) (j : Fin (m i))
    (x : ZMod (i.val+1)) (k : ℕ) :
    ((orderCycleTemplateShift m)^k) (octSlot i j x) = octSlot i j x ↔ i.val+1 ∣ k := by
  rw [orderCycleTemplateShiftPower, ← ZMod.natCast_eq_zero_iff]
  constructor
  · intro h
    have e := congrArg Prod.snd (octSlotInj h)
    exact add_left_cancel (e.trans (add_zero x).symm)
  · intro h
    rw [h,add_zero]

/-- For each length, assign its brackets to those of the target and choose each starting position. -/
def orderCycleTemplateChoices {n : ℕ} (m : Fin n → ℕ) :=
  ∀ i : Fin n, Perm (Fin (m i)) × (Fin (m i) → ZMod (i.val+1))

private def octChoiceShift {n : ℕ} {m : Fin n → ℕ} (f : orderCycleTemplateChoices m) :
    Perm (orderCycleTemplateSlots m) :=
  Equiv.sigmaCongrRight fun i =>
    { toFun := fun (j,x) => ((f i).1 j,(f i).2 j+x)
      invFun := fun (j,x) => ((f i).1.symm j,x-(f i).2 ((f i).1.symm j))
      left_inv := fun (j,x) => by
        simp only [Equiv.symm_apply_apply,add_sub_cancel_left]
      right_inv := fun (j,x) => by
        simp only [Equiv.apply_symm_apply,add_sub_cancel] }

private theorem octChoiceShiftApply {n : ℕ} {m : Fin n → ℕ} (f : orderCycleTemplateChoices m)
    (i : Fin n) (j : Fin (m i)) (x : ZMod (i.val+1)) :
    octChoiceShift f (octSlot i j x) = octSlot i ((f i).1 j) ((f i).2 j+x) := rfl

abbrev orderCycleTemplateRewrite {n : ℕ} {m : Fin n → ℕ} (f : orderCycleTemplateChoices m) :
    Perm (orderCycleTemplateSlots m) := octChoiceShift f

theorem orderCycleTemplateRewriteApply {n : ℕ} {m : Fin n → ℕ} (f : orderCycleTemplateChoices m)
    (i : Fin n) (j : Fin (m i)) (x : ZMod (i.val+1)) :
    orderCycleTemplateRewrite f ⟨i,j,x⟩ = ⟨i,(f i).1 j,(f i).2 j+x⟩ := rfl

theorem orderCycleTemplateRewriteMultiply {n : ℕ} {m : Fin n → ℕ}
    (f g : orderCycleTemplateChoices m) :
    orderCycleTemplateRewrite f * orderCycleTemplateRewrite g =
      orderCycleTemplateRewrite (fun i => ((f i).1*(g i).1,fun j => (f i).2 ((g i).1 j)+(g i).2 j)) := by
  apply Equiv.ext
  rintro ⟨i,j,x⟩
  let h : orderCycleTemplateChoices m := fun i =>
    ((f i).1*(g i).1,fun j => (f i).2 ((g i).1 j)+(g i).2 j)
  change (orderCycleTemplateRewrite f * orderCycleTemplateRewrite g) (octSlot i j x) =
    orderCycleTemplateRewrite h (octSlot i j x)
  rw [Equiv.Perm.mul_apply,octChoiceShiftApply,octChoiceShiftApply,octChoiceShiftApply]
  change octSlot i ((f i).1 ((g i).1 j)) ((f i).2 ((g i).1 j)+((g i).2 j+x)) =
    octSlot i ((f i).1 ((g i).1 j)) (((f i).2 ((g i).1 j)+(g i).2 j)+x)
  rw [add_assoc]


private theorem octChoiceCommutes {n : ℕ} {m : Fin n → ℕ} (f : orderCycleTemplateChoices m)
    (p : orderCycleTemplateSlots m) :
    octChoiceShift f (orderCycleTemplateShift m p) =
      orderCycleTemplateShift m (octChoiceShift f p) := by
  obtain ⟨i,j,x⟩ := p
  simp only [octChoiceShiftApply,octShiftApply,add_assoc]

private theorem octChoicesInjective {n : ℕ} {m : Fin n → ℕ} :
    Function.Injective (octChoiceShift (m := m)) := by
  intro f g h
  have coord (i : Fin n) (j : Fin (m i)) : ((f i).1 j,(f i).2 j)=((g i).1 j,(g i).2 j) := by
    have e := congrArg (fun p : Perm (orderCycleTemplateSlots m) => p (octSlot i j 0)) h
    simp only [octChoiceShiftApply,add_zero] at e
    exact octSlotInj e
  funext i
  exact Prod.ext (Equiv.ext fun j => congrArg Prod.fst (coord i j))
    (funext fun j => congrArg Prod.snd (coord i j))

private theorem octCommutePowers {n : ℕ} {m : Fin n → ℕ} (p : Perm (orderCycleTemplateSlots m))
    (comm : ∀ a, p (orderCycleTemplateShift m a)=orderCycleTemplateShift m (p a))
    (k : ℕ) (a : orderCycleTemplateSlots m) :
    p (((orderCycleTemplateShift m)^k) a)=((orderCycleTemplateShift m)^k) (p a) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,comm,ih]

private theorem octCommuteLength {n : ℕ} {m : Fin n → ℕ}
    (p : Perm (orderCycleTemplateSlots m))
    (comm : ∀ a, p (orderCycleTemplateShift m a)=orderCycleTemplateShift m (p a))
    (i : Fin n) (j : Fin (m i)) :
    ∃ c : Fin (m i) × ZMod (i.val+1), p (octSlot i j 0)=Sigma.mk i c := by
  generalize eh : p (octSlot i j 0) = target
  obtain ⟨b,l,y⟩ := target
  have fixed (k : ℕ) : (i.val+1 ∣ k) ↔ (b.val+1 ∣ k) := by
    rw [← orderCycleTemplateReturns m i j 0, ← orderCycleTemplateReturns m b l y]
    change _ ↔ ((orderCycleTemplateShift m)^k) (Sigma.mk b (l,y))=Sigma.mk b (l,y)
    rw [← eh, ← octCommutePowers p comm]
    exact ⟨congrArg p,fun h => p.injective h⟩
  have eq : i=b := Fin.ext (by
    have e := Nat.dvd_antisymm ((fixed _).mpr (dvd_refl _)) ((fixed _).mp (dvd_refl _))
    exact Nat.succ.inj e)
  subst b
  exact ⟨(l,y),rfl⟩

private theorem octChoicesComplete {n : ℕ} {m : Fin n → ℕ}
    (p : Perm (orderCycleTemplateSlots m))
    (comm : ∀ a, p (orderCycleTemplateShift m a)=orderCycleTemplateShift m (p a)) :
    ∃ f : orderCycleTemplateChoices m, octChoiceShift f=p := by
  classical
  let c (i : Fin n) (j : Fin (m i)) := Classical.choose (octCommuteLength p comm i j)
  have starts (i : Fin n) (j : Fin (m i)) :
      p (octSlot i j 0)=octSlot i (c i j).1 (c i j).2 := Classical.choose_spec (octCommuteLength p comm i j)
  have act (i : Fin n) (j : Fin (m i)) (x : ZMod (i.val+1)) :
      p (octSlot i j x)=octSlot i (c i j).1 ((c i j).2+x) := by
    have h := octCommutePowers p comm x.val (octSlot i j 0)
    rw [orderCycleTemplateShiftPower,zero_add,ZMod.natCast_zmod_val, starts,
      orderCycleTemplateShiftPower,ZMod.natCast_zmod_val] at h
    exact h
  have inject (i : Fin n) : Function.Injective (fun j => (c i j).1) := by
    intro a b h
    change (c i a).1=(c i b).1 at h
    let x := (c i b).2-(c i a).2
    have move := p.injective (show p (octSlot i a x)=p (octSlot i b 0) by
      rw [act,act,h,add_zero]
      dsimp [x]
      congr 2
      abel)
    exact congrArg Prod.fst (octSlotInj move)
  let f : orderCycleTemplateChoices m := fun i =>
    (Equiv.ofBijective _ ⟨inject i,Finite.surjective_of_injective (inject i)⟩,fun j => (c i j).2)
  refine ⟨f,Equiv.ext fun ⟨i,j,x⟩ => ?_⟩
  rw [octChoiceShiftApply,act]
  rfl

noncomputable def orderCycleTemplateRewritings {n : ℕ} (m : Fin n → ℕ) :
    orderCycleTemplateChoices m ≃ {p : Perm (orderCycleTemplateSlots m) //
      ∀ a, p (orderCycleTemplateShift m a)=orderCycleTemplateShift m (p a)} :=
  Equiv.ofBijective (fun f => ⟨octChoiceShift f,octChoiceCommutes f⟩)
    ⟨fun _ _ h => octChoicesInjective (congrArg Subtype.val h),
     fun ⟨p,hp⟩ => let ⟨f,h⟩ := octChoicesComplete p hp; ⟨f,Subtype.ext h⟩⟩

theorem orderCycleTemplateChoiceCount {n : ℕ} (m : Fin n → ℕ) :
    Nat.card (orderCycleTemplateChoices m) = ∏ i, (i.val+1)^(m i)*(m i)! := by
  classical
  unfold orderCycleTemplateChoices
  rw [Nat.card_eq_fintype_card, Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_fun,Fintype.card_fin,ZMod.card,mul_comm]

end OrderCycleTypeTemplateSlots

end

section

section OrderCycleTypeTemplateCounting

open Equiv Equiv.Perm
open scoped BigOperators Nat

/-- A filling labels the slots bijectively and transports the successor in each bracket. -/
def orderCycleTemplateRead {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) : Perm X :=
  F.permCongr (orderCycleTemplateShift m)

theorem orderCycleTemplateReadAtSlot {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) (a : orderCycleTemplateSlots m) :
    orderCycleTemplateRead F (F a)=F (orderCycleTemplateShift m a) := by
  simp [orderCycleTemplateRead]

private theorem octTemplateReadIff {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) (σ : Perm X) :
    orderCycleTemplateRead F=σ ↔ ∀ a, F (orderCycleTemplateShift m a)=σ (F a) := by
  constructor
  · intro h a
    rw [← h,orderCycleTemplateReadAtSlot]
  · intro h
    apply Equiv.ext
    intro x
    obtain ⟨a,rfl⟩ := F.surjective x
    exact (orderCycleTemplateReadAtSlot F a).trans (h a)

theorem orderCycleTemplateReadConjugation {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F₀ F : orderCycleTemplateSlots m ≃ X) :
    orderCycleTemplateRead F=(F₀.symm.trans F)*orderCycleTemplateRead F₀*(F₀.symm.trans F)⁻¹ := by
  apply Equiv.ext
  intro x
  simp [orderCycleTemplateRead, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]

/-- The fillings of the permutation read from F₀ are its independent bracket choices. -/
noncomputable def orderCycleTemplateFibreChoices {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F₀ : orderCycleTemplateSlots m ≃ X) :
    orderCycleTemplateChoices m ≃
      {F : orderCycleTemplateSlots m ≃ X // orderCycleTemplateRead F=orderCycleTemplateRead F₀} := by
  refine (orderCycleTemplateRewritings m).trans
    { toFun := fun p => ⟨p.val.trans F₀, ?_⟩
      invFun := fun F => ⟨F.val.trans F₀.symm, ?_⟩
      left_inv := fun p => ?_
      right_inv := fun F => ?_ }
  · apply (octTemplateReadIff _ _).mpr
    intro a
    change F₀ (p.val (orderCycleTemplateShift m a))=_
    rw [p.property a]
    exact (orderCycleTemplateReadAtSlot F₀ (p.val a)).symm
  · intro a
    change F₀.symm (F.val (orderCycleTemplateShift m a))=_
    rw [(octTemplateReadIff _ _).mp F.property a]
    apply F₀.injective
    rw [Equiv.apply_symm_apply]
    have rel := orderCycleTemplateReadAtSlot F₀ (F₀.symm (F.val a))
    simpa only [Equiv.apply_symm_apply,Equiv.trans_apply] using rel
  · apply Subtype.ext
    exact Equiv.ext fun a => F₀.symm_apply_apply (p.val a)
  · apply Subtype.ext
    exact Equiv.ext fun a => F₀.apply_symm_apply (F.val a)

private noncomputable def octChooseFilling {n : ℕ} {m : Fin n → ℕ} {X : Type*} [Fintype X]
    (sum : ∑ i, (i.val+1)*m i = Fintype.card X) : orderCycleTemplateSlots m ≃ X := by
  have count := (orderCycleTemplateSlotCount m).trans sum
  exact (Fintype.equivFinOfCardEq count).trans (Fintype.equivFin X).symm

/-- The number of independent labels agrees with the factorial count of bijections. -/
theorem orderCycleTemplateFillingCount {n : ℕ} {m : Fin n → ℕ} {X : Type*} [Fintype X]
    (sum : ∑ i, (i.val+1)*m i = Fintype.card X) :
    Nat.card (orderCycleTemplateSlots m ≃ X) = (Fintype.card X)! := by
  let F₀ := octChooseFilling sum
  let e : (orderCycleTemplateSlots m ≃ X) ≃ Perm X :=
    (Equiv.equivCongr F₀ (Equiv.refl X))
  rw [Nat.card_congr e,Nat.card_perm,Nat.card_eq_fintype_card]

private noncomputable def octReadOnType {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    [Fintype X] [DecidableEq X] (F₀ : orderCycleTemplateSlots m ≃ X)
    (F : orderCycleTemplateSlots m ≃ X) :
    {σ : Perm X // σ.cycleType=(orderCycleTemplateRead F₀).cycleType} :=
  ⟨orderCycleTemplateRead F, by rw [orderCycleTemplateReadConjugation F₀ F,cycleType_conj]⟩

private theorem octReadSurjective {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    [Fintype X] [DecidableEq X] (F₀ : orderCycleTemplateSlots m ≃ X) :
    Function.Surjective (octReadOnType F₀) := by
  rintro ⟨σ,hσ⟩
  obtain ⟨q,hq⟩ := isConj_iff.mp (isConj_of_cycleType_eq hσ.symm)
  refine ⟨F₀.trans q,Subtype.ext ?_⟩
  change orderCycleTemplateRead _=σ
  rw [orderCycleTemplateReadConjugation F₀]
  have e : F₀.symm.trans (F₀.trans q)=q :=
    Equiv.ext fun x => congrArg q (F₀.apply_symm_apply x)
  rw [e]
  exact hq

theorem orderCycleTemplateCountByFibres {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    [Fintype X] [DecidableEq X] (sum : ∑ i, (i.val+1)*m i = Fintype.card X)
    (F₀ : orderCycleTemplateSlots m ≃ X) :
    Nat.card {σ : Perm X // σ.cycleType=(orderCycleTemplateRead F₀).cycleType} *
      (∏ i, (i.val+1)^(m i)*(m i)!) = (Fintype.card X)! := by
  let read := octReadOnType F₀
  let fibre (σ : {σ : Perm X // σ.cycleType=(orderCycleTemplateRead F₀).cycleType}) :=
    {F : orderCycleTemplateSlots m ≃ X // read F=σ}
  have e (σ : {σ : Perm X // σ.cycleType=(orderCycleTemplateRead F₀).cycleType}) :
      Nonempty (fibre σ ≃ orderCycleTemplateChoices m) := by
    obtain ⟨F,rfl⟩ := octReadSurjective F₀ σ
    have eq : fibre (read F) ≃
        {G : orderCycleTemplateSlots m ≃ X // orderCycleTemplateRead G=orderCycleTemplateRead F} :=
      Equiv.subtypeEquivProp (by
        funext G
        exact propext ⟨congrArg Subtype.val,fun h => Subtype.ext h⟩)
    exact ⟨eq.trans (orderCycleTemplateFibreChoices F).symm⟩
  classical
  let reindex := (Equiv.sigmaFiberEquiv read).symm.trans
    (Equiv.sigmaEquivProdOfEquiv (fun σ => Classical.choice (e σ)))
  rw [← orderCycleTemplateChoiceCount, ← Nat.card_prod, ← Nat.card_congr reindex,
    orderCycleTemplateFillingCount sum]

theorem orderCycleTemplateCountByDivision {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    [Fintype X] [DecidableEq X] (sum : ∑ i, (i.val+1)*m i = Fintype.card X)
    (F₀ : orderCycleTemplateSlots m ≃ X) :
    Nat.card {σ : Perm X // σ.cycleType=(orderCycleTemplateRead F₀).cycleType} =
      (Fintype.card X)! / (∏ i, (i.val+1)^(m i)*(m i)!) := by
  symm
  apply Nat.div_eq_of_eq_mul_left
  · exact Finset.prod_pos (fun i _ => Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.factorial_pos _))
  · exact (orderCycleTemplateCountByFibres sum F₀).symm

end OrderCycleTypeTemplateCounting

end

section

section OrderCycleTypeTemplateMultiplicities

open Equiv Equiv.Perm
open scoped BigOperators Nat

private theorem octReadPow {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) (i : Fin n) (j : Fin (m i))
    (x : ZMod (i.val+1)) (k : ℕ) :
    (orderCycleTemplateRead F^k) (F (octSlot i j x))=F (octSlot i j (x+k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih,orderCycleTemplateReadAtSlot,octShiftApply,
      Nat.cast_succ,add_assoc]

private theorem octReadFixedIff {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) (i : Fin n) (j : Fin (m i))
    (x : ZMod (i.val+1)) :
    orderCycleTemplateRead F (F (octSlot i j x))=F (octSlot i j x) ↔ i.val=0 := by
  rw [← pow_one (orderCycleTemplateRead F),octReadPow,Equiv.apply_eq_iff_eq,
    ← orderCycleTemplateShiftPower]
  rw [orderCycleTemplateReturns]
  simp only [Nat.dvd_one, Nat.add_eq_right]

private theorem octSameBracket {n : ℕ} {m : Fin n → ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (F : orderCycleTemplateSlots m ≃ X) (i : Fin n) (j : Fin (m i)) (y : X) :
    (orderCycleTemplateRead F).SameCycle (F (octSlot i j 0)) y ↔
      ∃ x : ZMod (i.val+1), F (octSlot i j x)=y := by
  constructor
  · intro h
    obtain ⟨k,_,_,eq⟩ := h.exists_pow_eq
    rw [octReadPow,zero_add] at eq
    exact ⟨k,eq⟩
  · rintro ⟨x,rfl⟩
    refine ⟨x.val,?_⟩
    rw [zpow_natCast, octReadPow,zero_add,ZMod.natCast_zmod_val]

private def octLabelsInBracket {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) (i : Fin n) (j : Fin (m i)) :
    ZMod (i.val+1) ↪ X :=
  ⟨fun x => F (octSlot i j x),fun _ _ h => congrArg Prod.snd (octSlotInj (F.injective h))⟩

private theorem octBraceSupport {n : ℕ} {m : Fin n → ℕ} {X : Type*} [Fintype X]
    [DecidableEq X] (F : orderCycleTemplateSlots m ≃ X)
    (i : Fin n) (j : Fin (m i)) (hi : 0 < i.val) :
    ((orderCycleTemplateRead F).cycleOf (F (octSlot i j 0))).supportFinset =
      Finset.univ.map (octLabelsInBracket F i j) := by
  have move := mt ((octReadFixedIff F i j 0).mp) (Nat.ne_of_gt hi)
  ext y
  rw [mem_supportFinset_cycleOf_iff' move,octSameBracket,Finset.mem_map]
  exact ⟨fun ⟨x,h⟩ => ⟨x,Finset.mem_univ _,h⟩,fun ⟨x,_,h⟩ => ⟨x,h⟩⟩

private theorem octBraceSupportCard {n : ℕ} {m : Fin n → ℕ} {X : Type*} [Fintype X]
    [DecidableEq X] (F : orderCycleTemplateSlots m ≃ X)
    (i : Fin n) (j : Fin (m i)) (hi : 0 < i.val) :
    ((orderCycleTemplateRead F).cycleOf (F (octSlot i j 0))).supportFinset.card=i.val+1 := by
  rw [octBraceSupport F i j hi,Finset.card_map,Finset.card_univ,ZMod.card]

private abbrev octBrackets {n : ℕ} (m : Fin n → ℕ) := Σ i : Fin n, Fin (m i)

private noncomputable def octBraceCycleEmbedding {n : ℕ} {m : Fin n → ℕ} {X : Type*} [Fintype X]
    [DecidableEq X] (F : orderCycleTemplateSlots m ≃ X) :
    {b : octBrackets m // 0<b.1.val} ↪ Perm X :=
  ⟨fun b => (orderCycleTemplateRead F).cycleOf (F (octSlot b.1.1 b.1.2 0)),by
    rintro ⟨⟨i,j⟩,hi⟩ ⟨⟨i',j'⟩,hi'⟩ e
    have move := mt (octReadFixedIff F i' j' 0).mp (Nat.ne_of_gt hi')
    have belongs : F (octSlot i' j' 0) ∈
        ((orderCycleTemplateRead F).cycleOf (F (octSlot i j 0))).supportFinset := by
      rw [show (orderCycleTemplateRead F).cycleOf (F (octSlot i j 0)) =
          (orderCycleTemplateRead F).cycleOf (F (octSlot i' j' 0)) from e,
        mem_supportFinset_cycleOf_iff' move]
    rw [octBraceSupport F i j hi, Finset.mem_map] at belongs
    obtain ⟨x,_,ex⟩ := belongs
    have h := F.injective (show F (octSlot i j x)=F (octSlot i' j' 0) from ex)
    have same := congrArg Sigma.fst h
    change i=i' at same
    subst i'
    have pair := congrArg Prod.fst (octSlotInj h)
    change j=j' at pair
    subst j'
    rfl⟩

private theorem octAllBraceCycles {n : ℕ} {m : Fin n → ℕ} {X : Type*} [Fintype X]
    [DecidableEq X] (F : orderCycleTemplateSlots m ≃ X) :
    (orderCycleTemplateRead F).cycleFactorsFinset =
      Finset.univ.map (octBraceCycleEmbedding F) := by
  ext c
  rw [Finset.mem_map]
  constructor
  · intro hc
    obtain ⟨y,hy⟩ := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_supportFinset
    have cy := cycle_is_cycleOf hy hc
    obtain ⟨⟨i,j,x⟩,rfl⟩ := F.surjective y
    have move : orderCycleTemplateRead F (F (octSlot i j x))≠F (octSlot i j x) :=
      mem_supportFinset_iff.mp (mem_cycleFactorsFinset_supportFinset_le hc hy)
    have pos := Nat.pos_of_ne_zero (fun e => move ((octReadFixedIff F i j x).mpr e))
    have same := (octSameBracket F i j (F (octSlot i j x))).mpr ⟨x,rfl⟩
    exact ⟨⟨⟨i,j⟩,pos⟩,Finset.mem_univ _,same.cycleOf_eq.trans cy.symm⟩
  · rintro ⟨⟨⟨i,j⟩,pos⟩,_,rfl⟩
    exact cycleOf_mem_cycleFactorsFinset_iff.mpr
      (mem_supportFinset_iff.mpr (mt (octReadFixedIff F i j 0).mp (Nat.ne_of_gt pos)))

private abbrev octBracketsOfLength {n : ℕ} (m : Fin n → ℕ) (i : Fin n) :=
    {b : {a : octBrackets m // 0<a.1.val} // b.val.1.val+1=i.val+1}

private noncomputable def octBracketsOfLengthEquiv {n : ℕ} (m : Fin n → ℕ)
    (i : Fin n) (hi : i.val ≠ 0) : octBracketsOfLength m i ≃ Fin (m i) := by
  let f (j : Fin (m i)) : octBracketsOfLength m i :=
    ⟨⟨⟨i,j⟩,Nat.pos_of_ne_zero hi⟩,rfl⟩
  apply (Equiv.ofBijective f ?_).symm
  constructor
  · intro a b eq
    have h : (Sigma.mk i a : octBrackets m) = Sigma.mk i b :=
      congrArg (fun x => x.val.val) eq
    exact (Sigma.mk.inj_iff.mp h).2.eq
  · rintro ⟨⟨⟨l,j⟩,_⟩,eq⟩
    have e : l=i := Fin.ext (Nat.succ.inj eq)
    subst l
    exact ⟨j,rfl⟩

/-- Each bracket of length at least two contributes one cycle of precisely that length. -/
theorem orderCycleTemplateMultiplicity {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    [Fintype X] [DecidableEq X] (F : orderCycleTemplateSlots m ≃ X)
    (i : Fin n) (hi : i.val ≠ 0) :
    (orderCycleTemplateRead F).cycleType.count (i.val+1) = m i := by
  classical
  unfold Equiv.Perm.cycleType
  rw [octAllBraceCycles F]
  simp only [Finset.map_val, Multiset.map_map]
  have equal : (fun x : {b : octBrackets m // 0<b.1.val} =>
      ((octBraceCycleEmbedding F) x).supportFinset.card) =
      fun x => x.val.1.val+1 := by
    funext x
    exact octBraceSupportCard F x.val.1 x.val.2 x.property
  change ((Finset.univ.val).map (fun x => ((octBraceCycleEmbedding F) x).supportFinset.card)).count
    (i.val+1)=_
  rw [equal, Multiset.count_map, ← Finset.filter_val, ← Finset.card_def]
  trans Fintype.card (octBracketsOfLength m i)
  · symm
    apply Fintype.card_of_subtype
    intro x
    change x∈Finset.univ.filter _ ↔ x.val.1.val+1=i.val+1
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact eq_comm
  · exact Fintype.card_congr (octBracketsOfLengthEquiv m i hi) |>.trans (Fintype.card_fin _)

private noncomputable def octFixedSlots {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) (i : Fin n) (hi : i.val=0) :
    Fin (m i) ≃ Function.fixedPoints (orderCycleTemplateRead F) := by
  let f (j : Fin (m i)) : Function.fixedPoints (orderCycleTemplateRead F) :=
    ⟨F (octSlot i j 0),(octReadFixedIff F i j 0).mpr hi⟩
  refine Equiv.ofBijective f ⟨fun a b e => ?_,?_⟩
  · have old := F.injective (congrArg Subtype.val e)
    exact congrArg Prod.fst (octSlotInj old)
  · rintro ⟨x,hx⟩
    obtain ⟨⟨l,j,y⟩,rfl⟩ := F.surjective x
    have pos := (octReadFixedIff F l j y).mp hx
    have eq : l=i := Fin.ext (pos.trans hi.symm)
    subst l
    refine ⟨j,Subtype.ext ?_⟩
    have sub : ∀ l : ℕ, l=1 → ∀ y : ZMod l, y=0 := by
      rintro l rfl y
      exact Subsingleton.elim _ _
    exact congrArg (fun y => F (octSlot i j y)) (sub _ (by omega) y).symm

theorem orderCycleTemplateFixedMultiplicity {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    [Fintype X] (F : orderCycleTemplateSlots m ≃ X) (i : Fin n) (hi : i.val=0) :
    Nat.card (Function.fixedPoints (orderCycleTemplateRead F)) = m i := by
  rw [← Nat.card_congr (octFixedSlots F i hi), Nat.card_eq_fintype_card, Fintype.card_fin]

end OrderCycleTypeTemplateMultiplicities

section OrderCycleTypeExactTemplate

open Equiv Equiv.Perm
open scoped BigOperators Nat

/-- The nontrivial cycle lengths prescribed by the template. -/
def orderCycleTemplateExpectedType {n : ℕ} (m : Fin n → ℕ) : Multiset ℕ :=
  ∑ i : Fin n, if i.val=0 then 0 else Multiset.replicate (m i) (i.val+1)

private theorem octExpectedCount {n : ℕ} (m : Fin n → ℕ) (k : ℕ) :
    (orderCycleTemplateExpectedType m).count k =
      ∑ i : Fin n, if i.val≠0 ∧ i.val+1=k then m i else 0 := by
  rw [orderCycleTemplateExpectedType, Multiset.count_sum']
  apply Finset.sum_congr rfl
  intro i _
  by_cases z : i.val=0
  · simp [z]
  · simp [z,Multiset.count_replicate]

theorem orderCycleTemplateExactReadType {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    [Fintype X] [DecidableEq X] (F : orderCycleTemplateSlots m ≃ X)
    (card : Fintype.card X=n) :
    (orderCycleTemplateRead F).cycleType=orderCycleTemplateExpectedType m := by
  apply Multiset.ext.mpr
  intro k
  rw [octExpectedCount]
  by_cases h : 2≤k ∧ k≤n
  · let i : Fin n := ⟨k-1,by omega⟩
    have length : i.val+1=k := by dsimp [i]; omega
    have nz : i.val≠0 := by dsimp [i]; omega
    rw [← length,orderCycleTemplateMultiplicity F i nz]
    symm
    rw [Finset.sum_eq_single i]
    · simp [nz]
    · intro a _ ne
      have j : a.val≠i.val := fun e => ne (Fin.ext e)
      simp [j]
    · simp
  · have absence : k∉(orderCycleTemplateRead F).cycleType := by
      intro hk
      apply h
      exact ⟨two_le_of_mem_cycleType hk, (le_card_supportFinset_of_mem_cycleType hk).trans
        ((Finset.card_le_univ _).trans_eq card)⟩
    rw [Multiset.count_eq_zero_of_notMem absence]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have no : ¬(i.val≠0 ∧ i.val+1=k) := by
      rintro ⟨nz,e⟩
      exact h (by have b := i.isLt; omega)
    simp [no]

/-- Fill the length-sorted template, then divide by the independent fibre cardinal. -/
theorem orderCycleCountByTemplate {n : ℕ} (m : Fin n → ℕ)
    (weight : ∑ i, (i.val+1)*m i=n) :
    Nat.card {σ : Perm (Fin n) // σ.cycleType=orderCycleTemplateExpectedType m} =
      n ! / (∏ i, (i.val+1)^(m i)*(m i)!) := by
  have sum : ∑ i, (i.val+1)*m i=Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact weight
  let F₀ := octChooseFilling sum
  have answer := orderCycleTemplateCountByDivision sum F₀
  simpa only [orderCycleTemplateExactReadType F₀ (Fintype.card_fin n), Fintype.card_fin] using answer

end OrderCycleTypeExactTemplate

end

section

open Equiv Equiv.Perm
open scoped BigOperators Nat

section SuccessiveCycleChoices

universe u

/-- Select the first cycle's support from the remaining points, order its tail,
and repeat on the set difference. The first point in every bracket is fixed. -/
def orderCycleSuccessiveChoices {X : Type u} [DecidableEq X] (S : Finset X) :
    List ℕ → Type u
  | [] => PUnit
  | k::ks => Σ B : S.powersetCard k, Perm (Fin (k-1)) × orderCycleSuccessiveChoices (S \ B.val) ks

/-- The factor for each successive selection is a binomial coefficient times a factorial. -/
def orderCycleSuccessiveNumber (n : ℕ) : List ℕ → ℕ
  | [] => 1
  | k::ks => n.choose k * (k-1).factorial * orderCycleSuccessiveNumber (n-k) ks

noncomputable instance orderCycleSuccessiveFintype {X : Type*} [DecidableEq X]
    (S : Finset X) (ks : List ℕ) : Fintype (orderCycleSuccessiveChoices S ks) := by
  induction ks generalizing S with
  | nil =>
    change Fintype PUnit
    infer_instance
  | cons k ks ih =>
    change Fintype (Σ B : S.powersetCard k, Perm (Fin (k-1)) × orderCycleSuccessiveChoices (S \ B.val) ks)
    letI : ∀ T : Finset X, Fintype (orderCycleSuccessiveChoices T ks) := ih
    infer_instance

private theorem orderCycleRemainingCard {X : Type*} [DecidableEq X]
    (S : Finset X) (k : ℕ) (B : S.powersetCard k) : (S \ B.val).card=S.card-k := by
  obtain ⟨le,card⟩ := Finset.mem_powersetCard.mp B.property
  rw [Finset.card_sdiff_of_subset le,card]

theorem orderCycleSuccessiveCount {X : Type*} [DecidableEq X] (S : Finset X) (ks : List ℕ) :
    Nat.card (orderCycleSuccessiveChoices S ks)=orderCycleSuccessiveNumber S.card ks := by
  induction ks generalizing S with
  | nil => simp [orderCycleSuccessiveChoices,orderCycleSuccessiveNumber]
  | cons k ks ih =>
    change Nat.card (Σ B : S.powersetCard k,
      Perm (Fin (k-1)) × orderCycleSuccessiveChoices (S \ B.val) ks)=_
    rw [Nat.card_sigma]
    simp only [Nat.card_prod, ih, orderCycleRemainingCard]
    have pc : Nat.card (Perm (Fin (k-1)))=(k-1).factorial := by
      rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
    rw [pc,Finset.sum_const,Finset.card_univ,Fintype.card_coe,Finset.card_powersetCard]
    simp [orderCycleSuccessiveNumber,mul_assoc]

/-- The least label is slot zero of the increasing labelling of the chosen support. -/
theorem orderCycleSuccessiveLeastFirst {X : Type*} [LinearOrder X] (B : Finset X)
    {k : ℕ} (size : B.card=k+1) :
    B.orderEmbOfFin size 0 = B.min' (Finset.card_pos.mp (by omega)) :=
  Finset.orderEmbOfFin_zero size (by omega)

private theorem orderCycleSuccFactorial (k : ℕ) (pos : 0<k) :
    (k-1).factorial*k = k.factorial := by
  have eq : k=(k-1)+1 := by omega
  conv_rhs => rw [eq,Nat.factorial_succ]
  rw [← eq,mul_comm]

/-- Multiply back the lengths to obtain the telescoping product of factorials. -/
theorem orderCycleSuccessiveTelescopes (ks : List ℕ) (positive : ∀ k∈ks, 0<k) :
    orderCycleSuccessiveNumber ks.sum ks * ks.prod = ks.sum.factorial := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have pos := positive k (List.mem_cons_self ..)
    have rest := ih (fun j hj => positive j (List.mem_cons_of_mem _ hj))
    simp only [orderCycleSuccessiveNumber,List.sum_cons,List.prod_cons,
      Nat.add_sub_cancel_left]
    calc
      _ = (k+ks.sum).choose k * ((k-1).factorial*k) *
          (orderCycleSuccessiveNumber ks.sum ks*ks.prod) := by ac_rfl
      _ = _ := by
        rw [orderCycleSuccFactorial k pos,rest]
        simpa only [Nat.add_sub_cancel_left] using (Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k ks.sum))

theorem orderCycleSuccessiveQuotient (ks : List ℕ) (positive : ∀ k∈ks, 0<k) :
    orderCycleSuccessiveNumber ks.sum ks = ks.sum.factorial/ks.prod := by
  have prod : 0<ks.prod := List.prod_pos positive
  rw [← orderCycleSuccessiveTelescopes ks positive,Nat.mul_div_cancel _ prod]

end SuccessiveCycleChoices

end

section

section OrderCycleSuccessiveForget

open Equiv Equiv.Perm
open scoped BigOperators Nat

/-- An ordered list of brackets whose first labels are the least labels in those brackets. -/
def orderCycleLeastFirst {n : ℕ} {m : Fin n → ℕ} {X : Type*} [LinearOrder X]
    (F : orderCycleTemplateSlots m ≃ X) : Prop :=
  ∀ i j x, F (octSlot i j 0) ≤ F (octSlot i j x)

/-- Re-anchor each bracket at the least element of its set, leaving its successor unchanged. -/
private theorem orderCycleNormalize {n : ℕ} {m : Fin n → ℕ} {X : Type*} [LinearOrder X]
    (F : orderCycleTemplateSlots m ≃ X) :
    ∃ G : orderCycleTemplateSlots m ≃ X, orderCycleLeastFirst G ∧
      orderCycleTemplateRead G=orderCycleTemplateRead F := by
  classical
  have witnesses (i : Fin n) (j : Fin (m i)) :
      ∃ y : ZMod (i.val+1), ∀ x, F (octSlot i j y) ≤ F (octSlot i j x) := by
    let B := Finset.univ.image (fun x => F (octSlot i j x))
    have nonempty : B.Nonempty := ⟨F (octSlot i j 0),Finset.mem_image.mpr
      ⟨0,Finset.mem_univ _,rfl⟩⟩
    obtain ⟨y,_,hy⟩ := Finset.mem_image.mp (Finset.min'_mem B nonempty)
    exact ⟨y,fun x => hy ▸ Finset.min'_le B _ (Finset.mem_image.mpr
      ⟨x,Finset.mem_univ _,rfl⟩)⟩
  let c : orderCycleTemplateChoices m := fun i =>
    (Equiv.refl _,fun j => Classical.choose (witnesses i j))
  refine ⟨octChoiceShift c |>.trans F,?_ ,?_⟩
  · intro i j x
    change F (octChoiceShift c (octSlot i j 0)) ≤ F (octChoiceShift c (octSlot i j x))
    rw [octChoiceShiftApply c i j 0,octChoiceShiftApply c i j x,add_zero]
    exact Classical.choose_spec (witnesses i j) _
  · exact (orderCycleTemplateFibreChoices F c).property

private theorem octLeastFirstIffZero {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    [LinearOrder X] (F : orderCycleTemplateSlots m ≃ X) (least : orderCycleLeastFirst F)
    (c : orderCycleTemplateChoices m) :
    orderCycleLeastFirst ((orderCycleTemplateFibreChoices F) c).val ↔ ∀ i j, (c i).2 j=0 := by
  have read (i : Fin n) (j : Fin (m i)) (x : ZMod (i.val+1)) :
      ((orderCycleTemplateFibreChoices F) c).val (octSlot i j x) =
        F (octSlot i ((c i).1 j) ((c i).2 j+x)) :=
    congrArg F (octChoiceShiftApply c i j x)
  constructor
  · intro h i j
    have le := h i j (-((c i).2 j))
    rw [read,read,add_zero,add_neg_cancel] at le
    have rev := least i ((c i).1 j) ((c i).2 j)
    exact congrArg Prod.snd (octSlotInj (F.injective (le_antisymm le rev)))
  · intro h i j x
    rw [read,read,h i j,zero_add,zero_add]
    exact least i ((c i).1 j) x

/-- With least-first spellings, only the order of the brackets of each length can vary. -/
noncomputable def orderCycleSuccessiveFibre {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    [LinearOrder X] (F : orderCycleTemplateSlots m ≃ X) (least : orderCycleLeastFirst F) :
    (∀ i : Fin n, Perm (Fin (m i))) ≃
      {G : orderCycleTemplateSlots m ≃ X //
        orderCycleLeastFirst G ∧ orderCycleTemplateRead G=orderCycleTemplateRead F} := by
  let C := orderCycleTemplateChoices m
  let R := {G : orderCycleTemplateSlots m ≃ X // orderCycleTemplateRead G=orderCycleTemplateRead F}
  let e₁ : (∀ i : Fin n, Perm (Fin (m i))) ≃ {c : C // ∀ i j,(c i).2 j=0} :=
    { toFun := fun f => ⟨fun i => (f i,fun _ => 0),fun _ _ => rfl⟩
      invFun := fun c i => (c.val i).1
      left_inv := fun _ => rfl
      right_inv := fun c => Subtype.ext (funext fun i =>
        Prod.ext rfl (funext fun j => (c.property i j).symm)) }
  let e₂ : {c : C // ∀ i j,(c i).2 j=0} ≃ {G : R // orderCycleLeastFirst G.val} :=
    (orderCycleTemplateFibreChoices F).subtypeEquiv
      (fun c => (octLeastFirstIffZero F least c).symm)
  let e₃ : {G : R // orderCycleLeastFirst G.val} ≃
      {G : orderCycleTemplateSlots m ≃ X //
        orderCycleLeastFirst G ∧ orderCycleTemplateRead G=orderCycleTemplateRead F} :=
    { toFun := fun G => ⟨G.val.val,G.property,G.val.property⟩
      invFun := fun G => ⟨⟨G.val,G.property.2⟩,G.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact e₁.trans (e₂.trans e₃)

theorem orderCycleSuccessiveFibreFactorial {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    [LinearOrder X] (F : orderCycleTemplateSlots m ≃ X) (least : orderCycleLeastFirst F) :
    Nat.card {G : orderCycleTemplateSlots m ≃ X //
        orderCycleLeastFirst G ∧ orderCycleTemplateRead G=orderCycleTemplateRead F}
      = ∏ i, (m i)! := by
  rw [← Nat.card_congr (orderCycleSuccessiveFibre F least),Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [Nat.card_perm,Nat.card_fin]

/-- Divide the cardinal of least-first ordered brackets by their independent type fibre. -/
theorem orderCycleSuccessiveForgetCount {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    [Fintype X] [LinearOrder X] (F₀ : orderCycleTemplateSlots m ≃ X) :
    Nat.card {σ : Perm X // σ.cycleType=(orderCycleTemplateRead F₀).cycleType} *
      (∏ i, (m i)!) =
        Nat.card {G : orderCycleTemplateSlots m ≃ X // orderCycleLeastFirst G} := by
  classical
  let P := {σ : Perm X // σ.cycleType=(orderCycleTemplateRead F₀).cycleType}
  let B := {G : orderCycleTemplateSlots m ≃ X // orderCycleLeastFirst G}
  let f : B → P := fun F => octReadOnType F₀ F.val
  have surj (σ : P) : ∃ G : B, f G=σ := by
    obtain ⟨F,hF⟩ := octReadSurjective F₀ σ
    obtain ⟨G,least,same⟩ := orderCycleNormalize F
    exact ⟨⟨G,least⟩,Subtype.ext (same.trans (congrArg Subtype.val hF))⟩
  have fibre (σ : P) : Nat.card {G : B // f G=σ}=∏ i, (m i)! := by
    obtain ⟨F,rfl⟩ := surj σ
    let e : {G : B // f G=f F} ≃
        {G : orderCycleTemplateSlots m ≃ X //
          orderCycleLeastFirst G ∧ orderCycleTemplateRead G=orderCycleTemplateRead F.val} :=
      { toFun := fun G => ⟨G.val.val,G.val.property,congrArg Subtype.val G.property⟩
        invFun := fun G => ⟨⟨G.val,G.property.1⟩,Subtype.ext G.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e,orderCycleSuccessiveFibreFactorial F.val F.property]
  change Nat.card P * (∏ i, (m i)!) = Nat.card B
  symm
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma]
  simp only [fibre,Finset.sum_const,Finset.card_univ,Nat.card_eq_fintype_card,nsmul_eq_mul,Nat.cast_id]

end OrderCycleSuccessiveForget

end

section

section OrderCycleSuccessiveBridge

open Equiv Equiv.Perm
open scoped BigOperators Nat

universe u

/-- Slot type for a sequential list of brackets with positive lengths k+1. -/
def orderCycleOrderedSlots : List ℕ → Type
  | [] => PEmpty
  | k::ks => Fin (k+1) ⊕ orderCycleOrderedSlots ks

private instance orderCycleOrderedSlotsFintype (ks : List ℕ) :
    Fintype (orderCycleOrderedSlots ks) := by
  induction ks with
  | nil => change Fintype PEmpty; infer_instance
  | cons k ks ih => change Fintype (Fin (k+1) ⊕ orderCycleOrderedSlots ks); infer_instance

private theorem orderCycleOrderedSlotsCard (ks : List ℕ) :
    Fintype.card (orderCycleOrderedSlots ks)=(ks.map Nat.succ).sum := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    change Fintype.card (Fin (k+1) ⊕ orderCycleOrderedSlots ks) = _
    rw [Fintype.card_sum,Fintype.card_fin,ih]
    rfl

/-- The order on labels is used only to require the first entry of each bracket to be its least. -/
def orderCycleOrderedFirst {X : Type u} [Preorder X] :
    (ks : List ℕ) → (orderCycleOrderedSlots ks → X) → Prop
  | [], _ => True
  | _::ks, f => (∀ i, f (Sum.inl 0) ≤ f (Sum.inl i)) ∧ orderCycleOrderedFirst ks (f ∘ Sum.inr)

private theorem octOrderedFirstTransport {X Y : Type*} [Preorder X] [Preorder Y]
    (ks : List ℕ) (f : orderCycleOrderedSlots ks → X) (g : orderCycleOrderedSlots ks → Y)
    (same : ∀ a b, f a ≤ f b ↔ g a ≤ g b) :
    orderCycleOrderedFirst ks f ↔ orderCycleOrderedFirst ks g := by
  induction ks with
  | nil => exact Iff.rfl
  | cons k ks ih =>
    change ((∀ i, f (Sum.inl 0) ≤ f (Sum.inl i)) ∧ orderCycleOrderedFirst ks (f ∘ Sum.inr)) ↔
      ((∀ i, g (Sum.inl 0) ≤ g (Sum.inl i)) ∧ orderCycleOrderedFirst ks (g ∘ Sum.inr))
    exact and_congr (forall_congr' (fun i => same _ _))
      (ih _ _ (fun a b => same (Sum.inr a) (Sum.inr b)))

private noncomputable def octOrderedAnchor {X : Type*} [LinearOrder X] (B : Finset X)
    {k : ℕ} (size : B.card=k+1) :
    {e : Fin (k+1) ≃ B // ∀ j, e 0 ≤ e j} ≃ Perm (Fin k) := by
  let sorted := B.orderIsoOfFin size
  let relabel := Equiv.equivCongr (Equiv.refl (Fin (k+1))) sorted.toEquiv.symm
  let move := (Equiv.permCongr (finSuccEquiv k)).trans Equiv.Perm.decomposeOption
  let h (p : Perm (Fin (k+1))) : (∀ j, p 0≤p j) ↔ p 0=0 := by
    refine ⟨fun least => Fin.le_zero_iff.mp ?_,fun zero j => zero.symm ▸ Fin.zero_le _⟩
    obtain ⟨j,hj⟩ := p.surjective 0
    simpa only [hj] using least j
  let e₁ : {e : Fin (k+1) ≃ B // ∀ j, e 0≤e j} ≃ {p : Perm (Fin (k+1)) // p 0=0} :=
    relabel.subtypeEquiv (fun e => by
      change (∀ j, e 0≤e j) ↔ (relabel e) 0=0
      rw [← h (relabel e)]
      change _ ↔ ∀ j, sorted.symm (e 0) ≤ sorted.symm (e j)
      simp only [OrderIso.le_iff_le])
  let e₂ : {p : Perm (Fin (k+1)) // p 0=0} ≃ {p : Option (Fin k) × Perm (Fin k) // p.1=none} :=
    move.subtypeEquiv (fun p => by
      change p 0=0 ↔ (finSuccEquiv k) (p ((finSuccEquiv k).symm none))=none
      rw [finSuccEquiv_symm_none,finSuccEquiv_eq_none])
  let e₃ : {p : Option (Fin k) × Perm (Fin k) // p.1=none} ≃ Perm (Fin k) :=
    { toFun := fun p => p.val.2
      invFun := fun p => ⟨(none,p),rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext p.property.symm rfl)
      right_inv := fun _ => rfl }
  exact e₁.trans (e₂.trans e₃)

private def octOrderedHeadSet {X : Type*} [LinearOrder X] {S : Finset X} {k : ℕ}
    (f : Fin (k+1) ↪ S) : Finset X :=
  Finset.univ.map (f.trans (Function.Embedding.subtype _))

/-- A least-first head embedding determines a chosen support and an ordering of its tail. -/
private noncomputable def octOrderedHead {X : Type*} [LinearOrder X] (S : Finset X) (k : ℕ) :
    {f : Fin (k+1) ↪ S // ∀ j, f 0≤f j} ≃ Σ _B : S.powersetCard (k+1), Perm (Fin k) := by
  classical
  let B (f : Fin (k+1) ↪ S) := octOrderedHeadSet f
  have sub (f : Fin (k+1) ↪ S) : B f ⊆ S := by
    intro x hx
    obtain ⟨i,-,rfl⟩ := Finset.mem_map.mp hx
    exact (f i).property
  have card (f : Fin (k+1) ↪ S) : (B f).card=k+1 := by
    simp [B,octOrderedHeadSet]
  let get (f : Fin (k+1) ↪ S) : (Fin (k+1) ≃ B f) :=
    Equiv.ofBijective (fun i => ⟨f i,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)
      ⟨fun i j h => f.injective (Subtype.ext (congrArg (fun x : B f => x.val) h)),fun ⟨x,hx⟩ => by
        obtain ⟨i,-,rfl⟩ := Finset.mem_map.mp hx
        exact ⟨i,rfl⟩⟩
  let F : {f : Fin (k+1) ↪ S // ∀ j, f 0≤f j} →
      Σ A : S.powersetCard (k+1), {e : Fin (k+1) ≃ A.val // ∀ j, e 0≤e j} := fun f =>
    ⟨⟨B f.val,Finset.mem_powersetCard.mpr ⟨sub f.val,card f.val⟩⟩,get f.val,f.property⟩
  refine (Equiv.ofBijective F ⟨?_,?_⟩).trans
    (Equiv.sigmaCongrRight fun A => octOrderedAnchor A.val (Finset.mem_powersetCard.mp A.property).2)
  · intro f g h
    apply Subtype.ext
    ext i
    have H := congrArg (fun q : Σ A : S.powersetCard (k+1),
      {e : Fin (k+1) ≃ A.val // ∀ j, e 0≤e j} => (q.2.val i).val) h
    exact H
  · rintro ⟨A,e⟩
    let f : Fin (k+1) ↪ S := e.val.toEmbedding.trans
      ⟨fun x => ⟨x.val,(Finset.mem_powersetCard.mp A.property).1 x.property⟩,
        fun _ _ h => Subtype.ext (congrArg (fun x : S => x.val) h)⟩
    have first : ∀ j, f 0≤f j := e.property
    have same : B f=A.val := by
      ext x
      constructor
      · intro hx
        obtain ⟨i,-,rfl⟩ := Finset.mem_map.mp hx
        exact (e.val i).property
      · intro hx
        obtain ⟨i,hi⟩ := e.val.surjective ⟨x,hx⟩
        exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,congrArg Subtype.val hi⟩
    refine ⟨⟨f,first⟩,?_⟩
    have same' : (F ⟨f,first⟩).1 = A := Subtype.ext same
    have extHead (b c : Σ A : S.powersetCard (k+1),
        {e : Fin (k+1) ≃ A.val // ∀ j, e 0≤e j})
        (eq : b.1=c.1) (point : ∀ i, (b.2.val i).val=(c.2.val i).val) : b=c := by
      obtain ⟨B,e⟩ := b
      obtain ⟨C,g⟩ := c
      dsimp only at eq point
      subst C
      exact congrArg (Sigma.mk B) (Subtype.ext (Equiv.ext fun i => Subtype.ext (point i)))
    exact extHead _ _ same' (fun _ => rfl)

private noncomputable def octOrderedRest {X : Type*} [LinearOrder X] {S : Finset X} {k : ℕ}
    (b : Fin (k+1) ↪ S) :
    ↥(Set.range b)ᶜ ≃ (S \ octOrderedHeadSet b : Finset X) := by
  classical
  have prop (x : S) : x ∉ Set.range b ↔ x.val ∉ octOrderedHeadSet b := by
    apply not_congr
    constructor
    · rintro ⟨i,rfl⟩
      exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
    · intro h
      obtain ⟨i,-,hi⟩ := Finset.mem_map.mp h
      exact ⟨i,Subtype.ext hi⟩
  exact
    { toFun := fun x => ⟨x.val.val, Finset.mem_sdiff.mpr ⟨x.val.property,(prop x.val).mp x.property⟩⟩
      invFun := fun x => ⟨⟨x.val,(Finset.mem_sdiff.mp x.property).1⟩,
        (prop _).mpr (Finset.mem_sdiff.mp x.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private noncomputable def octOrderedSplit {X : Type*} [LinearOrder X]
    (S : Finset X) (k : ℕ) (ks : List ℕ) :
    {f : orderCycleOrderedSlots (k::ks) ↪ S // orderCycleOrderedFirst (k::ks) f} ≃
      Σ b : {f : Fin (k+1) ↪ S // ∀ j, f 0 ≤ f j},
        {g : orderCycleOrderedSlots ks ↪ (S \ octOrderedHeadSet b.val : Finset X) //
          orderCycleOrderedFirst ks g} := by
  let R (b : Fin (k+1) ↪ S) := (orderCycleOrderedSlots ks ↪ ↥(Set.range b)ᶜ)
  let H (b : Fin (k+1) ↪ S) := ∀ j, b 0 ≤ b j
  let T (b : Fin (k+1) ↪ S) (g : R b) :=
    orderCycleOrderedFirst ks (fun a => (g a).val)
  let raw : (orderCycleOrderedSlots (k::ks) ↪ S) ≃ Σ b, R b :=
    Equiv.sumEmbeddingEquivSigmaEmbeddingRestricted
  let e₁ : {f : orderCycleOrderedSlots (k::ks) ↪ S // orderCycleOrderedFirst (k::ks) f} ≃
      {q : (Σ b, R b) // H q.1 ∧ T q.1 q.2} := raw.subtypeEquiv (fun _ => Iff.rfl)
  let e₂ : {q : (Σ b, R b) // H q.1 ∧ T q.1 q.2} ≃
      (Σ b : {b // H b}, {g : R b.val // T b.val g}) :=
    { toFun := fun q => ⟨⟨q.val.1,q.property.1⟩,q.val.2,q.property.2⟩
      invFun := fun q => ⟨⟨q.1.val,q.2.val⟩,q.1.property,q.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e₃ (b : {b // H b}) : {g : R b.val // T b.val g} ≃
      {g : orderCycleOrderedSlots ks ↪ (S \ octOrderedHeadSet b.val : Finset X) //
        orderCycleOrderedFirst ks g} :=
    (Equiv.embeddingCongr (Equiv.refl _) (octOrderedRest b.val)).subtypeEquiv fun g =>
      octOrderedFirstTransport ks (fun a => (g a).val)
        (((Equiv.refl _).embeddingCongr (octOrderedRest b.val)) g) (fun _ _ => Iff.rfl)
  exact e₁.trans (e₂.trans (Equiv.sigmaCongrRight e₃))

/-- Select the next support and its least-first spelling; then recurse on the unused points. -/
noncomputable def orderCycleSuccessiveOrdered {X : Type*} [LinearOrder X] (S : Finset X)
    (ks : List ℕ) :
    {f : orderCycleOrderedSlots ks ↪ S // orderCycleOrderedFirst ks f} ≃
      orderCycleSuccessiveChoices S (ks.map Nat.succ) := by
  induction ks generalizing S with
  | nil =>
    let f : PEmpty ↪ S := ⟨PEmpty.elim,fun x => x.elim⟩
    exact
      { toFun := fun _ => PUnit.unit
        invFun := fun _ => ⟨f,trivial⟩
        left_inv := fun x => by
          apply Subtype.ext
          apply Function.Embedding.ext
          intro t
          cases t
        right_inv := fun _ => rfl }
  | cons k ks ih =>
    let H := {b : Fin (k+1) ↪ S // ∀ j, b 0 ≤ b j}
    let e := octOrderedHead S k
    have B (b : H) : (e b).1.val = octOrderedHeadSet b.val := rfl
    change _ ≃ (Σ B : S.powersetCard (k+1),
      Perm (Fin (k+1-1)) × orderCycleSuccessiveChoices (S \ B.val) (ks.map Nat.succ))
    simp only [Nat.add_sub_cancel]
    let r : (Σ q : (Σ _B : S.powersetCard (k+1), Perm (Fin k)),
        orderCycleSuccessiveChoices (S \ q.1.val) (ks.map Nat.succ)) ≃
        (Σ B : S.powersetCard (k+1),
          Perm (Fin k) × orderCycleSuccessiveChoices (S \ B.val) (ks.map Nat.succ)) :=
      { toFun := fun q => ⟨q.1.1,q.1.2,q.2⟩
        invFun := fun q => ⟨⟨q.1,q.2.1⟩,q.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine (octOrderedSplit S k ks).trans ((Equiv.sigmaCongr e (fun b => ?_)).trans r)
    rw [B]
    exact ih _

end OrderCycleSuccessiveBridge

section OrderCycleSequentialIndex

open Equiv
open scoped BigOperators Nat

private def octOrderedSigmaStep {r : ℕ} (k : Fin (r+1) → ℕ) :
    (Fin (k 0+1) ⊕ Σ i : Fin r, Fin (k i.succ+1)) ≃ Σ i : Fin (r+1), Fin (k i+1) where
  toFun := fun
    | .inl x => ⟨0,x⟩
    | .inr ⟨i,x⟩ => ⟨i.succ,x⟩
  invFun := fun ⟨i,x⟩ =>
    (Fin.cases (motive := fun i => Fin (k i+1) → _) Sum.inl
      (fun j y => Sum.inr ⟨j,y⟩) i) x
  left_inv := by
    rintro (x|⟨j,y⟩)
    · simp [Fin.cases_zero]
    · simp [Fin.cases_succ]
  right_inv := by
    rintro ⟨i,x⟩
    induction i using Fin.cases with
    | zero => rfl
    | succ i => rfl

/-- A list of brackets presents the same positions as a sigma family over the bracket indices.
This reindexing keeps the distinguished slot of each bracket. -/
private theorem octOrderedSigma {X : Type*} [Preorder X] {r : ℕ} (k : Fin r → ℕ) :
    ∃ e : orderCycleOrderedSlots (List.ofFn k) ≃ (Σ i : Fin r, Fin (k i+1)),
      ∀ f : orderCycleOrderedSlots (List.ofFn k) → X,
        orderCycleOrderedFirst (List.ofFn k) f ↔
          ∀ i j, f (e.symm ⟨i,0⟩) ≤ f (e.symm ⟨i,j⟩) := by
  induction r with
  | zero =>
    rw [List.ofFn_zero]
    let e : orderCycleOrderedSlots [] ≃ (Σ i : Fin 0, Fin (k i+1)) :=
      { toFun := PEmpty.elim
        invFun := fun p => Fin.elim0 p.1
        left_inv := fun x => x.elim
        right_inv := fun p => Fin.elim0 p.1 }
    refine ⟨e,?_⟩
    intro f
    exact ⟨fun _ i => Fin.elim0 i,fun _ => trivial⟩
  | succ r ih =>
    rw [List.ofFn_succ]
    let t (i : Fin r) := k i.succ
    obtain ⟨e,he⟩ := ih t
    let s := ((Equiv.refl (Fin (k 0+1))).sumCongr e).trans (octOrderedSigmaStep k)
    refine ⟨s,fun f => ?_⟩
    change ((∀ j, f (Sum.inl 0) ≤ f (Sum.inl j)) ∧
        orderCycleOrderedFirst (List.ofFn t) (f ∘ Sum.inr)) ↔ _
    rw [he (f ∘ Sum.inr)]
    constructor
    · rintro ⟨h0,ht⟩ i
      induction i using Fin.cases with
      | zero => intro j; exact h0 j
      | succ i => intro j; exact ht i j
    · intro h
      exact ⟨fun j => h 0 j,fun i j => h i.succ j⟩

end OrderCycleSequentialIndex

section OrderCycleSequentialCount

open Equiv Equiv.Perm
open scoped BigOperators Nat

/-- Count by successively choosing supports and least-first orders, then forget the order of
brackets of equal length. No quotient by rotations is taken in the successive choices. -/
theorem orderCycleCountBySuccessiveChoices {n : ℕ} (m : Fin n → ℕ)
    (weight : ∑ i, (i.val+1)*m i=n) :
    Nat.card {σ : Perm (Fin n) // σ.cycleType=orderCycleTemplateExpectedType m} =
      n ! / (∏ i, (i.val+1)^(m i)*(m i)!) := by
  classical
  let β := Σ i : Fin n, Fin (m i)
  let e : Fin (Fintype.card β) ≃ β := (Fintype.equivFin β).symm
  let k (i : Fin (Fintype.card β)) := (e i).1.val
  let ls := List.ofFn k
  let S : Finset (Fin n) := Finset.univ
  let u : S ≃ Fin n :=
    { toFun := Subtype.val
      invFun := fun i => ⟨i,Finset.mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  obtain ⟨s,hs⟩ := octOrderedSigma (X := Fin n) k
  let f (i : Fin (Fintype.card β)) := (ZMod.finEquiv (k i+1)).toEquiv
  let z₀ : (Σ b : β, ZMod (b.1.val+1)) ≃ orderCycleTemplateSlots m :=
    { toFun := fun ⟨⟨i,j⟩,x⟩ => octSlot i j x
      invFun := fun ⟨i,j,x⟩ => ⟨⟨i,j⟩,x⟩
      left_inv := fun ⟨⟨_,_⟩,_⟩ => rfl
      right_inv := fun ⟨_,_,_⟩ => rfl }
  let z : (Σ i : Fin (Fintype.card β), Fin (k i+1)) ≃ orderCycleTemplateSlots m :=
    (Equiv.sigmaCongr e f).trans z₀
  have zf (i : Fin (Fintype.card β)) (x : Fin (k i+1)) :
      z ⟨i,x⟩ = octSlot (e i).1 (e i).2 (f i x) := rfl
  have zero (i : Fin (Fintype.card β)) : f i 0 = 0 := (ZMod.finEquiv (k i+1)).map_zero
  have sorted :
      {F : orderCycleTemplateSlots m ≃ Fin n // orderCycleLeastFirst F} ≃
        {F : orderCycleOrderedSlots ls ≃ Fin n // orderCycleOrderedFirst ls F} := by
    let eq := Equiv.equivCongr (s.trans z).symm (Equiv.refl (Fin n))
    refine eq.subtypeEquiv (fun F => ?_)
    rw [hs (eq F)]
    have atL (i : Fin (Fintype.card β)) (x : Fin (k i+1)) :
        eq F (s.symm ⟨i,x⟩) = F (z ⟨i,x⟩) := by
      change F (z (s (s.symm ⟨i,x⟩))) = _
      rw [Equiv.apply_symm_apply]
    constructor
    · intro first i x
      rw [atL,atL,zf,zf,zero]
      exact first (e i).1 (e i).2 (f i x)
    · intro first
      have atBracket (b : Fin (Fintype.card β)) (x : ZMod (k b+1)) :
          F (octSlot (e b).1 (e b).2 0) ≤ F (octSlot (e b).1 (e b).2 x) := by
        obtain ⟨c,rfl⟩ := (f b).surjective x
        simpa only [atL,zf,zero] using first b c
      have all (b : β) (x : ZMod (b.1.val+1)) :
          F (octSlot b.1 b.2 0) ≤ F (octSlot b.1 b.2 x) := by
        obtain ⟨a,rfl⟩ := e.surjective b
        exact atBracket a x
      exact fun i j x => all ⟨i,j⟩ x
  have cover : Fintype.card (orderCycleOrderedSlots ls) = Fintype.card S := by
    rw [Fintype.card_congr (s.trans z),orderCycleTemplateSlotCount,weight,
      Fintype.card_congr u,Fintype.card_fin]
  let g : (orderCycleOrderedSlots ls ≃ Fin n) → (orderCycleOrderedSlots ls ↪ S) :=
    fun F => (F.trans u.symm).toEmbedding
  have gBij : Function.Bijective g := by
    refine ⟨fun a b h => Equiv.ext (fun x => ?_), fun b => ?_⟩
    · have eq := congrArg (fun t : orderCycleOrderedSlots ls ↪ S => t x) h
      exact u.symm.injective eq
    · exact ⟨(Equiv.ofBijective b ⟨b.injective,
        (Fintype.bijective_iff_injective_and_card b).mpr ⟨b.injective,cover⟩|>.2⟩).trans u,
        Function.Embedding.ext (fun x => u.symm_apply_apply (b x))⟩
  let rooted : {F : orderCycleOrderedSlots ls ≃ Fin n // orderCycleOrderedFirst ls F} ≃
      {F : orderCycleOrderedSlots ls ↪ S // orderCycleOrderedFirst ls F} :=
    (Equiv.ofBijective g gBij).subtypeEquiv fun F => octOrderedFirstTransport ls F (g F) (fun _ _ => Iff.rfl)
  let selected := sorted.trans (rooted.trans (orderCycleSuccessiveOrdered S ls))
  have cardS : S.card=n := by simp [S]
  have sumL : (ls.map Nat.succ).sum=n := by
    rw [← orderCycleOrderedSlotsCard,cover,Fintype.card_congr u,Fintype.card_fin]
  have prodL : (ls.map Nat.succ).prod=∏ i, (i.val+1)^(m i) := by
    rw [show ls.map Nat.succ=List.ofFn (fun i => (e i).1.val+1) by simp [ls,k,List.map_ofFn]; rfl,
      List.prod_ofFn,e.prod_comp (fun b => b.1.val+1)]
    change (∏ b : (Σ i : Fin n, Fin (m i)), (b.1.val+1)) = _
    rw [Fintype.prod_sigma]
    simp
  have positive (a : ℕ) (ha : a ∈ ls.map Nat.succ) : 0<a := by
    obtain ⟨x,-,rfl⟩ := List.mem_map.mp ha
    exact Nat.succ_pos _
  have seq := orderCycleSuccessiveTelescopes (ls.map Nat.succ) positive
  rw [sumL,prodL] at seq
  have actual := (Nat.card_congr selected).trans (orderCycleSuccessiveCount S (ls.map Nat.succ))
  rw [cardS] at actual
  let F₀ := octChooseFilling (weight.trans (Fintype.card_fin n).symm)
  have fibres := orderCycleSuccessiveForgetCount F₀
  rw [orderCycleTemplateExactReadType F₀ (Fintype.card_fin n),actual] at fibres
  rw [Finset.prod_mul_distrib]
  let A := ∏ i : Fin n, (i.val+1)^(m i)
  let B := ∏ i : Fin n, (m i)!
  let C := Nat.card {σ : Perm (Fin n) // σ.cycleType=orderCycleTemplateExpectedType m}
  change C=n ! / (A*B)
  have ab : 0 < A*B :=
    Nat.mul_pos (Finset.prod_pos fun i _ => Nat.pow_pos (Nat.succ_pos _))
      (Finset.prod_pos fun i _ => Nat.factorial_pos _)
  have exactCount : C*(A*B)=n ! := by
    change C*B=orderCycleSuccessiveNumber n (ls.map Nat.succ) at fibres
    calc
      _ = (C*B)*A := by ac_rfl
      _ = n ! := by rw [fibres]; exact seq
  rw [← exactCount,Nat.mul_div_cancel _ ab]

end OrderCycleSequentialCount

end

section

section OrderCycleTypeExerciseTables

open Equiv Equiv.Perm

private abbrev octWord {n : ℕ} (entries : List (Fin n)) : Perm (Fin n) := entries.formPerm

private theorem octWordCycleType {X : Type*} [Fintype X] [DecidableEq X]
    (l : List X) (nodup : l.Nodup) (len : 2≤l.length) :
    l.formPerm.cycleType = {l.length} := by
  rw [(List.isCycle_formPerm nodup len).cycleType]
  rw [List.supportFinset_formPerm_of_nodup l nodup]
  · simp [List.toFinset_card_of_nodup nodup]
  · intro x ex
    rw [ex] at len
    simp at len

private theorem octDisjoint {X : Type*} {p q : Perm X}
    (h : ∀ x, p x=x ∨ q x=x) : p.Disjoint q :=
  Equiv.Perm.disjoint_iff_eq_or_eq.mpr h

theorem orderCycleExercise01a :
    let p : Perm (Fin 8) := octWord [0,2,4] * octWord [1,6] * octWord [3,7]
    (∀ i, p i=(![2,6,4,7,0,5,1,3] : Fin 8 → Fin 8) i) ∧
      p.cycleType=({3,2,2} : Multiset ℕ) ∧ orderOf p=6 := by
  dsimp only
  have dj₁ : (octWord [0,2,4] : Perm (Fin 8)).Disjoint (octWord [1,6]) := octDisjoint (by decide)
  have dj₂ : ((octWord [0,2,4] : Perm (Fin 8)) * octWord [1,6]).Disjoint (octWord [3,7]) :=
    octDisjoint (by decide)
  have h₁ := octWordCycleType ([0,2,4] : List (Fin 8)) (by decide) (by decide)
  have h₂ := octWordCycleType ([1,6] : List (Fin 8)) (by decide) (by decide)
  have h₃ := octWordCycleType ([3,7] : List (Fin 8)) (by decide) (by decide)
  have types : ((octWord [0,2,4] : Perm (Fin 8))*octWord [1,6]*octWord [3,7]).cycleType =
      ({3,2,2} : Multiset ℕ) := by
    rw [dj₂.cycleType_mul,dj₁.cycleType_mul,h₁,h₂,h₃]
    decide
  exact ⟨by decide,types,by rw [← lcm_cycleType,types]; decide⟩

theorem orderCycleExercise01b :
    let p : Perm (Fin 5) := octWord [0,1,2] * octWord [2,3,4]
    p=octWord [0,1,2,3,4] ∧ orderOf p=5 := by
  dsimp only
  have eq : ((octWord [0,1,2] : Perm (Fin 5))*octWord [2,3,4])=octWord [0,1,2,3,4] := by decide
  exact ⟨eq,by rw [eq,← lcm_cycleType,octWordCycleType _ (by decide) (by decide)]; decide⟩

theorem orderCycleExercise01c :
    let p : Perm (Fin 6) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 *
      Equiv.swap 3 4 * Equiv.swap 4 5
    p=octWord [0,1,2,3,4,5] ∧ orderOf p=6 := by
  dsimp only
  have eq : (Equiv.swap (0 : Fin 6) 1 * Equiv.swap 1 2 * Equiv.swap 2 3 *
      Equiv.swap 3 4 * Equiv.swap 4 5) = octWord [0,1,2,3,4,5] := by decide
  exact ⟨eq,by rw [eq,← lcm_cycleType,octWordCycleType _ (by decide) (by decide)]; decide⟩

private abbrev octResidue11 := {a : ZMod 11 // a≠0}

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private def octStepThree : Perm octResidue11 where
  toFun x := ⟨3*x.val, mul_ne_zero (by decide) x.property⟩
  invFun x := ⟨4*x.val, mul_ne_zero (by decide) x.property⟩
  left_inv x := Subtype.ext (by
    change 4*(3*x.val)=x.val
    have unit : (4 : ZMod 11)*3=1 := by decide
    rw [← mul_assoc,unit,one_mul])
  right_inv x := Subtype.ext (by
    change 3*(4*x.val)=x.val
    have unit : (3 : ZMod 11)*4=1 := by decide
    rw [← mul_assoc,unit,one_mul])

private abbrev octResidue (x : ZMod 11) (nz : x≠0 := by decide) : octResidue11 := ⟨x,nz⟩

private def octFirstFive : List octResidue11 := [octResidue 1,octResidue 3,octResidue 9,octResidue 5,octResidue 4]
private def octSecondFive : List octResidue11 := [octResidue 2,octResidue 6,octResidue 7,octResidue 10,octResidue 8]

theorem orderCycleExercise01d :
    octStepThree=octFirstFive.formPerm*octSecondFive.formPerm ∧
    octStepThree.cycleType=({5,5} : Multiset ℕ) ∧ orderOf octStepThree=5 := by
  have eq : octStepThree=octFirstFive.formPerm*octSecondFive.formPerm := by decide
  have dj : octFirstFive.formPerm.Disjoint octSecondFive.formPerm := octDisjoint (by decide)
  have h₁ := octWordCycleType octFirstFive (by decide) (by decide)
  have h₂ := octWordCycleType octSecondFive (by decide) (by decide)
  have types : octStepThree.cycleType=({5,5} : Multiset ℕ) := by
    rw [eq,dj.cycleType_mul,h₁,h₂]
    decide
  exact ⟨eq,types,by rw [← lcm_cycleType,types]; decide⟩

private def octFourCycle : Perm (Fin 4) := octWord [0,2,1,3]
private def octFiveCycle : Perm (Fin 5) := octWord [0,3,1,4,2]

theorem orderCycleExercise02a :
    octFourCycle^2=octWord [0,1]*octWord [2,3] ∧ octFourCycle^3=octWord [0,3,1,2] ∧
    octFourCycle^3=octFourCycle⁻¹ ∧ octFourCycle^4=1 := by decide

theorem orderCycleExercise02b :
    octFiveCycle^2=octWord [0,1,2,3,4] ∧ octFiveCycle^3=octWord [0,4,3,2,1] ∧
    octFiveCycle^4=octWord [0,2,4,1,3] ∧ octFiveCycle^4=octFiveCycle⁻¹ ∧ octFiveCycle^5=1 := by decide

theorem orderCycleExercise02StepAround :
    (∀ (i m : Fin 4),
      (octFourCycle^m.val) ((![0,2,1,3] : Fin 4 → Fin 4) i)=(![0,2,1,3] : Fin 4 → Fin 4) (i+m)) ∧
    (∀ (i m : Fin 5),
      (octFiveCycle^m.val) ((![0,3,1,4,2] : Fin 5 → Fin 5) i)=(![0,3,1,4,2] : Fin 5 → Fin 5) (i+m)) := by decide

end OrderCycleTypeExerciseTables

end

section

section OrderCycleTypeExerciseCensus

open Equiv Equiv.Perm
open scoped BigOperators Nat

private theorem octTemplateExact {n : ℕ} (m : Fin n → ℕ) (type : Multiset ℕ) (N : ℕ)
    (weight : ∑ i, (i.val+1)*m i=n)
    (shape : orderCycleTemplateExpectedType m=type)
    (division : (n ! / (∏ i, (i.val+1)^(m i)*(m i)!))=N) :
    Nat.card {σ : Perm (Fin n) // σ.cycleType=type}=N := by
  rw [← shape, orderCycleCountByTemplate m weight, division]

private def octSingleMultiplicity (n k : ℕ) (i : Fin n) : ℕ :=
  if i.val=0 then n-k else if i.val+1=k then 1 else 0

/-- The arithmetic specialization obtained by filling one long bracket and singleton brackets. -/
theorem orderCycleCountSingleCycleFormula (n k : ℕ) (lo : 2≤k) (hi : k≤n) :
    Nat.card {σ : Perm (Fin n) // σ.cycleType=({k} : Multiset ℕ)} =
      n ! / (k*(n-k)!) := by
  let m := octSingleMultiplicity n k
  let z : Fin n := ⟨0,by omega⟩
  let h : Fin n := ⟨k-1,by omega⟩
  have zh : z≠h := fun e => by
    have := congrArg Fin.val e
    dsimp [z,h] at this
    omega
  have kval : h.val+1=k := by dsimp [h]; omega
  have hnz : h.val≠0 := by dsimp [h]; omega
  have m0 : m z=n-k := by simp [m,z,octSingleMultiplicity]
  have mh : m h=1 := by simp [m,octSingleMultiplicity,hnz,kval]
  have others (i : Fin n) (n0 : i≠z) (nk : i≠h) : m i=0 := by
    have ne0 : i.val ≠ 0 := fun e => n0 (Fin.ext e)
    have nek : i.val+1 ≠ k := fun e => nk (Fin.ext (Nat.succ.inj (e.trans kval.symm)))
    simp [m,octSingleMultiplicity,ne0,nek]
  have sum : ∑ i, (i.val+1)*m i=n := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ z)]
    have hin : h∈(Finset.univ : Finset (Fin n)).erase z :=
      Finset.mem_erase.mpr ⟨zh.symm,Finset.mem_univ _⟩
    rw [Finset.sum_eq_single_of_mem h hin]
    · rw [m0,mh,kval]
      change k*1+1*(n-k)=n
      omega
    · intro i inSet ne
      rw [others i (Finset.ne_of_mem_erase inSet) ne,mul_zero]
  have shape : orderCycleTemplateExpectedType m=({k} : Multiset ℕ) := by
    rw [orderCycleTemplateExpectedType,Finset.sum_eq_single h]
    · simp [hnz,mh,kval]
    · intro i _ ne
      by_cases iz : i.val=0
      · simp [iz]
      · simp [iz,others i (fun e => iz (congrArg Fin.val e)) ne]
    · simp
  rw [← shape,orderCycleCountByTemplate m sum]
  congr 1
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ z)]
  have hin : h∈(Finset.univ : Finset (Fin n)).erase z :=
    Finset.mem_erase.mpr ⟨zh.symm,Finset.mem_univ _⟩
  rw [Finset.prod_eq_single_of_mem h hin]
  · rw [m0,mh,kval]
    simp [z]
  · intro i inSet ne
    rw [others i (Finset.ne_of_mem_erase inSet) ne,pow_zero,Nat.factorial_zero,mul_one]

theorem orderCycleCountSingleCycleChoose (n k : ℕ) (lo : 2≤k) (hi : k≤n) :
    Nat.card {σ : Perm (Fin n) // σ.cycleType=({k} : Multiset ℕ)} =
      n.choose k * (k-1)! := by
  rw [orderCycleCountSingleCycleFormula n k lo hi]
  apply Nat.div_eq_of_eq_mul_left
  · positivity
  · have h := Nat.choose_mul_factorial_mul_factorial hi
    calc
      n ! = n.choose k * k ! * (n-k)! := h.symm
      _ = (n.choose k * (k-1)!) * (k*(n-k)!) := by
        have kk : k ! = k*(k-1)! := by
          calc
            k ! = ((k-1)+1)! := congrArg Nat.factorial (by omega)
            _ = k*(k-1)! := by rw [Nat.factorial_succ]; congr 1; omega
        rw [kk]
        ring

theorem orderCycleCountFullCycles (n : ℕ) (lo : 2≤n) :
    Nat.card {σ : Perm (Fin n) // σ.cycleType=({n} : Multiset ℕ)} = (n-1)! := by
  rw [orderCycleCountSingleCycleChoose n n lo le_rfl, Nat.choose_self,one_mul]

theorem orderCycleExercise03SingleCycleCounts :
    Nat.card {σ : Perm (Fin 5) // σ.cycleType=({3} : Multiset ℕ)}=20 ∧
    Nat.card {σ : Perm (Fin 6) // σ.cycleType=({4} : Multiset ℕ)}=90 ∧
    Nat.card {σ : Perm (Fin 7) // σ.cycleType=({7} : Multiset ℕ)}=720 := by
  rw [orderCycleCountSingleCycleChoose 5 3 (by decide) (by decide),
    orderCycleCountSingleCycleChoose 6 4 (by decide) (by decide),
    orderCycleCountFullCycles 7 (by decide)]
  decide

private def octOddProduct (r : ℕ) : ℕ := ∏ j ∈ Finset.range r, (2*j+1)

theorem orderCycleExercise03OddProductFormula (r : ℕ) :
    (2*r)! = (2^r*r !)*octOddProduct r ∧ (2*r)!/(2^r*r !)=octOddProduct r := by
  have product : (2*r)! = (2^r*r !)*octOddProduct r := by
    induction r with
    | zero => decide
    | succ r ih =>
      rw [show 2*(r+1)=(2*r+1)+1 by omega,Nat.factorial_succ,Nat.factorial_succ,
        pow_succ,Nat.factorial_succ,octOddProduct,Finset.prod_range_succ,← octOddProduct,ih]
      ring
  exact ⟨product,Nat.div_eq_of_eq_mul_left (by positivity) (product.trans (Nat.mul_comm _ _))⟩

theorem orderCycleExercise03PairingFormula (r : ℕ) :
    Nat.card {σ : Perm (Fin (2*r)) // σ.cycleType=Multiset.replicate r 2} = octOddProduct r := by
  cases r with
  | zero =>
    trans 0 ! / (∏ i : Fin 0, (i.val+1)^((fun _ => 0) i)*((fun _ => 0) i)!)
    · apply octTemplateExact (fun _ => 0) _ _ <;> simp [orderCycleTemplateExpectedType]
    · decide
  | succ r =>
    let two : Fin (2*(r+1)) := ⟨1,by omega⟩
    let m (i : Fin (2*(r+1))) := if i=two then r+1 else 0
    have weight : ∑ i, (i.val+1)*m i=2*(r+1) := by
      rw [Finset.sum_eq_single two]
      · simp [m,two]
      · intro i _ ne; simp [m,ne]
      · simp
    have shape : orderCycleTemplateExpectedType m=Multiset.replicate (r+1) 2 := by
      rw [orderCycleTemplateExpectedType,Finset.sum_eq_single two]
      · simp [m,two]
      · intro i _ ne
        by_cases z : i.val=0 <;> simp [m,ne,z]
      · simp
    rw [← shape,orderCycleCountByTemplate m weight,Finset.prod_eq_single two]
    · simpa only [m,ite_eq_left rfl] using (orderCycleExercise03OddProductFormula (r+1)).2
    · intro i _ ne; simp [m,ne]
    · simp

theorem orderCycleExercise03OtherCounts :
    Nat.card {σ : Perm (Fin 6) // σ.cycleType=({2,2,2} : Multiset ℕ)}=15 ∧
    Nat.card {σ : Perm (Fin 8) // σ.cycleType=({2,2,2,2} : Multiset ℕ)}=105 ∧
    Nat.card {σ : Perm (Fin 6) // σ.cycleType=({3,3} : Multiset ℕ)}=40 ∧
    Nat.card {σ : Perm (Fin 6) // σ.cycleType=({2,2} : Multiset ℕ)}=45 := by
  refine ⟨?_,?_,?_,?_⟩
  · exact octTemplateExact ![0,3,0,0,0,0] _ _ (by decide) (by decide) (by decide)
  · exact octTemplateExact ![0,4,0,0,0,0,0,0] _ _ (by decide) (by decide) (by decide)
  · exact octTemplateExact ![0,0,2,0,0,0] _ _ (by decide) (by decide) (by decide)
  · exact octTemplateExact ![2,2,0,0,0,0] _ _ (by decide) (by decide) (by decide)

end OrderCycleTypeExerciseCensus

section OrderCycleTypeExerciseSixCensus

open Equiv Equiv.Perm
open scoped BigOperators Nat

private def octTypesSix : Finset (Multiset ℕ) :=
  {0,{2},{2,2},{2,2,2},{3},{3,3},{4},{2,4},{5},{2,3},{6}}

theorem orderCycleExercise04EveryType (p : Perm (Fin 6)) : p.cycleType ∈ octTypesSix :=
  orderNamedTypeFromParts p _ (by decide)

private def octCountSix (t : Multiset ℕ) : ℕ :=
  if t=0 then 1 else if t={2} then 15 else if t={2,2} then 45 else if t={2,2,2} then 15 else
  if t={3} then 40 else if t={3,3} then 40 else if t={4} then 90 else if t={2,4} then 90 else
  if t={5} then 144 else if t={2,3} then 120 else if t={6} then 120 else 0

theorem orderCycleExercise04CountEachType (t : Multiset ℕ) (ht : t∈octTypesSix) :
    Nat.card {p : Perm (Fin 6) // p.cycleType=t}=octCountSix t := by
  simp only [octTypesSix,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact octTemplateExact ![6,0,0,0,0,0] _ _ (by decide) (by decide) (by decide)
  · exact octTemplateExact ![4,1,0,0,0,0] _ _ (by decide) (by decide) (by decide)
  · exact octTemplateExact ![2,2,0,0,0,0] _ _ (by decide) (by decide) (by decide)
  · exact octTemplateExact ![0,3,0,0,0,0] _ _ (by decide) (by decide) (by decide)
  · exact octTemplateExact ![3,0,1,0,0,0] _ _ (by decide) (by decide) (by decide)
  · exact octTemplateExact ![0,0,2,0,0,0] _ _ (by decide) (by decide) (by decide)
  · exact octTemplateExact ![2,0,0,1,0,0] _ _ (by decide) (by decide) (by decide)
  · exact octTemplateExact ![0,1,0,1,0,0] _ _ (by decide) (by decide) (by decide)
  · exact octTemplateExact ![1,0,0,0,1,0] _ _ (by decide) (by decide) (by decide)
  · exact octTemplateExact ![1,1,1,0,0,0] _ _ (by decide) (by decide) (by decide)
  · exact octTemplateExact ![0,0,0,0,0,1] _ _ (by decide) (by decide) (by decide)

theorem orderCycleExercise04EachOrder (d : ℕ) :
    Nat.card {p : Perm (Fin 6) // orderOf p=d} =
      ∑ t∈octTypesSix.filter (fun t => t.lcm=d), octCountSix t := by
  classical
  let S := (Finset.univ : Finset (Perm (Fin 6))).filter (fun p => orderOf p=d)
  let T := octTypesSix.filter (fun t => t.lcm=d)
  have fMaps (p : Perm (Fin 6)) (hp : p∈S) : p.cycleType∈T :=
    Finset.mem_filter.mpr ⟨orderCycleExercise04EveryType p,
      (lcm_cycleType p).trans (Finset.mem_filter.mp hp).2⟩
  have partition := Finset.sum_fiberwise_of_maps_to (s := S) (t := T)
    (g := fun p : Perm (Fin 6) => p.cycleType) fMaps (fun _ => (1 : ℕ))
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at partition
  have source : Nat.card {p : Perm (Fin 6) // orderOf p=d}=S.card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype S (fun p => by simp [S])
  rw [source,← partition]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' := Finset.mem_filter.mp ht
  trans Nat.card {p : Perm (Fin 6) // p.cycleType=t}
  · rw [Nat.card_eq_fintype_card]
    symm
    apply Fintype.card_of_subtype
    intro p
    simp only [S, Finset.mem_filter, Finset.mem_univ,true_and]
    exact ⟨fun h => h.2, fun e => ⟨(lcm_cycleType p).symm.trans (e ▸ ht'.2),e⟩⟩
  · exact orderCycleExercise04CountEachType t ht'.1

theorem orderCycleExercise04Census (d : ℕ) :
    Nat.card {p : Perm (Fin 6) // orderOf p=d} =
      if d=1 then 1 else if d=2 then 75 else if d=3 then 80 else if d=4 then 180 else
      if d=5 then 144 else if d=6 then 240 else 0 := by
  rw [orderCycleExercise04EachOrder]
  by_cases h : d≤6
  · interval_cases d <;> decide
  · have empty : octTypesSix.filter (fun t => t.lcm=d)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨visible,eq⟩ := Finset.mem_filter.mp ht
      have all : ∀ t∈octTypesSix, t.lcm≤6 := by decide
      exact h (eq ▸ all t visible)
    rw [empty,Finset.sum_empty]
    have h1 : d≠1 := by omega
    have h2 : d≠2 := by omega
    have h3 : d≠3 := by omega
    have h4 : d≠4 := by omega
    have h5 : d≠5 := by omega
    have h6 : d≠6 := by omega
    simp [h1,h2,h3,h4,h5,h6]

end OrderCycleTypeExerciseSixCensus

end

section

section OrderCycleTypeExerciseTypes

open Equiv Equiv.Perm

theorem orderCycleExercise05CommonKillingPowers {G : Type*} [Monoid G] (p : G)
    (a : p^12=1) (b : p^18=1) : p^6=1 := by
  apply orderOf_dvd_iff_pow_eq_one.mp
  exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one a) (orderOf_dvd_of_pow_eq_one b)

theorem orderCycleExercise05OrderTenType (p : Perm (Fin 7)) (ord : orderOf p=10) :
    p.cycleType=({2,5} : Multiset ℕ) := by
  have allowed (k : ℕ) (hk : k∈p.cycleType) : k=2 ∨ k=5 := by
    have d : k∣10 := (lcm_cycleType p).trans ord ▸ Multiset.dvd_lcm hk
    have hi : k≤7 := (le_card_supportFinset_of_mem_cycleType hk).trans
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin 7))
    have lo := two_le_of_mem_cycleType hk
    interval_cases k <;> first | decide | contradiction
  have two : 2∈p.cycleType := by
    by_contra absent
    have dvd : p.cycleType.lcm∣5 := Multiset.lcm_dvd.mpr fun k hk =>
      (allowed k hk).elim (fun e => False.elim (absent (e ▸ hk))) (fun e => e.symm ▸ dvd_rfl)
    rw [lcm_cycleType,ord] at dvd
    exact (by decide : ¬10∣5) dvd
  have five : 5∈p.cycleType := by
    by_contra absent
    have dvd : p.cycleType.lcm∣2 := Multiset.lcm_dvd.mpr fun k hk =>
      (allowed k hk).elim (fun e => e.symm ▸ dvd_rfl) (fun e => False.elim (absent (e ▸ hk)))
    rw [lcm_cycleType,ord] at dvd
    exact (by decide : ¬10∣2) dvd
  have fiveLeft : 5∈p.cycleType.erase 2 := (Multiset.mem_erase_of_ne (by decide)).mpr five
  let rest := (p.cycleType.erase 2).erase 5
  have eq : p.cycleType=2 ::ₘ 5 ::ₘ rest := by
    exact (Multiset.cons_erase two).symm.trans (congrArg (2 ::ₘ ·) (Multiset.cons_erase fiveLeft).symm)
  have size := p.sum_cycleType_le
  rw [Fintype.card_fin,eq,Multiset.sum_cons,Multiset.sum_cons] at size
  have empty : rest=0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro k hk
    have mem : k∈p.cycleType := by rw [eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hk)
    have hpos := two_le_of_mem_cycleType mem
    have bound := Multiset.le_sum_of_mem hk
    omega
  rw [eq,empty]
  rfl

private def octFiveInsideSix : Perm (Fin 6) := octWord [0,1,2,3,4]

theorem orderCycleExercise05FifthPowerCounterexample :
    octFiveInsideSix.cycleType=({5} : Multiset ℕ) ∧ octFiveInsideSix^5=1 ∧
    (octFiveInsideSix^5).cycleType≠octFiveInsideSix.cycleType := by
  have h := octWordCycleType ([0,1,2,3,4] : List (Fin 6)) (by decide) (by decide)
  have pw : octFiveInsideSix^5=1 := by decide
  change octFiveInsideSix.cycleType=({5} : Multiset ℕ) at h
  exact ⟨h,pw,by rw [pw,cycleType_one,h]; decide⟩

private theorem octExpandForCoprime (m k : ℕ) (large : 2≤k) (coprime : Nat.Coprime k m) :
    orderCycleTypeExpandMoved (m : ℤ) k = {k} := by
  unfold orderCycleTypeExpandMoved orderCycleTypeExpandLength orderCycleTypeBlockLength
  simp only [orderCycleTypeGcd, Int.gcd_natCast_natCast, coprime.gcd_eq_one, Nat.div_one,
    ite_eq_left (show 1<k from large), Multiset.replicate_one]

theorem orderCycleExercise05SeventhPowerKeepsType (p : Perm (Fin 6)) :
    (p^7).cycleType=p.cycleType := by
  rw [← zpow_natCast,orderCycleTypePowerDecomposition]
  trans p.cycleType.bind (fun k => {k})
  · apply Multiset.bind_congr
    intro k hk
    have le : k≤6 := (le_card_supportFinset_of_mem_cycleType hk).trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin 6))
    exact octExpandForCoprime 7 k (two_le_of_mem_cycleType hk)
      (Nat.coprime_of_lt_prime (n := k) (p := 7)
        (zero_lt_two.trans_le (two_le_of_mem_cycleType hk)).ne' (by omega) (by decide)).symm
  · exact (Multiset.bind_singleton p.cycleType id).trans (Multiset.map_id _)

theorem orderCycleExercise05OrderFourHasFour {n : ℕ} (p : Perm (Fin n)) (ord : orderOf p=4) :
    4∈p.cycleType := by
  by_contra absent
  have kills : p.cycleType.lcm ∣ 2 := Multiset.lcm_dvd.mpr fun k hk => by
    have dv : k∣4 := (lcm_cycleType p).trans ord ▸ Multiset.dvd_lcm hk
    have hi := Nat.le_of_dvd (by decide : 0<4) dv
    have lo := two_le_of_mem_cycleType hk
    have ne : k≠4 := fun e => absent (e ▸ hk)
    interval_cases k <;> first | decide | contradiction
  rw [lcm_cycleType,ord] at kills
  exact (by decide : ¬4∣2) kills

theorem orderCycleExercise05OrderSixWithoutSix :
    let p : Perm (Fin 5) := octWord [0,1,2]*octWord [3,4]
    orderOf p=6 ∧ 6∉p.cycleType := by
  dsimp only
  have dj : (octWord [0,1,2] : Perm (Fin 5)).Disjoint (octWord [3,4]) := octDisjoint (by decide)
  have tp : ((octWord [0,1,2] : Perm (Fin 5))*octWord [3,4]).cycleType=
      ({3,2} : Multiset ℕ) := by
    rw [dj.cycleType_mul,octWordCycleType _ (by decide) (by decide),
      octWordCycleType _ (by decide) (by decide)]
    decide
  rw [← lcm_cycleType,tp]
  decide

private def octExcess (s : Multiset ℕ) : ℕ := (s.map (· - 1)).sum

private theorem octExpandedExcess (m k : ℕ) (large : 2≤k) :
    octExcess (orderCycleTypeExpandMoved (m : ℤ) k)=k-k.gcd m := by
  let d := k.gcd m
  have dpos : 0<d := Nat.gcd_pos_of_pos_left _ (zero_lt_two.trans_le large)
  have divides : d∣k := Nat.gcd_dvd_left k m
  have hd : (k/d)*d=k := Nat.div_mul_cancel divides
  have hd' : d*(k/d)=k := (Nat.mul_comm _ _).trans hd
  have kpos : 0<k := zero_lt_two.trans_le large
  have quotient : 1≤k/d := Nat.div_pos (Nat.le_of_dvd kpos divides) dpos
  unfold orderCycleTypeExpandMoved orderCycleTypeExpandLength orderCycleTypeBlockLength
  simp only [orderCycleTypeGcd,Int.gcd_natCast_natCast]
  change octExcess (if 1 < k/d then Multiset.replicate d (k/d) else 0)=k-d
  split_ifs with h
  · simp only [octExcess,Multiset.map_replicate,Multiset.sum_replicate,nsmul_eq_mul,Nat.cast_id]
    rw [Nat.mul_sub_left_distrib,hd',mul_one]
  · have one : k/d=1 := by omega
    rw [one,mul_one] at hd'
    simp [octExcess,hd']

private theorem octExpansionReducesExcess (m : ℕ) (s : Multiset ℕ)
    (large : ∀ k∈s, 2≤k) :
    octExcess (s.bind (orderCycleTypeExpandMoved (m : ℤ))) ≤ octExcess s ∧
      (octExcess (s.bind (orderCycleTypeExpandMoved (m : ℤ))) = octExcess s ↔
        ∀ k∈s, Nat.Coprime k m) := by
  induction s using Multiset.induction_on with
  | empty => simp [octExcess]
  | cons k s ih =>
    have tk := large k (Multiset.mem_cons_self _ _)
    have ⟨le,iff⟩ := ih (fun i hi => large i (Multiset.mem_cons_of_mem hi))
    have step := octExpandedExcess m k tk
    have dpos : 0 < k.gcd m := Nat.gcd_pos_of_pos_left _ (zero_lt_two.trans_le tk)
    have dle : k.gcd m≤k := Nat.gcd_le_left m (zero_lt_two.trans_le tk)
    rw [Multiset.cons_bind]
    have addExcess :
        octExcess (orderCycleTypeExpandMoved (m : ℤ) k+s.bind (orderCycleTypeExpandMoved (m : ℤ))) =
        octExcess (orderCycleTypeExpandMoved (m : ℤ) k)+octExcess (s.bind (orderCycleTypeExpandMoved (m : ℤ))) :=
      by simp [octExcess]
    have consExcess : octExcess (k ::ₘ s) = (k-1)+octExcess s := by simp [octExcess]
    rw [addExcess,consExcess,step]
    refine ⟨by omega,?_⟩
    simp only [Multiset.mem_cons,forall_eq_or_imp]
    constructor
    · intro h
      exact ⟨by change k.gcd m=1; omega,iff.mp (by omega)⟩
    · rintro ⟨h,e⟩
      change k.gcd m=1 at h
      rw [h,iff.mpr e]

private theorem octCoprimeAllLengths (m : ℕ) (s : Multiset ℕ) :
    Nat.Coprime s.lcm m ↔ ∀ k∈s, Nat.Coprime k m := by
  constructor
  · exact fun h k hk => h.of_dvd_left (Multiset.dvd_lcm hk)
  · intro h
    by_contra bad
    obtain ⟨p,prime,div,divm⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have exists_mem (t : Multiset ℕ) (d : p∣t.lcm) : ∃ k∈t, p∣k := by
      induction t using Multiset.induction_on with
      | empty => simp [prime.ne_one] at d
      | cons a t ih =>
        rw [Multiset.lcm_cons,lcm_eq_nat_lcm] at d
        rcases prime.dvd_lcm.mp d with aDiv|tDiv
        · exact ⟨a,Multiset.mem_cons_self _ _,aDiv⟩
        · obtain ⟨k,hk,hp⟩ := ih tDiv
          exact ⟨k,Multiset.mem_cons_of_mem hk,hp⟩
    obtain ⟨k,hk,dk⟩ := exists_mem s div
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,prime,dk,divm⟩) (h k hk)

/-- Summing k-1 is equivalent to counting all cycles, including singletons, on a fixed set. -/
theorem orderCycleExercise05PowerSameTypeIff {n : ℕ} (p : Perm (Fin n)) (m : ℕ) :
    (p^m).cycleType=p.cycleType ↔ Nat.Coprime m (orderOf p) := by
  rw [← zpow_natCast,orderCycleTypePowerDecomposition,← lcm_cycleType,Nat.coprime_comm,
    octCoprimeAllLengths]
  constructor
  · intro h
    exact (octExpansionReducesExcess m p.cycleType (fun _ hk => two_le_of_mem_cycleType hk)).2.mp
      (congrArg octExcess h)
  · intro h
    trans p.cycleType.bind (fun k => {k})
    · apply Multiset.bind_congr
      intro k hk
      exact octExpandForCoprime m k (two_le_of_mem_cycleType hk) (h k hk)
    · exact (Multiset.bind_singleton p.cycleType id).trans (Multiset.map_id _)

end OrderCycleTypeExerciseTypes

end

section

section OrderCycleTypeExercisePrimePowers

open Equiv Equiv.Perm
open scoped BigOperators Nat

/-- Add the largest prime powers of the order, charging each to a supporting cycle. -/
def orderCyclePrimePowerBudget (m : ℕ) : ℕ :=
  ∑ p ∈ m.primeFactors, p^m.factorization p

private theorem octSumLeProduct {ι : Type*} (s : Finset ι) (q : ι → ℕ)
    (lo : ∀ i∈s, 2≤q i) : (∑ i∈s, q i) ≤ ∏ i∈s, q i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s na ih =>
    rw [Finset.sum_insert na,Finset.prod_insert na]
    by_cases empty : s=∅
    · simp [empty]
    · have htail : ∀ i∈s, 2≤q i := fun i hi => lo i (Finset.mem_insert_of_mem hi)
      have bound := ih htail
      obtain ⟨i,hi⟩ := Finset.ne_empty_iff_nonempty.mp empty
      have prodlo : 2 ≤ ∏ j∈s, q j := (htail i hi).trans
        (Finset.single_le_prod (fun j hj => by have h := htail j hj; omega) hi)
      have head := lo a (Finset.mem_insert_self _ _)
      have step : q a + (∏ j∈s, q j) ≤ q a * (∏ j∈s, q j) := by
        zify at head prodlo ⊢
        nlinarith [mul_nonneg (show (0 : ℤ) ≤ (q a : ℤ)-2 by omega)
          (show (0 : ℤ) ≤ ((∏ j∈s,q j) : ℤ)-2 by omega)]
      omega

private theorem octFinsetLcmNonzero {ι : Type*} (s : Finset ι) (l : ι → ℕ)
    (positive : ∀ i∈s, l i ≠ 0) : s.lcm l≠0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s na ih =>
    rw [Finset.lcm_insert,lcm_eq_nat_lcm]
    exact Nat.lcm_ne_zero (positive _ (Finset.mem_insert_self ..))
      (ih fun i hi => positive i (Finset.mem_insert_of_mem hi))

private theorem octFindPrimePowerInLcm {ι : Type*} (s : Finset ι) (l : ι → ℕ)
    (positive : ∀ i∈s, l i ≠ 0) (p : ℕ) (k : ℕ) (hk : k≠0)
    (factor : k≤(s.lcm l).factorization p) : ∃ i∈s, k≤(l i).factorization p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Finset.lcm_empty] at factor; omega
  | insert a s na ih =>
    have htail : ∀ i∈s, l i ≠ 0 := fun i hi => positive i (Finset.mem_insert_of_mem hi)
    rw [Finset.lcm_insert,lcm_eq_nat_lcm,
      Nat.factorization_lcm (positive _ (Finset.mem_insert_self ..)) (octFinsetLcmNonzero s l htail),
      Finsupp.sup_apply] at factor
    rcases le_max_iff.mp factor with ha|hs
    · exact ⟨a,Finset.mem_insert_self ..,ha⟩
    · obtain ⟨b,hb,hs⟩ := ih htail hs
      exact ⟨b,Finset.mem_insert_of_mem hb,hs⟩

private theorem octBudgetFromAssignment {ι : Type*} (s : Finset ι) (l : ι → ℕ)
    (positive : ∀ i∈s, l i ≠ 0) : orderCyclePrimePowerBudget (s.lcm l) ≤ ∑ i∈s, l i := by
  classical
  let m := s.lcm l
  let q (p : ℕ) := p^m.factorization p
  have assign (p : ℕ) (hp : p∈m.primeFactors) : ∃ i∈s, q p∣l i := by
    have pe := (Nat.mem_primeFactors.mp hp).1
    have nonzero : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    obtain ⟨i,hi,le⟩ := octFindPrimePowerInLcm s l positive p _ nonzero le_rfl
    exact ⟨i,hi,(pe.pow_dvd_iff_le_factorization (positive i hi)).mpr le⟩
  -- Work on the primes dividing the order, so no default cycle is needed.
  let target (p : m.primeFactors) : ι := Classical.choose (assign p p.property)
  have properties (p : m.primeFactors) :
      target p∈s ∧ q p ∣ l (target p) := Classical.choose_spec (assign p p.property)
  let t (i : ι) : Finset m.primeFactors := Finset.univ.filter (fun p => target p=i)
  have upper (i : ι) (hi : i∈s) : (∑ p∈t i, q p)≤l i := by
    have qlo (p : m.primeFactors) : 2≤q p := by
      have hp := (Nat.mem_primeFactors.mp p.property).1
      have pos : 0 < m.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp p.property)
      exact hp.two_le.trans (by
        change p.val≤p.val^m.factorization p
        simpa only [pow_one] using Nat.pow_le_pow_right hp.pos (show 1 ≤ m.factorization p from pos))
    have div : (∏ p∈t i, q p)∣l i := by
      have ints : (∏ p∈t i, (q p : ℤ))∣(l i : ℤ) := by
        apply Finset.prod_dvd_of_coprime
        · intro p _ b _ ne
          change IsCoprime (q p : ℤ) (q b : ℤ)
          apply Nat.isCoprime_iff_coprime.mpr
          exact Nat.coprime_pow_primes _ _ (Nat.mem_primeFactors.mp p.property).1
            (Nat.mem_primeFactors.mp b.property).1 (fun e => ne (Subtype.ext e))
        · intro p hp
          have eq := (Finset.mem_filter.mp hp).2
          exact Int.natCast_dvd_natCast.mpr (eq ▸ (properties p).2)
      exact_mod_cast ints
    exact (octSumLeProduct (t i) (fun p => q p) (fun p _ => qlo p)).trans
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (positive i hi)) div)
  have partition := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset m.primeFactors)) (t := s) (g := target)
    (fun p _ => (properties p).1) (fun p : m.primeFactors => q p)
  unfold orderCyclePrimePowerBudget
  rw [← Finset.sum_attach (s := m.primeFactors), ← Finset.univ_eq_attach]
  exact partition.symm.le.trans (Finset.sum_le_sum upper)

theorem orderCyclePrimePowerBudgetOfCycleLengths (s : Multiset ℕ)
    (positive : ∀ x∈s, x ≠ 0) :
    orderCyclePrimePowerBudget s.lcm ≤ s.sum := by
  have lcm : s.toFinset.lcm id=s.lcm := dvd_antisymm
    (Finset.lcm_dvd fun x hx => Multiset.dvd_lcm (Multiset.mem_toFinset.mp hx))
    (Multiset.lcm_dvd.mpr fun x hx => Finset.dvd_lcm (Multiset.mem_toFinset.mpr hx))
  rw [← lcm]
  apply (octBudgetFromAssignment s.toFinset id (fun a ha => positive a (Multiset.mem_toFinset.mp ha))).trans
  change (s.toFinset.val.map id).sum ≤ s.sum
  rw [Multiset.map_id]
  obtain ⟨rest,hrest⟩ := Multiset.le_iff_exists_add.mp (Multiset.dedup_le s)
  change s=s.toFinset.val+rest at hrest
  calc
    s.toFinset.val.sum ≤ s.toFinset.val.sum+rest.sum := Nat.le_add_right _ _
    _ = s.sum := by rw [← Multiset.sum_add,← hrest]

theorem orderCyclePrimePowerBudgetOfPermutation {n : ℕ} (p : Perm (Fin n)) :
    orderCyclePrimePowerBudget (orderOf p)≤n := by
  rw [← lcm_cycleType]
  exact (orderCyclePrimePowerBudgetOfCycleLengths p.cycleType
    (fun x hx => (zero_lt_two.trans_le (two_le_of_mem_cycleType hx)).ne')).trans
    (p.sum_cycleType_le.trans_eq (Fintype.card_fin n))

private theorem octTypeTriple {n : ℕ} (a b c : List (Fin n))
    (na : a.Nodup) (nb : b.Nodup) (nc : c.Nodup)
    (la : 2≤a.length) (lb : 2≤b.length) (lc : 2≤c.length)
    (ab : a.formPerm.Disjoint b.formPerm) (abc : (a.formPerm*b.formPerm).Disjoint c.formPerm) :
    (a.formPerm*b.formPerm*c.formPerm).cycleType = ({a.length,b.length,c.length} : Multiset ℕ) := by
  rw [abc.cycleType_mul,ab.cycleType_mul,octWordCycleType a na la,octWordCycleType b nb lb,
    octWordCycleType c nc lc]
  rfl

private theorem octTypePair {n : ℕ} (a b : List (Fin n)) (na : a.Nodup) (nb : b.Nodup)
    (la : 2≤a.length) (lb : 2≤b.length) (ab : a.formPerm.Disjoint b.formPerm) :
    (a.formPerm*b.formPerm).cycleType = ({a.length,b.length} : Multiset ℕ) := by
  rw [ab.cycleType_mul,octWordCycleType a na la,octWordCycleType b nb lb]
  rfl

theorem orderCycleExercise06Witnesses :
    orderOf ((octWord [0,1,2] : Perm (Fin 5))*octWord [3,4])=6 ∧
    orderOf ((octWord [0,1,2,3,4] : Perm (Fin 7))*octWord [5,6])=10 ∧
    orderOf ((octWord [0,1,2,3] : Perm (Fin 7))*octWord [4,5,6])=12 ∧
    orderOf ((octWord [0,1,2,3,4] : Perm (Fin 8))*octWord [5,6,7])=15 ∧
    orderOf ((octWord [0,1,2,3,4] : Perm (Fin 10))*octWord [5,6,7]*octWord [8,9])=30 ∧
    orderOf (octWord [0,1,2,3,4,5,6,7,8] : Perm (Fin 9))=9 := by
  constructor
  · rw [← lcm_cycleType,octTypePair _ _ (by decide) (by decide) (by decide) (by decide) (octDisjoint (by decide))]
    decide
  constructor
  · rw [← lcm_cycleType,octTypePair _ _ (by decide) (by decide) (by decide) (by decide) (octDisjoint (by decide))]
    decide
  constructor
  · rw [← lcm_cycleType,octTypePair _ _ (by decide) (by decide) (by decide) (by decide) (octDisjoint (by decide))]
    decide
  constructor
  · rw [← lcm_cycleType,octTypePair _ _ (by decide) (by decide) (by decide) (by decide) (octDisjoint (by decide))]
    decide
  constructor
  · rw [← lcm_cycleType,octTypeTriple _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (octDisjoint (by decide)) (octDisjoint (by decide))]
    decide
  · rw [← lcm_cycleType,octWordCycleType _ (by decide) (by decide)]
    decide

theorem orderCycleExercise06LowerBounds (n : ℕ) (p : Perm (Fin n)) :
    (orderOf p=6 → 5≤n) ∧ (orderOf p=10 → 7≤n) ∧ (orderOf p=12 → 7≤n) ∧
    (orderOf p=15 → 8≤n) ∧ (orderOf p=30 → 10≤n) ∧ (orderOf p=9 → 9≤n) := by
  have bound := orderCyclePrimePowerBudgetOfPermutation p
  have atSix : orderCyclePrimePowerBudget 6=5 := by decide +kernel
  have atTen : orderCyclePrimePowerBudget 10=7 := by decide +kernel
  have atTwelve : orderCyclePrimePowerBudget 12=7 := by decide +kernel
  have atFifteen : orderCyclePrimePowerBudget 15=8 := by decide +kernel
  have atThirty : orderCyclePrimePowerBudget 30=10 := by decide +kernel
  have atNine : orderCyclePrimePowerBudget 9=9 := by decide +kernel
  exact ⟨fun h => by rwa [h,atSix] at bound, fun h => by rwa [h,atTen] at bound,
    fun h => by rwa [h,atTwelve] at bound, fun h => by rwa [h,atFifteen] at bound,
    fun h => by rwa [h,atThirty] at bound, fun h => by rwa [h,atNine] at bound⟩

end OrderCycleTypeExercisePrimePowers

section OrderCycleTypeExerciseMaximum

open Equiv Equiv.Perm
open scoped BigOperators Nat

theorem orderCycleExercise07SplitPart (a b : ℕ) (ha : 2≤a) (hb : 2≤b)
    (coprime : a.Coprime b) :
    Nat.lcm a b=a*b ∧ a+b≤a*b := by
  refine ⟨coprime.lcm_eq_mul,?_⟩
  zify at ha hb ⊢
  nlinarith [mul_nonneg (show (0 : ℤ)≤(a : ℤ)-2 by omega) (show (0 : ℤ)≤(b : ℤ)-2 by omega)]

theorem orderCycleExercise07DropRedundancies (p s t : ℕ) (st : s≤t) :
    Nat.lcm (p^s) (p^t)=p^t ∧ Nat.lcm 1 (p^t)=p^t :=
  ⟨Nat.lcm_eq_right (pow_dvd_pow p st), Nat.lcm_one_left _⟩

private def octVisiblePower (p a : ℕ) : ℕ := if a=0 then 0 else p^a

private theorem octSmallPrimePowerProducts :
    ∀ a : Fin 4, ∀ b : Fin 3, ∀ c d : Fin 2,
      octVisiblePower 2 a.val+octVisiblePower 3 b.val+octVisiblePower 5 c.val+
        octVisiblePower 7 d.val≤10 →
      (d.val≠0 → 2^a.val*3^b.val*5^c.val*7^d.val≤21) ∧
      (d.val=0 → c.val≠0 → 2^a.val*3^b.val*5^c.val*7^d.val≤30) ∧
      (d.val=0 → c.val=0 → 2^a.val*3^b.val*5^c.val*7^d.val≤12) := by decide

private theorem octBudgetBoundsOrder (m : ℕ) (nonzero : m≠0)
    (budget : orderCyclePrimePowerBudget m≤10) : m≤30 := by
  classical
  let primes : Finset ℕ := {2,3,5,7}
  have bound (p : ℕ) (hp : p∈m.primeFactors) : p^m.factorization p≤10 :=
    (Finset.single_le_sum (f := fun p => p^m.factorization p) (fun _ _ => Nat.zero_le _) hp).trans budget
  have small : m.primeFactors ⊆ primes := by
    intro p hp
    have pr := (Nat.mem_primeFactors.mp hp).1
    have ex : 1 ≤ m.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    have h₂ : p≤10 := (by simpa only [pow_one] using Nat.pow_le_pow_right pr.pos ex : p≤p^m.factorization p).trans
      (bound p hp)
    have check : ∀ p : Fin 11, p.val.Prime → p.val∈({2,3,5,7} : Finset ℕ) := by decide
    exact check ⟨p,by omega⟩ pr
  have visible (p : ℕ) : p^m.factorization p≤10 := by
    by_cases inSet : p∈m.primeFactors
    · exact bound p inSet
    · have e : m.factorization p=0 := by
        by_contra nz
        exact inSet (Finsupp.mem_support_iff.mpr nz)
      rw [e,pow_zero]
      decide
  have extent (p a : ℕ) (hp : 0 < p) (big : 10<p^a) : m.factorization p<a := by
    by_contra! h
    exact (not_le_of_gt big) ((Nat.pow_le_pow_right hp h).trans (visible p))
  let a : Fin 4 := ⟨m.factorization 2,extent 2 4 (by decide) (by decide)⟩
  let b : Fin 3 := ⟨m.factorization 3,extent 3 3 (by decide) (by decide)⟩
  let c : Fin 2 := ⟨m.factorization 5,extent 5 2 (by decide) (by decide)⟩
  let d : Fin 2 := ⟨m.factorization 7,extent 7 2 (by decide) (by decide)⟩
  have paddedSum : orderCyclePrimePowerBudget m=∑ p∈primes, octVisiblePower p (m.factorization p) := by
    unfold orderCyclePrimePowerBudget
    trans ∑ p∈m.primeFactors, octVisiblePower p (m.factorization p)
    · apply Finset.sum_congr rfl
      intro p hp
      have nz : m.factorization p≠0 := Finsupp.mem_support_iff.mp hp
      simp only [octVisiblePower,ite_eq_right nz]
    · apply Finset.sum_subset small
      intro p _ hp
      have zero : m.factorization p=0 := by
        by_contra nz; exact hp (Finsupp.mem_support_iff.mpr nz)
      simp [octVisiblePower,zero]
  have paddedProd : m=∏ p∈primes, p^m.factorization p := by
    trans ∏ p∈m.primeFactors, p^m.factorization p
    · exact (Nat.prod_factorization_pow_eq_self nonzero).symm
    · apply Finset.prod_subset small
      intro p _ hp
      have zero : m.factorization p=0 := by
        by_contra nz; exact hp (Finsupp.mem_support_iff.mpr nz)
      rw [zero,pow_zero]
  have sum : octVisiblePower 2 a.val+octVisiblePower 3 b.val+octVisiblePower 5 c.val+
      octVisiblePower 7 d.val≤10 := by
    rw [paddedSum] at budget
    simp [primes,Finset.sum_insert,-Nat.factorization_def] at budget
    simpa only [a,b,c,d,add_assoc] using budget
  have product : m=2^a.val*3^b.val*5^c.val*7^d.val := by
    simp [primes,Finset.prod_insert,-Nat.factorization_def] at paddedProd
    simpa only [a,b,c,d,mul_assoc] using paddedProd
  rw [product]
  obtain ⟨has7,has5,small⟩ := octSmallPrimePowerProducts a b c d sum
  by_cases d0 : d.val=0
  · by_cases c0 : c.val=0
    · exact (small d0 c0).trans (by decide)
    · exact has5 d0 c0
  · exact (has7 d0).trans (by decide)

theorem orderCycleExercise07Maximum (p : Perm (Fin 10)) :
    orderOf p≤30 ∧ orderOf ((octWord [0,1,2,3,4] : Perm (Fin 10))*octWord [5,6,7]*octWord [8,9])=30 :=
  ⟨octBudgetBoundsOrder (orderOf p) (orderOf_pos p).ne' (orderCyclePrimePowerBudgetOfPermutation p),
    orderCycleExercise06Witnesses.2.2.2.2.1⟩

end OrderCycleTypeExerciseMaximum

end

section

open Equiv Equiv.Perm
open scoped BigOperators Nat

section OrderCycleExercise08

/-- Each nontrivial cycle length divides the LCM, and hence equals the prime order. -/
theorem orderCycleExercise08PrimeShape (n p : ℕ) (prime : p.Prime) (σ : Perm (Fin n)) :
    orderOf σ = p ↔ ∃ r ∈ Finset.Icc 1 (n/p), σ.cycleType = Multiset.replicate r p := by
  constructor
  · intro order
    let r := σ.cycleType.card
    have positive : 0 < r := card_cycleType_pos.mpr (fun h => prime.ne_one (order.symm.trans (h ▸ orderOf_one)))
    have eq : σ.cycleType = Multiset.replicate r p := by
      apply Multiset.eq_replicate.mpr
      refine ⟨rfl,fun k hk => ?_⟩
      have divides : k ∣ p := order ▸ dvd_of_mem_cycleType hk
      exact (prime.eq_one_or_self_of_dvd k divides).resolve_left (one_lt_of_mem_cycleType hk).ne'
    have size := σ.sum_cycleType_le
    rw [eq,Multiset.sum_replicate,nsmul_eq_mul,Fintype.card_fin] at size
    exact ⟨r, Finset.mem_Icc.mpr ⟨positive,(Nat.le_div_iff_mul_le prime.pos).mpr size⟩,eq⟩
  · rintro ⟨r,hr,shape⟩
    rw [← σ.lcm_cycleType,shape]
    obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hr).1)
    clear hr shape
    induction q with
    | zero => simp
    | succ q ih => rw [Multiset.replicate_succ,Multiset.lcm_cons,ih,lcm_eq_nat_lcm,Nat.lcm_self]

theorem orderCycleExercise08UsesExactly (n p r : ℕ) (σ : Perm (Fin n))
    (shape : σ.cycleType = Multiset.replicate r p) :
    σ.supportFinset.card = r*p := by
  rw [← σ.sum_cycleType,shape,Multiset.sum_replicate,nsmul_eq_mul]
  rfl

theorem orderCycleExercise08FixedFree (n p : ℕ) (prime : p.Prime) (σ : Perm (Fin n))
    (order : orderOf σ=p) (fixesNone : ∀ i, σ i≠i) : p ∣ n := by
  obtain ⟨r,-,shape⟩ := (orderCycleExercise08PrimeShape n p prime σ).mp order
  have covers : σ.supportFinset = Finset.univ := by
    ext x
    exact ⟨fun _ => Finset.mem_univ _,fun _ => mem_supportFinset_iff.mpr (fixesNone x)⟩
  have card := orderCycleExercise08UsesExactly n p r σ shape
  rw [covers,Finset.card_univ,Fintype.card_fin,mul_comm] at card
  exact ⟨r,card⟩

theorem orderCycleExercise08Single (n p : ℕ) (prime : p.Prime) (σ : Perm (Fin n))
    (order : orderOf σ=p) (small : n < 2*p) : σ.IsCycle := by
  obtain ⟨r,hr,shape⟩ := (orderCycleExercise08PrimeShape n p prime σ).mp order
  have upper := (Nat.le_div_iff_mul_le prime.pos).mp (Finset.mem_Icc.mp hr).2
  have one : r=1 := by
    have lt : r<2 := (Nat.mul_lt_mul_right prime.pos).mp (upper.trans_lt small)
    have pos := (Finset.mem_Icc.mp hr).1
    omega
  apply card_cycleType_eq_one.mp
  rw [shape,Multiset.card_replicate,one]

theorem orderCycleExercise08Existence (n p : ℕ) (prime : p.Prime) :
    (∃ σ : Perm (Fin n), orderOf σ=p) ↔ p≤n := by
  constructor
  · rintro ⟨σ,order⟩
    obtain ⟨r,hr,-⟩ := (orderCycleExercise08PrimeShape n p prime σ).mp order
    have upper := (Nat.le_div_iff_mul_le prime.pos).mp (Finset.mem_Icc.mp hr).2
    exact (by simpa only [one_mul] using Nat.mul_le_mul_right p (Finset.mem_Icc.mp hr).1 :
      p ≤ r*p).trans upper
  · intro le
    have possible : ∃ σ : Perm (Fin n), σ.cycleType = ({p} : Multiset ℕ) := by
      apply (Equiv.Perm.exists_with_cycleType_iff (α := Fin n)).mpr
      simp [le,prime.two_le]
    obtain ⟨σ,shape⟩ := possible
    refine ⟨σ,(orderCycleExercise08PrimeShape n p prime σ).mpr ⟨1,Finset.mem_Icc.mpr
      ⟨le_rfl,(Nat.le_div_iff_mul_le prime.pos).mpr (by simpa using le)⟩,?_⟩⟩
    simpa using shape

/-- Sort elements of prime order into types by their number of prime-length cycles. -/
private noncomputable def orderCycleExercise08Types (n p : ℕ) (prime : p.Prime) :
    {σ : Perm (Fin n) // orderOf σ=p} ≃
      Σ r : ↥(Finset.Icc 1 (n/p)), {σ : Perm (Fin n) // σ.cycleType=Multiset.replicate r.val p} := by
  let typ : {σ : Perm (Fin n) // orderOf σ=p} → ↥(Finset.Icc 1 (n/p)) := fun σ =>
    ⟨σ.val.cycleType.card,by
      obtain ⟨r,hr,shape⟩ := (orderCycleExercise08PrimeShape n p prime σ.val).mp σ.property
      rw [shape,Multiset.card_replicate]
      exact hr⟩
  let fib (r : ↥(Finset.Icc 1 (n/p))) :
      {σ // typ σ=r} ≃ {σ : Perm (Fin n) // σ.cycleType=Multiset.replicate r.val p} :=
    { toFun := fun σ => ⟨σ.val.val,by
        obtain ⟨q,-,shape⟩ := (orderCycleExercise08PrimeShape n p prime σ.val.val).mp σ.val.property
        have h : σ.val.val.cycleType.card = r.val := congrArg Subtype.val σ.property
        rw [shape,Multiset.card_replicate] at h
        rwa [← h]⟩
      invFun := fun σ =>
        ⟨⟨σ.val,(orderCycleExercise08PrimeShape n p prime σ.val).mpr ⟨r.val,r.property,σ.property⟩⟩,
          Subtype.ext (by change σ.val.cycleType.card=r.val; rw [σ.property,Multiset.card_replicate])⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Equiv.sigmaFiberEquiv typ).symm.trans (Equiv.sigmaCongrRight fib)

theorem orderCycleExercise08CountByClasses (n p : ℕ) (prime : p.Prime) :
    Nat.card {σ : Perm (Fin n) // orderOf σ=p} =
      ∑ r ∈ Finset.Icc 1 (n/p), Nat.card {σ : Perm (Fin n) // σ.cycleType=Multiset.replicate r p} := by
  classical
  rw [Nat.card_congr (orderCycleExercise08Types n p prime),Nat.card_sigma]
  let term (r : ℕ) := Nat.card {σ : Perm (Fin n) // σ.cycleType=Multiset.replicate r p}
  exact (Finset.sum_coe_sort (Finset.Icc 1 (n/p)) term)

end OrderCycleExercise08

end

section

open Equiv Equiv.Perm Subgroup

section OrderCycleExercise09

variable {X : Type*} [Fintype X] [DecidableEq X] (σ : Perm X) (cycle : σ.IsCycle)

include cycle in
theorem orderCycleExercise09IffCoprime (m : ℤ) :
    (σ^m).IsCycle ∧ (σ^m).supportFinset.card=σ.supportFinset.card ↔
      σ.supportFinset.card.gcd m.natAbs=1 := by
  have hc : (σ^m).IsCycle ↔ m.natAbs.Coprime (orderOf σ) := by
    cases m with
    | ofNat n =>
      change (σ^(n : ℤ)).IsCycle ↔ n.Coprime (orderOf σ)
      rw [zpow_natCast]
      exact cycle.pow_iff
    | negSucc n =>
      rw [zpow_negSucc, isCycle_inv]
      exact cycle.pow_iff
  rw [hc, cycle.orderOf]
  constructor
  · intro h
    exact h.1.symm
  · intro h
    have cp : m.natAbs.Coprime σ.supportFinset.card := Nat.Coprime.symm h
    refine ⟨cp,?_⟩
    rw [← ((hc.mpr (cycle.orderOf.symm ▸ cp)).orderOf),orderOf_zpow,cycle.orderOf,h,Nat.div_one]

include cycle in
theorem orderCycleExercise09Totient :
    (Finset.image (fun i : Fin σ.supportFinset.card => σ^i.val)
      (Finset.univ.filter fun i => σ.supportFinset.card.Coprime i.val)).card =
      σ.supportFinset.card.totient := by
  rw [Finset.card_image_of_injective]
  · classical
    let e : (Finset.univ.filter fun i : Fin σ.supportFinset.card => σ.supportFinset.card.Coprime i.val) ≃
        {i : ℕ // i<σ.supportFinset.card ∧ σ.supportFinset.card.Coprime i} :=
      { toFun := fun i => ⟨i.val.val, i.val.isLt, (Finset.mem_filter.mp i.property).2⟩
        invFun := fun i => ⟨⟨i.val,i.property.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.property.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Nat.card_eq_finsetCard, Nat.card_congr e]
    exact (Nat.totient_eq_card_lt_and_coprime _).symm
  · intro i j h
    apply Fin.ext
    have h' := pow_inj_mod.mp h
    rw [cycle.orderOf,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at h'
    exact h'

include cycle in
theorem orderCycleExercise09ReconstructByBezout (m : ℤ)
    (powerCycle : (σ^m).IsCycle) (sameLength : (σ^m).supportFinset.card=σ.supportFinset.card) :
    ∃ u : ℤ, (σ^m)^u=σ := by
  let k := σ.supportFinset.card
  have cop : k.gcd m.natAbs=1 :=
    (orderCycleExercise09IffCoprime σ cycle m).mp ⟨powerCycle,sameLength⟩
  let u := Int.gcdA m (k : ℤ)
  let v := Int.gcdB m (k : ℤ)
  have hc : Int.gcd m (k:ℤ)=1 := by
    rw [Int.gcd_def, Int.natAbs_natCast, Nat.gcd_comm,cop]
  have bez := Int.gcd_eq_gcd_ab m (k:ℤ)
  rw [hc] at bez
  change (1:ℤ)=m*u+(k:ℤ)*v at bez
  have exponent : m*u = 1 - (k:ℤ)*v := by omega
  have hOrder : σ^(k:ℤ)=1 := by
    change σ^(σ.supportFinset.card : ℤ)=1
    rw [zpow_natCast,← cycle.orderOf,pow_orderOf_eq_one]
  refine ⟨u,?_⟩
  rw [← zpow_mul,exponent,zpow_sub,zpow_one,zpow_mul,hOrder,one_zpow,inv_one,mul_one]

end OrderCycleExercise09

end

section

open Equiv Equiv.Perm
open Arche.Lessons.Permutations.Cycles

section OrderCycleExercise11

/-- A full cycle is encoded by its spelling starting at the marked first point. -/
noncomputable def orderCycleExercise11FullCyclesAsPointed (n : ℕ) (large : 2 ≤ n+1) :
    {p : Perm (Fin (n+1)) // p.IsCycle ∧ p.supportFinset.card=n+1} ≃
      CyclesExercise20Pointed n n := by
  apply Equiv.subtypeEquivProp
  funext p
  apply propext
  constructor
  · rintro ⟨cyclic,size⟩
    have supp : p.supportFinset=Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using size)
    have hm (x : Fin (n+1)) : p x≠x := mem_supportFinset_iff.mp (supp.symm ▸ Finset.mem_univ _)
    have u : {x : Fin (n+1) | p.SameCycle 0 x}=Set.univ :=
      Set.eq_univ_of_forall (fun x => cyclic.exists_zpow_eq (hm 0) (hm x))
    exact ((Set.eq_univ_iff_ncard _).mp u).trans (Nat.card_fin _)
  · intro h
    have u : {x : Fin (n+1) | p.SameCycle 0 x}=Set.univ :=
      (Set.eq_univ_iff_ncard _).mpr (h.trans (Nat.card_fin _).symm)
    have nonfixed : p 0≠0 := by
      intro fix
      let x : Fin (n+1) := ⟨1,by omega⟩
      have q := (cyclesSingletonOrbitIffFixed p 0).mpr fix
      have member : x ∈ ({0} : Set (Fin (n+1))) := q ▸ (u.symm ▸ Set.mem_univ x)
      exact (by decide : (1:ℕ)≠0) (congrArg Fin.val (Set.mem_singleton_iff.mp member))
    have full (x : Fin (n+1)) : p.SameCycle 0 x :=
      show x ∈ {y : Fin (n+1) | p.SameCycle 0 y} from u.symm ▸ Set.mem_univ x
    have cycle : p.IsCycle := ⟨0,nonfixed,fun x _ => full x⟩
    refine ⟨cycle,?_⟩
    have support : p.supportFinset=Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro x
      exact (mem_supportFinset_cycleOf_iff' nonfixed).mpr (full x) |>
        (fun hx => (cycle.cycleOf_eq nonfixed) ▸ hx)
    simp [support]

theorem orderCycleExercise11CountAtNamedStart (n : ℕ) (large : 2 ≤ n+1) :
    Nat.card {p : Perm (Fin (n+1)) // p.IsCycle ∧ p.supportFinset.card=n+1}=n.factorial :=
  (Nat.card_congr (orderCycleExercise11FullCyclesAsPointed n large)).trans
    (cyclesExercise20UniformCount n n le_rfl)

end OrderCycleExercise11

end

section

open Equiv Equiv.Perm Subgroup

set_option maxRecDepth 8192

section OrderCycleLateTenTwelveThirteen

variable {X : Type*}

theorem orderCycleExercise10StepFive {σ τ : Perm X} (commute : Commute σ τ) (m : ℕ)
    (period : (σ*τ)^m=1) :
    σ^m=τ^(-(m : ℤ)) ∧ σ^m ∈ Subgroup.zpowers σ ⊓ Subgroup.zpowers τ := by
  rw [commute.mul_pow] at period
  have eq : σ^m=τ^(-(m : ℤ)) := by
    rw [zpow_neg,zpow_natCast]
    exact eq_inv_of_mul_eq_one_left period
  exact ⟨eq,⟨⟨m,by change σ^(m : ℤ)=σ^m; rw [zpow_natCast]⟩,⟨-m,eq.symm⟩⟩⟩

theorem orderCycleExercise10TrivialIntersection {σ τ : Perm X} (commute : Commute σ τ)
    (disjoint : Subgroup.zpowers σ ⊓ Subgroup.zpowers τ = ⊥) :
    orderOf (σ*τ) = (orderOf σ).lcm (orderOf τ) := by
  apply Nat.dvd_antisymm (commute.orderOf_mul_dvd_lcm)
  let m := orderOf (σ*τ)
  have ⟨eq,inside⟩ := orderCycleExercise10StepFive commute m (pow_orderOf_eq_one _)
  have σone : σ^m=1 := Subgroup.mem_bot.mp (disjoint ▸ inside)
  have τone : τ^m=1 := by
    have period := pow_orderOf_eq_one (σ*τ)
    change (σ*τ)^m=1 at period
    rwa [commute.mul_pow, σone,one_mul] at period
  exact Nat.lcm_dvd (orderOf_dvd_iff_pow_eq_one.mpr σone) (orderOf_dvd_iff_pow_eq_one.mpr τone)

private def orderCycleEx10C : Perm (Fin 5) := List.formPerm [0,1,2]
private def orderCycleEx10T : Perm (Fin 5) := List.formPerm [3,4]
private def orderCycleEx10S := orderCycleEx10C * orderCycleEx10T
private def orderCycleEx10R := orderCycleEx10C⁻¹

private theorem orderCycleExLateOrderFromTable {Y : Type*} (p : Perm Y) (k : ℕ) (pos : 0 < k)
    (period : p^k=1) (minimal : ∀ i : Fin k, 0 < i.val → p^i.val≠1) : orderOf p=k :=
  (orderOf_eq_iff pos).mpr ⟨period, fun i h hi => minimal ⟨i,h⟩ hi⟩

theorem orderCycleExercise10Witness :
    Commute orderCycleEx10S orderCycleEx10R ∧
    orderCycleEx10S*orderCycleEx10R=orderCycleEx10T ∧
    orderOf orderCycleEx10S=6 ∧ orderOf orderCycleEx10R=3 ∧
    orderOf (orderCycleEx10S*orderCycleEx10R)=2 ∧
    orderCycleEx10S^2*orderCycleEx10R^2=1 ∧ orderCycleEx10S^2≠1 ∧ orderCycleEx10R^2≠1 := by
  have sm : orderOf orderCycleEx10S=6 :=
    orderCycleExLateOrderFromTable _ 6 (by decide) (by decide) (by decide)
  have rm : orderOf orderCycleEx10R=3 :=
    orderCycleExLateOrderFromTable _ 3 (by decide) (by decide) (by decide)
  have tm : orderOf orderCycleEx10T=2 :=
    orderCycleExLateOrderFromTable _ 2 (by decide) (by decide) (by decide)
  have mul : orderCycleEx10S*orderCycleEx10R=orderCycleEx10T := by decide
  exact ⟨show orderCycleEx10S*orderCycleEx10R=orderCycleEx10R*orderCycleEx10S by decide,
    mul,sm,rm,mul.symm ▸ tm,by decide,by decide,by decide⟩

/-- All iterates of the power are integer iterates of the original permutation. -/
theorem orderCycleExercise12StepTwo (σ : Perm X) (m : ℤ) (x y : X)
    (h : (σ^m).SameCycle x y) : σ.SameCycle x y := by
  obtain ⟨i,hi⟩ := h
  exact ⟨m*i, congrArg (fun z : Perm X => z x) (zpow_mul σ m i) |>.trans hi⟩

theorem orderCycleExercise12FullCycleFromPower {σ : Perm X} (m : ℤ)
    (full : (σ^m).IsCycleOn Set.univ) : σ.IsCycleOn Set.univ :=
  ⟨σ.bijective.bijOn_univ,fun x _ y _ => orderCycleExercise12StepTwo σ m x y
    (full.2 (Set.mem_univ _) (Set.mem_univ _))⟩

private def orderCycleEx12Bad : Perm (Fin 6) :=
  List.formPerm [0,1,2] * List.formPerm [3,4]

theorem orderCycleExercise12OrderSixInsufficient :
    orderOf orderCycleEx12Bad=6 ∧ ¬orderCycleEx12Bad.IsCycleOn Set.univ := by
  refine ⟨orderCycleExLateOrderFromTable _ 6 (by decide) (by decide) (by decide),?_⟩
  intro full
  have hx := full.2 (Set.mem_univ (0 : Fin 6)) (Set.mem_univ (5 : Fin 6))
  obtain ⟨i,hi,h⟩ := hx.exists_pow_eq'
  have order := orderCycleExLateOrderFromTable (orderCycleEx12Bad) 6
    (by decide) (by decide) (by decide)
  rw [order] at hi
  exact (by decide : ∀ j : Fin 6, (orderCycleEx12Bad^j.val) 0 ≠ 5) ⟨i,hi⟩ h

private abbrev OrderCycleEx13S := Perm (Fin 14)
private def orderCycleEx13C7 : OrderCycleEx13S := List.formPerm [0,1,2,3,4,5,6]
private def orderCycleEx13C4 : OrderCycleEx13S := List.formPerm [7,8,9,10]
private def orderCycleEx13C3 : OrderCycleEx13S := List.formPerm [11,12,13]
private def orderCycleEx13S := orderCycleEx13C7 * orderCycleEx13C4 * orderCycleEx13C3

private theorem orderCycleEx13Orders :
    orderOf orderCycleEx13C7=7 ∧ orderOf orderCycleEx13C4=4 ∧ orderOf orderCycleEx13C3=3 :=
  ⟨orderCycleExLateOrderFromTable _ 7 (by decide) (by decide) (by decide),
   orderCycleExLateOrderFromTable _ 4 (by decide) (by decide) (by decide),
   orderCycleExLateOrderFromTable _ 3 (by decide) (by decide) (by decide)⟩

private theorem orderCycleEx13Power (m : ℤ) :
    orderCycleEx13S^m =
      orderCycleEx13C7^(m%7)*orderCycleEx13C4^(m%4)*orderCycleEx13C3^(m%3) := by
  have ab : Commute orderCycleEx13C7 orderCycleEx13C4 :=
    show orderCycleEx13C7*orderCycleEx13C4=orderCycleEx13C4*orderCycleEx13C7 by decide
  have third : Commute (orderCycleEx13C7*orderCycleEx13C4) orderCycleEx13C3 :=
    show (orderCycleEx13C7*orderCycleEx13C4)*orderCycleEx13C3=
      orderCycleEx13C3*(orderCycleEx13C7*orderCycleEx13C4) by decide
  obtain ⟨o7,o4,o3⟩ := orderCycleEx13Orders
  unfold orderCycleEx13S
  rw [third.mul_zpow, ab.mul_zpow, ← zpow_mod_orderOf _ m, o7,
    ← zpow_mod_orderOf orderCycleEx13C4 m, o4, ← zpow_mod_orderOf orderCycleEx13C3 m, o3]
  rfl

theorem orderCycleExercise13Powers :
    orderCycleEx13S⁻¹ =
      (List.formPerm [0,6,5,4,3,2,1] : OrderCycleEx13S)*List.formPerm [7,10,9,8]*List.formPerm [11,13,12] ∧
    orderCycleEx13S^(100:ℕ) = List.formPerm [0,2,4,6,1,3,5]*List.formPerm [11,12,13] ∧
    orderCycleEx13S^(-100:ℤ) = List.formPerm [0,5,3,1,6,4,2]*List.formPerm [11,13,12] := by
  constructor
  · rw [← zpow_neg_one, orderCycleEx13Power]
    decide
  constructor
  · rw [← zpow_natCast, orderCycleEx13Power]
    decide
  · rw [orderCycleEx13Power]
    decide

theorem orderCycleExercise13LeastPositive (m : ℕ) :
    (orderCycleEx13S^m=orderCycleEx13S^(100:ℕ) ↔ (84:ℤ) ∣ (m:ℤ)-100) ∧
      (0 < m → orderCycleEx13S^m=orderCycleEx13S^(100:ℕ) → 16 ≤ m) ∧
      orderCycleEx13S^(16:ℕ)=orderCycleEx13S^(100:ℕ) := by
  have disjoint : ([orderCycleEx13C7,orderCycleEx13C4,orderCycleEx13C3] :
      List OrderCycleEx13S).Pairwise Disjoint := by
    have a : orderCycleEx13C7.Disjoint orderCycleEx13C4 :=
      (by decide : ∀ i : Fin 14,orderCycleEx13C7 i=i ∨ orderCycleEx13C4 i=i)
    have b : orderCycleEx13C7.Disjoint orderCycleEx13C3 :=
      (by decide : ∀ i : Fin 14,orderCycleEx13C7 i=i ∨ orderCycleEx13C3 i=i)
    have c : orderCycleEx13C4.Disjoint orderCycleEx13C3 :=
      (by decide : ∀ i : Fin 14,orderCycleEx13C4 i=i ∨ orderCycleEx13C3 i=i)
    simp [a,b,c]
  have product : ([orderCycleEx13C7,orderCycleEx13C4,orderCycleEx13C3] :
      List OrderCycleEx13S).prod=orderCycleEx13S := by simp [orderCycleEx13S,mul_assoc]
  have powers (j : ℕ) : orderCycleEx13S^j=1 ↔ 84∣j := by
    have e := orderCycleTypePoweredProductOneIffFactors _ disjoint (j : ℤ)
    rw [product,zpow_natCast] at e
    have each (c : OrderCycleEx13S) : c^(j : ℤ)=1 ↔ orderOf c ∣ j := by
      rw [zpow_natCast,orderOf_dvd_iff_pow_eq_one]
    have eq : orderCycleEx13S^j=1 ↔ 7∣j ∧ 4∣j ∧ 3∣j := by
      constructor
      · intro h
        have h₇ := (each orderCycleEx13C7).mp (e.mp h _ (by simp))
        have h₄ := (each orderCycleEx13C4).mp (e.mp h _ (by simp))
        have h₃ := (each orderCycleEx13C3).mp (e.mp h _ (by simp))
        exact ⟨orderCycleEx13Orders.1 ▸ h₇, orderCycleEx13Orders.2.1 ▸ h₄,
          orderCycleEx13Orders.2.2 ▸ h₃⟩
      · rintro ⟨h7,h4,h3⟩
        apply e.mpr
        intro c hc
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at hc
        rcases hc with rfl|rfl|rfl
        exacts [(each _).mpr (orderCycleEx13Orders.1.symm ▸ h7),
          (each _).mpr (orderCycleEx13Orders.2.1.symm ▸ h4),
          (each _).mpr (orderCycleEx13Orders.2.2.symm ▸ h3)]
    rw [eq,← Nat.lcm_dvd_iff,← Nat.lcm_dvd_iff]
    rfl
  have hOrder : orderOf orderCycleEx13S=84 := by
    apply (orderOf_eq_iff (by decide : 0 < 84)).mpr
    exact ⟨(powers 84).mpr dvd_rfl,fun j lo pos he =>
      Nat.not_dvd_of_pos_of_lt pos lo ((powers j).mp he)⟩
  have eq (m : ℕ) : orderCycleEx13S^m=orderCycleEx13S^(100:ℕ) ↔ (84:ℤ) ∣ (m:ℤ)-100 := by
    have hCast : (orderOf orderCycleEx13S : ℤ)=84 := by exact_mod_cast hOrder
    rw [← hCast, orderOf_dvd_iff_zpow_eq_one]
    rw [zpow_sub, zpow_natCast]
    change orderCycleEx13S^m=orderCycleEx13S^(100:ℕ) ↔
      orderCycleEx13S^m * (orderCycleEx13S^(100:ℤ))⁻¹=1
    rw [show orderCycleEx13S^(100:ℤ)=orderCycleEx13S^(100:ℕ) by rfl, mul_inv_eq_one]
  refine ⟨eq m,?_,(eq 16).mpr (by decide)⟩
  intro pos h
  have hm := (eq m).mp h
  obtain ⟨k,hk⟩ := hm
  omega

end OrderCycleLateTenTwelveThirteen

end

section

open Equiv Equiv.Perm
open scoped BigOperators

section OrderCycleExercise14

abbrev OrderCycleEx14SquareOne (X : Type*) := {p : Perm X // p^2=1}

private abbrev OrderCycleEx14Prescribed {X : Type*} (S : Set X) :=
  {p : Perm X // p^2=1 ∧ ∀ x∈S, p x=x}

private theorem orderCycleExercise14Policy {X : Type*} (S : Set X)
    (p : Perm X) (fixed : ∀ x∈S, p x=x) (x : X) :
    (p x ∉ S ↔ x ∉ S) := by
  constructor
  · intro h hx
    apply h
    rw [fixed x hx]
    exact hx
  · intro h hx
    apply h
    have he : p x=x := p.injective (fixed (p x) hx)
    simpa only [he] using hx

private noncomputable def orderCycleExercise14Restrict {X : Type*} (S : Set X) :
    OrderCycleEx14Prescribed S ≃ OrderCycleEx14SquareOne ↥Sᶜ := by
  classical
  let E : Perm ↥Sᶜ →* Perm X := Equiv.Perm.ofSubtype
  let f : OrderCycleEx14SquareOne ↥Sᶜ → OrderCycleEx14Prescribed S :=
    fun p => ⟨E p.val,by rw [← map_pow,p.property,map_one],fun x hx =>
      Equiv.Perm.ofSubtype_apply_of_not_mem p.val (not_not.mpr hx)⟩
  apply Equiv.symm
  apply Equiv.ofBijective f
  constructor
  · intro x y he
    exact Subtype.ext (Equiv.Perm.ofSubtype_injective (congrArg Subtype.val he))
  · rintro ⟨p,hp,fixed⟩
    let r := p.subtypePerm (p := fun x => x ∈ Sᶜ) (orderCycleExercise14Policy S p fixed)
    have ext : E r=p := Equiv.Perm.ofSubtype_subtypePerm _
      (fun x moved => fun hx => moved (fixed x hx))
    refine ⟨⟨r,?_⟩,Subtype.ext ext⟩
    apply Equiv.Perm.ofSubtype_injective
    change E (r^2)=E 1
    rw [map_pow,ext,hp,map_one]

private theorem orderCycleExercise14CommutesWithSwap {X : Type*} [DecidableEq X]
    (p : Perm X) (a b : X) (_hab : a≠b)
    (either : p a=a ∧ p b=b ∨ p a=b ∧ p b=a) : Commute (swap a b) p := by
  apply Equiv.ext
  intro x
  change swap a b (p x)=p (swap a b x)
  by_cases xa : x=a
  · subst x
    rcases either with ⟨ha,hb⟩|⟨ha,hb⟩ <;> simp [ha,hb]
  · by_cases xb : x=b
    · subst x
      rcases either with ⟨ha,hb⟩|⟨ha,hb⟩ <;> simp [ha,hb]
    · have hpx : p x≠a ∧ p x≠b := by
        rcases either with ⟨ha,hb⟩|⟨ha,hb⟩
        · exact ⟨fun h => xa (p.injective (h.trans ha.symm)),
            fun h => xb (p.injective (h.trans hb.symm))⟩
        · exact ⟨fun h => xb (p.injective (h.trans hb.symm)),
            fun h => xa (p.injective (h.trans ha.symm))⟩
      simp [Equiv.swap_apply_of_ne_of_ne xa xb,Equiv.swap_apply_of_ne_of_ne hpx.1 hpx.2]

private abbrev OrderCycleEx14Fibre {X : Type*} (a b : X) :=
  {p : OrderCycleEx14SquareOne X // p.val a=b}

private noncomputable def orderCycleExercise14FixedFiber {X : Type*} (a : X) :
    OrderCycleEx14Fibre a a ≃ OrderCycleEx14SquareOne ↥({a} : Set X)ᶜ := by
  let e : OrderCycleEx14Fibre a a ≃ OrderCycleEx14Prescribed {a} :=
    { toFun := fun p => ⟨p.val.val,p.val.property, by
        intro x hx
        have h : x=a := Set.mem_singleton_iff.mp hx
        subst x
        exact p.property⟩
      invFun := fun p => ⟨⟨p.val,p.property.1⟩,p.property.2 a rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact e.trans (orderCycleExercise14Restrict {a})

private noncomputable def orderCycleExercise14PartnerFiber {X : Type*} [DecidableEq X]
    (a b : X) (ab : a≠b) :
    OrderCycleEx14Fibre a b ≃ OrderCycleEx14SquareOne ↥({a,b} : Set X)ᶜ := by
  let cut : OrderCycleEx14Fibre a b ≃ OrderCycleEx14Prescribed {a,b} :=
    { toFun := fun p => by
        have pa := p.property
        have pb : p.val.val b=a := by
          have h := congrArg (fun q : Perm X => q a) p.val.property
          rw [pow_two,Perm.mul_apply,pa] at h
          exact h
        have comm := orderCycleExercise14CommutesWithSwap p.val.val a b ab (Or.inr ⟨pa,pb⟩)
        refine ⟨swap a b*p.val.val,?_⟩
        refine ⟨by rw [comm.mul_pow, pow_two,swap_mul_self,p.val.property,one_mul],?_⟩
        intro x hx
        rcases hx with rfl|rfl
        · rw [Perm.mul_apply,pa,Equiv.swap_apply_right]
        · rw [Perm.mul_apply,pb,Equiv.swap_apply_left]
      invFun := fun p => by
        have pa := p.property.2 a (Or.inl rfl)
        have pb := p.property.2 b (Or.inr rfl)
        have comm := orderCycleExercise14CommutesWithSwap p.val a b ab (Or.inl ⟨pa,pb⟩)
        refine ⟨⟨swap a b*p.val,by rw [comm.mul_pow,pow_two,swap_mul_self,p.property.1,one_mul]⟩,?_⟩
        change swap a b (p.val a)=b
        rw [pa,Equiv.swap_apply_left]
      left_inv := fun p => Subtype.ext (Subtype.ext (by
        change swap a b * (swap a b * p.val.val) = p.val.val
        rw [← mul_assoc,swap_mul_self,one_mul]))
      right_inv := fun p => Subtype.ext (by
        change swap a b * (swap a b * p.val) = p.val
        rw [← mul_assoc,swap_mul_self,one_mul]) }
  exact cut.trans (orderCycleExercise14Restrict {a,b})

noncomputable def orderCycleExercise14Number (n : ℕ) : ℕ := Nat.card (OrderCycleEx14SquareOne (Fin n))

private theorem orderCycleExercise14CardByRelabel {X : Type*} [Finite X] (n : ℕ)
    (h : Nat.card X=n) : Nat.card (OrderCycleEx14SquareOne X)=orderCycleExercise14Number n := by
  let e := (Finite.equivFin X).trans (finCongr h)
  let c := e.permCongrHom
  apply Nat.card_congr
  exact c.toEquiv.subtypeEquiv (fun p => by
    change p^2=1 ↔ (c p)^2=1
    rw [← map_pow, ← map_one c, c.injective.eq_iff])

/-- Sort by the image of the distinguished last point: fixing it leaves n+1 points;
pairing it with one of its n+1 partners leaves n points. -/
theorem orderCycleExercise14Recurrence (n : ℕ) :
    orderCycleExercise14Number (n+2) =
      orderCycleExercise14Number (n+1) + (n+1)*orderCycleExercise14Number n := by
  classical
  let X := Fin (n+2)
  let a : X := Fin.last (n+1)
  have size : Nat.card X=n+2 := Nat.card_fin _
  let f (p : OrderCycleEx14SquareOne X) := p.val a
  change Nat.card (OrderCycleEx14SquareOne X)=_
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma]
  have atA : Nat.card (OrderCycleEx14Fibre a a)=orderCycleExercise14Number (n+1) := by
    rw [Nat.card_congr (orderCycleExercise14FixedFiber a)]
    apply orderCycleExercise14CardByRelabel
    change ({a} : Set X)ᶜ.ncard = _
    rw [Set.ncard_compl, Set.ncard_singleton,size]
    omega
  have away (b : X) (hb : b≠a) : Nat.card (OrderCycleEx14Fibre a b)=orderCycleExercise14Number n := by
    rw [Nat.card_congr (orderCycleExercise14PartnerFiber a b hb.symm)]
    apply orderCycleExercise14CardByRelabel
    change ({a,b} : Set X)ᶜ.ncard = _
    rw [Set.ncard_compl,Set.ncard_pair hb.symm,size]
    omega
  change (∑ b : X, Nat.card (OrderCycleEx14Fibre a b)) = _
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a),atA, add_comm]
  congr 1
  calc
    _ = ∑ _b ∈ (Finset.univ : Finset X).erase a, orderCycleExercise14Number n := by
      apply Finset.sum_congr rfl
      intro b hb
      exact away b (Finset.mem_erase.mp hb).1
    _ = _ := by
      rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ a),Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul]
      rw [show n+2-1=n+1 by omega]
      rfl

private theorem orderCycleExercise14Initial :
    orderCycleExercise14Number 0=1 ∧ orderCycleExercise14Number 1=1 := by
  constructor <;> apply Nat.card_eq_one_iff_unique.mpr <;>
    exact ⟨inferInstance,⟨⟨1,by simp⟩⟩⟩

theorem orderCycleExercise14Numeric :
    (List.range 10).map orderCycleExercise14Number = [1,1,2,4,10,26,76,232,764,2620] := by
  have ⟨h0,h1⟩ := orderCycleExercise14Initial
  change [orderCycleExercise14Number 0,orderCycleExercise14Number 1,orderCycleExercise14Number 2,
    orderCycleExercise14Number 3,orderCycleExercise14Number 4,orderCycleExercise14Number 5,
    orderCycleExercise14Number 6,orderCycleExercise14Number 7,orderCycleExercise14Number 8,
    orderCycleExercise14Number 9] = _
  rw [← show (7:ℕ)+2=9 by decide,orderCycleExercise14Recurrence 7,
    ← show (6:ℕ)+2=8 by decide,orderCycleExercise14Recurrence 6,
    ← show (5:ℕ)+2=7 by decide,orderCycleExercise14Recurrence 5,
    ← show (4:ℕ)+2=6 by decide,orderCycleExercise14Recurrence 4,
    ← show (3:ℕ)+2=5 by decide,orderCycleExercise14Recurrence 3,
    ← show (2:ℕ)+2=4 by decide,orderCycleExercise14Recurrence 2,
    ← show (1:ℕ)+2=3 by decide,orderCycleExercise14Recurrence 1,
    ← show (0:ℕ)+2=2 by decide,orderCycleExercise14Recurrence 0,h1,h0]

theorem orderCycleExercise14Even (n : ℕ) (large : 2 ≤ n) :
    Even (orderCycleExercise14Number n) := by
  have cases := orderCycleExercise14Numeric
  have h2 : orderCycleExercise14Number 2=2 := congrArg (fun l : List ℕ => l[2]!) cases
  have h3 : orderCycleExercise14Number 3=4 := congrArg (fun l : List ℕ => l[3]!) cases
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases two : n=2
    · rw [two,h2]
      decide
    by_cases three : n=3
    · rw [three,h3]
      decide
    let k := n-2
    have eq : n=k+2 := by dsimp [k]; omega
    rw [eq,orderCycleExercise14Recurrence]
    exact (ih (k+1) (by omega) (by omega)).add ((ih k (by omega) (by omega)).mul_left (k+1))

end OrderCycleExercise14

end

section

open Equiv Equiv.Perm

section LargeOrders

theorem orderCycleTypePartListWitness (n : ℕ) (parts : Multiset ℕ)
    (budget : parts.sum ≤ n) (lengths : ∀ k ∈ parts, 2 ≤ k) :
    ∃ p : Perm (Fin n), p.cycleType = parts ∧ orderOf p = parts.lcm := by
  obtain ⟨p, hp⟩ := (Perm.exists_with_cycleType_iff (Fin n)).mpr
    ⟨by rwa [Fintype.card_fin], lengths⟩
  exact ⟨p, hp, by rw [← Perm.lcm_cycleType, hp]⟩

private def cycleTypeOrdersThrough (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).erase 0

theorem orderCycleTypeExercise15Exponent (n : ℕ) :
    Monoid.exponent (Perm (Fin n)) = (cycleTypeOrdersThrough n).lcm id := by
  apply Nat.dvd_antisymm
  · apply (Monoid.exponent_dvd (G := Perm (Fin n))).mpr
    intro p
    rw [← p.lcm_cycleType, Multiset.lcm_dvd]
    intro k hk
    have low := Perm.one_lt_of_mem_cycleType hk
    have high := (Multiset.le_sum_of_mem hk).trans_eq p.sum_cycleType
    have card := Fintype.card_fin n
    have sup := p.supportFinset.card_le_univ
    have mem : k ∈ cycleTypeOrdersThrough n := by
      simp only [cycleTypeOrdersThrough, Finset.mem_erase, Finset.mem_range]
      omega
    exact Finset.dvd_lcm (f := id) mem
  · apply Finset.lcm_dvd
    intro k hk
    simp only [cycleTypeOrdersThrough, Finset.mem_erase, Finset.mem_range] at hk
    by_cases one : k = 1
    · simp [one]
    · have h₂ : 2 ≤ k := by omega
      obtain ⟨p, _, order⟩ := orderCycleTypePartListWitness n {k} (by simpa using Nat.le_of_lt_succ hk.2)
        (by simpa using h₂)
      have := Monoid.order_dvd_exponent p
      rwa [order, Multiset.lcm_singleton, normalize_eq] at this

theorem orderCycleTypeExercise15ExponentValues :
    Monoid.exponent (Perm (Fin 4)) = 12 ∧ Monoid.exponent (Perm (Fin 7)) = 420 := by
  rw [orderCycleTypeExercise15Exponent, orderCycleTypeExercise15Exponent]
  decide

private theorem cycleTypeOfPrimeAndRemainderLcm (p n : ℕ)
    (prime : p.Prime) (pLt : p ≤ n) (notDvd : ¬ p ∣ n) :
    ({p, n-p} : Multiset ℕ).lcm = p * (n-p) := by
  have cop : p.Coprime (n-p) :=
    prime.coprime_iff_not_dvd.mpr fun h => notDvd (Nat.sub_add_cancel pLt ▸ Nat.dvd_add h dvd_rfl)
  simpa only [Multiset.insert_eq_cons, Multiset.lcm_cons, Multiset.lcm_singleton, normalize_eq, lcm_eq_nat_lcm] using cop.lcm_eq_mul

theorem orderCycleTypeExercise20OddParts (n : ℕ) (large : 5 ≤ n) (odd : Odd n) :
    ∃ p : Perm (Fin n), p.cycleType = ({2, n-2} : Multiset ℕ) ∧ n < orderOf p := by
  have notDvd : ¬ 2 ∣ n := fun h => (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr h)
  obtain ⟨p, hp, order⟩ := orderCycleTypePartListWitness n {2,n-2} (by simp [Multiset.insert_eq_cons]; omega)
    (by intro k hk; simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hk; rcases hk with rfl|rfl <;> omega)
  refine ⟨p, hp, ?_⟩
  rw [order, cycleTypeOfPrimeAndRemainderLcm 2 n Nat.prime_two (by omega) notDvd]
  omega

theorem orderCycleTypeExercise20ThreePartsCase (n : ℕ) (large : 7 ≤ n) (notDvd : ¬ 3 ∣ n) :
    ∃ p : Perm (Fin n), p.cycleType = ({3, n-3} : Multiset ℕ) ∧ n < orderOf p := by
  obtain ⟨p, hp, order⟩ := orderCycleTypePartListWitness n {3,n-3} (by simp [Multiset.insert_eq_cons]; omega)
    (by intro k hk; simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hk; rcases hk with rfl|rfl <;> omega)
  refine ⟨p, hp, ?_⟩
  rw [order, cycleTypeOfPrimeAndRemainderLcm 3 n Nat.prime_three (by omega) notDvd]
  omega

theorem orderCycleTypeExercise20FivePartsCase (n : ℕ) (large : 7 ≤ n) (notDvd : ¬ 5 ∣ n) :
    ∃ p : Perm (Fin n), p.cycleType = ({5, n-5} : Multiset ℕ) ∧ n < orderOf p := by
  obtain ⟨p, hp, order⟩ := orderCycleTypePartListWitness n {5,n-5} (by simp [Multiset.insert_eq_cons]; omega)
    (by intro k hk; simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hk; rcases hk with rfl|rfl <;> omega)
  refine ⟨p, hp, ?_⟩
  rw [order, cycleTypeOfPrimeAndRemainderLcm 5 n Nat.prime_five (by omega) notDvd]
  omega

theorem orderCycleTypeExercise20ThirtyPartsCase (n : ℕ) (large : 7 ≤ n)
    (by2 : 2 ∣ n) (by3 : 3 ∣ n) (by5 : 5 ∣ n) :
    ∃ p : Perm (Fin n), p.cycleType = ({2,3,n-5} : Multiset ℕ) ∧ n < orderOf p := by
  have multiple : 30 ∣ n := by
    have h : 6 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) by2 by3
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 6 5) h by5
  have h30 : 30 ≤ n := Nat.le_of_dvd (by omega) multiple
  have p2 : Nat.Coprime 2 (n-5) := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have p3 : Nat.Coprime 3 (n-5) := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
  have cp : Nat.Coprime 6 (n-5) := p2.mul_left p3
  have lc : ({2,3,n-5} : Multiset ℕ).lcm = 6 * (n-5) := by
    simp only [Multiset.insert_eq_cons, Multiset.lcm_cons, Multiset.lcm_singleton, normalize_eq, lcm_eq_nat_lcm]
    rw [← Nat.lcm_assoc, show Nat.lcm 2 3 = 6 by decide, cp.lcm_eq_mul]
  obtain ⟨p, hp, order⟩ := orderCycleTypePartListWitness n {2,3,n-5} (by simp [Multiset.insert_eq_cons]; omega)
    (by
      intro k hk
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hk
      rcases hk with rfl|rfl|rfl <;> omega)
  refine ⟨p, hp, ?_⟩
  rw [order, lc]
  omega

theorem orderCycleTypeExercise20Large (n : ℕ) (large : 7 ≤ n) :
    ∃ p : Perm (Fin n), n < orderOf p := by
  by_cases even : Even n
  · by_cases d3 : 3 ∣ n
    · by_cases d5 : 5 ∣ n
      · obtain ⟨p, _, hp⟩ := orderCycleTypeExercise20ThirtyPartsCase n large (even_iff_two_dvd.mp even) d3 d5
        exact ⟨p, hp⟩
      · obtain ⟨p, _, hp⟩ := orderCycleTypeExercise20FivePartsCase n large d5
        exact ⟨p, hp⟩
    · obtain ⟨p, _, hp⟩ := orderCycleTypeExercise20ThreePartsCase n large d3
      exact ⟨p, hp⟩
  · obtain ⟨p, _, hp⟩ := orderCycleTypeExercise20OddParts n (by omega) (Nat.not_even_iff_odd.mp even)
    exact ⟨p, hp⟩

end LargeOrders

end

section

open Equiv Equiv.Perm
open Arche.Lessons.Permutations.Cycles

section ShuffleOf52

private abbrev shuffle52 : Perm (Fin 52) := cyclesExercise19Out 26

theorem orderCycleTypeShuffle52PowerResidue (x : Fin 52) (interior : x.val < 51) (j : ℕ) :
    ((shuffle52 ^ j) x).val = (2 ^ j * x.val) % 51 := by
  induction j with
  | zero => simp [Nat.mod_eq_of_lt interior]
  | succ j ih =>
    rw [pow_succ', Perm.mul_apply, cyclesExercise19OutModulo]
    have bound : ((shuffle52 ^ j) x).val < 51 := by
      rw [ih]
      exact Nat.mod_lt _ (by decide)
    change (if ((shuffle52 ^ j) x).val = 51 then _ else _) = _
    rw [ite_eq_right bound.ne, ih]
    rw [Nat.mul_mod_mod, pow_succ']
    ring_nf

theorem orderCycleTypeShuffle52ReturnViaGcd (x : Fin 52) (interior : x.val < 51) (j : ℕ) :
    (shuffle52 ^ j) x = x ↔ ((51 / Nat.gcd 51 x.val : ℕ) : ℤ) ∣ (2 : ℤ) ^ j - 1 := by
  have eq : (shuffle52 ^ j) x = x ↔ ((2 ^ j * x.val : ℕ) : ZMod 51) = (x.val : ZMod 51) := by
    constructor
    · intro he
      apply ZMod.val_injective 51
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt interior,
        ← orderCycleTypeShuffle52PowerResidue x interior, he]
    · intro he
      apply Fin.ext
      have hv := congrArg ZMod.val he
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt interior,
        ← orderCycleTypeShuffle52PowerResidue x interior] at hv
      exact hv
  rw [eq, ← sub_eq_zero]
  let z : ℤ := ((2 : ℤ) ^ j - 1) * (x.val : ℤ)
  have sub : (↑(2 ^ j * x.val : ℕ) : ZMod 51) - x.val = (z : ZMod 51) := by
    dsimp [z]
    push_cast
    ring
  rw [sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa [orderCycleTypeGcd, Int.gcd_eq_natAbs_gcd_natAbs] using
    (orderCycleTypeDividesMultiple 51 (x.val : ℤ) ((2 : ℤ)^j-1))

private def orderShuffleTwoUnit (n : ℕ) (u : ZMod n) (h : (2 : ZMod n) * u = 1) : (ZMod n)ˣ where
  val := 2
  inv := u
  val_inv := h
  inv_val := by rw [mul_comm, h]

private def shuffleUnit3 := orderShuffleTwoUnit 3 2 (by decide)
private def shuffleUnit17 := orderShuffleTwoUnit 17 9 (by decide)
private def shuffleUnit51 := orderShuffleTwoUnit 51 26 (by decide)

theorem orderCycleTypeShuffleMultiplicativeOrders :
    orderOf shuffleUnit3 = 2 ∧ orderOf shuffleUnit17 = 8 ∧ orderOf shuffleUnit51 = 8 := by
  have h3 : orderOf shuffleUnit3 = 2 := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by decide) (by decide)
  have h17 : orderOf shuffleUnit17 = 8 := by
    have d : orderOf shuffleUnit17 ∣ 8 := orderOf_dvd_of_pow_eq_one (by decide)
    have v : ∀ i : Fin 9, i.val ∣ 8 → i.val ≠ 8 → i.val ∣ 4 := by decide
    by_contra hn
    have b : orderOf shuffleUnit17 < 9 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) d)
    have one := orderOf_dvd_iff_pow_eq_one.mp (v ⟨_, b⟩ d hn)
    exact (by decide : shuffleUnit17 ^ 4 ≠ 1) one
  have h51 : orderOf shuffleUnit51 = 8 := by
    have d : orderOf shuffleUnit51 ∣ 8 := orderOf_dvd_of_pow_eq_one (by decide)
    have v : ∀ i : Fin 9, i.val ∣ 8 → i.val ≠ 8 → i.val ∣ 4 := by decide
    by_contra hn
    have b : orderOf shuffleUnit51 < 9 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) d)
    have one := orderOf_dvd_iff_pow_eq_one.mp (v ⟨_, b⟩ d hn)
    exact (by decide : shuffleUnit51 ^ 4 ≠ 1) one
  exact ⟨h3, h17, h51⟩

private theorem shuffleUnitCriterion (n : ℕ) (u : (ZMod n)ˣ)
    (hu : (u : ZMod n) = 2) (j : ℕ) :
    ((n : ℤ) ∣ (2 : ℤ) ^ j - 1) ↔ orderOf u ∣ j := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_one,
    sub_eq_zero, orderOf_dvd_iff_pow_eq_one]
  rw [← Units.val_inj, Units.val_pow_eq_pow_val, hu, Units.val_one]

theorem orderCycleTypeShuffle52Periods (x : Fin 52) (j : ℕ) :
    (shuffle52 ^ j) x = x ↔ (if x.val = 0 ∨ x.val = 51 then 1
      else if Nat.gcd 51 x.val = 17 then 2 else 8) ∣ j := by
  by_cases fixed : x.val = 0 ∨ x.val = 51
  · have one : shuffle52 x = x := by
      apply Fin.ext
      rw [cyclesExercise19OutModulo]
      rcases fixed with f | f <;> simp [f]
    rw [ite_eq_left fixed, Perm.pow_apply_eq_self_of_apply_eq_self one j]
    simp
  · have inrange : x.val < 51 := by have := x.isLt; omega
    rw [orderCycleTypeShuffle52ReturnViaGcd x inrange, ite_eq_right fixed]
    have options : ∀ y : Fin 52, y.val ≠ 0 → y.val ≠ 51 →
        Nat.gcd 51 y.val = 17 ∨ Nat.gcd 51 y.val = 3 ∨ Nat.gcd 51 y.val = 1 := by decide
    obtain h | h | h := options x (fun hx => fixed (Or.inl hx)) (fun hx => fixed (Or.inr hx))
    · rw [h, show 51 / 17 = 3 by decide]
      simpa only [ite_true, orderCycleTypeShuffleMultiplicativeOrders.1] using
        shuffleUnitCriterion 3 shuffleUnit3 rfl j
    · rw [h, show 51 / 3 = 17 by decide]
      simpa only [show (3 : ℕ) ≠ 17 by decide, ite_false, orderCycleTypeShuffleMultiplicativeOrders.2.1] using
        shuffleUnitCriterion 17 shuffleUnit17 rfl j
    · rw [h, show 51 / 1 = 51 by decide]
      simpa only [show (1 : ℕ) ≠ 17 by decide, ite_false, orderCycleTypeShuffleMultiplicativeOrders.2.2] using
        shuffleUnitCriterion 51 shuffleUnit51 rfl j

private def shuffle52Words : List (List (Fin 52)) :=
  [[17,34], [1,2,4,8,16,32,13,26], [3,6,12,24,48,45,39,27], [5,10,20,40,29,7,14,28],
    [9,18,36,21,42,33,15,30], [11,22,44,37,23,46,41,31], [19,38,25,50,49,47,43,35]]

set_option maxRecDepth 8192 in
theorem orderCycleTypeShuffle52Type : shuffle52.cycleType = {2,8,8,8,8,8,8} ∧
    Fintype.card (Fin 52) - shuffle52.supportFinset.card = 2 := by
  let cs := shuffle52Words.map List.formPerm
  have product : cs.prod = shuffle52 := by
    apply Equiv.ext
    have comp : ∀ i : Fin 52, cs.prod i = shuffle52 i := by decide
    exact comp
  have each : ∀ w ∈ shuffle52Words, w.Nodup ∧ 2 ≤ w.length := by decide
  have hc : ∀ c ∈ cs, c.IsCycle := by
    intro c h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
    exact List.isCycle_formPerm (each w hw).1 (each w hw).2
  have d₀ : cs.Pairwise (fun (a b : Perm (Fin 52)) => _root_.Disjoint a.supportFinset b.supportFinset) := by decide
  have d : cs.Pairwise Perm.Disjoint := d₀.imp Perm.disjoint_iff_disjoint_supportFinset.mpr
  have calcType := Perm.cycleType_eq cs product hc d
  have types : ((cs.map (Finset.card ∘ Equiv.Perm.supportFinset) : List ℕ) : Multiset ℕ) =
      {2,8,8,8,8,8,8} := by decide
  rw [types] at calcType
  refine ⟨calcType, ?_⟩
  rw [← Perm.sum_cycleType, calcType]
  decide

theorem orderCycleTypeShuffle52Order : orderOf shuffle52 = 8 := by
  rw [← Perm.lcm_cycleType, orderCycleTypeShuffle52Type.1]
  decide

end ShuffleOf52

end

section

open Subgroup

section CountByGenerators

variable {G : Type*} [Group G] [Finite G] (d : ℕ)

abbrev OrderCycleTypeGenerators := {g : G // orderOf g = d}

abbrev OrderCycleTypeCyclicSubgroups :=
  {S : Subgroup G // IsCyclic S ∧ Nat.card S = d}

def orderCycleTypeGeneratedSubgroup (g : OrderCycleTypeGenerators (G := G) d) :
    OrderCycleTypeCyclicSubgroups (G := G) d :=
  ⟨zpowers g.val, inferInstance, (Nat.card_zpowers g.val).trans g.property⟩

private theorem orderCycleTypeEqualSubgroupByGenerator (S : Subgroup G) (g : G)
    (member : g ∈ S) (og : orderOf g = d) (size : Nat.card S = d) :
    zpowers g = S := by
  apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr member)
  rw [Nat.card_zpowers, og, size]

private def orderCycleTypeSubgroupGeneratorFibre
    (S : OrderCycleTypeCyclicSubgroups (G := G) d) :
    {g : OrderCycleTypeGenerators (G := G) d // orderCycleTypeGeneratedSubgroup d g = S} ≃
      {g : S.val // orderOf g = d} where
  toFun g :=
    ⟨⟨g.val.val, by
      have h := congrArg Subtype.val g.property
      change zpowers g.val.val = S.val at h
      rw [← h]
      exact mem_zpowers g.val.val⟩,
      (Subgroup.orderOf_coe _).symm.trans g.val.property⟩
  invFun g :=
    ⟨⟨g.val.val, (Subgroup.orderOf_coe _).trans g.property⟩,
      Subtype.ext (orderCycleTypeEqualSubgroupByGenerator d S.val g.val.val g.val.property
        ((Subgroup.orderOf_coe _).trans g.property) S.property.2)⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem orderCycleTypeSubgroupsByGeneratorCount :
    Nat.card (OrderCycleTypeGenerators (G := G) d) =
      Nat.card (OrderCycleTypeCyclicSubgroups (G := G) d) * Nat.totient d := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let : Fintype (OrderCycleTypeCyclicSubgroups (G := G) d) := Fintype.ofFinite _
  have each (S : OrderCycleTypeCyclicSubgroups (G := G) d) :
      Nat.card {g : OrderCycleTypeGenerators (G := G) d //
        orderCycleTypeGeneratedSubgroup d g = S} = Nat.totient d := by
    let : Fintype S.val := Fintype.ofFinite _
    let : IsCyclic S.val := S.property.1
    rw [Nat.card_congr (orderCycleTypeSubgroupGeneratorFibre d S), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    apply IsCyclic.card_orderOf_eq_totient
    rw [← Nat.card_eq_fintype_card, S.property.2]
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (orderCycleTypeGeneratedSubgroup (G := G) d)),
    Nat.card_sigma]
  simp only [each, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.cast_id]

theorem orderCycleTypeExercise17CyclicSubgroupNumber (pos : 0 < d) :
    Nat.card (OrderCycleTypeCyclicSubgroups (G := G) d) =
      Nat.card (OrderCycleTypeGenerators (G := G) d) / Nat.totient d := by
  rw [orderCycleTypeSubgroupsByGeneratorCount, Nat.mul_div_cancel _ (Nat.totient_pos.mpr pos)]

end CountByGenerators

end

section

open Equiv Equiv.Perm

section TenCycle

private def cycleTypeEx21Word : List (Fin 10) := [0,2,4,6,8,1,3,5,7,9]
private def cycleTypeEx21Long : Perm (Fin 10) := cycleTypeEx21Word.formPerm
private def cycleTypeEx21Four : Perm (Fin 10) :=
  ([0,1] : List (Fin 10)).formPerm * ([2,3] : List (Fin 10)).formPerm *
    ([4,5] : List (Fin 10)).formPerm * ([6,7] : List (Fin 10)).formPerm
private def cycleTypeEx21Five : Perm (Fin 10) := cycleTypeEx21Four * ([8,9] : List (Fin 10)).formPerm

set_option maxRecDepth 8192 in
theorem orderCycleTypeExercise21HalfTurnsAtPairs (i : Fin 5) :
    (cycleTypeEx21Long ^ 5) ⟨2*i.val, by have := i.isLt; omega⟩ =
      ⟨2*i.val+1, by have := i.isLt; omega⟩ ∧
    (cycleTypeEx21Long ^ 5) ⟨2*i.val+1, by have := i.isLt; omega⟩ =
      ⟨2*i.val, by have := i.isLt; omega⟩ := by
  have it : ∀ i : Fin 5, (cycleTypeEx21Long ^ 5) ⟨2*i.val, by have := i.isLt; omega⟩ =
      ⟨2*i.val+1, by have := i.isLt; omega⟩ ∧
      (cycleTypeEx21Long ^ 5) ⟨2*i.val+1, by have := i.isLt; omega⟩ =
      ⟨2*i.val, by have := i.isLt; omega⟩ := by decide
  exact it i

set_option maxRecDepth 8192 in
theorem orderCycleTypeExercise21ExactFiveSwaps :
    cycleTypeEx21Long ^ 5 = cycleTypeEx21Five := by
  apply Equiv.ext
  intro i
  have hi := i.isLt
  have swaps : ∀ i : Fin 5, cycleTypeEx21Five ⟨2*i.val, by have := i.isLt; omega⟩ =
      ⟨2*i.val+1, by have := i.isLt; omega⟩ ∧
      cycleTypeEx21Five ⟨2*i.val+1, by have := i.isLt; omega⟩ =
      ⟨2*i.val, by have := i.isLt; omega⟩ := by decide +revert
  let j : Fin 5 := ⟨i.val / 2, by omega⟩
  have first := orderCycleTypeExercise21HalfTurnsAtPairs j
  have second := swaps j
  by_cases h : i.val % 2 = 0
  · have eq : i = ⟨2*j.val, by have := j.isLt; omega⟩ := Fin.ext (by dsimp [j]; omega)
    rw [eq, first.1, second.1]
  · have eq : i = ⟨2*j.val+1, by have := j.isLt; omega⟩ := Fin.ext (by dsimp [j]; omega)
    rw [eq, first.2, second.2]

theorem orderCycleTypeExercise21ExactlyOddMultiples (j : ℤ) :
    cycleTypeEx21Long ^ j = cycleTypeEx21Five ↔ ∃ k : ℤ, j = 5 * (2*k+1) := by
  have cyclic : cycleTypeEx21Long.IsCycle := List.isCycle_formPerm (by decide) (by decide)
  have size : cycleTypeEx21Long.supportFinset.card = 10 := by decide
  have hOrder := cyclic.orderOf.trans size
  have fifth : cycleTypeEx21Long ^ (5 : ℤ) = cycleTypeEx21Five := by
    exact orderCycleTypeExercise21ExactFiveSwaps
  rw [← fifth, ← orderOf_dvd_sub_iff_zpow_eq_zpow, hOrder]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by omega⟩

theorem orderCycleTypeExercise21FullCyclePowerFixesOnlyIfOne (p : Perm (Fin 10))
    (cyclic : p.IsCycle) (full : p.supportFinset = Finset.univ) (j : ℤ) (x : Fin 10)
    (fixed : (p ^ j) x = x) : p ^ j = 1 := by
  obtain ⟨l, hl, hlen, rfl, hm⟩ := orderCycleTypeIsCycleHasWord p cyclic
  have pos : 0 < l.length := by rw [hlen, full]; decide
  let a := orderCycleTypeEntries l hl pos
  have entry : x ∈ Set.range a := by
    rw [orderCycleTypeEntriesRange, Set.mem_ofPred_eq, hm x, full]
    exact Finset.mem_univ _
  obtain ⟨i, rfl⟩ := entry
  have hs := orderCycleTypeEntriesStep l hl pos
  rw [orderCycleTypeZPowerAtEntry l.formPerm a hs] at fixed
  have zero : (j : ZMod l.length) = 0 :=
    add_left_cancel ((a.injective fixed).trans (add_zero i).symm)
  exact (orderCycleTypeZPowerOneIff l.formPerm a hs (orderCycleTypeEntriesOutside l hl pos) j).mpr
    ((ZMod.intCast_zmod_eq_zero_iff_dvd j l.length).mp zero)

theorem orderCycleTypeExercise21FourSwapsNotFullPower (p : Perm (Fin 10))
    (cyclic : p.IsCycle) (full : p.supportFinset = Finset.univ) (j : ℤ) :
    p ^ j ≠ cycleTypeEx21Four := by
  intro eq
  have first : cycleTypeEx21Four 8 = 8 := by decide
  have fixed : (p ^ j) 8 = 8 := eq ▸ first
  have one := orderCycleTypeExercise21FullCyclePowerFixesOnlyIfOne p cyclic full j 8 fixed
  exact (by decide : cycleTypeEx21Four ≠ 1) (eq.symm.trans one)

end TenCycle

end

section

open Equiv Equiv.Perm

section OrderCycleExercise18Necessity

private theorem octPrimeGcdCases (p k : ℕ) (prime : p.Prime) :
    orderCycleTypeGcd k (p : ℤ) = if p∣k then p else 1 := by
  have eq : orderCycleTypeGcd k (p : ℤ) = k.gcd p := by
    simp [orderCycleTypeGcd,Int.gcd_eq_natAbs_gcd_natAbs]
  rw [eq]
  split_ifs with h
  · exact Nat.gcd_eq_right h
  · rcases (Nat.dvd_prime prime).mp (Nat.gcd_dvd_right k p) with one|self
    · exact one
    · have dd := Nat.gcd_dvd_left k p
      rw [self] at dd
      exact False.elim (h dd)

private theorem octPrimeLengthContribution (p k l : ℕ) (prime : p.Prime)
    (large : 1<l) (divides : p∣l) :
    (orderCycleTypeExpandMoved (p : ℤ) k).count l = if k=p*l then p else 0 := by
  by_cases hk : p∣k
  · have hg : orderCycleTypeGcd k (p : ℤ) = p := by simp [octPrimeGcdCases p k prime,hk]
    have hL : orderCycleTypeBlockLength k (p : ℤ) = k/p := by simp [orderCycleTypeBlockLength,hg]
    have hhalf : k/p = l ↔ k=p*l := by
      constructor
      · intro h
        calc
          k = (k/p)*p := (Nat.div_mul_cancel hk).symm
          _ = p*l := by rw [h,mul_comm]
      · rintro rfl
        rw [mul_comm,Nat.mul_div_cancel _ prime.pos]
    by_cases large' : 1<k/p
    · rw [orderCycleTypeExpandMoved,hL]
      simp only [large',ite_true,orderCycleTypeExpandLength,hg,hL,Multiset.count_replicate,hhalf]
    · have hn : k≠p*l := fun h => large' ((hhalf.mpr h).symm ▸ large)
      simp [orderCycleTypeExpandMoved,hL,large',hn]
  · have hn : k≠p*l := fun h => hk ⟨l,h⟩
    have hl : k≠l := fun h => hk (h.symm ▸ divides)
    have hg : orderCycleTypeGcd k (p : ℤ) = 1 := by simp [octPrimeGcdCases p k prime,hk]
    have hL : orderCycleTypeBlockLength k (p : ℤ) = k := by simp [orderCycleTypeBlockLength,hg]
    rw [orderCycleTypeExpandMoved,hL]
    simp only [hn,ite_false]
    split_ifs with large'
    · simp only [orderCycleTypeExpandLength,hg,hL,Multiset.count_replicate,hl,ite_false]
    · rfl

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- At every length divisible by p, only p times that length can contribute under pth powering. -/
theorem orderCycleExercise18PrimeLengthCount (τ : Perm X) (p l : ℕ) (prime : p.Prime)
    (large : 1<l) (divides : p∣l) :
    (τ^p).cycleType.count l = p*τ.cycleType.count (p*l) := by
  have h := orderCycleTypePowerDecomposition τ (p : ℤ)
  rw [zpow_natCast] at h
  rw [h,Multiset.count_bind]
  induction τ.cycleType using Multiset.induction_on with
  | empty => simp
  | @cons k ks ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.count_cons,
      octPrimeLengthContribution p k l prime large divides,ih]
    by_cases he : k=p*l
    · simp [he,Nat.mul_add,add_comm]
    · simp [he,Ne.symm he]

theorem orderCycleExercise18PrimeNecessity (τ : Perm X) (p l : ℕ) (prime : p.Prime)
    (divides : p∣l) : p ∣ (τ^p).cycleType.count l := by
  by_cases large : 1<l
  · rw [orderCycleExercise18PrimeLengthCount τ p l prime large divides]
    exact dvd_mul_right p _
  · have absence : l ∉ (τ^p).cycleType := fun h => large (one_lt_of_mem_cycleType h)
    rw [Multiset.count_eq_zero.mpr absence]
    exact dvd_zero _

end OrderCycleExercise18Necessity

end

section

open Equiv Equiv.Perm
open scoped BigOperators

section OrderCycleExercise18Interleave

/-- Step through a block of p original cycles before advancing their position. -/
noncomputable def orderCycleExercise18Interleave (p l : ℕ) : Perm (ZMod p × ZMod l) := by
  classical
  exact
    { toFun := fun (a,b) => (a+1,b+(if a+1=0 then 1 else 0))
      invFun := fun (a,b) => (a-1,b-(if a=0 then 1 else 0))
      left_inv := fun (a,b) => by simp
      right_inv := fun (a,b) => by simp }

private theorem octPrimeInterleavePowers (p l k : ℕ) (a : ZMod p) (b : ZMod l) :
    ((orderCycleExercise18Interleave p l)^k) (a,b) =
      (a+k,b+∑ j ∈ Finset.range k, (if a+(j+1 : ℕ)=0 then 1 else 0)) := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih,Finset.sum_range_succ]
    change (a+(k : ZMod p)+1,_) = _
    push_cast
    simp only [add_assoc]

/-- There is exactly one wrap in p steps, so every original cycle advances once. -/
theorem orderCycleExercise18InterleavePower (p l : ℕ) [NeZero p] (a : ZMod p) (b : ZMod l) :
    ((orderCycleExercise18Interleave p l)^p) (a,b)=(a,b+1) := by
  classical
  rw [octPrimeInterleavePowers]
  have first : a+(p : ZMod p)=a := by rw [ZMod.natCast_self,add_zero]
  rw [first]
  let j := (-a-1).val
  have sj : j ∈ Finset.range p := Finset.mem_range.mpr (ZMod.val_lt _)
  have cond (k : ℕ) (hk : k ∈ Finset.range p) : a+(k+1 : ℕ)=0 ↔ k=j := by
    have eq : a+((k+1 : ℕ) : ZMod p)=0 ↔ (k : ZMod p)=-a-1 := by
      push_cast
      constructor <;> intro h
      · linear_combination h
      · rw [h]; abel
    rw [eq,← ZMod.natCast_zmod_val (-a-1)]
    constructor
    · intro h
      exact (ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)).symm.trans
        ((congrArg ZMod.val h).trans (ZMod.val_natCast_of_lt (Finset.mem_range.mp sj)))
    · intro h
      rw [h]
  congr 1
  rw [Finset.sum_eq_single_of_mem j sj]
  · rw [ite_eq_left ((cond j sj).mpr rfl)]
  · intro k hk ne
    rw [ite_eq_right (fun h => ne ((cond k hk).mp h))]

end OrderCycleExercise18Interleave

end

section

section OrderCycleExercise18Blocks

open Equiv Equiv.Perm

private theorem octFixedFirstPower {S T : Type*} (q : Perm T) (k : ℕ) (s : S) (t : T) :
    (((Equiv.refl S).prodCongr q)^k) (s,t) = (s,(q^k) t) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih,pow_succ',Equiv.Perm.mul_apply]
    rfl

private theorem octTranslatePower {l : ℕ} (u x : ZMod l) (k : ℕ) :
    ((Equiv.addRight u)^k) x=x+(k : ZMod l)*u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih]
    change x+(k : ZMod l)*u+u=x+((k+1 : ℕ) : ZMod l)*u
    push_cast
    ring

/-- At each length L, take the Bézout power of each individual cycle if p and L
are coprime. Otherwise divide the bracket indices into groups of p and interleave every group. -/
theorem orderCycleExercise18OneLengthRoot (p l m : ℕ) (prime : p.Prime)
    (divides : p∣l → p∣m) :
    ∃ r : Perm (Fin m × ZMod l), ∀ j x, (r^p) (j,x) = (j,x+1) := by
  classical
  by_cases pl : p∣l
  · have pm := divides pl
    let : NeZero p := ⟨prime.ne_zero⟩
    let v : Fin m ≃ Fin (m/p) × ZMod p :=
      (finCongr (Nat.div_mul_cancel pm).symm).trans
        (finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr (ZMod.finEquiv p).toEquiv))
    let e : (Fin m × ZMod l) ≃ Fin (m/p) × (ZMod p × ZMod l) :=
      (v.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
    let w : Perm (Fin (m/p) × (ZMod p × ZMod l)) :=
      (Equiv.refl _).prodCongr (orderCycleExercise18Interleave p l)
    refine ⟨e.symm.permCongrHom w,fun j x => ?_⟩
    rw [← map_pow]
    apply e.injective
    change e (e.symm ((w^p) (e (j,x)))) = _
    rw [Equiv.apply_symm_apply]
    change ((Equiv.refl _).prodCongr (orderCycleExercise18Interleave p l)^p)
      ((v j).1,((v j).2,x)) = ((v j).1,((v j).2,x+1))
    rw [octFixedFirstPower,orderCycleExercise18InterleavePower]
  · let t : (ZMod l)ˣ := ZMod.unitOfCoprime p (prime.coprime_iff_not_dvd.mpr pl)
    let u : ZMod l := ↑(t⁻¹)
    have one : (p : ZMod l)*u=1 := by
      change (p : ZMod l)*↑(t⁻¹)=1
      rw [← ZMod.coe_unitOfCoprime p (prime.coprime_iff_not_dvd.mpr pl)]
      exact t.mul_inv
    refine ⟨(Equiv.refl _).prodCongr (Equiv.addRight u),fun j x => ?_⟩
    rw [octFixedFirstPower,octTranslatePower,one]

end OrderCycleExercise18Blocks

end

section

section OrderCycleExercise18Sufficiency

open Equiv Equiv.Perm
open scoped BigOperators

private theorem octExercise18WeightedSum (n : ℕ) (s : Multiset ℕ)
    (bounds : ∀ l ∈ s, 0<l ∧ l≤n) :
    (∑ i : Fin n, (i.val+1)*s.count (i.val+1))=s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons l t ih =>
    have h := bounds l (Multiset.mem_cons_self ..)
    let k : Fin n := ⟨l-1,by omega⟩
    have length : k.val+1=l := by dsimp [k]; omega
    have criterion (i : Fin n) : i.val+1=l ↔ i=k := by
      rw [← length,Nat.add_right_cancel_iff,Fin.val_inj]
    have rest := ih (fun i hi => bounds i (Multiset.mem_cons_of_mem hi))
    simp only [Multiset.count_cons,Multiset.sum_cons,Nat.mul_add,Finset.sum_add_distrib,rest]
    rw [add_comm l]
    congr 1
    rw [Finset.sum_eq_single k]
    · simp [length]
    · intro i _ ne
      simp [(criterion i).not.mpr ne]
    · simp

def orderCycleTemplateMultiplicityOf {X : Type*} [Fintype X] [DecidableEq X] (σ : Perm X)
    (i : Fin (Fintype.card X)) : ℕ :=
  σ.cycleType.count (i.val+1) + if i.val=0 then Fintype.card X-σ.supportFinset.card else 0

private theorem octExercise18TemplateWeight {X : Type*} [Fintype X] [DecidableEq X] (σ : Perm X) :
    (∑ i, (i.val+1)*orderCycleTemplateMultiplicityOf σ i)=Fintype.card X := by
  classical
  have bound : ∀ l∈σ.cycleType, 0<l ∧ l≤Fintype.card X := fun l hl =>
    ⟨(one_lt_of_mem_cycleType hl).trans' Nat.zero_lt_one,
      (le_card_supportFinset_of_mem_cycleType hl).trans (Finset.card_le_univ _)⟩
  have points : σ.supportFinset.card ≤ Fintype.card X := Finset.card_le_univ _
  unfold orderCycleTemplateMultiplicityOf
  simp only [Nat.mul_add,Finset.sum_add_distrib,octExercise18WeightedSum _ _ bound,σ.sum_cycleType]
  by_cases zero : Fintype.card X=0
  · have hs : σ.supportFinset.card=0 := by omega
    simp [hs,zero]
  · let i : Fin (Fintype.card X) := ⟨0,Nat.pos_of_ne_zero zero⟩
    rw [Finset.sum_eq_single i]
    · simp [i,Nat.add_sub_of_le points]
    · intro j _ ne
      have nz : j.val≠0 := fun h => ne (Fin.ext h)
      simp [nz]
    · simp

private theorem octExercise18TemplateType {X : Type*} [Fintype X] [DecidableEq X] (σ : Perm X) :
    orderCycleTemplateExpectedType (orderCycleTemplateMultiplicityOf σ) = σ.cycleType := by
  classical
  apply Multiset.ext.mpr
  intro l
  rw [octExpectedCount]
  by_cases large : 2≤l ∧ l≤Fintype.card X
  · let k : Fin (Fintype.card X) := ⟨l-1,by omega⟩
    have length : k.val+1=l := by dsimp [k]; omega
    have nz : k.val≠0 := by omega
    rw [Finset.sum_eq_single k]
    · simp [orderCycleTemplateMultiplicityOf,nz,length]
    · intro i _ ne
      have different : i.val+1≠l := by
        intro h
        apply ne
        exact Fin.ext (by omega)
      simp [different]
    · simp
  · have absence : l∉σ.cycleType := fun h => large
      ⟨two_le_of_mem_cycleType h,
        (le_card_supportFinset_of_mem_cycleType h).trans (Finset.card_le_univ _)⟩
    rw [Multiset.count_eq_zero.mpr absence]
    apply Finset.sum_eq_zero
    intro i _
    have no : ¬(i.val≠0 ∧ i.val+1=l) := by
      rintro ⟨nz,h⟩
      exact large (by have b := i.isLt; omega)
    simp [no]

/-- Spell every disjoint cycle of a permutation in a bracket of its length. -/
theorem orderCycleTemplateSpells {X : Type*} [Fintype X] [DecidableEq X] (σ : Perm X) :
    ∃ F : orderCycleTemplateSlots (orderCycleTemplateMultiplicityOf σ) ≃ X, orderCycleTemplateRead F=σ := by
  let F₀ := octChooseFilling (octExercise18TemplateWeight σ)
  have σtype : σ.cycleType = (orderCycleTemplateRead F₀).cycleType :=
    (octExercise18TemplateType σ).symm.trans (orderCycleTemplateExactReadType F₀ rfl).symm
  obtain ⟨F,hF⟩ := octReadSurjective F₀ ⟨σ,σtype⟩
  exact ⟨F,congrArg Subtype.val hF⟩

/-- Group the given cycles into p-tuples on their actual disjoint supports. A cyclic shift
through p brackets, with one wrap to the next position, gives their pth root. -/
theorem orderCycleExercise18PrimeSufficiency {X : Type*} [Fintype X] [DecidableEq X]
    (σ : Perm X) (p : ℕ) (prime : p.Prime)
    (criterion : ∀ l, p∣l → p∣σ.cycleType.count l) : ∃ ρ : Perm X, ρ^p=σ := by
  classical
  let m := orderCycleTemplateMultiplicityOf σ
  obtain ⟨F,read⟩ := orderCycleTemplateSpells σ
  have blocks (i : Fin (Fintype.card X)) :
      ∃ r : Perm (Fin (m i) × ZMod (i.val+1)), ∀ j x, (r^p) (j,x) = (j,x+1) := by
    refine orderCycleExercise18OneLengthRoot p _ _ prime (fun h => ?_)
    have nz : i.val≠0 := by
      intro zero
      apply prime.not_dvd_one
      simpa only [zero,zero_add] using h
    simpa [m,orderCycleTemplateMultiplicityOf,nz] using criterion _ h
  choose r hr using blocks
  let assemble : (∀ i, Perm (Fin (m i) × ZMod (i.val+1))) →* Perm (orderCycleTemplateSlots m) :=
    Equiv.Perm.sigmaCongrRightHom _
  let R : Perm (orderCycleTemplateSlots m) := assemble r
  have power : R^p=orderCycleTemplateShift m := by
    change (assemble r)^p=_
    rw [← map_pow assemble]
    apply Equiv.ext
    rintro ⟨i,j,x⟩
    exact congrArg (Sigma.mk i) (hr i j x)
  refine ⟨F.permCongrHom R,?_⟩
  rw [← map_pow,power]
  exact read

theorem orderCycleExercise18PrimePowerCriterion {X : Type*} [Fintype X] [DecidableEq X]
    (σ : Perm X) (p : ℕ) (prime : p.Prime) :
    (∃ ρ : Perm X, ρ^p=σ) ↔ ∀ l, p∣l → p∣σ.cycleType.count l := by
  constructor
  · rintro ⟨ρ,rfl⟩ l hl
    exact orderCycleExercise18PrimeNecessity ρ p l prime hl
  · exact orderCycleExercise18PrimeSufficiency σ p prime

theorem orderCycleExercise18CubeCriterion {X : Type*} [Fintype X] [DecidableEq X]
    (σ : Perm X) : (∃ ρ : Perm X, ρ^3=σ) ↔ ∀ l, 3∣l → 3∣σ.cycleType.count l :=
  orderCycleExercise18PrimePowerCriterion σ 3 (by decide)

end OrderCycleExercise18Sufficiency

end

section

section OrderCyclePrimeTypeCounts

open Equiv Equiv.Perm
open scoped BigOperators Nat

/-- Apply the counting theorem to the two occupied lengths, 1 and p. -/
theorem orderCycleCountPrimeLengthType (n p r : ℕ) (large : 2≤p)
    (room : p*r≤n) :
    Nat.card {σ : Perm (Fin n) // σ.cycleType=Multiset.replicate r p} =
      n !/(p^r*r !*(n-p*r)!) := by
  classical
  by_cases zero : r=0
  · subst r
    simp only [Multiset.replicate_zero,pow_zero,Nat.factorial_zero,mul_zero,Nat.sub_zero,one_mul,
      Nat.div_self (Nat.factorial_pos n)]
    exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun σ τ =>
      Subtype.ext ((cycleType_eq_zero.mp σ.property).trans (cycleType_eq_zero.mp τ.property).symm)⟩,
      ⟨⟨(1 : Perm (Fin n)),cycleType_one⟩⟩⟩
  have pfit : p≤n := (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero zero)).trans room
  let a : Fin n := ⟨p-1,by omega⟩
  let z : Fin n := ⟨0,by omega⟩
  have pa : a.val+1=p := by dsimp [a]; omega
  have za : a.val≠0 := by omega
  have diff : a≠z := fun h => za (congrArg Fin.val h)
  let m (i : Fin n) : ℕ := if i=a then r else if i=z then n-p*r else 0
  have weighted : (∑ i, (i.val+1)*m i)=n := by
    calc
      _ = ∑ i : Fin n, ((if i=a then p*r else 0) + (if i=z then n-p*r else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases ha : i=a
        · subst i
          simp [m,diff,pa]
        · by_cases hz : i=z
          · subst i
            simp [m,diff.symm,z]
          · simp [m,ha,hz]
      _ = n := by rw [Finset.sum_add_distrib]; simp [Nat.add_sub_of_le room]
  have type : orderCycleTemplateExpectedType m = Multiset.replicate r p := by
    rw [orderCycleTemplateExpectedType,Finset.sum_eq_single a]
    · simp [m,za,pa]
    · intro i _ ha
      by_cases hz : i=z
      · subst i
        simp [z]
      · simp [m,ha,hz]
    · simp
  have denominator : (∏ i, (i.val+1)^(m i)*(m i)!) = p^r*r !*(n-p*r)! := by
    calc
      _ = ∏ i : Fin n, ((if i=a then p^r*r ! else 1) * (if i=z then (n-p*r)! else 1)) := by
        apply Finset.prod_congr rfl
        intro i _
        by_cases ha : i=a
        · subst i
          simp [m,diff,pa]
        · by_cases hz : i=z
          · subst i
            simp [m,diff.symm,z]
          · simp [m,ha,hz]
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  simpa only [type,denominator] using orderCycleCountByTemplate m weighted

theorem orderCycleExercise08Count (n p : ℕ) (prime : p.Prime) :
    Nat.card {σ : Perm (Fin n) // orderOf σ=p} =
      ∑ r ∈ Finset.Icc 1 (n/p), n !/(p^r*r !*(n-p*r)!) := by
  rw [orderCycleExercise08CountByClasses n p prime]
  apply Finset.sum_congr rfl
  intro r hr
  apply orderCycleCountPrimeLengthType n p r prime.two_le
  rw [mul_comm]
  exact (Nat.le_div_iff_mul_le prime.pos).mp (Finset.mem_Icc.mp hr).2

theorem orderCycleExercise08CountsSixAndSeven :
    Nat.card {σ : Perm (Fin 6) // orderOf σ=3} = 80 ∧
      Nat.card {σ : Perm (Fin 7) // orderOf σ=7} = 720 := by
  rw [orderCycleExercise08Count 6 3 (by decide),orderCycleExercise08Count 7 7 (by decide)]
  decide

private noncomputable def orderCycleExercise14Types (n : ℕ) :
    OrderCycleEx14SquareOne (Fin n) ≃
      Σ r : ↥(Finset.range (n/2+1)), {σ : Perm (Fin n) // σ.cycleType=Multiset.replicate r.val 2} := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  let t (σ : OrderCycleEx14SquareOne (Fin n)) := σ.val.cycleType.card
  have shape (σ : OrderCycleEx14SquareOne (Fin n)) :
      σ.val.cycleType=Multiset.replicate (t σ) 2 := cycleType_of_pow_prime_eq_one σ.property
  have bound (σ : OrderCycleEx14SquareOne (Fin n)) : t σ≤n/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    rw [← orderCycleExercise08UsesExactly n 2 (t σ) σ.val (shape σ)]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  refine ⟨fun σ => ⟨⟨t σ,Finset.mem_range.mpr (by have h := bound σ; omega)⟩,σ.val,shape σ⟩,
    fun ⟨r,σ⟩ => ⟨σ.val,?_⟩,fun _ => rfl,?_⟩
  · apply pow_prime_eq_one_iff.mpr
    intro k hk
    rw [σ.property] at hk
    exact (Multiset.mem_replicate.mp hk).2
  · rintro ⟨r,σ⟩
    have same : σ.val.cycleType.card=r.val := by rw [σ.property,Multiset.card_replicate]
    apply Sigma.subtype_ext (Subtype.ext same)
    rfl

theorem orderCycleExercise14SumByTypes (n : ℕ) :
    orderCycleExercise14Number n =
      ∑ r ∈ Finset.range (n/2+1), n !/(2^r*r !*(n-2*r)!) := by
  classical
  change Nat.card (OrderCycleEx14SquareOne (Fin n))=_
  rw [Nat.card_congr (orderCycleExercise14Types n),Nat.card_sigma]
  let term (r : ℕ) := Nat.card {σ : Perm (Fin n) // σ.cycleType=Multiset.replicate r 2}
  change (∑ r : ↥(Finset.range (n/2+1)),term r.val)=_
  rw [Finset.sum_coe_sort (Finset.range (n/2+1)) term]
  apply Finset.sum_congr rfl
  intro r hr
  apply orderCycleCountPrimeLengthType n 2 r le_rfl
  rw [mul_comm]
  exact (Nat.le_div_iff_mul_le (by decide : 0<2)).mp (Nat.le_of_lt_succ (Finset.mem_range.mp hr))

end OrderCyclePrimeTypeCounts

end

section

section OrderCycleTypeSquareRootCoordinates

open Equiv Equiv.Perm
open scoped BigOperators Nat

/-- An involution of the brackets, with an offset for each written bracket. -/
def orderCycleRootLocal (length multiplicity : ℕ) :=
  {u : Perm (Fin multiplicity) × (Fin multiplicity → ZMod length) //
    ∀ j, u.1 (u.1 j)=j ∧ u.2 (u.1 j)+u.2 j=1}

private theorem octTemplateRootCriterion {n : ℕ} {m : Fin n → ℕ} (f : orderCycleTemplateChoices m) :
    (octChoiceShift f)^2=orderCycleTemplateShift m ↔
      ∀ i j, (f i).1 ((f i).1 j)=j ∧ (f i).2 ((f i).1 j)+(f i).2 j=1 := by
  constructor
  · intro h i j
    have e := congrArg (fun p : Perm (orderCycleTemplateSlots m) => p (octSlot i j 0)) h
    rw [pow_two,Equiv.Perm.mul_apply,octChoiceShiftApply,octChoiceShiftApply,
      octShiftApply,add_zero,zero_add] at e
    have both := octSlotInj e
    exact ⟨congrArg Prod.fst both,congrArg Prod.snd both⟩
  · intro h
    apply Equiv.ext
    rintro ⟨i,j,x⟩
    change ((octChoiceShift f)^2) (octSlot i j x)=orderCycleTemplateShift m (octSlot i j x)
    rw [pow_two,Equiv.Perm.mul_apply,octChoiceShiftApply,octChoiceShiftApply,octShiftApply,
      (h i j).1,← add_assoc,(h i j).2,add_comm]

private theorem octCommutesWithSquare {G : Type*} [Monoid G] (a b : G) (h : a^2=b) :
    a*b = b*a := by rw [← h,pow_two,mul_assoc]

private noncomputable def octTemplateRootsByCoordinates {n : ℕ} (m : Fin n → ℕ) :
    {p : Perm (orderCycleTemplateSlots m) // p^2=orderCycleTemplateShift m} ≃
      (∀ i : Fin n, orderCycleRootLocal (i.val+1) (m i)) := by
  let T := orderCycleTemplateShift m
  let commute (p : Perm (orderCycleTemplateSlots m)) := ∀ a, p (T a)=T (p a)
  have imp (p : Perm (orderCycleTemplateSlots m)) (h : p^2=T) : commute p :=
    fun a => congrArg (fun p : Perm (orderCycleTemplateSlots m) => p a) (octCommutesWithSquare p T h)
  let restrict : {p : Perm (orderCycleTemplateSlots m) // p^2=T} ≃
      {q : {p : Perm (orderCycleTemplateSlots m) // commute p} // q.val^2=T} :=
    { toFun := fun p => ⟨⟨p.val,imp p.val p.property⟩,p.property⟩
      invFun := fun p => ⟨p.val.val,p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let choices : {q : {p : Perm (orderCycleTemplateSlots m) // commute p} // q.val^2=T} ≃
      {f : orderCycleTemplateChoices m //
        ∀ i j, (f i).1 ((f i).1 j)=j ∧ (f i).2 ((f i).1 j)+(f i).2 j=1} :=
    (Equiv.subtypeEquiv (orderCycleTemplateRewritings m) (fun f => (octTemplateRootCriterion f).symm)).symm
  let distribute :
      {f : orderCycleTemplateChoices m //
        ∀ i j, (f i).1 ((f i).1 j)=j ∧ (f i).2 ((f i).1 j)+(f i).2 j=1} ≃
      (∀ i : Fin n, orderCycleRootLocal (i.val+1) (m i)) :=
    { toFun := fun f i => ⟨f.val i,f.property i⟩
      invFun := fun f => ⟨fun i => (f i).val,fun i => (f i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact restrict.trans (choices.trans distribute)

private theorem octPermCongrSquare {X Y : Type*} (e : X ≃ Y) (p : Perm X) :
    e.permCongr (p^2) = (e.permCongr p)^2 := by
  apply Equiv.ext
  intro x
  simp [pow_two,Equiv.Perm.mul_apply]

theorem orderCycleSquareRootRelabelIff {X Y : Type*} (e : X ≃ Y) (p q : Perm X) :
    p^2=q ↔ (e.permCongr p)^2=e.permCongr q := by
  rw [← octPermCongrSquare,e.permCongr.apply_eq_iff_eq]

noncomputable def orderCycleSquareRootCoordinateChoices {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) :
    {p : Perm X // p^2=orderCycleTemplateRead F} ≃
      (∀ i : Fin n, orderCycleRootLocal (i.val+1) (m i)) :=
  (Equiv.subtypeEquiv F.permCongr (fun p =>
    orderCycleSquareRootRelabelIff F p (orderCycleTemplateShift m))).symm.trans (octTemplateRootsByCoordinates m)

private theorem octEvenOffsetImpossible {l : ℕ} (even : Even l) (x : ZMod l) : x+x≠1 := by
  intro eq
  let f := ZMod.castHom (even_iff_two_dvd.mp even) (ZMod 2)
  have h := congrArg f eq
  rw [map_add,map_one] at h
  have no : ∀ a : ZMod 2, a+a≠1 := by decide
  exact no (f x) h

private theorem octOddOffsetExistsUnique {l : ℕ} (odd : Odd l) :
    ∃! x : ZMod l, x+x=1 := by
  let x : ZMod l := ((l+1)/2 : ℕ)
  have eq : x+x=1 := by
    change (((l+1)/2 : ℕ) : ZMod l)+(((l+1)/2 : ℕ) : ZMod l)=1
    rw [← Nat.cast_add]
    have two : (l+1)/2+(l+1)/2=l+1 := by rcases odd with ⟨k,hk⟩; omega
    rw [two,Nat.cast_succ,ZMod.natCast_self,zero_add]
  refine ⟨x,eq,fun y hy => ?_⟩
  let u := ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr odd)
  have unit : (↑u : ZMod l)=2 := ZMod.coe_unitOfCoprime _ _
  have both : (↑u : ZMod l)*y = (↑u : ZMod l)*x := by
    rw [unit,two_mul,two_mul,hy,eq]
  have cancel := congrArg ((↑u⁻¹ : ZMod l)*·) both
  simp only [← mul_assoc,Units.inv_mul,one_mul] at cancel
  exact cancel

theorem orderCycleSquareRootSingletonShift {l : ℕ} (odd : Odd l) (x : ZMod l) :
    x+x=1 ↔ x=(((l+1)/2 : ℕ) : ZMod l) := by
  obtain ⟨y,hy,unique⟩ := octOddOffsetExistsUnique odd
  let z : ZMod l := (((l+1)/2 : ℕ) : ZMod l)
  have eq : z+z=1 := by
    change (((l+1)/2 : ℕ) : ZMod l)+(((l+1)/2 : ℕ) : ZMod l)=1
    rw [← Nat.cast_add]
    have two : (l+1)/2+(l+1)/2=l+1 := by rcases odd with ⟨k,hk⟩; omega
    rw [two,Nat.cast_succ,ZMod.natCast_self,zero_add]
  exact ⟨fun h => (unique x h).trans (unique z eq).symm,fun h => h ▸ eq⟩

theorem orderCycleSquareRootPairSteps {n : ℕ} {m : Fin n → ℕ}
    (f : orderCycleTemplateChoices m) (h : (octChoiceShift f)^2=orderCycleTemplateShift m)
    (i : Fin n) (j : Fin (m i)) (x : ZMod (i.val+1)) :
    octChoiceShift f (octSlot i j x)=octSlot i ((f i).1 j) ((f i).2 j+x) ∧
    octChoiceShift f (octSlot i ((f i).1 j) ((f i).2 j+x))=octSlot i j (x+1) := by
  refine ⟨rfl,?_⟩
  have c := (octTemplateRootCriterion f).mp h i j
  rw [octChoiceShiftApply,c.1,← add_assoc,c.2,add_comm]

end OrderCycleTypeSquareRootCoordinates

end

section

section OrderCycleTypeSquareRootPhaseCount

open Equiv Equiv.Perm
open scoped BigOperators Nat

private abbrev octInvolutions (m : ℕ) := {p : Perm (Fin m) // p^2=1}

private theorem octInvolutionAt {m : ℕ} (p : octInvolutions m) (j : Fin m) :
    p.val (p.val j)=j := by
  have h := congrArg (fun q : Perm (Fin m) => q j) p.property
  simpa only [pow_two,Equiv.Perm.mul_apply,Equiv.Perm.one_apply] using h

private abbrev octPairLead {m : ℕ} (p : octInvolutions m) :=
  {j : Fin m // j < p.val j}

private noncomputable def octPairLeadSupport {m : ℕ} (p : octInvolutions m) :
    octPairLead p ⊕ octPairLead p ≃ p.val.supportFinset := by
  let f (z : octPairLead p ⊕ octPairLead p) : p.val.supportFinset :=
    match z with
    | .inl a => ⟨a.val,mem_supportFinset_iff.mpr a.property.ne.symm⟩
    | .inr a => ⟨p.val a,mem_supportFinset_iff.mpr (by rw [octInvolutionAt]; exact a.property.ne)⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b eq
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        have e : a.val=b.val := congrArg (fun x : p.val.supportFinset => x.val) eq
        exact congrArg Sum.inl (Subtype.ext e)
      | inr b =>
        have hb : a.val = p.val b := congrArg Subtype.val eq
        have ha := a.property
        rw [hb,octInvolutionAt] at ha
        exact (lt_asymm ha b.property).elim
    | inr a =>
      cases b with
      | inl b =>
        have hb : p.val a = b.val := congrArg Subtype.val eq
        have hc := b.property
        rw [← hb,octInvolutionAt] at hc
        exact (lt_asymm hc a.property).elim
      | inr b =>
        have e : p.val a=p.val b := congrArg (fun x : p.val.supportFinset => x.val) eq
        exact congrArg Sum.inr (Subtype.ext (p.val.injective e))
  · intro a
    have move := mem_supportFinset_iff.mp a.property
    rcases lt_or_gt_of_ne move.symm with lo|hi
    · exact ⟨Sum.inl ⟨a.val,lo⟩,Subtype.ext rfl⟩
    · refine ⟨Sum.inr ⟨p.val a,?_⟩,Subtype.ext (octInvolutionAt p a)⟩
      rwa [octInvolutionAt]

private theorem octInvolutionMovedCard {m : ℕ} (p : octInvolutions m) :
    p.val.supportFinset.card=2*p.val.cycleType.card := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← sum_cycleType,cycleType_of_pow_prime_eq_one p.property,
    Multiset.sum_replicate,nsmul_eq_mul,Nat.cast_id, mul_comm]
  rw [Multiset.card_replicate]

private theorem octPairLeadCard {m : ℕ} (p : octInvolutions m) :
    Nat.card (octPairLead p)=p.val.cycleType.card := by
  classical
  have e := Nat.card_congr (octPairLeadSupport p)
  rw [Nat.card_sum,Nat.card_eq_fintype_card (α := ↥p.val.supportFinset),
    Fintype.card_coe,octInvolutionMovedCard] at e
  omega

private abbrev octOffsets {m : ℕ} (l : ℕ) (p : octInvolutions m) :=
  {d : Fin m → ZMod l // ∀ j, d (p.val j)+d j=1}

private noncomputable def octOffsetFromLeads {m l : ℕ} (p : octInvolutions m)
    (u : octPairLead p → ZMod l) (j : Fin m) : ZMod l :=
  if lo : j<p.val j then u ⟨j,lo⟩
  else if hi : p.val j<j then 1-u ⟨p.val j,by rwa [octInvolutionAt]⟩
  else (((l+1)/2 : ℕ) : ZMod l)

private theorem octOffsetLo {m l : ℕ} (p : octInvolutions m)
    (u : octPairLead p → ZMod l) (j : Fin m) (lo : j<p.val j) :
    octOffsetFromLeads p u j = u ⟨j,lo⟩ := by simp [octOffsetFromLeads,lo]

private theorem octOffsetHi {m l : ℕ} (p : octInvolutions m)
    (u : octPairLead p → ZMod l) (j : Fin m) (hi : p.val j<j) :
    octOffsetFromLeads p u j = 1-u ⟨p.val j,by rwa [octInvolutionAt]⟩ := by
  simp [octOffsetFromLeads,hi,not_lt_of_gt hi]

private theorem octOffsetFixed {m l : ℕ} (p : octInvolutions m)
    (u : octPairLead p → ZMod l) (j : Fin m) (fixed : p.val j=j) :
    octOffsetFromLeads p u j = (((l+1)/2 : ℕ) : ZMod l) := by
  unfold octOffsetFromLeads
  split_ifs with lo hi
  · rw [fixed] at lo
    exact (lt_irrefl _ lo).elim
  · rw [fixed] at hi
    exact (lt_irrefl _ hi).elim
  · rfl

private noncomputable def octPhaseChoices {m l : ℕ} (p : octInvolutions m)
    (compat : ∀ j, p.val j=j → Odd l) : octOffsets l p ≃ (octPairLead p → ZMod l) where
  toFun d a := d.val a
  invFun u := ⟨octOffsetFromLeads p u,by
    intro j
    rcases lt_trichotomy j (p.val j) with lo|eq|hi
    · have hp : p.val (p.val j)<p.val j := by rwa [octInvolutionAt]
      rw [octOffsetHi p u _ hp,octOffsetLo p u _ lo]
      have lead : p.val (p.val j)<p.val (p.val (p.val j)) := by rw [octInvolutionAt p (p.val j),octInvolutionAt p j]; exact lo
      have r : (⟨p.val (p.val j),lead⟩ : octPairLead p)=⟨j,lo⟩ := Subtype.ext (octInvolutionAt p j)
      rw [r,sub_add_cancel]
    · have odd := compat _ eq.symm
      rw [← eq,octOffsetFixed p u _ eq.symm]
      exact (orderCycleSquareRootSingletonShift odd _).mpr rfl
    · have hp : p.val j<p.val (p.val j) := by rwa [octInvolutionAt]
      rw [octOffsetLo p u _ hp,octOffsetHi p u _ hi]
      abel⟩
  left_inv d := by
    apply Subtype.ext
    funext j
    change octOffsetFromLeads p (fun a => d.val a) j=d.val j
    rcases lt_trichotomy j (p.val j) with lo|eq|hi
    · exact octOffsetLo p _ _ lo
    · have odd := compat _ eq.symm
      rw [octOffsetFixed p _ _ eq.symm]
      exact ((orderCycleSquareRootSingletonShift odd _).mp (by simpa only [← eq] using d.property j)).symm
    · rw [octOffsetHi p _ _ hi]
      have e := d.property j
      change d.val (p.val j)+d.val j=1 at e
      exact (eq_sub_of_add_eq' e.symm.symm).symm
  right_inv u := funext fun a => octOffsetLo p u a.val a.property

private theorem octSupportFullIff {m : ℕ} (p : octInvolutions m) :
    (∀ j, p.val j≠j) ↔ m=2*p.val.cycleType.card := by
  constructor
  · intro h
    have full : p.val.supportFinset=Finset.univ := Finset.eq_univ_of_forall (fun j => mem_supportFinset_iff.mpr (h j))
    rw [← octInvolutionMovedCard p, full, Finset.card_univ,Fintype.card_fin]
  · intro h j
    have full : p.val.supportFinset=Finset.univ := Finset.eq_univ_of_card _
      (by rw [octInvolutionMovedCard p,Fintype.card_fin,← h])
    exact mem_supportFinset_iff.mp (full ▸ Finset.mem_univ _)

theorem orderCycleSquareRootPhaseCount {m l : ℕ} [NeZero l] (p : octInvolutions m) :
    Nat.card (octOffsets l p) =
      if Odd l ∨ m=2*p.val.cycleType.card then l^p.val.cycleType.card else 0 := by
  classical
  by_cases yes : Odd l ∨ m=2*p.val.cycleType.card
  · have compat (j : Fin m) (fixed : p.val j=j) : Odd l := by
      exact yes.elim id (fun e => False.elim ((octSupportFullIff p).mpr e j fixed))
    rw [ite_eq_left yes,Nat.card_congr (octPhaseChoices p compat),Nat.card_eq_fintype_card,Fintype.card_fun,
      ZMod.card,← Nat.card_eq_fintype_card,octPairLeadCard]
  · have even : Even l := Nat.not_odd_iff_even.mp (fun h => yes (Or.inl h))
    have no : ¬∀ j, p.val j≠j := fun h => yes (Or.inr ((octSupportFullIff p).mp h))
    push Not at no
    obtain ⟨j,fixed⟩ := no
    let : IsEmpty (octOffsets l p) := ⟨fun d => octEvenOffsetImpossible even (d.val j)
      (by simpa only [fixed] using d.property j)⟩
    rw [ite_eq_right yes,Nat.card_eq_zero.mpr (Or.inl inferInstance)]

end OrderCycleTypeSquareRootPhaseCount

section OrderCycleTypeSquareRootSupportMatchings

open Equiv Equiv.Perm
open scoped BigOperators Nat

private abbrev octPairings (X : Type*) :=
  {p : Perm X // p^2=1 ∧ ∀ x, p x≠x}

private theorem octInvolutionRestricted {m : ℕ} (p : octInvolutions m) :
    (p.val.subtypePerm (fun j => @apply_mem_supportFinset _ _ _ p.val j) : Perm p.val.supportFinset)^2=1 := by
  apply Equiv.ext
  intro j
  apply Subtype.ext
  simpa only [pow_two,Equiv.Perm.mul_apply,Equiv.Perm.one_apply,Equiv.Perm.subtypePerm_apply] using
    octInvolutionAt p j.val

private noncomputable def octRestrictedPairing {m : ℕ} (p : octInvolutions m) : octPairings p.val.supportFinset :=
  ⟨p.val.subtypePerm (fun j => @apply_mem_supportFinset _ _ _ p.val j),
    octInvolutionRestricted p,
    fun j e => mem_supportFinset_iff.mp j.property (congrArg Subtype.val e)⟩

private theorem octExtendPairingSupport {m : ℕ} (s : Finset (Fin m)) (p : octPairings s) :
    (Equiv.Perm.ofSubtype p.val).supportFinset=s := by
  ext j
  rw [mem_supportFinset_iff]
  by_cases mem : j∈s
  · rw [iff_true_intro mem]
    apply iff_true_intro
    intro e
    apply p.property.2 ⟨j,mem⟩
    exact Subtype.ext ((Equiv.Perm.ofSubtype_apply_of_mem p.val mem).symm.trans e)
  · rw [iff_false_intro mem]
    exact iff_false_intro (not_not_intro (Equiv.Perm.ofSubtype_apply_of_not_mem p.val mem))

private def octExtendedInvolution {m : ℕ} (s : Finset (Fin m)) (p : octPairings s) :
    octInvolutions m :=
  ⟨Equiv.Perm.ofSubtype p.val,by rw [← map_pow,p.property.1,map_one]⟩

/-- Choose the moved brackets, then pair exactly the selected brackets. -/
private noncomputable def octMatchingsBySupport {m j : ℕ} :
    {p : octInvolutions m // p.val.cycleType.card=j} ≃
      Σ s : {s : Finset (Fin m) // s.card=2*j}, octPairings s.val := by
  let f (p : {p : octInvolutions m // p.val.cycleType.card=j}) :
      Σ s : {s : Finset (Fin m) // s.card=2*j}, octPairings s.val :=
    ⟨⟨p.val.val.supportFinset, (octInvolutionMovedCard p.val).trans (congrArg (2*·) p.property)⟩,
      octRestrictedPairing p.val⟩
  apply Equiv.ofBijective f
  constructor
  · intro p q eq
    have s : p.val.val.supportFinset=q.val.val.supportFinset :=
      congrArg (fun x => x.1.val) eq
    have h : p.val.val=q.val.val := by
      apply Equiv.ext
      intro i
      by_cases hp : i ∈ p.val.val.supportFinset
      · have restricted := (Sigma.mk.inj_iff.mp eq).2
        let restrict_coe (s : Finset (Fin m)) (u : octPairings s) (mem : i∈s) :=
          (u.val (⟨i,mem⟩ : s)).val
        change p.val.val i=q.val.val i
        have dependent :
            ∀ (s t : {s : Finset (Fin m) // s.card=2*j})
              (u : octPairings s.val) (v : octPairings t.val),
              HEq u v → s=t → ∀ (hs : i∈s.val) (ht : i∈t.val),
              restrict_coe s.val u hs = restrict_coe t.val v ht := by
          intro s t u v e st hs ht
          subst t
          obtain rfl : u=v := eq_of_heq e
          rfl
        have hh := dependent (f p).1 (f q).1 (f p).2 (f q).2 restricted (Subtype.ext s) hp
          (show i∈q.val.val.supportFinset from s ▸ hp)
        simpa only [restrict_coe,f,octRestrictedPairing,Equiv.Perm.subtypePerm_apply] using hh
      · exact (notMem_supportFinset_iff.mp hp).trans (notMem_supportFinset_iff.mp (fun h => hp (s.symm ▸ h))).symm
    exact Subtype.ext (Subtype.ext h)
  · rintro ⟨⟨s,size⟩,q⟩
    let p := octExtendedInvolution s q
    have supp : p.val.supportFinset=s := octExtendPairingSupport s q
    have count : p.val.cycleType.card=j := by
      have twice := octInvolutionMovedCard p
      rw [supp,size] at twice
      omega
    refine ⟨⟨p,count⟩,?_⟩
    have supportEq : (f ⟨p,count⟩).1 = ⟨s,size⟩ := Subtype.ext supp
    apply Sigma.ext supportEq
    change HEq (octRestrictedPairing p) q
    have aux (s t : Finset (Fin m)) (h : s=t) (u : octPairings s) (v : octPairings t)
        (eq : ∀ i (hs : i∈s) (ht : i∈t), (u.val ⟨i,hs⟩).val=(v.val ⟨i,ht⟩).val) : HEq u v := by
      subst t
      apply heq_of_eq
      apply Subtype.ext
      apply Equiv.ext
      intro i
      exact Subtype.ext (eq i i.property i.property)
    apply aux _ _ supp
    intro i hi ht
    change p.val i=(q.val ⟨i,ht⟩).val
    exact Equiv.Perm.ofSubtype_apply_of_mem q.val ht

private noncomputable def octRelabelPairings {X Y : Type*} (e : X ≃ Y) :
    octPairings X ≃ octPairings Y := by
  apply Equiv.subtypeEquiv e.permCongr
  intro p
  have sq : p^2=1 ↔ (e.permCongr p)^2=1 := by
    have one : e.permCongr (1 : Perm X)=1 := by
      change e.permCongr (Equiv.refl X)=Equiv.refl Y
      exact Equiv.permCongr_refl e
    simpa only [one] using orderCycleSquareRootRelabelIff e p (1 : Perm X)
  have f : (∀ x, p x≠x) ↔ ∀ y, e.permCongr p y≠y := by
    constructor
    · intro h y
      obtain ⟨x,rfl⟩ := e.surjective y
      exact fun he => h x (e.injective (by simpa only [Equiv.permCongr_apply,Equiv.symm_apply_apply] using he))
    · intro h x he
      apply h (e x)
      simp only [Equiv.permCongr_apply,Equiv.symm_apply_apply,he]
  exact and_congr sq f

private theorem octPairingCount (j : ℕ) :
    Nat.card (octPairings (Fin (2*j))) = octOddProduct j := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← orderCycleExercise03PairingFormula]
  apply Nat.card_congr (Equiv.subtypeEquivProp ?_)
  ext p
  constructor
  · rintro ⟨sq,fp⟩
    have full : p.supportFinset=Finset.univ := Finset.eq_univ_of_forall (fun i => mem_supportFinset_iff.mpr (fp i))
    have moved := octInvolutionMovedCard (⟨p,sq⟩ : octInvolutions (2*j))
    change p.supportFinset.card=2*p.cycleType.card at moved
    rw [full,Finset.card_univ,Fintype.card_fin] at moved
    have size : p.cycleType.card=j := by omega
    exact (cycleType_of_pow_prime_eq_one sq).trans (congrArg (Multiset.replicate · 2) size)
  · intro h
    have sq := pow_prime_eq_one_iff.mpr (fun k hk =>
      Multiset.eq_of_mem_replicate (h ▸ hk))
    have count : p.cycleType.card=j := by rw [h,Multiset.card_replicate]
    exact ⟨sq,(octSupportFullIff (⟨p,sq⟩ : octInvolutions (2*j))).mpr (by rw [count])⟩

theorem orderCycleSquareRootPairingProfileCount (m j : ℕ) :
    Nat.card {p : octInvolutions m // p.val.cycleType.card=j} =
      m.choose (2*j)*octOddProduct j := by
  classical
  let equiv (s : {s : Finset (Fin m) // s.card=2*j}) :
      octPairings s.val ≃ octPairings (Fin (2*j)) :=
    octRelabelPairings (Finset.equivFinOfCardEq s.property)
  rw [Nat.card_congr octMatchingsBySupport,
    Nat.card_congr (Equiv.sigmaEquivProdOfEquiv equiv),Nat.card_prod,
    octPairingCount,Nat.card_eq_fintype_card (α := {s : Finset (Fin m) // s.card=2*j}),
    Fintype.card_finset_len,Fintype.card_fin]

end OrderCycleTypeSquareRootSupportMatchings

end

section

section OrderCycleTypeSquareRootFormula

open Equiv Equiv.Perm
open scoped BigOperators Nat

/-- All pairs are required at even lengths. Odd lengths allow any number of pairs. -/
def orderCycleSquareRootLocalCount (l m : ℕ) : ℕ :=
  if Odd l then ∑ j ∈ Finset.range (m/2+1), m.choose (2*j)*octOddProduct j*l^j
  else if Even m then octOddProduct (m/2)*l^(m/2) else 0

theorem orderCycleSquareRootLocalWrittenFormula (l m : ℕ) :
    orderCycleSquareRootLocalCount l m =
      if Odd l then ∑ j ∈ Finset.range (m/2+1), m.choose (2*j)*((2*j)!/(2^j*j !))*l^j
      else if Even m then (m !/(2^(m/2)*(m/2)!))*l^(m/2) else 0 := by
  unfold orderCycleSquareRootLocalCount
  split_ifs with odd even
  · exact Finset.sum_congr rfl fun j _ => by rw [(orderCycleExercise03OddProductFormula j).2]
  · have hm : 2*(m/2)=m := by rcases even with ⟨j,h⟩; omega
    rw [← hm]
    simp only [Nat.mul_div_cancel_left _ (by decide : 0<2)]
    rw [(orderCycleExercise03OddProductFormula (m/2)).2]
  · rfl

private noncomputable def octRootLocalEquiv (l m : ℕ) :
    orderCycleRootLocal l m ≃ Σ p : octInvolutions m, octOffsets l p :=
  { toFun := fun ⟨⟨p,d⟩,h⟩ => ⟨⟨p,Equiv.ext (by
      intro j
      rw [pow_two,Equiv.Perm.mul_apply,Equiv.Perm.one_apply]
      exact (h j).1)⟩,⟨d,fun j => (h j).2⟩⟩
    invFun := fun ⟨p,d⟩ => ⟨(p.val,d.val),fun j => ⟨octInvolutionAt p j,d.property j⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

private def octPairCountIndex {m : ℕ} (p : octInvolutions m) : Fin (m/2+1) :=
  ⟨p.val.cycleType.card,by
    have le := p.val.supportFinset.card_le_univ
    rw [octInvolutionMovedCard p,Fintype.card_fin] at le
    omega⟩

private theorem octLocalCountByProfile (l m : ℕ) [NeZero l] :
    Nat.card (orderCycleRootLocal l m) =
      ∑ j : Fin (m/2+1), m.choose (2*j.val)*octOddProduct j.val*
        (if Odd l ∨ m=2*j.val then l^j.val else 0) := by
  classical
  let c (j : Fin (m/2+1)) := if Odd l ∨ m=2*j.val then l^j.val else 0
  have count : Nat.card (orderCycleRootLocal l m) =
      ∑ p : octInvolutions m, Nat.card (octOffsets l p) := by
    rw [Nat.card_congr (octRootLocalEquiv l m),Nat.card_eq_fintype_card,Fintype.card_sigma]
    simp only [Nat.card_eq_fintype_card]
  rw [count]
  have offsets (p : octInvolutions m) : Nat.card (octOffsets l p)=c (octPairCountIndex p) :=
    orderCycleSquareRootPhaseCount p
  simp only [offsets]
  have summing := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (octInvolutions m)))
    (t := (Finset.univ : Finset (Fin (m/2+1)))) (g := octPairCountIndex)
    (fun p _ => Finset.mem_univ (octPairCountIndex p)) (fun p => c (octPairCountIndex p))
  rw [← summing]
  apply Finset.sum_congr rfl
  intro j _
  let S := (Finset.univ : Finset (octInvolutions m)).filter (fun p => octPairCountIndex p=j)
  change ∑ p∈S, c (octPairCountIndex p) = m.choose (2*j.val)*octOddProduct j.val*c j
  have e : (∑ p∈S, c (octPairCountIndex p))=∑ _p∈S, c j :=
    Finset.sum_congr rfl fun p hp => congrArg c (Finset.mem_filter.mp hp).2
  rw [e,Finset.sum_const,smul_eq_mul]
  have h : S.card=Nat.card {p : octInvolutions m // p.val.cycleType.card=j.val} := by
    rw [Nat.card_eq_fintype_card]
    symm
    apply Fintype.card_of_subtype
    intro p
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨congrArg Fin.val,fun e => Fin.ext e⟩
  rw [h,orderCycleSquareRootPairingProfileCount]

theorem orderCycleSquareRootLocalCard (l m : ℕ) [NeZero l] :
    Nat.card (orderCycleRootLocal l m) = orderCycleSquareRootLocalCount l m := by
  classical
  rw [octLocalCountByProfile,orderCycleSquareRootLocalCount]
  by_cases odd : Odd l
  · rw [ite_eq_left odd,← Fin.sum_univ_eq_sum_range (fun j => m.choose (2*j)*octOddProduct j*l^j)]
    exact Finset.sum_congr rfl fun j _ => by rw [ite_eq_left (Or.inl odd)]
  · rw [ite_eq_right odd]
    simp only [odd,false_or]
    by_cases even : Even m
    · have eq : m=2*(m/2) := by rcases even with ⟨k,h⟩; omega
      let j : Fin (m/2+1) := ⟨m/2,Nat.lt_succ_self _⟩
      rw [ite_eq_left even,Finset.sum_eq_single j]
      · change m.choose (2*(m/2))*octOddProduct (m/2)*(if m=2*(m/2) then l^(m/2) else 0) = _
        rw [ite_eq_left eq,← eq,Nat.choose_self,one_mul]
      · intro a _ ne
        have no : m≠2*a.val := fun ha => ne (Fin.ext (by dsimp [j]; omega))
        simp [no]
      · simp
    · rw [ite_eq_right even]
      apply Finset.sum_eq_zero
      intro j _
      have no : m≠2*j.val := fun e => even ⟨j.val,by omega⟩
      simp [no]

theorem orderCycleSquareRootCountWithTemplate {n : ℕ} {m : Fin n → ℕ} {X : Type*} [Finite X]
    (F : orderCycleTemplateSlots m ≃ X) :
    Nat.card {p : Perm X // p^2=orderCycleTemplateRead F} =
      ∏ i : Fin n, orderCycleSquareRootLocalCount (i.val+1) (m i) := by
  classical
  let (i : Fin n) : Fintype (orderCycleRootLocal (i.val+1) (m i)) := by
    unfold orderCycleRootLocal
    infer_instance
  rw [Nat.card_congr (orderCycleSquareRootCoordinateChoices F), Nat.card_eq_fintype_card,
    Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Nat.card_eq_fintype_card,orderCycleSquareRootLocalCard]

end OrderCycleTypeSquareRootFormula

section OrderCycleTypeSquareRootArbitraryPermutation

open Equiv Equiv.Perm
open scoped BigOperators Nat

/-- Count every cycle of each positive length, including every individual fixed point. -/
def orderCycleFullMultiplicity {n : ℕ} (p : Perm (Fin n)) (i : Fin n) : ℕ :=
  p.partition.parts.count (i.val+1)

theorem orderCycleFullMultiplicityWeight {n : ℕ} (p : Perm (Fin n)) :
    ∑ i : Fin n, (i.val+1)*orderCycleFullMultiplicity p i=n := by
  let t := p.partition.parts
  let key (i : Fin n) := i.val+1
  let ns := Finset.univ.image key
  have within : t.toFinset⊆ns := by
    intro k hk
    have mem : k∈t := Multiset.mem_toFinset.mp hk
    have upper : k≤n := (Multiset.le_sum_of_mem mem).trans_eq
      (p.partition.parts_sum.trans (Fintype.card_fin n))
    have low := p.partition.parts_pos mem
    exact Finset.mem_image.mpr ⟨⟨k-1,by omega⟩,Finset.mem_univ _,
      by dsimp [key]; omega⟩
  have perValue : (∑ k∈t.toFinset, k*t.count k)=t.sum := by
    have h := congrArg (Multiset.sumAddMonoidHom (M := ℕ)) (Multiset.toFinset_sum_count_nsmul_eq t)
    rw [map_sum] at h
    simp only [map_nsmul,Multiset.coe_sumAddMonoidHom,Multiset.sum_singleton,nsmul_eq_mul,Nat.cast_id] at h
    simpa only [Nat.mul_comm] using h
  have across : (∑ k∈t.toFinset, k*t.count k)=∑ k∈ns, k*t.count k := by
    apply Finset.sum_subset within
    intro k _ hn
    rw [Multiset.count_eq_zero_of_notMem (fun h => hn (Multiset.mem_toFinset.mpr h)),mul_zero]
  have noRepeat : Set.InjOn key (Finset.univ : Finset (Fin n)) :=
    fun a _ b _ eq => Fin.ext (Nat.succ.inj eq)
  unfold ns at across
  rw [Finset.sum_image noRepeat,perValue] at across
  exact across.symm.trans (p.partition.parts_sum.trans (Fintype.card_fin n))

theorem orderCycleTemplateCountTypeOfPermutation {n : ℕ} (p : Perm (Fin n))
    (F : orderCycleTemplateSlots (orderCycleFullMultiplicity p) ≃ Fin n) :
    (orderCycleTemplateRead F).cycleType=p.cycleType := by
  apply Multiset.ext.mpr
  intro k
  by_cases h : 2≤k ∧ k≤n
  · let i : Fin n := ⟨k-1,by omega⟩
    have ki : i.val+1=k := by dsimp [i]; omega
    rw [← ki,orderCycleTemplateMultiplicity F i (by dsimp [i]; omega)]
    unfold orderCycleFullMultiplicity
    calc
      _ = (p.partition.parts.filter (fun k => 2≤k)).count (i.val+1) :=
        (Multiset.count_filter_of_pos (a := i.val+1) (by rw [ki]; exact h.1)).symm
      _ = _ := congrArg (Multiset.count (i.val+1)) filter_parts_partition_eq_cycleType
  · have absence (q : Perm (Fin n)) : k∉q.cycleType := by
      intro hk
      apply h
      exact ⟨two_le_of_mem_cycleType hk, (le_card_supportFinset_of_mem_cycleType hk).trans
        ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))⟩
    rw [Multiset.count_eq_zero_of_notMem (absence _),Multiset.count_eq_zero_of_notMem (absence _)]

theorem orderCycleTemplatePresentsEveryPermutation {n : ℕ} (p : Perm (Fin n)) :
    ∃ F : orderCycleTemplateSlots (orderCycleFullMultiplicity p) ≃ Fin n,
      orderCycleTemplateRead F=p := by
  let F₀ := octChooseFilling ((orderCycleFullMultiplicityWeight p).trans (Fintype.card_fin n).symm)
  obtain ⟨F,e⟩ := octReadSurjective F₀ ⟨p,(orderCycleTemplateCountTypeOfPermutation p F₀).symm⟩
  exact ⟨F,congrArg Subtype.val e⟩

theorem orderCycleExercise19SquareRootCount {n : ℕ} (p : Perm (Fin n)) :
    Nat.card {q : Perm (Fin n) // q^2=p} =
      ∏ i : Fin n, orderCycleSquareRootLocalCount (i.val+1) (orderCycleFullMultiplicity p i) := by
  obtain ⟨F,hF⟩ := orderCycleTemplatePresentsEveryPermutation p
  conv_lhs => rw [← hF]
  exact orderCycleSquareRootCountWithTemplate F

private theorem octSquareRootCountComputed {n : ℕ} (p : Perm (Fin n)) (m : Fin n → ℕ) (N : ℕ)
    (weight : ∑ i, (i.val+1)*m i=n)
    (shape : p.cycleType=orderCycleTemplateExpectedType m)
    (result : ∏ i, orderCycleSquareRootLocalCount (i.val+1) (m i)=N) :
    Nat.card {q : Perm (Fin n) // q^2=p}=N := by
  let F₀ := octChooseFilling (weight.trans (Fintype.card_fin n).symm)
  have readType := orderCycleTemplateExactReadType F₀ (Fintype.card_fin n)
  obtain ⟨F,e⟩ := octReadSurjective F₀ ⟨p,shape.trans readType.symm⟩
  have h : orderCycleTemplateRead F=p := congrArg Subtype.val e
  rw [← h,orderCycleSquareRootCountWithTemplate F,result]

theorem orderCycleExercise19Examples :
    Nat.card {q : Perm (Fin 4) // q^2=Equiv.swap 0 1 * Equiv.swap 2 3}=2 ∧
    Nat.card {q : Perm (Fin 8) // q^2=Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 4 5 * Equiv.swap 6 7}=12 ∧
    Nat.card {q : Perm (Fin 6) // q^2=octWord [0,1,2] * octWord [3,4,5]}=4 ∧
    Nat.card {q : Perm (Fin 6) // q^2=1}=76 := by
  refine ⟨?_,?_,?_,?_⟩
  · apply octSquareRootCountComputed _ ![0,2,0,0] _ (by decide)
    · have dj : (Equiv.swap (0 : Fin 4) 1).Disjoint (Equiv.swap 2 3) := octDisjoint (by decide)
      rw [dj.cycleType_mul,Equiv.Perm.isSwap_iff_cycleType.mp ⟨0,1,by decide,rfl⟩,
        Equiv.Perm.isSwap_iff_cycleType.mp ⟨2,3,by decide,rfl⟩]
      decide
    · decide +kernel
  · apply octSquareRootCountComputed _ ![0,4,0,0,0,0,0,0] _ (by decide)
    · have dj₁ : (Equiv.swap (0 : Fin 8) 1).Disjoint (Equiv.swap 2 3) := octDisjoint (by decide)
      have dj₂ : ((Equiv.swap (0 : Fin 8) 1)*Equiv.swap 2 3).Disjoint (Equiv.swap 4 5) :=
        octDisjoint (by decide)
      have dj₃ : ((Equiv.swap (0 : Fin 8) 1)*Equiv.swap 2 3*Equiv.swap 4 5).Disjoint (Equiv.swap 6 7) :=
        octDisjoint (by decide)
      rw [dj₃.cycleType_mul,dj₂.cycleType_mul,dj₁.cycleType_mul,
        Equiv.Perm.isSwap_iff_cycleType.mp ⟨0,1,by decide,rfl⟩,
        Equiv.Perm.isSwap_iff_cycleType.mp ⟨2,3,by decide,rfl⟩,
        Equiv.Perm.isSwap_iff_cycleType.mp ⟨4,5,by decide,rfl⟩,
        Equiv.Perm.isSwap_iff_cycleType.mp ⟨6,7,by decide,rfl⟩]
      decide
    · decide +kernel
  · apply octSquareRootCountComputed _ ![0,0,2,0,0,0] _ (by decide)
    · rw [octTypePair _ _ (by decide) (by decide) (by decide) (by decide) (octDisjoint (by decide))]
      decide
    · decide +kernel
  · apply octSquareRootCountComputed _ ![6,0,0,0,0,0] _ (by decide)
    · rw [cycleType_one]; decide
    · decide +kernel

theorem orderCycleExercise19TwoThreeCycleRootList :
    let p : Perm (Fin 6) := octWord [0,1,2]*octWord [3,4,5]
    (octWord [0,2,1]*octWord [3,5,4])^2=p ∧
    (octWord [0,3,1,4,2,5])^2=p ∧
    (octWord [0,4,1,5,2,3])^2=p ∧
    (octWord [0,5,1,3,2,4])^2=p := by decide

end OrderCycleTypeSquareRootArbitraryPermutation

end

section

section OrderCycleTypeFinalLinks

open Equiv Equiv.Perm

theorem orderCycleTypeSquareCriterion {X : Type*} [Fintype X] [DecidableEq X] (σ : Perm X) :
    (∃ τ : Perm X, τ ^ 2 = σ) ↔ ∀ ℓ : ℕ, Even ℓ → Even (σ.cycleType.count ℓ) :=
  ⟨fun ⟨τ,h⟩ ℓ even => h ▸ orderCycleTypeSquareNecessity τ ℓ even,
    orderCycleTypeSquareSufficiency σ⟩

theorem orderNamedThreeTranspositionsNeverSquare (n : ℕ) (large : 6 ≤ n) :
    ¬ ∃ τ : Perm (Fin n), τ ^ 2 = orderNamedExtendThreeTranspositions n large := by
  intro h
  have even := (orderCycleTypeSquareCriterion _).mp h 2 (by decide)
  rw [orderNamedExtendThreeTranspositionsOddCount] at even
  exact (by decide : ¬ Even (3 : ℕ)) even

theorem orderCycleTypeExercise15NoExponentOrderS4 (p : Perm (Fin 4)) :
    orderOf p ≠ Monoid.exponent (Perm (Fin 4)) := by
  have h := orderNamedSizeBoundSmallAndSix (4 : Fin 13) (by decide) (by decide) p
  rw [orderCycleTypeExercise15ExponentValues.1]
  omega

theorem orderCycleTypeExercise17OrdersInS4 :
    ∀ d : ℕ, (∃ p : Perm (Fin 4), orderOf p = d) ↔ d ∈ ({1,2,3,4} : Finset ℕ) := by
  intro d
  constructor
  · rintro ⟨p, rfl⟩
    exact orderNamedS4Orders p
  · intro hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact ⟨1, orderOf_one⟩
    · exact ⟨([0,1] : List (Fin 4)).formPerm, orderOf_eq_prime (by decide) (by decide)⟩
    · exact ⟨([0,1,2] : List (Fin 4)).formPerm, orderOf_eq_prime (by decide) (by decide)⟩
    · obtain ⟨p, _, hp⟩ := orderCycleTypePartListWitness 4 {4} (by decide) (by decide)
      exact ⟨p, hp.trans (by decide)⟩

private theorem orderCycleTypeGeneratorsAsFilter (n d : ℕ) :
    Nat.card (OrderCycleTypeGenerators (G := Perm (Fin n)) d) =
      (Finset.univ.filter fun p : Perm (Fin n) => orderOf p = d).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem orderCycleTypeExercise17Subgroups :
    Nat.card (OrderCycleTypeCyclicSubgroups (G := Perm (Fin 4)) 3) = 4 ∧
    Nat.card (OrderCycleTypeCyclicSubgroups (G := Perm (Fin 4)) 4) = 3 ∧
    Nat.card (OrderCycleTypeCyclicSubgroups (G := Perm (Fin 5)) 5) = 6 := by
  have h43 := orderNamedTotals4 (2 : Fin 4)
  have h44 := orderNamedTotals4 (3 : Fin 4)
  have h55 := orderNamedTotals5 (4 : Fin 6)
  change (Finset.univ.filter fun p : Perm (Fin 4) => orderOf p = 3).card = 8 at h43
  change (Finset.univ.filter fun p : Perm (Fin 4) => orderOf p = 4).card = 6 at h44
  change (Finset.univ.filter fun p : Perm (Fin 5) => orderOf p = 5).card = 24 at h55
  constructor
  · rw [orderCycleTypeExercise17CyclicSubgroupNumber 3 (by decide), orderCycleTypeGeneratorsAsFilter, h43]
    decide
  · constructor
    · rw [orderCycleTypeExercise17CyclicSubgroupNumber 4 (by decide), orderCycleTypeGeneratorsAsFilter, h44]
      decide
    · rw [orderCycleTypeExercise17CyclicSubgroupNumber 5 (by decide), orderCycleTypeGeneratorsAsFilter, h55]
      decide

theorem orderCycleTypeExercise20ExactDegrees (n : ℕ) (positive : 0 < n) :
    (∃ p : Perm (Fin n), n < orderOf p) ↔ n = 5 ∨ 7 ≤ n := by
  constructor
  · rintro ⟨p, h⟩
    by_contra! h'
    have hsmall : n ≤ 4 ∨ n = 6 := by omega
    let j : Fin 13 := ⟨n, by omega⟩
    exact (not_lt_of_ge (orderNamedSizeBoundSmallAndSix j positive hsmall p)) h
  · rintro (rfl | large)
    · exact ⟨orderNamedSigma, orderNamedSizeBoundFailsAtFive⟩
    · exact orderCycleTypeExercise20Large n large

end OrderCycleTypeFinalLinks

end

end Arche.Lessons.Permutations.OrderAndCycleType
