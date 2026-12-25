import Arche.Lessons.GroupProofs.FreeWords1.PeelConjugator
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

/-! Powers of an element of a free group, read off from its cyclic reduction. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeCentralisers1.Torsion

open FreeGroup FreeWords1.Shared FreeWords1.PeelConjugator

variable {X : Type*}

/-- The word `c ^ n`: `n` copies of `c` for `n ≥ 0`, and `|n|` copies of the formal inverse of `c`
for `n < 0`. -/
def wordPower (c : List (X × Bool)) (n : ℤ) : List (X × Bool) :=
  (List.replicate n.natAbs (if 0 ≤ n then c else invRev c)).flatten

theorem cyclic_invRev {c : List (X × Bool)} (h : IsCyclicallyReduced c) :
    IsCyclicallyReduced (invRev c) := by
  rw [cyclic_iff] at h ⊢
  have := isReduced_invRev h
  rwa [invRev_append] at this

theorem wordPower_cyclic {c : List (X × Bool)} (h : IsCyclicallyReduced c) (n : ℤ) :
    IsCyclicallyReduced (wordPower c n) := by
  unfold wordPower
  split
  · exact h.flatten_replicate _
  · exact (cyclic_invRev h).flatten_replicate _

/-- The formal inverse of `n` copies of `c` is `n` copies of the formal inverse of `c`. -/
theorem invRev_copies (c : List (X × Bool)) (n : ℕ) :
    invRev (List.replicate n c).flatten = (List.replicate n (invRev c)).flatten := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ', List.flatten_append, invRev_append, ih]
                 simp [List.replicate_succ]

/-- The word `c ^ n` represents the power `c ^ n` of the free group. -/
theorem mk_wordPower (c : List (X × Bool)) (n : ℤ) :
    FreeGroup.mk (wordPower c n) = FreeGroup.mk c ^ n := by
  unfold wordPower
  split
  · next h =>
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simp
  · next h =>
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -m := ⟨n.natAbs, by omega⟩
    rw [← invRev_copies, ← inv_mk, ← pow_mk]
    simp

theorem length_wordPower (c : List (X × Bool)) (n : ℤ) :
    (wordPower c n).length = n.natAbs * c.length := by
  unfold wordPower
  split <;> simp

/-- For `n ≥ 1` nothing cancels in `u c ⋯ c u⁻¹`: the junctions are those of `u c u⁻¹` and of
`c c`. -/
theorem toWord_pow_nat [DecidableEq X] {g : FreeGroup X} {u c : List (X × Bool)}
    (h : g.toWord = u ++ c ++ invRev u) (cyc : IsCyclicallyReduced c) {n : ℕ} (hn : n ≠ 0) :
    (g ^ n).toWord = u ++ (List.replicate n c).flatten ++ invRev u := by
  have red : IsReduced (u ++ (List.replicate n c).flatten ++ invRev u) :=
    IsReduced.append_flatten_replicate_append cyc (h ▸ isReduced_toWord) hn
  have eg : g = FreeGroup.mk u * FreeGroup.mk c * (FreeGroup.mk u)⁻¹ := by
    rw [inv_mk, mul_mk, mul_mk, ← h, mk_toWord]
  have e : g ^ n = FreeGroup.mk (u ++ (List.replicate n c).flatten ++ invRev u) := by
    rw [eg, conj_pow, pow_mk, inv_mk, mul_mk, mul_mk]
  rw [e, toWord_mk, red.reduce_eq]

/-- `g ^ n = u c ^ n u⁻¹` as words, for every integer `n ≠ 0`. -/
theorem toWord_zpow [DecidableEq X] {g : FreeGroup X} {u c : List (X × Bool)}
    (h : g.toWord = u ++ c ++ invRev u) (cyc : IsCyclicallyReduced c) {n : ℤ} (hn : n ≠ 0) :
    (g ^ n).toWord = u ++ wordPower c n ++ invRev u := by
  unfold wordPower
  split
  · next hp =>
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hp
    rw [zpow_natCast, toWord_pow_nat h cyc (by omega)]
    simp
  · next hp =>
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -m := ⟨n.natAbs, by omega⟩
    rw [zpow_neg, zpow_natCast, toWord_inv, toWord_pow_nat h cyc (by omega)]
    simp [invRev_append, invRev_copies]

/-- The pair `(u, c)` with `c` cyclically reduced and `g = u c u⁻¹` as words is unique. -/
theorem decomposition_unique [DecidableEq X] (g : FreeGroup X) :
    ∃! p : List (X × Bool) × List (X × Bool),
      IsCyclicallyReduced p.2 ∧ g.toWord = p.1 ++ p.2 ++ invRev p.1 := by
  obtain ⟨u, hu⟩ := decomposition g
  refine ⟨(u, cyclicReduction g), ⟨cyclicReduction_cyclic g, hu⟩, ?_⟩
  rintro ⟨u', c'⟩ ⟨hc, h⟩
  obtain rfl := cyclicReduction_unique hc h
  have e := hu.symm.trans h
  have len := congrArg List.length e
  simp only [List.length_append, invRev_length] at len
  rw [List.append_assoc, List.append_assoc] at e
  exact Prod.ext (List.append_inj e (by dsimp only at len ⊢; omega)).1.symm rfl

/-- The powers of `g = u c u⁻¹` as words, their cyclic reductions and their lengths. -/
theorem power_words [DecidableEq X] (g : FreeGroup X) (u c : List (X × Bool))
    (cyc : IsCyclicallyReduced c) (h : g.toWord = u ++ c ++ invRev u) (ne : g ≠ 1) :
    c ≠ [] ∧ ∀ n : ℤ, n ≠ 0 →
      (g ^ n).toWord = u ++ wordPower c n ++ invRev u ∧
      FreeGroup.mk (wordPower c n) = FreeGroup.mk c ^ n ∧
      IsCyclicallyReduced (wordPower c n) ∧
      wordPower c n = cyclicReduction (g ^ n) ∧
      (g ^ n).norm = 2 * u.length + n.natAbs * c.length ∧
      n.natAbs ≤ (g ^ n).norm ∧ g ^ n ≠ 1 := by
  have hc : c ≠ [] := by
    rintro rfl
    apply ne
    rw [← mk_toWord (x := g), h, List.append_nil, ← mul_mk, ← inv_mk, mul_inv_cancel]
  refine ⟨hc, fun n hn => ?_⟩
  have w := toWord_zpow h cyc hn
  have len : (g ^ n).norm = 2 * u.length + n.natAbs * c.length := by
    rw [FreeGroup.norm, w]
    simp only [List.length_append, invRev_length, length_wordPower]
    ring
  have le : n.natAbs ≤ (g ^ n).norm := by
    have := Nat.le_mul_of_pos_right n.natAbs (List.length_pos_iff.mpr hc)
    omega
  refine ⟨w, mk_wordPower c n, wordPower_cyclic cyc n,
    cyclicReduction_unique (wordPower_cyclic cyc n) w, len, le, fun one => ?_⟩
  rw [one, FreeGroup.norm_one] at le
  omega

/-- `grp.free.free-groups-torsion-free.proof-powers-of-a-cyclically-reduced-word`. Every `g` in
`F` is `u c u⁻¹` as words with `c` cyclically reduced, in one way. If `g ≠ e` then `c` is not empty,
and for every integer `n ≠ 0`: `g ^ n` is the word `u c ^ n u⁻¹`, where the word `c ^ n` represents
the power of `c`, is cyclically reduced and is the cyclic reduction of `g ^ n`;
`ℓ(g ^ n) = 2 ℓ(u) + |n| ℓ(c) ≥ |n|`; and `g ^ n ≠ e`. So no element other than `e` of a group that
is free on some set has finite order. -/
theorem powers :
    (∀ (X : Type*) [DecidableEq X] (g : FreeGroup X),
      (∃! p : List (X × Bool) × List (X × Bool),
        IsCyclicallyReduced p.2 ∧ g.toWord = p.1 ++ p.2 ++ invRev p.1) ∧
      ∀ u c : List (X × Bool), IsCyclicallyReduced c → g.toWord = u ++ c ++ invRev u → g ≠ 1 →
        c ≠ [] ∧ ∀ n : ℤ, n ≠ 0 →
          (g ^ n).toWord = u ++ wordPower c n ++ invRev u ∧
          FreeGroup.mk (wordPower c n) = FreeGroup.mk c ^ n ∧
          IsCyclicallyReduced (wordPower c n) ∧
          wordPower c n = cyclicReduction (g ^ n) ∧
          (g ^ n).norm = 2 * u.length + n.natAbs * c.length ∧
          n.natAbs ≤ (g ^ n).norm ∧ g ^ n ≠ 1) ∧
    ∀ (Y G : Type*) [Group G] (_ : FreeGroupBasis Y G) (g : G), g ≠ 1 → ¬ IsOfFinOrder g := by
  refine ⟨fun X _ g => ⟨decomposition_unique g, power_words g⟩, fun Y G _ b g hg fin => ?_⟩
  classical
  obtain ⟨n, pos, hn⟩ := isOfFinOrder_iff_pow_eq_one.mp fin
  have ne : b.repr g ≠ 1 := fun h => hg (b.repr.injective (h.trans (_root_.map_one b.repr).symm))
  obtain ⟨u, hu⟩ := decomposition (b.repr g)
  refine ((power_words (b.repr g) u _ (cyclicReduction_cyclic _) hu ne).2 n (by omega)).2.2.2.2.2.2 ?_
  rw [zpow_natCast, ← map_pow, hn, _root_.map_one]

/-- A proper power of an element other than `e` is longer than the element. -/
theorem norm_lt [DecidableEq X] {h : FreeGroup X} (ne : h ≠ 1) {k : ℕ} (hk : 2 ≤ k) :
    h.norm < (h ^ k).norm := by
  obtain ⟨u, hu⟩ := decomposition h
  obtain ⟨hc, key⟩ := power_words h u _ (cyclicReduction_cyclic h) hu ne
  have a := (key 1 one_ne_zero).2.2.2.2.1
  have b := (key k (by omega)).2.2.2.2.1
  rw [zpow_one] at a
  rw [zpow_natCast] at b
  rw [a, b]
  have := List.length_pos_iff.mpr hc
  simp only [Int.natAbs_one, Int.natAbs_natCast]
  have : (cyclicReduction h).length * 2 ≤ (cyclicReduction h).length * k := Nat.mul_le_mul_left _ hk
  rw [Nat.mul_comm k]
  omega

end Arche.Lessons.GroupProofs.FreeCentralisers1.Torsion
