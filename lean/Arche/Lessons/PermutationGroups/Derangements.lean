import Arche.Lessons.PermutationGroups.Defs
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.SubMulAction.OfStabilizer

/-!
# The number of elements without fixed points (`grp.permutation-groups.derangements`)
-/
noncomputable section
namespace Arche.Lessons.PermutationGroups.Derangements
open MulAction Defs
open scoped Classical
attribute [local instance 2000] Fintype.ofFinite

variable (G X : Type*) [Group G] [MulAction G X]

/-- The number `a(g)` of fixed points of `g`. -/
def fix (g : G) : ℕ := Nat.card (fixedBy X g)

/-- The number `δ` of elements that fix no point. -/
def delta : ℕ := Nat.card {g : G // ∀ x : X, g • x ≠ x}

variable {G X} in
lemma fix_eq_zero [Finite X] (g : G) : fix G X g = 0 ↔ ∀ x : X, g • x ≠ x := by
  rw [fix, Finite.card_eq_zero_iff, isEmpty_subtype]; rfl

variable {G X} in
lemma fix_le [Finite X] (g : G) : fix G X g ≤ Nat.card X :=
  Finite.card_subtype_le _

variable [Finite G] [Finite X] [IsPretransitive G X]

omit [IsPretransitive G X] in
/-- The orbit counting theorem, for any finite action. -/
lemma count (Y : Type*) [MulAction G Y] [Finite Y] :
    ∑ g : G, (Nat.card (fixedBy Y g) : ℤ) = Nat.card (orbitRel.Quotient G Y) * Nat.card G := by
  have := sum_card_fixedBy_eq_card_orbits_mul_card_group G Y
  simp only [Nat.card_eq_fintype_card]
  exact_mod_cast this

/-- Step 1, first sum: there is one orbit on `X`. -/
lemma sum_fix [Nonempty X] : ∑ g : G, (fix G X g : ℤ) = Nat.card G := by
  have one : Nat.card (orbitRel.Quotient G X) = 1 := by
    have := (pretransitive_iff_subsingleton_quotient G X).mp inferInstance
    have : Nonempty (orbitRel.Quotient G X) := ⟨Quotient.mk'' (Classical.arbitrary X)⟩
    exact Nat.card_unique
  have := count G X
  rw [one, Nat.cast_one, one_mul] at this
  exact this

omit [IsPretransitive G X] in
/-- Step 1, second sum: there are `r` orbits on `X × X`, and `g` fixes `a(g)²` pairs. -/
lemma sum_sq : ∑ g : G, (fix G X g : ℤ) ^ 2 = rank G X * Nat.card G := by
  rw [rank, ← count G (X × X)]
  refine Finset.sum_congr rfl fun g _ => ?_
  have : Nat.card (fixedBy (X × X) g) = fix G X g * fix G X g := by
    rw [fix, ← Nat.card_prod]
    exact Nat.card_congr
      { toFun := fun p => (⟨p.1.1, congrArg Prod.fst p.2⟩, ⟨p.1.2, congrArg Prod.snd p.2⟩)
        invFun := fun p => ⟨(p.1.1, p.2.1), Prod.ext p.1.2 p.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [this]; push_cast; ring

/-- Step 2. The sum of `(a-1)(a-n)` over the group is `(r-1)|G|`. -/
lemma sum_poly [Nonempty X] : ∑ g : G, ((fix G X g : ℤ) - 1) * (fix G X g - Nat.card X) =
    (rank G X - 1) * Nat.card G := by
  have e (g : G) : ((fix G X g : ℤ) - 1) * (fix G X g - Nat.card X) =
      (fix G X g : ℤ) ^ 2 - (Nat.card X + 1) * fix G X g + Nat.card X := by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_fix, sum_sq,
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  ring

omit [IsPretransitive G X] in
/-- The elements without fixed points contribute `n δ`. -/
lemma split : ∑ g : G, ((fix G X g : ℤ) - 1) * (fix G X g - Nat.card X) = Nat.card X * delta G X +
    ∑ g : G with fix G X g ≠ 0, ((fix G X g : ℤ) - 1) * (fix G X g - Nat.card X) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun g : G => fix G X g = 0)]
  congr 1
  rw [Finset.sum_congr rfl (g := fun _ => (Nat.card X : ℤ)) (fun g hg => by
    rw [(Finset.mem_filter.mp hg).2]; push_cast; ring)]
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  rw [delta, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [fix_eq_zero]

omit [Finite G] [IsPretransitive G X] in
/-- The other elements contribute at most `0`. -/
lemma nonpos (g : G) (h : fix G X g ≠ 0) :
    ((fix G X g : ℤ) - 1) * (fix G X g - Nat.card X) ≤ 0 := by
  have h1 : (1 : ℤ) ≤ fix G X g := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  have h2 : (fix G X g : ℤ) ≤ Nat.card X := by exact_mod_cast fix_le g
  exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

/-- Step 2, the inequality of part (a), without a division. -/
lemma stepA [Nonempty X] : ((rank G X : ℤ) - 1) * Nat.card G ≤ Nat.card X * delta G X := by
  rw [← sum_poly, split]
  have := Finset.sum_nonpos (s := Finset.univ.filter fun g : G => fix G X g ≠ 0)
    (fun g hg => nonpos G X g (Finset.mem_filter.mp hg).2)
  linarith

/-- Step 2, the case of equality. -/
lemma stepB [Nonempty X] : ((rank G X : ℤ) - 1) * Nat.card G = Nat.card X * delta G X ↔
    ∀ g : G, fix G X g = 0 ∨ fix G X g = 1 ∨ fix G X g = Nat.card X := by
  rw [← sum_poly, split, add_eq_left, Finset.sum_eq_zero_iff_of_nonpos
    (fun g hg => nonpos G X g (Finset.mem_filter.mp hg).2)]
  refine forall_congr' fun g => ?_
  rw [Finset.mem_filter, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  norm_cast
  simp only [Finset.mem_univ, true_and]
  tauto

section Stabiliser
variable (x : X)

/-- The orbits of `G_x` on `X \ {x}`. -/
abbrev Orbits := orbitRel.Quotient (stabilizer G x) (SubMulAction.ofStabilizer G x)

omit [Finite G] in
/-- There are `r - 1` orbits of `G_x` on `X \ {x}`: the orbit of `y` belongs to the orbital of
`(x, y)`, and only the trivial orbital is left. -/
lemma rank_eq : rank G X = Nat.card (Orbits G X x) + 1 := by
  rw [← Finite.card_option, rank]
  let F : Option (Orbits G X x) → orbitRel.Quotient G (X × X) := fun o =>
    o.elim (Quotient.mk'' (x, x)) (Quotient.lift (fun y => Quotient.mk'' (x, y.1)) (by
      rintro a b ⟨g, hg⟩
      refine Quotient.sound' ⟨g.1, ?_⟩
      exact Prod.ext g.2 (congrArg Subtype.val hg)))
  refine (Nat.card_congr (Equiv.ofBijective F ⟨?_, ?_⟩)).symm
  · rintro (_ | a) (_ | b) h
    · rfl
    · induction b using Quotient.inductionOn with | h b =>
      obtain ⟨g, hg⟩ := Quotient.exact' h
      exact absurd ((MulAction.injective g ((congrArg Prod.snd hg).trans
        (congrArg Prod.fst hg).symm))) b.2
    · induction a using Quotient.inductionOn with | h a =>
      obtain ⟨g, hg⟩ := Quotient.exact' h
      have h1 : g • x = x := congrArg Prod.fst hg
      have h2 : g • x = a.1 := congrArg Prod.snd hg
      exact absurd (h2.symm.trans h1) a.2
    · induction a using Quotient.inductionOn with | h a =>
      induction b using Quotient.inductionOn with | h b =>
      obtain ⟨g, hg⟩ := Quotient.exact' h
      exact congrArg some (Quotient.sound'
        ⟨⟨g, congrArg Prod.fst hg⟩, Subtype.ext (congrArg Prod.snd hg)⟩)
  · intro q
    induction q using Quotient.inductionOn with | h p =>
    obtain ⟨g, hg⟩ := exists_smul_eq G p.1 x
    by_cases h : g • p.2 = x
    · exact ⟨none, Quotient.sound' ⟨g, Prod.ext hg h⟩⟩
    · exact ⟨some (Quotient.mk'' ⟨g • p.2, h⟩), Quotient.sound' ⟨g, Prod.ext hg rfl⟩⟩

omit [Finite G] [IsPretransitive G X] in
/-- `X \ {x}` is the union of these orbits. -/
lemma card_union : Nat.card X = ∑ ω : Orbits G X x, Nat.card ω.orbit + 1 := by
  rw [← SubMulAction.nat_card_ofStabilizer_add_one_eq G x,
    Nat.card_congr (selfEquivSigmaOrbits' (stabilizer G x) (SubMulAction.ofStabilizer G x)),
    Nat.card_sigma]

omit [Finite X] [IsPretransitive G X] in
/-- An orbit of `G_x` has at most `|G_x|` elements. -/
lemma orbit_le (ω : Orbits G X x) : Nat.card ω.orbit ≤ Nat.card (stabilizer G x) := by
  induction ω using Quotient.inductionOn with | h y =>
  exact Nat.card_le_card_of_surjective (fun g : stabilizer G x =>
    (⟨g • y, mem_orbit y g⟩ : orbit (stabilizer G x) y)) (fun ⟨_, g, hg⟩ => ⟨g, Subtype.ext hg⟩)

/-- Step 3. `n - 1 ≤ (r-1)|G_x|`. -/
lemma le_mul : Nat.card X ≤ (rank G X - 1) * Nat.card (stabilizer G x) + 1 := by
  rw [rank_eq G X x, card_union G X x, Nat.add_sub_cancel]
  refine Nat.add_le_add_right ((Finset.sum_le_card_nsmul _ _ _ fun ω _ => orbit_le G X x ω).trans ?_) 1
  rw [Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card (α := Orbits G X x)]

/-- Equality holds exactly if all orbits have `|G_x|` elements. -/
lemma eq_mul_iff : Nat.card X = (rank G X - 1) * Nat.card (stabilizer G x) + 1 ↔
    ∀ ω : Orbits G X x, Nat.card ω.orbit = Nat.card (stabilizer G x) := by
  have e : (rank G X - 1) * Nat.card (stabilizer G x) =
      ∑ _ω : Orbits G X x, Nat.card (stabilizer G x) := by
    rw [rank_eq G X x, Nat.add_sub_cancel, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Nat.card_eq_fintype_card (α := Orbits G X x)]
  rw [e, card_union G X x, add_left_inj,
    Finset.sum_eq_sum_iff_of_le fun ω _ => orbit_le G X x ω]
  simp

omit [Finite X] [IsPretransitive G X] in
/-- An orbit has `|G_x|` elements exactly if only `1` in `G_x` fixes its point. -/
lemma orbit_eq_iff_free (y : SubMulAction.ofStabilizer G x) :
    Nat.card (orbit (stabilizer G x) y) = Nat.card (stabilizer G x) ↔
      ∀ g : G, g • x = x → g • y.1 = y.1 → g = 1 := by
  have h := Nat.card_congr (orbitProdStabilizerEquivGroup (stabilizer G x) y)
  rw [Nat.card_prod] at h
  have pos : 0 < Nat.card (stabilizer G x) := Nat.card_pos
  constructor
  · intro e g h1 h2
    rw [e] at h
    have one := Nat.eq_of_mul_eq_mul_left pos (h.trans (mul_one _).symm)
    have := (Nat.card_eq_one_iff_unique.mp one).1
    exact congrArg (fun k : stabilizer (stabilizer G x) y => (k.1 : G)) (Subsingleton.elim
      ⟨⟨g, h1⟩, Subtype.ext h2⟩ 1)
  · intro free
    have : Subsingleton (stabilizer (stabilizer G x) y) := ⟨fun a b => by
      have one (c : stabilizer (stabilizer G x) y) : (c.1 : G) = 1 :=
        free _ c.1.2 (congrArg Subtype.val c.2)
      exact Subtype.ext (Subtype.ext ((one a).trans (one b).symm))⟩
    rwa [Nat.card_unique (α := stabilizer (stabilizer G x) y), mul_one] at h
end Stabiliser

/-- The condition of part (c): only `1` fixes two different points. -/
def TwoPoints : Prop := ∀ (g : G) (x y : X), x ≠ y → g • x = x → g • y = y → g = 1

omit [Finite X] [IsPretransitive G X] in
/-- For `TwoPoints` all orbits of `G_x` on `X \ {x}` have `|G_x|` elements. -/
lemma orbits_full (h : TwoPoints G X) (x : X) (ω : Orbits G X x) :
    Nat.card ω.orbit = Nat.card (stabilizer G x) := by
  induction ω using Quotient.inductionOn with | h y =>
  exact (orbit_eq_iff_free G X x y).mpr fun g h1 h2 => h g x y.1 (Ne.symm y.2) h1 h2

/-- `grp.permutation-groups.derangements.proof`. Parts (a), (b) and (c). -/
theorem main (hn : 2 ≤ Nat.card X) :
    (((rank G X : ℚ) - 1) * Nat.card G / Nat.card X ≤ delta G X ∧
      (Nat.card G : ℚ) / Nat.card X ≤ ((rank G X : ℚ) - 1) * Nat.card G / Nat.card X) ∧
    ((delta G X : ℚ) = ((rank G X : ℚ) - 1) * Nat.card G / Nat.card X ↔
      ∀ g : G, fix G X g = 0 ∨ fix G X g = 1 ∨ fix G X g = Nat.card X) ∧
    (Nat.card X - 1 ≤ delta G X ∧ (delta G X = Nat.card X - 1 ↔ TwoPoints G X)) := by
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have n0 : (0 : ℚ) < Nat.card X := by exact_mod_cast (by omega : 0 < Nat.card X)
  have a := stepA G X
  have b := stepB G X
  have aQ : ((rank G X : ℚ) - 1) * Nat.card G ≤ Nat.card X * delta G X := by exact_mod_cast a
  -- `r ≥ 2`, as `X \ {x}` is not empty
  have r2 : 2 ≤ rank G X := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    rw [rank_eq G X x]
    have : Nonempty (Orbits G X x) := ⟨Quotient.mk'' ⟨y, hxy.symm⟩⟩
    have : 0 < Nat.card (Orbits G X x) := Nat.card_pos
    omega
  have r2Q : (2 : ℚ) ≤ rank G X := by exact_mod_cast r2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [div_le_iff₀ n0]; linarith
  · refine div_le_div_of_nonneg_right ?_ n0.le
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)
  · rw [← b, eq_div_iff n0.ne', eq_comm, mul_comm (delta G X : ℚ)]
    exact_mod_cast Iff.rfl
  -- part (c), with `|G| = n |G_x|`
  have order (x : X) : Nat.card X * Nat.card (stabilizer G x) = Nat.card G := by
    rw [← index_stabilizer_of_transitive G x, mul_comm]
    exact Subgroup.card_mul_index _
  have cast : ((rank G X : ℤ) - 1) = ((rank G X - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega)]; rfl
  have key (x : X) : (rank G X - 1) * Nat.card (stabilizer G x) ≤ delta G X := by
    rw [cast, ← order x] at a
    have a' : (rank G X - 1) * (Nat.card X * Nat.card (stabilizer G x)) ≤
      Nat.card X * delta G X := by exact_mod_cast a
    refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < Nat.card X)
    calc _ = _ := by ring
      _ ≤ _ := a'
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · have := le_mul G X x₀
    have := key x₀
    omega
  · -- equality: every orbit of every `G_x` is as large as possible
    intro g x y hxy h1 h2
    have := le_mul G X x
    have := key x
    have full := (eq_mul_iff G X x).mp (by omega) (Quotient.mk'' ⟨y, hxy.symm⟩)
    exact (orbit_eq_iff_free G X x ⟨y, hxy.symm⟩).mp full g h1 h2
  · -- conversely, every element fixes `0`, `1` or `n` points
    have vals (g : G) : fix G X g = 0 ∨ fix G X g = 1 ∨ fix G X g = Nat.card X := by
      by_cases g1 : g = 1
      · right; right
        subst g1
        exact Nat.card_congr (Equiv.subtypeUnivEquiv fun y => one_smul G y)
      · have : Subsingleton (fixedBy X g) := ⟨fun y z => by
          by_contra hyz
          exact g1 (h g y z (fun e => hyz (Subtype.ext e)) y.2 z.2)⟩
        have : fix G X g ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr this
        omega
    have eq := b.mpr vals
    rw [cast, ← order x₀] at eq
    have eq' : (rank G X - 1) * (Nat.card X * Nat.card (stabilizer G x₀)) =
      Nat.card X * delta G X := by exact_mod_cast eq
    have eq'' : (rank G X - 1) * Nat.card (stabilizer G x₀) = delta G X := by
      refine Nat.eq_of_mul_eq_mul_left (by omega : 0 < Nat.card X) ?_
      rw [← eq']; ring
    have := (eq_mul_iff G X x₀).mpr (orbits_full G X h x₀)
    omega
end Arche.Lessons.PermutationGroups.Derangements
