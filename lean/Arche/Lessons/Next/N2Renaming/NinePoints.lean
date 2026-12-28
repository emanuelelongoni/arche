import Arche.Lessons.Permutations.AlternatingSimple
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import Mathlib.Tactic

/-!
# A third of the group of even permutations of nine points

Certificate for `grp.renaming.false-class-sums.witness`: a union of classes of `A_9` that contains
the identity, has `|A_9| / 3` elements and is not a subgroup.
-/

open Equiv Equiv.Perm

namespace Arche.Lessons.Next.N2Renaming.NinePoints

/-- The group `A_9`. -/
abbrev A := alternatingGroup (Fin 9)

/-- The refuted claim: a union `U` of conjugacy classes of `A_n` with `e ∈ U` whose size divides
`|A_n|` is `{e}` or `A_n`. -/
def Claim : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ U : Set (alternatingGroup (Fin n)),
    (∃ T : Set (ConjClasses (alternatingGroup (Fin n))), U = ⋃ c ∈ T, c.carrier) → 1 ∈ U →
      U.ncard ∣ Nat.card (alternatingGroup (Fin n)) → U = {1} ∨ U = Set.univ

/-- The elements of `A_9` with given cycle lengths. The lengths `1` are not listed. -/
def shape (m : Multiset ℕ) : Set A := {x | x.val.cycleType = m}

/-- The shapes of Step 1 other than `5,3,1`. -/
def whole : Finset (Multiset ℕ) := {{2, 2}, {2, 2, 2, 2}, {3, 3, 3}, {4, 2}, {4, 4}, {7}}

/-- Step 1: the number of elements of a shape. -/
theorem ncard_shape (m : Multiset ℕ) (k : ℕ)
    (h : (m.sum ≤ 9 ∧ ∀ a ∈ m, 2 ≤ a) ∧ Even (m.sum + Multiset.card m))
    (hk : Nat.factorial 9 / ((9 - m.sum).factorial *
      (m.prod * ∏ n ∈ m.toFinset, (m.count n).factorial)) = k) : (shape m).ncard = k := by
  have c := AlternatingGroup.card_of_cycleType (Fin 9) m
  rw [Fintype.card_fin, ite_eq_left h, hk] at c
  rw [← c, ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [shape]

/-- Every shape is closed under conjugation. -/
theorem shape_of_isConj {x y : A} (h : IsConj x y) : y.val.cycleType = x.val.cycleType := by
  obtain ⟨g, rfl⟩ := isConj_iff.1 h
  exact cycleType_conj

/-- Step 1: if the lengths of `x` are not odd and different, an odd permutation commutes with `x`,
and the shape of `x` is one class of `A_9`. -/
theorem one_class {x : A}
    (h : ¬ Subgroup.centralizer {x.val} ≤ alternatingGroup (Fin 9)) :
    (ConjClasses.mk x).carrier = shape x.val.cycleType := by
  ext y
  rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
  refine ⟨fun c => shape_of_isConj c.symm, fun c => ?_⟩
  obtain ⟨g, hg⟩ := isConj_iff.1 (isConj_iff_cycleType_eq.2 (Eq.symm c))
  obtain ⟨z, hz, odd⟩ := not_le_iff_exists_mem_notMem.1 h
  have com : z * x.val * z⁻¹ = x.val := by
    rw [Subgroup.mem_centralizer_singleton_iff.1 hz, mul_inv_cancel_right]
  refine IsConj.symm (isConj_iff.2 ?_)
  rcases Int.units_eq_one_or (sign g) with s | s
  · exact ⟨⟨g, mem_alternatingGroup.2 s⟩, Subtype.ext hg⟩
  · have t : sign z = -1 := (Int.units_eq_one_or _).resolve_left odd
    refine ⟨⟨g * z, mem_alternatingGroup.2 (by rw [map_mul, s, t]; rfl)⟩, Subtype.ext ?_⟩
    change g * z * x.val * (g * z)⁻¹ = y.val
    rw [← hg]
    conv_rhs => rw [← com]
    group

/-- Step 1: if all permutations that commute with `x` are even, the class of `x` in `A_9` has half
the size of its class in `S_9`; the other half is the class of `sxs⁻¹` for an odd `s`. -/
theorem two_classes {x : A}
    (h : Subgroup.centralizer {x.val} ≤ alternatingGroup (Fin 9)) :
    ∃ y : A, (ConjClasses.mk x).carrier ∪ (ConjClasses.mk y).carrier = shape x.val.cycleType ∧
      Disjoint (ConjClasses.mk x).carrier (ConjClasses.mk y).carrier ∧
      (ConjClasses.mk x).carrier.ncard = (ConjClasses.mk y).carrier.ncard := by
  let s : Perm (Fin 9) := swap 0 1
  have ss : sign s = -1 := sign_swap (by decide)
  -- conjugation by `s` maps `A_9` to itself
  let φ : A ≃* A := MulAut.conjNormal s
  have val (a : A) : (φ a).val = s * a.val * s⁻¹ := MulAut.conjNormal_apply s a
  have mem (a b : A) : b ∈ (ConjClasses.mk a).carrier ↔ ∃ g : A, g * a * g⁻¹ = b := by
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm,
      isConj_iff]
  refine ⟨φ x, ?_, ?_, ?_⟩
  · ext y
    constructor
    · rintro (c | c)
      · obtain ⟨g, rfl⟩ := (mem _ _).1 c
        exact cycleType_conj
      · obtain ⟨g, rfl⟩ := (mem _ _).1 c
        change (g.val * (φ x).val * g.val⁻¹).cycleType = _
        rw [cycleType_conj, val, cycleType_conj]
    · intro c
      obtain ⟨g, hg⟩ := isConj_iff.1 (isConj_iff_cycleType_eq.2 (Eq.symm c))
      rcases Int.units_eq_one_or (sign g) with e | e
      · exact Or.inl ((mem _ _).2 ⟨⟨g, mem_alternatingGroup.2 e⟩, Subtype.ext hg⟩)
      · refine Or.inr ((mem _ _).2 ⟨⟨g * s⁻¹, mem_alternatingGroup.2 ?_⟩, Subtype.ext ?_⟩)
        · rw [map_mul, sign_inv, e, ss]; rfl
        · change g * s⁻¹ * (φ x).val * (g * s⁻¹)⁻¹ = y.val
          rw [val, ← hg]
          group
  · rw [Set.disjoint_left]
    intro y c d
    obtain ⟨g, hg⟩ := (mem _ _).1 c
    obtain ⟨k, hk⟩ := (mem _ _).1 d
    have e1 : g.val * x.val * g.val⁻¹ = y.val := congrArg Subtype.val hg
    have e2 : k.val * (s * x.val * s⁻¹) * k.val⁻¹ = y.val := by
      rw [← val]; exact congrArg Subtype.val hk
    -- then `g⁻¹ks` commutes with `x` and is odd
    have even := h (x := g.val⁻¹ * k.val * s) (Subgroup.mem_centralizer_singleton_iff.2 (by
      have e : k.val * (s * x.val * s⁻¹) * k.val⁻¹ = g.val * x.val * g.val⁻¹ := e2.trans e1.symm
      calc g.val⁻¹ * k.val * s * x.val
          = g.val⁻¹ * (k.val * (s * x.val * s⁻¹) * k.val⁻¹) * k.val * s := by group
        _ = x.val * (g.val⁻¹ * k.val * s) := by rw [e]; group))
    rw [mem_alternatingGroup, map_mul, map_mul, sign_inv, mem_alternatingGroup.1 g.2,
      mem_alternatingGroup.1 k.2, ss] at even
    exact absurd even (by decide)
  · have : (ConjClasses.mk (φ x)).carrier = φ '' (ConjClasses.mk x).carrier := by
      ext y
      rw [mem]
      constructor
      · rintro ⟨g, rfl⟩
        refine ⟨φ.symm g * x * (φ.symm g)⁻¹, (mem _ _).2 ⟨_, rfl⟩, by simp⟩
      · rintro ⟨_, c, rfl⟩
        obtain ⟨g, rfl⟩ := (mem _ _).1 c
        exact ⟨φ g, by simp⟩
    rw [this, Set.ncard_image_of_injective _ φ.injective]

/-- Step 1 for the shapes in the list: each is one class. -/
theorem whole_class {x : A} (h : x.val.cycleType ∈ whole) :
    (ConjClasses.mk x).carrier = shape x.val.cycleType := by
  apply one_class
  rw [centralizer_le_alternating_iff]
  simp only [whole, Finset.mem_insert, Finset.mem_singleton] at h
  rintro ⟨odd, fixed, count⟩
  rcases h with h | h | h | h | h | h <;> rw [h] at odd fixed count
  · exact absurd (count 2) (by decide)
  · exact absurd (count 2) (by decide)
  · exact absurd (count 3) (by decide)
  · exact absurd (odd 4 (by simp)) (by decide)
  · exact absurd (count 4) (by decide)
  · exact absurd fixed (by decide)

/-- Step 1 for the lengths `5,3,1`: two classes of the same size, `12096`. -/
theorem half_class {x : A} (h : x.val.cycleType = {5, 3}) :
    (∃ y : A, (ConjClasses.mk x).carrier ∪ (ConjClasses.mk y).carrier = shape {5, 3} ∧
      Disjoint (ConjClasses.mk x).carrier (ConjClasses.mk y).carrier ∧
      (ConjClasses.mk y).carrier.ncard = 12096) ∧
    (ConjClasses.mk x).carrier.ncard = 12096 := by
  have c : Subgroup.centralizer {x.val} ≤ alternatingGroup (Fin 9) := by
    rw [centralizer_le_alternating_iff, h]
    refine ⟨by decide, by decide, fun i => ?_⟩
    exact Multiset.nodup_iff_count_le_one.1 (by decide) i
  obtain ⟨y, un, dis, same⟩ := two_classes c
  rw [h] at un
  have total : (shape {5, 3}).ncard = 24192 := ncard_shape _ _ (by decide) (by decide +kernel)
  rw [← un, Set.ncard_union_eq dis (Set.toFinite _) (Set.toFinite _)] at total
  exact ⟨⟨y, un, dis, by omega⟩, by omega⟩

/-- The set `U` of the witness; `x` has the lengths `5,3,1`. -/
def U (x : A) : Set A := {1} ∪ (⋃ m ∈ whole, shape m) ∪ (ConjClasses.mk x).carrier

/-- `U` is a union of classes of `A_9`. -/
theorem union_of_classes (x : A) :
    U x = ⋃ c ∈ ConjClasses.mk '' U x, c.carrier := by
  ext y
  simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
  constructor
  · intro h
    exact ⟨_, ⟨y, h, rfl⟩, ConjClasses.mem_carrier_mk⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
    rw [ConjClasses.mem_carrier_iff_mk_eq] at h
    have c := ConjClasses.mk_eq_mk_iff_isConj.1 h.symm
    rcases hz with (hz | hz) | hz
    · left; left
      rw [Set.mem_singleton_iff] at hz ⊢
      subst hz
      exact isConj_one_right.1 c
    · left; right
      simp only [Set.mem_iUnion, exists_prop] at hz ⊢
      obtain ⟨m, hm, e⟩ := hz
      exact ⟨m, hm, (shape_of_isConj c).trans e⟩
    · right
      rw [ConjClasses.mem_carrier_iff_mk_eq] at hz ⊢
      rw [h, hz]

/-- The sizes of the table. -/
theorem table :
    (shape {2, 2}).ncard = 378 ∧ (shape {2, 2, 2, 2}).ncard = 945 ∧
    (shape {3, 3, 3}).ncard = 2240 ∧ (shape {4, 2}).ncard = 7560 ∧
    (shape {4, 4}).ncard = 11340 ∧ (shape {7}).ncard = 25920 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ncard_shape _ _ (by decide) (by decide +kernel)

/-- Step 2: the sum of the sizes. -/
theorem ncard_U {x : A} (h : x.val.cycleType = {5, 3}) : (U x).ncard = 60480 := by
  have fin (s : Set A) : s.Finite := Set.toFinite s
  have d {m m' : Multiset ℕ} (ne : m ≠ m') : Disjoint (shape m) (shape m') :=
    Set.disjoint_left.2 fun y a b => ne (Eq.trans (Eq.symm a) b)
  have one : ({1} : Set A) = shape 0 := by
    ext y
    simp [shape, cycleType_eq_zero]
  have last : (ConjClasses.mk x).carrier ⊆ shape {5, 3} := fun y hy => by
    rw [ConjClasses.mem_carrier_iff_mk_eq] at hy
    exact (shape_of_isConj (ConjClasses.mk_eq_mk_iff_isConj.1 hy.symm)).trans h
  have list : ⋃ m ∈ whole, shape m = shape {2, 2} ∪ (shape {2, 2, 2, 2} ∪ (shape {3, 3, 3} ∪
      (shape {4, 2} ∪ (shape {4, 4} ∪ shape {7})))) := by
    simp [whole, Set.iUnion_or, Set.iUnion_union_distrib]
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := table
  have dl (m : Multiset ℕ) (ne : m ≠ {5, 3}) : Disjoint (shape m) (ConjClasses.mk x).carrier :=
    (d ne).mono_right last
  rw [U, one, list]
  rw [Set.ncard_union_eq _ (fin _) (fin _), Set.ncard_union_eq _ (fin _) (fin _),
    Set.ncard_union_eq _ (fin _) (fin _), Set.ncard_union_eq _ (fin _) (fin _),
    Set.ncard_union_eq _ (fin _) (fin _), Set.ncard_union_eq _ (fin _) (fin _),
    Set.ncard_union_eq _ (fin _) (fin _), ← one, Set.ncard_singleton, t1, t2, t3, t4, t5, t6,
    (half_class h).2]
  all_goals try simp only [Set.disjoint_union_left, Set.disjoint_union_right]
  all_goals repeat' apply And.intro
  all_goals first | exact d (by decide) | exact dl _ (by decide)

theorem card_A : Nat.card A = 181440 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]
  rfl

/-- `grp.renaming.false-class-sums.witness`. The claim is false. There are elements `x` of `A_9` with
the lengths `5,3,1`, and for each of them the set `U` of the witness (the identity, six shapes, each
of them one class with the size of the table, and the class of `x`, which is one of two classes of
the same size) is a union of classes, contains `e`, has `60480 = |A_9| / 3` elements, is neither
`{e}` nor `A_9`, and is not a subgroup. -/
theorem witness :
    ¬ Claim ∧ Nat.card A = 181440 ∧ (∃ x : A, x.val.cycleType = {5, 3}) ∧
    (∀ x : A, x.val.cycleType ∈ whole →
      (ConjClasses.mk x).carrier = shape x.val.cycleType) ∧
    ((shape {2, 2}).ncard = 378 ∧ (shape {2, 2, 2, 2}).ncard = 945 ∧
      (shape {3, 3, 3}).ncard = 2240 ∧ (shape {4, 2}).ncard = 7560 ∧
      (shape {4, 4}).ncard = 11340 ∧ (shape {7}).ncard = 25920) ∧
    ∀ x : A, x.val.cycleType = {5, 3} →
      ((∃ y : A, (ConjClasses.mk x).carrier ∪ (ConjClasses.mk y).carrier = shape {5, 3} ∧
        Disjoint (ConjClasses.mk x).carrier (ConjClasses.mk y).carrier ∧
        (ConjClasses.mk y).carrier.ncard = 12096) ∧
        (ConjClasses.mk x).carrier.ncard = 12096) ∧
      U x = ⋃ c ∈ ConjClasses.mk '' U x, c.carrier ∧ 1 ∈ U x ∧
      (U x).ncard = 60480 ∧ 3 * (U x).ncard = Nat.card A ∧ U x ≠ {1} ∧ U x ≠ Set.univ ∧
      ¬ ∃ H : Subgroup A, (H : Set A) = U x := by
  have ex : ∃ x : A, x.val.cycleType = {5, 3} := by
    have : (shape {5, 3}).ncard = 24192 := ncard_shape _ _ (by decide) (by decide +kernel)
    exact Set.nonempty_of_ncard_ne_zero (by rw [this]; decide)
  have all (x : A) (h : x.val.cycleType = {5, 3}) :
      1 ∈ U x ∧ 3 * (U x).ncard = Nat.card A ∧ U x ≠ {1} ∧ U x ≠ Set.univ := by
    refine ⟨Or.inl (Or.inl rfl), by rw [ncard_U h, card_A], fun e => ?_, fun e => ?_⟩
    · have := ncard_U h
      rw [e, Set.ncard_singleton] at this
      omega
    · have := ncard_U h
      rw [e, Set.ncard_univ, card_A] at this
      omega
  refine ⟨fun claim => ?_, card_A, ex, fun x => whole_class, table, fun x h => ?_⟩
  · obtain ⟨x, h⟩ := ex
    obtain ⟨a, b, c, d⟩ := all x h
    rcases claim 9 (by decide) (U x) ⟨_, union_of_classes x⟩ a (Dvd.intro_left 3 b) with e | e
    exacts [c e, d e]
  · obtain ⟨a, b, c, d⟩ := all x h
    refine ⟨half_class h, union_of_classes x, a, ncard_U h, b, c, d, ?_⟩
    -- a subgroup that is a union of classes is normal, and `A_9` is simple
    rintro ⟨H, hH⟩
    have normal : H.Normal := ⟨fun y hy g => by
      have m : y ∈ U x := hH ▸ hy
      have : g * y * g⁻¹ ∈ U x := by
        rw [union_of_classes x]
        simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
        exact ⟨_, ⟨y, m, rfl⟩, ConjClasses.mem_carrier_iff_mk_eq.2
          (ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨g, rfl⟩).symm)⟩
      rw [← hH] at this
      exact this⟩
    have simple : IsSimpleGroup A :=
      (Arche.Lessons.Permutations.AlternatingSimple.simpleIffDegree 9).2
        (Or.inr (by decide))
    rcases normal.eq_bot_or_eq_top with e | e
    · exact c (by rw [← hH, e]; rfl)
    · exact d (by rw [← hH, e]; rfl)

end Arche.Lessons.Next.N2Renaming.NinePoints
