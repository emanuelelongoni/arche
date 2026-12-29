import Mathlib
import Arche.Lessons.Permutations.ClassSplitting

/-! Definitions and auxiliary steps for the certificates on `A₄`, `S₄` and `A₅`.
The points `1, 2, …, n` of the atoms are `0, 1, …, n - 1` of `Fin n` here. -/

set_option autoImplicit false

namespace Arche.Lessons.CertFour.PermSmall.Shared

open Equiv Equiv.Perm Arche.Lessons.Permutations

/-- The alternating group on `n` points. -/
abbrev A (n : ℕ) := alternatingGroup (Fin n)

/-! ### Tables of conjugacy classes -/

section Table
variable {G : Type*} [Group G]

/-- The class `C` consists of elements of cycle type `t.1` and has `t.2` elements. -/
def HasType (τ : G → Multiset ℕ) (C : ConjClasses G) (t : Multiset ℕ × ℕ) : Prop :=
  (∀ x ∈ C.carrier, τ x = t.1) ∧ C.carrier.ncard = t.2

/-- `T` is the complete table of the conjugacy classes of `G`: there is a list of all the classes,
each occurring once, whose members have in turn the types and the sizes given by `T`. -/
def Table (τ : G → Multiset ℕ) (T : List (Multiset ℕ × ℕ)) : Prop :=
  ∃ L : List (ConjClasses G), L.Nodup ∧ (∀ C, C ∈ L) ∧ List.Forall₂ (HasType τ) L T

/-- The rows of the table that belong to one type `m`. -/
def Block (τ : G → Multiset ℕ) (m : Multiset ℕ) (T : List (Multiset ℕ × ℕ)) : Prop :=
  ∃ L : List (ConjClasses G), L.Nodup ∧ (∀ x : G, τ x = m ↔ ConjClasses.mk x ∈ L) ∧
    List.Forall₂ (HasType τ) L T

/-- Blocks for distinct types that cover the group make up the table. -/
theorem table_of_blocks (τ : G → Multiset ℕ) (ms : List (Multiset ℕ))
    (T : Multiset ℕ → List (Multiset ℕ × ℕ)) (nd : ms.Nodup) (cover : ∀ x, τ x ∈ ms)
    (h : ∀ m ∈ ms, Block τ m (T m)) : Table τ (ms.flatMap T) := by
  have key : ∃ L : List (ConjClasses G), L.Nodup ∧ (∀ x : G, τ x ∈ ms ↔ ConjClasses.mk x ∈ L) ∧
      List.Forall₂ (HasType τ) L (ms.flatMap T) := by
    clear cover
    induction ms with
    | nil => exact ⟨[], List.nodup_nil, by simp, by simp⟩
    | cons m ms ih =>
      obtain ⟨hm, nd'⟩ := List.nodup_cons.mp nd
      obtain ⟨L, a, b, c⟩ := ih nd' fun k hk => h k (List.mem_cons_of_mem _ hk)
      obtain ⟨M, a', b', c'⟩ := h m List.mem_cons_self
      refine ⟨M ++ L, List.nodup_append'.mpr ⟨a', a, ?_⟩, ?_, ?_⟩
      · intro C h1 h2
        obtain ⟨x, rfl⟩ := ConjClasses.exists_rep C
        exact hm ((b' x).mpr h1 ▸ (b x).mpr h2)
      · intro x
        rw [List.mem_cons, List.mem_append, b' x, b x]
      · rw [List.flatMap_cons]
        exact List.rel_append c' c
  obtain ⟨L, a, b, c⟩ := key
  refine ⟨L, a, fun C => ?_, c⟩
  obtain ⟨x, rfl⟩ := ConjClasses.exists_rep C
  exact (b x).mp (cover x)

/-- A table with `k` rows says that there are `k` classes. -/
theorem Table.card {τ : G → Multiset ℕ} {T : List (Multiset ℕ × ℕ)} (h : Table τ T) :
    Nat.card (ConjClasses G) = T.length := by
  classical
  obtain ⟨L, a, b, c⟩ := h
  rw [← c.length_eq, ← List.toFinset_card_of_nodup a, ← Set.ncard_coe_finset, ← Set.ncard_univ]
  congr 1
  ext C
  simpa using b C

/-- A normal subgroup contains the whole class of each of its elements. -/
theorem class_subset {N : Subgroup G} [hN : N.Normal] {x : G} :
    (ConjClasses.mk x).carrier ⊆ N ↔ x ∈ N := by
  refine ⟨fun h => h ConjClasses.mem_carrier_mk, fun hx y hy => ?_⟩
  obtain ⟨c, rfl⟩ := isConj_iff.mp
    (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hy)).symm
  exact hN.conj_mem x hx c

open Classical in
/-- The order of a normal subgroup is the sum of the sizes of the classes that it contains. -/
theorem card_normal [Finite G] (L : List (ConjClasses G)) (nd : L.Nodup) (all : ∀ C, C ∈ L)
    (N : Subgroup G) [N.Normal] :
    Nat.card N = (L.map fun C => if C.carrier ⊆ (N : Set G) then C.carrier.ncard else 0).sum := by
  have := Fintype.ofFinite G
  rw [← List.sum_toFinset _ nd,
    show Nat.card N = (Finset.univ.filter fun x : G => x ∈ N).card by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card],
    Finset.card_eq_sum_card_fiberwise (f := ConjClasses.mk) (t := L.toFinset)
      (fun x _ => by simpa using all _)]
  refine Finset.sum_congr rfl fun C _ => ?_
  obtain ⟨x, rfl⟩ := ConjClasses.exists_rep C
  split_ifs with h
  · rw [← Set.ncard_coe_finset]
    congr 1
    ext y
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    rw [ConjClasses.mem_carrier_iff_mk_eq]
    exact ⟨fun q => q.2, fun q => ⟨h (ConjClasses.mem_carrier_iff_mk_eq.mpr q), q⟩⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy q
    refine h ?_
    rw [← q]
    exact class_subset.mpr (by simpa using hy)

/-- Each class of a list with table `T` has a row of `T`. -/
theorem mem_left {τ : G → Multiset ℕ} {L : List (ConjClasses G)} {T : List (Multiset ℕ × ℕ)}
    (f : List.Forall₂ (HasType τ) L T) {C : ConjClasses G} (h : C ∈ L) :
    ∃ t ∈ T, HasType τ C t := by
  induction f with
  | nil => simp at h
  | cons a _ ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self, a⟩
    · obtain ⟨t, ht, b⟩ := ih h
      exact ⟨t, List.mem_cons_of_mem _ ht, b⟩

open Classical in
/-- A normal subgroup has `1 +` (a sum of some of the other class sizes) elements. `L` lists the
classes other than `{e}`. -/
theorem normal_sum [Finite G] {τ : G → Multiset ℕ} {T : List (Multiset ℕ × ℕ)}
    (h : Table τ ((τ 1, 1) :: T)) (hT : ∀ t ∈ T, t.1 ≠ τ 1) :
    ∃ L : List (ConjClasses G), List.Forall₂ (HasType τ) L T ∧ L.Nodup ∧
      (∀ x : G, x ≠ 1 → ConjClasses.mk x ∈ L) ∧
      ∀ (N : Subgroup G) [N.Normal],
        Nat.card N = 1 + (L.map fun C =>
          if C.carrier ⊆ (N : Set G) then C.carrier.ncard else 0).sum := by
  obtain ⟨L', nd, all, f⟩ := h
  obtain ⟨C, L, hC, f', rfl⟩ := List.forall₂_cons_right_iff.mp f
  obtain ⟨hn, nd'⟩ := List.nodup_cons.mp nd
  have one : ConjClasses.mk (1 : G) = C := by
    refine (List.mem_cons.mp (all _)).resolve_right fun q => ?_
    obtain ⟨t, ht, hh⟩ := mem_left f' q
    exact hT t ht (hh.1 1 ConjClasses.mem_carrier_mk).symm
  refine ⟨L, f', nd', fun x hx => (List.mem_cons.mp (all _)).resolve_left fun q => hx ?_, ?_⟩
  · rw [← one, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, isConj_one_right] at q
    exact q
  · intro N _
    have sub : C.carrier ⊆ (N : Set G) := one ▸ class_subset.mpr N.one_mem
    rw [card_normal _ nd all N, List.map_cons, List.sum_cons, ite_eq_left sub, hC.2]

end Table

/-- A normal subgroup `{e, d}` has `d` central. -/
theorem fixed_of_two {G : Type*} [Group G] {N : Subgroup G} (hN : N.Normal)
    (two : Nat.card N = 2) : ∃ d ∈ N, d ≠ 1 ∧ ∀ g : G, g * d * g⁻¹ = d := by
  obtain ⟨x, hx, uniq⟩ := (Nat.card_eq_two_iff' (1 : N)).mp two
  have x1 : x.1 ≠ 1 := fun q => hx (Subtype.ext q)
  refine ⟨x.1, x.2, x1, fun g => ?_⟩
  refine congrArg Subtype.val (uniq ⟨g * x.1 * g⁻¹, hN.conj_mem _ x.2 g⟩ fun q => x1 ?_)
  exact conj_eq_one_iff.mp (congrArg Subtype.val q)

/-! ### The classes of `Sₙ` and of `Aₙ` -/

/-- The number of elements of `Sₙ` of cycle type `m` (fixed points left out), if `m` is such a type,
that is, if its parts are at least `2` and have a sum of at most `n`. -/
def countS (n : ℕ) (m : Multiset ℕ) : ℕ :=
  n.factorial / ((n - m.sum).factorial * m.prod * ∏ a ∈ m.toFinset, (m.count a).factorial)

/-- The cycle type of an element of `Aₙ`. -/
abbrev typeA {n : ℕ} (x : A n) : Multiset ℕ := x.1.cycleType

/-- In `Sₙ` the elements of one cycle type form one class. -/
theorem blockS (n : ℕ) (m : Multiset ℕ) (h : m.sum ≤ n ∧ ∀ a ∈ m, 2 ≤ a) :
    Block (cycleType : Perm (Fin n) → Multiset ℕ) m [(m, countS n m)] := by
  obtain ⟨g, rfl⟩ := (exists_with_cycleType_iff (Fin n)).mpr (by simpa using h)
  refine ⟨[ConjClasses.mk g], by simp, fun x => ?_, ?_⟩
  · rw [List.mem_singleton, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff_cycleType_eq]
  · refine List.Forall₂.cons ⟨fun x hx => ?_, ?_⟩ List.Forall₂.nil
    · exact isConj_iff_cycleType_eq.mp
        (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hx))
    · change _ = countS n g.cycleType
      have := card_of_cycleType (Fin n) g.cycleType
      rw [ite_eq_left (by simpa using h), Fintype.card_fin] at this
      rw [countS, ← this, ← Set.ncard_coe_finset]
      congr 1
      ext x
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj,
        isConj_iff_cycleType_eq]

/-- For a cycle type `m` of `Sₙ` without the fixed points: all parts are odd and pairwise distinct,
when the `n - m.sum` fixed points are included as parts `1`. -/
def DistinctOdd (n : ℕ) (m : Multiset ℕ) : Prop :=
  (∀ c ∈ m, Odd c) ∧ n ≤ m.sum + 1 ∧ m.Nodup

instance (n : ℕ) (m : Multiset ℕ) : Decidable (DistinctOdd n m) := by
  unfold DistinctOdd; infer_instance

/-- The rows of `Aₙ` for the type `m` of an even permutation, for `n ≥ 2`: one class, or two halves
when the parts, fixed points included, are odd and distinct. -/
def rowsA (n : ℕ) (m : Multiset ℕ) : List (Multiset ℕ × ℕ) :=
  if DistinctOdd n m then [(m, countS n m / 2), (m, countS n m / 2)] else [(m, countS n m)]

/-- An odd permutation commutes with `x` unless the parts of the type are odd and distinct. -/
theorem commutesWithOdd_iff {n : ℕ} (x : Perm (Fin n)) :
    ClassSplitting.CommutesWithOdd x ↔ ¬ DistinctOdd n x.cycleType := by
  have h := centralizer_le_alternating_iff (g := x)
  rw [Fintype.card_fin, ← Multiset.nodup_iff_count_le_one] at h
  unfold DistinctOdd
  rw [← h, not_le_iff_exists_mem_notMem]
  constructor
  · rintro ⟨t, ht, c⟩
    refine ⟨t, Subgroup.mem_centralizer_singleton_iff.mpr c, fun q => ?_⟩
    exact ClassSplitting.signsDiffer ((mem_alternatingGroup.mp q).symm.trans ht)
  · rintro ⟨t, c, q⟩
    exact ⟨t, (Int.units_eq_one_or _).resolve_left fun e => q (mem_alternatingGroup.mpr e),
      Subgroup.mem_centralizer_singleton_iff.mp c⟩

/-- The class of `ClassSplitting` is the class of Mathlib. -/
theorem anClass_eq {n : ℕ} (x : A n) :
    ClassSplitting.anClass x = Subtype.val '' (ConjClasses.mk x).carrier := by
  unfold ClassSplitting.anClass
  congr 1
  ext y
  rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, isConj_iff]
  rfl

theorem ncard_anClass {n : ℕ} (x : A n) :
    (ClassSplitting.anClass x).ncard = (ConjClasses.mk x).carrier.ncard := by
  rw [anClass_eq, Set.ncard_image_of_injective _ Subtype.val_injective]

theorem mk_eq_iff {n : ℕ} (x y : A n) :
    ConjClasses.mk y = ConjClasses.mk x ↔ y.1 ∈ ClassSplitting.anClass x := by
  rw [anClass_eq, Subtype.val_injective.mem_set_image, ConjClasses.mem_carrier_iff_mk_eq]

theorem mem_snClass {n : ℕ} (x y : Perm (Fin n)) :
    y ∈ ClassSplitting.snClass x ↔ y.cycleType = x.cycleType := by
  rw [← isConj_iff_cycleType_eq, isConj_comm, isConj_iff]
  exact ⟨fun ⟨g, h⟩ => ⟨g, h.symm⟩, fun ⟨g, h⟩ => ⟨g, h.symm⟩⟩

theorem ncard_snClass {n : ℕ} (x : Perm (Fin n)) :
    (ClassSplitting.snClass x).ncard = countS n x.cycleType := by
  have := card_of_cycleType (Fin n) x.cycleType
  rw [ite_eq_left ((exists_with_cycleType_iff (Fin n)).mp ⟨x, rfl⟩), Fintype.card_fin] at this
  rw [countS, ← this, ← Set.ncard_coe_finset]
  congr 1
  ext y
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  exact mem_snClass x y

theorem type_of_mem {n : ℕ} {x y : A n} (h : y ∈ (ConjClasses.mk x).carrier) :
    typeA y = typeA x :=
  (mem_snClass _ _).mp (ClassSplitting.forget
    ((mk_eq_iff x y).mp (ConjClasses.mem_carrier_iff_mk_eq.mp h)))

/-- The splitting criterion, read off the cycle type: an even type is one class of `Aₙ`, or two
halves exactly when its parts are odd and distinct. -/
theorem blockA {n : ℕ} (hn : 2 ≤ n) (m : Multiset ℕ) (h : m.sum ≤ n ∧ ∀ a ∈ m, 2 ≤ a)
    (ev : Even (m.sum + Multiset.card m)) :
    Block (typeA : A n → Multiset ℕ) m (rowsA n m) := by
  obtain ⟨g, rfl⟩ := (exists_with_cycleType_iff (Fin n)).mpr (by simpa using h)
  let x : A n := ⟨g, mem_alternatingGroup.mpr (by rw [sign_of_cycleType, ev.neg_one_pow])⟩
  have hx : typeA x = g.cycleType := rfl
  by_cases d : DistinctOdd n g.cycleType
  · have no : ¬ ClassSplitting.CommutesWithOdd x.1 := by
      rw [commutesWithOdd_iff]; exact not_not.mpr d
    obtain ⟨t, ht⟩ := ClassSplitting.oddExists hn
    obtain ⟨m1, -, un, ne, -, -, c1, c2, -⟩ := (ClassSplitting.twoClasses hn x no).2.2 t ht
    rw [ncard_snClass, ncard_anClass] at c1 c2
    have ty : typeA (ClassSplitting.moved x t) = g.cycleType := (mem_snClass _ _).mp m1
    rw [rowsA, ite_eq_left d]
    refine ⟨[ConjClasses.mk x, ConjClasses.mk (ClassSplitting.moved x t)], ?_, fun y => ?_, ?_⟩
    · rw [List.nodup_cons, List.mem_singleton]
      refine ⟨fun e => ne ?_, List.nodup_singleton _⟩
      rw [anClass_eq, anClass_eq, e]
    · rw [List.mem_cons, List.mem_singleton, mk_eq_iff, mk_eq_iff, ← Set.mem_union, ← un,
        mem_snClass]
    · change 2 * _ = countS n g.cycleType at c1 c2
      refine .cons ⟨fun y hy => type_of_mem hy, ?_⟩
        (.cons ⟨fun y hy => (type_of_mem hy).trans ty, ?_⟩ .nil) <;> dsimp only <;> omega
  · have yes : ClassSplitting.CommutesWithOdd x.1 := (commutesWithOdd_iff _).mpr d
    have same := ClassSplitting.repair x yes
    rw [rowsA, ite_eq_right d]
    refine ⟨[ConjClasses.mk x], List.nodup_singleton _, fun y => ?_, ?_⟩
    · rw [List.mem_singleton, mk_eq_iff, ← same, mem_snClass]
    · exact .cons ⟨fun y hy => type_of_mem hy, by rw [← ncard_anClass, ← same, ncard_snClass]⟩ .nil

/-- The cycle type of an even permutation: the parts are at least `2`, their sum is at most `n`, and
the sum plus the number of parts is even. -/
theorem type_even {n : ℕ} (x : A n) : ((typeA x).sum ≤ n ∧ ∀ a ∈ typeA x, 2 ≤ a) ∧
    Even ((typeA x).sum + Multiset.card (typeA x)) := by
  refine ⟨by simpa using (exists_with_cycleType_iff (Fin n)).mp ⟨x.1, rfl⟩, ?_⟩
  have h := mem_alternatingGroup.mp x.2
  rw [sign_of_cycleType] at h
  by_contra c
  rw [Nat.not_even_iff_odd] at c
  rw [c.neg_one_pow] at h
  exact ClassSplitting.signsDiffer h.symm

/-- The table of `Aₙ` from a complete list of even types. -/
theorem tableA {n : ℕ} (hn : 2 ≤ n) (ms : List (Multiset ℕ)) (nd : ms.Nodup)
    (even : ∀ m ∈ ms, (m.sum ≤ n ∧ ∀ a ∈ m, 2 ≤ a) ∧ Even (m.sum + Multiset.card m))
    (complete : ∀ m : Multiset ℕ, m.sum ≤ n → (∀ a ∈ m, 2 ≤ a) →
      Even (m.sum + Multiset.card m) → m ∈ ms) :
    Table (typeA : A n → Multiset ℕ) (ms.flatMap (rowsA n)) :=
  table_of_blocks _ ms _ nd (fun x => complete _ (type_even x).1.1 (type_even x).1.2 (type_even x).2)
    fun m hm => blockA hn m (even m hm).1 (even m hm).2

/-- Every multiset of parts at least `2` with sum at most `7` is contained in this one. -/
def parts7 : Multiset ℕ := {2, 2, 2, 3, 3, 4, 5, 6, 7}

theorem le_parts7 (m : Multiset ℕ) (h : m.sum ≤ 7) (h2 : ∀ a ∈ m, 2 ≤ a) : m ∈ parts7.powerset := by
  rw [Multiset.mem_powerset, Multiset.le_iff_count]
  intro a
  have b : m.count a * a ≤ m.sum := by
    obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp
      (Multiset.le_count_iff_replicate_le.mp (le_refl (m.count a)))
    have := congrArg Multiset.sum ht
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this
    omega
  by_cases ha : a ∈ m
  · have a2 := h2 a ha
    have a7 : a ≤ 7 := (Multiset.single_le_sum (fun _ _ => Nat.zero_le _) a ha).trans h
    interval_cases a <;> simp [parts7] <;> omega
  · rw [Multiset.count_eq_zero_of_notMem ha]; exact Nat.zero_le _

/-! ### The four-group -/

/-- `d₁ = (1 2)(3 4)`. -/
abbrev d1 : Perm (Fin 4) := swap 0 1 * swap 2 3
/-- `d₂ = (1 3)(2 4)`. -/
abbrev d2 : Perm (Fin 4) := swap 0 2 * swap 1 3
/-- `d₃ = (1 4)(2 3)`. -/
abbrev d3 : Perm (Fin 4) := swap 0 3 * swap 1 2

/-- The four-group `V = {e, d₁, d₂, d₃}` as a subgroup of `S₄`. -/
def V : Subgroup (Perm (Fin 4)) where
  carrier := {1, d1, d2, d3}
  one_mem' := Or.inl rfl
  mul_mem' := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;> decide
  inv_mem' := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro a (rfl | rfl | rfl | rfl) <;> decide

theorem mem_V {g : Perm (Fin 4)} : g ∈ V ↔ g = 1 ∨ g = d1 ∨ g = d2 ∨ g = d3 := Iff.rfl

instance : DecidablePred (· ∈ V) := fun _ => decidable_of_iff _ mem_V.symm

/-- The four-group as a subgroup of `A₄`. -/
abbrev VA : Subgroup (A 4) := V.subgroupOf (A 4)

theorem mem_VA {g : A 4} : g ∈ VA ↔ g.1 ∈ V := Subgroup.mem_subgroupOf

instance : DecidablePred (· ∈ VA) := fun _ => decidable_of_iff _ mem_VA.symm

theorem V_le : V ≤ A 4 := by
  rintro g (rfl | rfl | rfl | rfl) <;> rw [mem_alternatingGroup] <;> decide

theorem card_V : Nat.card V = 4 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem card_VA : Nat.card VA = 4 := by
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe V_le).toEquiv, card_V]

theorem card_A4 : Nat.card (A 4) = 12 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]; rfl

theorem card_A5 : Nat.card (A 5) = 60 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]; rfl

theorem card_S4 : Nat.card (Perm (Fin 4)) = 24 := by
  rw [Nat.card_perm, Nat.card_fin]; rfl

/-- The table of `A₄`: sizes `1, 3, 4, 4`. -/
theorem tableA4 : Table (typeA : A 4 → Multiset ℕ) [(0, 1), ({2, 2}, 3), ({3}, 4), ({3}, 4)] := by
  have := tableA (n := 4) (by omega) [0, {2, 2}, {3}] (by decide) (by decide) (by
    intro m h h2 e
    have := le_parts7 m (by omega) h2
    clear h2
    revert h e
    revert this
    revert m
    decide +kernel)
  exact this

/-! ### The three pairings -/

/-- A partition of the four points into two pairs, as the set of its blocks: every block has two
points, and every point lies in exactly one block. -/
def Pairing := {P : Finset (Finset (Fin 4)) //
  (∀ s ∈ P, s.card = 2) ∧ ∀ i, ∃! s, s ∈ P ∧ i ∈ s}

theorem unique_block (P : Finset (Finset (Fin 4))) (i : Fin 4) :
    (P.filter fun s => i ∈ s).card = 1 ↔ ∃! s, s ∈ P ∧ i ∈ s := by
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨s, h⟩
    have mem (t) : (t ∈ P ∧ i ∈ t) ↔ t = s := by
      rw [← Finset.mem_singleton, ← h, Finset.mem_filter]
    exact ⟨s, (mem s).mpr rfl, fun t ht => (mem t).mp ht⟩
  · rintro ⟨s, h, u⟩
    refine ⟨s, Finset.ext fun t => ?_⟩
    rw [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨u t, fun e => e ▸ h⟩

instance (P : Finset (Finset (Fin 4))) (i : Fin 4) : Decidable (∃! s, s ∈ P ∧ i ∈ s) :=
  decidable_of_iff _ (unique_block P i)

instance : DecidableEq Pairing := inferInstanceAs (DecidableEq (Subtype _))

theorem Pairing.ext {P Q : Pairing} (h : P.1 = Q.1) : P = Q := Subtype.ext h

/-- `σ` carries `ab | cd` to `σ(a)σ(b) | σ(c)σ(d)`. -/
instance : MulAction (Perm (Fin 4)) Pairing where
  smul σ P := ⟨P.1.image fun s => s.image σ, by
    refine ⟨?_, fun i => ?_⟩
    · intro s hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      rw [Finset.card_image_of_injective _ σ.injective, P.2.1 t ht]
    · obtain ⟨s, ⟨hs, hi⟩, u⟩ := P.2.2 (σ.symm i)
      refine ⟨s.image σ, ⟨Finset.mem_image_of_mem _ hs,
        Finset.mem_image.mpr ⟨_, hi, σ.apply_symm_apply i⟩⟩, ?_⟩
      rintro t ⟨ht, hit⟩
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hit
      rw [u r ⟨hr, by rwa [σ.symm_apply_apply]⟩]⟩
  one_smul P := Pairing.ext (by
    change P.1.image (fun s => s.image (1 : Perm (Fin 4))) = P.1
    simp)
  mul_smul σ τ P := Pairing.ext (by
    change P.1.image (fun s => s.image (σ * τ : Perm (Fin 4))) =
      (P.1.image fun s => s.image τ).image fun s => s.image σ
    rw [Finset.image_image]
    refine Finset.image_congr fun s _ => ?_
    simp [Finset.image_image])

theorem smul_blocks (σ : Perm (Fin 4)) (P : Pairing) :
    (σ • P).1 = P.1.image fun s => s.image σ := rfl

/-- `π₁ = 12 | 34`. -/
def p1 : Pairing := ⟨{{0, 1}, {2, 3}}, by decide +kernel⟩
/-- `π₂ = 13 | 24`. -/
def p2 : Pairing := ⟨{{0, 2}, {1, 3}}, by decide +kernel⟩
/-- `π₃ = 14 | 23`. -/
def p3 : Pairing := ⟨{{0, 3}, {1, 2}}, by decide +kernel⟩

/-- There are exactly three pairings. -/
theorem pairing_cases (P : Pairing) : P = p1 ∨ P = p2 ∨ P = p3 := by
  obtain ⟨s, ⟨hs, h0⟩, -⟩ := P.2.2 0
  have cs := P.2.1 s hs
  -- a second block is disjoint from `s`, so it is the complement of `s`
  have other (t) (ht : t ∈ P.1) (ne : t ≠ s) : t = sᶜ := by
    refine Finset.eq_of_subset_of_card_le (fun i hi => ?_) ?_
    · rw [Finset.mem_compl]
      exact fun hi' => ne ((P.2.2 i).unique ⟨ht, hi⟩ ⟨hs, hi'⟩)
    · rw [Finset.card_compl, cs, P.2.1 t ht, Fintype.card_fin]
  have hc : sᶜ ∈ P.1 := by
    obtain ⟨j, hj⟩ : ∃ j, j ∉ s := by
      by_contra! all
      rw [Finset.eq_univ_of_forall all, Finset.card_univ, Fintype.card_fin] at cs
      omega
    obtain ⟨t, ⟨ht, hjt⟩, -⟩ := P.2.2 j
    exact other t ht (fun e => hj (e ▸ hjt)) ▸ ht
  have form : P.1 = {s, sᶜ} := by
    ext t
    rw [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ht => or_iff_not_imp_left.mpr (other t ht), ?_⟩
    rintro (rfl | rfl)
    exacts [hs, hc]
  have key : ∀ s : Finset (Fin 4), s.card = 2 → 0 ∈ s →
      ({s, sᶜ} : Finset (Finset (Fin 4))) = p1.1 ∨ {s, sᶜ} = p2.1 ∨ {s, sᶜ} = p3.1 := by
    decide +kernel
  have := key s cs h0
  rw [← form] at this
  exact this.imp Pairing.ext (Or.imp Pairing.ext Pairing.ext)

instance : Fintype Pairing :=
  ⟨{p1, p2, p3}, fun P => by simpa using pairing_cases P⟩

theorem card_pairing : Fintype.card Pairing = 3 := by decide +kernel

end Arche.Lessons.CertFour.PermSmall.Shared
