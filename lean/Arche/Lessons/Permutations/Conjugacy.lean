import Mathlib
import Arche.Lessons.Permutations.Cycles
import Arche.Lessons.Permutations.OrderAndCycleType
import Arche.Lessons.Products.ChineseRemainder

namespace Arche.Lessons.Permutations.Conjugacy

section

open Equiv Equiv.Perm
open Arche.Lessons.Permutations.Cycles

section Relabel

variable {X : Type*}

theorem conjugacyRelabelAtImage (p q : Perm X) (x : X) :
    (p * q * p⁻¹) (p x) = p (q x) := by
  rw [Perm.mul_apply, Perm.mul_apply]
  exact congrArg (fun y => p (q y)) (p.symm_apply_apply x)

theorem conjugacyRelabelWordByFollowingEntries [DecidableEq X] (q : Perm X) (word : List X)
    (nodup : word.Nodup) :
    q * word.formPerm * q⁻¹ = (word.map q).formPerm := by
  have eq : q * word.formPerm * q⁻¹ = cyclesRelabelPermutation q word.formPerm := by
    apply Equiv.ext
    intro x
    obtain ⟨y, rfl⟩ := q.surjective x
    rw [conjugacyRelabelAtImage, cyclesRelabelPermutationAtImage]
  exact eq.trans (cyclesRelabelWordByEntries q word nodup)

theorem conjugacyRelabelWholeWord [DecidableEq X] (q : Perm X) (rows : List (List X))
    (distinct : ∀ l ∈ rows, l.Nodup) :
    q * (rows.map List.formPerm).prod * q⁻¹ =
      (rows.map (fun l => (l.map q).formPerm)).prod := by
  induction rows with
  | nil => simp
  | cons l rows ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
      ← conjugacyRelabelWordByFollowingEntries q l (distinct l List.mem_cons_self),
      ← ih (fun l hl => distinct l (List.mem_cons_of_mem _ hl))]
    group

theorem conjugacyRelabelPointMoves (q p : Perm X) (x : X) :
    (q * p * q⁻¹) (q x) ≠ q x ↔ p x ≠ x := by
  rw [conjugacyRelabelAtImage, q.injective.ne_iff]

theorem conjugacyRelabelKeepsDisjointness (q p t : Perm X) (disjoint : p.Disjoint t) :
    (q * p * q⁻¹).Disjoint (q * t * q⁻¹) := by
  intro x
  obtain ⟨x, rfl⟩ := q.surjective x
  rw [conjugacyRelabelAtImage, conjugacyRelabelAtImage]
  exact (disjoint x).imp (congrArg q) (congrArg q)

theorem conjugacyRelabelSupportImage [Fintype X] [DecidableEq X] (q p : Perm X) :
    (q * p * q⁻¹).supportFinset = p.supportFinset.map q.toEmbedding := by
  ext x
  obtain ⟨x, rfl⟩ := q.surjective x
  rw [Perm.mem_supportFinset_iff, conjugacyRelabelPointMoves, Finset.mem_map_equiv, Perm.mem_supportFinset_iff, Equiv.symm_apply_apply]

theorem conjugacyRelabelPreservesType [Fintype X] [DecidableEq X] (q p : Perm X) :
    (q * p * q⁻¹).cycleType = p.cycleType := by
  obtain ⟨cs, _, product, cyclic, pairwise⟩ := cyclesDecompositionFromOrbitFactors p
  let relabel (c : Perm X) := q * c * q⁻¹
  have hp : (cs.map relabel).prod = relabel p := by
    rw [← product]
    exact List.prod_hom cs (MulAut.conj q).toMonoidHom
  have hc : ∀ c ∈ cs.map relabel, c.IsCycle := by
    intro c h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
    exact (cyclic w hw).conj (g := q)
  have hd : (cs.map relabel).Pairwise Perm.Disjoint := by
    rw [List.pairwise_map]
    exact pairwise.imp (conjugacyRelabelKeepsDisjointness q _ _)
  rw [Perm.cycleType_eq _ hp hc hd, Perm.cycleType_eq cs product cyclic pairwise, List.map_map]
  apply congrArg ((↑) : List ℕ → Multiset ℕ)
  apply List.map_congr_left
  intro c _
  change (q * c * q⁻¹).supportFinset.card = c.supportFinset.card
  rw [conjugacyRelabelSupportImage, Finset.card_map]

end Relabel

section ConjugatorCoset

variable {G : Type*} [Group G]

theorem conjugacyAllConjugatorsCoset (a b s t : G) (w : s * a * s⁻¹ = b) :
    t * a * t⁻¹ = b ↔ ∃ z : Subgroup.centralizer ({a} : Set G), t = s * z := by
  constructor
  · intro ht
    have same := ht.trans w.symm
    have commute : (s⁻¹ * t) * a = a * (s⁻¹ * t) := by
      calc
        (s⁻¹ * t) * a = s⁻¹ * (t * a * t⁻¹) * t := by group
        _ = s⁻¹ * (s * a * s⁻¹) * t := by rw [same]
        _ = a * (s⁻¹ * t) := by group
    refine ⟨⟨s⁻¹ * t, ?_⟩, by group⟩
    exact Subgroup.mem_centralizer_singleton_iff.mpr commute
  · rintro ⟨z, rfl⟩
    have comm := Subgroup.mem_centralizer_singleton_iff.mp z.property
    calc
      (s * z.val) * a * (s * z.val)⁻¹ = s * (z.val * a) * z.val⁻¹ * s⁻¹ := by group
      _ = s * (a * z.val) * z.val⁻¹ * s⁻¹ := by rw [comm]
      _ = s * a * s⁻¹ := by group
      _ = b := w

/-- Left multiplication by a fixed conjugator, inverted by multiplying by its inverse. -/
noncomputable def conjugacyConjugatorsByCentralizer (a b s : G) (w : s * a * s⁻¹ = b) :
    Subgroup.centralizer ({a} : Set G) ≃ {t : G // t * a * t⁻¹ = b} :=
  Equiv.ofBijective
    (fun z => ⟨s * z, (conjugacyAllConjugatorsCoset a b s _ w).mpr ⟨z,rfl⟩⟩)
    ⟨fun z u h => Subtype.ext (mul_left_cancel (congrArg Subtype.val h)),
      fun t => by
        obtain ⟨z, hz⟩ := (conjugacyAllConjugatorsCoset a b s t w).mp t.property
        exact ⟨z, Subtype.ext hz.symm⟩⟩

end ConjugatorCoset

end

section

open Equiv Equiv.Perm
open Arche.Lessons.Permutations.Cycles
open Arche.Lessons.Permutations.OrderAndCycleType

section SpokenDecomposition

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
private theorem conjugacySingletonFlatten (fixed : List X) :
    (fixed.map fun x => [x]).flatten = fixed := by
  induction fixed with
  | nil => rfl
  | cons x tail ih => simp [ih]

theorem conjugacyWrittenRowsCoverPermutation (p : Perm X) :
    ∃ a : List (List X), (a.map List.formPerm).prod = p ∧ (∀ w ∈ a, w.Nodup) ∧
      a.flatten.Nodup ∧ (∀ x : X, x ∈ a.flatten) ∧
      ((a.map List.length : List ℕ) : Multiset ℕ) = p.partition.parts := by
  classical
  obtain ⟨cs, _, hp, hc, dj⟩ := cyclesDecompositionFromOrbitFactors p
  let word (c : Perm X) : List X :=
    if h : c.IsCycle then Classical.choose (orderCycleTypeIsCycleHasWord c h) else []
  have data (c : Perm X) (cyclic : c.IsCycle) :
      (word c).Nodup ∧ (word c).length = c.supportFinset.card ∧ (word c).formPerm = c ∧
      ∀ x, x ∈ word c ↔ x ∈ c.supportFinset := by
    simpa only [word, dite_eq_left cyclic] using Classical.choose_spec (orderCycleTypeIsCycleHasWord c cyclic)
  let moved := cs.map word
  let fixed := (Finset.univ.filter fun x : X => p x = x).toList
  let all := moved ++ fixed.map (fun x => [x])
  have fixedMem (x : X) : x ∈ fixed ↔ p x = x := by simp [fixed]
  have entries (x : X) : x ∈ moved.flatten ↔ p x ≠ x := by
    rw [List.mem_flatten]
    constructor
    · rintro ⟨w, hw, hx⟩
      obtain ⟨c, h, rfl⟩ := List.mem_map.mp hw
      intro fix
      have each := (orderCycleTypeProductFixesIffEach cs dj x).mp (hp.symm ▸ fix)
      exact (mem_supportFinset_iff.mp ((data c (hc c h)).2.2.2 x |>.mp hx)) (each c h)
    · intro moves
      by_contra! h
      have each : ∀ c ∈ cs, c x = x := by
        intro c inList
        by_contra mv
        exact h (word c) (List.mem_map_of_mem inList)
          (((data c (hc c inList)).2.2.2 x).mpr (mem_supportFinset_iff.mpr mv))
      exact moves (hp ▸ (orderCycleTypeProductFixesIffEach cs dj x).mpr each)
  have flattened : all.flatten = moved.flatten ++ fixed := by
    rw [List.flatten_append, conjugacySingletonFlatten]
  refine ⟨all, ?_, ?_, ?_, ?_, ?_⟩
  · have movedProduct : (moved.map List.formPerm).prod = p := by
      rw [List.map_map]
      have maps : cs.map (List.formPerm ∘ word) = cs := by
        conv_rhs => rw [← List.map_id cs]
        exact List.map_congr_left fun c h => (data c (hc c h)).2.2.1
      rwa [maps]
    rw [List.map_append, List.prod_append, movedProduct, List.map_map]
    have h : (fixed.map (List.formPerm ∘ fun x => [x])).prod = 1 := by
      apply List.prod_eq_one
      rintro q hq
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hq
      rfl
    rw [h, mul_one]
  · intro l hl
    rcases List.mem_append.mp hl with ha | hb
    · obtain ⟨c, h, rfl⟩ := List.mem_map.mp ha
      exact (data c (hc c h)).1
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb
      exact List.nodup_singleton _
  · rw [flattened, List.nodup_append]
    refine ⟨List.nodup_flatten.mpr ⟨?_, ?_⟩, Finset.nodup_toList _, ?_⟩
    · intro l hl
      obtain ⟨c, h, rfl⟩ := List.mem_map.mp hl
      exact (data c (hc c h)).1
    · rw [List.pairwise_map]
      exact dj.imp_of_mem fun {c d} hc' hd' h => by
        apply List.disjoint_left.mpr
        intro x hx hy
        exact (h x).elim
          (mem_supportFinset_iff.mp (((data c (hc c hc')).2.2.2 x).mp hx))
          (mem_supportFinset_iff.mp (((data d (hc d hd')).2.2.2 x).mp hy))
    · intro x hx y hy eq
      subst y
      exact (entries x).mp hx ((fixedMem x).mp hy)
  · intro x
    rw [flattened, List.mem_append, entries, fixedMem]
    exact ne_or_eq (p x) x
  · have lengths : moved.map List.length = cs.map (Finset.card ∘ Equiv.Perm.supportFinset) := by
      rw [List.map_map]
      exact List.map_congr_left fun c hc' => (data c (hc c hc')).2.1
    have fixedCount : fixed.length = Fintype.card X - p.supportFinset.card := by
      have equal : (Finset.univ.filter fun x : X => p x ≠ x) = p.supportFinset := by
        ext x
        simp
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset X)) (fun x => p x ≠ x)
      rw [equal] at h
      simp only [not_not, Finset.card_univ] at h
      have len : fixed.length = (Finset.univ.filter fun x : X => p x = x).card := Finset.length_toList _
      omega
    simp only [all, List.map_append, lengths, List.map_map]
    change ((cs.map (Finset.card ∘ supportFinset) ++ fixed.map (fun _ => 1) : List ℕ) : Multiset ℕ) =
      p.partition.parts
    rw [List.map_const', fixedCount]
    change ((cs.map (Finset.card ∘ supportFinset) : List ℕ) : Multiset ℕ) +
      Multiset.replicate (Fintype.card X - p.supportFinset.card) 1 = p.partition.parts
    rw [← Perm.cycleType_eq cs hp hc dj, Perm.parts_partition]

end SpokenDecomposition

end

section

open Equiv Equiv.Perm

section WrittenRows

variable {X : Type*}

theorem conjugacyMatchByLength (a b : List (List X))
    (lengths : ((a.map List.length : List ℕ) : Multiset ℕ) =
      (b.map List.length : List ℕ)) :
    ∃ b' : List (List X), b.Perm b' ∧ a.map List.length = b'.map List.length := by
  induction a generalizing b with
  | nil =>
    have bm : b.map List.length = [] := by
      apply List.eq_nil_of_length_eq_zero
      exact (congrArg Multiset.card lengths).symm
    exact ⟨b, List.Perm.refl _, bm.symm⟩
  | cons x a ih =>
    have xin : x.length ∈ b.map List.length := by
      change x.length ∈ ((b.map List.length : List ℕ) : Multiset ℕ)
      rw [← lengths]
      simp
    obtain ⟨y, hy, same⟩ := List.mem_map.mp xin
    obtain ⟨pre, after, rfl⟩ := List.append_of_mem hy
    let unpaired := pre ++ after
    have move : (pre ++ y :: after).Perm (y :: unpaired) := List.perm_middle
    have remains : ((a.map List.length : List ℕ) : Multiset ℕ) =
        (unpaired.map List.length : List ℕ) := by
      have eq := lengths.trans (Multiset.coe_eq_coe.mpr (move.map List.length))
      change x.length ::ₘ (a.map List.length : List ℕ) =
        y.length ::ₘ (unpaired.map List.length : List ℕ) at eq
      rw [same] at eq
      exact (Multiset.cons_inj_right _).mp eq
    obtain ⟨tail, hp, ht⟩ := ih unpaired remains
    exact ⟨y :: tail, move.trans (hp.cons y), by simp [← same, ht]⟩

private noncomputable def conjugacyFlatRows (l : List X) (nodup : l.Nodup) (covers : ∀ x : X, x ∈ l) :
    Fin l.length ≃ X :=
  Equiv.ofBijective l.get
    ⟨fun i j h => Fin.ext (nodup.getElem_inj_iff.mp (by simpa only [List.get_eq_getElem] using h)),
      fun x => by
        obtain ⟨i, hi⟩ := List.get_of_mem (covers x)
        exact ⟨i, hi⟩⟩

private theorem conjugacyAlignMapRows (q : Perm X) (a b : List (List X))
    (lengths : a.map List.length = b.map List.length)
    (flat : a.flatten.map q = b.flatten) :
    a.map (List.map q) = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons b bs => simp at lengths
  | cons a as ih =>
    cases b with
    | nil => simp at lengths
    | cons b bs =>
      have hl : a.length = b.length := (List.cons.inj lengths).1
      have ht : as.map List.length = bs.map List.length := (List.cons.inj lengths).2
      have eq : a.map q ++ as.flatten.map q = b ++ bs.flatten := by
        simpa [List.flatten_cons, List.map_append] using flat
      obtain ⟨head, tail⟩ := List.append_inj eq (by simpa only [List.length_map] using hl)
      rw [List.map_cons, head, ih bs ht tail]

variable [DecidableEq X]

/-- Align the written cycles slot by slot. Fixed points occur as singleton rows. -/
theorem conjugacyByAligningWrittenRows
    (a b : List (List X))
    (na : a.flatten.Nodup) (nb : b.flatten.Nodup)
    (ca : ∀ x : X, x ∈ a.flatten) (cb : ∀ x : X, x ∈ b.flatten)
    (lengths : a.map List.length = b.map List.length)
    (rowsA : ∀ w ∈ a, w.Nodup) :
    ∃ q : Perm X, a.map (List.map q) = b ∧
      q * (a.map List.formPerm).prod * q⁻¹ = (b.map List.formPerm).prod := by
  have sameNumber : a.flatten.length = b.flatten.length := by
    simpa only [List.length_flatten] using congrArg List.sum lengths
  let f := conjugacyFlatRows a.flatten na ca
  let g := conjugacyFlatRows b.flatten nb cb
  let q := f.symm.trans ((finCongr sameNumber).trans g)
  have flat : a.flatten.map q = b.flatten := by
    apply List.ext_getElem
    · simpa only [List.length_map] using sameNumber
    · intro i hi hj
      rw [List.getElem_map]
      let z : Fin a.flatten.length := ⟨i, by simpa only [List.length_map] using hi⟩
      change q (f z) = g ⟨i,hj⟩
      simp only [q, Equiv.trans_apply, Equiv.symm_apply_apply]
      rfl
  have rows := conjugacyAlignMapRows q a b lengths flat
  refine ⟨q, rows, ?_⟩
  rw [conjugacyRelabelWholeWord q a rowsA, ← rows, List.map_map]
  rfl

end WrittenRows

end

section

open Equiv Equiv.Perm

section CompleteInvariant

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem conjugacySameTypeBySlotAlignment (p q : Perm X) (same : p.cycleType = q.cycleType) :
    ∃ a b : List (List X), ∃ s : Perm X,
      a.map List.length = b.map List.length ∧
      (a.map List.formPerm).prod = p ∧ (b.map List.formPerm).prod = q ∧
      a.map (List.map s) = b ∧ s * p * s⁻¹ = q := by
  obtain ⟨a, aProd, aRows, aNodup, aCover, aLengths⟩ := conjugacyWrittenRowsCoverPermutation p
  obtain ⟨b₀, bProd, bRows, bNodup, bCover, bLengths⟩ := conjugacyWrittenRowsCoverPermutation q
  have full : p.partition.parts = q.partition.parts := by
    rw [Perm.parts_partition, Perm.parts_partition, same, ← p.sum_cycleType, ← q.sum_cycleType, same]
  have equal : ((a.map List.length : List ℕ) : Multiset ℕ) = b₀.map List.length :=
    aLengths.trans (full.trans bLengths.symm)
  obtain ⟨b, reorder, lengths⟩ := conjugacyMatchByLength a b₀ equal
  have aPair : a.Pairwise List.Disjoint := (List.nodup_flatten.mp aNodup).2
  have bPair : b₀.Pairwise List.Disjoint := (List.nodup_flatten.mp bNodup).2
  have prodSame : (b.map List.formPerm).prod = q := by
    rw [← bProd, ← List.Perm.prod_eq' (reorder.map List.formPerm)]
    rw [List.pairwise_map]
    apply bPair.imp
    intro l w dj
    apply Perm.Disjoint.commute
    intro x
    by_cases h : x ∈ l
    · exact Or.inr (List.formPerm_apply_of_notMem (List.disjoint_left.mp dj h))
    · exact Or.inl (List.formPerm_apply_of_notMem h)
  obtain ⟨s, maps, eq⟩ := conjugacyByAligningWrittenRows a b aNodup
    (reorder.flatten.nodup_iff.mp bNodup) aCover (fun x => reorder.flatten.mem_iff.mp (bCover x))
    lengths aRows
  exact ⟨a, b, s, lengths, aProd, prodSame, maps, by rwa [aProd, prodSame] at eq⟩

theorem conjugacyIffSameCycleType (p q : Perm X) : IsConj p q ↔ p.cycleType = q.cycleType := by
  constructor
  · intro h
    obtain ⟨s, rfl⟩ := isConj_iff.mp h
    exact (conjugacyRelabelPreservesType s p).symm
  · intro h
    obtain ⟨_, _, s, _, _, _, _, eq⟩ := conjugacySameTypeBySlotAlignment p q h
    exact isConj_iff.mpr ⟨s, eq⟩

end CompleteInvariant

end

section

open Equiv Equiv.Perm
open Arche.Lessons.Permutations.OrderAndCycleType

section ClassesAndPartitions

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] in
private theorem conjugacyOneRowWordDisjoint {l w : List X} (h : l.Disjoint w) :
    l.formPerm.Disjoint w.formPerm := by
  intro x
  by_cases hx : x ∈ l
  · exact Or.inr (List.formPerm_apply_of_notMem (List.disjoint_left.mp h hx))
  · exact Or.inl (List.formPerm_apply_of_notMem hx)

theorem conjugacyCycleTypeOfWrittenBlocks (rows : List (List X)) (d : rows.Pairwise List.Disjoint)
    (nodup : ∀ l ∈ rows, l.Nodup) :
    (rows.map List.formPerm).prod.cycleType =
      ((rows.map List.length : List ℕ) : Multiset ℕ).filter (fun k => 2 ≤ k) := by
  induction rows with
  | nil => simp
  | cons l rows ih =>
    obtain ⟨hl, dr⟩ := List.pairwise_cons.mp d
    have nd := nodup l List.mem_cons_self
    have head : l.formPerm.Disjoint (rows.map List.formPerm).prod := by
      apply Perm.disjoint_prod_right
      intro c hc
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
      exact conjugacyOneRowWordDisjoint (hl w hw)
    change (l.formPerm * (rows.map List.formPerm).prod).cycleType =
      (l.length ::ₘ (rows.map List.length : List ℕ)).filter (fun k => 2 ≤ k)
    rw [head.cycleType_mul, ih dr (fun w hw => nodup w (List.mem_cons_of_mem _ hw))]
    by_cases large : 2 ≤ l.length
    · have h := List.isCycle_formPerm nd large
      have card : l.formPerm.supportFinset.card = l.length := by
        rw [List.supportFinset_formPerm_of_nodup l nd (fun x hx => by simp [hx] at large),
          List.card_toFinset, List.dedup_eq_self.mpr nd]
      rw [h.cycleType, card, Multiset.filter_cons_of_pos _ large, Multiset.singleton_add]
    · have small : l.formPerm = 1 := (List.formPerm_eq_one_iff l nd).mpr (by omega)
      rw [small, Perm.cycleType_one, zero_add, Multiset.filter_cons_of_neg _ large]

/-- Cut a consecutive list into the prescribed blocks before reading them as disjoint cycles. -/
theorem conjugacyConsecutiveBlockPartition (shape : Nat.Partition (Fintype.card X)) :
    ∃ p : Perm X, p.partition = shape := by
  obtain ⟨lengths, hlengths⟩ := Quotient.exists_rep shape.parts
  have sum : lengths.sum = Fintype.card X := by
    change ((lengths : List ℕ) : Multiset ℕ).sum = Fintype.card X
    exact (congrArg Multiset.sum hlengths).trans shape.parts_sum
  obtain ⟨rows, hrows, nodup, dj⟩ := List.exists_pw_disjoint_with_card (α := X) sum.le
  let p := (rows.map List.formPerm).prod
  have type : p.cycleType = shape.parts.filter (fun k => 2 ≤ k) := by
    rw [conjugacyCycleTypeOfWrittenBlocks rows dj nodup, hrows]
    exact congrArg (Multiset.filter (fun k => 2 ≤ k)) hlengths
  refine ⟨p, Nat.Partition.ext ?_⟩
  apply orderCycleTypePartsFromWeightAndNonones
  · exact fun _ h => p.partition.parts_pos h
  · exact fun _ h => shape.parts_pos h
  · exact p.partition.parts_sum.trans shape.parts_sum.symm
  · rwa [Perm.filter_parts_partition_eq_cycleType]

private theorem conjugacyFullTypeEquality (p q : Perm X) :
    p.partition = q.partition ↔ p.cycleType = q.cycleType := by
  constructor
  · intro h
    rw [← Perm.filter_parts_partition_eq_cycleType, ← Perm.filter_parts_partition_eq_cycleType, h]
  · intro h
    apply Nat.Partition.ext
    rw [Perm.parts_partition, Perm.parts_partition, ← p.sum_cycleType, ← q.sum_cycleType, h]

private def conjugacyClassPartition :
    ConjClasses (Perm X) → Nat.Partition (Fintype.card X) :=
  Quotient.lift Perm.partition (by
    intro p q h
    apply (conjugacyFullTypeEquality _ _).mpr
    exact (conjugacyIffSameCycleType p q).mp h)

noncomputable def conjugacyClassesByPartitions :
    ConjClasses (Perm X) ≃ Nat.Partition (Fintype.card X) :=
  Equiv.ofBijective conjugacyClassPartition (by
    constructor
    · intro a b heq
      obtain ⟨p, rfl⟩ := ConjClasses.exists_rep a
      obtain ⟨q, rfl⟩ := ConjClasses.exists_rep b
      apply ConjClasses.mk_eq_mk_iff_isConj.mpr
      exact (conjugacyIffSameCycleType p q).mpr ((conjugacyFullTypeEquality _ _).mp heq)
    · intro shape
      obtain ⟨p, hp⟩ := conjugacyConsecutiveBlockPartition (X := X) shape
      exact ⟨ConjClasses.mk p, hp⟩)

theorem conjugacyClassNumberIsPartitionNumber (n : ℕ) :
    Nat.card (ConjClasses (Perm (Fin n))) = Nat.card (Nat.Partition n) := by
  rw [Nat.card_congr (conjugacyClassesByPartitions (X := Fin n)), Fintype.card_fin]

end ClassesAndPartitions

end

section

/-- List all possible ordered spellings of a partition, choosing its positive first part. -/
private def conjugacyPartitionRows : ℕ → ℕ → List (List ℕ)
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | fuel + 1, n + 1 => (List.range (n + 1)).flatMap fun k =>
    (conjugacyPartitionRows fuel (n - k)).map fun tail => (k + 1) :: tail

private theorem conjugacyPartitionRowsIncludes (w : List ℕ)
    (positive : ∀ a ∈ w, 0 < a) (fuel : ℕ) (fits : w.length ≤ fuel) :
    w ∈ conjugacyPartitionRows fuel w.sum := by
  induction w generalizing fuel with
  | nil => cases fuel <;> simp [conjugacyPartitionRows]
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
        rw [hs, conjugacyPartitionRows, List.mem_flatMap]
        refine ⟨k, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨w, ?_, rfl⟩⟩
        simpa using ih tailpos fuel hlength

private theorem conjugacyPartitionRowsLengthLeSum (w : List ℕ) (positive : ∀ a ∈ w, 0 < a) :
    w.length ≤ w.sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have ha := positive a List.mem_cons_self
    have hw := ih (fun b h => positive b (List.mem_cons_of_mem _ h))
    simp
    omega


private theorem conjugacyPartitionRowsValid (fuel n : ℕ) {w : List ℕ}
    (mem : w ∈ conjugacyPartitionRows fuel n) :
    w.sum = n ∧ ∀ x ∈ w, 0 < x := by
  induction fuel generalizing n w with
  | zero =>
    cases n with
    | zero => simp [conjugacyPartitionRows] at mem; simp [mem]
    | succ n => simp [conjugacyPartitionRows] at mem
  | succ fuel ih =>
    cases n with
    | zero => simp [conjugacyPartitionRows] at mem; simp [mem]
    | succ n =>
      rw [conjugacyPartitionRows, List.mem_flatMap] at mem
      obtain ⟨k, hk, h⟩ := mem
      have klt := List.mem_range.mp hk
      obtain ⟨xs, hs, rfl⟩ := List.mem_map.mp h
      obtain ⟨sum, pos⟩ := ih (n-k) hs
      constructor
      · simp only [List.sum_cons, sum]; omega
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · exact pos x hx

private def conjugacyPartCounts (n : ℕ) (w : List ℕ) : List ℕ :=
  (List.range (n+1)).map fun k => w.count k

def conjugacyPartitionCatalogue (n : ℕ) : Finset (List ℕ) :=
  (conjugacyPartitionRows n n).toFinset.image (conjugacyPartCounts n)

private noncomputable def conjugacyPartitionCatalogueEquiv (n : ℕ) :
    Nat.Partition n ≃ (conjugacyPartitionCatalogue n) := by
  let signature (p : Nat.Partition n) := (List.range (n+1)).map p.parts.count
  have rep (p : Nat.Partition n) (w : List ℕ) (hw : (w : Multiset ℕ) = p.parts) :
      signature p = conjugacyPartCounts n w := by
    simp only [signature, conjugacyPartCounts, ← hw, Multiset.coe_count]
  have present (p : Nat.Partition n) : signature p ∈ conjugacyPartitionCatalogue n := by
    obtain ⟨w, hw⟩ := Quotient.exists_rep p.parts
    have pos : ∀ a ∈ w, 0 < a := fun a ha => p.parts_pos (hw ▸ ha)
    have size : w.sum = n := (congrArg Multiset.sum hw).trans p.parts_sum
    have h := conjugacyPartitionRowsIncludes w pos n ((size ▸ conjugacyPartitionRowsLengthLeSum w pos))
    rw [size] at h
    exact Finset.mem_image.mpr ⟨w, List.mem_toFinset.mpr h, (rep p w hw).symm⟩
  let f (p : Nat.Partition n) : (conjugacyPartitionCatalogue n) := ⟨signature p, present p⟩
  apply Equiv.ofBijective f
  constructor
  · intro p q eq
    have same := congrArg Subtype.val eq
    apply Nat.Partition.ext
    apply Multiset.ext.mpr
    intro k
    by_cases small : k ≤ n
    · have h := congrArg (fun w : List ℕ => w[k]?) same
      have index : k < (List.range (n+1)).length := by simp; omega
      change ((List.range (n+1)).map p.parts.count)[k]? =
        ((List.range (n+1)).map q.parts.count)[k]? at h
      simpa only [List.getElem?_map, List.getElem?_eq_getElem index, List.getElem_range,
        Option.map_some, Option.some.injEq] using h
    · have none (u : Nat.Partition n) : k ∉ u.parts := fun hk =>
        small ((Multiset.le_sum_of_mem hk).trans_eq u.parts_sum)
      rw [Multiset.count_eq_zero.mpr (none p), Multiset.count_eq_zero.mpr (none q)]
  · rintro ⟨v,hv⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    have good := conjugacyPartitionRowsValid n n (List.mem_toFinset.mp hw)
    let p : Nat.Partition n := ⟨w, fun hx => good.2 _ hx, good.1⟩
    exact ⟨p, Subtype.ext (rep p w rfl)⟩

private theorem conjugacyPartitionCatalogueCard (n : ℕ) :
    (conjugacyPartitionCatalogue n).card = Fintype.card (Nat.Partition n) := by
  rw [← Fintype.card_coe]
  exact (Fintype.card_congr (conjugacyPartitionCatalogueEquiv n)).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem conjugacyPartitionNumbersThroughEight :
    Fintype.card (Nat.Partition 1) = 1 ∧ Fintype.card (Nat.Partition 2) = 2 ∧
    Fintype.card (Nat.Partition 3) = 3 ∧ Fintype.card (Nat.Partition 4) = 5 ∧
    Fintype.card (Nat.Partition 5) = 7 ∧ Fintype.card (Nat.Partition 6) = 11 ∧
    Fintype.card (Nat.Partition 7) = 15 ∧ Fintype.card (Nat.Partition 8) = 22 := by
  simp only [← conjugacyPartitionCatalogueCard]
  decide

end

section

open Equiv Equiv.Perm

section CentralizerByClassSize

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem conjugacyClassIsSameType (p : Perm X) :
    conjugatesOf p = {q : Perm X | q.cycleType = p.cycleType} := by
  ext q
  exact (conjugacyIffSameCycleType p q).trans eq_comm

theorem conjugacyClassIndexSameType (p : Perm X) :
    (Subgroup.centralizer ({p} : Set (Perm X))).index =
      Nat.card {q : Perm X // q.cycleType = p.cycleType} := by
  rw [Subgroup.index_centralizer_eq_ncard, conjugacyClassIsSameType]
  rfl

/-- Proof B counts the same conjugacy class as a group index and as a cycle-type fibre. -/
theorem conjugacyCentralizerByClassSize (p : Perm X) (denominator : ℕ)
    (count : Nat.card {q : Perm X // q.cycleType = p.cycleType} * denominator =
      (Fintype.card X).factorial) :
    Nat.card (Subgroup.centralizer ({p} : Set (Perm X))) = denominator := by
  let C := Subgroup.centralizer ({p} : Set (Perm X))
  have cosets := C.index_mul_card
  rw [Nat.card_perm, Nat.card_eq_fintype_card (α := X)] at cosets
  rw [← conjugacyClassIndexSameType p] at count
  have pos : 0 < C.index := C.index_pos
  exact Nat.mul_left_cancel pos (cosets.trans count.symm)

end CentralizerByClassSize

end

section

open Equiv Equiv.Perm
open Arche.Lessons.Permutations.OrderAndCycleType

section CoprimePowers

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
theorem conjugacyReduceCoprimeExponent (p : Perm X) (k : ℤ)
    (coprime : Int.gcd (orderOf p) k = 1) (nonidentity : p ≠ 1) :
    let r := k % (orderOf p : ℤ)
    0 < r ∧ r < orderOf p ∧ (p ^ k : Perm X) = p ^ r ∧
      Int.gcd (orderOf p) r = 1 := by
  intro r
  let m : ℤ := orderOf p
  have pos : 0 < m := by dsimp [m]; exact_mod_cast orderOf_pos p
  have n1 : orderOf p ≠ 1 := mt orderOf_eq_one_iff.mp nonidentity
  have low : 0 ≤ r := Int.emod_nonneg _ pos.ne'
  have high : r < m := Int.emod_lt_of_pos _ pos
  have hr : m.gcd r = 1 := by
    rw [Int.gcd_comm, Int.gcd_emod, Int.gcd_comm]
    exact coprime
  have rne : r ≠ 0 := by
    intro hz
    rw [hz, Int.gcd_zero_right] at hr
    exact n1 (by simpa [m] using hr)
  have he : (p ^ k : Perm X) = p ^ r := by
    apply orderOf_dvd_sub_iff_zpow_eq_zpow.mp
    refine ⟨k / m, ?_⟩
    have div : r + m * (k / m) = k := Int.emod_add_mul_ediv k m
    change k - r = m * (k / m)
    calc
      k - r = (r + m * (k / m)) - r := congrArg (fun x => x-r) div.symm
      _ = _ := by abel
  exact ⟨lt_of_le_of_ne low (Ne.symm rne), high, he, hr⟩

private theorem conjugacyExpandCoprimePart (p : Perm X) (k : ℤ)
    (coprime : Int.gcd (orderOf p) k = 1)
    (ℓ : ℕ) (member : ℓ ∈ p.cycleType) : orderCycleTypeExpandMoved k ℓ = {ℓ} := by
  have nat : (orderOf p).Coprime k.natAbs :=
    Nat.coprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_eq_natAbs_gcd_natAbs] using coprime)
  have byLength : ℓ.Coprime k.natAbs := nat.coprime_dvd_left (Perm.dvd_of_mem_cycleType member)
  have gcdOne : orderCycleTypeGcd ℓ k = 1 := by
    simpa [orderCycleTypeGcd, Int.gcd_eq_natAbs_gcd_natAbs] using byLength.gcd_eq_one
  have width : orderCycleTypeBlockLength ℓ k = ℓ := by simp [orderCycleTypeBlockLength, gcdOne]
  simp [orderCycleTypeExpandMoved, orderCycleTypeExpandLength, gcdOne, width,
    Perm.one_lt_of_mem_cycleType member]

theorem conjugacyCoprimePowersSameType (p : Perm X) (k : ℤ)
    (coprime : Int.gcd (orderOf p) k = 1) : (p ^ k).cycleType = p.cycleType := by
  by_cases ident : p = 1
  · simp [ident]
  · obtain ⟨_, _, eq, cop⟩ := conjugacyReduceCoprimeExponent p k coprime ident
    let r := k % (orderOf p : ℤ)
    rw [eq, orderCycleTypePowerDecomposition]
    change p.cycleType.bind (orderCycleTypeExpandMoved r) = p.cycleType
    calc
      _ = p.cycleType.bind (fun ℓ => {ℓ}) :=
        Multiset.bind_congr fun ℓ h => conjugacyExpandCoprimePart p r cop ℓ h
      _ = _ := by rw [Multiset.bind_singleton, Multiset.map_id']

theorem conjugacyCoprimePowers (p : Perm X) (k : ℤ)
    (coprime : Int.gcd (orderOf p) k = 1) : IsConj p (p ^ k) :=
  (conjugacyIffSameCycleType p (p ^ k)).mpr (conjugacyCoprimePowersSameType p k coprime).symm

theorem conjugacyEveryPermutationConjugateToInverse (p : Perm X) : IsConj p p⁻¹ := by
  simpa only [zpow_neg_one] using conjugacyCoprimePowers p (-1) (by simp)

end CoprimePowers

end

section

open Equiv Equiv.Perm
open Arche.Lessons.Permutations.OrderAndCycleType

section ReverseWrittenCycles

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem conjugacyByReversingEveryWrittenCycle (p : Perm X) :
    ∃ a : List (List X), ∃ q : Perm X, q ^ 2 = 1 ∧ a.map (List.map q) = a.map List.reverse ∧
      (a.map List.formPerm).prod = p ∧ q * p * q⁻¹ = p⁻¹ := by
  obtain ⟨a, prod, rows, nd, cover, _⟩ := conjugacyWrittenRowsCoverPermutation p
  let b := a.map List.reverse
  have general (rows : List (List X)) : rows.flatten.Perm (rows.map List.reverse).flatten := by
    induction rows with
    | nil => exact List.Perm.refl _
    | cons l ls ih =>
      change (l ++ ls.flatten).Perm (l.reverse ++ (ls.map List.reverse).flatten)
      exact (List.reverse_perm l).symm.append ih
  have flat : a.flatten.Perm b.flatten := general a
  have coverB (x : X) : x ∈ b.flatten := flat.mem_iff.mp (cover x)
  obtain ⟨q, mapRows, relation⟩ := conjugacyByAligningWrittenRows a b nd
    (flat.nodup_iff.mp nd) cover coverB (by simp [b, List.map_map, Function.comp_def]) rows
  have mapOne (l : List X) (hl : l ∈ a) : l.map q = l.reverse := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    have e := congrArg (fun w : List (List X) => w[i]?) mapRows
    simpa [b, List.getElem?_map, List.getElem?_eq_getElem hi] using e
  have involution : q ^ 2 = 1 := by
    apply Equiv.ext
    intro x
    obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp (cover x)
    have h := mapOne l hl
    have back : l.map (fun x => q (q x)) = l := by
      change l.map ((↑q : X → X) ∘ (↑q : X → X)) = l
      rw [← List.map_map, h, List.map_reverse, h, List.reverse_reverse]
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have eq := congrArg (fun xs : List X => xs[i]?) back
    have val : q (q l[i]) = l[i] := by
      simpa only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq] using eq
    exact val
  have disjoint : (a.map List.formPerm).Pairwise Perm.Disjoint := by
    rw [List.pairwise_map]
    apply (List.nodup_flatten.mp nd).2.imp
    intro l w dj x
    by_cases h : x ∈ l
    · exact Or.inr (List.formPerm_apply_of_notMem (List.disjoint_left.mp dj h))
    · exact Or.inl (List.formPerm_apply_of_notMem h)
  have inverse : (b.map List.formPerm).prod = p⁻¹ := by
    rw [← prod, ← zpow_neg_one, orderCycleTypePowerDisjointProduct _ disjoint]
    simp only [b, List.map_map, Function.comp_def, List.formPerm_reverse, zpow_neg_one]
  rw [prod, inverse] at relation
  exact ⟨a, q, involution, mapRows, prod, relation⟩

end ReverseWrittenCycles

end

section

section NamedAlignments

open Equiv

private abbrev conjNamedWord {n : ℕ} (entries : List (Fin n)) : Perm (Fin n) := entries.formPerm

private abbrev conjNamedAt {n : ℕ} (byP p : Perm (Fin n)) : Perm (Fin n) := byP * p * byP⁻¹

private def conjNamedTau : Perm (Fin 5) := conjNamedWord [0,1,2] * conjNamedWord [3,4]
private def conjNamedSigma : Perm (Fin 5) := conjNamedWord [0,3] * conjNamedWord [1,4,2]
private def conjNamedSwap : Perm (Fin 5) := conjNamedWord [0,1]

theorem conjNamedFirstOpeningTable (i : Fin 5) :
    conjNamedSigma i = (![3,4,1,0,2] : Fin 5 → Fin 5) i ∧
    conjNamedSigma⁻¹ i = (![3,2,4,0,1] : Fin 5 → Fin 5) i ∧
    conjNamedTau (conjNamedSigma⁻¹ i) = (![4,0,3,1,2] : Fin 5 → Fin 5) i ∧
    conjNamedAt conjNamedSigma conjNamedTau i = (![2,3,0,4,1] : Fin 5 → Fin 5) i := by
  revert i
  decide

theorem conjNamedSecondOpeningTable (i : Fin 5) :
    conjNamedSwap⁻¹ i = (![1,0,2,3,4] : Fin 5 → Fin 5) i ∧
    conjNamedTau (conjNamedSwap⁻¹ i) = (![2,1,0,4,3] : Fin 5 → Fin 5) i ∧
    conjNamedAt conjNamedSwap conjNamedTau i = (![2,0,1,4,3] : Fin 5 → Fin 5) i := by
  revert i
  decide

theorem conjNamedOpeningCycleWords :
    conjNamedAt conjNamedSigma conjNamedTau = conjNamedWord [0,2] * conjNamedWord [1,3,4] ∧
    conjNamedAt conjNamedSwap conjNamedTau = conjNamedWord [0,2,1] * conjNamedWord [3,4] := by decide

theorem conjNamedOpeningRelabelledWords :
    ([0,1,2] : List (Fin 5)).map conjNamedSigma = [3,4,1] ∧
    ([3,4] : List (Fin 5)).map conjNamedSigma = [0,2] ∧
    (conjNamedWord [3,4,1] * conjNamedWord [0,2] : Perm (Fin 5)) =
      conjNamedWord [0,2] * conjNamedWord [1,3,4] ∧
    ([0,1,2] : List (Fin 5)).map conjNamedSwap = [1,0,2] ∧
    ([3,4] : List (Fin 5)).map conjNamedSwap = [3,4] ∧
    (conjNamedWord [1,0,2] * conjNamedWord [3,4] : Perm (Fin 5)) =
      conjNamedWord [0,2,1] * conjNamedWord [3,4] := by decide

private def conjNamedAlignmentTarget : Perm (Fin 5) := conjNamedWord [0,3,1] * conjNamedWord [2,4]

private def conjNamedAlignment (i : Fin 3) (j : Fin 2) : Perm (Fin 5) :=
  (![![conjNamedWord [1,3,2],conjNamedWord [1,3,4,2]],
      ![conjNamedWord [0,3,2],conjNamedWord [0,3,4,2]],
      ![conjNamedWord [0,1] * conjNamedWord [2,3],conjNamedWord [0,1] * conjNamedWord [2,3,4]]]
      : Fin 3 → Fin 2 → Perm (Fin 5)) i j

theorem conjNamedAlignmentImages (i : Fin 3) (j : Fin 2) :
    ([0,1,2] : List (Fin 5)).map (conjNamedAlignment i j) = ([0,3,1] : List (Fin 5)).rotate i.val ∧
    ([3,4] : List (Fin 5)).map (conjNamedAlignment i j) = ([2,4] : List (Fin 5)).rotate j.val := by
  revert i j
  decide

theorem conjNamedAlignedConjugators (i : Fin 3) (j : Fin 2) :
    conjNamedAt (conjNamedAlignment i j) conjNamedTau = conjNamedAlignmentTarget := by
  revert i j
  decide

theorem conjNamedAlignmentDistinct : Function.Injective
    (fun ij : Fin 3 × Fin 2 => conjNamedAlignment ij.1 ij.2) := by
  intro a b
  exact (by decide : ∀ a b : Fin 3 × Fin 2,
    conjNamedAlignment a.1 a.2 = conjNamedAlignment b.1 b.2 → a = b) a b

end NamedAlignments

end

section

section NamedClassSizes

open Equiv

private def conjNamedDenom {n : ℕ} (p : Perm (Fin n)) : ℕ :=
  (n - p.cycleType.sum).factorial * p.cycleType.prod *
    ∏ k ∈ p.cycleType.toFinset, (p.cycleType.count k).factorial

private theorem conjNamedDenomDeterminesSizes {n : ℕ} (p : Perm (Fin n)) :
    Nat.card (Subgroup.centralizer {p}) = conjNamedDenom p ∧
    Nat.card {q : Perm (Fin n) | IsConj p q} = n.factorial / conjNamedDenom p := by
  constructor
  · simpa only [Fintype.card_fin, conjNamedDenom] using Perm.nat_card_centralizer p
  · simpa only [Fintype.card_fin, conjNamedDenom] using Perm.card_isConj_eq p

private def conjNamedS4Representative (i : Fin 5) : Perm (Fin 4) :=
  ![1, conjNamedWord [0,1], conjNamedWord [0,1] * conjNamedWord [2,3],
    conjNamedWord [0,1,2], conjNamedWord [0,1,2,3]] i

theorem conjNamedS4ClassTable (i : Fin 5) :
    let p := conjNamedS4Representative i
    p.partition.parts = (![({1,1,1,1} : Multiset ℕ),{2,1,1},{2,2},{3,1},{4}]) i ∧
    Nat.card (Subgroup.centralizer {p}) = (![24,4,8,3,4] : Fin 5 → ℕ) i ∧
    Nat.card {q : Perm (Fin 4) | IsConj p q} = (![1,6,3,8,6] : Fin 5 → ℕ) i := by
  dsimp only
  rw [(conjNamedDenomDeterminesSizes _).1, (conjNamedDenomDeterminesSizes _).2]
  revert i
  decide

set_option maxRecDepth 8192 in
theorem conjNamedS4CompleteClassTable (p : Perm (Fin 4)) :
    ∃! i : Fin 5, p.cycleType = (conjNamedS4Representative i).cycleType := by
  have existsRow : ∀ q : Perm (Fin 4), ∃ i : Fin 5,
      q.cycleType = (conjNamedS4Representative i).cycleType := by decide
  have distinctRows : ∀ i j : Fin 5,
      (conjNamedS4Representative i).cycleType = (conjNamedS4Representative j).cycleType → i = j := by decide
  obtain ⟨i, hi⟩ := existsRow p
  exact ⟨i, hi, fun j hj => distinctRows j i (hj.symm.trans hi)⟩

theorem conjNamedS4SameRowConjugate (p q : Perm (Fin 4)) (i : Fin 5)
    (hp : p.cycleType = (conjNamedS4Representative i).cycleType)
    (hq : q.cycleType = (conjNamedS4Representative i).cycleType) : IsConj p q :=
  Perm.isConj_iff_cycleType_eq.mpr (hp.trans hq.symm)

set_option maxRecDepth 8192 in
theorem conjNamedS4ThreeDoubleTranspositions (p : Perm (Fin 4)) :
    p.cycleType = {2,2} ↔ p = conjNamedS4Representative 2 ∨
      p = conjNamedWord [0,2] * conjNamedWord [1,3] ∨ p = conjNamedWord [0,3] * conjNamedWord [1,2] := by
  revert p
  decide

private def conjNamedS6SingleSwap : Perm (Fin 6) := conjNamedWord [0,1]
private def conjNamedS6ThreeSwaps : Perm (Fin 6) :=
  conjNamedWord [0,1] * conjNamedWord [2,3] * conjNamedWord [4,5]

theorem conjNamedS6EqualSizesDistinctClasses :
    Nat.card (Subgroup.centralizer {conjNamedS6SingleSwap}) = 48 ∧
    Nat.card (Subgroup.centralizer {conjNamedS6ThreeSwaps}) = 48 ∧
    Nat.card {q : Perm (Fin 6) | IsConj conjNamedS6SingleSwap q} = 15 ∧
    Nat.card {q : Perm (Fin 6) | IsConj conjNamedS6ThreeSwaps q} = 15 ∧
    orderOf conjNamedS6SingleSwap = 2 ∧ orderOf conjNamedS6ThreeSwaps = 2 ∧
    ¬ IsConj conjNamedS6SingleSwap conjNamedS6ThreeSwaps := by
  rw [(conjNamedDenomDeterminesSizes _).1, (conjNamedDenomDeterminesSizes _).1,
    (conjNamedDenomDeterminesSizes _).2, (conjNamedDenomDeterminesSizes _).2,
    ← Perm.lcm_cycleType, ← Perm.lcm_cycleType, Perm.isConj_iff_cycleType_eq]
  decide

end NamedClassSizes

end

section

section NamedCentralizers

open Equiv

private theorem conjNamedCoverCentralizer {T : Type*} [Fintype T] {n : ℕ} (p : Perm (Fin n))
    (word : T → Perm (Fin n)) (injects : Function.Injective word)
    (commutes : ∀ t, word t * p = p * word t)
    (count : Nat.card (Subgroup.centralizer {p}) = Fintype.card T) :
    ∀ q : Perm (Fin n), q ∈ Subgroup.centralizer {p} ↔ ∃ t, word t = q := by
  let f : T → Subgroup.centralizer {p} := fun t =>
    ⟨word t, Subgroup.mem_centralizer_singleton_iff.mpr (commutes t)⟩
  have fi : Function.Injective f := fun _ _ h => injects (congrArg Subtype.val h)
  let : Fintype (Subgroup.centralizer {p}) := Fintype.ofFinite _
  have card : Fintype.card T = Fintype.card (Subgroup.centralizer {p}) := by
    rw [← Nat.card_eq_fintype_card (α := ↥(Subgroup.centralizer {p})), count]
  have onto := fi.surjective_of_finite (Fintype.equivOfCardEq card)
  intro q
  constructor
  · intro h
    obtain ⟨t, ht⟩ := onto ⟨q,h⟩
    exact ⟨t, congrArg Subtype.val ht⟩
  · rintro ⟨t, rfl⟩
    exact (f t).property

private def conjNamedD4U : Perm (Fin 4) := conjNamedWord [0,1]
private def conjNamedD4V : Perm (Fin 4) := conjNamedWord [2,3]
private def conjNamedD4W : Perm (Fin 4) := conjNamedWord [0,2] * conjNamedWord [1,3]
private def conjNamedD4R : Perm (Fin 4) := conjNamedWord [0,2,1,3]
private def conjNamedD4Center : Perm (Fin 4) := conjNamedD4U * conjNamedD4V

abbrev ConjNamedD4Centralizer := Subgroup.centralizer ({conjNamedD4Center} : Set (Perm (Fin 4)))

private def conjNamedD4Grouped (t : Fin 2 × Fin 2 × Fin 2) : Perm (Fin 4) :=
  conjNamedD4U ^ t.1.val * conjNamedD4V ^ t.2.1.val * conjNamedD4W ^ t.2.2.val

theorem conjNamedD4CentralizerGrouped (q : Perm (Fin 4)) :
    q ∈ ConjNamedD4Centralizer ↔ ∃ t : Fin 2 × Fin 2 × Fin 2, conjNamedD4Grouped t = q := by
  have count : Nat.card ConjNamedD4Centralizer = Fintype.card (Fin 2 × Fin 2 × Fin 2) := by
    rw [(conjNamedDenomDeterminesSizes _).1, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    decide
  exact conjNamedCoverCentralizer _ _
    (fun a b => (by decide : ∀ a b, conjNamedD4Grouped a = conjNamedD4Grouped b → a = b) a b)
    (by decide) count q

theorem conjNamedD4SecondRowProducts :
    conjNamedAt conjNamedD4W conjNamedD4U = conjNamedD4V ∧
    conjNamedD4W ^ 2 = 1 ∧
    conjNamedD4U * conjNamedD4W = conjNamedD4R ∧
    conjNamedD4V * conjNamedD4W = conjNamedD4R⁻¹ ∧
    conjNamedD4U * conjNamedD4V * conjNamedD4W = conjNamedWord [0,3] * conjNamedWord [1,2] := by decide

theorem conjNamedD4GeneratingRelations :
    orderOf conjNamedD4R = 4 ∧ conjNamedD4U ^ 2 = 1 ∧
    conjNamedAt conjNamedD4U conjNamedD4R = conjNamedWord [1,2,0,3] ∧
    conjNamedWord [1,2,0,3] = conjNamedD4R⁻¹ := by
  rw [← Perm.lcm_cycleType]
  decide

private def conjNamedD4Poly : DihedralGroup 4 → Perm (Fin 4)
  | .r i => conjNamedD4R ^ i.val
  | .sr i => conjNamedD4U * conjNamedD4R ^ i.val

private def conjNamedD4Hom : DihedralGroup 4 →* ConjNamedD4Centralizer where
  toFun t := ⟨conjNamedD4Poly t, Subgroup.mem_centralizer_singleton_iff.mpr
    ((by decide : ∀ t, conjNamedD4Poly t * conjNamedD4Center = conjNamedD4Center * conjNamedD4Poly t) t)⟩
  map_one' := Subtype.ext (by decide)
  map_mul' x y := Subtype.ext
    ((by decide : ∀ x y, conjNamedD4Poly (x * y) = conjNamedD4Poly x * conjNamedD4Poly y) x y)

noncomputable def conjNamedD4CentralizerIso : DihedralGroup 4 ≃* ConjNamedD4Centralizer := by
  have injects : Function.Injective conjNamedD4Hom := by
    intro x y he
    exact (by decide : ∀ a b, conjNamedD4Poly a = conjNamedD4Poly b → a = b) x y
      (congrArg Subtype.val he)
  let : Fintype ConjNamedD4Centralizer := Fintype.ofFinite _
  have cards : Fintype.card (DihedralGroup 4) = Fintype.card ConjNamedD4Centralizer := by
    rw [DihedralGroup.card, ← Nat.card_eq_fintype_card, (conjNamedDenomDeterminesSizes _).1]
    decide
  exact MulEquiv.ofBijective conjNamedD4Hom
    ⟨injects, injects.surjective_of_finite (Fintype.equivOfCardEq cards)⟩

private def conjNamedS6A : Perm (Fin 6) := conjNamedWord [0,1,2]
private def conjNamedS6B : Perm (Fin 6) := conjNamedWord [3,4,5]
private def conjNamedS6W : Perm (Fin 6) := conjNamedWord [0,3] * conjNamedWord [1,4] * conjNamedWord [2,5]
private def conjNamedS6Product : Perm (Fin 6) := conjNamedS6A * conjNamedS6B
private def conjNamedS6Grouped (t : Fin 3 × Fin 3 × Fin 2) : Perm (Fin 6) :=
  conjNamedS6A ^ t.1.val * conjNamedS6B ^ t.2.1.val * conjNamedS6W ^ t.2.2.val

set_option maxRecDepth 8192 in
theorem conjNamedS6CentralizerGrouped (q : Perm (Fin 6)) :
    q ∈ Subgroup.centralizer {conjNamedS6Product} ↔
      ∃ t : Fin 3 × Fin 3 × Fin 2, conjNamedS6Grouped t = q := by
  have count : Nat.card (Subgroup.centralizer {conjNamedS6Product}) = Fintype.card (Fin 3 × Fin 3 × Fin 2) := by
    rw [(conjNamedDenomDeterminesSizes _).1, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    decide
  exact conjNamedCoverCentralizer _ _
    (fun a b => (by decide : ∀ a b, conjNamedS6Grouped a = conjNamedS6Grouped b → a = b) a b)
    (by decide) count q

theorem conjNamedS6CentralizerSwap :
    conjNamedAt conjNamedS6W conjNamedS6A = conjNamedS6B ∧
    conjNamedS6W ^ 2 = 1 ∧ conjNamedS6W * conjNamedS6A ≠ conjNamedS6A * conjNamedS6W := by decide

private def conjNamedS7A : Perm (Fin 7) := conjNamedWord [0,1,2]
private def conjNamedS7B : Perm (Fin 7) := conjNamedWord [3,4,5,6]
private def conjNamedS7Product : Perm (Fin 7) := conjNamedS7A * conjNamedS7B

set_option maxRecDepth 8192 in
theorem conjNamedS7CentralizerAndClass :
    orderOf conjNamedS7Product = 12 ∧ conjNamedS7Product ^ 4 = conjNamedS7A ∧
    conjNamedS7Product ^ 9 = conjNamedS7B ∧
    Nat.card (Subgroup.centralizer {conjNamedS7Product}) = 12 ∧
    Nat.card {q : Perm (Fin 7) | IsConj conjNamedS7Product q} = 420 := by
  rw [(conjNamedDenomDeterminesSizes _).1, (conjNamedDenomDeterminesSizes _).2, ← Perm.lcm_cycleType]
  decide

theorem conjNamedS7CentralizerSeparate (q : Perm (Fin 7)) :
    q ∈ Subgroup.centralizer {conjNamedS7Product} ↔
      ∃ i : Fin 3, ∃ j : Fin 4, conjNamedS7A ^ i.val * conjNamedS7B ^ j.val = q := by
  let word (t : Fin 3 × Fin 4) := conjNamedS7A ^ t.1.val * conjNamedS7B ^ t.2.val
  have count : Nat.card (Subgroup.centralizer {conjNamedS7Product}) = Fintype.card (Fin 3 × Fin 4) := by
    rw [conjNamedS7CentralizerAndClass.2.2.2.1, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have result := conjNamedCoverCentralizer conjNamedS7Product word
    (fun a b => (by decide : ∀ a b, word a = word b → a = b) a b)
    (by decide) count q
  exact result.trans ⟨fun ⟨⟨i,j⟩, h⟩ => ⟨i,j,h⟩, fun ⟨i,j,h⟩ => ⟨(i,j),h⟩⟩

theorem conjNamedS7CentralizerCyclic :
    Subgroup.centralizer {conjNamedS7Product} = Subgroup.zpowers conjNamedS7Product := by
  apply le_antisymm _ (Subgroup.zpowers_le_centralizer_singleton _)
  intro q hq
  obtain ⟨i,j,rfl⟩ := (conjNamedS7CentralizerSeparate q).mp hq
  rw [← conjNamedS7CentralizerAndClass.2.1, ← conjNamedS7CentralizerAndClass.2.2.1]
  exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _) _)
    (Subgroup.pow_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _) _)

end NamedCentralizers

end

section

section NamedConjugatorLinks

open Equiv

private def conjNamedConjugatorCosetEquiv {n : ℕ} (p r g : Perm (Fin n))
    (hg : conjNamedAt g p = r) :
    Subgroup.centralizer ({p} : Set (Perm (Fin n))) ≃ {q : Perm (Fin n) // conjNamedAt q p = r} where
  toFun c := ⟨g * c.val, by
    have hc := (Subgroup.mem_centralizer_singleton_iff.mp c.property).eq
    show (g * c.val) * p * (g * c.val)⁻¹ = r
    calc (g * c.val) * p * (g * c.val)⁻¹ = g * (c.val * p) * c.val⁻¹ * g⁻¹ := by
            simp only [mul_inv_rev, mul_assoc]
        _ = g * p * g⁻¹ := by rw [hc]; simp [mul_assoc]
        _ = r := hg⟩
  invFun q := ⟨g⁻¹ * q.val, Subgroup.mem_centralizer_singleton_iff.mpr (by
    show (g⁻¹ * q.val) * p = p * (g⁻¹ * q.val)
    have hq : q.val * p = r * q.val := (mul_inv_eq_iff_eq_mul.mp q.property)
    have hgp : g⁻¹ * r = p * g⁻¹ := by rw [← hg]; simp [mul_assoc]
    calc (g⁻¹ * q.val) * p = g⁻¹ * (q.val * p) := mul_assoc _ _ _
      _ = (g⁻¹ * r) * q.val := by rw [hq, mul_assoc]
      _ = p * (g⁻¹ * q.val) := by rw [hgp, mul_assoc])⟩
  left_inv c := Subtype.ext (by simp)
  right_inv q := Subtype.ext (by simp)

theorem conjNamedTauCentralizerCard : Nat.card (Subgroup.centralizer {conjNamedTau}) = 6 := by
  rw [(conjNamedDenomDeterminesSizes _).1]
  decide

theorem conjNamedAllAlignments (q : Perm (Fin 5)) :
    conjNamedAt q conjNamedTau = conjNamedAlignmentTarget ↔
    ∃ i : Fin 3, ∃ j : Fin 2, conjNamedAlignment i j = q := by
  let Target := {q : Perm (Fin 5) // conjNamedAt q conjNamedTau = conjNamedAlignmentTarget}
  let f : Fin 3 × Fin 2 → Target := fun ij => ⟨conjNamedAlignment ij.1 ij.2, conjNamedAlignedConjugators _ _⟩
  have hf : Function.Injective f := fun _ _ h => conjNamedAlignmentDistinct (congrArg Subtype.val h)
  let : Fintype Target := Fintype.ofFinite _
  have size := Nat.card_congr (conjNamedConjugatorCosetEquiv _ _ _ (conjNamedAlignedConjugators 0 0))
  have eqCard : Fintype.card (Fin 3 × Fin 2) = Fintype.card Target := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact (size.symm.trans conjNamedTauCentralizerCard).symm
  have surj := hf.surjective_of_finite (Fintype.equivOfCardEq eqCard)
  constructor
  · intro h
    obtain ⟨⟨i,j⟩, h⟩ := surj ⟨q,h⟩
    exact ⟨i,j,congrArg Subtype.val h⟩
  · rintro ⟨i,j,rfl⟩
    exact conjNamedAlignedConjugators i j

theorem conjNamedConjugatorsNeverUnique {n : ℕ} (large : 2 ≤ n) (p r g : Perm (Fin n))
    (hg : conjNamedAt g p = r) :
    ∃ q : Perm (Fin n), q ≠ g ∧ conjNamedAt q p = r := by
  let e := conjNamedConjugatorCosetEquiv p r g hg
  obtain ⟨u, up, hu⟩ : ∃ u : Perm (Fin n), u ∈ Subgroup.centralizer {p} ∧ u ≠ 1 := by
    by_cases h : p = 1
    · let i : Fin n := ⟨0, by omega⟩
      let j : Fin n := ⟨1, by omega⟩
      have ij : i ≠ j := by
        intro eq
        have := congrArg Fin.val eq
        change (0 : ℕ) = 1 at this
        omega
      refine ⟨Equiv.swap i j, ?_, ?_⟩
      · rw [h, Subgroup.mem_centralizer_singleton_iff]
        exact Commute.one_right _
      · intro equ
        have eq := congrArg (fun v : Perm (Fin n) => v i) equ
        rw [Equiv.swap_apply_left] at eq
        exact ij eq.symm
    · exact ⟨p, Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl p), h⟩
  refine ⟨(e ⟨u,up⟩).val, ?_, (e ⟨u,up⟩).property⟩
  intro he
  change g * u = g at he
  exact hu (mul_eq_left.mp he)

end NamedConjugatorLinks

end

section

section NamedFalseNeighbors

open Equiv

private def conjNamedS3Cycle : Perm (Fin 3) := conjNamedWord [0,1,2]
private def conjNamedS3Swap : Perm (Fin 3) := conjNamedWord [0,1]

theorem conjNamedInverseRenamingFalse :
    conjNamedS3Cycle⁻¹ (1 : Fin 3) = 0 ∧ conjNamedS3Swap 0 = 1 ∧ conjNamedS3Cycle 1 = 2 ∧
    conjNamedAt conjNamedS3Cycle conjNamedS3Swap = conjNamedWord [1,2] ∧
    conjNamedAt conjNamedS3Cycle⁻¹ conjNamedS3Swap = conjNamedWord [0,2] ∧
    conjNamedAt conjNamedS3Cycle conjNamedS3Swap ≠ conjNamedAt conjNamedS3Cycle⁻¹ conjNamedS3Swap := by decide

theorem conjNamedS4SameOrderNotConjugate :
    orderOf conjNamedD4U = 2 ∧ orderOf conjNamedD4Center = 2 ∧
    conjNamedD4U.partition.parts = {2,1,1} ∧ conjNamedD4Center.partition.parts = {2,2} ∧
    ¬ IsConj conjNamedD4U conjNamedD4Center := by
  rw [← Perm.lcm_cycleType, ← Perm.lcm_cycleType, Perm.isConj_iff_cycleType_eq]
  decide

theorem conjNamedS3SameOrderConjugate (p q : Perm (Fin 3)) (same : orderOf p = orderOf q) : IsConj p q := by
  apply Perm.isConj_iff_cycleType_eq.mpr
  have covered : ∀ a b : Perm (Fin 3), a.cycleType.lcm = b.cycleType.lcm → a.cycleType = b.cycleType := by decide
  exact covered p q (p.lcm_cycleType.trans (same.trans q.lcm_cycleType.symm))

theorem conjNamedS2SameOrderConjugate (p q : Perm (Fin 2)) (same : orderOf p = orderOf q) : IsConj p q := by
  apply Perm.isConj_iff_cycleType_eq.mpr
  have covered : ∀ a b : Perm (Fin 2), a.cycleType.lcm = b.cycleType.lcm → a.cycleType = b.cycleType := by decide
  exact covered p q (p.lcm_cycleType.trans (same.trans q.lcm_cycleType.symm))

theorem conjNamedCyclicS3SubgroupNoInternalConjugator :
    conjNamedS3Cycle.cycleType = conjNamedS3Cycle⁻¹.cycleType ∧
    conjNamedAt (conjNamedWord [1,2]) conjNamedS3Cycle = conjNamedS3Cycle⁻¹ ∧
    ¬ ∃ q ∈ Subgroup.zpowers conjNamedS3Cycle,
      conjNamedAt q conjNamedS3Cycle = conjNamedS3Cycle⁻¹ := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨q, hq, impossible⟩
  obtain ⟨k, rfl⟩ := hq
  have hc : Commute (conjNamedS3Cycle ^ k) conjNamedS3Cycle := (Commute.refl _).zpow_left k
  have h := hc.eq
  change (conjNamedS3Cycle ^ k) * conjNamedS3Cycle * (conjNamedS3Cycle ^ k)⁻¹ = conjNamedS3Cycle⁻¹ at impossible
  rw [h, mul_assoc, mul_inv_cancel, mul_one] at impossible
  exact (by decide : conjNamedS3Cycle ≠ conjNamedS3Cycle⁻¹) impossible

theorem conjNamedS3CycleHasThreeDisplayedConjugators :
    conjNamedAt 1 conjNamedS3Cycle = conjNamedS3Cycle ∧
    conjNamedAt conjNamedS3Cycle conjNamedS3Cycle = conjNamedS3Cycle ∧
    conjNamedAt conjNamedS3Cycle⁻¹ conjNamedS3Cycle = conjNamedS3Cycle ∧
    conjNamedS3Cycle ≠ 1 ∧ conjNamedS3Cycle⁻¹ ≠ 1 ∧ conjNamedS3Cycle ≠ conjNamedS3Cycle⁻¹ := by decide

theorem conjNamedS4SwapCentralizerCatalogue (p : Perm (Fin 4)) :
    p ∈ Subgroup.centralizer {conjNamedD4U} ↔
    p = 1 ∨ p = conjNamedD4U ∨ p = conjNamedD4V ∨ p = conjNamedD4Center := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  change p * conjNamedD4U = conjNamedD4U * p ↔ _
  revert p
  decide

theorem conjNamedS4SwapExtraFixedPointPermutation :
    conjNamedD4V ∈ Subgroup.centralizer {conjNamedD4U} ∧
    conjNamedD4V ∉ Subgroup.zpowers conjNamedD4U := by
  refine ⟨(conjNamedS4SwapCentralizerCatalogue _).mpr (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
  rintro ⟨k, he⟩
  have fix : conjNamedD4U 2 = 2 := by decide
  have hf := Perm.zpow_apply_eq_self_of_apply_eq_self fix k
  change conjNamedD4U ^ k = conjNamedD4V at he
  rw [he] at hf
  exact (by decide : conjNamedD4V 2 ≠ 2) hf

private def conjNamedS6FourCycle : Perm (Fin 6) := conjNamedWord [0,1,2,3]
private def conjNamedS6LastSwap : Perm (Fin 6) := conjNamedWord [4,5]

theorem conjNamedS6FourCycleCentralizerSize :
    conjNamedS6LastSwap * conjNamedS6FourCycle = conjNamedS6FourCycle * conjNamedS6LastSwap ∧
    Nat.card (Subgroup.centralizer {conjNamedS6FourCycle}) = 8 := by
  rw [(conjNamedDenomDeterminesSizes _).1]
  decide

theorem conjNamedSmallCycleLeavesAtMostOnePoint {n k : ℕ} (small : n ≤ 3) (nontrivial : 2 ≤ k) :
    n - 1 ≤ k := by omega

theorem conjNamedS2Centre : Subgroup.center (Perm (Fin 2)) = ⊤ := by
  apply top_unique
  intro p _
  rw [Subgroup.mem_center_iff]
  exact (by decide : ∀ p q : Perm (Fin 2), q * p = p * q) p

theorem conjNamedS2NoThirdAndExceptionalFactor :
    (∀ a b c : Fin 2, a ≠ b → c = a ∨ c = b) ∧ (2 : ℕ) ^ 1 * (1 : ℕ).factorial = (2 : ℕ).factorial := by decide

theorem conjNamedRepeatedFixedPointsAffectCount :
    conjNamedD4U.partition.parts = {2,1,1} ∧
    (4 : ℕ).factorial / conjNamedD4U.partition.parts.prod = 12 ∧
    Nat.card {q : Perm (Fin 4) | IsConj conjNamedD4U q} = 6 ∧
    Nat.card (Subgroup.centralizer {conjNamedD4U}) = 4 := by
  rw [(conjNamedDenomDeterminesSizes _).1, (conjNamedDenomDeterminesSizes _).2]
  decide

end NamedFalseNeighbors

end

section

section ConjugacyNamedRelabelRoutes

open Equiv

private theorem conjNamedProductRelabel {n : ℕ} (g : Perm (Fin n)) (a b : List (Fin n))
    (ha : a.Nodup) (hb : b.Nodup) :
    conjNamedAt g (a.formPerm * b.formPerm) = (a.map g).formPerm * (b.map g).formPerm := by
  change Arche.Lessons.Permutations.Cycles.cyclesRelabelPermutation g (a.formPerm * b.formPerm) = _
  rw [map_mul, Arche.Lessons.Permutations.Cycles.cyclesRelabelWordByEntries g a ha,
    Arche.Lessons.Permutations.Cycles.cyclesRelabelWordByEntries g b hb]

theorem conjNamedOpeningRelabelProofs :
    conjNamedAt conjNamedSigma conjNamedTau = conjNamedWord [0,2] * conjNamedWord [1,3,4] ∧
    conjNamedAt conjNamedSwap conjNamedTau = conjNamedWord [0,2,1] * conjNamedWord [3,4] := by
  have ⟨a,b,c,d,e,f⟩ := conjNamedOpeningRelabelledWords
  constructor
  · rw [conjNamedTau, conjNamedProductRelabel _ [0,1,2] [3,4] (by decide) (by decide), a,b,c]
  · rw [conjNamedTau, conjNamedProductRelabel _ [0,1,2] [3,4] (by decide) (by decide), d,e,f]

theorem conjNamedAlignmentByCycleRotation (i : Fin 3) (j : Fin 2) :
    conjNamedAt (conjNamedAlignment i j) conjNamedTau = conjNamedAlignmentTarget := by
  have ⟨ha,hb⟩ := conjNamedAlignmentImages i j
  rw [conjNamedTau, conjNamedProductRelabel _ [0,1,2] [3,4] (by decide) (by decide), ha,hb,
    List.formPerm_rotate _ (by decide), List.formPerm_rotate _ (by decide)]
  rfl

end ConjugacyNamedRelabelRoutes

end

section

section ConjugacyExercisesOneAndThree

open Equiv

private theorem conjExercisesMapCycleWord {n : ℕ} (g : Perm (Fin n)) (w : List (Fin n))
    (distinct : w.Nodup) : conjNamedAt g w.formPerm = (w.map g).formPerm := by
  have relabel := Arche.Lessons.Permutations.Cycles.cyclesRelabelWordByEntries g w distinct
  exact relabel

private def conjEx01Alpha : Perm (Fin 5) := conjNamedWord [2,1,4,3,0]
private def conjEx01Sigma : Perm (Fin 5) := conjNamedWord [0,2] * conjNamedWord [1,3,4]
private def conjEx01Rho : Perm (Fin 5) := conjNamedWord [0,4,1]

set_option maxHeartbeats 1500000 in
theorem conjExercise01ThreeRelabelings :
    conjNamedAt conjEx01Sigma conjEx01Alpha = conjNamedWord [0,3,1,4,2] ∧
    conjNamedAt conjEx01Sigma conjEx01Alpha 0 = 3 ∧
    conjEx01Sigma⁻¹ = conjNamedWord [0,2] * conjNamedWord [1,4,3] ∧
    conjNamedAt conjEx01Sigma⁻¹ conjEx01Alpha = conjNamedWord [0,4,3,1,2] ∧
    conjNamedAt conjEx01Rho (conjNamedWord [0,1] * conjNamedWord [2,3,4]) =
      conjNamedWord [0,4] * conjNamedWord [1,2,3] := by
  have fwd : ([2,1,4,3,0] : List (Fin 5)).map conjEx01Sigma = [0,3,1,4,2] := by decide
  have inv : ([2,1,4,3,0] : List (Fin 5)).map (⇑(conjEx01Sigma⁻¹)) = [0,4,3,1,2] := by decide
  have left : ([0,1] : List (Fin 5)).map conjEx01Rho = [4,0] := by decide
  have right : ([2,3,4] : List (Fin 5)).map conjEx01Rho = [2,3,1] := by decide
  refine ⟨?_, by decide, by decide, ?_, ?_⟩
  · rw [conjEx01Alpha, conjExercisesMapCycleWord _ _ (by decide), fwd]
  · rw [conjEx01Alpha, conjExercisesMapCycleWord _ _ (by decide), inv]
  · change Arche.Lessons.Permutations.Cycles.cyclesRelabelPermutation conjEx01Rho
      (conjNamedWord [0,1] * conjNamedWord [2,3,4]) = _
    rw [map_mul]
    change conjNamedAt conjEx01Rho (conjNamedWord [0,1]) * conjNamedAt conjEx01Rho (conjNamedWord [2,3,4]) = _
    rw [conjExercisesMapCycleWord _ [0,1] (by decide), conjExercisesMapCycleWord _ [2,3,4] (by decide), left, right]
    decide

theorem conjExercise01CoincideIffSquareCommutes {G : Type*} [Group G] (g p : G) :
    g * p * g⁻¹ = g⁻¹ * p * g ↔ Commute (g ^ 2) p := by
  rw [pow_two]
  constructor
  · intro h
    have hh := congrArg (fun x => g * x * g) h
    change (g*g)*p=p*(g*g)
    simpa [mul_assoc] using hh
  · intro h
    have hh := congrArg (fun x => g⁻¹ * x * g⁻¹) h.eq
    simpa [mul_assoc] using hh

private def conjEx03Tau : Perm (Fin 7) := conjNamedWord [4,2,3,0,1]
private def conjEx03Mu : Perm (Fin 7) := conjNamedWord [2,3,1,0,4]
private def conjEx03Sigma : Perm (Fin 7) := conjNamedWord [4,2,3,1] * conjNamedWord [5,6]

set_option maxHeartbeats 1500000 in
theorem conjExercise03ForwardAndBackward :
    conjNamedAt conjEx03Sigma conjEx03Tau = conjEx03Mu ∧
    conjNamedAt conjEx03Sigma⁻¹ conjEx03Tau = conjNamedWord [1,4,2,0,3] ∧
    conjNamedAt conjEx03Sigma⁻¹ conjEx03Tau 0 = 3 ∧ conjEx03Mu 0 = 4 := by
  have fwd : ([4,2,3,0,1] : List (Fin 7)).map conjEx03Sigma = [2,3,1,0,4] := by decide
  have inv : ([4,2,3,0,1] : List (Fin 7)).map (⇑(conjEx03Sigma⁻¹)) = [1,4,2,0,3] := by decide
  exact ⟨by rw [conjEx03Tau, conjExercisesMapCycleWord _ _ (by decide), fwd]; rfl,
    by rw [conjEx03Tau, conjExercisesMapCycleWord _ _ (by decide), inv], by decide, by decide⟩

private def conjEx03Alignment (i : Fin 5) : Perm (Fin 7) :=
  ![conjNamedWord [1,4,2,3], conjNamedWord [0,4,3] * conjNamedWord [1,2],
    conjNamedWord [0,2] * conjNamedWord [1,3,4], conjNamedWord [0,3,2,4], conjNamedWord [0,1]] i

private def conjEx03Extended (i : Fin 5) (j : Fin 2) : Perm (Fin 7) :=
  conjEx03Alignment i * conjNamedWord [5,6] ^ j.val

theorem conjExercise03FixedAlignments (i : Fin 5) :
    ([4,2,3,0,1] : List (Fin 7)).map (conjEx03Alignment i) = ([2,3,1,0,4] : List (Fin 7)).rotate i.val ∧
    conjEx03Alignment i 5 = 5 ∧ conjEx03Alignment i 6 = 6 := by
  revert i
  decide

theorem conjExercise03Centralizer (p : Perm (Fin 7)) :
    p ∈ Subgroup.centralizer {conjEx03Tau} ↔
    ∃ k : Fin 5, ∃ j : Fin 2, conjEx03Tau ^ k.val * conjNamedWord [5,6] ^ j.val = p := by
  let word (t : Fin 5 × Fin 2) := conjEx03Tau ^ t.1.val * conjNamedWord [5,6] ^ t.2.val
  have size : Nat.card (Subgroup.centralizer {conjEx03Tau}) = Fintype.card (Fin 5 × Fin 2) := by
    rw [(conjNamedDenomDeterminesSizes _).1, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    decide
  have rel := conjNamedCoverCentralizer _ word
    (fun a b => (by decide : ∀ a b, word a = word b → a = b) a b) (by decide) size p
  exact rel.trans ⟨fun ⟨⟨k,j⟩, h⟩ => ⟨k,j,h⟩, fun ⟨k,j,h⟩ => ⟨(k,j),h⟩⟩

theorem conjExercise03ConjugatorCount :
    Nat.card {p : Perm (Fin 7) // conjNamedAt p conjEx03Tau = conjEx03Mu} = 10 := by
  rw [← Nat.card_congr (conjNamedConjugatorCosetEquiv _ _ _ conjExercise03ForwardAndBackward.1),
    (conjNamedDenomDeterminesSizes _).1]
  decide

theorem conjExercise03AllConjugators (p : Perm (Fin 7)) :
    conjNamedAt p conjEx03Tau = conjEx03Mu ↔ ∃ i : Fin 5, ∃ j : Fin 2, conjEx03Extended i j = p := by
  let Target := {p : Perm (Fin 7) // conjNamedAt p conjEx03Tau = conjEx03Mu}
  have images : ∀ t : Fin 5 × Fin 2, conjNamedAt (conjEx03Extended t.1 t.2) conjEx03Tau = conjEx03Mu := by decide
  let f : Fin 5 × Fin 2 → Target := fun t => ⟨conjEx03Extended t.1 t.2, images t⟩
  have hf : Function.Injective f := by
    intro a b h
    exact (by decide : ∀ a b : Fin 5 × Fin 2,
      conjEx03Extended a.1 a.2 = conjEx03Extended b.1 b.2 → a = b) a b (congrArg Subtype.val h)
  let : Fintype Target := Fintype.ofFinite _
  have eqCard : Fintype.card (Fin 5 × Fin 2) = Fintype.card Target := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact conjExercise03ConjugatorCount.symm
  have onto := hf.surjective_of_finite (Fintype.equivOfCardEq eqCard)
  constructor
  · intro hp
    obtain ⟨⟨i,j⟩, eq⟩ := onto ⟨p,hp⟩
    exact ⟨i,j,congrArg Subtype.val eq⟩
  · rintro ⟨i,j,rfl⟩
    exact images (i,j)

theorem conjExercise03ConjugatorsFixingLastTwo (p : Perm (Fin 7)) :
    (conjNamedAt p conjEx03Tau = conjEx03Mu ∧ p 5 = 5 ∧ p 6 = 6) ↔
    ∃ i : Fin 5, conjEx03Alignment i = p := by
  constructor
  · rintro ⟨hp,h5,h6⟩
    obtain ⟨i,j,rfl⟩ := (conjExercise03AllConjugators p).mp hp
    have only : ∀ i j, conjEx03Extended i j 5 = 5 → conjEx03Extended i j 6 = 6 → j = 0 := by decide
    rw [only i j h5 h6]
    exact ⟨i, by simp [conjEx03Extended]⟩
  · rintro ⟨i,rfl⟩
    have hp := (conjExercise03AllConjugators (conjEx03Alignment i)).mpr ⟨i,0,by simp [conjEx03Extended]⟩
    exact ⟨hp,(conjExercise03FixedAlignments i).2⟩

end ConjugacyExercisesOneAndThree

end

section

section ConjugacyExerciseTwo

open Equiv

private def conjEx02Entries (n : ℕ) : List (Fin (n + 3)) := List.ofFn id
private def conjEx02Base (n : ℕ) : Perm (Fin (n + 3)) := (conjEx02Entries n).formPerm
private def conjEx02First (n : ℕ) : Perm (Fin (n + 3)) := Equiv.swap 0 1
private def conjEx02Last (n : ℕ) : Perm (Fin (n + 3)) := Equiv.swap 0 (Fin.last (n + 2))

private theorem conjEx02Nodup (n : ℕ) : (conjEx02Entries n).Nodup :=
  List.nodup_ofFn.mpr Function.injective_id

private theorem conjEx02BaseAt (n : ℕ) (x : Fin (n + 3)) :
    (conjEx02Base n x).val = (x.val + 1) % (n + 3) := by
  let w := conjEx02Entries n
  have h : x.val < w.length := by simpa only [w,conjEx02Entries,List.length_ofFn] using x.isLt
  have hw : w[x.val] = x := by simp only [w,conjEx02Entries,List.getElem_ofFn,id_eq]
  calc (conjEx02Base n x).val = (w.formPerm w[x.val]).val := by rw [hw]; rfl
    _ = (w[(x.val + 1) % w.length]'(Nat.mod_lt _ (x.val.zero_le.trans_lt h))).val :=
      congrArg Fin.val (List.formPerm_apply_getElem w (conjEx02Nodup n) x.val h)
    _ = (x.val + 1) % (n + 3) := by simp only [w,conjEx02Entries,List.getElem_ofFn,id_eq,List.length_ofFn]

private theorem conjEx02BaseAtZero (n : ℕ) : conjEx02Base n 0 = 1 := by
  apply Fin.ext
  have he := conjEx02BaseAt n 0
  change (conjEx02Base n 0).val = (0 + 1) % (n + 3) at he
  rwa [Nat.mod_eq_of_lt (by omega)] at he

private theorem conjEx02BaseAtOne (n : ℕ) : conjEx02Base n 1 = 2 := by
  apply Fin.ext
  have he := conjEx02BaseAt n 1
  change (conjEx02Base n 1).val = (1 + 1) % (n + 3) at he
  rwa [Nat.mod_eq_of_lt (by omega)] at he

private theorem conjEx02BaseAtLast (n : ℕ) : conjEx02Base n (Fin.last (n + 2)) = 0 := by
  apply Fin.ext
  have he := conjEx02BaseAt n (Fin.last (n + 2))
  change (conjEx02Base n (Fin.last (n + 2))).val = (n + 3) % (n + 3) at he
  rw [Nat.mod_self] at he
  exact he

private theorem conjEx02FirstSpelling (n : ℕ) :
    (conjEx02Entries n).map (conjEx02First n) =
      1 :: 0 :: List.ofFn (fun j : Fin (n + 1) => j.succ.succ) := by
  unfold conjEx02Entries
  rw [List.ofFn_succ,List.ofFn_succ]
  simp only [List.map_cons, List.map_ofFn]
  have tail : ∀ j : Fin (n + 1), conjEx02First n j.succ.succ = j.succ.succ := by
    intro j
    apply Equiv.swap_apply_of_ne_of_ne
    · intro he
      have h := congrArg Fin.val he
      change j.val + 1 + 1 = 0 at h
      omega
    · intro he
      have h := congrArg Fin.val he
      change j.val + 1 + 1 = 1 at h
      omega
  simp only [id_eq, conjEx02First, Equiv.swap_apply_left, Fin.succ_zero_eq_one, Equiv.swap_apply_right]
  congr 2

private theorem conjEx02LastSpelling (n : ℕ) :
    (conjEx02Entries n).map (conjEx02Last n) =
      (Fin.last (n + 2) :: List.ofFn (fun j : Fin (n + 1) => j.succ.castSucc)) ++ [0] := by
  unfold conjEx02Entries
  rw [List.ofFn_succ_last,List.ofFn_succ]
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_ofFn]
  have tail (j : Fin (n + 1)) : conjEx02Last n j.succ.castSucc = j.succ.castSucc := by
    apply Equiv.swap_apply_of_ne_of_ne
    · intro he
      have h := congrArg Fin.val he
      change j.val + 1 = 0 at h
      omega
    · intro he
      have h := congrArg Fin.val he
      change j.val + 1 = n + 2 at h
      have := j.isLt
      omega
  simp only [id_eq, Fin.castSucc_zero, conjEx02Last, Equiv.swap_apply_left, Equiv.swap_apply_right]
  congr 3
  funext j
  exact tail j

private theorem conjEx02ReverseSpelling (n : ℕ) :
    (conjEx02Entries n).map Fin.revPerm = (conjEx02Entries n).reverse := by
  apply List.ext_getElem (by simp)
  intro j hj hj'
  simp only [conjEx02Entries, List.getElem_map, List.getElem_ofFn, List.getElem_reverse, List.length_ofFn, id_eq]
  apply Fin.ext
  change n + 3 - (j + 1) = n + 3 - 1 - j
  omega

theorem conjExercise02WrittenSpellings (n : ℕ) :
    conjNamedAt (conjEx02First n) (conjEx02Base n) =
      (1 :: 0 :: List.ofFn (fun j : Fin (n + 1) => j.succ.succ)).formPerm ∧
    conjNamedAt (conjEx02Last n) (conjEx02Base n) =
      ((Fin.last (n + 2) :: List.ofFn (fun j : Fin (n + 1) => j.succ.castSucc)) ++ [0]).formPerm ∧
    conjNamedAt (conjEx02Last n) (conjEx02Base n) =
      (0 :: Fin.last (n + 2) :: List.ofFn (fun j : Fin (n + 1) => j.succ.castSucc)).formPerm ∧
    conjNamedAt Fin.revPerm (conjEx02Base n) = (conjEx02Base n)⁻¹ := by
  have h := conjEx02LastSpelling n
  let tail := Fin.last (n + 2) :: List.ofFn (fun j : Fin (n + 1) => j.succ.castSucc)
  have hn : (tail ++ [0]).Nodup := h ▸ (conjEx02Nodup n).map (conjEx02Last n).injective
  have hr : (0 :: tail).formPerm = (tail ++ [0]).formPerm := by
    have rel := List.formPerm_rotate (tail ++ [0]) hn tail.length
    rw [List.rotate_append_length_eq] at rel
    exact rel
  unfold conjEx02Base
  rw [conjExercisesMapCycleWord _ _ (conjEx02Nodup n), conjEx02FirstSpelling,
    conjExercisesMapCycleWord _ _ (conjEx02Nodup n), h,
    conjExercisesMapCycleWord _ _ (conjEx02Nodup n), conjEx02ReverseSpelling, List.formPerm_reverse]
  exact ⟨rfl,rfl,hr.symm,rfl⟩

private theorem conjEx02FirstAtOne (n : ℕ) : conjNamedAt (conjEx02First n) (conjEx02Base n) 0 = 2 := by
  change Equiv.swap 0 1 (conjEx02Base n ((Equiv.swap 0 1).symm 0)) = 2
  rw [Equiv.symm_swap, Equiv.swap_apply_left, conjEx02BaseAtOne]
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h
    have hv := congrArg Fin.val h
    change (2 : ℕ) = 0 at hv
    omega
  · intro h
    have hv := congrArg Fin.val h
    change (2 : ℕ) = 1 at hv
    omega

private theorem conjEx02LastAtOne (n : ℕ) :
    conjNamedAt (conjEx02Last n) (conjEx02Base n) 0 = Fin.last (n + 2) := by
  change Equiv.swap 0 (Fin.last (n + 2))
    (conjEx02Base n ((Equiv.swap 0 (Fin.last (n + 2))).symm 0)) = _
  rw [Equiv.symm_swap, Equiv.swap_apply_left, conjEx02BaseAtLast, Equiv.swap_apply_left]

theorem conjExercise02NoneCommute (n : ℕ) :
    ¬ Commute (conjEx02First n) (conjEx02Base n) ∧
    ¬ Commute (conjEx02Last n) (conjEx02Base n) ∧ ¬ Commute Fin.revPerm (conjEx02Base n) := by
  have check (g : Perm (Fin (n + 3))) (h : Commute g (conjEx02Base n)) :
      conjNamedAt g (conjEx02Base n) 0 = 1 := by
    have e : conjNamedAt g (conjEx02Base n) = conjEx02Base n := by
      change g * conjEx02Base n * g⁻¹ = _
      rw [h.eq,mul_assoc,mul_inv_cancel,mul_one]
    rw [e, conjEx02BaseAtZero]
  have last : (Fin.last (n + 2) : Fin (n+3)) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    change n + 2 = 1 at hv
    omega
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hh := check _ h
    rw [conjEx02FirstAtOne] at hh
    have hv := congrArg Fin.val hh
    change (2 : ℕ) = 1 at hv
    omega
  · exact last ((conjEx02LastAtOne n).symm.trans (check _ h))
  · have original := check _ h
    have invAt : (conjEx02Base n)⁻¹ 0 = Fin.last (n + 2) :=
      (conjEx02Base n).injective (by
        change conjEx02Base n ((conjEx02Base n).symm 0) = _
        rw [(conjEx02Base n).apply_symm_apply, conjEx02BaseAtLast])
    rw [(conjExercise02WrittenSpellings n).2.2.2, invAt] at original
    exact last original

end ConjugacyExerciseTwo

end

section

section ConjugacyExercisesFourAndFive

open Equiv

private def conjEx04Representative (i : Fin 7) : Perm (Fin 5) :=
  ![1, conjNamedWord [0,1], conjNamedWord [0,1] * conjNamedWord [2,3],
    conjNamedWord [0,1,2], conjNamedTau, conjNamedWord [0,1,2,3], conjNamedWord [0,1,2,3,4]] i

theorem conjExercise04ClassCensus (i : Fin 7) :
    let p := conjEx04Representative i
    p.partition.parts = (![({1,1,1,1,1} : Multiset ℕ),{2,1,1,1},{2,2,1},{3,1,1},{3,2},{4,1},{5}]) i ∧
    orderOf p = (![1,2,2,3,6,4,5] : Fin 7 → ℕ) i ∧
    Nat.card (Subgroup.centralizer {p}) = (![120,12,8,6,6,4,5] : Fin 7 → ℕ) i ∧
    Nat.card {q : Perm (Fin 5) | IsConj p q} = (![1,10,15,20,20,30,24] : Fin 7 → ℕ) i := by
  dsimp only
  rw [(conjNamedDenomDeterminesSizes _).1, (conjNamedDenomDeterminesSizes _).2, ← Perm.lcm_cycleType]
  revert i
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem conjExercise04SevenClasses (p : Perm (Fin 5)) : ∃! i : Fin 7, IsConj p (conjEx04Representative i) := by
  simp only [Perm.isConj_iff_cycleType_eq]
  have rows : ∀ q : Perm (Fin 5), ∃ i : Fin 7, q.cycleType = (conjEx04Representative i).cycleType := by decide
  have different : ∀ i j : Fin 7,
      (conjEx04Representative i).cycleType = (conjEx04Representative j).cycleType → i = j := by decide
  obtain ⟨i,hi⟩ := rows p
  exact ⟨i, hi, fun j hj => different j i (hj.symm.trans hi)⟩

theorem conjExercise04ClassSizesSum :
    ∑ i : Fin 7, Nat.card {q : Perm (Fin 5) | IsConj (conjEx04Representative i) q} = Fintype.card (Perm (Fin 5)) := by
  simp_rw [fun i => (conjExercise04ClassCensus i).2.2.2]
  rw [Fintype.card_perm, Fintype.card_fin]
  decide

private def conjEx05A : Perm (Fin 5) := conjNamedWord [0,1]
private def conjEx05C : Perm (Fin 6) := conjNamedWord [0,1,2,3,4,5]
private def conjEx05D : Perm (Fin 9) := conjNamedWord [0,1,2] * conjNamedWord [3,4,5] * conjNamedWord [6,7,8]

set_option maxRecDepth 8192 in
theorem conjExercise05FourCentralizerCounts :
    Nat.card (Subgroup.centralizer {conjEx05A}) = 12 ∧
    Nat.card (Subgroup.centralizer {conjNamedS6ThreeSwaps}) = 48 ∧
    Nat.card (Subgroup.centralizer {conjEx05C}) = 6 ∧
    Nat.card (Subgroup.centralizer {conjEx05D}) = 162 := by
  simp only [(conjNamedDenomDeterminesSizes conjEx05A).1, (conjNamedDenomDeterminesSizes conjNamedS6ThreeSwaps).1,
    (conjNamedDenomDeterminesSizes conjEx05C).1, (conjNamedDenomDeterminesSizes conjEx05D).1]
  decide

private theorem conjEx05FixFirstMeansCommutes (q : Perm (Fin 5)) (q0 : q 0 = 0) (q1 : q 1 = 1) :
    Commute q conjEx05A := by
  change q * Equiv.swap 0 1 = Equiv.swap 0 1 * q
  apply Equiv.ext
  intro i
  change q (Equiv.swap 0 1 i) = Equiv.swap 0 1 (q i)
  by_cases h0 : i = 0
  · subst i
    simp [q0,q1]
  · by_cases h1 : i = 1
    · subst i
      simp [q0,q1]
    · have hq0 : q i ≠ 0 := fun h => h0 (q.injective (h.trans q0.symm))
      have hq1 : q i ≠ 1 := fun h => h1 (q.injective (h.trans q1.symm))
      rw [Equiv.swap_apply_of_ne_of_ne h0 h1, Equiv.swap_apply_of_ne_of_ne hq0 hq1]

theorem conjExercise05ASplitSupport (p : Perm (Fin 5)) :
    p ∈ Subgroup.centralizer {conjEx05A} ↔
    ∃ i : Fin 2, ∃ q : Perm (Fin 5), q 0 = 0 ∧ q 1 = 1 ∧ conjEx05A ^ i.val * q = p := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    have rel := congrArg (fun f : Perm (Fin 5) => f 0) h.eq
    change p (Equiv.swap 0 1 0) = Equiv.swap 0 1 (p 0) at rel
    rw [Equiv.swap_apply_left] at rel
    by_cases h0 : p 0 = 0
    · have h1 : p 1 = 1 := by rw [rel, h0, Equiv.swap_apply_left]
      exact ⟨0,p,h0,h1,by simp⟩
    · have h01 : p 0 = 1 := by
        by_contra h1
        rw [Equiv.swap_apply_of_ne_of_ne h0 h1] at rel
        exact (by decide : (1 : Fin 5) ≠ 0) (p.injective rel)
      have h10 : p 1 = 0 := by rw [rel, h01, Equiv.swap_apply_right]
      have invol : conjEx05A * conjEx05A = 1 := by decide
      refine ⟨1, conjEx05A * p, ?_, ?_, ?_⟩
      · change Equiv.swap 0 1 (p 0) = 0
        rw [h01, Equiv.swap_apply_right]
      · change Equiv.swap 0 1 (p 1) = 1
        rw [h10, Equiv.swap_apply_left]
      · change conjEx05A ^ 1 * (conjEx05A * p) = p
        rw [pow_one, ← mul_assoc, invol, one_mul]
  · rintro ⟨i,q,q0,q1,rfl⟩
    exact ((Commute.refl conjEx05A).pow_left i.val).mul_left (conjEx05FixFirstMeansCommutes _ q0 q1)

private def conjEx05BlockPair (i : Fin 3) : Set (Fin 6) :=
  {j | ∃ b : Fin 2, j = finProdFinEquiv (i,b)}

theorem conjExercise05BPermutesPairs (p : Perm (Fin 6)) :
    p ∈ Subgroup.centralizer {conjNamedS6ThreeSwaps} ↔
    ∀ i : Fin 3, ∃ j : Fin 3, p '' conjEx05BlockPair i = conjEx05BlockPair j := by
  classical
  let e : Fin 3 × Fin 2 ≃ Fin 6 := finProdFinEquiv
  rw [Subgroup.mem_centralizer_singleton_iff]
  have flips : ∀ (i : Fin 3) (b : Fin 2), conjNamedS6ThreeSwaps (e (i,b)) =
      e (i, Equiv.swap 0 1 b) := by decide
  constructor
  · intro hc i
    let j := (e.symm (p (e (i,0)))).1
    let b := (e.symm (p (e (i,0)))).2
    have hp0 : p (e (i,0)) = e (j,b) :=
      (e.apply_symm_apply _).symm
    have hp1 : p (e (i,1)) = e (j, Equiv.swap 0 1 b) := by
      have he := congrArg (fun f : Perm (Fin 6) => f (e (i,0))) hc.eq
      change p (conjNamedS6ThreeSwaps (e (i,0))) =
        conjNamedS6ThreeSwaps (p (e (i,0))) at he
      simpa only [flips, hp0, Equiv.swap_apply_left] using he
    refine ⟨j, ?_⟩
    ext x
    constructor
    · rintro ⟨_, ⟨a,rfl⟩, rfl⟩
      fin_cases a
      · exact ⟨b,hp0⟩
      · exact ⟨Equiv.swap 0 1 b,hp1⟩
    · rintro ⟨a,rfl⟩
      have two : ∀ a b : Fin 2, a = b ∨ a = Equiv.swap 0 1 b := by decide
      rcases two a b with ha | ha
      · exact ⟨_,⟨0,rfl⟩, hp0.trans (congrArg (fun t => e (j,t)) ha.symm)⟩
      · exact ⟨_,⟨1,rfl⟩, hp1.trans (congrArg (fun t => e (j,t)) ha.symm)⟩
  · intro maps
    apply Equiv.ext
    intro x
    obtain ⟨⟨i,a⟩,rfl⟩ := e.surjective x
    obtain ⟨j,img⟩ := maps i
    have hmem (t : Fin 2) : p (e (i,t)) ∈ conjEx05BlockPair j := by
      rw [← img]
      exact ⟨_,⟨t,rfl⟩,rfl⟩
    obtain ⟨b,hb⟩ := hmem a
    obtain ⟨c,hc⟩ := hmem (Equiv.swap 0 1 a)
    have ne : ∀ a : Fin 2, Equiv.swap 0 1 a ≠ a := by decide
    have cne : c ≠ b := by
      intro eq
      have same := p.injective (hc.trans (by rw [eq, ← hb]))
      exact ne a (congrArg Prod.snd (e.injective same))
    have other : ∀ c b : Fin 2, c ≠ b → c = Equiv.swap 0 1 b := by decide
    change p (conjNamedS6ThreeSwaps (e (i,a))) =
      conjNamedS6ThreeSwaps (p (e (i,a)))
    rw [flips, hb, flips, hc, other c b cne]

theorem conjExercise05CCentralizerCyclic : Subgroup.centralizer {conjEx05C} = Subgroup.zpowers conjEx05C := by
  apply le_antisymm _ (Subgroup.zpowers_le_centralizer_singleton _)
  intro p hp
  let w (i : Fin 6) := conjEx05C ^ i.val
  have count : Nat.card (Subgroup.centralizer {conjEx05C}) = Fintype.card (Fin 6) :=
    conjExercise05FourCentralizerCounts.2.2.1.trans (Fintype.card_fin 6).symm
  have covered := conjNamedCoverCentralizer _ w
    (fun a b => (by decide : ∀ a b, w a = w b → a = b) a b)
    (fun i => ((Commute.refl conjEx05C).pow_left i.val).eq) count p
  obtain ⟨i,rfl⟩ := covered.mp hp
  exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _

theorem conjExercise05BlocksAndRotations :
    Fintype.card (Fin 2 → Fin 3) = 9 ∧ Fintype.card (Fin 3 → Fin 3) = 27 ∧
    Fintype.card (Fin 3 → Fin 2) = 8 ∧ Fintype.card (Perm (Fin 3)) = 6 := by
  norm_num [Fintype.card_perm, Nat.factorial]

end ConjugacyExercisesFourAndFive

end

section

section ConjugacyExerciseSix

open Equiv

private def conjEx06R : Perm (Fin 4) := conjNamedWord [0,1,2,3]
private def conjEx06S : Perm (Fin 4) := conjNamedWord [0,2]
private def conjEx06D : Subgroup (Perm (Fin 4)) := Subgroup.closure {conjEx06R,conjEx06S}
private def conjEx06A : Perm (Fin 4) := conjNamedWord [0,1] * conjNamedWord [2,3]
private def conjEx06B : Perm (Fin 4) := conjNamedWord [0,2] * conjNamedWord [1,3]
private def conjEx06C : Perm (Fin 4) := conjNamedWord [0,3] * conjNamedWord [1,2]
private def conjEx06Cycle : Perm (Fin 4) := conjNamedWord [0,1,2]
private def conjEx06Swap : Perm (Fin 4) := conjNamedWord [1,2]

private theorem conjEx06RMem : conjEx06R ∈ conjEx06D := Subgroup.subset_closure (by simp)
private theorem conjEx06SMem : conjEx06S ∈ conjEx06D := Subgroup.subset_closure (by simp)

def conjEx06V : Subgroup (Perm (Fin 4)) where
  carrier := {p | p = 1 ∨ p = conjEx06A ∨ p = conjEx06B ∨ p = conjEx06C}
  one_mem' := Or.inl rfl
  mul_mem' {p q} hp hq := (by decide : ∀ p q : Perm (Fin 4),
    (p = 1 ∨ p = conjEx06A ∨ p = conjEx06B ∨ p = conjEx06C) →
    (q = 1 ∨ q = conjEx06A ∨ q = conjEx06B ∨ q = conjEx06C) →
    p*q = 1 ∨ p*q = conjEx06A ∨ p*q = conjEx06B ∨ p*q = conjEx06C) p q hp hq
  inv_mem' {p} hp := (by decide : ∀ p : Perm (Fin 4),
    (p = 1 ∨ p = conjEx06A ∨ p = conjEx06B ∨ p = conjEx06C) →
    p⁻¹ = 1 ∨ p⁻¹ = conjEx06A ∨ p⁻¹ = conjEx06B ∨ p⁻¹ = conjEx06C) p hp

private theorem conjEx06BIsSquare : conjEx06R ^ 2 = conjEx06B := by decide

private theorem conjEx06DInCentralizer : conjEx06D ≤ Subgroup.centralizer {conjEx06B} := by
  unfold conjEx06D
  rw [Subgroup.closure_le]
  intro p hp
  change p ∈ Subgroup.centralizer {conjEx06B}
  rw [Subgroup.mem_centralizer_singleton_iff]
  rcases Set.mem_insert_iff.mp hp with rfl | hs
  · rw [← conjEx06BIsSquare]
    exact (Commute.refl conjEx06R).pow_right 2
  · rw [Set.mem_singleton_iff.mp hs]
    change conjEx06S * conjEx06B = conjEx06B * conjEx06S
    decide

private def conjEx06Eight (t : Fin 4 × Fin 2) : Perm (Fin 4) :=
  conjEx06R ^ t.1.val * conjEx06S ^ t.2.val

theorem conjExercise06DihedralCatalogue (p : Perm (Fin 4)) :
    p ∈ conjEx06D ↔ ∃ t : Fin 4 × Fin 2, conjEx06Eight t = p := by
  have size : Nat.card (Subgroup.centralizer {conjEx06B}) = Fintype.card (Fin 4 × Fin 2) := by
    rw [(conjNamedDenomDeterminesSizes _).1, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    decide
  have covered := conjNamedCoverCentralizer _ conjEx06Eight
    (fun a b => (by decide : ∀ a b, conjEx06Eight a = conjEx06Eight b → a = b) a b)
    (by decide) size p
  exact ⟨fun h => covered.mp (conjEx06DInCentralizer h), by
    rintro ⟨t,rfl⟩
    exact conjEx06D.mul_mem (conjEx06D.pow_mem conjEx06RMem _) (conjEx06D.pow_mem conjEx06SMem _)⟩

theorem conjExercise06DihedralWords :
    (∀ i : Fin 4, conjEx06Eight (i,0) = (![1,conjEx06R,conjEx06B,conjNamedWord [0,3,2,1]] :
      Fin 4 → Perm (Fin 4)) i) ∧
    (∀ m : Fin 4, ∃ i : Fin 4, conjEx06Eight (i,1) =
      (![conjEx06S,conjNamedWord [1,3],conjEx06A,conjEx06C] : Fin 4 → Perm (Fin 4)) m) := by decide

theorem conjExercise06A : conjEx06R ∈ conjEx06D ∧ conjNamedAt conjEx06R conjEx06A = conjEx06C :=
  ⟨conjEx06RMem, by decide⟩

theorem conjExercise06B : ¬ ∃ p ∈ conjEx06D, conjNamedAt p conjEx06A = conjEx06B := by
  rintro ⟨p,hp,he⟩
  have hp' := (Subgroup.mem_centralizer_singleton_iff.mp (conjEx06DInCentralizer hp)).eq
  have h := mul_inv_eq_iff_eq_mul.mp he
  rw [← hp'] at h
  exact (by decide : conjEx06A ≠ conjEx06B) (mul_left_cancel h)

theorem conjExercise06VKleinMultiplication :
    conjEx06A * conjEx06B = conjEx06C ∧ conjEx06B * conjEx06A = conjEx06C ∧
    conjEx06A * conjEx06C = conjEx06B ∧ conjEx06C * conjEx06A = conjEx06B ∧
    conjEx06B * conjEx06C = conjEx06A ∧ conjEx06C * conjEx06B = conjEx06A := by decide

theorem conjExercise06C : ¬ ∃ p ∈ conjEx06V, conjNamedAt p conjEx06A = conjEx06B := by
  rintro ⟨p,hp,he⟩
  have hc : ∀ q : Perm (Fin 4), (q = 1 ∨ q = conjEx06A ∨ q = conjEx06B ∨ q = conjEx06C) →
      q * conjEx06A = conjEx06A * q := by decide
  have hh := hc p hp
  exact (by decide : conjEx06A ≠ conjEx06B) (by rwa [show conjNamedAt p conjEx06A = conjEx06A by
    change p * conjEx06A * p⁻¹ = conjEx06A
    rw [hh, mul_assoc, mul_inv_cancel, mul_one]] at he)

private theorem conjEx06CycleCentralizer (p : Perm (Fin 4)) :
    p ∈ Subgroup.centralizer {conjEx06Cycle} ↔ p = 1 ∨ p = conjEx06Cycle ∨ p = conjEx06Cycle⁻¹ := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  change p * conjEx06Cycle = conjEx06Cycle * p ↔ _
  revert p
  decide

theorem conjExercise06DAllConjugators (p : Perm (Fin 4)) :
    conjNamedAt p conjEx06Cycle = conjEx06Cycle⁻¹ ↔
    p = conjNamedWord [1,2] ∨ p = conjNamedWord [0,2] ∨ p = conjNamedWord [0,1] := by
  let coset := conjNamedConjugatorCosetEquiv conjEx06Cycle conjEx06Cycle⁻¹ conjEx06Swap (by decide)
  constructor
  · intro hp
    obtain ⟨c,hc⟩ := coset.surjective ⟨p,hp⟩
    have he : conjEx06Swap * c.val = p := congrArg Subtype.val hc
    rcases (conjEx06CycleCentralizer c.val).mp c.property with h | h | h
    · left
      rw [← he,h,mul_one]
      rfl
    · right; left
      rw [← he,h]
      decide
    · right; right
      rw [← he,h]
      decide
  · rintro (rfl | rfl | rfl) <;> decide

theorem conjExercise06D : ¬ ∃ p ∈ alternatingGroup (Fin 4), conjNamedAt p conjEx06Cycle = conjEx06Cycle⁻¹ := by
  rintro ⟨p,hp,he⟩
  rw [Perm.mem_alternatingGroup] at hp
  rcases (conjExercise06DAllConjugators p).mp he with rfl | rfl | rfl <;> revert hp <;> decide

theorem conjExercise06E :
    conjEx06Cycle⁻¹ ∈ alternatingGroup (Fin 4) ∧ conjNamedAt conjEx06Cycle⁻¹ conjEx06A = conjEx06B := by
  rw [Perm.mem_alternatingGroup]
  decide

end ConjugacyExerciseSix

end

section

section ConjugacyCentralizerAlignments

open Equiv Equiv.Perm
open Arche.Lessons.Permutations.Cycles
open Arche.Lessons.Permutations.OrderAndCycleType
open scoped BigOperators Nat

private abbrev conjugacySlot {n : ℕ} {m : Fin n → ℕ} (i : Fin n) (j : Fin (m i))
    (x : ZMod (i.val+1)) : orderCycleTemplateSlots m := Sigma.mk i (j,x)

def conjugacyTemplateCentralizer {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) : Subgroup (Perm X) :=
  Subgroup.centralizer {orderCycleTemplateRead F}

def conjugacySelfAlignment {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) (f : orderCycleTemplateChoices m) : Perm X :=
  cyclesRelabelPermutation F (orderCycleTemplateRewrite f)

/-- A self-alignment takes a bracket to one of the same length and then shifts its positions. -/
theorem conjugacySelfAlignmentAtEntry {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) (f : orderCycleTemplateChoices m)
    (i : Fin n) (j : Fin (m i)) (x : ZMod (i.val+1)) :
    conjugacySelfAlignment F f (F (conjugacySlot i j x)) =
      F (conjugacySlot i ((f i).1 j) ((f i).2 j+x)) := by
  rw [conjugacySelfAlignment,cyclesRelabelPermutationAtImage,orderCycleTemplateRewriteApply]

private theorem conjugacySelfAlignmentOne {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) :
    conjugacySelfAlignment F (fun _ => (1,0)) = 1 := by
  apply Equiv.ext
  intro x
  obtain ⟨⟨i,j,z⟩,rfl⟩ := F.surjective x
  change conjugacySelfAlignment F (fun _ => (1,0)) (F (conjugacySlot i j z)) = F (conjugacySlot i j z)
  simpa only [Equiv.Perm.one_apply,Pi.zero_apply,zero_add] using
    conjugacySelfAlignmentAtEntry F (fun _ => (1,0)) i j z

theorem conjugacySelfAlignmentMultiply {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) (f g : orderCycleTemplateChoices m) :
    conjugacySelfAlignment F f * conjugacySelfAlignment F g =
      conjugacySelfAlignment F (fun i =>
        ((f i).1*(g i).1,fun j => (f i).2 ((g i).1 j)+(g i).2 j)) := by
  simp only [conjugacySelfAlignment,← map_mul, orderCycleTemplateRewriteMultiply]

/-- Every permutation in the centralizer is one self-alignment, uniquely in both coordinates. -/
noncomputable def conjugacySelfAlignmentEquiv {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) :
    orderCycleTemplateChoices m ≃ conjugacyTemplateCentralizer F :=
  (orderCycleTemplateRewritings m).trans <|
    Equiv.subtypeEquiv (cyclesRelabelPermutation F).toEquiv (by
      intro p
      change (∀ a, p (orderCycleTemplateShift m a)=orderCycleTemplateShift m (p a)) ↔
        cyclesRelabelPermutation F p ∈ Subgroup.centralizer {orderCycleTemplateRead F}
      rw [Subgroup.mem_centralizer_singleton_iff]
      change _ ↔ cyclesRelabelPermutation F p * cyclesRelabelPermutation F (orderCycleTemplateShift m) =
        cyclesRelabelPermutation F (orderCycleTemplateShift m) * cyclesRelabelPermutation F p
      rw [← map_mul,← map_mul,(cyclesRelabelPermutation F).apply_eq_iff_eq]
      constructor
      · intro all
        exact Equiv.ext all
      · intro eq a
        exact congrArg (fun p : Perm (orderCycleTemplateSlots m) => p a) eq)

theorem conjugacySelfAlignmentEquivApply {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) (f : orderCycleTemplateChoices m) :
    (conjugacySelfAlignmentEquiv F f : Perm X) = conjugacySelfAlignment F f := rfl

theorem conjugacySelfAlignmentIff {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) (p : Perm X) :
    p ∈ conjugacyTemplateCentralizer F ↔
      ∃! f : orderCycleTemplateChoices m,
        ∀ i j x, p (F (conjugacySlot i j x)) =
          F (conjugacySlot i ((f i).1 j) ((f i).2 j+x)) := by
  have eq (f : orderCycleTemplateChoices m) :
      (∀ i j x, p (F (conjugacySlot i j x)) = F (conjugacySlot i ((f i).1 j) ((f i).2 j+x))) ↔
        conjugacySelfAlignment F f=p := by
    constructor
    · intro h
      apply Equiv.ext
      intro x
      obtain ⟨⟨i,j,a⟩,rfl⟩ := F.surjective x
      exact (conjugacySelfAlignmentAtEntry F f i j a).trans (h i j a).symm
    · intro h i j x
      rw [← h,conjugacySelfAlignmentAtEntry]
  constructor
  · intro hp
    obtain ⟨f,sets⟩ := (conjugacySelfAlignmentEquiv F).surjective ⟨p,hp⟩
    refine ⟨f,(eq f).mpr (congrArg Subtype.val sets), fun g hg => ?_⟩
    apply (conjugacySelfAlignmentEquiv F).injective
    apply Subtype.ext
    exact ((eq g).mp hg).trans (congrArg Subtype.val sets).symm
  · rintro ⟨f,h,_⟩
    have mem := (conjugacySelfAlignmentEquiv F f).property
    rwa [show (conjugacySelfAlignmentEquiv F f : Perm X)=p from (eq f).mp h] at mem

theorem conjugacyTemplateCentralizerCard {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) :
    Nat.card (conjugacyTemplateCentralizer F) = ∏ i : Fin n, (i.val+1)^(m i)*(m i)! := by
  rw [← Nat.card_congr (conjugacySelfAlignmentEquiv F),orderCycleTemplateChoiceCount]

theorem conjugacyCentralizerCardBySelfAlignments {n : ℕ} (p : Perm (Fin n)) :
    Nat.card (Subgroup.centralizer {p}) =
      ∏ i : Fin n, (i.val+1)^(orderCycleFullMultiplicity p i)*(orderCycleFullMultiplicity p i)! := by
  obtain ⟨F,hF⟩ := orderCycleTemplatePresentsEveryPermutation p
  have eq := conjugacyTemplateCentralizerCard F
  rwa [conjugacyTemplateCentralizer,hF] at eq

theorem conjugacySelfAlignmentMapsFixedPoints {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) (p : conjugacyTemplateCentralizer F) (a : X) :
    orderCycleTemplateRead F (p.val a)=p.val a ↔ orderCycleTemplateRead F a=a := by
  have commute := Subgroup.mem_centralizer_singleton_iff.mp p.property
  have eq : p.val (orderCycleTemplateRead F a)=orderCycleTemplateRead F (p.val a) :=
    congrArg (fun p : Perm X => p a) commute.eq
  rw [← eq,p.val.apply_eq_iff_eq]

end ConjugacyCentralizerAlignments

end

section

section ConjugacyCentralizerFactorization

open Equiv Equiv.Perm
open Arche.Lessons.Permutations.OrderAndCycleType
open scoped BigOperators Nat

abbrev ConjugacyRotationOffsets {n : ℕ} (m : Fin n → ℕ) :=
  ∀ i : Fin n, Fin (m i) → ZMod (i.val+1)

abbrev ConjugacyLengthShuffles {n : ℕ} (m : Fin n → ℕ) := ∀ i : Fin n, Perm (Fin (m i))

private def conjugacyRotateChoice {n : ℕ} {m : Fin n → ℕ} (d : ConjugacyRotationOffsets m) :
    orderCycleTemplateChoices m := fun i => (1,d i)

private def conjugacyShuffleChoice {n : ℕ} {m : Fin n → ℕ} (p : ConjugacyLengthShuffles m) :
    orderCycleTemplateChoices m := fun i => (p i,0)

def conjugacyRotate {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) : Multiplicative (ConjugacyRotationOffsets m) →* Perm X where
  toFun d := conjugacySelfAlignment F (conjugacyRotateChoice d.toAdd)
  map_one' := conjugacySelfAlignmentOne F
  map_mul' d e := by
    change conjugacySelfAlignment F (conjugacyRotateChoice (d.toAdd+e.toAdd)) =
      conjugacySelfAlignment F (conjugacyRotateChoice d.toAdd) * conjugacySelfAlignment F (conjugacyRotateChoice e.toAdd)
    rw [conjugacySelfAlignmentMultiply]
    congr 1

def conjugacyShuffle {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) : ConjugacyLengthShuffles m →* Perm X where
  toFun p := conjugacySelfAlignment F (conjugacyShuffleChoice p)
  map_one' := conjugacySelfAlignmentOne F
  map_mul' p q := by
    change conjugacySelfAlignment F (conjugacyShuffleChoice (p*q)) =
      conjugacySelfAlignment F (conjugacyShuffleChoice p) * conjugacySelfAlignment F (conjugacyShuffleChoice q)
    rw [conjugacySelfAlignmentMultiply]
    congr 1

theorem conjugacyRotateAtEntry {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) (d : ConjugacyRotationOffsets m)
    (i : Fin n) (j : Fin (m i)) (x : ZMod (i.val+1)) :
    conjugacyRotate F (Multiplicative.ofAdd d) (F (conjugacySlot i j x)) =
      F (conjugacySlot i j (d i j+x)) :=
  conjugacySelfAlignmentAtEntry F (fun i => (1,d i)) i j x

theorem conjugacyShuffleAtEntry {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) (p : ConjugacyLengthShuffles m)
    (i : Fin n) (j : Fin (m i)) (x : ZMod (i.val+1)) :
    conjugacyShuffle F p (F (conjugacySlot i j x))=F (conjugacySlot i (p i j) x) := by
  change conjugacySelfAlignment F (conjugacyShuffleChoice p) (F (conjugacySlot i j x)) = _
  rw [conjugacySelfAlignmentAtEntry]
  simp only [conjugacyShuffleChoice,Pi.zero_apply,zero_add]

theorem conjugacyRotateInjective {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) : Function.Injective (conjugacyRotate F) := by
  intro d e h
  have align : conjugacySelfAlignmentEquiv F (fun i => (1,d.toAdd i)) =
      conjugacySelfAlignmentEquiv F (fun i => (1,e.toAdd i)) := Subtype.ext h
  have eq := (conjugacySelfAlignmentEquiv F).injective align
  change d.toAdd=e.toAdd
  exact funext fun i => congrArg Prod.snd (congrFun eq i)

theorem conjugacyShuffleInjective {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) : Function.Injective (conjugacyShuffle F) := by
  intro p q h
  have align : conjugacySelfAlignmentEquiv F (fun i => (p i,0)) =
      conjugacySelfAlignmentEquiv F (fun i => (q i,0)) := Subtype.ext h
  have eq := (conjugacySelfAlignmentEquiv F).injective align
  exact funext fun i => congrArg Prod.fst (congrFun eq i)

def conjugacyRotationSubgroup {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) : Subgroup (Perm X) := (conjugacyRotate F).range

def conjugacyShuffleSubgroup {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) : Subgroup (Perm X) := (conjugacyShuffle F).range

theorem conjugacyRotationsLieInCentralizer {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) :
    conjugacyRotationSubgroup F ≤ conjugacyTemplateCentralizer F := by
  rintro _ ⟨d,rfl⟩
  exact (conjugacySelfAlignmentEquiv F (fun i => (1,d.toAdd i))).property

theorem conjugacyShufflesLieInCentralizer {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) :
    conjugacyShuffleSubgroup F ≤ conjugacyTemplateCentralizer F := by
  rintro _ ⟨p,rfl⟩
  exact (conjugacySelfAlignmentEquiv F (fun i => (p i,0))).property

noncomputable def conjugacyRotationsByOffsets {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) :
    Multiplicative (ConjugacyRotationOffsets m) ≃* conjugacyRotationSubgroup F :=
  MonoidHom.ofInjective (conjugacyRotateInjective F)

noncomputable def conjugacyShufflesByPermutations {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) : ConjugacyLengthShuffles m ≃* conjugacyShuffleSubgroup F :=
  MonoidHom.ofInjective (conjugacyShuffleInjective F)

theorem conjugacyRotationAndShuffleCardinalities {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) :
    Nat.card (conjugacyRotationSubgroup F)=(∏ i : Fin n, (i.val+1)^(m i)) ∧
    Nat.card (conjugacyShuffleSubgroup F)=(∏ i : Fin n, (m i)!) := by
  classical
  constructor
  · rw [← Nat.card_congr (conjugacyRotationsByOffsets F).toEquiv]
    change Nat.card (ConjugacyRotationOffsets m)=_
    rw [Nat.card_eq_fintype_card, Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro i _
    rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]
  · rw [← Nat.card_congr (conjugacyShufflesByPermutations F).toEquiv,
      Nat.card_eq_fintype_card,Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro i _
    rw [Fintype.card_perm,Fintype.card_fin]

/-- Rotate the destination bracket by the offset originally attached to its source. -/
theorem conjugacyRotationShuffleAtEntry {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) (d : ConjugacyRotationOffsets m)
    (p : ConjugacyLengthShuffles m) (i : Fin n) (j : Fin (m i)) (x : ZMod (i.val+1)) :
    (conjugacyRotate F (Multiplicative.ofAdd d) * conjugacyShuffle F p) (F (conjugacySlot i j x)) =
      F (conjugacySlot i (p i j) (d i (p i j)+x)) := by
  rw [Equiv.Perm.mul_apply,conjugacyShuffleAtEntry,conjugacyRotateAtEntry]

theorem conjugacyFactorizationOffsets {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) (f : orderCycleTemplateChoices m) :
    conjugacySelfAlignment F f =
      conjugacyRotate F (Multiplicative.ofAdd (fun i j => (f i).2 ((f i).1.symm j))) *
        conjugacyShuffle F (fun i => (f i).1) := by
  apply Equiv.ext
  intro x
  obtain ⟨⟨i,j,z⟩,rfl⟩ := F.surjective x
  have left := conjugacySelfAlignmentAtEntry F f i j z
  have right := conjugacyRotationShuffleAtEntry F (fun i j => (f i).2 ((f i).1.symm j))
    (fun i => (f i).1) i j z
  rw [left]
  simpa only [Equiv.symm_apply_apply] using right.symm

private theorem conjugacyRotationShuffleUnique {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) :
    Function.Injective (fun x : conjugacyRotationSubgroup F × conjugacyShuffleSubgroup F =>
      (x.1 : Perm X)*(x.2 : Perm X)) := by
  rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩ ⟨⟨c,hc⟩,⟨d,hd⟩⟩ e
  obtain ⟨fa,rfl⟩ := ha
  obtain ⟨fb,rfl⟩ := hb
  obtain ⟨fc,rfl⟩ := hc
  obtain ⟨fd,rfl⟩ := hd
  change conjugacyRotate F fa * conjugacyShuffle F fb = conjugacyRotate F fc * conjugacyShuffle F fd at e
  have compute (u : Multiplicative (ConjugacyRotationOffsets m)) (v : ConjugacyLengthShuffles m) :
      conjugacyRotate F u * conjugacyShuffle F v =
        conjugacySelfAlignment F (fun i => (v i,fun j => u.toAdd i (v i j))) := by
    change conjugacySelfAlignment F (conjugacyRotateChoice u.toAdd) *
      conjugacySelfAlignment F (conjugacyShuffleChoice v) = _
    rw [conjugacySelfAlignmentMultiply]
    congr 1
    funext i
    exact Prod.ext (one_mul _) (funext fun _ => add_zero _)
  rw [compute,compute] at e
  have eq := (conjugacySelfAlignmentEquiv F).injective (Subtype.ext e)
  have shug : fb=fd := funext fun i => congrArg Prod.fst (congrFun eq i)
  subst fd
  have rot : fa=fc := by
    change fa.toAdd=fc.toAdd
    funext i j
    have d := congrFun (congrArg Prod.snd (congrFun eq i)) ((fb i).symm j)
    simpa only [Equiv.apply_symm_apply] using d
  subst fc
  rfl

theorem conjugacyCentralizerUniqueRotationShuffle {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) (p : Perm X) :
    p ∈ conjugacyTemplateCentralizer F ↔
      ∃! q : conjugacyRotationSubgroup F × conjugacyShuffleSubgroup F,
        (q.1 : Perm X)*(q.2 : Perm X)=p := by
  constructor
  · intro hp
    obtain ⟨f,eq⟩ := (conjugacySelfAlignmentEquiv F).surjective ⟨p,hp⟩
    let a := Multiplicative.ofAdd (fun i j => (f i).2 ((f i).1.symm j))
    let b := fun i => (f i).1
    let q : conjugacyRotationSubgroup F × conjugacyShuffleSubgroup F :=
      (⟨conjugacyRotate F a,⟨a,rfl⟩⟩,⟨conjugacyShuffle F b,⟨b,rfl⟩⟩)
    have h : (q.1 : Perm X)*(q.2 : Perm X)=p :=
      (conjugacyFactorizationOffsets F f).symm.trans (congrArg Subtype.val eq)
    exact ⟨q,h,fun _ e => conjugacyRotationShuffleUnique F (e.trans h.symm)⟩
  · rintro ⟨q,rfl,_⟩
    exact (conjugacyTemplateCentralizer F).mul_mem
      (conjugacyRotationsLieInCentralizer F q.1.property)
      (conjugacyShufflesLieInCentralizer F q.2.property)

end ConjugacyCentralizerFactorization

end

section

section ConjugacyCentralizerGeneration

open Equiv Equiv.Perm
open Arche.Lessons.Permutations.OrderAndCycleType
open scoped BigOperators Nat

abbrev ConjugacyBrackets {n : ℕ} (m : Fin n → ℕ) := Σ i : Fin n, Fin (m i)

private def conjugacySingleOffset {n : ℕ} {m : Fin n → ℕ} (b : ConjugacyBrackets m)
    (x : ZMod (b.1.val+1)) : ConjugacyRotationOffsets m :=
  Pi.single b.1 (Pi.single b.2 x)

private theorem conjugacySingleOffsetOwn {n : ℕ} {m : Fin n → ℕ} (b : ConjugacyBrackets m)
    (x : ZMod (b.1.val+1)) : conjugacySingleOffset b x b.1 b.2=x := by
  simp [conjugacySingleOffset]

private theorem conjugacySingleOffsetOther {n : ℕ} {m : Fin n → ℕ}
    (b a : ConjugacyBrackets m) (x : ZMod (b.1.val+1)) (h : a≠b) :
    conjugacySingleOffset b x a.1 a.2=0 := by
  obtain ⟨i,j⟩ := b
  obtain ⟨v,k⟩ := a
  by_cases eq : v=i
  · subst v
    have ne : k≠j := fun e => h (e ▸ rfl)
    simp [conjugacySingleOffset,Pi.single_eq_of_ne ne]
  · simp [conjugacySingleOffset,Pi.single_eq_of_ne eq]

/-- The actual written cycle advances this bracket and fixes each other bracket. -/
def conjugacyBracketCycle {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) (b : ConjugacyBrackets m) : Perm X :=
  conjugacyRotate F (Multiplicative.ofAdd (conjugacySingleOffset b 1))

theorem conjugacyBracketCycleAtEntry {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) (b : ConjugacyBrackets m) (x : ZMod (b.1.val+1)) :
    conjugacyBracketCycle F b (F (conjugacySlot b.1 b.2 x))=F (conjugacySlot b.1 b.2 (x+1)) := by
  rw [conjugacyBracketCycle,conjugacyRotateAtEntry,conjugacySingleOffsetOwn,add_comm]

theorem conjugacyBracketCycleAtOtherEntry {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) (b a : ConjugacyBrackets m)
    (x : ZMod (a.1.val+1)) (h : a≠b) :
    conjugacyBracketCycle F b (F (conjugacySlot a.1 a.2 x))=F (conjugacySlot a.1 a.2 x) := by
  rw [conjugacyBracketCycle,conjugacyRotateAtEntry,conjugacySingleOffsetOther b a 1 h,zero_add]

theorem conjugacyBracketCycleSingleton {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) (b : ConjugacyBrackets m)
    (len : b.1.val+1=1) : conjugacyBracketCycle F b=1 := by
  apply Equiv.ext
  intro x
  obtain ⟨⟨i,j,z⟩,rfl⟩ := F.surjective x
  let a : ConjugacyBrackets m := ⟨i,j⟩
  change conjugacyBracketCycle F b (F (conjugacySlot a.1 a.2 z))=F (conjugacySlot a.1 a.2 z)
  by_cases e : a=b
  · subst b
    rw [conjugacyBracketCycleAtEntry]
    have zero : (1 : ZMod (a.1.val+1))=0 := by
      change ((1 : ℕ) : ZMod (a.1.val+1))=0
      rw [ZMod.natCast_eq_zero_iff,len]
    rw [zero,add_zero]
  · exact conjugacyBracketCycleAtOtherEntry F b a z e

theorem conjugacyBracketCyclePowerAtEntry {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) (b : ConjugacyBrackets m) (x : ZMod (b.1.val+1))
    (d : ℕ) : (conjugacyBracketCycle F b^d) (F (conjugacySlot b.1 b.2 x)) =
      F (conjugacySlot b.1 b.2 (x+d)) := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih,conjugacyBracketCycleAtEntry,Nat.cast_succ,add_assoc]

private theorem conjugacySingleOffsetSum {n : ℕ} {m : Fin n → ℕ}
    (d : ConjugacyRotationOffsets m) :
    (∑ b : ConjugacyBrackets m, conjugacySingleOffset b (d b.1 b.2))=d := by
  funext i j
  simp only [Finset.sum_apply]
  let a : ConjugacyBrackets m := ⟨i,j⟩
  rw [Finset.sum_eq_single a]
  · exact conjugacySingleOffsetOwn a (d i j)
  · intro b _ h
    exact conjugacySingleOffsetOther b a (d b.1 b.2) h.symm
  · simp

private theorem conjugacyZModOffsetAsPower {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) (b : ConjugacyBrackets m)
    (x : ZMod (b.1.val+1)) :
    conjugacyRotate F (Multiplicative.ofAdd (conjugacySingleOffset b x))=conjugacyBracketCycle F b^x.val := by
  rw [conjugacyBracketCycle,← map_pow]
  congr 1
  change conjugacySingleOffset b x=x.val • conjugacySingleOffset b 1
  funext i j
  let a : ConjugacyBrackets m := ⟨i,j⟩
  change conjugacySingleOffset b x a.1 a.2=x.val • conjugacySingleOffset b 1 a.1 a.2
  by_cases e : a=b
  · subst b
    rw [conjugacySingleOffsetOwn,conjugacySingleOffsetOwn,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
  · rw [conjugacySingleOffsetOther _ _ _ e,conjugacySingleOffsetOther _ _ _ e,nsmul_zero]

theorem conjugacyBracketPowersCommute {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) (b a : ConjugacyBrackets m) (k l : ℕ) :
    Commute (conjugacyBracketCycle F b^k) (conjugacyBracketCycle F a^l) := by
  unfold conjugacyBracketCycle
  rw [← map_pow (conjugacyRotate F),← map_pow (conjugacyRotate F)]
  exact (Commute.all _ _).map (conjugacyRotate F)

/-- Rotating all brackets is the product of those disjoint written cycle powers. -/
theorem conjugacyRotationProductOfCycles {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) (d : ConjugacyRotationOffsets m) :
    conjugacyRotate F (Multiplicative.ofAdd d) =
      Finset.univ.noncommProd (fun b : ConjugacyBrackets m => conjugacyBracketCycle F b^(d b.1 b.2).val)
        (fun a _ b _ _ => conjugacyBracketPowersCommute F a b _ _) := by
  let v (b : ConjugacyBrackets m) : Multiplicative (ConjugacyRotationOffsets m) :=
    Multiplicative.ofAdd (conjugacySingleOffset b (d b.1 b.2))
  have eq : Finset.univ.prod v=Multiplicative.ofAdd d := by
    change (∏ b, Multiplicative.ofAdd (conjugacySingleOffset b (d b.1 b.2)))=Multiplicative.ofAdd d
    rw [← ofAdd_sum,conjugacySingleOffsetSum d]
  rw [← eq,← Finset.noncommProd_eq_prod Finset.univ v,
    Finset.map_noncommProd Finset.univ v (fun _ _ _ _ _ => Commute.all _ _) (conjugacyRotate F)]
  congr 1
  funext b
  exact conjugacyZModOffsetAsPower F b (d b.1 b.2)

theorem conjugacyRotationSubgroupGeneratedByCycles {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) :
    conjugacyRotationSubgroup F=Subgroup.closure (Set.range (conjugacyBracketCycle F)) := by
  apply le_antisymm
  · rintro _ ⟨d,rfl⟩
    change conjugacyRotate F (Multiplicative.ofAdd d.toAdd)∈_
    rw [conjugacyRotationProductOfCycles]
    apply Subgroup.noncommProd_mem
    intro b _
    exact (Subgroup.closure (Set.range (conjugacyBracketCycle F))).pow_mem
      (Subgroup.subset_closure (Set.mem_range_self b)) _
  · rw [Subgroup.closure_le]
    rintro _ ⟨b,rfl⟩
    exact ⟨_,rfl⟩

theorem conjugacyRotationSubgroupAbelian {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) :
    ∀ a b : conjugacyRotationSubgroup F, Commute a b := by
  rintro ⟨a,u,rfl⟩ ⟨b,v,rfl⟩
  exact (Commute.all u v).map (conjugacyRotate F).rangeRestrict

end ConjugacyCentralizerGeneration

end

section

section ConjugacyCentralizerDistinctLengths

open Equiv Equiv.Perm
open Arche.Lessons.Permutations.OrderAndCycleType
open scoped BigOperators Nat

private theorem conjugacyBracketSlotInjective {n : ℕ} {m : Fin n → ℕ} (b : ConjugacyBrackets m) :
    Function.Injective (conjugacySlot b.1 b.2) := by
  intro x y he
  have h : (b.2,x)=(b.2,y) := (Sigma.mk.inj_iff.mp he).2.eq
  exact congrArg Prod.snd h

private theorem conjugacyNontrivialBracketMoves {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) (b : ConjugacyBrackets m) (large : 1<b.1.val+1)
    (x : ZMod (b.1.val+1)) :
    conjugacyBracketCycle F b (F (conjugacySlot b.1 b.2 x)) ≠ F (conjugacySlot b.1 b.2 x) := by
  rw [conjugacyBracketCycleAtEntry]
  intro eq
  have shift : x+1=x := conjugacyBracketSlotInjective b (F.injective eq)
  have impossible : ((1 : ℕ) : ZMod (b.1.val+1))=0 :=
    add_left_cancel (shift.trans (add_zero _).symm)
  have dvd := (ZMod.natCast_eq_zero_iff 1 (b.1.val+1)).mp impossible
  exact (not_le_of_gt large) (Nat.le_of_dvd Nat.one_pos dvd)

theorem conjugacyBracketCycleOfNontrivialLength {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) (b : ConjugacyBrackets m) (large : 1<b.1.val+1) :
    (conjugacyBracketCycle F b).IsCycle := by
  refine ⟨F (conjugacySlot b.1 b.2 0),conjugacyNontrivialBracketMoves F b large 0,?_⟩
  intro y moved
  obtain ⟨⟨i,j,z⟩,rfl⟩ := F.surjective y
  let a : ConjugacyBrackets m := ⟨i,j⟩
  change (conjugacyBracketCycle F b).SameCycle (F (conjugacySlot b.1 b.2 0))
    (F (conjugacySlot a.1 a.2 z))
  have same : a=b := Classical.byContradiction fun h => moved (conjugacyBracketCycleAtOtherEntry F b a z h)
  subst b
  refine ⟨z.val,?_⟩
  rw [zpow_natCast,conjugacyBracketCyclePowerAtEntry,zero_add,ZMod.natCast_zmod_val]

theorem conjugacyBracketCycleSupportCard {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    [Fintype X] [DecidableEq X] (F : orderCycleTemplateSlots m ≃ X)
    (b : ConjugacyBrackets m) (large : 1<b.1.val+1) :
    (conjugacyBracketCycle F b).supportFinset.card=b.1.val+1 := by
  let e : ZMod (b.1.val+1) ↪ X := ⟨fun x => F (conjugacySlot b.1 b.2 x),
    fun _ _ h => conjugacyBracketSlotInjective b (F.injective h)⟩
  have eq : (conjugacyBracketCycle F b).supportFinset = Finset.univ.map e := by
    ext y
    rw [mem_supportFinset_iff,Finset.mem_map]
    constructor
    · intro moved
      obtain ⟨⟨i,j,z⟩,rfl⟩ := F.surjective y
      let a : ConjugacyBrackets m := ⟨i,j⟩
      have same : a=b := Classical.byContradiction fun h => moved (conjugacyBracketCycleAtOtherEntry F b a z h)
      subst b
      exact ⟨z,Finset.mem_univ _,rfl⟩
    · rintro ⟨z,_,rfl⟩
      exact conjugacyNontrivialBracketMoves F b large z
  rw [eq,Finset.card_map,Finset.card_univ,ZMod.card]

theorem conjugacyOddBracketCycleSign {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    [Fintype X] [DecidableEq X] (F : orderCycleTemplateSlots m ≃ X)
    (b : ConjugacyBrackets m) (odd : Odd (b.1.val+1)) :
    Equiv.Perm.sign (conjugacyBracketCycle F b)=1 := by
  by_cases large : 1<b.1.val+1
  · rw [(conjugacyBracketCycleOfNontrivialLength F b large).sign,
      conjugacyBracketCycleSupportCard F b large,odd.neg_one_pow,neg_neg]
  · rw [conjugacyBracketCycleSingleton F b (by omega),map_one]

theorem conjugacyDistinctLengthsShuffleTrivial {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) (distinct : ∀ i, m i≤1) :
    conjugacyShuffleSubgroup F=⊥ := by
  apply le_antisymm ?_ bot_le
  rintro p ⟨v,rfl⟩
  have vanishes : v=1 := by
    funext i
    apply Equiv.ext
    intro x
    have d := distinct i
    have left := (v i x).isLt
    have right := x.isLt
    change v i x=x
    exact Fin.ext (by omega)
  rw [vanishes,map_one]
  exact Subgroup.one_mem _

theorem conjugacyDistinctLengthsNoShuffles {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) (distinct : ∀ i, m i≤1) :
    conjugacyTemplateCentralizer F=conjugacyRotationSubgroup F := by
  refine le_antisymm ?_ (conjugacyRotationsLieInCentralizer F)
  intro x hx
  obtain ⟨⟨u,v⟩,rfl,_⟩ := (conjugacyCentralizerUniqueRotationShuffle F x).mp hx
  let w : Perm X := v.val
  have h : w∈conjugacyShuffleSubgroup F := v.property
  rw [conjugacyDistinctLengthsShuffleTrivial F distinct,Subgroup.mem_bot] at h
  change (u.val*w)∈conjugacyRotationSubgroup F
  rw [h,mul_one]
  exact u.property

theorem conjugacyCycleLengthProduct {n : ℕ} (m : Fin n → ℕ) :
    (∏ b : ConjugacyBrackets m, (b.1.val+1)) = ∏ i : Fin n, (i.val+1)^(m i) := by
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro i _
  change (∏ _ : Fin (m i), (i.val+1)) = (i.val+1)^(m i)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem conjugacyDistinctLengthsCentralizer {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) (distinct : ∀ i, m i≤1) :
    conjugacyTemplateCentralizer F=Subgroup.closure (Set.range (conjugacyBracketCycle F)) ∧
    (∀ a b : conjugacyTemplateCentralizer F, Commute a b) ∧
    Nat.card (conjugacyTemplateCentralizer F)=(∏ b : ConjugacyBrackets m, (b.1.val+1)) := by
  rw [conjugacyDistinctLengthsNoShuffles F distinct,conjugacyCycleLengthProduct]
  exact ⟨conjugacyRotationSubgroupGeneratedByCycles F,conjugacyRotationSubgroupAbelian F,
    (conjugacyRotationAndShuffleCardinalities F).1⟩

theorem conjugacyDistinctLengthsClassSize {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    [Fintype X] (F : orderCycleTemplateSlots m ≃ X) (distinct : ∀ i, m i≤1) :
    (conjugatesOf (orderCycleTemplateRead F)).ncard =
      (Fintype.card X)! / (∏ b : ConjugacyBrackets m, (b.1.val+1)) := by
  rw [← Subgroup.index_centralizer_eq_ncard,Subgroup.index_eq_card_div,Nat.card_perm,
    Nat.card_eq_fintype_card]
  exact congrArg (fun k => (Fintype.card X)! / k) (conjugacyDistinctLengthsCentralizer F distinct).2.2

theorem conjugacyDistinctOddLengthsEven {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    [Fintype X] [DecidableEq X] (F : orderCycleTemplateSlots m ≃ X) (distinct : ∀ i, m i≤1)
    (odd : ∀ i, m i≠0 → Odd (i.val+1)) :
    conjugacyTemplateCentralizer F ≤ alternatingGroup X := by
  rw [(conjugacyDistinctLengthsCentralizer F distinct).1,Subgroup.closure_le]
  rintro _ ⟨b,rfl⟩
  exact Equiv.Perm.mem_alternatingGroup.mpr
    (conjugacyOddBracketCycleSign F b (odd b.1 (Nat.ne_of_gt (Nat.zero_lt_of_lt b.2.isLt))))

end ConjugacyCentralizerDistinctLengths

section ConjugacyCentralizerArbitraryPermutation

open Equiv Equiv.Perm
open Arche.Lessons.Permutations.OrderAndCycleType
open scoped BigOperators Nat

theorem conjugacyCentralizerAsRotationsAndShuffles {n : ℕ} (p : Perm (Fin n)) :
    ∃ F : orderCycleTemplateSlots (orderCycleFullMultiplicity p) ≃ Fin n,
      orderCycleTemplateRead F=p ∧
      conjugacyRotationSubgroup F=Subgroup.closure (Set.range (conjugacyBracketCycle F)) ∧
      conjugacyRotationSubgroup F ≤ Subgroup.centralizer {p} ∧
      conjugacyShuffleSubgroup F ≤ Subgroup.centralizer {p} ∧
      (∀ q ∈ Subgroup.centralizer {p},
        ∃! a : conjugacyRotationSubgroup F × conjugacyShuffleSubgroup F,
          (a.1 : Perm (Fin n))*(a.2 : Perm (Fin n))=q) := by
  obtain ⟨F,hF⟩ := orderCycleTemplatePresentsEveryPermutation p
  refine ⟨F,hF,conjugacyRotationSubgroupGeneratedByCycles F,?_,?_,?_⟩
  · simpa only [conjugacyTemplateCentralizer,hF] using conjugacyRotationsLieInCentralizer F
  · simpa only [conjugacyTemplateCentralizer,hF] using conjugacyShufflesLieInCentralizer F
  · intro q hq
    exact (conjugacyCentralizerUniqueRotationShuffle F q).mp (by rwa [conjugacyTemplateCentralizer,hF])

theorem conjugacyCentralizerOfDistinctCycleLengths {n : ℕ} (p : Perm (Fin n))
    (distinct : ∀ i, orderCycleFullMultiplicity p i≤1) :
    ∃ F : orderCycleTemplateSlots (orderCycleFullMultiplicity p) ≃ Fin n,
      orderCycleTemplateRead F=p ∧
      Subgroup.centralizer {p}=Subgroup.closure (Set.range (conjugacyBracketCycle F)) ∧
      (∀ a b : Subgroup.centralizer {p}, Commute a b) ∧
      Nat.card (Subgroup.centralizer {p}) =
        ∏ b : ConjugacyBrackets (orderCycleFullMultiplicity p), (b.1.val+1) ∧
      (conjugatesOf p).ncard =
        n ! / (∏ b : ConjugacyBrackets (orderCycleFullMultiplicity p), (b.1.val+1)) ∧
      ((∀ i, orderCycleFullMultiplicity p i≠0 → Odd (i.val+1)) →
        Subgroup.centralizer {p} ≤ alternatingGroup (Fin n)) := by
  obtain ⟨F,hF⟩ := orderCycleTemplatePresentsEveryPermutation p
  refine ⟨F,hF,?_,?_,?_,?_,?_⟩
  · simpa only [conjugacyTemplateCentralizer,hF] using (conjugacyDistinctLengthsCentralizer F distinct).1
  · intro a b
    have eq : conjugacyTemplateCentralizer F=Subgroup.centralizer {p} := by
      rw [conjugacyTemplateCentralizer,hF]
    have h := (conjugacyDistinctLengthsCentralizer F distinct).2.1
      ⟨a.val,eq.symm ▸ a.property⟩ ⟨b.val,eq.symm ▸ b.property⟩
    apply Subtype.ext
    exact congrArg (fun q : conjugacyTemplateCentralizer F => q.val) h.eq
  · simpa only [conjugacyTemplateCentralizer,hF] using (conjugacyDistinctLengthsCentralizer F distinct).2.2
  · simpa only [hF,Fintype.card_fin] using conjugacyDistinctLengthsClassSize F distinct
  · intro odd
    simpa only [conjugacyTemplateCentralizer,hF] using conjugacyDistinctOddLengthsEven F distinct odd

end ConjugacyCentralizerArbitraryPermutation

end

section

section ConjugacyLongAndCentreDirect

open Equiv

/-- The forward and inverse commuting maps both preserve fixed points. -/
theorem conjFixedPointsByCommutation {X : Type*} (p q : Perm X) (comm : Commute p q) (x : X) :
    p (q x) = q x ↔ p x = x := by
  have move (d : Perm X) (h : Commute p d) (y : X) (hy : p y = y) : p (d y) = d y := by
    have he := congrArg (fun z : Perm X => z y) h.eq
    change p (d y) = d (p y) at he
    exact he.trans (congrArg d hy)
  constructor
  · intro h
    have hi := move q⁻¹ comm.inv_right (q x) h
    change p (q.symm (q x)) = q.symm (q x) at hi
    simpa only [Equiv.symm_apply_apply] using hi
  · exact move q comm x

/-- Following the orbit of one moved point fixes the action of the conjugator on the entire cycle. -/
theorem conjLongCycleAgreeByFollowing {X : Type*} [Fintype X] [DecidableEq X] (p q : Perm X)
    (cyclic : p.IsCycle) (comm : Commute p q) (a : X) (moved : p a ≠ a) :
    ∃ j : ℕ, ∀ x, p x ≠ x → q x = (p ^ j) x := by
  have movQ : p (q a) ≠ q a := fun h => moved ((conjFixedPointsByCommutation p q comm a).mp h)
  obtain ⟨j, hj⟩ := cyclic.exists_pow_eq moved movQ
  refine ⟨j, fun x hx => ?_⟩
  obtain ⟨t, ht⟩ := cyclic.exists_pow_eq moved hx
  calc q x = q ((p ^ t) a) := congrArg q ht.symm
    _ = (p ^ t) (q a) := congrArg (fun z : Perm X => z a) (comm.pow_left t).eq.symm
    _ = (p ^ t) ((p ^ j) a) := congrArg (fun z => (p ^ t) z) hj.symm
    _ = (p ^ j) ((p ^ t) a) := congrArg (fun z : Perm X => z a) ((Commute.refl p).pow_pow t j).eq
    _ = (p ^ j) x := congrArg (fun z => (p ^ j) z) ht

theorem conjLongCycleCentralizerByFollowing {X : Type*} [Fintype X] [DecidableEq X]
    (p : Perm X) (cyclic : p.IsCycle) (long : Fintype.card X - p.supportFinset.card ≤ 1) :
    Subgroup.centralizer {p} = Subgroup.zpowers p := by
  apply le_antisymm _ (Subgroup.zpowers_le_centralizer_singleton p)
  intro q hq
  have comm := (Subgroup.mem_centralizer_singleton_iff.mp hq).symm
  obtain ⟨a,ma⟩ : ∃ a, p a ≠ a := by
    by_contra! h
    exact cyclic.ne_one (Equiv.ext h)
  obtain ⟨j,agrees⟩ := conjLongCycleAgreeByFollowing p q cyclic comm a ma
  refine ⟨j, Equiv.ext ?_⟩
  intro x
  by_cases fixed : p x = x
  · have card : p.supportFinsetᶜ.card ≤ 1 := by
      rw [Finset.card_compl]
      exact long
    have qfixed := (conjFixedPointsByCommutation p q comm x).mpr fixed
    have qx : q x = x := Finset.card_le_one_iff.mp card
      (by simpa [Perm.mem_supportFinset_iff] using qfixed) (by simpa [Perm.mem_supportFinset_iff] using fixed)
    exact (by simpa only [zpow_natCast] using (Perm.pow_apply_eq_self_of_apply_eq_self fixed j).trans qx.symm)
  · simpa only [zpow_natCast] using (agrees x fixed).symm

theorem conjLongCycleCentralizerCountByFollowing {X : Type*} [Fintype X] [DecidableEq X]
    (p : Perm X) (cyclic : p.IsCycle) (long : Fintype.card X - p.supportFinset.card ≤ 1) :
    Nat.card (Subgroup.centralizer {p}) = p.supportFinset.card := by
  rw [conjLongCycleCentralizerByFollowing p cyclic long, Nat.card_zpowers, cyclic.orderOf]

/-- Orbit–stabilizer for conjugation, used before counting the conjugacy class. -/
theorem conjClassTimesCentralizer {G : Type*} [Group G] [Fintype G] (g : G) :
    Nat.card {q : G | IsConj g q} * Nat.card (Subgroup.centralizer {g}) = Fintype.card G := by
  classical
  rw [Nat.card_eq_fintype_card, Subgroup.nat_card_centralizer_nat_card_stabilizer,
    Nat.card_eq_fintype_card]
  convert MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) g
  · simp only [Set.mem_eq_mem, ConjAct.mem_orbit_conjAct, isConj_comm]
  · rfl

theorem conjLongCycleClassTimesLength {X : Type*} [Fintype X] [DecidableEq X]
    (p : Perm X) (cyclic : p.IsCycle) (long : Fintype.card X - p.supportFinset.card ≤ 1) :
    Nat.card {q : Perm X | IsConj p q} * p.supportFinset.card = (Fintype.card X).factorial := by
  classical
  let k := p.supportFinset.card
  have k2 : 2 ≤ k := cyclic.two_le_card_supportFinset
  have sp : k ≤ Fintype.card X := p.supportFinset.card_le_univ
  have extra : (Fintype.card X - k).factorial = 1 := by interval_cases (Fintype.card X - k) <;> decide
  have cl : Nat.card {q : Perm X | IsConj p q} =
      (Finset.univ.filter fun q : Perm X => q.cycleType = {k}).card := by
    let B := Finset.univ.filter fun q : Perm X => q.cycleType = {k}
    let e : {q : Perm X | IsConj p q} ≃ B := Equiv.subtypeEquivRight fun q => by
      change IsConj p q ↔ q ∈ B
      rw [Perm.isConj_iff_cycleType_eq, cyclic.cycleType]
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      exact eq_comm
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [cl]
  have arithmetic := Perm.card_of_cycleType_mul_eq X ({k} : Multiset ℕ)
  simpa [Multiset.sum_singleton, Multiset.prod_singleton, extra, k2, sp] using arithmetic

theorem conjLongCycleCentralizerByCounting {X : Type*} [Fintype X] [DecidableEq X]
    (p : Perm X) (cyclic : p.IsCycle) (long : Fintype.card X - p.supportFinset.card ≤ 1) :
    Subgroup.centralizer {p} = Subgroup.zpowers p := by
  have size := conjClassTimesCentralizer p
  rw [Fintype.card_perm, ← conjLongCycleClassTimesLength p cyclic long] at size
  have nonempty : 0 < Nat.card {q : Perm X | IsConj p q} :=
    Nat.card_pos_iff.mpr ⟨⟨⟨p, IsConj.refl p⟩⟩, inferInstance⟩
  have hcard := (Nat.mul_left_cancel_iff nonempty).mp size
  symm
  apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le_centralizer_singleton p)
  rw [hcard, Nat.card_zpowers, cyclic.orderOf]

theorem conjCentreMovesArrow {X : Type*} [DecidableEq X] (p : Perm X)
    (third : ∀ a b : X, a ≠ b → ∃ c, c ≠ a ∧ c ≠ b) (notId : p ≠ 1) :
    ∃ a b c, p a = b ∧ b ≠ a ∧ c ≠ a ∧ c ≠ b ∧
      (Equiv.swap b c * p * (Equiv.swap b c)⁻¹) a = c := by
  obtain ⟨a,ha⟩ : ∃ a, p a ≠ a := by
    by_contra! h
    exact notId (Equiv.ext h)
  obtain ⟨c,hca,hcb⟩ := third a (p a) ha.symm
  refine ⟨a,p a,c,rfl,ha,hca,hcb,?_⟩
  change Equiv.swap (p a) c (p ((Equiv.swap (p a) c).symm a)) = c
  rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne ha.symm hca.symm, Equiv.swap_apply_left]

theorem conjCentreByRedirecting {X : Type*} [DecidableEq X]
    (third : ∀ a b : X, a ≠ b → ∃ c, c ≠ a ∧ c ≠ b) : Subgroup.center (Perm X) = ⊥ := by
  apply le_antisymm _ bot_le
  intro p hp
  apply Subgroup.mem_bot.mpr
  by_contra h
  obtain ⟨a,b,c,hab,_,_,hcb,redirect⟩ := conjCentreMovesArrow p third h
  have center := Subgroup.mem_center_iff.mp hp (Equiv.swap b c)
  rw [center,mul_assoc,mul_inv_cancel,mul_one,hab] at redirect
  exact hcb redirect.symm

theorem conjCentreFinByRedirecting (n : ℕ) (large : 3 ≤ n) : Subgroup.center (Perm (Fin n)) = ⊥ := by
  apply conjCentreByRedirecting
  intro a b hab
  by_contra! h
  have univ : (Finset.univ : Finset (Fin n)) ⊆ {a,b} := by
    intro c _
    simpa only [Finset.mem_insert, Finset.mem_singleton] using or_iff_not_imp_left.mpr (h c)
  have := Finset.card_le_card univ
  rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem (by simpa using hab), Finset.card_singleton] at this
  omega

end ConjugacyLongAndCentreDirect

end

section

section ConjugacyCentreFactorialBlocks

open Finset

/-- The block from `i*t+1` through `i*t+i` bounds its largest factor. -/
private theorem conjCentreIndividualBlock (i t : ℕ) (ipos : 0 < i) :
    i * (t + 1) ≤ (i*t+1).ascFactorial i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ipos.ne'
  rw [Nat.ascFactorial_succ]
  have factor : (j + 1) * (t + 1) = ((j + 1) * t + 1 + j) := by ring
  rw [factor]
  exact Nat.le_mul_of_pos_right _ (Nat.ascFactorial_pos _ _)

/-- When the preceding factor is greater than one the block bound is strict. -/
private theorem conjCentreIndividualBlockStrict (i t : ℕ) (two : 2 ≤ i)
    (large : 2 < i * (t + 1)) : i * (t + 1) < (i*t+1).ascFactorial i := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
  rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ]
  have factor : (j + 2) * (t + 1) = (j + 2) * t + 1 + (j + 1) := by ring
  rw [factor] at large ⊢
  have preceding : 1 < (j + 2) * t + 1 + j := by omega
  have rest : 0 < ((j + 2)*t+1).ascFactorial j := Nat.ascFactorial_pos _ _
  have inner : 1 < ((j + 2)*t+1+j) * ((j + 2)*t+1).ascFactorial j :=
    preceding.trans_le (Nat.le_mul_of_pos_right _ rest)
  simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left inner (by omega : 0 < (j + 2)*t+1+(j+1))

private theorem conjCentreFactorialSplitInBlocks (i m : ℕ) :
    ∏ t ∈ range m, (i*t+1).ascFactorial i = (i*m).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, ih, Nat.factorial_mul_ascFactorial, Nat.mul_succ]

private theorem conjCentreLastFactorsProduct (i m : ℕ) :
    ∏ t ∈ range m, i * (t + 1) = i ^ m * m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, ih, pow_succ, Nat.factorial_succ]
    ring

theorem conjCentreBlockFactorialBound (i m : ℕ) (ipos : 0 < i) :
    i ^ m * m.factorial ≤ (i * m).factorial := by
  rw [← conjCentreFactorialSplitInBlocks, ← conjCentreLastFactorsProduct]
  exact Finset.prod_le_prod fun t _ => conjCentreIndividualBlock i t ipos

theorem conjCentreBlockFactorialEquality (i m : ℕ) (ipos : 0 < i) (mpos : 0 < m) :
    i ^ m * m.factorial = (i * m).factorial ↔ i = 1 ∨ (i = 2 ∧ m = 1) := by
  constructor
  · intro equality
    by_contra! h
    have two : 2 ≤ i := by omega
    obtain ⟨t,tm,large⟩ : ∃ t, t < m ∧ 2 < i * (t + 1) := by
      by_cases itwo : i = 2
      · refine ⟨1, ?_, ?_⟩
        · have := h.2 itwo
          omega
        · omega
      · exact ⟨0,mpos,by simpa using (show 2 < i by omega)⟩
    have strict := Finset.prod_lt_prod₀
      (s := range m) (f := fun t => i * (t + 1)) (g := fun t => (i*t+1).ascFactorial i)
      (fun r _ => Nat.mul_pos ipos (Nat.succ_pos r))
      (fun r _ => conjCentreIndividualBlock i r ipos)
      ⟨t, mem_range.mpr tm, conjCentreIndividualBlockStrict i t two large⟩
    rw [conjCentreFactorialSplitInBlocks, conjCentreLastFactorsProduct, equality] at strict
    exact (lt_irrefl _) strict
  · rintro (rfl | ⟨rfl,rfl⟩)
    · simp
    · decide

theorem conjCentreInteriorChooseLower (n k : ℕ) (kpos : 0 < k) (klt : k < n) : n ≤ n.choose k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero kpos.ne'
    by_cases h0 : r = 0
    · subst r
      simp
    by_cases htop : r + 1 = n
    · have hSym : (n + 1).choose ((n + 1) - 1) = (n + 1).choose 1 := Nat.choose_symm (by omega)
      rw [show r.succ = n + 1 - 1 by omega, hSym, Nat.choose_one_right]
    rw [Nat.choose_succ_succ]
    have first := ih r (by omega) (by omega)
    have second : 0 < n.choose r.succ := Nat.choose_pos (by omega)
    omega

theorem conjCentreFactorialsPair (a b : ℕ) :
    a.factorial * b.factorial ≤ (a + b).factorial ∧
      (a.factorial * b.factorial = (a + b).factorial ↔ a = 0 ∨ b = 0) := by
  have chooseEq : (a + b).choose a * (a.factorial * b.factorial) = (a + b).factorial := by
    rw [← Nat.mul_assoc]
    rw [Nat.choose_symm_add]
    exact Nat.add_choose_mul_factorial_mul_factorial a b
  have positive : 0 < (a + b).choose a := Nat.choose_pos (Nat.le_add_right _ _)
  refine ⟨by rw [← chooseEq]; exact Nat.le_mul_of_pos_left _ positive, ?_⟩
  constructor
  · intro h
    by_contra! hn
    have lower := conjCentreInteriorChooseLower (a + b) a (by omega) (by omega)
    have prodPos := Nat.mul_pos (Nat.factorial_pos a) (Nat.factorial_pos b)
    have strict : a.factorial * b.factorial < (a + b).choose a * (a.factorial * b.factorial) := by
      have lowerChoose : 1 < (a+b).choose a := by omega
      simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right lowerChoose prodPos
    rw [chooseEq, ← h] at strict
    exact (lt_irrefl _) strict
  · rintro (rfl | rfl) <;> simp

theorem conjCentreCombinedFactorials {T : Type*} (s : Finset T) (f : T → ℕ) :
    (∏ i ∈ s, (f i).factorial) ≤ (∑ i ∈ s, f i).factorial ∧
    ((∏ i ∈ s, (f i).factorial) = (∑ i ∈ s, f i).factorial ↔
      ∀ a ∈ s, ∀ b ∈ s, f a ≠ 0 → f b ≠ 0 → a = b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    let A := f a
    let B := ∑ x ∈ s, f x
    have pair := conjCentreFactorialsPair A B
    have lower := Nat.mul_le_mul_left A.factorial ih.1
    have le := lower.trans pair.1
    refine ⟨le, ?_⟩
    constructor
    · intro equal
      have pairEq := le_antisymm pair.1 (equal.symm ▸ lower)
      have tailEq := Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos A) (equal.trans pairEq.symm)
      have tail := ih.2.mp tailEq
      have degenerate := pair.2.mp pairEq
      intro x hx y hy nx ny
      rcases mem_insert.mp hx with he | hx <;> rcases mem_insert.mp hy with hf | hy
      · exact he.trans hf.symm
      · subst x
        exact ((degenerate.elim nx fun h => ny (Finset.sum_eq_zero_iff.mp h _ hy))).elim
      · subst y
        exact ((degenerate.elim ny fun h => nx (Finset.sum_eq_zero_iff.mp h _ hx))).elim
      · exact tail _ hx _ hy nx ny
    · intro solo
      have tailEq := ih.2.mpr fun x hx y hy nx ny =>
        solo x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) nx ny
      have either : A = 0 ∨ B = 0 := by
        by_cases h0 : A = 0
        · exact Or.inl h0
        · refine Or.inr (Finset.sum_eq_zero_iff.mpr fun x hx => ?_)
          by_contra h
          have eq := solo a (mem_insert_self _ _) x (mem_insert_of_mem hx) h0 h
          exact ha (eq ▸ hx)
      rw [tailEq]
      exact pair.2.mpr either

end ConjugacyCentreFactorialBlocks

end

section

section ConjugacyCentreCardinality

open Equiv Finset

theorem conjCentreIffSingletonClass {G : Type*} [Group G] (g : G) :
    g ∈ Subgroup.center G ↔ Nat.card {q : G | IsConj g q} = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · intro hg
    refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨g, IsConj.refl g⟩⟩⟩
    have he (q : {q : G | IsConj g q}) : q.val = g := by
      obtain ⟨c,hc⟩ := isConj_iff.mp q.property
      rw [Subgroup.mem_center_iff.mp hg c, mul_assoc, mul_inv_cancel, mul_one] at hc
      exact hc.symm
    exact (he a).trans (he b).symm
  · rintro ⟨single,_⟩
    apply Subgroup.mem_center_iff.mpr
    intro c
    have he : c * g * c⁻¹ = g := congrArg Subtype.val (single.elim
      ⟨c*g*c⁻¹,isConj_iff.mpr ⟨c,rfl⟩⟩ ⟨g,IsConj.refl _⟩)
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using mul_inv_eq_iff_eq_mul.mp he

theorem conjCentreIffFullCentralizerCard {G : Type*} [Group G] [Fintype G] (g : G) :
    g ∈ Subgroup.center G ↔ Nat.card (Subgroup.centralizer {g}) = Fintype.card G := by
  rw [conjCentreIffSingletonClass]
  have orbit := conjClassTimesCentralizer g
  constructor
  · intro h
    simpa only [h, one_mul] using orbit
  · intro h
    rw [h] at orbit
    exact (Nat.mul_right_cancel_iff Fintype.card_pos).mp (orbit.trans (one_mul _).symm)

/-- The arithmetic bounds compare the rotations and block permutations against all permutations of each block. -/
theorem conjCentreTypeArithmetic (s : Finset ℕ) (m : ℕ → ℕ) (ipos : ∀ i ∈ s, 0 < i) :
    (∏ i ∈ s, i ^ m i * (m i).factorial) ≤ ∏ i ∈ s, (i * m i).factorial :=
  Finset.prod_le_prod fun i hi => conjCentreBlockFactorialBound i (m i) (ipos i hi)

private theorem conjCentreEqualityForcesBlocks (s : Finset ℕ) (m : ℕ → ℕ)
    (ipos : ∀ i ∈ s, 0 < i) (mpos : ∀ i ∈ s, 0 < m i)
    (full : (∏ i ∈ s, i ^ m i * (m i).factorial) = (∑ i ∈ s, i * m i).factorial) :
    (∀ i ∈ s, i = 1 ∨ (i = 2 ∧ m i = 1)) ∧ ∀ i ∈ s, ∀ j ∈ s, i = j := by
  have ar := conjCentreTypeArithmetic s m ipos
  have combined := conjCentreCombinedFactorials s (fun i => i * m i)
  have he : (∏ i ∈ s, (i * m i).factorial) = (∑ i ∈ s, i * m i).factorial := by
    apply le_antisymm combined.1
    rwa [full] at ar
  refine ⟨?_, fun i hi j hj => combined.2.mp he i hi j hj
    (Nat.mul_pos (ipos i hi) (mpos i hi)).ne' (Nat.mul_pos (ipos j hj) (mpos j hj)).ne'⟩
  intro i hi
  apply (conjCentreBlockFactorialEquality i (m i) (ipos i hi) (mpos i hi)).mp
  by_contra ne
  have strict := Finset.prod_lt_prod₀
    (s := s) (f := fun i => i ^ m i * (m i).factorial) (g := fun i => (i * m i).factorial)
    (fun j hj => Nat.mul_pos (pow_pos (ipos j hj) _) (Nat.factorial_pos _))
    (fun j hj => conjCentreBlockFactorialBound j _ (ipos j hj))
    ⟨i,hi,lt_of_le_of_ne (conjCentreBlockFactorialBound i _ (ipos i hi)) ne⟩
  exact (not_lt_of_ge combined.1) (full ▸ strict)

/-- Centre proof by the actual multiplicity formula and its two equality cases. -/
theorem conjCentreByClassSizeArithmetic {n : ℕ} (p : Perm (Fin n)) (large : 3 ≤ n)
    (s : Finset ℕ) (m : ℕ → ℕ) (ipos : ∀ i ∈ s, 0 < i) (mpos : ∀ i ∈ s, 0 < m i)
    (total : ∑ i ∈ s, i * m i = n) (occurs : ∀ i ∈ p.cycleType, i ∈ s)
    (formula : Nat.card (Subgroup.centralizer {p}) = ∏ i ∈ s, i ^ m i * (m i).factorial) :
    p ∈ Subgroup.center (Perm (Fin n)) ↔ p = 1 := by
  constructor
  · intro center
    have h := (conjCentreIffFullCentralizerCard p).mp center
    rw [formula,Fintype.card_perm,Fintype.card_fin,← total] at h
    obtain ⟨always,atMostOne⟩ := conjCentreEqualityForcesBlocks s m ipos mpos h
    apply Perm.cycleType_eq_zero.mp
    by_contra ne
    obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero ne
    have h2 := Perm.two_le_of_mem_cycleType hi
    have hs := occurs i hi
    have only : s = {i} := by
      ext j
      exact ⟨fun hj => Finset.mem_singleton.mpr (atMostOne j hj i hs), fun hj => by
        rw [Finset.mem_singleton.mp hj]; exact hs⟩
    rcases always i hs with h1 | ⟨i2,m1⟩
    · omega
    · subst i
      rw [only,Finset.sum_singleton,m1] at total
      omega
  · rintro rfl
    exact Subgroup.one_mem _

/-- The lower bound is the multinomial number of assignments of points to length blocks. -/
theorem conjCentreClassLowerByLengthBlocks {n : ℕ} (p : Perm (Fin n))
    (s : Finset ℕ) (m : ℕ → ℕ) (ipos : ∀ i ∈ s, 0 < i)
    (total : ∑ i ∈ s, i * m i = n)
    (formula : Nat.card (Subgroup.centralizer {p}) = ∏ i ∈ s, i ^ m i * (m i).factorial) :
    Nat.multinomial s (fun i => i * m i) ≤ Nat.card {q : Perm (Fin n) | IsConj p q} := by
  have size := conjClassTimesCentralizer p
  rw [Fintype.card_perm,Fintype.card_fin] at size
  have pos : 0 < Nat.card (Subgroup.centralizer {p}) := Nat.card_pos
  rw [Nat.multinomial, total, ← Nat.div_eq_of_eq_mul_left pos size.symm]
  apply Nat.div_le_div_left _ pos
  rw [formula]
  exact conjCentreTypeArithmetic s m ipos

end ConjugacyCentreCardinality

end

section

section ConjugacyCentreAndLongConsequences

open Equiv Finset

theorem conjLongCycleClassByTypeCount {X : Type*} [Fintype X] [DecidableEq X]
    (p : Perm X) (cyclic : p.IsCycle) (long : Fintype.card X - p.supportFinset.card ≤ 1) :
    Nat.card {q : Perm X | IsConj p q} = (Fintype.card X).factorial / p.supportFinset.card := by
  have size := conjLongCycleClassTimesLength p cyclic long
  exact (Nat.div_eq_of_eq_mul_left (by have := cyclic.two_le_card_supportFinset; omega) size.symm).symm

theorem conjFullCycleClassFactorialCount {X : Type*} [Fintype X] [DecidableEq X]
    (p : Perm X) (cyclic : p.IsCycle) (full : p.supportFinset.card = Fintype.card X) :
    Nat.card {q : Perm X | IsConj p q} = (Fintype.card X - 1).factorial := by
  rw [conjLongCycleClassByTypeCount p cyclic (by omega), full]
  have big := cyclic.two_le_card_supportFinset
  rw [full] at big
  apply Nat.div_eq_of_eq_mul_left (by omega)
  rw [mul_comm]
  exact (Nat.mul_factorial_pred <| by omega).symm

/-- The orbit-following proof also applies to a single orbit indexed by the integers. -/
theorem conjSingleOrbitCentralizerByFollowing {X : Type*} (p : Perm X) (a : X)
    (covers : ∀ x : X, ∃ j : ℤ, (p ^ j) a = x) :
    Subgroup.centralizer {p} = Subgroup.zpowers p := by
  apply le_antisymm _ (Subgroup.zpowers_le_centralizer_singleton p)
  intro q hq
  have comm := (Subgroup.mem_centralizer_singleton_iff.mp hq).symm
  obtain ⟨j,hj⟩ := covers (q a)
  refine ⟨j, Equiv.ext ?_⟩
  intro x
  obtain ⟨t,ht⟩ := covers x
  calc (p ^ j) x = (p ^ j) ((p ^ t) a) := congrArg (fun z => (p ^ j) z) ht.symm
    _ = (p ^ t) ((p ^ j) a) := congrArg (fun z : Perm X => z a)
      (((Commute.refl p).zpow_left j).zpow_right t).eq
    _ = (p ^ t) (q a) := congrArg (fun z => (p ^ t) z) hj
    _ = q ((p ^ t) a) := congrArg (fun z : Perm X => z a) (comm.zpow_left t).eq
    _ = q x := congrArg q ht

theorem conjIntegerShiftCentralizerByFollowing (q : Perm ℤ) :
    q ∈ Subgroup.centralizer {Arche.Lessons.Permutations.Cycles.cyclesNamedShift} ↔
      ∃ j : ℤ, ∀ x : ℤ, q x = x + j := by
  let p := Arche.Lessons.Permutations.Cycles.cyclesNamedShift
  have he (j x : ℤ) : (p ^ j) x = x + j := Arche.Lessons.Permutations.Cycles.cyclesNamedShiftPower j x
  change q ∈ Subgroup.centralizer {p} ↔ _
  rw [conjSingleOrbitCentralizerByFollowing p 0 (fun x => ⟨x,by rw [he,zero_add]⟩)]
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨j,he j⟩
  · rintro ⟨j,h⟩
    exact ⟨j,Equiv.ext fun x => (he j x).trans (h x).symm⟩

theorem conjCentreSmallByArithmetic {n : ℕ} (p : Perm (Fin n)) (small : n ≤ 2)
    (s : Finset ℕ) (m : ℕ → ℕ) (ipos : ∀ i ∈ s, 0 < i) (mpos : ∀ i ∈ s, 0 < m i)
    (total : ∑ i ∈ s, i * m i = n)
    (formula : Nat.card (Subgroup.centralizer {p}) = ∏ i ∈ s, i ^ m i * (m i).factorial) :
    p ∈ Subgroup.center (Perm (Fin n)) := by
  have pairPos i hi : i ≤ i * m i := Nat.le_mul_of_pos_right i (mpos i hi)
  have finiteEq : ∀ i ∈ s, i ^ m i * (m i).factorial = (i * m i).factorial := by
    intro i hi
    have bound : i * m i ≤ n := total ▸ Finset.single_le_sum (f := fun i => i * m i)
      (fun a _ => Nat.zero_le _) hi
    apply (conjCentreBlockFactorialEquality i (m i) (ipos i hi) (mpos i hi)).mpr
    have i2 := (pairPos i hi).trans (bound.trans small)
    by_cases h : i = 1
    · exact Or.inl h
    · have eq : i = 2 := by have := ipos i hi; omega
      have hm : m i = 1 := by
        have hmpos := mpos i hi
        rw [eq] at bound
        have one : 2 * m 2 ≤ 2 := bound.trans small
        rw [eq] at hmpos ⊢
        omega
      exact Or.inr ⟨eq,hm⟩
  have solo : ∀ a ∈ s, ∀ b ∈ s, a * m a ≠ 0 → b * m b ≠ 0 → a = b := by
    intro a ha b hb _ _
    by_contra hab
    have sub : ({a,b} : Finset ℕ) ⊆ s := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact ha
      · rwa [Finset.mem_singleton.mp hi]
    have he := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => i * m i) sub
      (fun i _ _ => Nat.zero_le _)
    have a1 := ipos a ha
    have b1 := ipos b hb
    have aBound := pairPos a ha
    have bBound := pairPos b hb
    rw [Finset.sum_insert (by simpa using hab),Finset.sum_singleton,total] at he
    omega
  rw [conjCentreIffFullCentralizerCard, Fintype.card_perm, Fintype.card_fin, formula,
    Finset.prod_congr rfl finiteEq, (conjCentreCombinedFactorials s _).2.mpr solo, total]

theorem conjCentreTranspositionSharp {n : ℕ} (a b : Fin n) (ab : a ≠ b) :
    Nat.card {q : Perm (Fin n) | IsConj (Equiv.swap a b) q} = n.choose 2 := by
  have type : (Equiv.swap a b).cycleType = {2} := Perm.isSwap_iff_cycleType.mp ⟨a,b,ab,rfl⟩
  have n2 : 2 ≤ n := by
    have h := (Equiv.swap a b).sum_cycleType_le
    rw [type,Multiset.sum_singleton,Fintype.card_fin] at h
    exact h
  rw [Perm.card_isConj_eq,Fintype.card_fin,type,Nat.choose_eq_factorial_div_factorial n2]
  simp [mul_comm]

theorem conjCentreFinSmallByAtMostTwo (n : ℕ) (small : n ≤ 2) :
    Subgroup.center (Perm (Fin n)) = ⊤ := by
  have card : Nat.card (Fin n) ≤ 2 := (Nat.card_fin n).symm ▸ small
  have commute := Arche.Lessons.Permutations.Cycles.cyclesSymmetricGroupAbelianExactlyAtMostTwo.mpr card
  apply top_unique
  intro p _
  exact Subgroup.mem_center_iff.mpr (fun q => commute q p)

end ConjugacyCentreAndLongConsequences

end

section

section ConjugacyCentreFormulaBridge

open Equiv Finset
open Arche.Lessons.Permutations.OrderAndCycleType

/-- The complete cycle partition excludes zero multiplicities automatically. -/
theorem conjCentreActualTypeArithmetic {n : ℕ} (p : Perm (Fin n))
    (centralizerFormula : Nat.card (Subgroup.centralizer {p}) =
      ∏ i : Fin n, (i.val + 1) ^ orderCycleFullMultiplicity p i * (orderCycleFullMultiplicity p i).factorial) :
    (3 ≤ n → (p ∈ Subgroup.center (Perm (Fin n)) ↔ p = 1)) ∧
    (n ≤ 2 → p ∈ Subgroup.center (Perm (Fin n))) ∧
    Nat.multinomial p.partition.parts.toFinset (fun i => i * p.partition.parts.count i) ≤
      Nat.card {q : Perm (Fin n) | IsConj p q} := by
  let t := p.partition.parts
  let s := t.toFinset
  let m (i : ℕ) := t.count i
  let key (i : Fin n) := i.val + 1
  let ns := Finset.univ.image key
  have within : s ⊆ ns := by
    intro k hk
    have mem : k ∈ t := Multiset.mem_toFinset.mp hk
    have upper : k ≤ n := (Multiset.le_sum_of_mem mem).trans_eq
      (p.partition.parts_sum.trans (Fintype.card_fin n))
    have low := p.partition.parts_pos mem
    exact Finset.mem_image.mpr ⟨⟨k-1, by omega⟩,Finset.mem_univ _, by dsimp [key]; omega⟩
  have ipos i (hi : i ∈ s) : 0 < i := p.partition.parts_pos (Multiset.mem_toFinset.mp hi)
  have mpos i (hi : i ∈ s) : 0 < m i := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hi)
  have total : ∑ i ∈ s, i * m i = n := orderNamedTypeMultiplicityWeightedSum p
  have occurs (i : ℕ) (hi : i ∈ p.cycleType) : i ∈ s :=
    Multiset.mem_toFinset.mpr (by change i ∈ p.partition.parts; rw [Perm.parts_partition]; exact Multiset.mem_add.mpr (Or.inl hi))
  have injective : Set.InjOn key (Finset.univ : Finset (Fin n)) := fun a _ b _ eq => Fin.ext (Nat.succ.inj eq)
  have extendProduct : (∏ i ∈ s, i ^ m i * (m i).factorial) = ∏ i ∈ ns, i ^ m i * (m i).factorial := by
    apply Finset.prod_subset within
    intro k _ h
    have zero : m k = 0 := Multiset.count_eq_zero_of_notMem (fun mem => h (Multiset.mem_toFinset.mpr mem))
    simp [zero]
  have formula : Nat.card (Subgroup.centralizer {p}) = ∏ i ∈ s, i ^ m i * (m i).factorial := by
    rw [extendProduct, Finset.prod_image injective]
    exact centralizerFormula
  exact ⟨fun large => conjCentreByClassSizeArithmetic p large s m ipos mpos total occurs formula,
    fun small => conjCentreSmallByArithmetic p small s m ipos mpos total formula,
    conjCentreClassLowerByLengthBlocks p s m ipos total formula⟩

end ConjugacyCentreFormulaBridge

end

section

section ConjugacyCertificateConnections

open Equiv Equiv.Perm
open Arche.Lessons.Permutations.OrderAndCycleType
open scoped BigOperators Nat

theorem conjugacyCentralizerCardUsingClassSize {n : ℕ} (p : Perm (Fin n)) :
    Nat.card (Subgroup.centralizer {p}) =
      ∏ i : Fin n, (i.val+1)^(orderCycleFullMultiplicity p i)*(orderCycleFullMultiplicity p i)! := by
  obtain ⟨F, hF⟩ := orderCycleTemplatePresentsEveryPermutation p
  apply conjugacyCentralizerByClassSize
  have weight := (orderCycleFullMultiplicityWeight p).trans (Fintype.card_fin n).symm
  have size := orderCycleTemplateCountByFibres weight F
  rwa [hF] at size

theorem conjugacyCentreUsingClassSize {n : ℕ} (p : Perm (Fin n)) :
    (3 ≤ n → (p ∈ Subgroup.center (Perm (Fin n)) ↔ p = 1)) ∧
    (n ≤ 2 → p ∈ Subgroup.center (Perm (Fin n))) ∧
    Nat.multinomial p.partition.parts.toFinset (fun i => i * p.partition.parts.count i) ≤
      Nat.card {q : Perm (Fin n) | IsConj p q} :=
  conjCentreActualTypeArithmetic p (conjugacyCentralizerCardBySelfAlignments p)

theorem conjugacyOnePointCentralizerIsCyclic (p : Perm (Fin 1)) :
    Subgroup.centralizer {p} = Subgroup.zpowers p ∧ Nat.card (Subgroup.zpowers p) = 1 := by
  have eq : p = 1 := Subsingleton.elim _ _
  rw [eq, Subgroup.zpowers_one_eq_bot, Subgroup.card_bot]
  refine ⟨?_, rfl⟩
  ext q
  exact iff_of_true (Subgroup.mem_centralizer_singleton_iff.mpr (by simp))
    (Subgroup.mem_bot.mpr (Subsingleton.elim _ _))

end ConjugacyCertificateConnections

end

section

section ConjugacyExercisesSevenToNine

open Equiv

private theorem conjEx07TwoFixedSwap {n : ℕ} (p : Perm (Fin n)) (a b : Fin n)
    (fa : p a = a) (fb : p b = b) : Commute (Equiv.swap a b) p := by
  apply Perm.Disjoint.commute
  intro x
  by_cases x0 : x = a
  · exact Or.inr (x0.symm ▸ fa)
  · by_cases x1 : x = b
    · exact Or.inr (x1.symm ▸ fb)
    · exact Or.inl (Equiv.swap_apply_of_ne_of_ne x0 x1)

private theorem conjEx07Repair {n : ℕ} (p r g : Perm (Fin n)) (hg : conjNamedAt g p = r)
    (oddG : Perm.sign g = -1) (a b : Fin n) (ab : a ≠ b) (fa : p a = a) (fb : p b = b) :
    g * Equiv.swap a b ∈ alternatingGroup (Fin n) ∧ conjNamedAt (g * Equiv.swap a b) p = r := by
  have comm := (conjEx07TwoFixedSwap p a b fa fb).eq
  constructor
  · rw [Perm.mem_alternatingGroup,map_mul,oddG,Perm.sign_swap ab]
    simp
  · change (g * Equiv.swap a b) * p * (g * Equiv.swap a b)⁻¹ = r
    calc (g * Equiv.swap a b) * p * (g * Equiv.swap a b)⁻¹ = g * (Equiv.swap a b * p) * (Equiv.swap a b)⁻¹ * g⁻¹ := by
            simp only [mul_inv_rev,mul_assoc]
        _ = g * p * g⁻¹ := by rw [comm]; simp [mul_assoc]
        _ = r := hg

theorem conjExercise07OnlyOneFixedPoint (p : Perm (Fin 4)) (three : p.supportFinset.card = 3) :
    p.supportFinsetᶜ.card = 1 ∧ ¬ ∃ a b, a ≠ b ∧ p a = a ∧ p b = b := by
  have card : p.supportFinsetᶜ.card = 1 := by rw [Finset.card_compl,Fintype.card_fin,three]
  refine ⟨card, ?_⟩
  rintro ⟨a,b,ab,fa,fb⟩
  exact ab (Finset.card_le_one_iff.mp card.le
    (by simpa [Perm.mem_supportFinset_iff] using fa) (by simpa [Perm.mem_supportFinset_iff] using fb))

theorem conjExercise07S4FalseAndNoOddCentralizer :
    ¬ (∃ p ∈ alternatingGroup (Fin 4), conjNamedAt p conjEx06Cycle = conjEx06Cycle⁻¹) ∧
    ∀ q ∈ Subgroup.centralizer {conjEx06Cycle}, q ∈ alternatingGroup (Fin 4) := by
  refine ⟨conjExercise06D, fun q hq => ?_⟩
  rcases (conjEx06CycleCentralizer q).mp hq with rfl | rfl | rfl
  · exact Subgroup.one_mem _
  · rw [Perm.mem_alternatingGroup]; decide
  · rw [Perm.mem_alternatingGroup]; decide

theorem conjExercise07OddRepairInS5 (p r : Perm (Fin 5)) (cp : p.IsCycle) (cr : r.IsCycle)
    (sp : p.supportFinset.card = 3) (sr : r.supportFinset.card = 3) :
    ∃ g ∈ alternatingGroup (Fin 5), conjNamedAt g p = r := by
  have same : IsConj p r := Perm.isConj_iff_cycleType_eq.mpr (by rw [cp.cycleType, cr.cycleType, sp,sr])
  obtain ⟨g,hg⟩ := isConj_iff.mp same
  by_cases hgEven : Perm.sign g = 1
  · exact ⟨g,Perm.mem_alternatingGroup.mpr hgEven,hg⟩
  have dichotomy : ∀ u : ℤˣ, u = 1 ∨ u = -1 := Int.units_eq_one_or
  have oddG := (dichotomy (Perm.sign g)).resolve_left hgEven
  have card : p.supportFinsetᶜ.card = 2 := by rw [Finset.card_compl,Fintype.card_fin,sp]
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (show 1 < p.supportFinsetᶜ.card by omega)
  have ⟨he,h⟩ := conjEx07Repair p r g hg oddG a b ab
    (by simpa [Perm.mem_supportFinset_iff] using ha) (by simpa [Perm.mem_supportFinset_iff] using hb)
  exact ⟨g * Equiv.swap a b,he,h⟩

/-- The two lists carry the same block pattern, so matching the slots conjugates the first product. -/
theorem conjExercise08MatchEntries {I : Type*} {n : ℕ} (blocks : List (List I))
    (a b : I ≃ Fin n) (distinct : ∀ w ∈ blocks, (w.map a).Nodup) :
    let p := (blocks.map fun w => (w.map a).formPerm).prod
    let r := (blocks.map fun w => (w.map b).formPerm).prod
    let matching := a.symm.trans b
    (∀ i, matching (a i) = b i) ∧ conjNamedAt matching p = r ∧ conjNamedAt matching⁻¹ r = p := by
  dsimp only
  let g := a.symm.trans b
  have onSlots (i : I) : g (a i) = b i := by simp [g]
  have correct : conjNamedAt g (blocks.map fun w => (w.map a).formPerm).prod =
      (blocks.map fun w => (w.map b).formPerm).prod := by
    change Arche.Lessons.Permutations.Cycles.cyclesRelabelPermutation g
      (blocks.map fun w => (w.map a).formPerm).prod = _
    rw [map_list_prod, List.map_map]
    congr 1
    apply List.map_congr_left
    intro w hw
    rw [Function.comp_apply, Arche.Lessons.Permutations.Cycles.cyclesRelabelWordByEntries g _ (distinct w hw),
      List.map_map]
    congr 1
    exact List.map_congr_left (fun i _ => onSlots i)
  refine ⟨onSlots,correct,?_⟩
  rw [← correct]
  change g⁻¹ * (g * _ * g⁻¹) * g⁻¹⁻¹ = _
  simp [mul_assoc]

theorem conjExercise08BackwardsCounterexample :
    conjNamedAt conjEx01Sigma conjEx01Alpha ≠ conjNamedAt conjEx01Sigma⁻¹ conjEx01Alpha := by
  rw [conjExercise01ThreeRelabelings.1, conjExercise01ThreeRelabelings.2.2.2.1]
  decide

theorem conjExercise08SameOrderNotPowers :
    ¬ conjNamedD4U ∈ Subgroup.zpowers conjNamedD4Center ∧
    ¬ conjNamedD4Center ∈ Subgroup.zpowers conjNamedD4U := by
  have two p (h : orderOf p = (2 : ℕ)) (q : Perm (Fin 4))
      (neq1 : q ≠ 1) (neq : q ≠ p) : q ∉ Subgroup.zpowers p := by
    rintro ⟨k,he⟩
    change p ^ k = q at he
    rw [← zpow_mod_orderOf, h] at he
    change p ^ (k % (2 : ℤ)) = q at he
    have bound : 0 ≤ k % (2 : ℤ) := Int.emod_nonneg _ (by decide)
    have hb : k % (2 : ℤ) < 2 := Int.emod_lt_of_pos _ (by decide)
    have choice : k % (2 : ℤ) = 0 ∨ k % (2 : ℤ) = 1 := by omega
    rcases choice with h0 | h1
    · rw [h0,zpow_zero] at he
      exact neq1 he.symm
    · rw [h1,zpow_one] at he
      exact neq he.symm
  exact ⟨two _ conjNamedS4SameOrderNotConjugate.2.1 _ (by decide) (by decide),
    two _ conjNamedS4SameOrderNotConjugate.1 _ (by decide) (by decide)⟩

/-- Restricting the two inverse commuting permutations gives the bijection on fixed points. -/
def conjExercise09FixedPointBijection {X : Type*} (p q : Perm X) (comm : Commute p q) :
    Perm {x : X // p x = x} where
  toFun x := ⟨q x.val, (conjFixedPointsByCommutation p q comm x.val).mpr x.property⟩
  invFun x := ⟨q⁻¹ x.val, (conjFixedPointsByCommutation p q⁻¹ comm.inv_right x.val).mpr x.property⟩
  left_inv x := Subtype.ext (q.symm_apply_apply x.val)
  right_inv x := Subtype.ext (q.apply_symm_apply x.val)

/-- Taking the complementary condition restricts the same inverse maps to the support. -/
def conjExercise09MovedPointBijection {X : Type*} (p q : Perm X) (comm : Commute p q) :
    Perm {x : X // p x ≠ x} where
  toFun x := ⟨q x.val, fun h => x.property ((conjFixedPointsByCommutation p q comm x.val).mp h)⟩
  invFun x := ⟨q⁻¹ x.val, fun h => x.property ((conjFixedPointsByCommutation p q⁻¹ comm.inv_right x.val).mp h)⟩
  left_inv x := Subtype.ext (q.symm_apply_apply x.val)
  right_inv x := Subtype.ext (q.apply_symm_apply x.val)

theorem conjExercise09InfiniteInjectionExample :
    Function.Injective Nat.succ ∧ ¬ Function.Surjective Nat.succ := by
  refine ⟨Nat.succ_injective, ?_⟩
  intro onto
  obtain ⟨n,h⟩ := onto 0
  exact Nat.succ_ne_zero n h

end ConjugacyExercisesSevenToNine

end

section

section ConjugacyExerciseTen

open Equiv

private theorem conjEx10RelabelSwap {n : ℕ} (p : Perm (Fin n)) (a b : Fin n) (ab : a ≠ b) :
    conjNamedAt p (Equiv.swap a b) = Equiv.swap (p a) (p b) := by
  have h := conjExercisesMapCycleWord p [a,b] (by simp [ab])
  simpa only [List.map_cons,List.map_nil,List.formPerm_pair] using h

private theorem conjEx10SwapNoncommutes {n : ℕ} (p : Perm (Fin n)) (a b z : Fin n)
    (ab : a ≠ b) (changeArrow : Equiv.swap (p a) (p b) z ≠ Equiv.swap a b z) :
    ¬ Commute p (Equiv.swap a b) := by
  intro h
  have he : conjNamedAt p (Equiv.swap a b) = Equiv.swap a b := by
    change p * Equiv.swap a b * p⁻¹ = _
    rw [h.eq,mul_assoc,mul_inv_cancel,mul_one]
  rw [conjEx10RelabelSwap p a b ab] at he
  exact changeArrow (congrArg (fun q : Perm (Fin n) => q z) he)

theorem conjExercise10LongCycleCase {n : ℕ} (p : Perm (Fin n)) (a b c : Fin n)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (hab : p a = b) (hbc : p b = c) :
    ¬ Commute p (Equiv.swap a b) := by
  apply conjEx10SwapNoncommutes p a b c ab
  rw [hab,hbc,Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne ac.symm bc.symm]
  exact bc

theorem conjExercise10TwoTranspositionsCase {n : ℕ} (p : Perm (Fin n)) (a b c d : Fin n)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (bd : b ≠ d) (hab : p a = b) (hcd : p c = d) :
    ¬ Commute p (Equiv.swap a c) := by
  apply conjEx10SwapNoncommutes p a c b ac
  rw [hab,hcd,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne ab.symm bc]
  exact bd.symm

theorem conjExercise10SingleTranspositionCase {n : ℕ} (a b c : Fin n)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ¬ Commute (Equiv.swap a b) (Equiv.swap a c) :=
  conjExercise10TwoTranspositionsCase _ a b c c ab ac bc bc
    (Equiv.swap_apply_left _ _) (Equiv.swap_apply_of_ne_of_ne ac.symm bc.symm)

/-- The three cases exhaust any nonidentity permutation of at least three points. -/
theorem conjExercise10ThreeCases {n : ℕ} (large : 3 ≤ n) (p : Perm (Fin n)) (notId : p ≠ 1) :
    ∃ a b : Fin n, a ≠ b ∧ ¬ Commute p (Equiv.swap a b) := by
  obtain ⟨a,ma⟩ : ∃ a, p a ≠ a := by
    by_contra! h
    exact notId (Equiv.ext h)
  let b := p a
  have ab : a ≠ b := ma.symm
  by_cases back : p b = a
  · by_cases other : ∃ c : Fin n, c ≠ a ∧ c ≠ b ∧ p c ≠ c
    · obtain ⟨c,ca,cb,mc⟩ := other
      have bd : b ≠ p c := fun he => ca (p.injective he.symm)
      exact ⟨a,c,ca.symm,conjExercise10TwoTranspositionsCase p a b c (p c)
        ab ca.symm cb.symm bd rfl rfl⟩
    · have eq : p = Equiv.swap a b := by
        apply Equiv.ext
        intro x
        by_cases ha : x = a
        · subst x
          exact (Equiv.swap_apply_left _ _).symm
        · by_cases hb : x = b
          · subst x
            rw [back,Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
            exact Classical.byContradiction (fun h => other ⟨x,ha,hb,h⟩)
      have third : ∃ c : Fin n, c ≠ a ∧ c ≠ b := by
        by_contra! h
        have univ : (Finset.univ : Finset (Fin n)) ⊆ {a,b} := by
          intro c _
          simpa only [Finset.mem_insert, Finset.mem_singleton] using or_iff_not_imp_left.mpr (h c)
        have := Finset.card_le_card univ
        rw [Finset.card_univ,Fintype.card_fin,Finset.card_insert_of_notMem (by simpa using ab),
          Finset.card_singleton] at this
        omega
      obtain ⟨c,ca,cb⟩ := third
      rw [eq]
      exact ⟨a,c,ca.symm,conjExercise10SingleTranspositionCase a b c ab ca.symm cb.symm⟩
  · have bc : b ≠ p b := fun he => ab (p.injective he)
    exact ⟨a,b,ab,conjExercise10LongCycleCase p a b (p b) ab (fun h => back h.symm) bc rfl rfl⟩

theorem conjExercise10CentreByCycleCases {n : ℕ} (large : 3 ≤ n) : Subgroup.center (Perm (Fin n)) = ⊥ := by
  apply le_antisymm _ bot_le
  intro p h
  apply Subgroup.mem_bot.mpr
  by_contra notId
  obtain ⟨a,b,_,noncomm⟩ := conjExercise10ThreeCases large p notId
  exact noncomm (Subgroup.mem_center_iff.mp h (Equiv.swap a b)).symm

end ConjugacyExerciseTen

end

section

section ConjugacyExerciseEleven

open Equiv

/-- The extra labels have the same ordering as a rotation of the original cycle word. -/
theorem conjExercise11RelabelsByARotation {n : ℕ} (a : List (Fin n)) (distinct : a.Nodup)
    (long : 2 ≤ a.length) (q : Perm (Fin n)) (comm : Commute q a.formPerm) :
    ∃ j < a.length, a.map q = a.rotate j ∧ ∀ x ∈ a, q x = (a.formPerm ^ j) x := by
  have same : conjNamedAt q a.formPerm = a.formPerm := by
    change q * a.formPerm * q⁻¹ = _
    rw [comm.eq,mul_assoc,mul_inv_cancel,mul_one]
  rw [conjExercisesMapCycleWord q a distinct] at same
  obtain ⟨j,hj,rot⟩ := Arche.Lessons.Permutations.Cycles.cyclesExercise04EqualLongWordsRotate
    a (a.map q) distinct (distinct.map q.injective) long (by simpa using long) same.symm
  refine ⟨j,hj,rot,?_⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
  have himap : i < (a.map q).length := by simpa using hi
  have hirot : i < (a.rotate j).length := by simpa using hi
  calc q a[i] = (a.map q)[i]'himap := (List.getElem_map q).symm
    _ = (a.rotate j)[i]'hirot := by
      have eq := congrArg (fun w : List (Fin n) => w[i]?) rot
      rwa [List.getElem?_eq_getElem himap, List.getElem?_eq_getElem hirot, Option.some.injEq] at eq
    _ = (a.formPerm ^ j) a[i] := by
      rw [List.getElem_rotate, List.formPerm_pow_apply_getElem a distinct]

/-- The fixed-point permutation extends by the identity on the cycle, independently of its rotation. -/
noncomputable def conjExercise11RotationAndFixedEquiv {n : ℕ} (a : List (Fin n)) (distinct : a.Nodup)
    (long : 2 ≤ a.length) (cyclic : a.formPerm.IsCycle) :
    (Fin a.length × Perm {x : Fin n // a.formPerm x = x}) ≃ Subgroup.centralizer {a.formPerm} := by
  classical
  let p := a.formPerm
  let e (g : Perm {x : Fin n // p x = x}) : Perm (Fin n) := Equiv.Perm.ofSubtype (p := fun x => p x = x) g
  have supp : p.supportFinset = a.toFinset := List.supportFinset_formPerm_of_nodup a distinct (fun x h => by
    have := congrArg List.length h
    simp at this
    omega)
  have suppCount : p.supportFinset.card = a.length := by rw [supp,List.toFinset_card_of_nodup distinct]
  have alphaOrder : orderOf p = a.length := cyclic.orderOf.trans suppCount
  have offMem (x : Fin n) : p x ≠ x ↔ x ∈ a := by
    rw [← Perm.mem_supportFinset_iff,supp,List.mem_toFinset]
  have central (g : Perm {x : Fin n // p x = x}) : Commute (e g) p := by
    apply Perm.Disjoint.commute
    intro x
    by_cases h : p x = x
    · exact Or.inr h
    · exact Or.inl (Equiv.Perm.ofSubtype_apply_of_not_mem _ h)
  let f : (Fin a.length × Perm {x : Fin n // p x = x}) → Subgroup.centralizer {p} := fun t =>
    ⟨p ^ t.1.val * e t.2, Subgroup.mem_centralizer_singleton_iff.mpr
      (((Commute.refl p).pow_left t.1.val).mul_left (central t.2))⟩
  apply Equiv.ofBijective f
  constructor
  · intro ⟨i,g⟩ ⟨j,h⟩ equality
    have he : p ^ i.val * e g = p ^ j.val * e h := congrArg Subtype.val equality
    obtain ⟨x,hx⟩ : ∃ x, p x ≠ x := by
      by_contra! h
      exact cyclic.ne_one (Equiv.ext h)
    have heval := congrArg (fun u : Perm (Fin n) => u x) he
    change (p ^ i.val) (e g x) = (p ^ j.val) (e h x) at heval
    have fixg : e g x = x := Equiv.Perm.ofSubtype_apply_of_not_mem _ hx
    have fixh : e h x = x := Equiv.Perm.ofSubtype_apply_of_not_mem _ hx
    rw [fixg,fixh] at heval
    have same := cyclic.pow_eq_pow_iff.mpr ⟨x,hx,heval⟩
    have sameMod := pow_inj_mod.mp same
    rw [alphaOrder,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at sameMod
    have ij : i = j := Fin.ext sameMod
    subst j
    have sameExt := mul_left_cancel he
    refine Prod.ext (show i = i from rfl) ?_
    apply Equiv.ext
    intro x
    have val := congrArg (fun u : Perm (Fin n) => u x.val) sameExt
    have hg : e g x.val = (g x).val := Equiv.Perm.ofSubtype_apply_coe _ x
    have hh : e h x.val = (h x).val := Equiv.Perm.ofSubtype_apply_coe _ x
    rw [hg,hh] at val
    exact Subtype.ext val
  · intro ⟨q,hq⟩
    have comm := Subgroup.mem_centralizer_singleton_iff.mp hq
    obtain ⟨i,il,_,agrees⟩ := conjExercise11RelabelsByARotation a distinct long q comm
    let g := conjExercise09FixedPointBijection p q comm.symm
    refine ⟨⟨⟨i,il⟩,g⟩, Subtype.ext (Equiv.ext ?_)⟩
    intro x
    change (p ^ i) (e g x) = q x
    by_cases fixed : p x = x
    · have hqfix := (conjFixedPointsByCommutation p q comm.symm x).mpr fixed
      have hgx : e g x = q x := Equiv.Perm.ofSubtype_apply_coe (p := fun y => p y = y) g ⟨x,fixed⟩
      rw [hgx]
      exact Perm.pow_apply_eq_self_of_apply_eq_self hqfix i
    · have hfix : e g x = x := Equiv.Perm.ofSubtype_apply_of_not_mem _ fixed
      rw [hfix]
      exact (agrees x ((offMem x).mp fixed)).symm

theorem conjExercise11RotationAndFixedCount {n : ℕ} (a : List (Fin n)) (distinct : a.Nodup)
    (long : 2 ≤ a.length) (cyclic : a.formPerm.IsCycle) :
    Nat.card (Subgroup.centralizer {a.formPerm}) = a.length * (n - a.length).factorial := by
  rw [← Nat.card_congr (conjExercise11RotationAndFixedEquiv a distinct long cyclic),
    Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_perm]
  have supp : a.formPerm.supportFinset = a.toFinset := List.supportFinset_formPerm_of_nodup a distinct (fun x h => by
    have := congrArg List.length h
    simp at this
    omega)
  have fixes : Fintype.card (Function.fixedPoints a.formPerm) = n - a.length := by
    rw [Perm.card_fixedPoints, Fintype.card_fin, Perm.sum_cycleType, supp, List.toFinset_card_of_nodup distinct]
  congr 2

theorem conjExercise11OnlyPowersWhenAtMostOneFixed {n : ℕ} (a : List (Fin n)) (distinct : a.Nodup)
    (long : 2 ≤ a.length) (cyclic : a.formPerm.IsCycle) (few : n - a.length ≤ 1) :
    Subgroup.centralizer {a.formPerm} = Subgroup.zpowers a.formPerm := by
  have supp : a.formPerm.supportFinset = a.toFinset := List.supportFinset_formPerm_of_nodup a distinct (fun x h => by
    have := congrArg List.length h
    simp at this
    omega)
  apply conjLongCycleCentralizerByFollowing _ cyclic
  rwa [Fintype.card_fin,supp,List.toFinset_card_of_nodup distinct]

theorem conjExercise11TwoFixedCounterexample :
    conjNamedS6LastSwap ∈ Subgroup.centralizer {conjNamedS6FourCycle} ∧
      conjNamedS6LastSwap ∉ Subgroup.zpowers conjNamedS6FourCycle := by
  refine ⟨Subgroup.mem_centralizer_singleton_iff.mpr conjNamedS6FourCycleCentralizerSize.1, ?_⟩
  rintro ⟨j,hj⟩
  change conjNamedS6FourCycle ^ j = conjNamedS6LastSwap at hj
  have fixed : conjNamedS6FourCycle 4 = 4 := by decide
  have hf := Perm.zpow_apply_eq_self_of_apply_eq_self fixed j
  rw [hj] at hf
  exact (by decide : conjNamedS6LastSwap 4 ≠ 4) hf

end ConjugacyExerciseEleven

end

section

section ConjugacyExercisesPowers

open Equiv Equiv.Perm
open scoped BigOperators

private theorem conjExerciseOrderPreserved {G : Type*} [Group G] {a b : G}
    (iso : IsConj a b) : orderOf a=orderOf b := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp iso
  exact ((MulAut.conj g).orderOf_eq a).symm

theorem conjExercise12SwapCounterexample :
    let s : Perm (Fin 2) := Equiv.swap 0 1
    s^2=1 ∧ ¬ IsConj s (s^2) := by
  let s : Perm (Fin 2) := Equiv.swap 0 1
  have sq : s^2=1 := by decide
  refine ⟨sq,fun h => ?_⟩
  have ord : orderOf s=2 := (show s.IsSwap from ⟨0,1,by decide,rfl⟩).orderOf
  have same := conjExerciseOrderPreserved h
  change orderOf s=orderOf (s^2) at same
  rw [ord,sq,orderOf_one] at same
  omega

theorem conjExercise12PowerConjugateCoprime {G : Type*} [Group G] [Finite G] (p : G) (k : ℤ)
    (same : IsConj p (p^k)) : Int.gcd (orderOf p) k=1 := by
  have orders := (conjExerciseOrderPreserved same).symm
  rw [orderOf_zpow] at orders
  rw [Int.gcd_eq_natAbs,Int.natAbs_natCast]
  exact (Nat.div_eq_self.mp orders).resolve_left (orderOf_pos p).ne'

theorem conjExercise12SquareIffOdd {n : ℕ} (p : Perm (Fin n)) :
    IsConj p (p^2) ↔ Odd (orderOf p) := by
  rw [show p^2=p^(2 : ℤ) by exact (zpow_natCast p 2).symm]
  constructor
  · intro h
    have d := conjExercise12PowerConjugateCoprime p 2 h
    rw [Int.gcd_eq_natAbs, Int.natAbs_natCast] at d
    exact Nat.coprime_two_right.mp d
  · intro h
    apply conjugacyCoprimePowers
    rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
    exact Nat.coprime_two_right.mpr h

theorem conjExercise12CommutingConjugateCounterexample :
    let p : Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    let q : Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
    let g : Perm (Fin 4) := Equiv.swap 1 2
    p≠q ∧ p*q=q*p ∧ g*p*g⁻¹=q ∧ IsConj p q := by
  dsimp only
  have move : (Equiv.swap (1 : Fin 4) 2) * (Equiv.swap 0 1 * Equiv.swap 2 3) *
      (Equiv.swap (1 : Fin 4) 2)⁻¹ = Equiv.swap 0 2 * Equiv.swap 1 3 := by decide
  exact ⟨by decide,by decide,move,isConj_iff.mpr ⟨_,move⟩⟩

end ConjugacyExercisesPowers

section ConjugacyExerciseCommutingProbability

open scoped BigOperators

private theorem conjExerciseCentralizerCardInClass {G : Type*} [Group G] {a b : G}
    (conj : IsConj a b) : Nat.card (Subgroup.centralizer {a})=Nat.card (Subgroup.centralizer {b}) := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp conj
  exact Nat.card_congr (Equiv.subtypeEquiv (MulAut.conj g).toEquiv (by
    intro x
    rw [Subgroup.mem_centralizer_singleton_iff,Subgroup.mem_centralizer_singleton_iff]
    change Commute x a ↔ Commute (MulAut.conj g x) (MulAut.conj g a)
    exact ⟨fun h => h.map (MulAut.conj g).toMonoidHom,fun h => by
      apply (MulAut.conj g).injective
      rwa [map_mul,map_mul]⟩))

private theorem conjExerciseClassRepresentative {G : Type*} [Group G] (c : ConjClasses G) :
    ConjClasses.mk (Quotient.out c)=c := Quotient.out_eq c

theorem conjExercise13CountByFirstEntryAndClass (G : Type*) [Group G] [Fintype G] :
    Nat.card {p : G × G // Commute p.1 p.2} =
      Nat.card (ConjClasses G) * Nat.card G := by
  classical
  let C (x : G) := Nat.card (Subgroup.centralizer {x})
  have count : Nat.card {p : G × G // Commute p.1 p.2} = ∑ x : G, C x := by
    have iso : {p : G × G // Commute p.1 p.2} ≃ (Σ x : G, Subgroup.centralizer ({x} : Set G)) :=
      (Equiv.subtypeProdEquivSigmaSubtype Commute).trans
        (Equiv.sigmaCongrRight fun x => Equiv.subtypeEquivProp (by
          ext y
          exact (Subgroup.mem_centralizer_singleton_iff.trans Commute.symm_iff).symm))
    rw [Nat.card_congr iso,Nat.card_eq_fintype_card,Fintype.card_sigma]
    simp only [C,Nat.card_eq_fintype_card]
  let T (c : ConjClasses G) : Finset G :=
    Finset.univ.filter (fun x => ConjClasses.mk x=c)
  have grouped := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset G)) (t := (Finset.univ : Finset (ConjClasses G)))
    (g := ConjClasses.mk) (fun x _ => Finset.mem_univ (ConjClasses.mk x)) C
  rw [count,← grouped]
  change ∑ c : ConjClasses G, ∑ x∈T c, C x = _
  have byClass (c : ConjClasses G) : ∑ x∈T c, C x=Nat.card G := by
    let g := Quotient.out c
    have membership (x : G) : x∈T c ↔ IsConj g x := by
      rw [← ConjClasses.mk_eq_mk_iff_isConj,conjExerciseClassRepresentative]
      exact ⟨fun h => (Finset.mem_filter.mp h).2.symm,
        fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.symm⟩⟩
    have addition : ∑ x∈T c, C x=∑ _x∈T c, C g :=
      Finset.sum_congr rfl fun x hx => (conjExerciseCentralizerCardInClass ((membership x).mp hx)).symm
    have card : (T c).card=(conjugatesOf g).ncard := by
      change (T c).card=Nat.card (conjugatesOf g)
      rw [Nat.card_eq_fintype_card]
      exact (Fintype.card_of_subtype (T c) membership).symm
    rw [addition,Finset.sum_const,smul_eq_mul,card,← Subgroup.index_centralizer_eq_ncard]
    exact (Subgroup.index_mul_card (Subgroup.centralizer {g}))
  simp only [byClass,Finset.sum_const,smul_eq_mul,Finset.card_univ,Nat.card_eq_fintype_card]

noncomputable def conjExerciseCommutesProbability (G : Type*) [Group G] [Fintype G] : ℚ :=
  (Nat.card {p : G × G // Commute p.1 p.2} : ℚ)/(Nat.card G : ℚ)^2

theorem conjExercise13ProbabilityFromClassCount (G : Type*) [Group G] [Fintype G] :
    conjExerciseCommutesProbability G=(Nat.card (ConjClasses G) : ℚ)/(Nat.card G : ℚ) := by
  unfold conjExerciseCommutesProbability
  rw [conjExercise13CountByFirstEntryAndClass G,Nat.cast_mul]
  have pos : 0 < (Nat.card G : ℚ) := by exact_mod_cast Nat.card_pos (α := G)
  field_simp

theorem conjExercise13Values :
    conjExerciseCommutesProbability (Equiv.Perm (Fin 3))=(1/2 : ℚ) ∧
    conjExerciseCommutesProbability (Equiv.Perm (Fin 4))=(5/24 : ℚ) ∧
    conjExerciseCommutesProbability (Equiv.Perm (Fin 5))=(7/120 : ℚ) := by
  have partitions := conjugacyPartitionNumbersThroughEight
  constructor
  · rw [conjExercise13ProbabilityFromClassCount,conjugacyClassNumberIsPartitionNumber,
      Nat.card_perm,Nat.card_eq_fintype_card (α := Nat.Partition 3),partitions.2.2.1,
      Nat.card_eq_fintype_card (α := Fin 3),Fintype.card_fin]
    norm_num [Nat.factorial_succ]
  constructor
  · rw [conjExercise13ProbabilityFromClassCount,conjugacyClassNumberIsPartitionNumber,
      Nat.card_perm,Nat.card_eq_fintype_card (α := Nat.Partition 4),partitions.2.2.2.1,
      Nat.card_eq_fintype_card (α := Fin 4),Fintype.card_fin]
    norm_num [Nat.factorial_succ]
  · rw [conjExercise13ProbabilityFromClassCount,conjugacyClassNumberIsPartitionNumber,
      Nat.card_perm,Nat.card_eq_fintype_card (α := Nat.Partition 5),partitions.2.2.2.2.1,
      Nat.card_eq_fintype_card (α := Fin 5),Fintype.card_fin]
    norm_num [Nat.factorial_succ]

end ConjugacyExerciseCommutingProbability

end

section

section ConjugacyExerciseCyclicNormalizers

open Equiv Equiv.Perm
open Arche.Lessons.Permutations.OrderAndCycleType
open scoped BigOperators Nat

private abbrev conjExerciseSubgroupConjugate {G : Type*} [Group G]
    (H : Subgroup G) (g : G) : Subgroup G := H.map (MulAut.conj g).toMonoidHom

private abbrev conjExerciseNormalizer {G : Type*} [Group G] (H : Subgroup G) : Subgroup G :=
  Subgroup.normalizer (H : Set G)

private theorem conjExerciseSubgroupConjugateMul {G : Type*} [Group G]
    (H : Subgroup G) (g h : G) :
    conjExerciseSubgroupConjugate (conjExerciseSubgroupConjugate H h) g=
      conjExerciseSubgroupConjugate H (g*h) := by
  unfold conjExerciseSubgroupConjugate
  rw [Subgroup.map_map]
  apply congrArg (H.map)
  rw [map_mul]
  rfl

private theorem conjExerciseSubgroupConjugateOne {G : Type*} [Group G] (H : Subgroup G) :
    conjExerciseSubgroupConjugate H (1 : G)=H := by
  unfold conjExerciseSubgroupConjugate
  rw [show (MulAut.conj (1 : G)).toMonoidHom=MonoidHom.id G from MonoidHom.ext fun a => by simp,
    Subgroup.map_id]

private theorem conjExerciseSubgroupConjugateFibre {G : Type*} [Group G]
    (H : Subgroup G) (g h : G) :
    conjExerciseSubgroupConjugate H g=conjExerciseSubgroupConjugate H h ↔
      (QuotientGroup.mk g : G ⧸ (conjExerciseNormalizer H))=QuotientGroup.mk h := by
  rw [QuotientGroup.eq,Subgroup.mem_normalizer_iff_map_conj_eq]
  change _ ↔ conjExerciseSubgroupConjugate H (g⁻¹*h)=H
  constructor
  · intro eq
    have old := congrArg (fun K : Subgroup G => conjExerciseSubgroupConjugate K g⁻¹) eq
    rw [conjExerciseSubgroupConjugateMul,conjExerciseSubgroupConjugateMul,inv_mul_cancel,
      conjExerciseSubgroupConjugateOne] at old
    exact old.symm
  · intro eq
    have old := congrArg (fun K : Subgroup G => conjExerciseSubgroupConjugate K g) eq
    rw [conjExerciseSubgroupConjugateMul,mul_inv_cancel_left] at old
    exact old.symm

private noncomputable def conjExerciseSubgroupCosets {G : Type*} [Group G]
    (H : Subgroup G) :
    G ⧸ (conjExerciseNormalizer H) ≃ {K : Subgroup G // ∃ g, K=conjExerciseSubgroupConjugate H g} := by
  let f (z : G ⧸ (conjExerciseNormalizer H)) :
      {K : Subgroup G // ∃ g, K=conjExerciseSubgroupConjugate H g} :=
    ⟨conjExerciseSubgroupConjugate H z.out,z.out,rfl⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b eq
    exact (QuotientGroup.out_eq' a).symm.trans <|
      ((conjExerciseSubgroupConjugateFibre H a.out b.out).mp (congrArg Subtype.val eq)).trans
        (QuotientGroup.out_eq' b)
  · rintro ⟨K,g,rfl⟩
    refine ⟨QuotientGroup.mk g,Subtype.ext ?_⟩
    exact (conjExerciseSubgroupConjugateFibre H _ g).mpr (QuotientGroup.out_eq' _)

private abbrev conjExerciseCyclicOrbit {G : Type*} [Group G] (p : G) :=
  {H : Subgroup G // ∃ g, H=conjExerciseSubgroupConjugate (Subgroup.zpowers p) g}

private theorem conjExerciseCyclicSubgroupRelabel {G : Type*} [Group G] (p g : G) :
    conjExerciseSubgroupConjugate (Subgroup.zpowers p) g=Subgroup.zpowers (g*p*g⁻¹) :=
  MonoidHom.map_zpowers _ _

private noncomputable def conjExerciseGeneratorOrbitMap {n : ℕ} (p : Perm (Fin n)) :
    {q : Perm (Fin n) // IsConj p q} → conjExerciseCyclicOrbit p :=
  fun q => ⟨Subgroup.zpowers q.val,by
    obtain ⟨g,hg⟩ := isConj_iff.mp q.property
    exact ⟨g,(conjExerciseCyclicSubgroupRelabel p g).symm ▸ congrArg Subgroup.zpowers hg.symm⟩⟩

private theorem conjExerciseRelabelGeneratorCard {n : ℕ} (p : Perm (Fin n))
    (H : conjExerciseCyclicOrbit p) : Nat.card H.val=orderOf p := by
  obtain ⟨g,eq⟩ := H.property
  rw [eq]
  exact (Nat.card_congr ((MulAut.conj g).subgroupMap (Subgroup.zpowers p)).toEquiv).symm.trans
    (Nat.card_zpowers p)

private theorem conjExerciseIsConjOfGenerator {n : ℕ} (p : Perm (Fin n))
    (H : conjExerciseCyclicOrbit p) (x : H.val) (ord : orderOf x=orderOf p) : IsConj p x.val := by
  obtain ⟨g,eq⟩ := H.property
  have membership : x.val ∈ conjExerciseSubgroupConjugate (Subgroup.zpowers p) g := eq ▸ x.property
  obtain ⟨a,ma,ea⟩ := Subgroup.mem_map.mp membership
  obtain ⟨k,kp⟩ := Subgroup.mem_zpowers_iff.mp ma
  have ea' : MulAut.conj g a=x.val := ea
  have ordp : orderOf (p^k)=orderOf p := by
    rw [kp,← (MulAut.conj g).orderOf_eq a,ea',Subgroup.orderOf_coe]
    exact ord
  have cop : Int.gcd (orderOf p) k=1 := by
    rw [orderOf_zpow] at ordp
    rw [Int.gcd_eq_natAbs,Int.natAbs_natCast]
    exact (Nat.div_eq_self.mp ordp).resolve_left (orderOf_pos p).ne'
  apply (conjugacyCoprimePowers p k cop).trans
  exact isConj_iff.mpr ⟨g,kp.symm ▸ ea⟩

private noncomputable def conjExerciseGeneratorFibre {n : ℕ} (p : Perm (Fin n))
    (H : conjExerciseCyclicOrbit p) :
    {q : {q : Perm (Fin n) // IsConj p q} // conjExerciseGeneratorOrbitMap p q=H} ≃
      {x : H.val // orderOf x=orderOf p} := by
  refine
    { toFun := fun q => ⟨⟨q.val.val,?_⟩,?_⟩
      invFun := fun x => ⟨⟨x.val.val,conjExerciseIsConjOfGenerator p H x.val x.property⟩,?_⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  · have eq : Subgroup.zpowers q.val.val=H.val := congrArg Subtype.val q.property
    exact eq ▸ Subgroup.mem_zpowers q.val.val
  · exact (Subgroup.orderOf_coe _).symm.trans (conjExerciseOrderPreserved q.val.property).symm
  · apply Subtype.ext
    change Subgroup.zpowers x.val.val=H.val
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr x.val.property)
    rw [Nat.card_zpowers,Subgroup.orderOf_coe,x.property,conjExerciseRelabelGeneratorCard]

private theorem conjExerciseGeneratorFibreCount {n : ℕ} (p : Perm (Fin n))
    (H : conjExerciseCyclicOrbit p) :
    Nat.card {q : {q : Perm (Fin n) // IsConj p q} // conjExerciseGeneratorOrbitMap p q=H} =
      Nat.totient (orderOf p) := by
  classical
  rw [Nat.card_congr (conjExerciseGeneratorFibre p H),Nat.card_eq_fintype_card]
  let : IsCyclic H.val := by
    obtain ⟨g,hg⟩ := H.property
    rw [hg,conjExerciseCyclicSubgroupRelabel]
    infer_instance
  let S := (Finset.univ : Finset H.val).filter (fun x => orderOf x=orderOf p)
  have size : orderOf p ∣ Fintype.card H.val := by
    rw [← Nat.card_eq_fintype_card,conjExerciseRelabelGeneratorCard]
  exact (Fintype.card_of_subtype S (fun x => by simp [S])).trans
    (IsCyclic.card_orderOf_eq_totient size)

theorem conjExercise14CountByGenerators {n : ℕ} (p : Perm (Fin n)) :
    Nat.card (conjExerciseCyclicOrbit p) * Nat.totient (orderOf p) =
      Nat.card {q : Perm (Fin n) // IsConj p q} := by
  classical
  let f := conjExerciseGeneratorOrbitMap p
  have e := Nat.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_sigma] at e
  have h (K : conjExerciseCyclicOrbit p) :
      Fintype.card {q // f q=K}=Nat.totient (orderOf p) := by
    rw [← Nat.card_eq_fintype_card]
    exact conjExerciseGeneratorFibreCount p K
  simp only [h,Finset.sum_const,smul_eq_mul,Finset.card_univ] at e
  simpa only [Nat.card_eq_fintype_card] using e

private def conjExerciseFourCycle : Perm (Fin 4) := ([0,1,2,3] : List (Fin 4)).formPerm
private def conjExerciseFiveCycle : Perm (Fin 5) := ([0,1,2,3,4] : List (Fin 5)).formPerm
private def conjExerciseFourReflection : Perm (Fin 4) := Equiv.swap 0 2
private def conjExerciseFiveMultiplier : Perm (Fin 5) := ([1,2,4,3] : List (Fin 5)).formPerm

private theorem conjExerciseFourCycleOrder : orderOf conjExerciseFourCycle=4 := by
  rw [← lcm_cycleType]
  decide

private theorem conjExerciseFiveCycleOrder : orderOf conjExerciseFiveCycle=5 := by
  rw [← lcm_cycleType]
  decide

private theorem conjExerciseLongCycleClassCount {n : ℕ} (p : Perm (Fin n))
    (m : Fin n → ℕ) (weight : ∑ i, (i.val+1)*m i=n)
    (shape : p.cycleType=orderCycleTemplateExpectedType m) :
    Nat.card {q : Perm (Fin n) // IsConj p q}=n ! / ∏ i : Fin n, (i.val+1)^(m i)*(m i)! := by
  trans Nat.card {q : Perm (Fin n) // q.cycleType=orderCycleTemplateExpectedType m}
  · apply Nat.card_congr (Equiv.subtypeEquivProp ?_)
    ext q
    rw [isConj_iff_cycleType_eq,shape,eq_comm]
  · exact orderCycleCountByTemplate m weight

theorem conjExercise14Numbers :
    Nat.card (conjExerciseCyclicOrbit conjExerciseFourCycle)=3 ∧
    Nat.card (conjExerciseNormalizer (Subgroup.zpowers conjExerciseFourCycle))=8 ∧
    Nat.card (conjExerciseCyclicOrbit conjExerciseFiveCycle)=6 ∧
    Nat.card (conjExerciseNormalizer (Subgroup.zpowers conjExerciseFiveCycle))=20 := by
  have four := conjExercise14CountByGenerators conjExerciseFourCycle
  rw [conjExerciseFourCycleOrder,
    conjExerciseLongCycleClassCount _ ![0,0,0,1] (by decide) (by decide)] at four
  have five := conjExercise14CountByGenerators conjExerciseFiveCycle
  rw [conjExerciseFiveCycleOrder,
    conjExerciseLongCycleClassCount _ ![0,0,0,0,1] (by decide) (by decide)] at five
  have eq4 : Nat.card (conjExerciseCyclicOrbit conjExerciseFourCycle)*2=6 := four
  have eq5 : Nat.card (conjExerciseCyclicOrbit conjExerciseFiveCycle)*4=24 := five
  have sub4 := Nat.card_congr (conjExerciseSubgroupCosets (Subgroup.zpowers conjExerciseFourCycle))
  have sub5 := Nat.card_congr (conjExerciseSubgroupCosets (Subgroup.zpowers conjExerciseFiveCycle))
  rw [← Subgroup.index_eq_card] at sub4 sub5
  have h4 : Nat.card (conjExerciseCyclicOrbit conjExerciseFourCycle)=3 := by omega
  have h5 : Nat.card (conjExerciseCyclicOrbit conjExerciseFiveCycle)=6 := by omega
  have n4 := Subgroup.card_mul_index (conjExerciseNormalizer (Subgroup.zpowers conjExerciseFourCycle))
  have n5 := Subgroup.card_mul_index (conjExerciseNormalizer (Subgroup.zpowers conjExerciseFiveCycle))
  rw [sub4,h4,Nat.card_perm,Nat.card_eq_fintype_card (α := Fin 4),Fintype.card_fin] at n4
  rw [sub5,h5,Nat.card_perm,Nat.card_eq_fintype_card (α := Fin 5),Fintype.card_fin] at n5
  norm_num at n4 n5
  exact ⟨h4,by omega,h5,by omega⟩

theorem conjExercise14FourCycleNormalizer :
    (conjExerciseNormalizer (Subgroup.zpowers conjExerciseFourCycle)) =
      Subgroup.closure ({conjExerciseFourCycle,conjExerciseFourReflection} : Set (Perm (Fin 4))) := by
  have reflection : conjExerciseFourReflection ∈ (conjExerciseNormalizer (Subgroup.zpowers conjExerciseFourCycle)) := by
    rw [Subgroup.mem_normalizer_iff_map_conj_eq]
    rw [MonoidHom.map_zpowers]
    change Subgroup.zpowers (conjExerciseFourReflection*conjExerciseFourCycle*conjExerciseFourReflection⁻¹)=_
    have move : conjExerciseFourReflection*conjExerciseFourCycle*conjExerciseFourReflection⁻¹=
        conjExerciseFourCycle⁻¹ := by decide
    rw [move,Subgroup.zpowers_inv]
  let K := Subgroup.closure ({conjExerciseFourCycle,conjExerciseFourReflection} : Set (Perm (Fin 4)))
  have included : K ≤ (conjExerciseNormalizer (Subgroup.zpowers conjExerciseFourCycle)) := by
    unfold K
    rw [Subgroup.closure_le]
    intro x h
    rcases Set.mem_insert_iff.mp h with rfl|e
    · exact (Subgroup.zpowers conjExerciseFourCycle).le_normalizer (Subgroup.mem_zpowers _)
    · exact (Set.mem_singleton_iff.mp e).symm ▸ reflection
  have rmem : conjExerciseFourCycle∈K := Subgroup.subset_closure (by simp)
  have smem : conjExerciseFourReflection∈K := Subgroup.subset_closure (by simp)
  let f (a : Fin 4 × Bool) : Perm (Fin 4) :=
     conjExerciseFourCycle^a.1.val * (if a.2 then conjExerciseFourReflection else 1)
  have inj : Function.Injective f := by decide
  let lift (a : Fin 4 × Bool) : K :=
    ⟨f a,K.mul_mem (K.pow_mem rmem _) (by split_ifs; exacts [smem,K.one_mem])⟩
  have eight : 8≤Nat.card K := by
    have c := Nat.card_le_card_of_injective lift (fun _ _ h => inj (congrArg Subtype.val h))
    rw [Nat.card_eq_fintype_card (α := Fin 4 × Bool),Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at c
    exact c
  symm
  exact Subgroup.eq_of_le_of_card_ge included (conjExercise14Numbers.2.1 ▸ eight)

theorem conjExercise14FiveCycleMultiplier :
    conjExerciseFiveMultiplier∈(conjExerciseNormalizer (Subgroup.zpowers conjExerciseFiveCycle)) ∧
      orderOf conjExerciseFiveMultiplier=4 ∧
      conjExerciseFiveMultiplier*conjExerciseFiveCycle*conjExerciseFiveMultiplier⁻¹=conjExerciseFiveCycle^2 := by
  have move : conjExerciseFiveMultiplier*conjExerciseFiveCycle*conjExerciseFiveMultiplier⁻¹=conjExerciseFiveCycle^2 :=
    by decide
  refine ⟨?_,?_,move⟩
  · rw [Subgroup.mem_normalizer_iff_map_conj_eq,MonoidHom.map_zpowers]
    change Subgroup.zpowers (conjExerciseFiveMultiplier*conjExerciseFiveCycle*conjExerciseFiveMultiplier⁻¹)=_
    rw [move]
    apply le_antisymm (Subgroup.zpowers_le.mpr ((Subgroup.zpowers _).pow_mem (Subgroup.mem_zpowers _) _))
    apply Subgroup.zpowers_le.mpr
    exact mem_zpowers_pow_iff.mpr (conjExerciseFiveCycleOrder.symm ▸ (by decide : (5 : ℕ).Coprime 2))
  · rw [← lcm_cycleType]
    decide

end ConjugacyExerciseCyclicNormalizers

end

section

section ConjugacyExerciseNormalSubsets

open Equiv Equiv.Perm
open Arche.Lessons.Permutations.OrderAndCycleType
open scoped BigOperators Nat

private def conjExerciseSwapA : Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
private def conjExerciseSwapB : Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
private def conjExerciseSwapC : Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
private def conjExerciseKleinSet : Finset (Perm (Fin 4)) :=
  {1,conjExerciseSwapA,conjExerciseSwapB,conjExerciseSwapC}

private def conjExerciseKleinSubgroup : Subgroup (Perm (Fin 4)) where
  carrier := (conjExerciseKleinSet : Set (Perm (Fin 4)))
  one_mem' := by decide
  mul_mem' {p q} := by
    change p∈conjExerciseKleinSet → q∈conjExerciseKleinSet → p*q∈conjExerciseKleinSet
    decide +revert
  inv_mem' {p} := by
    change p∈conjExerciseKleinSet → p⁻¹∈conjExerciseKleinSet
    decide +revert

theorem conjExercise15KleinProduct :
    conjExerciseSwapA * conjExerciseSwapB=conjExerciseSwapC ∧
    conjExerciseSwapA⁻¹=conjExerciseSwapA ∧ conjExerciseSwapB⁻¹=conjExerciseSwapB ∧
      conjExerciseSwapC⁻¹=conjExerciseSwapC := by decide

theorem conjExercise15KleinNormalByFullClasses : conjExerciseKleinSubgroup.Normal := by
  have membership (p : Perm (Fin 4)) :
      p∈conjExerciseKleinSet ↔ p=1 ∨ p.cycleType=({2,2} : Multiset ℕ) := by
    revert p
    decide
  constructor
  intro p hp g
  change p∈conjExerciseKleinSet at hp
  change g*p*g⁻¹∈conjExerciseKleinSet
  rw [membership,cycleType_conj]
  exact ((membership p).mp hp).imp (fun e => by rw [e,mul_one,mul_inv_cancel]) id

theorem conjExercise15DoubleSwapSubsetNotNormal :
    let U : Set (Perm (Fin 4)) := {1,conjExerciseSwapA}
    conjExerciseSwapA∈U ∧
    (Equiv.swap (1 : Fin 4) 2)*conjExerciseSwapA*(Equiv.swap 1 2)⁻¹=conjExerciseSwapB ∧
    conjExerciseSwapB∉U ∧
    ¬ ∃ H : Subgroup (Perm (Fin 4)), (H : Set (Perm (Fin 4)))=U ∧ H.Normal := by
  dsimp only
  have mem : conjExerciseSwapA∈({1,conjExerciseSwapA} : Set (Perm (Fin 4))) := by simp
  have move : (Equiv.swap (1 : Fin 4) 2)*conjExerciseSwapA*(Equiv.swap 1 2)⁻¹=conjExerciseSwapB := by decide
  have absent : conjExerciseSwapB∉({1,conjExerciseSwapA} : Set (Perm (Fin 4))) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; decide
  refine ⟨mem,move,absent,?_⟩
  rintro ⟨H,eq,normal⟩
  have isIn : (Equiv.swap (1 : Fin 4) 2)*conjExerciseSwapA*(Equiv.swap 1 2)⁻¹ ∈ H :=
    normal.conj_mem _ (show conjExerciseSwapA∈(H : Set (Perm (Fin 4))) from eq.symm ▸ mem) _
  rw [move] at isIn
  have h : conjExerciseSwapB∈(H : Set (Perm (Fin 4))) := isIn
  exact absent (eq ▸ h)

private theorem conjExerciseMemZpowersBounded {G : Type*} [Group G] [Finite G] {x p : G}
    (h : x∈Subgroup.zpowers p) : ∃ k : Fin (orderOf p), p^k.val=x := by
  obtain ⟨z,hz⟩ := Subgroup.mem_zpowers_iff.mp h
  let k := z%(orderOf p : ℤ)
  have nonneg : 0≤k := Int.emod_nonneg _ (by exact_mod_cast (orderOf_pos p).ne')
  have bound : k<(orderOf p : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast orderOf_pos p)
  have eq : (k.toNat : ℤ)=k := Int.toNat_of_nonneg nonneg
  have lt : k.toNat<orderOf p := by omega
  exact ⟨⟨k.toNat,lt⟩,by rw [← zpow_natCast,eq,zpow_mod_orderOf,hz]⟩

theorem conjExercise15FourCycleSubgroupNotNormal :
    (Equiv.swap (0 : Fin 4) 1)*conjExerciseFourCycle*(Equiv.swap 0 1)⁻¹=
      ([0,2,3,1] : List (Fin 4)).formPerm ∧
    ([0,2,3,1] : List (Fin 4)).formPerm∉Subgroup.zpowers conjExerciseFourCycle ∧
    ¬ (Subgroup.zpowers conjExerciseFourCycle).Normal := by
  have move : (Equiv.swap (0 : Fin 4) 1)*conjExerciseFourCycle*(Equiv.swap 0 1)⁻¹=
      ([0,2,3,1] : List (Fin 4)).formPerm := by decide
  have absent : ([0,2,3,1] : List (Fin 4)).formPerm∉Subgroup.zpowers conjExerciseFourCycle := by
    intro h
    obtain ⟨k,eq⟩ := conjExerciseMemZpowersBounded h
    have non : ∀ k : Fin 4, conjExerciseFourCycle^k.val≠([0,2,3,1] : List (Fin 4)).formPerm := by decide
    have bound : k.val<4 := k.isLt.trans_eq conjExerciseFourCycleOrder
    exact non ⟨k.val,bound⟩ eq
  exact ⟨move,absent,fun normal => absent (move ▸ normal.conj_mem _ (Subgroup.mem_zpowers _) _)⟩

theorem conjExercise15IdentityAndThreeCyclesNotSubgroup :
    ¬ ∃ K : Subgroup (Perm (Fin 4)),
      (K : Set (Perm (Fin 4))) = {p | p=1 ∨ p.cycleType=({3} : Multiset ℕ)} := by
  classical
  rintro ⟨K,e⟩
  let C : Set (Perm (Fin 4)) := {p | p.cycleType=({3} : Multiset ℕ)}
  let I : Set (Perm (Fin 4)) := {1}
  have disjoint : Disjoint I C := by
    refine Set.disjoint_left.mpr ?_
    intro p ip cp
    have eq : p=1 := ip
    change p.cycleType=({3} : Multiset ℕ) at cp
    exact (by decide : (0 : Multiset ℕ)≠{3}) (by simpa only [eq,cycleType_one] using cp)
  have sets : (K : Set (Perm (Fin 4)))=I∪C := e
  have cCount : Nat.card C=8 := by
    change Nat.card {p : Perm (Fin 4) // p.cycleType=({3} : Multiset ℕ)}=8
    rw [show ({3} : Multiset ℕ)=orderCycleTemplateExpectedType ![(1 : ℕ),0,1,0] from by decide,
      orderCycleCountByTemplate _ (by decide)]
    decide
  have num : Nat.card K=9 := by
    change Nat.card (K : Set (Perm (Fin 4)))=9
    rw [sets,Nat.card_congr (Equiv.Set.union disjoint),Nat.card_sum,cCount]
    have one : Nat.card I=1 := by
      rw [Nat.card_congr (show I ≃ PUnit.{1} from Equiv.Set.singleton (1 : Perm (Fin 4)))]
      simp
    rw [one]
  have dvd : Nat.card K ∣ Nat.card (Perm (Fin 4)) := ⟨K.index,K.card_mul_index.symm⟩
  rw [num,Nat.card_perm,Nat.card_eq_fintype_card,Fintype.card_fin] at dvd
  exact (by decide : ¬9∣24) dvd

end ConjugacyExerciseNormalSubsets

end

section

section ConjugacyExerciseCyclicCentralizer

open Equiv Equiv.Perm
open Arche.Lessons.Permutations.Cycles
open Arche.Lessons.Permutations.OrderAndCycleType
open Arche.Lessons.Products.ChineseRemainder
open scoped BigOperators Nat

private abbrev conjExerciseActiveLengths {n : ℕ} (m : Fin n → ℕ) :=
  Finset.univ.filter (fun i => 0 < m i)

private theorem conjExerciseOrderByActiveLengths {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) :
    orderOf (orderCycleTemplateRead F) = (conjExerciseActiveLengths m).lcm (fun i => i.val+1) := by
  let e := cyclesRelabelPermutation F
  have eq : orderCycleTemplateRead F=e (orderCycleTemplateShift m) := rfl
  rw [eq,e.orderOf_eq]
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    apply Equiv.ext
    rintro ⟨i,j,x⟩
    have shows : i.val+1 ∣ (conjExerciseActiveLengths m).lcm (fun i => i.val+1) :=
      Finset.dvd_lcm (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.zero_lt_of_lt j.isLt⟩)
    exact (orderCycleTemplateReturns m i j x _).mpr shows
  · apply Finset.lcm_dvd
    intro i hi
    let j : Fin (m i) := ⟨0,(Finset.mem_filter.mp hi).2⟩
    apply (orderCycleTemplateReturns m i j 0 _).mp
    rw [pow_orderOf_eq_one]
    rfl

private theorem conjExerciseCentralizerCountFactor {n : ℕ} {m : Fin n → ℕ} {X : Type*}
    (F : orderCycleTemplateSlots m ≃ X) :
    Nat.card (conjugacyTemplateCentralizer F) =
      (∏ i∈conjExerciseActiveLengths m, (i.val+1)) *
        ∏ i∈conjExerciseActiveLengths m, (i.val+1)^(m i-1)*(m i)! := by
  rw [conjugacyTemplateCentralizerCard]
  trans ∏ i∈conjExerciseActiveLengths m, (i.val+1)^(m i)*(m i)!
  · symm
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ ne
    have zero : m i=0 := by
      by_contra opposite
      exact ne (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.pos_of_ne_zero opposite⟩)
    rw [zero,pow_zero,Nat.factorial_zero,mul_one]
  · rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    have positive : 1 ≤ m i := (Finset.mem_filter.mp hi).2
    have exp : (i.val+1)^(m i)=(i.val+1)*(i.val+1)^(m i-1) := by
      rw [← pow_succ',Nat.sub_add_cancel positive]
    rw [exp,mul_assoc]

private theorem conjExerciseNoRepeatFactor {n : ℕ} (m : Fin n → ℕ) :
    (∏ i∈conjExerciseActiveLengths m, (i.val+1)^(m i-1)*(m i)!)=1 ↔ ∀ i, m i≤1 := by
  have one_le (i : Fin n) : 1≤(i.val+1)^(m i-1)*(m i)! :=
    Nat.mul_pos (Nat.pow_pos (Nat.succ_pos i.val)) (Nat.factorial_pos _)
  rw [Finset.prod_eq_one_iff_of_one_le (fun i _ => one_le i)]
  constructor
  · intro equality i
    by_cases active : i∈conjExerciseActiveLengths m
    · have h : (m i)! ∣ 1 := ⟨(i.val+1)^(m i-1),by rw [mul_comm,equality i active]⟩
      exact Nat.factorial_eq_one.mp (Nat.dvd_one.mp h)
    · by_contra! h
      exact active (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩)
  · intro noRepeat i hi
    have e : m i=1 := Nat.le_antisymm (noRepeat i) (Finset.mem_filter.mp hi).2
    rw [e,Nat.sub_self,pow_zero,Nat.factorial_one,mul_one]

/-- Equality in both size bounds is necessary and sufficient. -/
theorem conjExercise16CyclicCentralizerCriterion {n : ℕ} (p : Perm (Fin n)) :
    Subgroup.centralizer {p}=Subgroup.zpowers p ↔
      (∀ i, orderCycleFullMultiplicity p i≤1) ∧
      (conjExerciseActiveLengths (orderCycleFullMultiplicity p) : Set (Fin n)).Pairwise
        (fun i j => (i.val+1).Coprime (j.val+1)) := by
  classical
  let m := orderCycleFullMultiplicity p
  let s := conjExerciseActiveLengths m
  let len (i : Fin n) := i.val+1
  let P := s.prod len
  let L := s.lcm len
  let D := ∏ i∈s, len i^(m i-1)*(m i)!
  have subset : Subgroup.zpowers p ≤ Subgroup.centralizer {p} := Subgroup.zpowers_le_centralizer_singleton p
  obtain ⟨F,hF⟩ := orderCycleTemplatePresentsEveryPermutation p
  have cent : Nat.card (Subgroup.centralizer {p})=P*D := by
    simpa only [conjugacyTemplateCentralizer,hF] using conjExerciseCentralizerCountFactor F
  have ord : orderOf p=L := by
    simpa only [hF] using conjExerciseOrderByActiveLengths F
  have cyclic : Nat.card (Subgroup.zpowers p)=L := (Nat.card_zpowers p).trans ord
  have prodPositive : 0<P := Finset.prod_pos fun i _ => Nat.succ_pos i.val
  have Dpos : 0<D := Finset.prod_pos fun _ _ => by dsimp [len]; positivity
  have divides : L∣P := Finset.lcm_dvd fun i hi => Finset.dvd_prod_of_mem _ hi
  have L_le : L≤P := Nat.le_of_dvd prodPositive divides
  have pairwise : L=P ↔ (s : Set (Fin n)).Pairwise
      (fun i j => (len i).Coprime (len j)) :=
    finiteLcmEqProductIffPairwiseCoprime s len (fun i _ => Nat.succ_pos i.val)
  have noRepeat : D=1 ↔ ∀ i, m i≤1 := conjExerciseNoRepeatFactor m
  constructor
  · intro eq
    have relation : P*D=L := cent.symm.trans (eq ▸ cyclic)
    have one : D=1 := by
      by_contra opposite
      have strict : P<P*D := by
        have h : 1<D := by omega
        simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left h prodPositive
      omega
    exact ⟨noRepeat.mp one,pairwise.mp (by simpa only [one,mul_one] using relation.symm)⟩
  · rintro ⟨nr,cp⟩
    symm
    apply Subgroup.eq_of_le_of_card_ge subset
    rw [cyclic,cent,noRepeat.mpr nr,mul_one,pairwise.mpr cp]

private theorem conjExerciseDistinctFullPartition {n : ℕ} (p : Perm (Fin n))
    (distinct : ∀ i, orderCycleFullMultiplicity p i≤1) : p.partition.parts.Nodup := by
  rw [Multiset.nodup_iff_count_le_one]
  intro k
  by_cases hk : k ∈ p.partition.parts
  · have lo := p.partition.parts_pos hk
    have hi := (Multiset.le_sum_of_mem hk).trans_eq (p.partition.parts_sum.trans (Fintype.card_fin n))
    let i : Fin n := ⟨k-1,by omega⟩
    have eq : i.val+1=k := by dsimp [i]; omega
    have d := distinct i
    change p.partition.parts.count (i.val+1)≤1 at d
    rwa [eq] at d
  · simp [Multiset.count_eq_zero_of_notMem hk]

theorem conjExercise16SmallDegrees {n : ℕ} (p : Perm (Fin n)) (pos : 1≤n) (small : n<5)
    (cyclic : Subgroup.centralizer {p}=Subgroup.zpowers p) :
    p.partition.parts=({n} : Multiset ℕ) ∨ p.partition.parts=({n-1,1} : Multiset ℕ) := by
  let w := p.partition.parts
  have nodup : w.Nodup := conjExerciseDistinctFullPartition p (conjExercise16CyclicCentralizerCriterion p |>.mp cyclic).1
  have val := Multiset.dedup_eq_self.mpr nodup
  have same : w.toFinset.val=w := val
  have fits : w.toFinset ⊆ Finset.Icc 1 4 := by
    intro k hk
    have h := Multiset.mem_toFinset.mp hk
    have low := p.partition.parts_pos h
    have high := (Multiset.le_sum_of_mem h).trans_eq (p.partition.parts_sum.trans (Fintype.card_fin n))
    exact Finset.mem_Icc.mpr ⟨low,by omega⟩
  have sum : (w.toFinset.val).sum=n := by
    rw [same]
    exact p.partition.parts_sum.trans (Fintype.card_fin n)
  have catalogue :
      ∀ s ∈ (Finset.Icc (1 : ℕ) 4).powerset,
        1≤Multiset.sum s.val → Multiset.sum s.val<5 →
        s.val=({Multiset.sum s.val} : Multiset ℕ) ∨ s.val=({(Multiset.sum s.val)-1,1} : Multiset ℕ) := by decide
  have h := catalogue w.toFinset (Finset.mem_powerset.mpr fits) (sum.symm ▸ pos) (sum.symm ▸ small)
  rwa [sum,same] at h

private def conjExerciseFiveWitness : Perm (Fin 5) :=
  ([0,1,2] : List (Fin 5)).formPerm * Equiv.swap 3 4

theorem conjExercise16DegreeFiveWitness :
    Subgroup.centralizer {conjExerciseFiveWitness}=Subgroup.zpowers conjExerciseFiveWitness ∧
      orderOf conjExerciseFiveWitness=6 ∧ conjExerciseFiveWitness.partition.parts=({3,2} : Multiset ℕ) := by
  have order : orderOf conjExerciseFiveWitness=6 := by rw [← lcm_cycleType]; decide
  have shape : conjExerciseFiveWitness.partition.parts=({3,2} : Multiset ℕ) := by decide
  have card : Nat.card (Subgroup.centralizer {conjExerciseFiveWitness})=6 := by
    rw [conjugacyCentralizerCardBySelfAlignments]
    decide +kernel
  refine ⟨?_,order,shape⟩
  symm
  apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le_centralizer_singleton _)
  rw [card,Nat.card_zpowers,order]


private theorem conjExerciseCyclicCentralizerOfSize {n : ℕ} (p : Perm (Fin n)) (k : ℕ)
    (cent : Nat.card (Subgroup.centralizer {p})=k) (ord : orderOf p=k) :
    Subgroup.centralizer {p}=Subgroup.zpowers p := by
  symm
  apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le_centralizer_singleton p)
  rw [cent,Nat.card_zpowers,ord]

theorem conjExercise16FurtherTypes :
    let a : Perm (Fin 7) := ([0,1,2] : List (Fin 7)).formPerm * ([3,4,5,6] : List (Fin 7)).formPerm
    let b : Perm (Fin 8) := ([0,1,2] : List (Fin 8)).formPerm * ([3,4,5,6] : List (Fin 8)).formPerm
    let c : Perm (Fin 6) := ([0,1,2] : List (Fin 6)).formPerm * Equiv.swap 3 4
    let d : Perm (Fin 9) := ([0,1,2] : List (Fin 9)).formPerm * ([3,4,5,6,7,8] : List (Fin 9)).formPerm
    Subgroup.centralizer {a}=Subgroup.zpowers a ∧ Subgroup.centralizer {b}=Subgroup.zpowers b ∧
      Subgroup.centralizer {c}=Subgroup.zpowers c ∧ Subgroup.centralizer {d}≠Subgroup.zpowers d := by
  dsimp only
  constructor
  · apply conjExerciseCyclicCentralizerOfSize _ 12
    · rw [conjugacyCentralizerCardBySelfAlignments]; decide +kernel
    · rw [← lcm_cycleType]; decide
  constructor
  · apply conjExerciseCyclicCentralizerOfSize _ 12
    · rw [conjugacyCentralizerCardBySelfAlignments]; decide +kernel
    · rw [← lcm_cycleType]; decide
  constructor
  · apply conjExerciseCyclicCentralizerOfSize _ 6
    · rw [conjugacyCentralizerCardBySelfAlignments]; decide +kernel
    · rw [← lcm_cycleType]; decide
  · intro equality
    let d : Perm (Fin 9) := ([0,1,2] : List (Fin 9)).formPerm *
      ([3,4,5,6,7,8] : List (Fin 9)).formPerm
    change Subgroup.centralizer {d}=Subgroup.zpowers d at equality
    have order : orderOf d=6 := by rw [← lcm_cycleType]; decide
    have card : Nat.card (Subgroup.centralizer {d})=18 := by
      rw [conjugacyCentralizerCardBySelfAlignments]
      decide +kernel
    rw [equality,Nat.card_zpowers,order] at card
    omega

end ConjugacyExerciseCyclicCentralizer

end

section

section ConjugacyExerciseLargestClass

open Equiv Equiv.Perm
open scoped BigOperators Nat

private theorem conjExerciseTwoLengths (a b : ℕ) (ha : 2≤a) (hb : 2≤b) :
    a+b≤a*b ∧ (a+b=a*b → a=2 ∧ b=2) := by
  constructor
  · zify at ha hb ⊢
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ (a : ℤ)-2 by omega) (show (0 : ℤ) ≤ (b : ℤ)-2 by omega)]
  · intro equality
    have contra (a b : ℕ) (ha : 3≤a) (hb : 2≤b) (e : a+b=a*b) : False := by
      zify at ha hb e
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ (a : ℤ)-3 by omega) (show (0 : ℤ) ≤ (b : ℤ)-2 by omega)]
    exact ⟨by by_contra h; exact contra a b (by omega) hb equality,
      by by_contra h; exact contra b a (by omega) ha (by rwa [add_comm,mul_comm])⟩

private theorem conjExerciseProductAgainstSum (t : Multiset ℕ) (large : ∀ a∈t, 2≤a) :
    t.sum≤t.prod ∧ (t.prod=t.sum → t.card=1 ∨ t=({2,2} : Multiset ℕ)) := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha := large a (Multiset.mem_cons_self _ _)
    have ht (x : ℕ) (hx : x∈t) := large x (Multiset.mem_cons_of_mem hx)
    by_cases zero : t=0
    · subst t
      simp
    · obtain ⟨b,hb⟩ := Multiset.exists_mem_of_ne_zero zero
      have tail := (ht b hb).trans (Multiset.le_sum_of_mem hb)
      have bound := (ih ht).1
      obtain ⟨le,eq⟩ := conjExerciseTwoLengths a t.sum ha tail
      rw [Multiset.sum_cons,Multiset.prod_cons]
      refine ⟨le.trans (Nat.mul_le_mul_left a bound),fun h => ?_⟩
      have equal : a+t.sum=a*t.sum := le_antisymm le ((Nat.mul_le_mul_left a bound).trans_eq h)
      obtain ⟨rfl,ts⟩ := eq equal
      have bp : b=2 := by have u := ht b hb; have v := Multiset.le_sum_of_mem hb; omega
      have remZero : t.erase b=0 := by
        apply Multiset.eq_zero_of_forall_notMem
        intro x hx
        have hxt := Multiset.mem_of_mem_erase hx
        have hla := ht x hxt
        have hsum := Multiset.le_sum_of_mem hx
        have hs := congrArg Multiset.sum (Multiset.cons_erase hb)
        rw [Multiset.sum_cons] at hs
        omega
      have alone : t=({2} : Multiset ℕ) := by
        rw [← Multiset.cons_erase hb,remZero,bp]
        rfl
      exact Or.inr (by rw [alone]; rfl)

private def conjExerciseClassDenominator (n : ℕ) (t : Multiset ℕ) : ℕ :=
  (n-t.sum)! * t.prod * ∏ k∈t.toFinset, (t.count k)!

private theorem conjExercisePermutationCentralizerDenominator {n : ℕ} (p : Perm (Fin n)) :
    Nat.card (Subgroup.centralizer {p})=conjExerciseClassDenominator n p.cycleType := by
  rw [Equiv.Perm.nat_card_centralizer,Fintype.card_fin]
  rfl

theorem conjExercise17MinimumCentralizer {n : ℕ} (p : Perm (Fin n)) (degree : 3≤n) :
    n-1≤Nat.card (Subgroup.centralizer {p}) ∧
      (Nat.card (Subgroup.centralizer {p})=n-1 ↔ p.cycleType=({n-1} : Multiset ℕ)) := by
  let t := p.cycleType
  let f := n-t.sum
  have within : t.sum≤n := p.sum_cycleType_le.trans_eq (Fintype.card_fin n)
  have decomposition : t.sum+f=n := Nat.add_sub_of_le within
  have den : Nat.card (Subgroup.centralizer {p})=f ! * t.prod * ∏ k∈t.toFinset, (t.count k)! :=
    conjExercisePermutationCentralizerDenominator p
  have alone : p.cycleType=({n-1} : Multiset ℕ) → Nat.card (Subgroup.centralizer {p})=n-1 := by
    intro ht
    rw [conjExercisePermutationCentralizerDenominator,ht]
    unfold conjExerciseClassDenominator
    simp only [Multiset.sum_singleton,Multiset.prod_singleton,Multiset.toFinset_singleton,
      Finset.prod_singleton,Multiset.count_singleton_self,Nat.factorial_one,mul_one]
    rw [show n-(n-1)=1 by omega,Nat.factorial_one,one_mul]
  have bound : f ! * t.prod≤Nat.card (Subgroup.centralizer {p}) := by
    rw [den]
    exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun _ _ => Nat.factorial_pos _)
  by_cases zero : t=0
  · have eq : p=1 := cycleType_eq_zero.mp zero
    have card : Nat.card (Subgroup.centralizer {p})=n ! := by
      rw [conjExercisePermutationCentralizerDenominator,eq,cycleType_one]
      simp [conjExerciseClassDenominator]
    have strict : n-1<Nat.card (Subgroup.centralizer {p}) := by
      rw [card]
      exact (show n-1<n by omega).trans_le (Nat.self_le_factorial n)
    exact ⟨strict.le,⟨fun h => False.elim ((not_le_of_gt strict) h.le),alone⟩⟩
  have pairs := conjExerciseProductAgainstSum t (fun _ hx => two_le_of_mem_cycleType hx)
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero zero
  have moved : 2≤t.sum := (two_le_of_mem_cycleType ha).trans (Multiset.le_sum_of_mem ha)
  by_cases h0 : f=0
  · rw [h0,Nat.factorial_zero,one_mul] at bound
    have strict : n-1<Nat.card (Subgroup.centralizer {p}) := by
      have eq : t.sum=n := by omega
      exact (show n-1<t.sum by omega).trans_le (pairs.1.trans bound)
    exact ⟨strict.le,⟨fun h => False.elim ((not_le_of_gt strict) h.le),alone⟩⟩
  by_cases h1 : f=1
  · rw [h1,Nat.factorial_one,one_mul] at bound
    have sum : t.sum=n-1 := by omega
    refine ⟨sum.symm.le.trans (pairs.1.trans bound), ⟨fun h => ?_,alone⟩⟩
    have prodEq : t.prod=t.sum := by have hle := pairs.1; omega
    rcases pairs.2 prodEq with single|double
    · obtain ⟨x,xt⟩ := Multiset.card_eq_one.mp single
      have eq : t={x} := xt
      rw [eq,Multiset.sum_singleton] at sum
      exact eq.trans (congrArg (fun k : ℕ => ({k} : Multiset ℕ)) sum)
    · rw [double,h1,Nat.factorial_one,one_mul] at den
      have calcDen : (({2,2} : Multiset ℕ).prod * ∏ k∈({2,2} : Multiset ℕ).toFinset,
          (({2,2} : Multiset ℕ).count k)!)=8 := by decide
      have s : t.sum=4 := by rw [double]; decide
      rw [calcDen] at den
      omega
  · have f2 : 2≤f := by omega
    have per : f≤f ! := Nat.self_le_factorial f
    have mult : f*t.sum≤f !*t.prod := Nat.mul_le_mul per pairs.1
    have generic (a b : ℕ) (ha : 2≤a) (hb : 2≤b) : a+b-1<a*b := by
      have lo : 1≤a+b := by omega
      zify [lo] at ha hb ⊢
      nlinarith [mul_nonneg (show (0 : ℤ)≤(a : ℤ)-2 by omega)
        (show (0 : ℤ)≤(b : ℤ)-2 by omega)]
    have strict := generic f t.sum f2 moved
    have gt : n-1<Nat.card (Subgroup.centralizer {p}) := by
      have eq : f+t.sum=n := by omega
      exact (congrArg (fun x : ℕ => x-1) eq).symm.trans_lt (strict.trans_le (mult.trans bound))
    exact ⟨gt.le,⟨fun h => False.elim ((not_le_of_gt gt) h.le),alone⟩⟩

private theorem conjExerciseClassCardByDenominator {n : ℕ} (p : Perm (Fin n)) :
    (conjugatesOf p).ncard = n ! / conjExerciseClassDenominator n p.cycleType := by
  rw [← Subgroup.index_centralizer_eq_ncard,Subgroup.index_eq_card_div,
    conjExercisePermutationCentralizerDenominator,Nat.card_perm,Nat.card_eq_fintype_card,
    Fintype.card_fin]

theorem conjExercise17LargestClass {n : ℕ} (p : Perm (Fin n)) (degree : 3≤n) :
    (conjugatesOf p).ncard≤n*(n-2)! ∧
      ((conjugatesOf p).ncard=n*(n-2)! ↔ p.cycleType=({n-1} : Multiset ℕ)) := by
  let c := Nat.card (Subgroup.centralizer {p})
  let s := (conjugatesOf p).ncard
  let want := n*(n-2)!
  have total : c*s=n ! := by
    change Nat.card (Subgroup.centralizer {p})*(conjugatesOf p).ncard=Nat.factorial n
    rw [← Subgroup.index_centralizer_eq_ncard,Subgroup.card_mul_index,
      Nat.card_perm,Nat.card_eq_fintype_card,Fintype.card_fin]
  have target : n ! =(n-1)*want := by
    have hp : n=(n-1)+1 := by omega
    have hp' : n-1=(n-2)+1 := by omega
    calc
      n ! = n*((n-1)!) := by
        conv_lhs => rw [hp,Nat.factorial_succ]
        rw [← hp]
      _ = (n-1)*want := by
        unfold want
        have earlier : Nat.factorial (n-1)=(n-1)*(n-2)! := by
          conv_lhs => rw [hp',Nat.factorial_succ]
          rw [← hp']
        rw [earlier]
        ring
  obtain ⟨bound,equality⟩ := conjExercise17MinimumCentralizer p degree
  change n-1≤c at bound
  change c=n-1 ↔ _ at equality
  have small : s≤want := by
    have inequality : (n-1)*s≤(n-1)*want := by
      calc
        (n-1)*s≤c*s := Nat.mul_le_mul_right _ bound
        _ = (n-1)*want := total.trans target
    exact Nat.le_of_mul_le_mul_left inequality (by omega)
  refine ⟨small,?_⟩
  constructor
  · intro he
    change s=want at he
    rw [he,target] at total
    have pos : 0<want := by unfold want; positivity
    exact equality.mp (Nat.eq_of_mul_eq_mul_right pos total)
  · intro hc
    rw [equality.mpr hc,target] at total
    exact Nat.eq_of_mul_eq_mul_left (by omega) total

end ConjugacyExerciseLargestClass

section ConjugacyExerciseClassCatalogue

open Equiv Equiv.Perm
open scoped BigOperators Nat

private def conjExerciseSizeOfPartition (n : ℕ) (parts : Multiset ℕ) : ℕ :=
  n ! / conjExerciseClassDenominator n (parts.filter (fun k => 2≤k))

private def conjExerciseSortedRows (n : ℕ) : List (List ℕ) :=
  (conjugacyPartitionRows n n).filter (fun w => decide (w.Pairwise (· ≥ ·)))

private def conjExerciseClassCatalogue (n : ℕ) : Finset (Multiset ℕ × ℕ) :=
  (conjExerciseSortedRows n).toFinset.image
    (fun w : List ℕ => ((w : Multiset ℕ),conjExerciseSizeOfPartition n (w : Multiset ℕ)))

theorem conjExercise17PermutationClassInCatalogue {n : ℕ} (p : Perm (Fin n)) :
    (p.partition.parts,(conjugatesOf p).ncard) ∈ conjExerciseClassCatalogue n := by
  let w := p.partition.parts.sort (· ≥ ·)
  have hw : (w : Multiset ℕ)=p.partition.parts := Multiset.sort_eq _ _
  have pos : ∀ a ∈ w, 0 < a := fun a ha => p.partition.parts_pos (hw ▸ ha)
  have size : w.sum = n :=
    (congrArg Multiset.sum hw).trans (p.partition.parts_sum.trans (Fintype.card_fin n))
  have mem := conjugacyPartitionRowsIncludes w pos n (size ▸ conjugacyPartitionRowsLengthLeSum w pos)
  rw [size] at mem
  apply Finset.mem_image.mpr
  have sorted : w ∈ conjExerciseSortedRows n := by
    exact List.mem_filter.mpr ⟨mem,decide_eq_true (Multiset.pairwise_sort _ _)⟩
  refine ⟨w,List.mem_toFinset.mpr sorted,?_⟩
  apply Prod.ext hw
  change conjExerciseSizeOfPartition n (w : Multiset ℕ)=(conjugatesOf p).ncard
  have hw' : (w : Multiset ℕ)=p.partition.parts := hw
  rw [conjExerciseSizeOfPartition,hw',filter_parts_partition_eq_cycleType,conjExerciseClassCardByDenominator]

theorem conjExercise17CatalogueEntryOccurs {n : ℕ} (shape : Multiset ℕ) (count : ℕ)
    (h : (shape,count)∈conjExerciseClassCatalogue n) :
    ∃ p : Perm (Fin n), p.partition.parts=shape ∧ (conjugatesOf p).ncard=count := by
  obtain ⟨w,hw,eq⟩ := Finset.mem_image.mp h
  have good := conjugacyPartitionRowsValid n n (List.mem_filter.mp (List.mem_toFinset.mp hw)).1
  let T : (Fintype.card (Fin n)).Partition :=
    ⟨w,fun pos => good.2 _ pos,good.1.trans (Fintype.card_fin n).symm⟩
  obtain ⟨p,shapeEq⟩ := conjugacyConsecutiveBlockPartition (X := Fin n) T
  have wp : (w : Multiset ℕ)=shape := congrArg Prod.fst eq
  have pp : p.partition.parts=shape := (congrArg Nat.Partition.parts shapeEq).trans wp
  have size : conjExerciseSizeOfPartition n shape=count := by
    have hh := congrArg Prod.snd eq
    change conjExerciseSizeOfPartition n (w : Multiset ℕ)=count at hh
    rwa [wp] at hh
  exact ⟨p,pp,by
    rw [← size,← pp,conjExerciseSizeOfPartition,filter_parts_partition_eq_cycleType,conjExerciseClassCardByDenominator]⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem conjExercise17ExplicitTables :
    conjExerciseClassCatalogue 3 =
      {({1,1,1},1),({2,1},3),({3},2)} ∧
    conjExerciseClassCatalogue 4 =
      {({1,1,1,1},1),({2,1,1},6),({2,2},3),({3,1},8),({4},6)} ∧
    conjExerciseClassCatalogue 5 =
      {({1,1,1,1,1},1),({2,1,1,1},10),({2,2,1},15),({3,1,1},20),({3,2},20),
        ({4,1},30),({5},24)} ∧
    conjExerciseClassCatalogue 6 =
      {({1,1,1,1,1,1},1),({2,1,1,1,1},15),({2,2,1,1},45),({2,2,2},15),
        ({3,1,1,1},40),({3,2,1},120),({3,3},40),({4,1,1},90),
        ({4,2},90),({5,1},144),({6},120)} ∧
    conjExerciseClassCatalogue 7 =
      {({1,1,1,1,1,1,1},1),({2,1,1,1,1,1},21),({2,2,1,1,1},105),({2,2,2,1},105),
        ({3,1,1,1,1},70),({3,2,1,1},420),({3,2,2},210),({3,3,1},280),
        ({4,1,1,1},210),({4,2,1},630),({4,3},420),({5,1,1},504),({5,2},504),
        ({6,1},840),({7},720)} := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide

theorem conjExercise17LargestTypeOccurs {n : ℕ} (degree : 3≤n) :
    ∃ p : Perm (Fin n), p.cycleType=({n-1} : Multiset ℕ) ∧
      (conjugatesOf p).ncard=n*(n-2)! := by
  have bounds : ({n-1} : Multiset ℕ).sum≤Fintype.card (Fin n) ∧
      ∀ a∈({n-1} : Multiset ℕ), 2≤a := by
    rw [Fintype.card_fin]
    simp only [Multiset.sum_singleton,Multiset.mem_singleton,forall_eq]
    omega
  obtain ⟨p,hp⟩ := (exists_with_cycleType_iff (Fin n)).mpr bounds
  exact ⟨p,hp,(conjExercise17LargestClass p degree).2.mpr hp⟩

private def conjExerciseSmallestNonidentityAt (n : ℕ) (shape : Multiset ℕ) : Prop :=
  ∀ t ∈ conjExerciseClassCatalogue n, 1<t.2 →
    conjExerciseSizeOfPartition n shape≤t.2 ∧
    (conjExerciseSizeOfPartition n shape=t.2 → shape=t.1)

private def conjExerciseSmallestRows (n : ℕ) : Prop :=
  ∀ w ∈ conjExerciseSortedRows n,
    let count := conjExerciseSizeOfPartition n (w : Multiset ℕ)
    let target := ({2} + Multiset.replicate (n-2) 1 : Multiset ℕ)
    1<count → conjExerciseSizeOfPartition n target≤count ∧
      (conjExerciseSizeOfPartition n target=count → target=(w : Multiset ℕ))

private instance (n : ℕ) : Decidable (conjExerciseSmallestRows n) :=
  inferInstanceAs (Decidable (∀ w ∈ conjExerciseSortedRows n,
    let count := conjExerciseSizeOfPartition n (w : Multiset ℕ)
    let target := ({2} + Multiset.replicate (n-2) 1 : Multiset ℕ)
    1<count → conjExerciseSizeOfPartition n target≤count ∧
      (conjExerciseSizeOfPartition n target=count → target=(w : Multiset ℕ))))

private theorem conjExerciseRowsToCatalogue (n : ℕ) (checked : conjExerciseSmallestRows n) :
    conjExerciseSmallestNonidentityAt n ({2} + Multiset.replicate (n-2) 1) := by
  intro t ht large
  obtain ⟨w,mem,rfl⟩ := Finset.mem_image.mp ht
  exact checked w (List.mem_toFinset.mp mem) large

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem conjExercise17SmallestPatternCheckedThroughTwelve :
    conjExerciseSmallestNonidentityAt 5 ({2} + Multiset.replicate 3 1) ∧
    ∀ n ∈ Finset.Icc 7 12, conjExerciseSmallestNonidentityAt n ({2} + Multiset.replicate (n-2) 1) := by
  constructor
  · exact conjExerciseRowsToCatalogue 5 (by decide)
  · intro n hn
    obtain ⟨h0,h1⟩ := Finset.mem_Icc.mp hn
    apply conjExerciseRowsToCatalogue
    interval_cases n <;> decide

end ConjugacyExerciseClassCatalogue

end

section

open Equiv Equiv.Perm
open Arche.Lessons.Permutations.OrderAndCycleType

section ConjugacyExercise18

private def conjReflection (k : ℕ) (u : ZMod k) : Perm (ZMod k) where
  toFun x := u-x
  invFun x := u-x
  left_inv x := sub_sub_cancel u x
  right_inv x := sub_sub_cancel u x

private theorem conjReflectionSquare (k : ℕ) (u : ZMod k) :
    (conjReflection k u)^2=1 := by
  apply Equiv.ext
  intro x
  exact sub_sub_cancel u x

/-- On each cycle, apply the two reflections x ↦ -x and x ↦ 1-x.
Their composition shifts every phase by one. -/
theorem conjugacyExercise18Reflections {X : Type*} [Fintype X] [DecidableEq X] (σ : Perm X) :
    ∃ s t : Perm X, s^2=1 ∧ t^2=1 ∧ t*s=σ ∧
      (∀ k ∈ σ.cycleType, 3≤k → s≠1 ∧ t≠1) := by
  classical
  let m := orderCycleTemplateMultiplicityOf σ
  obtain ⟨F,read⟩ := orderCycleTemplateSpells σ
  let H : (∀ i, Perm (Fin (m i) × ZMod (i.val+1))) →* Perm (orderCycleTemplateSlots m) :=
    Equiv.Perm.sigmaCongrRightHom _
  let a (j : ℕ) (i : Fin (Fintype.card X)) : Perm (Fin (m i) × ZMod (i.val+1)) :=
    (Equiv.refl _).prodCongr (conjReflection (i.val+1) j)
  let A (j : ℕ) := H (a j)
  let c : Perm (orderCycleTemplateSlots m) ≃* Perm X := F.permCongrHom
  have sq (j : ℕ) : (A j)^2=1 := by
    change (H (a j))^2 = 1
    rw [← map_pow, ← map_one H]
    apply congrArg H
    funext i
    apply Equiv.ext
    rintro ⟨d,x⟩
    exact congrArg (Prod.mk d) (sub_sub_cancel (j : ZMod (i.val+1)) x)
  have composition : A 1*A 0=orderCycleTemplateShift m := by
    apply Equiv.ext
    rintro ⟨i,d,x⟩
    change (Sigma.mk i (d,(1 : ZMod (i.val+1))-(0-x)) : orderCycleTemplateSlots m) =
      Sigma.mk i (d,x+1)
    apply congrArg (fun y : ZMod (i.val+1) => (Sigma.mk i (d,y) : orderCycleTemplateSlots m))
    rw [zero_sub,sub_neg_eq_add,add_comm (1 : ZMod (i.val+1)) x]
  refine ⟨c (A 0),c (A 1),by rw [← map_pow,sq,map_one],by rw [← map_pow,sq,map_one],?_ ,?_⟩
  · rw [← map_mul,composition]
    exact read
  · intro k hk large
    have le : k≤Fintype.card X := (le_card_supportFinset_of_mem_cycleType hk).trans (Finset.card_le_univ _)
    let i : Fin (Fintype.card X) := ⟨k-1,by omega⟩
    have length : i.val+1=k := by dsimp [i]; omega
    have im : 0 < m i := by
      have positive := Multiset.count_pos.mpr hk
      have nz : i.val≠0 := by omega
      simpa [m,orderCycleTemplateMultiplicityOf,nz,length] using positive
    let d : Fin (m i) := ⟨0,im⟩
    have acts (j : ℕ) (x : ZMod (i.val+1)) :
        A j (Sigma.mk i (d,x))=Sigma.mk i (d,(j : ZMod (i.val+1))-x) := rfl
    have noTwo : (2 : ZMod (i.val+1)) ≠ 0 := by
      intro h
      have h' : (i.val+1) ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (i.val+1)).mp (by exact_mod_cast h)
      have := Nat.le_of_dvd (by decide : 0<2) h'
      omega
    have noOne : (1 : ZMod (i.val+1)) ≠ 0 := by
      intro h
      apply noTwo
      rw [← one_add_one_eq_two,h,zero_add]
    constructor
    · intro one
      have e : A 0 = 1 := c.injective (one.trans (map_one c).symm)
      have atOne := congrArg (fun q : Perm (orderCycleTemplateSlots m) =>
        q (Sigma.mk i (d,(1 : ZMod (i.val+1))))) e
      rw [acts] at atOne
      have equal : (0 : ZMod (i.val+1))-1=1 :=
        congrArg Prod.snd ((Sigma.mk.inj_iff.mp atOne).2.eq)
      apply noTwo
      linear_combination -equal
    · intro one
      have e : A 1 = 1 := c.injective (one.trans (map_one c).symm)
      have atZero := congrArg (fun q : Perm (orderCycleTemplateSlots m) =>
        q (Sigma.mk i (d,(0 : ZMod (i.val+1))))) e
      rw [acts] at atZero
      have equal : ((1 : ℕ) : ZMod (i.val+1))-0=0 :=
        congrArg Prod.snd ((Sigma.mk.inj_iff.mp atZero).2.eq)
      apply noOne
      simpa only [Nat.cast_one,sub_zero] using equal

theorem conjugacyExercise18StronglyReal {X : Type*} [Fintype X] [DecidableEq X] (σ : Perm X) :
    ∃ s t : Perm X, s^2=1 ∧ t^2=1 ∧ t*s=σ ∧ s*σ*s⁻¹=σ⁻¹ := by
  obtain ⟨s,t,ss,tt,rfl,-⟩ := conjugacyExercise18Reflections σ
  have si : s⁻¹=s := by
    apply inv_eq_of_mul_eq_one_right
    simpa only [pow_two] using ss
  have ti : t⁻¹=t := by
    apply inv_eq_of_mul_eq_one_right
    simpa only [pow_two] using tt
  refine ⟨s,t,ss,tt,rfl,?_⟩
  rw [mul_inv_rev,ti]
  calc
    _ = s*t*(s*s⁻¹) := by simp only [mul_assoc]
    _ = s⁻¹*t := by rw [mul_inv_cancel,mul_one,si]

/-- The two indicated reversals of a four-cycle differ; for a two-cycle
the phase-zero reflection is the identity. -/
theorem conjugacyExercise18NamedReversals :
    let c : Perm (Fin 4) := [0,1,2,3].formPerm
    let s : Perm (Fin 4) := Equiv.swap 1 3
    let t : Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    let r : Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
    t*s=c ∧ s^2=1 ∧ s≠r ∧ r*c*r⁻¹=c⁻¹ ∧
      (∀ x : ZMod 2, conjReflection 2 0 x=x) := by
  decide

end ConjugacyExercise18

end

section

open Equiv Equiv.Perm

section ConjugacyExercise19

/-- Conjugate powers term by term, so a generating element is carried to a generating element. -/
theorem conjugacyExercise19MapPowers {G : Type*} [Group G] (g c : G) :
    (Subgroup.zpowers c).map (MulAut.conj g) = Subgroup.zpowers (g*c*g⁻¹) :=
  MonoidHom.map_zpowers _ _

/-- The powers with coprime exponent give precisely the choices of generator in the subgroup. -/
theorem conjugacyExercise19Generators {G : Type*} [Group G] [Finite G] (c x : G) :
    Subgroup.zpowers x=Subgroup.zpowers c ↔
      ∃ j : Fin (orderOf c), j.val.Coprime (orderOf c) ∧ c^j.val=x := by
  classical
  constructor
  · intro h
    have mem : x ∈ Subgroup.zpowers c := h ▸ Subgroup.mem_zpowers x
    obtain ⟨j,hj,hx⟩ := Finset.mem_image.mp ((isOfFinOrder_of_finite c).mem_zpowers_iff_mem_range_orderOf.mp mem)
    refine ⟨⟨j,Finset.mem_range.mp hj⟩,?_ ,hx⟩
    apply mem_zpowers_pow_iff.mp
    rw [hx,h]
    exact Subgroup.mem_zpowers c
  · rintro ⟨j,coprime,rfl⟩
    exact le_antisymm (Subgroup.zpowers_le_of_mem (Subgroup.npow_mem_zpowers c j.val))
      (Subgroup.zpowers_le_of_mem (mem_zpowers_pow_iff.mpr coprime))

theorem conjugacyExercise19CyclicSubgroups {X : Type*} [Fintype X] [DecidableEq X]
    (σ τ : Perm X) :
    (∃ g : Perm X, (Subgroup.zpowers σ).map (MulAut.conj g)=Subgroup.zpowers τ) ↔
      σ.cycleType=τ.cycleType := by
  constructor
  · rintro ⟨g,hg⟩
    rw [conjugacyExercise19MapPowers] at hg
    obtain ⟨j,hj,powerEq⟩ := (conjugacyExercise19Generators τ (g*σ*g⁻¹)).mp hg
    have same : (g*σ*g⁻¹).cycleType=σ.cycleType := cycleType_conj
    have powType := conjugacyCoprimePowersSameType τ (j.val : ℤ)
      (by rw [Int.gcd_natCast_natCast,Nat.gcd_comm]; exact hj)
    rw [zpow_natCast] at powType
    exact same.symm.trans ((congrArg Perm.cycleType powerEq).symm.trans powType)
  · intro e
    obtain ⟨g,hg⟩ := isConj_iff.mp ((conjugacyIffSameCycleType σ τ).mpr e)
    exact ⟨g,by rw [conjugacyExercise19MapPowers,hg]⟩

end ConjugacyExercise19

end

section

section ConjugacyExercise20

open Equiv Equiv.Perm
open scoped BigOperators Nat

private abbrev ConjExercise20Exponents {G : Type*} [Group G] (c : G) :=
  {j : Fin (orderOf c) // j.val.Coprime (orderOf c)}

private theorem conjExercise20ExponentCount {G : Type*} [Group G] (c : G) :
    Nat.card (ConjExercise20Exponents c)=(orderOf c).totient := by
  let e : ConjExercise20Exponents c ≃ {j : ℕ // j < orderOf c ∧ (orderOf c).Coprime j} :=
    { toFun := fun j => ⟨j.val.val,j.val.isLt,j.property.symm⟩
      invFun := fun j => ⟨⟨j.val,j.property.1⟩,j.property.2.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (Nat.totient_eq_card_lt_and_coprime _).symm

theorem conjugacyExercise20NormalizerCriterion {G : Type*} [Group G] [Finite G] (c g : G) :
    g ∈ Subgroup.normalizer (Subgroup.zpowers c : Set G) ↔
      ∃ j : ConjExercise20Exponents c, g*c*g⁻¹=c^j.val.val := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq,conjugacyExercise19MapPowers,
    conjugacyExercise19Generators]
  exact ⟨fun ⟨j,hj,h⟩ => ⟨⟨j,hj⟩,h.symm⟩,fun ⟨⟨j,hj⟩,h⟩ => ⟨j,hj,h.symm⟩⟩

/-- By equality of finite orders, containment of the conjugate generator suffices. -/
theorem conjugacyExercise20NormalizerByGeneratorMembership {G : Type*} [Group G] [Finite G]
    (c g : G) : g ∈ Subgroup.normalizer (Subgroup.zpowers c : Set G) ↔
      g*c*g⁻¹ ∈ Subgroup.zpowers c := by
  let H := Subgroup.zpowers c
  rw [Subgroup.mem_normalizer_iff_map_conj_eq,conjugacyExercise19MapPowers]
  constructor
  · intro eq
    exact eq ▸ Subgroup.mem_zpowers (g*c*g⁻¹)
  · intro mem
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le_of_mem mem)
    rw [← conjugacyExercise19MapPowers]
    exact (Nat.card_congr ((MulAut.conj g).subgroupMap H).toEquiv).le

private noncomputable def conjExercise20NormalizerFibres {G : Type*} [Group G] [Finite G] (c : G) :
    (Σ j : ConjExercise20Exponents c, {g : G // g*c*g⁻¹=c^j.val.val}) ≃
      Subgroup.normalizer (Subgroup.zpowers c : Set G) := by
  let f (z : Σ j : ConjExercise20Exponents c, {g : G // g*c*g⁻¹=c^j.val.val}) :
      Subgroup.normalizer (Subgroup.zpowers c : Set G) :=
    ⟨z.2.val,(conjugacyExercise20NormalizerCriterion c z.2.val).mpr ⟨z.1,z.2.property⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro ⟨i,g⟩ ⟨j,h⟩ eq
    have gh : g.val=h.val := congrArg Subtype.val eq
    have ij : i=j := by
      apply Subtype.ext
      apply Fin.ext
      apply pow_injOn_Iio_orderOf i.val.isLt j.val.isLt
      change c^i.val.val=c^j.val.val
      rw [← g.property,← h.property,gh]
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext gh)
  · intro g
    obtain ⟨j,h⟩ := (conjugacyExercise20NormalizerCriterion c g.val).mp g.property
    exact ⟨⟨j,⟨g.val,h⟩⟩,rfl⟩

/-- Each generator image contributes a full coset of the centralizer. -/
theorem conjugacyExercise20CountByCosets {G : Type*} [Group G] [Finite G] (c : G)
    (conjugate : ∀ j : ConjExercise20Exponents c, IsConj c (c^j.val.val)) :
    Nat.card (Subgroup.normalizer (Subgroup.zpowers c : Set G)) =
      (orderOf c).totient * Nat.card (Subgroup.centralizer ({c} : Set G)) := by
  classical
  have fib (j : ConjExercise20Exponents c) :
      Nat.card {g : G // g*c*g⁻¹=c^j.val.val}=Nat.card (Subgroup.centralizer ({c} : Set G)) := by
    obtain ⟨s,w⟩ := isConj_iff.mp (conjugate j)
    exact (Nat.card_congr (conjugacyConjugatorsByCentralizer c _ s w)).symm
  rw [← Nat.card_congr (conjExercise20NormalizerFibres c),Nat.card_sigma]
  simp only [fib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,← Nat.card_eq_fintype_card,
    conjExercise20ExponentCount]

private theorem conjExercise20SingleCentralizer {X : Type*} [Fintype X] [DecidableEq X]
    (c : Perm X) (cyclic : c.IsCycle) :
    Nat.card (Subgroup.centralizer ({c} : Set (Perm X))) =
      orderOf c * (Fintype.card X-orderOf c)! := by
  rw [Perm.nat_card_centralizer c,cyclic.cycleType,cyclic.orderOf]
  simp [mul_comm]

theorem conjugacyExercise20CountCycle {X : Type*} [Fintype X] [DecidableEq X]
    (c : Perm X) (cyclic : c.IsCycle)
    (conjugate : ∀ j : ConjExercise20Exponents c, IsConj c (c^j.val.val)) :
    Nat.card (Subgroup.normalizer (Subgroup.zpowers c : Set (Perm X))) =
      (orderOf c).totient * orderOf c * (Fintype.card X-orderOf c)! := by
  rw [conjugacyExercise20CountByCosets c conjugate,conjExercise20SingleCentralizer c cyclic,mul_assoc]

theorem conjugacyExercise20Identity {X : Type*} [Fintype X] :
    Nat.card (Subgroup.normalizer (Subgroup.zpowers (1 : Perm X) : Set (Perm X))) =
      (Fintype.card X)! := by
  have full : Subgroup.normalizer (Subgroup.zpowers (1 : Perm X) : Set (Perm X)) = ⊤ := by
    rw [Subgroup.zpowers_one_eq_bot]
    exact Subgroup.normalizer_eq_top (H := (⊥ : Subgroup (Perm X)))
  rw [full,Subgroup.card_top,Nat.card_perm,Nat.card_eq_fintype_card]

theorem conjugacyExercise20Transposition {X : Type*} [Fintype X] [DecidableEq X]
    (c : Perm X) (swap : c.IsSwap) :
    Subgroup.normalizer (Subgroup.zpowers c : Set (Perm X)) = Subgroup.centralizer {c} ∧
    Nat.card (Subgroup.normalizer (Subgroup.zpowers c : Set (Perm X))) =
      2 * (Fintype.card X-2)! := by
  have order : orderOf c=2 := swap.orderOf
  have eq : Subgroup.normalizer (Subgroup.zpowers c : Set (Perm X)) = Subgroup.centralizer {c} := by
    ext g
    rw [conjugacyExercise20NormalizerCriterion,Subgroup.mem_centralizer_singleton_iff]
    constructor
    · rintro ⟨j,h⟩
      have j2 : j.val.val<2 := order ▸ j.val.isLt
      have cop : j.val.val.Coprime 2 := order ▸ j.property
      have j1 : j.val.val=1 := by
        have nz : j.val.val≠0 := by
          intro z
          rw [z] at cop
          exact (by decide : ¬Nat.Coprime 0 2) cop
        omega
      rw [j1,pow_one] at h
      exact mul_inv_eq_iff_eq_mul.mp h
    · intro h
      have lt : 1<orderOf c := by simp [order]
      exact ⟨⟨⟨1,lt⟩,Nat.coprime_one_left _⟩,by
        rw [pow_one,h.eq,mul_assoc,mul_inv_cancel,mul_one]⟩
  rw [eq,conjExercise20SingleCentralizer c swap.isCycle,order]
  exact ⟨rfl,rfl⟩

end ConjugacyExercise20

end

section

section ConjugacyExercise20Relabel

open Equiv Equiv.Perm
open scoped BigOperators Nat

private theorem conjExercise20CoordinatePower {X : Type*} {k : ℕ}
    (c : Perm X) (labels : ZMod k ↪ X) (step : ∀ x, c (labels x)=labels (x+1))
    (j : ℕ) (x : ZMod k) : (c^j) (labels x)=labels (x+j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih,step,Nat.cast_succ,add_assoc]

/-- The relation gc = c^a g gives the affine formula by following a cycle from phase zero. -/
theorem conjugacyExercise20AffineOnSupport {X : Type*} (k : ℕ) (large : 2≤k)
    (labels : ZMod k ↪ X) (c g : Perm X)
    (step : ∀ x, c (labels x)=labels (x+1)) (outside : ∀ x∉Set.range labels, c x=x)
    (a : ℕ) (conjugates : g*c*g⁻¹=c^a) :
    ∃ b : ZMod k, ∀ x, g (labels x)=labels ((a : ZMod k)*x+b) := by
  let : NeZero k := ⟨by omega⟩
  have inter : g*c=c^a*g := mul_inv_eq_iff_eq_mul.mp conjugates
  have moves : c (g (labels 0)) ≠ g (labels 0) := by
    intro fix
    have e := congrArg (fun q : Perm X => q (labels 0)) inter
    rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,Perm.pow_apply_eq_self_of_apply_eq_self fix,step,
      zero_add] at e
    have one : (1 : ZMod k)=0 := labels.injective (g.injective e)
    have dvd : k∣1 := (ZMod.natCast_eq_zero_iff 1 k).mp (by simpa only [Nat.cast_one] using one)
    exact (by omega : ¬k≤1) (Nat.le_of_dvd Nat.zero_lt_one dvd)
  have region : g (labels 0) ∈ Set.range labels := by
    by_contra out
    exact moves (outside _ out)
  obtain ⟨b,hb⟩ := region
  refine ⟨b,fun x => ?_⟩
  have advance (j : ℕ) : g (labels (j : ZMod k))=labels ((a : ZMod k)*j+b) := by
    induction j with
    | zero => simpa using hb.symm
    | succ j ih =>
      have e := congrArg (fun q : Perm X => q (labels (j : ZMod k))) inter
      rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,step,ih,
        conjExercise20CoordinatePower c labels step] at e
      rw [Nat.cast_succ,e]
      congr 1
      ring
  simpa only [ZMod.natCast_zmod_val] using advance x.val

/-- All affine maps with a unit slope on the support and arbitrary permutation of the
other points produce the corresponding generator image. -/
theorem conjugacyExercise20AffineConverse {X : Type*} {k : ℕ}
    (labels : ZMod k ↪ X) (c g : Perm X)
    (step : ∀ x, c (labels x)=labels (x+1)) (outside : ∀ x∉Set.range labels, c x=x)
    (a : ℕ) (coprime : a.Coprime k) (b : ZMod k)
    (affine : ∀ x, g (labels x)=labels ((a : ZMod k)*x+b)) :
    g*c*g⁻¹=c^a := by
  let u := ZMod.unitOfCoprime a coprime
  apply mul_inv_eq_iff_eq_mul.mpr
  apply Equiv.ext
  intro x
  rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
  by_cases hx : x∈Set.range labels
  · obtain ⟨i,rfl⟩ := hx
    rw [step,affine,affine,conjExercise20CoordinatePower c labels step]
    congr 1
    ring
  · have out : g x∉Set.range labels := by
      rintro ⟨y,hy⟩
      let i : ZMod k := (↑(u⁻¹) : ZMod k)*(y-b)
      have e : (a : ZMod k)*i+b=y := by
        change (a : ZMod k)*(↑(u⁻¹)*(y-b))+b=y
        rw [← ZMod.coe_unitOfCoprime a coprime,← mul_assoc,u.mul_inv,one_mul,sub_add_cancel]
      have h := g.injective ((affine i).trans ((congrArg labels e).trans hy))
      exact hx ⟨i,h⟩
    rw [outside _ hx,Perm.pow_apply_eq_self_of_apply_eq_self (outside _ out)]

theorem conjugacyExercise20AffineNormalizer {X : Type*} [Fintype X] (k : ℕ) (large : 2≤k)
    (labels : ZMod k ↪ X) (c g : Perm X) (order : orderOf c=k)
    (step : ∀ x, c (labels x)=labels (x+1)) (outside : ∀ x∉Set.range labels, c x=x) :
    g ∈ Subgroup.normalizer (Subgroup.zpowers c : Set (Perm X)) ↔
      ∃ a : ℕ, a<k ∧ a.Coprime k ∧ ∃ b : ZMod k,
        ∀ x, g (labels x)=labels ((a : ZMod k)*x+b) := by
  rw [conjugacyExercise20NormalizerCriterion]
  constructor
  · rintro ⟨j,h⟩
    exact ⟨j.val.val,order ▸ j.val.isLt,order ▸ j.property,
      conjugacyExercise20AffineOnSupport k large labels c g step outside j.val.val h⟩
  · rintro ⟨a,lt,co,b,affine⟩
    refine ⟨⟨⟨a,order.symm ▸ lt⟩,order.symm ▸ co⟩,?_⟩
    exact conjugacyExercise20AffineConverse labels c g step outside a co b affine

end ConjugacyExercise20Relabel

end

section

section ConjugacyExercise20Counts

open Equiv Equiv.Perm
open scoped BigOperators Nat

theorem conjugacyExercise20SingleCycleNormalizer {X : Type*} [Fintype X] [DecidableEq X]
    (c : Perm X) (cyclic : c.IsCycle) :
    Nat.card (Subgroup.normalizer (Subgroup.zpowers c : Set (Perm X))) =
      (orderOf c).totient * orderOf c * (Fintype.card X-orderOf c)! := by
  apply conjugacyExercise20CountCycle c cyclic
  intro j
  have cop : Int.gcd (orderOf c) (j.val.val : ℤ)=1 := by
    rw [Int.gcd_natCast_natCast,Nat.gcd_comm]
    exact j.property
  simpa only [zpow_natCast] using conjugacyCoprimePowers c _ cop

private def conjExercise20Conjugates {G : Type*} [Group G] (H : Subgroup G) : Set (Subgroup G) :=
  Set.range fun g : G => H.map (MulAut.conj g).toMonoidHom

private theorem conjExercise20Compose {G : Type*} [Group G] (H : Subgroup G) (a b : G) :
    (H.map (MulAut.conj b).toMonoidHom).map (MulAut.conj a).toMonoidHom=H.map (MulAut.conj (a*b)).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  apply MonoidHom.ext
  intro x
  simp [MulAut.conj_apply,mul_assoc]

/-- Subgroup conjugates are indexed by left cosets of the normalizer. -/
private noncomputable def conjExercise20ConjugacyIndex {G : Type*} [Group G] (H : Subgroup G) :
    (G ⧸ Subgroup.normalizer (H : Set G)) ≃ conjExercise20Conjugates H := by
  let f (g : G) : conjExercise20Conjugates H := ⟨H.map (MulAut.conj g).toMonoidHom,⟨g,rfl⟩⟩
  have identified (a b : G) : f a=f b ↔ a⁻¹*b ∈ Subgroup.normalizer (H : Set G) := by
    have right : (H.map (MulAut.conj a).toMonoidHom).map (MulAut.conj a⁻¹).toMonoidHom=H := by
      rw [conjExercise20Compose,inv_mul_cancel]
      have one : (MulAut.conj (1:G)).toMonoidHom=MonoidHom.id G := by
        apply MonoidHom.ext
        intro x
        simp
      rw [one,Subgroup.map_id]
    rw [Subgroup.mem_normalizer_iff_map_conj_eq]
    constructor
    · intro h
      have e := congrArg (fun S : Subgroup G => S.map (MulAut.conj a⁻¹).toMonoidHom)
        (congrArg Subtype.val h)
      rw [right,conjExercise20Compose] at e
      exact e.symm
    · intro h
      apply Subtype.ext
      have e := congrArg (fun S : Subgroup G => S.map (MulAut.conj a).toMonoidHom) h
      change (H.map (MulAut.conj (a⁻¹*b)).toMonoidHom).map (MulAut.conj a).toMonoidHom =
        H.map (MulAut.conj a).toMonoidHom at e
      rw [conjExercise20Compose,← mul_assoc,mul_inv_cancel,one_mul] at e
      exact e.symm
  let g : G ⧸ Subgroup.normalizer (H : Set G) → conjExercise20Conjugates H :=
    Quotient.lift f fun a b eq => (identified a b).mpr (QuotientGroup.leftRel_apply.mp eq)
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · intro a b same
    induction a using Quotient.inductionOn' with
    | _ a =>
      induction b using Quotient.inductionOn' with
      | _ b =>
        exact QuotientGroup.eq.mpr ((identified a b).mp same)
  · rintro ⟨_,⟨g,rfl⟩⟩
    exact ⟨(g : G ⧸ Subgroup.normalizer (H : Set G)),rfl⟩

private def conjExercise20Seven : Perm (Fin 7) := [0,1,2,3,4].formPerm

theorem conjugacyExercise20SevenPointCount :
    Nat.card (Subgroup.normalizer (Subgroup.zpowers conjExercise20Seven : Set (Perm (Fin 7)))) = 40 ∧
      Nat.card (conjExercise20Conjugates (Subgroup.zpowers conjExercise20Seven)) = 126 := by
  have cyclic : conjExercise20Seven.IsCycle := card_cycleType_eq_one.mp (by decide)
  have length : orderOf conjExercise20Seven = 5 := cyclic.orderOf.trans (by decide)
  have count := conjugacyExercise20SingleCycleNormalizer _ cyclic
  rw [length,Fintype.card_fin] at count
  have forty : Nat.card (Subgroup.normalizer (Subgroup.zpowers conjExercise20Seven : Set (Perm (Fin 7)))) = 40 :=
    count.trans (by decide)
  refine ⟨forty,?_⟩
  rw [← Nat.card_congr (conjExercise20ConjugacyIndex _)]
  change (Subgroup.normalizer (Subgroup.zpowers conjExercise20Seven : Set (Perm (Fin 7)))).index=_
  rw [Subgroup.index_eq_card_div,forty,Nat.card_perm,Nat.card_fin]
  decide

theorem conjugacyExercise20FourAndFiveFullCycleChecks :
    Nat.card (Subgroup.normalizer
      (Subgroup.zpowers ([0,1,2,3].formPerm : Perm (Fin 4)) : Set (Perm (Fin 4)))) = 8 ∧
    Nat.card (Subgroup.normalizer
      (Subgroup.zpowers ([0,1,2,3,4].formPerm : Perm (Fin 5)) : Set (Perm (Fin 5)))) = 20 := by
  let c : Perm (Fin 4) := [0,1,2,3].formPerm
  let d : Perm (Fin 5) := [0,1,2,3,4].formPerm
  have hc : c.IsCycle := card_cycleType_eq_one.mp (by decide)
  have hd : d.IsCycle := card_cycleType_eq_one.mp (by decide)
  have c4 : orderOf c=4 := hc.orderOf.trans (by decide)
  have d5 : orderOf d=5 := hd.orderOf.trans (by decide)
  change Nat.card (Subgroup.normalizer (Subgroup.zpowers c : Set (Perm (Fin 4))))=8 ∧
    Nat.card (Subgroup.normalizer (Subgroup.zpowers d : Set (Perm (Fin 5))))=20
  rw [conjugacyExercise20SingleCycleNormalizer c hc,conjugacyExercise20SingleCycleNormalizer d hd,
    c4,d5,Fintype.card_fin,Fintype.card_fin]
  decide

end ConjugacyExercise20Counts

end

section

section ConjugacyExercise20DoubleCount

open Equiv Equiv.Perm
open Arche.Lessons.Permutations.OrderAndCycleType
open scoped BigOperators Nat

/-- Count by sending each permutation of the given type to the cyclic subgroup it generates. -/
theorem conjugacyExercise20CountByGenerators {X : Type*} [Fintype X] [DecidableEq X] (c : Perm X) :
    Nat.card {p : Perm X // p.cycleType=c.cycleType} =
      Nat.card (conjExercise20Conjugates (Subgroup.zpowers c)) * (orderOf c).totient := by
  classical
  let T := {p : Perm X // p.cycleType=c.cycleType}
  let C := conjExercise20Conjugates (Subgroup.zpowers c)
  let f (p : T) : C := ⟨Subgroup.zpowers p.val,by
    obtain ⟨g,hg⟩ := (conjugacyExercise19CyclicSubgroups c p.val).mpr p.property.symm
    exact ⟨g,hg⟩⟩
  have surj : Function.Surjective f := by
    rintro ⟨_,⟨g,rfl⟩⟩
    refine ⟨⟨g*c*g⁻¹,cycleType_conj⟩,Subtype.ext ?_⟩
    exact (conjugacyExercise19MapPowers g c).symm
  have fibre (z : C) : Nat.card {p : T // f p=z}=(orderOf c).totient := by
    obtain ⟨p,rfl⟩ := surj z
    let h (j : ConjExercise20Exponents p.val) :
        {q : T // f q=f p} := ⟨⟨p.val^j.val.val,by
      have eq := conjugacyCoprimePowersSameType p.val (j.val.val : ℤ)
        (by rw [Int.gcd_natCast_natCast,Nat.gcd_comm]; exact j.property)
      rw [zpow_natCast] at eq
      exact eq.trans p.property⟩,Subtype.ext
        ((conjugacyExercise19Generators p.val (p.val^j.val.val)).mpr ⟨j.val,j.property,rfl⟩)⟩
    let eqv := Equiv.ofBijective h ⟨by
      intro i j eq
      have same := congrArg (fun q : {q : T // f q=f p} => q.val.val) eq
      exact Subtype.ext (Fin.ext (pow_injOn_Iio_orderOf i.val.isLt j.val.isLt same)),
      by
        intro q
        obtain ⟨j,hj,hq⟩ := (conjugacyExercise19Generators p.val q.val.val).mp
          (congrArg (fun z : C => z.val) q.property)
        exact ⟨⟨j,hj⟩,Subtype.ext (Subtype.ext hq)⟩⟩
    have order : orderOf p.val=orderOf c := by rw [← lcm_cycleType, p.property, lcm_cycleType]
    rw [← Nat.card_congr eqv,conjExercise20ExponentCount,order]
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma]
  simp only [fibre,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,← Nat.card_eq_fintype_card]
  rfl

theorem conjugacyExercise20SevenPointByGenerators :
    Nat.card (conjExercise20Conjugates (Subgroup.zpowers conjExercise20Seven)) = 126 := by
  let c := conjExercise20Seven
  let m : Fin 7 → ℕ := ![2,0,0,0,1,0,0]
  have type : c.cycleType=orderCycleTemplateExpectedType m := by decide
  have h := orderCycleCountByTemplate m (by decide)
  rw [← type] at h
  have count : Nat.card {p : Perm (Fin 7) // p.cycleType=c.cycleType} = (7:ℕ).choose 5 * 4 ! :=
    h.trans (by decide)
  have size := conjugacyExercise20CountByGenerators c
  have cyclic : c.IsCycle := card_cycleType_eq_one.mp (by decide)
  have five : orderOf c=5 := cyclic.orderOf.trans (by decide)
  rw [count,five,show (5:ℕ).totient=4 by decide] at size
  change Nat.card (conjExercise20Conjugates (Subgroup.zpowers c)) = 126
  rw [show (7:ℕ).choose 5 * 4 ! = 504 by decide] at size
  omega

end ConjugacyExercise20DoubleCount

end

section

section ConjugacyExercise21

open Equiv Equiv.Perm
open Arche.Lessons.Permutations.Cycles
open Arche.Lessons.Permutations.OrderAndCycleType

private theorem conjExercise21OrderTwo {G : Type*} [Group G] {s : G}
    (square : s^2=1) (nonidentity : s≠1) : orderOf s=2 := by
  exact ((Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one square)).resolve_left
    (fun h => nonidentity (orderOf_eq_one_iff.mp h))

private theorem conjExercise21OrderTwoList {X : Type*} (L : List (Perm X)) (nonempty : L≠[])
    (dj : L.Pairwise Perm.Disjoint) (orders : ∀ c ∈ L, orderOf c=2) : orderOf L.prod=2 := by
  have sq : L.prod^2=1 := by
    have h := (orderCycleTypePoweredProductOneIffFactors L dj 2).mpr
      (fun c hc => by rw [zpow_ofNat,← orders c hc,pow_orderOf_eq_one])
    rwa [zpow_ofNat] at h
  apply conjExercise21OrderTwo sq
  intro one
  obtain ⟨c,cs,rfl⟩ := List.exists_cons_of_ne_nil nonempty
  have h := (orderCycleTypeProductOneIffFactors _ dj).mp one c List.mem_cons_self
  have order := orders c List.mem_cons_self
  rw [h,orderOf_one] at order
  contradiction

/-- At least two unused points supply an extra transposition in the exceptional single-swap case. -/
private theorem conjExercise21ExtraSwap {X : Type*} [Fintype X] [DecidableEq X]
    (large : 4≤Fintype.card X) (c : Perm X) (sw : c.IsSwap) :
    ∃ a b : Perm X, orderOf a=2 ∧ orderOf b=2 ∧ a*b=c := by
  classical
  have count : Fintype.card ↥c.supportFinsetᶜ = Fintype.card X-2 := by
    rw [Fintype.card_coe,Finset.card_compl,card_supportFinset_eq_two.mpr sw]
  obtain ⟨x,y,different⟩ := Fintype.one_lt_card_iff.mp (by omega : 1<Fintype.card ↥c.supportFinsetᶜ)
  let d := Equiv.swap x.val y.val
  have xy : x.val≠y.val := fun h => different (Subtype.ext h)
  have swd : d.IsSwap := ⟨x.val,y.val,xy,rfl⟩
  have dj : c.Disjoint d := by
    intro z
    by_cases zx : z=x.val
    · left
      subst z
      exact notMem_supportFinset_iff.mp (Finset.mem_compl.mp x.property)
    · by_cases zy : z=y.val
      · left
        subst z
        exact notMem_supportFinset_iff.mp (Finset.mem_compl.mp y.property)
      · exact Or.inr (Equiv.swap_apply_of_ne_of_ne zx zy)
  refine ⟨c*d,d,?_ ,swd.orderOf,?_⟩
  · rw [dj.orderOf,sw.orderOf,swd.orderOf,Nat.lcm_self]
  · change c*Equiv.swap x.val y.val*Equiv.swap x.val y.val=c
    rw [mul_assoc,swap_mul_self,mul_one]

theorem conjugacyExercise21TwoInvolutions {X : Type*} [Fintype X] [DecidableEq X]
    (large : 4≤Fintype.card X) (σ : Perm X) :
    ∃ a b : Perm X, orderOf a=2 ∧ orderOf b=2 ∧ a*b=σ := by
  classical
  by_cases long : ∃ k∈σ.cycleType, 3≤k
  · obtain ⟨s,t,ss,tt,e,nonid⟩ := conjugacyExercise18Reflections σ
    obtain ⟨k,hk,h⟩ := long
    exact ⟨t,s,conjExercise21OrderTwo tt (nonid k hk h).2,
      conjExercise21OrderTwo ss (nonid k hk h).1,e⟩
  · let : Fact (Nat.Prime 2) := ⟨by decide⟩
    have sq : σ^2=1 := pow_prime_eq_one_iff.mpr (fun k hk => by
      have lower := two_le_of_mem_cycleType hk
      have upper : ¬3≤k := fun h => long ⟨k,hk,h⟩
      omega)
    obtain ⟨L,-,prod,cycles,dj⟩ := cyclesDecompositionFromOrbitFactors σ
    have powers : ∀ c ∈ L, c^2=1 := by
      have h := (orderCycleTypePoweredProductOneIffFactors L dj 2).mp (by rwa [zpow_ofNat,prod])
      simpa only [zpow_ofNat] using h
    have orders (c : Perm X) (hc : c ∈ L) : orderOf c=2 :=
      conjExercise21OrderTwo (powers c hc) (cycles c hc).ne_one
    cases L with
    | nil =>
      obtain ⟨x,y,hxy⟩ := Fintype.one_lt_card_iff.mp (by omega : 1<Fintype.card X)
      let s := Equiv.swap x y
      have order : orderOf s=2 := (show s.IsSwap from ⟨x,y,hxy,rfl⟩).orderOf
      exact ⟨s,s,order,order,(swap_mul_self x y).trans prod⟩
    | cons c tail =>
      have co := orders c List.mem_cons_self
      cases tail with
      | nil =>
        have sw : c.IsSwap := card_supportFinset_eq_two.mp ((cycles c List.mem_cons_self).orderOf.symm.trans co)
        have eq : c=σ := by simpa using prod
        exact eq ▸ conjExercise21ExtraSwap large c sw
      | cons d more =>
        let tail := d::more
        have tailDJ := (List.pairwise_cons.mp dj).2
        have tailOrder := conjExercise21OrderTwoList tail (List.cons_ne_nil _ _) tailDJ
          (fun g hg => orders g (List.mem_cons_of_mem _ hg))
        exact ⟨c,tail.prod,co,tailOrder,prod⟩

/-- Two distinct transpositions meeting in a single point follow the written three-step cycle. -/
theorem conjugacyExercise21OverlappingSwapProduct {X : Type*} [DecidableEq X]
    (a b c : X) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    let p := Equiv.swap a b*Equiv.swap a c
    p a=c ∧ p c=b ∧ p b=a := by
  dsimp only
  constructor
  · rw [Equiv.Perm.mul_apply,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne ac.symm bc.symm]
  · constructor
    · rw [Equiv.Perm.mul_apply,Equiv.swap_apply_right,Equiv.swap_apply_left]
    · rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne ab.symm bc,Equiv.swap_apply_right]

private theorem conjExercise21S3Catalogue (p : Perm (Fin 3)) :
    p^2=1 ∧ p≠1 ↔ p ∈ [Equiv.swap 0 1,Equiv.swap 0 2,Equiv.swap 1 2] := by
  revert p
  decide

theorem conjugacyExercise21ThreePointFailure :
    ¬ ∃ a b : Perm (Fin 3), orderOf a=2 ∧ orderOf b=2 ∧ a*b=Equiv.swap 0 1 := by
  have table : ∀ a b : Perm (Fin 3),
      a ∈ [Equiv.swap 0 1,Equiv.swap 0 2,Equiv.swap 1 2] →
      b ∈ [Equiv.swap 0 1,Equiv.swap 0 2,Equiv.swap 1 2] →
      a*b≠Equiv.swap 0 1 := by decide
  rintro ⟨a,b,ha,hb,h⟩
  have sq (c : Perm (Fin 3)) (hc : orderOf c=2) : c^2=1 ∧ c≠1 := by
    constructor
    · rw [← hc,pow_orderOf_eq_one]
    · intro one
      rw [one,orderOf_one] at hc
      contradiction
  exact table a b ((conjExercise21S3Catalogue a).mp (sq a ha))
    ((conjExercise21S3Catalogue b).mp (sq b hb)) h

theorem conjugacyExercise21CommutingFailure {G : Type*} [Group G] (c : G) (order : orderOf c=3) :
    ¬ ∃ a b : G, orderOf a=2 ∧ orderOf b=2 ∧ Commute a b ∧ a*b=c := by
  rintro ⟨a,b,ha,hb,h,rfl⟩
  have sa : a^2=1 := ha ▸ pow_orderOf_eq_one a
  have sb : b^2=1 := hb ▸ pow_orderOf_eq_one b
  have sq : (a*b)^2=1 := by rw [h.mul_pow,sa,sb,one_mul]
  have dvd := orderOf_dvd_of_pow_eq_one sq
  rw [order] at dvd
  exact (by decide : ¬3∣2) dvd

theorem conjugacyExercise21CommutingThreeCycleWitness {X : Type*}
    [Fintype X] [DecidableEq X] (a b c : X) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    ¬ ∃ s t : Perm X, orderOf s=2 ∧ orderOf t=2 ∧ Commute s t ∧ s*t=[a,b,c].formPerm := by
  have nodup : [a,b,c].Nodup := by simp [ab,ac,bc]
  have cyclic : [a,b,c].formPerm.IsCycle := List.isCycle_formPerm nodup (by simp)
  apply conjugacyExercise21CommutingFailure
  rw [cyclic.orderOf,List.supportFinset_formPerm_of_nodup [a,b,c] nodup (by simp),List.toFinset_card_of_nodup nodup]
  rfl

end ConjugacyExercise21

end

section

open Equiv Equiv.Perm
open Arche.Lessons.Permutations.OrderAndCycleType
open scoped BigOperators Nat

section ConjugacyExercise22

private def conjExercise22A : Perm (Fin 8) :=
  [0,5].formPerm * [1,3].formPerm * [4,7].formPerm

private def conjExercise22B : Perm (Fin 8) :=
  [0,4,7,2].formPerm * [1,5,3,6].formPerm

private def conjExercise22C : Perm (Fin 9) :=
  [0,4,8,1].formPerm * [2,6,3].formPerm * [5,7].formPerm

theorem conjugacyExercise22OneLineReadings :
    (∀ i, conjExercise22A i = (![5,3,2,1,7,0,6,4] : Fin 8 → Fin 8) i) ∧
    (∀ i, conjExercise22B i = (![4,5,0,6,7,3,1,2] : Fin 8 → Fin 8) i) := by
  decide

private def conjExercise22SpecA : Fin 8 → ℕ := ![2,3,0,0,0,0,0,0]
private def conjExercise22SpecB : Fin 8 → ℕ := ![0,0,0,2,0,0,0,0]
private def conjExercise22SpecC : Fin 9 → ℕ := ![0,1,1,1,0,0,0,0,0]

private theorem conjExercise22Count {n : ℕ} (p : Perm (Fin n)) (m : Fin n → ℕ)
    (weight : ∑ i, (i.val+1)*m i=n)
    (type : p.cycleType=orderCycleTemplateExpectedType m) :
    Nat.card {q : Perm (Fin n) // IsConj p q} =
      n ! / (∏ i, (i.val+1)^(m i)*(m i)!) := by
  let e : {q : Perm (Fin n) // IsConj p q} ≃
      {q : Perm (Fin n) // q.cycleType=orderCycleTemplateExpectedType m} :=
    Equiv.subtypeEquivProp (by
      funext q
      exact propext ((conjugacyIffSameCycleType p q).trans ⟨fun h => h.symm.trans type,fun h => type.trans h.symm⟩))
  exact (Nat.card_congr e).trans (orderCycleCountByTemplate m weight)

theorem conjugacyExercise22ClassSizes :
    Nat.card {q : Perm (Fin 8) // IsConj conjExercise22A q} = 420 ∧
    Nat.card {q : Perm (Fin 8) // IsConj conjExercise22B q} = 1260 ∧
    Nat.card {q : Perm (Fin 9) // IsConj conjExercise22C q} = 15120 := by
  rw [conjExercise22Count _ conjExercise22SpecA (by decide) (by decide),
    conjExercise22Count _ conjExercise22SpecB (by decide) (by decide),
    conjExercise22Count _ conjExercise22SpecC (by decide) (by decide)]
  decide

end ConjugacyExercise22

end

end Arche.Lessons.Permutations.Conjugacy
