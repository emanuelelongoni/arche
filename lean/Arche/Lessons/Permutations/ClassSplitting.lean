import Mathlib
import Arche.Lessons.Cosets.ClassSize
import Arche.Lessons.Permutations.Conjugacy

set_option autoImplicit false

namespace Arche.Lessons.Permutations.ClassSplitting

open Equiv Equiv.Perm
local notation "S" n:max => Perm (Fin n)
local notation "A" n:max => alternatingGroup (Fin n)
variable {n : ℕ}

/-- grp.permutations.conjugate-by-even-or-odd, even conjugator. -/
def EvenlyConj (x y : S n) := ∃ g : S n, sign g = 1 ∧ y = g * x * g⁻¹

/-- grp.permutations.conjugate-by-even-or-odd, odd conjugator. -/
def OddlyConj (x y : S n) := ∃ g : S n, sign g = -1 ∧ y = g * x * g⁻¹

/-- grp.permutations.conjugate-by-even-or-odd, ambient class. -/
def snClass (x : S n) : Set (S n) := {y | ∃ g : S n, y = g * x * g⁻¹}

/-- grp.permutations.conjugate-by-even-or-odd, odd centraliser element. -/
def CommutesWithOdd (x : S n) := ∃ t : S n, sign t = -1 ∧ t * x = x * t

/-- grp.permutations.conjugate-by-even-or-odd, inclusion of the internal class. -/
def anClass (x : A n) : Set (S n) :=
  Subtype.val '' Set.range (fun g : A n => g * x * g⁻¹)

/-- grp.permutations.conjugators-of-one-parity, part 1, identity, inverse and product. -/
lemma evenEquiv : Equivalence (@EvenlyConj n) := by
  constructor
  · intro x
    exact ⟨1, map_one sign, by rw [one_mul, inv_one, mul_one]⟩
  · rintro x y ⟨g, hg, rfl⟩
    exact ⟨g⁻¹, by rw [map_inv, hg, inv_one], by group⟩
  · rintro x y z ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    exact ⟨h*g, by rw [map_mul, hh, hg, one_mul], by group⟩

/-- grp.permutations.conjugators-of-one-parity, part 1, identify the classes. -/
lemma an_eq (x : A n) : anClass x = {y | EvenlyConj x.val y} := by
  ext y
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨g.val, mem_alternatingGroup.mp g.property, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    let a : A n := ⟨g, mem_alternatingGroup.mpr hg⟩
    exact ⟨_, ⟨a, rfl⟩, rfl⟩

/-- grp.permutations.conjugators-of-one-parity, part 2, composite and sign. -/
lemma composite (x y z g h : S n) (u : y = g*x*g⁻¹) (v : z = h*y*h⁻¹) :
    z = (h*g)*x*(h*g)⁻¹ ∧ sign (h*g) = sign h * sign g := by
  exact ⟨by rw [v, u, mul_inv_rev]; group, map_mul sign h g⟩

/-- grp.permutations.conjugators-of-one-parity, part 2, parity table and reversal. -/
lemma products (x y z : S n) :
    (EvenlyConj x y → EvenlyConj y z → EvenlyConj x z) ∧
    (OddlyConj x y → OddlyConj y z → EvenlyConj x z) ∧
    (OddlyConj x y → EvenlyConj y z → OddlyConj x z) ∧
    (EvenlyConj x y → OddlyConj y z → OddlyConj x z) ∧
    (OddlyConj x y → OddlyConj y x) := by
  refine ⟨evenEquiv.trans, ?_, ?_, ?_, ?_⟩
  · rintro ⟨g, hg, u⟩ ⟨h, hh, v⟩
    obtain ⟨e, s⟩ := composite x y z g h u v
    exact ⟨h*g, by rw [s, hh, hg, neg_one_mul, neg_neg], e⟩
  · rintro ⟨g, hg, u⟩ ⟨h, hh, v⟩
    exact ⟨h*g, by rw [map_mul, hh, hg, one_mul], (composite x y z g h u v).1⟩
  · rintro ⟨g, hg, u⟩ ⟨h, hh, v⟩
    exact ⟨h*g, by rw [map_mul, hh, hg, mul_one], (composite x y z g h u v).1⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g⁻¹, by rw [map_inv, hg, inv_neg_one], by group⟩

/-- grp.permutations.conjugators-of-one-parity, part 3, the coset and its signs. -/
lemma cosetSigns (x y σ : S n) (w : y = σ*x*σ⁻¹) :
    (CommutesWithOdd x → EvenlyConj x y ∧ OddlyConj x y) ∧
    (¬ CommutesWithOdd x → ∀ g : S n, y = g*x*g⁻¹ → sign g = sign σ) := by
  have coset := fun g => Conjugacy.conjugacyAllConjugatorsCoset x y σ g w.symm
  constructor
  · rintro ⟨c, hc, comm⟩
    have same := ((coset (σ*c)).mpr
      ⟨⟨c, Subgroup.mem_centralizer_singleton_iff.mpr comm⟩, rfl⟩).symm
    have flip : sign (σ*c) = -sign σ := by rw [map_mul, hc, mul_neg_one]
    rcases Int.units_eq_one_or (sign σ) with h | h
    · exact ⟨⟨σ, h, w⟩, ⟨σ*c, by rw [flip, h], same⟩⟩
    · exact ⟨⟨σ*c, by rw [flip, h, neg_neg], same⟩, ⟨σ, h, w⟩⟩
  · intro no g hg
    obtain ⟨c, rfl⟩ := (coset g).mp hg.symm
    have even := (Int.units_eq_one_or (sign c.val)).resolve_right fun h =>
      no ⟨_, h, Subgroup.mem_centralizer_singleton_iff.mp c.property⟩
    rw [map_mul, even, mul_one]

/-- grp.permutations.conjugators-of-one-parity, part 4, the identity coset. -/
lemma oddSelf (x : S n) : OddlyConj x x ↔ CommutesWithOdd x := by
  have w : x = (1 : S n)*x*1⁻¹ := by rw [one_mul, inv_one, mul_one]
  constructor
  · rintro ⟨g, hg, e⟩
    obtain ⟨c, hc⟩ := (Conjugacy.conjugacyAllConjugatorsCoset x x 1 g w.symm).mp e.symm
    rw [one_mul] at hc
    exact ⟨c.val, hc ▸ hg, Subgroup.mem_centralizer_singleton_iff.mp c.property⟩
  · exact fun h => ((cosetSigns x x 1 w).1 h).2

/- Points 0,1,2 stand for 1,2,3 in the atom. -/
/-- grp.permutations.conjugators-of-one-parity, part 4, (1 2 3). -/
def cycle : S 3 := swap 0 1 * swap 1 2

/-- grp.permutations.conjugators-of-one-parity, part 4, relabelling and failures. -/
def ExampleThree : Prop :=
  let t : S 3 := swap 1 2
  sign t = -1 ∧ cycle⁻¹ = t*cycle*t⁻¹ ∧ cycle = t*cycle⁻¹*t⁻¹ ∧
  OddlyConj cycle cycle⁻¹ ∧ OddlyConj cycle⁻¹ cycle ∧ ¬ OddlyConj cycle cycle ∧
  (¬ ∀ x : S 3, OddlyConj x x) ∧
  ¬ ∀ x y z : S 3, OddlyConj x y → OddlyConj y z → OddlyConj x z

/-- grp.permutations.conjugators-of-one-parity, part 4, opposite signs differ. -/
lemma signsDiffer : (1 : ℤˣ) ≠ -1 := by
  intro h
  have e : (1 : ℤ) = -1 := congrArg Units.val h
  omega

/-- grp.permutations.conjugators-of-one-parity, part 4, (1 2 3) as a word without repetition. -/
lemma cycleWord : ([0, 1, 2] : List (Fin 3)).Nodup ∧ ([0, 1, 2] : List (Fin 3)).formPerm = cycle := by
  refine ⟨by norm_num [List.nodup_cons], ?_⟩
  change swap (0 : Fin 3) 1 * (swap 1 2 * 1) = _
  rw [mul_one, cycle]

/-- grp.permutations.conjugators-of-one-parity, part 4, the centraliser of (1 2 3) is
the group of its powers, which are 1, (1 2 3) and its inverse. -/
lemma cycleCentraliser :
    Subgroup.centralizer {cycle} = Subgroup.zpowers cycle ∧
    ∀ k : ℤ, cycle ^ k = 1 ∨ cycle ^ k = cycle ∨ cycle ^ k = cycle⁻¹ := by
  obtain ⟨nd, word⟩ := cycleWord
  have cyclic : cycle.IsCycle := by
    rw [← word]
    exact List.isCycle_formPerm nd (by simp only [List.length_cons, List.length_nil]; omega)
  have size : cycle.supportFinset.card = 3 := by
    rw [← word, List.supportFinset_formPerm_of_nodup _ nd (by
        intro a e
        have len := congrArg List.length e
        change 3 = 1 at len
        omega),
      List.toFinset_card_of_nodup nd]
    rfl
  have powers := Conjugacy.conjLongCycleCentralizerByFollowing cycle cyclic
    (by rw [size, Fintype.card_fin]; omega)
  have ord : orderOf cycle = 3 := cyclic.orderOf.trans size
  have cube : cycle ^ 3 = 1 := by simpa only [ord] using pow_orderOf_eq_one cycle
  refine ⟨powers, fun k => ?_⟩
  rw [← zpow_mod_orderOf, ord]
  have cases : k % (↑(3 : ℕ) : ℤ) = 0 ∨ k % (↑(3 : ℕ) : ℤ) = 1 ∨
      k % (↑(3 : ℕ) : ℤ) = 2 := by omega
  rcases cases with h | h | h
  · exact Or.inl (by rw [h, zpow_zero])
  · exact Or.inr (Or.inl (by rw [h, zpow_one]))
  · right; right
    rw [h, zpow_ofNat, ← mul_eq_one_iff_eq_inv, ← pow_succ]
    exact cube

/-- grp.permutations.conjugators-of-one-parity, part 4, relabel, then use the centraliser in S₃. -/
lemma exampleThree : ExampleThree := by
  let t : S 3 := swap 1 2
  have ht : sign t = -1 := sign_swap (by omega)
  obtain ⟨nd, word⟩ := cycleWord
  have out : cycle⁻¹ = t*cycle*t⁻¹ := by
    have relabel := Conjugacy.conjugacyRelabelWordByFollowingEntries t _ nd
    rw [word, show ([0, 1, 2] : List (Fin 3)).map t = [0, 2, 1] from rfl] at relabel
    exact Eq.trans (by decide : cycle⁻¹ = ([0, 2, 1] : List (Fin 3)).formPerm) relabel.symm
  have back : cycle = t*cycle⁻¹*t⁻¹ := by
    rw [out, show t⁻¹ = t from swap_inv 1 2, ← mul_assoc, ← mul_assoc,
      show t*t = 1 from swap_mul_self 1 2, one_mul, mul_assoc, swap_mul_self, mul_one]
  have ev : sign cycle = 1 := by
    rw [cycle, map_mul, sign_swap (by omega), sign_swap (by omega), neg_one_mul, neg_neg]
  have no : ¬ OddlyConj cycle cycle := by
    rw [oddSelf]
    rintro ⟨g, hg, comm⟩
    have mem := Subgroup.mem_centralizer_singleton_iff.mpr comm
    rw [cycleCentraliser.1] at mem
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp mem
    have even : sign (cycle ^ k) = 1 := by rw [map_zpow, ev, one_zpow]
    exact signsDiffer (even.symm.trans hg)
  have f : OddlyConj cycle cycle⁻¹ := ⟨t, ht, out⟩
  have b : OddlyConj cycle⁻¹ cycle := ⟨t, ht, back⟩
  exact ⟨ht, out, back, f, b, no, fun r => no (r cycle), fun tr => no (tr _ _ _ f b)⟩

/-- grp.permutations.conjugators-of-one-parity, parts 1–4.
The general clauses hold for every n. The example is in S₃. -/
theorem parities :
    Equivalence (@EvenlyConj n) ∧ (∀ x : A n, anClass x = {y | EvenlyConj x.val y}) ∧
    (∀ x y z g h : S n, y = g*x*g⁻¹ → z = h*y*h⁻¹ →
      z = (h*g)*x*(h*g)⁻¹ ∧ sign (h*g) = sign h * sign g) ∧
    (∀ x y z : S n,
      (EvenlyConj x y → EvenlyConj y z → EvenlyConj x z) ∧
      (OddlyConj x y → OddlyConj y z → EvenlyConj x z) ∧
      (OddlyConj x y → EvenlyConj y z → OddlyConj x z) ∧
      (EvenlyConj x y → OddlyConj y z → OddlyConj x z) ∧
      (OddlyConj x y → OddlyConj y x)) ∧
    (∀ x y σ : S n, y = σ*x*σ⁻¹ →
      (CommutesWithOdd x → EvenlyConj x y ∧ OddlyConj x y) ∧
      (¬ CommutesWithOdd x → ∀ g : S n, y = g*x*g⁻¹ → sign g = sign σ)) ∧
    (∀ x : S n, OddlyConj x x ↔ CommutesWithOdd x) ∧ ExampleThree :=
  ⟨evenEquiv, an_eq, composite, products, cosetSigns, oddSelf, exampleThree⟩

/-- grp.permutations.at-most-two-classes, classes of all elements in K. -/
def pieces (K : Set (S n)) := {C | ∃ x : A n, x.val ∈ K ∧ C = anClass x}

/-- grp.permutations.at-most-two-classes, class membership. -/
lemma inClass {x : A n} {y : S n} : y ∈ anClass x ↔ EvenlyConj x.val y := by
  rw [an_eq]; rfl

/-- grp.permutations.at-most-two-classes, equivalent representatives give equal classes. -/
lemma sameClass {x y : A n} (h : EvenlyConj x.val y.val) : anClass x = anClass y := by
  ext z
  rw [inClass, inClass]
  exact ⟨evenEquiv.trans (evenEquiv.symm h), evenEquiv.trans h⟩

/-- grp.permutations.at-most-two-classes, join two points of the same ambient class. -/
lemma join {x y z : S n} (u : x ∈ snClass z) (v : y ∈ snClass z) : y ∈ snClass x := by
  obtain ⟨a, rfl⟩ := u
  obtain ⟨b, rfl⟩ := v
  exact ⟨b*a⁻¹, by group⟩

/-- grp.permutations.at-most-two-classes, identity conjugator. -/
lemma selfSn (x : S n) : x ∈ snClass x := ⟨1, by group⟩

/-- grp.permutations.at-most-two-classes, compose ambient conjugators. -/
lemma closedSn {x y z : S n} (u : y ∈ snClass x) (v : z ∈ snClass y) : z ∈ snClass x := by
  obtain ⟨a, ha⟩ := u
  obtain ⟨b, hb⟩ := v
  exact ⟨b*a, (composite x y z a b ha hb).1⟩

/-- grp.permutations.at-most-two-classes, forget parity. -/
lemma forget {x : A n} {y : S n} (h : y ∈ anClass x) : y ∈ snClass x.val := by
  obtain ⟨g, _, e⟩ := inClass.mp h
  exact ⟨g, e⟩

/-- grp.permutations.at-most-two-classes, one point, then three proposed classes. -/
theorem at_most_two_classes (hn : 1 ≤ n) (z : S n) (K : Set (S n)) (hk : K = snClass z)
    (sub : K ⊆ A n) : K = ⋃₀ pieces K ∧ (pieces K).Finite ∧ (pieces K).ncard ≤ 2 := by
  subst K
  have fin := Set.toFinite (pieces (snClass z))
  have bound : (pieces (snClass z)).ncard ≤ 2 := by
    by_cases one : n = 1
    · subst n
      have unique (x : A 1) : x = 1 := Subsingleton.elim _ _
      have small : pieces (snClass z) ⊆ {anClass (1 : A 1)} := by
        rintro C ⟨x, _, rfl⟩
        exact congrArg anClass (unique x)
      exact (Set.ncard_le_ncard small).trans (by rw [Set.ncard_singleton]; omega)
    have two : 2 ≤ n := by omega
    by_contra! big
    obtain ⟨_, _, _, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, ⟨c, hc, rfl⟩, ab, ac, bc⟩ :=
      (Set.two_lt_ncard_iff fin).mp big
    obtain ⟨g, eg⟩ := join ha hb
    obtain ⟨h, eh⟩ := join hb hc
    have og := (Int.units_eq_one_or (sign g)).resolve_left fun e => ab (sameClass ⟨g, e, eg⟩)
    have oh := (Int.units_eq_one_or (sign h)).resolve_left fun e => bc (sameClass ⟨h, e, eh⟩)
    have prod := (parities.2.2.2.1 a.val b.val c.val).2.1 ⟨g, og, eg⟩ ⟨h, oh, eh⟩
    exact ac (sameClass prod)
  refine ⟨Set.Subset.antisymm ?_ ?_, fin, bound⟩
  · intro y hy
    let a : A n := ⟨y, sub hy⟩
    exact Set.mem_sUnion.mpr ⟨anClass a, ⟨a, hy, rfl⟩, inClass.mpr (evenEquiv.refl _)⟩
  · intro y hy
    obtain ⟨_, ⟨a, ha, rfl⟩, h⟩ := Set.mem_sUnion.mp hy
    exact closedSn ha (forget h)

/-- grp.permutations.conjugate-by-even-or-odd, conjugation preserves sign. -/
lemma conjSign (g x : S n) : sign (g*x*g⁻¹) = sign x := by
  rw [map_mul, map_mul, map_inv, mul_comm (sign g), mul_assoc, mul_inv_cancel, mul_one]

/-- grp.permutations.splitting-by-centraliser, K consists of even elements. -/
lemma inside (x : A n) : snClass x.val ⊆ A n := by
  rintro y ⟨g, rfl⟩
  apply mem_alternatingGroup.mpr
  rw [conjSign]
  exact mem_alternatingGroup.mp x.property

/-- grp.permutations.splitting-by-centraliser, Proof A part 3, transport t by g. -/
lemma transport (z : S n) (h : ∃ x ∈ snClass z, CommutesWithOdd x) :
    ∀ y ∈ snClass z, CommutesWithOdd y := by
  obtain ⟨x, hx, t, ht, comm⟩ := h
  intro y hy
  obtain ⟨g, rfl⟩ := join hx hy
  have odd := (conjSign g t).trans ht
  refine ⟨g*t*g⁻¹, odd, ?_⟩
  calc
    _ = g*(t*x)*g⁻¹ := by group
    _ = g*(x*t)*g⁻¹ := by rw [comm]
    _ = _ := by group

/-- grp.permutations.splitting-by-centraliser, Proof A part 1, repair σ with t. -/
lemma repair (x : A n) (h : CommutesWithOdd x.val) : snClass x.val = anClass x := by
  obtain ⟨t, ht, comm⟩ := h
  refine Set.Subset.antisymm ?_ (fun _ hy => forget hy)
  rintro y ⟨σ, rfl⟩
  apply inClass.mpr
  rcases Int.units_eq_one_or (sign σ) with e | o
  · exact ⟨σ, e, rfl⟩
  · have even : sign (σ*t) = 1 := by rw [map_mul, o, ht, neg_one_mul, neg_neg]
    refine ⟨σ*t, even, ?_⟩
    rw [mul_assoc σ t, comm, mul_inv_rev]
    group

/-- grp.permutations.splitting-by-centraliser, Proof A part 2, the second representative. -/
def moved (x : A n) (t : S n) : A n := ⟨t*x.val*t⁻¹, inside x ⟨t, rfl⟩⟩

/-- grp.permutations.splitting-by-centraliser, Proof A part 2, use σ t⁻¹. -/
lemma cover (x : A n) (t : S n) (ht : sign t = -1) :
    snClass x.val = anClass x ∪ anClass (moved x t) := by
  refine Set.Subset.antisymm ?_ (Set.union_subset (fun _ h => forget h)
    (fun _ h => closedSn (show (moved x t).val ∈ snClass x.val from ⟨t, rfl⟩) (forget h)))
  rintro y ⟨σ, rfl⟩
  rcases Int.units_eq_one_or (sign σ) with e | o
  · exact Or.inl (inClass.mpr ⟨σ, e, rfl⟩)
  · have even : sign (σ*t⁻¹) = 1 := by
      rw [map_mul, map_inv, ht, inv_neg_one, o, neg_one_mul, neg_neg]
    exact Or.inr (inClass.mpr ⟨σ*t⁻¹, even, by unfold moved; dsimp only; group⟩)

/-- grp.permutations.splitting-by-centraliser, Proof A part 2, g⁻¹ t would centralise x. -/
lemma separate (x : A n) (no : ¬ CommutesWithOdd x.val) (t : S n) (ht : sign t = -1) :
    anClass x ≠ anClass (moved x t) ∧ Disjoint (anClass x) (anClass (moved x t)) := by
  have ne : anClass x ≠ anClass (moved x t) := by
    intro eq
    have mem : (moved x t).val ∈ anClass x := eq.symm ▸ inClass.mpr (evenEquiv.refl _)
    obtain ⟨g, hg, e⟩ := inClass.mp mem
    change t*x.val*t⁻¹ = g*x.val*g⁻¹ at e
    have fixes : (g⁻¹*t)*x.val*(g⁻¹*t)⁻¹ = x.val := by
      calc
        _ = g⁻¹*(t*x.val*t⁻¹)*g := by group
        _ = _ := by rw [e]; group
    have comm := (mul_inv_eq_iff_eq_mul.mp fixes)
    exact no ⟨g⁻¹*t, by rw [map_mul, map_inv, hg, inv_one, ht, one_mul], comm⟩
  refine ⟨ne, Set.disjoint_left.mpr ?_⟩
  intro y u v
  exact ne (sameClass (evenEquiv.trans (inClass.mp u) (evenEquiv.symm (inClass.mp v))))

/-- grp.permutations.splitting-by-centraliser, Proof A part 2, exhaust the classes. -/
lemma pairPieces (x : A n) (t : S n) (ht : sign t = -1) :
    pieces (snClass x.val) = {anClass x, anClass (moved x t)} := by
  ext C
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [cover x t ht] at ha
    rcases ha with u | v
    · exact Or.inl (sameClass (inClass.mp u)).symm
    · exact Or.inr (sameClass (inClass.mp v)).symm
  · rintro (rfl | h)
    · exact ⟨x, selfSn _, rfl⟩
    · exact ⟨moved x t, ⟨t, rfl⟩, h⟩

/-- grp.permutations.splitting-by-centraliser, Proof A part 2, conjugate the even g. -/
lemma carries (x : A n) (t : S n) {y : S n} (h : y ∈ anClass x) :
    t*y*t⁻¹ ∈ anClass (moved x t) := by
  obtain ⟨g, hg, rfl⟩ := inClass.mp h
  exact inClass.mpr ⟨t*g*t⁻¹, (conjSign t g).trans hg, by unfold moved; dsimp only; group⟩

/-- grp.permutations.splitting-by-centraliser, Proof A part 2, inverse inclusion with t⁻¹. -/
lemma ontoClass (x : A n) (t : S n) :
    MulAut.conj t '' anClass x = anClass (moved x t) := by
  refine Set.Subset.antisymm (Set.image_subset_iff.mpr fun _ h => carries x t h) ?_
  intro y hy
  have back := carries (moved x t) t⁻¹ hy
  have undo : moved (moved x t) t⁻¹ = x := by
    apply Subtype.ext
    change t⁻¹*(t*x.val*t⁻¹)*(t⁻¹)⁻¹ = x.val
    group
  rw [undo] at back
  exact ⟨_, back, by rw [MulAut.conj_apply]; group⟩

/-- grp.permutations.splitting-by-centraliser, Proof A part 2, K is preserved in both directions. -/
lemma ontoSn (z t : S n) : MulAut.conj t '' snClass z = snClass z := by
  have maps (u y : S n) (hy : y ∈ snClass z) : u*y*u⁻¹ ∈ snClass z :=
    closedSn hy ⟨u, rfl⟩
  refine Set.Subset.antisymm (Set.image_subset_iff.mpr (maps t)) ?_
  intro y hy
  exact ⟨_, maps t⁻¹ y hy, by rw [MulAut.conj_apply]; group⟩

/-- grp.permutations.splitting-by-centraliser, Proof A part 2, bijection, halves and complement. -/
lemma exchange (x : A n) (t : S n) (ht : sign t = -1)
    (d : Disjoint (anClass x) (anClass (moved x t))) :
    MulAut.conj t '' anClass x = anClass (moved x t) ∧
    2 * (anClass x).ncard = (snClass x.val).ncard ∧
    2 * (anClass (moved x t)).ncard = (snClass x.val).ncard ∧
    MulAut.conj t '' anClass (moved x t) = anClass x := by
  have onto := ontoClass x t
  have equal := Set.ncard_image_of_injective (anClass x) (MulAut.conj t).injective
  rw [onto] at equal
  have size := Set.ncard_union_eq d
  rw [← cover x t ht] at size
  refine ⟨onto, by omega, by omega, ?_⟩
  have whole := ontoSn x.val t
  have left : snClass x.val \ anClass x = anClass (moved x t) := by
    rw [cover x t ht, Set.union_sdiff_cancel_left d.le_bot]
  have right : snClass x.val \ anClass (moved x t) = anClass x := by
    rw [cover x t ht, Set.union_comm, Set.union_sdiff_cancel_left d.symm.le_bot]
  calc
    _ = MulAut.conj t '' (snClass x.val \ anClass x) := congrArg _ left.symm
    _ = _ := by rw [Set.image_sdiff (MulAut.conj t).injective, whole, onto, right]

/-- grp.permutations.splitting-by-centraliser, Proof A part 2, conclusions for every odd t. -/
def TwoClasses (x : A n) (K : Set (S n)) : Prop :=
  (pieces K).Finite ∧ (pieces K).ncard = 2 ∧
  ∀ t : S n, sign t = -1 →
    (moved x t).val ∈ K ∧ pieces K = {anClass x, anClass (moved x t)} ∧
    K = anClass x ∪ anClass (moved x t) ∧ anClass x ≠ anClass (moved x t) ∧
    Disjoint (anClass x) (anClass (moved x t)) ∧
    MulAut.conj t '' anClass x = anClass (moved x t) ∧
    2 * (anClass x).ncard = K.ncard ∧ 2 * (anClass (moved x t)).ncard = K.ncard ∧
    MulAut.conj t '' anClass (moved x t) = anClass x

/-- grp.permutations.splitting-by-centraliser, Proof A part 2, choose (1 2). -/
lemma oddExists (hn : 2 ≤ n) : ∃ t : S n, sign t = -1 :=
  ⟨swap ⟨0, by omega⟩ ⟨1, by omega⟩, sign_swap (by intro h; exact Nat.zero_ne_one (congrArg Fin.val h))⟩

/-- grp.permutations.splitting-by-centraliser, Proof A part 2, count and exchange. -/
lemma twoClasses (hn : 2 ≤ n) (x : A n) (no : ¬ CommutesWithOdd x.val) :
    TwoClasses x (snClass x.val) := by
  obtain ⟨s, hs⟩ := oddExists hn
  have count := Set.ncard_pair (separate x no s hs).1
  rw [← pairPieces x s hs] at count
  refine ⟨Set.toFinite _, count, ?_⟩
  intro t ht
  have union := cover x t ht
  obtain ⟨ne, d⟩ := separate x no t ht
  exact ⟨⟨t, rfl⟩, pairPieces x t ht, union, ne, d, exchange x t ht d⟩

/-- grp.permutations.splitting-by-centraliser, Proof A part 4, centraliser in its own group. -/
abbrev cent {G : Type*} [Group G] (x : G) := Subgroup.centralizer ({x} : Set G)

/-- grp.permutations.splitting-by-centraliser, Proof A part 4, class index times order. -/
lemma counts (hn : 2 ≤ n) (x : A n) :
    (snClass x.val).ncard * Nat.card (cent x.val) = n.factorial ∧
    2 * ((anClass x).ncard * Nat.card (cent x)) = n.factorial := by
  let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have ambient := (Cosets.ClassSize.finiteClassSizeByLagrange x.val).2.1
  have internal := (Cosets.ClassSize.finiteClassSizeByLagrange x).2.1
  have order : Nat.card (S n) = n.factorial := by rw [Nat.card_perm, Nat.card_fin]
  have rangeEq : snClass x.val = Set.range (fun g : S n => g*x.val*g⁻¹) := by
    ext y
    exact ⟨fun ⟨g, e⟩ => ⟨g, e.symm⟩, fun ⟨g, e⟩ => ⟨g, e.symm⟩⟩
  constructor
  · rw [rangeEq]
    exact ambient.trans order
  · unfold anClass
    rw [Set.ncard_image_of_injective _ Subtype.val_injective]
    exact (congrArg (2 * ·) internal).trans ((two_mul_nat_card_alternatingGroup (α := Fin n)).trans order)

/-- grp.permutations.splitting-by-centraliser, Proof A part 4, identify the included subgroup. -/
lemma centralIntersection (x : A n) :
    (cent x).map (A n).subtype = cent x.val ⊓ A n := by
  ext g
  constructor
  · rintro ⟨a, ha, rfl⟩
    have e := Subgroup.mem_centralizer_singleton_iff.mp ha
    exact ⟨Subgroup.mem_centralizer_singleton_iff.mpr (congrArg Subtype.val e), a.property⟩
  · rintro ⟨h, hg⟩
    exact ⟨⟨g, hg⟩, Subgroup.mem_centralizer_singleton_iff.mpr
      (Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp h)), rfl⟩

/-- grp.permutations.splitting-by-centraliser, Proof A part 4, cancel the nonempty class. -/
lemma orders (hn : 2 ≤ n) (x : A n) (K : Set (S n)) (hk : K = snClass x.val)
    (one : CommutesWithOdd x.val → K = anClass x)
    (two : ¬ CommutesWithOdd x.val → TwoClasses x K) :
    (CommutesWithOdd x.val → 2 * Nat.card (cent x) = Nat.card (cent x.val) ∧
      (anClass x).ncard = K.ncard) ∧
    (¬ CommutesWithOdd x.val → Nat.card (cent x) = Nat.card (cent x.val) ∧
      cent x.val ⊓ A n = cent x.val ∧ (anClass x).ncard = K.ncard / 2) := by
  subst K
  obtain ⟨ambient, internal⟩ := counts hn x
  have pos : 0 < (anClass x).ncard :=
    (Set.ncard_pos).mpr ⟨x.val, inClass.mpr (evenEquiv.refl _)⟩
  constructor
  · intro yes
    have whole := one yes
    rw [whole] at ambient
    have eq : 2 * Nat.card (cent x) = Nat.card (cent x.val) := by
      apply Nat.eq_of_mul_eq_mul_left pos
      rw [mul_left_comm, internal, ambient]
    exact ⟨eq, congrArg Set.ncard whole.symm⟩
  · intro no
    obtain ⟨t, ht⟩ := oddExists hn
    have half := ((two no).2.2 t ht).2.2.2.2.2.2.1
    rw [← half] at ambient
    have eq : Nat.card (cent x) = Nat.card (cent x.val) := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega : 0 < 2) pos)
      rw [ambient, mul_assoc, internal]
    have same : cent x.val ⊓ A n = cent x.val := by
      apply Subgroup.eq_of_le_of_card_ge inf_le_left
      rw [← centralIntersection, Subgroup.card_map_of_injective (A n).subtype_injective, eq]
    exact ⟨eq, same, by omega⟩

/-- grp.permutations.splitting-by-centraliser, Proof A in order 3, 1, 2, 4. -/
theorem splitting_criterion (hn : 2 ≤ n) (x : A n) (K : Set (S n)) (hk : K = snClass x.val) :
    K ⊆ A n ∧
    (CommutesWithOdd x.val → K = anClass x) ∧
    (¬ CommutesWithOdd x.val → TwoClasses x K) ∧
    ((∃ y ∈ K, CommutesWithOdd y) → ∀ y ∈ K, CommutesWithOdd y) ∧
    (CommutesWithOdd x.val → 2 * Nat.card (cent x) = Nat.card (cent x.val) ∧
      (anClass x).ncard = K.ncard) ∧
    (¬ CommutesWithOdd x.val → Nat.card (cent x) = Nat.card (cent x.val) ∧
      cent x.val ⊓ A n = cent x.val ∧ (anClass x).ncard = K.ncard / 2) := by
  subst K
  have sub := inside x
  have all := transport x.val
  have one := repair x
  have two := twoClasses hn x
  exact ⟨sub, one, two, all, orders hn x _ rfl one two⟩

/-- grp.permutations.false-whole-class-iff-odd-centraliser.witness, range step,
Roman 11.10 for n ≥ 2 and the complementary disjoint union. -/
theorem whole_iff (hn : 2 ≤ n) (z : S n) (K : Set (S n)) (hk : K = snClass z)
    (sub : K ⊆ A n) :
    ((∃ x : A n, K = anClass x) ↔ ∃ y ∈ K, CommutesWithOdd y) ∧
    ((∃ y ∈ K, CommutesWithOdd y) ↔ ∀ y ∈ K, CommutesWithOdd y) ∧
    ((¬ ∃ x : A n, K = anClass x) →
      (pieces K).Finite ∧ (pieces K).ncard = 2 ∧
      ∃ C D : Set (S n), pieces K = {C, D} ∧ C ≠ D ∧ Disjoint C D ∧ K = C ∪ D) := by
  have hz : z ∈ K := hk.symm ▸ selfSn z
  let x : A n := ⟨z, sub hz⟩
  obtain ⟨_, one, two, all, _⟩ := splitting_criterion hn x K hk
  have iffAll : (∃ y ∈ K, CommutesWithOdd y) ↔ ∀ y ∈ K, CommutesWithOdd y :=
    ⟨all, fun h => ⟨z, hz, h z hz⟩⟩
  have yes (h : ∃ y ∈ K, CommutesWithOdd y) : ∃ a : A n, K = anClass a :=
    ⟨x, one (all h z hz)⟩
  have no (h : ¬ CommutesWithOdd x.val) : ¬ ∃ a : A n, K = anClass a := by
    obtain ⟨t, ht⟩ := oddExists hn
    obtain ⟨mem, _, _, ne, _⟩ := (two h).2.2 t ht
    rintro ⟨a, e⟩
    rw [e] at hz mem
    have first : anClass a = anClass x := sameClass (inClass.mp hz)
    exact ne (first.symm.trans (sameClass (inClass.mp mem)))
  refine ⟨⟨?_, yes⟩, iffAll, ?_⟩
  · intro single
    by_contra none
    exact no (fun h => none ⟨z, hz, h⟩) single
  · intro multi
    have split := two (fun h => multi ⟨x, one h⟩)
    obtain ⟨t, ht⟩ := oddExists hn
    obtain ⟨_, pair, union, ne, d, _⟩ := split.2.2 t ht
    exact ⟨split.1, split.2.1, _, _, pair, ne, d, union⟩

/-- grp.permutations.false-whole-class-iff-odd-centraliser, the proposed test at n. -/
def WholeClassTest (n : ℕ) : Prop :=
  ∀ (z : S n) (K : Set (S n)), K = snClass z → K ⊆ A n →
    ((∃ x : A n, K = anClass x) ↔ ∃ y ∈ K, CommutesWithOdd y)

/-- grp.permutations.false-whole-class-iff-odd-centraliser.witness, whole, no-odd,
fails and range, with the universal claim refuted at one. -/
theorem one_point_exception :
    (∀ g : S 1, g = 1) ∧ A 1 = ⊤ ∧ snClass (1 : S 1) = {1} ∧ snClass (1 : S 1) ⊆ A 1 ∧
    snClass (1 : S 1) = anClass (1 : A 1) ∧
    (∀ g : S 1, sign g ≠ -1) ∧ (∀ y ∈ snClass (1 : S 1), ¬ CommutesWithOdd y) ∧
    ¬ WholeClassTest 1 ∧ (¬ ∀ m ≥ 1, WholeClassTest m) ∧
    ∀ m ≥ 1, (WholeClassTest m ↔ 2 ≤ m) := by
  have only (g : S 1) : g = 1 := Subsingleton.elim g 1
  have top : A 1 = ⊤ := by
    refine (Subgroup.eq_top_iff' _).mpr fun g => ?_
    rw [only g]
    exact one_mem _
  have singleton : snClass (1 : S 1) = {1} := by
    ext y
    exact ⟨fun _ => Subsingleton.elim y 1, fun h => by rw [show y = 1 from h]; exact selfSn _⟩
  have sub : snClass (1 : S 1) ⊆ A 1 := fun y _ => top ▸ Subgroup.mem_top y
  have whole : snClass (1 : S 1) = anClass (1 : A 1) := by
    rw [singleton]
    refine Set.Subset.antisymm (Set.singleton_subset_iff.mpr ?_) (fun y _ => ?_)
    · exact inClass.mpr (evenEquiv.refl _)
    · exact Subsingleton.elim y 1
  have none (g : S 1) : sign g ≠ -1 := by
    rw [only g, map_one]
    exact signsDiffer
  have noOdd (y : S 1) (_ : y ∈ snClass (1 : S 1)) : ¬ CommutesWithOdd y := by
    rintro ⟨g, hg, _⟩
    exact none g hg
  have fails : ¬ WholeClassTest 1 := by
    intro test
    obtain ⟨y, hy, comm⟩ := (test 1 _ rfl sub).mp ⟨1, whole⟩
    exact noOdd y hy comm
  have refuted : ¬ ∀ m ≥ 1, WholeClassTest m := fun h => fails (h 1 le_rfl)
  refine ⟨only, top, singleton, sub, whole, none, noOdd, fails, refuted, ?_⟩
  intro m hm
  constructor
  · intro test
    by_contra small
    have e : m = 1 := by omega
    subst m
    exact fails test
  · exact fun two z K hk h => (whole_iff two z K hk h).1

end Arche.Lessons.Permutations.ClassSplitting
