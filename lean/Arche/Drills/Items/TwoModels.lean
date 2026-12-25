import Arche.Developments.SylowFlagsWhatEachOneBelongsTo.Claim04
import Arche.Drills.Items.BackInside
import Mathlib.GroupTheory.ClassEquation
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Subgroup.Simple

/-! Certificates for the fixed drills of `dev.grp.zoo.psl2-f7-fano-model.two-models`. `ZMod n` are the residues
modulo `n`. The things `1, 2, 3` of the permutations are written `0, 1, 2`, and `c[0, 1, 2]` is the cycle
`(1 2 3)`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.TwoModels

open Subgroup Equiv Matrix

/-- The matrices with two rows, two columns and entries modulo `5`. -/
abbrev M5 := Matrix (Fin 2) (Fin 2) (ZMod 5)

instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-! ### Count again -/

/-- The four entries of a matrix. -/
def entries : M5 ≃ ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 where
  toFun A := (A 0 0, A 0 1, A 1 0, A 1 1)
  invFun x := !![x.1, x.2.1; x.2.2.1, x.2.2.2]
  left_inv A := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  right_inv _ := rfl

/-- To count matrices is to count quadruples of entries. -/
theorem count (q : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 → Prop) [DecidablePred q] (s : Set M5)
    (h : ∀ A, A ∈ s ↔ q (entries A)) : s.ncard = (Finset.univ.filter q).card := by
  have e : s = entries.symm '' {x | q x} := by
    ext A
    rw [h]
    exact ⟨fun k => ⟨entries A, k, entries.symm_apply_apply A⟩, by
      rintro ⟨x, hx, rfl⟩; rw [entries.apply_symm_apply]; exact hx⟩
  rw [e, Set.ncard_image_of_injective _ entries.symm.injective, Set.ncard_eq_toFinset_card']
  congr 1
  ext x
  simp

/-- The determinant `d` occurs `120` times, if `d` is not `0`. -/
theorem determinants : ∀ d : ZMod 5, d ≠ 0 → {A : M5 | A.det = d}.ncard = 120 := by
  intro d hd
  rw [count (fun x => x.1 * x.2.2.2 - x.2.1 * x.2.2.1 = d) _ fun A => by
    rw [Set.mem_ofPred_eq, det_fin_two]; rfl]
  revert d
  decide +kernel

/-- Drill `dev.grp.zoo.psl2-f7-fano-model.two-models/matrices-modulo-five`. The numbers are `480`, `120` and
`60`. The explanation: there are `24` first columns, and `20` second columns for each of them; each of the four
determinants other than `0` occurs `120` times; and `A ≠ -A` if the determinant is `1`. -/
theorem matrices_modulo_five :
    ({A : M5 | IsUnit A}.ncard = 480 ∧ {A : M5 | A.det = 1}.ncard = 120 ∧
      {S : Set M5 | ∃ A : M5, A.det = 1 ∧ S = {A, -A}}.ncard = 60) ∧
    ({v : Fin 2 → ZMod 5 | v ≠ 0}.ncard = 24 ∧
      ∀ v : Fin 2 → ZMod 5, v ≠ 0 → {w : Fin 2 → ZMod 5 | ∀ c : ZMod 5, w ≠ c • v}.ncard = 20) ∧
    (∀ A : M5, IsUnit A ↔ A.det ≠ 0) ∧ (∀ d : ZMod 5, d ≠ 0 → {A : M5 | A.det = d}.ncard = 120) ∧
    ∀ A : M5, A.det = 1 → (-A).det = 1 ∧ A ≠ -A := by
  have u : ∀ A : M5, IsUnit A ↔ A.det ≠ 0 := fun A => by rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have o : {A : M5 | A.det = 1}.ncard = 120 := determinants 1 (by decide)
  have neg : ∀ A : M5, A.det = 1 → (-A).det = 1 ∧ A ≠ -A := fun A h => by
    refine ⟨by rw [det_neg, h]; decide, fun k => ?_⟩
    have two : ∀ x : ZMod 5, x = -x → x = 0 := by decide
    have z : A = 0 := by ext i j; exact two _ (congrFun (congrFun k i) j)
    rw [z] at h
    revert h
    decide
  refine ⟨⟨?_, o, ?_⟩, ⟨?_, ?_⟩, u, determinants, neg⟩
  · rw [count (fun x => x.1 * x.2.2.2 - x.2.1 * x.2.2.1 ≠ 0) _ fun A => by
      rw [Set.mem_ofPred_eq, u, det_fin_two]; rfl]
    decide +kernel
  · -- each pair comes from two matrices
    let f : {A : M5 | A.det = 1} → {S : Set M5 | ∃ A : M5, A.det = 1 ∧ S = {A, -A}} :=
      fun A => ⟨{A.1, -A.1}, A.1, A.2, rfl⟩
    have fib : ∀ S, Nat.card {A // f A = S} = 2 := by
      rintro ⟨_, A, hA, rfl⟩
      obtain ⟨hn, ne⟩ := neg A hA
      have e : {B | f B = ⟨{A, -A}, A, hA, rfl⟩} = {⟨A, hA⟩, ⟨-A, hn⟩} := by
        ext ⟨B, hB⟩
        constructor
        · intro h
          have h : ({B, -B} : Set M5) = {A, -A} := congrArg Subtype.val h
          have : B ∈ ({A, -A} : Set M5) := h ▸ Set.mem_insert _ _
          exact this.imp (fun h => Subtype.ext h) fun h => Subtype.ext h
        · rintro (h | h)
          · obtain rfl : B = A := congrArg Subtype.val h
            rfl
          · obtain rfl : B = -A := congrArg Subtype.val h
            refine Subtype.ext ?_
            change ({-A, - -A} : Set M5) = {A, -A}
            rw [neg_neg, Set.pair_comm]
      change ({B | f B = ⟨{A, -A}, A, hA, rfl⟩} : Set _).ncard = 2
      rw [e]
      exact Set.ncard_pair fun h => ne (congrArg Subtype.val h)
    have : Fintype {S : Set M5 | ∃ A : M5, A.det = 1 ∧ S = {A, -A}} := Fintype.ofFinite _
    have k := Nat.card_congr (Equiv.sigmaFiberEquiv f)
    rw [Nat.card_sigma, Finset.sum_congr rfl fun S _ => fib S, Finset.sum_const, smul_eq_mul, Finset.card_univ,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Nat.card_coe_set_eq, o] at k
    omega
  · rw [Set.ncard_eq_toFinset_card']; decide +kernel
  · intro v hv
    rw [Set.ncard_eq_toFinset_card']
    revert v
    decide +kernel

/-! ### Fractions modulo seven -/

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- The map `z ↦ (2z + 1)/(z + 1)` on the residues modulo `7` and the point `∞`, which is written `none`. A
value with denominator `0` is `∞`, and `∞` goes to the quotient `2/1` of the coefficients of `z`. -/
def move : Option (ZMod 7) → Option (ZMod 7)
  | none => some (2 / 1)
  | some z => if z + 1 = 0 then none else some ((2 * z + 1) / (z + 1))

/-- Drill `dev.grp.zoo.psl2-f7-fano-model.two-models/move-the-points`. The images of `0`, `1` and `∞` are `1`,
`5` and `2`, and `6` is the only point that goes to `∞`. The steps `1/2 = 4`, `3/2 = 12 = 5` and `-1 = 6` hold
modulo `7`, and the map is a permutation of the eight points. -/
theorem move_the_points :
    (move (some 0) = some 1 ∧ move (some 1) = some 5 ∧ move none = some 2 ∧
      ∀ z, move z = none ↔ z = some 6) ∧
    ((1 / 2 : ZMod 7) = 4 ∧ (3 / 2 : ZMod 7) = 12 ∧ (12 : ZMod 7) = 5 ∧ (-1 : ZMod 7) = 6) ∧
    Function.Bijective move := by
  refine ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, ?_⟩
  exact Finite.injective_iff_bijective.1 (by unfold Function.Injective; decide +kernel)

/-! ### Count by the trace -/

/-- Drill `dev.grp.zoo.psl2-f7-fano-model.two-models/traces-modulo-five`. The numbers are `30`, `20` and `25`.
The explanation: a matrix has determinant `1` and trace `s` exactly if its last entry is `s - a` and the two
remaining entries have the product `-(a² - sa + 1)`, where `a` is the first entry. A product other than `0`
belongs to `4` pairs and `0` to `9`. For every `s` the number is `20` and `5` more for each root. The roots are
`2, 3` for `s = 0`, none for `s = 1`, and `1` for `s = 2`. -/
theorem traces_modulo_five :
    ({A : M5 | A.det = 1 ∧ A.trace = 0}.ncard = 30 ∧ {A : M5 | A.det = 1 ∧ A.trace = 1}.ncard = 20 ∧
      {A : M5 | A.det = 1 ∧ A.trace = 2}.ncard = 25) ∧
    (∀ (s : ZMod 5) (A : M5), A.det = 1 ∧ A.trace = s ↔
      A 1 1 = s - A 0 0 ∧ A 0 1 * A 1 0 = -(A 0 0 ^ 2 - s * A 0 0 + 1)) ∧
    ((∀ k : ZMod 5, k ≠ 0 → {x : ZMod 5 × ZMod 5 | x.1 * x.2 = k}.ncard = 4) ∧
      {x : ZMod 5 × ZMod 5 | x.1 * x.2 = 0}.ncard = 9) ∧
    (∀ s : ZMod 5, {A : M5 | A.det = 1 ∧ A.trace = s}.ncard = 20 + 5 * {x : ZMod 5 | x ^ 2 - s * x + 1 = 0}.ncard) ∧
    ((∀ x : ZMod 5, x ^ 2 - 0 * x + 1 = 0 ↔ x = 2 ∨ x = 3) ∧ (∀ x : ZMod 5, x ^ 2 - 1 * x + 1 ≠ 0) ∧
      ∀ x : ZMod 5, x ^ 2 - 2 * x + 1 = 0 ↔ x = 1) := by
  have c : ∀ s : ZMod 5, {A : M5 | A.det = 1 ∧ A.trace = s}.ncard = (Finset.univ.filter
      fun x : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 =>
        x.1 * x.2.2.2 - x.2.1 * x.2.2.1 = 1 ∧ x.1 + x.2.2.2 = s).card := fun s =>
    count _ _ fun A => by rw [Set.mem_ofPred_eq, det_fin_two, trace_fin_two]; rfl
  refine ⟨⟨?_, ?_, ?_⟩, fun s A => ?_, ⟨fun k hk => ?_, ?_⟩, fun s => ?_, by decide, by decide, by decide⟩
  · rw [c]; decide +kernel
  · rw [c]; decide +kernel
  · rw [c]; decide +kernel
  · rw [det_fin_two, trace_fin_two]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨by ring, by linear_combination -h⟩
    · rintro ⟨h, k⟩
      exact ⟨by rw [h]; linear_combination -k, by rw [h]; ring⟩
  · rw [Set.ncard_eq_toFinset_card']
    revert k
    decide +kernel
  · rw [Set.ncard_eq_toFinset_card']; decide +kernel
  · rw [c, Set.ncard_eq_toFinset_card']
    revert s
    decide +kernel

/-! ### Sums of classes -/

/-- The conjugacy classes of `G` have the sizes in the list `s`. -/
def ClassSizes (G : Type*) [Group G] (s : Multiset ℕ) : Prop :=
  ∃ _ : Fintype (ConjClasses G), (Finset.univ.val.map fun c : ConjClasses G => c.carrier.ncard) = s

/-- The order of a normal subgroup is `1` plus the sum of the sizes of some of the other classes. -/
theorem normal_sum {G : Type*} [Group G] [Finite G] {s : Multiset ℕ} (h : ClassSizes G (1 ::ₘ s))
    (N : Subgroup G) [n : N.Normal] : ∃ t ≤ s, Nat.card N = 1 + t.sum := by
  classical
  obtain ⟨_, h⟩ := h
  have : Fintype G := Fintype.ofFinite G
  let S : Finset (ConjClasses G) := Finset.univ.filter fun c => c.carrier ⊆ N
  have cls : ∀ g : G, (ConjClasses.mk g).carrier ⊆ N ↔ g ∈ N := fun g => by
    refine ⟨fun h => h ConjClasses.mem_carrier_mk, fun hg x hx => ?_⟩
    obtain ⟨y, hy⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 (ConjClasses.mem_carrier_iff_mk_eq.1 hx)).symm
    rw [← hy]
    exact n.conj_mem g hg y
  have sum : Nat.card N = ∑ c ∈ S, c.carrier.ncard := by
    have k := Finset.card_eq_sum_card_fiberwise (s := Finset.univ.filter fun g : G => g ∈ N) (t := S)
      (f := ConjClasses.mk) fun g hg => by
        have hg : g ∈ N := by simpa using hg
        simpa [S] using (cls g).2 hg
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, k]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hc : c.carrier ⊆ N := by simpa [S] using hc
    rw [← Set.ncard_coe_finset]
    congr 1
    ext g
    have e : g ∈ c.carrier ↔ ConjClasses.mk g = c := ConjClasses.mem_carrier_iff_mk_eq
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, e]
    exact ⟨fun h => h.2, fun h => ⟨hc (e.2 h), h⟩⟩
  have one : (1 : ConjClasses G).carrier.ncard = 1 := by
    have : (1 : ConjClasses G).carrier = {1} := by
      ext g
      rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.one_eq_mk_one, ConjClasses.mk_eq_mk_iff_isConj,
        isConj_one_left, Set.mem_singleton_iff]
    rw [this, Set.ncard_singleton]
  have mem : (1 : ConjClasses G) ∈ S := by
    have := (cls 1).2 (one_mem N)
    rw [← ConjClasses.one_eq_mk_one] at this
    simpa [S] using this
  rw [← Finset.insert_erase (Finset.mem_univ (1 : ConjClasses G)),
    Finset.insert_val_of_notMem (Finset.notMem_erase _ _), Multiset.map_cons, one] at h
  have h := Multiset.cons_inj_right 1 |>.1 h
  refine ⟨(S.erase 1).val.map fun c => c.carrier.ncard, ?_, ?_⟩
  · rw [← h]
    exact Multiset.map_le_map (Finset.val_le_iff.2 (Finset.erase_subset_erase _ (Finset.subset_univ S)))
  · rw [sum, ← Finset.add_sum_erase S _ mem, one]
    rfl

/-- The classes of the permutations of four things have `1`, `3`, `6`, `6` and `8` elements. -/
theorem classes_of_four : ClassSizes (Perm (Fin 4)) {1, 3, 6, 6, 8} := by
  refine ⟨inferInstance, ?_⟩
  have e : (fun c : ConjClasses (Perm (Fin 4)) => c.carrier.ncard) = fun c => Fintype.card c.carrier :=
    funext fun c => by rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  rw [e]
  decide +kernel

/-- The numbers of the drill `normal-from-class-sizes`. -/
def candidate : Fin 5 → ℕ := ![3, 4, 6, 8, 12]

/-- Drill `dev.grp.zoo.psl2-f7-fano-model.two-models/normal-from-class-sizes`. The order of a normal subgroup is
`1` plus the sum of some of the numbers `3, 6, 6, 8`, and it divides `24`. Of the numbers `3, 4, 6, 8, 12` exactly
`4` and `12` satisfy this, and `3`, `6` and `8` are not such sums. In every group with `24` elements and classes of
these sizes a normal subgroup has `1`, `4`, `12` or `24` elements. The permutations of four things form such a
group, with normal subgroups of orders `4` and `12`. -/
theorem normal_from_class_sizes :
    (∀ i : Fin 5, ((∃ t ≤ ({3, 6, 6, 8} : Multiset ℕ), candidate i = 1 + t.sum) ∧ candidate i ∣ 24) ↔
      i = 1 ∨ i = 4) ∧
    (∀ k ∈ ({3, 6, 8} : Finset ℕ), ¬ ∃ t ≤ ({3, 6, 6, 8} : Multiset ℕ), k = 1 + t.sum) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 24 → ClassSizes G {1, 3, 6, 6, 8} → ∀ N : Subgroup G, N.Normal →
      (∃ t ≤ ({3, 6, 6, 8} : Multiset ℕ), Nat.card N = 1 + t.sum) ∧
        (Nat.card N = 1 ∨ Nat.card N = 4 ∨ Nat.card N = 12 ∨ Nat.card N = 24)) ∧
    Nat.card (Perm (Fin 4)) = 24 ∧ ClassSizes (Perm (Fin 4)) {1, 3, 6, 6, 8} ∧
      (∃ N : Subgroup (Perm (Fin 4)), N.Normal ∧ Nat.card N = 4) ∧
      ∃ N : Subgroup (Perm (Fin 4)), N.Normal ∧ Nat.card N = 12 := by
  have pow : ∀ k : ℕ, (∃ t ≤ ({3, 6, 6, 8} : Multiset ℕ), k = 1 + t.sum) ↔
      k ∈ (Multiset.powerset ({3, 6, 6, 8} : Multiset ℕ)).map fun t => 1 + t.sum := fun k => by
    simp only [Multiset.mem_map, Multiset.mem_powerset, eq_comm]
  refine ⟨fun i => ?_, fun k => ?_, fun G _ c h N n => ?_, BackInside.orders.1, classes_of_four,
    ⟨BackInside.V, BackInside.which_products_give_everything.2.1.2.1, ?_⟩, BackInside.A4, inferInstance, ?_⟩
  · rw [pow]; revert i; decide +kernel
  · rw [pow]; revert k; decide +kernel
  · have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨t, ht, e⟩ := normal_sum h N
    refine ⟨⟨t, ht, e⟩, ?_⟩
    have d : 1 + t.sum ∣ 24 := by rw [← e, ← c]; exact card_subgroup_dvd_card N
    have key : ∀ t ∈ Multiset.powerset ({3, 6, 6, 8} : Multiset ℕ), 1 + t.sum ∣ 24 →
        1 + t.sum = 1 ∨ 1 + t.sum = 4 ∨ 1 + t.sum = 12 ∨ 1 + t.sum = 24 := by decide +kernel
    rw [e]
    exact key t (Multiset.mem_powerset.2 ht) d
  · rw [BackInside.card_of _ _ BackInside.mem_V]; decide +kernel
  · rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card]; rfl

/-! ### What equal numbers show -/

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The triples of residues modulo `3` under addition; the group is written with a product sign. -/
abbrev Triples := Multiplicative (Fin 3 → ZMod 3)

/-- The matrices with three rows and entries modulo `3` that have `1` on the diagonal and `0` below it. -/
abbrev Ones := Arche.Developments.SylowFlagsWhatEachOneBelongsTo.Claim04.U 3 3

/-- In a group with `27` elements and `x³ = e` for all `x` the numbers of elements of each order are known. -/
theorem numbers {G : Type*} [Group G] (c : Nat.card G = 27) (h : ∀ x : G, x ^ 3 = 1) (n : ℕ) :
    {x : G | orderOf x = n}.ncard = if n = 1 then 1 else if n = 3 then 26 else 0 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have o : ∀ x : G, x ≠ 1 → orderOf x = 3 := fun x hx => orderOf_eq_prime (h x) hx
  split_ifs with a b
  · rw [a, show {x : G | orderOf x = 1} = {1} from Set.ext fun x => orderOf_eq_one_iff, Set.ncard_singleton]
  · have e : {x : G | orderOf x = n} = {1}ᶜ := by
      ext x
      refine ⟨fun hx k => ?_, fun hx => b ▸ o x hx⟩
      have hx : orderOf x = n := hx
      have k : x = 1 := k
      rw [k, orderOf_one] at hx
      exact a hx.symm
    rw [e, Set.ncard_compl, Set.ncard_singleton, c]
  · rw [Set.ncard_eq_zero]
    refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
    have hx : orderOf x = n := hx
    by_cases k : x = 1
    · rw [k, orderOf_one] at hx; exact a hx.symm
    · exact b (hx.symm.trans (o x k))

/-- A matrix with `1` on the diagonal and `0` below it, by its other entries. -/
def ones (a b c : ZMod 3) : Matrix (Fin 3) (Fin 3) (ZMod 3) := !![1, a, b; 0, 1, c; 0, 0, 1]

/-- Every element of `Ones` satisfies `x³ = e`. -/
theorem ones_cube (x : Ones) : x ^ 3 = 1 := by
  obtain ⟨x, d, l⟩ := x
  have e : x.1 = ones (x.1 0 1) (x.1 0 2) (x.1 1 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;> first | exact d _ | exact l _ _ (by decide) | rfl
  have key : ∀ a b c : ZMod 3, ones a b c ^ 3 = 1 := by decide +kernel
  refine Subtype.ext (Units.ext ?_)
  change x.1 ^ 3 = 1
  rw [e, key]

/-- An element of `Ones`. -/
def element (a b c : ZMod 3) : Ones :=
  ⟨GeneralLinearGroup.mkOfDetNeZero (ones a b c) (by revert a b c; decide +kernel), by
    constructor
    · intro i; fin_cases i <;> rfl
    · intro i j h; revert h; fin_cases i <;> fin_cases j <;> first | (intro _; rfl) | (intro h; exact absurd h (by decide))⟩

/-- Drill `dev.grp.zoo.psl2-f7-fano-model.two-models/equal-counts`. The answer is no. The triples of residues
modulo `3` and the matrices with three rows and entries modulo `3` that have `1` on the diagonal and `0` below it
form groups with `27` elements. In both every element except the neutral one has order `3`, so the numbers of
elements of each order agree. The first is abelian and the second is not, so they are not isomorphic. -/
theorem equal_counts :
    (¬ ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H],
      (∀ n, {x : G | orderOf x = n}.ncard = {x : H | orderOf x = n}.ncard) → Nonempty (G ≃* H)) ∧
    (Nat.card Triples = 27 ∧ Nat.card Ones = 27) ∧
    ((∀ x : Triples, x ≠ 1 → orderOf x = 3) ∧ ∀ x : Ones, x ≠ 1 → orderOf x = 3) ∧
    (∀ n, {x : Triples | orderOf x = n}.ncard = {x : Ones | orderOf x = n}.ncard) ∧
    (∀ x y : Triples, x * y = y * x) ∧ (¬ ∀ x y : Ones, x * y = y * x) ∧ ¬ Nonempty (Triples ≃* Ones) := by
  have cT : Nat.card Triples = 27 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin]; norm_num
  have cO : Nat.card Ones = 27 := by
    rw [Arche.Developments.SylowFlagsWhatEachOneBelongsTo.Claim04.card_U]; norm_num
  have pT : ∀ x : Triples, x ^ 3 = 1 := fun x => by
    have key : ∀ z : ZMod 3, 3 • z = 0 := by decide
    exact congrArg Multiplicative.ofAdd (funext fun i => key (x.toAdd i))
  have same : ∀ n, {x : Triples | orderOf x = n}.ncard = {x : Ones | orderOf x = n}.ncard := fun n => by
    rw [numbers cT pT, numbers cO ones_cube]
  have nc : ¬ ∀ x y : Ones, x * y = y * x := fun h => by
    have k := congrArg (fun x : Ones => x.1.1) (h (element 1 0 0) (element 0 0 1))
    have k : ones 1 0 0 * ones 0 0 1 = ones 0 0 1 * ones 1 0 0 := k
    revert k
    decide +kernel
  have no : ¬ Nonempty (Triples ≃* Ones) := fun ⟨f⟩ => nc fun x y => by
    apply f.symm.injective
    rw [map_mul, map_mul, mul_comm]
  have : Finite Ones := Nat.finite_of_card_ne_zero (by omega)
  exact ⟨fun h => no (h _ _ same), ⟨cT, cO⟩, ⟨fun x => orderOf_eq_prime (pT x), fun x => orderOf_eq_prime (ones_cube x)⟩,
    same, fun x y => mul_comm x y, nc, no⟩

/-! ### Which images obey? -/

/-- The first generator, as a word. -/
abbrev wa : FreeGroup Bool := FreeGroup.of false

/-- The second generator, as a word. -/
abbrev wb : FreeGroup Bool := FreeGroup.of true

/-- The relations `a³ = e`, `b² = e` and `bab⁻¹ = a⁻¹`, each written as a word that is to be `e`. -/
def relations : Set (FreeGroup Bool) := {wa ^ 3, wb ^ 2, wb * wa * wb⁻¹ * (wa⁻¹)⁻¹}

/-- The group with the generators `a`, `b` and these relations. -/
abbrev Given := PresentedGroup relations

/-- The generator `a`. -/
def a : Given := PresentedGroup.of false

/-- The generator `b`. -/
def b : Given := PresentedGroup.of true

/-- There is a homomorphism from the given group with given images of `a` and `b` exactly if the images satisfy
the three relations. -/
theorem obey {H : Type*} [Group H] (x y : H) :
    (∃ f : Given →* H, f a = x ∧ f b = y) ↔ x ^ 3 = 1 ∧ y ^ 2 = 1 ∧ y * x * y⁻¹ = x⁻¹ := by
  have eval : ∀ g : Bool → H, (∀ r ∈ relations, FreeGroup.lift g r = 1) ↔
      g false ^ 3 = 1 ∧ g true ^ 2 = 1 ∧ g true * g false * (g true)⁻¹ = (g false)⁻¹ := fun g => by
    simp only [relations, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, map_pow, map_mul,
      map_inv, FreeGroup.lift_apply_of]
    rw [mul_inv_eq_one]
  constructor
  · rintro ⟨f, rfl, rfl⟩
    refine (eval fun i => f (PresentedGroup.of i)).1 fun r hr => ?_
    have e : FreeGroup.lift (fun i => f (PresentedGroup.of i)) = f.comp (PresentedGroup.mk relations) := by
      ext i
      simp [PresentedGroup.of]
    rw [e, MonoidHom.comp_apply, PresentedGroup.one_of_mem hr, map_one]
  · intro h
    have k := (eval fun i => cond i y x).2 h
    exact ⟨PresentedGroup.toGroup k, PresentedGroup.toGroup.of k, PresentedGroup.toGroup.of k⟩

/-- The images of `a` in the options. -/
def imageA : Fin 5 → Perm (Fin 3) := ![c[0, 1, 2], 1, c[0, 1, 2], c[0, 1], c[0, 2, 1]]

/-- The images of `b` in the options. -/
def imageB : Fin 5 → Perm (Fin 3) := ![c[0, 1], c[0, 1], 1, c[0, 1], c[1, 2]]

/-- Drill `dev.grp.zoo.psl2-f7-fano-model.two-models/images-that-obey`. A homomorphism with the given images
exists exactly in the first, the second and the last case, because it exists exactly if the images satisfy the
three relations, for permutations and for the elements of any group. In the third case only the third relation
fails, for `(1 2 3)` is not its own inverse. In the fourth the first fails, for the third power of `(1 2)` is
`(1 2)`. -/
theorem images_that_obey :
    (∀ i : Fin 5, (∃ f : Given →* Perm (Fin 3), f a = imageA i ∧ f b = imageB i) ↔ i = 0 ∨ i = 1 ∨ i = 4) ∧
    (∀ (H : Type*) [Group H] (x y : H),
      (∃ f : Given →* H, f a = x ∧ f b = y) ↔ x ^ 3 = 1 ∧ y ^ 2 = 1 ∧ y * x * y⁻¹ = x⁻¹) ∧
    (imageA 2 ^ 3 = 1 ∧ imageB 2 ^ 2 = 1 ∧ imageB 2 * imageA 2 * (imageB 2)⁻¹ = imageA 2 ∧
      imageA 2 ≠ (imageA 2)⁻¹) ∧
    imageA 3 ^ 3 = imageA 3 ∧ imageA 3 ≠ 1 := by
  refine ⟨fun i => ?_, fun H _ x y => obey x y, by decide +kernel, by decide +kernel, by decide +kernel⟩
  rw [obey]
  revert i
  decide +kernel

/-- Drill `dev.grp.zoo.psl2-f7-fano-model.two-models/out-of-a-simple-group`. The answer is yes, for every finite
simple group `G`, every group `H` with twice as many elements and every homomorphism that does not send
everything to `e`. The explanation: the kernel is `{e}`, `f` is injective, the image has as many elements as `G`
and index `2`; and in every group a subgroup of index `2` is normal. -/
theorem out_of_a_simple_group :
    (∀ (G H : Type*) [Group G] [Group H] [Finite G] [IsSimpleGroup G] (f : G →* H), (∃ g, f g ≠ 1) →
      Nat.card H = 2 * Nat.card G →
        f.range.Normal ∧ f.ker = ⊥ ∧ Function.Injective f ∧ Nat.card f.range = Nat.card G ∧ f.range.index = 2) ∧
    ∀ (H : Type*) [Group H] (K : Subgroup H), K.index = 2 → K.Normal := by
  refine ⟨fun G H _ _ _ _ f ⟨g, hg⟩ c => ?_, fun H _ K h => normal_of_index_eq_two h⟩
  have k : f.ker = ⊥ := (inferInstance : f.ker.Normal).eq_bot_or_eq_top.resolve_right fun h =>
    hg (show g ∈ f.ker by rw [h]; trivial)
  have inj := (MonoidHom.ker_eq_bot_iff f).1 k
  have r : Nat.card f.range = Nat.card G := (Nat.card_congr (MonoidHom.ofInjective inj).toEquiv).symm
  have i : f.range.index = 2 := by
    have m := f.range.card_mul_index
    rw [r, c, mul_comm 2] at m
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos m
  exact ⟨normal_of_index_eq_two i, k, inj, r, i⟩

end Arche.Drills.Items.TwoModels
