import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.ClassEquation
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic

/-! Certificates for the drills of `library/drills/dev.grp.zoo.data-sheets.few-points.yaml`.

Residues modulo `n` are elements of `ZMod n`, and maps are composed from right to left. The points
`1, 2, 3, …` that a permutation moves are `0, 1, 2, …` here, and for different `a`, `b`, `c`
the permutation `[a, b, c].formPerm` is the cycle that sends `a` to `b`, `b` to `c` and `c` to `a`.
For `n ≥ 3` the group `DihedralGroup n` is that of the symmetries of a regular polygon with `n`
corners. `Nat.card` is the number of elements of a finite set, and `0` for an infinite one. So what
is said below about sizes and orders is about numbers of elements only where the sets are finite. -/

set_option autoImplicit false

namespace Arche.Drills.Items.FewPoints

/-! ### Conjugacy classes and their sizes -/

/-- The group `G` has exactly `n` conjugacy classes, and their sizes are `s 0, s 1, …`. -/
def HasClassSizes (G : Type*) [Group G] {n : ℕ} (s : Fin n → ℕ) : Prop :=
  ∃ e : Fin n ≃ ConjClasses G, ∀ i, Nat.card (e i).carrier = s i

/-- `U` is a union of conjugacy classes. -/
def IsUnion {G : Type*} [Group G] (U : Set G) : Prop :=
  ∃ T : Set (ConjClasses G), U = ⋃ C ∈ T, C.carrier

/-- The numbers of elements of the unions of classes that pass the test, except for `G` itself:
the union contains `e`, and its number of elements divides the order of `G`. -/
def Passing (G : Type*) [Group G] : Set ℕ :=
  {m | ∃ U : Set G, IsUnion U ∧ 1 ∈ U ∧ U ≠ Set.univ ∧ Nat.card U = m ∧ m ∣ Nat.card G}

section Classes

variable {G : Type*} [Group G]

/-- The size of the class of `f`, times the number of elements that commute with `f`, is the order
of the group. -/
theorem class_mul_centralizer (f : G) :
    Nat.card {h : G // IsConj f h} * Nat.card {g : G // g * f = f * g} = Nat.card G := by
  have h1 : Nat.card {h : G // IsConj f h} = (MulAction.stabilizer (ConjAct G) f).index := by
    rw [MulAction.index_stabilizer, ConjAct.orbit_eq_carrier_conjClasses]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun h => ?_)
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm]
  have h2 : Nat.card {g : G // g * f = f * g} =
      Nat.card (MulAction.stabilizer (ConjAct G) f) := by
    rw [← Subgroup.nat_card_centralizer_nat_card_stabilizer]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun h => ?_)
    rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq]
  rw [h1, h2]
  exact Subgroup.index_mul_card _

theorem mem_carrier (f h : G) : h ∈ (ConjClasses.mk f).carrier ↔ IsConj f h := by
  rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm]

/-- The size of a class divides the order of the group, both as `Nat.card`. -/
theorem class_dvd (C : ConjClasses G) : Nat.card C.carrier ∣ Nat.card G := by
  obtain ⟨f, rfl⟩ := ConjClasses.exists_rep C
  rw [← class_mul_centralizer f,
    Nat.card_congr (Equiv.subtypeEquivRight (mem_carrier f))]
  exact dvd_mul_right _ _

/-- A class has exactly one element if and only if it is the class of an element of the centre. -/
theorem card_one_iff (f : G) :
    Nat.card (ConjClasses.mk f).carrier = 1 ↔ f ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff, Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨h, -⟩ g
    have := Subtype.ext_iff.1 (h.elim ⟨g * f * g⁻¹, (mem_carrier _ _).2 (isConj_iff.2 ⟨g, rfl⟩)⟩
      ⟨f, (mem_carrier _ _).2 (IsConj.refl f)⟩)
    exact mul_inv_eq_iff_eq_mul.1 this
  · intro h
    have all : ∀ x ∈ (ConjClasses.mk f).carrier, x = f := by
      intro x hx
      obtain ⟨g, rfl⟩ := isConj_iff.1 ((mem_carrier _ _).1 hx)
      rw [h g, mul_inv_cancel_right]
    exact ⟨⟨fun x y => Subtype.ext ((all _ x.2).trans (all _ y.2).symm)⟩,
      ⟨⟨f, (mem_carrier _ _).2 (IsConj.refl f)⟩⟩⟩

/-- The classes with one element form the centre: there are as many of them as the centre has
elements. -/
theorem card_center :
    Nat.card (Subgroup.center G) = Nat.card {C : ConjClasses G // Nat.card C.carrier = 1} := by
  refine Nat.card_congr (Equiv.ofBijective
    (fun z => ⟨ConjClasses.mk z.1, (card_one_iff z.1).2 z.2⟩) ⟨?_, ?_⟩)
  · intro x y h
    have := ConjClasses.mk_eq_mk_iff_isConj.1 (Subtype.ext_iff.1 h)
    obtain ⟨g, hg⟩ := isConj_iff.1 this
    rw [Subgroup.mem_center_iff.1 x.2 g, mul_inv_cancel_right] at hg
    exact Subtype.ext hg
  · rintro ⟨C, hC⟩
    obtain ⟨f, rfl⟩ := ConjClasses.exists_rep C
    exact ⟨⟨f, (card_one_iff f).1 hC⟩, rfl⟩

/-- Representatives of the classes, with the sizes of their classes, give the class sizes. -/
theorem HasClassSizes.of_reps {n : ℕ} (r : Fin n → G) (s : Fin n → ℕ)
    (one : ∀ g : G, ∃! i, IsConj (r i) g)
    (size : ∀ i, Nat.card {g : G // IsConj (r i) g} = s i) : HasClassSizes G s := by
  refine ⟨Equiv.ofBijective (fun i => ConjClasses.mk (r i)) ⟨fun i j h => ?_, fun C => ?_⟩,
    fun i => ?_⟩
  · exact (one (r j)).unique (ConjClasses.mk_eq_mk_iff_isConj.1 h) (IsConj.refl _)
  · obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
    obtain ⟨i, hi, -⟩ := one g
    exact ⟨i, ConjClasses.mk_eq_mk_iff_isConj.2 hi⟩
  · rw [← size i]
    exact Nat.card_congr (Equiv.subtypeEquivRight (mem_carrier (r i)))

/-- The size of a union of classes is the sum of the sizes of these classes. -/
theorem card_union {n : ℕ} {s : Fin n → ℕ} (e : Fin n ≃ ConjClasses G)
    (he : ∀ i, Nat.card (e i).carrier = s i) (pos : ∀ i, s i ≠ 0) (S : Finset (Fin n)) :
    Nat.card (⋃ C ∈ {C | e.symm C ∈ S}, C.carrier : Set G) = ∑ i ∈ S, s i := by
  have fin : ∀ i, Finite (e i).carrier := fun i =>
    Nat.finite_of_card_ne_zero (by rw [he]; exact pos i)
  let f : (Σ i : S, (e i).carrier) → (⋃ C ∈ {C | e.symm C ∈ S}, C.carrier : Set G) :=
    fun p => ⟨p.2.1, Set.mem_biUnion (x := e p.1) (by simp) p.2.2⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨⟨i, hi⟩, ⟨g, hg⟩⟩ ⟨⟨j, hj⟩, ⟨g', hg'⟩⟩ h
      obtain rfl : g = g' := Subtype.ext_iff.1 h
      obtain rfl : i = j := e.injective
        ((ConjClasses.mem_carrier_iff_mk_eq.1 hg).symm.trans
          (ConjClasses.mem_carrier_iff_mk_eq.1 hg'))
      rfl
    · rintro ⟨g, hg⟩
      obtain ⟨C, hC, hg⟩ := Set.mem_iUnion₂.1 hg
      exact ⟨⟨⟨e.symm C, hC⟩, ⟨g, by simpa using hg⟩⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_sigma, ← Finset.sum_coe_sort S s]
  exact Finset.sum_congr rfl fun i _ => he i

/-- If a group has finitely many classes, of the positive sizes `s 0, s 1, …`, these add up to the
order of the group. -/
theorem HasClassSizes.card {n : ℕ} {s : Fin n → ℕ} (h : HasClassSizes G s) (pos : ∀ i, s i ≠ 0) :
    Nat.card G = ∑ i, s i := by
  obtain ⟨e, he⟩ := h
  rw [← card_union e he pos Finset.univ, ← Nat.card_univ (α := G)]
  congr 2
  exact (Set.eq_univ_of_forall fun g => Set.mem_biUnion (x := ConjClasses.mk g) (by simp)
    ConjClasses.mem_carrier_mk).symm

/-- If only the first class has one element, then the unions that pass the test correspond to the
sums that contain the first number, leave out another one and divide the sum of all. -/
theorem HasClassSizes.mem_passing {n : ℕ} {s : Fin (n + 1) → ℕ} (h : HasClassSizes G s)
    (pos : ∀ i, s i ≠ 0) (h0 : ∀ i, s i = 1 ↔ i = 0) (m : ℕ) :
    m ∈ Passing G ↔ ∃ S : Finset (Fin (n + 1)), 0 ∈ S ∧ S ≠ Finset.univ ∧
      ∑ i ∈ S, s i = m ∧ m ∣ ∑ i, s i := by
  classical
  have hc := h.card pos
  obtain ⟨e, he⟩ := h
  have e0 : e 0 = ConjClasses.mk 1 := by
    have : e.symm (ConjClasses.mk 1) = 0 := by
      rw [← h0, ← he, Equiv.apply_symm_apply, card_one_iff]
      exact Subgroup.one_mem _
    rw [← this, Equiv.apply_symm_apply]
  have mem : ∀ (T : Set (ConjClasses G)) (g : G),
      g ∈ (⋃ C ∈ T, C.carrier : Set G) ↔ ConjClasses.mk g ∈ T := by
    intro T g
    simp only [Set.mem_iUnion, ConjClasses.mem_carrier_iff_mk_eq, exists_prop, exists_eq_right']
  constructor
  · rintro ⟨U, ⟨T, rfl⟩, h1, hU, hm, hd⟩
    have hT : T = {C | e.symm C ∈ Finset.univ.filter fun i => e i ∈ T} := by ext C; simp
    refine ⟨Finset.univ.filter fun i => e i ∈ T, ?_, ?_, ?_, hc ▸ hd⟩
    · simpa [e0] using (mem T 1).1 h1
    · intro hS
      refine hU (Set.eq_univ_of_forall fun g => (mem T g).2 ?_)
      rw [hT, hS]; simp
    · rw [← card_union e he pos, ← hT, hm]
  · rintro ⟨S, h1, hS, hm, hd⟩
    refine ⟨_, ⟨{C | e.symm C ∈ S}, rfl⟩, ?_, ?_, (card_union e he pos S).trans hm, hc ▸ hd⟩
    · rw [mem]; simpa [← e0] using h1
    · intro hU
      refine hS (Finset.eq_univ_of_forall fun i => ?_)
      obtain ⟨g, hg⟩ := ConjClasses.exists_rep (e i)
      have := (mem {C | e.symm C ∈ S} g).1 (hU ▸ Set.mem_univ g)
      have hg' : ConjClasses.mk g = e i := hg
      rw [hg'] at this
      simpa using this

/-- A normal subgroup is the union of the classes of its elements, and it contains the class
`{e}`. -/
theorem normal_isUnion (N : Subgroup G) (hN : N.Normal) :
    IsUnion (N : Set G) ∧ (ConjClasses.mk (1 : G)).carrier = {1} ∧
      (ConjClasses.mk (1 : G)).carrier ⊆ N := by
  have h1 : (ConjClasses.mk (1 : G)).carrier = {1} := by
    ext x; rw [mem_carrier, isConj_one_right, Set.mem_singleton_iff]
  refine ⟨⟨ConjClasses.mk '' N, ?_⟩, h1, by rw [h1]; simp⟩
  ext g
  simp only [Set.mem_iUnion, ConjClasses.mem_carrier_iff_mk_eq, exists_prop, exists_eq_right',
    Set.mem_image, SetLike.mem_coe, ConjClasses.mk_eq_mk_iff_isConj]
  constructor
  · exact fun hg => ⟨g, hg, IsConj.refl g⟩
  · rintro ⟨x, hx, h⟩
    obtain ⟨u, rfl⟩ := isConj_iff.1 h
    exact hN.conj_mem x hx u

/-- A normal subgroup other than `G` passes the test. -/
theorem normal_passing (N : Subgroup G) (hN : N.Normal) (h : N ≠ ⊤) :
    Nat.card N ∈ Passing G :=
  ⟨N, (normal_isUnion N hN).1, N.one_mem, fun e => h (by simpa using e), rfl,
    Subgroup.card_subgroup_dvd_card N⟩

end Classes

/-! ### Carry the picture along -/

/-- Drill `conjugate-a-map`. For `f(x) = 2x + 1` and `g(x) = 3x + 1` modulo `5`, the only point that
`f` leaves in its place is `4`. The map `h`, first `g⁻¹`, then `f`, then `g`, is `cx + k` for `c = 2`
and `k = 2` and for no other numbers, and `3 = g(4)` is the only point that it leaves in its place.
Such `f` and `g` exist.

For all permutations `f` and `g` of any set: if `f` sends `z` to `w`, then `gfg⁻¹` sends `g(z)` to
`g(w)`, and the points that `gfg⁻¹` leaves in their place are the `g(z)` with `f(z) = z`. For
permutations `f(x) = cx + k` and `g(x) = dx + l` of any field, `gfg⁻¹` has the factor `c`. -/
theorem conjugate_a_map :
    (∀ f g h : Equiv.Perm (ZMod 5), (∀ x, f x = 2 * x + 1) → (∀ x, g x = 3 * x + 1) →
      (∀ x, h x = g (f (g⁻¹ x))) →
      (∀ x, f x = x ↔ x = 4) ∧
      (∀ c k, (∀ x, h x = c * x + k) ↔ c = 2 ∧ k = 2) ∧
      (∀ x, h x = x ↔ x = 3) ∧ g 4 = 3) ∧
    (∃ f g : Equiv.Perm (ZMod 5), (∀ x, f x = 2 * x + 1) ∧ ∀ x, g x = 3 * x + 1) ∧
    (∀ (X : Type*) (f g : Equiv.Perm X) (z : X),
      (g * f * g⁻¹) (g z) = g (f z) ∧ ((g * f * g⁻¹) (g z) = g z ↔ f z = z)) ∧
    (∀ (K : Type*) [Field K] (f g : Equiv.Perm K) (c k d l : K),
      (∀ x, f x = c * x + k) → (∀ x, g x = d * x + l) →
      ∃ m, ∀ x, (g * f * g⁻¹) x = c * x + m) := by
  refine ⟨fun f g h hf hg hh => ?_, ?_, fun X f g z => ⟨by simp, by simp⟩, ?_⟩
  · have hg' : ∀ x, g⁻¹ x = 2 * x + 3 := by
      intro x
      rw [Equiv.Perm.inv_eq_iff_eq, hg]
      revert x; decide
    have hx : ∀ x, h x = 2 * x + 2 := by
      intro x
      rw [hh, hg', hf, hg]
      revert x; decide
    simp only [hx, hf, hg]
    decide
  · exact ⟨⟨fun x => 2 * x + 1, fun x => 3 * x + 2, by decide, by decide⟩,
      ⟨fun x => 3 * x + 1, fun x => 2 * x + 3, by decide, by decide⟩, fun _ => rfl, fun _ => rfl⟩
  · intro K _ f g c k d l hf hg
    refine ⟨d * k + l - c * l, fun x => ?_⟩
    obtain ⟨y, rfl⟩ := g.surjective x
    have h : g⁻¹ (g y) = y := by simp
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h, hf, hg, hg]
    ring

/-- The even permutations of four things have classes with `1`, `3`, `4` and `4` elements. -/
theorem sizes_a4 : HasClassSizes (alternatingGroup (Fin 4)) ![1, 3, 4, 4] := by
  let c : alternatingGroup (Fin 4) := ⟨[0, 1, 2].formPerm,
    Equiv.Perm.mem_alternatingGroup.2 (by decide +kernel)⟩
  let d : alternatingGroup (Fin 4) := ⟨Equiv.swap 0 1 * Equiv.swap 2 3,
    Equiv.Perm.mem_alternatingGroup.2 (by decide +kernel)⟩
  refine HasClassSizes.of_reps ![1, d, c, c⁻¹] _ ?_ ?_
  · simp only [isConj_iff, ExistsUnique]
    decide +kernel
  · intro i
    simp only [isConj_iff]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    revert i
    decide +kernel

/-- The symmetries of a regular pentagon have classes with `1`, `2`, `2` and `5` elements. -/
theorem sizes_d5 : HasClassSizes (DihedralGroup 5) ![1, 2, 2, 5] := by
  refine HasClassSizes.of_reps ![1, .r 1, .r 2, .sr 0] _ ?_ ?_
  · simp only [isConj_iff, ExistsUnique]
    decide +kernel
  · intro i
    simp only [isConj_iff]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    revert i
    decide +kernel

/-- The symmetries of a square have classes with `1`, `1`, `2`, `2` and `2` elements. -/
theorem sizes_d4 : HasClassSizes (DihedralGroup 4) ![1, 1, 2, 2, 2] := by
  refine HasClassSizes.of_reps ![1, .r 2, .r 1, .sr 0, .sr 1] _ ?_ ?_
  · simp only [isConj_iff, ExistsUnique]
    decide +kernel
  · intro i
    simp only [isConj_iff]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    revert i
    decide +kernel

/-- All permutations of four things have classes with `1`, `3`, `6`, `6` and `8` elements. -/
theorem sizes_s4 : HasClassSizes (Equiv.Perm (Fin 4)) ![1, 3, 6, 6, 8] := by
  refine HasClassSizes.of_reps ![1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 1,
    [0, 1, 2, 3].formPerm, [0, 1, 2].formPerm] _ ?_ ?_
  · simp only [isConj_iff, ExistsUnique]
    decide +kernel
  · intro i
    simp only [isConj_iff]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    revert i
    decide +kernel

/-- Elements `r i` of a finite group that are pairwise not conjugate represent all classes, if the
sizes of their classes add up to the order of the group. -/
theorem HasClassSizes.of_sum {G : Type*} [Group G] [Finite G] {n : ℕ} (r : Fin n → G)
    (s : Fin n → ℕ) (ne : ∀ i j, IsConj (r i) (r j) → i = j)
    (size : ∀ i, Nat.card {g : G // IsConj (r i) g} = s i) (sum : ∑ i, s i = Nat.card G) :
    HasClassSizes G s := by
  let f : (Σ i, {g : G // IsConj (r i) g}) → G := fun p => p.2.1
  have inj : Function.Injective f := by
    rintro ⟨i, g, hg⟩ ⟨j, g', hg'⟩ h
    obtain rfl : g = g' := h
    obtain rfl := ne i j (hg.trans hg'.symm)
    rfl
  have bij : Function.Bijective f := by
    refine (Nat.bijective_iff_injective_and_card f).2 ⟨inj, ?_⟩
    rw [Nat.card_sigma, ← sum]
    exact Finset.sum_congr rfl fun i _ => size i
  refine HasClassSizes.of_reps r s (fun g => ?_) size
  obtain ⟨⟨i, g, hg⟩, rfl⟩ := bij.2 g
  exact ⟨i, hg, fun j hj => ne j i (hj.trans hg.symm)⟩

/-- Invertible matrices with three rows modulo `2`, of the orders `1`, `2`, `7`, `7`, `4` and `3`. -/
def matrices : Fin 6 → GL (Fin 3) (ZMod 2) :=
  ![1,
    ⟨!![1, 1, 0; 0, 1, 0; 0, 0, 1], !![1, 1, 0; 0, 1, 0; 0, 0, 1], by decide, by decide⟩,
    ⟨!![0, 0, 1; 1, 0, 1; 0, 1, 0], !![1, 1, 0; 0, 0, 1; 1, 0, 0], by decide, by decide⟩,
    ⟨!![1, 1, 0; 0, 0, 1; 1, 0, 0], !![0, 0, 1; 1, 0, 1; 0, 1, 0], by decide, by decide⟩,
    ⟨!![1, 1, 0; 0, 1, 1; 0, 0, 1], !![1, 1, 1; 0, 1, 1; 0, 0, 1], by decide, by decide⟩,
    ⟨!![0, 0, 1; 1, 0, 0; 0, 1, 0], !![0, 1, 0; 0, 0, 1; 1, 0, 0], by decide, by decide⟩]

/-- The group of the invertible matrices with three rows modulo `2` has classes with `1`, `21`, `24`,
`24`, `42` and `56` elements. -/
theorem sizes_gl : HasClassSizes (GL (Fin 3) (ZMod 2)) ![1, 21, 24, 24, 42, 56] := by
  have card : Nat.card (GL (Fin 3) (ZMod 2)) = 168 := by
    rw [Matrix.card_GL_field]
    simp [Fin.prod_univ_succ, ZMod.card]
  have com : ∀ i, Nat.card {g : GL (Fin 3) (ZMod 2) // g * matrices i = matrices i * g} =
      ![168, 8, 7, 7, 4, 3] i := by
    intro i
    let e : {g : GL (Fin 3) (ZMod 2) // g * matrices i = matrices i * g} ≃
        {M : Fin 3 → Fin 3 → ZMod 2 // Matrix.of M * (matrices i).1 = (matrices i).1 * Matrix.of M ∧
          M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 +
            M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0 ≠ 0} :=
      { toFun := fun g => ⟨g.1.1, congrArg Units.val g.2, by
          have := (Matrix.isUnit_iff_isUnit_det g.1.1).1 g.1.isUnit
          rw [Matrix.det_fin_three] at this
          exact this.ne_zero⟩
        invFun := fun M => ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of M.1) (by
          rw [Matrix.det_fin_three]; exact M.2.2), Units.ext M.2.1⟩
        left_inv := fun g => Subtype.ext (Units.ext rfl)
        right_inv := fun M => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
    revert i
    decide +kernel
  refine HasClassSizes.of_sum matrices _ (fun i j h => ?_) (fun i => ?_) (by rw [card]; decide)
  · have pow : ∀ n : ℕ, (matrices i).1 ^ n = 1 ↔ (matrices j).1 ^ n = 1 := by
      intro n
      obtain ⟨g, hg⟩ := isConj_iff.1 h
      rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, Units.val_eq_one,
        Units.val_eq_one, ← hg, conj_pow, conj_eq_one_iff]
    have tr : (matrices i).1.trace = (matrices j).1.trace := by
      obtain ⟨g, hg⟩ := isConj_iff.1 h
      rw [← hg, Units.val_mul, Matrix.trace_mul_comm, ← Units.val_mul, ← mul_assoc,
        inv_mul_cancel, one_mul]
    have key : ∀ i j, ((matrices i).1 ^ 2 = 1 ↔ (matrices j).1 ^ 2 = 1) →
        ((matrices i).1 ^ 3 = 1 ↔ (matrices j).1 ^ 3 = 1) →
        ((matrices i).1 ^ 4 = 1 ↔ (matrices j).1 ^ 4 = 1) →
        (matrices i).1.trace = (matrices j).1.trace → i = j := by
      decide +kernel
    exact key i j (pow 2) (pow 3) (pow 4) tr
  · have := class_mul_centralizer (matrices i)
    rw [com, card] at this
    revert this
    generalize Nat.card {g // IsConj (matrices i) g} = m
    fin_cases i <;> simp <;> omega

/-- Drill `possible-class-equations`. The sizes `1, 3, 4, 4` are those of the even permutations of
four things, `1, 2, 2, 5` those of the symmetries of a regular pentagon, and `1, 1, 2, 2, 2` those of
the symmetries of a square. No group has the sizes `1, 1, 6, 6, 6` or `1, 1, 1, 1, 1, 3, 4`.

The reasons are general. In a finite group the size of each class divides the order, and so no class
of a group with `20` elements has `6` elements. (For infinite groups the statement speaks of
`Nat.card`, which is `0` for infinite sets.) A class has one element exactly if it is the class of an
element of the centre, the centre has as many elements as there are such classes, and this number
divides the order. So no group with `12` elements has exactly five classes with one element. -/
theorem possible_class_equations :
    (HasClassSizes (alternatingGroup (Fin 4)) ![1, 3, 4, 4] ∧
      HasClassSizes (DihedralGroup 5) ![1, 2, 2, 5] ∧
      (∀ (G : Type*) [Group G], ¬ HasClassSizes G ![1, 1, 6, 6, 6]) ∧
      (∀ (G : Type*) [Group G], ¬ HasClassSizes G ![1, 1, 1, 1, 1, 3, 4]) ∧
      HasClassSizes (DihedralGroup 4) ![1, 1, 2, 2, 2]) ∧
    (∀ (G : Type*) [Group G] (C : ConjClasses G), Nat.card C.carrier ∣ Nat.card G) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 20 →
      ∀ C : ConjClasses G, Nat.card C.carrier ≠ 6) ∧
    (∀ (G : Type*) [Group G],
      (∀ f : G, Nat.card (ConjClasses.mk f).carrier = 1 ↔ f ∈ Subgroup.center G) ∧
      Nat.card (Subgroup.center G) = Nat.card {C : ConjClasses G // Nat.card C.carrier = 1} ∧
      Nat.card {C : ConjClasses G // Nat.card C.carrier = 1} ∣ Nat.card G) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 12 →
      Nat.card {C : ConjClasses G // Nat.card C.carrier = 1} ≠ 5) := by
  refine ⟨⟨sizes_a4, sizes_d5, ?_, ?_, sizes_d4⟩, fun G _ => class_dvd, ?_,
    fun G _ => ⟨card_one_iff, card_center, ?_⟩, ?_⟩
  · intro G _ h
    have hc := h.card (by decide)
    obtain ⟨e, he⟩ := h
    have := class_dvd (e 2)
    rw [hc, he] at this
    revert this; decide
  · intro G _ h
    have hc := h.card (by decide)
    obtain ⟨e, he⟩ := h
    have h5 : Nat.card {C : ConjClasses G // Nat.card C.carrier = 1} = 5 := by
      rw [← Nat.card_congr (e.subtypeEquiv (p := fun i => ![1, 1, 1, 1, 1, 3, 4] i = 1)
        fun i => by rw [he]), Nat.card_eq_fintype_card]
      decide
    have := Subgroup.card_subgroup_dvd_card (Subgroup.center G)
    rw [card_center, h5, hc] at this
    revert this; decide
  · intro G _ hG C hC
    have := class_dvd C
    rw [hG, hC] at this
    omega
  · rw [← card_center]
    exact Subgroup.card_subgroup_dvd_card _
  · intro G _ hG h5
    have := Subgroup.card_subgroup_dvd_card (Subgroup.center G)
    rw [card_center, h5, hG] at this
    omega

/-! ### What the sizes allow -/

/-- The sums of some of the numbers `s i`, with the first one among them. -/
def sums {n : ℕ} (s : Fin (n + 1) → ℕ) : Finset ℕ :=
  ((Finset.univ : Finset (Finset (Fin (n + 1)))).filter (0 ∈ ·)).image fun S => ∑ i ∈ S, s i

/-- Drill `largest-union`. For every group with the given sizes of classes the largest union that
passes the test, except for the group itself, has `4`, `5`, `12` and `1` elements. All that pass have
`1, 4`, then `1, 5`, then `1, 4, 12`, and then only `1` elements. The last group has no normal
subgroups but the two trivial ones. Such groups exist: the even permutations of four things, the
symmetries of a regular pentagon, all permutations of four things, and the invertible matrices with
three rows modulo `2`.

In every group a normal subgroup is a union of classes, contains the class `{e}`, and has an order
that divides that of the group. A union that passes the test need not be a subgroup, as a cyclic
group with four elements shows. -/
theorem largest_union :
    ((∀ (G : Type*) [Group G], HasClassSizes G ![1, 3, 4, 4] →
        IsGreatest (Passing G) 4 ∧ Passing G = {1, 4}) ∧
      (∀ (G : Type*) [Group G], HasClassSizes G ![1, 2, 2, 5] →
        IsGreatest (Passing G) 5 ∧ Passing G = {1, 5}) ∧
      (∀ (G : Type*) [Group G], HasClassSizes G ![1, 3, 6, 6, 8] →
        IsGreatest (Passing G) 12 ∧ Passing G = {1, 4, 12}) ∧
      (∀ (G : Type*) [Group G], HasClassSizes G ![1, 21, 24, 24, 42, 56] →
        IsGreatest (Passing G) 1 ∧ Passing G = {1} ∧
        ∀ N : Subgroup G, N.Normal → N = ⊥ ∨ N = ⊤)) ∧
    (sums ![1, 3, 4, 4] = {1, 4, 5, 8, 9, 12} ∧
      (sums ![1, 2, 2, 5]).filter (· ∣ 10) = {1, 5, 10} ∧
      (sums ![1, 3, 6, 6, 8]).filter (· ∣ 24) = {1, 4, 12, 24} ∧
      (sums ![1, 21, 24, 24, 42, 56]).filter (· ∣ 168) = {1, 168}) ∧
    (HasClassSizes (alternatingGroup (Fin 4)) ![1, 3, 4, 4] ∧
      HasClassSizes (DihedralGroup 5) ![1, 2, 2, 5] ∧
      HasClassSizes (Equiv.Perm (Fin 4)) ![1, 3, 6, 6, 8] ∧
      HasClassSizes (GL (Fin 3) (ZMod 2)) ![1, 21, 24, 24, 42, 56]) ∧
    (∀ (G : Type*) [Group G] (N : Subgroup G), N.Normal →
      IsUnion (N : Set G) ∧ (ConjClasses.mk (1 : G)).carrier = {1} ∧
      (ConjClasses.mk (1 : G)).carrier ⊆ N ∧ Nat.card N ∣ Nat.card G ∧
      (N ≠ ⊤ → Nat.card N ∈ Passing G)) ∧
    (∃ U : Set (Multiplicative (ZMod 4)), IsUnion U ∧ 1 ∈ U ∧
      Nat.card U ∣ Nat.card (Multiplicative (ZMod 4)) ∧
      ¬ ∃ H : Subgroup (Multiplicative (ZMod 4)), (H : Set (Multiplicative (ZMod 4))) = U) := by
  refine ⟨⟨fun G _ h => ?_, fun G _ h => ?_, fun G _ h => ?_, fun G _ h => ?_⟩,
    by decide +kernel, ⟨sizes_a4, sizes_d5, sizes_s4, sizes_gl⟩, fun G _ N hN => ?_, ?_⟩
  · have e : Passing G = {1, 4} := by
      ext m
      rw [h.mem_passing (by decide) (by decide)]
      constructor
      · rintro ⟨S, h1, h2, rfl, h3⟩; revert S; decide +kernel
      · rintro (rfl | rfl)
        · exact ⟨{0}, by decide +kernel⟩
        · exact ⟨{0, 1}, by decide +kernel⟩
    exact ⟨by rw [e]; simp [IsGreatest, upperBounds], e⟩
  · have e : Passing G = {1, 5} := by
      ext m
      rw [h.mem_passing (by decide) (by decide)]
      constructor
      · rintro ⟨S, h1, h2, rfl, h3⟩; revert S; decide +kernel
      · rintro (rfl | rfl)
        · exact ⟨{0}, by decide +kernel⟩
        · exact ⟨{0, 1, 2}, by decide +kernel⟩
    exact ⟨by rw [e]; simp [IsGreatest, upperBounds], e⟩
  · have e : Passing G = {1, 4, 12} := by
      ext m
      rw [h.mem_passing (by decide) (by decide)]
      constructor
      · rintro ⟨S, h1, h2, rfl, h3⟩; revert S; decide +kernel
      · rintro (rfl | rfl | rfl)
        · exact ⟨{0}, by decide +kernel⟩
        · exact ⟨{0, 1}, by decide +kernel⟩
        · exact ⟨{0, 1, 4}, by decide +kernel⟩
    exact ⟨by rw [e]; simp [IsGreatest, upperBounds], e⟩
  · have e : Passing G = {1} := by
      ext m
      rw [h.mem_passing (by decide) (by decide)]
      constructor
      · rintro ⟨S, h1, h2, rfl, h3⟩; revert S; decide +kernel
      · rintro rfl
        exact ⟨{0}, by decide +kernel⟩
    refine ⟨by rw [e]; simp [IsGreatest, upperBounds], e, fun N hN => ?_⟩
    by_cases ht : N = ⊤
    · exact Or.inr ht
    · have := normal_passing N hN ht
      rw [e] at this
      exact Or.inl (Subgroup.card_eq_one.1 this)
  · obtain ⟨h1, h2, h3⟩ := normal_isUnion N hN
    exact ⟨h1, h2, h3, Subgroup.card_subgroup_dvd_card N, normal_passing N hN⟩
  · refine ⟨{1, Multiplicative.ofAdd 1}, ⟨ConjClasses.mk '' {1, Multiplicative.ofAdd 1}, ?_⟩,
      by simp, ?_, ?_⟩
    · ext g
      simp only [Set.mem_iUnion, ConjClasses.mem_carrier_iff_mk_eq, exists_prop, exists_eq_right',
        Set.mem_image, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff_eq, exists_eq_right]
    · rw [Nat.card_coe_set_eq, Set.ncard_pair (by decide), Nat.card_eq_fintype_card]
      decide
    · rintro ⟨H, hH⟩
      have h1 : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 4)) ∈ (H : Set _) := by simp [hH]
      have h2 := H.mul_mem h1 h1
      rw [← SetLike.mem_coe, hH] at h2
      revert h2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      decide

/-! ### Same look, different class -/

/-- The factors of the drill `conjugate-shifts`. -/
abbrev factors : Finset (ZMod 11) := {1, 3, 4, 5, 9}

/-- The group of the maps `x ↦ cx + d` modulo `11` in which `c` is `1`, `3`, `4`, `5` or `9`. -/
def Maps : Subgroup (Equiv.Perm (ZMod 11)) where
  carrier := {g | ∃ c ∈ factors, ∃ d, ∀ x, g x = c * x + d}
  one_mem' := ⟨1, by decide, 0, by simp⟩
  mul_mem' := by
    rintro a b ⟨c, hc, d, ha⟩ ⟨c', hc', d', hb⟩
    refine ⟨c * c', ?_, c * d' + d, fun x => by rw [Equiv.Perm.mul_apply, hb, ha]; ring⟩
    have : ∀ c ∈ factors, ∀ c' ∈ factors, c * c' ∈ factors := by decide
    exact this c hc c' hc'
  inv_mem' := by
    rintro a ⟨c, hc, d, ha⟩
    have : ∀ c ∈ factors, ∃ c' ∈ factors, c * c' = 1 := by decide
    obtain ⟨c', hc', h⟩ := this c hc
    refine ⟨c', hc', -(c' * d), fun x => ?_⟩
    rw [Equiv.Perm.inv_eq_iff_eq, ha]
    linear_combination (d - x) * h

/-- The map `x ↦ cx + d` for a factor `c`, as an element of the group. -/
theorem exists_map (c : ZMod 11) (hc : c ∈ factors) (d : ZMod 11) :
    ∃ g : Maps, ∀ x, g.1 x = c * x + d := by
  have : ∀ c ∈ factors, ∃ c' ∈ factors, c' * c = 1 := by decide
  obtain ⟨c', -, h⟩ := this c hc
  exact ⟨⟨⟨fun x => c * x + d, fun x => c' * (x - d),
    fun x => by linear_combination x * h, fun x => by linear_combination (x - d) * h⟩,
    c, hc, d, fun _ => rfl⟩, fun _ => rfl⟩

/-- The shift `x ↦ x + k`. -/
def shift (k : ZMod 11) : Maps := ⟨Equiv.addRight k, 1, by decide, k, fun x => by simp⟩

theorem shift_apply (k x : ZMod 11) : (shift k).1 x = x + k := rfl

/-- If `g` has the factor `c`, then `g tₖ g⁻¹` is the shift by `ck`. -/
theorem conj_shift (g : Maps) (c d : ZMod 11) (hg : ∀ x, g.1 x = c * x + d) (k : ZMod 11) :
    g * shift k * g⁻¹ = shift (c * k) := by
  rw [mul_inv_eq_iff_eq_mul]
  refine Subtype.ext (Equiv.ext fun x => ?_)
  simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply, shift_apply, hg]
  ring

/-- The class of the shift by `k` consists of the shifts by `ck` for the five factors `c`. -/
theorem isConj_shift (k : ZMod 11) (h : Maps) :
    IsConj (shift k) h ↔ ∃ c ∈ factors, h = shift (c * k) := by
  rw [isConj_iff]
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨c, hc, d, hg⟩ := g.2
    exact ⟨c, hc, conj_shift g c d hg k⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨g, hg⟩ := exists_map c hc 0
    exact ⟨g, conj_shift g c 0 hg k⟩

theorem shift_injective : Function.Injective shift := by
  intro j k h
  have := congrArg (fun g : Maps => g.1 0) h
  simpa [shift_apply] using this

/-- Drill `conjugate-shifts`. In the group of the maps `x ↦ cx + d` modulo `11` with the factors
`1, 3, 4, 5, 9` the shifts by `3`, `5` and `9` are conjugate to the shift by `1`, and those by `2` and
`10` are not. If `g` has the factor `c`, then `g t₁ g⁻¹` is the shift by `c`. The class of the shift by
`1` consists of the shifts by `1, 3, 4, 5, 9`, and the shifts by `2, 6, 7, 8, 10` form another class.
The shift by `10 = -1` is the inverse of the shift by `1`. -/
theorem conjugate_shifts :
    (¬ IsConj (shift 1) (shift 2) ∧ IsConj (shift 1) (shift 3) ∧ IsConj (shift 1) (shift 5) ∧
      ¬ IsConj (shift 1) (shift 10) ∧ IsConj (shift 1) (shift 9)) ∧
    (∀ g : Equiv.Perm (ZMod 11), g ∈ Maps ↔
      ∃ c, (c = 1 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 9) ∧ ∃ d, ∀ x, g x = c * x + d) ∧
    (∀ k x, (shift k).1 x = x + k) ∧
    (∀ (g : Maps) (c d : ZMod 11), (∀ x, g.1 x = c * x + d) →
      g * shift 1 * g⁻¹ = shift c) ∧
    (∀ h : Maps, IsConj (shift 1) h ↔
      ∃ k ∈ ({1, 3, 4, 5, 9} : Finset (ZMod 11)), h = shift k) ∧
    (∀ h : Maps, IsConj (shift 2) h ↔
      ∃ k ∈ ({2, 6, 7, 8, 10} : Finset (ZMod 11)), h = shift k) ∧
    ((10 : ZMod 11) = -1 ∧ shift 10 = (shift 1)⁻¹) := by
  have key : ∀ j k, IsConj (shift j) (shift k) ↔ ∃ c ∈ factors, k = c * j := by
    intro j k
    simp only [isConj_shift, shift_injective.eq_iff]
  refine ⟨?_, fun g => ?_, shift_apply, fun g c d hg => ?_, fun h => ?_, fun h => ?_,
    by decide, ?_⟩
  · simp only [key]; decide
  · change (∃ c ∈ factors, _) ↔ _
    simp only [factors, Finset.mem_insert, Finset.mem_singleton]
  · rw [conj_shift g c d hg, mul_one]
  · simp only [isConj_shift, mul_one]
  · rw [isConj_shift]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨c * 2, by revert c; decide, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      have : ∀ k ∈ ({2, 6, 7, 8, 10} : Finset (ZMod 11)), ∃ c ∈ factors, k = c * 2 := by decide
      obtain ⟨c, hc, rfl⟩ := this k hk
      exact ⟨c, hc, rfl⟩
  · rw [eq_inv_iff_mul_eq_one]
    refine Subtype.ext (Equiv.ext fun x => ?_)
    simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply, shift_apply, Subgroup.coe_one,
      Equiv.Perm.one_apply, add_assoc]
    rw [show (1 : ZMod 11) + 10 = 0 by decide, add_zero]

/-! ### From sizes to commuting elements -/

/-- If as many elements commute with `f` as `f` has powers, then only the powers commute with
it. -/
theorem only_powers {G : Type*} [Group G] [Finite G] (f : G)
    (h : Nat.card {g : G // g * f = f * g} = orderOf f) (g : G) :
    g * f = f * g ↔ ∃ n : ℤ, g = f ^ n := by
  have le : Subgroup.zpowers f ≤ Subgroup.centralizer {f} := by
    rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_singleton_iff]
  have hc : Nat.card (Subgroup.centralizer {f}) = Nat.card (Subgroup.zpowers f) := by
    rw [Nat.card_zpowers, ← h]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by
      rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq])
  have := Subgroup.eq_of_le_of_card_ge le hc.le
  rw [← commute_iff_eq, ← Subgroup.mem_centralizer_singleton_iff, ← this, Subgroup.mem_zpowers_iff]
  exact exists_congr fun n => eq_comm

/-- Drill `how-many-commute`. The group of all permutations of five things has `120` elements, and
`12`, `6`, `8` and `5` of them commute with `(1 2)`, `(1 2 3)(4 5)`, `(1 2)(3 4)` and `(1 2 3 4 5)`.
Two permutations of five things are conjugate exactly if their cycles have the same lengths. The
four classes have `10`, `20`, `15` and `24` elements, and in every group the size of the class of
`f`, times the number of elements that commute with `f`, is the order of the group. Only the powers of
`(1 2 3)(4 5)` commute with it, and the same holds for `(1 2 3 4 5)`. For the other two it is false. -/
theorem how_many_commute :
    let a : Equiv.Perm (Fin 5) := Equiv.swap 0 1
    let b : Equiv.Perm (Fin 5) := [0, 1, 2].formPerm * Equiv.swap 3 4
    let c : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 2 3
    let d : Equiv.Perm (Fin 5) := [0, 1, 2, 3, 4].formPerm
    (Nat.card (Equiv.Perm (Fin 5)) = 120 ∧
      Nat.card {g // g * a = a * g} = 12 ∧ Nat.card {g // g * b = b * g} = 6 ∧
      Nat.card {g // g * c = c * g} = 8 ∧ Nat.card {g // g * d = d * g} = 5) ∧
    (∀ f h : Equiv.Perm (Fin 5), IsConj f h ↔ f.cycleType = h.cycleType) ∧
    (Nat.card {h // IsConj a h} = 10 ∧ Nat.card {h // IsConj b h} = 20 ∧
      Nat.card {h // IsConj c h} = 15 ∧ Nat.card {h // IsConj d h} = 24) ∧
    (∀ (G : Type*) [Group G] (f : G),
      Nat.card {h : G // IsConj f h} * Nat.card {g : G // g * f = f * g} = Nat.card G) ∧
    ((∀ g, g * b = b * g ↔ ∃ n : ℤ, g = b ^ n) ∧ (∀ g, g * d = d * g ↔ ∃ n : ℤ, g = d ^ n) ∧
      (¬ ∀ g, g * a = a * g ↔ ∃ n : ℤ, g = a ^ n) ∧
      (¬ ∀ g, g * c = c * g ↔ ∃ n : ℤ, g = c ^ n)) := by
  intro a b c d
  have com : Nat.card {g // g * a = a * g} = 12 ∧ Nat.card {g // g * b = b * g} = 6 ∧
      Nat.card {g // g * c = c * g} = 8 ∧ Nat.card {g // g * d = d * g} = 5 := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide +kernel
  have c120 : Nat.card (Equiv.Perm (Fin 5)) = 120 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
  have size : ∀ {f : Equiv.Perm (Fin 5)} {k l : ℕ}, Nat.card {g // g * f = f * g} = k →
      l * k = 120 → 0 < k → Nat.card {h // IsConj f h} = l := by
    intro f k l hk hl pos
    have := class_mul_centralizer f
    rw [hk, c120, ← hl] at this
    exact Nat.eq_of_mul_eq_mul_right pos this
  obtain ⟨ha, hb, hc, hd⟩ := com
  have ob : orderOf b = 6 :=
    (orderOf_eq_iff (by norm_num)).2 ⟨by decide +kernel, by decide +kernel⟩
  have od : orderOf d = 5 :=
    (orderOf_eq_iff (by norm_num)).2 ⟨by decide +kernel, by decide +kernel⟩
  have few : ∀ f : Equiv.Perm (Fin 5), f ^ 2 = 1 → ∀ n : ℤ, f ^ n = 1 ∨ f ^ n = f := by
    intro f hf n
    rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
    · left; rw [zpow_mul]; simp [hf]
    · right; rw [zpow_add, zpow_mul]; simp [hf]
  refine ⟨⟨c120, ha, hb, hc, hd⟩, fun f h => Equiv.Perm.isConj_iff_cycleType_eq,
    ⟨size ha rfl (by norm_num), size hb rfl (by norm_num), size hc rfl (by norm_num),
      size hd rfl (by norm_num)⟩, fun G _ f => class_mul_centralizer f,
    only_powers b (hb.trans ob.symm), only_powers d (hd.trans od.symm), fun h => ?_, fun h => ?_⟩
  · obtain ⟨n, hn⟩ := (h (Equiv.swap 2 3)).1 (by decide +kernel)
    rcases few a (by decide +kernel) n with e | e <;> rw [e] at hn <;> revert hn <;>
      decide +kernel
  · obtain ⟨n, hn⟩ := (h (Equiv.swap 0 1)).1 (by decide +kernel)
    rcases few c (by decide +kernel) n with e | e <;> rw [e] at hn <;> revert hn <;>
      decide +kernel

/-- Drill `conjugate-in-the-smaller-group`. `(1 2 3)` and `(1 3 2)` are conjugate in the group of all
permutations of four things, but not in the group of the even ones. The `g` with
`g(1 2 3)g⁻¹ = (1 3 2)` are exactly `(2 3)`, `(1 2)` and `(1 3)`; they leave `4` in its place and are
odd. Among five things `(2 3)(4 5)` is even and carries `(1 2 3)` to `(1 3 2)`, and so the two are
conjugate in the group of the even permutations of five things. -/
theorem conjugate_in_the_smaller_group :
    (IsConj ([0, 1, 2].formPerm : Equiv.Perm (Fin 4)) [0, 2, 1].formPerm ∧
      ∀ a b : alternatingGroup (Fin 4), a.1 = [0, 1, 2].formPerm → b.1 = [0, 2, 1].formPerm →
        ¬ IsConj a b) ∧
    (∀ g : Equiv.Perm (Fin 4),
      (g * [0, 1, 2].formPerm * g⁻¹ = [0, 2, 1].formPerm ↔
        g = Equiv.swap 1 2 ∨ g = Equiv.swap 0 1 ∨ g = Equiv.swap 0 2) ∧
      (g * [0, 1, 2].formPerm * g⁻¹ = [0, 2, 1].formPerm →
        g 3 = 3 ∧ Equiv.Perm.sign g = -1)) ∧
    ((∃ a : alternatingGroup (Fin 4), a.1 = [0, 1, 2].formPerm) ∧
      ∃ b : alternatingGroup (Fin 4), b.1 = [0, 2, 1].formPerm) ∧
    (∃ a b g : alternatingGroup (Fin 5), a.1 = [0, 1, 2].formPerm ∧ b.1 = [0, 2, 1].formPerm ∧
      g.1 = Equiv.swap 1 2 * Equiv.swap 3 4 ∧ g * a * g⁻¹ = b ∧ IsConj a b) := by
  have key : ∀ g : Equiv.Perm (Fin 4),
      (g * [0, 1, 2].formPerm * g⁻¹ = [0, 2, 1].formPerm ↔
        g = Equiv.swap 1 2 ∨ g = Equiv.swap 0 1 ∨ g = Equiv.swap 0 2) ∧
      (g * [0, 1, 2].formPerm * g⁻¹ = [0, 2, 1].formPerm →
        g 3 = 3 ∧ Equiv.Perm.sign g = -1) := by
    decide +kernel
  refine ⟨⟨isConj_iff.2 ⟨Equiv.swap 1 2, by decide +kernel⟩, fun a b ha hb h => ?_⟩, key,
    ⟨⟨⟨_, Equiv.Perm.mem_alternatingGroup.2 (by decide +kernel)⟩, rfl⟩,
      ⟨⟨_, Equiv.Perm.mem_alternatingGroup.2 (by decide +kernel)⟩, rfl⟩⟩, ?_⟩
  · obtain ⟨g, hg⟩ := isConj_iff.1 h
    have := ((key g.1).2 (by rw [← ha, ← hb, ← hg]; rfl)).2
    rw [Equiv.Perm.mem_alternatingGroup.1 g.2] at this
    revert this; decide
  · let a : alternatingGroup (Fin 5) := ⟨[0, 1, 2].formPerm,
      Equiv.Perm.mem_alternatingGroup.2 (by decide +kernel)⟩
    let b : alternatingGroup (Fin 5) := ⟨[0, 2, 1].formPerm,
      Equiv.Perm.mem_alternatingGroup.2 (by decide +kernel)⟩
    let g : alternatingGroup (Fin 5) := ⟨Equiv.swap 1 2 * Equiv.swap 3 4,
      Equiv.Perm.mem_alternatingGroup.2 (by decide +kernel)⟩
    have e : g * a * g⁻¹ = b := Subtype.ext (by decide +kernel)
    exact ⟨a, b, g, rfl, rfl, rfl, e, isConj_iff.2 ⟨g, e⟩⟩

end Arche.Drills.Items.FewPoints
