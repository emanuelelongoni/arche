import Mathlib
import Arche.Lessons.Cosets.Conjugation
import Arche.Lessons.Cosets.NormalSubgroups
import Arche.Lessons.Foundations.GeneratedSubgroup

namespace Arche.Lessons.Cosets.CentreAndCentralisers

open Subgroup

variable {G : Type*} [Group G]

-- grp.cosets.centraliser.proof-subgroup-test
def pointCentraliserByClosure (x : G) : Subgroup G where
  carrier := {g | g * x = x * g}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change a * x = x * a at ha
    change b * x = x * b at hb
    change a * b * x = x * (a * b)
    calc
      a * b * x = a * (b * x) := mul_assoc a b x
      _ = a * (x * b) := congrArg (a * ·) hb
      _ = (a * x) * b := (mul_assoc a x b).symm
      _ = (x * a) * b := congrArg (· * b) ha
      _ = x * (a * b) := mul_assoc x a b
  inv_mem' {a} ha := by
    change a * x = x * a at ha
    change a⁻¹ * x = x * a⁻¹
    calc
      a⁻¹ * x = a⁻¹ * (x * a) * a⁻¹ := by group
      _ = a⁻¹ * (a * x) * a⁻¹ := by rw [ha]
      _ = x * a⁻¹ := by group

theorem pointCentraliserByClosureAgrees (x : G) : pointCentraliserByClosure x = centralizer ({x} : Set G) := by
  ext g
  exact ⟨fun h => mem_centralizer_singleton_iff.mpr h,
    fun h => mem_centralizer_singleton_iff.mp h⟩

theorem centraliserAsIntersection (S : Set G) :
    centralizer S = ⨅ x ∈ S, pointCentraliserByClosure x := by
  ext g
  simp only [mem_centralizer_iff, mem_iInf]
  exact ⟨fun h x hx => (h x hx).symm, fun h x hx => (h x hx).symm⟩

theorem pointCentraliserInSubgroup (H : Subgroup G) (x : H) :
    centralizer ({x} : Set H) = (centralizer ({x.val} : Set G)).comap H.subtype := by
  ext h
  rw [mem_centralizer_singleton_iff, mem_comap, mem_centralizer_singleton_iff]
  exact ⟨fun eq => congrArg Subtype.val eq, fun eq => Subtype.ext eq⟩

theorem centraliserOfClosureByLeastSubgroup (S : Set G) :
    centralizer (closure S : Set G) = centralizer S := by
  apply le_antisymm (centralizer_le Subgroup.subset_closure)
  intro g hg
  have incl : S ⊆ centralizer ({g} : Set G) := by
    intro x hx
    exact mem_centralizer_singleton_iff.mpr ((mem_centralizer_iff.mp hg) x hx)
  have gen : closure S ≤ centralizer ({g} : Set G) := closure_le _ |>.mpr incl
  exact mem_centralizer_iff.mpr fun x hx => mem_centralizer_singleton_iff.mp (gen hx)

private theorem commutesIffConjugationFixes (x g : G) :
    g ∈ centralizer ({x} : Set G) ↔ MulAut.conj g x = x := by
  rw [mem_centralizer_singleton_iff, MulAut.conj_apply, mul_inv_eq_iff_eq_mul, commute_iff_eq]

-- grp.cosets.centraliser.proof-fixed-points-of-conjugation
def pointCentraliserByFixedConjugations (x : G) : Subgroup G where
  carrier := {g | MulAut.conj g x = x}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change MulAut.conj a x = x at ha
    change MulAut.conj b x = x at hb
    change MulAut.conj (a * b) x = x
    rw [map_mul, MulAut.mul_apply, hb, ha]
  inv_mem' {a} ha := by
    change MulAut.conj a x = x at ha
    change MulAut.conj a⁻¹ x = x
    have eq := congrArg (MulAut.conj a⁻¹) ha
    rwa [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply, eq_comm] at eq

theorem pointCentraliserByFixedConjugationsAgrees (x : G) :
    pointCentraliserByFixedConjugations x = centralizer ({x} : Set G) := by
  ext g
  exact (commutesIffConjugationFixes x g).symm

-- grp.cosets.centre.proof-subgroup-test-then-conjugate
theorem centrePropertiesByCommuting (H : Subgroup G) (central : H ≤ center G) :
    (∀ a b : center G, a * b = b * a) ∧ H.Normal ∧
    (center G = ⊤ ↔ ∀ a b : G, a * b = b * a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    exact Subtype.ext ((mem_center_iff.mp a.property b.val).symm)
  · constructor
    intro h hh g
    have move : g * h = h * g := mem_center_iff.mp (central hh) g
    rw [move, mul_inv_cancel_right]
    exact hh
  · constructor
    · intro full a b
      exact mem_center_iff.mp (by rw [full]; exact mem_top b : b ∈ center G) a
    · intro comm
      exact top_unique fun a _ => mem_center_iff.mpr (fun b => comm b a)

theorem centreAsSingletonConjugacyClasses (z : G) :
    z ∈ center G ↔ Set.range (fun g : G => g * z * g⁻¹) = {z} := by
  constructor
  · intro hz
    ext x
    constructor
    · rintro ⟨g, rfl⟩
      change g * z * g⁻¹ ∈ ({z} : Set G)
      rw [Set.mem_singleton_iff, mem_center_iff.mp hz g, mul_inv_cancel_right]
    · intro hx
      rw [Set.mem_singleton_iff] at hx
      exact ⟨1, by simp [hx]⟩
  · intro h
    apply mem_center_iff.mpr
    intro g
    have eq : g * z * g⁻¹ ∈ ({z} : Set G) := h ▸ Set.mem_range_self g
    exact mul_inv_eq_iff_eq_mul.mp (Set.mem_singleton_iff.mp eq)

-- grp.cosets.centre-from-generators.proof-centraliser-of-generated-subgroup
theorem centreByCentraliserOfGeneratedSubgroup (S : Set G) (gen : closure S = ⊤) :
    centralizer S = center G := by
  rw [← centraliserOfClosureByLeastSubgroup S, gen]
  exact centralizer_univ

-- grp.cosets.centre-from-generators.proof-induction-on-word-length
theorem centreByInductionOnGeneratingWords (S : Set G) (gen : closure S = ⊤) :
    centralizer S = center G := by
  apply le_antisymm _ (center_le_centralizer S)
  intro z hz
  have letter (s : G) (hs : s ∈ S) : Commute s z := mem_centralizer_iff.mp hz s hs
  apply mem_center_iff.mpr
  intro g
  exact Foundations.GeneratedSubgroup.commuteWithClosureByWords S z letter g (gen.symm ▸ mem_top g)

section

open Subgroup

variable {G : Type*} [Group G]

private theorem conjugatesEqualExactlyOnCentraliserCoset (x g h : G) :
    g * x * g⁻¹ = h * x * h⁻¹ ↔ g⁻¹ * h ∈ centralizer ({x} : Set G) := by
  rw [commutesIffConjugationFixes, MulAut.conj_apply]
  have regroup : g⁻¹ * (h * x * h⁻¹) * g = (g⁻¹ * h) * x * (g⁻¹ * h)⁻¹ := by group
  constructor
  · intro eq
    rw [← regroup, ← eq]
    group
  · intro eq
    calc
      g * x * g⁻¹ = g * ((g⁻¹ * h) * x * (g⁻¹ * h)⁻¹) * g⁻¹ := by rw [eq]
      _ = h * x * h⁻¹ := by rw [← regroup]; group

-- grp.cosets.class-size-is-index.proof-coset-bijection
noncomputable def classCosetBijectionByConjugation (x : G) :
    G ⧸ centralizer ({x} : Set G) ≃ Set.range (fun g : G => g * x * g⁻¹) :=
  Equiv.ofBijective
    (Quotient.lift (fun g : G => ⟨g * x * g⁻¹, g, rfl⟩) (fun g h eq => Subtype.ext
      ((conjugatesEqualExactlyOnCentraliserCoset x g h).mpr (QuotientGroup.eq.mp (Quotient.sound eq)))))
    ⟨fun q r => Quotient.inductionOn₂ q r fun g h equality =>
      QuotientGroup.eq.mpr ((conjugatesEqualExactlyOnCentraliserCoset x g h).mp
        (congrArg Subtype.val equality)),
      fun ⟨_, g, eq⟩ => ⟨QuotientGroup.mk g, Subtype.ext eq⟩⟩

-- grp.cosets.class-size-is-index.proof-orbit-stabiliser
noncomputable def classCosetBijectionByOrbitStabiliser (x : G) :
    G ⧸ centralizer ({x} : Set G) ≃ Set.range (fun g : G => g * x * g⁻¹) :=
  (Conjugation.conjugationOrbitClassEquivCentralizerCosets x).symm

theorem finiteClassExactlyFiniteCentraliserIndex (x : G) :
    Finite (Set.range fun g : G => g * x * g⁻¹) ↔ (centralizer ({x} : Set G)).FiniteIndex := by
  rw [finiteIndex_iff_finite_quotient]
  constructor
  · intro h
    let := h
    exact Finite.of_equiv _ (classCosetBijectionByConjugation x).symm
  · intro h
    let := h
    exact Finite.of_equiv _ (classCosetBijectionByConjugation x)

theorem classSizeByCosetCount [Finite G] (x : G) :
    Nat.card (Set.range fun g : G => g * x * g⁻¹) =
      Nat.card G / Nat.card (centralizer ({x} : Set G)) ∧
    Nat.card (Set.range fun g : G => g * x * g⁻¹) ∣ Nat.card G := by
  let C := centralizer ({x} : Set G)
  have size : C.index = Nat.card (Set.range fun g : G => g * x * g⁻¹) :=
    Nat.card_congr (classCosetBijectionByConjugation x)
  have count := C.index_mul_card
  rw [← size, ← count]
  exact ⟨(Nat.mul_div_cancel _ Nat.card_pos).symm, dvd_mul_right _ _⟩

-- grp.cosets.centraliser-of-conjugate.proof-conjugate-the-condition
theorem centraliserOfConjugateByTransport (g x : G) :
    centralizer ({MulAut.conj g x} : Set G) =
      Conjugation.conjugateSubgroupByImage g (centralizer ({x} : Set G)) := by
  ext w
  constructor
  · intro hw
    let c := MulAut.conj g
    have commute := mem_centralizer_singleton_iff.mp hw
    have comm := commute.map c.symm.toMonoidHom
    refine ⟨c.symm w, mem_centralizer_singleton_iff.mpr ?_, c.apply_symm_apply w⟩
    change Commute (c.symm w) (c.symm (c x)) at comm
    rwa [c.symm_apply_apply] at comm
  · rintro ⟨w, hw, rfl⟩
    exact mem_centralizer_singleton_iff.mpr
      ((mem_centralizer_singleton_iff.mp hw).map (MulAut.conj g).toMonoidHom)

private theorem centraliserAsIndexedIntersection (S : Set G) :
    centralizer S = ⨅ x : S, centralizer ({x.val} : Set G) := by
  ext g
  simp only [mem_iInf, mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  exact ⟨fun h x => h x.val x.property, fun h x hx => h ⟨x, hx⟩⟩

theorem centraliserOfConjugateSetByIntersections (g : G) (S : Set G) :
    centralizer ((MulAut.conj g) '' S) =
      Conjugation.conjugateSubgroupByImage g (centralizer S) := by
  have indexed : centralizer ((MulAut.conj g) '' S) =
      ⨅ x : S, centralizer ({MulAut.conj g x.val} : Set G) := by
    ext y
    simp only [mem_iInf, mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
    exact ⟨fun h x => h _ ⟨x, x.property, rfl⟩, by
      intro h _ hx
      obtain ⟨x, hx, rfl⟩ := hx
      exact h ⟨x, hx⟩⟩
  rw [indexed, centraliserAsIndexedIntersection,
    Conjugation.conjugationOfIntersectionsByImage]
  exact congrArg iInf (funext fun x => centraliserOfConjugateByTransport g x.val)

-- grp.cosets.centraliser-sandwich.proof-x-commutes-with-itself
theorem centraliserContainsCentreAndPoint (x : G) :
    closure ((center G : Set G) ∪ {x}) ≤ centralizer ({x} : Set G) := by
  apply (closure_le _).mpr
  intro z hz
  rcases hz with centre | single
  · exact center_le_centralizer _ centre
  · rw [Set.mem_singleton_iff] at single
    subst z
    exact mem_centralizer_singleton_iff.mpr (Commute.refl x)

theorem centraliserWholeExactlyForCentralPoint (x : G) :
    centralizer ({x} : Set G) = ⊤ ↔ x ∈ center G := by
  constructor
  · intro h
    exact mem_center_iff.mpr fun g =>
      (mem_centralizer_singleton_iff.mp (h.symm ▸ mem_top g)).eq
  · intro h
    exact top_unique fun g _ => mem_centralizer_singleton_iff.mpr (mem_center_iff.mp h g)

theorem centraliserStrictlyBetweenForNoncentralPoint (x : G) (noncentral : x ∉ center G) :
    center G < centralizer ({x} : Set G) ∧ centralizer ({x} : Set G) < ⊤ := by
  have fixed : x ∈ centralizer ({x} : Set G) := mem_centralizer_singleton_iff.mpr (Commute.refl x)
  exact ⟨lt_of_le_of_ne (center_le_centralizer _) (fun e => noncentral (e.symm ▸ fixed)),
    lt_top_iff_ne_top.mpr (fun e => noncentral ((centraliserWholeExactlyForCentralPoint x).mp e))⟩

theorem noncommutativeCentralisersStrictlyContainCentre (x : G)
    (nonabelian : ¬ ∀ a b : G, a * b = b * a) : center G < centralizer ({x} : Set G) := by
  by_cases central : x ∈ center G
  · rw [(centraliserWholeExactlyForCentralPoint x).mpr central]
    exact lt_top_iff_ne_top.mpr (fun e => nonabelian ((centrePropertiesByCommuting (center G) le_rfl).2.2.mp e))
  · exact (centraliserStrictlyBetweenForNoncentralPoint x central).1

-- grp.cosets.maximal-abelian-self-centralising.proof-adjoin-a-commuting-element
def IsMaximalAbelian (A : Subgroup G) : Prop :=
  IsMulCommutative A ∧ ∀ B : Subgroup G, IsMulCommutative B → A ≤ B → B = A

theorem maximalAbelianExactlySelfCentralising (A : Subgroup G) :
    IsMaximalAbelian A ↔ centralizer (A : Set G) = A := by
  constructor
  · rintro ⟨ab, maximal⟩
    let : IsMulCommutative A := ab
    have incl : A ≤ centralizer (A : Set G) := le_centralizer A
    apply le_antisymm _ incl
    intro y hy
    by_contra outside
    let T := (A : Set G) ∪ {y}
    let B := closure T
    have genCentral : centralizer (B : Set G) = centralizer T :=
      centraliserOfClosureByLeastSubgroup T
    have Tpair : T ⊆ centralizer T := by
      intro u hu
      apply mem_centralizer_iff.mpr
      intro v hv
      rcases hu with au | uy <;> rcases hv with av | vy
      · exact mem_centralizer_iff.mp (incl au) v av
      · rw [Set.mem_singleton_iff] at vy
        rw [vy]
        exact (mem_centralizer_iff.mp hy u au).symm
      · rw [Set.mem_singleton_iff] at uy
        rw [uy]
        exact mem_centralizer_iff.mp hy v av
      · rw [Set.mem_singleton_iff] at uy vy
        rw [uy, vy]
    have bC : B ≤ centralizer (B : Set G) :=
      (closure_le _).mpr (genCentral.symm ▸ Tpair)
    have Ba : IsMulCommutative B := le_centralizer_iff_isMulCommutative.mp bC
    have inside : A ≤ B := fun a ha => Subgroup.subset_closure (Or.inl ha : a ∈ T)
    have witness : y ∈ B := Subgroup.subset_closure (Or.inr (by simp) : y ∈ T)
    exact outside (maximal B Ba inside ▸ witness)
  · intro eq
    have incl : A ≤ centralizer (A : Set G) := eq.symm ▸ le_rfl
    refine ⟨le_centralizer_iff_isMulCommutative.mp incl, ?_⟩
    intro B comm contains
    let : IsMulCommutative B := comm
    have BC : B ≤ centralizer (B : Set G) := le_centralizer B
    exact le_antisymm (eq ▸ BC.trans (centralizer_le contains)) contains

theorem maximalAbelianContainsCentre (A : Subgroup G) (maximal : IsMaximalAbelian A) :
    center G ≤ A := (maximalAbelianExactlySelfCentralising A).mp maximal ▸ center_le_centralizer _

end

section

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

-- Exercise 12: isolate the extra premise used in steps (3) and (6).
theorem centreExercise12Computation (x c g : G) (commutes : Commute c x) :
    (g * c * g⁻¹)⁻¹ = g * c⁻¹ * g⁻¹ ∧
    (g * c * g⁻¹) * x * (g * c * g⁻¹)⁻¹ =
      g * c * (g⁻¹ * x * g) * c⁻¹ * g⁻¹ ∧
    (g⁻¹ * x * g = x → (g * c * g⁻¹) * x * (g * c * g⁻¹)⁻¹ = x) := by
  refine ⟨by group, by group, fun h => ?_⟩
  have move : c * x * c⁻¹ = x := mul_inv_eq_iff_eq_mul.mpr commutes.eq
  calc
    _ = g * (c * (g⁻¹ * x * g) * c⁻¹) * g⁻¹ := by group
    _ = g * x * g⁻¹ := by rw [h, move]
    _ = g * (g⁻¹ * x * g) * g⁻¹ := by rw [h]
    _ = x := by group

theorem centreExercise12FalseStepWitness :
    let x := Equiv.swap (0 : Fin 3) 1
    let g := Equiv.swap (0 : Fin 3) 2
    g⁻¹ * x * g ≠ x ∧ g * x * g⁻¹ = Equiv.swap (1 : Fin 3) 2 ∧
      ¬ Commute (g * x * g⁻¹) x := by
  dsimp only
  simp only [commute_iff_eq]
  decide

-- Exercise 13: the steps through the coset relation give the actual bijection.
theorem centreExercise13CosetCounting (x : G) :
    Nat.card (Set.range fun g : G => g * x * g⁻¹) =
      (centralizer ({x} : Set G)).index :=
  Nat.card_congr (classCosetBijectionByConjugation x).symm

-- Exercise 14: a noncentral element inserts a strict middle subgroup in the
-- index tower, so neither of the factors of the index can be one.
theorem centreExercise14IndexNotPrime : ¬ Nat.Prime (center G).index := by
  intro prime
  let Z := center G
  have notWhole : Z ≠ ⊤ := fun e => prime.ne_one (index_eq_one.mpr e)
  obtain ⟨x, _, outside⟩ := (not_le_iff_exists_mem_notMem).mp (mt top_le_iff.mp notWhole)
  let C := centralizer ({x} : Set G)
  have ⟨ZC, CG⟩ : Z < C ∧ C < ⊤ := centraliserStrictlyBetweenForNoncentralPoint x outside
  have tower := relIndex_mul_index ZC.le
  change Z.relIndex C * C.index = Z.index at tower
  have f1 : Z.relIndex C ≠ 1 := fun e =>
    ZC.ne (le_antisymm ZC.le (relIndex_eq_one.mp e))
  have f2 : C.index ≠ 1 := fun e => CG.ne (index_eq_one.mp e)
  exact (prime.eq_one_or_self_of_dvd _ ⟨_, tower.symm⟩).elim f1 (fun e => by
    have nonzero : 0 < (center G).index := prime.pos
    have p : Z.index = Z.index * C.index := tower.symm.trans (congrArg (· * C.index) e)
    exact f2 (Nat.eq_of_mul_eq_mul_left nonzero (by simpa only [mul_one] using p.symm)))

theorem centreExercise14SmallIndexAbelian [(center G).FiniteIndex] (small : (center G).index ≤ 3) :
    ∀ x y : G, x * y = y * x := by
  have p := (center G).index_pos
  have size : (center G).index = 1 := by
    by_contra h
    have cases : (center G).index = 2 ∨ (center G).index = 3 := by omega
    exact centreExercise14IndexNotPrime (cases.elim (fun e => e.symm ▸ Nat.prime_two)
      (fun e => e.symm ▸ Nat.prime_three))
  exact (centrePropertiesByCommuting (center G) le_rfl).2.2.mp (index_eq_one.mp size)

-- Exercise 15(a): membership on either side says that the element is in H
-- and commutes with every member of that subgroup.
theorem centreExercise15Intersection (H : Subgroup G) :
    H ⊓ centralizer (H : Set G) = (center H).map H.subtype := by
  ext x
  constructor
  · intro hx
    refine ⟨⟨x, hx.1⟩, ?_, rfl⟩
    exact mem_center_iff.mpr fun y => Subtype.ext (mem_centralizer_iff.mp hx.2 y.val y.property)
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.property, mem_centralizer_iff.mpr fun y hy =>
      congrArg Subtype.val (mem_center_iff.mp hx ⟨y, hy⟩)⟩

theorem centreExercise15CentraliserOfNormal (H : Subgroup G) [normal : H.Normal] :
    (centralizer (H : Set G)).Normal where
  conj_mem x hx g := by
    have fixed : (MulAut.conj g) '' (H : Set G) = H := by
      ext w
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact normal.conj_mem a ha g
      · intro wH
        refine ⟨MulAut.conj g⁻¹ w, normal.conj_mem w wH g⁻¹, ?_⟩
        rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
    have eq := centraliserOfConjugateSetByIntersections g (H : Set G)
    rw [fixed] at eq
    exact eq.symm ▸ (show g * x * g⁻¹ ∈ Conjugation.conjugateSubgroupByImage g
        (centralizer (H : Set G)) from ⟨x, hx, rfl⟩)

theorem centreExercise15NonNormalCentraliserOfSubgroup :
    let s := Equiv.swap (0 : Fin 3) 1
    let H := zpowers s
    centralizer (H : Set (Equiv.Perm (Fin 3))) = H ∧ ¬ H.Normal := by
  let s := Equiv.swap (0 : Fin 3) 1
  let H := zpowers s
  have ord : orderOf s = 2 := orderOf_eq_prime (p := 2) (by decide) (by decide)
  have carrier (x : Equiv.Perm (Fin 3)) : x ∈ H ↔ x = 1 ∨ x = s := by
    rw [show H = zpowers s from rfl, mem_zpowers_iff_mem_range_orderOf, ord]
    exact (by decide : ∀ x : Equiv.Perm (Fin 3),
      x ∈ (Finset.range 2).image (s ^ ·) ↔ x = 1 ∨ x = s) x
  refine ⟨?_, ?_⟩
  · change centralizer (H : Set (Equiv.Perm (Fin 3))) = H
    have equality : centralizer (H : Set (Equiv.Perm (Fin 3))) = centralizer ({s} : Set _) := by
      have eq := centraliserOfClosureByLeastSubgroup ({s} : Set (Equiv.Perm (Fin 3)))
      rw [← zpowers_eq_closure] at eq
      exact eq
    rw [equality]
    ext x
    rw [mem_centralizer_singleton_iff, carrier]
    exact (by decide : ∀ x : Equiv.Perm (Fin 3), x * s = s * x ↔ x = 1 ∨ x = s) x
  · intro normal
    let g := Equiv.swap (0 : Fin 3) 2
    have h := normal.conj_mem s (mem_zpowers _) g
    exact (by decide : ¬ (g * s * g⁻¹ = 1 ∨ g * s * g⁻¹ = s)) ((carrier _).mp h)

end

section

open Subgroup DihedralGroup

private abbrev exercise16Reflection {n : ℕ} (i : ZMod n) := DihedralGroup.sr (-i)

theorem centreExercise16RotationAgainstReflection {n : ℕ} (i j : ZMod n) :
    Commute (r i) (exercise16Reflection j) ↔ -i = i := by
  rw [commute_iff_eq, r_mul_sr, sr_mul_r, sr.injEq, sub_eq_add_neg, add_left_cancel_iff]

theorem centreExercise16ReflectionsCommute {n : ℕ} (i j : ZMod n) :
    Commute (exercise16Reflection i) (exercise16Reflection j) ↔ -(i-j) = i-j := by
  rw [commute_iff_eq, sr_mul_sr, sr_mul_sr, r.injEq]
  constructor <;> intro h <;> linear_combination -h

private theorem centreExercise16OddHalfTurn {n : ℕ} (odd : Odd n) (i : ZMod n) :
    -i = i ↔ i = 0 := by
  rw [neg_eq_iff_add_eq_zero, ZMod.add_self_eq_zero_iff_eq_zero odd]

private theorem centreExercise16EvenHalfTurn {n : ℕ} [NeZero n] (even : Even n) (i : ZMod n) :
    -i = i ↔ i = 0 ∨ i = ((n / 2 : ℕ) : ZMod n) := by
  rw [ZMod.neg_eq_self_iff]
  obtain ⟨m, hm⟩ := even
  have div : n / 2 = m := by omega
  have lt : m < n := by have := NeZero.pos n; omega
  rw [div]
  have val (e : i = (m : ZMod n)) : i.val = m := by
    rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt lt]
  refine or_congr_right ⟨?_, ?_⟩
  · intro h
    have eq : i.val = m := by omega
    rw [← ZMod.natCast_zmod_val i, eq]
  · intro h
    have := val h
    omega

def centreExercise16Rotations (n : ℕ) : Subgroup (DihedralGroup n) where
  carrier := Set.range DihedralGroup.r
  one_mem' := ⟨0, r_zero⟩
  mul_mem' := by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨i+j, (r_mul_r i j).symm⟩
  inv_mem' := by rintro _ ⟨i, rfl⟩; exact ⟨-i, (inv_r i).symm⟩

private theorem centreExercise16ReflectionOutsideRotations {n : ℕ} (j : ZMod n) :
    sr j ∉ centreExercise16Rotations n := by
  rintro ⟨i, imposs⟩
  cases imposs

theorem centreExercise16RotationCentraliser {n : ℕ} (i : ZMod n) :
    centralizer ({r i} : Set (DihedralGroup n)) =
      if -i = i then ⊤ else centreExercise16Rotations n := by
  classical
  by_cases h : -i = i
  · rw [ite_eq_left h]
    apply top_unique
    rintro (j | j) _
    · exact mem_centralizer_singleton_iff.mpr (congrArg r (add_comm _ _))
    · have eq : sr j = exercise16Reflection (-j) := by simp
      rw [eq, mem_centralizer_singleton_iff]
      exact ((centreExercise16RotationAgainstReflection i (-j)).mpr h).symm
  · rw [ite_eq_right h]
    ext x
    cases x with
    | r j =>
      exact ⟨fun _ => Set.mem_range_self j,
        fun _ => mem_centralizer_singleton_iff.mpr (congrArg r (add_comm _ _))⟩
    | sr j =>
      have eq : sr j = exercise16Reflection (-j) := by simp
      rw [mem_centralizer_singleton_iff]
      refine ⟨fun co => (h ?_).elim, fun no => ?_⟩
      · exact (centreExercise16RotationAgainstReflection i (-j)).mp (eq ▸ co.symm)
      · exact (centreExercise16ReflectionOutsideRotations j no).elim

theorem centreExercise16OddReflectionCentraliser {n : ℕ} (odd : Odd n) (i : ZMod n) :
    (centralizer ({exercise16Reflection i} : Set (DihedralGroup n)) : Set (DihedralGroup n)) =
      {1, exercise16Reflection i} := by
  ext x
  rw [SetLike.mem_coe, mem_centralizer_singleton_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  cases x with
  | r j =>
    rw [centreExercise16RotationAgainstReflection, centreExercise16OddHalfTurn odd]
    simp only [← r_zero, r.injEq, exercise16Reflection, reduceCtorEq, or_false]
  | sr j =>
    have eq : sr j = exercise16Reflection (-j) := by simp
    rw [eq, centreExercise16ReflectionsCommute, centreExercise16OddHalfTurn odd, sub_eq_zero]
    simp only [exercise16Reflection, neg_neg, ← r_zero, reduceCtorEq, sr.injEq, false_or]
    exact neg_eq_iff_eq_neg

theorem centreExercise16EvenReflectionCentraliser {n : ℕ} [NeZero n] (even : Even n)
    (i : ZMod n) :
    (centralizer ({exercise16Reflection i} : Set (DihedralGroup n)) : Set (DihedralGroup n)) =
      {1, r (n / 2 : ℕ), exercise16Reflection i, exercise16Reflection (i + ((n / 2 : ℕ) : ZMod n))} := by
  have self : -((n / 2 : ℕ) : ZMod n) = (n / 2 : ℕ) :=
    (centreExercise16EvenHalfTurn even _).mpr (Or.inr rfl)
  ext x
  simp only [SetLike.mem_coe, mem_centralizer_singleton_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  cases x with
  | r j =>
    rw [centreExercise16RotationAgainstReflection, centreExercise16EvenHalfTurn even]
    simp only [← r_zero, r.injEq, exercise16Reflection, reduceCtorEq, or_false]
  | sr j =>
    have eq : sr j = exercise16Reflection (-j) := by simp
    rw [eq, centreExercise16ReflectionsCommute, centreExercise16EvenHalfTurn even]
    simp only [exercise16Reflection, neg_neg, ← r_zero, reduceCtorEq, sr.injEq, false_or]
    constructor
    · rintro (h | h)
      · exact Or.inl (by simpa only [neg_neg] using congrArg Neg.neg (sub_eq_zero.mp h))
      · right
        have h' := sub_eq_iff_eq_add.mp h
        rw [← neg_neg j, h']
        simp only [neg_add, self]
        ac_rfl
    · rintro (h | h)
      · exact Or.inl (sub_eq_zero.mpr (by simpa only [neg_neg] using congrArg Neg.neg h))
      · right
        rw [h, neg_neg, add_sub_cancel_left]

end

section

open Subgroup DihedralGroup

private theorem centreExercise16RotationCard (n : ℕ) [NeZero n] :
    Nat.card (centreExercise16Rotations n) = n := by
  let e : ZMod n ≃ centreExercise16Rotations n :=
    Equiv.ofBijective (fun i => ⟨r i, i, rfl⟩)
      ⟨fun _ _ h => r.inj (congrArg Subtype.val h), fun ⟨_, i, rfl⟩ => ⟨i, rfl⟩⟩
  exact (Nat.card_congr e.symm).trans (Nat.card_zmod n)

private theorem centreExercise16HalfTurnNeZero {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    ((n / 2 : ℕ) : ZMod n) ≠ 0 := by
  have lt : n / 2 < n := by omega
  intro eq
  have val := congrArg ZMod.val eq
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt lt, ZMod.val_zero] at val
  omega

private theorem centreExercise16OddReflectionCard {n : ℕ} (odd : Odd n) (i : ZMod n) :
    Nat.card (centralizer ({exercise16Reflection i} : Set (DihedralGroup n))) = 2 := by
  let s := exercise16Reflection i
  have ne : (1 : DihedralGroup n) ≠ s := by
    change r (0 : ZMod n) ≠ sr (-i)
    exact fun eq => nomatch eq
  have eq := congrArg Set.ncard (centreExercise16OddReflectionCentraliser odd i)
  exact eq.trans (Set.ncard_pair ne)

private theorem centreExercise16EvenReflectionCard {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (even : Even n) (i : ZMod n) :
    Nat.card (centralizer ({exercise16Reflection i} : Set (DihedralGroup n))) = 4 := by
  let h := ((n / 2 : ℕ) : ZMod n)
  let s := exercise16Reflection i
  let t := exercise16Reflection (i + h)
  have hnz := centreExercise16HalfTurnNeZero hn
  have st : s ≠ t := by
    intro eq
    have expo : i = i + h := neg_injective (sr.inj eq)
    apply hnz
    simpa only [add_left_cancel_iff] using ((add_zero i).trans expo).symm
  have zero : (1 : DihedralGroup n) ≠ r h := by
    intro hEq
    rw [← r_zero] at hEq
    exact hnz (r.inj hEq).symm
  have oneS : (1 : DihedralGroup n) ≠ s := by
    change r (0 : ZMod n) ≠ sr (-i)
    exact fun eq => nomatch eq
  have oneT : (1 : DihedralGroup n) ≠ t := by
    change r (0 : ZMod n) ≠ sr (-(i+h))
    exact fun eq => nomatch eq
  have rhS : (r h : DihedralGroup n) ≠ s := by
    change r h ≠ sr (-i)
    exact fun eq => nomatch eq
  have rhT : (r h : DihedralGroup n) ≠ t := by
    change r h ≠ sr (-(i+h))
    exact fun eq => nomatch eq
  have eq := congrArg Set.ncard (centreExercise16EvenReflectionCentraliser even i)
  refine eq.trans ?_
  change ({1, r h, s, t} : Set (DihedralGroup n)).ncard = 4
  have oneOutside : (1 : DihedralGroup n) ∉ ({r h, s, t} : Set _) := by
    simp [zero, oneS, oneT]
  have rOutside : r h ∉ ({s, t} : Set (DihedralGroup n)) := by simp [rhS, rhT]
  rw [Set.ncard_insert_of_notMem oneOutside, Set.ncard_insert_of_notMem rOutside, Set.ncard_pair st]

private theorem centreExercise16RotationCentraliserCard {n : ℕ} [NeZero n] (i : ZMod n) :
    Nat.card (centralizer ({r i} : Set (DihedralGroup n))) = if -i = i then 2 * n else n := by
  classical
  by_cases fixed : -i = i
  · simp only [centreExercise16RotationCentraliser, ite_eq_left fixed, Subgroup.card_top, DihedralGroup.nat_card]
  · simp only [centreExercise16RotationCentraliser, ite_eq_right fixed, centreExercise16RotationCard]

theorem centreExercise16RotationClassSizes {n : ℕ} [NeZero n] (i : ZMod n) :
    Nat.card (Set.range fun g : DihedralGroup n => g * r i * g⁻¹) = if -i = i then 1 else 2 := by
  classical
  rw [(classSizeByCosetCount (r i)).1, DihedralGroup.nat_card, centreExercise16RotationCentraliserCard]
  split_ifs
  · exact Nat.div_self (Nat.mul_pos (by decide) (NeZero.pos n))
  · exact Nat.mul_div_cancel _ (NeZero.pos n)

theorem centreExercise16OddReflectionClassSize {n : ℕ} (odd : Odd n) (i : ZMod n) :
    Nat.card (Set.range fun g : DihedralGroup n => g * exercise16Reflection i * g⁻¹) = n := by
  let : NeZero n := ⟨odd.pos.ne'⟩
  rw [(classSizeByCosetCount (exercise16Reflection i)).1, DihedralGroup.nat_card,
    centreExercise16OddReflectionCard odd]
  omega

theorem centreExercise16EvenReflectionClassSize {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (even : Even n) (i : ZMod n) :
    Nat.card (Set.range fun g : DihedralGroup n => g * exercise16Reflection i * g⁻¹) = n / 2 := by
  rw [(classSizeByCosetCount (exercise16Reflection i)).1, DihedralGroup.nat_card,
    centreExercise16EvenReflectionCard hn even]
  omega

end

section

open Subgroup DihedralGroup
open scoped BigOperators

private theorem centreExercise16PairsAsCentraliserSum {n : ℕ} [NeZero n] :
    Nat.card {p : DihedralGroup n × DihedralGroup n // Commute p.1 p.2} =
      (∑ i : ZMod n, Nat.card (centralizer ({r i} : Set (DihedralGroup n)))) +
      (∑ i : ZMod n, Nat.card (centralizer ({exercise16Reflection i} : Set (DihedralGroup n)))) := by
  classical
  let C (x : DihedralGroup n) := centralizer ({x} : Set (DihedralGroup n))
  let splitPairs : {p : DihedralGroup n × DihedralGroup n // Commute p.1 p.2} ≃
      Σ x : DihedralGroup n, C x :=
    { toFun := fun p => ⟨p.val.1, p.val.2, mem_centralizer_singleton_iff.mpr p.property.symm⟩
      invFun := fun p => ⟨(p.1, p.2.val), (mem_centralizer_singleton_iff.mp p.2.property).symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let f : ZMod n ⊕ ZMod n ≃ DihedralGroup n :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.neg _)).trans DihedralGroup.equivSum.symm
  have f_apply (i : ZMod n) : f (.inl i) = r i ∧ f (.inr i) = exercise16Reflection i := ⟨rfl, rfl⟩
  rw [Nat.card_congr splitPairs, Nat.card_sigma, ← Equiv.sum_comp f, Fintype.sum_sum_type]
  simp only [(f_apply _).1, (f_apply _).2, C]

-- Exercise 16(d) counts the rotations and reflections by the centraliser they have.
theorem centreExercise16OddCommutingPairs {n : ℕ} (odd : Odd n) :
    Nat.card {p : DihedralGroup n × DihedralGroup n // Commute p.1 p.2} =
      n ^ 2 + 3*n := by
  classical
  let : NeZero n := ⟨odd.pos.ne'⟩
  rw [centreExercise16PairsAsCentraliserSum]
  simp_rw [centreExercise16RotationCentraliserCard, centreExercise16OddHalfTurn odd,
    centreExercise16OddReflectionCard odd]
  have sum : (∑ i : ZMod n, if i = 0 then 2 * n else n) =
      ∑ i : ZMod n, (n + if i = 0 then n else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i = 0 <;> simp [h, two_mul]
  rw [sum, Finset.sum_add_distrib]
  simp [ZMod.card]
  ring

theorem centreExercise16EvenCommutingPairs {n : ℕ} [NeZero n] (hn : 3 ≤ n) (even : Even n) :
    Nat.card {p : DihedralGroup n × DihedralGroup n // Commute p.1 p.2} =
      n ^ 2 + 6*n := by
  classical
  let h := ((n / 2 : ℕ) : ZMod n)
  have no : h ≠ 0 := centreExercise16HalfTurnNeZero hn
  rw [centreExercise16PairsAsCentraliserSum]
  simp_rw [centreExercise16RotationCentraliserCard, centreExercise16EvenHalfTurn even,
    centreExercise16EvenReflectionCard hn even]
  have sum : (∑ i : ZMod n, if i = 0 ∨ i = h then 2 * n else n) =
      ∑ i : ZMod n, (n + (if i = 0 then n else 0) + if i = h then n else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases a : i = 0 <;> by_cases b : i = h
    · exact (no (b.symm.trans a)).elim
    · simp [a, no.symm, two_mul]
    · simp [b, no, two_mul]
    · simp [a, b]
  rw [sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp [ZMod.card]
  ring

end

section

open Subgroup DihedralGroup Finset
open scoped BigOperators

-- A conjugacy-invariant collection of elements whose classes have size w
-- partitions into its image under the class map, each fibre having size w.
private theorem centreClassPartitionCount {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (S : Finset G) (w : ℕ)
    (closed : ∀ x ∈ S, ∀ y, IsConj x y → y ∈ S)
    (uniform : ∀ x ∈ S, Nat.card (Set.range fun g : G => g * x * g⁻¹) = w) :
    S.card = (S.image (@ConjClasses.mk G _)).card * w := by
  classical
  conv_lhs => rw [Finset.card_eq_sum_card_image (ConjClasses.mk) S]
  apply Finset.sum_const_nat
  intro K hk
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
  have eq : (↑(S.filter (fun y => ConjClasses.mk y = ConjClasses.mk x)) : Set G) =
      Set.range (fun g : G => g * x * g⁻¹) := by
    ext y
    rw [Finset.mem_coe, Finset.mem_filter, ConjClasses.mk_eq_mk_iff_isConj]
    constructor
    · exact fun h => isConj_iff.mp h.2.symm
    · intro h
      have conj : IsConj x y := isConj_iff.mpr h
      exact ⟨closed x hx y conj, conj.symm⟩
  rw [← Set.ncard_coe_finset, eq]
  exact uniform x hx

private theorem centreExercise16RotationConjExponents {n : ℕ} (i : ZMod n)
    (x : DihedralGroup n) (conj : IsConj (r i) x) :
    ∃ j : ZMod n, x = r j ∧ (j = i ∨ j = -i) := by
  obtain ⟨g, hg⟩ := isConj_iff.mp conj
  cases g with
  | r q =>
    exact ⟨i, hg.symm.trans (Conjugation.exercise02RotationConjugates q i).1, Or.inl rfl⟩
  | sr q =>
    have eq : sr q = exercise16Reflection (-q) := by simp
    rw [eq] at hg
    exact ⟨-i, hg.symm.trans (Conjugation.exercise02RotationConjugates (-q) i).2, Or.inr rfl⟩

private theorem centreExercise16ReflectionConjExponents {n : ℕ} (i : ZMod n)
    (x : DihedralGroup n) (conj : IsConj (exercise16Reflection i) x) :
    ∃ j : ZMod n, x = exercise16Reflection j := by
  obtain ⟨g, hg⟩ := isConj_iff.mp conj
  cases g with
  | r q =>
    exact ⟨_, hg.symm.trans (Conjugation.exercise02ReflectionConjugates q i).1⟩
  | sr q =>
    have eq : sr q = exercise16Reflection (-q) := by simp
    rw [eq] at hg
    exact ⟨_, hg.symm.trans (Conjugation.exercise02ReflectionConjugates (-q) i).2⟩

private theorem centreExercise16ClassesFromPartitions {n : ℕ} [NeZero n] {c l : ℕ}
    (centralCount : (univ.filter fun i : ZMod n => -i = i).card = c)
    (reflectionSize : ∀ i : ZMod n,
      Nat.card (Set.range fun g : DihedralGroup n => g * exercise16Reflection i * g⁻¹) = l) :
    ∃ a b : ℕ, a * 2 = n - c ∧ b * l = n ∧ Nat.card (ConjClasses (DihedralGroup n)) = c+a+b := by
  classical
  let A := (univ.filter fun i : ZMod n => -i = i).image r
  let B := (univ.filter fun i : ZMod n => -i ≠ i).image r
  let C := (univ : Finset (ZMod n)).image exercise16Reflection
  let f := @ConjClasses.mk (DihedralGroup n) _
  have memA (x : DihedralGroup n) : x ∈ A ↔ ∃ i : ZMod n, -i = i ∧ r i = x := by simp [A]
  have memB (x : DihedralGroup n) : x ∈ B ↔ ∃ i : ZMod n, -i ≠ i ∧ r i = x := by simp [B]
  have memC (x : DihedralGroup n) : x ∈ C ↔ ∃ i : ZMod n, exercise16Reflection i = x := by simp [C]
  have rotationInjective : Function.Injective (r : ZMod n → DihedralGroup n) := fun _ _ h => r.inj h
  have reflectionInjective : Function.Injective (exercise16Reflection : ZMod n → DihedralGroup n) :=
    fun _ _ h => neg_injective (sr.inj h)
  have sizeA : A.card = c := (Finset.card_image_of_injective _ rotationInjective).trans centralCount
  have sizeB : B.card = n - c := by
    have complement : (univ.filter fun i : ZMod n => -i ≠ i) =
        univ \ (univ.filter fun i : ZMod n => -i = i) := by
      ext i
      simp
    rw [Finset.card_image_of_injective _ rotationInjective, complement,
      Finset.card_sdiff_of_subset (filter_subset _ _), Finset.card_univ, ZMod.card, centralCount]
  have sizeC : C.card = n := by
    rw [Finset.card_image_of_injective _ reflectionInjective, Finset.card_univ, ZMod.card]
  have closedA : ∀ x ∈ A, ∀ y, IsConj x y → y ∈ A := by
    intro x hx y hy
    obtain ⟨i, iFix, rfl⟩ := (memA x).mp hx
    obtain ⟨j, rfl, hj⟩ := centreExercise16RotationConjExponents i y hy
    rcases hj with e | e
    · rw [e]
      exact (memA _).mpr ⟨i, iFix, rfl⟩
    · rw [e]
      exact (memA _).mpr ⟨-i, by simpa only [neg_neg] using iFix.symm, rfl⟩
  have closedB : ∀ x ∈ B, ∀ y, IsConj x y → y ∈ B := by
    intro x hx y hy
    obtain ⟨i, iNotFix, rfl⟩ := (memB x).mp hx
    obtain ⟨j, rfl, hj⟩ := centreExercise16RotationConjExponents i y hy
    rcases hj with e | e
    · rw [e]
      exact (memB _).mpr ⟨i, iNotFix, rfl⟩
    · rw [e]
      exact (memB _).mpr ⟨-i, by simpa only [neg_neg] using iNotFix.symm, rfl⟩
  have closedC : ∀ x ∈ C, ∀ y, IsConj x y → y ∈ C := by
    intro x hx y hy
    obtain ⟨i, rfl⟩ := (memC x).mp hx
    obtain ⟨j, rfl⟩ := centreExercise16ReflectionConjExponents i y hy
    exact (memC _).mpr ⟨j, rfl⟩
  have acount := centreClassPartitionCount A 1 closedA (by
    intro x hx
    obtain ⟨i, h, rfl⟩ := (memA x).mp hx
    simp only [centreExercise16RotationClassSizes, ite_eq_left h])
  have bcount := centreClassPartitionCount B 2 closedB (by
    intro x hx
    obtain ⟨i, h, rfl⟩ := (memB x).mp hx
    simp only [centreExercise16RotationClassSizes, ite_eq_right h])
  have ccount := centreClassPartitionCount C l closedC (by
    intro x hx
    obtain ⟨i, rfl⟩ := (memC x).mp hx
    exact reflectionSize i)
  have AB : Disjoint A B := Finset.disjoint_left.mpr fun x ha hb => by
    obtain ⟨i, ih, rfl⟩ := (memA x).mp ha
    obtain ⟨j, jh, eq⟩ := (memB _).mp hb
    exact jh (r.inj eq ▸ ih)
  have ABC : Disjoint (A ∪ B) C := Finset.disjoint_left.mpr fun x hab hc => by
    obtain ⟨i, rfl⟩ := (memC x).mp hc
    rcases Finset.mem_union.mp hab with h | h
    · obtain ⟨j, _, eq⟩ := (memA _).mp h
      exact nomatch eq
    · obtain ⟨j, _, eq⟩ := (memB _).mp h
      exact nomatch eq
  have closedUnion : ∀ x ∈ A ∪ B, ∀ y, IsConj x y → y ∈ A ∪ B := by
    intro x hx y h
    rcases Finset.mem_union.mp hx with a | b
    · exact Finset.mem_union_left _ (closedA x a y h)
    · exact Finset.mem_union_right _ (closedB x b y h)
  have imageDisjoint (S T : Finset (DihedralGroup n)) (d : Disjoint S T)
      (stable : ∀ x ∈ S, ∀ y, IsConj x y → y ∈ S) :
      Disjoint (S.image f) (T.image f) := by
    apply Finset.disjoint_left.mpr
    intro K hk hl
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨y, hy, eq⟩ := Finset.mem_image.mp hl
    exact Finset.disjoint_left.mp d (stable x hx y (ConjClasses.mk_eq_mk_iff_isConj.mp eq.symm)) hy
  have all : (univ : Finset (ConjClasses (DihedralGroup n))) = (A ∪ B ∪ C).image f := by
    symm
    apply Finset.eq_univ_of_forall
    intro K
    obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective K
    apply Finset.mem_image_of_mem
    cases x with
    | r i =>
      by_cases fixed : -i = i
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ ((memA _).mpr ⟨i, fixed, rfl⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((memB _).mpr ⟨i, fixed, rfl⟩))
    | sr i => exact Finset.mem_union_right _ ((memC _).mpr ⟨-i, by simp⟩)
  rw [sizeA, mul_one] at acount
  rw [sizeB] at bcount
  rw [sizeC] at ccount
  refine ⟨(B.image f).card, (C.image f).card, bcount.symm, ccount.symm, ?_⟩
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, all,
    Finset.image_union, Finset.card_union_of_disjoint (imageDisjoint _ _ ABC closedUnion),
    Finset.image_union, Finset.card_union_of_disjoint (imageDisjoint _ _ AB closedA), ← acount]

theorem centreExercise16OddClassCount {n : ℕ} (odd : Odd n) :
    Nat.card (ConjClasses (DihedralGroup n)) = (n+3)/2 := by
  classical
  let : NeZero n := ⟨odd.pos.ne'⟩
  have c : (univ.filter fun i : ZMod n => -i = i).card = 1 := by
    have eq : (univ.filter fun i : ZMod n => -i = i) = {0} := by
      ext i
      simp [centreExercise16OddHalfTurn odd]
    rw [eq, Finset.card_singleton]
  obtain ⟨a, b, ha, hb, total⟩ := centreExercise16ClassesFromPartitions c
    (centreExercise16OddReflectionClassSize odd)
  have b1 : b = 1 := Nat.eq_of_mul_eq_mul_right odd.pos (by simpa only [one_mul] using hb)
  rw [total, b1]
  have pos := odd.pos
  omega

theorem centreExercise16EvenClassCount {n : ℕ} [NeZero n] (hn : 3 ≤ n) (even : Even n) :
    Nat.card (ConjClasses (DihedralGroup n)) = (n+6)/2 := by
  classical
  let h := ((n / 2 : ℕ) : ZMod n)
  have ne : h ≠ 0 := centreExercise16HalfTurnNeZero hn
  have fs : (univ.filter fun i : ZMod n => -i = i) = {0, h} := by
    ext i
    simp [centreExercise16EvenHalfTurn even, h]
  have c : (univ.filter fun i : ZMod n => -i = i).card = 2 := by
    rw [fs, Finset.card_insert_of_notMem, Finset.card_singleton]
    simpa only [Finset.mem_singleton] using ne.symm
  obtain ⟨a, b, ha, hb, total⟩ := centreExercise16ClassesFromPartitions c
    (centreExercise16EvenReflectionClassSize hn even)
  have len : n = 2 * (n/2) := by obtain ⟨k, hk⟩ := even; omega
  have pos : 0 < n/2 := by omega
  have b2 : b = 2 := Nat.eq_of_mul_eq_mul_right pos (hb.trans len)
  rw [total, b2]
  omega

end

section

open Finset Subgroup

private abbrev CCD4 := DihedralGroup 4
private abbrev CCQ8 := QuaternionGroup 2
private abbrev CCS3 := Equiv.Perm (Fin 3)

private def ccCommutes {G : Type*} [Group G] [Fintype G] [DecidableEq G] (x : G) : Finset G :=
  univ.filter (fun g => x * g = g * x)

private def ccConjugates {G : Type*} [Group G] [Fintype G] [DecidableEq G] (x : G) : Finset G :=
  univ.image (fun g => g * x * g⁻¹)

private theorem ccCommutesIsCentraliser {G : Type*} [Group G] [Fintype G] [DecidableEq G] (x : G) :
    (ccCommutes x : Set G) = (centralizer ({x} : Set G) : Set G) := by
  ext g
  simp [ccCommutes, Subgroup.mem_centralizer_iff]

private theorem ccConjugatesIsClass {G : Type*} [Group G] [Fintype G] [DecidableEq G] (x : G) :
    (ccConjugates x : Set G) = conjugatesOf x := by
  ext g
  simp [ccConjugates, conjugatesOf, isConj_iff]

private theorem ccCentreByPair {G : Type*} [Group G] [Fintype G] [DecidableEq G] (a b : G)
    (gen : closure ({a, b} : Set G) = ⊤) :
    (center G : Set G) = ↑(ccCommutes a ∩ ccCommutes b) := by
  have asCenter : centralizer ({a, b} : Set G) = center G := by
    rw [← centralizer_closure, gen, Subgroup.coe_top, centralizer_univ]
  ext g
  rw [← asCenter]
  simp [Subgroup.mem_centralizer_iff, ccCommutes]

private def ccR : CCD4 := DihedralGroup.r 1
private def ccS : CCD4 := DihedralGroup.sr 0
private def ccDRots : Finset CCD4 := {1, ccR, ccR ^ 2, ccR ^ 3}
private def ccDV1 : Finset CCD4 := {1, ccR ^ 2, ccS, ccR ^ 2 * ccS}
private def ccDV2 : Finset CCD4 := {1, ccR ^ 2, ccR * ccS, ccR ^ 3 * ccS}

theorem centreAndCentralisersSquarePermutationLabels :
    let r : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
    let s : Equiv.Perm (Fin 4) := Equiv.swap 1 3
    r ^ 2 = Equiv.swap 0 2 * Equiv.swap 1 3 ∧
    r ^ 3 = Equiv.swap 0 3 * Equiv.swap 3 2 * Equiv.swap 2 1 ∧
    r * s = Equiv.swap 0 1 * Equiv.swap 2 3 ∧
    r ^ 2 * s = Equiv.swap 0 2 ∧ r ^ 3 * s = Equiv.swap 0 3 * Equiv.swap 1 2 ∧
    s (1 : Fin 4) = 3 ∧ r (3 : Fin 4) = 0 ∧ (r * s) (1 : Fin 4) = 0 := by decide

private theorem ccD4Generates : closure ({ccR, ccS} : Set CCD4) = ⊤ := by
  let G := closure ({ccR, ccS} : Set CCD4)
  have gr : ccR ∈ G := subset_closure (by simp)
  have gs : ccS ∈ G := subset_closure (by simp)
  have words : ∀ g : CCD4, ∃ k : Fin 4, g = ccR ^ k.val ∨ g = ccR ^ k.val * ccS := by decide
  apply eq_top_iff.mpr
  intro g _
  obtain ⟨k, rfl | rfl⟩ := words g
  · exact G.pow_mem gr _
  · exact G.mul_mem (G.pow_mem gr _) gs

theorem centreAndCentralisersD4OpeningCalculations :
    ccCommutes ccR = ccDRots ∧ ccCommutes ccS = ccDV1 ∧
    ccConjugates ccR = {ccR, ccR ^ 3} ∧ ccConjugates ccS = {ccS, ccR ^ 2 * ccS} ∧
    ((univ : Finset CCD4).filter (fun g => g * ccR * g⁻¹ = ccR)) = ccDRots ∧
    ((univ : Finset CCD4).filter (fun g => g * ccR * g⁻¹ = ccR ^ 3)) = ccDRots.image (ccS * ·) ∧
    ccS * (ccR * ccS) = ccR ^ 3 ∧ (ccR * ccS) * ccS = ccR ∧
    ccS * (ccR ^ 2 * ccS) = ccR ^ 2 ∧ (ccR ^ 2 * ccS) * ccS = ccR ^ 2 ∧
    (∀ k : Fin 4,
      (ccR ^ k.val * ccS) * ccR = ccR ^ ((k - 1).val) * ccS ∧
      ccR * (ccR ^ k.val * ccS) = ccR ^ ((k + 1).val) * ccS ∧
      ccR ^ k.val * ccR * (ccR ^ k.val)⁻¹ = ccR ∧
      (ccR ^ k.val * ccS) * ccR * (ccR ^ k.val * ccS)⁻¹ = ccR ^ 3 ∧
      ccR ^ k.val * ccS * (ccR ^ k.val)⁻¹ = ccR ^ (2 * k.val) * ccS ∧
      (ccR ^ k.val * ccS) * ccS * (ccR ^ k.val * ccS)⁻¹ = ccR ^ (2 * k.val) * ccS) ∧
    ccDRots ∩ ccDV1 = {1, ccR ^ 2} ∧
    (center CCD4 : Set CCD4) = (({1, ccR ^ 2} : Finset CCD4) : Set CCD4) := by
  have both : ccDRots ∩ ccDV1 = {1, ccR ^ 2} := by decide
  have rot : ccCommutes ccR = ccDRots := by decide
  have ref : ccCommutes ccS = ccDV1 := by decide
  have c := ccCentreByPair _ _ ccD4Generates
  rw [rot, ref, both] at c
  exact ⟨rot, ref, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, both, c⟩

private def ccT12 : CCS3 := Equiv.swap 0 1
private def ccT13 : CCS3 := Equiv.swap 0 2
private def ccT23 : CCS3 := Equiv.swap 1 2
private def ccCycle : CCS3 := ccT12 * ccT23
private def ccCyclePowers : Finset CCS3 := {1, ccCycle, ccCycle⁻¹}
private def ccTranspositions : Finset CCS3 := {ccT12, ccT13, ccT23}

private theorem ccS3Generates : closure ({ccT12, ccCycle} : Set CCS3) = ⊤ := by
  let G := closure ({ccT12, ccCycle} : Set CCS3)
  have ht : ccT12 ∈ G := subset_closure (by simp)
  have hc : ccCycle ∈ G := subset_closure (by simp)
  have words : ∀ g : CCS3, ∃ k : Fin 3, g = ccCycle ^ k.val ∨ g = ccT12 * ccCycle ^ k.val := by decide
  apply eq_top_iff.mpr
  intro g _
  obtain ⟨k, rfl | rfl⟩ := words g
  · exact G.pow_mem hc _
  · exact G.mul_mem ht (G.pow_mem hc _)

private def ccZ : CCQ8 := QuaternionGroup.a 2
private def ccI : CCQ8 := QuaternionGroup.a 1
private def ccJ : CCQ8 := QuaternionGroup.xa 0
private def ccK : CCQ8 := ccI * ccJ
private def ccQPair (x : CCQ8) : Finset CCQ8 := {1, ccZ, x, ccZ * x}

private theorem ccQ8Generates : closure ({ccI, ccJ} : Set CCQ8) = ⊤ := by
  let G := closure ({ccI, ccJ} : Set CCQ8)
  have gi : ccI ∈ G := subset_closure (by simp)
  have gj : ccJ ∈ G := subset_closure (by simp)
  have words : ∀ g : CCQ8, ∃ k : Fin 4, g = ccI ^ k.val ∨ g = ccI ^ k.val * ccJ := by decide
  apply eq_top_iff.mpr
  intro g _
  obtain ⟨k, rfl | rfl⟩ := words g
  · exact G.pow_mem gi _
  · exact G.mul_mem (G.pow_mem gi _) gj

theorem centreAndCentralisersNamedCentres :
    (center CCS3 : Set CCS3) = (({1} : Finset CCS3) : Set CCS3) ∧
    (center CCQ8 : Set CCQ8) = (({1, ccZ} : Finset CCQ8) : Set CCQ8) ∧
    ccT12 * ccCycle = ccT23 ∧ ccCycle * ccT12 = ccT13 ∧
    (∀ σ : CCS3, σ * ccT12 * σ⁻¹ = Equiv.swap (σ 0) (σ 1)) ∧
    ccI ^ 2 = ccZ ∧ ccJ ^ 2 = ccZ ∧ ccK ^ 2 = ccZ ∧
    ccI * ccJ = ccK ∧ ccJ * ccI = ccZ * ccK ∧ ccJ * ccK = ccI ∧ ccK * ccJ = ccZ * ccI ∧
    ccK * ccI = ccJ ∧ ccI * ccK = ccZ * ccJ := by
  have s := ccCentreByPair _ _ ccS3Generates
  have q := ccCentreByPair _ _ ccQ8Generates
  rw [(by decide : ccCommutes ccT12 ∩ ccCommutes ccCycle = {1})] at s
  rw [(by decide : ccCommutes ccI ∩ ccCommutes ccJ = {1, ccZ})] at q
  exact ⟨s, q, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem centreAndCentralisersS3AllRows :
    ccCommutes (1 : CCS3) = univ ∧ ccConjugates (1 : CCS3) = {1} ∧
    (∀ t ∈ ccTranspositions, ccCommutes t = {1, t} ∧ ccConjugates t = ccTranspositions) ∧
    (∀ t ∈ ({ccCycle, ccCycle⁻¹} : Finset CCS3),
      ccCommutes t = ccCyclePowers ∧ ccConjugates t = {ccCycle, ccCycle⁻¹}) ∧
    ({1} ∪ ccTranspositions ∪ {ccCycle, ccCycle⁻¹}) = (univ : Finset CCS3) ∧
    ∀ x : CCS3, (ccCommutes x).card * (ccConjugates x).card = 6 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem centreAndCentralisersD4AllRows :
    ccCommutes (1 : CCD4) = univ ∧ ccConjugates (1 : CCD4) = {1} ∧
    ccCommutes (ccR ^ 2) = univ ∧ ccConjugates (ccR ^ 2) = {ccR ^ 2} ∧
    (∀ t ∈ ({ccR, ccR ^ 3} : Finset CCD4), ccCommutes t = ccDRots ∧ ccConjugates t = {ccR, ccR ^ 3}) ∧
    (∀ t ∈ ({ccS, ccR ^ 2 * ccS} : Finset CCD4), ccCommutes t = ccDV1 ∧ ccConjugates t = {ccS, ccR ^ 2 * ccS}) ∧
    (∀ t ∈ ({ccR * ccS, ccR ^ 3 * ccS} : Finset CCD4),
      ccCommutes t = ccDV2 ∧ ccConjugates t = {ccR * ccS, ccR ^ 3 * ccS}) ∧
    ({1, ccR ^ 2} ∪ {ccR, ccR ^ 3} ∪ {ccS, ccR ^ 2 * ccS} ∪ {ccR * ccS, ccR ^ 3 * ccS}) =
      (univ : Finset CCD4) ∧
    ∀ x : CCD4, (ccCommutes x).card * (ccConjugates x).card = 8 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem centreAndCentralisersQ8AllRows :
    ccCommutes (1 : CCQ8) = univ ∧ ccConjugates (1 : CCQ8) = {1} ∧
    ccCommutes ccZ = univ ∧ ccConjugates ccZ = {ccZ} ∧
    (∀ t ∈ ({ccI, ccJ, ccK} : Finset CCQ8),
      ccCommutes t = ccQPair t ∧ ccCommutes (ccZ * t) = ccQPair t ∧
      ccConjugates t = {t, ccZ * t} ∧ ccConjugates (ccZ * t) = {t, ccZ * t}) ∧
    ({1, ccZ} ∪ {ccI, ccJ, ccK} ∪ ({ccI, ccJ, ccK} : Finset CCQ8).image (ccZ * ·)) =
      (univ : Finset CCQ8) ∧
    ∀ x : CCQ8, (ccCommutes x).card * (ccConjugates x).card = 8 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem centreAndCentralisersS3CentraliserNotNormal :
    ¬ (centralizer ({ccT12} : Set CCS3)).Normal ∧
    ccT13 * ccT12 * ccT13⁻¹ = ccT23 ∧ ccCommutes ccT23 = {1, ccT23} ∧
    (ccCommutes ccT12).image (fun x => ccT13 * x * ccT13⁻¹) = ccCommutes ccT23 := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro h
  have inside : ccT12 ∈ centralizer ({ccT12} : Set CCS3) :=
    Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl _)
  have mov := h.conj_mem ccT12 inside ccT13
  have mem : ccT13 * ccT12 * ccT13⁻¹ ∈ ccCommutes ccT12 := by
    change ccT13 * ccT12 * ccT13⁻¹ ∈ (ccCommutes ccT12 : Set CCS3)
    rw [ccCommutesIsCentraliser]
    exact mov
  exact (by decide : ccT13 * ccT12 * ccT13⁻¹ ∉ ccCommutes ccT12) mem

private def ccCSingle {G : Type*} [Group G] (x : G) : Subgroup G := centralizer ({x} : Set G)

private theorem ccMembers {G : Type*} [Group G] [Fintype G] [DecidableEq G] (x : G) (m : G) :
    m ∈ ccCSingle x ↔ m ∈ ccCommutes x := by
  change m ∈ (centralizer ({x} : Set G) : Set G) ↔ m ∈ (ccCommutes x : Set G)
  rw [ccCommutesIsCentraliser]

private abbrev ccRGroup := ccCSingle ccR
private abbrev ccV1Group := ccCSingle ccS
private abbrev ccV2Group := ccCSingle (ccR * ccS)

private theorem ccD4RCarrier : ccCommutes ccR = ccDRots := by decide
private theorem ccD4V1Carrier : ccCommutes ccS = ccDV1 := by decide
private theorem ccD4V2Carrier : ccCommutes (ccR * ccS) = ccDV2 := by decide

private theorem ccAbelianFromCarrier {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (x : G) (S : Finset G) (carrier : ccCommutes x = S)
    (comm : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a) : IsMulCommutative (ccCSingle x) := by
  refine ⟨⟨fun a b => Subtype.ext ?_⟩⟩
  apply comm
  · rw [← carrier]
    exact (ccMembers _ _).mp a.property
  · rw [← carrier]
    exact (ccMembers _ _).mp b.property

private theorem ccSelfCentralising {G : Type*} [Group G] (x : G)
    (ab : IsMulCommutative (ccCSingle x)) : centralizer (ccCSingle x : Set G) = ccCSingle x := by
  apply le_antisymm
  · exact Subgroup.centralizer_le (Set.singleton_subset_iff.mpr (Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl x)))
  · exact Subgroup.le_centralizer_iff_isMulCommutative.mpr ab

private def ccMaxAbelian {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  IsMulCommutative H ∧ ∀ K : Subgroup G, H ≤ K → IsMulCommutative K → K = H

private theorem ccMaxFromSelfCentraliser {G : Type*} [Group G] (H : Subgroup G)
    (ab : IsMulCommutative H) (self : centralizer (H : Set G) = H) : ccMaxAbelian H := by
  refine ⟨ab, fun K inc kAb => le_antisymm ?_ inc⟩
  have Kto : K ≤ centralizer (K : Set G) := Subgroup.le_centralizer_iff_isMulCommutative.mpr kAb
  exact Kto.trans ((Subgroup.centralizer_le inc).trans (le_of_eq self))

theorem centreAndCentralisersD4MaximalAbelian :
    ccMaxAbelian ccRGroup ∧ ccMaxAbelian ccV1Group ∧ ccMaxAbelian ccV2Group ∧
    (∀ M : Subgroup CCD4, ccMaxAbelian M → M = ccRGroup ∨ M = ccV1Group ∨ M = ccV2Group) ∧
    ccDRots ∩ ccDV1 = {1, ccR ^ 2} ∧ ccDRots ∩ ccDV2 = {1, ccR ^ 2} ∧
    ccDV1 ∩ ccDV2 = {1, ccR ^ 2} := by
  have ar := ccAbelianFromCarrier _ _ ccD4RCarrier (by decide)
  have a1 := ccAbelianFromCarrier _ _ ccD4V1Carrier (by decide)
  have a2 := ccAbelianFromCarrier _ _ ccD4V2Carrier (by decide)
  refine ⟨ccMaxFromSelfCentraliser _ ar (ccSelfCentralising _ ar),
    ccMaxFromSelfCentraliser _ a1 (ccSelfCentralising _ a1),
    ccMaxFromSelfCentraliser _ a2 (ccSelfCentralising _ a2), ?_, by decide, by decide, by decide⟩
  intro M hm
  by_cases contained : M ≤ center CCD4
  · have eq := hm.2 ccRGroup (contained.trans (center_le_centralizer _)) ar
    have rMem : ccR ∈ ccRGroup := Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl _)
    have rCentre := contained (eq ▸ rMem)
    change ccR ∈ (center CCD4 : Set CCD4) at rCentre
    rw [centreAndCentralisersD4OpeningCalculations.2.2.2.2.2.2.2.2.2.2.2.2] at rCentre
    exact False.elim ((by decide : ccR ∉ ({1, ccR ^ 2} : Finset CCD4)) rCentre)
  · obtain ⟨x, xM, notZ⟩ := (not_le_iff_exists_mem_notMem).mp contained
    have xNot : x ∉ ({1, ccR ^ 2} : Finset CCD4) := by
      intro hx
      apply notZ
      change x ∈ (center CCD4 : Set CCD4)
      rw [centreAndCentralisersD4OpeningCalculations.2.2.2.2.2.2.2.2.2.2.2.2]
      exact hx
    have all :
        ∀ x : CCD4, x ∉ ({1, ccR ^ 2} : Finset CCD4) →
          ccCommutes x = ccDRots ∨ ccCommutes x = ccDV1 ∨ ccCommutes x = ccDV2 := by decide
    have mto : M ≤ ccCSingle x := by
      intro a ha
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      exact congrArg Subtype.val (hm.1.is_comm.comm (⟨a, ha⟩ : M) (⟨x, xM⟩ : M))
    have same {z : CCD4} (eq : ccCommutes x = ccCommutes z) : ccCSingle x = ccCSingle z := by
      ext g
      rw [ccMembers, eq, ← ccMembers]
    rcases all x xNot with h | h | h
    · have eq := same (h.trans ccD4RCarrier.symm)
      exact Or.inl (hm.2 _ (eq ▸ mto) ar).symm
    · have eq := same (h.trans ccD4V1Carrier.symm)
      exact Or.inr (Or.inl (hm.2 _ (eq ▸ mto) a1).symm)
    · have eq := same (h.trans ccD4V2Carrier.symm)
      exact Or.inr (Or.inr (hm.2 _ (eq ▸ mto) a2).symm)

theorem centreAndCentralisersD4NonGeneratingSet :
    ccS ∈ centralizer ({ccS, ccR ^ 2} : Set CCD4) ∧ ccS ∉ center CCD4 ∧
    closure ({ccS, ccR ^ 2} : Set CCD4) = ccV1Group ∧
    Nat.card ccV1Group = 4 ∧ ccV1Group ≠ ⊤ := by
  have sMem : ccS ∈ ccV1Group := Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl _)
  have r2Mem : ccR ^ 2 ∈ ccV1Group := (ccMembers _ _).mpr (by decide : ccR ^ 2 ∈ ccCommutes ccS)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Subgroup.mem_centralizer_iff]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> decide
  · intro h
    have e := Subgroup.mem_center_iff.mp h ccR
    exact (by decide : ccR * ccS ≠ ccS * ccR) e
  · let C := closure ({ccS, ccR ^ 2} : Set CCD4)
    apply le_antisymm
    · apply (closure_le ccV1Group).mpr
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact sMem
      · exact r2Mem
    · intro x hx
      have m := (ccMembers _ _).mp hx
      rw [ccD4V1Carrier] at m
      have cases : ∀ x ∈ ccDV1, x = 1 ∨ x = ccR ^ 2 ∨ x = ccS ∨ x = ccR ^ 2 * ccS := by decide
      have s : ccS ∈ C := subset_closure (by simp)
      have r : ccR ^ 2 ∈ C := subset_closure (by simp)
      rcases cases x m with rfl | rfl | rfl | rfl
      · exact C.one_mem
      · exact r
      · exact s
      · exact C.mul_mem r s
  · have carrier : (ccV1Group : Set CCD4) = ccDV1 := by
      change (centralizer ({ccS} : Set CCD4) : Set CCD4) = _
      rw [← ccCommutesIsCentraliser, ccD4V1Carrier]
    change Nat.card ↥(ccV1Group : Set CCD4) = 4
    rw [carrier]
    exact (Nat.card_eq_finsetCard ccDV1).trans (by decide)
  · intro e
    have all : ccR ∈ ccV1Group := by rw [e]; trivial
    exact (by decide : ccR ∉ ccCommutes ccS) ((ccMembers _ _).mp all)

private abbrev ccA3 := alternatingGroup (Fin 3)

private theorem ccS3CenterBot : center CCS3 = ⊥ := by
  ext x
  change x ∈ (center CCS3 : Set CCS3) ↔ x = 1
  rw [centreAndCentralisersNamedCentres.1]
  simp

private theorem ccCentreTopOfComm {G : Type*} [Group G] (ab : IsMulCommutative G) :
    center G = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  exact Subgroup.mem_center_iff.mpr (fun y => ab.is_comm.comm y x)

theorem centreAndCentralisersA3NormalAbelianNotCentral :
    ccA3.index = 2 ∧ ccA3.Normal ∧ IsCyclic ccA3 ∧ center ccA3 = ⊤ ∧
    ¬ ccA3 ≤ center CCS3 ∧ ccT12 * ccCycle * ccT12⁻¹ = ccCycle⁻¹ := by
  have n : Nat.card ccA3 = 3 := by rw [nat_card_alternatingGroup, Nat.card_fin]; decide
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have cyc : IsCyclic ccA3 := isCyclic_of_prime_card n
  refine ⟨alternatingGroup.index_eq_two, inferInstance, cyc, ccCentreTopOfComm cyc.isMulCommutative, ?_, by decide⟩
  intro h
  have c : ccCycle ∈ ccA3 := (by decide : ccCycle.sign = 1)
  have z := h c
  rw [ccS3CenterBot, Subgroup.mem_bot] at z
  exact (by decide : ccCycle ≠ 1) z

theorem centreAndCentralisersSubgroupCentreNotMonotone :
    ¬ (center ccA3).map ccA3.subtype ≤ center CCS3 := by
  intro h
  apply centreAndCentralisersA3NormalAbelianNotCentral.2.2.2.2.1
  intro x hx
  apply h
  refine ⟨⟨x, hx⟩, ?_, rfl⟩
  rw [centreAndCentralisersA3NormalAbelianNotCentral.2.2.2.1]
  trivial

theorem centreAndCentralisersAmbientCentreIntersection {G : Type*} [Group G] (H : Subgroup G) :
    (center G).comap H.subtype ≤ center H := by
  intro g h
  exact Subgroup.mem_center_iff.mpr fun x =>
    Subtype.ext (Subgroup.mem_center_iff.mp h x.val)

theorem centreAndCentralisersTwoElementNormalIsCentral {G : Type*} [Group G] (N : Subgroup G)
    (n : G) (carrier : (N : Set G) = ({1, n} : Set G)) (ne : n ≠ 1) (normal : N.Normal) :
    N ≤ center G := by
  have nMem : n ∈ N := by
    change n ∈ (N : Set G)
    rw [carrier]
    simp
  intro x hx
  have cases : x = 1 ∨ x = n := by
    change x ∈ (N : Set G) at hx
    rw [carrier] at hx
    simpa using hx
  rcases cases with hx | hx
  · rw [hx]
    exact (center G).one_mem
  · rw [hx]
    apply Subgroup.mem_center_iff.mpr
    intro g
    have m := normal.conj_mem n nMem g
    change g * n * g⁻¹ ∈ (N : Set G) at m
    rw [carrier] at m
    have cases : g * n * g⁻¹ = 1 ∨ g * n * g⁻¹ = n := by simpa using m
    rcases cases with eq | eq
    · have h := congrArg (fun x => g⁻¹ * x * g) eq
      have impossible : n = 1 := by
        calc
          n = g⁻¹ * (g * n * g⁻¹) * g := by group
          _ = g⁻¹ * 1 * g := h
          _ = 1 := by group
      exact False.elim (ne impossible)
    · calc
        g * n = (g * n * g⁻¹) * g := by group
        _ = n * g := by rw [eq]

theorem centreAndCentralisersS3QuotientCentreStrict :
    Nat.card (CCS3 ⧸ ccA3) = 2 ∧ center (CCS3 ⧸ ccA3) = ⊤ ∧
    (center CCS3).map (QuotientGroup.mk' ccA3) = ⊥ ∧
    (center CCS3).map (QuotientGroup.mk' ccA3) < center (CCS3 ⧸ ccA3) := by
  have card : Nat.card (CCS3 ⧸ ccA3) = 2 := alternatingGroup.index_eq_two
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have c := ccCentreTopOfComm (isCyclic_of_prime_card card).isMulCommutative
  have img : (center CCS3).map (QuotientGroup.mk' ccA3) = ⊥ := by simp [ccS3CenterBot]
  refine ⟨card, c, img, ?_⟩
  rw [c, img]
  have : Nontrivial (CCS3 ⧸ ccA3) := (Finite.one_lt_card_iff_nontrivial).mp (by omega)
  exact bot_lt_top

theorem centreAndCentralisersD4QuotientCentreStrict :
    Nat.card (CCD4 ⧸ center CCD4) = 4 ∧ center (CCD4 ⧸ center CCD4) = ⊤ ∧
    (center CCD4).map (QuotientGroup.mk' (center CCD4)) = ⊥ ∧
    (center CCD4).map (QuotientGroup.mk' (center CCD4)) < center (CCD4 ⧸ center CCD4) := by
  have dZ : (center CCD4 : Set CCD4) = (({1, ccR ^ 2} : Finset CCD4) : Set CCD4) :=
    centreAndCentralisersD4OpeningCalculations.2.2.2.2.2.2.2.2.2.2.2.2
  have orderZ : Nat.card (center CCD4) = 2 := by
    change Nat.card ↥(center CCD4 : Set CCD4) = _
    rw [dZ]
    exact (Nat.card_eq_finsetCard ({1, ccR ^ 2} : Finset CCD4)).trans (by decide)
  have orderD : Nat.card CCD4 = 8 := Nat.card_eq_fintype_card.trans (by decide)
  have card : Nat.card (CCD4 ⧸ center CCD4) = 4 := by
    change (center CCD4).index = 4
    rw [Subgroup.index_eq_card_div, orderD, orderZ]
  have sq : ∀ x : CCD4 ⧸ center CCD4, x ^ 2 = 1 := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (center CCD4) x
    rw [← map_pow]
    apply (QuotientGroup.eq_one_iff _).mpr
    change g ^ 2 ∈ (center CCD4 : Set CCD4)
    rw [dZ]
    exact (by decide : ∀ x : CCD4, x ^ 2 ∈ ({1, ccR ^ 2} : Finset CCD4)) g
  have ab : IsMulCommutative (CCD4 ⧸ center CCD4) := by
    have inv (x : CCD4 ⧸ center CCD4) : x⁻¹ = x := inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using sq x)
    refine ⟨⟨fun x y => ?_⟩⟩
    calc
      x * y = (x * y)⁻¹ := (inv _).symm
      _ = y⁻¹ * x⁻¹ := mul_inv_rev _ _
      _ = y * x := by rw [inv, inv]
  have c := ccCentreTopOfComm ab
  have img : (center CCD4).map (QuotientGroup.mk' (center CCD4)) = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hx
    exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff _).mpr hg)
  refine ⟨card, c, img, ?_⟩
  rw [img, c]
  have : Nontrivial (CCD4 ⧸ center CCD4) := (Finite.one_lt_card_iff_nontrivial).mp (by omega)
  exact bot_lt_top

theorem centreAndCentralisersS3TranspositionPreservesPair (σ : CCS3) :
    σ ∈ ccCSingle ccT12 ↔ ({0, 1} : Finset (Fin 3)).image σ = {0, 1} := by
  rw [ccMembers]
  exact (by decide : ∀ s : CCS3,
    s ∈ ccCommutes ccT12 ↔ ({0, 1} : Finset (Fin 3)).image s = {0, 1}) σ

theorem centreAndCentralisersS3CycleCentraliserByLagrange :
    ccCSingle ccCycle = ccA3 := by
  let C := ccCSingle ccCycle
  have contains : ccA3 ≤ C := by
    intro x h
    change x.sign = 1 at h
    have forms : ∀ g : CCS3, g.sign = 1 → g = 1 ∨ g = ccCycle ∨ g = ccCycle ^ 2 := by decide
    have c : ccCycle ∈ C := Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl _)
    rcases forms x h with rfl | rfl | rfl
    · exact C.one_mem
    · exact c
    · exact C.pow_mem c _
  have missing : ccT12 ∉ C := fun h =>
    (by decide : ccT12 * ccCycle ≠ ccCycle * ccT12)
      (Subgroup.mem_centralizer_singleton_iff.mp h).eq
  have proper : C ≠ ⊤ := by
    intro eq
    exact missing (eq ▸ (Subgroup.mem_top ccT12))
  have tower := ccA3.relIndex_mul_index contains
  have atLeast := C.one_lt_index_of_ne_top proper
  rw [alternatingGroup.index_eq_two] at tower
  have pos : 0 < ccA3.relIndex C := Nat.card_pos
  have upper := Nat.mul_le_mul_right C.index pos
  have cOne : ccA3.relIndex C = 1 := by
    have two : C.index = 2 := by omega
    rw [two] at tower
    omega
  exact le_antisymm (Subgroup.relIndex_eq_one.mp cOne) contains

end

section

open DihedralGroup Subgroup

theorem centreAndCentralisersDihedralReflectionRelation (n : ℕ) (k : ℤ) :
    (sr 0 : DihedralGroup n) * (r 1 : DihedralGroup n) ^ k =
      (r 1 : DihedralGroup n) ^ (-k) * sr 0 := by
  rw [r_one_zpow, r_one_zpow, sr_mul_r, r_mul_sr]
  simp

private theorem ccDihedralTwoNeZero {n : ℕ} (hn : 3 ≤ n) : (2 : ZMod n) ≠ 0 := by
  rw [← Nat.cast_ofNat, ne_eq, ZMod.natCast_eq_zero_iff]
  exact fun d => (by omega : ¬ n ≤ 2) (Nat.le_of_dvd (by decide) d)

theorem centreAndCentralisersDihedralReflectionsNotCentral {n : ℕ} (hn : 3 ≤ n) (k : ZMod n) :
    sr k * r 1 ≠ r 1 * sr k ∧ sr k ∉ center (DihedralGroup n) := by
  have fail : sr k * r 1 ≠ r 1 * sr k := by
    intro eq
    rw [sr_mul_r, r_mul_sr, sr.injEq] at eq
    have impossible : (2 : ZMod n) = 0 := by linear_combination eq
    exact ccDihedralTwoNeZero hn impossible
  exact ⟨fail, fun h => fail ((Subgroup.mem_center_iff.mp h (r 1)).symm)⟩

private theorem ccDihedralCentralRotation {n : ℕ} (k : ZMod n) :
    r k ∈ center (DihedralGroup n) ↔ k + k = 0 := by
  constructor
  · intro h
    have eq := Subgroup.mem_center_iff.mp h (sr 0)
    rw [sr_mul_r, r_mul_sr, sr.injEq] at eq
    linear_combination eq
  · intro h
    rw [Subgroup.mem_center_iff]
    intro x
    cases x with
    | r j => simp [r_mul_r, add_comm]
    | sr j =>
      rw [sr_mul_r, r_mul_sr, sr.injEq]
      linear_combination h

theorem centreAndCentralisersDihedralRotationDivisibility (n k : ℕ) :
    (r (k : ZMod n) : DihedralGroup n) ∈ center (DihedralGroup n) ↔ n ∣ 2 * k := by
  rw [ccDihedralCentralRotation, ← Nat.cast_add, ZMod.natCast_eq_zero_iff, two_mul]

private theorem ccDihedralDivisibilityInRange {n k : ℕ} (_hn : 0 < n) (hk : k < n) :
    n ∣ 2 * k ↔ k = 0 ∨ (Even n ∧ k = n / 2) := by
  constructor
  · rintro ⟨j, hj⟩
    have jlt : j < 2 := by
      by_contra! h
      have lo := Nat.mul_le_mul_left n h
      omega
    have h : j = 0 ∨ j = 1 := by omega
    rcases h with rfl | rfl
    · left
      omega
    · right
      exact ⟨⟨k, by omega⟩, by omega⟩
  · rintro (rfl | ⟨⟨m, eq⟩, hk'⟩)
    · simp
    · exact ⟨1, by omega⟩

theorem centreAndCentralisersDihedralCentre {n : ℕ} (hn : 3 ≤ n) (x : DihedralGroup n) :
    x ∈ center (DihedralGroup n) ↔
      x = 1 ∨ (Even n ∧ x = r ((n / 2 : ℕ) : ZMod n)) := by
  let : NeZero n := ⟨by omega⟩
  cases x with
  | r k =>
    rw [← ZMod.natCast_zmod_val k, centreAndCentralisersDihedralRotationDivisibility,
      ccDihedralDivisibilityInRange (by omega) k.val_lt]
    rw [DihedralGroup.one_def]
    simp only [DihedralGroup.r.injEq]
    have eq (m : ℕ) (hm : m < n) : (k.val : ZMod n) = m ↔ k.val = m := by
      constructor
      · intro h
        have v := congrArg ZMod.val h
        simpa [ZMod.val_natCast_of_lt k.val_lt, ZMod.val_natCast_of_lt hm] using v
      · intro h
        exact congrArg (Nat.cast : ℕ → ZMod n) h
    rw [show (0 : ZMod n) = (0 : ℕ) by simp, eq 0 (by omega), eq (n / 2) (by omega)]
  | sr k =>
    rw [iff_of_false (centreAndCentralisersDihedralReflectionsNotCentral hn k).2]
    rintro (h | ⟨_, h⟩)
    · rw [DihedralGroup.one_def] at h
      cases h
    · cases h

end

section

open Matrix

section Diagonal

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]

private abbrev CCGL := Matrix.GeneralLinearGroup ι F

theorem centreAndCentralisersDiagonalEntryProducts (d : ι → F) (A : Matrix ι ι F) (i j : ι) :
    (A * diagonal d) i j = A i j * d j ∧
    (diagonal d * A) i j = d i * A i j :=
  ⟨Matrix.mul_diagonal _ _ _ _, Matrix.diagonal_mul _ _ _ _⟩

theorem centreAndCentralisersDiagonalEntryCriterion (d : ι → F) (A : Matrix ι ι F) :
    A * diagonal d = diagonal d * A ↔ ∀ i j, A i j * (d j - d i) = 0 := by
  constructor
  · intro h i j
    have e := congrArg (fun M : Matrix ι ι F => M i j) h
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at e
    rw [mul_sub, e, mul_comm (A i j), sub_self]
  · intro h
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    have e := h i j
    rw [mul_sub, sub_eq_zero, mul_comm (A i j) (d i)] at e
    exact e

theorem centreAndCentralisersDistinctDiagonal (d : ι → F) (distinct : Function.Injective d)
    (A : Matrix ι ι F) :
    A * diagonal d = diagonal d * A ↔ A = diagonal (fun i => A i i) := by
  rw [centreAndCentralisersDiagonalEntryCriterion]
  constructor
  · intro h
    ext i j
    by_cases eq : i = j
    · subst j
      simp
    · rw [Matrix.diagonal_apply_ne _ eq]
      exact (mul_eq_zero.mp (h i j)).resolve_right (sub_ne_zero.mpr (distinct.ne (Ne.symm eq)))
  · intro h i j
    by_cases eq : i = j
    · subst j
      simp
    · have off := congrArg (fun M : Matrix ι ι F => M i j) h
      rw [Matrix.diagonal_apply_ne _ eq] at off
      rw [off, zero_mul]

private def ccDiagonalHom : (ι → Fˣ) →* CCGL (ι := ι) (F := F) where
  toFun d :=
    { val := Matrix.diagonal (fun i => (d i : F))
      inv := Matrix.diagonal (fun i => ((↑((d i)⁻¹)) : F))
      val_inv := by
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
        exact funext fun i => by simp
      inv_val := by
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
        exact funext fun i => by simp }
  map_one' := Units.ext (by simp)
  map_mul' _ _ := Units.ext (by simp [Matrix.diagonal_mul_diagonal])

theorem centreAndCentralisersDiagonalGLCriterion (d : ι → Fˣ)
    (A : CCGL (ι := ι) (F := F)) :
    A ∈ Subgroup.centralizer ({ccDiagonalHom d} : Set (CCGL (ι := ι) (F := F))) ↔
      ∀ i j, (A : Matrix ι ι F) i j * ((d j : F) - d i) = 0 := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact ⟨fun h => (centreAndCentralisersDiagonalEntryCriterion _ _).mp (congrArg Units.val h.eq),
    fun h => Units.ext ((centreAndCentralisersDiagonalEntryCriterion _ _).mpr h)⟩

noncomputable def centreAndCentralisersDiagonalGLProduct (d : ι → Fˣ)
    (distinct : Function.Injective (fun i => (d i : F))) :
    (ι → Fˣ) ≃* Subgroup.centralizer ({ccDiagonalHom d} : Set (CCGL (ι := ι) (F := F))) := by
  let S := Subgroup.centralizer ({ccDiagonalHom d} : Set (CCGL (ι := ι) (F := F)))
  let f : (ι → Fˣ) →* S := ccDiagonalHom.codRestrict S (by
    intro e
    apply (centreAndCentralisersDiagonalGLCriterion d _).mpr
    intro i j
    by_cases eq : i = j
    · subst j
      simp
    · change Matrix.diagonal (fun k => (e k : F)) i j * _ = 0
      rw [Matrix.diagonal_apply_ne _ eq, zero_mul])
  refine MulEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    funext i
    apply Units.ext
    have h' := congrArg (fun A : S => (A.val : Matrix ι ι F) i i) h
    change Matrix.diagonal (fun k => (x k : F)) i i =
      Matrix.diagonal (fun k => (y k : F)) i i at h'
    simpa only [Matrix.diagonal_apply_eq] using h'
  · intro A
    have comm : (A.val : Matrix ι ι F) * Matrix.diagonal (fun i => (d i : F)) =
        Matrix.diagonal (fun i => (d i : F)) * A.val := by
      exact (centreAndCentralisersDiagonalEntryCriterion _ _).mpr
        ((centreAndCentralisersDiagonalGLCriterion d A.val).mp A.property)
    have diag := (centreAndCentralisersDistinctDiagonal _ distinct _).mp comm
    have det := A.val.det_ne_zero
    rw [diag, Matrix.det_diagonal] at det
    have each (i : ι) : (A.val : Matrix ι ι F) i i ≠ 0 :=
      Finset.prod_ne_zero_iff.mp det i (Finset.mem_univ _)
    refine ⟨fun i => Units.mk0 _ (each i), Subtype.ext (Units.ext ?_)⟩
    exact diag.symm

private noncomputable def ccTransvectionGL (i j : ι) (h : i ≠ j) (a : F) :
    CCGL (ι := ι) (F := F) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.transvection i j a) (by simp [Matrix.det_transvection_of_ne i j h])

theorem centreAndCentralisersRepeatedDiagonalAdmitsOffDiagonal (d : ι → Fˣ) (i j : ι)
    (different : i ≠ j) (same : d i = d j) :
    ∃ A : CCGL (ι := ι) (F := F),
      A ∈ Subgroup.centralizer ({ccDiagonalHom d} : Set (CCGL (ι := ι) (F := F))) ∧
      (A : Matrix ι ι F) i j ≠ 0 := by
  refine ⟨ccTransvectionGL i j different 1, ?_, ?_⟩
  · apply (centreAndCentralisersDiagonalGLCriterion d _).mpr
    intro a b
    change Matrix.transvection i j (1 : F) a b * _ = 0
    by_cases eq : a = b
    · subst b
      simp
    · simp [Matrix.transvection, Matrix.one_apply_ne eq, Matrix.single_apply]
      rintro rfl rfl
      rw [same, sub_self]
  · change Matrix.transvection i j (1 : F) i j ≠ 0
    simp [Matrix.transvection, Matrix.one_apply_ne different]

theorem centreAndCentralisersGLCentreScalars [Nonempty ι] (A : CCGL (ι := ι) (F := F)) :
    A ∈ Subgroup.center (CCGL (ι := ι) (F := F)) ↔
      ∃ a : Fˣ, (A : Matrix ι ι F) = Matrix.scalar ι (a : F) := by
  constructor
  · intro central
    obtain ⟨a, ha⟩ := Matrix.mem_range_scalar_of_commute_transvectionStruct
      (M := (A : Matrix ι ι F)) (fun t =>
        congrArg Units.val ((Subgroup.mem_center_iff.mp central
          (ccTransvectionGL t.i t.j t.hij t.c))))
    have nz : a ≠ 0 := by
      intro za
      have det := A.det_ne_zero
      rw [← ha] at det
      change (Matrix.diagonal (fun _ : ι => a)).det ≠ 0 at det
      rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, za] at det
      exact det (zero_pow Fintype.card_ne_zero)
    exact ⟨Units.mk0 a nz, ha.symm⟩
  · rintro ⟨a, ha⟩
    apply Subgroup.mem_center_iff.mpr
    intro B
    apply Units.ext
    change (B : Matrix ι ι F) * (A : Matrix ι ι F) = (A : Matrix ι ι F) * B
    rw [ha]
    exact (Matrix.scalar_comm _ (Commute.all _) _).symm

end Diagonal

end

section

open Finset Subgroup

private abbrev CCS4 := Equiv.Perm (Fin 4)
private abbrev CCD4Mod := DihedralGroup 4
private def ccPs : CCS4 := Equiv.swap 0 1
private def ccPt : CCS4 := Equiv.swap 2 3
private def ccPx : CCS4 := ccPs * ccPt
private def ccPu : CCS4 := Equiv.swap 0 2 * Equiv.swap 1 3
private def ccPv : CCS4 := Equiv.swap 0 3 * Equiv.swap 1 2
private def ccPr : CCS4 := Equiv.swap 0 2 * Equiv.swap 2 1 * Equiv.swap 1 3
private def ccC8 : Finset CCS4 := {1, ccPs, ccPt, ccPx, ccPu, ccPv, ccPr, ccPr⁻¹}

private def ccDoubleC := centralizer ({ccPx} : Set CCS4)

private theorem ccDoubleConjugacyClass :
    conjugatesOf ccPx = (({ccPx, ccPu, ccPv} : Finset CCS4) : Set CCS4) := by
  have t : ((univ : Finset CCS4).image fun g => g * ccPx * g⁻¹) = {ccPx, ccPu, ccPv} := by decide
  rw [← t]
  ext g
  simp [conjugatesOf, isConj_iff]

private theorem ccC8Actual : (ccDoubleC : Set CCS4) = ccC8 := by
  have i : ccDoubleC.index = 3 := by
    change (Subgroup.centralizer ({ccPx} : Set CCS4)).index = 3
    rw [Subgroup.index_centralizer_eq_ncard, ccDoubleConjugacyClass, Set.ncard_coe_finset]
    decide
  have card : Nat.card CCS4 = 24 := Nat.card_eq_fintype_card.trans (by decide)
  have size := ccDoubleC.card_mul_index
  rw [i, card] at size
  have eight : Nat.card ccDoubleC = 8 := by omega
  symm
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
  · intro g hg
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    exact (by decide : ∀ a ∈ ccC8, a * ccPx = ccPx * a) g hg
  · change Nat.card ccDoubleC ≤ (ccC8 : Set CCS4).ncard
    rw [eight, Set.ncard_coe_finset]
    decide

theorem centreAndCentralisersS4NonabelianCentraliser :
    ((univ : Finset CCS4).image fun g => g * ccPx * g⁻¹) = {ccPx, ccPu, ccPv} ∧
    ccC8.card = 8 ∧ (∀ g ∈ ccC8, ccPx * g = g * ccPx) ∧
    ccPr ^ 2 = ccPx ∧ ccPs * ccPu = ccPr ∧ ccPu * ccPs = ccPr⁻¹ ∧
    ccPx ∉ center CCS4 ∧ ¬ IsMulCommutative ccDoubleC := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro h
    have e := Subgroup.mem_center_iff.mp h (Equiv.swap 0 2)
    exact (by decide : Equiv.swap (0 : Fin 4) 2 * ccPx ≠ ccPx * Equiv.swap 0 2) e
  · intro h
    have p : ccPs ∈ ccDoubleC := by
      change ccPs ∈ (ccDoubleC : Set CCS4)
      rw [ccC8Actual]
      exact (by decide : ccPs ∈ ccC8)
    have u : ccPu ∈ ccDoubleC := by
      change ccPu ∈ (ccDoubleC : Set CCS4)
      rw [ccC8Actual]
      exact (by decide : ccPu ∈ ccC8)
    have eq := congrArg (fun x : ccDoubleC => x.val) (h.is_comm.comm ⟨ccPs, p⟩ ⟨ccPu, u⟩)
    exact (by decide : ccPs * ccPu ≠ ccPu * ccPs) eq

private def ccSquareImage : CCD4Mod → CCS4
  | .r i => ccPr ^ i.val
  | .sr i => ccPs * ccPr ^ i.val

private def ccSquareHom : CCD4Mod →* CCS4 where
  toFun := ccSquareImage
  map_one' := by decide
  map_mul' x y :=
    (by decide : ∀ a b, ccSquareImage (a * b) = ccSquareImage a * ccSquareImage b) x y

noncomputable def centreAndCentralisersS4CentraliserDihedral :
    CCD4Mod ≃* ccDoubleC := by
  let f := ccSquareHom.codRestrict ccDoubleC (by
    intro g
    change ccSquareHom g ∈ (ccDoubleC : Set CCS4)
    rw [ccC8Actual]
    exact (by decide : ∀ x : CCD4Mod, ccSquareImage x ∈ ccC8) g)
  refine MulEquiv.ofBijective f ⟨?_, ?_⟩
  · intro a b eq
    exact (by decide : ∀ a b : CCD4Mod, ccSquareImage a = ccSquareImage b → a = b) a b
      (congrArg (fun x : ccDoubleC => x.val) eq)
  · intro p
    have classify : ∀ p ∈ ccC8, ∃ d : CCD4Mod, ccSquareImage d = p := by decide
    have hp : p.val ∈ ccC8 := by
      change p.val ∈ (ccC8 : Set CCS4)
      rw [← ccC8Actual]
      exact p.property
    obtain ⟨x, e⟩ := classify _ hp
    exact ⟨x, Subtype.ext e⟩

end

section

section GeneralCentreExercises

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

private abbrev centreExC (x : G) := centralizer ({x} : Set G)

-- x.grp.cosets.centre-and-centralisers.06
theorem centreEx06InverseCancellation (z : G) (hz : z ∈ center G) :
    (∀ g : G, g = z⁻¹ * g * z) ∧ z⁻¹ ∈ center G := by
  have middle (g : G) : g = z⁻¹ * g * z := by
    have eq : z * g = g * z := (mem_center_iff.mp hz g).symm
    have left := congrArg (fun w : G => z⁻¹ * w) eq
    simpa only [inv_mul_cancel_left, mul_assoc] using left
  refine ⟨middle, mem_center_iff.mpr fun g => ?_⟩
  have right := congrArg (fun w : G => w * z⁻¹) (middle g)
  simpa only [mul_inv_cancel_right] using right

-- x.grp.cosets.centre-and-centralisers.07(a)
theorem centreEx07NonabelianDifferent (g : G) (nonabelian : ∃ a b : G, a * b ≠ b * a) :
    center G ≠ centreExC g := by
  intro eq
  by_cases central : g ∈ center G
  · have full : centreExC g = ⊤ := centralizer_eq_top_iff_subset.mpr (Set.singleton_subset_iff.mpr central)
    obtain ⟨a, b, ne⟩ := nonabelian
    have aCentral : a ∈ center G := by rw [eq, full]; exact mem_top _
    exact ne ((mem_center_iff.mp aCentral b).symm)
  · apply central
    rw [eq]
    exact mem_centralizer_singleton_iff.mpr rfl

-- x.grp.cosets.centre-and-centralisers.07(b,c), the false assertions and their actual conditions.
theorem centreEx07IdentityCentraliser : centreExC (1 : G) = ⊤ := by
  apply centralizer_eq_top_iff_subset.mpr
  exact Set.singleton_subset_iff.mpr (center G).one_mem

theorem centreEx07ProperCentraliserIff (g : G) : centreExC g ≠ ⊤ ↔ g ∉ center G := by
  rw [ne_eq, centralizer_eq_top_iff_subset, Set.singleton_subset_iff]
  rfl

theorem centreEx07AbelianCentralisers (commute : ∀ a b : G, a * b = b * a) (g : G) :
    center G = ⊤ ∧ centreExC g = ⊤ := by
  have eq : center G = ⊤ := top_unique fun a _ => mem_center_iff.mpr (fun b => commute b a)
  exact ⟨eq, centralizer_eq_top_iff_subset.mpr (by rw [eq]; exact Set.subset_univ _)⟩

private theorem centreEx07GeneratedInCentraliser (g : G) :
    closure ((center G : Set G) ∪ {g}) ≤ centreExC g := by
  apply (Subgroup.closure_le (K := centreExC g)).mpr
  rintro a (ha | ha)
  · exact center_le_centralizer _ ha
  · obtain rfl := Set.mem_singleton_iff.mp ha
    exact mem_centralizer_singleton_iff.mpr rfl

-- x.grp.cosets.centre-and-centralisers.08(a)
theorem centreEx08Inverse (x : G) : centreExC x = centreExC x⁻¹ := by
  have powers : zpowers x = zpowers x⁻¹ := by
    apply le_antisymm
    · exact zpowers_le.mpr (by simpa only [inv_inv] using (zpowers x⁻¹).inv_mem (mem_zpowers x⁻¹))
    · exact zpowers_le.mpr ((zpowers x).inv_mem (mem_zpowers x))
  calc
    centreExC x = centralizer (zpowers x : Set G) := by
      rw [zpowers_eq_closure, centralizer_closure]
    _ = centralizer (zpowers x⁻¹ : Set G) := by rw [← powers]
    _ = centreExC x⁻¹ := by rw [zpowers_eq_closure, centralizer_closure]

-- x.grp.cosets.centre-and-centralisers.08(b)
theorem centreEx08SquareInclusion (x : G) : centreExC x ≤ centreExC (x ^ 2) := by
  intro g hg
  have comm : x * g = g * x := (mem_centralizer_singleton_iff.mp hg).symm.eq
  apply mem_centralizer_singleton_iff.mpr
  apply Commute.symm
  show x ^ 2 * g = g * x ^ 2
  calc
    x ^ 2 * g = x * (x * g) := by rw [pow_two, mul_assoc]
    _ = x * (g * x) := by rw [comm]
    _ = (x * g) * x := by rw [mul_assoc]
    _ = g * x ^ 2 := by rw [comm, pow_two, mul_assoc]

-- x.grp.cosets.centre-and-centralisers.09(a)
theorem centreEx09ZPowerInclusion (x : G) (k : ℤ) : centreExC x ≤ centreExC (x ^ k) := by
  intro g hg
  have xCommutes : x ∈ centreExC g :=
    mem_centralizer_singleton_iff.mpr (mem_centralizer_singleton_iff.mp hg).symm
  have power := (centreExC g).zpow_mem xCommutes k
  exact mem_centralizer_singleton_iff.mpr (mem_centralizer_singleton_iff.mp power).symm

-- x.grp.cosets.centre-and-centralisers.08(d)
theorem centreEx08OddOrder (x : G) (odd : Odd (orderOf x)) :
    centreExC x = centreExC (x ^ 2) := by
  obtain ⟨m, hm⟩ := odd
  have recover : (x ^ 2) ^ (m + 1) = x := by
    rw [← pow_mul, show 2 * (m + 1) = orderOf x + 1 by omega, pow_succ,
      pow_orderOf_eq_one, one_mul]
  apply le_antisymm (centreEx08SquareInclusion x)
  have incl := centreEx09ZPowerInclusion (x ^ 2) ((m + 1 : ℕ) : ℤ)
  simpa only [zpow_natCast, recover] using incl

-- x.grp.cosets.centre-and-centralisers.09(b)
theorem centreEx09CoprimeZPower (x : G) (k : ℤ)
    (coprime : Int.gcd k (orderOf x : ℤ) = 1) : centreExC x = centreExC (x ^ k) := by
  have eq := Int.gcd_eq_gcd_ab k (orderOf x : ℤ)
  rw [coprime] at eq
  let a := Int.gcdA k (orderOf x : ℤ)
  let b := Int.gcdB k (orderOf x : ℤ)
  have recover : (x ^ k) ^ a = x := by
    have h : (1 : ℤ) = k * a + (orderOf x : ℤ) * b := eq
    calc
      (x ^ k) ^ a = (x ^ k) ^ a * (x ^ (orderOf x : ℤ)) ^ b := by
        rw [zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]
      _ = x ^ (k * a + (orderOf x : ℤ) * b) := by rw [zpow_add, zpow_mul, zpow_mul]
      _ = x := by rw [← h, zpow_one]
  apply le_antisymm (centreEx09ZPowerInclusion x k)
  have incl := centreEx09ZPowerInclusion (x ^ k) a
  rw [recover] at incl
  exact incl

-- x.grp.cosets.centre-and-centralisers.10(a)
theorem centreEx10UniqueInvolution (t : G) (two : orderOf t = 2)
    (unique : ∀ x : G, orderOf x = 2 → x = t) : t ∈ center G := by
  apply mem_center_iff.mpr
  intro g
  have conjugateOrder : orderOf (g * t * g⁻¹) = 2 := by
    calc
      _ = orderOf ((MulAut.conj g) t) := rfl
      _ = orderOf t := (MulAut.conj g).orderOf_eq t
      _ = 2 := two
  have eq := congrArg (fun x : G => x * g) (unique _ conjugateOrder)
  simpa only [inv_mul_cancel_right] using eq

-- x.grp.cosets.centre-and-centralisers.10(b), the two possible conjugates and the class-index rule.
theorem centreEx10NormalOrderThree (N : Subgroup G) [normal : N.Normal] (three : Nat.card N = 3) :
    N ≤ center G ∨ (centralizer (N : Set G)).index = 2 := by
  classical
  let : Finite N := Nat.finite_of_card_ne_zero (by omega)
  have nontrivial : Nontrivial N := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let := nontrivial
  obtain ⟨a, ha⟩ := exists_ne (1 : N)
  have orderA : orderOf a = 3 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp
      (three ▸ orderOf_dvd_natCard a) with one | three
    · exact (ha (orderOf_eq_one_iff.mp one)).elim
    · exact three
  let x : G := a.val
  have xOrder : orderOf x = 3 :=
    (orderOf_injective N.subtype Subtype.val_injective a).trans orderA
  have xN : x ∈ N := a.property
  have xNotOne : x ≠ 1 := fun e => ha (Subtype.ext e)
  have xNeInv : x ≠ x⁻¹ := by
    intro eq
    have h : x ^ 2 = 1 := by
      rw [pow_two]
      calc
        x * x = x * x⁻¹ := congrArg (fun y => x * y) eq
        _ = 1 := mul_inv_cancel x
    have d := orderOf_dvd_iff_pow_eq_one.mpr h
    rw [xOrder] at d
    exact (by decide : ¬ 3 ∣ 2) d
  let s : Finset G := {1, x, x⁻¹}
  have vals : (s : Set G) ⊆ N := by
    intro y hy
    simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact N.one_mem
    · exact xN
    · exact N.inv_mem xN
  have sizeS : s.card = 3 := by
    have invNe : x⁻¹ ≠ 1 := fun h => xNotOne (by simpa only [inv_one, inv_inv] using congrArg Inv.inv h)
    simp [s, xNotOne.symm, invNe.symm, xNeInv]
  have equal : (s : Set G) = N := by
    apply Set.Finite.eq_of_subset_of_card_le (Set.toFinite _) vals
    change Nat.card N ≤ (s : Set G).ncard
    rw [Set.ncard_coe_finset, sizeS, three]
  have span : zpowers x = N := by
    apply le_antisymm (zpowers_le.mpr xN)
    intro y hy
    have ys : y ∈ s := by
      change y ∈ (s : Set G)
      rw [equal]
      exact hy
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at ys
    rcases ys with rfl | rfl | rfl
    · exact (zpowers x).one_mem
    · exact mem_zpowers x
    · exact (zpowers x).inv_mem (mem_zpowers x)
  have cent : centralizer (N : Set G) = centreExC x := by
    rw [← span, zpowers_eq_closure, centralizer_closure]
  let cl := Set.range (fun g : G => g * x * g⁻¹)
  have subset : cl ⊆ {x, x⁻¹} := by
    rintro y ⟨g, rfl⟩
    have inN := normal.conj_mem x xN g
    have inS : g * x * g⁻¹ ∈ s := by
      change g * x * g⁻¹ ∈ (s : Set G)
      rw [equal]
      exact inN
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at inS
    rcases inS with one | a | ai
    · exact (xNotOne (by
        have h := congrArg (fun w : G => g⁻¹ * w * g) one
        simpa [mul_assoc] using h)).elim
    · exact Or.inl a
    · exact Or.inr ai
  have index : (centreExC x).index = Nat.card cl :=
    (Nat.card_congr (Conjugation.conjugationOrbitClassEquivCentralizerCosets x)).symm
  have finitePair : ({x, x⁻¹} : Set G).Finite := (Set.finite_singleton _).insert _
  have finite : cl.Finite := finitePair.subset subset
  let := finite.to_subtype
  have clNe : Nonempty cl := ⟨⟨1 * x * 1⁻¹, 1, rfl⟩⟩
  let := clNe
  have pos : 0 < Nat.card cl := Nat.card_pos
  have le : Nat.card cl ≤ 2 := by
    change cl.ncard ≤ 2
    exact (Set.ncard_le_ncard subset finitePair).trans (Set.ncard_pair xNeInv).le
  have alternatives : (centreExC x).index = 1 ∨ (centreExC x).index = 2 := by omega
  rcases alternatives with one | two
  · exact Or.inl (centralizer_eq_top_iff_subset.mp (cent.trans (index_eq_one.mp one)))
  · exact Or.inr (cent.symm ▸ two)

-- x.grp.cosets.centre-and-centralisers.11(a)
theorem centreEx11Product (H : Type*) [Group H] :
    center (G × H) = (center G).prod (center H) := by
  ext p
  rcases p with ⟨g, h⟩
  constructor
  · intro central
    exact ⟨mem_center_iff.mpr fun a => congrArg Prod.fst (mem_center_iff.mp central (a, 1)),
      mem_center_iff.mpr fun b => congrArg Prod.snd (mem_center_iff.mp central (1, b))⟩
  · rintro ⟨cg, ch⟩
    exact mem_center_iff.mpr (fun p =>
      Prod.ext (mem_center_iff.mp cg p.1) (mem_center_iff.mp ch p.2))

end GeneralCentreExercises
section SmallPermutationCentres

open Subgroup
open scoped Pointwise

private abbrev CentreExS4 := Equiv.Perm (Fin 4)
private abbrev CentreExA4 := alternatingGroup (Fin 4)

private abbrev centreExT12 : CentreExS4 := Equiv.swap 0 1
private abbrev centreExT13 : CentreExS4 := Equiv.swap 0 2
private abbrev centreExT14 : CentreExS4 := Equiv.swap 0 3
private abbrev centreExT23 : CentreExS4 := Equiv.swap 1 2
private abbrev centreExT24 : CentreExS4 := Equiv.swap 1 3
private abbrev centreExT34 : CentreExS4 := Equiv.swap 2 3
private abbrev centreExS4Cycle : CentreExS4 := centreExT12 * centreExT23 * centreExT34

private def centreExA4a : CentreExA4 :=
  ⟨centreExT12 * centreExT23, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def centreExA4b : CentreExA4 :=
  ⟨centreExT12 * centreExT34, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def centreExA4d : CentreExA4 :=
  ⟨centreExT13 * centreExT24, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def centreExA4e : CentreExA4 :=
  ⟨centreExT14 * centreExT23, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

private def centreExA4Klein : Finset CentreExA4 := {1, centreExA4b, centreExA4d, centreExA4e}
private def centreExThreePowers (x : CentreExA4) : Finset CentreExA4 := {1, x, x ^ 2}

private def centreExClassTable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (x : G) : Finset G :=
  Finset.univ.image fun g => g * x * g⁻¹

private def centreExCentTable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (x : G) : Finset G :=
  Finset.univ.filter fun g => g * x = x * g

private theorem centreExCentTableAgree {G : Type*} [Group G] [Fintype G] [DecidableEq G] (x : G) :
    (centreExCentTable x : Set G) = centreExC x := by
  ext g
  simp only [centreExCentTable, Finset.mem_filter, Finset.mem_univ, true_and,
    SetLike.mem_coe, mem_centralizer_singleton_iff]
  rfl

private theorem centreExClassTableAgree {G : Type*} [Group G] [Fintype G] [DecidableEq G] (x : G) :
    (centreExClassTable x : Set G) = Set.range (fun g : G => g * x * g⁻¹) := by
  ext g
  simp [centreExClassTable]

private theorem centreExCentCountFromClass {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (x : G) : (centreExClassTable x).card * Nat.card (centreExC x) = Nat.card G := by
  have hc := (centreExC x).index_mul_card
  have index : (centreExC x).index = (centreExClassTable x).card := by
    change Nat.card (G ⧸ centreExC x) = _
    rw [← Nat.card_congr (Conjugation.conjugationOrbitClassEquivCentralizerCosets x),
      ← centreExClassTableAgree]
    change Nat.card ↥(centreExClassTable x) = _
    exact Nat.card_eq_finsetCard _
  rwa [index] at hc

private theorem centreExCentEqFromSize {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (x : G) (s : Finset G) (sub : (s : Set G) ⊆ centreExC x)
    (size : Nat.card (centreExC x) = s.card) : (centreExC x : Set G) = s := by
  symm
  apply Set.Finite.eq_of_subset_of_card_le (Set.toFinite _) sub
  change Nat.card (centreExC x) ≤ (s : Set G).ncard
  rw [Set.ncard_coe_finset, size]

-- x.grp.cosets.centre-and-centralisers.01(a), class size then order of the cyclic centraliser.
theorem centreEx01A4Centre :
    (center CentreExA4 : Set CentreExA4) = {1} := by
  have whole : Nat.card CentreExA4 = 12 := by rw [Nat.card_eq_fintype_card]; decide
  have classSize : (centreExClassTable centreExA4a).card = 4 := by decide
  have count := centreExCentCountFromClass centreExA4a
  rw [classSize, whole] at count
  have cs : (centreExC centreExA4a : Set CentreExA4) = centreExThreePowers centreExA4a := by
    apply centreExCentEqFromSize
    · intro x hx
      rw [← centreExCentTableAgree centreExA4a]
      exact (by decide : ∀ x : CentreExA4, x ∈ centreExThreePowers centreExA4a →
        x ∈ centreExCentTable centreExA4a) x hx
    · rw [show (centreExThreePowers centreExA4a).card = 3 by decide]
      omega
  have fail : ¬ Commute centreExA4a centreExA4b := by
    change centreExA4a * centreExA4b ≠ centreExA4b * centreExA4a
    decide
  have failSquare : ¬ Commute (centreExA4a ^ 2) centreExA4b := by
    intro sq
    have again := sq.pow_left 2
    rw [show (centreExA4a ^ 2) ^ 2 = centreExA4a by decide] at again
    exact fail again
  have bound : (center CentreExA4 : Set CentreExA4) ⊆ {1} := by
    intro x hx
    have xa := center_le_centralizer ({centreExA4a} : Set CentreExA4) hx
    have xb := center_le_centralizer ({centreExA4b} : Set CentreExA4) hx
    have choices : x ∈ (centreExThreePowers centreExA4a : Set CentreExA4) :=
      cs ▸ (show x ∈ (centreExC centreExA4a : Set CentreExA4) from xa)
    change x ∈ centreExThreePowers centreExA4a at choices
    simp only [centreExThreePowers, Finset.mem_insert, Finset.mem_singleton] at choices
    rcases choices with rfl | rfl | rfl
    · exact Set.mem_singleton _
    · exact (fail (mem_centralizer_singleton_iff.mp xb)).elim
    · exact (failSquare (mem_centralizer_singleton_iff.mp xb)).elim
  exact Set.Subset.antisymm bound (Set.singleton_subset_iff.mpr (center CentreExA4).one_mem)

private def centreExS4Short : Finset CentreExS4 := {1, centreExT12, centreExT34, centreExT12 * centreExT34}
private def centreExS4Long : Finset CentreExS4 :=
  {1, centreExS4Cycle, centreExS4Cycle ^ 2, centreExS4Cycle ^ 3}

-- x.grp.cosets.centre-and-centralisers.01(b), the two class sizes and two centralisers.
theorem centreEx01S4Centre :
    (centreExC centreExT12 : Set CentreExS4) = centreExS4Short ∧
    (centreExC centreExS4Cycle : Set CentreExS4) = centreExS4Long ∧
    (center CentreExS4 : Set CentreExS4) = {1} := by
  have whole : Nat.card CentreExS4 = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  have tCount := centreExCentCountFromClass centreExT12
  have cCount := centreExCentCountFromClass centreExS4Cycle
  rw [show (centreExClassTable centreExT12).card = 6 by decide, whole] at tCount
  rw [show (centreExClassTable centreExS4Cycle).card = 6 by decide, whole] at cCount
  have tSet : (centreExC centreExT12 : Set CentreExS4) = centreExS4Short := by
    apply centreExCentEqFromSize
    · intro x hx
      rw [← centreExCentTableAgree centreExT12]
      exact (by decide : ∀ x : CentreExS4, x ∈ centreExS4Short → x ∈ centreExCentTable centreExT12) x hx
    · rw [show centreExS4Short.card = 4 by decide]; omega
  have cSet : (centreExC centreExS4Cycle : Set CentreExS4) = centreExS4Long := by
    apply centreExCentEqFromSize
    · intro x hx
      rw [← centreExCentTableAgree centreExS4Cycle]
      exact (by decide : ∀ x : CentreExS4, x ∈ centreExS4Long → x ∈ centreExCentTable centreExS4Cycle) x hx
    · rw [show centreExS4Long.card = 4 by decide]; omega
  refine ⟨tSet, cSet, Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr (center CentreExS4).one_mem)⟩
  intro x hx
  have ht := center_le_centralizer ({centreExT12} : Set CentreExS4) hx
  have hc := center_le_centralizer ({centreExS4Cycle} : Set CentreExS4) hx
  have st : x ∈ centreExS4Short := by
    change x ∈ (centreExS4Short : Set CentreExS4)
    rw [← tSet]
    exact ht
  have sc : x ∈ centreExS4Long := by
    change x ∈ (centreExS4Long : Set CentreExS4)
    rw [← cSet]
    exact hc
  exact (by decide : ∀ x : CentreExS4, x ∈ centreExS4Short → x ∈ centreExS4Long → x = 1) x st sc

private theorem centreExA4FixedData (x : CentreExA4) (hx : x ∉ centreExA4Klein) :
    ∃ d : Fin 4, (∀ e : Fin 4, x.val e = e ↔ e = d) ∧
      ∀ g : CentreExA4, g.val d = d → g ∈ centreExThreePowers x :=
  (by decide : ∀ x : CentreExA4, x ∉ centreExA4Klein →
    ∃ d : Fin 4, (∀ e : Fin 4, x.val e = e ↔ e = d) ∧
      ∀ g : CentreExA4, g.val d = d → g ∈ centreExThreePowers x) x hx

-- x.grp.cosets.centre-and-centralisers.02, a centraliser of a 3-cycle fixes its fixed point.
theorem centreEx02ThreeCycleCentraliser (x : CentreExA4) (hx : x ∉ centreExA4Klein) :
    (centreExC x : Set CentreExA4) = centreExThreePowers x := by
  obtain ⟨d, fix, stab⟩ := centreExA4FixedData x hx
  ext g
  constructor
  · intro hg
    have comm := (mem_centralizer_singleton_iff.mp hg).eq
    have e : g.val (x.val d) = x.val (g.val d) :=
      congrArg (fun y : CentreExA4 => y.val d) comm
    rw [(fix d).mpr rfl] at e
    exact stab g ((fix _).mp e.symm)
  · intro hg
    change g ∈ centreExThreePowers x at hg
    simp only [centreExThreePowers, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    · exact (centreExC x).one_mem
    · exact mem_centralizer_singleton_iff.mpr (Commute.refl _)
    · exact mem_centralizer_singleton_iff.mpr ((Commute.refl x).pow_left 2)

private theorem centreExA4Factorisations (x : CentreExA4) (hx : x ∉ centreExA4Klein) :
    Function.Bijective (fun p : ↥centreExA4Klein × Fin 3 => p.1.val * x ^ p.2.val) := by
  let f := fun p : ↥centreExA4Klein × Fin 3 => p.1.val * x ^ p.2.val
  have card : Nat.card (↥centreExA4Klein × Fin 3) = Nat.card CentreExA4 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    decide
  apply (Nat.bijective_iff_injective_and_card f).mpr
  refine ⟨?_, card⟩
  rintro ⟨⟨v,hv⟩,j⟩ ⟨⟨w,hw⟩,k⟩ eq
  change v * x ^ j.val = w * x ^ k.val at eq
  have cross : w⁻¹ * v = x ^ k.val * (x ^ j.val)⁻¹ := by
    calc
      w⁻¹ * v = w⁻¹ * (v * x ^ j.val) * (x ^ j.val)⁻¹ := by group
      _ = w⁻¹ * (w * x ^ k.val) * (x ^ j.val)⁻¹ := by rw [eq]
      _ = x ^ k.val * (x ^ j.val)⁻¹ := by group
  have inV : w⁻¹ * v ∈ centreExA4Klein :=
    (by decide : ∀ w v : CentreExA4, w ∈ centreExA4Klein → v ∈ centreExA4Klein →
      w⁻¹ * v ∈ centreExA4Klein) w v hw hv
  have jEq : j = k :=
    (by decide : ∀ x : CentreExA4, x ∉ centreExA4Klein → ∀ j k : Fin 3,
      x ^ k.val * (x ^ j.val)⁻¹ ∈ centreExA4Klein → j = k) x hx j k (cross ▸ inV)
  subst k
  exact Prod.ext (Subtype.ext (mul_right_cancel eq)) rfl

-- x.grp.cosets.centre-and-centralisers.02, compute each 3-cycle class without a centraliser.
theorem centreEx02ThreeCycleClass (x : CentreExA4) (hx : x ∉ centreExA4Klein) :
    centreExClassTable x = centreExA4Klein.image (fun g => g * x * g⁻¹) ∧
    (centreExClassTable x).card = 4 := by
  obtain ⟨d, fixed, _⟩ := centreExA4FixedData x hx
  have exactClass : centreExClassTable x = centreExA4Klein.image (fun g => g * x * g⁻¹) := by
    ext y
    simp only [centreExClassTable, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨g, rfl⟩
      obtain ⟨⟨⟨v, hv⟩, j⟩, rfl⟩ := (centreExA4Factorisations x hx).2 g
      refine ⟨v, hv, ?_⟩
      have c : Commute (x ^ j.val) x := (Commute.refl x).pow_left _
      change v * x * v⁻¹ = (v * x ^ j.val) * x * (v * x ^ j.val)⁻¹
      calc
        _ = v * (x * x ^ j.val * (x ^ j.val)⁻¹) * v⁻¹ := by group
        _ = _ := by rw [← c.eq]; group
    · rintro ⟨g, _, rfl⟩
      exact ⟨g, rfl⟩
  have inj : Set.InjOn (fun g : CentreExA4 => g * x * g⁻¹) centreExA4Klein := by
    intro v hv w hw eq
    change v * x * v⁻¹ = w * x * w⁻¹ at eq
    have h : v.val d = w.val d := by
      have e : (v * x * v⁻¹).val (w.val d) = w.val d := by
        rw [eq]
        change w.val (x.val (w.val.symm (w.val d))) = w.val d
        rw [Equiv.symm_apply_apply, (fixed d).mpr rfl]
      change v.val (x.val (v.val.symm (w.val d))) = w.val d at e
      have f : x.val (v.val.symm (w.val d)) = v.val.symm (w.val d) :=
        v.val.injective (e.trans (Equiv.apply_symm_apply _ _).symm)
      exact (congrArg v.val ((fixed _).mp f)).symm.trans (Equiv.apply_symm_apply _ _)
    exact (by decide : ∀ d : Fin 4, ∀ v w : CentreExA4, v ∈ centreExA4Klein →
      w ∈ centreExA4Klein → v.val d = w.val d → v = w) d v w hv hw h
  exact ⟨exactClass, by rw [exactClass, Finset.card_image_iff.mpr inj]; decide⟩

-- The two explicit 3-cycle classes with inversion and the involution conjugates.
theorem centreEx02ExplicitClasses :
    let a := centreExA4a
    let V := centreExA4Klein
    (centreExClassTable a).image (fun x => x⁻¹) = centreExClassTable a⁻¹ ∧
    centreExClassTable a = V.image (fun v => v * a * v⁻¹) ∧
    centreExClassTable centreExA4b = V.erase 1 ∧
    a * centreExA4b * a⁻¹ = centreExA4e ∧
    a⁻¹ * centreExA4b * a = centreExA4d := by
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem centreEx02NamedThreeCycleClasses :
    (centreExClassTable centreExA4a).image Subtype.val =
      ({centreExT12 * centreExT23, centreExT13 * centreExT34,
        centreExT14 * centreExT24, centreExT24 * centreExT34} : Finset CentreExS4) ∧
    (centreExClassTable centreExA4a⁻¹).image Subtype.val =
      ({centreExT13 * centreExT23, centreExT14 * centreExT34,
        centreExT12 * centreExT24, centreExT23 * centreExT34} : Finset CentreExS4) := by
  exact ⟨by decide, by decide⟩

theorem centreEx01A4Generation :
    closure ({centreExA4a, centreExA4b} : Set CentreExA4) = ⊤ := by
  let C := closure ({centreExA4a, centreExA4b} : Set CentreExA4)
  have a : centreExA4a ∈ C := subset_closure (by simp)
  have b : centreExA4b ∈ C := subset_closure (by simp)
  have e : centreExA4e ∈ C := by
    rw [← centreEx02ExplicitClasses.2.2.2.1]
    exact C.mul_mem (C.mul_mem a b) (C.inv_mem a)
  have d : centreExA4d ∈ C := by
    rw [← (show centreExA4b * centreExA4e = centreExA4d by decide)]
    exact C.mul_mem b e
  apply top_unique
  intro x _
  obtain ⟨⟨⟨v,hv⟩,j⟩, rfl⟩ := (centreExA4Factorisations centreExA4a (by decide)).2 x
  apply C.mul_mem ?_ (C.pow_mem a _)
  simp only [centreExA4Klein, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact C.one_mem
  · exact b
  · exact d
  · exact e

theorem centreEx01S4HalfCycleConjugation :
    centreExS4Cycle ^ 2 * centreExT12 * (centreExS4Cycle ^ 2)⁻¹ = centreExT34 := by decide

private theorem centreExClassConjugate {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (x g : G) : centreExClassTable (g * x * g⁻¹) = centreExClassTable x := by
  ext y
  simp only [centreExClassTable, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h * g, by group⟩
  · rintro ⟨h, rfl⟩
    exact ⟨h * g⁻¹, by group⟩

theorem centreEx02InvolutionClass (x : CentreExA4) (hx : x ∈ centreExA4Klein) (ne : x ≠ 1) :
    centreExClassTable x = centreExA4Klein.erase 1 := by
  have membership : x ∈ centreExClassTable centreExA4b := by
    rw [centreEx02ExplicitClasses.2.2.1]
    exact Finset.mem_erase.mpr ⟨ne, hx⟩
  obtain ⟨g, hg⟩ := Finset.mem_image.mp membership
  rw [← hg.2, centreExClassConjugate, centreEx02ExplicitClasses.2.2.1]

-- The involution centralisers use the already computed 3-cycle centralisers.
theorem centreEx02InvolutionCentraliser (x : CentreExA4) (hx : x ∈ centreExA4Klein) (ne : x ≠ 1) :
    (centreExC x : Set CentreExA4) = centreExA4Klein := by
  ext g
  constructor
  · intro hg
    by_contra ng
    have sx : x ∈ centreExC g :=
      mem_centralizer_singleton_iff.mpr (mem_centralizer_singleton_iff.mp hg).symm
    have eq := centreEx02ThreeCycleCentraliser g ng
    have xp : x ∈ centreExThreePowers g := by
      change x ∈ (centreExThreePowers g : Set CentreExA4)
      rw [← eq]
      exact sx
    exact (by decide : ∀ x g : CentreExA4, x ∈ centreExA4Klein → x ≠ 1 →
      g ∉ centreExA4Klein → x ∉ centreExThreePowers g) x g hx ne ng xp
  · intro hg
    exact mem_centralizer_singleton_iff.mpr
      ((by decide : ∀ x g : CentreExA4, x ∈ centreExA4Klein → g ∈ centreExA4Klein →
        g * x = x * g) x g hx hg)

-- All remaining types are determined independently, then the numerical products are checked.
theorem centreEx02ElementwiseTables :
    centreExCentTable (1 : CentreExA4) = Finset.univ ∧
    centreExClassTable (1 : CentreExA4) = {1} ∧
    (∀ x : CentreExA4, x ∈ centreExA4Klein → x ≠ 1 →
      centreExClassTable x = centreExA4Klein.erase 1) ∧
    ∀ x : CentreExA4, (centreExClassTable x).card * (centreExCentTable x).card = 12 := by
  exact ⟨by decide, by decide, centreEx02InvolutionClass, by decide⟩

-- x.grp.cosets.centre-and-centralisers.07(d)
theorem centreEx07StrictGeneratedWitness :
    let g := centreExA4b
    g ∉ center CentreExA4 ∧
    closure ((center CentreExA4 : Set CentreExA4) ∪ {g}) ≠ centreExC g := by
  let g := centreExA4b
  have ng : g ∉ center CentreExA4 := by
    change g ∉ (center CentreExA4 : Set CentreExA4)
    rw [centreEx01A4Centre, Set.mem_singleton_iff]
    decide
  have gen : closure ((center CentreExA4 : Set CentreExA4) ∪ {g}) = zpowers g := by
    rw [centreEx01A4Centre, zpowers_eq_closure]
    apply le_antisymm ?_ (Subgroup.closure_mono Set.subset_union_right)
    apply (Subgroup.closure_le (K := closure ({g} : Set CentreExA4))).mpr
    intro x hx
    rcases hx with hx | hx
    · obtain rfl := Set.mem_singleton_iff.mp hx
      exact (closure {g}).one_mem
    · exact subset_closure hx
  refine ⟨ng, ?_⟩
  intro eq
  have c : centreExA4d ∈ centreExC g := by
    change centreExA4d ∈ (centreExC g : Set CentreExA4)
    rw [centreEx02InvolutionCentraliser g (by decide) (by decide)]
    decide
  have inP : centreExA4d ∈ zpowers g := gen ▸ (eq.symm ▸ c)
  have order : orderOf g = 2 := orderOf_eq_prime (by decide) (by decide)
  obtain ⟨j, hj⟩ := mem_zpowers_iff.mp inP
  rw [← zpow_mod_orderOf, order] at hj
  change g ^ (j % (2 : ℤ)) = centreExA4d at hj
  have alt : j % 2 = 0 ∨ j % 2 = 1 := by omega
  rcases alt with z | o
  · rw [z, zpow_zero] at hj
    exact (by decide : (1 : CentreExA4) ≠ centreExA4d) hj
  · rw [o, zpow_one] at hj
    exact (by decide : centreExA4b ≠ centreExA4d) hj

end SmallPermutationCentres
section UnitriangularExercise

open Matrix

@[ext]
private structure CentreExUT (F : Type*) where
  a : F
  b : F
  c : F

private def centreExUTOne {F : Type*} [Field F] : CentreExUT F := ⟨0, 0, 0⟩
private def centreExUTMul {F : Type*} [Field F] (x y : CentreExUT F) : CentreExUT F :=
  ⟨x.a + y.a, x.b + y.b + x.a * y.c, x.c + y.c⟩
private def centreExUTInv {F : Type*} [Field F] (x : CentreExUT F) : CentreExUT F :=
  ⟨-x.a, -x.b + x.a * x.c, -x.c⟩

private instance {F : Type*} [Field F] : Group (CentreExUT F) where
  one := centreExUTOne
  mul := centreExUTMul
  inv := centreExUTInv
  mul_assoc x y z := by
    change centreExUTMul (centreExUTMul x y) z = centreExUTMul x (centreExUTMul y z)
    ext <;> simp only [centreExUTMul] <;> ring
  one_mul x := by
    change centreExUTMul centreExUTOne x = x
    ext <;> simp [centreExUTMul, centreExUTOne]
  mul_one x := by
    change centreExUTMul x centreExUTOne = x
    ext <;> simp [centreExUTMul, centreExUTOne]
  inv_mul_cancel x := by
    change centreExUTMul (centreExUTInv x) x = centreExUTOne
    ext <;> simp [centreExUTMul, centreExUTInv, centreExUTOne]

private def centreExUTMatrix {F : Type*} [Field F] (x : CentreExUT F) :
    Matrix (Fin 3) (Fin 3) F :=
  !![1, x.a, x.b; 0, 1, x.c; 0, 0, 1]

-- x.grp.cosets.centre-and-centralisers.03, the matrix law and the commuting condition.
theorem centreEx03UnitriangularMultiplication {F : Type*} [Field F] (x y : CentreExUT F) :
    centreExUTMatrix x * centreExUTMatrix y = centreExUTMatrix (x * y) := by
  change centreExUTMatrix x * centreExUTMatrix y = centreExUTMatrix (centreExUTMul x y)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [centreExUTMatrix, centreExUTMul, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem centreEx03UnitriangularCommutes {F : Type*} [Field F] (x y : CentreExUT F) :
    x * y = y * x ↔ x.a * y.c = y.a * x.c := by
  constructor
  · intro eq
    have h := congrArg CentreExUT.b eq
    change x.b + y.b + x.a * y.c = y.b + x.b + y.a * x.c at h
    rw [add_comm y.b x.b] at h
    exact add_left_cancel h
  · intro eq
    ext
    · exact add_comm _ _
    · change x.b + y.b + x.a * y.c = y.b + x.b + y.a * x.c
      rw [add_comm y.b x.b, eq]
    · exact add_comm _ _

theorem centreEx03UnitriangularCentre {F : Type*} [Field F] (x : CentreExUT F) :
    x ∈ Subgroup.center (CentreExUT F) ↔ x.a = 0 ∧ x.c = 0 := by
  constructor
  · intro hx
    have h₁ := (centreEx03UnitriangularCommutes ⟨1, 0, 0⟩ x).mp
      (Subgroup.mem_center_iff.mp hx ⟨1, 0, 0⟩)
    have h₂ := (centreEx03UnitriangularCommutes ⟨0, 0, 1⟩ x).mp
      (Subgroup.mem_center_iff.mp hx ⟨0, 0, 1⟩)
    exact ⟨by simpa using h₂.symm, by simpa using h₁⟩
  · rintro ⟨ha, hc⟩
    exact Subgroup.mem_center_iff.mpr fun y =>
      (centreEx03UnitriangularCommutes y x).mpr (by rw [ha, hc, zero_mul, mul_zero])

theorem centreEx03UnitriangularOrders {F : Type*} [Field F] (p : ℕ) (size : Nat.card F = p) :
    Nat.card (CentreExUT F) = p ^ 3 ∧ Nat.card (Subgroup.center (CentreExUT F)) = p := by
  let e : CentreExUT F ≃ F × F × F :=
    ⟨fun x => (x.a, x.b, x.c), fun x => ⟨x.1, x.2.1, x.2.2⟩,
      by rintro ⟨a,b,c⟩; rfl, by rintro ⟨a,b,c⟩; rfl⟩
  let z : Subgroup.center (CentreExUT F) ≃ F :=
    { toFun := fun x => x.val.b
      invFun := fun b => ⟨⟨0, b, 0⟩, (centreEx03UnitriangularCentre _).mpr ⟨rfl, rfl⟩⟩
      left_inv := fun x => Subtype.ext (CentreExUT.ext
        ((centreEx03UnitriangularCentre _).mp x.property).1.symm rfl
        ((centreEx03UnitriangularCentre _).mp x.property).2.symm)
      right_inv := fun _ => rfl }
  exact ⟨by rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, size]; ring,
    (Nat.card_congr z).trans size⟩

theorem centreEx03UnitriangularNoncommuting {F : Type*} [Field F] :
    (⟨1, 0, 0⟩ : CentreExUT F) * ⟨0, 0, 1⟩ ≠ ⟨0, 0, 1⟩ * ⟨1, 0, 0⟩ := by
  intro eq
  have wrong := (centreEx03UnitriangularCommutes _ _).mp eq
  simp at wrong

private def centreExUTProjection {F : Type*} [Field F] : CentreExUT F →* Multiplicative (F × F) where
  toFun x := Multiplicative.ofAdd (x.a, x.c)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem centreEx03UnitriangularProjection {F : Type*} [Field F] :
    Function.Surjective (centreExUTProjection (F := F)) ∧
      (centreExUTProjection (F := F)).ker = Subgroup.center (CentreExUT F) := by
  refine ⟨fun y => ⟨⟨y.toAdd.1, 0, y.toAdd.2⟩, rfl⟩, ?_⟩
  ext x
  rw [centreEx03UnitriangularCentre]
  change ((x.a, x.c) : F × F) = (0, 0) ↔ _
  exact Iff.of_eq (Prod.mk.injEq _ _ _ _)

end UnitriangularExercise

section TwoByTwoExercises

open Matrix Subgroup
open scoped MatrixGroups

variable {F : Type*} [Field F]

private abbrev CentreExMat (F : Type*) := Matrix (Fin 2) (Fin 2) F
private abbrev CentreExGL (F : Type*) [Field F] := Matrix.GeneralLinearGroup (Fin 2) F
private abbrev CentreExSL (F : Type*) [Field F] := Matrix.SpecialLinearGroup (Fin 2) F
private def centreExU : CentreExMat F := !![1, 1; 0, 1]
private def centreExL : CentreExMat F := !![1, 0; 1, 1]
private def centreExJ : CentreExMat F := !![0, -1; 1, 0]

private theorem centreExUMat (A : CentreExMat F) :
    A * centreExU = centreExU * A ↔ A 1 0 = 0 ∧ A 0 0 = A 1 1 := by
  constructor
  · intro eq
    have h₀ := congrArg (fun M : CentreExMat F => M 0 0) eq
    have h₁ := congrArg (fun M : CentreExMat F => M 0 1) eq
    simp [centreExU, Matrix.mul_apply, Fin.sum_univ_two] at h₀ h₁
    exact ⟨h₀, by linear_combination h₁⟩
  · rintro ⟨h₀, h₁⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [centreExU, Matrix.mul_apply, Fin.sum_univ_two, h₀, h₁, add_comm]

private theorem centreExLMat (A : CentreExMat F) :
    A * centreExL = centreExL * A ↔ A 0 1 = 0 ∧ A 0 0 = A 1 1 := by
  constructor
  · intro eq
    have h₀ := congrArg (fun M : CentreExMat F => M 0 0) eq
    have h₁ := congrArg (fun M : CentreExMat F => M 1 0) eq
    simp [centreExL, Matrix.mul_apply, Fin.sum_univ_two] at h₀ h₁
    exact ⟨by linear_combination h₀, by linear_combination -h₁⟩
  · rintro ⟨h₀, h₁⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [centreExL, Matrix.mul_apply, Fin.sum_univ_two, h₀, h₁, add_comm]

private theorem centreExULScalar (A : CentreExMat F)
    (u : A * centreExU = centreExU * A) (l : A * centreExL = centreExL * A) :
    A = A 0 0 • 1 := by
  obtain ⟨a10, eq⟩ := (centreExUMat A).mp u
  obtain ⟨a01, _⟩ := (centreExLMat A).mp l
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a10, a01, eq]

private theorem centreExScalarCommutes (a : F) (A : CentreExMat F) :
    (a • (1 : CentreExMat F)) * A = A * (a • (1 : CentreExMat F)) := by
  rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

private theorem centreExUDet : (centreExU : CentreExMat F).det = 1 := by
  simp [centreExU, Matrix.det_fin_two]

private theorem centreExLDet : (centreExL : CentreExMat F).det = 1 := by
  simp [centreExL, Matrix.det_fin_two]

private theorem centreExJDet : (centreExJ : CentreExMat F).det = 1 := by
  simp [centreExJ, Matrix.det_fin_two]

private def centreExUGL : CentreExGL F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (centreExU (F := F)) (by rw [centreExUDet]; exact one_ne_zero)
private def centreExLGL : CentreExGL F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (centreExL (F := F)) (by rw [centreExLDet]; exact one_ne_zero)
private def centreExJGL : CentreExGL F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (centreExJ (F := F)) (by rw [centreExJDet]; exact one_ne_zero)

-- x.grp.cosets.centre-and-centralisers.04, test central elements against U and L.
theorem centreEx04GeneralLinearCentre (A : CentreExGL F) :
    A ∈ center (CentreExGL F) ↔ ∃ a : F, a ≠ 0 ∧ A.val = a • 1 := by
  constructor
  · intro central
    have au : A.val * centreExU = centreExU * A.val :=
      congrArg Units.val (mem_center_iff.mp central centreExUGL).symm
    have al : A.val * centreExL = centreExL * A.val :=
      congrArg Units.val (mem_center_iff.mp central centreExLGL).symm
    have scalar := centreExULScalar A.val au al
    have det := Matrix.GeneralLinearGroup.det_ne_zero A
    refine ⟨_, ?_, scalar⟩
    intro zero
    rw [scalar, zero, zero_smul, Matrix.det_zero] at det
    exact det rfl
  · rintro ⟨a, _, eq⟩
    apply mem_center_iff.mpr
    intro B
    apply Units.ext
    change B.val * A.val = A.val * B.val
    rw [eq]
    exact (centreExScalarCommutes a B.val).symm

theorem centreEx04SpecialLinearCentre (A : CentreExSL F) :
    A ∈ center (CentreExSL F) ↔ A.val = 1 ∨ A.val = -1 := by
  constructor
  · intro central
    let u : CentreExSL F := ⟨centreExU, centreExUDet⟩
    let l : CentreExSL F := ⟨centreExL, centreExLDet⟩
    have au : A.val * centreExU = centreExU * A.val :=
      congrArg Subtype.val (mem_center_iff.mp central u).symm
    have al : A.val * centreExL = centreExL * A.val :=
      congrArg Subtype.val (mem_center_iff.mp central l).symm
    have scalar := centreExULScalar A.val au al
    have det := A.property
    rw [scalar, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at det
    let a := A.val 0 0
    have factor : (a - 1) * (a + 1) = 0 := by
      change a ^ 2 = 1 at det
      linear_combination det
    rcases mul_eq_zero.mp factor with eq | eq
    · have h : a = 1 := sub_eq_zero.mp eq
      exact Or.inl (by rw [scalar, show A.val 0 0 = 1 from h, one_smul])
    · have h : a = -1 := eq_neg_iff_add_eq_zero.mpr eq
      exact Or.inr (by rw [scalar, show A.val 0 0 = -1 from h, neg_smul, one_smul])
  · rintro (eq | eq) <;> apply mem_center_iff.mpr <;> intro B <;> apply Subtype.ext
    · change B.val * A.val = A.val * B.val
      rw [eq, mul_one, one_mul]
    · change B.val * A.val = A.val * B.val
      rw [eq, mul_neg, neg_mul, mul_one, one_mul]

theorem centreEx04MinusIdentityCoincides :
    (-1 : CentreExMat F) = 1 ↔ (2 : F) = 0 := by
  constructor
  · intro eq
    have h := congrArg (fun M : CentreExMat F => M 0 0) eq
    simp at h
    linear_combination -h
  · intro eq
    have h : -(1 : F) = 1 := by linear_combination -eq
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h]

private def centreExD (l m : F) : CentreExMat F := !![l, 0; 0, m]

private theorem centreExDMat (A : CentreExMat F) {l m : F} (distinct : l ≠ m) :
    A * centreExD l m = centreExD l m * A ↔ A 0 1 = 0 ∧ A 1 0 = 0 := by
  constructor
  · intro eq
    have h₀ := congrArg (fun M : CentreExMat F => M 0 1) eq
    have h₁ := congrArg (fun M : CentreExMat F => M 1 0) eq
    simp [centreExD, Matrix.mul_apply, Fin.sum_univ_two] at h₀ h₁
    have f₀ : (m - l) * A 0 1 = 0 := by linear_combination h₀
    have f₁ : (l - m) * A 1 0 = 0 := by linear_combination h₁
    exact ⟨(mul_eq_zero.mp f₀).resolve_left (sub_ne_zero.mpr distinct.symm),
      (mul_eq_zero.mp f₁).resolve_left (sub_ne_zero.mpr distinct)⟩
  · rintro ⟨a01, a10⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [centreExD, Matrix.mul_apply, Fin.sum_univ_two, a01, a10, mul_comm]

private theorem centreExJMat (A : CentreExMat F) :
    A * centreExJ = centreExJ * A ↔ A 0 1 = -A 1 0 ∧ A 0 0 = A 1 1 := by
  constructor
  · intro eq
    have h₀ := congrArg (fun M : CentreExMat F => M 0 0) eq
    have h₁ := congrArg (fun M : CentreExMat F => M 1 0) eq
    simpa [centreExJ, Matrix.mul_apply, Fin.sum_univ_two, eq_comm] using And.intro h₀ h₁
  · rintro ⟨a01, eq⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [centreExJ, Matrix.mul_apply, Fin.sum_univ_two, a01, eq]

private theorem centreExDiagonalForm (A : CentreExMat F) (b : A 0 1 = 0) (c : A 1 0 = 0) :
    A = centreExD (A 0 0) (A 1 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [centreExD, b, c]

private def centreExN : CentreExMat F := !![0, 1; 0, 0]

private theorem centreExShearForm (A : CentreExMat F) (c : A 1 0 = 0) (eq : A 0 0 = A 1 1) :
    A = A 0 0 • 1 + A 0 1 • centreExN := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [centreExN, c, eq]

private theorem centreExQuarterForm (A : CentreExMat F) (b : A 0 1 = -A 1 0)
    (eq : A 0 0 = A 1 1) : A = A 0 0 • 1 + A 1 0 • centreExJ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [centreExJ, b, eq]

private theorem centreExSingleMatrixSpanCommutes (M : CentreExMat F) (a b c d : F) :
    (a • (1 : CentreExMat F) + b • M) * (c • 1 + d • M) =
      (c • 1 + d • M) * (a • 1 + b • M) := by
  have h₁ : Commute (a • (1 : CentreExMat F)) (c • 1 + d • M) :=
    centreExScalarCommutes a _
  have h₂ : Commute (b • M) (c • (1 : CentreExMat F)) := (centreExScalarCommutes c _).symm
  have h₃ : Commute (b • M) (d • M) :=
    ((Commute.refl M).smul_left b).smul_right d
  exact (h₁.add_left (h₂.add_right h₃)).eq

-- x.grp.cosets.centre-and-centralisers.05(a)
theorem centreEx05DiagonalCentraliser {l m : F} (ln : l ≠ 0) (mn : m ≠ 0) (distinct : l ≠ m) :
    let D : CentreExGL F := Matrix.GeneralLinearGroup.mkOfDetNeZero (centreExD l m)
      (by simpa [centreExD, Matrix.det_fin_two] using mul_ne_zero ln mn)
    (∀ A : CentreExGL F, A ∈ centreExC D ↔ A.val 0 1 = 0 ∧ A.val 1 0 = 0) ∧
    (∀ A B : CentreExGL F, A ∈ centreExC D → B ∈ centreExC D → A * B = B * A) := by
  let D : CentreExGL F := Matrix.GeneralLinearGroup.mkOfDetNeZero (centreExD l m)
    (by simpa [centreExD, Matrix.det_fin_two] using mul_ne_zero ln mn)
  have cond (A : CentreExGL F) : A ∈ centreExC D ↔ A.val 0 1 = 0 ∧ A.val 1 0 = 0 := by
    rw [mem_centralizer_singleton_iff]
    exact (Units.val_injective.eq_iff.symm : _).trans (centreExDMat A.val distinct)
  refine ⟨cond, fun A B a b => ?_⟩
  apply Units.ext
  change A.val * B.val = B.val * A.val
  rw [centreExDiagonalForm A.val ((cond A).mp a).1 ((cond A).mp a).2,
    centreExDiagonalForm B.val ((cond B).mp b).1 ((cond B).mp b).2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [centreExD, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

-- x.grp.cosets.centre-and-centralisers.05(b)
theorem centreEx05ShearCentraliser :
    (∀ A : CentreExGL F, A ∈ centreExC centreExUGL ↔
      A.val 1 0 = 0 ∧ A.val 0 0 = A.val 1 1 ∧ A.val 0 0 ≠ 0) ∧
    (∀ A B : CentreExGL F, A ∈ centreExC centreExUGL → B ∈ centreExC centreExUGL →
      A * B = B * A) := by
  have cond (A : CentreExGL F) : A ∈ centreExC centreExUGL ↔ A.val 1 0 = 0 ∧ A.val 0 0 = A.val 1 1 := by
    rw [mem_centralizer_singleton_iff]
    exact (Units.val_injective.eq_iff.symm : _).trans (centreExUMat A.val)
  refine ⟨fun A => ?_, fun A B a b => ?_⟩
  · rw [cond]
    constructor
    · rintro ⟨c, eq⟩
      have h := Matrix.GeneralLinearGroup.det_ne_zero A
      rw [Matrix.det_fin_two, c, mul_zero, sub_zero, ← eq] at h
      exact ⟨c, eq, fun z => h (by rw [z, zero_mul])⟩
    · rintro ⟨c, eq, _⟩
      exact ⟨c, eq⟩
  · apply Units.ext
    change A.val * B.val = B.val * A.val
    rw [centreExShearForm A.val ((cond A).mp a).1 ((cond A).mp a).2,
      centreExShearForm B.val ((cond B).mp b).1 ((cond B).mp b).2]
    exact centreExSingleMatrixSpanCommutes _ _ _ _ _

-- x.grp.cosets.centre-and-centralisers.05(c)
theorem centreEx05QuarterTurnCentraliser :
    (∀ A : CentreExGL F, A ∈ centreExC centreExJGL ↔
      A.val 0 1 = -A.val 1 0 ∧ A.val 0 0 = A.val 1 1 ∧
      A.val 0 0 ^ 2 + A.val 1 0 ^ 2 ≠ 0) ∧
    (∀ A B : CentreExGL F, A ∈ centreExC centreExJGL → B ∈ centreExC centreExJGL →
      A * B = B * A) := by
  have cond (A : CentreExGL F) : A ∈ centreExC centreExJGL ↔
      A.val 0 1 = -A.val 1 0 ∧ A.val 0 0 = A.val 1 1 := by
    rw [mem_centralizer_singleton_iff]
    exact (Units.val_injective.eq_iff.symm : _).trans (centreExJMat A.val)
  refine ⟨fun A => ?_, fun A B a b => ?_⟩
  · rw [cond]
    constructor
    · rintro ⟨b, eq⟩
      have h := Matrix.GeneralLinearGroup.det_ne_zero A
      rw [Matrix.det_fin_two, b, ← eq, neg_mul, sub_neg_eq_add, ← pow_two, ← pow_two] at h
      exact ⟨b, eq, h⟩
    · rintro ⟨b, eq, _⟩
      exact ⟨b, eq⟩
  · apply Units.ext
    change A.val * B.val = B.val * A.val
    rw [centreExQuarterForm A.val ((cond A).mp a).1 ((cond A).mp a).2,
      centreExQuarterForm B.val ((cond B).mp b).1 ((cond B).mp b).2]
    exact centreExSingleMatrixSpanCommutes _ _ _ _ _

private def centreExQuarterMatrix (a b : F) : CentreExMat F := !![a, -b; b, a]

private theorem centreExQuarterDet (a b : F) :
    (centreExQuarterMatrix a b).det = a ^ 2 + b ^ 2 := by
  simp [centreExQuarterMatrix, Matrix.det_fin_two, pow_two]

private noncomputable def centreExQuarterParams :
    centreExC (centreExJGL (F := F)) ≃ {p : F × F // p.1 ^ 2 + p.2 ^ 2 ≠ 0} where
  toFun A :=
    ⟨(A.val.val 0 0, A.val.val 1 0), ((centreEx05QuarterTurnCentraliser.1 A.val).mp A.property).2.2⟩
  invFun x := by
    let A := Matrix.GeneralLinearGroup.mkOfDetNeZero (centreExQuarterMatrix x.val.1 x.val.2)
      (by rw [centreExQuarterDet]; exact x.property)
    refine ⟨A, (centreEx05QuarterTurnCentraliser.1 A).mpr ?_⟩
    exact ⟨rfl, rfl, x.property⟩
  left_inv A := by
    apply Subtype.ext
    apply Units.ext
    obtain ⟨b, eq, _⟩ := (centreEx05QuarterTurnCentraliser.1 A.val).mp A.property
    change centreExQuarterMatrix (A.val.val 0 0) (A.val.val 1 0) = A.val.val
    ext i j
    fin_cases i <;> fin_cases j <;> simp [centreExQuarterMatrix, b, eq]
  right_inv x := Subtype.ext rfl

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

-- The two isotropic lines meet at zero, leaving sixteen invertible matrices.
theorem centreEx05QuarterTurnOverFive :
    ((centreExQuarterMatrix 1 2 : CentreExMat (ZMod 5))).det = 0 ∧
    (Finset.univ.filter (fun p : ZMod 5 × ZMod 5 => p.1 ^ 2 + p.2 ^ 2 = 0)).card = 9 ∧
    Nat.card (centreExC (centreExJGL (F := ZMod 5))) = 16 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [Nat.card_congr (centreExQuarterParams (F := ZMod 5)), Nat.card_eq_fintype_card]
  decide

private noncomputable def centreExComplexParams :
    {p : ℝ × ℝ // p.1 ^ 2 + p.2 ^ 2 ≠ 0} ≃ ℂˣ where
  toFun x := Units.mk0 ⟨x.val.1, x.val.2⟩ (by
    intro eq
    have e₁ : x.val.1 = 0 := congrArg Complex.re eq
    have e₂ : x.val.2 = 0 := congrArg Complex.im eq
    exact x.property (by rw [e₁, e₂]; norm_num))
  invFun z := ⟨(z.val.re, z.val.im), by
    change z.val.re ^ 2 + z.val.im ^ 2 ≠ 0
    simpa [Complex.normSq_apply, pow_two] using (fun h => z.ne_zero (Complex.normSq_eq_zero.mp h) : Complex.normSq z.val ≠ 0)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Units.ext (Complex.ext rfl rfl)

-- The real centraliser is the nonzero complex numbers with multiplication.
noncomputable def centreEx05RealQuarterTurn :
    centreExC (centreExJGL (F := ℝ)) ≃* ℂˣ where
  toEquiv := centreExQuarterParams.trans centreExComplexParams
  map_mul' A B := by
    apply Units.ext
    obtain ⟨a, _, _⟩ := (centreEx05QuarterTurnCentraliser.1 A.val).mp A.property
    obtain ⟨b, be, _⟩ := (centreEx05QuarterTurnCentraliser.1 B.val).mp B.property
    apply Complex.ext
    · change (A.val.val * B.val.val) 0 0 =
        A.val.val 0 0 * B.val.val 0 0 - A.val.val 1 0 * B.val.val 1 0
      simp [Matrix.mul_apply, Fin.sum_univ_two, a, sub_eq_add_neg]
    · have ae := ((centreEx05QuarterTurnCentraliser.1 A.val).mp A.property).2.1
      change (A.val.val * B.val.val) 1 0 =
        A.val.val 0 0 * B.val.val 1 0 + A.val.val 1 0 * B.val.val 0 0
      simp [Matrix.mul_apply, Fin.sum_univ_two, ae, add_comm]

end TwoByTwoExercises
section SmallCentreWitnesses

open Subgroup

private abbrev CentreExS3 := Equiv.Perm (Fin 3)
private abbrev centreExS3t : CentreExS3 := Equiv.swap 0 1
private abbrev centreExS3c : CentreExS3 := centreExS3t * Equiv.swap 1 2

private abbrev CentreExD4 := DihedralGroup 4
private abbrev centreExD4r : CentreExD4 := DihedralGroup.r 1

private abbrev CentreExQ8 := QuaternionGroup 2
private abbrev centreExQ8minusOne : CentreExQ8 := QuaternionGroup.a 2

private theorem centreExD4HalfTurnCentral : centreExD4r ^ 2 ∈ center CentreExD4 := by
  apply mem_center_iff.mpr
  exact (by decide : ∀ g : CentreExD4, g * centreExD4r ^ 2 = centreExD4r ^ 2 * g)

-- x.grp.cosets.centre-and-centralisers.07(b,c), the cited nonabelian and abelian examples.
theorem centreEx07SmallGroupCounterexamples :
    centreExC (centreExD4r ^ 2) = ⊤ ∧
    ∀ x : Multiplicative (ZMod 4),
      center (Multiplicative (ZMod 4)) = ⊤ ∧ centreExC x = ⊤ := by
  refine ⟨centralizer_eq_top_iff_subset.mpr (Set.singleton_subset_iff.mpr centreExD4HalfTurnCentral), ?_⟩
  intro x
  exact centreEx07AbelianCentralisers (fun a b => mul_comm a b) x

-- x.grp.cosets.centre-and-centralisers.08(c)
theorem centreEx08D4Counterexample :
    (centreExC centreExD4r : Set CentreExD4) =
      {1, centreExD4r, centreExD4r ^ 2, centreExD4r ^ 3} ∧
    centreExC (centreExD4r ^ 2) = ⊤ ∧ centreExC centreExD4r ≠ centreExC (centreExD4r ^ 2) := by
  have eq : (centreExC centreExD4r : Set CentreExD4) =
      {1, centreExD4r, centreExD4r ^ 2, centreExD4r ^ 3} := by
    ext x
    simp only [SetLike.mem_coe, mem_centralizer_singleton_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact (by decide : ∀ x : CentreExD4, x * centreExD4r = centreExD4r * x ↔
      x = 1 ∨ x = centreExD4r ∨ x = centreExD4r ^ 2 ∨ x = centreExD4r ^ 3) x
  refine ⟨eq, centreEx07SmallGroupCounterexamples.1, ?_⟩
  rw [centreEx07SmallGroupCounterexamples.1]
  apply (centreEx07ProperCentraliserIff _).mpr
  intro central
  have h := mem_center_iff.mp central (DihedralGroup.sr 0)
  exact (by decide : (DihedralGroup.sr 0 : CentreExD4) * centreExD4r ≠
    centreExD4r * DihedralGroup.sr 0) h

private theorem centreExS3CycleCentraliser : centreExC centreExS3c = alternatingGroup (Fin 3) := by
  ext x
  rw [Equiv.Perm.mem_alternatingGroup, mem_centralizer_singleton_iff]
  exact (by decide : ∀ x : CentreExS3, x * centreExS3c = centreExS3c * x ↔ x.sign = 1) x

private abbrev CentreExInfinite := Multiplicative ℤ × CentreExS3
private def centreExInfiniteElement : CentreExInfinite := (Multiplicative.ofAdd 1, centreExS3c)

-- x.grp.cosets.centre-and-centralisers.09(c)
theorem centreEx09InfiniteCounterexample :
    let x := centreExInfiniteElement
    ¬ IsOfFinOrder x ∧ centreExC x = (⊤ : Subgroup (Multiplicative ℤ)).prod (alternatingGroup (Fin 3)) ∧
    x ^ 3 = (Multiplicative.ofAdd 3, 1) ∧ centreExC (x ^ 3) = ⊤ ∧
    centreExC x ≠ centreExC (x ^ 3) ∧ centreExC x = centreExC (x ^ 2) := by
  let x := centreExInfiniteElement
  have infinite : ¬ IsOfFinOrder x := by
    intro finite
    obtain ⟨n, pos, zero⟩ := finite.exists_pow_eq_one
    have h := congrArg (fun p : CentreExInfinite => p.1.toAdd) zero
    change n • (1 : ℤ) = 0 at h
    simp at h
    omega
  have cent : centreExC x = (⊤ : Subgroup (Multiplicative ℤ)).prod (alternatingGroup (Fin 3)) := by
    ext p
    rw [mem_centralizer_singleton_iff, ← centreExS3CycleCentraliser]
    constructor
    · intro comm
      exact ⟨mem_top _, mem_centralizer_singleton_iff.mpr (congrArg Prod.snd comm.eq)⟩
    · rintro ⟨_, comm⟩
      exact Prod.ext (mul_comm _ _) (mem_centralizer_singleton_iff.mp comm).eq
  have cube : x ^ 3 = (Multiplicative.ofAdd 3, 1) :=
    Prod.ext rfl (by decide : centreExS3c ^ 3 = 1)
  have full : centreExC (x ^ 3) = ⊤ := by
    apply centralizer_eq_top_iff_subset.mpr
    apply Set.singleton_subset_iff.mpr
    rw [cube]
    exact mem_center_iff.mpr fun p => Prod.ext (mul_comm _ _) (by simp)
  have different : centreExC x ≠ centreExC (x ^ 3) := by
    rw [full]
    apply (centreEx07ProperCentraliserIff _).mpr
    intro h
    have eq := congrArg Prod.snd (mem_center_iff.mp h (1, centreExS3t))
    exact (by decide : centreExS3t * centreExS3c ≠ centreExS3c * centreExS3t) eq
  refine ⟨infinite, cent, cube, full, different, ?_⟩
  have cOdd : Odd (orderOf centreExS3c) := by
    rw [show orderOf centreExS3c = 3 from orderOf_eq_prime (by decide) (by decide)]
    decide
  have evenCent := centreEx08OddOrder centreExS3c cOdd
  apply le_antisymm (centreEx08SquareInclusion x)
  intro p h
  have s : p.2 ∈ centreExC (centreExS3c ^ 2) :=
    mem_centralizer_singleton_iff.mpr (congrArg Prod.snd (mem_centralizer_singleton_iff.mp h).eq)
  rw [← evenCent] at s
  exact mem_centralizer_singleton_iff.mpr
    (Prod.ext (mul_comm _ _) (mem_centralizer_singleton_iff.mp s).eq)

theorem centreEx09InfinitePowerRecovery (a k : ℤ)
    (eq : (centreExInfiniteElement ^ k) ^ a = centreExInfiniteElement) :
    k = 1 ∨ k = -1 := by
  have h := congrArg (fun p : CentreExInfinite => p.1.toAdd) eq
  change a • (k • (1 : ℤ)) = 1 at h
  simp only [Int.zsmul_eq_mul, mul_one] at h
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h with ⟨_, hk⟩ | ⟨_, hk⟩
  · exact Or.inl hk
  · exact Or.inr hk

-- x.grp.cosets.centre-and-centralisers.10(a), the unique involution in Q8.
theorem centreEx10QuaternionInvolution :
    orderOf centreExQ8minusOne = 2 ∧
      (∀ q : CentreExQ8, orderOf q = 2 → q = centreExQ8minusOne) ∧
      centreExQ8minusOne ∈ center CentreExQ8 := by
  have two : orderOf centreExQ8minusOne = 2 := orderOf_eq_prime (by decide) (by decide)
  have unique (q : CentreExQ8) (eq : orderOf q = 2) : q = centreExQ8minusOne :=
    (by decide : ∀ q : CentreExQ8, q ^ 2 = 1 → q ≠ 1 → q = centreExQ8minusOne) q
      ((orderOf_eq_prime_iff (p := 2)).mp eq).1 ((orderOf_eq_prime_iff (p := 2)).mp eq).2
  exact ⟨two, unique, centreEx10UniqueInvolution _ two unique⟩

-- x.grp.cosets.centre-and-centralisers.10(b), an example for each alternative.
theorem centreEx10OrderThreeExamples :
    (centreExS3t * centreExS3c * centreExS3t⁻¹ = centreExS3c⁻¹ ∧
      (centralizer (alternatingGroup (Fin 3) : Set CentreExS3)).index = 2) ∧
    ((⊤ : Subgroup (Multiplicative (ZMod 3))).prod (⊥ : Subgroup CentreExS3) ≤
      center (Multiplicative (ZMod 3) × CentreExS3)) := by
  refine ⟨⟨by decide, ?_⟩, ?_⟩
  · have eq : centralizer (alternatingGroup (Fin 3) : Set CentreExS3) = alternatingGroup (Fin 3) := by
      ext y
      rw [mem_centralizer_iff, Equiv.Perm.mem_alternatingGroup]
      exact (by decide : ∀ y : CentreExS3, (∀ x : CentreExS3, x.sign = 1 → x * y = y * x) ↔
        y.sign = 1) y
    rw [eq, alternatingGroup.index_eq_two]
  · intro p hp
    have e : p.2 = 1 := mem_bot.mp hp.2
    exact mem_center_iff.mpr fun q => Prod.ext (mul_comm _ _) (by
      change q.2 * p.2 = p.2 * q.2
      rw [e, mul_one, one_mul])

theorem centreEx10ExampleSubgroupSizes :
    Nat.card (alternatingGroup (Fin 3)) = 3 ∧
    Nat.card ((⊤ : Subgroup (Multiplicative (ZMod 3))).prod (⊥ : Subgroup CentreExS3)) = 3 := by
  have count := (alternatingGroup (Fin 3)).index_mul_card
  have s3 : Nat.card CentreExS3 = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  rw [alternatingGroup.index_eq_two, s3] at count
  refine ⟨by omega, ?_⟩
  rw [Nat.card_congr (prodEquiv _ _).toEquiv, Nat.card_prod, Subgroup.card_top, Subgroup.card_bot,
    mul_one]
  exact Nat.card_zmod 3

private theorem centreExS3Centre : center CentreExS3 = ⊥ := by
  ext x
  rw [mem_center_iff, mem_bot]
  exact (by decide : ∀ x : CentreExS3, (∀ y : CentreExS3, y*x = x*y) ↔ x = 1) x

private theorem centreExD4CentreMem (x : CentreExD4) :
    x ∈ center CentreExD4 ↔ x = 1 ∨ x = centreExD4r ^ 2 := by
  rw [mem_center_iff]
  exact (by decide : ∀ x : CentreExD4, (∀ y : CentreExD4, y*x = x*y) ↔
    x = 1 ∨ x = centreExD4r ^ 2) x

private theorem centreExQ8CentreMem (x : CentreExQ8) :
    x ∈ center CentreExQ8 ↔ x = 1 ∨ x = centreExQ8minusOne := by
  rw [mem_center_iff]
  exact (by decide : ∀ x : CentreExQ8, (∀ y : CentreExQ8, y*x = x*y) ↔
    x = 1 ∨ x = centreExQ8minusOne) x

-- x.grp.cosets.centre-and-centralisers.11(b), cyclic S3 × C4 centre and noncyclic D4 × Q8 centre.
theorem centreEx11SmallCentres :
    let C₄ := center (CentreExS3 × Multiplicative (ZMod 4))
    let V := center (CentreExD4 × CentreExQ8)
    Nat.card C₄ = 4 ∧ IsCyclic C₄ ∧ Nat.card V = 4 ∧ ¬ IsCyclic V := by
  let C₄ := center (CentreExS3 × Multiplicative (ZMod 4))
  let V := center (CentreExD4 × CentreExQ8)
  have card₄ : Nat.card C₄ = 4 := by
    dsimp only [C₄]
    rw [centreEx11Product, Nat.card_congr (prodEquiv _ _).toEquiv, Nat.card_prod, centreExS3Centre,
      Subgroup.card_bot, Subgroup.center_eq_top, Subgroup.card_top, one_mul]
    exact Nat.card_zmod 4
  have generatorMem : ((1 : CentreExS3), Multiplicative.ofAdd (1 : ZMod 4)) ∈ C₄ := by
    exact mem_center_iff.mpr (fun x => Prod.ext (by simp) (mul_comm _ _))
  let g : C₄ := ⟨_, generatorMem⟩
  have orderg : orderOf g = 4 := by
    have pow : g ^ 4 = 1 := Subtype.ext (by decide : ((1 : CentreExS3), Multiplicative.ofAdd (1 : ZMod 4)) ^ 4 = 1)
    apply (orderOf_eq_iff (by decide : 0 < 4)).mpr
    refine ⟨pow, fun n hn hp eq => ?_⟩
    have z := congrArg (fun y : C₄ => y.val.2.toAdd) eq
    change n • (1 : ZMod 4) = 0 at z
    have dvd : addOrderOf (1 : ZMod 4) ∣ n := addOrderOf_dvd_iff_nsmul_eq_zero.mpr z
    rw [ZMod.addOrderOf_one] at dvd
    omega
  have dCard : Nat.card (center CentreExD4) = 2 := by
    exact (Nat.subtype_card ({1, centreExD4r ^ 2} : Finset CentreExD4)
      (by intro x; simpa only [Finset.mem_insert, Finset.mem_singleton] using (centreExD4CentreMem x).symm)).trans
        (by decide)
  have qCard : Nat.card (center CentreExQ8) = 2 := by
    exact (Nat.subtype_card ({1, centreExQ8minusOne} : Finset CentreExQ8)
      (by intro x; simpa only [Finset.mem_insert, Finset.mem_singleton] using (centreExQ8CentreMem x).symm)).trans
        (by decide)
  have vCard : Nat.card V = 4 := by
    dsimp only [V]
    rw [centreEx11Product, Nat.card_congr (prodEquiv _ _).toEquiv, Nat.card_prod, dCard, qCard]
  refine ⟨card₄, isCyclic_of_orderOf_eq_card g (orderg.trans card₄.symm), vCard, ?_⟩
  rintro ⟨x, hx⟩
  let y : CentreExD4 × CentreExQ8 := x.val
  have hm : y ∈ (center CentreExD4).prod (center CentreExQ8) := by
    rw [← centreEx11Product]
    exact x.property
  have sq₁ : x.val.1 ^ 2 = 1 := by
    rcases (centreExD4CentreMem _).mp hm.1 with h | h <;> rw [h] <;> decide
  have sq₂ : x.val.2 ^ 2 = 1 := by
    rcases (centreExQ8CentreMem _).mp hm.2 with h | h <;> rw [h] <;> decide
  have d := orderOf_dvd_iff_pow_eq_one.mpr (Subtype.ext (Prod.ext sq₁ sq₂) : x ^ 2 = 1)
  rw [orderOf_eq_card_of_forall_mem_zpowers hx, vCard] at d
  exact (by decide : ¬ 4 ∣ 2) d

end SmallCentreWitnesses

end

section

open Subgroup
open scoped BigOperators

variable {G : Type*} [Group G]

private theorem ccLateClassProduct (x : G) :
    (ConjClasses.mk x).carrier.ncard * Nat.card (centralizer ({x} : Set G)) = Nat.card G := by
  have asRange : (ConjClasses.mk x).carrier = Set.range (fun g : G => g * x * g⁻¹) := by
    ext z
    exact isConj_iff
  rw [asRange, ← Nat.card_coe_set_eq, ← Nat.card_congr (classCosetBijectionByConjugation x)]
  exact (centralizer ({x} : Set G)).index_mul_card

private theorem ccLateClassSizeDvd (K : ConjClasses G) :
    K.carrier.ncard ∣ Nat.card G := by
  rcases K with ⟨x⟩
  exact ⟨_, (ccLateClassProduct x).symm⟩

private theorem ccLateSameClassSameCentraliserSize [Finite G] (x y : G)
    (same : ConjClasses.mk x = ConjClasses.mk y) :
    Nat.card (centralizer ({x} : Set G)) = Nat.card (centralizer ({y} : Set G)) := by
  have hx := ccLateClassProduct x
  have hy := ccLateClassProduct y
  rw [same] at hx
  exact Nat.eq_of_mul_eq_mul_left
    ((Set.ncard_pos (Set.toFinite _)).mpr ⟨y, ConjClasses.mem_carrier_mk⟩) (hx.trans hy.symm)

theorem centreExercise17CommutingPairsByClasses [Finite G] :
    Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1} =
      Nat.card (ConjClasses G) * Nat.card G := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let : Fintype (ConjClasses G) := Fintype.ofFinite _
  let _ (K : ConjClasses G) : Fintype K.carrier := Fintype.ofFinite _
  let _ (x : G) : Fintype (centralizer ({x} : Set G)) := Fintype.ofFinite _
  let e : {p : G × G // p.1 * p.2 = p.2 * p.1} ≃ Σ x : G, centralizer ({x} : Set G) :=
    { toFun := fun p => ⟨p.val.1, p.val.2, mem_centralizer_singleton_iff.mpr p.property.symm⟩
      invFun := fun p => ⟨(p.1,p.2.val), (mem_centralizer_singleton_iff.mp p.2.property).eq.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let f (x : G) := Nat.card (centralizer ({x} : Set G))
  have fibre (K : ConjClasses G) :
      Finset.univ.filter (fun x : G => ConjClasses.mk x = K) = K.carrier.toFinset := by
    ext x
    simp [ConjClasses.mem_carrier_iff_mk_eq]
  have sumByClass (K : ConjClasses G) : ∑ x ∈ K.carrier.toFinset, f x = Nat.card G := by
    rcases K with ⟨x⟩
    change (∑ y ∈ (ConjClasses.mk x).carrier.toFinset, f y) = Nat.card G
    rw [Finset.sum_const_nat (m := f x) (fun y hy =>
      ccLateSameClassSameCentraliserSize y x (ConjClasses.mem_carrier_iff_mk_eq.mp (Set.mem_toFinset.mp hy)))]
    have card : (ConjClasses.mk x).carrier.toFinset.card = (ConjClasses.mk x).carrier.ncard := by
      rw [Set.toFinset_card, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    rw [card]
    exact ccLateClassProduct x
  calc
    _ = Nat.card (Σ x : G, centralizer ({x} : Set G)) := Nat.card_congr e
    _ = ∑ x : G, f x := by simp [Nat.card_eq_fintype_card, Fintype.card_sigma, f]
    _ = ∑ K : ConjClasses G, ∑ x ∈ Finset.univ.filter (fun x : G => ConjClasses.mk x = K), f x :=
      (Finset.sum_fiberwise Finset.univ ConjClasses.mk f).symm
    _ = _ := by
      simp only [fibre, sumByClass]
      rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ,
        ← Nat.card_eq_fintype_card (α := ConjClasses G)]

private theorem ccLateFiniteClassCount [Fintype G] {k : ℕ} (rep : Fin k → G)
    (cover : ∀ a : G, ∃ i : Fin k, ∃ g : G, MulAut.conj g (rep i) = a)
    (unique : ∀ i j : Fin k, ∀ g : G, MulAut.conj g (rep i) = rep j → i = j) :
    Nat.card (ConjClasses G) = k := by
  let f : Fin k → ConjClasses G := ConjClasses.mk ∘ rep
  have inj : Function.Injective f := by
    intro i j eq
    obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp eq)
    exact unique i j g hg
  have onto : Function.Surjective f := by
    rintro ⟨a⟩
    obtain ⟨i,g,hg⟩ := cover a
    exact ⟨i, ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g,hg⟩)⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj,onto⟩)).symm.trans (Nat.card_fin k)

private abbrev CC17S3 := Equiv.Perm (Fin 3)
private abbrev CC17S4 := Equiv.Perm (Fin 4)
private abbrev CC17A4 := alternatingGroup (Fin 4)
private def cc17s3Reps : Fin 3 → CC17S3 := ![1, Equiv.swap 0 1, List.formPerm [0,1,2]]
private def cc17s4Three : CC17S4 := List.formPerm [0,1,2]
private def cc17s4Four : CC17S4 := List.formPerm [0,1,2,3]
private def cc17s4Double : CC17S4 := Equiv.swap 0 1 * Equiv.swap 2 3
private def cc17s4Reps : Fin 5 → CC17S4 :=
  ![1, Equiv.swap 0 1, cc17s4Double, cc17s4Three, cc17s4Four]
private def cc17a4Three : CC17A4 := ⟨cc17s4Three, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def cc17a4Double : CC17A4 := ⟨cc17s4Double, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def cc17a4Reps : Fin 4 → CC17A4 := ![1, cc17a4Double, cc17a4Three, cc17a4Three⁻¹]

set_option maxRecDepth 8192 in
theorem centreExercise17ExampleCounts :
    Nat.card (ConjClasses CC17S3) = 3 ∧ Nat.card (ConjClasses CC17A4) = 4 ∧
    Nat.card (ConjClasses CC17S4) = 5 ∧
    Nat.card {p : CC17S3 × CC17S3 // p.1*p.2 = p.2*p.1} = 18 ∧
    Nat.card {p : CC17A4 × CC17A4 // p.1*p.2 = p.2*p.1} = 48 ∧
    Nat.card {p : CC17S4 × CC17S4 // p.1*p.2 = p.2*p.1} = 120 := by
  have h₃ := ccLateFiniteClassCount cc17s3Reps (by decide) (by decide)
  have h₄ := ccLateFiniteClassCount cc17a4Reps (by decide) (by decide)
  have h₅ := ccLateFiniteClassCount cc17s4Reps (by decide) (by decide)
  refine ⟨h₃,h₄,h₅,?_,?_,?_⟩
  · rw [centreExercise17CommutingPairsByClasses, h₃, Nat.card_perm, Nat.card_fin]
    decide
  · rw [centreExercise17CommutingPairsByClasses, h₄, nat_card_alternatingGroup, Nat.card_fin]
    decide
  · rw [centreExercise17CommutingPairsByClasses, h₅, Nat.card_perm, Nat.card_fin]
    decide

private theorem ccLateNoncenterClassCardGTOne [Finite G] (K : ConjClasses.noncenter G) :
    1 < K.val.carrier.ncard := Set.one_lt_ncard_iff_nontrivial.mpr K.property

private theorem ccLateClassCardDivisible [Finite G] {p n : ℕ} (prime : Nat.Prime p)
    (order : Nat.card G = p^n) (K : ConjClasses.noncenter G) :
    p ∣ Nat.card K.val.carrier := by
  have dvd := ccLateClassSizeDvd K.val
  rw [order] at dvd
  obtain ⟨k, _, card⟩ := (Nat.dvd_prime_pow prime).mp dvd
  rw [Nat.card_coe_set_eq, card]
  have kpos : k ≠ 0 := by
    intro z
    have large := ccLateNoncenterClassCardGTOne K
    rw [card,z,pow_zero] at large
    exact (by decide : ¬ (1 : ℕ) < 1) large
  exact dvd_pow_self p kpos

theorem centreExercise18CentreCardByClassEquation [Finite G] {p n : ℕ} (prime : Nat.Prime p)
    (positive : 0 < n) (order : Nat.card G = p^n) :
    p ∣ Nat.card (center G) ∧ p ≤ Nat.card (center G) ∧ center G ≠ ⊥ := by
  classical
  let : Fintype (ConjClasses.noncenter G) := Fintype.ofFinite _
  have equation := Group.nat_card_center_add_sum_card_noncenter_eq_card G
  rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, order] at equation
  have sumDiv : p ∣ ∑ K : ConjClasses.noncenter G, Nat.card K.val.carrier :=
    Finset.dvd_sum (fun K _ => ccLateClassCardDivisible prime order K)
  have groupDiv : p ∣ p^n := dvd_pow_self p positive.ne'
  have centerDiv := (Nat.dvd_add_iff_left sumDiv).mpr (equation.symm ▸ groupDiv)
  have lower := Nat.le_of_dvd (show 0 < Nat.card (center G) from Nat.card_pos) centerDiv
  refine ⟨centerDiv, lower, ?_⟩
  intro bot
  rw [bot, Subgroup.card_bot] at lower
  exact (Nat.not_le.mpr prime.one_lt) lower

end

section

open Subgroup

variable {G : Type*} [Group G]

theorem centreExercise19SymmetricCentreViaRelabelledTranspositions {n : ℕ} (size : 3 ≤ n) :
    center (Equiv.Perm (Fin n)) = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro σ central
  apply Subgroup.mem_bot.mpr
  apply Equiv.ext
  intro a
  change σ a = a
  have twoOthers : 1 < ((Finset.univ : Finset (Fin n)).erase a).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨b,hb,c,hc,bc⟩ := Finset.one_lt_card.mp twoOthers
  have ab := (Finset.mem_erase.mp hb).1.symm
  have ac := (Finset.mem_erase.mp hc).1.symm
  have preserves (d : Fin n) (ad : a ≠ d) : σ a ∈ ({a,d} : Finset (Fin n)) := by
    have commute := (Subgroup.mem_center_iff.mp central (Equiv.swap a d)).symm
    have relabel : Equiv.swap (σ a) (σ d) = Equiv.swap a d := by
      rw [Equiv.swap_apply_apply, commute, mul_inv_cancel_right]
    have ends := congrArg Equiv.Perm.supportFinset relabel
    rw [Equiv.Perm.supportFinset_swap (σ.injective.ne ad), Equiv.Perm.supportFinset_swap ad] at ends
    rw [← ends]
    exact Finset.mem_insert_self _ _
  have intoB := preserves b ab
  have intoC := preserves c ac
  simp only [Finset.mem_insert, Finset.mem_singleton] at intoB intoC
  rcases intoB with e | e
  · exact e
  · exact intoC.resolve_right (fun k => bc (e.symm.trans k))

theorem centreExercise19SmallSymmetricGroupsEntirelyCentral :
    center (Equiv.Perm (Fin 1)) = ⊤ ∧ center (Equiv.Perm (Fin 2)) = ⊤ := by
  constructor
  · apply top_unique
    intro x _
    exact Subgroup.mem_center_iff.mpr ((by decide : ∀ x y : Equiv.Perm (Fin 1), y*x = x*y) x)
  · apply top_unique
    intro x _
    exact Subgroup.mem_center_iff.mpr ((by decide : ∀ x y : Equiv.Perm (Fin 2), y*x = x*y) x)

private abbrev ccLateCentralizer {U : Type*} [Group U] (x : U) :=
  centralizer ({x} : Set U)

private def ccLatePowers {U : Type*} [Group U] [DecidableEq U] (x : U) (n : ℕ) : Finset U :=
  (Finset.range n).image (x ^ ·)

private theorem ccLatePowersCarrier {U : Type*} [Group U] [DecidableEq U] (x : U) (n : ℕ)
    (ord : orderOf x = n) (pos : 0 < n) :
    (ccLatePowers x n : Set U) = zpowers x := by
  ext y
  have finite : IsOfFinOrder x := orderOf_pos_iff.mp (ord.symm ▸ pos)
  have exactPowers := finite.mem_zpowers_iff_mem_range_orderOf (y := y)
  rw [ord] at exactPowers
  exact exactPowers.symm

private theorem ccLateCentralizerEqualsPowersByTable {U : Type*} [Group U] [DecidableEq U]
    (x : U) (n : ℕ) (ord : orderOf x = n) (pos : 0 < n)
    (table : ∀ y : U, y*x = x*y ↔ y ∈ ccLatePowers x n) :
    ccLateCentralizer x = zpowers x := by
  ext y
  rw [mem_centralizer_singleton_iff, ← SetLike.mem_coe, ← ccLatePowersCarrier x n ord pos]
  exact table y

private theorem ccLatePowerMaximal {U : Type*} [Group U] (x : U)
    (equals : ccLateCentralizer x = zpowers x) : IsMaximalAbelian (zpowers x) := by
  apply (maximalAbelianExactlySelfCentralising _).mpr
  conv_lhs => rw [zpowers_eq_closure, centraliserOfClosureByLeastSubgroup]
  exact equals

private def cc20s3Swap : CC17S3 := Equiv.swap 0 1
private def cc20s3Cycle : CC17S3 := List.formPerm [0,1,2]
private abbrev cc20S3A := alternatingGroup (Fin 3)

private theorem ccLateSmallOrder {U : Type*} [Group U] {x : U} {n : ℕ} (pos : 0 < n)
    (pow : x^n = 1) (minimal : ∀ k : Fin n, 0 < k.val → x^k.val ≠ 1) : orderOf x = n :=
  (orderOf_eq_iff pos).mpr ⟨pow, fun k b p => minimal ⟨k,b⟩ p⟩

private theorem cc20S3CycleOrder : orderOf cc20s3Cycle = 3 :=
  orderOf_eq_prime (p := 3) (by decide) (by decide)

theorem centreExercise20S3MaximalAbelianDifferentOrders :
    IsMaximalAbelian (zpowers cc20s3Swap) ∧ IsMaximalAbelian cc20S3A ∧
    Nat.card (zpowers cc20s3Swap) = 2 ∧ Nat.card cc20S3A = 3 := by
  have st : orderOf cc20s3Swap = 2 := orderOf_eq_prime (p := 2) (by decide) (by decide)
  have A : cc20S3A = zpowers cc20s3Cycle := by
    ext x
    change x ∈ alternatingGroup (Fin 3) ↔ x ∈ (zpowers cc20s3Cycle : Set CC17S3)
    rw [Equiv.Perm.mem_alternatingGroup, ← ccLatePowersCarrier cc20s3Cycle 3 cc20S3CycleOrder (by decide)]
    exact (by decide : ∀ x : CC17S3, x.sign = 1 ↔ x ∈ ccLatePowers cc20s3Cycle 3) x
  rw [A, Nat.card_zpowers, Nat.card_zpowers]
  exact ⟨ccLatePowerMaximal _ (ccLateCentralizerEqualsPowersByTable _ _ st (by decide) (by decide)),
    ccLatePowerMaximal _ (ccLateCentralizerEqualsPowersByTable _ _ cc20S3CycleOrder (by decide) (by decide)),
    st, cc20S3CycleOrder⟩

theorem centreExercise20NoSmallerDifferentMaximalAbelianOrder [Finite G] (small : Nat.card G < 6)
    (A B : Subgroup G) (a : IsMaximalAbelian A) (b : IsMaximalAbelian B) :
    Nat.card A = Nat.card B := by
  let : IsMulCommutative G := Arche.Lessons.Cosets.NormalSubgroups.groupsOfOrderLessThanSixCommutative small
  have topAb : IsMulCommutative (⊤ : Subgroup G) :=
    ⟨⟨fun x y => Subtype.ext (mul_comm' x.val y.val)⟩⟩
  have eqA := a.2 ⊤ topAb le_top
  have eqB := b.2 ⊤ topAb le_top
  exact congrArg (fun H : Subgroup G => Nat.card H) (eqA.symm.trans eqB)

private abbrev CC20Q8 := QuaternionGroup 2
private def cc20i : CC20Q8 := QuaternionGroup.a 1
private def cc20j : CC20Q8 := QuaternionGroup.xa 0
private def cc20k : CC20Q8 := cc20i * cc20j
private def cc20z : CC20Q8 := QuaternionGroup.a 2
private def cc20Reps : Fin 3 → CC20Q8 := ![cc20i, cc20j, cc20k]

private theorem cc20Q8Order (i : Fin 3) : orderOf (cc20Reps i) = 4 :=
  ccLateSmallOrder (by decide) ((by decide : ∀ i : Fin 3, (cc20Reps i)^4 = 1) i)
    ((by decide : ∀ i : Fin 3, ∀ k : Fin 4, 0 < k.val → (cc20Reps i)^k.val ≠ 1) i)

private theorem cc20Q8PowerSelfCentralizing (i : Fin 3) :
    ccLateCentralizer (cc20Reps i) = zpowers (cc20Reps i) :=
  ccLateCentralizerEqualsPowersByTable _ _ (cc20Q8Order i) (by decide)
    ((by decide : ∀ i : Fin 3, ∀ y : CC20Q8,
      y*(cc20Reps i) = (cc20Reps i)*y ↔ y ∈ ccLatePowers (cc20Reps i) 4) i)

theorem centreExercise20Q8MaximalAbelianExactlyThree (H : Subgroup CC20Q8) :
    (IsMaximalAbelian H ↔ ∃ i : Fin 3, H = zpowers (cc20Reps i)) ∧
    (∀ i : Fin 3, Nat.card (zpowers (cc20Reps i)) = 4) := by
  refine ⟨?_, fun i => (Nat.card_zpowers _).trans (cc20Q8Order i)⟩
  constructor
  · intro hm
    by_cases central : ∀ x ∈ H, x = 1 ∨ x = cc20z
    · have hcont : H ≤ zpowers cc20i := by
        intro x hx
        rcases central x hx with rfl | rfl
        · exact (zpowers _).one_mem
        · exact mem_zpowers_iff.mpr ⟨2, by decide⟩
      exact ⟨0, (hm.2 _ inferInstance hcont).symm⟩
    · push Not at central
      obtain ⟨x, hx, ne1, nez⟩ := central
      obtain ⟨i, centreEq⟩ := (by decide : ∀ x : CC20Q8, x ≠ 1 → x ≠ cc20z →
        ∃ i : Fin 3, ∀ y : CC20Q8, y*x = x*y ↔ y*(cc20Reps i) = (cc20Reps i)*y) x ne1 nez
      have inside : H ≤ zpowers (cc20Reps i) := by
        rw [← cc20Q8PowerSelfCentralizing]
        intro y hy
        let := hm.1
        exact mem_centralizer_singleton_iff.mpr
          ((centreEq y).mp (congrArg (fun p : H => p.val) (mul_comm' (⟨y,hy⟩ : H) ⟨x,hx⟩)))
      exact ⟨i, (hm.2 _ inferInstance inside).symm⟩
  · rintro ⟨i, rfl⟩
    exact ccLatePowerMaximal _ (cc20Q8PowerSelfCentralizing i)

theorem centreExercise20S4LargerExample :
    IsMaximalAbelian (zpowers cc17s4Three) ∧ IsMaximalAbelian (zpowers cc17s4Four) ∧
    Nat.card (zpowers cc17s4Three) = 3 ∧ Nat.card (zpowers cc17s4Four) = 4 := by
  have h₃ : orderOf cc17s4Three = 3 := orderOf_eq_prime (p := 3) (by decide) (by decide)
  have h₄ : orderOf cc17s4Four = 4 := ccLateSmallOrder (by decide) (by decide) (by decide)
  rw [Nat.card_zpowers, Nat.card_zpowers]
  exact ⟨ccLatePowerMaximal _ (ccLateCentralizerEqualsPowersByTable _ _ h₃ (by decide) (by decide)),
    ccLatePowerMaximal _ (ccLateCentralizerEqualsPowersByTable _ _ h₄ (by decide) (by decide)), h₃, h₄⟩

private abbrev CC21S5 := Equiv.Perm (Fin 5)
private def cc21s5Three : CC21S5 := List.formPerm [0,1,2]
private def cc21s5Swap : CC21S5 := Equiv.swap 3 4
private def cc21s5Product : CC21S5 := cc21s5Three * cc21s5Swap

private def cc21Conjugates {U : Type*} [Group U] [Fintype U] [DecidableEq U] (g : U) : Finset U :=
  Finset.univ.image (fun a : U => MulAut.conj a g)

private theorem cc21Card {U : Type*} [Group U] [Fintype U] [DecidableEq U] (g : U) :
    (ConjClasses.mk g).carrier.ncard = (cc21Conjugates g).card := by
  have eq : (ConjClasses.mk g).carrier = (cc21Conjugates g : Set U) := by
    ext x
    change IsConj g x ↔ x ∈ cc21Conjugates g
    simp [cc21Conjugates, isConj_iff]
  rw [eq, Set.ncard_coe_finset]

set_option maxRecDepth 8192 in
theorem centreExercise21ThreeCycleCentralisers :
    ccLateCentralizer cc17s4Three = zpowers cc17s4Three ∧
    ccLateCentralizer cc21s5Three = zpowers cc21s5Product ∧
    Nat.card (ccLateCentralizer cc17s4Three) = 3 ∧ Nat.card (ccLateCentralizer cc21s5Three) = 6 ∧
    (ccLateCentralizer cc21s5Three : Set CC21S5) =
      {g | ∃ x ∈ zpowers cc21s5Three, ∃ y ∈ zpowers cc21s5Swap, g = x*y} := by
  have h₃ : orderOf cc17s4Three = 3 := orderOf_eq_prime (p := 3) (by decide) (by decide)
  have h₅ : orderOf cc21s5Three = 3 := orderOf_eq_prime (p := 3) (by decide) (by decide)
  have h₂ : orderOf cc21s5Swap = 2 := orderOf_eq_prime (p := 2) (by decide) (by decide)
  have commute : Commute cc21s5Three cc21s5Swap := (by decide : cc21s5Three*cc21s5Swap = cc21s5Swap*cc21s5Three)
  have h₆ : orderOf cc21s5Product = 6 := by
    have e := commute.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [h₅,h₂]; decide)
    rw [h₅,h₂] at e
    exact e
  have s4Num : (cc21Conjugates cc17s4Three).card = 8 := by decide
  have s5Num : (cc21Conjugates cc21s5Three).card = 20 := by decide
  have product₄ := ccLateClassProduct cc17s4Three
  have product₅ := ccLateClassProduct cc21s5Three
  rw [cc21Card, s4Num, Nat.card_perm, Nat.card_fin] at product₄
  rw [cc21Card, s5Num, Nat.card_perm, Nat.card_fin] at product₅
  change 8 * Nat.card (ccLateCentralizer cc17s4Three) = 24 at product₄
  change 20 * Nat.card (ccLateCentralizer cc21s5Three) = 120 at product₅
  have card₄ : Nat.card (ccLateCentralizer cc17s4Three) = 3 := by omega
  have card₅ : Nat.card (ccLateCentralizer cc21s5Three) = 6 := by omega
  have incl₄ : zpowers cc17s4Three ≤ ccLateCentralizer cc17s4Three :=
    zpowers_le.mpr (mem_centralizer_singleton_iff.mpr (Commute.refl _))
  have incl₅ : zpowers cc21s5Product ≤ ccLateCentralizer cc21s5Three :=
    zpowers_le.mpr (mem_centralizer_singleton_iff.mpr ((Commute.refl _).mul_left commute.symm))
  have eq₄ := (Subgroup.eq_of_le_of_card_ge incl₄ (by rw [card₄,Nat.card_zpowers,h₃])).symm
  have eq₅ := (Subgroup.eq_of_le_of_card_ge incl₅ (by rw [card₅,Nat.card_zpowers,h₆])).symm
  refine ⟨eq₄, eq₅, card₄, card₅, ?_⟩
  rw [eq₅, ← ccLatePowersCarrier cc21s5Product 6 h₆ (by decide)]
  ext g
  change g ∈ ccLatePowers cc21s5Product 6 ↔
    ∃ x ∈ (zpowers cc21s5Three : Set CC21S5), ∃ y ∈ (zpowers cc21s5Swap : Set CC21S5), g = x*y
  rw [← ccLatePowersCarrier cc21s5Three 3 h₅ (by decide),
    ← ccLatePowersCarrier cc21s5Swap 2 h₂ (by decide)]
  exact (by decide : ∀ g : CC21S5, g ∈ ccLatePowers cc21s5Product 6 ↔
    ∃ x ∈ ccLatePowers cc21s5Three 3, ∃ y ∈ ccLatePowers cc21s5Swap 2, g = x*y) g

end

section

open Subgroup
open scoped BigOperators

variable {G : Type*} [Group G]

theorem centreExercise22CentreHasPrimeOrder [Finite G] {p : ℕ} (prime : Nat.Prime p)
    (size : Nat.card G = p^3) (nonabelian : ¬ ∀ a b : G, a*b = b*a) :
    Nat.card (center G) = p := by
  have large := (centreExercise18CentreCardByClassEquation prime (by decide : 0 < 3) size).2.1
  have proper : center G < ⊤ := lt_top_iff_ne_top.mpr (fun equality => nonabelian (fun a b =>
    Subgroup.mem_center_iff.mp (equality.symm ▸ (Subgroup.mem_top b)) a))
  have small := card_lt_of_lt proper
  rw [Subgroup.card_top, size] at small
  have dvd := (center G).card_subgroup_dvd_card
  rw [size] at dvd
  obtain ⟨k, hk, card⟩ := (Nat.dvd_prime_pow prime).mp dvd
  interval_cases k
  · rw [card, pow_zero] at large
    exact ((Nat.not_le.mpr prime.one_lt) large).elim
  · simpa only [pow_one] using card
  · have quotientSize : (center G).index = p := by
      apply Nat.eq_of_mul_eq_mul_right (pow_pos prime.pos 2)
      have product := (center G).index_mul_card
      rw [card, size] at product
      exact product.trans (by ring)
    exact (centreExercise14IndexNotPrime (G := G) (quotientSize.symm ▸ prime)).elim
  · exact ((Nat.not_lt_of_ge card.ge) small).elim

theorem centreExercise22NoncentralCentraliserHasPrimeSquaredOrder [Finite G]
    {p : ℕ} (prime : Nat.Prime p) (size : Nat.card G = p^3)
    (nonabelian : ¬ ∀ a b : G, a*b = b*a) (x : G) (noncentral : x ∉ center G) :
    Nat.card (ccLateCentralizer x) = p^2 := by
  obtain ⟨inf, sup⟩ := centraliserStrictlyBetweenForNoncentralPoint x noncentral
  have low := card_lt_of_lt inf
  rw [centreExercise22CentreHasPrimeOrder prime size nonabelian] at low
  have high := card_lt_of_lt sup
  rw [Subgroup.card_top, size] at high
  have dvd := (ccLateCentralizer x).card_subgroup_dvd_card
  rw [size] at dvd
  obtain ⟨k, hk, card⟩ := (Nat.dvd_prime_pow prime).mp dvd
  interval_cases k
  · rw [card, pow_zero] at low
    exact ((Nat.not_lt_of_ge prime.one_lt.le) low).elim
  · rw [card, pow_one] at low
    exact (Nat.lt_irrefl _ low).elim
  · exact card
  · exact ((Nat.not_lt_of_ge card.ge) high).elim

private theorem cc22NoncentralClassSize [Finite G] {p : ℕ} (prime : Nat.Prime p)
    (size : Nat.card G = p^3) (nonabelian : ¬ ∀ a b : G, a*b = b*a)
    (K : ConjClasses.noncenter G) : Nat.card K.val.carrier = p := by
  rcases K with ⟨⟨x⟩, hx⟩
  change (ConjClasses.mk x) ∈ ConjClasses.noncenter G at hx
  have noncentral : x ∉ center G := fun h => ((ConjClasses.mk_bijOn G).mapsTo h) hx
  have product := ccLateClassProduct x
  rw [centreExercise22NoncentralCentraliserHasPrimeSquaredOrder prime size nonabelian x noncentral,
    size] at product
  rw [Nat.card_coe_set_eq]
  change (ConjClasses.mk x).carrier.ncard = p
  apply Nat.eq_of_mul_eq_mul_right (pow_pos prime.pos 2)
  exact product.trans (by ring)

theorem centreExercise22NumberOfConjugacyClasses [Finite G] {p : ℕ}
    (prime : Nat.Prime p) (size : Nat.card G = p^3)
    (nonabelian : ¬ ∀ a b : G, a*b = b*a) :
    Nat.card (ConjClasses G) = p^2 + p - 1 := by
  classical
  let : Fintype (ConjClasses.noncenter G) := Fintype.ofFinite _
  have equation := Group.nat_card_center_add_sum_card_noncenter_eq_card G
  rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, size,
    centreExercise22CentreHasPrimeOrder prime size nonabelian] at equation
  have const : (∑ K : ConjClasses.noncenter G, Nat.card K.val.carrier) =
      Nat.card (ConjClasses.noncenter G) * p := by
    rw [Finset.sum_const_nat (fun K _ => cc22NoncentralClassSize prime size nonabelian K),
      Finset.card_univ, Nat.card_eq_fintype_card]
  rw [const] at equation
  have rest : Nat.card (ConjClasses.noncenter G) = p^2-1 := by
    apply Nat.eq_of_mul_eq_mul_right prime.pos
    apply Nat.add_left_cancel (n := p)
    rw [equation, Nat.sub_mul, one_mul]
    have lower : p ≤ p^2 * p := by
      simpa only [one_mul] using Nat.mul_le_mul_right p (Nat.one_le_pow 2 p prime.pos)
    rw [show p^3 = p^2*p by ring]
    omega
  have partition := Nat.card_congr (Equiv.Set.sumCompl (ConjClasses.noncenter G))
  rw [Nat.card_sum, rest, ← Nat.card_congr ((ConjClasses.mk_bijOn G).equiv _)] at partition
  change p^2 - 1 + Nat.card (center G) = Nat.card (ConjClasses G) at partition
  rw [centreExercise22CentreHasPrimeOrder prime size nonabelian] at partition
  have positiveSquare : 1 ≤ p^2 := Nat.one_le_pow 2 p prime.pos
  exact partition.symm.trans (by omega)

private theorem cc22CommutesProbabilityAsFraction [Finite G] {p : ℕ}
    (prime : Nat.Prime p) (size : Nat.card G = p^3)
    (nonabelian : ¬ ∀ a b : G, a*b = b*a) :
    (Nat.card {z : G × G // z.1*z.2 = z.2*z.1} : ℚ) / (Nat.card G : ℚ)^2 =
      ((p^2+p-1 : ℕ) : ℚ) / (p : ℚ)^3 := by
  rw [centreExercise17CommutingPairsByClasses,
    centreExercise22NumberOfConjugacyClasses prime size nonabelian, size, Nat.cast_mul, Nat.cast_pow]
  have ne : (p : ℚ) ≠ 0 := by exact_mod_cast prime.ne_zero
  field_simp

theorem centreExercise22OrderEightChecks :
    Nat.card (ConjClasses (DihedralGroup 4)) = 5 ∧
    Nat.card (ConjClasses (QuaternionGroup 2)) = 5 ∧
    (Nat.card {z : DihedralGroup 4 × DihedralGroup 4 // z.1*z.2 = z.2*z.1} : ℚ) / 8^2 = 5/8 := by
  have dcard : Nat.card (DihedralGroup 4) = 2^3 := by rw [Nat.card_eq_fintype_card]; decide
  have qcard : Nat.card (QuaternionGroup 2) = 2^3 := by rw [Nat.card_eq_fintype_card]; decide
  have dnon : ¬ ∀ a b : DihedralGroup 4, a*b = b*a := by decide
  have qnon : ¬ ∀ a b : QuaternionGroup 2, a*b = b*a := by decide
  refine ⟨centreExercise22NumberOfConjugacyClasses Nat.prime_two dcard dnon,
    centreExercise22NumberOfConjugacyClasses Nat.prime_two qcard qnon, ?_⟩
  have h := cc22CommutesProbabilityAsFraction Nat.prime_two dcard dnon
  rw [dcard] at h
  norm_num at h ⊢
  exact h

end

section

private theorem ccLateFiniteUT {F : Type*} [Field F] [Finite F] : Finite (CentreExUT F) :=
  Finite.of_equiv (F × F × F)
    { toFun := fun x => ⟨x.1,x.2.1,x.2.2⟩
      invFun := fun x => (x.a,x.b,x.c)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem centreExercise18NamedInstances :
    Subgroup.center (DihedralGroup 4) ≠ ⊥ ∧ Subgroup.center (QuaternionGroup 2) ≠ ⊥ ∧
    Subgroup.center (CentreExUT (ZMod 2)) ≠ ⊥ ∧ Subgroup.center (CentreExUT (ZMod 3)) ≠ ⊥ ∧
    Subgroup.center (DihedralGroup 4 × Multiplicative (ZMod 2)) ≠ ⊥ := by
  let : Finite (CentreExUT (ZMod 2)) := ccLateFiniteUT
  let : Finite (CentreExUT (ZMod 3)) := ccLateFiniteUT
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (centreExercise18CentreCardByClassEquation Nat.prime_two (show 0 < 3 by decide)
      (by rw [Nat.card_eq_fintype_card]; decide)).2.2
  · exact (centreExercise18CentreCardByClassEquation Nat.prime_two (show 0 < 3 by decide)
      (by rw [Nat.card_eq_fintype_card]; decide)).2.2
  · exact (centreExercise18CentreCardByClassEquation Nat.prime_two (show 0 < 3 by decide)
      (centreEx03UnitriangularOrders 2 (by rw [Nat.card_eq_fintype_card, ZMod.card])).1).2.2
  · exact (centreExercise18CentreCardByClassEquation Nat.prime_three (show 0 < 3 by decide)
      (centreEx03UnitriangularOrders 3 (by rw [Nat.card_eq_fintype_card, ZMod.card])).1).2.2
  · exact (centreExercise18CentreCardByClassEquation Nat.prime_two (show 0 < 4 by decide)
      (by rw [Nat.card_eq_fintype_card]; decide)).2.2

theorem centreExercise22UnitriangularThreeHasElevenClasses :
    Nat.card (ConjClasses (CentreExUT (ZMod 3))) = 11 := by
  let : Finite (CentreExUT (ZMod 3)) := ccLateFiniteUT
  have size : Nat.card (CentreExUT (ZMod 3)) = 3^3 :=
    (centreEx03UnitriangularOrders 3 (by rw [Nat.card_eq_fintype_card, ZMod.card])).1
  have non : ¬ ∀ a b : CentreExUT (ZMod 3), a*b = b*a := by
    intro all
    exact centreEx03UnitriangularNoncommuting (F := ZMod 3) (all _ _)
  exact centreExercise22NumberOfConjugacyClasses Nat.prime_three size non

end

end Arche.Lessons.Cosets.CentreAndCentralisers
