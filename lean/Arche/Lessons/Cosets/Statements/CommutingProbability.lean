import Mathlib

namespace Arche.Lessons.Cosets.Statements.CommutingProbability

open Subgroup
open scoped BigOperators Classical

variable {G : Type*} [Group G]

private theorem cyclicQuotientByCentreByPowerProducts (cyclic : IsCyclic (G ⧸ center G)) :
    (∀ x y : G, x * y = y * x) ∧ center G = ⊤ ∧ Subsingleton (G ⧸ center G) := by
  let := cyclic
  have comm := (isMulCommutative_of_isCyclic_quotient_center_self G).is_comm.comm
  have whole : center G = ⊤ :=
    top_unique fun _ _ => mem_center_iff.mpr fun _ => comm _ _
  refine ⟨comm, whole, ?_⟩
  rw [whole]
  exact QuotientGroup.subsingleton_quotient_top

private theorem centreIndexNotPrimeByCyclicQuotient : ¬ Nat.Prime (center G).index := by
  intro prime
  let V := G ⧸ center G
  let : Fact (Nat.Prime (center G).index) := ⟨prime⟩
  have vCyclic : IsCyclic V := isCyclic_of_prime_card (p := (center G).index) rfl
  have trivial := (cyclicQuotientByCentreByPowerProducts vCyclic).2.2
  let : Subsingleton V := trivial
  exact prime.ne_one (Nat.card_of_subsingleton (1 : V))

private theorem noncommutativeCentreIndexAtLeastFourWhenFinite [(center G).FiniteIndex]
    (nonabelian : ¬ ∀ a b : G, a * b = b * a) : 4 ≤ (center G).index := by
  have one : (center G).index ≠ 1 := by
    intro eq
    apply nonabelian
    intro a b
    exact mem_center_iff.mp ((index_eq_one.mp eq).symm ▸ mem_top b) a
  have two : (center G).index ≠ 2 :=
    fun e => centreIndexNotPrimeByCyclicQuotient (e.symm ▸ Nat.prime_two)
  have three : (center G).index ≠ 3 :=
    fun e => centreIndexNotPrimeByCyclicQuotient (e.symm ▸ Nat.prime_three)
  have pos := (center G).index_pos
  omega

private theorem centraliserWholeExactlyForCentralPoint (x : G) :
    centralizer ({x} : Set G) = ⊤ ↔ x ∈ center G := by
  constructor
  · intro h
    exact mem_center_iff.mpr fun g =>
      (mem_centralizer_singleton_iff.mp (h.symm ▸ mem_top g)).eq
  · intro h
    exact top_unique fun g _ => mem_centralizer_singleton_iff.mpr (mem_center_iff.mp h g)

private theorem centraliserStrictlyBetweenForNoncentralPoint (x : G) (noncentral : x ∉ center G) :
    center G < centralizer ({x} : Set G) ∧ centralizer ({x} : Set G) < ⊤ := by
  have fixed : x ∈ centralizer ({x} : Set G) := mem_centralizer_singleton_iff.mpr (Commute.refl x)
  exact ⟨lt_of_le_of_ne (center_le_centralizer _) (fun e => noncentral (e.symm ▸ fixed)),
    lt_top_iff_ne_top.mpr (fun e => noncentral ((centraliserWholeExactlyForCentralPoint x).mp e))⟩

private abbrev CommutingPairs (G : Type*) [Group G] := {p : G × G // p.1 * p.2 = p.2 * p.1}

private theorem centrePairsByFirstCoordinate [Fintype G] :
    Nat.card (CommutingPairs G) =
      ∑ x : G, Nat.card (centralizer ({x} : Set G)) := by
  let e : CommutingPairs G ≃ Σ x : G, centralizer ({x} : Set G) :=
    { toFun := fun p => ⟨p.val.1, p.val.2, mem_centralizer_singleton_iff.mpr p.property.symm⟩
      invFun := fun p => ⟨(p.1, p.2.val), (mem_centralizer_singleton_iff.mp p.2.property).eq.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans Nat.card_sigma

private theorem indexTwoOfNoncentralCentraliserWhenCentreIndexFour [Finite G] (x : G)
    (out : x ∉ center G) (four : (center G).index = 4) :
    (centralizer ({x} : Set G)).index = 2 := by
  let C := centralizer ({x} : Set G)
  have ⟨lo, hi⟩ : center G < C ∧ C < ⊤ :=
    centraliserStrictlyBetweenForNoncentralPoint x out
  have tower := relIndex_mul_index lo.le
  change (center G).relIndex C * C.index = (center G).index at tower
  rw [four] at tower
  have first : 2 ≤ (center G).relIndex C := by
    have pos : 0 < (center G).relIndex C := Nat.card_pos
    have ne : (center G).relIndex C ≠ 1 :=
      fun h => lo.ne (le_antisymm lo.le (relIndex_eq_one.mp h))
    omega
  have other : 2 ≤ C.index := C.one_lt_index_of_ne_top hi.ne
  have bound := Nat.mul_le_mul_right C.index first
  rw [tower] at bound
  change C.index = 2
  omega

private theorem twiceCentraliserCardPointwise [Fintype G] (x : G) :
    2 * Nat.card (centralizer ({x} : Set G)) ≤
      Nat.card G + if x ∈ center G then Nat.card G else 0 := by
  classical
  by_cases central : x ∈ center G
  · have eq := (centraliserWholeExactlyForCentralPoint x).mpr central
    rw [eq, Subgroup.card_top]
    simp [central, two_mul]
  · have proper : centralizer ({x} : Set G) ≠ ⊤ :=
      fun h => central ((centraliserWholeExactlyForCentralPoint x).mp h)
    let C := centralizer ({x} : Set G)
    have two : 2 ≤ C.index := C.one_lt_index_of_ne_top proper
    have le := Nat.mul_le_mul_right (Nat.card C) two
    rw [C.index_mul_card] at le
    simpa [central, C] using le

private theorem twiceCentraliserCardPointwiseSharp [Fintype G] (x : G)
    (four : (center G).index = 4) :
    2 * Nat.card (centralizer ({x} : Set G)) =
      Nat.card G + if x ∈ center G then Nat.card G else 0 := by
  classical
  by_cases central : x ∈ center G
  · have eq := (centraliserWholeExactlyForCentralPoint x).mpr central
    rw [eq, Subgroup.card_top]
    simp [central, two_mul]
  · let C := centralizer ({x} : Set G)
    have idx := indexTwoOfNoncentralCentraliserWhenCentreIndexFour x central four
    exact (by simp [central] : Nat.card G = Nat.card G + if x ∈ center G then Nat.card G else 0) ▸
      (idx ▸ C.index_mul_card)

private theorem centreSumOfPointwiseBounds [Fintype G] :
    (∑ x : G, (Nat.card G + if x ∈ center G then Nat.card G else 0)) =
      Nat.card G * (Nat.card G + Nat.card (center G)) := by
  classical
  rw [Finset.sum_add_distrib, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Finset.card_univ, ← Nat.card_eq_fintype_card]
  have zcard : (Finset.univ.filter fun x : G => x ∈ center G).card = Nat.card (center G) := by
    rw [← Set.ncard_coe_finset, Finset.coe_filter]
    have eq : {x : G | x ∈ Finset.univ ∧ x ∈ center G} = (center G : Set G) := by
      ext x
      simp
    rw [eq, ← Nat.card_coe_set_eq]
    rfl
  rw [zcard]
  ring

private theorem centreCommutingPairsBoundAndEquality [Finite G]
    (nonabelian : ¬ ∀ a b : G, a * b = b * a) :
    let n := Nat.card G
    let z := Nat.card (center G)
    let p := Nat.card (CommutingPairs G)
    (2*p ≤ n*(n+z) ∧ 4*(n*(n+z)) ≤ 5*n^2 ∧ 8*p ≤ 5*n^2) ∧
      (8*p = 5*n^2 ↔ (center G).index = 4) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  intro n z p
  have zproduct : (center G).index * z = n := (center G).index_mul_card
  have zBound : 4*z ≤ n := by
    rw [← zproduct]
    exact Nat.mul_le_mul_right _ (noncommutativeCentreIndexAtLeastFourWhenFinite nonabelian)
  have first : 2*p ≤ n*(n+z) := by
    rw [show p = _ from centrePairsByFirstCoordinate, Finset.mul_sum, ← centreSumOfPointwiseBounds (G := G)]
    exact Finset.sum_le_sum (fun x _ => twiceCentraliserCardPointwise x)
  have npos : 0 < n := Nat.card_pos
  have second : 4*(n*(n+z)) ≤ 5*n^2 := by
    calc
      _ = 4*n^2 + n*(4*z) := by ring
      _ ≤ 4*n^2 + n*n := Nat.add_le_add_left (Nat.mul_le_mul_left n zBound) _
      _ = _ := by ring
  have first4 : 8*p ≤ 4*(n*(n+z)) := by calc
    _ = 4*(2*p) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 4 first
  refine ⟨⟨first, second, first4.trans second⟩, ?_⟩
  constructor
  · intro equality
    have exact2 : 4*(n*(n+z)) = 5*n^2 := le_antisymm second (equality ▸ first4)
    have eq1 : 4*n^2 + n*(4*z) = 4*n^2 + n*n := by
      calc
        _ = 4*(n*(n+z)) := by ring
        _ = 5*n^2 := exact2
        _ = _ := by ring
    have exactZ : 4*z = n := Nat.eq_of_mul_eq_mul_left npos (Nat.add_left_cancel eq1)
    exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := center G)) (zproduct.trans exactZ.symm)
  · intro four
    have eq : 2*p = n*(n+z) := by
      rw [show p = _ from centrePairsByFirstCoordinate, Finset.mul_sum, ← centreSumOfPointwiseBounds (G := G)]
      exact Finset.sum_congr rfl fun x _ => twiceCentraliserCardPointwiseSharp x four
    have exactZ : 4*z = n := four ▸ zproduct
    calc
      8*p = 4*(2*p) := by ring
      _ = 4*(n*(n+z)) := congrArg (4 * ·) eq
      _ = 4*n^2 + n*(4*z) := by ring
      _ = _ := by rw [exactZ]; ring

private theorem centreConjugacyClassBoundAndEquality [Finite G]
    (nonabelian : ¬ ∀ a b : G, a * b = b * a) :
    8 * Nat.card (ConjClasses G) ≤ 5 * Nat.card G ∧
      (8 * Nat.card (ConjClasses G) = 5 * Nat.card G ↔ (center G).index = 4) := by
  have eq : Nat.card (CommutingPairs G) = Nat.card (ConjClasses G) * Nat.card G :=
    card_comm_eq_card_conjClasses_mul_card G
  obtain ⟨⟨_, _, bound⟩, sharp⟩ := centreCommutingPairsBoundAndEquality nonabelian
  change 8 * Nat.card (CommutingPairs G) ≤ _ at bound
  change (8 * Nat.card (CommutingPairs G) = _ ↔ _) at sharp
  rw [eq] at bound sharp
  have left : 8 * (Nat.card (ConjClasses G) * Nat.card G) =
      (8 * Nat.card (ConjClasses G)) * Nat.card G := by ring
  have right : 5 * Nat.card G ^ 2 = (5 * Nat.card G) * Nat.card G := by ring
  rw [left, right] at bound sharp
  exact ⟨Nat.le_of_mul_le_mul_right bound (Nat.card_pos (α := G)),
    ⟨fun h => sharp.mp (congrArg (· * Nat.card G) h),
      fun h => Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := G)) (sharp.mpr h)⟩⟩

/-- Source: grp.cosets.commuting-probability. -/
theorem commutingProbability [Finite G] (nonabelian : ¬ ∀ a b : G, a * b = b * a) :
    letI := Fintype.ofFinite G
    let n := Nat.card G
    let z := Nat.card (center G)
    let k := Nat.card (ConjClasses G)
    let p := Nat.card {xy : G × G // xy.1 * xy.2 = xy.2 * xy.1}
    p = (∑ x : G, Nat.card (centralizer ({x} : Set G))) ∧ p = k * n ∧
    2 * p ≤ n * (n + z) ∧ 4 * (n * (n + z)) ≤ 5 * n^2 ∧
    8 * p ≤ 5 * n^2 ∧ (8 * p = 5 * n^2 ↔ (center G).index = 4) ∧
    8 * k ≤ 5 * n ∧ (8 * k = 5 * n ↔ (center G).index = 4) ∧
    commProb G ≤ 5/8 := by
  intro n z k p
  let : Fintype G := Fintype.ofFinite G
  obtain ⟨⟨first, second, bound⟩, sharp⟩ := centreCommutingPairsBoundAndEquality nonabelian
  obtain ⟨classBound, classSharp⟩ := centreConjugacyClassBoundAndEquality nonabelian
  refine ⟨centrePairsByFirstCoordinate, card_comm_eq_card_conjClasses_mul_card G,
    first, second, bound, sharp, classBound, classSharp, ?_⟩
  change (p : ℚ) / (n : ℚ)^2 ≤ 5/8
  have npos : (0 : ℚ) < n := by exact_mod_cast (Nat.card_pos (α := G))
  apply (div_le_iff₀ (pow_pos npos 2)).mpr
  change 8 * p ≤ 5 * n^2 at bound
  have castBound : (8 : ℚ) * p ≤ 5 * (n : ℚ)^2 := by exact_mod_cast bound
  linarith

end Arche.Lessons.Cosets.Statements.CommutingProbability
