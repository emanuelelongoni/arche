import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic

/-! Conjugacy classes closed under inverses. In a group of odd order only the class of the
identity is closed under inverses; in a group of even order the class of an involution is another. -/

namespace Arche.Lessons.Catalogue.Actions.SelfInverseClasses

open scoped Pointwise

variable {G : Type*} [Group G]

/-- A conjugacy class, as a set. -/
def IsClass (K : Set G) : Prop := ∃ x : G, K = {y | IsConj x y}

/-- A self-inverse class: `K⁻¹ = K`. -/
def SelfInverse (K : Set G) : Prop := IsClass K ∧ K⁻¹ = K

lemma conjInv {x y : G} : IsConj x⁻¹ y⁻¹ ↔ IsConj x y := by
  simp only [isConj_iff]
  refine exists_congr fun c => ?_
  rw [← conj_inv, inv_inj]

/-- A class is the class of each of its members. -/
lemma classOf {K : Set G} (h : IsClass K) {x : G} (hx : x ∈ K) : K = {y | IsConj x y} := by
  obtain ⟨z, rfl⟩ := h
  ext y
  exact ⟨fun hy => (show IsConj z x from hx).symm.trans hy, fun hy => IsConj.trans hx hy⟩

/-- Self-inverse exactly when a member is conjugate to its inverse. -/
lemma selfInverse_iff {K : Set G} (h : IsClass K) {x : G} (hx : x ∈ K) :
    K⁻¹ = K ↔ IsConj x x⁻¹ := by
  have e := classOf h hx
  constructor
  · intro s
    have : x⁻¹ ∈ K := by rw [← s]; simpa using hx
    rwa [e] at this
  · intro c
    ext y
    rw [Set.mem_inv, e]
    change IsConj x y⁻¹ ↔ IsConj x y
    rw [← conjInv, inv_inv]
    exact ⟨fun t => c.trans t, fun t => c.symm.trans t⟩

lemma classOne : IsClass ({1} : Set G) :=
  ⟨1, by ext y; simp⟩

/-- Atom: `grp.actions.self-inverse-classes.proof-square-of-the-conjugating-element`.
In a group in which every element has finite odd order, only the identity is conjugate to its
inverse, and only its class is self-inverse. -/
theorem squareOfConjugatingElement (odd : ∀ g : G, Odd (orderOf g)) :
    (∀ x : G, IsConj x x⁻¹ ↔ x = 1) ∧ (∀ K : Set G, SelfInverse K ↔ K = {1}) := by
  have main (x : G) (h : IsConj x x⁻¹) : x = 1 := by
    obtain ⟨g, hg⟩ := isConj_iff.mp h
    have twice : g ^ 2 * x * (g ^ 2)⁻¹ = x := by
      calc g ^ 2 * x * (g ^ 2)⁻¹ = g * (g * x * g⁻¹) * g⁻¹ := by
            rw [pow_two]; simp only [mul_inv_rev, mul_assoc]
        _ = g * x⁻¹ * g⁻¹ := by rw [hg]
        _ = (g * x * g⁻¹)⁻¹ := conj_inv.symm
        _ = x := by rw [hg, inv_inv]
    have cent : g ^ 2 ∈ Subgroup.centralizer {x} := by
      rw [Subgroup.mem_centralizer_singleton_iff]
      exact mul_inv_eq_iff_eq_mul.mp twice
    obtain ⟨j, hj⟩ := odd g
    have power : (g ^ 2) ^ (j + 1) = g := by
      rw [← pow_mul, show 2 * (j + 1) = orderOf g + 1 by omega, pow_succ, pow_orderOf_eq_one,
        one_mul]
    have mem : g ∈ Subgroup.centralizer {x} := power ▸ Subgroup.pow_mem _ cent (j + 1)
    rw [Subgroup.mem_centralizer_singleton_iff] at mem
    have inv : x = x⁻¹ := by rw [← hg, mem, mul_inv_cancel_right]
    have sq : x ^ 2 = 1 := by rw [pow_two]; exact mul_eq_one_iff_eq_inv.mpr inv
    have d := orderOf_dvd_of_pow_eq_one sq
    rcases (Nat.dvd_prime Nat.prime_two).mp d with o | o
    · exact orderOf_eq_one_iff.mp o
    · exact absurd (odd x) (by rw [o]; decide)
  have iff (x : G) : IsConj x x⁻¹ ↔ x = 1 := by
    refine ⟨main x, ?_⟩
    rintro rfl
    rw [inv_one]
  refine ⟨iff, fun K => ⟨?_, ?_⟩⟩
  · rintro ⟨c, s⟩
    obtain ⟨x, hx⟩ : K.Nonempty := by
      obtain ⟨x, rfl⟩ := c; exact ⟨x, IsConj.refl x⟩
    have := main x ((selfInverse_iff c hx).mp s)
    subst this
    rw [classOf c hx]; ext y; simp
  · rintro rfl
    exact ⟨classOne, by simp⟩

/-- Inversion pairs off the elements of a finite set closed under inverses, except the solutions
of `z² = 1`. -/
lemma pairOff (K : Set G) (fin : K.Finite) (s : K⁻¹ = K) :
    K.ncard ≡ {z ∈ K | z ^ 2 = 1}.ncard [MOD 2] := by
  classical
  have : Fintype K := fin.fintype
  let f : K → K := fun z => ⟨z.val⁻¹, s.le (Set.inv_mem_inv.mpr z.property)⟩
  have invol : f^[2 ^ 1] = id := by
    funext z
    exact Subtype.ext (inv_inv z.val)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have count := Equiv.Perm.card_fixedPoints_modEq invol
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at count
  convert count using 1
  rw [← Nat.card_coe_set_eq]
  have test (z : G) : z ^ 2 = 1 ↔ z⁻¹ = z := by
    rw [pow_two, mul_eq_one_iff_inv_eq]
  exact Nat.card_congr
    { toFun := fun z => ⟨⟨z.val, z.property.1⟩, Subtype.ext ((test _).mp z.property.2)⟩
      invFun := fun z => ⟨z.val.val, z.val.property,
        (test _).mpr (congrArg Subtype.val (show f z.val = z.val from z.property))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The size of a class divides the order of the group. -/
lemma classSize [Finite G] {K : Set G} (h : IsClass K) : K.ncard ∣ Nat.card G := by
  obtain ⟨x, rfl⟩ := h
  have e : {y | IsConj x y} = MulAction.orbit (ConjAct G) x := by
    ext y
    rw [ConjAct.mem_orbit_conjAct]
    exact isConj_comm
  rw [e, ← Nat.card_coe_set_eq]
  refine ⟨Nat.card (MulAction.stabilizer (ConjAct G) x), ?_⟩
  rw [← Nat.card_prod, Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (ConjAct G) x)]
  exact Nat.card_congr ConjAct.ofConjAct.toEquiv.symm

/-- Atom: `grp.actions.self-inverse-classes.proof-pair-off-inside-the-class`.
The description of self-inverse classes by one or all of their members; statement 1 for odd order;
statement 2 for even order; and the extension of statement 1 to every group in which all elements
have finite odd order, which the atom takes from Proof B. -/
theorem pairOffInsideTheClass (G : Type*) [Group G] :
    (∀ K : Set G, IsClass K →
      (K⁻¹ = K ↔ ∃ x ∈ K, IsConj x x⁻¹) ∧ (K⁻¹ = K ↔ ∀ x ∈ K, IsConj x x⁻¹)) ∧
    (Finite G →
      (Odd (Nat.card G) → (∀ K : Set G, SelfInverse K ↔ K = {1}) ∧
        ∀ x : G, x ≠ 1 → ¬ IsConj x x⁻¹) ∧
      (Even (Nat.card G) → (∃ K : Set G, SelfInverse K ∧ K ≠ {1}) ∧
        ∀ t : G, orderOf t = 2 → SelfInverse {y | IsConj t y} ∧ {y | IsConj t y} ≠ {1})) ∧
    ((∀ g : G, Odd (orderOf g)) → ∀ K : Set G, SelfInverse K ↔ K = {1}) := by
  have inhabited {K : Set G} (h : IsClass K) : K.Nonempty := by
    obtain ⟨x, rfl⟩ := h; exact ⟨x, IsConj.refl x⟩
  refine ⟨fun K c => ⟨⟨fun s => ?_, ?_⟩, ⟨fun s x hx => (selfInverse_iff c hx).mp s, fun s => ?_⟩⟩,
    fun fin => ⟨fun odd => ?_, fun even => ?_⟩, fun odd => (squareOfConjugatingElement odd).2⟩
  · obtain ⟨x, hx⟩ := inhabited c
    exact ⟨x, hx, (selfInverse_iff c hx).mp s⟩
  · rintro ⟨x, hx, h⟩
    exact (selfInverse_iff c hx).mpr h
  · obtain ⟨x, hx⟩ := inhabited c
    exact (selfInverse_iff c hx).mpr (s x hx)
  -- statement 1
  · have only (K : Set G) (h : SelfInverse K) : K = {1} := by
      by_contra ne
      obtain ⟨c, s⟩ := h
      have away : (1 : G) ∉ K := by
        intro h1
        apply ne
        rw [classOf c h1]; ext y; simp
      have none : {z ∈ K | z ^ 2 = 1} = ∅ := by
        refine Set.eq_empty_of_forall_notMem ?_
        rintro z ⟨hz, sq⟩
        have two := orderOf_dvd_of_pow_eq_one sq
        have all := orderOf_dvd_natCard z
        rcases (Nat.dvd_prime Nat.prime_two).mp two with o | o
        · exact away (orderOf_eq_one_iff.mp o ▸ hz)
        · rw [o] at all
          exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr all)
      have parity := pairOff K (Set.toFinite K) s
      rw [none, Set.ncard_empty] at parity
      have : 2 ∣ Nat.card G := (Nat.modEq_zero_iff_dvd.mp parity).trans (classSize c)
      exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr this)
    refine ⟨fun K => ⟨only K, ?_⟩, fun x ne h => ne ?_⟩
    · rintro rfl; exact ⟨classOne, by simp⟩
    · have c : IsClass {y | IsConj x y} := ⟨x, rfl⟩
      have := only _ ⟨c, (selfInverse_iff c (IsConj.refl x)).mpr h⟩
      exact this.le (IsConj.refl x)
  -- statement 2
  · have involution (t : G) (sq : t ^ 2 = 1) (ne : t ≠ 1) :
        SelfInverse {y | IsConj t y} ∧ {y | IsConj t y} ≠ {1} := by
      have c : IsClass {y | IsConj t y} := ⟨t, rfl⟩
      have own : t⁻¹ = t := by rwa [pow_two, mul_eq_one_iff_inv_eq] at sq
      refine ⟨⟨c, (selfInverse_iff c (IsConj.refl t)).mpr (by rw [own])⟩, fun h => ne ?_⟩
      exact h.le (IsConj.refl t)
    have parity := pairOff (Set.univ : Set G) Set.finite_univ (by simp)
    rw [Set.ncard_univ] at parity
    have ev : 2 ∣ {z ∈ (Set.univ : Set G) | z ^ 2 = 1}.ncard :=
      Nat.modEq_zero_iff_dvd.mp (parity.symm.trans
        (Nat.modEq_zero_iff_dvd.mpr (even_iff_two_dvd.mp even)))
    have one : (1 : G) ∈ {z ∈ (Set.univ : Set G) | z ^ 2 = 1} := ⟨trivial, one_pow 2⟩
    have pos := (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, one⟩
    obtain ⟨t, ht, ne⟩ := Set.exists_ne_of_one_lt_ncard
      (show 1 < {z ∈ (Set.univ : Set G) | z ^ 2 = 1}.ncard by omega) 1
    refine ⟨⟨_, involution t ht.2 ne⟩, fun t o => involution t (o ▸ pow_orderOf_eq_one t) ?_⟩
    rintro rfl
    rw [orderOf_one] at o; omega

end Arche.Lessons.Catalogue.Actions.SelfInverseClasses
