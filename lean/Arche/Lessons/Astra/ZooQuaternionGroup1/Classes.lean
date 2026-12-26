import Arche.Lessons.Homomorphisms.Isomorphisms


namespace Arche.Lessons.Astra.ZooQuaternionGroup1.Classes

open QuaternionGroup DihedralGroup Subgroup
open scoped commutatorElement
abbrev Q := QuaternionGroup 2
abbrev D := DihedralGroup 4
abbrev A : Q := a 1
abbrev B : Q := xa 0
abbrev C : Q := xa 3
abbrev z : Q := a 2

section
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
def orbit (x : G) := Finset.univ.image (fun g : G => g * x * g⁻¹)
def classes (G : Type) [Group G] [Fintype G] [DecidableEq G] :=
  Finset.univ.image (orbit (G := G))

lemma member (x y : G) : y ∈ orbit x ↔ IsConj x y := by
  simp [orbit,isConj_iff]

def profile (G : Type) [Group G] [Fintype G] [DecidableEq G] :=
  (classes G).val.map Finset.card

omit [DecidableEq G] in
lemma klein (h : Nat.card G = 8) (hc : Nat.card (center G) = 2)
    (sq : ∀ x : G, x^2 ∈ center G) : IsKleinFour (G ⧸ center G) := by
  have card : Nat.card (G ⧸ center G) = 4 := by
    have t := (center G).index_mul_card
    rw [hc,h] at t
    change (center G).index = 4
    omega
  have two (x : G ⧸ center G) : x^2 = 1 := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (center G) x
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (sq g)
  have nt : Nontrivial (G ⧸ center G) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x,hx⟩ := exists_ne (1 : G ⧸ center G)
  have ord : orderOf x = 2 := orderOf_eq_prime (two x) hx
  exact ⟨card,Nat.dvd_antisymm (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr two)
    (ord ▸ Monoid.order_dvd_exponent x)⟩

omit [Fintype G] in
lemma center_pair (w : G) (hw : w ≠ 1) (h : ∀ x : G, (∀ g, g*x=x*g) ↔ x=1 ∨ x=w) :
    (∀ x, x ∈ center G ↔ x=1 ∨ x=w) ∧ Nat.card (center G) = 2 := by
  have eq : (center G : Set G) = ↑({1,w} : Finset G) := by
    ext x
    simp [mem_center_iff,h]
  exact ⟨fun x => mem_center_iff.trans (h x), (congrArg Set.ncard eq).trans
    ((Set.ncard_coe_finset _).trans (by simp [Ne.symm hw]))⟩

def twos (G : Type) [Group G] [Fintype G] [DecidableEq G] :=
  Finset.univ.filter fun x : G => x ≠ 1 ∧ x^2 = 1

lemma order_two (x : G) : x ∈ twos G ↔ orderOf x = 2 := by
  simp only [twos,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · exact fun h => orderOf_eq_prime h.2 h.1
  · intro h
    exact ⟨fun e => by simp [e] at h,by rw [← h,pow_orderOf_eq_one]⟩
end

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

theorem quaternion :
    classes Q = {{1},{z},{A,z*A},{B,z*B},{C,z*C}} ∧
    profile Q = {1,1,2,2,2} ∧
    (∀ x, x ∈ center Q ↔ x=1 ∨ x=z) ∧
    (∀ x y : Q, x*y*x⁻¹*y⁻¹ = 1 ∨ x*y*x⁻¹*y⁻¹ = z) ∧
    A*B*A⁻¹*B⁻¹ = z ∧ _root_.commutator Q = center Q ∧
    IsKleinFour (Q ⧸ center Q) := by
  have con : ∀ g x : Q, g*x*g⁻¹ = x ∨ g*x*g⁻¹ = x⁻¹ := by decide
  have obtain_neg : B*A*B⁻¹ = z*A ∧ A*B*A⁻¹ = z*B ∧ A*C*A⁻¹ = z*C := by decide
  have reverse : ∀ x : Q, ∃ y : Q, y*x*y⁻¹ = x⁻¹ := by decide
  have orbit_eq (x : Q) : orbit x = {x,x⁻¹} := by
    ext y
    rw [member,isConj_iff,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨g,rfl⟩; exact con g x
    · rintro (rfl|rfl)
      · exact ⟨1,by simp⟩
      · exact reverse x
  have table : classes Q = {{1},{z},{A,z*A},{B,z*B},{C,z*C}} := by
    unfold classes
    rw [funext orbit_eq]
    decide
  have central (x : Q) : (∀ g, g*x=x*g) ↔ x=1 ∨ x=z := by
    rw [← (show x=x⁻¹ ↔ x=1 ∨ x=z from (by decide : ∀ b : Q, b=b⁻¹ ↔ b=1 ∨ b=z) x)]
    constructor
    · intro h
      obtain ⟨g,hg⟩ := reverse x
      rwa [h g,mul_inv_cancel_right] at hg
    · intro h g
      apply mul_right_cancel (b := g⁻¹)
      rw [mul_inv_cancel_right]
      exact (con g x).elim id (fun e => e.trans h.symm)
  obtain ⟨hc,card⟩ := center_pair z (by decide) central
  have comm (x y : Q) : x*y*x⁻¹*y⁻¹ = 1 ∨ x*y*x⁻¹*y⁻¹ = z := by
    rcases con x y with h|h
    · exact .inl (by rw [h,mul_inv_cancel])
    · rw [h]
      exact (by decide : ∀ b : Q, b⁻¹*b⁻¹ = 1 ∨ b⁻¹*b⁻¹ = z) y
  have neg : A*B*A⁻¹*B⁻¹ = z := by rw [obtain_neg.2.1,mul_inv_cancel_right]
  refine ⟨table,by decide,hc,comm,neg,le_antisymm ?_ ?_,klein
    (Nat.card_eq_fintype_card.trans (by decide)) card ?_⟩
  · rw [_root_.commutator_def, Subgroup.commutator_le]
    intro x _ y _
    exact (hc _).mpr (comm x y)
  · intro x hx
    rcases (hc x).mp hx with rfl|rfl
    · exact one_mem _
    · rw [← neg]
      exact commutator_mem_commutator (mem_top A) (mem_top B)
  · intro x
    exact (hc _).mpr ((by decide : ∀ b : Q, b^2 = 1 ∨ b^2 = z) x)
theorem comparison :
    Nat.card Q = 8 ∧ Nat.card D = 8 ∧
    profile Q = {1,1,2,2,2} ∧ profile D = {1,1,2,2,2} ∧
    classes D = {{1},{r 2},{r 1,r 3},{sr 0,sr 2},{sr 1,sr 3}} ∧
    Nat.card (center Q) = 2 ∧ Nat.card (center D) = 2 ∧
    IsKleinFour (Q ⧸ center Q) ∧ IsKleinFour (D ⧸ center D) ∧
    (twos Q).card = 1 ∧ (twos D).card = 5 ∧
    Nat.card (Subgroup Q) = 6 ∧ Nat.card (Subgroup D) = 10 ∧
    ¬ Nonempty (Q ≃* D) := by
  obtain ⟨d,q,dc,qc,_,_,ds,qs,_⟩ :=
    Arche.Lessons.Homomorphisms.Isomorphisms.isomorphismsExercise11SubgroupCountsSeparate
  have one : (twos Q).card = 1 := by decide
  have five : (twos D).card = 5 := by decide
  refine ⟨q,d,quaternion.2.1,by decide,by decide,qc,dc,quaternion.2.2.2.2.2.2,
    klein d dc ?_,one,five,qs,ds,?_⟩
  · intro x
    rw [mem_center_iff]
    exact (by decide : ∀ a b : D, b * a^2 = a^2 * b) x
  · rintro ⟨e⟩
    have eq : (twos Q).image e = twos D := by
      ext y
      obtain ⟨x,rfl⟩ := e.surjective y
      simp [Finset.mem_image,order_two,e.orderOf_eq]
    rw [← eq, Finset.card_image_of_injective _ e.injective,one] at five
    contradiction

end Arche.Lessons.Astra.ZooQuaternionGroup1.Classes
