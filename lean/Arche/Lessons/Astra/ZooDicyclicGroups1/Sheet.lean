import Arche.Lessons.Astra.ZooDicyclicGroups1.Forms
import Arche.Lessons.PGroups.QuaternionQuotient
import Arche.Lessons.Homomorphisms.Isomorphisms
import Arche.Drills.Items.TwentyEightGroups

namespace Arche.Lessons.Astra.ZooDicyclicGroups1.Sheet
open Subgroup Arche.Lessons.GroupProofs.FreePresentations1.DicyclicMatrices
open Arche.Drills.Items.TwentyAndTwentyEight
open scoped commutatorElement

set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

variable {G : Type*} [Group G] {a b : G}
abbrev Q := QuaternionGroup 3
abbrev A : Q := QuaternionGroup.a 1
abbrev B : Q := QuaternionGroup.xa 0

def orders (o : G → ℕ) (a b : G) : Prop :=
  ∀ x : G, (o x = 1 ↔ x = 1) ∧ (o x = 2 ↔ x = a^3) ∧
    (o x = 3 ↔ x = a^2 ∨ x = a^4) ∧ (o x = 6 ↔ x = a ∨ x = a^5) ∧
    (o x = 4 ↔ ∃ i : Fin 6, x = a^i.val * b) ∧
    (o x = 4 ↔ x = b ∨ x = b⁻¹ ∨ x = a*b ∨ x = (a*b)⁻¹ ∨
      x = a^2*b ∨ x = (a^2*b)⁻¹)

def classes (c : G → G → Prop) (a b : G) : Prop :=
  ∀ x : G, (c 1 x ↔ x = 1) ∧ (c (a^3) x ↔ x = a^3) ∧
    (c a x ↔ x = a ∨ x = a^5) ∧ (c (a^2) x ↔ x = a^2 ∨ x = a^4) ∧
    (c b x ↔ x = b ∨ x = a^2*b ∨ x = a^4*b) ∧
    (c (a*b) x ↔ x = a*b ∨ x = a^3*b ∨ x = a^5*b)

theorem data (e : Q ≃* G) :
    orders orderOf (e A) (e B) ∧ classes IsConj (e A) (e B) := by
  have oe (x : Q) : orderOf (e x) = orderDicyclic 3 x := (e.orderOf_eq _).trans (order_dicyclic _ _)
  have ce (x y : Q) : IsConj (e x) (e y) ↔ ∃ z : Q, z*x*z⁻¹ = y := by
    rw [isConj_iff, e.surjective.exists]
    simp only [← map_inv, ← map_mul, e.injective.eq_iff]
  constructor
  · rw [orders, e.surjective.forall]
    simp only [← map_one e, ← map_pow, ← map_mul, ← map_inv, oe, e.injective.eq_iff]
    decide +kernel
  · rw [classes, e.surjective.forall]
    simp only [← map_one e, ← map_pow, ← map_mul, ce, e.injective.eq_iff]
    decide +kernel

theorem centre (e : Q ≃* G) :
    (∀ x : G, x ∈ center G ↔ x = 1 ∨ x = (e A)^3) ∧
    Nonempty (G ⧸ center G ≃* DihedralGroup 3) ∧
    Nonempty (DihedralGroup 3 ≃* Equiv.Perm (ZMod 3)) := by
  obtain ⟨hc, _, ⟨q⟩, _⟩ := PGroups.QuaternionQuotient.centreAndQuotient (m := 3) (by decide)
  refine ⟨?_, ⟨(QuotientGroup.congr _ _ e.symm (map_center_eq _)).trans q⟩,
    ⟨Homomorphisms.Isomorphisms.triangleNormalFormIsomorphism⟩⟩
  rw [e.surjective.forall]
  intro x
  rw [← map_center_eq e]
  change e x ∈ (center Q).map e.toMonoidHom ↔ _
  rw [mem_map_equiv (f := e), e.symm_apply_apply, hc, ← map_one e, ← map_pow,
    e.injective.eq_iff, e.injective.eq_iff]
  simp [A, QuaternionGroup.a_one_pow]

theorem counts (e : G ≃* Q) :
    count G 1 = 1 ∧ count G 2 = 1 ∧ count G 3 = 2 ∧ count G 4 = 6 ∧ count G 6 = 2 := by
  simp only [count_congr e, count_eq (order_dicyclic 3)]
  decide +kernel

theorem different (e : G ≃* Q) :
    ¬ Nonempty (G ≃* DihedralGroup 6) ∧ ¬ Nonempty (G ≃* alternatingGroup (Fin 4)) := by
  have n := (counts e).2.1
  have d : count (DihedralGroup 6) 2 = 7 := by rw [count_eq (order_dihedral 6)]; decide +kernel
  have alt : count (alternatingGroup (Fin 4)) 2 = 3 := by
    rw [Arche.Drills.Items.TwentyEightGroups.count_two]
    decide +kernel
  constructor
  · rintro ⟨f⟩
    exact (by decide : (1:ℕ) ≠ 7) (n.symm.trans ((count_congr f 2).trans d))
  · rintro ⟨f⟩
    exact (by decide : (1:ℕ) ≠ 3) (n.symm.trans ((count_congr f 2).trans alt))

theorem inside [Finite G] (h : IsDicyclic 3 a b) (o : orders orderOf a b)
    (H : Subgroup G) :
    (Nat.card H = 2 → H = zpowers (a^3)) ∧
    (Nat.card H = 3 → H = zpowers (a^2)) ∧
    (Nat.card H = 6 → H = zpowers a) := by
  have two := ((o (a^3)).2.1).mpr rfl
  have three := ((o (a^2)).2.2.1).mpr (.inl rfl)
  refine ⟨fun d => eq_of_le_of_card_ge ?_ (by rw [Nat.card_zpowers, two, d]),
    fun d => eq_of_le_of_card_ge ?_ (by rw [Nat.card_zpowers, three, d]),
    fun d => eq_of_le_of_card_ge ?_ (by rw [Nat.card_zpowers, h.order_a, d]; decide)⟩
  · intro x hx
    have div := H.orderOf_dvd_natCard hx
    rw [d] at div
    rcases (Nat.dvd_prime Nat.prime_two).mp div with h1|h2
    · rw [(o x).1.mp h1]; exact one_mem _
    · rw [(o x).2.1.mp h2]; exact mem_zpowers _
  · intro x hx
    have div := H.orderOf_dvd_natCard hx
    rw [d] at div
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp div with h1|h3
    · rw [(o x).1.mp h1]; exact one_mem _
    · rcases (o x).2.2.1.mp h3 with rfl|rfl
      · exact mem_zpowers _
      · rw [show (4:ℕ) = 2*2 from rfl, pow_mul]; exact pow_mem (mem_zpowers _) _
  · intro x hx
    obtain ⟨⟨i,j⟩, rfl⟩ := (Forms.forms (by decide) h).2 x
    fin_cases j
    · simp [Forms.words, pow_mem (mem_zpowers a)]
    · have div := H.orderOf_dvd_natCard hx
      simp only [Forms.words, Fin.isValue, Fin.val_one, pow_one] at div
      rw [d, ((o _).2.2.2.2.1.mpr ⟨i, rfl⟩)] at div
      exact False.elim ((by decide : ¬ 4 ∣ 6) div)

theorem outside [Finite G] (h : IsDicyclic 3 a b) (o : orders orderOf a b)
    (H : Subgroup G) (d : Nat.card H = 4) :
    H = zpowers b ∨ H = zpowers (a*b) ∨ H = zpowers (a^2*b) := by
  have hnot : ¬ H ≤ zpowers a := by
    intro le
    have div := card_dvd_of_le le
    rw [d, Nat.card_zpowers, h.order_a] at div
    exact (by decide : ¬ 4 ∣ (2*3)) div
  obtain ⟨x, hx, hout⟩ := Set.not_subset.mp hnot
  have ox : orderOf x = 4 := by
    obtain ⟨⟨i,j⟩, rfl⟩ := (Forms.forms (by decide) h).2 x
    fin_cases j
    · exact False.elim (hout (by simp [Forms.words, pow_mem (mem_zpowers a)]))
    · apply (o _).2.2.2.2.1.mpr
      exact ⟨i, by simp [Forms.words]⟩
  have eq := eq_of_le_of_card_ge (zpowers_le.mpr hx) (by rw [Nat.card_zpowers, ox, d])
  rw [← eq]
  rcases (o x).2.2.2.2.2.mp ox with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [zpowers_inv]

theorem derived [Finite G] (h : IsDicyclic 3 a b) (o : orders orderOf a b)
    (norm : (zpowers (a^2)).Normal) :
    _root_.commutator G = zpowers (a^2) ∧ Nat.card (_root_.commutator G) = 3 ∧
      Nat.card (G ⧸ _root_.commutator G) = 4 ∧ IsCyclic (G ⧸ _root_.commutator G) ∧
      orderOf (QuotientGroup.mk' (_root_.commutator G) b) = 4 := by
  have c : Nat.card (zpowers (a^2)) = 3 := by
    rw [Nat.card_zpowers]; exact ((o _).2.2.1).mpr (.inl rfl)
  have cq : Nat.card (G ⧸ zpowers (a^2)) = 4 := by
    have := (zpowers (a^2)).card_eq_card_quotient_mul_card_subgroup
    rw [c, h.card] at this
    omega
  have eq : _root_.commutator G = zpowers (a^2) := by
    refine le_antisymm (Normal.quotient_commutative_iff_commutator_le.mp
      (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) cq)) (zpowers_le.mpr ?_)
    have m : ⁅b,a⁆ ∈ _root_.commutator G :=
      Subgroup.commutator_mem_commutator (mem_top b) (mem_top a)
    rw [commutatorElement_def, h.invert, ← sq, inv_pow] at m
    exact inv_mem_iff.mp m
  have c' : Nat.card (_root_.commutator G) = 3 := eq ▸ c
  have cq' : Nat.card (G ⧸ _root_.commutator G) = 4 := by
    have := (_root_.commutator G).card_eq_card_quotient_mul_card_subgroup
    rw [c', h.card] at this
    omega
  let f := QuotientGroup.mk' (_root_.commutator G)
  have ord : orderOf (f b) = 4 := by
    have dvd := _root_.orderOf_dvd_natCard (f b)
    rw [cq'] at dvd
    by_contra ne
    have d : orderOf (f b) ∣ 2 := by omega
    have m := orderOf_dvd_iff_pow_eq_one.mp d
    rw [← map_pow, h.square (by decide)] at m
    have t := (_root_.commutator G).orderOf_dvd_natCard
      ((QuotientGroup.eq_one_iff (a^3)).mp m)
    rw [c', (o _).2.1.mpr rfl] at t
    exact (by decide : ¬ 2 ∣ 3) t
  exact ⟨eq, c', cq', isCyclic_of_orderOf_eq_card _ (ord.trans cq'.symm), ord⟩
