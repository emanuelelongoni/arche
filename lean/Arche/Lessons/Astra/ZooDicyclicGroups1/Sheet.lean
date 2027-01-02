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
    fun d => eq_of_le_of_card_ge ?_ (by rw [Nat.card_zpowers, h.order_a, d])⟩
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
      simp only [Forms.words, pow_one] at div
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
  rcases (o x).2.2.2.2.2.mp ox with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [zpowers_inv, or_true, true_or]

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
    have d : orderOf (f b) ∣ 2 := by
      obtain ⟨k,hk,hpow⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 2)).mp dvd
      rw [hpow] at ne ⊢
      interval_cases k <;> first | decide | contradiction
    have m := orderOf_dvd_iff_pow_eq_one.mp d
    rw [← map_pow, h.square (by decide)] at m
    have t := (_root_.commutator G).orderOf_dvd_natCard
      ((QuotientGroup.eq_one_iff (a^3)).mp m)
    rw [c', (o _).2.1.mpr rfl] at t
    exact (by decide : ¬ 2 ∣ 3) t
  exact ⟨eq, c', cq', isCyclic_of_orderOf_eq_card _ (ord.trans cq'.symm), ord⟩

def cycle (a b : G) : Prop :=
  (zpowers b).map (MulAut.conj a) = zpowers (a^2*b) ∧
  (zpowers (a^2*b)).map (MulAut.conj a) = zpowers (a*b) ∧
  (zpowers (a*b)).map (MulAut.conj a) = zpowers b ∧
  zpowers b ≠ zpowers (a*b) ∧ zpowers b ≠ zpowers (a^2*b) ∧
  zpowers (a*b) ≠ zpowers (a^2*b)

theorem cycleProof (e : Q ≃* G) : cycle (e A) (e B) := by
  have act : e A * e B * (e A)⁻¹ = (e A)^2 * e B ∧
      e A * ((e A)^2 * e B) * (e A)⁻¹ = (e A * e B)⁻¹ ∧
      e A * (e A * e B) * (e A)⁻¹ = (e B)⁻¹ := by
    simp only [← map_inv, ← map_mul, ← map_pow, e.injective.eq_iff]
    decide +kernel
  have notmem (x y : Q) (h : x ∉ (Finset.range (orderDicyclic 3 y)).image (y ^ ·)) :
      zpowers (e x) ≠ zpowers (e y) := by
    intro he
    have m : e x ∈ zpowers (e y) := he ▸ mem_zpowers _
    obtain ⟨k,hk⟩ := mem_zpowers_iff.mp m
    rw [← map_zpow] at hk
    exact h (by rw [← order_dicyclic, ← mem_zpowers_iff_mem_range_orderOf]
                exact mem_zpowers_iff.mpr ⟨k,e.injective hk⟩)
  unfold cycle
  simp only [MonoidHom.map_zpowers, MonoidHom.coe_ofClass, MulAut.conj_apply, act.1,
    act.2.1, act.2.2, zpowers_inv]
  simp only [← map_mul, ← map_pow, true_and]
  exact ⟨notmem _ _ (by decide),notmem _ _ (by decide),notmem _ _ (by decide)⟩

theorem normalUnique {H : Subgroup G} {n : ℕ} (card : Nat.card H = n)
    (uniq : ∀ K : Subgroup G, Nat.card K = n → K = H) : H.Normal := by
  apply normal_iff_map_conj_eq.mpr
  intro g
  apply uniq
  exact (card_map_of_injective (f := (MulAut.conj g).toMonoidHom)
    (MulAut.conj g).injective).trans card

def fixed (a : G) : Set (Subgroup G) :=
  {⊥, zpowers (a^3), zpowers (a^2), zpowers a, ⊤}

def others (a b : G) : Set (Subgroup G) := {zpowers b, zpowers (a*b), zpowers (a^2*b)}

theorem subgroups [Finite G] (h : IsDicyclic 3 a b) (o : orders orderOf a b)
    (c : cycle a b) :
    (∀ H : Subgroup G, H ∈ fixed a ∪ others a b) ∧
    (∀ H : Subgroup G, H.Normal ↔ H ∈ fixed a) ∧
    (∀ H : Subgroup G, Nat.card H = 4 ↔ H ∈ others a b) ∧
    Nat.card (Subgroup G) = 8 ∧ Nat.card {H : Subgroup G // H.Normal} = 5 := by
  have c2 : Nat.card (zpowers (a^3)) = 2 := by
    rw [Nat.card_zpowers]; exact (o _).2.1.mpr rfl
  have c3 : Nat.card (zpowers (a^2)) = 3 := by
    rw [Nat.card_zpowers]; exact (o _).2.2.1.mpr (.inl rfl)
  have c6 : Nat.card (zpowers a) = 6 := (Nat.card_zpowers _).trans h.order_a
  have c12 : Nat.card (⊤ : Subgroup G) = 12 := card_top.trans h.card
  have four (H : Subgroup G) : Nat.card H = 4 ↔ H ∈ others a b := by
    refine ⟨outside h o H, ?_⟩
    simp only [others,Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (rfl|rfl|rfl) <;> rw [Nat.card_zpowers] <;> apply (o _).2.2.2.2.2.mpr <;> tauto
  have allH (H : Subgroup G) : H ∈ fixed a ∪ others a b := by
    have d := H.card_subgroup_dvd_card
    rw [h.card] at d
    have cases' : Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 3 ∨ Nat.card H = 4 ∨
        Nat.card H = 6 ∨ Nat.card H = 12 := by
      have test : ∀ i : Fin 13, i.val ∣ 12 → i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
          i.val = 4 ∨ i.val = 6 ∨ i.val = 12 := by decide
      exact test ⟨Nat.card H,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) d)⟩ d
    obtain ⟨t,u,v⟩ := inside h o H
    rcases cases' with k|k|k|k|k|k
    · simp [H.eq_bot_of_card_eq k, fixed]
    · simp [t k, fixed]
    · simp [u k, fixed]
    · exact .inr ((four H).mp k)
    · simp [v k, fixed]
    · simp [H.eq_top_of_card_eq (k.trans h.card.symm), fixed]
  have no (H : Subgroup G) (m : H ∈ others a b) : ¬ H.Normal := by
    obtain ⟨u,v,w,d,e,f⟩ := c
    simp only [others,Set.mem_insert_iff,Set.mem_singleton_iff] at m
    intro hh
    have eq := normal_iff_map_conj_eq.mp hh a
    rcases m with rfl|rfl|rfl
    · exact e (eq.symm.trans u)
    · exact d (w.symm.trans eq)
    · exact f (v.symm.trans eq)
  have normal (H : Subgroup G) : H.Normal ↔ H ∈ fixed a := by
    refine ⟨fun hn => (allH H).resolve_right (fun m => no H m hn), ?_⟩
    simp only [fixed,Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (rfl|rfl|rfl|rfl|rfl)
    · infer_instance
    · exact normalUnique c2 fun K => (inside h o K).1
    · exact normalUnique c3 fun K => (inside h o K).2.1
    · exact normalUnique c6 fun K => (inside h o K).2.2
    · infer_instance
  have cf : (fixed a).ncard = 5 := by
    unfold fixed
    rw [Set.ncard_insert_of_notMem,Set.ncard_insert_of_notMem,Set.ncard_insert_of_notMem,
      Set.ncard_insert_of_notMem,Set.ncard_singleton]
    all_goals simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; grind [Subgroup.card_bot]
  have co : (others a b).ncard = 3 := by
    obtain ⟨_,_,_,d,e,f⟩ := c
    unfold others
    rw [Set.ncard_insert_of_notMem,Set.ncard_insert_of_notMem,Set.ncard_singleton] <;> simp [d,e,f]
  refine ⟨allH,normal,four,?_,?_⟩
  · have eq : fixed a ∪ others a b = Set.univ := Set.eq_univ_of_forall allH
    have dis : Disjoint (fixed a) (others a b) :=
      Set.disjoint_left.mpr fun H l r => no H r ((normal H).mpr l)
    rw [← Set.ncard_univ, ← eq, Set.ncard_union_eq dis, cf, co]
  · exact (Nat.card_congr (Equiv.subtypeEquivRight normal)).trans cf

/-- The order-twelve sheet, expressed with the given standard generators. -/
theorem certificate (h : IsDicyclic 3 a b) :
    Function.Bijective (Forms.words 3 a b) ∧ orders orderOf a b ∧
    (count G 1 = 1 ∧ count G 2 = 1 ∧ count G 3 = 2 ∧ count G 4 = 6 ∧ count G 6 = 2) ∧
    classes IsConj a b ∧
    ((∀ x : G, x ∈ center G ↔ x = 1 ∨ x = a^3) ∧
      Nonempty (G ⧸ center G ≃* DihedralGroup 3) ∧
      Nonempty (DihedralGroup 3 ≃* Equiv.Perm (ZMod 3))) ∧
    (_root_.commutator G = zpowers (a^2) ∧ Nat.card (_root_.commutator G) = 3 ∧
      Nat.card (G ⧸ _root_.commutator G) = 4 ∧ IsCyclic (G ⧸ _root_.commutator G) ∧
      orderOf (QuotientGroup.mk' (_root_.commutator G) b) = 4) ∧
    ((∀ H : Subgroup G, H ∈ fixed a ∪ others a b) ∧
      (∀ H : Subgroup G, H.Normal ↔ H ∈ fixed a) ∧
      (∀ H : Subgroup G, Nat.card H = 4 ↔ H ∈ others a b) ∧
      Nat.card (Subgroup G) = 8 ∧ Nat.card {H : Subgroup G // H.Normal} = 5) ∧
    cycle a b ∧
    (¬ Nonempty (G ≃* DihedralGroup 6) ∧ ¬ Nonempty (G ≃* alternatingGroup (Fin 4))) := by
  have : Finite G := Nat.finite_of_card_ne_zero (h.card.trans_ne (by decide))
  obtain ⟨e,ha,hb⟩ := Forms.model (by decide) h
  have ea : e.symm A = a := e.symm_apply_eq.mpr ha.symm
  have eb : e.symm B = b := e.symm_apply_eq.mpr hb.symm
  have ds := data e.symm
  have z := centre e.symm
  have c := cycleProof e.symm
  rw [ea,eb] at ds c
  rw [ea] at z
  have sub := subgroups h ds.1 c
  exact ⟨Forms.forms (by decide) h,ds.1,counts e,ds.2,z,
    derived h ds.1 ((sub.2.1 _).mpr (by simp [fixed])),sub,c,different e⟩

end Arche.Lessons.Astra.ZooDicyclicGroups1.Sheet
