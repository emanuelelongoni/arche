import Mathlib
import Arche.Lessons.Astra.ClassificationOrdersUpTo1.SixLargest

/-!
Certificates for the solutions of exercises on orbits, stabilisers and normalisers.
-/

namespace Arche.Lessons.Sol.L3.B14

open Equiv MulAction Subgroup
open scoped Pointwise

open Equiv.Perm (sign mem_alternatingGroup)

set_option maxRecDepth 100000

/-! ### Orbit-stabiliser 10 -/

/-- `x.grp.actions.orbit-stabiliser.10.solution`. -/
theorem stabiliser_flaw :
    -- steps (1), (2), (4), (5) hold for every action
    (∀ (G X : Type*) [Group G] [MulAction G X] (g h : G) (x y : X), y = g • x → h • x = x →
        h • y = h • (g • x) ∧ h • (g • x) = (h * g) • x ∧ (g * h) • x = g • (h • x) ∧
          g • (h • x) = y) ∧
    -- step (3) fails in S₃
    (∃ (g h : Perm (Fin 3)) (x : Fin 3), h • x = x ∧ (h * g) • x ≠ (g * h) • x) ∧
    -- the claim is false
    ((1 : Fin 3) ∈ orbit (Perm (Fin 3)) (0 : Fin 3) ∧
      (∀ s : Perm (Fin 3), s ∈ stabilizer (Perm (Fin 3)) (0 : Fin 3) ↔ s = 1 ∨ s = swap 1 2) ∧
      (∀ s : Perm (Fin 3), s ∈ stabilizer (Perm (Fin 3)) (1 : Fin 3) ↔ s = 1 ∨ s = swap 0 2) ∧
      stabilizer (Perm (Fin 3)) (0 : Fin 3) ≠ stabilizer (Perm (Fin 3)) (1 : Fin 3)) ∧
    -- true for abelian groups
    (∀ (G X : Type*) [CommGroup G] [MulAction G X] (g : G) (x y : X), y = g • x →
        stabilizer G x = stabilizer G y) ∧
    -- in general the stabilisers are conjugate
    (∀ (G X : Type*) [Group G] [MulAction G X] (g : G) (x y : X), y = g • x →
        stabilizer G y = (stabilizer G x).map (MulAut.conj g).toMonoidHom) := by
  have conj : ∀ (G X : Type _) [Group G] [MulAction G X] (g : G) (x y : X), y = g • x →
      stabilizer G y = (stabilizer G x).map (MulAut.conj g).toMonoidHom := by
    intro G X _ _ g x y hy
    subst hy
    exact stabilizer_smul_eq_stabilizer_map_conj g x
  refine ⟨?_, ⟨swap 0 1, swap 1 2, 0, by decide, by decide⟩, ⟨⟨swap 0 1, by decide⟩, ?_, ?_, ?_⟩,
    ?_, conj⟩
  · intro G X _ _ g h x y hy hx
    subst hy
    exact ⟨rfl, (mul_smul _ _ _).symm, mul_smul _ _ _, by rw [hx]⟩
  · intro s
    rw [mem_stabilizer_iff]
    revert s
    decide
  · intro s
    rw [mem_stabilizer_iff]
    revert s
    decide
  · intro h
    have : swap (1 : Fin 3) 2 ∈ stabilizer (Perm (Fin 3)) (1 : Fin 3) := by
      rw [← h, mem_stabilizer_iff]; decide
    rw [mem_stabilizer_iff] at this
    revert this; decide
  · intro G X _ _ g x y hy
    subst hy
    ext h
    simp only [mem_stabilizer_iff]
    rw [← mul_smul, mul_comm, mul_smul, smul_left_cancel_iff]

/-! ### Orbit-stabiliser 11 -/

/-- `x.grp.actions.orbit-stabiliser.11.solution`. -/
theorem orbit_lines :
    (∀ (G X : Type*) [Group G] [MulAction G X] (x : X),
      -- C, F, G, A, B
      (∀ g h : G,
        ((g : G ⧸ stabilizer G x) = (h : G ⧸ stabilizer G x) ↔ h⁻¹ * g ∈ stabilizer G x) ∧
        (h⁻¹ * g ∈ stabilizer G x ↔ (h⁻¹ * g) • x = x) ∧
        ((h⁻¹ * g) • x = x ↔ h⁻¹ • (g • x) = x) ∧
        (h⁻¹ • (g • x) = x ↔ g • x = h • x) ∧
        ((g : G ⧸ stabilizer G x) = (h : G ⧸ stabilizer G x) ↔ g • x = h • x)) ∧
      -- E: the rule is well defined and injective
      ∃ f : G ⧸ stabilizer G x → X, (∀ g : G, f g = g • x) ∧ Function.Injective f) ∧
    -- D is not true in general
    (¬ (stabilizer (Perm (Fin 3)) (0 : Fin 3)).Normal ∧
      ∃ g : Perm (Fin 3),
        g • (stabilizer (Perm (Fin 3)) (0 : Fin 3) : Set (Perm (Fin 3))) ≠
          MulOpposite.op g • (stabilizer (Perm (Fin 3)) (0 : Fin 3) : Set (Perm (Fin 3)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G X _ _ x
    have key : ∀ g h : G,
        ((g : G ⧸ stabilizer G x) = (h : G ⧸ stabilizer G x) ↔ h⁻¹ * g ∈ stabilizer G x) ∧
        (h⁻¹ * g ∈ stabilizer G x ↔ (h⁻¹ * g) • x = x) ∧
        ((h⁻¹ * g) • x = x ↔ h⁻¹ • (g • x) = x) ∧
        (h⁻¹ • (g • x) = x ↔ g • x = h • x) ∧
        ((g : G ⧸ stabilizer G x) = (h : G ⧸ stabilizer G x) ↔ g • x = h • x) := by
      intro g h
      have c : (g : G ⧸ stabilizer G x) = (h : G ⧸ stabilizer G x) ↔ h⁻¹ * g ∈ stabilizer G x := by
        rw [eq_comm, QuotientGroup.eq]
      have f : h⁻¹ * g ∈ stabilizer G x ↔ (h⁻¹ * g) • x = x := mem_stabilizer_iff
      have gg : (h⁻¹ * g) • x = x ↔ h⁻¹ • (g • x) = x := by rw [mul_smul]
      have a : h⁻¹ • (g • x) = x ↔ g • x = h • x := inv_smul_eq_iff
      exact ⟨c, f, gg, a, c.trans (f.trans (gg.trans a))⟩
    refine ⟨key, fun q => Quotient.liftOn' q (fun g => g • x) (fun a b hab => ?_),
      fun g => rfl, ?_⟩
    · exact (key a b).2.2.2.2.1 (Quotient.sound' hab)
    · intro p q
      induction p using QuotientGroup.induction_on
      induction q using QuotientGroup.induction_on
      intro h
      exact (key _ _).2.2.2.2.2 h
  · intro hN
    have h1 : swap (1 : Fin 3) 2 ∈ stabilizer (Perm (Fin 3)) (0 : Fin 3) := by
      rw [mem_stabilizer_iff]; decide
    have h2 := hN.conj_mem _ h1 (swap 0 1)
    rw [mem_stabilizer_iff] at h2
    revert h2; decide
  · refine ⟨swap 0 1, fun h => ?_⟩
    have h1 : swap (0 : Fin 3) 1 * swap 1 2 ∈
        swap (0 : Fin 3) 1 • (stabilizer (Perm (Fin 3)) (0 : Fin 3) : Set (Perm (Fin 3))) := by
      refine Set.smul_mem_smul_set ?_
      rw [SetLike.mem_coe, mem_stabilizer_iff]; decide
    rw [h] at h1
    obtain ⟨k, hk, he⟩ := h1
    have hk' : k = swap (0 : Fin 3) 1 * swap 1 2 * (swap 0 1)⁻¹ := eq_mul_inv_of_mul_eq he
    rw [SetLike.mem_coe, mem_stabilizer_iff, hk'] at hk
    revert hk; decide

/-! ### Orbit-stabiliser 12 -/

/-- `x.grp.actions.orbit-stabiliser.12.solution`. -/
theorem stabiliser_inverse {G X : Type*} [Group G] [MulAction G X] (x : X) (g : G)
    (hg : g ∈ stabilizer G x) :
    g⁻¹ • x = g⁻¹ • (g • x) ∧ g⁻¹ • (g • x) = (g⁻¹ * g) • x ∧ (g⁻¹ * g) • x = (1 : G) • x ∧
      (1 : G) • x = x ∧ g⁻¹ ∈ stabilizer G x := by
  have h : g • x = x := hg
  refine ⟨by rw [h], (mul_smul _ _ _).symm, by rw [inv_mul_cancel], one_smul _ _, ?_⟩
  exact inv_mem hg

/-! ### Orbit-stabiliser 16 -/

section Classes

variable {G : Type*} [Group G]

lemma card_classes_congr {H : Type*} [Group H] (e : G ≃* H) :
    Nat.card (ConjClasses G) = Nat.card (ConjClasses H) := by
  refine Nat.card_congr
    { toFun := ConjClasses.map e.toMonoidHom
      invFun := ConjClasses.map e.symm.toMonoidHom
      left_inv := fun c => ?_
      right_inv := fun c => ?_ }
  · obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective c
    exact congrArg ConjClasses.mk (e.symm_apply_apply a)
  · obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective c
    exact congrArg ConjClasses.mk (e.apply_symm_apply a)

lemma card_classes_comm (A : Type*) [CommGroup A] : Nat.card (ConjClasses A) = Nat.card A :=
  (Nat.card_congr (Equiv.ofBijective _ ConjClasses.mk_bijective)).symm

lemma class_mul_centralizer (g : G) :
    Nat.card (ConjClasses.mk g).carrier * Nat.card (centralizer ({g} : Set G)) = Nat.card G := by
  have h := MulAction.index_stabilizer (ConjAct G) g
  rw [ConjAct.orbit_eq_carrier_conjClasses, ← Nat.card_coe_set_eq] at h
  rw [← h, nat_card_centralizer_nat_card_stabilizer, mul_comm]
  exact card_mul_index (stabilizer (ConjAct G) g)

variable [Finite G]

lemma class_facts (g : G) (hg : g ≠ 1) :
    Nat.card (ConjClasses.mk g).carrier ∣ Nat.card G ∧
      2 * Nat.card (ConjClasses.mk g).carrier ≤ Nat.card G := by
  have h := class_mul_centralizer g
  refine ⟨Dvd.intro _ h, ?_⟩
  have : Nontrivial (centralizer ({g} : Set G)) :=
    ⟨⟨⟨g, mem_centralizer_singleton_iff.mpr rfl⟩, 1, fun e => hg (congrArg Subtype.val e)⟩⟩
  have h2 : 1 < Nat.card (centralizer ({g} : Set G)) := Finite.one_lt_card
  calc 2 * Nat.card (ConjClasses.mk g).carrier
      = Nat.card (ConjClasses.mk g).carrier * 2 := mul_comm _ _
    _ ≤ Nat.card (ConjClasses.mk g).carrier * Nat.card (centralizer ({g} : Set G)) :=
        Nat.mul_le_mul_left _ h2
    _ = Nat.card G := h

omit [Finite G] in
lemma class_one : Nat.card (ConjClasses.mk (1 : G)).carrier = 1 := by
  have : (ConjClasses.mk (1 : G)).carrier = {1} := by
    ext a
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left,
      Set.mem_singleton_iff]
  rw [this]
  simp

lemma sum_classes [Fintype (ConjClasses G)] :
    ∑ c : ConjClasses G, Nat.card c.carrier = Nat.card G := by
  classical
  have := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, ← sum_conjClasses_card_eq_card G]
  refine Finset.sum_congr (by congr) fun c _ => ?_
  rw [Nat.card_eq_card_toFinset]

lemma two_classes (h : Nat.card (ConjClasses G) = 2) : Nat.card G = 2 := by
  classical
  have := Fintype.ofFinite (ConjClasses G)
  rw [Nat.card_eq_fintype_card] at h
  obtain ⟨a, b, hab, hu⟩ := Finset.card_eq_two.mp (h ▸ Finset.card_univ)
  have h1 : ConjClasses.mk (1 : G) ∈ ({a, b} : Finset _) := hu ▸ Finset.mem_univ _
  have key : ∃ c : ConjClasses G, c ≠ ConjClasses.mk 1 ∧
      Finset.univ = {ConjClasses.mk 1, c} := by
    rcases Finset.mem_insert.mp h1 with h1 | h1
    · exact ⟨b, h1 ▸ hab.symm, h1 ▸ hu⟩
    · rw [Finset.mem_singleton] at h1
      exact ⟨a, h1 ▸ hab, by rw [hu, h1, Finset.pair_comm]⟩
  obtain ⟨c, hc, hu'⟩ := key
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
  have hg : g ≠ 1 := fun e => hc (by rw [e])
  have s := sum_classes (G := G)
  rw [hu', Finset.sum_pair hc.symm, class_one] at s
  have d := (class_facts g hg).1
  rw [← s] at d
  have : Nat.card (ConjClasses.mk g).carrier ∣ 1 := (Nat.dvd_add_left dvd_rfl).mp d
  rw [Nat.dvd_one] at this
  omega

lemma arith (n s t : ℕ) (hn : n = 1 + s + t) (hs : s ∣ n) (ht : t ∣ n) (hs2 : 2 * s ≤ n)
    (hts : t ≤ s) : n = 3 ∨ n = 4 ∨ n = 6 := by
  obtain ⟨a, ha⟩ := hs
  have ha2 : 2 ≤ a := by
    by_contra hc
    have : a = 0 ∨ a = 1 := by omega
    rcases this with rfl | rfl <;> omega
  rcases eq_or_lt_of_le ha2 with rfl | h3
  · have h2 : t ∣ 2 := by
      have e : n = t * 2 + 2 := by omega
      rw [e] at ht
      exact (Nat.dvd_add_right (dvd_mul_right t 2)).mp ht
    have := Nat.le_of_dvd (by norm_num) h2
    have : t ≠ 0 := by
      rintro rfl
      simp at h2
    omega
  · have : s * 3 ≤ s * a := Nat.mul_le_mul_left s h3
    have : s ≤ 1 := by omega
    interval_cases s <;> omega

lemma three_orders (h : Nat.card (ConjClasses G) = 3) :
    Nat.card G = 3 ∨ Nat.card G = 4 ∨ Nat.card G = 6 := by
  classical
  have := Fintype.ofFinite (ConjClasses G)
  rw [Nat.card_eq_fintype_card] at h
  have h' : (Finset.univ.erase (ConjClasses.mk (1 : G))).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, h]
  obtain ⟨a, b, hab, hu⟩ := Finset.card_eq_two.mp h'
  have ha : a ≠ ConjClasses.mk 1 :=
    (Finset.mem_erase.mp (hu ▸ Finset.mem_insert_self a {b})).1
  have hb : b ≠ ConjClasses.mk 1 :=
    (Finset.mem_erase.mp (hu ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).1
  have s := sum_classes (G := G)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (ConjClasses.mk (1 : G))), hu,
    Finset.sum_pair hab, class_one] at s
  obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective a
  obtain ⟨y, rfl⟩ := ConjClasses.mk_surjective b
  have fx := class_facts x (fun e => ha (by rw [e]))
  have fy := class_facts y (fun e => hb (by rw [e]))
  rcases le_total (Nat.card (ConjClasses.mk y).carrier) (Nat.card (ConjClasses.mk x).carrier)
    with le | le
  · exact arith _ _ _ (by omega) fx.1 fy.1 fx.2 le
  · exact arith _ _ _ (by omega) fy.1 fx.1 fy.2 le

lemma classes_S3 : Nat.card (ConjClasses (Perm (Fin 3))) = 3 := by
  rw [Nat.card_eq_fintype_card]
  decide

end Classes

/-- `x.grp.actions.orbit-stabiliser.16.solution`. -/
theorem few_classes (G : Type*) [Group G] [Finite G] :
    (Nat.card (ConjClasses G) = 2 → Nat.card G = 2) ∧
    (Nat.card (ConjClasses G) = 3 ↔
      Nonempty (G ≃* Multiplicative (ZMod 3)) ∨ Nonempty (G ≃* Perm (Fin 3))) := by
  refine ⟨two_classes, fun h => ?_, ?_⟩
  · rcases three_orders h with h3 | h4 | h6
    · left
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have : IsCyclic G := isCyclic_of_prime_card h3
      exact ⟨mulEquivOfPrimeCardEq (p := 3) h3 (by simp)⟩
    · exfalso
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have : IsMulCommutative G :=
        IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (by rw [h4]; norm_num)
      let _ : CommGroup G := { ‹Group G› with mul_comm := fun a b => mul_comm' a b }
      rw [card_classes_comm, h4] at h
      omega
    · rcases Arche.Lessons.Astra.ClassificationOrdersUpTo1.SixLargest.six h6 with ⟨⟨e⟩⟩ | h'
      · exfalso
        rw [card_classes_congr e, card_classes_comm] at h
        simp at h
      · exact Or.inr h'
  · rintro (⟨⟨e⟩⟩ | ⟨⟨e⟩⟩)
    · rw [card_classes_congr e, card_classes_comm]
      simp
    · rw [card_classes_congr e, classes_S3]

/-! ### Subgroups and subsets 02 -/

lemma crit {G : Type*} [Group G] (H : Subgroup G) (y : G) :
    y • (H : Set G) = (H : Set G) ↔ y ∈ H := by
  constructor
  · intro h
    have : y • (1 : G) ∈ y • (H : Set G) := Set.smul_mem_smul_set H.one_mem
    rw [h] at this
    simpa using this
  · intro h
    ext a
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    simp only [smul_eq_mul, SetLike.mem_coe]
    exact H.mul_mem_cancel_left (H.inv_mem h)

lemma chain {G : Type*} [Group G] (H : Subgroup G) (g x : G) :
    (x • (g • (H : Set G)) = g • (H : Set G) ↔ (g⁻¹ * x * g) • (H : Set G) = H) ∧
    ((g⁻¹ * x * g) • (H : Set G) = H ↔ g⁻¹ * x * g ∈ H) ∧
    (g⁻¹ * x * g ∈ H ↔ x ∈ H.map (MulAut.conj g).toMonoidHom) := by
  refine ⟨?_, crit H _, ?_⟩
  · rw [mul_smul, mul_smul, inv_smul_eq_iff]
  · rw [mem_map_equiv, MulAut.conj_symm_apply]

lemma stab {G : Type*} [Group G] (H : Subgroup G) (g : G) :
    stabilizer G (g • (H : Set G)) = H.map (MulAut.conj g).toMonoidHom := by
  ext x
  rw [mem_stabilizer_iff]
  obtain ⟨a, b, c⟩ := chain H g x
  exact a.trans (b.trans c)

/-- `x.grp.actions.subgroups-and-subsets.02.solution`. -/
theorem coset_stabiliser :
    (∀ (G : Type*) [Group G] (H : Subgroup G),
      -- the orbit of H is the set of left cosets
      (∀ A : Set G, A ∈ orbit G (H : Set G) ↔ ∃ g : G, A = g • (H : Set G)) ∧
      -- the criterion y H = H
      (∀ y : G, y • (H : Set G) = (H : Set G) ↔ y ∈ H) ∧
      ∀ g : G,
        -- the chain of equivalences
        (∀ x : G,
          (x • (g • (H : Set G)) = g • (H : Set G) ↔ (g⁻¹ * x * g) • (H : Set G) = H) ∧
          ((g⁻¹ * x * g) • (H : Set G) = H ↔ g⁻¹ * x * g ∈ H) ∧
          (g⁻¹ * x * g ∈ H ↔ x ∈ H.map (MulAut.conj g).toMonoidHom)) ∧
        stabilizer G (g • (H : Set G)) = H.map (MulAut.conj g).toMonoidHom ∧
        -- gH is a right coset of its stabiliser
        g • (H : Set G) =
          MulOpposite.op g • (H.map (MulAut.conj g).toMonoidHom : Set G) ∧
        -- for finite H the stabiliser has the largest size allowed
        ((H : Set G).Finite →
          Nat.card (stabilizer G (g • (H : Set G))) = Nat.card H ∧
          Nat.card H = Nat.card (g • (H : Set G) : Set G))) ∧
    -- the largest size allowed
    (∀ (G : Type*) [Group G] (B : Set G), B.Finite → B.Nonempty →
      Nat.card (stabilizer G B) ≤ Nat.card B) ∧
    -- S₃
    (∀ H : Subgroup (Perm (Fin 3)), H = zpowers (swap 0 1) →
      stabilizer (Perm (Fin 3)) ((1 : Perm (Fin 3)) • (H : Set (Perm (Fin 3)))) =
        zpowers (swap 0 1) ∧
      stabilizer (Perm (Fin 3)) (swap (1 : Fin 3) 2 • (H : Set (Perm (Fin 3)))) =
        zpowers (swap 0 2) ∧
      stabilizer (Perm (Fin 3)) (swap (0 : Fin 3) 2 • (H : Set (Perm (Fin 3)))) =
        zpowers (swap 1 2) ∧
      (∀ g : Perm (Fin 3),
        g • (H : Set (Perm (Fin 3))) = (1 : Perm (Fin 3)) • (H : Set (Perm (Fin 3))) ∨
        g • (H : Set (Perm (Fin 3))) = swap (1 : Fin 3) 2 • (H : Set (Perm (Fin 3))) ∨
        g • (H : Set (Perm (Fin 3))) = swap (0 : Fin 3) 2 • (H : Set (Perm (Fin 3))))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ H
    refine ⟨fun A => ⟨fun ⟨g, hg⟩ => ⟨g, hg.symm⟩, fun ⟨g, hg⟩ => ⟨g, hg.symm⟩⟩, crit H,
      fun g => ⟨chain H g, stab H g, ?_, fun _ => ⟨?_, ?_⟩⟩⟩
    · ext a
      rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_smul_set_iff_inv_smul_mem]
      simp only [smul_eq_mul, SetLike.mem_coe, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_inv,
        MulOpposite.unop_op]
      rw [mem_map_equiv, MulAut.conj_symm_apply]
      simp [mul_assoc]
    · rw [stab H g]
      exact (Nat.card_congr (H.equivMapOfInjective _ (MulAut.conj g).injective).toEquiv).symm
    · exact (Nat.card_image_of_injective (MulAction.injective g) (H : Set G)).symm
  · intro G _ B hB ⟨b, hb⟩
    have := hB.to_subtype
    refine Nat.card_le_card_of_injective (fun s : stabilizer G B => (⟨(s : G) * b, ?_⟩ : B)) ?_
    · have h : (s : G) • B = B := s.2
      have : (s : G) • b ∈ (s : G) • B := Set.smul_mem_smul_set hb
      rwa [h] at this
    · intro s t h
      exact Subtype.ext (mul_right_cancel (congrArg Subtype.val h))
  · intro H hH
    have zp : ∀ a : Perm (Fin 3), a * a = 1 → ∀ x, x ∈ zpowers a ↔ x = 1 ∨ x = a := by
      intro a ha x
      constructor
      · rintro ⟨k, rfl⟩
        have ha2 : a ^ (2 : ℤ) = 1 := by rw [zpow_two, ha]
        rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
        · left; simp only [zpow_mul, ha2, one_zpow]
        · right; simp only [zpow_add, zpow_mul, ha2, one_zpow, one_mul, zpow_one]
      · rintro (rfl | rfl)
        · exact one_mem _
        · exact mem_zpowers _
    have m : ∀ (g a : Perm (Fin 3)), a * a = 1 → g * swap 0 1 * g⁻¹ = a →
        stabilizer (Perm (Fin 3)) (g • (H : Set (Perm (Fin 3)))) = zpowers a := by
      intro g a _ h
      rw [stab, hH, MonoidHom.map_zpowers]
      exact congrArg zpowers h
    refine ⟨m 1 _ (by decide) (by decide), m _ _ (by decide) (by decide),
      m _ _ (by decide) (by decide), fun g => ?_⟩
    have same : ∀ a b : Perm (Fin 3), a⁻¹ * b ∈ H → b • (H : Set (Perm (Fin 3))) = a • (H : Set _) := by
      intro a b h
      have := (crit H _).mpr h
      rw [mul_smul, inv_smul_eq_iff] at this
      exact this
    have mem : ∀ x, x = 1 ∨ x = swap 0 1 → x ∈ H := fun x h => hH ▸ (zp _ (by decide) x).mpr h
    have three : ∀ g : Perm (Fin 3),
        ((1 : Perm (Fin 3))⁻¹ * g = 1 ∨ (1 : Perm (Fin 3))⁻¹ * g = swap 0 1) ∨
        ((swap (1 : Fin 3) 2)⁻¹ * g = 1 ∨ (swap (1 : Fin 3) 2)⁻¹ * g = swap 0 1) ∨
        ((swap (0 : Fin 3) 2)⁻¹ * g = 1 ∨ (swap (0 : Fin 3) 2)⁻¹ * g = swap 0 1) := by
      decide
    rcases three g with h | h | h
    · exact Or.inl (same _ _ (mem _ h))
    · exact Or.inr (Or.inl (same _ _ (mem _ h)))
    · exact Or.inr (Or.inr (same _ _ (mem _ h)))

/-! ### Subgroups and subsets 03 -/

/-- `x.grp.actions.subgroups-and-subsets.03.solution`. -/
theorem normaliser_inclusion :
    -- (a) false: H = 1 and K = ⟨(1 2)⟩ in S₃
    ((⊥ : Subgroup (Perm (Fin 3))) ≤ zpowers (swap (0 : Fin 3) 1) ∧
      normalizer ((⊥ : Subgroup (Perm (Fin 3))) : Set (Perm (Fin 3))) = ⊤ ∧
      normalizer (zpowers (swap (0 : Fin 3) 1) : Set (Perm (Fin 3))) = zpowers (swap (0 : Fin 3) 1) ∧
      ¬ normalizer ((⊥ : Subgroup (Perm (Fin 3))) : Set (Perm (Fin 3))) ≤
        normalizer (zpowers (swap (0 : Fin 3) 1) : Set (Perm (Fin 3))) ∧
    ¬ ∀ H K : Subgroup (Perm (Fin 3)), H ≤ K →
      normalizer (H : Set (Perm (Fin 3))) ≤ normalizer (K : Set (Perm (Fin 3)))) ∧
    -- (b) false: H = ⟨(1 2)⟩ and K = G = S₃
    (zpowers (swap (0 : Fin 3) 1) ≤ (⊤ : Subgroup (Perm (Fin 3))) ∧
      normalizer ((⊤ : Subgroup (Perm (Fin 3))) : Set (Perm (Fin 3))) = ⊤ ∧
      normalizer (zpowers (swap (0 : Fin 3) 1) : Set (Perm (Fin 3))) = zpowers (swap (0 : Fin 3) 1) ∧
      ¬ normalizer ((⊤ : Subgroup (Perm (Fin 3))) : Set (Perm (Fin 3))) ≤
        normalizer (zpowers (swap (0 : Fin 3) 1) : Set (Perm (Fin 3))) ∧
    ¬ ∀ H K : Subgroup (Perm (Fin 3)), H ≤ K →
      normalizer (K : Set (Perm (Fin 3))) ≤ normalizer (H : Set (Perm (Fin 3)))) ∧
    -- (c) true
    (∀ (G : Type*) [Group G] (H K : Subgroup G), H ≤ K →
      (normalizer (H.subgroupOf K : Set K)).map K.subtype = normalizer (H : Set G) ⊓ K) := by
  have no : ∀ x : Perm (Fin 3), x ∈ zpowers (swap (0 : Fin 3) 1) → x 2 = 2 := by
    intro x hx
    have : zpowers (swap (0 : Fin 3) 1) ≤ stabilizer (Perm (Fin 3)) (2 : Fin 3) := by
      rw [zpowers_le, mem_stabilizer_iff]; decide
    exact this hx
  have nn : ¬ swap (1 : Fin 3) 2 ∈ normalizer (zpowers (swap (0 : Fin 3) 1) : Set (Perm (Fin 3))) := by
    intro h
    have := no _ ((mem_normalizer_iff.mp h _).mp (mem_zpowers _))
    revert this; decide
  have selfN : normalizer (zpowers (swap (0 : Fin 3) 1) : Set (Perm (Fin 3)))
      = zpowers (swap (0 : Fin 3) 1) := by
    refine le_antisymm (fun g hg => ?_) le_normalizer
    have h2 := no _ ((mem_normalizer_iff.mp hg _).mp (mem_zpowers _))
    have key : ∀ g : Perm (Fin 3), (g * swap (0 : Fin 3) 1 * g⁻¹) 2 = 2 →
        g = 1 ∨ g = swap 0 1 := by decide
    rcases key g h2 with rfl | rfl
    · exact one_mem _
    · exact mem_zpowers _
  have botN : normalizer ((⊥ : Subgroup (Perm (Fin 3))) : Set (Perm (Fin 3))) = ⊤ := by
    rw [eq_top_iff]
    intro g _
    rw [mem_normalizer_iff]
    intro x
    simp only [Subgroup.mem_bot, conj_eq_one_iff]
  have topN : normalizer ((⊤ : Subgroup (Perm (Fin 3))) : Set (Perm (Fin 3))) = ⊤ := by
    rw [eq_top_iff]
    intro g _
    rw [mem_normalizer_iff]
    simp
  have na : ¬ normalizer ((⊥ : Subgroup (Perm (Fin 3))) : Set (Perm (Fin 3))) ≤
      normalizer (zpowers (swap (0 : Fin 3) 1) : Set (Perm (Fin 3))) := by
    intro h
    rw [botN] at h
    exact nn (h (mem_top _))
  have nb : ¬ normalizer ((⊤ : Subgroup (Perm (Fin 3))) : Set (Perm (Fin 3))) ≤
      normalizer (zpowers (swap (0 : Fin 3) 1) : Set (Perm (Fin 3))) := by
    intro h
    rw [topN] at h
    exact nn (h (mem_top _))
  refine ⟨⟨bot_le, botN, selfN, na, fun h => na (h _ _ bot_le)⟩,
    ⟨le_top, topN, selfN, nb, fun h => nb (h _ _ le_top)⟩, ?_⟩
  · intro G _ H K hHK
    ext g
    constructor
    · rintro ⟨k, hk, rfl⟩
      refine ⟨mem_normalizer_iff.mpr fun x => ?_, k.2⟩
      have hk' := mem_normalizer_iff.mp hk
      constructor
      · intro hx
        exact (hk' ⟨x, hHK hx⟩).mp hx
      · intro hx
        have hxK : x ∈ K := by
          have := K.mul_mem (K.mul_mem (K.inv_mem k.2) (hHK hx)) k.2
          simpa [mul_assoc] using this
        exact (hk' ⟨x, hxK⟩).mpr hx
    · rintro ⟨hn, hg⟩
      refine ⟨⟨g, hg⟩, mem_normalizer_iff.mpr fun x => ?_, rfl⟩
      exact mem_normalizer_iff.mp hn x

/-! ### Subgroups and subsets 01 and 04 -/

section Cyclic

variable {G : Type*} [Group G]

lemma map_conj_zpowers (g a : G) :
    (zpowers a).map (MulAut.conj g).toMonoidHom = zpowers (g * a * g⁻¹) := by
  rw [MonoidHom.map_zpowers]
  rfl

lemma mem_zpowers_range {a : G} {n : ℕ} (hn : 0 < n) (ha : a ^ n = 1) (x : G) :
    x ∈ zpowers a ↔ ∃ i : Fin n, x = a ^ (i : ℕ) := by
  constructor
  · rintro ⟨k, rfl⟩
    have h0 : 0 ≤ k % (n : ℤ) := Int.emod_nonneg _ (by omega)
    have h1 : k % (n : ℤ) < n := Int.emod_lt_of_pos _ (by omega)
    refine ⟨⟨(k % n).toNat, by omega⟩, ?_⟩
    change a ^ k = a ^ (k % (n : ℤ)).toNat
    have han : a ^ (n : ℤ) = 1 := by rw [zpow_natCast, ha]
    conv_lhs => rw [← Int.emod_add_mul_ediv k n]
    rw [zpow_add, zpow_mul, han, one_zpow, mul_one, ← zpow_natCast, Int.toNat_of_nonneg h0]
  · rintro ⟨i, rfl⟩
    exact pow_mem (mem_zpowers a) _

lemma mem_normalizer_zpowers [Finite G] (a g : G) :
    g ∈ normalizer (zpowers a : Set G) ↔ g * a * g⁻¹ ∈ zpowers a := by
  constructor
  · intro h
    exact (mem_normalizer_iff.mp h a).mp (mem_zpowers a)
  · intro h
    have le : (zpowers a).map (MulAut.conj g).toMonoidHom ≤ zpowers a := by
      rw [map_conj_zpowers, zpowers_le]; exact h
    have eq : (zpowers a).map (MulAut.conj g).toMonoidHom = zpowers a :=
      eq_of_le_of_card_ge le
        (Nat.card_congr ((zpowers a).equivMapOfInjective _ (MulAut.conj g).injective).toEquiv).le
    rw [mem_normalizer_iff]
    intro x
    constructor
    · intro hx
      rw [← eq]
      exact ⟨x, hx, rfl⟩
    · intro hx
      rw [← eq] at hx
      obtain ⟨y, hy, e⟩ := hx
      have : y = x := (MulAut.conj g).injective e
      exact this ▸ hy

end Cyclic

/-- The cycle `(1 2 3)`, on the points `0, 1, 2, 3`. -/
def c3 : Perm (Fin 4) := swap 0 1 * swap 1 2

/-- `(1 2 3)`, `(1 2 4)`, `(1 3 4)`, `(2 3 4)`. -/
def gens : Fin 4 → Perm (Fin 4) :=
  ![c3, swap 0 1 * swap 1 3, swap 0 2 * swap 2 3, swap 1 2 * swap 2 3]

lemma gens_cube (i : Fin 4) : gens i ^ 3 = 1 := by revert i; decide

/-- `x.grp.actions.subgroups-and-subsets.01.solution`. -/
theorem conjugates_in_S4 (H : Subgroup (Perm (Fin 4))) (hH : H = zpowers c3) :
    -- the eight 3-cycles, all conjugate
    Nat.card {a : Perm (Fin 4) // orderOf a = 3} = 8 ∧
    (∀ a b : Perm (Fin 4), orderOf a = 3 → orderOf b = 3 → IsConj a b) ∧
    -- the conjugates
    {K : Subgroup (Perm (Fin 4)) | ∃ g : Perm (Fin 4), K = H.map (MulAut.conj g).toMonoidHom} =
      Set.range (fun i => zpowers (gens i)) ∧
    Function.Injective (fun i => zpowers (gens i)) ∧
    Nat.card {K : Subgroup (Perm (Fin 4)) |
      ∃ g : Perm (Fin 4), K = H.map (MulAut.conj g).toMonoidHom} = 4 ∧
    -- the normaliser
    Nat.card (normalizer (H : Set (Perm (Fin 4)))) = 6 ∧
    (normalizer (H : Set (Perm (Fin 4))) : Set (Perm (Fin 4))) =
      {1, c3, c3⁻¹, swap 0 1, swap 0 2, swap 1 2} ∧
    (∀ g : Perm (Fin 4), g ∈ normalizer (H : Set (Perm (Fin 4))) ↔ g 3 = 3) ∧
    H.index = 8 ∧ 4 ∣ H.index := by
  subst hH
  have mz : ∀ (i : Fin 4) (x : Perm (Fin 4)),
      x ∈ zpowers (gens i) ↔ ∃ j : Fin 3, x = gens i ^ (j : ℕ) :=
    fun i => mem_zpowers_range (by omega) (gens_cube i)
  have eqz : ∀ a b : Perm (Fin 4), a ∈ zpowers b → b ∈ zpowers a → zpowers a = zpowers b :=
    fun a b h1 h2 => le_antisymm (zpowers_le.mpr h1) (zpowers_le.mpr h2)
  have conj : ∀ g : Perm (Fin 4), ∃ i : Fin 4,
      (∃ j : Fin 3, g * c3 * g⁻¹ = gens i ^ (j : ℕ)) ∧
      (∃ j : Fin 3, gens i = (g * c3 * g⁻¹) ^ (j : ℕ)) := by decide +kernel
  have onto : ∀ i : Fin 4, ∃ g : Perm (Fin 4), g * c3 * g⁻¹ = gens i := by decide +kernel
  have cube : ∀ g : Perm (Fin 4), (g * c3 * g⁻¹) ^ 3 = 1 := by decide +kernel
  have set_eq : {K : Subgroup (Perm (Fin 4)) |
      ∃ g : Perm (Fin 4), K = (zpowers c3).map (MulAut.conj g).toMonoidHom} =
      Set.range (fun i => zpowers (gens i)) := by
    ext K
    constructor
    · rintro ⟨g, rfl⟩
      obtain ⟨i, h1, h2⟩ := conj g
      refine ⟨i, ?_⟩
      rw [map_conj_zpowers]
      exact (eqz _ _ ((mz i _).mpr h1) ((mem_zpowers_range (by omega) (cube g) _).mpr h2)).symm
    · rintro ⟨i, rfl⟩
      obtain ⟨g, hg⟩ := onto i
      exact ⟨g, by rw [map_conj_zpowers, hg]⟩
  have inj : Function.Injective (fun i => zpowers (gens i)) := by
    intro i k h
    have h' : gens i ∈ zpowers (gens k) := by
      change zpowers (gens i) = zpowers (gens k) at h
      rw [← h]; exact mem_zpowers _
    rw [mz] at h'
    clear h
    revert h'
    revert i k
    decide +kernel
  have mn : ∀ g : Perm (Fin 4), g ∈ normalizer (zpowers c3 : Set (Perm (Fin 4))) ↔
      ∃ j : Fin 3, g * c3 * g⁻¹ = c3 ^ (j : ℕ) := fun g => by
    rw [mem_normalizer_zpowers]
    exact mz 0 _
  have fix : ∀ g : Perm (Fin 4), (∃ j : Fin 3, g * c3 * g⁻¹ = c3 ^ (j : ℕ)) ↔ g 3 = 3 := by
    decide +kernel
  have list : ∀ g : Perm (Fin 4), g 3 = 3 ↔
      g = 1 ∨ g = c3 ∨ g = c3⁻¹ ∨ g = swap 0 1 ∨ g = swap 0 2 ∨ g = swap 1 2 := by
    decide +kernel
  have nset : (normalizer (zpowers c3 : Set (Perm (Fin 4))) : Set (Perm (Fin 4))) =
      {1, c3, c3⁻¹, swap 0 1, swap 0 2, swap 1 2} := by
    ext g
    rw [SetLike.mem_coe, mn, fix, list]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  have ncard : Nat.card (normalizer (zpowers c3 : Set (Perm (Fin 4)))) = 6 := by
    have e : Nat.card (normalizer (zpowers c3 : Set (Perm (Fin 4)))) =
        Nat.card {g : Perm (Fin 4) // g 3 = 3} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun g => (mn g).trans (fix g))
    rw [e, Nat.card_eq_fintype_card]
    decide +kernel
  have index : (zpowers c3).index = 8 := by
    have h := card_mul_index (zpowers c3)
    have o : orderOf c3 = 3 := by
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact orderOf_eq_prime (gens_cube 0) (by decide)
    have c : Nat.card (Perm (Fin 4)) = 24 := by
      rw [Nat.card_eq_fintype_card]; rfl
    rw [Nat.card_zpowers, o, c] at h
    omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have ord : ∀ a : Perm (Fin 4), orderOf a = 3 ↔ a ^ 3 = 1 ∧ a ≠ 1 :=
    fun a => orderOf_eq_prime_iff
  have c8 : Nat.card {a : Perm (Fin 4) // orderOf a = 3} = 8 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight ord), Nat.card_eq_fintype_card]
    decide +kernel
  have cj : ∀ a : Perm (Fin 4), a ^ 3 = 1 → a ≠ 1 → ∃ g : Perm (Fin 4), g * c3 * g⁻¹ = a := by
    decide +kernel
  have allc : ∀ a b : Perm (Fin 4), orderOf a = 3 → orderOf b = 3 → IsConj a b := by
    intro a b ha hb
    have h3 : ∀ x : Perm (Fin 4), orderOf x = 3 → IsConj c3 x := fun x hx => by
      obtain ⟨g, hg⟩ := cj x ((ord x).mp hx).1 ((ord x).mp hx).2
      exact isConj_iff.mpr ⟨g, hg⟩
    exact (h3 a ha).symm.trans (h3 b hb)
  refine ⟨c8, allc, set_eq, inj, ?_, ncard, nset, fun g => (mn g).trans (fix g), index, by rw [index]; decide⟩
  rw [set_eq, Nat.card_range_of_injective inj, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The cycle `(1 2 3 4 5)`, on the points `0, ..., 4`. -/
def c5 : Perm (Fin 5) := swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4

/-- `(2 3 5 4)`. -/
def s4 : Perm (Fin 5) := swap 1 2 * swap 2 4 * swap 4 3

/-- One generator for each subgroup of order `5`. -/
def five : Fin 6 → Perm (Fin 5) :=
  ![c5,
    swap 0 1 * swap 1 2 * swap 2 4 * swap 4 3,
    swap 0 1 * swap 1 3 * swap 3 2 * swap 2 4,
    swap 0 1 * swap 1 3 * swap 3 4 * swap 4 2,
    swap 0 1 * swap 1 4 * swap 4 2 * swap 2 3,
    swap 0 1 * swap 1 4 * swap 4 3 * swap 3 2]

lemma five_pow (i : Fin 6) : five i ^ 5 = 1 := by revert i; decide +kernel

lemma c5_pow : c5 ^ 5 = 1 := five_pow 0

lemma cover : ∀ a : Perm (Fin 5), a ^ 5 = 1 → a ≠ 1 → ∃ i : Fin 6,
    (∃ j : Fin 5, a = five i ^ (j : ℕ)) ∧ (∃ j : Fin 5, five i = a ^ (j : ℕ)) := by
  decide +kernel

lemma five_distinct : ∀ i k : Fin 6, (∃ j : Fin 5, five i = five k ^ (j : ℕ)) → i = k := by
  decide +kernel

lemma five_conj : ∀ i : Fin 6, ∃ g : Perm (Fin 5), sign g = 1 ∧
    (∃ j : Fin 5, g * c5 * g⁻¹ = five i ^ (j : ℕ)) ∧
    (∃ j : Fin 5, five i = (g * c5 * g⁻¹) ^ (j : ℕ)) := by
  decide +kernel

lemma conj_pow5 (g : Perm (Fin 5)) : (g * c5 * g⁻¹) ^ 5 = 1 := by
  rw [conj_pow, c5_pow, mul_one, mul_inv_cancel]

lemma conj_ne (g : Perm (Fin 5)) : g * c5 * g⁻¹ ≠ 1 := by
  rw [Ne, conj_eq_one_iff]
  decide

lemma zp_eq (a : Perm (Fin 5)) (ha : a ^ 5 = 1) (h1 : a ≠ 1) : ∃ i : Fin 6,
    zpowers a = zpowers (five i) := by
  obtain ⟨i, h, k⟩ := cover a ha h1
  exact ⟨i, le_antisymm (zpowers_le.mpr ((mem_zpowers_range (by omega) (five_pow i) _).mpr h))
    (zpowers_le.mpr ((mem_zpowers_range (by omega) ha _).mpr k))⟩

lemma conj_eq (i : Fin 6) : ∃ g : Perm (Fin 5), sign g = 1 ∧
    (zpowers c5).map (MulAut.conj g).toMonoidHom = zpowers (five i) := by
  obtain ⟨g, hg, h, k⟩ := five_conj i
  refine ⟨g, hg, ?_⟩
  rw [map_conj_zpowers]
  exact le_antisymm (zpowers_le.mpr ((mem_zpowers_range (by omega) (five_pow i) _).mpr h))
    (zpowers_le.mpr ((mem_zpowers_range (by omega) (conj_pow5 g) _).mpr k))

lemma mem_N (g : Perm (Fin 5)) : g ∈ normalizer (zpowers c5 : Set (Perm (Fin 5))) ↔
    ∃ j : Fin 5, g * c5 * g⁻¹ = c5 ^ (j : ℕ) := by
  rw [mem_normalizer_zpowers]
  exact mem_zpowers_range (by omega) c5_pow _

/-- `x.grp.actions.subgroups-and-subsets.04.solution`. -/
theorem sylow5_normalisers (P : Subgroup (Perm (Fin 5))) (hP : P = zpowers c5) :
    -- the 24 elements of order 5 are 5-cycles
    Nat.card {a : Perm (Fin 5) // orderOf a = 5} = 24 ∧
    (∀ a : Perm (Fin 5), orderOf a = 5 → a.IsCycle ∧ a.supportFinset.card = 5) ∧
    -- (a) six subgroups of order 5, all conjugate to P
    Nat.card {K : Subgroup (Perm (Fin 5)) // Nat.card K = 5} = 6 ∧
    (∀ K : Subgroup (Perm (Fin 5)), Nat.card K = 5 →
      ∃ g : Perm (Fin 5), K = P.map (MulAut.conj g).toMonoidHom) ∧
    Nat.card (normalizer (P : Set (Perm (Fin 5)))) = 20 ∧
    s4 * c5 * s4⁻¹ = c5 ^ 2 ∧
    sign s4 = -1 ∧
    (∀ x : Fin 5, ∃ g ∈ P, g 0 = x) ∧
    closure {c5, s4} = normalizer (P : Set (Perm (Fin 5))) ∧
    Nat.card {g : Perm (Fin 5) // g ∈ normalizer (P : Set (Perm (Fin 5))) ∧ g 0 = 0} = 4 ∧
    (∀ g : Perm (Fin 5), g ∈ normalizer (P : Set (Perm (Fin 5))) → g 0 = 0 → g ∈ zpowers s4) ∧
    -- (b)
    (normalizer (P.subgroupOf (alternatingGroup (Fin 5)) : Set (alternatingGroup (Fin 5)))).map
        (alternatingGroup (Fin 5)).subtype =
      normalizer (P : Set (Perm (Fin 5))) ⊓ alternatingGroup (Fin 5) ∧
    Nat.card (normalizer (P.subgroupOf (alternatingGroup (Fin 5)) :
      Set (alternatingGroup (Fin 5)))) = 10 ∧
    s4 ^ 2 = swap 1 4 * swap 2 3 ∧
    closure {c5, s4 ^ 2} =
      normalizer (P : Set (Perm (Fin 5))) ⊓ alternatingGroup (Fin 5) ∧
    Nat.card {K : Subgroup (Perm (Fin 5)) | ∃ g ∈ alternatingGroup (Fin 5),
      K = P.map (MulAut.conj g).toMonoidHom} = 6 ∧
    {K : Subgroup (Perm (Fin 5)) | ∃ g ∈ alternatingGroup (Fin 5),
      K = P.map (MulAut.conj g).toMonoidHom} = {K : Subgroup (Perm (Fin 5)) | Nat.card K = 5} := by
  subst hP
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have ord : ∀ a : Perm (Fin 5), orderOf a = 5 ↔ a ^ 5 = 1 ∧ a ≠ 1 :=
    fun a => orderOf_eq_prime_iff
  have c24 : Nat.card {a : Perm (Fin 5) // orderOf a = 5} = 24 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight ord), Nat.card_eq_fintype_card]
    decide +kernel
  have cyc : ∀ a : Perm (Fin 5), a ^ 5 = 1 → a ≠ 1 → a.supportFinset.card = 5 := by decide +kernel
  have c5K : ∀ K : Subgroup (Perm (Fin 5)), Nat.card K = 5 → ∃ i, K = zpowers (five i) := by
    intro K hK
    have : IsCyclic K := isCyclic_of_prime_card hK
    obtain ⟨⟨a, ha⟩, gen⟩ := IsCyclic.exists_generator (α := K)
    have oa : orderOf a = 5 := by
      have := orderOf_eq_card_of_forall_mem_zpowers gen
      rw [Subgroup.orderOf_mk, hK] at this
      exact this
    have eq : K = zpowers a := by
      symm
      apply eq_of_le_of_card_ge (zpowers_le.mpr ha)
      rw [Nat.card_zpowers, oa, hK]
    obtain ⟨i, hi⟩ := zp_eq a ((ord a).mp oa).1 ((ord a).mp oa).2
    exact ⟨i, eq.trans hi⟩
  have five_ne : ∀ i : Fin 6, five i ≠ 1 := by decide +kernel
  have card5 : ∀ i, Nat.card (zpowers (five i)) = 5 := fun i => by
    rw [Nat.card_zpowers]; exact (ord _).mpr ⟨five_pow i, five_ne i⟩
  have inj : Function.Injective (fun i => zpowers (five i)) := by
    intro i k h
    change zpowers (five i) = zpowers (five k) at h
    have : five i ∈ zpowers (five k) := h ▸ mem_zpowers _
    exact five_distinct i k ((mem_zpowers_range (by omega) (five_pow k) _).mp this)
  have setK : {K : Subgroup (Perm (Fin 5)) | Nat.card K = 5} =
      Set.range (fun i => zpowers (five i)) := by
    ext K
    constructor
    · intro h
      obtain ⟨i, hi⟩ := c5K K h
      exact ⟨i, hi.symm⟩
    · rintro ⟨i, rfl⟩
      exact card5 i
  have six : Nat.card {K : Subgroup (Perm (Fin 5)) | Nat.card K = 5} = 6 := by
    rw [setK, Nat.card_range_of_injective inj, Nat.card_eq_fintype_card, Fintype.card_fin]
  have setA : {K : Subgroup (Perm (Fin 5)) | ∃ g ∈ alternatingGroup (Fin 5),
      K = (zpowers c5).map (MulAut.conj g).toMonoidHom} = {K : Subgroup (Perm (Fin 5)) | Nat.card K = 5} := by
    ext K
    constructor
    · rintro ⟨g, _, rfl⟩
      change Nat.card ((zpowers c5).map (MulAut.conj g).toMonoidHom) = 5
      rw [map_conj_zpowers, Nat.card_zpowers]
      exact (ord _).mpr ⟨conj_pow5 g, conj_ne g⟩
    · intro h
      obtain ⟨i, rfl⟩ := c5K K h
      obtain ⟨g, hg, e⟩ := conj_eq i
      exact ⟨g, mem_alternatingGroup.mpr hg, e.symm⟩
  have n20 : Nat.card (normalizer (zpowers c5 : Set (Perm (Fin 5)))) = 20 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight mem_N), Nat.card_eq_fintype_card]
    decide +kernel
  have genS : ∀ g : Perm (Fin 5), (∃ j : Fin 5, g * c5 * g⁻¹ = c5 ^ (j : ℕ)) →
      ∃ i : Fin 5, ∃ j : Fin 4, g = c5 ^ (i : ℕ) * s4 ^ (j : ℕ) := by decide +kernel
  have genA : ∀ g : Perm (Fin 5), (∃ j : Fin 5, g * c5 * g⁻¹ = c5 ^ (j : ℕ)) → sign g = 1 →
      ∃ i : Fin 5, ∃ j : Fin 2, g = c5 ^ (i : ℕ) * (s4 ^ 2) ^ (j : ℕ) := by decide +kernel
  have rel : s4 * c5 * s4⁻¹ = c5 ^ 2 := by decide +kernel
  have c5N : c5 ∈ normalizer (zpowers c5 : Set (Perm (Fin 5))) := le_normalizer (mem_zpowers _)
  have s4N : s4 ∈ normalizer (zpowers c5 : Set (Perm (Fin 5))) := (mem_N _).mpr ⟨2, rel⟩
  have cl : closure {c5, s4} = normalizer (zpowers c5 : Set (Perm (Fin 5))) := by
    apply le_antisymm
    · rw [closure_le]
      rintro x (rfl | rfl)
      exacts [c5N, s4N]
    · intro g hg
      obtain ⟨i, j, rfl⟩ := genS g ((mem_N g).mp hg)
      exact mul_mem (pow_mem (subset_closure (Set.mem_insert _ _)) _)
        (pow_mem (subset_closure (Set.mem_insert_of_mem _ rfl)) _)
  have clA : closure {c5, s4 ^ 2} =
      normalizer (zpowers c5 : Set (Perm (Fin 5))) ⊓ alternatingGroup (Fin 5) := by
    apply le_antisymm
    · rw [closure_le]
      rintro x (rfl | rfl)
      · exact ⟨c5N, mem_alternatingGroup.mpr (by decide)⟩
      · exact ⟨pow_mem s4N 2, mem_alternatingGroup.mpr (by decide)⟩
    · rintro g ⟨hg, ha⟩
      obtain ⟨i, j, e⟩ := genA g ((mem_N g).mp hg) (mem_alternatingGroup.mp ha)
      rw [e]
      exact mul_mem (pow_mem (subset_closure (Set.mem_insert _ _)) _)
        (pow_mem (subset_closure (Set.mem_insert_of_mem _ rfl)) _)
  have le : zpowers c5 ≤ alternatingGroup (Fin 5) :=
    zpowers_le.mpr (mem_alternatingGroup.mpr (by decide))
  have mapN := normaliser_inclusion.2.2 (Perm (Fin 5)) (zpowers c5) (alternatingGroup (Fin 5)) le
  have n10 : Nat.card (normalizer ((zpowers c5).subgroupOf (alternatingGroup (Fin 5)) :
      Set (alternatingGroup (Fin 5)))) = 10 := by
    rw [Nat.card_congr ((normalizer ((zpowers c5).subgroupOf (alternatingGroup (Fin 5)) :
      Set (alternatingGroup (Fin 5)))).equivMapOfInjective _
        (alternatingGroup (Fin 5)).subtype_injective).toEquiv, mapN]
    have e : ∀ g : Perm (Fin 5), g ∈ normalizer (zpowers c5 : Set (Perm (Fin 5))) ⊓
        alternatingGroup (Fin 5) ↔
        (∃ j : Fin 5, g * c5 * g⁻¹ = c5 ^ (j : ℕ)) ∧ sign g = 1 := fun g => by
      rw [mem_inf, mem_N, mem_alternatingGroup]
    rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card]
    decide +kernel
  have st : Nat.card {g : Perm (Fin 5) //
      g ∈ normalizer (zpowers c5 : Set (Perm (Fin 5))) ∧ g 0 = 0} = 4 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight (fun g => and_congr_left' (mem_N g))),
      Nat.card_eq_fintype_card]
    decide +kernel
  have stp : ∀ g : Perm (Fin 5), (∃ j : Fin 5, g * c5 * g⁻¹ = c5 ^ (j : ℕ)) → g 0 = 0 →
      ∃ j : Fin 4, g = s4 ^ (j : ℕ) := by decide +kernel
  have trans : ∀ x : Fin 5, ∃ g ∈ zpowers c5, g 0 = x := by
    intro x
    have h : ∀ x : Fin 5, ∃ i : Fin 5, (c5 ^ (i : ℕ)) 0 = x := by decide +kernel
    obtain ⟨i, hi⟩ := h x
    exact ⟨_, pow_mem (mem_zpowers _) _, hi⟩
  refine ⟨c24, fun a ha => ?_, six, fun K hK => ?_, n20, rel, by decide +kernel, trans, cl, st, fun g hg h0 => ?_, mapN, n10,
    by decide +kernel, clA, by rw [setA]; exact six, setA⟩
  · have h := (ord a).mp ha
    have s := cyc a h.1 h.2
    refine ⟨?_, s⟩
    apply Equiv.Perm.isCycle_of_prime_order (by rw [ha]; norm_num)
    rw [s, ha]; norm_num
  · have : K ∈ {K : Subgroup (Perm (Fin 5)) | Nat.card K = 5} := hK
    rw [← setA] at this
    obtain ⟨g, _, e⟩ := this
    exact ⟨g, e⟩
  · obtain ⟨j, e⟩ := stp g ((mem_N g).mp hg) h0
    rw [e]
    exact pow_mem (mem_zpowers _) _

end Arche.Lessons.Sol.L3.B14
