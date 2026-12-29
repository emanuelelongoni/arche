import Mathlib

/-!
Certificates for solutions and witnesses, lane 1, batch 51.
-/

set_option maxRecDepth 20000

namespace Arche.Lessons.Sol.L1.B51

open Equiv Subgroup
open scoped Pointwise

/-! ## Product of fibres -/

/-- grp.cosets.false-product-formula-for-subsets.witness -/
theorem productFormulaSubsets :
    (let a : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1;
     let S : Finset (Multiplicative (ZMod 3)) := {1, a};
     Nat.card (Multiplicative (ZMod 3)) = 3 ∧ orderOf a = 3 ∧
     S * S = {1, a, a ^ 2} ∧ (S * S).card = 3 ∧ (S ∩ S).card = 2 ∧
     (S * S).card * (S ∩ S).card = 6 ∧ S.card * S.card = 4 ∧
     ((S ×ˢ S).filter (fun p => p.1 * p.2 = 1)).card = 1 ∧
     ((S ×ˢ S).filter (fun p => p.1 * p.2 = a)).card = 2 ∧
     ((S ×ˢ S).filter (fun p => p.1 * p.2 = a ^ 2)).card = 1) ∧
    ¬ ∀ (G : Type) [Group G] [DecidableEq G] (S T : Finset G),
      (S * T).card * (S ∩ T).card = S.card * T.card := by
  refine ⟨?_, ?_⟩
  · intro a S
    refine ⟨by simp, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide⟩
    exact orderOf_eq_prime (by decide) (by decide)
  · intro h
    have := h (Multiplicative (ZMod 3)) {1, Multiplicative.ofAdd 1} {1, Multiplicative.ofAdd 1}
    revert this; decide

/-! ## Coprime indices -/

/-- grp.cosets.false-converse-of-coprime-indices.witness -/
theorem converseCoprimeIndices :
    (let a : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (1, 0);
     let b : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (0, 1);
     let H := zpowers a;
     let K := zpowers b;
     (H : Set (Multiplicative (ZMod 2 × ZMod 2))) = {1, a} ∧
     (K : Set (Multiplicative (ZMod 2 × ZMod 2))) = {1, b} ∧
     (H : Set (Multiplicative (ZMod 2 × ZMod 2))) * (K : Set _) = Set.univ ∧
     H.index = 2 ∧ K.index = 2 ∧ H ⊓ K = ⊥ ∧
     Nat.card H * Nat.card K = Nat.card (Multiplicative (ZMod 2 × ZMod 2)) ∧
     ¬ Nat.Coprime H.index K.index) ∧
    (∀ m n : ℤ, AddSubgroup.zmultiples m ⊔ AddSubgroup.zmultiples n
        = AddSubgroup.zmultiples (Int.gcd m n : ℤ)) := by
  refine ⟨?_, ?_⟩
  swap
  · intro m n
    apply le_antisymm
    · apply sup_le <;> rw [AddSubgroup.zmultiples_le, Int.mem_zmultiples_iff]
      exacts [Int.gcd_dvd_left _ _, Int.gcd_dvd_right _ _]
    · rw [AddSubgroup.zmultiples_le, AddSubgroup.mem_sup]
      refine ⟨_, ⟨Int.gcdA m n, rfl⟩, _, ⟨Int.gcdB m n, rfl⟩, ?_⟩
      rw [Int.gcd_eq_gcd_ab]; simp [mul_comm]
  intro a b H K
  have key : ∀ x : Multiplicative (ZMod 2 × ZMod 2), orderOf x = 2 →
      (zpowers x : Set (Multiplicative (ZMod 2 × ZMod 2))) = {1, x} := by
    intro x hx
    ext y
    rw [SetLike.mem_coe, mem_zpowers_iff_mem_range_orderOf, hx]
    simp [Finset.range_add_one, or_comm, eq_comm]
  have oa : orderOf a = 2 := orderOf_eq_prime (by decide) (by decide)
  have ob : orderOf b = 2 := orderOf_eq_prime (by decide) (by decide)
  have hH := key a oa
  have hK := key b ob
  have cH : Nat.card H = 2 := by rw [Nat.card_zpowers, oa]
  have cK : Nat.card K = 2 := by rw [Nat.card_zpowers, ob]
  have cG : Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by simp
  have iH : H.index = 2 := by
    have := H.card_mul_index; rw [cH, cG] at this; omega
  have iK : K.index = 2 := by
    have := K.card_mul_index; rw [cK, cG] at this; omega
  refine ⟨hH, hK, ?_, iH, iK, ?_, by rw [cH, cK, cG], by rw [iH, iK]; decide⟩
  · rw [hH, hK]
    ext y
    simp only [Set.mem_univ, iff_true, Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff]
    have : ∀ y : Multiplicative (ZMod 2 × ZMod 2), ∃ u, (u = 1 ∨ u = a) ∧ ∃ v, (v = 1 ∨ v = b)
        ∧ u * v = y := by decide
    exact this y
  · rw [eq_bot_iff]
    intro y hy
    obtain ⟨h1, h2⟩ := mem_inf.1 hy
    rw [← SetLike.mem_coe, hH] at h1
    rw [← SetLike.mem_coe, hK] at h2
    rw [mem_bot]
    have : ∀ y : Multiplicative (ZMod 2 × ZMod 2), (y = 1 ∨ y = a) → (y = 1 ∨ y = b) → y = 1 := by
      decide
    exact this y h1 h2

/-! ## Transversals -/

theorem common_transversal {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    ∃ T : Set G, IsComplement T (H : Set G) ∧ IsComplement (H : Set G) T := by
  classical
  have := Fintype.ofFinite G
  let L := G ⧸ H
  let R := Quotient (QuotientGroup.rightRel H)
  let l : G → L := fun g => QuotientGroup.mk g
  let r : G → R := fun g => Quotient.mk _ g
  have hl : Function.Surjective l := Quotient.mk_surjective
  have hr : Function.Surjective r := Quotient.mk_surjective
  have : Fintype L := Fintype.ofFinite _
  have : Fintype R := Fintype.ofFinite _
  have fl : ∀ q : L, (Finset.univ.filter fun g => l g = q).card = Nat.card H := by
    intro q
    obtain ⟨x, rfl⟩ := hl q
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr ⟨fun g => ⟨x⁻¹ * g.1, ?_⟩, fun h => ⟨x * h.1, ?_⟩, ?_, ?_⟩
    · exact QuotientGroup.eq.1 g.2.symm
    · exact (QuotientGroup.eq.2 (by simp)).symm
    · intro g; ext; simp
    · intro h; ext; simp
  have fr : ∀ q : R, (Finset.univ.filter fun g => r g = q).card = Nat.card H := by
    intro q
    obtain ⟨x, rfl⟩ := hr q
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    have e : ∀ g, r g = r x ↔ g * x⁻¹ ∈ H := by
      intro g
      rw [eq_comm]
      exact Quotient.eq.trans QuotientGroup.rightRel_apply
    refine Nat.card_congr ⟨fun g => ⟨g.1 * x⁻¹, (e _).1 g.2⟩,
      fun h => ⟨h.1 * x, (e _).2 (by simp)⟩, ?_, ?_⟩
    · intro g; ext; simp
    · intro h; ext; simp
  let t : L → Finset R := fun q => (Finset.univ.filter fun g => l g = q).image r
  have hall : ∀ s : Finset L, s.card ≤ (s.biUnion t).card := by
    intro s
    have h1 : (Finset.univ.filter fun g => l g ∈ s).card = s.card * Nat.card H := by
      rw [Finset.card_eq_sum_card_fiberwise (f := l) (t := s) (by intro g hg; simpa using hg)]
      rw [Finset.sum_congr rfl (g := fun _ => Nat.card H), Finset.sum_const, smul_eq_mul]
      intro q hq
      rw [← fl q, Finset.filter_filter]
      congr 1; ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      rintro rfl; exact hq
    have h2 : (Finset.univ.filter fun g => r g ∈ s.biUnion t).card
        = (s.biUnion t).card * Nat.card H := by
      rw [Finset.card_eq_sum_card_fiberwise (f := r) (t := s.biUnion t)
        (by intro g hg; simpa using hg)]
      rw [Finset.sum_congr rfl (g := fun _ => Nat.card H), Finset.sum_const, smul_eq_mul]
      intro q hq
      rw [← fr q, Finset.filter_filter]
      congr 1; ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      rintro rfl; exact hq
    have h3 : (Finset.univ.filter fun g => l g ∈ s)
        ⊆ (Finset.univ.filter fun g => r g ∈ s.biUnion t) := by
      intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      exact Finset.mem_biUnion.2 ⟨l g, hg, Finset.mem_image.2 ⟨g, by simp, rfl⟩⟩
    have := Finset.card_le_card h3
    rw [h1, h2] at this
    exact Nat.le_of_mul_le_mul_right this Nat.card_pos
  obtain ⟨f, finj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  have hc : Fintype.card L = Fintype.card R := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel H).symm
  have fbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨finj, hc⟩
  have ex : ∀ q : L, ∃ g, l g = q ∧ r g = f q := by
    intro q
    obtain ⟨g, hg, e⟩ := Finset.mem_image.1 (hf q)
    exact ⟨g, (Finset.mem_filter.1 hg).2, e⟩
  choose c cl cr using ex
  refine ⟨Set.range c, ?_, ?_⟩
  · rw [isComplement_iff_existsUnique_inv_mul_mem]
    intro g
    refine ⟨⟨c (l g), _, rfl⟩, ?_, ?_⟩
    · exact QuotientGroup.eq.1 (cl (l g))
    · rintro ⟨_, q, rfl⟩ h
      have : l (c q) = l g := QuotientGroup.eq.2 h
      rw [cl] at this
      subst this
      rfl
  · rw [isComplement_iff_existsUnique_mul_inv_mem]
    intro g
    obtain ⟨q, hq⟩ := fbij.2 (r g)
    have rel : ∀ x y : G, r x = r y ↔ y * x⁻¹ ∈ H := fun x y =>
      Quotient.eq.trans QuotientGroup.rightRel_apply
    refine ⟨⟨c q, q, rfl⟩, ?_, ?_⟩
    · exact (rel _ _).1 (by rw [cr, hq])
    · rintro ⟨_, q', rfl⟩ h
      have : r (c q') = r g := (rel _ _).2 h
      rw [cr, ← hq] at this
      have := finj this
      subst this
      rfl

theorem transversal_inv {G : Type*} [Group G] (K : Subgroup G) (U : Set G)
    (h : IsComplement U (K : Set G)) : IsComplement (K : Set G) U⁻¹ := by
  rw [isComplement_iff_existsUnique_mul_inv_mem]
  rw [isComplement_iff_existsUnique_inv_mul_mem] at h
  intro g
  obtain ⟨⟨x, hx⟩, h1, h2⟩ := h g⁻¹
  refine ⟨⟨x⁻¹, by simpa using hx⟩, ?_, ?_⟩
  · simpa using K.inv_mem h1
  · rintro ⟨y, hy⟩ h3
    have := h2 ⟨y⁻¹, hy⟩ (by simpa using K.inv_mem h3)
    have e : y⁻¹ = x := congrArg Subtype.val this
    apply Subtype.ext
    show y = x⁻¹
    rw [← e, inv_inv]

/-- grp.cosets.false-left-transversal-is-right-transversal.witness -/
theorem leftTransversalNotRight :
    (let s : Perm (Fin 3) := swap 0 1;
     let t : Perm (Fin 3) := swap 0 2;
     let u : Perm (Fin 3) := swap 1 2;
     let c : Perm (Fin 3) := swap 0 2 * swap 0 1;
     let d : Perm (Fin 3) := swap 0 1 * swap 0 2;
     let H := zpowers s;
     let T : Set (Perm (Fin 3)) := {1, t, d};
     (H : Set (Perm (Fin 3))) = {1, s} ∧
     t • (H : Set (Perm (Fin 3))) = {t, c} ∧ u • (H : Set (Perm (Fin 3))) = {u, d} ∧
     IsComplement T (H : Set (Perm (Fin 3))) ∧
     MulOpposite.op t • (H : Set (Perm (Fin 3))) = {t, d} ∧
     MulOpposite.op u • (H : Set (Perm (Fin 3))) = {u, c} ∧
     (∀ x ∈ T, x ∉ ({u, c} : Set (Perm (Fin 3)))) ∧
     ¬ IsComplement (H : Set (Perm (Fin 3))) T ∧
     T⁻¹ = {1, t, c} ∧ IsComplement (H : Set (Perm (Fin 3))) T⁻¹ ∧
     (∃ U : Set (Perm (Fin 3)), IsComplement U (H : Set (Perm (Fin 3)))
        ∧ IsComplement (H : Set (Perm (Fin 3))) U)) ∧
    (∀ (G : Type*) [Group G] (K : Subgroup G) (U : Set G), IsComplement U (K : Set G) →
        IsComplement (K : Set G) U⁻¹) ∧
    (∀ (G : Type*) [Group G] [Finite G] (K : Subgroup G),
        ∃ U : Set G, IsComplement U (K : Set G) ∧ IsComplement (K : Set G) U) := by
  refine ⟨?_, fun G _ K U h => transversal_inv K U h, fun G _ _ K => common_transversal K⟩
  intro s t u c d H T
  have hH : (H : Set (Perm (Fin 3))) = {1, s} := by
    ext y
    rw [SetLike.mem_coe, mem_zpowers_iff_mem_range_orderOf,
      show orderOf s = 2 from orderOf_eq_prime (by decide) (by decide)]
    simp [Finset.range_add_one, or_comm, eq_comm]
  have hT : IsComplement T (H : Set (Perm (Fin 3))) := by
    rw [isComplement_iff_existsUnique_inv_mul_mem]
    intro g
    have key : ∀ g : Perm (Fin 3), ∃ x : Perm (Fin 3), (x = 1 ∨ x = t ∨ x = d) ∧
        (x⁻¹ * g = 1 ∨ x⁻¹ * g = s) ∧ ∀ y : Perm (Fin 3), (y = 1 ∨ y = t ∨ y = d) →
        (y⁻¹ * g = 1 ∨ y⁻¹ * g = s) → y = x := by decide
    obtain ⟨x, hx, h1, h2⟩ := key g
    refine ⟨⟨x, hx⟩, ?_, ?_⟩
    · rw [hH]; exact h1
    · rintro ⟨y, hy⟩ h
      rw [hH] at h
      exact Subtype.ext (h2 y hy h)
  have left : ∀ x : Perm (Fin 3), x • (H : Set (Perm (Fin 3))) = {x, x * s} := by
    intro x; rw [hH, Set.smul_set_insert, Set.smul_set_singleton]; simp
  have right : ∀ x : Perm (Fin 3), MulOpposite.op x • (H : Set (Perm (Fin 3))) = {x, s * x} := by
    intro x; rw [hH, Set.smul_set_insert, Set.smul_set_singleton]; simp
  have miss : ∀ x ∈ T, x ∉ ({u, c} : Set (Perm (Fin 3))) := by
    intro x hx h
    have key : ∀ x : Perm (Fin 3), (x = 1 ∨ x = t ∨ x = d) → ¬ (x = u ∨ x = c) := by decide
    exact key x hx h
  have hinv : T⁻¹ = {1, t, c} := by
    ext x
    have key : ∀ x : Perm (Fin 3), (x⁻¹ = 1 ∨ x⁻¹ = t ∨ x⁻¹ = d) ↔ (x = 1 ∨ x = t ∨ x = c) := by
      decide
    exact key x
  refine ⟨hH, ?_, ?_, hT, ?_, ?_, miss, ?_, hinv, transversal_inv H T hT, common_transversal H⟩
  · rw [left, show t * s = c by decide]
  · rw [left, show u * s = d by decide]
  · rw [right, show s * t = d by decide]
  · rw [right, show s * u = c by decide]
  · intro h
    rw [isComplement_iff_existsUnique_mul_inv_mem] at h
    obtain ⟨⟨x, hx⟩, h1, -⟩ := h u
    rw [hH] at h1
    have key : ∀ x : Perm (Fin 3), (u * x⁻¹ = 1 ∨ u * x⁻¹ = s) → (x = u ∨ x = c) := by decide
    exact miss x hx (key x h1)

/-! ## Small groups -/

/-- In a group in which `a b ≠ b a` there are six different elements. -/
theorem six_le {G : Type*} [Group G] [Finite G] (a b : G) (h : a * b ≠ b * a) : 6 ≤ Nat.card G := by
  classical
  have := Fintype.ofFinite G
  have ha : a ≠ 1 := by rintro rfl; simp at h
  have hb : b ≠ 1 := by rintro rfl; simp at h
  have hab : a ≠ b := by rintro rfl; exact h rfl
  have habi : a * b ≠ 1 := fun e => h (by rw [e, mul_eq_one_comm.1 e])
  have hbai : b * a ≠ 1 := fun e => h (by rw [e, mul_eq_one_comm.1 e])
  have five : [1, a, b, a * b, b * a].Nodup := by
    simp [ha.symm, hb.symm, hab, habi.symm, hbai.symm, h, ha, hb]
  have six : ∃ x, x ∉ [1, a, b, a * b, b * a] := by
    by_cases h2 : a ^ 2 = 1
    · refine ⟨a * b * a, ?_⟩
      have haa : a * a = 1 := by rw [← sq]; exact h2
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro e
        apply hb
        have e1 := congrArg (fun z => a * z * a) e
        simp only [mul_one] at e1
        rw [haa] at e1
        have : a * (a * b * a) * a = (a * a) * b * (a * a) := by group
        rw [this, haa] at e1
        simpa using e1
      · intro e
        have : b * a = 1 := mul_left_cancel (a := a) (by rw [← mul_assoc, e, mul_one])
        exact hbai this
      · intro e
        apply h
        have e1 := congrArg (fun z => a * z) e
        simp only [← mul_assoc, haa, one_mul] at e1
        exact e1.symm
      · intro e
        exact ha (mul_left_cancel (a := a * b) (by rw [e, mul_one]))
      · intro e
        rw [mul_assoc] at e
        have : a * (b * a) = 1 * (b * a) := by rw [one_mul]; exact e
        exact ha (mul_right_cancel this)
    · refine ⟨a ^ 2, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨h2, ?_, ?_, ?_, ?_⟩
      · rw [sq]; intro e
        exact ha (mul_left_cancel (a := a) (by rw [e, mul_one]))
      · rintro rfl; exact h (by group)
      · rw [sq]; intro e; exact hab (mul_left_cancel e)
      · rw [sq]; intro e; exact hab (mul_right_cancel e)
  obtain ⟨x, hx⟩ := six
  have : (x :: [1, a, b, a * b, b * a]).Nodup := List.nodup_cons.2 ⟨hx, five⟩
  have := this.length_le_card
  rw [Nat.card_eq_fintype_card]
  simpa using this

theorem comm_of_card_lt_six {G : Type*} [Group G] [Finite G] (hc : Nat.card G < 6) (a b : G) :
    a * b = b * a := by
  by_contra h
  have := six_le a b h
  omega

theorem prod_is_subgroup_of_comm {G : Type*} [Group G] (hc : ∀ a b : G, a * b = b * a)
    (H K : Subgroup G) : ∃ L : Subgroup G, (L : Set G) = (H : Set G) * (K : Set G) := by
  let _ : CommGroup G := { ‹Group G› with mul_comm := hc }
  exact ⟨H ⊔ K, mul_normal H K⟩

/-- x.grp.foundations.subgroups.11.solution -/
theorem subgroupsProduct :
    (let s : Perm (Fin 3) := swap 0 1;
     let t : Perm (Fin 3) := swap 0 2;
     let H := zpowers s;
     let K := zpowers t;
     (H : Set (Perm (Fin 3))) = {1, s} ∧ (K : Set (Perm (Fin 3))) = {1, t} ∧
     (H : Set (Perm (Fin 3))) * (K : Set (Perm (Fin 3))) = {1, t, s, s * t} ∧
     t ∈ (H : Set (Perm (Fin 3))) * (K : Set (Perm (Fin 3))) ∧
     s ∈ (H : Set (Perm (Fin 3))) * (K : Set (Perm (Fin 3))) ∧
     t * s ∉ (H : Set (Perm (Fin 3))) * (K : Set (Perm (Fin 3))) ∧
     ¬ ∃ L : Subgroup (Perm (Fin 3)),
        (L : Set (Perm (Fin 3))) = (H : Set (Perm (Fin 3))) * (K : Set (Perm (Fin 3)))) ∧
    (∀ (G : Type*) [CommGroup G] (H K : Subgroup G),
        ∃ L : Subgroup G, (L : Set G) = (H : Set G) * (K : Set G)) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 6 →
        (∀ a b : G, a * b = b * a) ∧
        ∀ H K : Subgroup G, ∃ L : Subgroup G, (L : Set G) = (H : Set G) * (K : Set G)) ∧
    (∀ (G : Type*) [Group G] [Finite G] (H K : Subgroup G),
        (¬ ∃ L : Subgroup G, (L : Set G) = (H : Set G) * (K : Set G)) → 6 ≤ Nat.card G) ∧
    Nat.card (Perm (Fin 3)) = 6 := by
  refine ⟨?_, fun G _ H K => ⟨H ⊔ K, mul_normal H K⟩, fun G _ _ hc => ?_, fun G _ _ H K h => ?_,
    by simp [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl⟩
  · intro s t H K
    have key : ∀ x : Perm (Fin 3), orderOf x = 2 → (zpowers x : Set (Perm (Fin 3))) = {1, x} := by
      intro x hx
      ext y
      rw [SetLike.mem_coe, mem_zpowers_iff_mem_range_orderOf, hx]
      simp [Finset.range_add_one, or_comm, eq_comm]
    have hH : (H : Set (Perm (Fin 3))) = {1, s} := key s (orderOf_eq_prime (by decide) (by decide))
    have hK : (K : Set (Perm (Fin 3))) = {1, t} := key t (orderOf_eq_prime (by decide) (by decide))
    have hHK : (H : Set (Perm (Fin 3))) * (K : Set (Perm (Fin 3))) = {1, t, s, s * t} := by
      rw [hH, hK]
      ext y
      simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
        exists_eq_left, one_mul, mul_one, eq_comm (b := y)]
      tauto
    have ht : t ∈ (H : Set (Perm (Fin 3))) * (K : Set (Perm (Fin 3))) := by rw [hHK]; simp
    have hs : s ∈ (H : Set (Perm (Fin 3))) * (K : Set (Perm (Fin 3))) := by rw [hHK]; simp
    have hn : t * s ∉ (H : Set (Perm (Fin 3))) * (K : Set (Perm (Fin 3))) := by
      rw [hHK]
      have : ¬ (t * s = 1 ∨ t * s = t ∨ t * s = s ∨ t * s = s * t) := by decide
      exact this
    refine ⟨hH, hK, hHK, ht, hs, hn, ?_⟩
    rintro ⟨L, hL⟩
    rw [← hL] at ht hs hn
    exact hn (L.mul_mem ht hs)
  · exact ⟨comm_of_card_lt_six hc, prod_is_subgroup_of_comm (comm_of_card_lt_six hc)⟩
  · by_contra hc
    exact h (prod_is_subgroup_of_comm (comm_of_card_lt_six (by omega)) H K)

theorem half_inj {G : Type*} [Group G] (g : G) : Function.Injective (fun h : G => g * h⁻¹) :=
  fun _ _ e => inv_injective (mul_left_cancel e)

theorem half_cnt {G : Type*} [Group G] (H : Subgroup G) (g : G) :
    ((fun h => g * h⁻¹) '' (H : Set G)).ncard = Nat.card H := by
  rw [Set.ncard_image_of_injective _ (half_inj g), ← Nat.card_coe_set_eq]; rfl

theorem half_disj {G : Type*} [Group G] [Finite G] (H : Subgroup G) (g : G)
    (hd : Disjoint (H : Set G) ((fun h => g * h⁻¹) '' (H : Set G))) :
    Nat.card H + ((fun h => g * h⁻¹) '' (H : Set G)).ncard ≤ Nat.card G := by
  have := Set.ncard_union_eq hd
  have le := Set.ncard_le_card ((H : Set G) ∪ (fun h => g * h⁻¹) '' (H : Set G))
  rw [this, ← Nat.card_coe_set_eq (H : Set G)] at le
  exact le

theorem half_dv (n d : ℕ) (hn : 0 < n) (hd : d ∣ n) (h : n < 2 * d) : d = n := by
  obtain ⟨k, hk⟩ := hd
  have : k < 2 := by
    by_contra hk2
    have : d * 2 ≤ d * k := Nat.mul_le_mul_left d (by omega)
    omega
  interval_cases k <;> omega

/-- x.grp.foundations.subgroups.10.solution -/
theorem moreThanHalf :
    (∀ (G : Type*) [Group G] (H : Subgroup G) (g : G),
        Set.BijOn (fun h => g * h⁻¹) (H : Set G) ((fun h => g * h⁻¹) '' (H : Set G))) ∧
    (∀ (G : Type*) [Group G] [Finite G] (H : Subgroup G) (g : G),
        ((fun h => g * h⁻¹) '' (H : Set G)).ncard = Nat.card H ∧
        (Disjoint (H : Set G) ((fun h => g * h⁻¹) '' (H : Set G)) →
          Nat.card H + ((fun h => g * h⁻¹) '' (H : Set G)).ncard ≤ Nat.card G)) ∧
    (∀ (G : Type*) [Group G] [Finite G] (H : Subgroup G), Nat.card G < 2 * Nat.card H → H = ⊤) ∧
    (∀ (G : Type*) [Group G] [Finite G] (H : Subgroup G), Nat.card H ∣ Nat.card G ∧
        ∀ d, d ∣ Nat.card G → Nat.card G < 2 * d → d = Nat.card G) ∧
    (let c : Perm (Fin 3) := swap 0 2 * swap 0 1;
     (zpowers c : Set (Perm (Fin 3))) = {1, c, swap 0 1 * swap 0 2} ∧
       2 * Nat.card (zpowers c) = Nat.card (Perm (Fin 3)) ∧ zpowers c ≠ ⊤) := by
  refine ⟨fun G _ H g => (half_inj g).injOn.bijOn_image,
    fun G _ _ H g => ⟨half_cnt H g, half_disj H g⟩, fun G _ _ H h => ?_,
    fun G _ _ H => ⟨card_subgroup_dvd_card H, fun d => half_dv _ d Nat.card_pos⟩, ?_⟩
  · rw [eq_top_iff]
    intro g _
    have : ¬ Disjoint (H : Set G) ((fun h => g * h⁻¹) '' (H : Set G)) := by
      intro hd
      have := half_disj H g hd
      rw [half_cnt] at this
      omega
    obtain ⟨x, hx, y, hy, e⟩ := Set.not_disjoint_iff.1 this
    have : g = x * y := by rw [← e]; simp
    rw [this]; exact H.mul_mem hx hy
  · intro c
    have o : orderOf c = 3 := orderOf_eq_prime (by decide) (by decide)
    have c6 : Nat.card (Perm (Fin 3)) = 6 := by
      simp [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
    have c3 : Nat.card (zpowers c) = 3 := by rw [Nat.card_zpowers, o]
    refine ⟨?_, by rw [c3, c6], fun h => by rw [h, card_top, c6] at c3; omega⟩
    ext y
    rw [SetLike.mem_coe, mem_zpowers_iff_mem_range_orderOf, o]
    have e2 : c ^ 2 = swap 0 1 * swap 0 2 := by decide
    simp [Finset.range_add_one, e2]
    tauto

/-! ## Centralisers in GL₂ -/

section Cent
variable {F : Type*} [Field F]

theorem mem_cent (D A : GL (Fin 2) F) :
    A ∈ centralizer ({D} : Set (GL (Fin 2) F)) ↔
      (A : Matrix (Fin 2) (Fin 2) F) * (D : Matrix (Fin 2) (Fin 2) F)
        = (D : Matrix (Fin 2) (Fin 2) F) * (A : Matrix (Fin 2) (Fin 2) F) := by
  rw [mem_centralizer_singleton_iff]
  show A * D = D * A ↔ _
  rw [Units.ext_iff]
  rfl

theorem cent_diag (D : GL (Fin 2) F) (l m : F) (hlm : l ≠ m)
    (hD : (D : Matrix (Fin 2) (Fin 2) F) = !![l, 0; 0, m]) (A : GL (Fin 2) F) :
    A ∈ centralizer ({D} : Set (GL (Fin 2) F)) ↔ A.val 0 1 = 0 ∧ A.val 1 0 = 0 := by
  rw [mem_cent, hD]
  constructor
  · intro h
    have h1 := congrFun₂ h 0 1
    have h2 := congrFun₂ h 1 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h1 h2
    constructor
    · have : (m - l) * A.val 0 1 = 0 := by linear_combination h1
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hlm.symm)
    · have : (l - m) * A.val 1 0 = 0 := by linear_combination h2
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hlm)
  · rintro ⟨h1, h2⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, mul_comm]

theorem cent_shear (U : GL (Fin 2) F) (hU : (U : Matrix (Fin 2) (Fin 2) F) = !![1, 1; 0, 1])
    (A : GL (Fin 2) F) :
    A ∈ centralizer ({U} : Set (GL (Fin 2) F)) ↔ A.val 1 0 = 0 ∧ A.val 0 0 = A.val 1 1 := by
  rw [mem_cent, hU]
  constructor
  · intro h
    have h1 := congrFun₂ h 0 0
    have h2 := congrFun₂ h 0 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h1 h2
    exact ⟨h1, by linear_combination h2⟩
  · rintro ⟨h1, h2⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, add_comm]

theorem cent_turn (J : GL (Fin 2) F) (hJ : (J : Matrix (Fin 2) (Fin 2) F) = !![0, -1; 1, 0])
    (A : GL (Fin 2) F) :
    A ∈ centralizer ({J} : Set (GL (Fin 2) F)) ↔
      A.val 0 1 = -A.val 1 0 ∧ A.val 0 0 = A.val 1 1 := by
  rw [mem_cent, hJ]
  constructor
  · intro h
    have h1 := congrFun₂ h 0 0
    have h2 := congrFun₂ h 1 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h1 h2
    exact ⟨h1, h2.symm⟩
  · rintro ⟨h1, h2⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2]

theorem gl_det_ne (A : GL (Fin 2) F) : A.val.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 A.isUnit).ne_zero

end Cent

theorem card_cent_turn {F : Type*} [Field F] (J : GL (Fin 2) F)
    (hJ : (J : Matrix (Fin 2) (Fin 2) F) = !![0, -1; 1, 0]) :
    Nat.card (centralizer ({J} : Set (GL (Fin 2) F)))
      = Nat.card {p : F × F // p.1 ^ 2 + p.2 ^ 2 ≠ 0} := by
  have mem : ∀ A : centralizer ({J} : Set (GL (Fin 2) F)),
      (A.1.val 0 0) ^ 2 + (A.1.val 1 0) ^ 2 ≠ 0 := by
    intro A h
    have hA := (cent_turn J hJ A.1).1 A.2
    apply gl_det_ne A.1
    rw [Matrix.det_fin_two, hA.1, ← hA.2]; linear_combination h
  let f : centralizer ({J} : Set (GL (Fin 2) F)) → {p : F × F // p.1 ^ 2 + p.2 ^ 2 ≠ 0} :=
    fun A => ⟨(A.1.val 0 0, A.1.val 1 0), mem A⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro A B h
    have h' := congrArg Subtype.val h
    have h1 : A.1.val 0 0 = B.1.val 0 0 := congrArg Prod.fst h'
    have h2 : A.1.val 1 0 = B.1.val 1 0 := congrArg Prod.snd h'
    have hA := (cent_turn J hJ A.1).1 A.2
    have hB := (cent_turn J hJ B.1).1 B.2
    apply Subtype.ext; apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j
    · exact h1
    · show A.1.val 0 1 = B.1.val 0 1
      rw [hA.1, hB.1, h2]
    · exact h2
    · show A.1.val 1 1 = B.1.val 1 1
      rw [← hA.2, ← hB.2, h1]
  · rintro ⟨⟨a, b⟩, hab⟩
    let A : GL (Fin 2) F := Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, -b; b, a]
      (by rw [Matrix.det_fin_two_of]; intro h; apply hab; linear_combination h)
    exact ⟨⟨A, (cent_turn J hJ A).2 ⟨rfl, rfl⟩⟩, rfl⟩

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

theorem card_pairs_five : Nat.card {p : ZMod 5 × ZMod 5 // p.1 ^ 2 + p.2 ^ 2 ≠ 0} = 16 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

theorem card_cent_turn_five (J : GL (Fin 2) (ZMod 5))
    (hJ : (J : Matrix (Fin 2) (Fin 2) (ZMod 5)) = !![0, -1; 1, 0]) :
    Nat.card (centralizer ({J} : Set (GL (Fin 2) (ZMod 5)))) = 16 :=
  (card_cent_turn (F := ZMod 5) J hJ).trans card_pairs_five

/-- x.grp.cosets.centre-and-centralisers.05.solution -/
theorem centralisersGL2 :
    (∀ (F : Type*) [Field F],
      (∀ (D : GL (Fin 2) F) (l m : F), l ≠ 0 → m ≠ 0 → l ≠ m →
        (D : Matrix (Fin 2) (Fin 2) F) = !![l, 0; 0, m] →
        (∀ A : GL (Fin 2) F, A ∈ centralizer ({D} : Set (GL (Fin 2) F)) ↔
            A.val 0 1 = 0 ∧ A.val 1 0 = 0) ∧
        IsMulCommutative (centralizer ({D} : Set (GL (Fin 2) F)))) ∧
      (∀ U : GL (Fin 2) F, (U : Matrix (Fin 2) (Fin 2) F) = !![1, 1; 0, 1] →
        (∀ A : GL (Fin 2) F, A ∈ centralizer ({U} : Set (GL (Fin 2) F)) ↔
            A.val 1 0 = 0 ∧ A.val 0 0 = A.val 1 1 ∧ A.val 0 0 ≠ 0) ∧
        (∀ a b : F, a ≠ 0 → ∃ A : GL (Fin 2) F, A.val = !![a, b; 0, a]) ∧
        IsMulCommutative (centralizer ({U} : Set (GL (Fin 2) F)))) ∧
      (∀ J : GL (Fin 2) F, (J : Matrix (Fin 2) (Fin 2) F) = !![0, -1; 1, 0] →
        (∀ A : GL (Fin 2) F, A ∈ centralizer ({J} : Set (GL (Fin 2) F)) ↔
            A.val 0 1 = -A.val 1 0 ∧ A.val 0 0 = A.val 1 1 ∧
              (A.val 0 0) ^ 2 + (A.val 1 0) ^ 2 ≠ 0) ∧
        (∀ a b : F, a ^ 2 + b ^ 2 ≠ 0 → ∃ A : GL (Fin 2) F, A.val = !![a, -b; b, a]) ∧
        IsMulCommutative (centralizer ({J} : Set (GL (Fin 2) F))))) ∧
    (∀ a b : ℝ, a ^ 2 + b ^ 2 ≠ 0 ↔ ¬ (a = 0 ∧ b = 0)) ∧
    (∀ J : GL (Fin 2) ℝ, (J : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 1, 0] →
      ∃ e : centralizer ({J} : Set (GL (Fin 2) ℝ)) ≃* ℂˣ,
        ∀ A, ((e A : ℂˣ) : ℂ) = ⟨A.1.val 0 0, A.1.val 1 0⟩) ∧
    ((1 : ZMod 5) ^ 2 + 2 ^ 2 = 0 ∧ (5 : ZMod 5) = 0 ∧
      ¬ IsUnit (!![1, -2; 2, 1] : Matrix (Fin 2) (Fin 2) (ZMod 5)) ∧
      (∀ a b : ZMod 5, a ≠ 0 → (a ^ 2 + b ^ 2 = 0 ↔ b = 2 * a ∨ b = -(2 * a))) ∧
      (Finset.univ.filter fun p : ZMod 5 × ZMod 5 => p.1 ≠ 0 ∧ p.1 ^ 2 + p.2 ^ 2 = 0).card = 8 ∧
      (∀ J : GL (Fin 2) (ZMod 5), (J : Matrix (Fin 2) (Fin 2) (ZMod 5)) = !![0, -1; 1, 0] →
        Nat.card (centralizer ({J} : Set (GL (Fin 2) (ZMod 5)))) = 16)) := by
  refine ⟨fun F _ => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro D l m _ _ hlm hD
    refine ⟨cent_diag D l m hlm hD, ⟨⟨fun A B => ?_⟩⟩⟩
    have hA := (cent_diag D l m hlm hD A.1).1 A.2
    have hB := (cent_diag D l m hlm hD B.1).1 B.2
    apply Subtype.ext; apply Units.ext
    show A.1.val * B.1.val = B.1.val * A.1.val
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hA, hB, mul_comm]
  · intro U hU
    refine ⟨fun A => ?_, fun a b ha => ?_, ⟨⟨fun A B => ?_⟩⟩⟩
    · rw [cent_shear U hU]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, h2, fun h0 => gl_det_ne A ?_⟩
        rw [Matrix.det_fin_two, h1, h0]; ring
      · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
    · exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, b; 0, a]
        (by rw [Matrix.det_fin_two_of]; simpa using ha), rfl⟩
    · have hA := (cent_shear U hU A.1).1 A.2
      have hB := (cent_shear U hU B.1).1 B.2
      apply Subtype.ext; apply Units.ext
      show A.1.val * B.1.val = B.1.val * A.1.val
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hA, hB] <;> ring
  · intro J hJ
    refine ⟨fun A => ?_, fun a b hab => ?_, ⟨⟨fun A B => ?_⟩⟩⟩
    · rw [cent_turn J hJ]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, h2, fun h0 => gl_det_ne A ?_⟩
        rw [Matrix.det_fin_two, h1, ← h2]; linear_combination h0
      · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
    · exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, -b; b, a]
        (by rw [Matrix.det_fin_two_of]; intro h; apply hab; linear_combination h), rfl⟩
    · have hA := (cent_turn J hJ A.1).1 A.2
      have hB := (cent_turn J hJ B.1).1 B.2
      apply Subtype.ext; apply Units.ext
      show A.1.val * B.1.val = B.1.val * A.1.val
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hA, hB] <;> ring
  · intro a b
    constructor
    · rintro h ⟨rfl, rfl⟩; simp at h
    · intro h h0
      apply h
      constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
  · intro J hJ
    have nz : ∀ A : centralizer ({J} : Set (GL (Fin 2) ℝ)),
        (⟨A.1.val 0 0, A.1.val 1 0⟩ : ℂ) ≠ 0 := by
      intro A h
      have h1 : A.1.val 0 0 = 0 := congrArg Complex.re h
      have h2 : A.1.val 1 0 = 0 := congrArg Complex.im h
      have hA := (cent_turn J hJ A.1).1 A.2
      apply gl_det_ne A.1
      rw [Matrix.det_fin_two, hA.1, ← hA.2, h1, h2]; ring
    let f : centralizer ({J} : Set (GL (Fin 2) ℝ)) →* ℂˣ :=
      { toFun := fun A => Units.mk0 _ (nz A)
        map_one' := by
          ext1
          apply Complex.ext <;> simp
        map_mul' := by
          intro A B
          have hA := (cent_turn J hJ A.1).1 A.2
          ext1
          apply Complex.ext <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, hA.1, ← hA.2] <;> ring }
    have inj : Function.Injective f := by
      intro A B h
      have h' := congrArg (fun z : ℂˣ => (z : ℂ)) h
      have h1 : A.1.val 0 0 = B.1.val 0 0 := congrArg Complex.re h'
      have h2 : A.1.val 1 0 = B.1.val 1 0 := congrArg Complex.im h'
      have hA := (cent_turn J hJ A.1).1 A.2
      have hB := (cent_turn J hJ B.1).1 B.2
      apply Subtype.ext; apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j
      · exact h1
      · show A.1.val 0 1 = B.1.val 0 1
        rw [hA.1, hB.1, h2]
      · exact h2
      · show A.1.val 1 1 = B.1.val 1 1
        rw [← hA.2, ← hB.2, h1]
    have surj : Function.Surjective f := by
      intro z
      have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 ≠ 0 := by
        intro h
        apply z.ne_zero
        apply Complex.ext <;> simp <;> nlinarith [sq_nonneg (z : ℂ).re, sq_nonneg (z : ℂ).im]
      let A : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero
        !![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re]
        (by rw [Matrix.det_fin_two_of]; intro h; apply hz; linear_combination h)
      refine ⟨⟨A, (cent_turn J hJ A).2 ⟨rfl, rfl⟩⟩, ?_⟩
      ext1
      apply Complex.ext <;> rfl
    exact ⟨MulEquiv.ofBijective f ⟨inj, surj⟩, fun A => rfl⟩
  · refine ⟨by decide, by decide, ?_, by decide, by decide, fun J hJ => ?_⟩
    · intro h
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of] at h
      have : Nontrivial (ZMod 5) := ⟨⟨0, 1, by decide⟩⟩
      exact h.ne_zero (by decide)
    · exact card_cent_turn_five J hJ

/-! ## Central elements and normal subgroups of order three -/

theorem unique_involution_central {G : Type*} [Group G] (t : G) (ht : orderOf t = 2)
    (h : ∀ u : G, orderOf u = 2 → u = t) : t ∈ center G := by
  rw [mem_center_iff]
  intro g
  have : orderOf (g * t * g⁻¹) = 2 := by
    rw [← MulAut.conj_apply, MulEquiv.orderOf_eq, ht]
  have := h _ this
  calc g * t = g * t * g⁻¹ * g := by group
    _ = t * g := by rw [this]

/-- x.grp.cosets.centre-and-centralisers.10.solution -/
theorem centreAndOrderThree :
    (∀ (G : Type*) [Group G] (t : G), orderOf t = 2 → (∀ u : G, orderOf u = 2 → u = t) →
        t ∈ center G) ∧
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal], Nat.card N = 3 →
        (∃ a : G, orderOf a = 3 ∧ (N : Set G) = {1, a, a⁻¹}) ∧
        (∃ f : G ⧸ centralizer (N : Set G) →* MulAut N, Function.Injective f) ∧
        Nat.card (MulAut N) ≤ 2 ∧
        ((centralizer (N : Set G)).index = 1 ∨ (centralizer (N : Set G)).index = 2) ∧
        (N ≤ center G ∨ (centralizer (N : Set G)).index = 2)) ∧
    (orderOf (QuaternionGroup.a 2 : QuaternionGroup 2) = 2 ∧
      (∀ u : QuaternionGroup 2, orderOf u = 2 → u = QuaternionGroup.a 2) ∧
      QuaternionGroup.a 2 ∈ center (QuaternionGroup 2)) ∧
    (Nat.card (⊤ : Subgroup (Multiplicative (ZMod 3))) = 3 ∧
      (⊤ : Subgroup (Multiplicative (ZMod 3))) ≤ center (Multiplicative (ZMod 3))) ∧
    (let c : Perm (Fin 3) := swap 0 2 * swap 0 1;
     let d : Perm (Fin 3) := swap 0 1 * swap 0 2;
     let N := zpowers c;
     (N : Set (Perm (Fin 3))) = {1, c, d} ∧ N.Normal ∧ Nat.card N = 3 ∧
     swap 0 1 * c * (swap 0 1)⁻¹ = d ∧ ¬ N ≤ center (Perm (Fin 3)) ∧
     centralizer (N : Set (Perm (Fin 3))) = N ∧
     (centralizer (N : Set (Perm (Fin 3)))).index = 2) := by
  refine ⟨fun G _ t => unique_involution_central t, ?_, ?_, ?_, ?_⟩
  · intro G _ N _ hN
    have : Finite N := Nat.finite_of_card_ne_zero (by omega)
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have cyc : IsCyclic N := isCyclic_of_prime_card hN
    classical
    have hf : (MulAut.conjNormal (H := N)).ker = centralizer (N : Set G) := by
      ext g
      rw [MonoidHom.mem_ker, mem_centralizer_iff, DFunLike.ext_iff]
      constructor
      · intro h x hx
        have := congrArg Subtype.val (h ⟨x, hx⟩)
        simp only [MulAut.conjNormal_apply, MulAut.one_apply] at this
        exact (mul_inv_eq_iff_eq_mul.1 this).symm
      · intro h x
        apply Subtype.ext
        simp only [MulAut.conjNormal_apply, MulAut.one_apply]
        exact mul_inv_eq_iff_eq_mul.2 (h x x.2).symm
    have caut : Nat.card (MulAut N) = 2 := by
      rw [IsCyclic.card_mulAut, hN]; decide
    have : Finite (MulAut N) := Nat.finite_of_card_ne_zero (by omega)
    have idx : (centralizer (N : Set G)).index = 1 ∨ (centralizer (N : Set G)).index = 2 := by
      rw [← hf, index_ker]
      have := card_subgroup_dvd_card (MulAut.conjNormal (H := N) (G := G)).range
      rw [caut] at this
      exact (Nat.dvd_prime Nat.prime_two).1 this
    refine ⟨?_, ?_, caut.le, idx, ?_⟩
    · obtain ⟨g, hg⟩ := cyc.exists_generator
      have og : orderOf g = 3 := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, hN]
      refine ⟨g.1, by rw [orderOf_coe, og], ?_⟩
      have g3 : g ^ 3 = 1 := by rw [← og]; exact pow_orderOf_eq_one g
      have g2 : g ^ 2 = g⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact g3)
      ext x
      constructor
      · intro hx
        have := mem_zpowers_iff_mem_range_orderOf.1 (hg ⟨x, hx⟩)
        rw [og] at this
        obtain ⟨k, hk, e⟩ := Finset.mem_image.1 this
        rw [Finset.mem_range] at hk
        have e' := congrArg Subtype.val e
        interval_cases k
        · left; simpa using e'.symm
        · right; left; simpa using e'.symm
        · right; right
          rw [g2] at e'
          simpa using e'.symm
      · rintro (rfl | rfl | rfl)
        · exact N.one_mem
        · exact g.2
        · exact N.inv_mem g.2
    · have key : ∀ (K : Subgroup G) [K.Normal], (MulAut.conjNormal (H := N)).ker = K →
          ∃ f : G ⧸ K →* MulAut N, Function.Injective f := by
        intro K _ h
        subst h
        exact ⟨QuotientGroup.kerLift _, QuotientGroup.kerLift_injective _⟩
      exact key _ hf
    · rcases idx with h | h
      · left
        rw [index_eq_one, centralizer_eq_top_iff_subset] at h
        exact h
      · right; exact h
  · have o : orderOf (QuaternionGroup.a 2 : QuaternionGroup 2) = 2 :=
      orderOf_eq_prime (by decide) (by decide)
    have u : ∀ u : QuaternionGroup 2, orderOf u = 2 → u = QuaternionGroup.a 2 := by
      intro u hu
      have h1 : u ^ 2 = 1 := by have := pow_orderOf_eq_one u; rwa [hu] at this
      have h2 : u ≠ 1 := by rintro rfl; simp at hu
      have key : ∀ u : QuaternionGroup 2, u ^ 2 = 1 → u ≠ 1 → u = QuaternionGroup.a 2 := by
        decide
      exact key u h1 h2
    exact ⟨o, u, unique_involution_central _ o u⟩
  · refine ⟨by simp, fun x _ => ?_⟩
    rw [mem_center_iff]; intro g; exact mul_comm _ _
  · intro c d N
    have o : orderOf c = 3 := orderOf_eq_prime (by decide) (by decide)
    have c3 : Nat.card N = 3 := by rw [Nat.card_zpowers, o]
    have c6 : Nat.card (Perm (Fin 3)) = 6 := by
      simp [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
    have set : (N : Set (Perm (Fin 3))) = {1, c, d} := by
      ext y
      rw [SetLike.mem_coe, mem_zpowers_iff_mem_range_orderOf, o]
      have e2 : c ^ 2 = d := by decide
      simp [Finset.range_add_one, e2]
      tauto
    have idx : N.index = 2 := by
      have := N.card_mul_index; rw [c3, c6] at this; omega
    have cent : centralizer (N : Set (Perm (Fin 3))) = N := by
      ext g
      rw [← SetLike.mem_coe (p := N), mem_centralizer_iff, set]
      have key : ∀ g : Perm (Fin 3), (c * g = g * c ∧ d * g = g * d) ↔ (g = 1 ∨ g = c ∨ g = d) := by
        decide
      simpa using key g
    refine ⟨set, normal_of_index_eq_two idx, c3, by decide, ?_, cent, by rw [cent, idx]⟩
    intro h
    have : c ∈ center (Perm (Fin 3)) := h (mem_zpowers c)
    have := mem_center_iff.1 this (swap 0 1)
    exact absurd this (by decide)

/-- x.grp.cosets.centre-and-centralisers.15.solution -/
theorem centraliserAndCentre :
    (∀ (G : Type*) [Group G] (H : Subgroup G),
        H ⊓ centralizer (H : Set G) = (center H).map H.subtype) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G), H.Normal →
        normalizer (H : Set G) = ⊤ ∧ (centralizer (H : Set G)).Normal) ∧
    (let s : Perm (Fin 3) := swap 0 1;
     let H := zpowers s;
     (∀ g : Perm (Fin 3), g * s = s * g ↔ ({g 0, g 1} : Finset (Fin 3)) = {0, 1}) ∧
     (∀ g ∈ centralizer (H : Set (Perm (Fin 3))), g 2 = 2) ∧
     centralizer (H : Set (Perm (Fin 3))) = H ∧ ¬ H.Normal ∧
     swap 0 2 * s * (swap 0 2)⁻¹ = swap 2 1 ∧
     ¬ (centralizer (H : Set (Perm (Fin 3)))).Normal) := by
  refine ⟨fun G _ H => ?_, fun G _ H _ => ⟨normalizer_eq_top H, inferInstance⟩, ?_⟩
  · ext g
    rw [mem_inf, mem_centralizer_iff, mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨g, h1⟩, ?_, rfl⟩
      rw [mem_center_iff]
      intro x
      exact Subtype.ext (h2 x x.2)
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x.2, fun y hy => ?_⟩
      exact congrArg Subtype.val (mem_center_iff.1 hx ⟨y, hy⟩)
  · intro s H
    have set : (H : Set (Perm (Fin 3))) = {1, s} := by
      ext y
      rw [SetLike.mem_coe, mem_zpowers_iff_mem_range_orderOf,
        show orderOf s = 2 from orderOf_eq_prime (by decide) (by decide)]
      simp [Finset.range_add_one]
      tauto
    have cent : centralizer (H : Set (Perm (Fin 3))) = H := by
      ext g
      rw [← SetLike.mem_coe (p := H), mem_centralizer_iff, set]
      have key : ∀ g : Perm (Fin 3), s * g = g * s ↔ (g = 1 ∨ g = s) := by decide
      simpa using key g
    have nn : ¬ H.Normal := by
      intro h
      have := h.conj_mem s (mem_zpowers s) (swap 0 2)
      rw [← SetLike.mem_coe, set] at this
      have key : ¬ (swap (0 : Fin 3) 2 * s * (swap 0 2)⁻¹ = 1 ∨
          swap (0 : Fin 3) 2 * s * (swap 0 2)⁻¹ = s) := by decide
      exact key this
    refine ⟨by decide, fun g hg => ?_, cent, nn, by decide, by rw [cent]; exact nn⟩
    rw [cent, ← SetLike.mem_coe, set] at hg
    rcases hg with rfl | rfl <;> decide

/-! ## Maximal abelian subgroups -/

def MaxAb {G : Type*} [Group G] (A : Subgroup G) : Prop :=
  IsMulCommutative A ∧ ∀ B : Subgroup G, IsMulCommutative B → A ≤ B → B = A

theorem maxAb_of_self_centralising {G : Type*} [Group G] (x : G)
    (h : centralizer {x} = zpowers x) :
    MaxAb (zpowers x) ∧ centralizer (zpowers x : Set G) = zpowers x := by
  have c : centralizer (zpowers x : Set G) = zpowers x := by
    apply le_antisymm
    · intro g hg
      rw [← h, mem_centralizer_singleton_iff]
      exact (mem_centralizer_iff.1 hg x (mem_zpowers x)).symm
    · exact le_centralizer (zpowers x)
  refine ⟨⟨inferInstance, fun B hB hle => le_antisymm ?_ hle⟩, c⟩
  intro b hb
  rw [← c, mem_centralizer_iff]
  intro y hy
  exact congrArg Subtype.val (hB.is_comm.comm ⟨y, hle hy⟩ ⟨b, hb⟩)

/-- x.grp.cosets.centre-and-centralisers.20.solution -/
theorem maximalAbelian :
    (let s : Perm (Fin 3) := swap 0 1;
     let c : Perm (Fin 3) := swap 0 2 * swap 0 1;
     Nat.card (Perm (Fin 3)) = 6 ∧
     centralizer {s} = zpowers s ∧ centralizer {c} = zpowers c ∧
     zpowers c = alternatingGroup (Fin 3) ∧
     MaxAb (zpowers s) ∧ MaxAb (zpowers c) ∧
     Nat.card (zpowers s) = 2 ∧ Nat.card (zpowers c) = 3) ∧
    (∀ (G : Type*) [CommGroup G] (A : Subgroup G), MaxAb A ↔ A = ⊤) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 6 →
        ∀ A B : Subgroup G, MaxAb A → MaxAb B → Nat.card A = Nat.card B) ∧
    (let i : QuaternionGroup 2 := QuaternionGroup.a 1;
     let j : QuaternionGroup 2 := QuaternionGroup.xa 0;
     let k : QuaternionGroup 2 := i * j;
     (∀ A : Subgroup (QuaternionGroup 2), MaxAb A ↔ A = zpowers i ∨ A = zpowers j ∨ A = zpowers k) ∧
     Nat.card (zpowers i) = 4 ∧ Nat.card (zpowers j) = 4 ∧ Nat.card (zpowers k) = 4 ∧
     zpowers i ≠ zpowers j ∧ zpowers i ≠ zpowers k ∧ zpowers j ≠ zpowers k ∧
     i ^ 2 = QuaternionGroup.a 2 ∧ j ^ 2 = QuaternionGroup.a 2 ∧ k ^ 2 = QuaternionGroup.a 2) ∧
    (let c : Perm (Fin 4) := swap 0 1 * swap 0 2;
     let d : Perm (Fin 4) := swap 0 1 * swap 1 2 * swap 2 3;
     centralizer (zpowers c : Set (Perm (Fin 4))) = zpowers c ∧
     centralizer (zpowers d : Set (Perm (Fin 4))) = zpowers d ∧
     Nat.card (zpowers c) = 3 ∧ Nat.card (zpowers d) = 4 ∧
     MaxAb (zpowers c) ∧ MaxAb (zpowers d)) := by
  have cz : ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (x : G) (n : ℕ), orderOf x = n →
      (∀ g : G, g * x = x * g → ∃ k ∈ Finset.range n, x ^ k = g) → centralizer {x} = zpowers x := by
    intro G _ _ _ x n hn h
    apply le_antisymm
    · intro g hg
      obtain ⟨k, -, rfl⟩ := h g (mem_centralizer_singleton_iff.1 hg)
      exact pow_mem (mem_zpowers x) k
    · rw [zpowers_le, mem_centralizer_singleton_iff]
  have comm : ∀ (G : Type _) [CommGroup G] (A : Subgroup G), MaxAb A ↔ A = ⊤ := by
    intro G _ A
    constructor
    · intro h
      exact (h.2 ⊤ inferInstance le_top).symm
    · rintro rfl
      exact ⟨inferInstance, fun B _ h => top_le_iff.1 h⟩
  refine ⟨?_, fun G _ A => comm G A, ?_, ?_, ?_⟩
  · intro s c
    have os : orderOf s = 2 := orderOf_eq_prime (by decide) (by decide)
    have oc : orderOf c = 3 := orderOf_eq_prime (by decide) (by decide)
    have hs := cz (Perm (Fin 3)) s 2 os (by decide)
    have hc := cz (Perm (Fin 3)) c 3 oc (by decide)
    have c6 : Nat.card (Perm (Fin 3)) = 6 := by
      simp [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
    refine ⟨c6, hs, hc, ?_, (maxAb_of_self_centralising s hs).1,
      (maxAb_of_self_centralising c hc).1, by rw [Nat.card_zpowers, os],
      by rw [Nat.card_zpowers, oc]⟩
    apply eq_of_le_of_card_ge
    · rw [zpowers_le, Equiv.Perm.mem_alternatingGroup]; decide
    · have := two_mul_nat_card_alternatingGroup (α := Fin 3)
      rw [c6] at this
      rw [Nat.card_zpowers, oc]; omega
  · intro G _ _ hc A B hA hB
    have cm := comm_of_card_lt_six hc
    have top : ∀ A : Subgroup G, MaxAb A → A = ⊤ := by
      intro A h
      exact (h.2 ⊤ ⟨⟨fun x y => Subtype.ext (cm x.1 y.1)⟩⟩ le_top).symm
    rw [top A hA, top B hB]
  · intro i j k
    have oi : orderOf i = 4 := orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
    have oj : orderOf j = 4 := orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
    have ok : orderOf k = 4 := orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
    have hi := cz (QuaternionGroup 2) i 4 oi (by decide)
    have hj := cz (QuaternionGroup 2) j 4 oj (by decide)
    have hk := cz (QuaternionGroup 2) k 4 ok (by decide)
    have mi := (maxAb_of_self_centralising i hi).1
    have mj := (maxAb_of_self_centralising j hj).1
    have mk := (maxAb_of_self_centralising k hk).1
    have ne : ∀ x y : QuaternionGroup 2, orderOf x = 4 →
        (∀ n ∈ Finset.range 4, x ^ n ≠ y) → zpowers x ≠ zpowers y := by
      intro x y ox h e
      have : y ∈ zpowers x := e ▸ mem_zpowers y
      rw [mem_zpowers_iff_mem_range_orderOf, ox] at this
      obtain ⟨n, hn, en⟩ := Finset.mem_image.1 this
      exact h n hn en
    refine ⟨fun A => ?_, by rw [Nat.card_zpowers, oi], by rw [Nat.card_zpowers, oj],
      by rw [Nat.card_zpowers, ok], ne i j oi (by decide), ne i k oi (by decide),
      ne j k oj (by decide), by decide, by decide, by decide⟩
    constructor
    · intro hA
      have big : ∀ x : QuaternionGroup 2, x ∈ A → x ≠ 1 → x ≠ QuaternionGroup.a 2 →
          A = zpowers i ∨ A = zpowers j ∨ A = zpowers k := by
        intro x hx h1 h2
        have class3 : ∀ x : QuaternionGroup 2, x ≠ 1 → x ≠ QuaternionGroup.a 2 →
            (∀ g : QuaternionGroup 2, g * x = x * g → g * i = i * g) ∨
            (∀ g : QuaternionGroup 2, g * x = x * g → g * j = j * g) ∨
            (∀ g : QuaternionGroup 2, g * x = x * g → g * k = k * g) := by decide
        have le : ∀ y : QuaternionGroup 2, centralizer {y} = zpowers y →
            (∀ g : QuaternionGroup 2, g * x = x * g → g * y = y * g) → A = zpowers y := by
          intro y hy h
          have : A ≤ zpowers y := by
            intro g hg
            rw [← hy, mem_centralizer_singleton_iff]
            exact h g (congrArg Subtype.val (hA.1.is_comm.comm ⟨g, hg⟩ ⟨x, hx⟩))
          exact (hA.2 _ inferInstance this).symm
        rcases class3 x h1 h2 with h | h | h
        · exact Or.inl (le i hi h)
        · exact Or.inr (Or.inl (le j hj h))
        · exact Or.inr (Or.inr (le k hk h))
      by_cases h : ∀ x ∈ A, x = 1 ∨ x = QuaternionGroup.a 2
      · have : A ≤ zpowers i := by
          intro x hx
          rcases h x hx with rfl | rfl
          · exact one_mem _
          · have : (QuaternionGroup.a 2 : QuaternionGroup 2) = i ^ 2 := by decide
            rw [this]; exact pow_mem (mem_zpowers i) 2
        exact Or.inl (hA.2 _ inferInstance this).symm
      · push Not at h
        obtain ⟨x, hx, h1, h2⟩ := h
        exact big x hx h1 h2
    · rintro (rfl | rfl | rfl)
      exacts [mi, mj, mk]
  · intro c d
    have oc : orderOf c = 3 := orderOf_eq_prime (by decide) (by decide)
    have od : orderOf d = 4 := orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
    have hc := cz (Perm (Fin 4)) c 3 oc (by decide)
    have hd := cz (Perm (Fin 4)) d 4 od (by decide)
    have mc := maxAb_of_self_centralising c hc
    have md := maxAb_of_self_centralising d hd
    exact ⟨mc.2, md.2, by rw [Nat.card_zpowers, oc], by rw [Nat.card_zpowers, od], mc.1, md.1⟩

/-- x.grp.cosets.centre-and-centralisers.21.solution -/
theorem centraliserThreeCycle :
    (let c : Perm (Fin 4) := swap 0 1 * swap 1 2;
     c.IsThreeCycle ∧
     (∀ g : Perm (Fin 4), IsConj c g ↔ g.IsThreeCycle) ∧
     Nat.card {g : Perm (Fin 4) // g.IsThreeCycle} = 8 ∧
     centralizer {c} = zpowers c ∧ Nat.card (centralizer {c}) = 3 ∧
     IsCyclic (centralizer {c})) ∧
    (let c : Perm (Fin 5) := swap 0 1 * swap 1 2;
     let t : Perm (Fin 5) := swap 3 4;
     c.IsThreeCycle ∧
     (∀ g : Perm (Fin 5), IsConj c g ↔ g.IsThreeCycle) ∧
     Nat.card {g : Perm (Fin 5) // g.IsThreeCycle} = 20 ∧
     c * t = t * c ∧ orderOf (c * t) = 6 ∧
     centralizer {c} = zpowers (c * t) ∧
     (centralizer {c} : Set (Perm (Fin 5))) = (zpowers c : Set _) * (zpowers t : Set _) ∧
     Nat.card (centralizer {c}) = 6 ∧ IsCyclic (centralizer {c})) := by
  refine ⟨?_, ?_⟩
  · intro c
    have h3 : c.IsThreeCycle := by
      show c.cycleType = {3}
      decide
    have oc : orderOf c = 3 := h3.orderOf
    have cz : centralizer {c} = zpowers c := by
      apply le_antisymm
      · intro g hg
        have key : ∀ g : Perm (Fin 4), g * c = c * g → g = 1 ∨ g = c ∨ g = c ^ 2 := by decide
        rcases key g (mem_centralizer_singleton_iff.1 hg) with rfl | rfl | rfl
        exacts [one_mem _, mem_zpowers _, pow_mem (mem_zpowers _) 2]
      · rw [zpowers_le, mem_centralizer_singleton_iff]
        exact Commute.refl c
    refine ⟨h3, fun g => ?_, ?_, cz, by rw [cz, Nat.card_zpowers, oc], by rw [cz]; infer_instance⟩
    · unfold Equiv.Perm.IsThreeCycle
      rw [Equiv.Perm.isConj_iff_cycleType_eq, h3, eq_comm]
    · show Nat.card {g : Perm (Fin 4) // g.cycleType = {3}} = 8
      rw [Nat.card_eq_fintype_card]
      decide
  · intro c t
    have h3 : c.IsThreeCycle := by
      unfold Equiv.Perm.IsThreeCycle; decide
    have oc : orderOf c = 3 := h3.orderOf
    have ot : orderOf t = 2 := orderOf_eq_prime (by decide) (by decide)
    have com : c * t = t * c := by decide
    have o6 : orderOf (c * t) = 6 := by
      rw [Commute.orderOf_mul_eq_mul_orderOf_of_coprime com (by rw [oc, ot]; decide), oc, ot]
    have cz : centralizer {c} = zpowers (c * t) := by
      apply le_antisymm
      · intro g hg
        have key : ∀ g : Perm (Fin 5), g * c = c * g → ∃ k : Fin 6, (c * t) ^ (k : ℕ) = g := by
          decide
        obtain ⟨k, rfl⟩ := key g (mem_centralizer_singleton_iff.1 hg)
        exact pow_mem (mem_zpowers _) _
      · rw [zpowers_le, mem_centralizer_singleton_iff]
        exact (Commute.refl c).mul_left com.symm
    have set : (centralizer {c} : Set (Perm (Fin 5)))
        = (zpowers c : Set _) * (zpowers t : Set _) := by
      apply Set.Subset.antisymm
      · intro g hg
        rw [SetLike.mem_coe, cz] at hg
        obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hg
        rw [Commute.mul_zpow com]
        exact Set.mul_mem_mul (zpow_mem (mem_zpowers _) _) (zpow_mem (mem_zpowers _) _)
      · rintro _ ⟨x, hx, y, hy, rfl⟩
        refine mul_mem (?_ : x ∈ centralizer {c}) (?_ : y ∈ centralizer {c})
        · exact (zpowers_le.2 (mem_centralizer_singleton_iff.2 rfl)) hx
        · exact (zpowers_le.2 (mem_centralizer_singleton_iff.2 com.symm)) hy
    refine ⟨h3, fun g => ?_, ?_, com, o6, cz, set, by rw [cz, Nat.card_zpowers, o6],
      by rw [cz]; infer_instance⟩
    · unfold Equiv.Perm.IsThreeCycle
      rw [Equiv.Perm.isConj_iff_cycleType_eq, h3, eq_comm]
    · show Nat.card {g : Perm (Fin 5) // g.cycleType = {3}} = 20
      rw [Nat.card_eq_fintype_card]
      decide

/-! ## Conjugacy inside a subgroup -/

/-- The classes of `h` in `G` and in `H`, both as subsets of `G`. -/
def clG {G : Type*} [Group G] (h : G) : Set G := {x | ∃ g : G, g * h * g⁻¹ = x}

def clH {G : Type*} [Group G] (H : Subgroup G) (h : G) : Set G := {x | ∃ k ∈ H, k * h * k⁻¹ = x}

theorem clH_sub {G : Type*} [Group G] (H : Subgroup G) (h : G) (hh : h ∈ H) :
    clH H h ⊆ clG h ∩ H := by
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨⟨k, rfl⟩, H.mul_mem (H.mul_mem hk hh) (H.inv_mem hk)⟩

theorem cl_eq_iff {G : Type*} [Group G] (H : Subgroup G) (h : G) :
    clH H h = clG h ↔ (H : Set G) * (centralizer {h} : Set G) = Set.univ := by
  constructor
  · intro e
    rw [Set.eq_univ_iff_forall]
    intro g
    have : g * h * g⁻¹ ∈ clH H h := by rw [e]; exact ⟨g, rfl⟩
    obtain ⟨k, hk, ek⟩ := this
    refine ⟨k, hk, k⁻¹ * g, ?_, by group⟩
    rw [SetLike.mem_coe, mem_centralizer_singleton_iff]
    calc k⁻¹ * g * h = k⁻¹ * (g * h * g⁻¹) * g := by group
      _ = k⁻¹ * (k * h * k⁻¹) * g := by rw [ek]
      _ = h * (k⁻¹ * g) := by group
  · intro e
    apply Set.Subset.antisymm
    · rintro _ ⟨k, -, rfl⟩; exact ⟨k, rfl⟩
    · rintro _ ⟨g, rfl⟩
      obtain ⟨k, hk, c, hc, rfl⟩ := Set.eq_univ_iff_forall.1 e g
      rw [SetLike.mem_coe, mem_centralizer_singleton_iff] at hc
      refine ⟨k, hk, ?_⟩
      have : c * h * c⁻¹ = h := by rw [hc]; group
      calc k * h * k⁻¹ = k * (c * h * c⁻¹) * k⁻¹ := by rw [this]
        _ = k * c * h * (k * c)⁻¹ := by group

/-- x.grp.cosets.conjugation.06.solution -/
theorem conjugacyInSubgroup :
    (∀ (G : Type*) [Group G] (H : Subgroup G) (h : G), h ∈ H → clH H h ⊆ clG h ∩ H) ∧
    (let s : Perm (Fin 3) := swap 0 1;
     let H := zpowers s;
     s ∈ H ∧ ¬ clG s ⊆ (H : Set (Perm (Fin 3))) ∧
     clG s = {swap 0 1, swap 0 2, swap 1 2}) ∧
    (let c : Perm (Fin 3) := swap 0 2 * swap 0 1;
     let H := alternatingGroup (Fin 3);
     c ∈ H ∧ clH H c = {c} ∧ clG c ∩ H = {c, swap 0 1 * swap 0 2} ∧ clH H c ≠ clG c ∩ H) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G) (h : G), h ∈ H →
        (clH H h = clG h ↔ (H : Set G) * (centralizer {h} : Set G) = Set.univ)) ∧
    (let c : Perm (Fin 4) := swap 0 2 * swap 0 1;
     let A := alternatingGroup (Fin 4);
     c ∈ A ∧ (∀ x, x ∈ clG c ↔ x.IsThreeCycle) ∧ (clG c).ncard = 8 ∧ (clH A c).ncard = 4 ∧
     clH A c ≠ clG c ∧
     (centralizer {c} : Set (Perm (Fin 4))) = {1, c, c⁻¹} ∧
     (∀ g : Perm (Fin 4), g * c = c * g → g ∈ A) ∧
     (A : Set (Perm (Fin 4))) * (centralizer {c} : Set (Perm (Fin 4))) = A ∧ A ≠ ⊤) ∧
    (let d : Perm (Fin 4) := swap 0 1 * swap 2 3;
     let A := alternatingGroup (Fin 4);
     d ∈ A ∧ clG d = {swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} ∧
     clH A d = clG d ∧ swap 0 1 ∈ centralizer {d} ∧ swap (0 : Fin 4) 1 ∉ A ∧
     (A : Set (Perm (Fin 4))) * (centralizer {d} : Set (Perm (Fin 4))) = Set.univ) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G) (h : G), h ∈ H → H.index = 2 →
        H.Normal ∧
        (∃ L : Subgroup G, (L : Set G) = (H : Set G) * (centralizer {h} : Set G) ∧ H ≤ L ∧
          (L = H ∨ L = ⊤)) ∧
        (clH H h = clG h ↔ ∃ g ∉ H, g * h = h * g) ∧
        (clH H h ≠ clG h ↔ ∀ g, g * h = h * g → g ∈ H)) := by
  refine ⟨fun G _ H h hh => clH_sub H h hh, ?_, ?_, fun G _ H h _ => cl_eq_iff H h, ?_, ?_, ?_⟩
  · intro s H
    have cl : clG s = {swap 0 1, swap 0 2, swap 1 2} := by
      ext x
      have key : ∀ x : Perm (Fin 3), (∃ g : Perm (Fin 3), g * s * g⁻¹ = x) ↔
          (x = swap 0 1 ∨ x = swap 0 2 ∨ x = swap 1 2) := by decide
      exact key x
    refine ⟨mem_zpowers s, fun h => ?_, cl⟩
    have : swap 0 2 ∈ H := h (by rw [cl]; simp)
    rw [mem_zpowers_iff_mem_range_orderOf,
      show orderOf s = 2 from orderOf_eq_prime (by decide) (by decide)] at this
    revert this; decide
  · intro c H
    have cH : c ∈ H := by rw [Equiv.Perm.mem_alternatingGroup]; decide
    have e1 : clH H c = {c} := by
      ext x
      have key : ∀ x : Perm (Fin 3),
          (∃ k : Perm (Fin 3), Perm.sign k = 1 ∧ k * c * k⁻¹ = x) ↔ x = c := by decide
      exact key x
    have e2 : clG c ∩ H = {c, swap 0 1 * swap 0 2} := by
      ext x
      have key : ∀ x : Perm (Fin 3), ((∃ g : Perm (Fin 3), g * c * g⁻¹ = x) ∧ Perm.sign x = 1) ↔
          (x = c ∨ x = swap 0 1 * swap 0 2) := by decide
      exact key x
    refine ⟨cH, e1, e2, fun h => ?_⟩
    rw [e1, e2] at h
    have : swap 0 1 * swap 0 2 ∈ ({c} : Set (Perm (Fin 3))) := by rw [h]; simp
    exact absurd (Set.mem_singleton_iff.1 this) (by decide)
  · intro c A
    have cA : c ∈ A := by rw [Equiv.Perm.mem_alternatingGroup]; decide
    have cl3 : ∀ x, x ∈ clG c ↔ x.IsThreeCycle := by
      intro x
      have key : ∀ x : Perm (Fin 4), (∃ g : Perm (Fin 4), g * c * g⁻¹ = x) ↔ x.cycleType = {3} := by
        decide
      exact key x
    have n8 : (clG c).ncard = 8 := by
      have : clG c = ↑(Finset.univ.image fun g : Perm (Fin 4) => g * c * g⁻¹) := by
        ext x; simp [clG]
      rw [this, Set.ncard_coe_finset]; decide
    have n4 : (clH A c).ncard = 4 := by
      have : clH A c
          = ↑((Finset.univ.filter fun k : Perm (Fin 4) => Perm.sign k = 1).image
              fun g => g * c * g⁻¹) := by
        ext x; simp [clH, A, Equiv.Perm.mem_alternatingGroup]
      rw [this, Set.ncard_coe_finset]; decide
    have cent : (centralizer {c} : Set (Perm (Fin 4))) = {1, c, c⁻¹} := by
      ext x
      rw [SetLike.mem_coe, mem_centralizer_singleton_iff]
      have key : ∀ x : Perm (Fin 4), x * c = c * x ↔ (x = 1 ∨ x = c ∨ x = c⁻¹) := by decide
      exact key x
    have even : ∀ g : Perm (Fin 4), g * c = c * g → g ∈ A := by
      intro g hg
      have hg' : g ∈ (centralizer {c} : Set (Perm (Fin 4))) := mem_centralizer_singleton_iff.2 hg
      rw [cent] at hg'
      rcases hg' with rfl | rfl | rfl
      exacts [one_mem _, cA, inv_mem cA]
    refine ⟨cA, cl3, n8, n4, fun h => by rw [h] at n4; omega, cent, even, ?_, ?_⟩
    · apply Set.Subset.antisymm
      · rintro _ ⟨a, ha, b, hb, rfl⟩
        exact A.mul_mem ha (even b (mem_centralizer_singleton_iff.1 hb))
      · intro a ha
        exact ⟨a, ha, 1, one_mem (centralizer {c}), mul_one a⟩
    · intro h
      have : swap (0 : Fin 4) 1 ∈ A := h ▸ mem_top _
      rw [Equiv.Perm.mem_alternatingGroup] at this
      revert this; decide
  · intro d A
    have dA : d ∈ A := by rw [Equiv.Perm.mem_alternatingGroup]; decide
    have cl : clG d = {swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} := by
      ext x
      have key : ∀ x : Perm (Fin 4), (∃ g : Perm (Fin 4), g * d * g⁻¹ = x) ↔
          (x = swap 0 1 * swap 2 3 ∨ x = swap 0 2 * swap 1 3 ∨ x = swap 0 3 * swap 1 2) := by
        decide
      exact key x
    have c01 : swap 0 1 ∈ centralizer {d} := by
      rw [mem_centralizer_singleton_iff]
      show swap 0 1 * (swap 0 1 * swap 2 3 : Perm (Fin 4)) = swap 0 1 * swap 2 3 * swap 0 1
      decide
    have n01 : swap (0 : Fin 4) 1 ∉ A := by rw [Equiv.Perm.mem_alternatingGroup]; decide
    have eq : clH A d = clG d := by
      ext x
      have key : ∀ x : Perm (Fin 4), (∃ k : Perm (Fin 4), Perm.sign k = 1 ∧ k * d * k⁻¹ = x) ↔
          (∃ g : Perm (Fin 4), g * d * g⁻¹ = x) := by decide
      exact key x
    exact ⟨dA, cl, eq, c01, n01, (cl_eq_iff A d).1 eq⟩
  · intro G _ H h hh hi
    have hn : H.Normal := normal_of_index_eq_two hi
    have top : ∀ L : Subgroup G, H ≤ L → L = H ∨ L = ⊤ := by
      intro L hL
      by_cases e : L ≤ H
      · exact Or.inl (le_antisymm e hL)
      · right
        obtain ⟨x, hx, hxH⟩ := not_le_iff_exists_mem_notMem.1 e
        rw [eq_top_iff]
        intro y _
        by_cases hy : y ∈ H
        · exact hL hy
        · have : x⁻¹ * y ∈ H := by
            rw [mul_mem_iff_of_index_two hi, inv_mem_iff]
            exact iff_of_false hxH hy
          simpa using L.mul_mem hx (hL this)
    have iffc : clH H h = clG h ↔ ∃ g ∉ H, g * h = h * g := by
      rw [cl_eq_iff, ← normal_mul H (centralizer {h})]
      rw [show ((H ⊔ centralizer {h} : Subgroup G) : Set G) = Set.univ ↔ H ⊔ centralizer {h} = ⊤
        by rw [← coe_top, SetLike.coe_set_eq]]
      constructor
      · intro e
        by_contra hc
        push Not at hc
        have : centralizer {h} ≤ H := fun g hg => by
          by_contra hgH
          exact hc g hgH (mem_centralizer_singleton_iff.1 hg)
        rw [sup_eq_left.2 this] at e
        rw [e, index_top] at hi
        omega
      · rintro ⟨g, hg, hc⟩
        rcases top _ (le_sup_left : H ≤ H ⊔ centralizer {h}) with e | e
        · exact absurd (e ▸ (le_sup_right : centralizer {h} ≤ H ⊔ centralizer {h})
            (mem_centralizer_singleton_iff.2 hc)) hg
        · exact e
    refine ⟨hn, ⟨H ⊔ centralizer {h}, normal_mul H _, le_sup_left, top _ le_sup_left⟩, iffc, ?_⟩
    rw [Ne, iffc]
    constructor
    · intro hc g hg
      by_contra hgH
      exact hc ⟨g, hgH, hg⟩
    · rintro hc ⟨g, hg, e⟩
      exact hg (hc g e)

/-! ## Conjugacy classes of subgroups -/

theorem map_conj_zpowers {G : Type*} [Group G] (g x : G) :
    (zpowers x).map (MulAut.conj g).toMonoidHom = zpowers (g * x * g⁻¹) := by
  rw [MonoidHom.map_zpowers]; rfl

theorem card_map_conj {G : Type*} [Group G] (g : G) (H : Subgroup G) :
    Nat.card (H.map (MulAut.conj g).toMonoidHom) = Nat.card H :=
  card_map_of_injective (MulAut.conj g).injective

def Conjugate {G : Type*} [Group G] (H K : Subgroup G) : Prop :=
  ∃ g : G, H.map (MulAut.conj g).toMonoidHom = K

def a4x : alternatingGroup (Fin 4) :=
  ⟨swap 0 1 * swap 2 3, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩

def a4y : alternatingGroup (Fin 4) :=
  ⟨swap 0 2 * swap 1 3, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩

def a4z : alternatingGroup (Fin 4) :=
  ⟨swap 0 3 * swap 1 2, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩

def a4u : alternatingGroup (Fin 4) :=
  ⟨swap 0 2 * swap 0 1, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩

def a4v : alternatingGroup (Fin 4) :=
  ⟨swap 0 3 * swap 0 1, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩

def a4w : alternatingGroup (Fin 4) :=
  ⟨swap 0 3 * swap 0 2, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩

def a4t : alternatingGroup (Fin 4) :=
  ⟨swap 1 3 * swap 1 2, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩

/-- x.grp.cosets.conjugation.08.solution -/
theorem subgroupClasses :
    (let A := alternatingGroup (Fin 4);
     ∃ x y z u v w t : A,
      (x : Perm (Fin 4)) = swap 0 1 * swap 2 3 ∧ (y : Perm (Fin 4)) = swap 0 2 * swap 1 3 ∧
      (z : Perm (Fin 4)) = swap 0 3 * swap 1 2 ∧
      (u : Perm (Fin 4)) = swap 0 2 * swap 0 1 ∧ (v : Perm (Fin 4)) = swap 0 3 * swap 0 1 ∧
      (w : Perm (Fin 4)) = swap 0 3 * swap 0 2 ∧ (t : Perm (Fin 4)) = swap 1 3 * swap 1 2 ∧
      ∃ V : Subgroup A, (V : Set A) = {1, x, y, z} ∧
      (∀ a ∈ [zpowers x, zpowers y, zpowers z], ∀ b ∈ [zpowers x, zpowers y, zpowers z],
          Conjugate a b) ∧
      (∀ a ∈ [zpowers u, zpowers v, zpowers w, zpowers t],
        ∀ b ∈ [zpowers u, zpowers v, zpowers w, zpowers t], Conjugate a b) ∧
      (∀ a ∈ [⊥, V, ⊤], ∀ K : Subgroup A, Conjugate a K → K = a) ∧
      (∀ H K : Subgroup A, Conjugate H K → Nat.card H = Nat.card K) ∧
      Nat.card (⊥ : Subgroup A) = 1 ∧ Nat.card (zpowers x) = 2 ∧ Nat.card (zpowers y) = 2 ∧
      Nat.card (zpowers z) = 2 ∧ Nat.card V = 4 ∧ Nat.card (zpowers u) = 3 ∧
      Nat.card (zpowers v) = 3 ∧ Nat.card (zpowers w) = 3 ∧ Nat.card (zpowers t) = 3 ∧
      Nat.card (⊤ : Subgroup A) = 12 ∧
      (zpowers x ≠ zpowers y ∧ zpowers x ≠ zpowers z ∧ zpowers y ≠ zpowers z) ∧
      [zpowers u, zpowers v, zpowers w, zpowers t].Pairwise (· ≠ ·)) ∧
    (let p : Perm (Fin 4) := swap 0 1;
     let q : Perm (Fin 4) := swap 2 3;
     let r : Perm (Fin 4) := swap 0 1 * swap 2 3;
     let m : Perm (Fin 4) := swap 0 2 * swap 1 3;
     Conjugate (zpowers p) (zpowers q) ∧ Conjugate (zpowers r) (zpowers m) ∧
     ¬ Conjugate (zpowers p) (zpowers r) ∧ ¬ Conjugate (zpowers p) (zpowers m) ∧
     ¬ Conjugate (zpowers q) (zpowers r) ∧ ¬ Conjugate (zpowers q) (zpowers m) ∧
     zpowers p ≠ zpowers q ∧ zpowers r ≠ zpowers m) := by
  have mz : ∀ (G : Type) [Group G] (x y : G), orderOf x = 2 →
      (y ∈ zpowers x ↔ y = 1 ∨ y = x) := by
    intro G _ x y hx
    classical
    have : IsOfFinOrder x := orderOf_pos_iff.1 (by omega)
    rw [this.mem_zpowers_iff_mem_range_orderOf, hx]
    simp [Finset.range_add_one]
    tauto
  have mz3 : ∀ (G : Type) [Group G] (x y : G), orderOf x = 3 →
      (y ∈ zpowers x ↔ y = 1 ∨ y = x ∨ y = x ^ 2) := by
    intro G _ x y hx
    classical
    have : IsOfFinOrder x := orderOf_pos_iff.1 (by omega)
    rw [this.mem_zpowers_iff_mem_range_orderOf, hx]
    simp [Finset.range_add_one]
    tauto
  refine ⟨?_, ?_⟩
  · intro A
    obtain ⟨x, hx⟩ : ∃ x : A, x = a4x := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : A, y = a4y := ⟨_, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z : A, z = a4z := ⟨_, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u : A, u = a4u := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v : A, v = a4v := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : A, w = a4w := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t : A, t = a4t := ⟨_, rfl⟩
    have o2 : ∀ a : A, a ^ 2 = 1 → a ≠ 1 → orderOf a = 2 := fun a h1 h2 => orderOf_eq_prime h1 h2
    have o3 : ∀ a : A, a ^ 3 = 1 → a ≠ 1 → orderOf a = 3 := fun a h1 h2 => orderOf_eq_prime h1 h2
    have ox : orderOf x = 2 := o2 x (by subst_vars; decide) (by subst_vars; decide)
    have oy : orderOf y = 2 := o2 y (by subst_vars; decide) (by subst_vars; decide)
    have oz : orderOf z = 2 := o2 z (by subst_vars; decide) (by subst_vars; decide)
    have ou : orderOf u = 3 := o3 u (by subst_vars; decide) (by subst_vars; decide)
    have ov : orderOf v = 3 := o3 v (by subst_vars; decide) (by subst_vars; decide)
    have ow : orderOf w = 3 := o3 w (by subst_vars; decide) (by subst_vars; decide)
    have ot : orderOf t = 3 := o3 t (by subst_vars; decide) (by subst_vars; decide)
    have closed : ∀ a b : A, (a = 1 ∨ a = x ∨ a = y ∨ a = z) → (b = 1 ∨ b = x ∨ b = y ∨ b = z) →
        (a * b = 1 ∨ a * b = x ∨ a * b = y ∨ a * b = z) := by
      rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;> subst_vars <;> decide
    have inv : ∀ a : A, (a = 1 ∨ a = x ∨ a = y ∨ a = z) →
        (a⁻¹ = 1 ∨ a⁻¹ = x ∨ a⁻¹ = y ∨ a⁻¹ = z) := by
      rintro a (rfl | rfl | rfl | rfl) <;> subst_vars <;> decide
    let V : Subgroup A :=
      { carrier := {1, x, y, z}
        mul_mem' := fun {a b} ha hb => closed a b ha hb
        one_mem' := Or.inl rfl
        inv_mem' := fun {a} ha => inv a ha }
    have c2 : ∀ a ∈ [x, y, z], ∀ b ∈ [x, y, z], ∃ g : A, g * a * g⁻¹ = b := by subst_vars; decide
    have c3 : ∀ a ∈ [u, v, w, t], ∀ b ∈ [u, v, w, t],
        ∃ g : A, g * a * g⁻¹ = b ∨ g * a * g⁻¹ = b ^ 2 := by subst_vars; decide
    have vinv : ∀ g : A, ∀ a ∈ [x, y, z],
        g * a * g⁻¹ = x ∨ g * a * g⁻¹ = y ∨ g * a * g⁻¹ = z := by subst_vars; decide
    have m2 : ∀ a ∈ [zpowers x, zpowers y, zpowers z], ∃ a' ∈ [x, y, z], a = zpowers a' := by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      exacts [⟨x, by simp, rfl⟩, ⟨y, by simp, rfl⟩, ⟨z, by simp, rfl⟩]
    have m3 : ∀ a ∈ [zpowers u, zpowers v, zpowers w, zpowers t],
        ∃ a' ∈ [u, v, w, t], a = zpowers a' ∧ orderOf a' = 3 := by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      exacts [⟨u, by simp, rfl, ou⟩, ⟨v, by simp, rfl, ov⟩, ⟨w, by simp, rfl, ow⟩,
        ⟨t, by simp, rfl, ot⟩]
    have vn : ∀ g : A, V.map (MulAut.conj g).toMonoidHom = V := by
      intro g
      apply eq_of_le_of_card_ge
      · rintro _ ⟨a, ha, rfl⟩
        change g * a * g⁻¹ = 1 ∨ g * a * g⁻¹ = x ∨ g * a * g⁻¹ = y ∨ g * a * g⁻¹ = z
        rcases ha with rfl | rfl | rfl | h
        · left; simp
        · exact Or.inr (vinv g _ (by simp))
        · exact Or.inr (vinv g _ (by simp))
        · have h' : a = z := h
          exact Or.inr (vinv g a (by simp [h']))
      · rw [card_map_conj]
    have neq2 : ∀ a b : A, orderOf a = 2 → b ≠ 1 → b ≠ a → zpowers a ≠ zpowers b := by
      intro a b oa h1 h2 e
      have : b ∈ zpowers a := e ▸ mem_zpowers b
      rcases (mz A a b oa).1 this with h | h
      exacts [h1 h, h2 h]
    have neq3 : ∀ a b : A, orderOf a = 3 → b ≠ 1 → b ≠ a → b ≠ a ^ 2 → zpowers a ≠ zpowers b := by
      intro a b oa h1 h2 h3 e
      have : b ∈ zpowers a := e ▸ mem_zpowers b
      rcases (mz3 A a b oa).1 this with h | h | h
      exacts [h1 h, h2 h, h3 h]
    have cA : Nat.card A = 12 := by
      have := two_mul_nat_card_alternatingGroup (α := Fin 4)
      have h24 : Nat.card (Perm (Fin 4)) = 24 := by
        simp [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
      change 2 * Nat.card A = _ at this
      omega
    have cV : Nat.card V = 4 := by
      have : (V : Set A) = ↑({1, x, y, z} : Finset A) := by
        simp only [Finset.coe_insert, Finset.coe_singleton]; rfl
      change Nat.card (V : Set A) = 4
      rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset]
      subst_vars; decide
    refine ⟨x, y, z, u, v, w, t, by subst_vars; rfl, by subst_vars; rfl, by subst_vars; rfl,
      by subst_vars; rfl, by subst_vars; rfl, by subst_vars; rfl, by subst_vars; rfl, V, rfl, ?_, ?_, ?_, ?_,
      card_bot, by rw [Nat.card_zpowers, ox], by rw [Nat.card_zpowers, oy],
      by rw [Nat.card_zpowers, oz], cV, by rw [Nat.card_zpowers, ou],
      by rw [Nat.card_zpowers, ov], by rw [Nat.card_zpowers, ow], by rw [Nat.card_zpowers, ot],
      by rw [card_top, cA], ⟨neq2 x y ox (by subst_vars; decide) (by subst_vars; decide),
        neq2 x z ox (by subst_vars; decide) (by subst_vars; decide), neq2 y z oy (by subst_vars; decide) (by subst_vars; decide)⟩, ?_⟩
    · intro a ha b hb
      obtain ⟨a', ha', rfl⟩ := m2 a ha
      obtain ⟨b', hb', rfl⟩ := m2 b hb
      obtain ⟨g, hg⟩ := c2 a' ha' b' hb'
      exact ⟨g, by rw [map_conj_zpowers, hg]⟩
    · intro a ha b hb
      obtain ⟨a', ha', rfl, -⟩ := m3 a ha
      obtain ⟨b', hb', rfl, ob⟩ := m3 b hb
      obtain ⟨g, hg | hg⟩ := c3 a' ha' b' hb'
      · exact ⟨g, by rw [map_conj_zpowers, hg]⟩
      · refine ⟨g, ?_⟩
        rw [map_conj_zpowers, hg]
        apply le_antisymm
        · rw [zpowers_le]; exact pow_mem (mem_zpowers _) 2
        · rw [zpowers_le]
          have : (b' ^ 2) ^ 2 = b' := by
            rw [← pow_mul, pow_succ, show b' ^ 3 = 1 by rw [← ob]; exact pow_orderOf_eq_one b',
              one_mul]
          exact mem_zpowers_iff.2 ⟨2, by rw [zpow_ofNat]; exact this⟩
    · intro a ha K ⟨g, hg⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · rw [← hg, Subgroup.map_bot]
      · rw [← hg, vn]
      · rw [← hg]
        exact map_top_of_surjective _ (MulAut.conj g).surjective
    · rintro H K ⟨g, rfl⟩
      rw [card_map_conj]
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, IsEmpty.forall_iff, implies_true, and_true, List.Pairwise.nil]
      exact ⟨⟨neq3 u v ou (by subst_vars; decide) (by subst_vars; decide) (by subst_vars; decide),
        neq3 u w ou (by subst_vars; decide) (by subst_vars; decide) (by subst_vars; decide),
        neq3 u t ou (by subst_vars; decide) (by subst_vars; decide) (by subst_vars; decide)⟩,
        ⟨neq3 v w ov (by subst_vars; decide) (by subst_vars; decide) (by subst_vars; decide),
        neq3 v t ov (by subst_vars; decide) (by subst_vars; decide) (by subst_vars; decide)⟩,
        neq3 w t ow (by subst_vars; decide) (by subst_vars; decide) (by subst_vars; decide)⟩
  · intro p q r m
    have o : ∀ a : Perm (Fin 4), a ^ 2 = 1 → a ≠ 1 → orderOf a = 2 := fun a h1 h2 =>
      orderOf_eq_prime h1 h2
    have op : orderOf p = 2 := o p (by decide) (by decide)
    have oq : orderOf q = 2 := o q (by decide) (by decide)
    have or' : orderOf r = 2 := o r (by decide) (by decide)
    have om : orderOf m = 2 := o m (by decide) (by decide)
    have conj : ∀ a b : Perm (Fin 4), (∃ g : Perm (Fin 4), g * a * g⁻¹ = b) →
        Conjugate (zpowers a) (zpowers b) := by
      rintro a b ⟨g, hg⟩
      exact ⟨g, by rw [map_conj_zpowers, hg]⟩
    have nconj : ∀ a b : Perm (Fin 4), orderOf b = 2 → a ≠ 1 →
        (∀ g : Perm (Fin 4), g * a * g⁻¹ ≠ b) → ¬ Conjugate (zpowers a) (zpowers b) := by
      rintro a b ob ha h ⟨g, hg⟩
      rw [map_conj_zpowers] at hg
      have : g * a * g⁻¹ ∈ zpowers b := hg ▸ mem_zpowers _
      rcases (mz _ b _ ob).1 this with e | e
      · exact ha (conj_eq_one_iff.1 e)
      · exact h g e
    have neq : ∀ a b : Perm (Fin 4), orderOf a = 2 → b ≠ 1 → b ≠ a → zpowers a ≠ zpowers b := by
      intro a b oa h1 h2 e
      have : b ∈ zpowers a := e ▸ mem_zpowers b
      rcases (mz _ a b oa).1 this with h | h
      exacts [h1 h, h2 h]
    exact ⟨conj p q ⟨swap 0 2 * swap 1 3, by decide⟩, conj r m ⟨swap 1 2, by decide⟩,
      nconj p r or' (by decide) (by decide), nconj p m om (by decide) (by decide),
      nconj q r or' (by decide) (by decide), nconj q m om (by decide) (by decide),
      neq p q op (by decide) (by decide), neq r m or' (by decide) (by decide)⟩

/-! ## The quaternion group modulo its centre -/

/-- Every quotient of a group with fewer than eight elements is isomorphic to a subgroup. -/
theorem quotient_small (G : Type*) [Group G] [Finite G] (hc : Nat.card G < 8)
    (N : Subgroup G) [N.Normal] : ∃ H : Subgroup G, Nonempty (H ≃* G ⧸ N) := by
  by_cases h1 : N = ⊥
  · subst h1
    exact ⟨⊤, ⟨Subgroup.topEquiv.trans QuotientGroup.quotientBot.symm⟩⟩
  by_cases h2 : N = ⊤
  · subst h2
    have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
    exact ⟨⊥, ⟨⟨⟨fun _ => 1, fun _ => 1, fun _ => Subsingleton.elim _ _,
      fun _ => Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩⟩⟩
  have mul : Nat.card N * N.index = Nat.card G := N.card_mul_index
  have n1 : Nat.card N ≠ 1 := fun h => h1 (card_eq_one.1 h)
  have i1 : N.index ≠ 1 := fun h => h2 (index_eq_one.1 h)
  have n0 : Nat.card N ≠ 0 := Nat.card_pos.ne'
  have i0 : N.index ≠ 0 := N.index_ne_zero_of_finite
  have hp : N.index.Prime := by
    have key : ∀ a < 8, ∀ b < 8, a ≠ 0 → a ≠ 1 → b ≠ 0 → b ≠ 1 → a * b < 8 → Nat.Prime b := by
      intro a ha b hb a0 a1 b0 b1 hab
      interval_cases b
      all_goals first
        | omega
        | norm_num
        | (interval_cases a <;> omega)
    have lea : Nat.card N ≤ Nat.card G := Nat.le_of_dvd Nat.card_pos ⟨_, mul.symm⟩
    have leb : N.index ≤ Nat.card G :=
      Nat.le_of_dvd Nat.card_pos ⟨_, by rw [← mul, mul_comm]⟩
    exact key _ (by omega) _ (by omega) n0 n1 i0 i1 (by omega)
  have : Fact N.index.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := G) N.index
    ⟨Nat.card N, by rw [← mul, mul_comm]⟩
  refine ⟨zpowers g, ⟨mulEquivOfPrimeCardEq (p := N.index) ?_ ?_⟩⟩
  · rw [Nat.card_zpowers, hg]
  · rfl

/-- grp.cosets.false-quotient-is-a-subgroup.witness -/
theorem quotientNotSubgroup :
    (let N := zpowers (QuaternionGroup.a 2 : QuaternionGroup 2);
     ∃ _ : N.Normal,
       (N : Set (QuaternionGroup 2)) = {1, QuaternionGroup.a 2} ∧
       N = center (QuaternionGroup 2) ∧
       Nonempty (QuaternionGroup 2 ⧸ N ≃* Multiplicative (ZMod 2 × ZMod 2)) ∧
       {q : QuaternionGroup 2 ⧸ N | orderOf q = 2}.ncard = 3 ∧
       {g : QuaternionGroup 2 | orderOf g = 2} = {QuaternionGroup.a 2} ∧
       (¬ ∃ H : Subgroup (QuaternionGroup 2),
          Nonempty (H ≃* Multiplicative (ZMod 2 × ZMod 2))) ∧
       ¬ ∃ H : Subgroup (QuaternionGroup 2), Nonempty (H ≃* QuaternionGroup 2 ⧸ N)) ∧
    Nat.card (QuaternionGroup 2) = 8 ∧
    (¬ ∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal],
        ∃ H : Subgroup G, Nonempty (H ≃* G ⧸ N)) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 8 → ∀ (N : Subgroup G) [N.Normal],
        ∃ H : Subgroup G, Nonempty (H ≃* G ⧸ N)) ∧
    (let N := zpowers (Multiplicative.ofAdd (2 : ℤ));
     (∃ q : Multiplicative ℤ ⧸ N, orderOf q = 2) ∧
     (∀ g : Multiplicative ℤ, orderOf g ≠ 2) ∧
     ¬ ∃ H : Subgroup (Multiplicative ℤ), Nonempty (H ≃* Multiplicative ℤ ⧸ N)) ∧
    (∀ (G : Type*) [Group G] (N K : Subgroup G) [N.Normal], IsComplement' K N →
        ∃ e : K ≃* G ⧸ N, ∀ k : K, e k = QuotientGroup.mk (k : G)) ∧
    (let N := zpowers (Multiplicative.ofAdd (2 : ZMod 4));
     (N : Set (Multiplicative (ZMod 4))) = {1, Multiplicative.ofAdd 2} ∧
     (∀ K : Subgroup (Multiplicative (ZMod 4)), Nat.card K = 2 → K = N) ∧
     (¬ ∃ K : Subgroup (Multiplicative (ZMod 4)), IsComplement' K N) ∧
     N.index = 2 ∧ Nonempty (N ≃* Multiplicative (ZMod 4) ⧸ N)) := by
  have Q : let N := zpowers (QuaternionGroup.a 2 : QuaternionGroup 2);
     ∃ _ : N.Normal,
       (N : Set (QuaternionGroup 2)) = {1, QuaternionGroup.a 2} ∧
       N = center (QuaternionGroup 2) ∧
       Nonempty (QuaternionGroup 2 ⧸ N ≃* Multiplicative (ZMod 2 × ZMod 2)) ∧
       {q : QuaternionGroup 2 ⧸ N | orderOf q = 2}.ncard = 3 ∧
       {g : QuaternionGroup 2 | orderOf g = 2} = {QuaternionGroup.a 2} ∧
       (¬ ∃ H : Subgroup (QuaternionGroup 2),
          Nonempty (H ≃* Multiplicative (ZMod 2 × ZMod 2))) ∧
       ¬ ∃ H : Subgroup (QuaternionGroup 2), Nonempty (H ≃* QuaternionGroup 2 ⧸ N) := by
    intro N
    have o : orderOf (QuaternionGroup.a 2 : QuaternionGroup 2) = 2 :=
      orderOf_eq_prime (by decide) (by decide)
    have set : (N : Set (QuaternionGroup 2)) = {1, QuaternionGroup.a 2} := by
      ext y
      rw [SetLike.mem_coe, mem_zpowers_iff_mem_range_orderOf, o]
      simp [Finset.range_add_one]
      tauto
    have cen : N = center (QuaternionGroup 2) := by
      ext g
      rw [← SetLike.mem_coe, set, mem_center_iff]
      have key : ∀ g : QuaternionGroup 2,
          (g = 1 ∨ g = QuaternionGroup.a 2) ↔ ∀ h, h * g = g * h := by decide
      exact key g
    have nn : N.Normal := cen ▸ inferInstance
    let val2 : ZMod (2 * 2) → ZMod 2 := fun i => (i.val : ZMod 2)
    let f : QuaternionGroup 2 →* Multiplicative (ZMod 2 × ZMod 2) :=
      { toFun := fun g => match g with
          | .a i => Multiplicative.ofAdd (val2 i, 0)
          | .xa i => Multiplicative.ofAdd (val2 i, 1)
        map_one' := by decide
        map_mul' := by decide }
    have surj : Function.Surjective f := by
      have : ∀ y : Multiplicative (ZMod 2 × ZMod 2), ∃ g, f g = y := by decide
      exact this
    have ker : f.ker = N := by
      ext g
      rw [MonoidHom.mem_ker, ← SetLike.mem_coe (p := N), set]
      have key : ∀ g : QuaternionGroup 2, f g = 1 ↔ (g = 1 ∨ g = QuaternionGroup.a 2) := by decide
      exact key g
    have e : QuaternionGroup 2 ⧸ N ≃* Multiplicative (ZMod 2 × ZMod 2) :=
      (QuotientGroup.quotientMulEquivOfEq ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective f surj)
    have v4 : ∀ v : Multiplicative (ZMod 2 × ZMod 2), orderOf v = 2 ↔ v ≠ 1 := by
      intro v
      constructor
      · intro h h1; rw [h1, orderOf_one] at h; omega
      · intro h
        have : ∀ v : Multiplicative (ZMod 2 × ZMod 2), v ^ 2 = 1 := by decide
        exact orderOf_eq_prime (this v) h
    have three : {q : QuaternionGroup 2 ⧸ N | orderOf q = 2}.ncard = 3 := by
      have : {q : QuaternionGroup 2 ⧸ N | orderOf q = 2}
          = e.symm '' {v : Multiplicative (ZMod 2 × ZMod 2) | v ≠ 1} := by
        ext q
        constructor
        · intro h
          refine ⟨e q, ?_, e.symm_apply_apply q⟩
          rw [Set.mem_setOf_eq, ← v4, MulEquiv.orderOf_eq]; exact h
        · rintro ⟨v, hv, rfl⟩
          rw [Set.mem_setOf_eq, MulEquiv.orderOf_eq]; exact (v4 v).2 hv
      rw [this, Set.ncard_image_of_injective _ e.symm.injective]
      have : {v : Multiplicative (ZMod 2 × ZMod 2) | v ≠ 1}
          = ↑(Finset.univ.filter fun v : Multiplicative (ZMod 2 × ZMod 2) => v ≠ 1) := by
        ext; simp
      rw [this, Set.ncard_coe_finset]; decide
    have only : ∀ g : QuaternionGroup 2, orderOf g = 2 → g = QuaternionGroup.a 2 := by
      intro g hg
      have h1 : g ^ 2 = 1 := by have := pow_orderOf_eq_one g; rwa [hg] at this
      have h2 : g ≠ 1 := by rintro rfl; simp at hg
      have key : ∀ u : QuaternionGroup 2, u ^ 2 = 1 → u ≠ 1 → u = QuaternionGroup.a 2 := by
        decide
      exact key g h1 h2
    have no : ¬ ∃ H : Subgroup (QuaternionGroup 2),
        Nonempty (H ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
      rintro ⟨H, ⟨φ⟩⟩
      have key : ∀ v : Multiplicative (ZMod 2 × ZMod 2), v ≠ 1 →
          (φ.symm v).1 = QuaternionGroup.a 2 := by
        intro v hv
        apply only
        rw [orderOf_coe, MulEquiv.orderOf_eq]
        exact (v4 v).2 hv
      have h1 := key (Multiplicative.ofAdd (1, 0)) (by decide)
      have h2 := key (Multiplicative.ofAdd (0, 1)) (by decide)
      have := φ.symm.injective (Subtype.ext (h1.trans h2.symm))
      exact absurd this (by decide)
    refine ⟨nn, set, cen, ⟨e⟩, three, ?_, no, ?_⟩
    · ext g
      exact ⟨fun h => only g h, fun h => by rw [Set.mem_singleton_iff] at h; rw [h]; exact o⟩
    · rintro ⟨H, ⟨φ⟩⟩
      exact no ⟨H, ⟨φ.trans e⟩⟩
  have c8 : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  refine ⟨Q, c8, ?_, fun G _ _ h N _ => quotient_small G h N, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨nn, -, -, -, -, -, -, no⟩ := Q
    exact no (h (QuaternionGroup 2) _)
  · intro N
    have q2 : ∃ q : Multiplicative ℤ ⧸ N, orderOf q = 2 := by
      refine ⟨QuotientGroup.mk (Multiplicative.ofAdd 1), orderOf_eq_prime ?_ ?_⟩
      · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
        exact mem_zpowers _
      · intro h
        rw [QuotientGroup.eq_one_iff] at h
        obtain ⟨k, hk⟩ := mem_zpowers_iff.1 h
        have := congrArg Multiplicative.toAdd hk
        simp at this
        omega
    have no2 : ∀ g : Multiplicative ℤ, orderOf g ≠ 2 := by
      intro g hg
      have h1 : g ^ 2 = 1 := by have := pow_orderOf_eq_one g; rwa [hg] at this
      have := congrArg Multiplicative.toAdd h1
      simp at this
      have : g = 1 := Multiplicative.toAdd.injective (by simpa using this)
      rw [this, orderOf_one] at hg; omega
    refine ⟨q2, no2, ?_⟩
    rintro ⟨H, ⟨φ⟩⟩
    obtain ⟨q, hq⟩ := q2
    exact no2 (φ.symm q).1 (by rw [orderOf_coe, MulEquiv.orderOf_eq]; exact hq)
  · intro G _ N K _ h
    exact ⟨h.QuotientMulEquiv.symm, fun k => rfl⟩
  · intro N
    have o : orderOf (Multiplicative.ofAdd (2 : ZMod 4)) = 2 :=
      orderOf_eq_prime (by decide) (by decide)
    have set : (N : Set (Multiplicative (ZMod 4))) = {1, Multiplicative.ofAdd 2} := by
      ext y
      rw [SetLike.mem_coe, mem_zpowers_iff_mem_range_orderOf, o]
      simp [Finset.range_add_one]
      tauto
    have cN : Nat.card N = 2 := by rw [Nat.card_zpowers, o]
    have uniq : ∀ K : Subgroup (Multiplicative (ZMod 4)), Nat.card K = 2 → K = N := by
      intro K hK
      apply eq_of_le_of_card_ge
      · intro x hx
        have h2 : (⟨x, hx⟩ : K) ^ 2 = 1 := by rw [← hK]; exact pow_card_eq_one'
        have h3 : x ^ 2 = 1 := congrArg Subtype.val h2
        rw [← SetLike.mem_coe, set]
        have key : ∀ x : Multiplicative (ZMod 4), x ^ 2 = 1 →
            x = 1 ∨ x = Multiplicative.ofAdd 2 := by decide
        exact key x h3
      · rw [cN, hK]
    have c4 : Nat.card (Multiplicative (ZMod 4)) = 4 := by simp
    have idx : N.index = 2 := by
      have := N.card_mul_index; rw [cN, c4] at this; omega
    refine ⟨set, uniq, ?_, idx, ?_⟩
    · rintro ⟨K, hK⟩
      have hc : Nat.card K = 2 := by
        have := hK.card_mul_card
        rw [cN, c4] at this; omega
      rw [uniq K hc] at hK
      have := hK.disjoint
      rw [disjoint_self] at this
      rw [this, card_bot] at cN
      omega
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact ⟨mulEquivOfPrimeCardEq (p := 2) cN idx⟩

/-! ## Permutable subgroups -/

def Permutable {G : Type*} [Group G] (B : Subgroup G) : Prop :=
  ∀ X : Subgroup G, (B : Set G) * (X : Set G) = (X : Set G) * (B : Set G)

theorem coe_sup_of_perm {G : Type*} [Group G] {B X : Subgroup G}
    (h : (B : Set G) * (X : Set G) = (X : Set G) * (B : Set G)) :
    ((B ⊔ X : Subgroup G) : Set G) = (B : Set G) * (X : Set G) := by
  let K : Subgroup G :=
    { carrier := (B : Set G) * (X : Set G)
      one_mem' := ⟨1, B.one_mem, 1, X.one_mem, mul_one 1⟩
      mul_mem' := by
        intro a b ha hb
        have e : ((B : Set G) * (X : Set G)) * ((B : Set G) * (X : Set G))
            = (B : Set G) * (X : Set G) := by
          rw [mul_assoc, ← mul_assoc (X : Set G), ← h, mul_assoc (B : Set G),
            coe_mul_coe, ← mul_assoc, coe_mul_coe]
        rw [← e]; exact Set.mul_mem_mul ha hb
      inv_mem' := by
        rintro _ ⟨b, hb, x, hx, rfl⟩
        rw [h]
        exact ⟨x⁻¹, X.inv_mem hx, b⁻¹, B.inv_mem hb, (mul_inv_rev b x).symm⟩ }
  apply Set.Subset.antisymm
  · have : B ⊔ X ≤ K := by
      apply sup_le
      · exact fun b hb => ⟨b, hb, 1, X.one_mem, mul_one b⟩
      · exact fun x hx => ⟨1, B.one_mem, x, hx, one_mul x⟩
    exact this
  · rintro _ ⟨b, hb, x, hx, rfl⟩
    exact mul_mem (Subgroup.mem_sup_left hb) (Subgroup.mem_sup_right hx)

/-- A permutable subgroup together with a conjugate `M^g` cannot fill a group containing `g`
unless the two are equal. -/
theorem conj_eq_of_mem_sup {G : Type*} [Group G] {M : Subgroup G} (hM : Permutable M) (g : G)
    (hg : g ∈ M ⊔ M.map (MulAut.conj g).toMonoidHom) :
    M.map (MulAut.conj g).toMonoidHom = M := by
  have h := hM (M.map (MulAut.conj g).toMonoidHom)
  rw [← SetLike.mem_coe, coe_sup_of_perm h, h] at hg
  obtain ⟨y, ⟨c, hc, rfl⟩, a, ha, e⟩ := hg
  change g * c * g⁻¹ * a = g at e
  have gM : g ∈ M := by
    have : g = a * c := by
      have h1 : g * (c * g⁻¹ * a) = g * 1 := by
        rw [mul_one]
        calc g * (c * g⁻¹ * a) = g * c * g⁻¹ * a := by group
          _ = g := e
      have h2 := mul_left_cancel h1
      have h3 : g⁻¹ = c⁻¹ * a⁻¹ := by
        calc g⁻¹ = c⁻¹ * (c * g⁻¹ * a) * a⁻¹ := by group
          _ = c⁻¹ * a⁻¹ := by rw [h2, mul_one]
      rw [← inv_inv g, h3]; group
    rw [this]; exact M.mul_mem ha hc
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact M.mul_mem (M.mul_mem gM hy) (M.inv_mem gM)
  · intro hx
    refine ⟨g⁻¹ * x * g, M.mul_mem (M.mul_mem (M.inv_mem gM) hx) gM, ?_⟩
    change g * (g⁻¹ * x * g) * g⁻¹ = x
    group

theorem perm_map_conj {G : Type*} [Group G] {M : Subgroup G} (hM : Permutable M) (g : G) :
    Permutable (M.map (MulAut.conj g).toMonoidHom) := by
  intro X
  let φ := (MulAut.conj g).toMonoidHom
  have hX : (X.comap φ).map φ = X :=
    map_comap_eq_self_of_surjective (MulAut.conj g).surjective X
  have := congrArg (fun S : Set G => φ '' S) (hM (X.comap φ))
  simp only [Set.image_mul] at this
  rw [← coe_map, ← coe_map, hX] at this
  exact this

theorem normal_of_conj {G : Type*} [Group G] (M : Subgroup G)
    (h : ∀ g : G, M.map (MulAut.conj g).toMonoidHom = M) : M.Normal :=
  ⟨fun n hn g => by rw [← h g]; exact ⟨n, hn, rfl⟩⟩

theorem perm_subgroupOf {G : Type*} [Group G] {B : Subgroup G} (hB : Permutable B)
    (H : Subgroup G) (hBH : B ≤ H) : Permutable (B.subgroupOf H) := by
  intro X
  have hm : (B.subgroupOf H).map H.subtype = B := map_subgroupOf_eq_of_le hBH
  apply (Set.image_injective.2 H.subtype_injective)
  simp only [Set.image_mul, ← coe_map, hm]
  exact hB _

/-- Ore's theorem: a permutable subgroup of a finite group is subnormal. -/
theorem perm_subnormal (n : ℕ) : ∀ (G : Type u) [Group G] [Finite G], Nat.card G = n →
    ∀ B : Subgroup G, Permutable B → B.IsSubnormal := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ _ hn B hB
    by_cases htop : B = ⊤
    · rw [htop]; exact IsSubnormal.top
    let S : Set (Subgroup G) := {M | Permutable M ∧ B ≤ M ∧ M ≠ ⊤}
    obtain ⟨M, hM⟩ := (Set.toFinite S).exists_maximal ⟨B, hB, le_rfl, htop⟩
    obtain ⟨hMp, hBM, hMt⟩ := hM.prop
    have hMn : M.Normal := by
      apply normal_of_conj
      intro g
      by_contra hne
      let N := M.map (MulAut.conj g).toMonoidHom
      have hNp : Permutable N := perm_map_conj hMp g
      have hP : Permutable (M ⊔ N) := by
        intro X
        rw [coe_sup_of_perm (hMp N), mul_assoc, hNp X, ← mul_assoc, hMp X, mul_assoc]
      have hPt : M ⊔ N ≠ ⊤ := fun h => hne (conj_eq_of_mem_sup hMp g (by
        show g ∈ M ⊔ N
        rw [h]; exact mem_top _))
      have : M ⊔ N ≤ M := hM.le_of_ge ⟨hP, hBM.trans le_sup_left, hPt⟩ le_sup_left
      have hNM : N ≤ M := le_sup_right.trans this
      exact hne (eq_of_le_of_card_ge hNM (card_map_conj g M).ge)
    have hlt : Nat.card M < n := by
      rw [← hn]
      exact lt_of_le_of_ne M.card_le_card_group (fun h => hMt (eq_top_of_card_eq M h))
    have sub := ih _ hlt M rfl (B.subgroupOf M) (perm_subgroupOf hB M hBM)
    exact IsSubnormal.trans hBM sub hMn.isSubnormal

/-- Elements of prime power order generate a finite group. -/
theorem prime_power_mem {G : Type*} [Group G] [Finite G] (L : Subgroup G)
    (h : ∀ x : G, (∃ p k : ℕ, p.Prime ∧ orderOf x = p ^ k) → x ∈ L) : ∀ g : G, g ∈ L := by
  have key : ∀ n : ℕ, ∀ g : G, orderOf g = n → g ∈ L := by
    intro n
    induction n using Nat.recOnPosPrimePosCoprime with
    | prime_pow p k hp _ => exact fun g hg => h g ⟨p, k, hp, hg⟩
    | zero => exact fun g hg => absurd hg (orderOf_pos g).ne'
    | one =>
      intro g hg
      rw [orderOf_eq_one_iff.1 hg]; exact one_mem _
    | coprime a b ha hb hab iha ihb =>
      intro g hg
      have o1 : orderOf (g ^ b) = a := by
        rw [orderOf_pow_of_dvd (by omega) (by rw [hg]; exact Dvd.intro_left a rfl), hg,
          Nat.mul_div_cancel _ (by omega)]
      have o2 : orderOf (g ^ a) = b := by
        rw [orderOf_pow_of_dvd (by omega) (by rw [hg]; exact Dvd.intro b rfl), hg,
          Nat.mul_div_cancel_left _ (by omega)]
      have m1 := iha _ o1
      have m2 := ihb _ o2
      have bz := Nat.gcd_eq_gcd_ab a b
      rw [show Nat.gcd a b = 1 from hab] at bz
      have : g = (g ^ a) ^ Nat.gcdA a b * (g ^ b) ^ Nat.gcdB a b := by
        rw [← zpow_natCast g a, ← zpow_natCast g b, ← zpow_mul, ← zpow_mul, ← zpow_add, ← bz]
        simp
      rw [this]
      exact mul_mem (zpow_mem m2 _) (zpow_mem m1 _)
  exact fun g => key _ g rfl

/-- No permutable non-normal subgroup exists in a group of order less than sixteen. -/
theorem perm_normal_small {G : Type*} [Group G] [Finite G] (hc : Nat.card G < 16)
    (B : Subgroup G) (hB : Permutable B) : B.Normal := by
  by_cases hbot : B = ⊥
  · subst hbot; infer_instance
  rw [← normalizer_eq_top_iff, eq_top_iff]
  intro g _
  refine prime_power_mem _ (fun x ⟨p, k, hp, hx⟩ => ?_) g
  by_contra hxn
  have : Fact p.Prime := ⟨hp⟩
  let H : Subgroup G := B ⊔ zpowers x
  have hBH : B ≤ H := le_sup_left
  have xH : x ∈ H := Subgroup.mem_sup_right (mem_zpowers x)
  let B' : Subgroup H := B.subgroupOf H
  let x' : H := ⟨x, xH⟩
  have hB' : Permutable B' := perm_subgroupOf hB H hBH
  have ox' : orderOf x' = p ^ k := by rw [← hx]; exact (orderOf_coe x').symm
  have hcH : Nat.card H < 16 := lt_of_le_of_lt H.card_le_card_group hc
  have cB : Nat.card B' = Nat.card B := Nat.card_congr (subgroupOfEquivOfLe hBH).toEquiv
  have B2 : 2 ≤ Nat.card B' := by
    have h1 : Nat.card B ≠ 1 := fun h => hbot (card_eq_one.1 h)
    have h0 : 0 < Nat.card B := Nat.card_pos
    omega
  have prod : ∀ h : H, ∃ b ∈ zpowers x', ∃ a ∈ B', b * a = h := by
    intro h
    have hh : (h : G) ∈ ((zpowers x : Subgroup G) : Set G) * (B : Set G) := by
      rw [← hB (zpowers x), ← coe_sup_of_perm (hB _)]; exact h.2
    obtain ⟨b, hb, a, ha, e⟩ := hh
    obtain ⟨j, hj⟩ := mem_zpowers_iff.1 hb
    refine ⟨x' ^ j, zpow_mem (mem_zpowers _) _, ⟨a, hBH ha⟩, ha, Subtype.ext ?_⟩
    show x ^ j * a = h
    rw [hj]; exact e
  have idx : B'.index ∣ p ^ k := by
    let X := zpowers x'
    have tr : MulAction.orbit X ((1 : H) : H ⧸ B') = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro q
      obtain ⟨h, rfl⟩ := Quotient.mk_surjective q
      obtain ⟨b, hb, a, ha, e⟩ := prod h
      refine ⟨⟨b, hb⟩, ?_⟩
      show ((b * 1 : H) : H ⧸ B') = (h : H ⧸ B')
      rw [QuotientGroup.eq, mul_one, ← e, inv_mul_cancel_left]; exact ha
    have c1 : B'.index = (MulAction.stabilizer X ((1 : H) : H ⧸ B')).index := by
      rw [MulAction.index_stabilizer, tr, Set.ncard_univ]; rfl
    rw [c1, ← ox', ← Nat.card_zpowers]
    exact index_dvd_card _
  have nx : x' ∉ normalizer (B' : Set H) := by
    intro h
    apply hxn
    rw [mem_normalizer_iff] at h ⊢
    intro y
    constructor
    · intro hy
      exact (h ⟨y, hBH hy⟩).1 hy
    · intro hy
      have yH : y ∈ H := by
        have := H.mul_mem (H.mul_mem (H.inv_mem xH) (hBH hy)) xH
        simpa [mul_assoc] using this
      exact (h ⟨y, yH⟩).2 hy
  obtain ⟨m, hm, im⟩ := (Nat.dvd_prime_pow hp).1 idx
  have hne : B'.map (MulAut.conj x').toMonoidHom ≠ B' := by
    intro h
    apply nx
    rw [mem_normalizer_iff]
    intro y
    constructor
    · intro hy
      have : x' * y * x'⁻¹ ∈ B'.map (MulAut.conj x').toMonoidHom := ⟨y, hy, rfl⟩
      rwa [h] at this
    · intro hy
      have hy' : x' * y * x'⁻¹ ∈ B'.map (MulAut.conj x').toMonoidHom := by rw [h]; exact hy
      obtain ⟨z, hz, e⟩ := hy'
      have : z = y := (MulAut.conj x').injective e
      rwa [this] at hz
  have m2 : 2 ≤ m := by
    by_contra hm2
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl
    · rw [pow_zero, index_eq_one] at im
      exact hne (by rw [im]; exact map_top_of_surjective _ (MulAut.conj x').surjective)
    · rw [pow_one] at im
      apply hne
      have hsup : B' ⊔ B'.map (MulAut.conj x').toMonoidHom ≠ ⊤ := fun e =>
        hne (conj_eq_of_mem_sup hB' x' (by rw [e]; exact mem_top _))
      have hr := relIndex_mul_index
        (le_sup_left : B' ≤ B' ⊔ B'.map (MulAut.conj x').toMonoidHom)
      rw [im] at hr
      have i1 : (B' ⊔ B'.map (MulAut.conj x').toMonoidHom).index ≠ 1 :=
        fun e => hsup (index_eq_one.1 e)
      have : (B' ⊔ B'.map (MulAut.conj x').toMonoidHom).index = p :=
        (hp.eq_one_or_self_of_dvd _ (Dvd.intro_left _ hr)).resolve_left i1
      rw [this] at hr
      have r1 : B'.relIndex (B' ⊔ B'.map (MulAut.conj x').toMonoidHom) = 1 :=
        Nat.eq_of_mul_eq_mul_right hp.pos (by rw [hr, one_mul])
      rw [relIndex_eq_one] at r1
      have le : B'.map (MulAut.conj x').toMonoidHom ≤ B' := le_sup_right.trans r1
      exact eq_of_le_of_card_ge le (card_map_conj x' B').ge
  have mul : Nat.card B' * p ^ m = Nat.card H := by rw [← im]; exact B'.card_mul_index
  have p2 := hp.two_le
  have small : p ^ m ≤ 7 := by
    have : 2 * p ^ m ≤ Nat.card B' * p ^ m := Nat.mul_le_mul_right _ B2
    omega
  have four : 4 ≤ p ^ m := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ p ^ 2 := Nat.pow_le_pow_left p2 2
      _ ≤ p ^ m := Nat.pow_le_pow_right hp.pos m2
  have m_eq : m = 2 := by
    by_contra h
    have : 3 ≤ m := by omega
    have : 2 ^ 3 ≤ p ^ m := (Nat.pow_le_pow_left p2 3).trans (Nat.pow_le_pow_right hp.pos this)
    omega
  have p_eq : p = 2 := by
    subst m_eq
    by_contra h
    have : 3 ≤ p := by omega
    have := Nat.pow_le_pow_left this 2
    omega
  subst m_eq p_eq
  have B3 : Nat.card B' ≤ 3 := by omega
  have B23 : Nat.card B' = 2 ∨ Nat.card B' = 3 := by omega
  rcases B23 with b2 | b3
  swap
  · -- order three: two conjugates would give nine elements in a group of order twelve
    let C := B'.map (MulAut.conj x').toMonoidHom
    have cC : Nat.card C = 3 := by rw [card_map_conj, b3]
    have dis : Disjoint B' C := by
      rw [disjoint_iff]
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have d : Nat.card (B' ⊓ C : Subgroup H) ∣ 3 := b3 ▸ card_dvd_of_le inf_le_left
      rcases (Nat.dvd_prime Nat.prime_three).1 d with h | h
      · exact card_eq_one.1 h
      · exfalso
        have e1 : B' ⊓ C = B' := eq_of_le_of_card_ge inf_le_left (by omega)
        have : B' ≤ C := e1 ▸ inf_le_right
        exact hne (eq_of_le_of_card_ge this (by omega)).symm
    have nine : Nat.card (B' ⊔ C : Subgroup H) = 9 := by
      have hs := coe_sup_of_perm (hB' C)
      have e : Nat.card (B' ⊔ C : Subgroup H) = Nat.card ((B' : Set H) * (C : Set H) : Set H) := by
        show Nat.card ((B' ⊔ C : Subgroup H) : Set H) = _
        rw [hs]
      have inj : Function.Injective (fun q : B' × C => (q.1 : H) * q.2) :=
        mul_injective_of_disjoint dis
      have rng : Set.range (fun q : B' × C => (q.1 : H) * q.2) = (B' : Set H) * (C : Set H) := by
        ext y
        constructor
        · rintro ⟨⟨a, b⟩, rfl⟩; exact ⟨a.1, a.2, b.1, b.2, rfl⟩
        · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
      rw [e, ← rng, Nat.card_range_of_injective inj, Nat.card_prod, b3, cC]
    have := card_subgroup_dvd_card (B' ⊔ C : Subgroup H)
    rw [nine, ← mul, b3] at this
    omega
  · have H8 : Nat.card H = 8 := by rw [← mul, b2]; rfl
    obtain ⟨b, bB, b1, Bset⟩ : ∃ b ∈ B', b ≠ 1 ∧ ∀ y ∈ B', y = 1 ∨ y = b := by
      obtain ⟨u, v, huv, e⟩ := Nat.card_eq_two_iff.1 b2
      have : ∃ w : B', w ≠ 1 := by
        by_cases hu : u = 1
        · exact ⟨v, fun h => huv (by rw [hu, h])⟩
        · exact ⟨u, hu⟩
      obtain ⟨w, hw⟩ := this
      refine ⟨w.1, w.2, fun h => hw (Subtype.ext h), fun y hy => ?_⟩
      by_contra h
      push Not at h
      have three : ({1, w, ⟨y, hy⟩} : Set B').ncard = 3 := by
        rw [Set.ncard_insert_of_notMem, Set.ncard_pair]
        · exact fun e => h.2 (congrArg Subtype.val e).symm
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨hw.symm, fun e => h.1 (congrArg Subtype.val e).symm⟩
      have := Set.ncard_le_card ({1, w, ⟨y, hy⟩} : Set B')
      omega
    have bb : b * b = 1 := by
      have : (⟨b, bB⟩ : B') ^ 2 = 1 := by rw [← b2]; exact pow_card_eq_one'
      rw [← sq]; exact congrArg Subtype.val this
    have binv : b⁻¹ = b := inv_eq_of_mul_eq_one_left bb
    -- the cyclic group of x meets B trivially
    have bX : b ∉ zpowers x' := by
      intro h
      apply nx
      have com : Commute x' b := by
        obtain ⟨j, hj⟩ := mem_zpowers_iff.1 h
        rw [← hj]; exact (Commute.refl x').zpow_right j
      have cj : x' * b * x'⁻¹ = b := by rw [com.eq, mul_inv_cancel_right]
      rw [mem_normalizer_iff]
      intro y
      constructor
      · intro hy
        rcases Bset y hy with rfl | rfl
        · simp
        · rw [cj]; exact hy
      · intro hy
        rcases Bset _ hy with h | h
        · rw [conj_eq_one_iff.1 h]; exact one_mem _
        · have : y = b := (MulAut.conj x').injective (h.trans cj.symm)
          rw [this]; exact bB
    let X := zpowers x'
    have XB : X ⊓ B' = ⊥ := by
      rw [eq_bot_iff]
      intro y ⟨h1, h2⟩
      rcases Bset y h2 with rfl | rfl
      · exact one_mem _
      · exact absurd h1 bX
    have cX : Nat.card X = 4 := by
      have rng : Set.range (fun q : X × B' => (q.1 : H) * q.2) = Set.univ := by
        rw [Set.eq_univ_iff_forall]
        intro h
        obtain ⟨c, hc', a, ha, e⟩ := prod h
        exact ⟨(⟨c, hc'⟩, ⟨a, ha⟩), e⟩
      have inj : Function.Injective (fun q : X × B' => (q.1 : H) * q.2) :=
        mul_injective_of_disjoint (disjoint_iff.2 XB)
      have := Nat.card_range_of_injective inj
      rw [rng, Nat.card_univ, H8, Nat.card_prod, b2] at this
      omega
    have o4 : orderOf x' = 4 := by rw [← Nat.card_zpowers]; exact cX
    have x4 : x' ^ 4 = 1 := o4 ▸ pow_orderOf_eq_one x'
    have x2 : x' ^ 2 ≠ 1 := fun h => by
      have := orderOf_le_of_pow_eq_one (by norm_num) h
      omega
    have x1 : x' ≠ 1 := fun h => x2 (by rw [h, one_pow])
    have Xn : X.Normal := by
      apply normal_of_index_eq_two
      have := X.card_mul_index
      rw [cX, H8] at this; omega
    have mem : b * x' * b⁻¹ ∈ X := Xn.conj_mem x' (mem_zpowers _) b
    have ord : orderOf (b * x' * b⁻¹) = 4 := by
      rw [← MulAut.conj_apply, MulEquiv.orderOf_eq, o4]
    have cases : b * x' * b⁻¹ = x' ∨ b * x' * b⁻¹ = x' ^ 3 := by
      have fo : IsOfFinOrder x' := orderOf_pos_iff.1 (by omega)
      classical
      rw [fo.mem_zpowers_iff_mem_range_orderOf, o4] at mem
      obtain ⟨j, hj, e⟩ := Finset.mem_image.1 mem
      rw [Finset.mem_range] at hj
      interval_cases j
      · rw [← e, pow_zero, orderOf_one] at ord; omega
      · left; rw [← e, pow_one]
      · have : (x' ^ 2) ^ 2 = 1 := by rw [← pow_mul]; exact x4
        have := orderOf_le_of_pow_eq_one (by norm_num) this
        rw [e, ord] at this; omega
      · right; exact e.symm
    rcases cases with h | h
    · apply bX
      exfalso
      apply nx
      have com : b * x' = x' * b := by
        calc b * x' = b * x' * b⁻¹ * b := by group
          _ = x' * b := by rw [h]
      have cj : x' * b * x'⁻¹ = b := by rw [← com, mul_inv_cancel_right]
      rw [mem_normalizer_iff]
      intro y
      constructor
      · intro hy
        rcases Bset y hy with rfl | rfl
        · simp
        · rw [cj]; exact hy
      · intro hy
        rcases Bset _ hy with h' | h'
        · rw [conj_eq_one_iff.1 h']; exact one_mem _
        · have : y = b := (MulAut.conj x').injective (h'.trans cj.symm)
          rw [this]; exact bB
    · -- dihedral case
      have h' : b * x' * b = x' ^ 3 := by rw [binv] at h; exact h
      have sqbx : (b * x') ^ 2 = 1 := by
        rw [sq]
        calc b * x' * (b * x') = (b * x' * b) * x' := by group
          _ = x' ^ 4 := by rw [h', ← pow_succ]
          _ = 1 := x4
      let Y := zpowers (b * x')
      have Yset : ∀ y ∈ Y, y = 1 ∨ y = b * x' := by
        intro y hy
        obtain ⟨j, rfl⟩ := mem_zpowers_iff.1 hy
        rcases Int.even_or_odd' j with ⟨i, rfl | rfl⟩
        · left
          rw [zpow_mul, zpow_ofNat, sqbx, one_zpow]
        · right
          rw [zpow_add, zpow_mul, zpow_ofNat, sqbx, one_zpow, one_mul, zpow_one]
      have hs := coe_sup_of_perm (hB' Y)
      have xm : x' ∈ B' ⊔ Y := by
        have : x' = b * (b * x') := by rw [← mul_assoc, bb, one_mul]
        rw [this]
        exact mul_mem (Subgroup.mem_sup_left bB) (Subgroup.mem_sup_right (mem_zpowers _))
      have x2m : x' ^ 2 ∈ ((B' ⊔ Y : Subgroup H) : Set H) := pow_mem xm 2
      rw [hs] at x2m
      obtain ⟨c, hc', d, hd, e⟩ := x2m
      change c * d = x' ^ 2 at e
      rcases Bset c hc' with hc1 | hc1 <;> rcases Yset d hd with hd1 | hd1 <;> rw [hc1, hd1] at e
      · rw [one_mul] at e; exact x2 e.symm
      · rw [one_mul] at e
        have : b = x' := by
          rw [sq] at e
          exact mul_right_cancel e
        exact bX (this ▸ mem_zpowers _)
      · rw [mul_one] at e
        exact bX (e ▸ pow_mem (mem_zpowers _) 2)
      · rw [← mul_assoc, bb, one_mul, sq] at e
        exact x1 (mul_left_cancel (a := x') (by rw [mul_one]; exact e.symm))

/-- The group of the maps `t ↦ u t + v` of `ℤ/8` with `u ∈ {1, 5}`: `(v, j)` is `t ↦ 5^j t + v`. -/
def Maf : Type := ZMod 8 × ZMod 2

instance : DecidableEq Maf := inferInstanceAs (DecidableEq (ZMod 8 × ZMod 2))
instance : Fintype Maf := inferInstanceAs (Fintype (ZMod 8 × ZMod 2))

def mu (j : ZMod 2) : ZMod 8 := if j = 0 then 1 else 5

instance : Mul Maf := ⟨fun x y => (x.1 + mu x.2 * y.1, x.2 + y.2)⟩
instance : One Maf := ⟨((0 : ZMod 8), (0 : ZMod 2))⟩
instance : Inv Maf := ⟨fun x => (-(mu x.2 * x.1), x.2)⟩

instance : Group Maf :=
  Group.ofLeftAxioms
    (show ∀ a b c : Maf, a * b * c = a * (b * c) by
      have mm : ∀ i j : ZMod 2, mu (i + j) = mu i * mu j := by decide
      intro a b c
      refine Prod.ext ?_ (add_assoc a.2 b.2 c.2)
      show a.1 + mu a.2 * b.1 + mu (a.2 + b.2) * c.1 = a.1 + mu a.2 * (b.1 + mu b.2 * c.1)
      rw [mm]; ring)
    (by decide) (by decide)

def maps (x : Maf) : ZMod 8 → ZMod 8 := fun t => mu x.2 * t + x.1

def toPerm : Maf →* Perm (ZMod 8) where
  toFun x :=
    { toFun := maps x
      invFun := maps x⁻¹
      left_inv := by
        have : ∀ (x : Maf) (t : ZMod 8), maps x⁻¹ (maps x t) = t := by decide
        exact this x
      right_inv := by
        have : ∀ (x : Maf) (t : ZMod 8), maps x (maps x⁻¹ t) = t := by decide
        exact this x }
  map_one' := by
    apply Equiv.ext
    have : ∀ t : ZMod 8, maps 1 t = t := by decide
    exact this
  map_mul' x y := by
    apply Equiv.ext
    have : ∀ (x y : Maf) (t : ZMod 8), maps (x * y) t = maps x (maps y t) := by decide
    exact this x y

theorem maf_permute (x y : Maf) : ∃ i < 8, ∃ j < 8, y * x = x ^ i * y ^ j := by
  revert x y; decide

theorem maf_all_permute (X Y : Subgroup Maf) :
    (X : Set Maf) * (Y : Set Maf) = (Y : Set Maf) * (X : Set Maf) := by
  have key : ∀ X Y : Subgroup Maf, (Y : Set Maf) * (X : Set Maf) ⊆ (X : Set Maf) * (Y : Set Maf) := by
    rintro X Y _ ⟨y, hy, x, hx, rfl⟩
    obtain ⟨i, -, j, -, e⟩ := maf_permute x y
    exact ⟨x ^ i, pow_mem hx i, y ^ j, pow_mem hy j, e.symm⟩
  exact Set.Subset.antisymm (key Y X) (key X Y)

def ma : Maf := ((1 : ZMod 8), (0 : ZMod 2))

def mb : Maf := ((0 : ZMod 8), (1 : ZMod 2))

/-- grp.cosets.false-permutable-is-normal.witness -/
theorem permutableNotNormal :
    (let a : Maf := ma;
     let b : Maf := mb;
     let B := zpowers b;
     Function.Injective toPerm ∧
     (∀ f : Perm (ZMod 8), f ∈ toPerm.range ↔
        ∃ u : ZMod 8, (u = 1 ∨ u = 5) ∧ ∃ v : ZMod 8, ∀ t, f t = u * t + v) ∧
     (∀ t, toPerm a t = t + 1) ∧ (∀ t, toPerm b t = 5 * t) ∧
     Nat.card Maf = 16 ∧ orderOf a = 8 ∧ orderOf b = 2 ∧
     b * a * b⁻¹ = a ^ 5 ∧ (∀ t, toPerm (b * a * b⁻¹) t = t + 5) ∧
     (∀ x : Maf, ∃ i < 8, ∃ j < 2, x = a ^ i * b ^ j) ∧
     (B : Set Maf) = {1, b} ∧
     a * b * a⁻¹ = a ^ 4 * b ∧ (∀ t, toPerm (a ^ 4 * b) t = 5 * t + 4) ∧ a ^ 4 * b ∉ B ∧
     ¬ B.Normal ∧
     (∀ X : Subgroup Maf, (B : Set Maf) * (X : Set Maf) = (X : Set Maf) * (B : Set Maf)) ∧
     (∀ X Y : Subgroup Maf, (X : Set Maf) * (Y : Set Maf) = (Y : Set Maf) * (X : Set Maf)) ∧
     a • (B : Set Maf) = {a, a * b} ∧ MulOpposite.op a • (B : Set Maf) = {a, b * a} ∧
     b * a = a ^ 5 * b ∧ a • (B : Set Maf) ≠ MulOpposite.op a • (B : Set Maf) ∧
     (zpowers a : Set Maf) * (B : Set Maf) = Set.univ ∧
     (B : Set Maf) * (zpowers a : Set Maf) = Set.univ) ∧
    (¬ ∀ (G : Type) [Group G] (B : Subgroup G),
        (∀ X : Subgroup G, (B : Set G) * (X : Set G) = (X : Set G) * (B : Set G)) → B.Normal) ∧
    (∀ (G : Type*) [CommGroup G] (B : Subgroup G), B.Normal) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 16 → ∀ B : Subgroup G,
        (∀ X : Subgroup G, (B : Set G) * (X : Set G) = (X : Set G) * (B : Set G)) → B.Normal) ∧
    (∀ (G : Type*) [Group G] [Finite G] (B : Subgroup G),
        (∀ X : Subgroup G, (B : Set G) * (X : Set G) = (X : Set G) * (B : Set G)) →
        B.IsSubnormal) := by
  have W : ∀ a b : Maf, a = ma → b = mb →
      orderOf b = 2 ∧ (zpowers b : Set Maf) = {1, b} ∧ ¬ (zpowers b).Normal := by
    intro a b ha hb
    have ob : orderOf b = 2 := orderOf_eq_prime (by subst hb; decide) (by subst hb; decide)
    have set : (zpowers b : Set Maf) = {1, b} := by
      ext y
      rw [SetLike.mem_coe, mem_zpowers_iff_mem_range_orderOf, ob]
      simp [Finset.range_add_one]
      tauto
    refine ⟨ob, set, fun h => ?_⟩
    have := h.conj_mem b (mem_zpowers b) a
    rw [← SetLike.mem_coe, set] at this
    have key : ¬ (a * b * a⁻¹ = 1 ∨ a * b * a⁻¹ = b) := by subst ha hb; decide
    exact key this
  refine ⟨?_, ?_, fun G _ B => inferInstance, fun G _ _ h B hB => perm_normal_small h B hB,
    fun G _ _ B hB => perm_subnormal _ G rfl B hB⟩
  · intro a b B
    have ea : a = ma := rfl
    have eb : b = mb := rfl
    obtain ⟨ob, set, nn⟩ := W a b rfl rfl
    have inj : Function.Injective toPerm := by
      intro x y h
      have key : ∀ x y : Maf, (∀ t, maps x t = maps y t) → x = y := by decide
      exact key x y (fun t => Equiv.congr_fun h t)
    have oa : orderOf a = 8 :=
      orderOf_eq_prime_pow (p := 2) (n := 2) (by decide) (by decide)
    have nm : a ^ 4 * b ∉ B := by
      rw [← SetLike.mem_coe, set]
      have key : ¬ (a ^ 4 * b = 1 ∨ a ^ 4 * b = b) := by decide
      exact key
    have l : a • (B : Set Maf) = {a, a * b} := by
      rw [show (B : Set Maf) = {1, b} from set, Set.smul_set_insert, Set.smul_set_singleton]
      simp
    have r : MulOpposite.op a • (B : Set Maf) = {a, b * a} := by
      rw [show (B : Set Maf) = {1, b} from set, Set.smul_set_insert, Set.smul_set_singleton]
      simp
    have top : ∀ x : Maf, ∃ i < 8, ∃ j < 2, x = a ^ i * b ^ j := by
      have key : ∀ x : Maf, ∃ i < 8, ∃ j < 2, x = a ^ i * b ^ j := by decide
      exact key
    have u1 : (zpowers a : Set Maf) * (B : Set Maf) = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro x
      obtain ⟨i, -, j, -, e⟩ := top x
      exact ⟨a ^ i, pow_mem (mem_zpowers a) i, b ^ j, pow_mem (mem_zpowers b) j, e.symm⟩
    refine ⟨inj, ?_, by decide, by decide, ?_, oa, ob, by decide, by decide, top, set, by decide,
      by decide, nm, nn, fun X => maf_all_permute B X, maf_all_permute, l, r, by decide, ?_, u1,
      by rw [maf_all_permute]; exact u1⟩
    · intro f
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨mu x.2, ?_, x.1, fun t => rfl⟩
        have : ∀ j : ZMod 2, mu j = 1 ∨ mu j = 5 := by decide
        exact this _
      · rintro ⟨u, hu, v, h⟩
        rcases hu with rfl | rfl
        · refine ⟨((v, (0 : ZMod 2)) : Maf), Equiv.ext fun t => ?_⟩
          rw [h]; rfl
        · refine ⟨((v, (1 : ZMod 2)) : Maf), Equiv.ext fun t => ?_⟩
          rw [h]; rfl
    · show Nat.card (ZMod 8 × ZMod 2) = 16
      simp
    · rw [l, r]
      intro h
      have : a * b ∈ ({a, b * a} : Set Maf) := h ▸ Set.mem_insert_of_mem _ rfl
      have key : ¬ (a * b = a ∨ a * b = b * a) := by decide
      exact key this
  · intro h
    obtain ⟨-, -, nn⟩ := W _ _ rfl rfl
    exact nn (h Maf (zpowers mb) (fun X => maf_all_permute _ X))

/-! ## Subgroup lattices of cyclic groups -/

/-- The divisors of `n`, ordered by divisibility. -/
def Dv (n : ℕ) : Type := {d : ℕ // d ∣ n}

instance (n : ℕ) : PartialOrder (Dv n) where
  le a b := a.1 ∣ b.1
  le_refl a := dvd_rfl
  le_trans _ _ _ := Nat.dvd_trans
  le_antisymm _ _ h k := Subtype.ext (Nat.dvd_antisymm h k)

instance (n : ℕ) : OrderBot (Dv n) where
  bot := ⟨1, one_dvd _⟩
  bot_le a := one_dvd a.1

abbrev Cy (n : ℕ) : Type := Multiplicative (ZMod n)

theorem sub_le_iff {n : ℕ} [NeZero n] (H K : Subgroup (Cy n)) :
    H ≤ K ↔ Nat.card H ∣ Nat.card K := by
  refine ⟨card_dvd_of_le, fun h => ?_⟩
  have eq : ∀ L : Subgroup (Cy n), (L : Set (Cy n)) = {x | x ^ Nat.card L = 1} := by
    intro L
    classical
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · intro x hx
      have : (⟨x, hx⟩ : L) ^ Nat.card L = 1 := pow_card_eq_one'
      exact congrArg Subtype.val this
    · have := IsCyclic.card_pow_eq_one_le (α := Cy n) (n := Nat.card L) Nat.card_pos
      have e : ({x : Cy n | x ^ Nat.card L = 1}) =
          ↑(Finset.univ.filter fun x : Cy n => x ^ Nat.card L = 1) := by ext; simp
      rw [e, Set.ncard_coe_finset]
      exact this
  intro x hx
  rw [← SetLike.mem_coe, eq] at hx ⊢
  obtain ⟨k, hk⟩ := h
  simp only [Set.mem_setOf_eq] at hx ⊢
  rw [hk, pow_mul, hx, one_pow]

theorem lattice_cyclic (n : ℕ) [NeZero n] : Nonempty (Subgroup (Cy n) ≃o Dv n) := by
  have cn : Nat.card (Cy n) = n := by
    show Nat.card (ZMod n) = n
    exact Nat.card_zmod n
  have dv : ∀ H : Subgroup (Cy n), Nat.card H ∣ n := fun H => by
    have := card_subgroup_dvd_card H
    rwa [cn] at this
  let f : Subgroup (Cy n) → Dv n := fun H => ⟨Nat.card H, dv H⟩
  have le : ∀ H K, f H ≤ f K ↔ H ≤ K := fun H K => (sub_le_iff H K).symm
  have inj : Function.Injective f := fun H K h =>
    le_antisymm ((le H K).1 h.le) ((le K H).1 h.ge)
  have surj : Function.Surjective f := by
    rintro ⟨d, hd⟩
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Cy n)
    have og : orderOf g = n := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, cn]
    have n0 : n ≠ 0 := NeZero.ne n
    refine ⟨zpowers (g ^ (n / d)), Subtype.ext ?_⟩
    show Nat.card (zpowers (g ^ (n / d))) = d
    rw [Nat.card_zpowers, orderOf_pow_of_dvd, og, Nat.div_div_self hd n0]
    · exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero n0) hd)
        (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero n0))).ne'
    · rw [og]; exact Nat.div_dvd_of_dvd hd
  exact ⟨{ Equiv.ofBijective f ⟨inj, surj⟩ with map_rel_iff' := le _ _ }⟩

/-- An order isomorphism onto `Dv n` from a map with the right divisibility and image. -/
theorem iso_of_map {α : Type*} [PartialOrder α] (n : ℕ) (f : α → ℕ)
    (h1 : ∀ a, f a ∣ n) (h2 : ∀ a b, f a ∣ f b ↔ a ≤ b) (h3 : ∀ d, d ∣ n → ∃ a, f a = d) :
    Nonempty (α ≃o Dv n) := by
  let g : α → Dv n := fun a => ⟨f a, h1 a⟩
  have le : ∀ a b, g a ≤ g b ↔ a ≤ b := h2
  have inj : Function.Injective g := fun a b h =>
    le_antisymm ((le a b).1 h.le) ((le b a).1 h.ge)
  have surj : Function.Surjective g := by
    rintro ⟨d, hd⟩
    obtain ⟨a, ha⟩ := h3 d hd
    exact ⟨a, Subtype.ext ha⟩
  exact ⟨{ Equiv.ofBijective g ⟨inj, surj⟩ with map_rel_iff' := le _ _ }⟩

/-- `D(n)` is the product of the chains of the exponents. -/
theorem dv_pi (n : ℕ) (hn : n ≠ 0) :
    Nonempty (((p : n.primeFactors) → Fin (n.factorization p.1 + 1)) ≃o Dv n) := by
  let f : ((p : n.primeFactors) → Fin (n.factorization p.1 + 1)) → ℕ :=
    fun e => ∏ p : n.primeFactors, p.1 ^ (e p).val
  have f0 : ∀ e, f e ≠ 0 := fun e => Finset.prod_ne_zero_iff.2 fun p _ =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero
  have fac : ∀ e (q : ℕ), (f e).factorization q
      = if h : q ∈ n.primeFactors then (e ⟨q, h⟩).val else 0 := by
    intro e q
    have : (f e).factorization = ∑ p : n.primeFactors, Finsupp.single p.1 (e p).val := by
      show (∏ p : n.primeFactors, p.1 ^ (e p).val).factorization = _
      rw [Nat.factorization_prod (fun p _ =>
        pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero)]
      exact Finset.sum_congr rfl fun p _ =>
        (Nat.prime_of_mem_primeFactors p.2).factorization_pow
    rw [this, Finsupp.finsetSum_apply]
    by_cases h : q ∈ n.primeFactors
    · rw [dif_pos h, Finset.sum_eq_single (⟨q, h⟩ : n.primeFactors)]
      · simp
      · intro p _ hp
        exact Finsupp.single_eq_of_ne (fun e => hp (Subtype.ext e.symm))
      · simp
    · rw [dif_neg h]
      apply Finset.sum_eq_zero
      intro p _
      exact Finsupp.single_eq_of_ne (fun e => h (e ▸ p.2))
  have dvd : ∀ a b, f a ∣ f b ↔ a ≤ b := by
    intro a b
    rw [← Nat.factorization_le_iff_dvd (f0 a) (f0 b)]
    constructor
    · intro h p
      have := h p.1
      rw [fac, fac, dif_pos p.2, dif_pos p.2] at this
      exact this
    · intro h q
      rw [fac, fac]
      split
      · exact h _
      · exact le_rfl
  apply iso_of_map n f ?_ dvd
  · intro d hd
    have d0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn hd
    have le := (Nat.factorization_le_iff_dvd d0 hn).2 hd
    refine ⟨fun p => ⟨d.factorization p.1, Nat.lt_succ_of_le (le p.1)⟩, ?_⟩
    apply Nat.eq_of_factorization_eq (f0 _) d0
    intro q
    rw [fac]
    split
    · rfl
    · rename_i h
      have : n.factorization q = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact h
      have := le q
      omega
  · intro e
    rw [← Nat.factorization_le_iff_dvd (f0 e) hn]
    intro q
    rw [fac]
    split
    · exact Nat.le_of_lt_succ (e _).2
    · exact Nat.zero_le _

/-- The set `C(p)` of the converse: elements other than `1` whose only atom is `a`. -/
def Cset {α : Type*} [PartialOrder α] [OrderBot α] (a : α) : Set α :=
  {d | d ≠ ⊥ ∧ ∀ b, IsAtom b → b ≤ d → b = a}

theorem cset_image {α β : Type*} [PartialOrder α] [OrderBot α] [PartialOrder β] [OrderBot β]
    (φ : α ≃o β) (a : α) : φ '' Cset a = Cset (φ a) := by
  ext d
  obtain ⟨c, rfl⟩ := φ.surjective d
  rw [φ.injective.mem_set_image]
  unfold Cset
  simp only [Set.mem_setOf_eq]
  refine and_congr (by rw [Ne, Ne, ← map_bot φ, φ.injective.eq_iff]) ?_
  constructor
  · intro h b hb hbd
    obtain ⟨b', rfl⟩ := φ.surjective b
    rw [h b' ((φ.isAtom_iff b').1 hb) (φ.le_iff_le.1 hbd)]
  · intro h b hb hbd
    exact φ.injective (h (φ b) ((φ.isAtom_iff b).2 hb) (φ.le_iff_le.2 hbd))

theorem atom_iff {n : ℕ} (d : Dv n) : IsAtom d ↔ d.1.Prime := by
  constructor
  · intro h
    have h1 : d.1 ≠ 1 := fun e => h.1 (Subtype.ext e)
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
    let q : Dv n := ⟨p, hpd.trans d.2⟩
    have qd : q ≤ d := hpd
    rcases h.le_iff.1 qd with e | e
    · exact absurd (congrArg Subtype.val e) hp.ne_one
    · rw [← e]; exact hp
  · intro h
    refine ⟨fun e => h.ne_one (congrArg Subtype.val e), fun b hb => ?_⟩
    have hb' : b.1 ∣ d.1 ∧ b ≠ d := ⟨hb.le, hb.ne⟩
    rcases (Nat.dvd_prime h).1 hb'.1 with e | e
    · exact Subtype.ext e
    · exact absurd (Subtype.ext e) hb'.2

theorem cset_card {n : ℕ} (hn : n ≠ 0) (a : Dv n) (ha : a.1.Prime) :
    (Cset a).ncard = n.factorization a.1 := by
  set p := a.1 with hp
  have vinj : Function.Injective (fun d : Dv n => d.1) := fun _ _ h => Subtype.ext h
  have img : (fun d : Dv n => d.1) '' Cset a
      = (fun k => p ^ k) '' Set.Icc 1 (n.factorization p) := by
    ext d
    constructor
    · rintro ⟨x, ⟨x1, x2⟩, rfl⟩
      have x0 : x.1 ≠ 0 := ne_zero_of_dvd_ne_zero hn x.2
      have only : ∀ q, q.Prime → q ∣ x.1 → q = p := by
        intro q hq hqx
        have := x2 ⟨q, hqx.trans x.2⟩ ((atom_iff _).2 hq) hqx
        exact congrArg Subtype.val this
      have e := Nat.eq_prime_pow_of_unique_prime_dvd x0 (fun {q} hq hqx => only q hq hqx)
      refine ⟨x.1.primeFactorsList.length, ⟨?_, ?_⟩, e.symm⟩
      · rcases Nat.eq_zero_or_pos x.1.primeFactorsList.length with h | h
        · rw [h, pow_zero] at e; exact absurd (Subtype.ext e) x1
        · exact h
      · exact (ha.pow_dvd_iff_le_factorization hn).1 (e ▸ x.2)
    · rintro ⟨k, ⟨k1, k2⟩, rfl⟩
      have kd : p ^ k ∣ n := (ha.pow_dvd_iff_le_factorization hn).2 k2
      refine ⟨⟨p ^ k, kd⟩, ⟨?_, ?_⟩, rfl⟩
      · intro e
        have : p ^ k = 1 := congrArg Subtype.val e
        have := Nat.one_lt_pow (by omega : k ≠ 0) ha.one_lt
        omega
      · intro b hb hbd
        have bp := (atom_iff b).1 hb
        have : b.1 ∣ p ^ k := hbd
        exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq bp ha).1 (bp.dvd_of_dvd_pow this))
  have := congrArg Set.ncard img
  rw [Set.ncard_image_of_injective _ vinj,
    Set.ncard_image_of_injective _ (Nat.pow_right_injective ha.two_le)] at this
  rw [show (Cset a).ncard = _ from this, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
  omega

/-- The exponents of `m` and `n` agree after reordering the primes. -/
def SameExp (m n : ℕ) : Prop :=
  ∃ σ : m.primeFactors ≃ n.primeFactors, ∀ p, n.factorization (σ p).1 = m.factorization p.1

theorem iso_iff_sameExp (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
    Nonempty (Dv m ≃o Dv n) ↔ SameExp m n := by
  constructor
  · rintro ⟨φ⟩
    have pm : ∀ p : m.primeFactors, p.1 ∣ m := fun p => Nat.dvd_of_mem_primeFactors p.2
    let am : m.primeFactors → Dv m := fun p => ⟨p.1, pm p⟩
    have hat : ∀ p, IsAtom (am p) := fun p =>
      (atom_iff _).2 (Nat.prime_of_mem_primeFactors p.2)
    have im : ∀ p, (φ (am p)).1.Prime := fun p => (atom_iff _).1 ((φ.isAtom_iff _).2 (hat p))
    let σ : m.primeFactors → n.primeFactors := fun p =>
      ⟨(φ (am p)).1, Nat.mem_primeFactors.2 ⟨im p, (φ (am p)).2, hn⟩⟩
    have inj : Function.Injective σ := by
      intro p q h
      have h' : (φ (am p)).1 = (φ (am q)).1 := congrArg (fun z : n.primeFactors => z.1) h
      have := φ.injective (Subtype.ext h')
      have v : (am p).1 = (am q).1 := congrArg (fun z : Dv m => z.1) this
      exact Subtype.ext v
    have surj : Function.Surjective σ := by
      intro q
      let b : Dv n := ⟨q.1, Nat.dvd_of_mem_primeFactors q.2⟩
      have hb : IsAtom b := (atom_iff _).2 (Nat.prime_of_mem_primeFactors q.2)
      have ha : IsAtom (φ.symm b) := (φ.symm.isAtom_iff _).2 hb
      have hp := (atom_iff _).1 ha
      refine ⟨⟨(φ.symm b).1, Nat.mem_primeFactors.2 ⟨hp, (φ.symm b).2, hm⟩⟩, Subtype.ext ?_⟩
      show (φ (φ.symm b)).1 = q.1
      rw [φ.apply_symm_apply]
    refine ⟨Equiv.ofBijective σ ⟨inj, surj⟩, fun p => ?_⟩
    show n.factorization (φ (am p)).1 = m.factorization p.1
    rw [← cset_card hn _ (im p), ← cset_image φ, Set.ncard_image_of_injective _ φ.injective,
      cset_card hm _ (Nat.prime_of_mem_primeFactors p.2)]
  · rintro ⟨σ, hσ⟩
    obtain ⟨em⟩ := dv_pi m hm
    obtain ⟨en⟩ := dv_pi n hn
    let c : ∀ p : m.primeFactors,
        Fin (m.factorization p.1 + 1) ≃o Fin (n.factorization (σ p).1 + 1) :=
      fun p => Fin.castOrderIso (by rw [hσ])
    let r : ((p : m.primeFactors) → Fin (m.factorization p.1 + 1)) ≃o
        ((q : n.primeFactors) → Fin (n.factorization q.1 + 1)) :=
      { toEquiv := Equiv.piCongr σ (fun p => (c p).toEquiv)
        map_rel_iff' := by
          intro a b
          constructor
          · intro h p
            have := h (σ p)
            rw [Equiv.piCongr_apply_apply, Equiv.piCongr_apply_apply] at this
            exact (c p).le_iff_le.1 this
          · intro h q
            obtain ⟨p, rfl⟩ := σ.surjective q
            rw [Equiv.piCongr_apply_apply, Equiv.piCongr_apply_apply]
            exact (c p).le_iff_le.2 (h p) }
    exact ⟨em.symm.trans (r.trans en)⟩

theorem dv_distrib (n : ℕ) [NeZero n] (a b c : Subgroup (Cy n)) :
    a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) := by
  obtain ⟨e1⟩ := lattice_cyclic n
  obtain ⟨e2⟩ := dv_pi n (NeZero.ne n)
  let e := e1.trans e2.symm
  apply e.injective
  simp only [OrderIso.map_inf, OrderIso.map_sup]
  exact inf_sup_left _ _ _

/-- x.grp.foundations.subgroups-of-cyclic.15.solution -/
theorem subgroupDiagrams :
    (∀ (n : ℕ) [NeZero n], Nonempty (Subgroup (Cy n) ≃o Dv n)) ∧
    (Nonempty (Fin 3 × Fin 2 ≃o Dv 12) ∧ Nonempty (Fin 3 × Fin 2 ≃o Dv 18) ∧
     Nonempty (Fin 4 ≃o Dv 8) ∧ Nonempty (Fin 4 ≃o Dv 27) ∧
     Nonempty (Fin 2 × Fin 2 ≃o Dv 6) ∧ Nonempty (Fin 2 × Fin 2 ≃o Dv 10)) ∧
    (Nonempty (Subgroup (Cy 12) ≃o Subgroup (Cy 18)) ∧
     Nonempty (Subgroup (Cy 8) ≃o Subgroup (Cy 27)) ∧
     Nonempty (Subgroup (Cy 6) ≃o Subgroup (Cy 10))) ∧
    (∀ (m n : ℕ) [NeZero m] [NeZero n],
        Nonempty (Subgroup (Cy m) ≃o Subgroup (Cy n)) ↔ SameExp m n) ∧
    (Nonempty (Fin 4 × Fin 3 ≃o Dv 72) ∧ Nonempty (Fin 4 × Fin 3 ≃o Dv 200) ∧
     Nat.card (Dv 72) = 12 ∧ Nat.card (Dv 200) = 12 ∧
     Nonempty (Fin 4 × Fin 2 ≃o Dv 24) ∧ Nonempty (Fin 2 × Fin 2 × Fin 2 ≃o Dv 30) ∧
     Nat.card (Dv 24) = 8 ∧ Nat.card (Dv 30) = 8 ∧
     {d : Dv 24 | ⊥ ⋖ d}.ncard = 2 ∧ {d : Dv 30 | ⊥ ⋖ d}.ncard = 3 ∧
     ¬ Nonempty (Dv 24 ≃o Dv 30)) ∧
    (Nonempty (Subgroup (Cy 12) ≃o Subgroup (Cy 18)) ∧
     ¬ Nonempty (Cy 12 ≃* Cy 18) ∧ Nonempty (Fin 2 ≃o Subgroup (Cy 2)) ∧
     Nonempty (Fin 2 ≃o Subgroup (Cy 3)) ∧ ¬ Nonempty (Cy 2 ≃* Cy 3)) ∧
    (∀ (n : ℕ) [NeZero n],
        Nat.card (Subgroup (Cy n)) = ∏ p ∈ n.primeFactors, (n.factorization p + 1)) ∧
    (∀ (n : ℕ) [NeZero n],
        ((∀ a b : Subgroup (Cy n), a ≤ b ∨ b ≤ a) ↔ ∃ p k : ℕ, p.Prime ∧ n = p ^ k)) ∧
    (∀ (n : ℕ) [NeZero n],
        ((∃ α : Type, Nonempty (Subgroup (Cy n) ≃o Set α)) ↔ Squarefree n)) ∧
    (∀ (n : ℕ) [NeZero n] (a b c : Subgroup (Cy n)), a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)) ∧
    (∃ a b c : Subgroup (Multiplicative (ZMod 2 × ZMod 2)),
        a ⊓ (b ⊔ c) ≠ (a ⊓ b) ⊔ (a ⊓ c)) := by
  have two : ∀ (i j p q n : ℕ), p ^ i * q ^ j = n →
      (∀ a b : Fin (i + 1) × Fin (j + 1),
        p ^ a.1.val * q ^ a.2.val ∣ p ^ b.1.val * q ^ b.2.val ↔ a ≤ b) →
      (∀ d ∈ n.divisors, ∃ a : Fin (i + 1) × Fin (j + 1), p ^ a.1.val * q ^ a.2.val = d) →
      n ≠ 0 → Nonempty (Fin (i + 1) × Fin (j + 1) ≃o Dv n) := by
    intro i j p q n h h2 h3 n0
    refine iso_of_map n (fun a => p ^ a.1.val * q ^ a.2.val) (fun a => ?_) h2
      (fun d hd => h3 d (Nat.mem_divisors.2 ⟨hd, n0⟩))
    rw [← h]
    exact mul_dvd_mul (pow_dvd_pow _ (Nat.le_of_lt_succ a.1.2))
      (pow_dvd_pow _ (Nat.le_of_lt_succ a.2.2))
  have one : ∀ (i p n : ℕ), p ^ i = n →
      (∀ a b : Fin (i + 1), p ^ a.val ∣ p ^ b.val ↔ a ≤ b) →
      (∀ d ∈ n.divisors, ∃ a : Fin (i + 1), p ^ a.val = d) →
      n ≠ 0 → Nonempty (Fin (i + 1) ≃o Dv n) := by
    intro i p n h h2 h3 n0
    refine iso_of_map n (fun a => p ^ a.val) (fun a => ?_) h2
      (fun d hd => h3 d (Nat.mem_divisors.2 ⟨hd, n0⟩))
    rw [← h]
    exact pow_dvd_pow _ (Nat.le_of_lt_succ a.2)
  have i12 : Nonempty (Fin 3 × Fin 2 ≃o Dv 12) :=
    two 2 1 2 3 12 (by norm_num) (by decide) (by decide) (by norm_num)
  have i18 : Nonempty (Fin 3 × Fin 2 ≃o Dv 18) :=
    two 2 1 3 2 18 (by norm_num) (by decide) (by decide) (by norm_num)
  have i8 : Nonempty (Fin 4 ≃o Dv 8) := one 3 2 8 (by norm_num) (by decide) (by decide) (by norm_num)
  have i27 : Nonempty (Fin 4 ≃o Dv 27) :=
    one 3 3 27 (by norm_num) (by decide) (by decide) (by norm_num)
  have i6 : Nonempty (Fin 2 × Fin 2 ≃o Dv 6) :=
    two 1 1 2 3 6 (by norm_num) (by decide) (by decide) (by norm_num)
  have i10 : Nonempty (Fin 2 × Fin 2 ≃o Dv 10) :=
    two 1 1 2 5 10 (by norm_num) (by decide) (by decide) (by norm_num)
  have via : ∀ (α : Type) [PartialOrder α] (m n : ℕ) [NeZero m] [NeZero n],
      Nonempty (α ≃o Dv m) → Nonempty (α ≃o Dv n) →
      Nonempty (Subgroup (Cy m) ≃o Subgroup (Cy n)) := by
    intro α _ m n _ _ ⟨f⟩ ⟨g⟩
    obtain ⟨a⟩ := lattice_cyclic m
    obtain ⟨b⟩ := lattice_cyclic n
    exact ⟨a.trans (f.symm.trans (g.trans b.symm))⟩
  have s1218 := via _ 12 18 i12 i18
  have crit : ∀ (m n : ℕ) [NeZero m] [NeZero n],
      Nonempty (Subgroup (Cy m) ≃o Subgroup (Cy n)) ↔ SameExp m n := by
    intro m n _ _
    rw [← iso_iff_sameExp m n (NeZero.ne m) (NeZero.ne n)]
    obtain ⟨a⟩ := lattice_cyclic m
    obtain ⟨b⟩ := lattice_cyclic n
    exact ⟨fun ⟨e⟩ => ⟨a.symm.trans (e.trans b)⟩, fun ⟨e⟩ => ⟨a.trans (e.trans b.symm)⟩⟩
  have card : ∀ n : ℕ, Nat.card (Dv n) = Nat.card {d : ℕ // d ∣ n} := fun _ => rfl
  have cd : ∀ n : ℕ, n ≠ 0 → Nat.card (Dv n) = n.divisors.card := by
    intro n n0
    rw [card, ← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun d => by simp [n0])
  have atoms : ∀ n : ℕ, n ≠ 0 → {d : Dv n | ⊥ ⋖ d}.ncard = n.primeFactors.card := by
    intro n n0
    have vinj : Function.Injective (fun d : Dv n => d.1) := fun _ _ h => Subtype.ext h
    have e : (fun d : Dv n => d.1) '' {d : Dv n | ⊥ ⋖ d} = (n.primeFactors : Set ℕ) := by
      ext p
      constructor
      · rintro ⟨d, hd, rfl⟩
        have : IsAtom (show Dv n from d) := bot_covBy_iff.1 hd
        exact Nat.mem_primeFactors.2 ⟨(atom_iff _).1 this, d.2, n0⟩
      · intro hp
        obtain ⟨hp, hd, -⟩ := Nat.mem_primeFactors.1 hp
        exact ⟨⟨p, hd⟩, bot_covBy_iff.2 ((atom_iff (⟨p, hd⟩ : Dv n)).2 hp), rfl⟩
    have := congrArg Set.ncard e
    rw [Set.ncard_image_of_injective _ vinj, Set.ncard_coe_finset] at this
    exact this
  have a24 : {d : Dv 24 | ⊥ ⋖ d}.ncard = 2 := by
    rw [atoms 24 (by norm_num), show (24 : ℕ).primeFactors = {2, 3} by
      rw [show (24 : ℕ) = 2 ^ 3 * 3 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
        Nat.Prime.primeFactors Nat.prime_three]; rfl]
    rfl
  have a30 : {d : Dv 30 | ⊥ ⋖ d}.ncard = 3 := by
    rw [atoms 30 (by norm_num), show (30 : ℕ).primeFactors = {2, 3, 5} by
      rw [show (30 : ℕ) = 2 * 3 * 5 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors Nat.prime_three,
        Nat.Prime.primeFactors Nat.prime_five]; rfl]
    rfl
  have n2430 : ¬ Nonempty (Dv 24 ≃o Dv 30) := by
    rintro ⟨e⟩
    have : e '' {d : Dv 24 | ⊥ ⋖ d} = {d : Dv 30 | ⊥ ⋖ d} := by
      ext d
      obtain ⟨c, rfl⟩ := e.surjective d
      rw [e.injective.mem_set_image]
      simp only [Set.mem_setOf_eq, bot_covBy_iff, e.isAtom_iff]
    have := congrArg Set.ncard this
    rw [Set.ncard_image_of_injective _ e.injective, a24, a30] at this
    omega
  have chain2 : ∀ p : ℕ, p.Prime → ∀ [NeZero p], Nonempty (Fin 2 ≃o Subgroup (Cy p)) := by
    intro p hp _
    obtain ⟨a⟩ := lattice_cyclic p
    have : Nonempty (Fin 2 ≃o Dv p) := by
      refine iso_of_map p (fun i => p ^ i.val) (fun i => ?_) (fun i j => ?_) (fun d hd => ?_)
      · have : i.val ≤ 1 := by omega
        simpa using pow_dvd_pow p this
      · rw [Nat.pow_dvd_pow_iff_le_right hp.one_lt]; rfl
      · rcases (Nat.dvd_prime hp).1 hd with rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
    obtain ⟨b⟩ := this
    exact ⟨b.trans a.symm⟩
  have noiso : ∀ m n : ℕ, m ≠ n → ¬ Nonempty (Cy m ≃* Cy n) := by
    rintro m n h ⟨e⟩
    have := Nat.card_congr e.toEquiv
    change Nat.card (ZMod m) = Nat.card (ZMod n) at this
    rw [Nat.card_zmod, Nat.card_zmod] at this
    exact h this
  refine ⟨fun n _ => lattice_cyclic n, ⟨i12, i18, i8, i27, i6, i10⟩,
    ⟨s1218, via _ 8 27 i8 i27, via _ 6 10 i6 i10⟩, crit, ?_,
    ⟨s1218, noiso 12 18 (by norm_num), chain2 2 Nat.prime_two, chain2 3 Nat.prime_three,
      noiso 2 3 (by norm_num)⟩, ?_, ?_, ?_, fun n _ => dv_distrib n, ?_⟩
  · exact ⟨two 3 2 2 3 72 (by norm_num) (by decide) (by decide) (by norm_num),
      two 3 2 2 5 200 (by norm_num) (by decide) (by decide) (by norm_num),
      by rw [cd 72 (by norm_num)]; decide, by rw [cd 200 (by norm_num)]; decide,
      two 3 1 2 3 24 (by norm_num) (by decide) (by decide) (by norm_num),
      iso_of_map 30 (fun a : Fin 2 × Fin 2 × Fin 2 => 2 ^ a.1.val * 3 ^ a.2.1.val * 5 ^ a.2.2.val)
        (by decide) (by decide) (fun d hd => by
          have : ∀ d ∈ (30 : ℕ).divisors, ∃ a : Fin 2 × Fin 2 × Fin 2,
              2 ^ a.1.val * 3 ^ a.2.1.val * 5 ^ a.2.2.val = d := by decide
          exact this d (Nat.mem_divisors.2 ⟨hd, by norm_num⟩)),
      by rw [cd 24 (by norm_num)]; decide, by rw [cd 30 (by norm_num)]; decide, a24, a30, n2430⟩
  · intro n _
    have n0 := NeZero.ne n
    obtain ⟨a⟩ := lattice_cyclic n
    rw [Nat.card_congr a.toEquiv, cd n n0, Nat.card_divisors n0]
  · intro n _
    have n0 := NeZero.ne n
    obtain ⟨a⟩ := lattice_cyclic n
    have tr : (∀ x y : Subgroup (Cy n), x ≤ y ∨ y ≤ x) ↔ ∀ x y : Dv n, x ≤ y ∨ y ≤ x := by
      constructor
      · intro h x y
        have := h (a.symm x) (a.symm y)
        simpa using this
      · intro h x y
        have := h (a x) (a y)
        simpa using this
    rw [tr]
    constructor
    · intro h
      by_cases h1 : n = 1
      · exact ⟨2, 0, Nat.prime_two, by simp [h1]⟩
      obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
      refine ⟨p, n.primeFactorsList.length, hp,
        Nat.eq_prime_pow_of_unique_prime_dvd n0 (fun {q} hq hqn => ?_)⟩
      rcases h ⟨q, hqn⟩ ⟨p, hpn⟩ with c | c
      · exact (Nat.prime_dvd_prime_iff_eq hq hp).1 c
      · exact ((Nat.prime_dvd_prime_iff_eq hp hq).1 c).symm
    · rintro ⟨p, k, hp, rfl⟩ x y
      obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).1 x.2
      obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 y.2
      rcases le_total i j with h | h
      · left; show x.1 ∣ y.1; rw [hi, hj]; exact pow_dvd_pow p h
      · right; show y.1 ∣ x.1; rw [hi, hj]; exact pow_dvd_pow p h
  · intro n _
    have n0 := NeZero.ne n
    obtain ⟨a⟩ := lattice_cyclic n
    constructor
    · rintro ⟨α, ⟨e⟩⟩
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hpp
      let f : Dv n ≃o Set α := a.symm.trans e
      let x : Dv n := ⟨p, (dvd_mul_right p p).trans hpp⟩
      let d : Dv n := f.symm (f x)ᶜ
      have fd : f d = (f x)ᶜ := f.apply_symm_apply _
      have dis : ∀ z : Dv n, z ≤ x → z ≤ d → z = ⊥ := by
        intro z hx hd
        apply f.injective
        rw [f.map_bot]
        exact le_bot_iff.1 (le_trans (le_inf (f.le_iff_le.2 hx) (fd ▸ f.le_iff_le.2 hd))
          (inf_compl_self _).le)
      have codis : ∀ z : Dv n, x ≤ z → d ≤ z → ∀ w : Dv n, w ≤ z := by
        intro z hx hd w
        rw [← f.le_iff_le]
        have h1 : f x ⊔ (f x)ᶜ ≤ f z := sup_le (f.le_iff_le.2 hx) (fd ▸ f.le_iff_le.2 hd)
        exact le_trans (le_trans le_top sup_compl_eq_top.ge) h1
      have cop : Nat.Coprime p d.1 := by
        rw [Nat.Prime.coprime_iff_not_dvd hp]
        intro h
        have : x = ⊥ := dis x le_rfl h
        exact hp.ne_one (congrArg (fun z : Dv n => z.1) this)
      have lcm : n ∣ p * d.1 := by
        have m : p * d.1 ∣ n := cop.mul_dvd_of_dvd_of_dvd x.2 d.2
        have xl : x ≤ (⟨p * d.1, m⟩ : Dv n) := show p ∣ p * d.1 from dvd_mul_right _ _
        have dl : d ≤ (⟨p * d.1, m⟩ : Dv n) := show d.1 ∣ p * d.1 from dvd_mul_left _ _
        exact codis _ xl dl ⟨n, dvd_rfl⟩
      have : p * p ∣ p * d.1 := hpp.trans lcm
      have : p ∣ d.1 := Nat.dvd_of_mul_dvd_mul_left hp.pos this
      exact (Nat.Prime.coprime_iff_not_dvd hp).1 cop this
    · intro sq
      obtain ⟨e⟩ := dv_pi n n0
      have one' : ∀ p : n.primeFactors, n.factorization p.1 + 1 = 2 := by
        intro p
        have h1 := sq.natFactorization_le_one p.1
        have h2 := (Nat.prime_of_mem_primeFactors p.2).factorization_pos_of_dvd n0
          (Nat.dvd_of_mem_primeFactors p.2)
        omega
      let b : Prop ≃o Fin 2 :=
        { toFun := fun P => by classical exact if P then 1 else 0
          invFun := fun i => i = 1
          left_inv := fun P => by
            classical
            by_cases h : P <;> simp [h]
          right_inv := fun i => by
            classical
            fin_cases i <;> simp
          map_rel_iff' := by
            intro P Q
            classical
            by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ] <;> tauto }
      let s0 : Set n.primeFactors ≃o (n.primeFactors → Prop) :=
        { toFun := fun S q => q ∈ S
          invFun := fun P => {q | P q}
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
      let c : ∀ p : n.primeFactors, Prop ≃o Fin (n.factorization p.1 + 1) :=
        fun p => b.trans (Fin.castOrderIso (one' p).symm)
      let r1 : (n.primeFactors → Prop) ≃o
          ((p : n.primeFactors) → Fin (n.factorization p.1 + 1)) :=
        { toEquiv := Equiv.piCongrRight fun p => (c p).toEquiv
          map_rel_iff' := by
            intro s t
            exact forall_congr' fun p => (c p).le_iff_le }
      let r := s0.trans r1
      exact ⟨n.primeFactors, ⟨a.trans (e.symm.trans r.symm)⟩⟩
  · let x : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (1, 0)
    let y : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (0, 1)
    refine ⟨zpowers (x * y), zpowers x, zpowers y, fun h => ?_⟩
    have mz : ∀ u v : Multiplicative (ZMod 2 × ZMod 2), v ∈ zpowers u → v = 1 ∨ v = u := by
      intro u v hv
      obtain ⟨j, rfl⟩ := mem_zpowers_iff.1 hv
      have u2 : u ^ (2 : ℤ) = 1 := by
        have : ∀ u : Multiplicative (ZMod 2 × ZMod 2), u ^ 2 = 1 := by decide
        rw [zpow_ofNat]; exact this u
      rcases Int.even_or_odd' j with ⟨i, rfl | rfl⟩
      · left; rw [zpow_mul, u2, one_zpow]
      · right; rw [zpow_add, zpow_mul, u2, one_zpow, one_mul, zpow_one]
    have l : x * y ∈ zpowers (x * y) ⊓ (zpowers x ⊔ zpowers y) :=
      ⟨mem_zpowers _, mul_mem (Subgroup.mem_sup_left (mem_zpowers x))
        (Subgroup.mem_sup_right (mem_zpowers y))⟩
    have r : ∀ u : Multiplicative (ZMod 2 × ZMod 2), u ≠ x * y → x * y ≠ 1 →
        zpowers (x * y) ⊓ zpowers u = ⊥ := by
      intro u hu _
      rw [eq_bot_iff]
      intro v ⟨h1, h2⟩
      rcases mz _ _ h1 with h1 | h1
      · exact h1
      · rcases mz _ _ h2 with h2 | h2
        · exact h2
        · exact absurd (h2.symm.trans h1) hu
    rw [h, r x (by decide) (by decide), r y (by decide) (by decide), sup_idem, mem_bot] at l
    exact absurd l (by decide)

end Arche.Lessons.Sol.L1.B51
