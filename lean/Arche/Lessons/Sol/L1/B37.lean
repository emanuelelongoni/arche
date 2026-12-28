import Mathlib

/-!
Certificates for solutions of exercises on cosets and on Dedekind's law (batch B37).
-/

namespace Arche.Lessons.Sol.L1.B37

open scoped Pointwise
open MulOpposite Equiv

/-- x.grp.cosets.cosets.08.solution -/
theorem cosets08 :
    (∀ (G : Type*) [Group G] (H : Subgroup G),
      (∀ a b h : G, h = b⁻¹ * a → a = b * h) ∧
      (∀ a b : G, b⁻¹ * a ∈ H → a • (H : Set G) = b • (H : Set G)) ∧
      (∀ a b : G, a • (H : Set G) = b • (H : Set G) → ∃ k ∈ H, a = b * k) ∧
      (∀ a b k : G, a = b * k → b⁻¹ * a = k) ∧
      (∀ a b : G, b⁻¹ * a ∈ H ↔ a • (H : Set G) = b • (H : Set G)) ∧
      Equivalence (fun a b : G => b⁻¹ * a ∈ H) ∧
      (∀ a b h : G, h = b⁻¹ * a → h * b = b⁻¹ * a * b) ∧
      (∀ a b : G, (b⁻¹ * a) * b = a ↔ a * b = b * a)) ∧
    (∃ a b : Perm (Fin 3), (b⁻¹ * a) * b ≠ a) := by
  refine ⟨?_, ?_⟩
  · intro G _ H
    have h1 : ∀ a b : G, b⁻¹ * a ∈ H → a • (H : Set G) = b • (H : Set G) := by
      intro a b h
      exact ((leftCoset_eq_iff H).2 h).symm
    have h2 : ∀ a b : G, a • (H : Set G) = b • (H : Set G) → ∃ k ∈ H, a = b * k := by
      intro a b h
      have ha : a ∈ a • (H : Set G) := ⟨1, H.one_mem, mul_one a⟩
      rw [h] at ha
      obtain ⟨k, hk, hak⟩ := ha
      exact ⟨k, hk, hak.symm⟩
    have h3 : ∀ a b : G, b⁻¹ * a ∈ H ↔ a • (H : Set G) = b • (H : Set G) := by
      intro a b
      refine ⟨h1 a b, fun h => ?_⟩
      obtain ⟨k, hk, rfl⟩ := h2 a b h
      simpa using hk
    refine ⟨fun a b h e => by subst e; simp, h1, h2, fun a b k e => by subst e; simp, h3, ?_,
      fun a b h e => by rw [e], ?_⟩
    · refine ⟨fun a => (h3 a a).2 rfl, fun h => (h3 _ _).2 ((h3 _ _).1 h).symm,
        fun h h' => (h3 _ _).2 (((h3 _ _).1 h).trans ((h3 _ _).1 h'))⟩
    · intro a b
      rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  · exact ⟨swap 0 1, swap 1 2, by decide⟩

private lemma leftKey.{u} {G : Type u} [Group G] (H : Subgroup G) (a b : G) :
    b⁻¹ * a ∈ H ↔ a • (H : Set G) = b • (H : Set G) := by
  rw [eq_comm, leftCoset_eq_iff]

private lemma rightClass.{u} {G : Type u} [Group G] (H : Subgroup G) (a : G) :
    {x : G | a * x⁻¹ ∈ H} = op a • (H : Set G) := by
  ext x
  rw [mem_rightCoset_iff]
  show a * x⁻¹ ∈ H ↔ x * a⁻¹ ∈ H
  rw [← H.inv_mem_iff, mul_inv_rev, inv_inv]

private lemma univMul.{u} {G : Type u} [Group G] (X : Set G) (hX : X.Nonempty) :
    (Set.univ : Set G) * X = Set.univ := by
  obtain ⟨x, hx⟩ := hX
  refine Set.eq_univ_of_forall fun g => ?_
  exact Set.mem_mul.2 ⟨g * x⁻¹, Set.mem_univ _, x, hx, inv_mul_cancel_right g x⟩

/-- x.grp.cosets.cosets.09.solution -/
theorem cosets09 :
    (∀ (G : Type*) [Group G] (H : Subgroup G) (a b : G),
      (a⁻¹ * b)⁻¹ = b⁻¹ * (a⁻¹)⁻¹ ∧ b⁻¹ * (a⁻¹)⁻¹ = b⁻¹ * a ∧
      (a • (H : Set G) = b • (H : Set G) → a⁻¹ * b ∈ H) ∧
      (a⁻¹ * b ∈ H → (a⁻¹ * b)⁻¹ ∈ H) ∧
      (a * b⁻¹ ∈ H → op a • (H : Set G) = op b • (H : Set G)) ∧
      (b⁻¹ * a ∈ H ↔ a • (H : Set G) = b • (H : Set G))) ∧
    (∀ (G : Type*) [CommGroup G] (H : Subgroup G) (a b : G),
      (a⁻¹ * b)⁻¹ = a * b⁻¹ ∧
      (a • (H : Set G) = b • (H : Set G) → op a • (H : Set G) = op b • (H : Set G))) ∧
    (∃ (H : Subgroup (Perm (Fin 3))),
      (H : Set (Perm (Fin 3))) = {1, swap 0 1} ∧
      let a : Perm (Fin 3) := swap 0 2;
      let b : Perm (Fin 3) := c[0, 1, 2];
      a • (H : Set (Perm (Fin 3))) = b • (H : Set (Perm (Fin 3))) ∧
      op a • (H : Set (Perm (Fin 3))) = {swap 0 2, c[0, 2, 1]} ∧
      op b • (H : Set (Perm (Fin 3))) = {c[0, 1, 2], swap 1 2} ∧
      op a • (H : Set (Perm (Fin 3))) ≠ op b • (H : Set (Perm (Fin 3))) ∧
      a⁻¹ * b = swap 0 1 ∧ a * b⁻¹ = swap 1 2 ∧ (a⁻¹ * b)⁻¹ ≠ a * b⁻¹) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ H a b
    refine ⟨mul_inv_rev _ _, by rw [inv_inv], fun h => (leftCoset_eq_iff H).1 h,
      fun h => H.inv_mem h, fun h => ?_, ?_⟩
    · refine (rightCoset_eq_iff H).2 ?_
      have := H.inv_mem h
      rwa [mul_inv_rev, inv_inv] at this
    · rw [eq_comm, leftCoset_eq_iff]
  · intro G _ H a b
    refine ⟨by rw [mul_inv_rev, inv_inv, mul_comm], fun h => ?_⟩
    have h1 : a⁻¹ * b ∈ H := (leftCoset_eq_iff H).1 h
    refine (rightCoset_eq_iff H).2 ?_
    rwa [mul_comm]
  · let H : Subgroup (Perm (Fin 3)) :=
      { carrier := {x | x = 1 ∨ x = swap 0 1}
        one_mem' := Or.inl rfl
        mul_mem' := by
          rintro x y (rfl | rfl) (rfl | rfl) <;> simp only [Set.mem_ofPred_eq] <;> decide
        inv_mem' := by
          rintro x (rfl | rfl) <;> simp only [Set.mem_ofPred_eq] <;> decide }
    have hH : (H : Set (Perm (Fin 3))) = {1, swap 0 1} := rfl
    refine ⟨H, hH, ?_⟩
    intro a b
    have e1 : op a • (H : Set (Perm (Fin 3))) = {swap 0 2, c[0, 2, 1]} := by
      rw [hH, Set.smul_set_insert, Set.smul_set_singleton]
      congr 1
      simp only [Set.singleton_eq_singleton_iff]; decide
    have e2 : op b • (H : Set (Perm (Fin 3))) = {c[0, 1, 2], swap 1 2} := by
      rw [hH, Set.smul_set_insert, Set.smul_set_singleton]
      congr 1
      simp only [Set.singleton_eq_singleton_iff]; decide
    refine ⟨?_, e1, e2, ?_, by decide, by decide, by decide⟩
    · refine (leftCoset_eq_iff H).2 ?_
      show a⁻¹ * b = 1 ∨ a⁻¹ * b = swap 0 1
      decide
    · rw [e1, e2]
      intro h
      have : (swap 0 2 : Perm (Fin 3)) ∈ ({c[0, 1, 2], swap 1 2} : Set _) := h ▸ Or.inl rfl
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
      revert this; decide

/-- x.grp.cosets.cosets.10.solution -/
theorem cosets10 :
    (∀ (G : Type*) [Group G] (H : Subgroup G) (a : G),
      {x : G | a * x⁻¹ ∈ H} = op a • (H : Set G)) ∧
    (∃ (H : Subgroup (Perm (Fin 3))), (H : Set (Perm (Fin 3))) = {1, swap 0 1} ∧
      {x : Perm (Fin 3) | swap 0 2 * x⁻¹ ∈ H} = {swap 0 2, c[0, 2, 1]} ∧
      (swap 0 2 : Perm (Fin 3)) • (H : Set (Perm (Fin 3))) = {swap 0 2, c[0, 1, 2]} ∧
      ∀ y : Perm (Fin 3), {x : Perm (Fin 3) | swap 0 2 * x⁻¹ ∈ H} ≠ y • (H : Set (Perm (Fin 3)))) ∧
    (∃ S : Set (Multiplicative ℤ), S = {x | 0 ≤ x.toAdd} ∧ S.Nonempty ∧ S.Infinite ∧
      S * S = S ∧ Multiplicative.ofAdd (1 : ℤ) ∈ S ∧ (Multiplicative.ofAdd (1 : ℤ))⁻¹ ∉ S ∧
      ¬ ∃ K : Subgroup (Multiplicative ℤ), (K : Set (Multiplicative ℤ)) = S) ∧
    (∀ (G : Type*) [Group G] (S : Set G), S.Finite → S.Nonempty → S * S = S →
      ∃ K : Subgroup G, (K : Set G) = S) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ H a
    exact rightClass H a
  · let H : Subgroup (Perm (Fin 3)) :=
      { carrier := {x | x = 1 ∨ x = swap 0 1}
        one_mem' := Or.inl rfl
        mul_mem' := by
          rintro x y (rfl | rfl) (rfl | rfl) <;> simp only [Set.mem_ofPred_eq] <;> decide
        inv_mem' := by
          rintro x (rfl | rfl) <;> simp only [Set.mem_ofPred_eq] <;> decide }
    have hH : (H : Set (Perm (Fin 3))) = {1, swap 0 1} := rfl
    have e1 : {x : Perm (Fin 3) | swap 0 2 * x⁻¹ ∈ H} = {swap 0 2, c[0, 2, 1]} := by
      rw [rightClass, hH, Set.smul_set_insert, Set.smul_set_singleton]
      congr 1
      simp only [Set.singleton_eq_singleton_iff]; decide
    have e2 : (swap 0 2 : Perm (Fin 3)) • (H : Set (Perm (Fin 3))) = {swap 0 2, c[0, 1, 2]} := by
      rw [hH, Set.smul_set_insert, Set.smul_set_singleton]
      congr 1
      simp only [Set.singleton_eq_singleton_iff]; decide
    refine ⟨H, hH, e1, e2, fun y h => ?_⟩
    rw [e1, hH] at h
    have key : ∀ y : Perm (Fin 3),
        ¬ (({swap 0 2, c[0, 2, 1]} : Finset (Perm (Fin 3))) = {y * 1, y * swap 0 1}) := by decide
    apply key y
    apply Finset.coe_injective
    rw [Set.smul_set_insert, Set.smul_set_singleton] at h
    simpa only [Finset.coe_insert, Finset.coe_singleton, smul_eq_mul] using h
  · refine ⟨{x | 0 ≤ x.toAdd}, rfl, ⟨1, le_refl (0 : ℤ)⟩, ?_, ?_, ?_, ?_, ?_⟩
    · refine Set.infinite_of_injective_forall_mem
        (f := fun n : ℕ => Multiplicative.ofAdd (n : ℤ)) ?_ (fun n => ?_)
      · intro a b h
        exact Nat.cast_injective (Multiplicative.ofAdd.injective h)
      · show (0 : ℤ) ≤ (n : ℤ)
        positivity
    · ext x
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        exact add_nonneg (α := ℤ) ha hb
      · intro hx
        exact ⟨x, hx, 1, le_refl (0 : ℤ), mul_one x⟩
    · show (0 : ℤ) ≤ 1
      norm_num
    · show ¬ (0 : ℤ) ≤ -1
      norm_num
    · rintro ⟨K, hK⟩
      have h1 : Multiplicative.ofAdd (1 : ℤ) ∈ K := by
        rw [← SetLike.mem_coe, hK]; show (0 : ℤ) ≤ 1; norm_num
      have h2 := K.inv_mem h1
      rw [← SetLike.mem_coe, hK] at h2
      exact absurd (show (0 : ℤ) ≤ -1 from h2) (by norm_num)
  · intro G _ S hf hne hS
    have hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := by
      intro a ha b hb
      have := Set.mul_mem_mul ha hb
      rwa [hS] at this
    obtain ⟨g, hg⟩ := hne
    have hpow : ∀ a ∈ S, ∀ n : ℕ, a ^ (n + 1) ∈ S := by
      intro a ha n
      induction n with
      | zero => simpa using ha
      | succ n ih => rw [pow_succ]; exact hmul _ ih _ ha
    have hone : ∀ a ∈ S, (1 : G) ∈ S ∧ a⁻¹ ∈ S := by
      intro a ha
      have hfin : IsOfFinOrder a := by
        rw [← finite_powers]
        refine (hf.insert 1).subset ?_
        rintro x ⟨n, rfl⟩
        cases n with
        | zero => simp
        | succ n => exact Set.mem_insert_of_mem _ (hpow a ha n)
      have hpos := hfin.orderOf_pos
      have h1 : (1 : G) ∈ S := by
        have := hpow a ha (orderOf a - 1)
        rwa [Nat.sub_add_cancel hpos, pow_orderOf_eq_one] at this
      refine ⟨h1, ?_⟩
      have : a ^ (2 * orderOf a - 1) = a⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← pow_succ, Nat.sub_add_cancel (by omega), pow_mul', pow_orderOf_eq_one, one_pow]
      rw [← this]
      have := hpow a ha (2 * orderOf a - 2)
      rwa [show 2 * orderOf a - 2 + 1 = 2 * orderOf a - 1 by omega] at this
    exact ⟨{ carrier := S, one_mem' := (hone g hg).1, mul_mem' := fun ha hb => hmul _ ha _ hb,
             inv_mem' := fun ha => (hone _ ha).2 }, rfl⟩

/-- x.grp.cosets.cosets.13.solution -/
theorem cosets13 (G : Type*) [Group G] (S T U : Set G) (a : G) :
    S * (T ∪ U) = S * T ∪ S * U ∧ (T ∪ U) * S = T * S ∪ U * S ∧
    S * (T ∩ U) ⊆ (S * T) ∩ (S * U) ∧ (T ∩ U) * S ⊆ (T * S) ∩ (U * S) ∧
    a • (T ∩ U) = a • T ∩ a • U :=
  ⟨Set.mul_union, Set.union_mul, Set.mul_inter_subset,
    Set.subset_inter (Set.mul_subset_mul_right Set.inter_subset_left)
      (Set.mul_subset_mul_right Set.inter_subset_right),
    Set.smul_set_inter⟩

/-- x.grp.cosets.cosets.14.solution -/
theorem cosets14 :
    (let S : Finset ℤ := {0, 1}; let T : Finset ℤ := {0, 2}; let U : Finset ℤ := {0, 1};
      T ∩ U = {0} ∧ S + (T ∩ U) = {0, 1} ∧ S + T = {0, 1, 2, 3} ∧ S + U = {0, 1, 2} ∧
      (S + T) ∩ (S + U) = {0, 1, 2} ∧ S + (T ∩ U) ≠ (S + T) ∩ (S + U) ∧
      (2 : ℤ) = 0 + 2 ∧ (2 : ℤ) = 1 + 1) ∧
    (let H : Finset (Perm (Fin 3)) := {1, swap 0 1};
      let T : Finset (Perm (Fin 3)) := {1, swap 0 2};
      let U : Finset (Perm (Fin 3)) := {swap 0 1, swap 0 2};
      T ∩ U = {swap 0 2} ∧ H * (T ∩ U) = {swap 0 2, c[0, 2, 1]} ∧
      H * T = H ∪ H * {swap 0 2} ∧ H * U = H * {swap 0 1} ∪ H * {swap 0 2} ∧
      H * U = H ∪ H * {swap 0 2} ∧ (H * T) ∩ (H * U) = {1, swap 0 1, swap 0 2, c[0, 2, 1]} ∧
      H * (T ∩ U) ≠ (H * T) ∩ (H * U)) ∧
    (∀ (G : Type*) [Group G] (S : Set G), S.Nonempty →
      ((∀ T U : Set G, S * (T ∩ U) = (S * T) ∩ (S * U)) ↔ ∃ a, S = {a})) ∧
    (∀ (G : Type*) [Group G] (X : Set G), X.Nonempty → (Set.univ : Set G) * X = Set.univ) ∧
    (∀ (G : Type*) [Group G] (T U : Set G), (T ∩ U).Nonempty →
      (Set.univ : Set G) * (T ∩ U) = (Set.univ * T) ∩ (Set.univ * U)) := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · intro G _ S hS
    constructor
    · intro h
      obtain ⟨s, hs⟩ := hS
      refine ⟨s, Set.eq_singleton_iff_unique_mem.2 ⟨hs, fun s' hs' => ?_⟩⟩
      by_contra hne
      have hne1 : s'⁻¹ * s ≠ 1 := fun e => hne (inv_mul_eq_one.1 e)
      have he : ({1} : Set G) ∩ {s'⁻¹ * s} = ∅ := by
        rw [Set.singleton_inter_eq_empty]
        exact fun e => hne1 (Set.mem_singleton_iff.1 e).symm
      have hm : s ∈ (S * {1}) ∩ (S * {s'⁻¹ * s}) :=
        ⟨Set.mem_mul.2 ⟨s, hs, 1, rfl, mul_one s⟩,
          Set.mem_mul.2 ⟨s', hs', s'⁻¹ * s, rfl, mul_inv_cancel_left s' s⟩⟩
      rw [← h, he, Set.mul_empty] at hm
      exact hm
    · rintro ⟨a, rfl⟩ T U
      simp_rw [Set.singleton_mul]
      exact Set.image_inter (mul_right_injective a)
  · intro G _ X hX
    exact univMul X hX
  · intro G _ T U h
    rw [univMul _ h, univMul _ (h.mono Set.inter_subset_left), univMul _ (h.mono Set.inter_subset_right),
      Set.inter_self]

private def Closed {G : Type*} [Group G] [DecidableEq G] (s : Finset G) : Prop :=
  1 ∈ s ∧ (∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) ∧ ∀ a ∈ s, a⁻¹ ∈ s

private instance {G : Type*} [Group G] [DecidableEq G] (s : Finset G) : Decidable (Closed s) := by
  unfold Closed; infer_instance

private lemma exists_sub_iff {G : Type*} [Group G] [DecidableEq G] (s : Finset G) :
    (∃ H : Subgroup G, (H : Set G) = s) ↔ Closed s := by
  constructor
  · rintro ⟨H, hH⟩
    have m : ∀ x, x ∈ s ↔ x ∈ H := fun x => by rw [← Finset.mem_coe, ← hH]; rfl
    refine ⟨(m _).2 H.one_mem, fun a ha b hb => ?_, fun a ha => ?_⟩
    · exact (m _).2 (H.mul_mem ((m _).1 ha) ((m _).1 hb))
    · exact (m _).2 (H.inv_mem ((m _).1 ha))
  · rintro ⟨h1, h2, h3⟩
    exact ⟨{ carrier := s, one_mem' := h1, mul_mem' := fun ha hb => h2 _ ha _ hb,
             inv_mem' := fun ha => h3 _ ha }, rfl⟩

private lemma normal_iff {G : Type*} [Group G] [DecidableEq G] (s : Finset G) :
    (∃ H : Subgroup G, (H : Set G) = s ∧ ∀ g : G, g • (H : Set G) = op g • (H : Set G)) ↔
      Closed s ∧ ∀ g : G, s.image (g * ·) = s.image (· * g) := by
  have key : ∀ g : G, (g • (s : Set G) = op g • (s : Set G)) ↔
      s.image (g * ·) = s.image (· * g) := by
    intro g
    rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_image]
    rfl
  constructor
  · rintro ⟨H, hH, hn⟩
    refine ⟨(exists_sub_iff s).1 ⟨H, hH⟩, fun g => (key g).1 ?_⟩
    rw [← hH]; exact hn g
  · rintro ⟨hc, hn⟩
    obtain ⟨H, hH⟩ := (exists_sub_iff s).2 hc
    refine ⟨H, hH, fun g => ?_⟩
    rw [hH]; exact (key g).2 (hn g)

open DihedralGroup

/-- x.grp.cosets.cosets.15.solution -/
theorem cosets15 :
    -- the counterexamples of the answer
    (((swap 0 2 : Perm (Fin 3)) • ({1, swap 0 1} : Set (Perm (Fin 3))) ≠
        op (swap 0 2 : Perm (Fin 3)) • ({1, swap 0 1} : Set (Perm (Fin 3)))) ∧
      ∀ k : Fin 4,
        let t : DihedralGroup 4 := r 1 ^ (k : ℕ) * sr 0;
        r 1 * t = r 1 ^ ((k : ℕ) + 1) * sr 0 ∧ t * r 1 = r 1 ^ ((k : ℕ) + 3) * sr 0 ∧
        r 1 * t ≠ t * r 1 ∧
        (r 1 : DihedralGroup 4) • ({1, t} : Set (DihedralGroup 4))
          = {r 1, r 1 ^ ((k : ℕ) + 1) * sr 0} ∧
        op (r 1 : DihedralGroup 4) • ({1, t} : Set (DihedralGroup 4))
          = {r 1, r 1 ^ ((k : ℕ) + 3) * sr 0} ∧
        (r 1 : DihedralGroup 4) • ({1, t} : Set (DihedralGroup 4))
          ≠ op (r 1 : DihedralGroup 4) • ({1, t} : Set (DihedralGroup 4))) ∧
    (let all : Finset (Finset (Perm (Fin 3))) :=
        {{1}, {1, swap 0 1}, {1, swap 0 2}, {1, swap 1 2}, {1, c[0, 1, 2], c[0, 2, 1]},
          Finset.univ};
      let good : Finset (Finset (Perm (Fin 3))) :=
        {{1}, {1, c[0, 1, 2], c[0, 2, 1]}, Finset.univ};
      (∀ s : Finset (Perm (Fin 3)),
        (∃ H : Subgroup (Perm (Fin 3)), (H : Set (Perm (Fin 3))) = s) ↔ s ∈ all) ∧
      all.card = 6 ∧
      (∀ s : Finset (Perm (Fin 3)),
        (∃ H : Subgroup (Perm (Fin 3)), (H : Set (Perm (Fin 3))) = s ∧
          ∀ g : Perm (Fin 3), g • (H : Set (Perm (Fin 3))) = op g • (H : Set (Perm (Fin 3))))
          ↔ s ∈ good) ∧
      (alternatingGroup (Fin 3) : Set (Perm (Fin 3))) =
        ({1, c[0, 1, 2], c[0, 2, 1]} : Finset (Perm (Fin 3)))) ∧
    (let all : Finset (Finset (DihedralGroup 4)) :=
        {{1}, {1, r 2}, {1, sr 0}, {1, sr 1}, {1, sr 2}, {1, sr 3}, {1, r 1, r 2, r 3},
          {1, r 2, sr 0, sr 2}, {1, r 2, sr 3, sr 1}, Finset.univ};
      let good : Finset (Finset (DihedralGroup 4)) :=
        {{1}, {1, r 2}, {1, r 1, r 2, r 3}, {1, r 2, sr 0, sr 2}, {1, r 2, sr 3, sr 1},
          Finset.univ};
      (∀ s : Finset (DihedralGroup 4),
        (∃ H : Subgroup (DihedralGroup 4), (H : Set (DihedralGroup 4)) = s) ↔ s ∈ all) ∧
      all.card = 10 ∧
      (∀ s : Finset (DihedralGroup 4),
        (∃ H : Subgroup (DihedralGroup 4), (H : Set (DihedralGroup 4)) = s ∧
          ∀ g : DihedralGroup 4,
            g • (H : Set (DihedralGroup 4)) = op g • (H : Set (DihedralGroup 4)))
          ↔ s ∈ good) ∧
      good.card = 6 ∧
      (r 1 * sr 0 : DihedralGroup 4) = sr 3 ∧ (r 1 ^ 3 * sr 0 : DihedralGroup 4) = sr 1 ∧
      (r 1 ^ 2 * sr 0 : DihedralGroup 4) = sr 2) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G),
      (H = ⊥ ∨ H = ⊤ → ∀ g : G, g • (H : Set G) = op g • (H : Set G)) ∧
      (H ≤ Subgroup.center G → ∀ g : G, g • (H : Set G) = op g • (H : Set G)) ∧
      (H.index = 2 → ∀ g : G, g • (H : Set G) = op g • (H : Set G) ∧
        (g ∈ H → g • (H : Set G) = H) ∧ (g ∉ H → g • (H : Set G) = (H : Set G)ᶜ))) := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, fun k => ?_⟩
    · intro h
      have h1 : (swap 0 2 : Perm (Fin 3)) * swap 0 1 ∈
          op (swap 0 2 : Perm (Fin 3)) • ({1, swap 0 1} : Set (Perm (Fin 3))) := by
        rw [← h]
        exact Set.smul_mem_smul_set (Set.mem_insert_of_mem _ rfl)
      rw [Set.mem_smul_set] at h1
      obtain ⟨y, hy, e⟩ := h1
      rcases hy with rfl | rfl
      · exact absurd e (by decide)
      · exact absurd e (by decide)
    · intro t
      have e1 : r 1 * t = r 1 ^ ((k : ℕ) + 1) * sr 0 := by
        revert k; decide
      have e2 : t * r 1 = r 1 ^ ((k : ℕ) + 3) * sr 0 := by
        revert k; decide
      have ne : r 1 * t ≠ t * r 1 := by
        revert k; decide
      have l : (r 1 : DihedralGroup 4) • ({1, t} : Set (DihedralGroup 4))
          = {r 1, r 1 ^ ((k : ℕ) + 1) * sr 0} := by
        rw [Set.smul_set_insert, Set.smul_set_singleton, smul_eq_mul, smul_eq_mul, mul_one, e1]
      have rr : op (r 1 : DihedralGroup 4) • ({1, t} : Set (DihedralGroup 4))
          = {r 1, r 1 ^ ((k : ℕ) + 3) * sr 0} := by
        rw [Set.smul_set_insert, Set.smul_set_singleton, op_smul_eq_mul, op_smul_eq_mul, one_mul,
          e2]
      refine ⟨e1, e2, ne, l, rr, fun h => ?_⟩
      rw [l, rr] at h
      have m : r 1 ^ ((k : ℕ) + 1) * sr 0 ∈
          ({r 1, r 1 ^ ((k : ℕ) + 3) * sr 0} : Set (DihedralGroup 4)) := by
        rw [← h]; exact Set.mem_insert_of_mem _ rfl
      rcases m with m | m
      · exact absurd m (by clear h l rr; revert k; decide)
      · exact ne (e1.trans (m.trans e2.symm))
  refine ⟨?_, ?_, ?_⟩
  · intro all good
    have h1 : ∀ s : Finset (Perm (Fin 3)), Closed s ↔ s ∈ all := by decide +kernel
    have h2 : ∀ s : Finset (Perm (Fin 3)),
        (Closed s ∧ ∀ g : Perm (Fin 3), s.image (g * ·) = s.image (· * g)) ↔ s ∈ good := by
      decide +kernel
    refine ⟨fun s => (exists_sub_iff s).trans (h1 s), by decide,
      fun s => (normal_iff s).trans (h2 s), ?_⟩
    ext x
    rw [Finset.mem_coe, SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup]
    revert x; decide
  · intro all good
    have h1 : ∀ s : Finset (DihedralGroup 4), Closed s ↔ s ∈ all := by decide +kernel
    have h2 : ∀ s : Finset (DihedralGroup 4),
        (Closed s ∧ ∀ g : DihedralGroup 4, s.image (g * ·) = s.image (· * g)) ↔ s ∈ good := by
      decide +kernel
    exact ⟨fun s => (exists_sub_iff s).trans (h1 s), by decide,
      fun s => (normal_iff s).trans (h2 s), by decide, by decide, by decide, by decide⟩
  · intro G _ H
    refine ⟨?_, ?_, ?_⟩
    · rintro (rfl | rfl) g
      · rw [Subgroup.coe_bot, Set.smul_set_singleton, Set.smul_set_singleton]
        simp
      · ext x
        rw [mem_leftCoset_iff, mem_rightCoset_iff]
        simp
    · intro h g
      ext x
      rw [mem_leftCoset_iff, mem_rightCoset_iff]
      have : ∀ y ∈ H, g * y = y * g := fun y hy => Subgroup.mem_center_iff.1 (h hy) g
      constructor
      · intro hx
        have e := this _ hx
        rw [mul_inv_cancel_left] at e
        have : x * g⁻¹ = g⁻¹ * x :=
          (congrArg (· * g⁻¹) e).trans (mul_inv_cancel_right _ _)
        rw [SetLike.mem_coe, this]; exact hx
      · intro hx
        have e := this _ hx
        rw [inv_mul_cancel_right] at e
        have : g⁻¹ * x = x * g⁻¹ :=
          (congrArg (g⁻¹ * ·) e).symm.trans (inv_mul_cancel_left _ _)
        rw [SetLike.mem_coe, this]; exact hx
    · intro h g
      have hn := Subgroup.normal_of_index_eq_two h
      have e : g • (H : Set G) = op g • (H : Set G) := by
        ext x
        rw [mem_leftCoset_iff, mem_rightCoset_iff]
        constructor
        · intro hx
          have := hn.conj_mem _ hx g
          simpa [mul_assoc] using this
        · intro hx
          have := hn.conj_mem _ hx g⁻¹
          simpa [mul_assoc] using this
      refine ⟨e, fun hg => ?_, fun hg => ?_⟩
      · exact leftCoset_mem_leftCoset H hg
      · ext x
        rw [mem_leftCoset_iff, Set.mem_compl_iff, SetLike.mem_coe, SetLike.mem_coe,
          Subgroup.mul_mem_iff_of_index_two h, inv_mem_iff]
        tauto

private def reflSub (n : ℕ) : Subgroup (DihedralGroup n) where
  carrier := {x | x = 1 ∨ x = sr 0}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro x y (rfl | rfl) (rfl | rfl)
    · exact Or.inl (one_mul 1)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · exact Or.inl (by rw [sr_mul_sr, sub_self, r_zero])
  inv_mem' := by
    rintro x (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (inv_sr 0)

private lemma leftC (n : ℕ) (k : ZMod n) :
    r k • (reflSub n : Set (DihedralGroup n)) = {r k, sr (-k)} := by
  have : (reflSub n : Set (DihedralGroup n)) = {1, sr 0} := rfl
  rw [this, Set.smul_set_insert, Set.smul_set_singleton, smul_eq_mul, smul_eq_mul, mul_one,
    r_mul_sr, zero_sub]

private lemma rightC (n : ℕ) (k : ZMod n) :
    op (r k) • (reflSub n : Set (DihedralGroup n)) = {r k, sr k} := by
  have : (reflSub n : Set (DihedralGroup n)) = {1, sr 0} := rfl
  rw [this, Set.smul_set_insert, Set.smul_set_singleton, op_smul_eq_mul, op_smul_eq_mul, one_mul,
    sr_mul_r, zero_add]

private lemma dvd_two_mul (n k : ℕ) (hk : k < n) : n ∣ 2 * k ↔ k = 0 ∨ 2 * k = n := by
  constructor
  · rintro ⟨c, hc⟩
    have : c < 2 := by
      by_contra h
      have : n * 2 ≤ n * c := Nat.mul_le_mul_left _ (by omega)
      omega
    interval_cases c
    · left; omega
    · right; omega
  · rintro (rfl | h)
    · simp
    · exact ⟨1, by omega⟩

private lemma coset_iff (n : ℕ) (k : ZMod n) :
    ((∃ x : DihedralGroup n, r k • (reflSub n : Set (DihedralGroup n)) = op x • (reflSub n : Set (DihedralGroup n))) ↔
      r k • (reflSub n : Set (DihedralGroup n)) = op (r k) • (reflSub n : Set (DihedralGroup n))) ∧
    (r k • (reflSub n : Set (DihedralGroup n)) = op (r k) • (reflSub n : Set (DihedralGroup n)) ↔
      k + k = 0) := by
  constructor
  · constructor
    · rintro ⟨x, hx⟩
      have hm : r k ∈ op x • (reflSub n : Set (DihedralGroup n)) := by
        rw [← hx, leftC]; exact Or.inl rfl
      rw [hx]
      exact ((rightCoset_eq_iff (reflSub n)).2 (by
        have := (mem_rightCoset_iff x).1 hm
        have h' := (reflSub n).inv_mem this
        rwa [mul_inv_rev, inv_inv] at h') : op (r k) • (reflSub n : Set (DihedralGroup n)) = _).symm
    · intro h; exact ⟨_, h⟩
  · rw [leftC, rightC]
    constructor
    · intro h
      have : sr (-k) ∈ ({r k, sr k} : Set (DihedralGroup n)) := h ▸ Or.inr rfl
      rcases this with h' | h'
      · cases h'
      · have e : -k = k := sr.inj h'
        calc k + k = -k + k := by rw [e]
          _ = 0 := neg_add_cancel k
    · intro h
      rw [neg_eq_of_add_eq_zero_left h]

/-- x.grp.cosets.cosets.17.solution -/
theorem cosets17 (n : ℕ) (hn : 3 ≤ n) :
    ∃ H : Subgroup (DihedralGroup n), (H : Set (DihedralGroup n)) = {1, sr 0} ∧
      (∀ k : ℕ, (r 1 : DihedralGroup n) ^ k = r (k : ZMod n)) ∧
      (∀ k : ZMod n, sr 0 * r k = r (-k) * sr 0) ∧
      (∀ g : DihedralGroup n, ∃ k < n,
        g • (H : Set (DihedralGroup n)) = r (k : ZMod n) • (H : Set (DihedralGroup n))) ∧
      (∀ k : ZMod n, r k • (H : Set (DihedralGroup n)) = {r k, r k * sr 0} ∧
        op (r k) • (H : Set (DihedralGroup n)) = {r k, sr 0 * r k} ∧
        sr 0 * r k = r (-k) * sr 0) ∧
      (∀ k : ℕ, k < n →
        ((∃ x : DihedralGroup n, r (k : ZMod n) • (H : Set (DihedralGroup n)) = op x • (H : Set (DihedralGroup n))) ↔
          r (k : ZMod n) • (H : Set (DihedralGroup n)) =
            op (r (k : ZMod n)) • (H : Set (DihedralGroup n))) ∧
        (r (k : ZMod n) • (H : Set (DihedralGroup n)) =
            op (r (k : ZMod n)) • (H : Set (DihedralGroup n)) ↔
          r (k : ZMod n) * sr 0 = r (-(k : ZMod n)) * sr 0) ∧
        (r (k : ZMod n) * sr 0 = r (-(k : ZMod n)) * sr 0 ↔
          (r 1 : DihedralGroup n) ^ (2 * k) = 1) ∧
        ((r 1 : DihedralGroup n) ^ (2 * k) = 1 ↔ n ∣ 2 * k) ∧
        (n ∣ 2 * k ↔ k = 0 ∨ 2 * k = n)) ∧
      (Odd n →
        {C : Set (DihedralGroup n) | (∃ g : DihedralGroup n, C = g • (H : Set (DihedralGroup n))) ∧
            ∃ x : DihedralGroup n, C = op x • (H : Set (DihedralGroup n))} =
          {(H : Set (DihedralGroup n))} ∧
        {g : DihedralGroup n | g • (H : Set (DihedralGroup n)) = op g • (H : Set (DihedralGroup n))} =
          {1, sr 0} ∧
        Nat.card {g : DihedralGroup n //
          g • (H : Set (DihedralGroup n)) = op g • (H : Set (DihedralGroup n))} = 2) ∧
      (Even n →
        {C : Set (DihedralGroup n) | (∃ g : DihedralGroup n, C = g • (H : Set (DihedralGroup n))) ∧
            ∃ x : DihedralGroup n, C = op x • (H : Set (DihedralGroup n))} =
          {(H : Set (DihedralGroup n)),
            r ((n / 2 : ℕ) : ZMod n) • (H : Set (DihedralGroup n))} ∧
        (H : Set (DihedralGroup n)) ≠ r ((n / 2 : ℕ) : ZMod n) • (H : Set (DihedralGroup n)) ∧
        {g : DihedralGroup n | g • (H : Set (DihedralGroup n)) = op g • (H : Set (DihedralGroup n))} =
          {1, sr 0, r ((n / 2 : ℕ) : ZMod n), r ((n / 2 : ℕ) : ZMod n) * sr 0} ∧
        Nat.card {g : DihedralGroup n //
          g • (H : Set (DihedralGroup n)) = op g • (H : Set (DihedralGroup n))} = 4 ∧
        ∀ g : DihedralGroup n, r ((n / 2 : ℕ) : ZMod n) * g = g * r ((n / 2 : ℕ) : ZMod n)) := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  have hsr : ∀ k : ZMod n, sr 0 * r k = r (-k) * sr 0 := fun k => by
    rw [sr_mul_r, r_mul_sr, zero_add, zero_sub, neg_neg]
  have hrep : ∀ g : DihedralGroup n, ∃ k : ZMod n,
      g • (reflSub n : Set (DihedralGroup n)) = r k • (reflSub n : Set (DihedralGroup n)) := by
    intro g
    cases g with
    | r k => exact ⟨k, rfl⟩
    | sr k =>
      refine ⟨-k, (leftCoset_eq_iff (reflSub n)).2 ?_⟩
      exact Or.inr (by rw [inv_sr, sr_mul_r, add_neg_cancel])
  have hrep' : ∀ g : DihedralGroup n, ∃ k < n,
      g • (reflSub n : Set (DihedralGroup n)) =
        r (k : ZMod n) • (reflSub n : Set (DihedralGroup n)) := by
    intro g
    obtain ⟨k, hk⟩ := hrep g
    exact ⟨k.val, ZMod.val_lt k, by rw [ZMod.natCast_zmod_val]; exact hk⟩
  have hcast : ∀ k : ℕ, k < n → (((k : ZMod n) + k = 0) ↔ k = 0 ∨ 2 * k = n) := by
    intro k hk
    rw [← dvd_two_mul n k hk, ← ZMod.natCast_eq_zero_iff, two_mul, Nat.cast_add]
  have h1 : (reflSub n : Set (DihedralGroup n)) =
      r (0 : ZMod n) • (reflSub n : Set (DihedralGroup n)) := by
    rw [r_zero, one_smul]
  -- which cosets `r^k H` are right cosets
  have hgood : ∀ g : DihedralGroup n,
      (∃ x : DihedralGroup n, g • (reflSub n : Set (DihedralGroup n)) = op x • (reflSub n : Set (DihedralGroup n))) →
      g • (reflSub n : Set (DihedralGroup n)) = (reflSub n : Set (DihedralGroup n)) ∨
        (Even n ∧ g • (reflSub n : Set (DihedralGroup n)) =
          r ((n / 2 : ℕ) : ZMod n) • (reflSub n : Set (DihedralGroup n))) := by
    intro g hx
    obtain ⟨k, hk, e⟩ := hrep' g
    rw [e] at hx ⊢
    have := (coset_iff n k).2.1 ((coset_iff n k).1.1 hx)
    rcases (hcast k hk).1 this with rfl | h
    · left; rw [Nat.cast_zero, ← h1]
    · right
      refine ⟨⟨k, by omega⟩, ?_⟩
      rw [show n / 2 = k by omega]
  have hhalf : Even n → r ((n / 2 : ℕ) : ZMod n) • (reflSub n : Set (DihedralGroup n)) =
      op (r ((n / 2 : ℕ) : ZMod n)) • (reflSub n : Set (DihedralGroup n)) := by
    intro he
    obtain ⟨m, hm⟩ := he
    refine (coset_iff n _).2.2 ((hcast _ (by omega)).2 (Or.inr (by omega)))
  have hH1 : ∃ x : DihedralGroup n, (reflSub n : Set (DihedralGroup n)) =
      op x • (reflSub n : Set (DihedralGroup n)) := ⟨1, by rw [op_one, one_smul]⟩
  have hC : {C : Set (DihedralGroup n) |
      (∃ g : DihedralGroup n, C = g • (reflSub n : Set (DihedralGroup n))) ∧
        ∃ x : DihedralGroup n, C = op x • (reflSub n : Set (DihedralGroup n))} =
      {C | C = (reflSub n : Set (DihedralGroup n)) ∨
        (Even n ∧ C = r ((n / 2 : ℕ) : ZMod n) • (reflSub n : Set (DihedralGroup n)))} := by
    ext C
    constructor
    · rintro ⟨⟨g, rfl⟩, hx⟩
      exact hgood g hx
    · rintro (rfl | ⟨he, rfl⟩)
      · exact ⟨⟨1, (one_smul _ _).symm⟩, hH1⟩
      · exact ⟨⟨_, rfl⟩, _, hhalf he⟩
  -- the elements `g` with `gH = Hg`
  have hg : ∀ g : DihedralGroup n,
      g • (reflSub n : Set (DihedralGroup n)) = op g • (reflSub n : Set (DihedralGroup n)) ↔
      g ∈ (reflSub n : Set (DihedralGroup n)) ∨
        (Even n ∧ g ∈ r ((n / 2 : ℕ) : ZMod n) • (reflSub n : Set (DihedralGroup n))) := by
    intro g
    have hmem : g ∈ g • (reflSub n : Set (DihedralGroup n)) :=
      mem_own_leftCoset (reflSub n).toSubmonoid g
    constructor
    · intro h
      rcases hgood g ⟨g, h⟩ with e | ⟨he, e⟩
      · left; rwa [e] at hmem
      · right; exact ⟨he, by rwa [e] at hmem⟩
    · have key : ∀ y : DihedralGroup n,
          y • (reflSub n : Set (DihedralGroup n)) = op y • (reflSub n : Set (DihedralGroup n)) →
          g ∈ y • (reflSub n : Set (DihedralGroup n)) →
          g • (reflSub n : Set (DihedralGroup n)) = op g • (reflSub n : Set (DihedralGroup n)) := by
        intro y hy hm
        have e1 : g • (reflSub n : Set (DihedralGroup n)) =
            y • (reflSub n : Set (DihedralGroup n)) :=
          (leftCoset_eq_iff (reflSub n)).2 (by
            have h' := (reflSub n).inv_mem ((mem_leftCoset_iff y).1 hm)
            rwa [mul_inv_rev, inv_inv] at h')
        rw [hy] at hm e1
        have h2 := (mem_rightCoset_iff y).1 hm
        have e2 : op g • (reflSub n : Set (DihedralGroup n)) =
            op y • (reflSub n : Set (DihedralGroup n)) := by
          refine ((rightCoset_eq_iff (reflSub n)).2 ?_).symm
          exact h2
        rw [e1, e2]
      rintro (h | ⟨he, h⟩)
      · exact key 1 (by rw [op_one, one_smul, one_smul]) (by rwa [one_smul])
      · exact key _ (hhalf he) h
  have hHset : (reflSub n : Set (DihedralGroup n)) = {1, sr 0} := rfl
  have hne1 : (1 : DihedralGroup n) ≠ sr 0 := by
    rw [DihedralGroup.one_def]; intro h; cases h
  refine ⟨reflSub n, hHset, fun k => r_one_pow k, hsr, hrep', ?_, ?_, ?_, ?_⟩
  · intro k
    refine ⟨?_, ?_, hsr k⟩
    · rw [leftC, r_mul_sr, zero_sub]
    · rw [rightC, sr_mul_r, zero_add]
  · intro k hk
    refine ⟨(coset_iff n _).1, ?_, ?_, ?_, dvd_two_mul n k hk⟩
    · rw [(coset_iff n _).2, r_mul_sr, r_mul_sr, zero_sub, zero_sub, neg_neg]
      constructor
      · intro h; rw [neg_eq_of_add_eq_zero_left h]
      · intro h
        have e : -(k : ZMod n) = k := sr.inj h
        calc (k : ZMod n) + k = -(k : ZMod n) + k := by rw [e]
          _ = 0 := neg_add_cancel _
    · rw [r_mul_sr, r_mul_sr, zero_sub, zero_sub, neg_neg, r_one_pow, two_mul, Nat.cast_add,
        DihedralGroup.one_def]
      constructor
      · intro h
        have e : -(k : ZMod n) = k := sr.inj h
        refine congrArg r ?_
        calc (k : ZMod n) + k = -(k : ZMod n) + k := by rw [e]
          _ = 0 := neg_add_cancel _
      · intro h
        rw [neg_eq_of_add_eq_zero_left (r.inj h)]
    · rw [r_one_pow, DihedralGroup.one_def]
      constructor
      · intro h; exact (ZMod.natCast_eq_zero_iff _ _).1 (r.inj h)
      · intro h; rw [(ZMod.natCast_eq_zero_iff _ _).2 h]
  · intro ho
    have hne : ¬ Even n := Nat.not_even_iff_odd.2 ho
    have hs : {g : DihedralGroup n | g • (reflSub n : Set (DihedralGroup n)) =
        op g • (reflSub n : Set (DihedralGroup n))} = {1, sr 0} := by
      ext g
      show _ = _ ↔ _
      rw [hg g]
      simp only [hne, false_and, or_false]
      rfl
    refine ⟨?_, hs, ?_⟩
    · rw [hC]; ext C; simp [hne]
    · show Nat.card {g : DihedralGroup n | g • (reflSub n : Set (DihedralGroup n)) =
        op g • (reflSub n : Set (DihedralGroup n))} = 2
      rw [hs, Nat.card_coe_set_eq, Set.ncard_pair hne1]
  · intro he
    obtain ⟨m, hm⟩ := id he
    have hm2 : n / 2 = m := by omega
    have hm0 : ((n / 2 : ℕ) : ZMod n) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h
      have := Nat.le_of_dvd (by omega) h
      omega
    have hneg : -((n / 2 : ℕ) : ZMod n) = ((n / 2 : ℕ) : ZMod n) := by
      apply neg_eq_of_add_eq_zero_left
      rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
      exact ⟨1, by omega⟩
    have hrs : r ((n / 2 : ℕ) : ZMod n) * sr 0 = sr ((n / 2 : ℕ) : ZMod n) := by
      rw [r_mul_sr, zero_sub, hneg]
    have hs : {g : DihedralGroup n | g • (reflSub n : Set (DihedralGroup n)) =
        op g • (reflSub n : Set (DihedralGroup n))} =
        {1, sr 0, r ((n / 2 : ℕ) : ZMod n), r ((n / 2 : ℕ) : ZMod n) * sr 0} := by
      ext g
      show _ = _ ↔ _
      rw [hg g, leftC, hHset, hrs, hneg]
      simp only [he, true_and, Set.mem_insert_iff, Set.mem_singleton_iff, or_assoc]
    refine ⟨?_, ?_, hs, ?_, ?_⟩
    · rw [hC]; ext C; simp [he]
    · intro h
      have : r ((n / 2 : ℕ) : ZMod n) ∈ (reflSub n : Set (DihedralGroup n)) := by
        rw [h, leftC]; exact Or.inl rfl
      rcases this with h' | h'
      · exact hm0 (r.inj h')
      · cases h'
    · show Nat.card {g : DihedralGroup n | g • (reflSub n : Set (DihedralGroup n)) =
        op g • (reflSub n : Set (DihedralGroup n))} = 4
      rw [hs, Nat.card_coe_set_eq, hrs, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
        Set.ncard_pair]
      · intro h; cases h
      · rintro (h | h)
        · cases h
        · exact hm0 (sr.inj h).symm
      · rintro (h | h | h)
        · exact hne1 h
        · rw [DihedralGroup.one_def] at h
          exact hm0 (r.inj h).symm
        · rw [DihedralGroup.one_def] at h; cases h
    · intro g
      cases g with
      | r k => rw [r_mul_r, r_mul_r, add_comm]
      | sr k => rw [r_mul_sr, sr_mul_r, sub_eq_add_neg, hneg]

/-- The left cosets of `H` of the form `kH` with `k ∈ K` are counted by `K/H`, moved by `a`. -/
private lemma cosetsInside.{u} {G : Type u} [Group G] (H K : Subgroup G) (a : G) :
    ∃ f : K ⧸ H.subgroupOf K → Set G,
      (∀ k : K, f (QuotientGroup.mk k) = (a * (k : G)) • (H : Set G)) ∧ Function.Injective f ∧
      Set.range f = {C | ∃ k ∈ K, C = (a * k) • (H : Set G)} := by
  have rel : ∀ x y : K, (QuotientGroup.leftRel (H.subgroupOf K)) x y ↔
      (a * (x : G)) • (H : Set G) = (a * (y : G)) • (H : Set G) := by
    intro x y
    rw [QuotientGroup.leftRel_apply, leftCoset_eq_iff, Subgroup.mem_subgroupOf, mul_inv_rev,
      mul_assoc, inv_mul_cancel_left]
    rfl
  refine ⟨Quotient.lift (fun k : K => (a * (k : G)) • (H : Set G)) (fun x y h => (rel x y).1 h),
    fun k => rfl, ?_, ?_⟩
  · intro q q'
    induction q using Quotient.inductionOn with
    | h x =>
      induction q' using Quotient.inductionOn with
      | h y => exact fun h => Quotient.sound ((rel x y).2 h)
  · ext C
    constructor
    · rintro ⟨q, rfl⟩
      induction q using Quotient.inductionOn with
      | h x => exact ⟨x, x.2, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨QuotientGroup.mk ⟨k, hk⟩, rfl⟩

/-- x.grp.cosets.cosets.18.solution -/
theorem cosets18 :
    (∀ (G : Type*) [Group G] (H : Subgroup G),
      let N : Set G := {g | op g⁻¹ • (g • (H : Set G)) = (H : Set G)};
      (∀ g : G, (∃ k : G, g • (H : Set G) = op k • (H : Set G)) ↔
        g • (H : Set G) = op g • (H : Set G)) ∧
      (∀ g : G, g • (H : Set G) = op g • (H : Set G) ↔ g ∈ N) ∧
      (∀ g : G, (∃ k : G, g • (H : Set G) = op k • (H : Set G)) ↔ g ∈ N) ∧
      ∃ K : Subgroup G, (K : Set G) = N ∧ H ≤ K ∧
        {C : Set G | (∃ g : G, C = g • (H : Set G)) ∧ ∃ k : G, C = op k • (H : Set G)} =
          {C : Set G | (∃ g : G, C = g • (H : Set G)) ∧ C ⊆ N} ∧
        Nonempty (K ⧸ H.subgroupOf K ≃
          {C : Set G // (∃ g : G, C = g • (H : Set G)) ∧ ∃ k : G, C = op k • (H : Set G)}) ∧
        Nat.card {C : Set G // (∃ g : G, C = g • (H : Set G)) ∧ ∃ k : G, C = op k • (H : Set G)} =
          (H.subgroupOf K).index) ∧
    (∀ n : ℕ, 3 ≤ n → ∃ H : Subgroup (DihedralGroup n),
      (H : Set (DihedralGroup n)) = {1, sr 0} ∧
      (Odd n → Nat.card {C : Set (DihedralGroup n) //
        (∃ g : DihedralGroup n, C = g • (H : Set (DihedralGroup n))) ∧
          ∃ k : DihedralGroup n, C = op k • (H : Set (DihedralGroup n))} = 1) ∧
      (Even n → Nat.card {C : Set (DihedralGroup n) //
        (∃ g : DihedralGroup n, C = g • (H : Set (DihedralGroup n))) ∧
          ∃ k : DihedralGroup n, C = op k • (H : Set (DihedralGroup n))} = 2)) := by
  constructor
  · intro G _ H N
    have ha : ∀ g : G, (∃ k : G, g • (H : Set G) = op k • (H : Set G)) ↔
        g • (H : Set G) = op g • (H : Set G) := by
      intro g
      refine ⟨fun ⟨k, hk⟩ => ?_, fun h => ⟨g, h⟩⟩
      have hm : g ∈ op k • (H : Set G) := hk ▸ mem_own_leftCoset H.toSubmonoid g
      rw [hk]
      exact (rightCoset_eq_iff H).2 ((mem_rightCoset_iff k).1 hm)
    have hb : ∀ g : G, g • (H : Set G) = op g • (H : Set G) ↔ g ∈ N := by
      intro g
      show _ ↔ op g⁻¹ • (g • (H : Set G)) = (H : Set G)
      rw [op_inv, inv_smul_eq_iff]
    have hN : ∀ g : G, g ∈ N ↔ g ∈ Subgroup.normalizer (H : Set G) := by
      intro g
      rw [← hb, Subgroup.mem_normalizer_iff'' ]
      constructor
      · intro h x
        have := Set.ext_iff.1 h (x * g)
        rw [mem_leftCoset_iff, mem_rightCoset_iff, mul_inv_cancel_right, SetLike.mem_coe,
          SetLike.mem_coe, ← mul_assoc] at this
        exact this.symm
      · intro h
        ext y
        rw [mem_leftCoset_iff, mem_rightCoset_iff]
        have := h (y * g⁻¹)
        rw [show g⁻¹ * (y * g⁻¹) * g = g⁻¹ * y by group] at this
        exact this.symm
    have hK : ((Subgroup.normalizer (H : Set G) : Subgroup G) : Set G) = N := by
      ext g; exact (hN g).symm
    have hHK : H ≤ Subgroup.normalizer (H : Set G) := Subgroup.le_normalizer
    have hsub : ∀ g : G, g • (H : Set G) ⊆ N ↔ g ∈ N := by
      intro g
      constructor
      · exact fun h => h (mem_own_leftCoset H.toSubmonoid g)
      · rintro hg x hx
        rw [← hK] at hg ⊢
        have := (Subgroup.normalizer (H : Set G)).mul_mem hg (hHK ((mem_leftCoset_iff g).1 hx))
        rwa [mul_inv_cancel_left] at this
    have hset : {C : Set G | (∃ g : G, C = g • (H : Set G)) ∧ ∃ k : G, C = op k • (H : Set G)} =
        {C : Set G | (∃ g : G, C = g • (H : Set G)) ∧ C ⊆ N} := by
      ext C
      refine and_congr_right fun ⟨g, hg⟩ => ?_
      subst hg
      rw [ha, hb, hsub]
    refine ⟨ha, hb, fun g => (ha g).trans (hb g), Subgroup.normalizer (H : Set G), hK, hHK, hset, ?_⟩
    obtain ⟨f, _, hinj, hrange⟩ := cosetsInside H (Subgroup.normalizer (H : Set G)) 1
    have hr : Set.range f =
        {C : Set G | (∃ g : G, C = g • (H : Set G)) ∧ ∃ k : G, C = op k • (H : Set G)} := by
      rw [hrange, hset]
      ext C
      constructor
      · rintro ⟨k, hk, rfl⟩
        rw [one_mul]
        refine ⟨⟨k, rfl⟩, (hsub k).2 ?_⟩
        rw [← hK]; exact hk
      · rintro ⟨⟨g, rfl⟩, h⟩
        refine ⟨g, ?_, by rw [one_mul]⟩
        rw [← SetLike.mem_coe, hK]; exact (hsub g).1 h
    have e := (Equiv.ofInjective f hinj).trans (Equiv.subtypeEquivRight fun C => Set.ext_iff.1 hr C)
    exact ⟨⟨e⟩, (Nat.card_congr e).symm⟩
  · intro n hn
    obtain ⟨H, hH, -, -, -, -, -, hodd, heven⟩ := cosets17 n hn
    refine ⟨H, hH, fun ho => ?_, fun he => ?_⟩
    · have := (hodd ho).1
      show Nat.card {C : Set (DihedralGroup n) |
        (∃ g : DihedralGroup n, C = g • (H : Set (DihedralGroup n))) ∧
          ∃ k : DihedralGroup n, C = op k • (H : Set (DihedralGroup n))} = 1
      rw [this, Nat.card_coe_set_eq, Set.ncard_singleton]
    · have := (heven he).1
      show Nat.card {C : Set (DihedralGroup n) |
        (∃ g : DihedralGroup n, C = g • (H : Set (DihedralGroup n))) ∧
          ∃ k : DihedralGroup n, C = op k • (H : Set (DihedralGroup n))} = 2
      rw [this, Nat.card_coe_set_eq, Set.ncard_pair (heven he).2.1]

/-- x.grp.cosets.cosets.20.solution -/
theorem cosets20 :
    (let r : Perm (Fin 4) := c[0, 1, 2, 3];
      let s : Perm (Fin 4) := swap 1 3;
      let D : Finset (Perm (Fin 4)) := {1, r, r ^ 2, r ^ 3, s, r * s, r ^ 2 * s, r ^ 3 * s};
      let H : Finset (Perm (Fin 4)) := {1, s};
      let K : Finset (Perm (Fin 4)) := {1, r ^ 2, s, r ^ 2 * s};
      (Subgroup.closure {r, s} : Set (Perm (Fin 4))) = D ∧
      (∃ H' : Subgroup (Perm (Fin 4)), (H' : Set (Perm (Fin 4))) = H) ∧
      (∃ K' : Subgroup (Perm (Fin 4)), (K' : Set (Perm (Fin 4))) = K) ∧
      D.card = 8 ∧ K.card = 4 ∧
      r • H = (r * s) • H ∧ op r • H ≠ op (r * s) • H ∧
      r • H ≠ (r ^ 3 * s) • H ∧ op r • H = op (r ^ 3 * s) • H ∧
      r • H = {r, r * s} ∧ op r • H = {r, r ^ 3 * s} ∧
      (∀ a ∈ D, a • K = K ∨ a • K = r • K) ∧ K ≠ r • K ∧
      r • K = {r, r ^ 3, r * s, r ^ 3 * s} ∧
      K = H ∪ (r ^ 2) • H ∧ r • K = r • H ∪ (r ^ 3) • H ∧
      (r ^ 2) • H = {r ^ 2, r ^ 2 * s} ∧ (r ^ 3) • H = {r ^ 3, r ^ 3 * s} ∧
      (∀ a ∈ D, ((D.image (fun g => g • H)).filter (fun C => C ⊆ a • K)).card = 2)) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G), H ≤ K → ∀ a : G,
      ∃ f : K ⧸ H.subgroupOf K → Set G,
        (∀ k : K, f (QuotientGroup.mk k) = (a * (k : G)) • (H : Set G)) ∧ Function.Injective f ∧
        Set.range f = {C | (∃ g : G, C = g • (H : Set G)) ∧ C ⊆ a • (K : Set G)}) := by
  constructor
  · intro r s D H K
    have hD : Closed D := by decide +kernel
    have hH : Closed H := by decide +kernel
    have hK : Closed K := by decide +kernel
    refine ⟨?_, (exists_sub_iff H).2 hH, (exists_sub_iff K).2 hK, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    obtain ⟨D', hD'⟩ := (exists_sub_iff D).2 hD
    apply Set.Subset.antisymm
    · rw [← hD']
      refine (Subgroup.closure_le D').2 ?_
      rw [hD']
      rintro x (rfl | rfl)
      · simp [D]
      · simp [D]
    · intro x hx
      have hr : r ∈ Subgroup.closure {r, s} := Subgroup.subset_closure (Or.inl rfl)
      have hs : s ∈ Subgroup.closure {r, s} := Subgroup.subset_closure (Or.inr rfl)
      simp only [D, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact one_mem _
      · exact hr
      · exact pow_mem hr _
      · exact pow_mem hr _
      · exact hs
      · exact mul_mem hr hs
      · exact mul_mem (pow_mem hr _) hs
      · exact mul_mem (pow_mem hr _) hs
  · intro G _ H K hle a
    obtain ⟨f, h1, h2, h3⟩ := cosetsInside H K a
    refine ⟨f, h1, h2, ?_⟩
    rw [h3]
    ext C
    constructor
    · rintro ⟨k, hk, rfl⟩
      refine ⟨⟨_, rfl⟩, fun x hx => ?_⟩
      rw [mem_leftCoset_iff] at hx ⊢
      have := K.mul_mem hk (hle hx)
      rwa [mul_inv_rev, mul_assoc, mul_inv_cancel_left] at this
    · rintro ⟨⟨g, rfl⟩, h⟩
      have hg := (mem_leftCoset_iff a).1 (h (mem_own_leftCoset H.toSubmonoid g))
      exact ⟨a⁻¹ * g, hg, by rw [mul_inv_cancel_left]⟩

/-- x.grp.cosets.dedekind-law.02.solution -/
theorem dedekind02 (G : Type*) [Group G] (H K L : Subgroup G) (hHL : H ≤ L) :
    (∀ x k h : G, x = k * h → k ∈ K → h ∈ H → x ∈ L →
      k = x * h⁻¹ ∧ h ∈ L ∧ h⁻¹ ∈ L ∧ x * h⁻¹ ∈ L ∧ k ∈ L ∧ k ∈ K ⊓ L) ∧
    ((K ⊓ L : Subgroup G) : Set G) * (H : Set G) = ((K : Set G) * (H : Set G)) ∩ (L : Set G) := by
  have step : ∀ x k h : G, x = k * h → k ∈ K → h ∈ H → x ∈ L →
      k = x * h⁻¹ ∧ h ∈ L ∧ h⁻¹ ∈ L ∧ x * h⁻¹ ∈ L ∧ k ∈ L ∧ k ∈ K ⊓ L := by
    intro x k h e hk hh hx
    have e' : k = x * h⁻¹ := by rw [e, mul_inv_cancel_right]
    have hL : x * h⁻¹ ∈ L := L.mul_mem hx (L.inv_mem (hHL hh))
    have hkL : k ∈ L := e' ▸ hL
    exact ⟨e', hHL hh, L.inv_mem (hHL hh), hL, hkL, hk, hkL⟩
  refine ⟨step, Set.Subset.antisymm ?_ ?_⟩
  · rintro x ⟨k, hk, h, hh, rfl⟩
    exact ⟨Set.mul_mem_mul hk.1 hh, L.mul_mem hk.2 (hHL hh)⟩
  · rintro x ⟨⟨k, hk, h, hh, rfl⟩, hx⟩
    exact Set.mul_mem_mul (step _ k h rfl hk hh hx).2.2.2.2.2 hh

/-- x.grp.cosets.dedekind-law.03.solution -/
theorem dedekind03 :
    let h : Perm (Fin 4) := swap 0 1 * swap 2 3;
    let L : Finset (Perm (Fin 4)) := Finset.univ.filter (fun x => Perm.sign x = 1);
    let H : Finset (Perm (Fin 4)) := {1, h};
    let K : Finset (Perm (Fin 4)) := Finset.univ.filter (fun x => x 3 = 3);
    let six : Finset (Perm (Fin 4)) :=
      {1, c[0, 1, 2], c[0, 2, 1], h, c[1, 3, 2], c[0, 3, 2]};
    (L : Set (Perm (Fin 4))) = alternatingGroup (Fin 4) ∧
    K ∩ L = {1, c[0, 1, 2], c[0, 2, 1]} ∧
    h * c[0, 1, 2] = c[1, 3, 2] ∧ h * c[0, 2, 1] = c[0, 3, 2] ∧
    H * (K ∩ L) = six ∧ six.card = 6 ∧
    H * K = Finset.univ.filter (fun x => x 3 = 3 ∨ x 3 = 2) ∧ (H * K).card = 12 ∧
    (H * K) ∩ L = six ∧ H ⊆ L ∧
    c[0, 1, 2] ∈ six ∧ c[1, 3, 2] ∈ six ∧ (c[0, 1, 2] * c[1, 3, 2] : Perm (Fin 4)) = c[0, 1, 3] ∧
    (c[0, 1, 3] : Perm (Fin 4)) ∉ six ∧
    (¬ ∃ M : Subgroup (Perm (Fin 4)), (M : Set (Perm (Fin 4))) = ((H * K) ∩ L : Finset _)) ∧
    (∀ M : Subgroup (Perm (Fin 4)), M ≤ alternatingGroup (Fin 4) → Nat.card M ≠ 6) ∧
    swap 0 2 ∈ H * K ∧ swap 2 3 ∈ H * K ∧ (swap 0 2 * swap 2 3 : Perm (Fin 4)) 3 = 0 ∧
    ¬ ∃ M : Subgroup (Perm (Fin 4)), (M : Set (Perm (Fin 4))) = (H * K : Finset _) := by
  intro h L H K six
  have hsix : (H * K) ∩ L = six := by decide +kernel
  have h13 : swap 0 2 ∈ H * K := by decide +kernel
  have h34 : swap 2 3 ∈ H * K := by decide +kernel
  have no6 : ∀ M : Subgroup (Perm (Fin 4)), M ≤ alternatingGroup (Fin 4) → Nat.card M ≠ 6 := by
    intro M hM h6
    have h12 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
      rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card]; rfl
    let M' := M.subgroupOf (alternatingGroup (Fin 4))
    have hM' : Nat.card M' = 6 := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hM).toEquiv, h6]
    have hi : M'.index = 2 := by
      have := M'.card_mul_index
      rw [hM', h12] at this
      omega
    have hsq : ∀ g : Perm (Fin 4), Perm.sign g = 1 → g * g ∈ M := by
      intro g hg
      have := Subgroup.sq_mem_of_index_two hi ⟨g, Perm.mem_alternatingGroup.2 hg⟩
      rw [sq] at this
      exact this
    have hsub : ((L.image (fun g => g * g) : Finset _) : Set (Perm (Fin 4))) ⊆ M := by
      intro x hx
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hx
      exact hsq g (Finset.mem_filter.1 hg).2
    have h9 : (L.image (fun g => g * g)).card = 9 := by decide +kernel
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset, h9, ← Nat.card_coe_set_eq] at this
    change 9 ≤ Nat.card M at this
    omega
  refine ⟨?_, by decide +kernel, by decide, by decide, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, hsix, by decide +kernel, by decide, by decide,
    by decide, by decide, ?_, no6, h13, h34, by decide, ?_⟩
  · ext x
    simp [L, Perm.mem_alternatingGroup]
  · rw [hsix, exists_sub_iff]
    intro hc
    have := hc.2.1 c[0, 1, 2] (by decide) c[1, 3, 2] (by decide)
    revert this; decide
  · rw [exists_sub_iff]
    intro hc
    have := hc.2.1 _ h13 _ h34
    revert this; decide +kernel

private lemma botTop.{u} {G : Type u} [Group G] :
    (((⊥ : Subgroup G) : Set G) * ((⊤ : Subgroup G) : Set G)) = Set.univ := by
  rw [Subgroup.coe_bot, Subgroup.coe_top, Set.singleton_one, one_mul]

/-- x.grp.cosets.dedekind-law.05.solution -/
theorem dedekind05 :
    (∀ (G : Type*) [Group G] (H K L : Subgroup G), H ≤ L → H ⊓ K = L ⊓ K →
      (H : Set G) * (K : Set G) = (L : Set G) * (K : Set G) →
      ((H : Set G) * (K : Set G)) ∩ (L : Set G) = (H : Set G) * ((K ⊓ L : Subgroup G) : Set G) ∧
      K ⊓ L = K ⊓ H ∧
      (H : Set G) * ((K ⊓ H : Subgroup G) : Set G) ⊆ (H : Set G) * (H : Set G) ∧
      (H : Set G) * (H : Set G) ⊆ (H : Set G) ∧
      (H : Set G) ⊆ (H : Set G) * ((K ⊓ H : Subgroup G) : Set G) ∧
      (H : Set G) * ((K ⊓ H : Subgroup G) : Set G) = (H : Set G) ∧
      (L : Set G) ⊆ (L : Set G) * (K : Set G) ∧ (L : Set G) ⊆ (H : Set G) * (K : Set G) ∧
      ((H : Set G) * (K : Set G)) ∩ (L : Set G) = (L : Set G) ∧ L = H) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G),
      (H : Set G) * (K : Set G) * (K : Set G) = (H : Set G) * (K : Set G) ∧
      (K : Set G) * (K : Set G) = (K : Set G)) ∧
    (∀ (G : Type*) [Group G] [Nontrivial G],
      let H : Subgroup G := ⊥; let L : Subgroup G := ⊥; let K : Subgroup G := ⊤;
      H ≤ L ∧ H ⊓ K = L ⊓ K ∧ (H : Set G) * (K : Set G) = (L : Set G) * (K : Set G) ∧
      (H : Set G) * (K : Set G) * (K : Set G) ≠ (H : Set G) ∧
      (L : Set G) ⊂ (L : Set G) * (K : Set G) ∧
      ((H : Set G) * (K : Set G)) ∩ (L : Set G) ≠
        ((H : Set G) * (K : Set G)) ∩ ((L : Set G) * (K : Set G))) ∧
    (∀ (G : Type*) [Group G] (H K L : Subgroup G),
      (H : Set G) * (K : Set G) = (L : Set G) * (K : Set G) →
      (((H : Set G) * (K : Set G)) ∩ (L : Set G) =
          ((H : Set G) * (K : Set G)) ∩ ((L : Set G) * (K : Set G)) ↔
        (H : Set G) * (K : Set G) ⊆ (L : Set G)) ∧
      (H ≤ L → ((H : Set G) * (K : Set G)) ∩ (L : Set G) = (L : Set G) →
        (H : Set G) * (K : Set G) ⊆ (L : Set G) → (L : Set G) = (H : Set G) * (K : Set G)) ∧
      (H ≤ L → ((H : Set G) * (K : Set G)) ∩ ((L : Set G) * (K : Set G)) =
        ((H ⊓ L : Subgroup G) : Set G) * (K : Set G))) ∧
    (∃ H K L : Subgroup (Perm (Fin 3)),
      ((H : Set (Perm (Fin 3))) * (K : Set (Perm (Fin 3)))) ∩
          ((L : Set (Perm (Fin 3))) * (K : Set (Perm (Fin 3)))) ≠
        ((H ⊓ L : Subgroup (Perm (Fin 3))) : Set (Perm (Fin 3))) * (K : Set (Perm (Fin 3)))) ∧
    (∃ (G : Type) (_ : Group G) (H K L : Subgroup G),
      (H : Set G) * (K : Set G) = (L : Set G) * (K : Set G) ∧ H ≠ L) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G _ H K L hHL hcap hprod
    have hB : ((H : Set G) * (K : Set G)) ∩ (L : Set G) =
        (H : Set G) * ((K ⊓ L : Subgroup G) : Set G) := by
      apply Set.Subset.antisymm
      · rintro x ⟨⟨h, hh, k, hk, rfl⟩, hx⟩
        refine Set.mul_mem_mul hh ⟨hk, ?_⟩
        have := L.mul_mem (L.inv_mem (hHL hh)) hx
        rwa [inv_mul_cancel_left] at this
      · rintro x ⟨h, hh, k, hk, rfl⟩
        exact ⟨Set.mul_mem_mul hh hk.1, L.mul_mem (hHL hh) hk.2⟩
    have hA : K ⊓ L = K ⊓ H := by rw [inf_comm, ← hcap, inf_comm]
    have hHH : (H : Set G) * (H : Set G) = H := coe_mul_coe H
    have hsub : (H : Set G) * ((K ⊓ H : Subgroup G) : Set G) ⊆ (H : Set G) * (H : Set G) :=
      Set.mul_subset_mul_left (fun x hx => hx.2)
    have hC : (H : Set G) ⊆ (H : Set G) * ((K ⊓ H : Subgroup G) : Set G) := fun x hx =>
      Set.mem_mul.2 ⟨x, hx, 1, one_mem _, mul_one x⟩
    have hC' := Set.Subset.antisymm (hsub.trans hHH.subset) hC
    have hL : (L : Set G) ⊆ (L : Set G) * (K : Set G) := fun x hx =>
      Set.mem_mul.2 ⟨x, hx, 1, K.one_mem, mul_one x⟩
    have hL' : (L : Set G) ⊆ (H : Set G) * (K : Set G) := hprod ▸ hL
    have hD := Set.inter_eq_self_of_subset_right hL'
    refine ⟨hB, hA, hsub, hHH.subset, hC, hC', hL, hL', hD, ?_⟩
    apply SetLike.coe_injective
    rw [← hD, hB, hA, hC']
  · intro G _ H K
    refine ⟨?_, coe_mul_coe K⟩
    rw [mul_assoc, coe_mul_coe K]
  · intro G _ _ H L K
    have e : (H : Set G) * (K : Set G) = Set.univ := botTop
    have e' : (L : Set G) * (K : Set G) = Set.univ := botTop
    have ne : (Set.univ : Set G) ≠ ((⊥ : Subgroup G) : Set G) := by
      obtain ⟨x, hx⟩ := exists_ne (1 : G)
      intro h
      exact hx (Subgroup.mem_bot.1 (by rw [← SetLike.mem_coe, ← h]; trivial))
    refine ⟨le_rfl, rfl, rfl, ?_, ?_, ?_⟩
    · rw [e]
      show Set.univ * ((⊤ : Subgroup G) : Set G) ≠ ((⊥ : Subgroup G) : Set G)
      rw [Subgroup.coe_top, Set.univ_mul_univ]; exact ne
    · rw [e']
      exact (Set.subset_univ _).ssubset_of_ne ne.symm
    · rw [e, Set.univ_inter, Set.univ_inter]
      exact ne.symm
  · intro G _ H K L hprod
    have hL : (L : Set G) ⊆ (L : Set G) * (K : Set G) := fun x hx =>
      Set.mem_mul.2 ⟨x, hx, 1, K.one_mem, mul_one x⟩
    refine ⟨?_, fun _ h1 h2 => ?_, fun hle => ?_⟩
    · rw [← hprod, Set.inter_self, Set.inter_eq_left]
    · exact Set.Subset.antisymm (hprod.symm ▸ hL) h2
    · rw [← hprod, Set.inter_self, inf_eq_left.2 hle]
  · let two : ∀ (t : Perm (Fin 3)), t * t = 1 → Subgroup (Perm (Fin 3)) := fun t ht =>
      { carrier := {x | x = 1 ∨ x = t}
        one_mem' := Or.inl rfl
        mul_mem' := by
          rintro x y (rfl | rfl) (rfl | rfl)
          · exact Or.inl (one_mul 1)
          · exact Or.inr (one_mul _)
          · exact Or.inr (mul_one _)
          · exact Or.inl ht
        inv_mem' := by
          rintro x (rfl | rfl)
          · exact Or.inl inv_one
          · exact Or.inr (inv_eq_of_mul_eq_one_right ht) }
    refine ⟨two (swap 0 1) (by decide), two (swap 1 2) (by decide),
      alternatingGroup (Fin 3), fun h => ?_⟩
    have mem : (swap 0 2 : Perm (Fin 3)) ∈
        ((two (swap 0 1) (by decide) : Set (Perm (Fin 3))) *
            (two (swap 1 2) (by decide) : Set (Perm (Fin 3)))) ∩
          ((alternatingGroup (Fin 3) : Set (Perm (Fin 3))) *
            (two (swap 1 2) (by decide) : Set (Perm (Fin 3)))) ∨
        (c[0, 1, 2] : Perm (Fin 3)) ∈
        ((two (swap 0 1) (by decide) : Set (Perm (Fin 3))) *
            (two (swap 1 2) (by decide) : Set (Perm (Fin 3)))) ∩
          ((alternatingGroup (Fin 3) : Set (Perm (Fin 3))) *
            (two (swap 1 2) (by decide) : Set (Perm (Fin 3)))) := by
      right
      refine ⟨Set.mem_mul.2 ⟨swap 0 1, Or.inr rfl, swap 1 2, Or.inr rfl, by decide⟩,
        Set.mem_mul.2 ⟨c[0, 1, 2], Perm.mem_alternatingGroup.2 (by decide), 1, Or.inl rfl,
          mul_one _⟩⟩
    have hbot : ∀ x ∈ two (swap 0 1) (by decide) ⊓ alternatingGroup (Fin 3), x = 1 := by
      rintro x ⟨rfl | rfl, hx⟩
      · rfl
      · exact absurd (Perm.mem_alternatingGroup.1 hx) (by decide)
    have no : ∀ x ∈ ((two (swap 0 1) (by decide) ⊓ alternatingGroup (Fin 3) :
          Subgroup (Perm (Fin 3))) : Set (Perm (Fin 3))) *
        (two (swap 1 2) (by decide) : Set (Perm (Fin 3))), x = 1 ∨ x = swap 1 2 := by
      rintro x ⟨a, ha, b, hb, rfl⟩
      rw [hbot a ha]
      exact hb
    rw [h] at mem
    rcases mem with m | m
    · rcases no _ m with e | e <;> revert e <;> decide
    · rcases no _ m with e | e <;> revert e <;> decide
  · refine ⟨Multiplicative (ZMod 2), inferInstance, ⊥, ⊤, ⊤, ?_, bot_ne_top⟩
    rw [botTop, Subgroup.coe_top, Set.univ_mul_univ]

/-- x.grp.cosets.dedekind-law.06.solution -/
theorem dedekind06 :
    (∀ (G : Type*) [Group G] (H K L : Subgroup G), H ≤ L →
      (H : Set G) * (K : Set G) ⊆ ((H ⊔ K : Subgroup G) : Set G) ∧
      (∀ x : G, x ∈ H ⊔ K ↔
        x ∈ Submonoid.closure ((H : Set G) ∪ (K : Set G))) ∧
      (((H ⊔ K : Subgroup G) : Set G) = (H : Set G) * (K : Set G) ↔
        ∃ M : Subgroup G, (M : Set G) = (H : Set G) * (K : Set G)) ∧
      ((∃ M : Subgroup G, (M : Set G) = (H : Set G) * (K : Set G)) ↔
        (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)) ∧
      ((H : Set G) * (K : Set G)) ∩ (L : Set G) = (H : Set G) * ((K ⊓ L : Subgroup G) : Set G) ∧
      (H : Set G) * ((K ⊓ L : Subgroup G) : Set G) ⊆ ((H ⊔ (K ⊓ L) : Subgroup G) : Set G) ∧
      H ⊔ (K ⊓ L) ≤ (H ⊔ K) ⊓ L ∧
      ((H : Set G) * (K : Set G) = (K : Set G) * (H : Set G) → H ⊔ (K ⊓ L) = (H ⊔ K) ⊓ L)) ∧
    (let r : Perm (Fin 4) := c[0, 1, 2, 3];
      let s : Perm (Fin 4) := swap 1 3;
      ∃ H L K D : Subgroup (Perm (Fin 4)),
        D = Subgroup.closure {r, s} ∧ (H : Set (Perm (Fin 4))) = {1, s} ∧
        (L : Set (Perm (Fin 4))) = {1, r ^ 2, s, s * r ^ 2} ∧
        (K : Set (Perm (Fin 4))) = {1, s * r} ∧ H ≤ L ∧ H ⊔ K = D ∧
        Nat.card D = 8 ∧
        (H : Set (Perm (Fin 4))) * (K : Set (Perm (Fin 4))) = {1, s, s * r, r} ∧
        Nat.card ((H : Set (Perm (Fin 4))) * (K : Set (Perm (Fin 4))) : Set (Perm (Fin 4))) = 4 ∧
        ((H ⊔ K : Subgroup (Perm (Fin 4))) : Set (Perm (Fin 4))) ≠
          (H : Set (Perm (Fin 4))) * (K : Set (Perm (Fin 4))) ∧
        H ⊔ (K ⊓ L) = H ∧ Nat.card H = 2 ∧ (H ⊔ K) ⊓ L = L ∧ Nat.card L = 4 ∧
        H ⊔ (K ⊓ L) ≠ (H ⊔ K) ⊓ L) := by
  constructor
  · intro G _ H K L hHL
    have h1 : (H : Set G) * (K : Set G) ⊆ ((H ⊔ K : Subgroup G) : Set G) := by
      rintro x ⟨h, hh, k, hk, rfl⟩
      exact (H ⊔ K).mul_mem (Subgroup.mem_sup_left hh) (Subgroup.mem_sup_right hk)
    have h2 : ∀ x : G, x ∈ H ⊔ K ↔ x ∈ Submonoid.closure ((H : Set G) ∪ (K : Set G)) := by
      intro x
      rw [← Subgroup.mem_toSubmonoid, Subgroup.sup_eq_closure, Subgroup.closure_toSubmonoid]
      have : ((H : Set G) ∪ (K : Set G))⁻¹ = (H : Set G) ∪ (K : Set G) := by
        rw [Set.union_inv, inv_coe_set, inv_coe_set]
      rw [this, Set.union_self]
    have h3 : ((H ⊔ K : Subgroup G) : Set G) = (H : Set G) * (K : Set G) ↔
        ∃ M : Subgroup G, (M : Set G) = (H : Set G) * (K : Set G) := by
      refine ⟨fun h => ⟨_, h⟩, fun ⟨M, hM⟩ => Set.Subset.antisymm ?_ h1⟩
      rw [← hM]
      refine SetLike.coe_subset_coe.2 (sup_le (fun x hx => ?_) (fun x hx => ?_))
      · rw [← SetLike.mem_coe, hM]
        exact Set.mem_mul.2 ⟨x, hx, 1, K.one_mem, mul_one x⟩
      · rw [← SetLike.mem_coe, hM]
        exact Set.mem_mul.2 ⟨1, H.one_mem, x, hx, one_mul x⟩
    have h4 : (∃ M : Subgroup G, (M : Set G) = (H : Set G) * (K : Set G)) ↔
        (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G) := by
      constructor
      · rintro ⟨M, hM⟩
        have := congrArg (·⁻¹) hM
        simp only [inv_coe_set, mul_inv_rev] at this
        rw [← hM]; exact this
      · intro h
        refine ⟨{ carrier := (H : Set G) * (K : Set G), one_mem' := ?_, mul_mem' := ?_,
                  inv_mem' := ?_ }, rfl⟩
        · intro a b ha hb
          have e : ((H : Set G) * K) * ((H : Set G) * K) = (H : Set G) * K := by
            rw [mul_assoc, ← mul_assoc (K : Set G), ← h, mul_assoc, coe_mul_coe, ← mul_assoc,
              coe_mul_coe]
          exact e ▸ Set.mul_mem_mul ha hb
        · show (1 : G) ∈ (H : Set G) * (K : Set G)
          exact Set.mem_mul.2 ⟨1, H.one_mem, 1, K.one_mem, one_mul 1⟩
        · intro a ha
          have : a⁻¹ ∈ ((H : Set G) * K)⁻¹ := Set.inv_mem_inv.2 ha
          rwa [mul_inv_rev, inv_coe_set, inv_coe_set, ← h] at this
    have h5 : ((H : Set G) * (K : Set G)) ∩ (L : Set G) =
        (H : Set G) * ((K ⊓ L : Subgroup G) : Set G) := by
      apply Set.Subset.antisymm
      · rintro x ⟨⟨h, hh, k, hk, rfl⟩, hx⟩
        refine Set.mul_mem_mul hh ⟨hk, ?_⟩
        have := L.mul_mem (L.inv_mem (hHL hh)) hx
        rwa [inv_mul_cancel_left] at this
      · rintro x ⟨h, hh, k, hk, rfl⟩
        exact ⟨Set.mul_mem_mul hh hk.1, L.mul_mem (hHL hh) hk.2⟩
    have h6 : (H : Set G) * ((K ⊓ L : Subgroup G) : Set G) ⊆
        ((H ⊔ (K ⊓ L) : Subgroup G) : Set G) := by
      rintro x ⟨h, hh, k, hk, rfl⟩
      exact (H ⊔ (K ⊓ L)).mul_mem (Subgroup.mem_sup_left hh) (Subgroup.mem_sup_right hk)
    have h7 : H ⊔ (K ⊓ L) ≤ (H ⊔ K) ⊓ L :=
      sup_le (le_inf le_sup_left hHL) (inf_le_inf_right L le_sup_right)
    refine ⟨h1, h2, h3, h4, h5, h6, h7, fun h => le_antisymm h7 (fun x hx => ?_)⟩
    have e := h3.2 (h4.2 h)
    have hx' : x ∈ ((H : Set G) * (K : Set G)) ∩ (L : Set G) := ⟨e ▸ hx.1, hx.2⟩
    rw [h5] at hx'
    exact h6 hx'
  · intro r s
    let Df : Finset (Perm (Fin 4)) := {1, r, r ^ 2, r ^ 3, s, r * s, r ^ 2 * s, r ^ 3 * s}
    let Hf : Finset (Perm (Fin 4)) := {1, s}
    let Lf : Finset (Perm (Fin 4)) := {1, r ^ 2, s, s * r ^ 2}
    let Kf : Finset (Perm (Fin 4)) := {1, s * r}
    obtain ⟨H, hH⟩ := (exists_sub_iff Hf).2 (by decide +kernel)
    obtain ⟨L, hL⟩ := (exists_sub_iff Lf).2 (by decide +kernel)
    obtain ⟨K, hK⟩ := (exists_sub_iff Kf).2 (by decide +kernel)
    obtain ⟨D, hD⟩ := (exists_sub_iff Df).2 (by decide +kernel)
    have mH : ∀ x, x ∈ H ↔ x ∈ Hf := fun x => by rw [← SetLike.mem_coe, hH, Finset.mem_coe]
    have mK : ∀ x, x ∈ K ↔ x ∈ Kf := fun x => by rw [← SetLike.mem_coe, hK, Finset.mem_coe]
    have mL : ∀ x, x ∈ L ↔ x ∈ Lf := fun x => by rw [← SetLike.mem_coe, hL, Finset.mem_coe]
    have mD : ∀ x, x ∈ D ↔ x ∈ Df := fun x => by rw [← SetLike.mem_coe, hD, Finset.mem_coe]
    have hsH : s ∈ H := (mH _).2 (by simp [Hf])
    have hsK : s * r ∈ K := (mK _).2 (by simp [Kf])
    have hss : s * s = 1 := by decide
    have hr : r ∈ H ⊔ K := by
      have := (H ⊔ K).mul_mem (Subgroup.mem_sup_left (T := K) hsH)
        (Subgroup.mem_sup_right (S := H) hsK)
      rwa [← mul_assoc, hss, one_mul] at this
    have hgen : Subgroup.closure {r, s} ≤ H ⊔ K := by
      rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      · exact hr
      · exact Subgroup.mem_sup_left hsH
    have hDle : D ≤ Subgroup.closure {r, s} := by
      intro x hx
      have hr' : r ∈ Subgroup.closure {r, s} := Subgroup.subset_closure (Or.inl rfl)
      have hs' : s ∈ Subgroup.closure {r, s} := Subgroup.subset_closure (Or.inr rfl)
      rw [mD] at hx
      simp only [Df, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact one_mem _
      · exact hr'
      · exact pow_mem hr' _
      · exact pow_mem hr' _
      · exact hs'
      · exact mul_mem hr' hs'
      · exact mul_mem (pow_mem hr' _) hs'
      · exact mul_mem (pow_mem hr' _) hs'
    have hle : H ⊔ K ≤ D := by
      refine sup_le (fun x hx => (mD x).2 ?_) (fun x hx => (mD x).2 ?_)
      · exact (show Hf ⊆ Df by decide +kernel) ((mH x).1 hx)
      · exact (show Kf ⊆ Df by decide +kernel) ((mK x).1 hx)
    have hsup : H ⊔ K = D := le_antisymm hle (hDle.trans hgen)
    have hDc : D = Subgroup.closure {r, s} := le_antisymm hDle (hgen.trans hle)
    have hHL : H ≤ L := fun x hx =>
      (mL x).2 ((show Hf ⊆ Lf by decide +kernel) ((mH x).1 hx))
    have card : ∀ (M : Subgroup (Perm (Fin 4))) (f : Finset (Perm (Fin 4))),
        (M : Set (Perm (Fin 4))) = f → Nat.card M = f.card := by
      intro M f h
      show Nat.card (M : Set (Perm (Fin 4))) = _
      rw [h, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have hHK : (H : Set (Perm (Fin 4))) * (K : Set (Perm (Fin 4))) =
        ((Hf * Kf : Finset _) : Set (Perm (Fin 4))) := by
      rw [hH, hK, Finset.coe_mul]
    have hHK' : Hf * Kf = {1, s, s * r, r} := by decide +kernel
    have hKL : K ⊓ L = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have : ∀ y ∈ Kf, y ∈ Lf → y = 1 := by decide +kernel
      exact Subgroup.mem_bot.2 (this x ((mK x).1 hx.1) ((mL x).1 hx.2))
    have e1 : H ⊔ (K ⊓ L) = H := by rw [hKL, sup_bot_eq]
    have e2 : (H ⊔ K) ⊓ L = L := by
      rw [hsup, inf_eq_right]
      exact fun x hx => (mD x).2 ((show Lf ⊆ Df by decide +kernel) ((mL x).1 hx))
    have cH : Nat.card H = 2 := by rw [card H Hf hH]; decide +kernel
    have cL : Nat.card L = 4 := by rw [card L Lf hL]; decide +kernel
    refine ⟨H, L, K, D, hDc, by rw [hH]; simp [Hf], by rw [hL]; simp [Lf], by rw [hK]; simp [Kf],
      hHL, hsup, ?_, ?_, ?_, ?_, e1, cH, e2, cL, ?_⟩
    · rw [card D Df hD]; decide +kernel
    · rw [hHK, hHK']; simp
    · rw [hHK, Nat.card_coe_set_eq, Set.ncard_coe_finset]; decide +kernel
    · rw [hsup, hD, hHK, Ne, Finset.coe_inj]; decide +kernel
    · rw [e1, e2]
      intro h
      rw [h, cL] at cH
      omega

/-- x.grp.cosets.dedekind-law.07.solution -/
theorem dedekind07 :
    let r : Perm (Fin 4) := c[0, 1, 2, 3];
    let Cf : Finset (Perm (Fin 4)) := {1, r, r ^ 2, r ^ 3};
    let Vf : Finset (Perm (Fin 4)) :=
      {1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2};
    ∃ C V : Subgroup (Perm (Fin 4)),
      C = Subgroup.zpowers r ∧ (C : Set (Perm (Fin 4))) = Cf ∧
      r ^ 2 = swap 0 2 * swap 1 3 ∧ r ^ 3 = c[0, 3, 2, 1] ∧
      Perm.sign r = -1 ∧ Perm.sign (r ^ 3) = -1 ∧ Perm.sign (r ^ 2) = 1 ∧ r ^ 2 ∈ V ∧
      (V : Set (Perm (Fin 4))) = Vf ∧
      let A : Subgroup (Perm (Fin 4)) := alternatingGroup (Fin 4);
      A ⊓ C = V ⊓ C ∧ ((A ⊓ C : Subgroup _) : Set (Perm (Fin 4))) = {1, r ^ 2} ∧
      (V ⊓ C).relIndex (A ⊓ C) = 1 ∧
      Nat.card ((A : Set (Perm (Fin 4))) * (C : Set (Perm (Fin 4))) : Set (Perm (Fin 4))) = 24 ∧
      Nat.card ((V : Set (Perm (Fin 4))) * (C : Set (Perm (Fin 4))) : Set (Perm (Fin 4))) = 8 ∧
      V.relIndex A = 3 ∧ 3 = (24 / 8) * 1 ∧
      (⊤ : Subgroup (Perm (Fin 4))) ⊓ C = C ∧ Nat.card C = 4 ∧
      Nat.card (A ⊓ C : Subgroup _) = 2 ∧
      (A ⊓ C).relIndex ((⊤ : Subgroup _) ⊓ C) = 2 ∧
      Nat.card (((⊤ : Subgroup (Perm (Fin 4))) : Set (Perm (Fin 4))) * (C : Set (Perm (Fin 4))) :
        Set (Perm (Fin 4))) = 24 ∧
      A.relIndex ⊤ = 2 ∧ 2 = (24 / 24) * 2 := by
  intro r Cf Vf
  let Af : Finset (Perm (Fin 4)) := Finset.univ.filter (fun x => Perm.sign x = 1)
  obtain ⟨C, hC⟩ := (exists_sub_iff Cf).2 (by decide +kernel)
  obtain ⟨V, hV⟩ := (exists_sub_iff Vf).2 (by decide +kernel)
  have mC : ∀ x, x ∈ C ↔ x ∈ Cf := fun x => by rw [← SetLike.mem_coe, hC, Finset.mem_coe]
  have mV : ∀ x, x ∈ V ↔ x ∈ Vf := fun x => by rw [← SetLike.mem_coe, hV, Finset.mem_coe]
  have hCz : C = Subgroup.zpowers r := by
    apply le_antisymm
    · intro x hx
      rw [mC] at hx
      simp only [Cf, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact one_mem _
      · exact Subgroup.mem_zpowers r
      · exact pow_mem (Subgroup.mem_zpowers r) _
      · exact pow_mem (Subgroup.mem_zpowers r) _
    · exact Subgroup.zpowers_le.2 ((mC r).2 (by simp [Cf]))
  have hA : ((alternatingGroup (Fin 4) : Subgroup _) : Set (Perm (Fin 4))) = Af := by
    ext x
    simp [Af, Perm.mem_alternatingGroup]
  have card : ∀ (M : Subgroup (Perm (Fin 4))) (f : Finset (Perm (Fin 4))),
      (M : Set (Perm (Fin 4))) = f → Nat.card M = f.card := by
    intro M f h
    show Nat.card (M : Set (Perm (Fin 4))) = _
    rw [h, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have rel : ∀ (M N : Subgroup (Perm (Fin 4))), M ≤ N → Nat.card M * M.relIndex N = Nat.card N := by
    intro M N h
    rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv]
    exact (M.subgroupOf N).card_mul_index
  have hAC : ((alternatingGroup (Fin 4) ⊓ C : Subgroup _) : Set (Perm (Fin 4))) =
      ((Af ∩ Cf : Finset _) : Set (Perm (Fin 4))) := by
    rw [Subgroup.coe_inf, hA, hC, Finset.coe_inter]
  have hVC : ((V ⊓ C : Subgroup _) : Set (Perm (Fin 4))) =
      ((Vf ∩ Cf : Finset _) : Set (Perm (Fin 4))) := by
    rw [Subgroup.coe_inf, hV, hC, Finset.coe_inter]
  have i1 : Af ∩ Cf = {1, r ^ 2} := by decide +kernel
  have i2 : Vf ∩ Cf = {1, r ^ 2} := by decide +kernel
  have eAV : alternatingGroup (Fin 4) ⊓ C = V ⊓ C := by
    apply SetLike.coe_injective
    rw [hAC, hVC, i1, i2]
  have cAC : Nat.card (alternatingGroup (Fin 4) ⊓ C : Subgroup _) = 2 := by
    rw [card _ _ hAC, i1]; decide +kernel
  have cC : Nat.card C = 4 := by rw [card C Cf hC]; decide +kernel
  have cV : Nat.card V = 4 := by rw [card V Vf hV]; decide +kernel
  have cA : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [card _ _ hA]; decide +kernel
  have cT : Nat.card (⊤ : Subgroup (Perm (Fin 4))) = 24 := by
    rw [Subgroup.card_top, Nat.card_eq_fintype_card]; decide +kernel
  have hVA : V ≤ alternatingGroup (Fin 4) := by
    intro x hx
    rw [← SetLike.mem_coe, hA, Finset.mem_coe]
    exact (show Vf ⊆ Af by decide +kernel) ((mV x).1 hx)
  have prod : ∀ (M : Subgroup (Perm (Fin 4))) (f : Finset (Perm (Fin 4))),
      (M : Set (Perm (Fin 4))) = f →
      Nat.card ((M : Set (Perm (Fin 4))) * (C : Set (Perm (Fin 4))) : Set (Perm (Fin 4))) =
        (f * Cf).card := by
    intro M f h
    rw [h, hC, ← Finset.coe_mul, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hT : ((⊤ : Subgroup (Perm (Fin 4))) : Set (Perm (Fin 4))) =
      ((Finset.univ : Finset (Perm (Fin 4))) : Set _) := by
    rw [Subgroup.coe_top, Finset.coe_univ]
  have top : (⊤ : Subgroup (Perm (Fin 4))) ⊓ C = C := top_inf_eq C
  have rel1 : (V ⊓ C).relIndex (alternatingGroup (Fin 4) ⊓ C) = 1 := by
    rw [← eAV, Subgroup.relIndex_self]
  have rel2 : V.relIndex (alternatingGroup (Fin 4)) = 3 := by
    have := rel _ _ hVA
    rw [cV, cA] at this
    omega
  have rel3 : (alternatingGroup (Fin 4) ⊓ C).relIndex ((⊤ : Subgroup _) ⊓ C) = 2 := by
    rw [top]
    have := rel (alternatingGroup (Fin 4) ⊓ C) C inf_le_right
    rw [cAC, cC] at this
    omega
  have rel4 : (alternatingGroup (Fin 4)).relIndex ⊤ = 2 := by
    have := rel (alternatingGroup (Fin 4)) ⊤ le_top
    rw [cA, cT] at this
    omega
  refine ⟨C, V, hCz, hC, by decide, by decide, by decide, by decide, by decide,
    (mV _).2 (by decide +kernel), hV, eAV, by rw [hAC, i1]; simp, rel1, ?_, ?_, rel2, by norm_num,
    top, cC, cAC, rel3, ?_, rel4, by norm_num⟩
  · rw [prod _ _ hA]; decide +kernel
  · rw [prod _ _ hV]; decide +kernel
  · rw [prod _ _ hT]; decide +kernel

end Arche.Lessons.Sol.L1.B37
