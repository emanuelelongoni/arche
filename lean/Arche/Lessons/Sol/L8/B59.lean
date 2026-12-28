import Mathlib

/-!
Certificates for worked solutions: comparing sizes to force equality (10-12, 14-16) and
computing with central commutators (01).
-/

namespace Arche.Lessons.Sol.L8.B59

open scoped commutatorElement

/-! ### 10. Bounded powers of an integer matrix -/

theorem finite_order_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.det ≠ 0) (c : ℕ)
    (hb : ∀ k : ℕ, 1 ≤ k → ∀ i j, |(A ^ k) i j| ≤ (c : ℤ)) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ (2 * c + 1) ^ (n ^ 2) ∧ A ^ m = 1 := by
  classical
  set N := (2 * c + 1) ^ (n ^ 2) + 1 with hN
  let box : Finset (Matrix (Fin n) (Fin n) ℤ) :=
    Fintype.piFinset fun _ : Fin n => Fintype.piFinset fun _ : Fin n => Finset.Icc (-(c : ℤ)) c
  have hbox : box.card = (2 * c + 1) ^ (n ^ 2) := by
    have h1 : (Finset.Icc (-(c : ℤ)) c).card = 2 * c + 1 := by
      rw [Int.card_Icc]; omega
    show (Fintype.piFinset fun _ : Fin n =>
      Fintype.piFinset fun _ : Fin n => Finset.Icc (-(c : ℤ)) c).card = _
    simp only [Fintype.card_piFinset, h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← pow_mul, sq]
  have hmaps : ∀ k ∈ Finset.Icc 1 N, A ^ k ∈ box := by
    intro k hk
    have hk1 := (Finset.mem_Icc.mp hk).1
    refine Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun j => ?_
    exact Finset.mem_Icc.mpr (abs_le.mp (hb k hk1 i j))
  have hcard : box.card < (Finset.Icc 1 N).card := by
    rw [hbox, Nat.card_Icc]; omega
  obtain ⟨i, hi, j, hj, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have key : ∀ i j : ℕ, i < j → A ^ i = A ^ j → A ^ (j - i) = 1 := by
    intro i j hij h
    have hreg : IsLeftRegular (A ^ i) := by
      intro X Y hXY
      have hd : (A ^ i).det ≠ 0 := by rw [Matrix.det_pow]; exact pow_ne_zero _ hA
      have h' := congrArg (fun Z => (A ^ i).adjugate * Z) hXY
      simp only [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul] at h'
      exact smul_right_injective _ hd h'
    apply hreg
    simp only
    rw [← pow_add, mul_one, Nat.add_sub_cancel' hij.le, h]
  rw [Finset.mem_Icc] at hi hj
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨j - i, by omega, by omega, key i j h heq⟩
  · exact ⟨i - j, by omega, by omega, key j i h heq.symm⟩

noncomputable def rot : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos 1, -Real.sin 1; Real.sin 1, Real.cos 1]

lemma rot_pow (k : ℕ) : rot ^ k = !![Real.cos k, -Real.sin k; Real.sin k, Real.cos k] := by
  induction k with
  | zero => simp [Matrix.one_fin_two]
  | succ k ih =>
    rw [pow_succ, ih, rot, Matrix.mul_fin_two]
    push_cast
    rw [Real.cos_add, Real.sin_add]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

/-- `x.tech.compare-sizes-to-force-equality.10.solution` -/
theorem bounded_powers :
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), A.det ≠ 0 → ∀ C : ℝ,
      (∀ k : ℕ, 1 ≤ k → ∀ i j, |(((A ^ k) i j : ℤ) : ℝ)| ≤ C) →
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ (2 * ⌊C⌋₊ + 1) ^ (n ^ 2) ∧ A ^ m = 1) ∧
    (∀ n : ℕ, (∀ k : ℕ, 1 ≤ k → (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) ^ k = 0) ∧
      ∀ m : ℕ, 1 ≤ m → (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) ^ m ≠ 1) ∧
    ((!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 ∧
      (∀ k : ℕ, (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) ^ k = !![1, (k : ℤ); 0, 1]) ∧
      ∀ m : ℕ, 1 ≤ m → (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) ^ m ≠ 1) ∧
    (rot.det = 1 ∧ (∀ k : ℕ, ∀ i j, |(rot ^ k) i j| ≤ 1) ∧ ∀ m : ℕ, 1 ≤ m → rot ^ m ≠ 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n A hA C hC
    refine finite_order_bound A hA ⌊C⌋₊ fun k hk i j => ?_
    have h := hC k hk i j
    have h' : (((A ^ k) i j).natAbs : ℝ) ≤ C := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact h
    have h'' := Nat.le_floor h'
    rw [Int.abs_eq_natAbs]; exact_mod_cast h''
  · intro n
    refine ⟨fun k hk => zero_pow (by omega), fun m hm h => ?_⟩
    rw [zero_pow (by omega)] at h
    exact zero_ne_one h
  · have hp : ∀ k : ℕ, (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) ^ k = !![1, (k : ℤ); 0, 1] := by
      intro k
      induction k with
      | zero => simp [Matrix.one_fin_two]
      | succ k ih =>
        rw [pow_succ, ih, Matrix.mul_fin_two]
        simp [add_comm]
    refine ⟨by simp [Matrix.det_fin_two_of], hp, fun m hm h => ?_⟩
    rw [hp] at h
    have := congrFun (congrFun h 0) 1
    simp at this
    omega
  · refine ⟨?_, ?_, ?_⟩
    · rw [rot, Matrix.det_fin_two_of]
      have := Real.sin_sq_add_cos_sq 1
      nlinarith
    · intro k i j
      rw [rot_pow]
      fin_cases i <;> fin_cases j <;>
        simp [Real.abs_cos_le_one, Real.abs_sin_le_one]
    · intro m hm h
      rw [rot_pow] at h
      have h00 := congrFun (congrFun h 0) 0
      simp at h00
      obtain ⟨j, hj⟩ := (Real.cos_eq_one_iff _).mp h00
      have hj0 : j ≠ 0 := by
        rintro rfl
        simp at hj
        have : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        exact this hj.symm
      apply irrational_pi
      refine ⟨(m : ℚ) / (2 * j), ?_⟩
      have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast hj0
      push_cast
      rw [← hj]
      field_simp

/-- The first paragraph of the same solution: left multiplication on the set of positive powers. -/
theorem bounded_powers_by_translation {M : Type*} [Monoid M] (A : M) (hA : IsUnit A)
    (hfin : {X : M | ∃ k : ℕ, 1 ≤ k ∧ X = A ^ k}.Finite) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ {X : M | ∃ k : ℕ, 1 ≤ k ∧ X = A ^ k}.ncard ∧ A ^ m = 1 := by
  set S := {X : M | ∃ k : ℕ, 1 ≤ k ∧ X = A ^ k} with hS
  have hmaps : Set.MapsTo (fun X => A * X) S S := by
    rintro X ⟨k, hk, rfl⟩
    exact ⟨k + 1, by omega, (pow_succ' A k).symm⟩
  have hinj : Set.InjOn (fun X => A * X) S := fun X _ Y _ h => hA.mul_left_cancel h
  have hsurj : Set.SurjOn (fun X => A * X) S S :=
    ((hfin.injOn_iff_bijOn_of_mapsTo hmaps).mp hinj).surjOn
  have hmem : A ∈ S := ⟨1, le_refl 1, (pow_one A).symm⟩
  obtain ⟨X, ⟨k, hk, rfl⟩, h⟩ := hsurj hmem
  have hex : ∃ m : ℕ, 1 ≤ m ∧ A ^ m = 1 :=
    ⟨k, hk, hA.mul_left_cancel (by simpa using h)⟩
  classical
  set m := Nat.find hex with hm
  obtain ⟨hm1, hmA⟩ := Nat.find_spec hex
  refine ⟨m, hm1, ?_, hmA⟩
  have hsub : (fun i => A ^ i) '' (Set.Icc 1 m) ⊆ S := by
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨i, hi.1, rfl⟩
  have hinj2 : Set.InjOn (fun i => A ^ i) (Set.Icc 1 m) := by
    have key : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ m → A ^ i ≠ A ^ j := by
      intro i j hi hij hj h
      have h1 : A ^ (j - i) = 1 := by
        apply (hA.pow i).mul_left_cancel
        rw [← pow_add, mul_one, Nat.add_sub_cancel' hij.le, h]
      exact Nat.find_min hex (show j - i < m by omega) ⟨by omega, h1⟩
    intro i hi j hj h
    rcases lt_trichotomy i j with hlt | heq | hlt
    · exact absurd h (key i j hi.1 hlt hj.2)
    · exact heq
    · exact absurd h.symm (key j i hj.1 hlt hi.2)
  have h1 := Set.ncard_le_ncard hsub hfin
  rw [hinj2.ncard_image, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc] at h1
  omega

/-! ### 11. Order 12 without a normal Sylow 3-subgroup -/

/-- `x.tech.compare-sizes-to-force-equality.11.solution` -/
theorem order_twelve {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 12)
    (hn : ∀ P : Sylow 3 G, ¬ (P : Subgroup G).Normal) :
    Nat.card (Sylow 3 G) = 4 ∧
    (∀ P : Sylow 3 G, Subgroup.normalizer ((P : Subgroup G) : Set G) = (P : Subgroup G)) ∧
    Nat.card {g : G // orderOf g = 3} = 8 ∧
    Subgroup.closure {g : G | orderOf g = 3} = ⊤ ∧
    Nonempty (G ≃* alternatingGroup (Fin 4)) := by
  classical
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hfac : (12 : ℕ).factorization 3 = 1 := by
    rw [show (12 : ℕ) = 3 * 4 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num)]
    rw [Finsupp.add_apply, Nat.prime_three.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 4)]
  have hP3 : ∀ P : Sylow 3 G, Nat.card (P : Subgroup G) = 3 := by
    intro P
    rw [P.card_eq_multiplicity, hG, hfac, pow_one]
  have h4 : Nat.card (Sylow 3 G) = 4 := by
    obtain ⟨P⟩ : Nonempty (Sylow 3 G) := inferInstance
    have hmod := card_sylow_modEq_one 3 G
    have hidx : (P : Subgroup G).index = 4 := by
      have := (P : Subgroup G).card_mul_index
      rw [hP3 P, hG] at this; omega
    have hdvd : Nat.card (Sylow 3 G) ∣ 4 := hidx ▸ P.card_dvd_index
    have hne : Nat.card (Sylow 3 G) ≠ 1 := by
      intro h1
      haveI : Subsingleton (Sylow 3 G) := (Nat.card_eq_one_iff_unique.mp h1).1
      exact hn P (Sylow.normal_of_subsingleton P)
    have hle : Nat.card (Sylow 3 G) ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
    have hpos : 0 < Nat.card (Sylow 3 G) := Nat.card_pos
    unfold Nat.ModEq at hmod
    interval_cases h : Nat.card (Sylow 3 G) <;> omega
  have hNP : ∀ P : Sylow 3 G, Subgroup.normalizer ((P : Subgroup G) : Set G) = (P : Subgroup G) := by
    intro P
    have hidx : Nat.card (Sylow 3 G)
        = (Subgroup.normalizer ((P : Subgroup G) : Set G)).index := P.card_eq_index_normalizer
    rw [h4] at hidx
    have hc := (Subgroup.normalizer ((P : Subgroup G) : Set G)).card_mul_index
    rw [← hidx, hG] at hc
    symm
    apply Subgroup.eq_of_le_of_card_ge Subgroup.le_normalizer
    rw [hP3 P]; omega
  have hmeet : ∀ P Q : Sylow 3 G, ∀ g : G, g ∈ (P : Subgroup G) → g ∈ (Q : Subgroup G) →
      g ≠ 1 → P = Q := by
    intro P Q g hgP hgQ hg
    have hz : ∀ R : Sylow 3 G, g ∈ (R : Subgroup G) → Subgroup.zpowers g = (R : Subgroup G) := by
      intro R hR
      apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hR)
      rw [hP3 R, Nat.card_zpowers]
      have h1 : orderOf g ∣ 3 := by
        have := Subgroup.orderOf_dvd_natCard (R : Subgroup G) hR
        rwa [hP3 R] at this
      rcases (Nat.dvd_prime Nat.prime_three).mp h1 with h | h
      · exact absurd (orderOf_eq_one_iff.mp h) hg
      · omega
    exact Sylow.ext ((hz P hgP).symm.trans (hz Q hgQ))
  have h8 : Nat.card {g : G // orderOf g = 3} = 8 := by
    have hord : ∀ P : Sylow 3 G, ∀ g : G, g ∈ (P : Subgroup G) → g ≠ 1 → orderOf g = 3 := by
      intro P g hg h1
      have := Subgroup.orderOf_dvd_natCard (P : Subgroup G) hg
      rw [hP3 P] at this
      rcases (Nat.dvd_prime Nat.prime_three).mp this with h | h
      · exact absurd (orderOf_eq_one_iff.mp h) h1
      · exact h
    let f : (Σ P : Sylow 3 G, {g : (P : Subgroup G) // g ≠ 1}) → {g : G // orderOf g = 3} :=
      fun x => ⟨(x.2.1 : G), hord x.1 _ x.2.1.2 (fun h => x.2.2 (Subtype.ext h))⟩
    have hf : Function.Bijective f := by
      constructor
      · rintro ⟨P, ⟨a, ha⟩, ha1⟩ ⟨Q, ⟨b, hb⟩, hb1⟩ h
        have hab : a = b := congrArg Subtype.val h
        subst hab
        have : P = Q := hmeet P Q a ha hb (fun h => ha1 (Subtype.ext h))
        subst this
        rfl
      · rintro ⟨g, hg⟩
        have hz : IsPGroup 3 (Subgroup.zpowers g) := by
          apply IsPGroup.of_card (n := 1)
          rw [Nat.card_zpowers, hg, pow_one]
        obtain ⟨P, hP⟩ := hz.exists_le_sylow
        have hg1 : g ≠ 1 := by
          rintro rfl
          simp at hg
        exact ⟨⟨P, ⟨g, hP (Subgroup.mem_zpowers g)⟩, fun h => hg1 (congrArg Subtype.val h)⟩, rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hf)]
    haveI : Fintype (Sylow 3 G) := Fintype.ofFinite _
    have h2 : ∀ P : Sylow 3 G, Nat.card {g : (P : Subgroup G) // g ≠ 1} = 2 := by
      intro P
      haveI : Fintype (P : Subgroup G) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
        ← Nat.card_eq_fintype_card, hP3 P]
    rw [Nat.card_sigma]
    simp only [h2, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← Nat.card_eq_fintype_card, h4]
  have htop : Subgroup.closure {g : G | orderOf g = 3} = ⊤ := by
    set H := Subgroup.closure {g : G | orderOf g = 3} with hH
    apply Subgroup.eq_top_of_card_eq
    have hsub : insert (1 : G) {g : G | orderOf g = 3} ⊆ (H : Set G) :=
      Set.insert_subset H.one_mem Subgroup.subset_closure
    have h9 := Set.ncard_le_ncard hsub (Set.toFinite _)
    have h1n : (1 : G) ∉ {g : G | orderOf g = 3} := by simp
    have h8' : {g : G | orderOf g = 3}.ncard = 8 := by
      rw [← Nat.card_coe_set_eq]; exact h8
    rw [Set.ncard_insert_of_notMem h1n (Set.toFinite _), h8', ← Nat.card_coe_set_eq] at h9
    have h9' : 9 ≤ Nat.card H := h9
    have hd := Subgroup.card_subgroup_dvd_card H
    rw [hG] at hd ⊢
    have hle := Nat.le_of_dvd (by norm_num) hd
    interval_cases h : Nat.card H <;> omega
  refine ⟨h4, hNP, h8, htop, ?_⟩
  have e : Sylow 3 G ≃ Fin 4 := (Finite.equivFin _).trans (finCongr h4)
  let θ : G →* Equiv.Perm (Fin 4) :=
    (e.permCongrHom.toMonoidHom).comp (MulAction.toPermHom G (Sylow 3 G))
  have hinj : Function.Injective θ := by
    rw [injective_iff_map_eq_one]
    intro g hg
    have hg' : MulAction.toPermHom G (Sylow 3 G) g = 1 := by
      apply e.permCongrHom.injective
      rw [map_one]; exact hg
    have hmem : ∀ P : Sylow 3 G, g ∈ (P : Subgroup G) := by
      intro P
      rw [← hNP P]
      apply Sylow.smul_eq_iff_mem_normalizer.mp
      exact congrArg (fun σ : Equiv.Perm (Sylow 3 G) => σ P) hg'
    by_contra h1
    have : Subsingleton (Sylow 3 G) := ⟨fun P Q => hmeet P Q g (hmem P) (hmem Q) h1⟩
    have := Finite.card_le_one_iff_subsingleton.mpr this
    omega
  have hle : θ.range ≤ alternatingGroup (Fin 4) := by
    have hk : Subgroup.closure {g : G | orderOf g = 3} ≤ (Equiv.Perm.sign.comp θ).ker := by
      rw [Subgroup.closure_le]
      intro g hg
      have h3 : g ^ 3 = 1 := by
        have := pow_orderOf_eq_one g
        rwa [show orderOf g = 3 from hg] at this
      have hs : (Equiv.Perm.sign (θ g)) ^ 3 = 1 := by
        rw [← map_pow, ← map_pow, h3, map_one, map_one]
      have hs2 : (Equiv.Perm.sign (θ g)) ^ 2 = 1 := Int.units_sq _
      rw [pow_succ, hs2, one_mul] at hs
      exact hs
    rw [htop] at hk
    rintro _ ⟨g, rfl⟩
    exact Equiv.Perm.mem_alternatingGroup.mpr (hk (Subgroup.mem_top g))
  have hrange : θ.range = alternatingGroup (Fin 4) := by
    apply Subgroup.eq_of_le_of_card_ge hle
    rw [← Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv, hG,
      nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
    decide
  exact ⟨(MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hrange)⟩

/-! ### 12. Two large subsets -/

lemma two_large {G : Type*} [Group G] [Finite G] (A B : Set G) (h : Nat.card G < A.ncard + B.ncard)
    (g : G) : ∃ a ∈ A, ∃ b ∈ B, g = a * b := by
  have himg : ((fun b => g * b⁻¹) '' B).ncard = B.ncard :=
    Set.ncard_image_of_injective B
      (fun x y hxy => inv_injective (mul_left_cancel hxy))
  have hne : (A ∩ (fun b => g * b⁻¹) '' B).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro he
    have hd : Disjoint A ((fun b => g * b⁻¹) '' B) := Set.disjoint_iff_inter_eq_empty.mpr he
    have hu := Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)
    have hle := Set.ncard_le_card (A ∪ (fun b => g * b⁻¹) '' B)
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := hne
  refine ⟨a, ha, b, hb, ?_⟩
  rw [← hab]; simp

/-- `x.tech.compare-sizes-to-force-equality.12.solution` -/
theorem large_subsets :
    (∀ (G : Type*) [Group G] [Finite G] (A B : Set G), Nat.card G < A.ncard + B.ncard →
      ∀ g : G, ∃ a ∈ A, ∃ b ∈ B, g = a * b) ∧
    (∀ (G : Type*) [Group G] [Finite G] (S : Set G), Nat.card G < 2 * S.ncard →
      ∀ g : G, ∃ a ∈ S, ∃ b ∈ S, g = a * b) ∧
    (({0} : Set (ZMod 2)).ncard + ({0} : Set (ZMod 2)).ncard = Nat.card (ZMod 2) ∧
      {x : ZMod 2 | ∃ a ∈ ({0} : Set (ZMod 2)), ∃ b ∈ ({0} : Set (ZMod 2)), x = a + b} = {0}) := by
  refine ⟨fun G _ _ A B h g => two_large A B h g,
    fun G _ _ S h g => two_large S S (by omega) g, ?_, ?_⟩
  · simp
  · ext x
    simp

/-! ### 14. An injective endomorphism of a torsion group -/

abbrev Seq : Type := Multiplicative (ℕ →₀ ZMod 2)

noncomputable def shift : Seq →* Seq :=
  AddMonoidHom.toMultiplicative (Finsupp.mapDomain.addMonoidHom Nat.succ)

lemma shift_injective : Function.Injective shift := by
  intro x y h
  have h' := congrArg Multiplicative.toAdd h
  exact Multiplicative.toAdd.injective (Finsupp.mapDomain_injective Nat.succ_injective h')

lemma shift_zero (x : Seq) : Multiplicative.toAdd (shift x) 0 = 0 := by
  change (Finsupp.mapDomain Nat.succ (Multiplicative.toAdd x)) 0 = 0
  exact Finsupp.mapDomain_notin_range _ _ (by simp)

lemma seq_sq (x : Seq) : x ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one]
  ext i
  rw [Finsupp.smul_apply, Finsupp.zero_apply, two_nsmul]
  exact CharTwo.add_self_eq_zero _

/-- `x.tech.compare-sizes-to-force-equality.14.solution` -/
theorem torsion_injective_endo :
    (∀ x : Seq, x ^ 2 = 1 ∧ IsOfFinOrder x) ∧ Function.Injective shift ∧
    (∀ x : Seq, shift x ≠ Multiplicative.ofAdd (Finsupp.single 0 1)) ∧
    (∃ g : Seq, ¬ ∀ h ∈ Subgroup.zpowers g, shift h ∈ Subgroup.zpowers g) ∧
    (¬ ∀ (G : Type) [Group G], (∀ g : G, IsOfFinOrder g) → ∀ φ : G →* G,
      Function.Injective φ → Function.Surjective φ) ∧
    (∀ (G : Type*) [Group G] (g : G), IsOfFinOrder g → ∀ φ : G →* G, Function.Injective φ →
      (Subgroup.zpowers g : Set G).Finite ∧ Set.InjOn φ (Subgroup.zpowers g) ∧
      (∀ k : ℤ, φ (g ^ k) = φ g ^ k ∧ φ (g ^ k) ∈ Subgroup.zpowers (φ g)) ∧
      (Set.MapsTo φ (Subgroup.zpowers g) (Subgroup.zpowers g) →
        ∃ x ∈ Subgroup.zpowers g, φ x = g)) ∧
    (∀ (G : Type*) [Group G] [Finite G] (φ : G →* G), Function.Injective φ →
      Function.Surjective φ) := by
  have htor : ∀ x : Seq, IsOfFinOrder x := fun x =>
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, seq_sq x⟩
  have hns : ∀ x : Seq, shift x ≠ Multiplicative.ofAdd (Finsupp.single 0 1) := by
    intro x h
    have := congrArg (fun y : Seq => (Multiplicative.toAdd y : ℕ →₀ ZMod 2) 0) h
    simp only [shift_zero, toAdd_ofAdd, Finsupp.single_eq_same] at this
    exact zero_ne_one this
  refine ⟨fun x => ⟨seq_sq x, htor x⟩, shift_injective, hns, ?_, ?_, ?_, ?_⟩
  · refine ⟨Multiplicative.ofAdd (Finsupp.single 0 1), fun h => ?_⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (h _ (Subgroup.mem_zpowers _))
    have h0 := congrArg (fun y : Seq => (Multiplicative.toAdd y : ℕ →₀ ZMod 2) 1) hk
    have h1 : Multiplicative.toAdd (shift (Multiplicative.ofAdd (Finsupp.single 0 1))) 1 = 1 := by
      change (Finsupp.mapDomain Nat.succ (Finsupp.single 0 (1 : ZMod 2))) 1 = 1
      rw [Finsupp.mapDomain_single, Finsupp.single_eq_same]
    simp only [toAdd_zpow, toAdd_ofAdd, h1, Finsupp.smul_apply,
      Finsupp.single_eq_of_ne (one_ne_zero : (1 : ℕ) ≠ 0), smul_zero] at h0
    exact zero_ne_one h0
  · intro h
    obtain ⟨x, hx⟩ := h Seq htor shift shift_injective (Multiplicative.ofAdd (Finsupp.single 0 1))
    exact hns x hx
  · intro G _ g hg φ hφ
    have hfin : (Subgroup.zpowers g : Set G).Finite := hg.finite_zpowers
    refine ⟨hfin, hφ.injOn, fun k => ⟨map_zpow φ g k, ?_⟩, fun hm => ?_⟩
    · rw [map_zpow]; exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) k
    · have hb := (hfin.injOn_iff_bijOn_of_mapsTo hm).mp hφ.injOn
      exact hb.surjOn (Subgroup.mem_zpowers g)
  · intro G _ _ φ hφ
    exact Finite.injective_iff_surjective.mp hφ

/-! ### 15. A fixed-point-free automorphism of finite order -/

/-- `x.tech.compare-sizes-to-force-equality.15.solution` -/
theorem fixed_point_free :
    (∀ (G : Type*) [Group G] [Finite G] (α : MulAut G), (∀ g, α g = g → g = 1) →
      (∀ g : G, ∃ a : G, g = a⁻¹ * α a) ∧
      (∀ n : ℕ, 1 ≤ n → α ^ n = 1 →
        ∀ g : G, ((List.range n).map fun i => (α ^ i) g).prod = 1) ∧
      (α ^ 2 = 1 → ∀ g : G, α g = g⁻¹)) ∧
    (∃ α : MulAut (Multiplicative (ZMod 7)),
      (∀ x, α x = x ^ 2) ∧ (∀ g, α g = g → g = 1) ∧ α ^ 3 = 1 ∧
      ∀ x : ZMod 7, x + 2 * x + 4 * x = 7 * x ∧ 7 * x = 0) := by
  constructor
  · intro G _ _ α hfix
    have hinj : Function.Injective fun a : G => a⁻¹ * α a := by
      intro a b h
      have h' : b * a⁻¹ = α b * (α a)⁻¹ := by
        have := congrArg (fun z => b * z * (α a)⁻¹) h
        simpa [mul_assoc] using this
      have h1 := hfix (b * a⁻¹) (by rw [map_mul, map_inv]; exact h'.symm)
      exact (mul_inv_eq_one.mp h1).symm
    have hsurj := Finite.injective_iff_surjective.mp hinj
    have hform : ∀ g : G, ∃ a : G, g = a⁻¹ * α a := fun g => by
      obtain ⟨a, ha⟩ := hsurj g
      exact ⟨a, ha.symm⟩
    have hprod : ∀ n : ℕ, 1 ≤ n → α ^ n = 1 →
        ∀ g : G, ((List.range n).map fun i => (α ^ i) g).prod = 1 := by
      intro n _ hα g
      obtain ⟨a, rfl⟩ := hform g
      have tel : ∀ m : ℕ, ((List.range m).map fun i => (α ^ i) (a⁻¹ * α a)).prod
          = a⁻¹ * (α ^ m) a := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.map_append, List.prod_append, ih]
          have h1 : (α ^ m) (α a) = (α ^ (m + 1)) a := by rw [pow_succ]; rfl
          simp [h1, mul_assoc]
      rw [tel, hα]
      simp
    refine ⟨hform, hprod, fun h2 g => ?_⟩
    have := hprod 2 (by norm_num) h2 g
    simp [List.range_succ] at this
    exact eq_inv_of_mul_eq_one_right this
  · have h8 : ∀ x : ZMod 7, 4 * (2 * x) = x := by decide
    have h8' : ∀ x : ZMod 7, 2 * (4 * x) = x := by decide
    let e : ZMod 7 ≃+ ZMod 7 :=
      { toFun := fun x => 2 * x
        invFun := fun x => 4 * x
        left_inv := h8
        right_inv := h8'
        map_add' := fun x y => mul_add 2 x y }
    refine ⟨AddEquiv.toMultiplicative e, ?_, ?_, ?_, ?_⟩
    · intro x
      apply Multiplicative.toAdd.injective
      show 2 * Multiplicative.toAdd x = Multiplicative.toAdd (x ^ 2)
      rw [toAdd_pow, two_nsmul, two_mul]
    · intro g hg
      have h : ∀ x : ZMod 7, 2 * x = x → x = 0 := by decide
      apply Multiplicative.toAdd.injective
      exact h _ (congrArg Multiplicative.toAdd hg)
    · apply MulEquiv.ext
      intro x
      have h : ∀ x : ZMod 7, 2 * (2 * (2 * x)) = x := by decide
      apply Multiplicative.toAdd.injective
      exact h (Multiplicative.toAdd x)
    · decide

/-! ### 16. Cyclic subgroup and centraliser in the symmetric group -/

lemma lcm_eq_prod_iff (s : Multiset ℕ) (h : ∀ a ∈ s, 0 < a) :
    s.lcm = s.prod ↔ s.Pairwise Nat.Coprime := by
  haveI : Std.Symm Nat.Coprime := ⟨fun _ _ h => Nat.Coprime.symm h⟩
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.lcm_zero, Multiset.prod_zero, true_iff]
    exact ⟨[], rfl, List.Pairwise.nil⟩
  | cons a s ih =>
    have ha : 0 < a := h a (Multiset.mem_cons_self _ _)
    have hs : ∀ b ∈ s, 0 < b := fun b hb => h b (Multiset.mem_cons_of_mem hb)
    have hprod : 0 < s.prod := Nat.pos_of_ne_zero
      (Multiset.prod_ne_zero fun h0 => (hs 0 h0).ne' rfl)
    have hdvd : s.lcm ∣ s.prod := Multiset.lcm_dvd.mpr fun b hb => Multiset.dvd_prod hb
    have hL : 0 < s.lcm := Nat.pos_of_dvd_of_pos hdvd hprod
    have hpw : (a ::ₘ s).Pairwise Nat.Coprime ↔
        (∀ b ∈ s, Nat.Coprime a b) ∧ s.Pairwise Nat.Coprime := by
      induction s using Quot.inductionOn with
      | h l =>
        change Multiset.Pairwise Nat.Coprime ((a :: l : List ℕ) : Multiset ℕ) ↔
          (∀ b ∈ l, Nat.Coprime a b) ∧ Multiset.Pairwise Nat.Coprime (l : Multiset ℕ)
        rw [Multiset.pairwise_coe_iff_pairwise, Multiset.pairwise_coe_iff_pairwise,
          List.pairwise_cons]
    rw [hpw, Multiset.lcm_cons, Multiset.prod_cons, ← Nat.coprime_multiset_prod_right_iff]
    have ih' : s.lcm = s.prod ↔ s.Pairwise Nat.Coprime := ih hs
    rw [← ih']
    change Nat.lcm a s.lcm = a * s.prod ↔ _
    constructor
    · intro he
      have h1 : Nat.lcm a s.lcm ≤ a * s.lcm :=
        Nat.le_of_dvd (Nat.mul_pos ha hL) (Nat.lcm_dvd_mul _ _)
      have h2 : s.lcm ≤ s.prod := Nat.le_of_dvd hprod hdvd
      have h3 : s.lcm = s.prod :=
        le_antisymm h2 (Nat.le_of_mul_le_mul_left (he ▸ h1) ha)
      refine ⟨?_, h3⟩
      rw [← h3] at he ⊢
      have := Nat.gcd_mul_lcm a s.lcm
      rw [he] at this
      exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos ha hL) (by rw [this, one_mul])
    · rintro ⟨hc, he⟩
      rw [← he] at hc ⊢
      exact hc.lcm_eq_mul

section Perms
open Equiv Equiv.Perm Subgroup
open scoped Nat

lemma zpowers_le_cent {n : ℕ} (σ : Perm (Fin n)) : zpowers σ ≤ centralizer {σ} := by
  rw [zpowers_le, mem_centralizer_iff]
  rintro h rfl
  rfl

lemma card_cent {n : ℕ} (σ : Perm (Fin n)) : Nat.card (centralizer {σ}) =
    (n - σ.cycleType.sum)! * σ.cycleType.prod *
      (∏ k ∈ σ.cycleType.toFinset, (σ.cycleType.count k)!) := by
  rw [Equiv.Perm.nat_card_centralizer, Fintype.card_fin]

lemma rule {n : ℕ} (σ : Perm (Fin n)) : centralizer {σ} = zpowers σ ↔
    n - σ.cycleType.sum ≤ 1 ∧ σ.cycleType.Pairwise Nat.Coprime := by
  have h2 : ∀ a ∈ σ.cycleType, 2 ≤ a := fun a ha => two_le_of_mem_cycleType ha
  have hpos : ∀ a ∈ σ.cycleType, 0 < a := fun a ha => by have := h2 a ha; omega
  have hiff : centralizer {σ} = zpowers σ ↔ Nat.card (centralizer {σ}) = orderOf σ := by
    constructor
    · intro h; rw [h, Nat.card_zpowers]
    · intro h
      symm
      apply eq_of_le_of_card_ge (zpowers_le_cent σ)
      rw [h, Nat.card_zpowers]
  rw [hiff, card_cent, ← lcm_cycleType]
  set s := σ.cycleType with hs
  set f := n - s.sum with hf
  have hP : 0 < s.prod := Nat.pos_of_ne_zero
    (Multiset.prod_ne_zero fun h0 => (hpos 0 h0).ne' rfl)
  have hdvd : s.lcm ∣ s.prod := Multiset.lcm_dvd.mpr fun b hb => Multiset.dvd_prod hb
  have hLP : s.lcm ≤ s.prod := Nat.le_of_dvd hP hdvd
  have hF : 0 < f ! := Nat.factorial_pos _
  have hQ : 0 < ∏ k ∈ s.toFinset, (s.count k)! :=
    Finset.prod_pos fun _ _ => Nat.factorial_pos _
  have hf1 : f ! = 1 ↔ f ≤ 1 := Nat.factorial_eq_one
  have hQ1 : (∏ k ∈ s.toFinset, (s.count k)!) = 1 ↔ s.Nodup := by
    rw [Finset.prod_eq_one_iff, Multiset.nodup_iff_count_le_one]
    constructor
    · intro h a
      by_cases ha : a ∈ s
      · exact Nat.factorial_eq_one.mp (h a (Multiset.mem_toFinset.mpr ha))
      · rw [Multiset.count_eq_zero_of_notMem ha]; omega
    · intro h a _
      exact Nat.factorial_eq_one.mpr (h a)
  have hnd : s.Pairwise Nat.Coprime → s.Nodup := by
    rintro ⟨l, hl, hp⟩
    have h2l : ∀ a ∈ l, 2 ≤ a := fun a ha => h2 a (by rw [hl]; exact Multiset.mem_coe.mpr ha)
    rw [hl, Multiset.coe_nodup]
    refine hp.imp_of_mem fun {a b} ha _ hab h => ?_
    subst h
    have := h2l a ha
    rw [Nat.coprime_self] at hab
    omega
  rw [← lcm_eq_prod_iff s hpos]
  constructor
  · intro h
    have h1 : s.prod ≤ f ! * s.prod := Nat.le_mul_of_pos_left _ hF
    have h3 : f ! * s.prod ≤ f ! * s.prod * ∏ k ∈ s.toFinset, (s.count k)! :=
      Nat.le_mul_of_pos_right _ hQ
    have e1 : s.lcm = s.prod := by omega
    have e2 : f ! * s.prod = 1 * s.prod := by omega
    exact ⟨hf1.mp (Nat.eq_of_mul_eq_mul_right hP e2), e1⟩
  · rintro ⟨h1, h3⟩
    have hp : s.Pairwise Nat.Coprime := (lcm_eq_prod_iff s hpos).mp h3
    rw [hf1.mpr h1, hQ1.mpr (hnd hp), h3, one_mul, mul_one]

lemma small_types (s : Multiset ℕ) (h2 : ∀ a ∈ s, 2 ≤ a) (h5 : s.sum ≤ 5) :
    s = 0 ∨ s = {2} ∨ s = {3} ∨ s = {4} ∨ s = {5} ∨ s = {2, 2} ∨ s = {3, 2} := by
  obtain ⟨l, rfl⟩ : ∃ l : List ℕ, s = l := ⟨s.toList, (Multiset.coe_toList s).symm⟩
  rw [Multiset.sum_coe] at h5
  match l, h2, h5 with
  | [], _, _ => exact Or.inl rfl
  | [a], h2, h5 =>
    have ha : 2 ≤ a := h2 a (by simp)
    have : a ≤ 5 := by simpa using h5
    interval_cases a <;> decide
  | [a, b], h2, h5 =>
    have ha : 2 ≤ a := h2 a (by simp)
    have hb : 2 ≤ b := h2 b (by simp)
    have : a + b ≤ 5 := by simpa using h5
    have : a ≤ 3 := by omega
    have : b ≤ 3 := by omega
    interval_cases a <;> interval_cases b <;> first | omega | decide
  | a :: b :: c :: t, h2, h5 =>
    have ha : 2 ≤ a := h2 a (by simp)
    have hb : 2 ≤ b := h2 b (by simp)
    have hc : 2 ≤ c := h2 c (by simp)
    simp only [List.sum_cons] at h5
    omega

lemma table_row {n : ℕ} (σ : Perm (Fin n)) (t : Multiset ℕ) (h : σ.cycleType = t) :
    Nat.card (centralizer {σ}) = (n - t.sum)! * t.prod * (∏ k ∈ t.toFinset, (t.count k)!) ∧
      orderOf σ = t.lcm := by
  subst h
  exact ⟨card_cent σ, (lcm_cycleType σ).symm⟩

lemma exists_type (n : ℕ) (t : Multiset ℕ) (h1 : t.sum ≤ n) (h2 : ∀ a ∈ t, 2 ≤ a) :
    ∃ σ : Perm (Fin n), σ.cycleType = t :=
  (exists_with_cycleType_iff (α := Fin n)).mpr ⟨by simpa using h1, h2⟩

/-- `x.tech.compare-sizes-to-force-equality.16.solution` -/
theorem cyclic_vs_centraliser :
    (∀ (n : ℕ) (σ : Perm (Fin n)),
      zpowers σ ≤ centralizer {σ} ∧
      (∀ τ : Perm (Fin n), IsConj σ τ ↔ σ.cycleType = τ.cycleType) ∧
      Nat.card {τ : Perm (Fin n) | IsConj σ τ} * Nat.card (centralizer {σ}) = n ! ∧
      Nat.card (centralizer {σ}) = (n - σ.cycleType.sum)! * σ.cycleType.prod *
        (∏ k ∈ σ.cycleType.toFinset, (σ.cycleType.count k)!) ∧
      Nat.card (zpowers σ) = orderOf σ ∧ orderOf σ = σ.cycleType.lcm ∧
      (centralizer {σ} = zpowers σ ↔
        n - σ.cycleType.sum ≤ 1 ∧ σ.cycleType.Pairwise Nat.Coprime)) ∧
    ((∀ σ : Perm (Fin 4),
        (σ.cycleType = 0 ∨ σ.cycleType = {2} ∨ σ.cycleType = {2, 2} ∨ σ.cycleType = {3} ∨
          σ.cycleType = {4}) ∧
        (centralizer {σ} = zpowers σ ↔ σ.cycleType = {3} ∨ σ.cycleType = {4}) ∧
        (σ.cycleType = 0 → Nat.card (centralizer {σ}) = 24 ∧ orderOf σ = 1) ∧
        (σ.cycleType = {2} → Nat.card (centralizer {σ}) = 4 ∧ orderOf σ = 2) ∧
        (σ.cycleType = {2, 2} → Nat.card (centralizer {σ}) = 8 ∧ orderOf σ = 2) ∧
        (σ.cycleType = {3} → Nat.card (centralizer {σ}) = 3 ∧ orderOf σ = 3) ∧
        (σ.cycleType = {4} → Nat.card (centralizer {σ}) = 4 ∧ orderOf σ = 4)) ∧
      ∀ t ∈ ([0, {2}, {2, 2}, {3}, {4}] : List (Multiset ℕ)),
        ∃ σ : Perm (Fin 4), σ.cycleType = t) ∧
    ((∀ σ : Perm (Fin 5),
        (σ.cycleType = 0 ∨ σ.cycleType = {2} ∨ σ.cycleType = {2, 2} ∨ σ.cycleType = {3} ∨
          σ.cycleType = {3, 2} ∨ σ.cycleType = {4} ∨ σ.cycleType = {5}) ∧
        (centralizer {σ} = zpowers σ ↔
          σ.cycleType = {3, 2} ∨ σ.cycleType = {4} ∨ σ.cycleType = {5}) ∧
        (σ.cycleType = 0 → Nat.card (centralizer {σ}) = 120 ∧ orderOf σ = 1) ∧
        (σ.cycleType = {2} → Nat.card (centralizer {σ}) = 12 ∧ orderOf σ = 2) ∧
        (σ.cycleType = {2, 2} → Nat.card (centralizer {σ}) = 8 ∧ orderOf σ = 2) ∧
        (σ.cycleType = {3} → Nat.card (centralizer {σ}) = 6 ∧ orderOf σ = 3) ∧
        (σ.cycleType = {3, 2} → Nat.card (centralizer {σ}) = 6 ∧ orderOf σ = 6) ∧
        (σ.cycleType = {4} → Nat.card (centralizer {σ}) = 4 ∧ orderOf σ = 4) ∧
        (σ.cycleType = {5} → Nat.card (centralizer {σ}) = 5 ∧ orderOf σ = 5)) ∧
      ∀ t ∈ ([0, {2}, {2, 2}, {3}, {3, 2}, {4}, {5}] : List (Multiset ℕ)),
        ∃ σ : Perm (Fin 5), σ.cycleType = t) ∧
    ((∃ σ : Perm (Fin 6), σ.cycleType = {3, 2}) ∧ (∃ σ : Perm (Fin 6), σ.cycleType = {3, 3}) ∧
      (∀ σ : Perm (Fin 6), σ.cycleType = {3, 2} →
        centralizer {σ} = zpowers σ ∧ Nat.card (zpowers σ) = 6) ∧
      (∀ σ : Perm (Fin 6), σ.cycleType = {3, 3} →
        centralizer {σ} ≠ zpowers σ ∧ Nat.card (centralizer {σ}) = 18 ∧ orderOf σ = 3)) := by
  have hrow : ∀ (n : ℕ) (σ : Perm (Fin n)) (t : Multiset ℕ) (c o : ℕ),
      (n - t.sum)! * t.prod * (∏ k ∈ t.toFinset, (t.count k)!) = c → t.lcm = o →
      σ.cycleType = t → Nat.card (centralizer {σ}) = c ∧ orderOf σ = o := by
    intro n σ t c o hc ho h
    obtain ⟨h1, h2⟩ := table_row σ t h
    exact ⟨h1.trans hc, h2.trans ho⟩
  have heq : ∀ (n : ℕ) (σ : Perm (Fin n)) (c o : ℕ),
      Nat.card (centralizer {σ}) = c ∧ orderOf σ = o →
      (centralizer {σ} = zpowers σ ↔ c = o) := by
    rintro n σ c o ⟨hc, ho⟩
    constructor
    · intro h
      rw [← hc, ← ho, h, Nat.card_zpowers]
    · intro h
      symm
      apply eq_of_le_of_card_ge (zpowers_le_cent σ)
      rw [hc, h, ← ho, Nat.card_zpowers]
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro n σ
    refine ⟨zpowers_le_cent σ, fun τ => isConj_iff_cycleType_eq, ?_, card_cent σ,
      Nat.card_zpowers σ, (lcm_cycleType σ).symm, rule σ⟩
    rw [card_cent]
    simpa using card_isConj_mul_eq σ
  · intro σ
    have T0 := hrow 4 σ 0 24 1 (by decide) (by decide)
    have T2 := hrow 4 σ {2} 4 2 (by decide) (by decide)
    have T22 := hrow 4 σ {2, 2} 8 2 (by decide) (by decide)
    have T3 := hrow 4 σ {3} 3 3 (by decide) (by decide)
    have T4 := hrow 4 σ {4} 4 4 (by decide) (by decide)
    have hs : σ.cycleType.sum ≤ 4 := by
      rw [sum_cycleType]; simpa using Finset.card_le_univ σ.supportFinset
    have hc : σ.cycleType = 0 ∨ σ.cycleType = {2} ∨ σ.cycleType = {2, 2} ∨ σ.cycleType = {3} ∨
        σ.cycleType = {4} := by
      rcases small_types σ.cycleType (fun a ha => two_le_of_mem_cycleType ha) (by omega) with
        h | h | h | h | h | h | h
      all_goals first
        | (rw [h] at hs; exact absurd hs (by decide))
        | simp [h]
    refine ⟨hc, ?_, T0, T2, T22, T3, T4⟩
    rcases hc with h | h | h | h | h
    · rw [heq 4 σ _ _ (T0 h), h]; decide
    · rw [heq 4 σ _ _ (T2 h), h]; decide
    · rw [heq 4 σ _ _ (T22 h), h]; decide
    · rw [heq 4 σ _ _ (T3 h), h]; decide
    · rw [heq 4 σ _ _ (T4 h), h]; decide
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;>
      exact exists_type 4 _ (by decide) (by decide)
  · intro σ
    have T0 := hrow 5 σ 0 120 1 (by decide) (by decide)
    have T2 := hrow 5 σ {2} 12 2 (by decide) (by decide)
    have T22 := hrow 5 σ {2, 2} 8 2 (by decide) (by decide)
    have T3 := hrow 5 σ {3} 6 3 (by decide) (by decide)
    have T32 := hrow 5 σ {3, 2} 6 6 (by decide) (by decide)
    have T4 := hrow 5 σ {4} 4 4 (by decide) (by decide)
    have T5 := hrow 5 σ {5} 5 5 (by decide) (by decide)
    have hs : σ.cycleType.sum ≤ 5 := by
      rw [sum_cycleType]; simpa using Finset.card_le_univ σ.supportFinset
    have hc : σ.cycleType = 0 ∨ σ.cycleType = {2} ∨ σ.cycleType = {2, 2} ∨ σ.cycleType = {3} ∨
        σ.cycleType = {3, 2} ∨ σ.cycleType = {4} ∨ σ.cycleType = {5} := by
      rcases small_types σ.cycleType (fun a ha => two_le_of_mem_cycleType ha) hs with
        h | h | h | h | h | h | h <;> simp [h]
    refine ⟨hc, ?_, T0, T2, T22, T3, T32, T4, T5⟩
    rcases hc with h | h | h | h | h | h | h
    · rw [heq 5 σ _ _ (T0 h), h]; decide
    · rw [heq 5 σ _ _ (T2 h), h]; decide
    · rw [heq 5 σ _ _ (T22 h), h]; decide
    · rw [heq 5 σ _ _ (T3 h), h]; decide
    · rw [heq 5 σ _ _ (T32 h), h]; decide
    · rw [heq 5 σ _ _ (T4 h), h]; decide
    · rw [heq 5 σ _ _ (T5 h), h]; decide
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact exists_type 5 _ (by decide) (by decide)
  · refine ⟨exists_type 6 _ (by decide) (by decide), exists_type 6 _ (by decide) (by decide),
      fun σ h => ?_, fun σ h => ?_⟩
    · have T := hrow 6 σ {3, 2} 6 6 (by decide) (by decide) h
      exact ⟨(heq 6 σ _ _ T).mpr rfl, by rw [Nat.card_zpowers, T.2]⟩
    · have T := hrow 6 σ {3, 3} 18 3 (by decide) (by decide) h
      refine ⟨fun hc => ?_, T⟩
      exact absurd ((heq 6 σ _ _ T).mp hc) (by decide)

end Perms

/-! ### Central commutators: the Heisenberg group over `ZMod 7` -/

def mat (a b z : ZMod 7) : Matrix (Fin 3) (Fin 3) (ZMod 7) := !![1, a, z; 0, 1, b; 0, 0, 1]

lemma mat_mul (a b z a' b' z' : ZMod 7) :
    mat a b z * mat a' b' z' = mat (a + a') (b + b') (z + z' + a * b') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma mat_zero : mat 0 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat]

def u (a b z : ZMod 7) : (Matrix (Fin 3) (Fin 3) (ZMod 7))ˣ where
  val := mat a b z
  inv := mat (-a) (-b) (a * b - z)
  val_inv := by rw [mat_mul, ← mat_zero]; congr 1 <;> ring
  inv_val := by rw [mat_mul, ← mat_zero]; congr 1 <;> ring

lemma u_mul (a b z a' b' z' : ZMod 7) :
    u a b z * u a' b' z' = u (a + a') (b + b') (z + z' + a * b') :=
  Units.ext (mat_mul _ _ _ _ _ _)

lemma u_zero : u 0 0 0 = 1 := Units.ext mat_zero

lemma u_inv (a b z : ZMod 7) : (u a b z)⁻¹ = u (-a) (-b) (a * b - z) := Units.ext rfl

lemma u_comm (a b z a' b' z' : ZMod 7) :
    ⁅u a b z, u a' b' z'⁆ = u 0 0 (a * b' - a' * b) := by
  rw [commutatorElement_def, u_inv, u_inv, u_mul, u_mul, u_mul]
  congr 1 <;> ring

lemma u_central (c : ZMod 7) (a b z : ZMod 7) : u 0 0 c * u a b z = u a b z * u 0 0 c := by
  rw [u_mul, u_mul]
  congr 1 <;> ring

lemma u_pow (a b z : ZMod 7) (n : ℕ) :
    u a b z ^ n = u (n * a) (n * b) (n * z + a * b * (n.choose 2 : ℕ)) := by
  induction n with
  | zero => simp [u_zero]
  | succ n ih =>
    rw [pow_succ, ih, u_mul, Nat.choose_succ_succ' n 1, Nat.choose_one_right]
    push_cast
    congr 1 <;> ring

/-- `x.tech.compute-with-central-commutators.01.solution` -/
theorem heisenberg_seven :
    (∀ a b z a' b' z' : ZMod 7,
      (u a b z : Matrix (Fin 3) (Fin 3) (ZMod 7)) = !![1, a, z; 0, 1, b; 0, 0, 1] ∧
      u a b z * u a' b' z' = u (a + a') (b + b') (z + z' + a * b') ∧
      ⁅u a b z, u a' b' z'⁆ = u 0 0 (a * b' - a' * b) ∧
      (∀ a'' b'' z'' : ZMod 7,
        ⁅u a b z, u a' b' z'⁆ * u a'' b'' z'' = u a'' b'' z'' * ⁅u a b z, u a' b' z'⁆) ∧
      (∀ n : ℕ, u a b z ^ n = u (n * a) (n * b) (n * z + a * b * (n * (n - 1) / 2 : ℕ))) ∧
      u a b z ^ 7 = 1) ∧
    ⁅u 2 3 5, u 1 4 0⁆ = u 0 0 5 ∧
    (∀ m n : ℕ, ⁅u 2 3 5 ^ m, u 1 4 0 ^ n⁆ = ⁅u 2 3 5, u 1 4 0⁆ ^ (m * n)) ∧
    ⁅u 2 3 5 ^ 3, u 1 4 0 ^ 5⁆ = u 0 0 5 ∧
    u 2 3 5 ^ 4 = u 1 5 0 ∧
    (u 2 3 5 * u 1 4 0) ^ 7 = 1 := by
  have pow7 : ∀ a b z : ZMod 7, u a b z ^ 7 = 1 := by
    intro a b z
    rw [u_pow, ← u_zero]
    have h7 : ((7 : ℕ) : ZMod 7) = 0 := by decide
    have h21 : (((7 : ℕ).choose 2 : ℕ) : ZMod 7) = 0 := by decide
    rw [h7, h21]
    congr 1 <;> ring
  have h5 : ⁅u 2 3 5, u 1 4 0⁆ = u 0 0 5 := by
    rw [u_comm]; congr 1
  have hpow : ∀ m n : ℕ, ⁅u 2 3 5 ^ m, u 1 4 0 ^ n⁆ = ⁅u 2 3 5, u 1 4 0⁆ ^ (m * n) := by
    intro m n
    rw [u_pow, u_pow, u_comm, u_comm, u_pow]
    push_cast
    congr 1 <;> ring
  refine ⟨?_, h5, hpow, ?_, ?_, ?_⟩
  · intro a b z a' b' z'
    refine ⟨rfl, u_mul _ _ _ _ _ _, u_comm _ _ _ _ _ _, ?_, fun n => ?_, pow7 a b z⟩
    · intro a'' b'' z''; rw [u_comm]; exact u_central _ _ _ _
    · rw [u_pow, Nat.choose_two_right]
  · rw [hpow, h5, u_pow]
    congr 1 <;> decide
  · rw [u_pow]
    congr 1 <;> decide
  · rw [u_mul]; exact pow7 _ _ _

end Arche.Lessons.Sol.L8.B59
