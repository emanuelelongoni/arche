import Mathlib

/-! Certificate of `x.grp.products.crt.02.solution`. Written in River Pilot, set up with DeepSeek V4.1 Flash (the run does not record its model); read against the text by two Opus 5.6 sessions. -/

namespace Arche.Lessons.EasyPieces.CyclicProductsCrt

/-- `(1, 1)` has order `lcm m n` in `ZMod m × ZMod n`. -/
lemma addOrderOf_one_one (m n : ℕ) :
    addOrderOf ((1, 1) : ZMod m × ZMod n) = Nat.lcm m n := by
  rw [Prod.addOrderOf_mk, ZMod.addOrderOf_one, ZMod.addOrderOf_one]

/-- `(1, 1, 1)` has order `lcm m (lcm n k)` in `ZMod m × ZMod n × ZMod k`. -/
lemma addOrderOf_one_one_one (m n k : ℕ) :
    addOrderOf ((1, 1, 1) : ZMod m × ZMod n × ZMod k) = Nat.lcm m (Nat.lcm n k) := by
  rw [Prod.addOrderOf_mk, addOrderOf_one_one, ZMod.addOrderOf_one]

/-- Every element of `ZMod m × ZMod n` has order dividing `lcm m n`. -/
lemma addOrderOf_dvd_lcm (m n : ℕ) (x : ZMod m × ZMod n) :
    addOrderOf x ∣ Nat.lcm m n := by
  rw [Prod.addOrderOf]
  apply Nat.lcm_dvd
  · exact ((addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by simp)).trans (Nat.dvd_lcm_left m n))
  · exact ((addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by simp)).trans (Nat.dvd_lcm_right m n))

/-- Every element of `ZMod m × ZMod n × ZMod k` has order dividing
`lcm m (lcm n k)`. -/
lemma addOrderOf_dvd_lcm_lcm (m n k : ℕ) (x : ZMod m × ZMod n × ZMod k) :
    addOrderOf x ∣ Nat.lcm m (Nat.lcm n k) := by
  rw [Prod.addOrderOf]
  apply Nat.lcm_dvd
  · exact ((addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by simp)).trans (Nat.dvd_lcm_left m _))
  · exact (addOrderOf_dvd_lcm n k x.2).trans (Nat.dvd_lcm_right _ _)

/-- In a finite group, an element of order equal to the group order generates. -/
lemma zmultiples_eq_top_of_addOrderOf_eq_card {G : Type*} [AddGroup G] [Finite G]
    (g : G) (h : addOrderOf g = Nat.card G) :
    AddSubgroup.zmultiples g = ⊤ := by
  rw [← AddSubgroup.card_eq_iff_eq_top, Nat.card_zmultiples, h]

/-- A generator is characterised by its integer multiples covering the group. -/
lemma mem_zmultiples_of_eq_top {G : Type*} [AddGroup G] (g : G)
    (h : AddSubgroup.zmultiples g = ⊤) :
    ∀ x : G, ∃ k : ℤ, k • g = x := by
  intro x
  have hx : x ∈ AddSubgroup.zmultiples g := by
    rw [h]
    exact AddSubgroup.mem_top x
  exact AddSubgroup.mem_zmultiples_iff.mp hx

/-- Coprime positive factor orders make the product cyclic, and the all-ones
element generates and has order the product. -/
lemma zmod_prod_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : Nat.Coprime m n) :
    IsAddCyclic (ZMod m × ZMod n) ∧
      addOrderOf ((1, 1) : ZMod m × ZMod n) = m * n ∧
      AddSubgroup.zmultiples ((1, 1) : ZMod m × ZMod n) = ⊤ := by
  haveI : NeZero m := ⟨hm.ne'⟩
  haveI : NeZero n := ⟨hn.ne'⟩
  have horder : addOrderOf ((1, 1) : ZMod m × ZMod n) = m * n := by
    rw [addOrderOf_one_one, h.lcm_eq_mul]
  have hcyc : IsAddCyclic (ZMod m × ZMod n) := by
    rw [AddGroup.isAddCyclic_prod_iff]
    refine ⟨inferInstance, inferInstance, ?_⟩
    rw [Nat.card_zmod, Nat.card_zmod]
    exact h
  have hgen : AddSubgroup.zmultiples ((1, 1) : ZMod m × ZMod n) = ⊤ := by
    apply zmultiples_eq_top_of_addOrderOf_eq_card
    rw [horder, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  exact ⟨hcyc, horder, hgen⟩

/-- Pairwise coprime positive factor orders make a triple product cyclic, and
the all-ones element generates and has order the product. -/
lemma zmod_prod3_coprime {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k)
    (hmn : Nat.Coprime m n) (hmk : Nat.Coprime m k) (hnk : Nat.Coprime n k) :
    IsAddCyclic (ZMod m × ZMod n × ZMod k) ∧
      addOrderOf ((1, 1, 1) : ZMod m × ZMod n × ZMod k) = m * n * k ∧
      AddSubgroup.zmultiples ((1, 1, 1) : ZMod m × ZMod n × ZMod k) = ⊤ := by
  haveI : NeZero m := ⟨hm.ne'⟩
  haveI : NeZero n := ⟨hn.ne'⟩
  haveI : NeZero k := ⟨hk.ne'⟩
  have horder : addOrderOf ((1, 1, 1) : ZMod m × ZMod n × ZMod k) = m * n * k := by
    rw [addOrderOf_one_one_one, hnk.lcm_eq_mul, (hmn.mul_right hmk).lcm_eq_mul,
      Nat.mul_assoc]
  have hcyc : IsAddCyclic (ZMod m × ZMod n × ZMod k) := by
    rw [AddGroup.isAddCyclic_prod_iff]
    refine ⟨inferInstance, (zmod_prod_coprime hn hk hnk).1, ?_⟩
    rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod, Nat.card_zmod]
    exact hmn.mul_right hmk
  have hgen : AddSubgroup.zmultiples ((1, 1, 1) : ZMod m × ZMod n × ZMod k) = ⊤ := by
    apply zmultiples_eq_top_of_addOrderOf_eq_card
    rw [horder, Nat.card_prod, Nat.card_prod, Nat.card_zmod, Nat.card_zmod,
      Nat.card_zmod, Nat.mul_assoc]
  exact ⟨hcyc, horder, hgen⟩

/-- Non-coprime factor orders make the product non-cyclic. -/
lemma zmod_prod_not_coprime {m n : ℕ} (h : ¬ Nat.Coprime m n) :
    ¬ IsAddCyclic (ZMod m × ZMod n) := by
  intro hc
  have hc' := (AddGroup.isAddCyclic_prod_iff.mp hc).2.2
  rw [Nat.card_zmod, Nat.card_zmod] at hc'
  exact h hc'

theorem main :
    -- (1) ℤ/2 × ℤ/9 is cyclic, with generator (1, 1) of order 18
    (IsAddCyclic (ZMod 2 × ZMod 9) ∧
      AddSubgroup.zmultiples ((1, 1) : ZMod 2 × ZMod 9) = ⊤ ∧
      (∀ x : ZMod 2 × ZMod 9, ∃ k : ℤ, k • ((1, 1) : ZMod 2 × ZMod 9) = x) ∧
      addOrderOf ((1, 1) : ZMod 2 × ZMod 9) = 18) ∧
    -- (2) ℤ/3 × ℤ/9 is not cyclic; largest order of an element is 9
    (¬ IsAddCyclic (ZMod 3 × ZMod 9) ∧
      (∀ x : ZMod 3 × ZMod 9, addOrderOf x ∣ 9) ∧
      (∀ x : ZMod 3 × ZMod 9, addOrderOf x ≤ 9) ∧
      addOrderOf ((1, 1) : ZMod 3 × ZMod 9) = 9) ∧
    -- (3) ℤ/4 × ℤ/15 is cyclic, with generator (1, 1) of order 60
    (IsAddCyclic (ZMod 4 × ZMod 15) ∧
      AddSubgroup.zmultiples ((1, 1) : ZMod 4 × ZMod 15) = ⊤ ∧
      (∀ x : ZMod 4 × ZMod 15, ∃ k : ℤ, k • ((1, 1) : ZMod 4 × ZMod 15) = x) ∧
      addOrderOf ((1, 1) : ZMod 4 × ZMod 15) = 60) ∧
    -- (4) ℤ/6 × ℤ/10 is not cyclic; largest order of an element is 30
    (¬ IsAddCyclic (ZMod 6 × ZMod 10) ∧
      (∀ x : ZMod 6 × ZMod 10, addOrderOf x ∣ 30) ∧
      (∀ x : ZMod 6 × ZMod 10, addOrderOf x ≤ 30) ∧
      addOrderOf ((1, 1) : ZMod 6 × ZMod 10) = 30) ∧
    -- (5) ℤ/2 × ℤ/3 × ℤ/5 is cyclic, with generator (1, 1, 1) of order 30
    (IsAddCyclic (ZMod 2 × ZMod 3 × ZMod 5) ∧
      AddSubgroup.zmultiples ((1, 1, 1) : ZMod 2 × ZMod 3 × ZMod 5) = ⊤ ∧
      (∀ x : ZMod 2 × ZMod 3 × ZMod 5,
        ∃ k : ℤ, k • ((1, 1, 1) : ZMod 2 × ZMod 3 × ZMod 5) = x) ∧
      addOrderOf ((1, 1, 1) : ZMod 2 × ZMod 3 × ZMod 5) = 30) ∧
    -- general principles used in the solution:
    -- the factor orders in the cyclic cases are pairwise coprime
    (Nat.Coprime 2 9 ∧ Nat.Coprime 4 15 ∧
      Nat.Coprime 2 3 ∧ Nat.Coprime 2 5 ∧ Nat.Coprime 3 5) ∧
    -- coprime factor orders give a cyclic product, with all-ones generator
    -- of order the product of the orders
    ((∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n →
        IsAddCyclic (ZMod m × ZMod n) ∧
        addOrderOf ((1, 1) : ZMod m × ZMod n) = m * n ∧
        AddSubgroup.zmultiples ((1, 1) : ZMod m × ZMod n) = ⊤) ∧
      (∀ m n k : ℕ, 0 < m → 0 < n → 0 < k →
        Nat.Coprime m n → Nat.Coprime m k → Nat.Coprime n k →
        IsAddCyclic (ZMod m × ZMod n × ZMod k) ∧
        addOrderOf ((1, 1, 1) : ZMod m × ZMod n × ZMod k) = m * n * k ∧
        AddSubgroup.zmultiples ((1, 1, 1) : ZMod m × ZMod n × ZMod k) = ⊤)) ∧
    -- every element has order dividing the lcm of the factors' orders, and
    -- the all-ones element attains that lcm
    (((∀ m n : ℕ, ∀ x : ZMod m × ZMod n, addOrderOf x ∣ Nat.lcm m n) ∧
        (∀ m n : ℕ, addOrderOf ((1, 1) : ZMod m × ZMod n) = Nat.lcm m n)) ∧
      ((∀ m n k : ℕ, ∀ x : ZMod m × ZMod n × ZMod k,
          addOrderOf x ∣ Nat.lcm m (Nat.lcm n k)) ∧
        (∀ m n k : ℕ,
          addOrderOf ((1, 1, 1) : ZMod m × ZMod n × ZMod k) =
            Nat.lcm m (Nat.lcm n k)))) ∧
    -- the non-cyclic cases: factor orders share primes, the largest order is
    -- less than the group order, while a finite cyclic group has an element
    -- of order equal to the group order
    (¬ Nat.Coprime 3 9 ∧ ¬ Nat.Coprime 6 10 ∧
      Nat.card (ZMod 3 × ZMod 9) = 27 ∧ Nat.card (ZMod 6 × ZMod 10) = 60 ∧
      (9 : ℕ) < 27 ∧ (30 : ℕ) < 60 ∧
      (∀ (G : Type) [AddGroup G] [Finite G], IsAddCyclic G →
        ∃ g : G, addOrderOf g = Nat.card G)) ∧
    -- the lcm computations used for the answers
    (Nat.lcm 3 9 = 9 ∧ Nat.lcm 6 10 = 30 ∧
      Nat.lcm 2 9 = 18 ∧ Nat.lcm 4 15 = 60 ∧
      Nat.lcm 2 (Nat.lcm 3 5) = 30) := by
  have h29 := zmod_prod_coprime (m := 2) (n := 9)
    (by norm_num) (by norm_num) (by norm_num)
  have h415 := zmod_prod_coprime (m := 4) (n := 15)
    (by norm_num) (by norm_num) (by norm_num)
  have h235 := zmod_prod3_coprime (m := 2) (n := 3) (k := 5)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hdvd39 : ∀ x : ZMod 3 × ZMod 9, addOrderOf x ∣ 9 := by
    intro x
    have hx := addOrderOf_dvd_lcm 3 9 x
    have hl : Nat.lcm 3 9 = 9 := by norm_num
    rwa [hl] at hx
  have hle39 : ∀ x : ZMod 3 × ZMod 9, addOrderOf x ≤ 9 := by
    intro x
    exact Nat.le_of_dvd (by norm_num) (hdvd39 x)
  have hord39 : addOrderOf ((1, 1) : ZMod 3 × ZMod 9) = 9 := by
    rw [addOrderOf_one_one]
    norm_num
  have hdvd610 : ∀ x : ZMod 6 × ZMod 10, addOrderOf x ∣ 30 := by
    intro x
    have hx := addOrderOf_dvd_lcm 6 10 x
    have hl : Nat.lcm 6 10 = 30 := by norm_num
    rwa [hl] at hx
  have hle610 : ∀ x : ZMod 6 × ZMod 10, addOrderOf x ≤ 30 := by
    intro x
    exact Nat.le_of_dvd (by norm_num) (hdvd610 x)
  have hord610 : addOrderOf ((1, 1) : ZMod 6 × ZMod 10) = 30 := by
    rw [addOrderOf_one_one]
    norm_num
  have hord29 : addOrderOf ((1, 1) : ZMod 2 × ZMod 9) = 18 := by
    rw [h29.2.1]
  have hord415 : addOrderOf ((1, 1) : ZMod 4 × ZMod 15) = 60 := by
    rw [h415.2.1]
  have hord235 : addOrderOf ((1, 1, 1) : ZMod 2 × ZMod 3 × ZMod 5) = 30 := by
    rw [h235.2.1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨h29.1, h29.2.2, mem_zmultiples_of_eq_top _ h29.2.2, hord29⟩
  · exact ⟨zmod_prod_not_coprime (by norm_num), hdvd39, hle39, hord39⟩
  · exact ⟨h415.1, h415.2.2, mem_zmultiples_of_eq_top _ h415.2.2, hord415⟩
  · exact ⟨zmod_prod_not_coprime (by norm_num), hdvd610, hle610, hord610⟩
  · exact ⟨h235.1, h235.2.2, mem_zmultiples_of_eq_top _ h235.2.2, hord235⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨fun m n hm hn h => zmod_prod_coprime hm hn h,
      fun m n k hm hn hk hmn hmk hnk => zmod_prod3_coprime hm hn hk hmn hmk hnk⟩
  · exact ⟨⟨fun m n x => addOrderOf_dvd_lcm m n x,
      fun m n => addOrderOf_one_one m n⟩,
      ⟨fun m n k x => addOrderOf_dvd_lcm_lcm m n k x,
      fun m n k => addOrderOf_one_one_one m n k⟩⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact by norm_num
    · exact by norm_num
    · rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
    · rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
    · norm_num
    · norm_num
    · intro G _ _ hG
      exact isAddCyclic_iff_exists_addOrderOf_eq_natCard.mp hG
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end Arche.Lessons.EasyPieces.CyclicProductsCrt
