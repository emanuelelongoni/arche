import Mathlib

/-!
Certificates for the worked solutions of exercises 13 to 20 on cycles of permutations.
Points are numbered from `0` in `Fin n`, so the point `1` of the text is `0` here.
Products of permutations are composed from the right, as in the text.
-/

namespace Arche.Lessons.Sol.L3.B40

open Equiv Equiv.Perm Function
open scoped Nat

/-! ### Exercise 13 -/

lemma three_order {α : Type*} [DecidableEq α] (a b c : α) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    swap a b * swap a c = swap a c * swap b c ∧ orderOf (swap a b * swap a c) = 3 := by
  have ab := swap_apply_of_ne_of_ne (x := a) (a := b) (b := c) hab hac
  have bc := swap_apply_of_ne_of_ne (x := b) (a := a) (b := c) hab.symm hbc
  have cb := swap_apply_of_ne_of_ne (x := c) (a := a) (b := b) hac.symm hbc.symm
  have h1 : swap a b * swap a c = swap a c * swap b c := by
    ext x
    rcases eq_or_ne x a with rfl | xa
    · simp [Perm.mul_apply, ab, cb]
    rcases eq_or_ne x b with rfl | xb
    · simp [Perm.mul_apply, bc]
    rcases eq_or_ne x c with rfl | xc
    · simp only [Perm.mul_apply, swap_apply_right, swap_apply_left, bc]
    simp [Perm.mul_apply, swap_apply_of_ne_of_ne, *]
  refine ⟨h1, ?_⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  apply orderOf_eq_prime
  · have e : ∀ x, (swap a b * swap a c) ((swap a b * swap a c) ((swap a b * swap a c) x)) = x := by
      intro x
      rcases eq_or_ne x a with rfl | xa
      · simp [Perm.mul_apply, ab, bc, cb]
      rcases eq_or_ne x b with rfl | xb
      · simp [Perm.mul_apply, ab, bc, cb]
      rcases eq_or_ne x c with rfl | xc
      · simp [Perm.mul_apply, ab, bc, cb]
      simp [Perm.mul_apply, swap_apply_of_ne_of_ne, *]
    ext x
    exact e x
  · intro h
    have := congrArg (fun f : Perm α => f a) h
    simp [swap_apply_of_ne_of_ne hac.symm hbc.symm] at this
    exact hac this.symm

lemma two_order {α : Type*} [DecidableEq α] (a b c d : α) (hab : a ≠ b) (_hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    orderOf (swap a b * swap c d) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h : Commute (swap a b) (swap c d) := by
    refine Perm.Disjoint.commute fun x => ?_
    by_cases xa : x = a
    · exact Or.inr (by rw [xa, swap_apply_of_ne_of_ne hac had])
    by_cases xb : x = b
    · exact Or.inr (by rw [xb, swap_apply_of_ne_of_ne hbc hbd])
    exact Or.inl (swap_apply_of_ne_of_ne xa xb)
  apply orderOf_eq_prime
  · rw [h.mul_pow, sq, sq, swap_mul_self, swap_mul_self, one_mul]
  · intro h
    have := congrArg (fun f : Perm α => f a) h
    simp [swap_apply_of_ne_of_ne hac had] at this
    exact hab this.symm

/-- x.grp.permutations.cycles.13.solution -/
theorem cycles13 :
    ((c[0, 1, 2] : Perm (Fin 5)) * c[2, 3, 4] = c[0, 1, 2, 3, 4] ∧
      (c[0, 1, 2, 3, 4] : Perm (Fin 5)).supportFinset.card = 5) ∧
    ((c[0, 1, 2] : Perm (Fin 4)) * c[2, 3] = c[0, 1, 2, 3] ∧
      (c[0, 1, 2, 3] : Perm (Fin 4)).supportFinset.card = 4) ∧
    (∀ (α : Type*) [DecidableEq α],
      (∀ a b : α, a ≠ b → orderOf (swap a b * swap a b) = 1) ∧
      (∀ a b c : α, a ≠ b → a ≠ c → b ≠ c →
        swap a b * swap a c = swap a c * swap b c ∧ orderOf (swap a b * swap a c) = 3) ∧
      (∀ a b c d : α, a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
        orderOf (swap a b * swap c d) = 2) ∧
      (∀ s t : Perm α, s.IsSwap → t.IsSwap →
        (orderOf (s * t) = 1 ∨ orderOf (s * t) = 2 ∨ orderOf (s * t) = 3) ∧
          orderOf (s * t) ≠ 4)) := by
  refine ⟨by decide, by decide, fun α _ => ⟨?_, three_order, two_order, ?_⟩⟩
  · intro a b _
    simp
  · rintro s t ⟨a, b, hab, rfl⟩ ⟨c, d, hcd, rfl⟩
    have key : orderOf (swap a b * swap c d) = 1 ∨ orderOf (swap a b * swap c d) = 2 ∨
        orderOf (swap a b * swap c d) = 3 := by
      by_cases hac : a = c
      · subst hac
        by_cases hbd : b = d
        · subst hbd; simp
        · exact Or.inr (Or.inr (three_order a b d hab hcd hbd).2)
      by_cases had : a = d
      · subst had
        rw [swap_comm c a]
        by_cases hbc : b = c
        · subst hbc; simp
        · exact Or.inr (Or.inr (three_order a b c hab (Ne.symm hcd) hbc).2)
      by_cases hbc : b = c
      · subst hbc
        rw [swap_comm a b]
        exact Or.inr (Or.inr (three_order b a d hab.symm hcd had).2)
      by_cases hbd : b = d
      · subst hbd
        rw [swap_comm a b, swap_comm c b]
        exact Or.inr (Or.inr (three_order b a c hab.symm (Ne.symm hcd) hac).2)
      exact Or.inr (Or.inl (two_order a b c d hab hcd hac had hbc hbd))
    exact ⟨key, by omega⟩

/-! ### Exercises 14 and 15 -/

section Counting

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] in
lemma image_eq_iff (A : Finset α) (σ : Perm α) :
    A.image σ = A ↔ ∀ x, (σ x ∈ A ↔ x ∈ A) := by
  constructor
  · intro h x
    conv_lhs => rw [← h]
    simp
  · intro h
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact (h x).2 hx
    · rw [Finset.card_image_of_injective _ σ.injective]

lemma card_setStab (A : Finset α) :
    Nat.card {σ : Perm α // A.image σ = A} = A.card ! * (Fintype.card α - A.card)! := by
  let f : α → Bool := fun a => decide (a ∈ A)
  have e : {σ : Perm α // A.image σ = A} ≃ {g : Perm α // f ∘ g = f} :=
    Equiv.subtypeEquivRight fun σ => by
      rw [image_eq_iff, funext_iff]
      simp [f]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, DomMulAct.stabilizer_card,
    Fintype.prod_bool]
  congr 2
  · rw [Fintype.card_subtype]
    congr 1
    ext; simp [f]
  · rw [Fintype.card_subtype, ← Finset.card_compl]
    congr 1
    ext; simp [f]

lemma card_fix (A : Finset α) :
    Nat.card {σ : Perm α // ∀ a ∈ A, σ a = a} = (Fintype.card α - A.card)! := by
  have e : Perm {a // a ∉ A} ≃ {σ : Perm α // ∀ a ∈ A, σ a = a} :=
    (Perm.subtypeEquivSubtypePerm (fun a => a ∉ A)).trans
      (Equiv.subtypeEquivRight fun σ => by simp)
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm,
    Fintype.card_subtype_compl, Fintype.card_coe]

end Counting

lemma commute_swap_iff {α : Type*} [DecidableEq α] (τ : Perm α) (a b : α) (hab : a ≠ b) :
    Commute τ (swap a b) ↔ ({τ a, τ b} : Finset α) = {a, b} := by
  have h1 : τ * swap a b * τ⁻¹ = swap (τ a) (τ b) := (Equiv.swap_apply_apply τ a b).symm
  have h2 : Commute τ (swap a b) ↔ swap (τ a) (τ b) = swap a b := by
    rw [← h1, mul_inv_eq_iff_eq_mul]
    rfl
  rw [h2]
  constructor
  · intro h
    have key : ∀ z w : α, z ≠ w → swap (τ a) (τ b) z = w → z = τ a ∨ z = τ b := by
      intro z w hzw hz
      by_contra hn
      rw [not_or] at hn
      rw [swap_apply_of_ne_of_ne hn.1 hn.2] at hz
      exact hzw hz
    have ka := key a b hab (by rw [h, swap_apply_left])
    have kb := key b a hab.symm (by rw [h, swap_apply_right])
    have hne : τ a ≠ τ b := fun h => hab (τ.injective h)
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl
      exacts [ka, kb]
    · rw [Finset.card_pair hab, Finset.card_pair hne]
  · intro h
    have ha : τ a ∈ ({a, b} : Finset α) := h ▸ by simp
    have hb : τ b ∈ ({a, b} : Finset α) := h ▸ by simp
    have hne : τ a ≠ τ b := fun h => hab (τ.injective h)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact absurd (ha.trans hb.symm) hne
    · rw [ha, hb]
    · rw [ha, hb, swap_comm]
    · exact absurd (ha.trans hb.symm) hne

/-- x.grp.permutations.cycles.14.solution -/
theorem cycles14 (n : ℕ) (hn : 3 ≤ n) :
    let p0 : Fin n := ⟨0, by omega⟩
    let p1 : Fin n := ⟨1, by omega⟩
    let p2 : Fin n := ⟨2, by omega⟩
    (∀ τ : Perm (Fin n), τ * swap p0 p1 * τ⁻¹ = swap (τ p0) (τ p1)) ∧
    (∀ τ : Perm (Fin n), Commute τ (swap p0 p1) ↔ ({p0, p1} : Finset (Fin n)).image τ = {p0, p1}) ∧
    Nat.card {τ : Perm (Fin n) // Commute τ (swap p0 p1)} = 2 * (n - 2)! ∧
    (∀ τ : Perm (Fin n), Commute τ (swap p0 p1) ∧ Commute τ (swap p1 p2) ↔
      τ p0 = p0 ∧ τ p1 = p1 ∧ τ p2 = p2) ∧
    Nat.card {τ : Perm (Fin n) // Commute τ (swap p0 p1) ∧ Commute τ (swap p1 p2)} = (n - 3)! ∧
    (n = 3 → ∀ τ : Perm (Fin n), Commute τ (swap p0 p1) ∧ Commute τ (swap p1 p2) → τ = 1) ∧
    (n = 3 → ¬ ∀ a b : Perm (Fin n), a * b = b * a) := by
  intro p0 p1 p2
  have h01 : p0 ≠ p1 := by simp [p0, p1, Fin.ext_iff]
  have h12 : p1 ≠ p2 := by simp [p1, p2, Fin.ext_iff]
  have h02 : p0 ≠ p2 := by simp [p0, p2, Fin.ext_iff]
  have c1 : ∀ τ : Perm (Fin n), Commute τ (swap p0 p1) ↔
      ({p0, p1} : Finset (Fin n)).image τ = {p0, p1} := by
    intro τ
    rw [commute_swap_iff τ p0 p1 h01]
    simp [Finset.image_insert]
  have both : ∀ τ : Perm (Fin n), Commute τ (swap p0 p1) ∧ Commute τ (swap p1 p2) ↔
      τ p0 = p0 ∧ τ p1 = p1 ∧ τ p2 = p2 := by
    intro τ
    rw [commute_swap_iff τ p0 p1 h01, commute_swap_iff τ p1 p2 h12]
    constructor
    · rintro ⟨ha, hb⟩
      have m1 : τ p1 ∈ ({p0, p1} : Finset (Fin n)) := ha ▸ by simp
      have m2 : τ p1 ∈ ({p1, p2} : Finset (Fin n)) := hb ▸ by simp
      have e1 : τ p1 = p1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2
        rcases m1 with m1 | m1
        · rcases m2 with m2 | m2
          · exact m2
          · exact absurd (m1.symm.trans m2) h02
        · exact m1
      refine ⟨?_, e1, ?_⟩
      · have m : τ p0 ∈ ({p0, p1} : Finset (Fin n)) := ha ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at m
        rcases m with m | m
        · exact m
        · exact absurd (τ.injective (m.trans e1.symm)) h01
      · have m : τ p2 ∈ ({p1, p2} : Finset (Fin n)) := hb ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at m
        rcases m with m | m
        · exact absurd (τ.injective (m.trans e1.symm)) h12.symm
        · exact m
    · rintro ⟨a, b, c⟩
      rw [a, b, c]
      exact ⟨rfl, rfl⟩
  refine ⟨fun τ => (Equiv.swap_apply_apply τ p0 p1).symm, c1, ?_, both, ?_, ?_, ?_⟩
  · rw [Nat.card_congr (Equiv.subtypeEquivRight c1), card_setStab,
      Finset.card_pair h01, Fintype.card_fin]
    rfl
  · have e : ∀ τ : Perm (Fin n), Commute τ (swap p0 p1) ∧ Commute τ (swap p1 p2) ↔
        ∀ a ∈ ({p0, p1, p2} : Finset (Fin n)), τ a = a := by
      intro τ
      rw [both]
      simp
    rw [Nat.card_congr (Equiv.subtypeEquivRight e), card_fix, Fintype.card_fin,
      Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
  · intro h τ hτ
    obtain ⟨a, b, c⟩ := (both τ).1 hτ
    ext x
    have : x = p0 ∨ x = p1 ∨ x = p2 := by
      simp only [p0, p1, p2, Fin.ext_iff]
      omega
    rcases this with rfl | rfl | rfl <;> simp [a, b, c]
  · intro _ h
    have := ((both (swap p0 p1)).1 ⟨h _ _, h _ _⟩).1
    rw [swap_apply_left] at this
    exact h01 this.symm

/-- x.grp.permutations.cycles.15.solution -/
theorem cycles15 (n k : ℕ) (_hk1 : 1 ≤ k) (hkn : k ≤ n) (A : Finset (Fin n)) (hA : A.card = k) :
    (∃ H : Subgroup (Perm (Fin n)),
      (∀ σ, σ ∈ H ↔ A.image σ = A) ∧ Nat.card H = k ! * (n - k)! ∧
      (∀ σ τ : Perm (Fin n), (σ : Perm (Fin n) ⧸ H) = τ ↔ A.image σ = A.image τ) ∧
      (∀ C : Finset (Fin n), C.card = k → ∃ σ : Perm (Fin n), A.image σ = C) ∧
      H.index = Nat.card {C : Finset (Fin n) // C.card = k} ∧
      Nat.card {C : Finset (Fin n) // C.card = k} = n ! / (k ! * (n - k)!)) ∧
    (∃ K : Subgroup (Perm (Fin n)),
      (∀ σ, σ ∈ K ↔ ∀ a ∈ A, σ a = a) ∧ Nat.card K = (n - k)! ∧
      K.index = n ! / (n - k)! ∧ K.index = n.descFactorial k ∧
      (∀ σ τ : Perm (Fin n), (σ : Perm (Fin n) ⧸ K) = τ ↔ ∀ a ∈ A, σ a = τ a) ∧
      (∀ f : A ↪ Fin n, ∃ σ : Perm (Fin n), ∀ a : A, σ a = f a) ∧
      (k = 1 → K.index = n)) := by
  have hG : Nat.card (Perm (Fin n)) = n ! := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have idx : ∀ (H : Subgroup (Perm (Fin n))) (c : ℕ), Nat.card H = c → H.index = n ! / c := by
    intro H c hc
    have := H.card_mul_index
    rw [hc, hG] at this
    rw [← this, Nat.mul_div_cancel_left]
    rw [← hc]; exact Nat.card_pos
  constructor
  · let H : Subgroup (Perm (Fin n)) :=
      { carrier := {σ | A.image σ = A}
        one_mem' := by simp
        mul_mem' := by
          intro σ τ hσ hτ
          change A.image (fun x => σ (τ x)) = A
          rw [← Function.comp_def, ← Finset.image_image, hτ, hσ]
        inv_mem' := by
          intro σ hσ
          change A.image (σ⁻¹ : Perm (Fin n)) = A
          conv_lhs => rw [← show A.image σ = A from hσ]
          rw [Finset.image_image]
          simp [Function.comp_def] }
    have hmem : ∀ σ, σ ∈ H ↔ A.image σ = A := fun σ => Iff.rfl
    have hcard : Nat.card H = k ! * (n - k)! := by
      have := card_setStab A
      rw [hA, Fintype.card_fin] at this
      exact this
    have hcos : ∀ σ τ : Perm (Fin n), (σ : Perm (Fin n) ⧸ H) = τ ↔ A.image σ = A.image τ := by
      intro σ τ
      rw [eq_comm, QuotientGroup.eq, hmem]
      constructor
      · intro h
        have := congrArg (Finset.image τ) h
        rw [Finset.image_image] at this
        simpa [Function.comp_def] using this
      · intro h
        have := congrArg (Finset.image (τ⁻¹ : Perm (Fin n))) h
        rw [Finset.image_image, Finset.image_image] at this
        simpa [Function.comp_def] using this
    have hsub : Nat.card {C : Finset (Fin n) // C.card = k} = n.choose k := by
      rw [Nat.card_eq_fintype_card, Fintype.card_finset_len, Fintype.card_fin]
    have hchoose : n ! / (k ! * (n - k)!) = n.choose k := (Nat.choose_eq_factorial_div_factorial hkn).symm
    have hindex : H.index = n.choose k := by rw [idx H _ hcard, hchoose]
    let F : Perm (Fin n) ⧸ H → {C : Finset (Fin n) // C.card = k} :=
      Quotient.lift (fun σ : Perm (Fin n) =>
          (⟨A.image σ, by rw [Finset.card_image_of_injective _ σ.injective, hA]⟩ :
            {C : Finset (Fin n) // C.card = k}))
        (fun σ τ h => Subtype.ext ((hcos σ τ).1 (Quotient.sound h)))
    have Finj : Function.Injective F := by
      intro x y
      induction x using QuotientGroup.induction_on with | _ σ =>
      induction y using QuotientGroup.induction_on with | _ τ =>
      intro h
      exact (hcos σ τ).2 (congrArg Subtype.val h)
    have Fbij : Function.Bijective F :=
      (Nat.bijective_iff_injective_and_card F).2 ⟨Finj, hindex.trans hsub.symm⟩
    refine ⟨H, hmem, hcard, hcos, ?_, hindex.trans hsub.symm, hsub.trans hchoose.symm⟩
    intro C hC
    obtain ⟨x, hx⟩ := Fbij.2 ⟨C, hC⟩
    induction x using QuotientGroup.induction_on with | _ σ =>
    exact ⟨σ, congrArg Subtype.val hx⟩
  · let K : Subgroup (Perm (Fin n)) :=
      { carrier := {σ | ∀ a ∈ A, σ a = a}
        one_mem' := by simp
        mul_mem' := by
          intro σ τ hσ hτ a ha
          rw [Perm.mul_apply, hτ a ha, hσ a ha]
        inv_mem' := by
          intro σ hσ a ha
          exact Perm.inv_eq_iff_eq.2 (hσ a ha).symm }
    have hmem : ∀ σ, σ ∈ K ↔ ∀ a ∈ A, σ a = a := fun σ => Iff.rfl
    have hcard : Nat.card K = (n - k)! := by
      have := card_fix A
      rw [hA, Fintype.card_fin] at this
      exact this
    have hdesc : n ! / (n - k)! = n.descFactorial k := by
      rw [Nat.descFactorial_eq_div hkn]
    have hindex : K.index = n ! / (n - k)! := idx K _ hcard
    have hcos : ∀ σ τ : Perm (Fin n), (σ : Perm (Fin n) ⧸ K) = τ ↔ ∀ a ∈ A, σ a = τ a := by
      intro σ τ
      rw [eq_comm, QuotientGroup.eq, hmem]
      refine forall₂_congr fun a _ => ?_
      rw [Perm.mul_apply, Perm.inv_eq_iff_eq]
    let F : Perm (Fin n) ⧸ K → (A ↪ Fin n) :=
      Quotient.lift (fun σ : Perm (Fin n) =>
          (⟨fun a => σ a, fun a b h => Subtype.ext (σ.injective h)⟩ : A ↪ Fin n))
        (fun σ τ h => by
          have := (hcos σ τ).1 (Quotient.sound h)
          exact Function.Embedding.ext fun a => this a a.2)
    have Finj : Function.Injective F := by
      intro x y
      induction x using QuotientGroup.induction_on with | _ σ =>
      induction y using QuotientGroup.induction_on with | _ τ =>
      intro h
      exact (hcos σ τ).2 fun a ha => DFunLike.congr_fun h ⟨a, ha⟩
    have hemb : Nat.card (A ↪ Fin n) = n.descFactorial k := by
      rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin,
        Fintype.card_coe, hA]
    have Fbij : Function.Bijective F :=
      (Nat.bijective_iff_injective_and_card F).2
        ⟨Finj, (hindex.trans hdesc).trans hemb.symm⟩
    refine ⟨K, hmem, hcard, hindex, hindex.trans hdesc, hcos, ?_, ?_⟩
    · intro f
      obtain ⟨x, hx⟩ := Fbij.2 f
      induction x using QuotientGroup.induction_on with | _ σ =>
      exact ⟨σ, fun a => DFunLike.congr_fun hx a⟩
    · intro h
      rw [hindex, hdesc, h, Nat.descFactorial_one]

/-! ### Exercise 16 -/

noncomputable def w : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

lemma sq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)

noncomputable def tri : Fin 3 → ℂ := ![1, w, (starRingEnd ℂ) w]

def sqr : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]

noncomputable def rot (a : ℂ) (h : ‖a‖ = 1) : ℂ ≃ᵢ ℂ :=
  (rotation ⟨a, mem_sphere_zero_iff_norm.2 h⟩).toIsometryEquiv

noncomputable def ref (a : ℂ) (h : ‖a‖ = 1) : ℂ ≃ᵢ ℂ :=
  Complex.conjLIE.toIsometryEquiv.trans (rot a h)

lemma rot_apply (a : ℂ) (h : ‖a‖ = 1) (z : ℂ) : rot a h z = a * z := rfl
lemma ref_apply (a : ℂ) (h : ‖a‖ = 1) (z : ℂ) : ref a h z = a * (starRingEnd ℂ) z := rfl

lemma normSq_eq_of_dist {p q c : ℂ} (h : dist p c = dist q c) :
    Complex.normSq (p - c) = Complex.normSq (q - c) := by
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ← dist_eq_norm, ← dist_eq_norm, h]

/-- An isometry is determined by the images of three points that separate points by distance. -/
lemma isom_ext {ι : Type*} (c : ι → ℂ)
    (sep : ∀ p q : ℂ, (∀ i, dist p (c i) = dist q (c i)) → p = q)
    (f g : ℂ ≃ᵢ ℂ) (h : ∀ i, f (c i) = g (c i)) : f = g := by
  ext1 z
  have : g.symm (f z) = z := by
    apply sep
    intro i
    have e : g.symm (f (c i)) = c i := by rw [h i, g.symm_apply_apply]
    conv_lhs => rw [← e]
    rw [g.symm.dist_eq, f.dist_eq]
  rw [← g.apply_symm_apply (f z), this]

lemma tri_sep (p q : ℂ) (h : ∀ i, dist p (tri i) = dist q (tri i)) : p = q := by
  have h0 := normSq_eq_of_dist (h 0)
  have h1 := normSq_eq_of_dist (h 1)
  have h2 := normSq_eq_of_dist (h 2)
  simp only [tri, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im] at h0 h1 h2
  have s3 := sq3
  have s0 : Real.sqrt 3 ≠ 0 := by positivity
  have hn : p.re * p.re + p.im * p.im = q.re * q.re + q.im * q.im := by
    linear_combination (h0 + h1 + h2) / 3
  have hre : p.re = q.re := by linear_combination hn / 2 - h0 / 2
  have him : p.im = q.im := by
    have : Real.sqrt 3 * (p.im - q.im) = 0 := by
      linear_combination (h2 - h1) / 2
    have := (mul_eq_zero.1 this).resolve_left s0
    linarith
  exact Complex.ext hre him

lemma sqr_sep (p q : ℂ) (h : ∀ i, dist p (sqr i) = dist q (sqr i)) : p = q := by
  have h0 := normSq_eq_of_dist (h 0)
  have h1 := normSq_eq_of_dist (h 1)
  have h2 := normSq_eq_of_dist (h 2)
  simp only [sqr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im] at h0 h1 h2
  have hre : p.re = q.re := by linear_combination (h2 - h0) / 4
  have hn : p.re * p.re + p.im * p.im = q.re * q.re + q.im * q.im := by
    linear_combination (h0 + h2) / 2
  have him : p.im = q.im := by linear_combination hn / 2 - h1 / 2
  exact Complex.ext hre him

lemma norm_w : ‖w‖ = 1 := by
  have : Complex.normSq w = 1 := by
    simp [w, Complex.normSq_apply]
    linear_combination sq3 / 4
  rw [Complex.normSq_eq_norm_sq] at this
  exact (sq_eq_sq₀ (norm_nonneg w) zero_le_one).1 (by simpa using this)

lemma w_mul_w : w * w = (starRingEnd ℂ) w := by
  apply Complex.ext
  · simp [w, Complex.mul_re]
    linear_combination -sq3 / 4
  · simp [w, Complex.mul_im]
    ring

lemma w_mul_conj : w * (starRingEnd ℂ) w = 1 := by
  rw [Complex.mul_conj', norm_w]; norm_num

lemma conj_mul_conj : (starRingEnd ℂ) w * (starRingEnd ℂ) w = w := by
  rw [← map_mul, w_mul_w, Complex.conj_conj]

lemma tri_injective : Function.Injective tri := by
  have s0 : (0 : ℝ) < Real.sqrt 3 := by positivity
  intro i j h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso
       have h1 := congrArg Complex.re h
       have h2 := congrArg Complex.im h
       simp [tri, w] at h1 h2
       try linarith)

/-- The six symmetries of the triangle and the permutations of the corners that they give. -/
lemma triangle_six :
    ∃ r1 r2 r3 s1 s2 s3 : ℂ ≃ᵢ ℂ,
      (∀ z, r1 z = z) ∧ (∀ z, r2 z = w * z) ∧ (∀ z, r3 z = (starRingEnd ℂ) w * z) ∧
      (∀ z, s1 z = (starRingEnd ℂ) z) ∧ (∀ z, s2 z = (starRingEnd ℂ) w * (starRingEnd ℂ) z) ∧
      (∀ z, s3 z = w * (starRingEnd ℂ) z) ∧
      (∀ i, r1 (tri i) = tri ((1 : Perm (Fin 3)) i)) ∧
      (∀ i, r2 (tri i) = tri ((c[0, 1, 2] : Perm (Fin 3)) i)) ∧
      (∀ i, r3 (tri i) = tri ((c[0, 2, 1] : Perm (Fin 3)) i)) ∧
      (∀ i, s1 (tri i) = tri (swap 1 2 i)) ∧
      (∀ i, s2 (tri i) = tri (swap 0 2 i)) ∧
      (∀ i, s3 (tri i) = tri (swap 0 1 i)) := by
  have n1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have nw : ‖w‖ = 1 := norm_w
  have nc : ‖(starRingEnd ℂ) w‖ = 1 := by rw [Complex.norm_conj, norm_w]
  have a := w_mul_w
  have b := w_mul_conj
  have b' : (starRingEnd ℂ) w * w = 1 := by rw [mul_comm, b]
  have c := conj_mul_conj
  refine ⟨rot 1 n1, rot w nw, rot _ nc, ref 1 n1, ref _ nc, ref w nw,
    fun z => by rw [rot_apply, one_mul], fun z => rfl, fun z => rfl,
    fun z => by rw [ref_apply, one_mul], fun z => rfl, fun z => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro i
    fin_cases i
  all_goals
    simp only [rot_apply, ref_apply]
  · rw [one_mul]; rfl
  · rw [one_mul]; rfl
  · rw [one_mul]; rfl
  · rw [show (c[0, 1, 2] : Perm (Fin 3)) ⟨0, by omega⟩ = 1 by decide]
    change w * 1 = w
    rw [mul_one]
  · rw [show (c[0, 1, 2] : Perm (Fin 3)) ⟨1, by omega⟩ = 2 by decide]
    exact a
  · rw [show (c[0, 1, 2] : Perm (Fin 3)) ⟨2, by omega⟩ = 0 by decide]
    exact b
  · rw [show (c[0, 2, 1] : Perm (Fin 3)) ⟨0, by omega⟩ = 2 by decide]
    change (starRingEnd ℂ) w * 1 = (starRingEnd ℂ) w
    rw [mul_one]
  · rw [show (c[0, 2, 1] : Perm (Fin 3)) ⟨1, by omega⟩ = 0 by decide]
    exact b'
  · rw [show (c[0, 2, 1] : Perm (Fin 3)) ⟨2, by omega⟩ = 1 by decide]
    exact c
  · rw [show swap (1 : Fin 3) 2 ⟨0, by omega⟩ = 0 by decide]
    change 1 * (starRingEnd ℂ) 1 = (1 : ℂ)
    rw [map_one, one_mul]
  · rw [show swap (1 : Fin 3) 2 ⟨1, by omega⟩ = 2 by decide]
    change 1 * (starRingEnd ℂ) w = (starRingEnd ℂ) w
    rw [one_mul]
  · rw [show swap (1 : Fin 3) 2 ⟨2, by omega⟩ = 1 by decide]
    change 1 * (starRingEnd ℂ) ((starRingEnd ℂ) w) = w
    rw [one_mul, Complex.conj_conj]
  · rw [show swap (0 : Fin 3) 2 ⟨0, by omega⟩ = 2 by decide]
    change (starRingEnd ℂ) w * (starRingEnd ℂ) 1 = (starRingEnd ℂ) w
    rw [map_one, mul_one]
  · rw [show swap (0 : Fin 3) 2 ⟨1, by omega⟩ = 1 by decide]
    change (starRingEnd ℂ) w * (starRingEnd ℂ) w = w
    exact c
  · rw [show swap (0 : Fin 3) 2 ⟨2, by omega⟩ = 0 by decide]
    change (starRingEnd ℂ) w * (starRingEnd ℂ) ((starRingEnd ℂ) w) = 1
    rw [Complex.conj_conj, b']
  · rw [show swap (0 : Fin 3) 1 ⟨0, by omega⟩ = 1 by decide]
    change w * (starRingEnd ℂ) 1 = w
    rw [map_one, mul_one]
  · rw [show swap (0 : Fin 3) 1 ⟨1, by omega⟩ = 0 by decide]
    change w * (starRingEnd ℂ) w = 1
    exact b
  · rw [show swap (0 : Fin 3) 1 ⟨2, by omega⟩ = 2 by decide]
    change w * (starRingEnd ℂ) ((starRingEnd ℂ) w) = (starRingEnd ℂ) w
    rw [Complex.conj_conj, a]

def sqd (i j : Fin 4) : ℕ := if i = j then 0 else if (i.val + j.val) % 2 = 1 then 2 else 4

lemma sqr_normSq (i j : Fin 4) : Complex.normSq (sqr i - sqr j) = sqd i j := by
  fin_cases i <;> fin_cases j <;> norm_num [sqr, sqd, Complex.normSq_apply]

lemma sqr_realise :
    ∀ σ ∈ ([1, c[0, 1, 2, 3], swap 0 2 * swap 1 3, c[0, 3, 2, 1], swap 1 3,
        swap 0 1 * swap 2 3, swap 0 2, swap 0 3 * swap 1 2] : List (Perm (Fin 4))),
      ∃ f : ℂ ≃ᵢ ℂ, ∀ i, f (sqr i) = sqr (σ i) := by
  have n1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have n2 : ‖Complex.I‖ = 1 := Complex.norm_I
  have n3 : ‖(-1 : ℂ)‖ = 1 := by simp
  have n4 : ‖-Complex.I‖ = 1 := by simp
  have key : ∀ (f : ℂ ≃ᵢ ℂ) (σ : Perm (Fin 4)) (v : Fin 4 → Fin 4), (∀ i, σ i = v i) →
      f 1 = sqr (v 0) → f Complex.I = sqr (v 1) → f (-1) = sqr (v 2) →
      f (-Complex.I) = sqr (v 3) → ∀ i, f (sqr i) = sqr (σ i) := by
    intro f σ v hv a b c d i
    rw [hv]
    fin_cases i
    exacts [a, b, c, d]
  intro σ hσ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨rot 1 n1, key _ _ ![0,1,2,3] (by decide) ?_ ?_ ?_ ?_⟩ <;>
      simp [rot_apply, ref_apply, sqr]
  · refine ⟨rot Complex.I n2, key _ _ ![1,2,3,0] (by decide) ?_ ?_ ?_ ?_⟩ <;>
      simp [rot_apply, ref_apply, sqr]
  · refine ⟨rot (-1) n3, key _ _ ![2,3,0,1] (by decide) ?_ ?_ ?_ ?_⟩ <;>
      simp [rot_apply, ref_apply, sqr]
  · refine ⟨rot (-Complex.I) n4, key _ _ ![3,0,1,2] (by decide) ?_ ?_ ?_ ?_⟩ <;>
      simp [rot_apply, ref_apply, sqr]
  · refine ⟨ref 1 n1, key _ _ ![0,3,2,1] (by decide) ?_ ?_ ?_ ?_⟩ <;>
      simp [rot_apply, ref_apply, sqr]
  · refine ⟨ref Complex.I n2, key _ _ ![1,0,3,2] (by decide) ?_ ?_ ?_ ?_⟩ <;>
      simp [rot_apply, ref_apply, sqr]
  · refine ⟨ref (-1) n3, key _ _ ![2,1,0,3] (by decide) ?_ ?_ ?_ ?_⟩ <;>
      simp [rot_apply, ref_apply, sqr]
  · refine ⟨ref (-Complex.I) n4, key _ _ ![3,2,1,0] (by decide) ?_ ?_ ?_ ?_⟩ <;>
      simp [rot_apply, ref_apply, sqr]

/-- x.grp.permutations.cycles.16.solution -/
theorem cycles16 :
    ((∀ σ : Perm (Fin 3), ∃! f : ℂ ≃ᵢ ℂ, ∀ i, f (tri i) = tri (σ i)) ∧
      Function.Injective tri ∧
      (∀ f : ℂ ≃ᵢ ℂ, f '' Set.range tri = Set.range tri →
        ∃! σ : Perm (Fin 3), ∀ i, f (tri i) = tri (σ i)) ∧
      (∃ r1 r2 r3 s1 s2 s3 : ℂ ≃ᵢ ℂ,
        (∀ z, r1 z = z) ∧ (∀ z, r2 z = w * z) ∧ (∀ z, r3 z = (starRingEnd ℂ) w * z) ∧
        (∀ z, s1 z = (starRingEnd ℂ) z) ∧ (∀ z, s2 z = (starRingEnd ℂ) w * (starRingEnd ℂ) z) ∧
        (∀ z, s3 z = w * (starRingEnd ℂ) z) ∧
        (∀ i, r1 (tri i) = tri ((1 : Perm (Fin 3)) i)) ∧
        (∀ i, r2 (tri i) = tri ((c[0, 1, 2] : Perm (Fin 3)) i)) ∧
        (∀ i, r3 (tri i) = tri ((c[0, 2, 1] : Perm (Fin 3)) i)) ∧
        (∀ i, s1 (tri i) = tri (swap 1 2 i)) ∧
        (∀ i, s2 (tri i) = tri (swap 0 2 i)) ∧
        (∀ i, s3 (tri i) = tri (swap 0 1 i)))) ∧
    (∃ P : Subgroup (Perm (Fin 4)),
      (∀ σ, σ ∈ P ↔ ∃ f : ℂ ≃ᵢ ℂ, ∀ i, f (sqr i) = sqr (σ i)) ∧
      (∀ σ ∈ P, ∃! f : ℂ ≃ᵢ ℂ, ∀ i, f (sqr i) = sqr (σ i)) ∧
      (let r : Perm (Fin 4) := c[0, 1, 2, 3]
       let s : Perm (Fin 4) := swap 1 3
       r ^ 2 = swap 0 2 * swap 1 3 ∧ r ^ 3 = c[0, 3, 2, 1] ∧ r * s = swap 0 1 * swap 2 3 ∧
       r ^ 2 * s = swap 0 2 ∧ r ^ 3 * s = swap 0 3 * swap 1 2 ∧
       (∀ σ, σ ∈ P ↔ σ ∈ [1, r, r ^ 2, r ^ 3, s, r * s, r ^ 2 * s, r ^ 3 * s]) ∧
       [1, r, r ^ 2, r ^ 3, s, r * s, r ^ 2 * s, r ^ 3 * s].Nodup) ∧
      Nat.card P = 8 ∧ P.index = 3 ∧ swap 0 1 ∉ P) := by
  constructor
  · refine ⟨?_, tri_injective, ?_, triangle_six⟩
    · intro σ
      obtain ⟨r1, r2, r3, s1, s2, s3, -, -, -, -, -, -, h1, h2, h3, h4, h5, h6⟩ := triangle_six
      have all : ∀ σ : Perm (Fin 3), σ = 1 ∨ σ = c[0, 1, 2] ∨ σ = c[0, 2, 1] ∨ σ = swap 1 2 ∨
          σ = swap 0 2 ∨ σ = swap 0 1 := by decide
      have ex : ∃ f : ℂ ≃ᵢ ℂ, ∀ i, f (tri i) = tri (σ i) := by
        rcases all σ with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [⟨r1, h1⟩, ⟨r2, h2⟩, ⟨r3, h3⟩, ⟨s1, h4⟩, ⟨s2, h5⟩, ⟨s3, h6⟩]
      obtain ⟨f, hf⟩ := ex
      exact ⟨f, hf, fun g hg => isom_ext tri tri_sep g f fun i => by rw [hg, hf]⟩
    · intro f hf
      have : ∀ i, ∃ j, f (tri i) = tri j := by
        intro i
        have : f (tri i) ∈ Set.range tri := hf ▸ Set.mem_image_of_mem f (Set.mem_range_self i)
        obtain ⟨j, hj⟩ := this
        exact ⟨j, hj.symm⟩
      choose g hg using this
      have ginj : Function.Injective g := fun a b h =>
        tri_injective (f.injective (by rw [hg a, hg b, h]))
      refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 ginj), hg, fun τ hτ => ?_⟩
      ext1 i
      exact tri_injective ((hτ i).symm.trans (hg i))
  · set L : List (Perm (Fin 4)) := [1, c[0, 1, 2, 3], swap 0 2 * swap 1 3, c[0, 3, 2, 1], swap 1 3,
        swap 0 1 * swap 2 3, swap 0 2, swap 0 3 * swap 1 2] with hL
    let P : Subgroup (Perm (Fin 4)) :=
      { carrier := {σ | ∀ i j, sqd (σ i) (σ j) = sqd i j}
        one_mem' := fun _ _ => rfl
        mul_mem' := by
          intro σ τ hσ hτ i j
          exact (hσ (τ i) (τ j)).trans (hτ i j)
        inv_mem' := by
          intro σ hσ i j
          have := hσ (σ⁻¹ i) (σ⁻¹ j)
          simpa using this.symm }
    have PL : ∀ σ, σ ∈ P ↔ σ ∈ L := by
      intro σ
      change (∀ i j, sqd (σ i) (σ j) = sqd i j) ↔ σ ∈ L
      revert σ
      rw [hL]
      decide
    have real : ∀ σ, σ ∈ P ↔ ∃ f : ℂ ≃ᵢ ℂ, ∀ i, f (sqr i) = sqr (σ i) := by
      intro σ
      constructor
      · intro h
        exact sqr_realise σ ((PL σ).1 h)
      · rintro ⟨f, hf⟩ i j
        have : Complex.normSq (sqr (σ i) - sqr (σ j)) = Complex.normSq (sqr i - sqr j) := by
          rw [← hf, ← hf, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ← dist_eq_norm,
            ← dist_eq_norm, f.dist_eq]
        rw [sqr_normSq, sqr_normSq] at this
        exact_mod_cast this
    have e2 : (c[0, 1, 2, 3] : Perm (Fin 4)) ^ 2 = swap 0 2 * swap 1 3 := by decide
    have e3 : (c[0, 1, 2, 3] : Perm (Fin 4)) ^ 3 = c[0, 3, 2, 1] := by decide
    have e4 : (c[0, 1, 2, 3] : Perm (Fin 4)) * swap 1 3 = swap 0 1 * swap 2 3 := by decide
    have e5 : (c[0, 1, 2, 3] : Perm (Fin 4)) ^ 2 * swap 1 3 = swap 0 2 := by decide
    have e6 : (c[0, 1, 2, 3] : Perm (Fin 4)) ^ 3 * swap 1 3 = swap 0 3 * swap 1 2 := by decide
    have hcard : Nat.card P = 8 := by
      have e : P ≃ L.toFinset := Equiv.subtypeEquivRight fun σ => by
        rw [PL, List.mem_toFinset]
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hL]
      decide
    refine ⟨P, real, ?_, ?_, hcard, ?_, ?_⟩
    · intro σ hσ
      obtain ⟨f, hf⟩ := (real σ).1 hσ
      exact ⟨f, hf, fun g hg => isom_ext sqr sqr_sep g f fun i => by rw [hg, hf]⟩
    · intro r s
      refine ⟨e2, e3, e4, e5, e6, ?_, ?_⟩
      · intro σ
        simp only [r, s]
        rw [e5, e6, e4, e2, e3]
        exact PL σ
      · simp only [r, s]
        rw [e5, e6, e4, e2, e3]
        decide
    · have := P.card_mul_index
      rw [hcard, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at this
      have : 8 * P.index = 24 := this
      omega
    · rw [PL, hL]
      decide

/-! ### Exercise 17 -/

/-- x.grp.permutations.cycles.17.solution -/
theorem cycles17 {G : Type*} [Group G] [Fintype G] [DecidableEq G] (g : G) (m : ℕ)
    (hm : orderOf g = m) :
    (∀ x : G, g⁻¹ * (g * x) = x ∧ g * (g⁻¹ * x) = x) ∧
    (∀ (k : ℤ) (x : G), (Equiv.mulLeft g ^ k) x = g ^ k * x) ∧
    (∀ x y : G, (Equiv.mulLeft g).SameCycle x y ↔ ∃ h ∈ Subgroup.zpowers g, y = h * x) ∧
    (∀ (k : ℕ) (x : G), (Equiv.mulLeft g ^ k) x = x ↔ m ∣ k) ∧
    (∀ x : G, Nat.card {y // (Equiv.mulLeft g).SameCycle x y} = m) ∧
    (2 ≤ m → (Equiv.mulLeft g).cycleType = Multiset.replicate (Fintype.card G / m) m) ∧
    (m = 1 → Equiv.mulLeft g = 1) ∧
    m ∣ Fintype.card G ∧
    (let t : Perm (Fin 3) := c[0, 1, 2]
     ∀ s : Perm (Fin 3), s.IsSwap →
      t * 1 = t ∧ t * t = t ^ 2 ∧ t * t ^ 2 = 1 ∧ t * (t * s) = t ^ 2 * s ∧
      t * (t ^ 2 * s) = s ∧ [1, t, t ^ 2, s, t * s, t ^ 2 * s].Nodup ∧
      ∀ x : Perm (Fin 3), x ∈ [1, t, t ^ 2, s, t * s, t ^ 2 * s]) := by
  have zp : ∀ (k : ℤ) (x : G), (Equiv.mulLeft g ^ k) x = g ^ k * x := by
    intro k x
    rw [Equiv.zpow_mulLeft]; rfl
  have np : ∀ (k : ℕ) (x : G), (Equiv.mulLeft g ^ k) x = x ↔ m ∣ k := by
    intro k x
    rw [Equiv.pow_mulLeft]
    change g ^ k * x = x ↔ _
    rw [mul_eq_right, ← hm, orderOf_dvd_iff_pow_eq_one]
  have same : ∀ x y : G, (Equiv.mulLeft g).SameCycle x y ↔
      ∃ h ∈ Subgroup.zpowers g, y = h * x := by
    intro x y
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨g ^ k, ⟨k, rfl⟩, by rw [← hk, zp]⟩
    · rintro ⟨h, ⟨k, rfl⟩, e⟩
      exact ⟨k, by rw [zp, e]⟩
  have orb : ∀ x : G, Nat.card {y // (Equiv.mulLeft g).SameCycle x y} = m := by
    intro x
    have e : Subgroup.zpowers g ≃ {y // (Equiv.mulLeft g).SameCycle x y} :=
      Equiv.ofBijective (fun h => ⟨h.1 * x, (same _ _).2 ⟨h.1, h.2, rfl⟩⟩)
        ⟨fun a b h => Subtype.ext (mul_right_cancel (congrArg Subtype.val h)),
          fun ⟨y, hy⟩ => by
            obtain ⟨h, hh, rfl⟩ := (same _ _).1 hy
            exact ⟨⟨h, hh⟩, rfl⟩⟩
    rw [← Nat.card_congr e, Nat.card_zpowers, hm]
  have one : m = 1 → Equiv.mulLeft g = 1 := by
    intro h
    rw [← hm, orderOf_eq_one_iff] at h
    ext x; simp [h]
  refine ⟨fun x => ⟨by simp, by simp⟩, zp, same, np, orb, ?_, one,
    hm ▸ orderOf_dvd_card, ?_⟩
  · intro h2
    set σ := Equiv.mulLeft g with hσ
    have supp : σ.supportFinset = Finset.univ := by
      ext x
      simp only [mem_supportFinset_iff, Finset.mem_univ, iff_true]
      intro h
      have := (np 1 x).1 (by simpa using h)
      have := Nat.le_of_dvd one_pos this
      omega
    have all : ∀ n ∈ σ.cycleType, n = m := by
      intro n hn
      rw [cycleType_def, Multiset.mem_map] at hn
      obtain ⟨c, hc, rfl⟩ := hn
      rw [← Finset.mem_def] at hc
      have hcyc := (mem_cycleFactorsFinset_iff.1 hc).1
      obtain ⟨x, hx, -⟩ := id hcyc
      have hx' : x ∈ c.supportFinset := mem_supportFinset_iff.2 hx
      have hco : c = σ.cycleOf x := cycle_is_cycleOf hx' hc
      change c.supportFinset.card = m
      rw [← hcyc.orderOf]
      refine (orderOf_eq_orderOf_iff.2 fun k => ?_).trans hm
      rw [hcyc.pow_eq_one_iff' hx, hco, cycleOf_pow_apply_self, np, ← hm,
        orderOf_dvd_iff_pow_eq_one]
    have rep := Multiset.eq_replicate_card.2 all
    have s := σ.sum_cycleType
    rw [supp, Finset.card_univ, rep, Multiset.sum_replicate, smul_eq_mul] at s
    rw [rep, ← s, Nat.mul_div_cancel _ (by omega : 0 < m)]
  · intro t s hs
    have key : ∀ s : Perm (Fin 3), s.IsSwap →
        (c[0, 1, 2] : Perm (Fin 3)) * 1 = c[0, 1, 2] ∧
        (c[0, 1, 2] : Perm (Fin 3)) * c[0, 1, 2] = c[0, 1, 2] ^ 2 ∧
        (c[0, 1, 2] : Perm (Fin 3)) * c[0, 1, 2] ^ 2 = 1 ∧
        (c[0, 1, 2] : Perm (Fin 3)) * (c[0, 1, 2] * s) = c[0, 1, 2] ^ 2 * s ∧
        (c[0, 1, 2] : Perm (Fin 3)) * (c[0, 1, 2] ^ 2 * s) = s ∧
        [1, c[0, 1, 2], c[0, 1, 2] ^ 2, s, c[0, 1, 2] * s, c[0, 1, 2] ^ 2 * s].Nodup ∧
        ∀ x : Perm (Fin 3), x ∈ [1, c[0, 1, 2], c[0, 1, 2] ^ 2, s, c[0, 1, 2] * s,
          c[0, 1, 2] ^ 2 * s] := by
      unfold Perm.IsSwap
      decide
    exact key s hs

/-! ### Exercise 18 -/

/-- x.grp.permutations.cycles.18.solution -/
theorem cycles18 (X : Type*) [Infinite X] [DecidableEq X] :
    (∃ F : Subgroup (Perm X), (∀ σ, σ ∈ F ↔ {x | σ x ≠ x}.Finite) ∧ F ≠ ⊤) ∧
    (∀ σ : Perm X, {x | σ x ≠ x}.Finite →
      ∃! S : Finset (Perm X), (∀ c ∈ S, c.IsCycle) ∧
        ∃ h : (S : Set (Perm X)).Pairwise Perm.Disjoint,
          S.noncommProd id (h.imp fun _ _ => Perm.Disjoint.commute) = σ) ∧
    (∃ t : Perm X, (∀ x, {y | t.SameCycle x y}.Finite) ∧ ¬ {x | t x ≠ x}.Finite ∧
      ∀ x, t (t x) = x) := by
  have bad : ∃ t : Perm X, ¬ {x | t x ≠ x}.Finite ∧ ∀ x, t (t x) = x := by
    let ι := Infinite.natEmbedding X
    let f : ℕ → ℕ := fun n => if n % 2 = 0 then n + 1 else n - 1
    have inv : Function.Involutive f := by
      intro n
      simp only [f]
      split_ifs <;> omega
    let t : Perm X := (inv.toPerm f).viaEmbedding ι
    have hon : ∀ n, t (ι n) = ι (f n) := fun n => viaEmbedding_apply (inv.toPerm f) ι n
    have off : ∀ x, x ∉ Set.range ι → t x = x := fun x hx => viaEmbedding_apply_of_notMem _ ι x hx
    refine ⟨t, ?_, ?_⟩
    · have sub : Set.range ι ⊆ {x | t x ≠ x} := by
        rintro x ⟨n, rfl⟩ h
        rw [hon] at h
        have := ι.injective h
        simp only [f] at this
        split_ifs at this <;> omega
      exact fun h => Set.infinite_range_of_injective ι.injective (h.subset sub)
    · intro x
      by_cases hx : x ∈ Set.range ι
      · obtain ⟨n, rfl⟩ := hx
        rw [hon, hon, inv]
      · rw [off x hx, off x hx]
  obtain ⟨t, tinf, tinv⟩ := bad
  refine ⟨?_, ?_, ?_⟩
  · let F : Subgroup (Perm X) :=
      { carrier := {σ | {x | σ x ≠ x}.Finite}
        one_mem' := by simp
        mul_mem' := by
          intro a b ha hb
          refine (Set.Finite.union ha hb).subset fun x hx => ?_
          by_contra h
          simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
          exact hx (by rw [Perm.mul_apply, h.2, h.1])
        inv_mem' := by
          intro a ha
          refine Set.Finite.subset ha fun x hx h => hx ?_
          exact Perm.inv_eq_iff_eq.2 h.symm }
    refine ⟨F, fun σ => Iff.rfl, fun h => tinf ?_⟩
    have : t ∈ F := h ▸ Subgroup.mem_top t
    exact this
  · intro σ hσ
    let p : X → Prop := fun x => σ x ≠ x
    have hp : ∀ x, p (σ x) ↔ p x := fun x => not_congr σ.injective.eq_iff
    have : Fintype {x // p x} := hσ.fintype
    let σ' : Perm {x // p x} := σ.subtypePerm hp
    let emb : Perm {x // p x} →* Perm X := ofSubtype
    have embinj : Function.Injective emb := ofSubtype_injective
    have embσ : emb σ' = σ := ofSubtype_subtypePerm hp fun x h => h
    have embin : ∀ (c : Perm {x // p x}) (x) (h : p x), emb c x = c ⟨x, h⟩ :=
      fun c x h => ofSubtype_apply_of_mem c h
    have embout : ∀ (c : Perm {x // p x}) (x), ¬ p x → emb c x = x :=
      fun c x h => ofSubtype_apply_of_not_mem c h
    have cyc : ∀ c : Perm {x // p x}, (emb c).IsCycle ↔ c.IsCycle := by
      intro c
      have sc : ∀ (a b : {x // p x}), (emb c).SameCycle a b ↔ c.SameCycle a b := by
        intro a b
        refine exists_congr fun k => ?_
        rw [← map_zpow, embin _ _ a.2, ← Subtype.ext_iff]
      have mv : ∀ a : {x // p x}, emb c a ≠ a ↔ c a ≠ a := by
        intro a
        rw [embin c a a.2, Ne, Ne, ← Subtype.ext_iff]
      constructor
      · rintro ⟨x, hx, h⟩
        have px : p x := by
          by_contra hn
          exact hx (embout c x (not_not_intro hn))
        refine ⟨⟨x, px⟩, (mv ⟨x, px⟩).1 hx, fun y hy => ?_⟩
        exact (sc ⟨x, px⟩ y).1 (h ((mv y).2 hy))
      · rintro ⟨a, ha, h⟩
        refine ⟨a, (mv a).2 ha, fun y hy => ?_⟩
        have py : p y := by
          by_contra hn
          exact hy (embout c y (not_not_intro hn))
        exact (sc a ⟨y, py⟩).2 (h ((mv ⟨y, py⟩).1 hy))
    have dis : ∀ a b : Perm {x // p x}, (emb a).Disjoint (emb b) ↔ a.Disjoint b := by
      intro a b
      constructor
      · intro h x
        rcases h x with h | h
        · exact Or.inl (Subtype.ext ((embin a x x.2).symm.trans h))
        · exact Or.inr (Subtype.ext ((embin b x x.2).symm.trans h))
      · intro h x
        by_cases hx : p x
        · rcases h ⟨x, hx⟩ with h | h
          · exact Or.inl ((embin a x hx).trans (congrArg Subtype.val h))
          · exact Or.inr ((embin b x hx).trans (congrArg Subtype.val h))
        · exact Or.inl (embout a x hx)
    let Φ : Perm {x // p x} ↪ Perm X := ⟨emb, embinj⟩
    have pd : ∀ T : Finset (Perm {x // p x}),
        (T.map Φ : Set (Perm X)).Pairwise Perm.Disjoint ↔
          (T : Set (Perm {x // p x})).Pairwise Perm.Disjoint := by
      intro T
      rw [Finset.coe_map, Set.InjOn.pairwise_image Φ.injective.injOn]
      exact ⟨fun h => h.imp fun a b h => (dis a b).1 h, fun h => h.imp fun a b h => (dis a b).2 h⟩
    have prod : ∀ (T : Finset (Perm {x // p x}))
        (h : (T : Set (Perm {x // p x})).Pairwise Commute)
        (h' : (T.map Φ : Set (Perm X)).Pairwise (fun a b => Commute (id a) (id b))),
        (T.map Φ).noncommProd id h' = emb (T.noncommProd id h) := by
      intro T h h'
      rw [Finset.map_noncommProd]
      unfold Finset.noncommProd
      congr 1
      rw [Finset.map_val, Multiset.map_map]
      rfl
    classical
    obtain ⟨S0c, S0d, S0p⟩ :=
      (cycleFactorsFinset_eq_finset (σ := σ') (s := σ'.cycleFactorsFinset)).1 rfl
    refine ⟨σ'.cycleFactorsFinset.map Φ, ⟨?_, (pd _).2 S0d, ?_⟩, ?_⟩
    · intro c hc
      obtain ⟨d, hd, rfl⟩ := Finset.mem_map.1 hc
      exact (cyc d).2 (S0c d hd)
    · rw [prod _ (S0d.imp fun _ _ => Perm.Disjoint.commute), S0p, embσ]
    · rintro S ⟨Sc, Sd, Sp⟩
      have lift : ∀ c ∈ S, c ∈ Set.range emb := by
        intro c hc
        have agree : ∀ x, c x ≠ x → σ x = c x := by
          intro x hx
          rw [← Sp]
          have e := Finset.mul_noncommProd_erase S hc id
            (Sd.imp fun _ _ => Perm.Disjoint.commute)
          have d : c.Disjoint ((S.erase c).noncommProd id
              ((Sd.imp fun _ _ => Perm.Disjoint.commute).mono (by simp))) := by
            refine Finset.noncommProd_induction (S.erase c) id _ (fun y => c.Disjoint y)
              (fun _ _ h1 h2 => h1.mul_right h2) (Perm.disjoint_one_right c) fun y hy => ?_
            exact Sd hc (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm
          have e' := e
          rw [← e']
          rcases d x with h | h
          · exact absurd h hx
          · simp only [id_eq] at h ⊢
            rw [d.commute.eq, Perm.mul_apply]
            rcases d (c x) with h' | h'
            · exact absurd (c.injective h') hx
            · exact h'
        have m : ∀ x, c x ≠ x → p x := fun x hx h => hx (by rw [← agree x hx, h])
        have inv : ∀ x, p (c x) ↔ p x := by
          intro x
          by_cases hx : c x = x
          · rw [hx]
          · exact iff_of_true (m _ (fun h => hx (c.injective h))) (m x hx)
        exact ⟨c.subtypePerm inv, ofSubtype_subtypePerm inv m⟩
      have : ∃ T : Finset (Perm {x // p x}), S = T.map Φ := by
        refine ⟨S.preimage emb embinj.injOn, ?_⟩
        ext c
        simp only [Finset.mem_map, Finset.mem_preimage, Φ, Function.Embedding.coeFn_mk]
        constructor
        · intro hc
          obtain ⟨d, rfl⟩ := lift c hc
          exact ⟨d, hc, rfl⟩
        · rintro ⟨d, hd, rfl⟩
          exact hd
      obtain ⟨T, rfl⟩ := this
      congr 1
      symm
      rw [cycleFactorsFinset_eq_finset]
      have Td := (pd T).1 Sd
      refine ⟨fun d hd => (cyc d).1 (Sc _ (Finset.mem_map_of_mem Φ hd)), Td, ?_⟩
      apply embinj
      rw [embσ, ← prod T (Td.imp fun _ _ => Perm.Disjoint.commute)
        (Sd.imp fun _ _ => Perm.Disjoint.commute)]
      exact Sp
  · refine ⟨t, fun x => ?_, tinf, tinv⟩
    refine (Set.toFinite ({x, t x} : Set X)).subset fun y hy => ?_
    obtain ⟨k, hk⟩ := hy
    have t2 : t ^ (2 : ℤ) = 1 := by
      rw [zpow_two]; ext z; exact tinv z
    have : t ^ k = 1 ∨ t ^ k = t := by
      obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' k
      · left; rw [zpow_mul, t2, one_zpow]
      · right; rw [zpow_add, zpow_mul, t2, one_zpow, one_mul, zpow_one]
    rcases this with h | h <;> rw [h] at hk
    · exact Or.inl hk.symm
    · exact Or.inr hk.symm

/-! ### Exercise 19 -/

/-- Cards taken alternately from two halves, the first half first. -/
def interleave {α : Type*} : List α → List α → List α
  | a :: as, b :: bs => a :: b :: interleave as bs
  | _, _ => []

def outShuffle {α : Type*} (m : ℕ) (d : List α) : List α := interleave (d.take m) (d.drop m)
def inShuffle {α : Type*} (m : ℕ) (d : List α) : List α := interleave (d.drop m) (d.take m)

/-- New position of the card in position `i`, positions `0, …, 2m-1`. -/
def outPos (m i : ℕ) : ℕ := if i < m then 2 * i else 2 * (i - m) + 1
/-- New position of the card in position `i`, positions `1, …, 2m` (and `0 ↦ 0`). -/
def inPos (m i : ℕ) : ℕ := if i ≤ m then 2 * i else 2 * (i - m) - 1

lemma interleave_get {α : Type*} (a b : List α) (h : a.length = b.length) (k : ℕ) :
    (interleave a b)[2 * k]? = a[k]? ∧ (interleave a b)[2 * k + 1]? = b[k]? := by
  induction a generalizing b k with
  | nil =>
      have : b = [] := by cases b <;> simp_all
      subst this; simp [interleave]
  | cons x xs ih =>
      cases b with
      | nil => simp at h
      | cons y ys =>
          cases k with
          | zero => simp [interleave]
          | succ k =>
              have := ih ys (by simpa using h) k
              simpa [interleave, Nat.mul_add] using this

lemma out_get {α : Type*} (m : ℕ) (d : List α) (hd : d.length = 2 * m) (i : ℕ) (hi : i < 2 * m) :
    (outShuffle m d)[outPos m i]? = d[i]? := by
  have hl : (d.take m).length = (d.drop m).length := by simp; omega
  unfold outShuffle outPos
  split_ifs with h
  · rw [(interleave_get _ _ hl i).1, List.getElem?_take_of_lt h]
  · rw [(interleave_get _ _ hl (i - m)).2, List.getElem?_drop, show m + (i - m) = i by omega]

lemma in_get {α : Type*} (m : ℕ) (d : List α) (hd : d.length = 2 * m) (i : ℕ) (h1 : 1 ≤ i)
    (hi : i ≤ 2 * m) : (inShuffle m d)[inPos m i - 1]? = d[i - 1]? := by
  have hl : (d.drop m).length = (d.take m).length := by simp; omega
  unfold inShuffle inPos
  split_ifs with h
  · rw [show 2 * i - 1 = 2 * (i - 1) + 1 by omega, (interleave_get _ _ hl (i - 1)).2,
      List.getElem?_take_of_lt (by omega)]
  · rw [show 2 * (i - m) - 1 - 1 = 2 * (i - m - 1) by omega,
      (interleave_get _ _ hl (i - m - 1)).1, List.getElem?_drop,
      show m + (i - m - 1) = i - 1 by omega]

lemma outPos_mod (m i : ℕ) (hi : i < 2 * m - 1) : outPos m i = 2 * i % (2 * m - 1) := by
  unfold outPos
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

lemma inPos_mod (m i : ℕ) (hi : i ≤ 2 * m) : inPos m i = 2 * i % (2 * m + 1) := by
  unfold inPos
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

set_option maxRecDepth 20000 in
/-- x.grp.permutations.cycles.19.solution -/
theorem cycles19 :
    (∀ (α : Type*) (m : ℕ) (d : List α), 1 ≤ m → d.length = 2 * m →
      (∀ i, i ≤ 2 * m - 2 → (outShuffle m d)[2 * i % (2 * m - 1)]? = d[i]?) ∧
      (outShuffle m d)[2 * m - 1]? = d[2 * m - 1]? ∧
      (∀ i, 1 ≤ i → i ≤ 2 * m → (inShuffle m d)[2 * i % (2 * m + 1) - 1]? = d[i - 1]?)) ∧
    ((∀ x : Fin 6, ((c[1, 2, 4, 3] : Perm (Fin 6)) x).val = outPos 3 x.val) ∧
     (∀ x : Fin 7, ((c[1, 2, 4] * c[3, 6, 5] : Perm (Fin 7)) x).val = inPos 3 x.val) ∧
     (∀ x : Fin 8, ((c[1, 2, 4] * c[3, 6, 5] : Perm (Fin 8)) x).val = outPos 4 x.val) ∧
     (∀ x : Fin 9, ((c[1, 2, 4, 8, 7, 5] * c[3, 6] : Perm (Fin 9)) x).val = inPos 4 x.val) ∧
     (∀ x : Fin 10, ((c[1, 2, 4, 8, 7, 5] * c[3, 6] : Perm (Fin 10)) x).val = outPos 5 x.val) ∧
     (∀ x : Fin 11, ((c[1, 2, 4, 8, 5, 10, 9, 7, 3, 6] : Perm (Fin 11)) x).val = inPos 5 x.val)) ∧
    (∀ m : ℕ, (∀ i, 1 ≤ i → i ≤ 2 * m → outPos (m + 1) i = inPos m i) ∧
      outPos (m + 1) 0 = 0 ∧ outPos (m + 1) (2 * m + 1) = 2 * m + 1) ∧
    (∀ M : ℕ,
      (∀ k x : ℕ, (fun y => 2 * y % M)^[k] (x % M) = 2 ^ k * x % M) ∧
      (∀ k x : ℕ, x.Coprime M → (2 ^ k * x ≡ x [MOD M] ↔ 2 ^ k ≡ 1 [MOD M])) ∧
      (1 < M → ∀ x, x < M → x.Coprime M →
        minimalPeriod (fun y => 2 * y % M) x = minimalPeriod (fun y => 2 * y % M) 1)) ∧
    ((fun y => 2 * y % 9)^[2] 3 = 3 ∧ (fun y => 2 * y % 9)^[6] 1 = 1 ∧
      (∀ k ∈ Finset.Ioo 0 6, (fun y => 2 * y % 9)^[k] 1 ≠ 1)) ∧
    (orderOf (c[1, 2, 4] * c[3, 6, 5] : Perm (Fin 8)) = 3 ∧
     orderOf (c[1, 2, 4, 8, 7, 5] * c[3, 6] : Perm (Fin 9)) = 6) ∧
    (IsLeast {k | 0 < k ∧ 2 ^ k % 51 = 1} 8 ∧
     IsLeast {k | 0 < k ∧ ∀ i < 52, (outPos 26)^[k] i = i} 8) := by
  refine ⟨?_, ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩, ?_, ?_,
    by decide, ?_, ?_⟩
  · intro α m d hm hd
    refine ⟨fun i hi => ?_, ?_, fun i h1 hi => ?_⟩
    · rw [← outPos_mod m i (by omega)]
      exact out_get m d hd i (by omega)
    · have := out_get m d hd (2 * m - 1) (by omega)
      rwa [show outPos m (2 * m - 1) = 2 * m - 1 by unfold outPos; split_ifs <;> omega] at this
    · rw [← inPos_mod m i hi]
      exact in_get m d hd i h1 hi
  · intro m
    refine ⟨fun i h1 hi => ?_, by simp [outPos], ?_⟩
    · unfold outPos inPos; split_ifs <;> omega
    · unfold outPos; split_ifs <;> omega
  · intro M
    have it : ∀ k x : ℕ, (fun y => 2 * y % M)^[k] (x % M) = 2 ^ k * x % M := by
      intro k x
      induction k with
      | zero => simp
      | succ k ih =>
          rw [iterate_succ_apply', ih, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, pow_succ']
          ring_nf
    have cop : ∀ k x : ℕ, x.Coprime M → (2 ^ k * x ≡ x [MOD M] ↔ 2 ^ k ≡ 1 [MOD M]) := by
      intro k x hx
      constructor
      · intro h
        refine Nat.ModEq.cancel_right_of_coprime (Nat.Coprime.symm hx) ?_
        rwa [one_mul]
      · intro h
        simpa using h.mul_right x
    refine ⟨it, cop, fun hM x hx hc => ?_⟩
    apply minimalPeriod_eq_minimalPeriod_iff.2
    intro k
    unfold IsPeriodicPt IsFixedPt
    have a := it k x
    have b := it k 1
    rw [Nat.mod_eq_of_lt hx] at a
    rw [Nat.mod_eq_of_lt hM, mul_one] at b
    rw [a, b]
    have e1 : (2 ^ k * x % M = x) ↔ (2 ^ k * x ≡ x [MOD M]) := by
      unfold Nat.ModEq; rw [Nat.mod_eq_of_lt hx]
    have e2 : (2 ^ k % M = 1) ↔ (2 ^ k ≡ 1 [MOD M]) := by
      unfold Nat.ModEq; rw [Nat.mod_eq_of_lt hM]
    rw [e1, e2, cop k x hc]
  · constructor
    · rw [orderOf_eq_iff (by omega)]
      decide
    · rw [orderOf_eq_iff (by omega)]
      decide
  · constructor
    · refine ⟨by decide, fun k ⟨hk, h⟩ => ?_⟩
      by_contra hn
      have : ∀ j < 8, 0 < j → 2 ^ j % 51 ≠ 1 := by decide
      exact this k (by omega) hk h
    · refine ⟨by decide, fun k ⟨hk, h⟩ => ?_⟩
      by_contra hn
      have : ∀ j < 8, 0 < j → ¬ ∀ i < 52, (outPos 26)^[j] i = i := by decide
      exact this k (by omega) hk h

/-! ### Exercise 20 -/

section Twenty

variable (n : ℕ) [NeZero n]

/-- The number of permutations in which the point `0` lies in a cycle of length `k`. -/
noncomputable def N (k : ℕ) : ℕ := Nat.card {σ : Perm (Fin n) // minimalPeriod σ 0 = k}

lemma period_bounds (σ : Perm (Fin n)) :
    0 < minimalPeriod σ 0 ∧ minimalPeriod σ 0 ≤ n := by
  have hp : 0 < minimalPeriod σ 0 :=
    minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts 0)
  refine ⟨hp, ?_⟩
  have : Function.Injective (fun i : Fin (minimalPeriod σ 0) => σ^[i] 0) := fun a b h =>
    Fin.ext (iterate_injOn_Iio_minimalPeriod a.2 b.2 h)
  simpa using Fintype.card_le_of_injective _ this

omit [NeZero n] in
lemma iterate_of_cyc (σ : Perm (Fin n)) (k : ℕ) [NeZero k] (v : Fin k → Fin n)
    (h : ∀ i, σ (v i) = v (finRotate k i)) (j : ℕ) : σ^[j] (v 0) = v (Fin.ofNat k j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [iterate_succ_apply', ih, h, finRotate_apply]
      congr 1
      ext
      simp [Fin.val_add, Nat.add_mod]

lemma count_k (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) : N n k = (n - 1)! := by
  have : NeZero k := ⟨by omega⟩
  let V := {v : Fin k ↪ Fin n // v 0 = 0}
  let Fib : V → Type := fun v => {σ : Perm (Fin n) // ∀ i, σ (v.1 i) = v.1 (finRotate k i)}
  have per : ∀ (v : V) (σ : Fib v), minimalPeriod σ.1 0 = k ∧ ∀ i : Fin k, σ.1^[i] 0 = v.1 i := by
    intro v σ
    have it : ∀ j, σ.1^[j] 0 = v.1 (Fin.ofNat k j) := by
      intro j
      have := iterate_of_cyc n σ.1 k v.1 σ.2 j
      rwa [v.2] at this
    have itv : ∀ i : Fin k, σ.1^[i] 0 = v.1 i := by
      intro i
      rw [it]; congr 1; ext; simp [Nat.mod_eq_of_lt i.2]
    refine ⟨?_, itv⟩
    have per : IsPeriodicPt σ.1 k 0 := by
      change σ.1^[k] 0 = 0
      exact (it k).trans (by rw [show Fin.ofNat k k = 0 by ext; simp]; exact v.2)
    have le := per.minimalPeriod_le (by omega)
    have pos := (period_bounds n σ.1).1
    by_contra hne
    have lt : minimalPeriod σ.1 0 < k := by omega
    have := itv ⟨_, lt⟩
    rw [iterate_minimalPeriod] at this
    have := congrArg Fin.val (v.1.injective (v.2.trans this))
    simp at this
    omega
  have e : (Σ v : V, Fib v) ≃ {σ : Perm (Fin n) // minimalPeriod σ 0 = k} := by
    refine Equiv.ofBijective (fun p => ⟨p.2.1, (per p.1 p.2).1⟩) ⟨?_, ?_⟩
    · rintro ⟨v, σ⟩ ⟨w, τ⟩ h
      have h' : σ.1 = τ.1 := congrArg Subtype.val h
      have : v = w := by
        apply Subtype.ext
        ext1 i
        rw [← (per v σ).2 i, ← (per w τ).2 i, h']
      subst this
      have : σ = τ := Subtype.ext h'
      rw [this]
    · rintro ⟨σ, hσ⟩
      let v : Fin k ↪ Fin n := ⟨fun i => σ^[i] 0, fun a b h =>
        Fin.ext (iterate_injOn_Iio_minimalPeriod (show a.1 < _ by rw [hσ]; exact a.2)
          (show b.1 < _ by rw [hσ]; exact b.2) h)⟩
      have v0 : v 0 = 0 := rfl
      have cyc : ∀ i, σ (v i) = v (finRotate k i) := by
        intro i
        change σ (σ^[i] 0) = σ^[(finRotate k i : ℕ)] 0
        rw [← iterate_succ_apply' σ, finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
        have := iterate_mod_minimalPeriod_eq (f := σ) (x := 0) (n := i.1 + 1)
        rw [hσ] at this
        exact this.symm
      exact ⟨⟨⟨v, v0⟩, ⟨σ, cyc⟩⟩, rfl⟩
  have fibc : ∀ v : V, Nat.card (Fib v) = (n - k)! := by
    intro v
    let σ0 : Perm (Fin n) := (finRotate k).viaFintypeEmbedding v.1
    have h0 : ∀ i, σ0 (v.1 i) = v.1 (finRotate k i) := fun i =>
      viaFintypeEmbedding_apply_image _ _ _
    have e' : {τ : Perm (Fin n) // ∀ a ∈ Finset.univ.map v.1, τ a = a} ≃ Fib v := by
      refine (Equiv.mulLeft σ0).subtypeEquiv fun τ => ?_
      simp only [Finset.mem_map, Finset.mem_univ, true_and, forall_exists_index,
        forall_apply_eq_imp_iff, Equiv.coe_mulLeft, Perm.mul_apply]
      constructor
      · intro h i
        rw [h, h0]
      · intro h i
        exact σ0.injective ((h i).trans (h0 i).symm)
    rw [← Nat.card_congr e', card_fix, Finset.card_map, Finset.card_univ, Fintype.card_fin,
      Fintype.card_fin]
  have Vc : Nat.card V = (n - 1).descFactorial (k - 1) := by
    have eqv : ∀ a : Fin n, {v : Fin k ↪ Fin n // v 0 = a} ≃ V := by
      intro a
      refine (Equiv.embeddingCongr (Equiv.refl _) (swap a 0)).subtypeEquiv fun v => ?_
      change v 0 = a ↔ swap a 0 (v 0) = 0
      rw [swap_apply_eq_iff, swap_apply_right]
    have total : Nat.card (Fin k ↪ Fin n) = n * Nat.card V := by
      rw [Nat.card_congr (Equiv.sigmaFiberEquiv (fun v : Fin k ↪ Fin n => v 0)).symm,
        Nat.card_sigma, Finset.sum_congr rfl (fun a _ => Nat.card_congr (eqv a))]
      simp
    rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin,
      Fintype.card_fin] at total
    have : n.descFactorial k = n * (n - 1).descFactorial (k - 1) := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
      rw [Nat.succ_descFactorial_succ]; simp
    rw [this] at total
    exact (Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) total).symm
  unfold N
  rw [← Nat.card_congr e, Nat.card_sigma, Finset.sum_congr rfl (fun v _ => fibc v),
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, Vc, smul_eq_mul, mul_comm,
    show n - k = n - 1 - (k - 1) by omega]
  exact Nat.factorial_mul_descFactorial (by omega)

lemma sum_N : ∑ k ∈ Finset.Icc 1 n, N n k = n ! := by
  have : ∑ k ∈ Finset.Icc 1 n, N n k = n * (n - 1)! := by
    rw [Finset.sum_congr rfl (fun k hk => count_k n k (Finset.mem_Icc.1 hk).1
      (Finset.mem_Icc.1 hk).2)]
    simp
  rw [this, Nat.mul_factorial_pred (NeZero.ne n)]

lemma half (b : Fin n) (hb : b ≠ 0) :
    2 * Nat.card {σ : Perm (Fin n) // σ.SameCycle 0 b} = n ! := by
  classical
  have each : ∀ c : Fin n, c ≠ 0 → Nat.card {σ : Perm (Fin n) // σ.SameCycle 0 c}
      = Nat.card {σ : Perm (Fin n) // σ.SameCycle 0 b} := by
    intro c hc
    refine Nat.card_congr ((MulAut.conj (swap b c)).toEquiv.subtypeEquiv fun σ => ?_).symm
    change σ.SameCycle 0 b ↔ (swap b c * σ * (swap b c)⁻¹).SameCycle 0 c
    rw [sameCycle_conj, swap_inv, swap_apply_of_ne_of_ne hb.symm hc.symm, swap_apply_right]
  have per : ∀ σ : Perm (Fin n),
      (Finset.univ.filter fun c => c ≠ 0 ∧ σ.SameCycle 0 c).card = minimalPeriod σ 0 - 1 := by
    intro σ
    have orb : (Finset.univ.filter fun c => σ.SameCycle 0 c)
        = (Finset.range (minimalPeriod σ 0)).image (fun i => σ^[i] 0) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_range]
      constructor
      · intro h
        obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
        refine ⟨i % minimalPeriod σ 0, Nat.mod_lt _ (period_bounds n σ).1, ?_⟩
        rw [iterate_mod_minimalPeriod_eq, ← hi, Perm.coe_pow]
      · rintro ⟨i, -, rfl⟩
        rw [← Perm.coe_pow]
        exact sameCycle_pow_right.2 (SameCycle.refl _ _)
    have c : (Finset.univ.filter fun c => σ.SameCycle 0 c).card = minimalPeriod σ 0 := by
      rw [orb, Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb h
      exact iterate_injOn_Iio_minimalPeriod (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) h
    have : (Finset.univ.filter fun c => c ≠ 0 ∧ σ.SameCycle 0 c)
        = (Finset.univ.filter fun c => σ.SameCycle 0 c).erase 0 := by
      ext x; simp
    rw [this, Finset.card_erase_of_mem, c]
    simp [SameCycle.refl]
  have double : ∑ c ∈ Finset.univ.erase (0 : Fin n),
        Nat.card {σ : Perm (Fin n) // σ.SameCycle 0 c}
      = ∑ σ : Perm (Fin n), (minimalPeriod σ 0 - 1) := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, ← per, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.filter_ne', Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : c = 0 <;> simp [h]
  have byk : ∑ σ : Perm (Fin n), (minimalPeriod σ 0 - 1)
      = (∑ j ∈ Finset.range n, j) * (n - 1)! := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 n)
      (g := fun σ : Perm (Fin n) => minimalPeriod σ 0)
      (fun σ _ => Finset.mem_Icc.2 (period_bounds n σ))]
    have : ∀ k ∈ Finset.Icc 1 n,
        ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) => minimalPeriod σ 0 = k),
          (minimalPeriod σ 0 - 1) = (k - 1) * (n - 1)! := by
      intro k hk
      rw [Finset.sum_congr rfl (g := fun _ => k - 1) (fun σ hσ => by
        rw [(Finset.mem_filter.1 hσ).2]), Finset.sum_const, smul_eq_mul, mul_comm,
        ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      congr 1
      exact count_k n k (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul]
    congr 1
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp
  rw [Finset.sum_congr rfl (fun c hc => each c (Finset.ne_of_mem_erase hc)), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    byk] at double
  have n2 : 2 ≤ n := by
    have h1 := b.2
    have h2 : b.val ≠ 0 := fun h => hb (Fin.ext (by simpa using h))
    omega
  have g := Finset.sum_range_id_mul_two n
  have f := Nat.mul_factorial_pred (NeZero.ne n)
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < n - 1)
  calc (n - 1) * (2 * Nat.card {σ : Perm (Fin n) // σ.SameCycle 0 b})
      = 2 * ((n - 1) * Nat.card {σ : Perm (Fin n) // σ.SameCycle 0 b}) := by ring
    _ = ((∑ j ∈ Finset.range n, j) * 2) * (n - 1)! := by rw [double]; ring
    _ = (n - 1) * (n * (n - 1)!) := by rw [g]; ring
    _ = (n - 1) * n ! := by rw [f]

end Twenty

/-- x.grp.permutations.cycles.20.solution -/
theorem cycles20 :
    (N 3 1 = 2 ∧ N 3 2 = 2 ∧ N 3 3 = 2 ∧ N 4 1 = 6 ∧ N 4 2 = 6 ∧ N 4 3 = 6 ∧ N 4 4 = 6) ∧
    ((∀ σ : Perm (Fin 3), σ 0 = 0 ↔ σ ∈ [1, swap 1 2]) ∧
     (∀ σ : Perm (Fin 3), σ 0 ≠ 0 ∧ σ (σ 0) = 0 ↔ σ ∈ [swap 0 1, swap 0 2]) ∧
     (∀ σ : Perm (Fin 3), σ (σ 0) ≠ 0 ∧ σ (σ (σ 0)) = 0 ↔ σ ∈ [c[0, 1, 2], c[0, 2, 1]])) ∧
    ((Finset.univ.filter fun σ : Perm (Fin 4) => σ 0 = 0 ∧ σ = 1).card = 1 ∧
     (Finset.univ.filter fun σ : Perm (Fin 4) => σ 0 = 0 ∧ σ.supportFinset.card = 2).card = 3 ∧
     (Finset.univ.filter fun σ : Perm (Fin 4) => σ 0 = 0 ∧ σ.supportFinset.card = 3).card = 2 ∧
     (Finset.univ.filter fun σ : Perm (Fin 4) =>
        σ 0 ≠ 0 ∧ σ (σ 0) = 0 ∧ σ.supportFinset.card = 2).card = 3 ∧
     (Finset.univ.filter fun σ : Perm (Fin 4) =>
        σ 0 ≠ 0 ∧ σ (σ 0) = 0 ∧ σ.supportFinset.card = 4 ∧ σ * σ = 1).card = 3 ∧
     (Finset.univ.filter fun σ : Perm (Fin 4) =>
        σ (σ 0) ≠ 0 ∧ σ (σ (σ 0)) = 0 ∧ σ.supportFinset.card = 3).card = 6 ∧
     (Finset.univ.filter fun σ : Perm (Fin 4) =>
        σ 0 ≠ 0 ∧ σ (σ 0) ≠ 0 ∧ σ (σ (σ 0)) ≠ 0).card = 6) ∧
    (∀ (n : ℕ) [NeZero n],
      (∀ k, 1 ≤ k → k ≤ n → N n k = (n - 1)!) ∧
      ∑ k ∈ Finset.Icc 1 n, N n k = n ! ∧
      (∀ k, 1 ≤ k → k ≤ n → (N n k : ℚ) / n ! = 1 / n) ∧
      (N n n : ℚ) / n ! = 1 / n ∧
      (Nat.card {σ : Perm (Fin n) // σ 0 = 0} : ℚ) / n ! = 1 / n ∧
      (∀ b : Fin n, b ≠ 0 →
        (Nat.card {σ : Perm (Fin n) // σ.SameCycle 0 b} : ℚ) / n ! = 1 / 2)) := by
  have prob : ∀ (n : ℕ) [NeZero n], ∀ k, 1 ≤ k → k ≤ n → (N n k : ℚ) / n ! = 1 / n := by
    intro n _ k h1 h2
    rw [count_k n k h1 h2, ← Nat.mul_factorial_pred (NeZero.ne n), Nat.cast_mul]
    have : ((n - 1)! : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have : (n : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne n
    field_simp
  refine ⟨?_, ⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact (count_k _ _ (by omega) (by omega)).trans (by decide)
  · intro n _
    have n1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
    refine ⟨count_k n, sum_N n, prob n, prob n n n1 le_rfl, ?_, ?_⟩
    · have e : Nat.card {σ : Perm (Fin n) // σ 0 = 0} = N n 1 :=
        Nat.card_congr (Equiv.subtypeEquivRight fun σ => by
          rw [minimalPeriod_eq_one_iff_isFixedPt]; rfl)
      rw [e]
      exact prob n 1 le_rfl n1
    · intro b hb
      have h := half n b hb
      have h' : (2 : ℚ) * Nat.card {σ : Perm (Fin n) // σ.SameCycle 0 b} = n ! := by
        exact_mod_cast h
      have : (n ! : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      rw [div_eq_iff this]
      linear_combination h' / 2

end Arche.Lessons.Sol.L3.B40
