import Mathlib

/-!
Certificates for eight worked solutions and witnesses (batch B01).
-/

namespace Arche.Lessons.Sol.First.B01

/-- x.grp.foundations.cyclic-groups.11.solution -/
theorem cyclic_groups_11 :
    (∀ (G : Type*) [Group G] (a b : G), Commute a b → ∀ k : ℕ, (a * b) ^ k = a ^ k * b ^ k) ∧
    (∀ (G : Type*) [Group G] (a b : G), Commute a b → a ^ 2 = 1 → b ^ 2 = 1 →
      (a * b) ^ 2 = 1 ∧ orderOf (a * b) ∣ 2 ∧ orderOf (a * b) ≠ 4) ∧
    (∀ (G : Type*) [Group G] (a b : G), Commute a b → Nat.Coprime (orderOf a) (orderOf b) →
      orderOf (a * b) = orderOf a * orderOf b) ∧
    (∃ a b : Multiplicative (ZMod 2 × ZMod 2),
      Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 ∧
      ¬ IsCyclic (Multiplicative (ZMod 2 × ZMod 2)) ∧
      a ≠ 1 ∧ b ≠ 1 ∧ b ≠ a ∧ orderOf a = 2 ∧ orderOf b = 2 ∧ orderOf (a * b) = 2 ∧
      (∀ g : Multiplicative (ZMod 2 × ZMod 2), g ≠ 1 → orderOf g = 2)) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 4 → ∀ g : G, g ≠ 1 → orderOf g = 2 ∨ orderOf g = 4) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 4 → ∀ g : G, orderOf g = 4 →
      Subgroup.zpowers g = ⊤) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 4 → (∀ g : G, g ≠ 1 → orderOf g = 2) →
      Nonempty (G ≃* Multiplicative (ZMod 2 × ZMod 2))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G _ a b h k
    exact h.mul_pow k
  · intro G _ a b h ha hb
    have h2 : (a * b) ^ 2 = 1 := by rw [h.mul_pow, ha, hb, one_mul]
    have hd := orderOf_dvd_of_pow_eq_one h2
    refine ⟨h2, hd, fun h4 => ?_⟩
    rw [h4] at hd
    exact absurd hd (by decide)
  · intro G _ a b h hc
    exact h.orderOf_mul_eq_mul_orderOf_of_coprime hc
  · have h2 : ∀ g : Multiplicative (ZMod 2 × ZMod 2), g ≠ 1 → orderOf g = 2 := by
      intro g hg
      exact orderOf_eq_prime ((by decide : ∀ g : Multiplicative (ZMod 2 × ZMod 2), g ^ 2 = 1) g) hg
    have hc : Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by
      rw [Nat.card_eq_fintype_card]; rfl
    refine ⟨Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1), hc, ?_, by decide, by decide,
      by decide, h2 _ (by decide), h2 _ (by decide), h2 _ (by decide), h2⟩
    intro hcyc
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Multiplicative (ZMod 2 × ZMod 2))
    rw [hc] at hg
    have : g ≠ 1 := by
      rintro rfl
      simp at hg
    rw [h2 g this] at hg
    omega
  · intro G _ hG g hg
    have hd : orderOf g ∣ 2 ^ 2 := by
      have := orderOf_dvd_natCard g
      rwa [hG] at this
    obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
    interval_cases k
    · exact absurd (orderOf_eq_one_iff.1 (by simpa using he)) hg
    · exact Or.inl (by simpa using he)
    · exact Or.inr (by simpa using he)
  · intro G _ hG g hg
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hg, hG]
  · intro G _ hG h
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (by omega)
    have h1 : IsKleinFour G := ⟨hG, (Monoid.exponent_eq_prime_iff Nat.prime_two).2 h⟩
    have h2 : IsKleinFour (Multiplicative (ZMod 2 × ZMod 2)) := by
      have : Nontrivial (Multiplicative (ZMod 2 × ZMod 2)) := ⟨⟨Multiplicative.ofAdd (1, 0), 1, by decide⟩⟩
      refine ⟨by rw [Nat.card_eq_fintype_card]; rfl,
        (Monoid.exponent_eq_prime_iff Nat.prime_two).2 fun g hg => ?_⟩
      exact orderOf_eq_prime ((by decide : ∀ g : Multiplicative (ZMod 2 × ZMod 2), g ^ 2 = 1) g) hg
    exact IsKleinFour.nonempty_mulEquiv

/-- The order in which the witness to the converse of Zorn lives. -/
inductive ZP where
  | nat (k : ℕ)
  | top (n : ℕ)

namespace ZP

/-- The order relation of the witness. -/
def le : ZP → ZP → Prop
  | nat j, nat k => j ≤ k
  | nat k, top n => k ≤ n
  | top m, top n => m = n
  | top _, nat _ => False

instance : PartialOrder ZP where
  le := le
  le_refl a := by cases a <;> simp [le]
  le_trans a b c h1 h2 := by
    cases a <;> cases b <;> cases c <;> simp only [le] at * <;> omega
  le_antisymm a b h1 h2 := by
    cases a <;> cases b <;> simp only [le] at *
    · exact congrArg _ (le_antisymm h1 h2)
    · exact congrArg _ h1

end ZP

/-- grp.order.false-converse-of-zorn.witness -/
theorem converse_of_zorn_false :
    (∀ n, IsMax (ZP.top n)) ∧
    (∀ x : ZP, ∃ m, x ≤ m ∧ IsMax m) ∧
    IsChain (· ≤ ·) (Set.range ZP.nat) ∧
    ¬ BddAbove (Set.range ZP.nat) ∧
    ¬ (∀ (P : Type) [PartialOrder P], (∀ x : P, ∃ m, x ≤ m ∧ IsMax m) →
      ∀ c : Set P, IsChain (· ≤ ·) c → BddAbove c) := by
  have hmax : ∀ n, IsMax (ZP.top n) := by
    intro n b h
    cases b with
    | nat k => exact False.elim h
    | top m =>
      have : n = m := h
      subst this
      exact le_refl _
  have hbelow : ∀ x : ZP, ∃ m, x ≤ m ∧ IsMax m := by
    intro x
    cases x with
    | nat k => exact ⟨ZP.top k, (le_refl k : k ≤ k), hmax k⟩
    | top n => exact ⟨ZP.top n, le_refl _, hmax n⟩
  have hchain : IsChain (· ≤ ·) (Set.range ZP.nat) := by
    rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ _
    exact (le_total j k : j ≤ k ∨ k ≤ j)
  have hnb : ¬ BddAbove (Set.range ZP.nat) := by
    rintro ⟨u, hu⟩
    cases u with
    | nat k =>
      have : k + 1 ≤ k := hu ⟨k + 1, rfl⟩
      omega
    | top n =>
      have : n + 1 ≤ n := hu ⟨n + 1, rfl⟩
      omega
  exact ⟨hmax, hbelow, hchain, hnb, fun h => hnb (h ZP hbelow _ hchain)⟩

/-! ### Signs and cycles -/

open Equiv Equiv.Perm Polynomial

/-- The number of cycles of a permutation, fixed points included. -/
noncomputable def cyc {α : Type*} (σ : Perm α) : ℕ :=
  Nat.card (Quotient (SameCycle.setoid σ))

private lemma sameCycle_of_step {α β : Type*} [Finite α] (τ : Perm α) (e : Perm β) (f : α → β)
    (h : ∀ x, e.SameCycle (f x) (f (τ x))) {x y : α} (hxy : τ.SameCycle x y) :
    e.SameCycle (f x) (f y) := by
  obtain ⟨k, rfl⟩ := hxy.exists_nat_pow_eq
  induction k with
  | zero => exact SameCycle.refl _ _
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply]
    exact (ih ⟨k, by simp⟩).trans (h _)

private lemma sameCycle_lift {α β : Type*} [Finite β] (τ : Perm α) (e : Perm β) (g : β → α)
    (h : ∀ a, τ.SameCycle (g a) (g (e a))) {a b : β} (hab : e.SameCycle a b) :
    τ.SameCycle (g a) (g b) := by
  obtain ⟨k, rfl⟩ := hab.exists_nat_pow_eq
  induction k with
  | zero => exact SameCycle.refl _ _
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply]
    exact (ih ⟨k, by simp⟩).trans (h _)

private lemma cyc_zero {n : ℕ} (e : Perm (Fin n)) :
    cyc (decomposeFin.symm (0, e)) = cyc e + 1 := by
  set τ := decomposeFin.symm ((0 : Fin (n + 1)), e) with hτ
  have h0 : τ 0 = 0 := by simp [hτ]
  have hs : ∀ i : Fin n, τ i.succ = (e i).succ := by
    intro i; simp [hτ]
  have key : Quotient (SameCycle.setoid τ) ≃ Option (Quotient (SameCycle.setoid e)) := by
    refine
      { toFun := Quotient.lift (Fin.cases none fun i => some (Quotient.mk _ i)) ?_
        invFun := fun o => o.elim (Quotient.mk _ 0)
          (Quotient.lift (fun i => Quotient.mk _ i.succ) ?_)
        left_inv := ?_
        right_inv := ?_ }
    · intro x y hxy
      have hxy' : τ.SameCycle x y := hxy
      obtain ⟨k, rfl⟩ := hxy'.exists_nat_pow_eq
      clear hxy hxy'
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [ih, pow_succ', Perm.mul_apply]
        generalize (τ ^ k) x = z
        refine Fin.cases ?_ (fun i => ?_) z
        · rw [h0]
        · rw [hs]
          simp only [Fin.cases_succ]
          exact congrArg some (Quotient.sound (show e.SameCycle i (e i) from ⟨1, by simp⟩))
    · intro a b hab
      exact Quotient.sound (sameCycle_lift τ e Fin.succ
        (fun a => ⟨1, by simp [hs]⟩) hab)
    · intro q
      induction q using Quotient.inductionOn with
      | h x =>
        refine Fin.cases ?_ (fun i => ?_) x
        · rfl
        · rfl
    · rintro (_ | q)
      · rfl
      · induction q using Quotient.inductionOn with
        | h i => rfl
  unfold cyc
  rw [Nat.card_congr key, Finite.card_option]

private lemma cyc_succ {n : ℕ} (q : Fin n) (e : Perm (Fin n)) :
    cyc (decomposeFin.symm (q.succ, e)) = cyc e := by
  set τ := decomposeFin.symm (q.succ, e) with hτ
  have h0 : τ 0 = q.succ := by simp [hτ]
  have hsq : ∀ i : Fin n, e i = q → τ i.succ = 0 := by
    intro i h; simp [hτ, h]
  have hsn : ∀ i : Fin n, e i ≠ q → τ i.succ = (e i).succ := by
    intro i h
    rw [hτ, decomposeFin_symm_apply_succ, swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
      (fun h' => h (Fin.succ_injective _ h'))]
  let f : Fin (n + 1) → Fin n := Fin.cases q id
  have hstep : ∀ x, e.SameCycle (f x) (f (τ x)) := by
    intro x
    refine Fin.cases ?_ (fun i => ?_) x
    · rw [h0]; exact SameCycle.refl _ _
    · by_cases h : e i = q
      · rw [hsq i h]
        exact ⟨1, by simpa [f] using h⟩
      · rw [hsn i h]
        exact ⟨1, by simp [f]⟩
  have hlift : ∀ a, τ.SameCycle a.succ (e a).succ := by
    intro a
    by_cases h : e a = q
    · refine ⟨(2 : ℕ), ?_⟩
      rw [zpow_natCast, pow_two, Perm.mul_apply, hsq a h, h0, h]
    · exact ⟨1, by simp [hsn a h]⟩
  have key : Quotient (SameCycle.setoid τ) ≃ Quotient (SameCycle.setoid e) := by
    refine
      { toFun := Quotient.map' f fun x y h => sameCycle_of_step τ e f hstep h
        invFun := Quotient.map' Fin.succ fun a b h => sameCycle_lift τ e Fin.succ hlift h
        left_inv := ?_
        right_inv := ?_ }
    · intro z
      induction z using Quotient.inductionOn with
      | h x =>
        refine Fin.cases ?_ (fun i => ?_) x
        · refine Quotient.sound (show τ.SameCycle q.succ 0 from ?_)
          exact SameCycle.symm ⟨1, by simpa using h0⟩
        · rfl
    · intro z
      induction z using Quotient.inductionOn with
      | h i => rfl
  exact Nat.card_congr key

private lemma signed_cycle_sum (n : ℕ) :
    ∑ σ : Perm (Fin n), C ((sign σ : ℤ)) * X ^ cyc σ = descPochhammer ℤ n := by
  induction n with
  | zero =>
    have : cyc (1 : Perm (Fin 0)) = 0 := by
      unfold cyc
      have : IsEmpty (Quotient (SameCycle.setoid (1 : Perm (Fin 0)))) :=
        ⟨fun q => Quotient.inductionOn q fun x => x.elim0⟩
      exact Nat.card_of_isEmpty
    rw [Fintype.sum_unique, Subsingleton.elim (default : Perm (Fin 0)) 1, this]
    simp
  | succ n ih =>
    rw [← Equiv.sum_comp decomposeFin.symm, Fintype.sum_prod_type, Fin.sum_univ_succ]
    have hz : ∀ e : Perm (Fin n),
        C ((sign (decomposeFin.symm (0, e)) : ℤ)) * X ^ cyc (decomposeFin.symm (0, e))
          = (C ((sign e : ℤ)) * X ^ cyc e) * X := by
      intro e
      rw [cyc_zero, Equiv.Perm.decomposeFin.symm_sign]
      simp [pow_succ, mul_assoc]
    have hs : ∀ (q : Fin n) (e : Perm (Fin n)),
        C ((sign (decomposeFin.symm (q.succ, e)) : ℤ)) * X ^ cyc (decomposeFin.symm (q.succ, e))
          = -(C ((sign e : ℤ)) * X ^ cyc e) := by
      intro q e
      rw [cyc_succ, Equiv.Perm.decomposeFin.symm_sign, ite_eq_right (Fin.succ_ne_zero q)]
      simp
    simp only [hz, hs, Finset.sum_neg_distrib, ← Finset.sum_mul, ih, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    rw [descPochhammer_succ_right]
    simp only [nsmul_eq_mul]
    ring

/-- x.grp.permutations.sign.20.solution -/
theorem sign_20 :
    (∀ n : ℕ, 1 ≤ n →
      ∑ σ : Perm (Fin n), C ((sign σ : ℤ)) * X ^ cyc σ = descPochhammer ℤ n) ∧
    (∀ n : ℕ, 2 ≤ n →
      Fintype.card {σ : Perm (Fin n) // sign σ = 1}
        = Fintype.card {σ : Perm (Fin n) // sign σ = -1} ∧
      2 * Fintype.card {σ : Perm (Fin n) // sign σ = 1} = n.factorial) := by
  refine ⟨fun n _ => signed_cycle_sum n, fun n hn => ?_⟩
  have h0 : ∑ σ : Perm (Fin n), ((sign σ : ℤˣ) : ℤ) = 0 := by
    have h := congrArg (Polynomial.eval 1) (signed_cycle_sum n)
    rw [eval_finsetSum] at h
    simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one] at h
    rw [h]
    have := descPochhammer_eval_eq_descFactorial ℤ 1 n
    rw [Nat.cast_one] at this
    rw [this, Nat.descFactorial_eq_zero_iff_lt.2 (by omega), Nat.cast_zero]
  have hsplit : ∀ σ : Perm (Fin n), ((sign σ : ℤˣ) : ℤ)
      = (if sign σ = 1 then 1 else 0) - (if sign σ = -1 then 1 else 0) := by
    intro σ
    rcases Int.units_eq_one_or (sign σ) with h | h <;> rw [h] <;> decide
  rw [Finset.sum_congr rfl (fun σ _ => hsplit σ), Finset.sum_sub_distrib, Finset.sum_boole,
    Finset.sum_boole, ← Fintype.card_subtype, ← Fintype.card_subtype, sub_eq_zero] at h0
  have heq : Fintype.card {σ : Perm (Fin n) // sign σ = 1}
      = Fintype.card {σ : Perm (Fin n) // sign σ = -1} := by exact_mod_cast h0
  refine ⟨heq, ?_⟩
  have hc : Fintype.card {σ : Perm (Fin n) // sign σ = -1}
      = Fintype.card {σ : Perm (Fin n) // ¬ sign σ = 1} := by
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun σ => ?_)
    rcases Int.units_eq_one_or (sign σ) with h | h <;> rw [h] <;> decide
  have htot := Fintype.card_subtype_compl (fun σ : Perm (Fin n) => sign σ = 1)
  have hle := Fintype.card_subtype_le (fun σ : Perm (Fin n) => sign σ = 1)
  rw [Fintype.card_perm, Fintype.card_fin] at htot hle
  omega

/-! ### SL and PGL over the field with three elements -/

open Matrix
open scoped commutatorElement

private abbrev M2 := Matrix (Fin 2) (Fin 2) (ZMod 3)
private abbrev GL3 := GL (Fin 2) (ZMod 3)
private abbrev SL3 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)
private abbrev PGL3 := GL3 ⧸ Subgroup.center GL3
private def u1 : M2 := !![1, 1; 0, 1]
private def u2 : M2 := !![1, 0; 1, 1]

private lemma forall_M2 {P : M2 → Prop} (h : ∀ a b c d : ZMod 3, P !![a, b; c, d]) (M : M2) :
    P M := by
  rw [Matrix.eta_fin_two M]; exact h _ _ _ _

private lemma sq_scalar_facts : ∀ M : M2,
    (M ^ 2 = (M 0 0 + M 1 1) • M - M.det • (1 : M2)) ∧
    ((∀ a : ZMod 3, M ≠ a • 1) → (∃ a : ZMod 3, M ^ 2 = a • 1) →
      M 0 0 + M 1 1 = 0) ∧
    (M 0 0 + M 1 1 = 0 → M ^ 2 = (-M.det) • (1 : M2)) := by
  apply forall_M2
  decide

private lemma commute_two : ∀ M : M2, M.det ≠ 0 → (u1 * M = M * u1 ∨ u1 * M = -(M * u1)) →
    (u2 * M = M * u2 ∨ u2 * M = -(M * u2)) → M = 1 ∨ M = -1 := by
  apply forall_M2
  unfold u1 u2
  decide

private noncomputable def g1 : GL3 := GeneralLinearGroup.mkOfDetNeZero u1 (by unfold u1; decide)
private noncomputable def g2 : GL3 := GeneralLinearGroup.mkOfDetNeZero u2 (by unfold u2; decide)

private lemma det_val_ne (g : GL3) : (g.val).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero

private lemma mem_center_GL (g : GL3) :
    g ∈ Subgroup.center GL3 ↔ g.val = 1 ∨ g.val = -1 := by
  constructor
  · intro h
    rw [Subgroup.mem_center_iff] at h
    refine commute_two g.val (det_val_ne g) (Or.inl ?_) (Or.inl ?_)
    · exact congrArg Units.val (h g1)
    · exact congrArg Units.val (h g2)
  · intro h
    rw [Subgroup.mem_center_iff]
    intro k
    apply Units.ext
    rcases h with h | h <;> simp [h]

private def glEquiv : GL3 ≃ {M : M2 // M.det ≠ 0} where
  toFun g := ⟨g.val, det_val_ne g⟩
  invFun M := GeneralLinearGroup.mkOfDetNeZero M.1 M.2
  left_inv _ := Units.ext rfl
  right_inv _ := rfl

private lemma card_GL_sub (P : M2 → Prop) [DecidablePred P] :
    Nat.card {g : GL3 // P g.val} = Fintype.card {M : M2 // M.det ≠ 0 ∧ P M} := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr ((glEquiv.subtypeEquiv (q := fun M => P M.1) (fun _ => Iff.rfl)).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun M : M2 => M.det ≠ 0) P))

private lemma card_center_GL : Nat.card (Subgroup.center GL3) = 2 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight mem_center_GL),
    card_GL_sub (fun M => M = 1 ∨ M = -1)]
  decide

private lemma card_GL : Nat.card GL3 = 48 := by
  rw [Nat.card_congr glEquiv, Nat.card_eq_fintype_card]
  decide

private lemma card_PGL : Nat.card PGL3 = 24 := by
  have := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center GL3)
  rw [card_GL, card_center_GL] at this
  change Nat.card (GL3 ⧸ Subgroup.center GL3) = 24
  omega

private lemma center_PGL : Subgroup.center PGL3 = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff, mem_center_GL]
  rw [Subgroup.mem_center_iff] at hx
  have key : ∀ k : GL3, k.val * g.val = g.val * k.val ∨ k.val * g.val = -(g.val * k.val) := by
    intro k
    have h : ((k * g : GL3) : PGL3) = ((g * k : GL3) : PGL3) := hx (k : PGL3)
    rw [QuotientGroup.eq] at h
    have h' : g * k = k * g * ((k * g)⁻¹ * (g * k)) := by group
    rcases (mem_center_GL _).1 h with hc | hc
    · left
      have := congrArg Units.val h'
      rw [Units.val_mul, Units.val_mul (k * g), hc, mul_one, Units.val_mul] at this
      exact this.symm
    · right
      have := congrArg Units.val h'
      rw [Units.val_mul, Units.val_mul (k * g), hc, mul_neg_one, Units.val_mul] at this
      rw [this, neg_neg]
  exact commute_two g.val (det_val_ne g) (key g1) (key g2)

private lemma card_SL : Nat.card SL3 = 24 := by
  have : Nat.card SL3 = Fintype.card {M : M2 // M.det = 1} := by
    rw [← Nat.card_eq_fintype_card]; rfl
  rw [this]; decide

private lemma mem_center_SL (A : SL3) :
    A ∈ Subgroup.center SL3 ↔ A.val = 1 ∨ A.val = -1 := by
  constructor
  · intro h
    obtain ⟨r, hr, hA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 h
    have hr' : ∀ r : ZMod 3, r ^ 2 = 1 → r = 1 ∨ r = -1 := by decide
    rw [Fintype.card_fin] at hr
    rcases hr' r hr with rfl | rfl
    · left; rw [← hA, map_one]
    · right; rw [← hA, map_neg, map_one]
  · intro h
    rw [Subgroup.mem_center_iff]
    intro B
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    rcases h with h | h <;> rw [h] <;> simp

private lemma card_center_SL : Nat.card (Subgroup.center SL3) = 2 := by
  have e : Subgroup.center SL3 ≃ {M : M2 // M.det = 1 ∧ (M = 1 ∨ M = -1)} :=
    (Equiv.subtypeEquivRight mem_center_SL).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun M : M2 => M.det = 1) (fun M => M = 1 ∨ M = -1))
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

private lemma order_two_iff {G : Type*} [Group G] (x : G) : orderOf x = 2 ↔ x ^ 2 = 1 ∧ x ≠ 1 :=
  orderOf_eq_prime_iff

private lemma card_order_two_SL : Nat.card {A : SL3 // orderOf A = 2} = 1 := by
  have h : ∀ A : SL3, orderOf A = 2 ↔ (A.val ^ 2 = 1 ∧ A.val ≠ 1) := by
    intro A
    rw [order_two_iff]
    refine and_congr ?_ ?_
    · exact Subtype.ext_iff
    · exact not_congr Subtype.ext_iff
  have e : {A : SL3 // orderOf A = 2} ≃ {M : M2 // M.det = 1 ∧ (M ^ 2 = 1 ∧ M ≠ 1)} :=
    (Equiv.subtypeEquivRight h).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun M : M2 => M.det = 1) (fun M => M ^ 2 = 1 ∧ M ≠ 1))
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

private lemma card_order_two_PGL : Nat.card {x : PGL3 // orderOf x = 2} = 9 := by
  let S : Set PGL3 := {x | orderOf x = 2}
  have h : ∀ g : GL3, (g : PGL3) ∈ S ↔
      ((g.val ^ 2 = 1 ∨ g.val ^ 2 = -1) ∧ ¬ (g.val = 1 ∨ g.val = -1)) := by
    intro g
    change orderOf (g : PGL3) = 2 ↔ _
    rw [order_two_iff, ← QuotientGroup.mk_pow, Ne, QuotientGroup.eq_one_iff,
      QuotientGroup.eq_one_iff, mem_center_GL, mem_center_GL, Units.val_pow_eq_pow_val]
  have hp : Nat.card ((QuotientGroup.mk : GL3 → PGL3) ⁻¹' S) = 18 := by
    refine (Nat.card_congr (Equiv.subtypeEquivRight h)).trans ?_
    rw [card_GL_sub (fun M => (M ^ 2 = 1 ∨ M ^ 2 = -1) ∧ ¬ (M = 1 ∨ M = -1))]
    decide
  rw [Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet _ S), Nat.card_prod,
    card_center_GL] at hp
  change Nat.card S = 9
  omega

/-- grp.linear.false-sl-isomorphic-to-pgl.witness -/
theorem sl_not_isomorphic_pgl :
    Nat.card SL3 = 24 ∧ Nat.card PGL3 = 24 ∧
    (∀ A : SL3, A ∈ Subgroup.center SL3 ↔ A.val = 1 ∨ A.val = -1) ∧
    Nat.card (Subgroup.center SL3) = 2 ∧
    Subgroup.center PGL3 = ⊥ ∧
    IsEmpty (SL3 ≃* PGL3) ∧
    Nat.card {A : SL3 // orderOf A = 2} = 1 ∧
    Nat.card {x : PGL3 // orderOf x = 2} = 9 ∧
    (∀ M : M2, M ^ 2 = (M 0 0 + M 1 1) • M - M.det • (1 : M2)) ∧
    (∀ M : M2, (∀ a : ZMod 3, M ≠ a • 1) → (∃ a : ZMod 3, M ^ 2 = a • 1) →
      M 0 0 + M 1 1 = 0 ∧ M ^ 2 = (-M.det) • (1 : M2)) ∧
    (∀ M : M2, M 0 0 + M 1 1 = 0 → M ^ 2 = (-M.det) • (1 : M2)) ∧
    Fintype.card {M : M2 // M 0 0 + M 1 1 = 0 ∧ M.det = -1} = 12 ∧
    Fintype.card {M : M2 // M 0 0 + M 1 1 = 0 ∧ M.det = 1} = 6 ∧
    ¬ (∀ (n q : ℕ) [Fact q.Prime], Nat.card (Matrix.SpecialLinearGroup (Fin n) (ZMod q))
        = Nat.card (GL (Fin n) (ZMod q) ⧸ Subgroup.center (GL (Fin n) (ZMod q))) →
      Nonempty (Matrix.SpecialLinearGroup (Fin n) (ZMod q) ≃*
        GL (Fin n) (ZMod q) ⧸ Subgroup.center (GL (Fin n) (ZMod q)))) := by
  have hiso : IsEmpty (SL3 ≃* PGL3) := by
    refine ⟨fun f => ?_⟩
    have h := card_center_SL
    rw [Nat.card_congr (Subgroup.centerCongr f).toEquiv, center_PGL] at h
    simp at h
  refine ⟨card_SL, card_PGL, mem_center_SL, card_center_SL, center_PGL, hiso, card_order_two_SL,
    card_order_two_PGL, fun M => (sq_scalar_facts M).1,
    fun M hs hsq => ⟨(sq_scalar_facts M).2.1 hs hsq,
      (sq_scalar_facts M).2.2 ((sq_scalar_facts M).2.1 hs hsq)⟩,
    fun M => (sq_scalar_facts M).2.2, by decide, by decide, fun h => ?_⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨f⟩ := h 2 3 (card_SL.trans card_PGL.symm)
  exact hiso.false f

/-! ### Groups of order 561 -/

private lemma sylow_central {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
    (H : Subgroup G) [H.Normal] (hH : Nat.card H = p)
    (hco : Nat.Coprime (Nat.card G) (p - 1)) : H ≤ Subgroup.center G := by
  have : IsCyclic H := isCyclic_of_prime_card hH
  have haut : Nat.card (MulAut H) = p - 1 := by
    rw [IsCyclic.card_mulAut, hH, Nat.totient_prime (Fact.out)]
  intro h hh
  rw [Subgroup.mem_center_iff]
  intro g
  have h1 : MulAut.conjNormal (H := H) g = 1 := by
    have d1 : orderOf (MulAut.conjNormal (H := H) g) ∣ Nat.card G :=
      (orderOf_map_dvd _ g).trans (orderOf_dvd_natCard g)
    have d2 : orderOf (MulAut.conjNormal (H := H) g) ∣ p - 1 := haut ▸ orderOf_dvd_natCard _
    rw [← orderOf_eq_one_iff]
    exact Nat.eq_one_of_dvd_coprimes hco d1 d2
  have h2 := congrArg (fun f : MulAut H => (f ⟨h, hh⟩ : G)) h1
  simp only [MulAut.conjNormal_apply, MulAut.one_apply] at h2
  exact mul_inv_eq_iff_eq_mul.1 h2

private lemma sylow_of_561 {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 561)
    (p m : ℕ) [Fact p.Prime] (hm : 561 = p * m) (hpm : ¬ p ∣ m)
    (hdiv : ∀ d ∈ Nat.divisors m, d % p = 1 → d = 1) :
    ∃ P : Subgroup G, P.Normal ∧ Nat.card P = p := by
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have hp : p.Prime := Fact.out
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hcard : Nat.card P = p := by
    rw [P.card_eq_multiplicity, hG, hm, Nat.factorization_mul hp.ne_zero hm0,
      add_apply, hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hpm]
    simp
  have hindex : (P : Subgroup G).index = m := by
    have := (P : Subgroup G).card_mul_index
    rw [hcard, hG, hm] at this
    exact Nat.eq_of_mul_eq_mul_left hp.pos this
  have hn : Nat.card (Sylow p G) = 1 := by
    refine hdiv _ (Nat.mem_divisors.2 ⟨hindex ▸ P.card_dvd_index, hm0⟩) ?_
    have := card_sylow_modEq_one p G
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at this
  have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.1 hn).1
  exact ⟨P, P.normal_of_subsingleton, hcard⟩

/-- x.grp.sylow.forcing-a-normal-sylow.13.solution -/
theorem order_561_cyclic (G : Type*) [Group G] (hG : Nat.card G = 561) : IsCyclic G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  obtain ⟨P, hPn, hP⟩ := sylow_of_561 hG 11 51 (by norm_num) (by norm_num) (by decide)
  obtain ⟨Q, hQn, hQ⟩ := sylow_of_561 hG 17 33 (by norm_num) (by norm_num) (by decide)
  have hPz := sylow_central 11 P hP (by rw [hG]; norm_num)
  have hQz := sylow_central 17 Q hQ (by rw [hG]; norm_num)
  have h11 : 11 ∣ Nat.card (Subgroup.center G) := hP ▸ Subgroup.card_dvd_of_le hPz
  have h17 : 17 ∣ Nat.card (Subgroup.center G) := hQ ▸ Subgroup.card_dvd_of_le hQz
  have h187 : 187 ∣ Nat.card (Subgroup.center G) :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 11 17) h11 h17
  have hquot : Nat.card (G ⧸ Subgroup.center G) ∣ 3 := by
    have := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G)
    rw [hG] at this
    obtain ⟨k, hk⟩ := h187
    refine ⟨k, ?_⟩
    rw [hk] at this
    have : 187 * 3 = 187 * (Nat.card (G ⧸ Subgroup.center G) * k) := by
      rw [show 187 * 3 = 561 by norm_num, this]; ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) this
  have hcyc : IsCyclic (G ⧸ Subgroup.center G) := by
    rcases (Nat.dvd_prime Nat.prime_three).1 hquot with h | h
    · have : Subsingleton (G ⧸ Subgroup.center G) := (Nat.card_eq_one_iff_unique.1 h).1
      infer_instance
    · exact isCyclic_of_prime_card h
  have hcomm : ∀ a b : G, Commute a b := fun a b =>
    (commGroupOfCyclicCenterQuotient (QuotientGroup.mk' (Subgroup.center G))
      (by rw [QuotientGroup.ker_mk'])).mul_comm a b
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := G) 3 (by rw [hG]; norm_num)
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := G) 11 (by rw [hG]; norm_num)
  obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' (G := G) 17 (by rw [hG]; norm_num)
  have hab : orderOf (a * b) = 33 := by
    rw [(hcomm a b).orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ha, hb]; norm_num), ha, hb]
  have habc : orderOf (a * b * c) = 561 := by
    rw [(hcomm (a * b) c).orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hab, hc]; norm_num),
      hab, hc]
  exact isCyclic_of_orderOf_eq_card (a * b * c) (habc.trans hG.symm)

/-! ### Commutators need not form a subgroup -/

/-- The set of commutators `[h, k]` with `h ∈ H` and `k ∈ K`. -/
def commSet {G : Type*} [Group G] (H K : Subgroup G) : Set G :=
  {g | ∃ h ∈ H, ∃ k ∈ K, ⁅h, k⁆ = g}

private lemma mem_zpowers_fin {G : Type*} [Group G] [Finite G] (a x : G) (n : ℕ)
    (hn : orderOf a = n) : x ∈ Subgroup.zpowers a ↔ ∃ i : Fin n, a ^ (i : ℕ) = x := by
  classical
  rw [← (isOfFinOrder_of_finite a).mem_powers_iff_mem_zpowers,
    (isOfFinOrder_of_finite a).mem_powers_iff_mem_range_orderOf, hn, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨⟨i, Finset.mem_range.1 hi⟩, h⟩
  · rintro ⟨i, h⟩
    exact ⟨i, Finset.mem_range.2 i.2, h⟩

private lemma commSet_zpowers {G : Type*} [Group G] [Finite G] (a b g : G) (m n : ℕ)
    (ha : orderOf a = m) (hb : orderOf b = n) :
    g ∈ commSet (Subgroup.zpowers a) (Subgroup.zpowers b) ↔
      ∃ i : Fin m, ∃ j : Fin n, ⁅a ^ (i : ℕ), b ^ (j : ℕ)⁆ = g := by
  constructor
  · rintro ⟨h, hh, k, hk, rfl⟩
    obtain ⟨i, rfl⟩ := (mem_zpowers_fin a h m ha).1 hh
    obtain ⟨j, rfl⟩ := (mem_zpowers_fin b k n hb).1 hk
    exact ⟨i, j, rfl⟩
  · rintro ⟨i, j, rfl⟩
    exact ⟨_, Subgroup.npow_mem_zpowers a i, _, Subgroup.npow_mem_zpowers b j, rfl⟩

private lemma abelian_of_card_lt_six {G : Type*} [Group G] [Finite G] (h : Nat.card G < 6)
    (a b : G) : a * b = b * a := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hcyc : ∀ p, p.Prime → Nat.card G = p → a * b = b * a := by
    intro p hp hc
    have : Fact p.Prime := ⟨hp⟩
    have : IsCyclic G := isCyclic_of_prime_card hc
    exact (IsCyclic.commGroup (α := G)).mul_comm a b
  interval_cases hc : Nat.card G
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.1 hc).1
    exact Subsingleton.elim _ _
  · exact hcyc 2 Nat.prime_two rfl
  · exact hcyc 3 Nat.prime_three rfl
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact (IsPGroup.commGroupOfCardEqPrimeSq (p := 2) (by rw [hc]; norm_num)).mul_comm a b
  · exact hcyc 5 (by norm_num) rfl

/-- grp.nilpotent.false-commutators-form-a-subgroup.witness -/
theorem commutators_not_subgroup :
    (let H := Subgroup.zpowers (swap (0 : Fin 3) 1)
     let K := Subgroup.zpowers (swap (0 : Fin 3) 2)
     let t : Perm (Fin 3) := swap 0 1 * swap 0 2
     let c : Perm (Fin 3) := ⁅swap (0 : Fin 3) 1, swap (0 : Fin 3) 2⁆
     c = swap 0 2 * swap 0 1 ∧ commSet H K = {1, c} ∧
     (¬ ∃ L : Subgroup (Perm (Fin 3)), (L : Set (Perm (Fin 3))) = commSet H K) ∧
     ⁅H, K⁆ = alternatingGroup (Fin 3) ∧
     t ∈ ⁅H, K⁆ ∧ ⁅swap (0 : Fin 3) 2, swap (0 : Fin 3) 1⁆ = t ∧ t ∉ commSet H K) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 6 → ∀ H K : Subgroup G,
      ∃ L : Subgroup G, (L : Set G) = commSet H K) ∧
    (let a : Perm (Fin 4) := swap 0 1 * swap 2 3
     let r : Perm (Fin 4) := swap 0 1 * swap 1 2
     let H := Subgroup.zpowers a
     let K := Subgroup.zpowers r
     let x : Perm (Fin 4) := swap 0 3 * swap 1 2
     let y : Perm (Fin 4) := swap 0 2 * swap 1 3
     commSet H K = {1, x, y} ∧ x * y ∉ commSet H K ∧
     ((⁅H, K⁆ : Subgroup (Perm (Fin 4))) : Set (Perm (Fin 4))) = {1, a, x, y}) ∧
    ¬ (∀ (G : Type) [Group G] (H K : Subgroup G),
      ∃ L : Subgroup G, (L : Set G) = commSet H K) := by
  have h3 : commSet (Subgroup.zpowers (swap (0 : Fin 3) 1)) (Subgroup.zpowers (swap (0 : Fin 3) 2))
      = {1, ⁅swap (0 : Fin 3) 1, swap (0 : Fin 3) 2⁆} := by
    ext g
    rw [commSet_zpowers _ _ g 2 2 (orderOf_eq_prime (by decide) (by decide))
      (orderOf_eq_prime (by decide) (by decide)), Set.mem_insert_iff, Set.mem_singleton_iff]
    revert g
    decide
  have hno : ¬ ∃ L : Subgroup (Perm (Fin 3)), (L : Set (Perm (Fin 3))) =
      commSet (Subgroup.zpowers (swap (0 : Fin 3) 1)) (Subgroup.zpowers (swap (0 : Fin 3) 2)) := by
    rintro ⟨L, hL⟩
    rw [h3] at hL
    have hc : ⁅swap (0 : Fin 3) 1, swap (0 : Fin 3) 2⁆ ∈ L := by
      rw [← SetLike.mem_coe, hL]; exact Or.inr rfl
    have h2 := L.mul_mem hc hc
    rw [← SetLike.mem_coe, hL, Set.mem_insert_iff, Set.mem_singleton_iff] at h2
    revert h2
    decide
  refine ⟨?_, ?_, ?_, fun h => hno (h _ _ _)⟩
  · intro H K t c
    have ht : ⁅swap (0 : Fin 3) 2, swap (0 : Fin 3) 1⁆ = t := by
      simp only [t]; decide
    have htm : t ∈ ⁅H, K⁆ := by
      have hc : c ∈ ⁅H, K⁆ := Subgroup.commutator_mem_commutator
        (Subgroup.mem_zpowers _) (Subgroup.mem_zpowers _)
      have : t = c⁻¹ := by simp only [t, c]; decide
      rw [this]
      exact inv_mem hc
    refine ⟨by simp only [c]; decide, h3, hno, ?_, htm, ht, ?_⟩
    · apply le_antisymm
      · rw [Subgroup.commutator_le]
        intro h _ k _
        rw [Equiv.Perm.mem_alternatingGroup]
        simp [commutatorElement_def, map_mul, mul_comm, mul_left_comm]
      · intro g hg
        rw [Equiv.Perm.mem_alternatingGroup] at hg
        have hg' : ∀ g : Perm (Fin 3), sign g = 1 → g = 1 ∨ g = swap 0 1 * swap 0 2 ∨
            g = swap 0 2 * swap 0 1 := by decide
        rcases hg' g hg with rfl | rfl | rfl
        · exact one_mem _
        · exact htm
        · have : swap (0 : Fin 3) 2 * swap 0 1 = c := by simp only [c]; decide
          rw [this]
          exact Subgroup.commutator_mem_commutator
            (Subgroup.mem_zpowers _) (Subgroup.mem_zpowers _)
    · change t ∉ commSet (Subgroup.zpowers (swap (0 : Fin 3) 1))
        (Subgroup.zpowers (swap (0 : Fin 3) 2))
      rw [h3, Set.mem_insert_iff, Set.mem_singleton_iff]
      simp only [t]
      decide
  · intro G _ _ hG H K
    refine ⟨⊥, ?_⟩
    have hc : ∀ a b : G, ⁅a, b⁆ = 1 := fun a b =>
      commutatorElement_eq_one_iff_mul_comm.2 (abelian_of_card_lt_six hG a b)
    ext g
    constructor
    · intro hg
      rw [SetLike.mem_coe, Subgroup.mem_bot] at hg
      exact ⟨1, one_mem _, 1, one_mem _, by rw [hc, hg]⟩
    · rintro ⟨a, _, b, _, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_bot, hc]
  · intro a r H K x y
    have h4 : commSet H K = {1, x, y} := by
      ext g
      rw [commSet_zpowers a r g 2 3 (orderOf_eq_prime (by simp only [a]; decide)
          (by simp only [a]; decide))
        (have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
         orderOf_eq_prime (by simp only [r]; decide) (by simp only [r]; decide)),
        Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      simp only [a, r, x, y]
      revert g
      decide
    refine ⟨h4, ?_, ?_⟩
    · rw [h4]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, x, y]
      decide
    · let V : Subgroup (Perm (Fin 4)) :=
        { carrier := {g | g = 1 ∨ g = a ∨ g = x ∨ g = y}
          one_mem' := Or.inl rfl
          mul_mem' := by
            have key : ∀ g h : Perm (Fin 4), (g = 1 ∨ g = a ∨ g = x ∨ g = y) →
                (h = 1 ∨ h = a ∨ h = x ∨ h = y) →
                (g * h = 1 ∨ g * h = a ∨ g * h = x ∨ g * h = y) := by
              simp only [a, x, y]; decide
            intro g h hg hh
            exact key g h hg hh
          inv_mem' := by
            have key : ∀ g : Perm (Fin 4), (g = 1 ∨ g = a ∨ g = x ∨ g = y) →
                (g⁻¹ = 1 ∨ g⁻¹ = a ∨ g⁻¹ = x ∨ g⁻¹ = y) := by
              simp only [a, x, y]; decide
            intro g hg
            exact key g hg }
      have hsub : commSet H K ⊆ ((⁅H, K⁆ : Subgroup (Perm (Fin 4))) : Set (Perm (Fin 4))) := by
        rintro _ ⟨h, hh, k, hk, rfl⟩
        exact Subgroup.commutator_mem_commutator hh hk
      have hx : x ∈ ⁅H, K⁆ := hsub (h4 ▸ Or.inr (Or.inl rfl))
      have hy : y ∈ ⁅H, K⁆ := hsub (h4 ▸ Or.inr (Or.inr rfl))
      have hle : ⁅H, K⁆ ≤ V := by
        rw [Subgroup.commutator_le]
        intro h hh k hk
        have : ⁅h, k⁆ ∈ commSet H K := ⟨h, hh, k, hk, rfl⟩
        rw [h4] at this
        rcases this with e | e | e
        · exact Or.inl e
        · exact Or.inr (Or.inr (Or.inl e))
        · exact Or.inr (Or.inr (Or.inr e))
      apply Set.Subset.antisymm
      · intro g hg
        exact hle hg
      · have ha : a = x * y := by simp only [a, x, y]; decide
        rintro g (rfl | rfl | rfl | rfl)
        · exact one_mem _
        · rw [ha]; exact mul_mem hx hy
        · exact hx
        · exact hy

/-! ### Order 56 -/

private lemma prime_order_meet {G : Type*} [Group G] {p : ℕ} (hp : p.Prime) (P Q : Subgroup G)
    (hP : Nat.card P = p) (hQ : Nat.card Q = p) (hne : P ≠ Q) : P ⊓ Q = ⊥ := by
  have : Finite P := Nat.finite_of_card_ne_zero (hP ▸ hp.ne_zero)
  have : Finite Q := Nat.finite_of_card_ne_zero (hQ ▸ hp.ne_zero)
  have hd : Nat.card (P ⊓ Q : Subgroup G) ∣ p := hP ▸ Subgroup.card_dvd_of_le inf_le_left
  rcases (Nat.dvd_prime hp).1 hd with h | h
  · exact Subgroup.card_eq_one.1 h
  · have h1 : P ⊓ Q = P := Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [h, hP])
    have h2 : P ⊓ Q = Q := Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [h, hQ])
    exact absurd (h1.symm.trans h2) hne

private lemma no_simple_56 (G : Type*) [Group G] (hG : Nat.card G = 56) (hs : IsSimpleGroup G) :
    False := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite G
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have c7 : ∀ P : Sylow 7 G, Nat.card P = 7 := by
    intro P
    rw [P.card_eq_multiplicity, hG, show (56 : ℕ) = 7 * 8 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
      (by norm_num : Nat.Prime 7).factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 7 ∣ 8)]
    rfl
  have c2 : ∀ P : Sylow 2 G, Nat.card P = 8 := by
    intro P
    have h8 : Nat.factorization 8 2 = 3 := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.prime_two.factorization_pow]; simp
    rw [P.card_eq_multiplicity, hG, show (56 : ℕ) = 8 * 7 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num), add_apply, h8,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 7)]
    rfl
  have notNormal : ∀ (H : Subgroup G), H.Normal → Nat.card H ≠ 1 → Nat.card H ≠ 56 → False := by
    intro H hn h1 h56
    rcases hn.eq_bot_or_eq_top with h | h
    · exact h1 (h ▸ Subgroup.card_bot)
    · exact h56 (by rw [h, Subgroup.card_top, hG])
  have n7 : Nat.card (Sylow 7 G) = 8 := by
    obtain ⟨P⟩ : Nonempty (Sylow 7 G) := inferInstance
    have hindex : (P : Subgroup G).index = 8 := by
      have := (P : Subgroup G).card_mul_index
      rw [c7 P, hG] at this
      omega
    have hd : Nat.card (Sylow 7 G) ∣ 8 := hindex ▸ P.card_dvd_index
    have hm : Nat.card (Sylow 7 G) % 7 = 1 := card_sylow_modEq_one 7 G
    have hle := Nat.le_of_dvd (by norm_num) hd
    have h1 : Nat.card (Sylow 7 G) ≠ 1 := by
      intro h
      have : Subsingleton (Sylow 7 G) := (Nat.card_eq_one_iff_unique.1 h).1
      exact notNormal P P.normal_of_subsingleton (by rw [c7 P]; norm_num)
        (by rw [c7 P]; norm_num)
    omega
  -- the elements of order 7
  have hz : ∀ (g : G), orderOf g = 7 → ∀ P : Sylow 7 G,
      g ∈ (P : Subgroup G) ↔ Subgroup.zpowers g = (P : Subgroup G) := by
    intro g hg P
    constructor
    · intro h
      exact Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 h)
        (by rw [Nat.card_zpowers, hg, c7 P])
    · intro h
      rw [← h]
      exact Subgroup.mem_zpowers g
  have ord_of_mem : ∀ (P : Sylow 7 G) (g : G), g ∈ (P : Subgroup G) → g ≠ 1 → orderOf g = 7 := by
    intro P g hg h1
    have hd : orderOf g ∣ 7 := c7 P ▸ Subgroup.orderOf_dvd_natCard _ hg
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).1 hd with h | h
    · exact absurd (orderOf_eq_one_iff.1 h) h1
    · exact h
  have := Fintype.ofFinite (Sylow 7 G)
  let S : Finset G := Finset.univ.filter fun g => orderOf g = 7
  have hS : S.card = 48 := by
    have hU : S = Finset.univ.biUnion fun P : Sylow 7 G =>
        (Finset.univ.filter fun g => g ∈ (P : Subgroup G)).erase 1 := by
      ext g
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_erase]
      constructor
      · intro hg
        have hp : IsPGroup 7 (Subgroup.zpowers g) :=
          IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hg, pow_one])
        obtain ⟨P, hP⟩ := hp.exists_le_sylow
        refine ⟨P, ?_, hP (Subgroup.mem_zpowers g)⟩
        rintro rfl
        simp at hg
      · rintro ⟨P, h1, h⟩
        exact ord_of_mem P g h h1
    rw [hU, Finset.card_biUnion]
    · have h6 : ∀ P : Sylow 7 G,
          ((Finset.univ.filter fun g => g ∈ (P : Subgroup G)).erase 1).card = 6 := by
        intro P
        rw [Finset.card_erase_of_mem (by simp), ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        rw [c7 P]
      rw [Finset.sum_congr rfl (fun P _ => h6 P), Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, n7]
      rfl
    · intro P _ Q _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro g hP hQ
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hP hQ
      have hg := ord_of_mem P g hP.2 hP.1
      apply hne
      apply Sylow.ext
      rw [← (hz g hg P).1 hP.2, ← (hz g hg Q).1 hQ.2]
  let T : Finset G := Finset.univ.filter fun g => ¬ orderOf g = 7
  have hT : T.card = 8 := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G))
      (fun g => orderOf g = 7)
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hG] at this
    change S.card + T.card = 56 at this
    omega
  have hPT : ∀ P : Sylow 2 G, (Finset.univ.filter fun g => g ∈ (P : Subgroup G)) = T := by
    intro P
    apply Finset.eq_of_subset_of_card_le
    · intro g hg
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      intro h
      have hd : orderOf g ∣ 8 := c2 P ▸ Subgroup.orderOf_dvd_natCard _ hg
      rw [h] at hd
      exact absurd hd (by decide)
    · rw [hT, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact (c2 P).ge
  have hsub : Subsingleton (Sylow 2 G) := by
    refine ⟨fun P Q => Sylow.ext ?_⟩
    ext g
    have := Finset.ext_iff.1 ((hPT P).trans (hPT Q).symm) g
    simpa using this
  obtain ⟨P⟩ : Nonempty (Sylow 2 G) := inferInstance
  exact notNormal P P.normal_of_subsingleton (by rw [c2 P]; norm_num) (by rw [c2 P]; norm_num)

/-! ### The dihedral group of order 56 -/

private abbrev D := DihedralGroup 28

private def rot : D := DihedralGroup.r 7
private def refl' (i : Fin 7) : D := DihedralGroup.r (i.val : ZMod 28) * DihedralGroup.sr 0

private def E (i : Fin 7) : Finset D :=
  (Finset.univ.image fun k : Fin 4 => rot ^ k.val) ∪
    (Finset.univ.image fun k : Fin 4 => rot ^ k.val * refl' i)

private def V (i : Fin 7) : Subgroup D where
  carrier := {x | x ∈ E i}
  one_mem' := by revert i; decide
  mul_mem' := by
    set_option maxRecDepth 20000 in
    have key : ∀ i, ∀ x ∈ E i, ∀ y ∈ E i, x * y ∈ E i := by decide
    intro x y hx hy
    exact key i x hx y hy
  inv_mem' := by
    have key : ∀ i, ∀ x ∈ E i, x⁻¹ ∈ E i := by decide
    intro x hx
    exact key i x hx

private lemma closure_eq_V (i : Fin 7) : Subgroup.closure {rot, refl' i} = V i := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact (by decide : ∀ i, rot ∈ E i) i
    · exact (by decide : ∀ i, refl' i ∈ E i) i
  · intro x hx
    have h1 : rot ∈ Subgroup.closure {rot, refl' i} := Subgroup.subset_closure (Or.inl rfl)
    have h2 : refl' i ∈ Subgroup.closure {rot, refl' i} := Subgroup.subset_closure (Or.inr rfl)
    change x ∈ E i at hx
    simp only [E, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact pow_mem h1 _
    · exact mul_mem (pow_mem h1 _) h2

private lemma card_V (i : Fin 7) : Nat.card (V i) = 8 := by
  have : Nat.card (V i) = (E i).card := by
    rw [← Nat.card_eq_finsetCard]; rfl
  rw [this]
  have h : ∀ i, (E i).card = 8 := by decide
  exact h i

/-- x.grp.classification.simple-groups-up-to-200.02.solution -/
theorem order_56 :
    (∀ (G : Type*) [Group G] (p : ℕ), p.Prime → ∀ P Q : Subgroup G,
      Nat.card P = p → Nat.card Q = p → P ≠ Q → P ⊓ Q = ⊥) ∧
    (Nat.card (DihedralGroup 28) = 56 ∧
      (∀ i : Fin 7, Nat.card (Subgroup.closure ({rot, refl' i} : Set D)) = 8) ∧
      (∀ i j : Fin 7, i ≠ j →
        Subgroup.closure ({rot, refl' i} : Set D) ≠ Subgroup.closure {rot, refl' j} ∧
        Subgroup.closure ({rot, refl' i} : Set D) ⊓ Subgroup.closure {rot, refl' j}
          = Subgroup.zpowers rot) ∧
      ((Subgroup.zpowers rot : Set D) =
        {1, DihedralGroup.r 7, DihedralGroup.r 14, DihedralGroup.r 21}) ∧
      (∀ P : Sylow 2 D, ∃ i : Fin 7, (P : Subgroup D) = Subgroup.closure {rot, refl' i})) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 56 → ¬ IsSimpleGroup G) := by
  have hrot : orderOf rot = 4 := by
    rw [rot, DihedralGroup.orderOf_r]; decide
  have hz : ∀ x : D, x ∈ Subgroup.zpowers rot ↔ ∃ k : Fin 4, rot ^ k.val = x := fun x =>
    mem_zpowers_fin rot x 4 hrot
  have hD : Nat.card (DihedralGroup 28) = 56 := DihedralGroup.nat_card
  refine ⟨fun G _ p hp P Q => prime_order_meet hp P Q, ⟨hD, ?_, ?_, ?_, ?_⟩,
    fun G _ hG hs => no_simple_56 G hG hs⟩
  · intro i
    rw [closure_eq_V, card_V]
  · intro i j hij
    rw [closure_eq_V, closure_eq_V]
    have hinf : V i ⊓ V j = Subgroup.zpowers rot := by
      ext x
      rw [Subgroup.mem_inf, hz]
      change x ∈ E i ∧ x ∈ E j ↔ _
      revert hij x
      revert i j
      decide
    refine ⟨fun h => ?_, hinf⟩
    rw [h, inf_idem] at hinf
    have := card_V j
    rw [hinf, Nat.card_zpowers, hrot] at this
    omega
  · ext x
    rw [SetLike.mem_coe, hz]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x
    decide
  · intro P
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hP8 : Nat.card (V 0) = 2 ^ (Nat.card D).factorization 2 := by
      have h8 : Nat.factorization 8 2 = 3 := by
        rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.prime_two.factorization_pow]; simp
      rw [card_V, hD, show (56 : ℕ) = 8 * 7 by norm_num,
        Nat.factorization_mul (by norm_num) (by norm_num), add_apply, h8,
        Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 7)]
      rfl
    let Q : Sylow 2 D := Sylow.ofCard (V 0) hP8
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq D Q P
    set_option maxRecDepth 20000 in
    have key : ∀ g : D, ∃ i : Fin 7, ∀ x ∈ E 0, g * x * g⁻¹ ∈ E i := by decide
    obtain ⟨i, hi⟩ := key g
    refine ⟨i, ?_⟩
    rw [closure_eq_V]
    have hPle : (P : Subgroup D) ≤ V i := by
      intro y hy
      rw [← hg, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hy
      have hx : (MulAut.conj g)⁻¹ • y ∈ E 0 := hy
      have := hi _ hx
      have e : g * ((MulAut.conj g)⁻¹ • y) * g⁻¹ = y := by
        change MulAut.conj g ((MulAut.conj g).symm y) = y
        exact (MulAut.conj g).apply_symm_apply y
      rw [e] at this
      exact this
    have : Nat.card P = 8 := by
      rw [← hg]
      have := (Sylow.equivSMul Q g).toEquiv
      rw [← Nat.card_congr this]
      exact card_V 0
    exact Subgroup.eq_of_le_of_card_ge hPle (by rw [card_V, this])

/-! ### The quaternion group -/

private abbrev Q8 := QuaternionGroup 2

private lemma q8_sq : ∀ x : Q8, x ^ 2 ∈ Subgroup.center Q8 := by
  intro x
  rw [Subgroup.mem_center_iff]
  revert x
  decide

/-- grp.zoo.false-every-quotient-is-isomorphic-to-a-subgroup.witness -/
theorem q8_quotient_not_subgroup :
    IsKleinFour (Q8 ⧸ Subgroup.center Q8) ∧
    Nat.card {x : Q8 ⧸ Subgroup.center Q8 // orderOf x = 2} = 3 ∧
    Nat.card {x : Q8 // orderOf x = 2} = 1 ∧
    (∀ H : Subgroup Q8, IsEmpty (Q8 ⧸ Subgroup.center Q8 ≃* H)) ∧
    (∀ H : Subgroup Q8, Nat.card H = 4 → IsCyclic H) ∧
    (∀ H : Subgroup Q8, H ≠ ⊥ → (QuaternionGroup.a 2 : Q8) ∈ H) ∧
    (∀ H : Subgroup Q8, ¬ (Subgroup.center Q8).IsComplement' H) ∧
    (∀ (G : Type*) [Group G] (N H : Subgroup G) [N.Normal], H.IsComplement' N →
      Nonempty (G ⧸ N ≃* H)) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G] (N : Subgroup G) [N.Normal],
      ∃ H : Subgroup G, Nonempty (G ⧸ N ≃* H)) := by
  have hcenter : ∀ x : Q8, x ∈ Subgroup.center Q8 ↔ x = 1 ∨ x = QuaternionGroup.a 2 := by
    intro x
    rw [Subgroup.mem_center_iff]
    revert x
    decide
  have hZ : Nat.card (Subgroup.center Q8) = 2 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight hcenter), Nat.card_eq_fintype_card]
    decide
  have hQ : Nat.card Q8 = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have hquot : Nat.card (Q8 ⧸ Subgroup.center Q8) = 4 := by
    have := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center Q8)
    rw [hQ, hZ] at this
    omega
  have hsq : ∀ x : Q8 ⧸ Subgroup.center Q8, x ^ 2 = 1 := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact q8_sq g
  have hord : ∀ x : Q8 ⧸ Subgroup.center Q8, orderOf x = 2 ↔ x ≠ 1 := by
    intro x
    rw [order_two_iff]
    exact and_iff_right (hsq x)
  have hnc : ¬ IsCyclic (Q8 ⧸ Subgroup.center Q8) := by
    intro h
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Q8 ⧸ Subgroup.center Q8)
    have := orderOf_dvd_of_pow_eq_one (hsq g)
    rw [hg, hquot] at this
    omega
  have hklein : IsKleinFour (Q8 ⧸ Subgroup.center Q8) :=
    { card_four := hquot
      exponent_two := by
        have : Nontrivial (Q8 ⧸ Subgroup.center Q8) :=
          Finite.one_lt_card_iff_nontrivial.1 (by omega)
        refine (Monoid.exponent_eq_prime_iff Nat.prime_two).2 fun g hg => ?_
        exact (hord g).2 hg }
  have h3 : Nat.card {x : Q8 ⧸ Subgroup.center Q8 // orderOf x = 2} = 3 := by
    classical
    have := Fintype.ofFinite (Q8 ⧸ Subgroup.center Q8)
    rw [Nat.card_congr (Equiv.subtypeEquivRight hord), Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card, hquot]
  have h1iff : ∀ x : Q8, orderOf x = 2 ↔ x = QuaternionGroup.a 2 := by
    intro x
    rw [order_two_iff]
    revert x
    decide
  have h1 : Nat.card {x : Q8 // orderOf x = 2} = 1 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight h1iff), Nat.card_eq_fintype_card,
      Fintype.card_subtype_eq]
  have hno : ∀ H : Subgroup Q8, IsEmpty (Q8 ⧸ Subgroup.center Q8 ≃* H) := by
    intro H
    refine ⟨fun f => ?_⟩
    let φ : {x : Q8 ⧸ Subgroup.center Q8 // orderOf x = 2} → {x : Q8 // orderOf x = 2} :=
      fun x => ⟨(f x.1 : Q8), by
        rw [Subgroup.orderOf_coe, MulEquiv.orderOf_eq]; exact x.2⟩
    have hφ : Function.Injective φ := by
      intro x y h
      have h' := congrArg Subtype.val h
      exact Subtype.ext (f.injective (Subtype.ext h'))
    have := Nat.card_le_card_of_injective φ hφ
    omega
  have hmem : ∀ H : Subgroup Q8, H ≠ ⊥ → (QuaternionGroup.a 2 : Q8) ∈ H := by
    intro H hH
    obtain ⟨⟨g, hg⟩, hg1'⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hH
    have hg1 : g ≠ 1 := fun h => hg1' (Subtype.ext h)
    have key : ∀ g : Q8, g ≠ 1 → g = QuaternionGroup.a 2 ∨ g ^ 2 = QuaternionGroup.a 2 := by
      decide
    rcases key g hg1 with h | h
    · exact h ▸ hg
    · exact h ▸ pow_mem hg 2
  have hcyc : ∀ H : Subgroup Q8, Nat.card H = 4 → IsCyclic H := by
    intro H hH
    by_contra hnot
    have h2 : ∀ x : H, x ≠ 1 → orderOf x = 2 := by
      intro x hx
      have hd : orderOf x ∣ 2 ^ 2 := by
        have := orderOf_dvd_natCard x
        rwa [hH] at this
      obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
      interval_cases k
      · exact absurd (orderOf_eq_one_iff.1 (by simpa using he)) hx
      · simpa using he
      · exact absurd (isCyclic_of_orderOf_eq_card x (by rw [he, hH]; norm_num)) hnot
    have hle : H ≤ Subgroup.zpowers (QuaternionGroup.a 2 : Q8) := by
      intro x hx
      by_cases h : x = 1
      · rw [h]; exact one_mem _
      · have := h2 ⟨x, hx⟩ (fun e => h (congrArg Subtype.val e))
        rw [← Subgroup.orderOf_coe] at this
        rw [(h1iff x).1 this]
        exact Subgroup.mem_zpowers _
    have := Subgroup.card_dvd_of_le hle
    rw [hH, Nat.card_zpowers, (h1iff _).2 rfl] at this
    omega
  have hcomp : ∀ H : Subgroup Q8, ¬ (Subgroup.center Q8).IsComplement' H := by
    intro H h
    have hc := h.card_mul_card
    rw [hZ, hQ] at hc
    have hH : H ≠ ⊥ := by
      rintro rfl
      rw [Subgroup.card_bot] at hc
      omega
    have hd := h.disjoint
    have : (QuaternionGroup.a 2 : Q8) ∈ (⊥ : Subgroup Q8) :=
      hd.le_bot ⟨(hcenter _).2 (Or.inr rfl), hmem H hH⟩
    exact absurd (Subgroup.mem_bot.1 this) (by decide)
  refine ⟨hklein, h3, h1, hno, hcyc, hmem, hcomp,
    fun G _ N H _ h => ⟨h.QuotientMulEquiv⟩, fun h => ?_⟩
  obtain ⟨H, ⟨f⟩⟩ := h Q8 (Subgroup.center Q8)
  exact (hno H).false f

end Arche.Lessons.Sol.First.B01
