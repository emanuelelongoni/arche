import Mathlib
import Arche.Lessons.CertFour.LinIwasawa.Line
import Arche.Lessons.Astra.LinearProjectiveSpace1.Frames
import Arche.Lessons.Astra.LinearProjectiveSpace1.Space

/-! Worked solutions of exercises on the projective line and on projective space. -/

namespace Arche.Lessons.Sol.L4.B33

open Matrix OnePoint
open Matrix.ProjGenLinGroup (mk)
open Arche.Lessons.CertFour.LinIwasawa.Line
open scoped MatrixGroups

/-! ## Signs of projective maps -/

section Signs

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

instance onePointDecEq {α : Type*} [DecidableEq α] : DecidableEq (OnePoint α) :=
  inferInstanceAs (DecidableEq (Option α))

/-- The sign of the permutation of `F ∪ {∞}` given by an element of `PGL₂(F)`. -/
def sg : PGL(2, F) →* ℤˣ := Equiv.Perm.sign.comp (MulAction.toPermHom PGL(2, F) (OnePoint F))

lemma sg_apply (g : PGL(2, F)) : sg g = Equiv.Perm.sign (MulAction.toPerm g : Equiv.Perm (OnePoint F)) :=
  rfl

lemma aff_one_pow (b : F) (n : ℕ) : (aff 1 b) ^ n = aff 1 (n * b) := by
  induction n with
  | zero =>
    rw [pow_zero, eq_comm]
    have := aff_mul (1 : Fˣ) 1 (0 : F) 0
    rw [one_mul, mul_zero, add_zero] at this
    simpa using mul_eq_left.1 this
  | succ n ih =>
    rw [pow_succ, ih, aff_mul, one_mul]
    congr 1
    simp only [Units.val_one, Nat.cast_add, Nat.cast_one]; ring

lemma aff_one_zero : aff 1 (0 : F) = 1 := by
  have := aff_one_pow (0 : F) 0
  simpa using this.symm

lemma sg_translation_one (b : F) (hb : b ≠ 0) (h : Even (Nat.card F)) :
    sg (aff 1 b) = (-1) ^ (Nat.card F / 2) := by
  classical
  have hq : Nat.card F = Fintype.card F := Nat.card_eq_fintype_card
  have h2 : ringChar F = 2 := FiniteField.even_card_iff_char_two.2
    (by rw [← hq]; exact Nat.even_iff.1 h)
  have h2' : (2 : F) = 0 := by
    have := ringChar.Nat.cast_ringChar (R := F)
    rw [h2] at this; exact_mod_cast this
  set σ : Equiv.Perm (OnePoint F) := MulAction.toPerm (aff 1 b) with hσ
  have hsq : σ ^ 2 = 1 := by
    change (MulAction.toPermHom PGL(2, F) (OnePoint F) (aff 1 b)) ^ 2 = 1
    rw [← map_pow, aff_one_pow]
    have : ((2 : ℕ) : F) * b = 0 := by push_cast; rw [h2', zero_mul]
    rw [this, aff_one_zero, map_one]
  have hsupp : σ.supportFinset = Finset.univ.erase (∞ : OnePoint F) := by
    ext x
    rw [Equiv.Perm.mem_supportFinset_iff, Finset.mem_erase]
    simp only [Finset.mem_univ, and_true]
    change aff 1 b • x ≠ x ↔ x ≠ ∞
    induction x using OnePoint.rec with
    | infty => simp [aff_infty]
    | coe z =>
      rw [aff_coe]
      simp [hb]
  have hcard : σ.supportFinset.card = Nat.card F := by
    rw [hsupp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have : Fintype.card (OnePoint F) = Fintype.card F + 1 := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, card_line]
    omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hct := Equiv.Perm.cycleType_of_pow_prime_eq_one (p := 2) hsq
  obtain ⟨k, hk⟩ : ∃ k, σ.cycleType = Multiset.replicate k 2 := ⟨_, hct⟩
  have hsum := Equiv.Perm.sum_cycleType σ
  rw [hk, Multiset.sum_replicate, hcard, smul_eq_mul] at hsum
  change Equiv.Perm.sign σ = _
  rw [Equiv.Perm.sign_of_cycleType, hk, Multiset.sum_replicate, Multiset.card_replicate,
    smul_eq_mul]
  have e1 : k * 2 + k = 2 * k + k := by ring
  have e2 : Nat.card F / 2 = k := by omega
  rw [e1, e2, pow_add, pow_mul]
  simp

lemma sg_translation_odd (b : F) (h : Odd (Nat.card F)) : sg (aff 1 b) = 1 := by
  have hq : Nat.card F = Fintype.card F := Nat.card_eq_fintype_card
  have hpow : sg (aff 1 b) ^ Nat.card F = 1 := by
    rw [← map_pow, aff_one_pow]
    have : ((Nat.card F : ℕ) : F) = 0 := by rw [hq]; exact Nat.cast_card_eq_zero F
    rw [this, zero_mul, aff_one_zero, map_one]
  rcases Int.units_eq_one_or (sg (aff 1 b)) with e | e
  · exact e
  · rw [e, h.neg_one_pow] at hpow
    exact absurd hpow (by decide)

lemma sg_translation (b : F) (h : Nat.card F ≠ 2) : sg (aff 1 b) = 1 := by
  rcases Nat.even_or_odd (Nat.card F) with he | ho
  · by_cases hb : b = 0
    · rw [hb, aff_one_zero, map_one]
    rw [sg_translation_one b hb he]
    apply Even.neg_one_pow
    have h2 : ringChar F = 2 := FiniteField.even_card_iff_char_two.2
      (by rw [← Nat.card_eq_fintype_card]; exact Nat.even_iff.1 he)
    have : CharP F 2 := h2 ▸ ringChar.charP F
    obtain ⟨n, -, hn⟩ := FiniteField.card F 2
    rw [← Nat.card_eq_fintype_card] at hn
    have hn2 : 2 ≤ (n : ℕ) := by
      have := n.pos
      by_contra hc
      have h1 : (n : ℕ) = 1 := by omega
      rw [h1, pow_one] at hn
      exact h hn
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn2
    refine ⟨2 ^ m, ?_⟩
    rw [hn, hm, pow_add]; omega
  · exact sg_translation_odd b ho

/-- Elements of the image of `SL₂(F)` are even when `F` does not have two elements. -/
lemma sg_H (h : Nat.card F ≠ 2) (g : PGL(2, F)) (hg : g ∈ H F) : sg g = 1 := by
  obtain ⟨A, rfl⟩ := hg
  set φ : SpecialLinearGroup (Fin 2) F →* PGL(2, F) :=
    (mk : GL (Fin 2) F →* PGL(2, F)).comp SpecialLinearGroup.toGL with hφ
  set χ : SpecialLinearGroup (Fin 2) F →* ℤˣ := sg.comp φ with hχ
  change χ A = 1
  let t : F → SpecialLinearGroup (Fin 2) F := fun b => ⟨!![1, b; 0, 1], by simp [det_fin_two_of]⟩
  let w : SpecialLinearGroup (Fin 2) F := ⟨!![0, -1; 1, 0], by simp [det_fin_two_of]⟩
  let u1 : SpecialLinearGroup (Fin 2) F := ⟨!![1, 0; 1, 1], by simp [det_fin_two_of]⟩
  have ht : ∀ b, χ (t b) = 1 := by
    intro b
    have : φ (t b) = aff 1 b := by
      change mk _ = mk _
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    change sg (φ (t b)) = 1
    rw [this, sg_translation b h]
  have low : ∀ c : F, ∀ L : SpecialLinearGroup (Fin 2) F, (L : Matrix (Fin 2) (Fin 2) F) = !![1, 0; c, 1] →
      χ L = 1 := by
    intro c L hL
    have e : L * w = w * t (-c) := by
      apply Subtype.ext
      change L.1 * !![0, -1; 1, 0] = !![0, -1; 1, 0] * !![1, -c; 0, 1]
      rw [show L.1 = !![1, 0; c, 1] from hL]
      rw [mul_fin_two, mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have := congrArg χ e
    rw [map_mul, map_mul, ht, mul_one] at this
    exact mul_eq_right.1 this
  have big : ∀ B : SpecialLinearGroup (Fin 2) F, B.1 1 0 ≠ 0 → χ B = 1 := by
    intro B hc
    let L : SpecialLinearGroup (Fin 2) F := ⟨!![1, 0; B.1 1 0, 1], by simp [det_fin_two_of]⟩
    have e : B = t ((B.1 0 0 - 1) / B.1 1 0) * L * t ((B.1 1 1 - 1) / B.1 1 0) := by
      apply Subtype.ext
      change B.1 = !![1, (B.1 0 0 - 1) / B.1 1 0; 0, 1] * !![1, 0; B.1 1 0, 1] *
        !![1, (B.1 1 1 - 1) / B.1 1 0; 0, 1]
      have hd : B.1 0 0 * B.1 1 1 - B.1 0 1 * B.1 1 0 = 1 := by
        rw [← det_fin_two]; exact B.2
      rw [mul_fin_two, mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> field_simp
      · ring
      · linear_combination (-1 : F) * hd
      · ring
    rw [e, map_mul, map_mul, ht, ht, low _ L rfl, one_mul, one_mul]
  by_cases hc : A.1 1 0 = 0
  · have hw : χ w = 1 := by
      have e : w = t (-1) * u1 * t (-1) := by
        apply Subtype.ext
        change !![0, -1; 1, 0] = !![1, -1; 0, 1] * !![1, 0; 1, 1] * !![1, -1; 0, 1]
        rw [mul_fin_two, mul_fin_two]
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      rw [e, map_mul, map_mul, ht, low 1 u1 rfl, one_mul, one_mul]
    have ha : A.1 0 0 ≠ 0 := by
      intro ha
      have := A.2
      rw [det_fin_two, ha, hc] at this
      simp at this
    have : χ (w * A) = 1 := by
      apply big
      change (w.1 * A.1) 1 0 ≠ 0
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simpa [w] using ha
    rwa [map_mul, hw, one_mul] at this
  · exact big A hc

lemma odd_element (h : Odd (Nat.card F)) : ∃ g : PGL(2, F), sg g = -1 := by
  classical
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := Fˣ)
  refine ⟨aff a 0, ?_⟩
  set σ : Equiv.Perm (OnePoint F) := MulAction.toPerm (aff a 0) with hσ
  have hpow : ∀ (n : ℕ) (z : F), (σ ^ n) (z : OnePoint F) = (((a : F) ^ n * z : F) : OnePoint F) := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ n ih =>
      intro z
      rw [pow_succ, Equiv.Perm.mul_apply]
      have : σ (z : OnePoint F) = (((a : F) * z : F) : OnePoint F) := by
        change aff a 0 • (z : OnePoint F) = _
        rw [aff_coe, add_zero]
      rw [this, ih, pow_succ, mul_assoc]
  have hq1 : 1 < Nat.card F := Finite.one_lt_card
  have h3 : 3 ≤ Nat.card F := by
    rcases h with ⟨k, hk⟩; omega
  have hcardu : Nat.card Fˣ = Nat.card F - 1 := Nat.card_units F
  have ha1 : (a : F) ≠ 1 := by
    intro e
    have e' : a = 1 := Units.ext e
    have : Nat.card Fˣ = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      refine ⟨⟨fun x y => ?_⟩, ⟨1⟩⟩
      have hx := ha x
      have hy := ha y
      rw [e', Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at hx hy
      rw [hx, hy]
    omega
  have hsupp : σ.supportFinset = (Finset.univ.erase (∞ : OnePoint F)).erase ((0 : F) : OnePoint F) := by
    ext x
    rw [Equiv.Perm.mem_supportFinset_iff, Finset.mem_erase, Finset.mem_erase]
    simp only [Finset.mem_univ, and_true]
    change aff a 0 • x ≠ x ↔ _
    induction x using OnePoint.rec with
    | infty => simp [aff_infty]
    | coe z =>
      rw [aff_coe, add_zero]
      simp only [ne_eq, coe_eq_coe, coe_ne_infty, not_false_eq_true, and_true]
      constructor
      · intro hz e; exact hz (by rw [e, mul_zero])
      · intro hz e
        apply ha1
        exact mul_right_cancel₀ hz (by rw [e, one_mul])
  have hcard : σ.supportFinset.card = Nat.card F - 1 := by
    have h0 : ((0 : F) : OnePoint F) ∈ Finset.univ.erase (∞ : OnePoint F) := by simp
    rw [hsupp, Finset.card_erase_of_mem h0, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
    have : Fintype.card (OnePoint F) = Nat.card F + 1 := by
      rw [← Nat.card_eq_fintype_card, card_line]
    omega
  have hcyc : σ.IsCycle := by
    refine ⟨((1 : F) : OnePoint F), ?_, ?_⟩
    · have : ((1 : F) : OnePoint F) ∈ σ.supportFinset := by rw [hsupp]; simp
      exact Equiv.Perm.mem_supportFinset_iff.1 this
    · intro y hy
      have hy' : y ∈ σ.supportFinset := Equiv.Perm.mem_supportFinset_iff.2 hy
      rw [hsupp, Finset.mem_erase, Finset.mem_erase] at hy'
      induction y using OnePoint.rec with
      | infty => exact absurd rfl hy'.2.1
      | coe z =>
        have hz : z ≠ 0 := fun e => hy'.1 (by rw [e])
        have hm := ha (Units.mk0 z hz)
        rw [← mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff] at hm
        obtain ⟨n, hn⟩ := hm
        refine ⟨n, ?_⟩
        rw [zpow_natCast, hpow, mul_one]
        have := congrArg (fun u : Fˣ => (u : F)) hn
        simp only [Units.val_pow_eq_pow_val, Units.val_mk0] at this
        rw [this]
  change Equiv.Perm.sign σ = -1
  rw [hcyc.sign, hcard]
  have : Even (Nat.card F - 1) := Nat.Odd.sub_odd h odd_one
  rw [this.neg_one_pow]

/-- x.grp.linear.projective-line.15.solution -/
theorem line15 :
    ((∀ g : PGL(2, F), Equiv.Perm.sign (MulAction.toPerm g : Equiv.Perm (OnePoint F)) = 1) ↔
        Even (Nat.card F) ∧ 4 ≤ Nat.card F) ∧
    (Odd (Nat.card F) → ∃ g : PGL(2, F),
        Equiv.Perm.sign (MulAction.toPerm g : Equiv.Perm (OnePoint F)) = -1) ∧
    (Nat.card F ≠ 2 → ∀ g ∈ H F,
        Equiv.Perm.sign (MulAction.toPerm g : Equiv.Perm (OnePoint F)) = 1) ∧
    (Nat.card F = 2 → ∃ g ∈ H F,
        Equiv.Perm.sign (MulAction.toPerm g : Equiv.Perm (OnePoint F)) = -1) := by
  have h4 : Nat.card F = 2 → ∃ g ∈ H F, sg g = -1 := by
    intro h
    refine ⟨aff 1 1, translation_mem 1, ?_⟩
    rw [sg_translation_one 1 one_ne_zero (by rw [h]; decide), h]
    decide
  refine ⟨⟨?_, ?_⟩, odd_element, sg_H, h4⟩
  · intro h
    have he : Even (Nat.card F) := by
      rcases Nat.even_or_odd (Nat.card F) with he | ho
      · exact he
      obtain ⟨g, hg⟩ := odd_element (F := F) ho
      rw [sg_apply, h g] at hg
      exact absurd hg (by decide)
    refine ⟨he, ?_⟩
    have h1 : 1 < Nat.card F := Finite.one_lt_card
    have h2 : Nat.card F ≠ 2 := by
      intro e
      obtain ⟨g, -, hg⟩ := h4 e
      rw [sg_apply, h g] at hg
      exact absurd hg (by decide)
    rcases he with ⟨k, hk⟩; omega
  · rintro ⟨he, h4'⟩ g
    have hH : g ∈ H F := by
      rw [← δ_ker, MonoidHom.mem_ker]
      obtain ⟨A, rfl⟩ := ProjGenLinGroup.mk_surjective g
      rw [δ_mk, QuotientGroup.eq_one_iff, squares_even he]
      trivial
    exact sg_H (by omega) g hH

end Signs

/-! ## Cycle lengths of elements of `PGL₂` -/

section Cycles

variable {F : Type*} [Field F] [DecidableEq F]

lemma three_fixed {g : PGL(2, F)} {x y z : OnePoint F} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : g • x = x) (hy : g • y = y) (hz : g • z = z) : g = 1 := by
  have inj : Function.Injective ![x, y, z] := by
    intro i j h
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | exact absurd h hxy
      | exact absurd h hxz
      | exact absurd h hyz
      | exact absurd h.symm hxy
      | exact absurd h.symm hxz
      | exact absurd h.symm hyz
  refine eq_one_of_smul (T := ⟨![x, y, z], inj⟩) ?_
  ext1 i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

lemma pgl_faithful (g : PGL(2, F)) (h : ∀ x : OnePoint F, g • x = x) : g = 1 := by
  refine three_fixed (x := ∞) (y := ((0 : F) : OnePoint F)) (z := ((1 : F) : OnePoint F))
    ?_ ?_ ?_ (h _) (h _) (h _)
  · exact (coe_ne_infty _).symm
  · exact (coe_ne_infty _).symm
  · rw [ne_eq, coe_eq_coe]; exact zero_ne_one

lemma swap_sq (A : GL (Fin 2) F) (h1 : mk A • (∞ : OnePoint F) = ((0 : F) : OnePoint F))
    (h2 : mk A • ((0 : F) : OnePoint F) = ∞) : (mk A) ^ 2 = 1 := by
  have hd := det_ne A
  rw [mk_smul, smul_infty_eq_ite] at h1
  rw [mk_smul, smul_some_eq_ite] at h2
  have h00 : A 0 0 = 0 := by
    by_cases hc : A 1 0 = 0
    · rw [if_pos hc] at h1; exact absurd h1.symm (coe_ne_infty _)
    · rw [if_neg hc, coe_eq_coe, div_eq_zero_iff] at h1
      exact h1.resolve_right hc
  have h11 : A 1 1 = 0 := by
    by_cases hc : A 1 0 * 0 + A 1 1 = 0
    · simpa using hc
    · rw [if_neg hc] at h2; exact absurd h2 (coe_ne_infty _)
  rw [h00, h11] at hd
  have hb : A 0 1 * A 1 0 ≠ 0 := by simpa using hd
  rw [← map_pow, ← map_one (mk : GL (Fin 2) F →* PGL(2, F))]
  rw [mk_eq]
  refine ⟨(Units.mk0 _ hb)⁻¹, fun i j => ?_⟩
  have e : ((A ^ 2 : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i j =
      ((A ^ 2 : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i j := rfl
  have e2 : ((A ^ 2 : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      (A : Matrix (Fin 2) (Fin 2) F) * (A : Matrix (Fin 2) (Fin 2) F) := by
    rw [Units.val_pow_eq_pow_val, pow_two]
  have h10 : A 1 0 ≠ 0 := right_ne_zero_of_mul hb
  have h01 : A 0 1 ≠ 0 := left_ne_zero_of_mul hb
  change ((A ^ 2 : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i j * _ =
    (1 : Matrix (Fin 2) (Fin 2) F) i j
  rw [e2, Matrix.mul_apply, Fin.sum_univ_two, Units.val_inv_eq_inv_val, Units.val_mk0]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, h00, h11, mul_zero, zero_mul, add_zero, zero_add,
      one_apply_eq, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, one_apply_ne] <;>
    field_simp

/-- In `PGL₂(F)`, a point that is moved by an element of finite order `d` has period `d`. -/
theorem period_eq_order (g : PGL(2, F)) (hg : IsOfFinOrder g) (x : OnePoint F) (hx : g • x ≠ x) :
    Function.minimalPeriod (g • ·) x = orderOf g := by
  set m := Function.minimalPeriod (g • ·) x with hm
  have hdvd : m ∣ orderOf g := by
    apply Function.IsPeriodicPt.minimalPeriod_dvd
    change (g • ·)^[orderOf g] x = x
    rw [smul_iterate]
    simp only [pow_orderOf_eq_one, one_smul]
  have hd0 : 0 < orderOf g := hg.orderOf_pos
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hdvd hd0
  have hm1 : m ≠ 1 := by
    intro h
    exact hx (Function.minimalPeriod_eq_one_iff_isFixedPt.1 (hm ▸ h))
  have hmx : g ^ m • x = x := by
    have := Function.isPeriodicPt_minimalPeriod (g • ·) x
    rw [← hm] at this
    simpa only [Function.IsPeriodicPt, Function.IsFixedPt, smul_iterate] using this
  by_contra hne
  have hh : g ^ m ≠ 1 := by
    intro h
    exact hne (Nat.dvd_antisymm hdvd (orderOf_dvd_of_pow_eq_one h))
  have hfix : ∀ k : ℕ, g ^ m • (g ^ k • x) = g ^ k • x := by
    intro k
    rw [← mul_smul, ← pow_add, add_comm, pow_add, mul_smul, hmx]
  have hdist : ∀ i j : ℕ, i < j → j < m → g ^ i • x ≠ g ^ j • x := by
    intro i j hij hj h
    have : g ^ (j - i) • x = x := by
      have e : g ^ j = g ^ i * g ^ (j - i) := by rw [← pow_add]; congr 1; omega
      rw [e, mul_smul] at h
      exact (MulAction.injective _ h).symm
    have hp : Function.IsPeriodicPt (g • ·) (j - i) x := by
      change (g • ·)^[j - i] x = x
      rw [smul_iterate]; exact this
    have := hp.minimalPeriod_le (by omega)
    omega
  have hm2 : m = 2 := by
    by_contra h
    have h3 : 2 < m := by omega
    exact hh (three_fixed (hdist 0 1 (by omega) (by omega)) (hdist 0 2 (by omega) h3)
      (hdist 1 2 (by omega) h3) (hfix 0) (hfix 1) (hfix 2))
  set y := g • x with hy
  have hgy : g • y = x := by
    have := hmx
    rw [hm2, pow_two, mul_smul] at this
    exact this
  obtain ⟨T, hT0, hT1⟩ := exists_triple (F := F) (x := y) (y := x) hx
  obtain ⟨k, hk⟩ := to_std T
  have ky : k • y = ∞ := by
    have := congrArg (fun U : Triple F => U 0) hk
    simp only [Function.Embedding.smul_apply] at this
    rw [hT0] at this
    exact this
  have kx : k • x = ((0 : F) : OnePoint F) := by
    have := congrArg (fun U : Triple F => U 1) hk
    simp only [Function.Embedding.smul_apply] at this
    rw [hT1] at this
    exact this
  obtain ⟨A, hA⟩ := ProjGenLinGroup.mk_surjective (k * g * k⁻¹)
  have h1 : mk A • (∞ : OnePoint F) = ((0 : F) : OnePoint F) := by
    rw [hA, ← ky, mul_smul, mul_smul, inv_smul_smul, hgy, kx]
  have h2 : mk A • ((0 : F) : OnePoint F) = ∞ := by
    rw [hA, ← kx, mul_smul, mul_smul, inv_smul_smul, ← hy, ky]
  have h3 := swap_sq A h1 h2
  rw [hA, conj_pow, conj_eq_one_iff] at h3
  apply hh
  rw [hm2]; exact h3

end Cycles

/-! ## The table for `PGL₂(F₇)` -/

lemma cycleType_of_period {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (d : ℕ)
    (h : ∀ x, σ x ≠ x → Function.minimalPeriod σ x = d) :
    σ.cycleType = Multiset.replicate σ.cycleType.card d := by
  rw [Multiset.eq_replicate_card]
  intro n hn
  rw [Equiv.Perm.cycleType_def, Multiset.mem_map] at hn
  obtain ⟨c, hc, rfl⟩ := hn
  change c ∈ σ.cycleFactorsFinset at hc
  have hc' := Equiv.Perm.mem_cycleFactorsFinset_iff.1 hc
  obtain ⟨x, hx, -⟩ := hc'.1
  have hxs : x ∈ c.supportFinset := Equiv.Perm.mem_supportFinset_iff.2 hx
  have hsx : σ x = c x := (hc'.2 x hxs).symm
  have hcyc : c = σ.cycleOf x := Equiv.Perm.cycle_is_cycleOf hxs hc
  have hpow : ∀ k : ℕ, (c ^ k) x = x ↔ (σ ^ k) x = x := by
    intro k; rw [hcyc, Equiv.Perm.cycleOf_pow_apply_self]
  have hper : Function.minimalPeriod σ x = orderOf c := by
    apply Nat.dvd_antisymm
    · apply Function.IsPeriodicPt.minimalPeriod_dvd
      change (⇑σ)^[orderOf c] x = x
      rw [← Equiv.Perm.coe_pow, ← hpow, pow_orderOf_eq_one]; rfl
    · apply orderOf_dvd_of_pow_eq_one
      rw [hc'.1.pow_eq_one_iff]
      refine ⟨x, hx, ?_⟩
      rw [hpow]
      have := Function.isPeriodicPt_minimalPeriod σ x
      rwa [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow] at this
  change c.supportFinset.card = d
  rw [← hc'.1.orderOf, ← hper]
  exact h x (by rw [hsx]; exact hx)

lemma cycleType_iff {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (d k : ℕ)
    (hd : 0 < d) (h : ∀ x, σ x ≠ x → Function.minimalPeriod σ x = d) :
    σ.cycleType = Multiset.replicate k d ↔ σ.supportFinset.card = k * d := by
  have e := cycleType_of_period σ d h
  have s := Equiv.Perm.sum_cycleType σ
  rw [e, Multiset.sum_replicate, smul_eq_mul] at s
  constructor
  · intro hk
    rw [hk, Multiset.card_replicate] at s
    exact s.symm
  · intro hk
    rw [e]; congr 1
    exact Nat.eq_of_mul_eq_mul_right hd (s.trans hk)

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- Normal forms of the elements of `PGL₂(F₇)`: bottom row `(1, d)` or `(0, 1)`. -/
abbrev Par := {t : ZMod 7 × ZMod 7 × ZMod 7 // t.1 * t.2.2 - t.2.1 ≠ 0} ⊕
  ({a : ZMod 7 // a ≠ 0} × ZMod 7)

def parEl : Par → PGL(2, ZMod 7)
  | .inl t => mk (mat t.1.1 t.1.2.1 1 t.1.2.2 (by simpa using t.2))
  | .inr p => mk (mat p.1.1 p.2 0 1 (by simpa using p.1.2))

/-- The inverse in `F₇` as a power. -/
def inv7 (z : ZMod 7) : ZMod 7 := z ^ 5

lemma inv7_eq : ∀ z : ZMod 7, z⁻¹ = inv7 z := by
  intro z
  by_cases h : z = 0
  · subst h; rw [_root_.inv_zero]; decide
  · exact inv_eq_of_mul_eq_one_right (by
      revert h; revert z; decide)

def parFun : Par → OnePoint (ZMod 7) → OnePoint (ZMod 7)
  | .inl t, Option.none => Option.some t.1.1
  | .inl t, Option.some z => if z + t.1.2.2 = 0 then Option.none
      else Option.some ((t.1.1 * z + t.1.2.1) * inv7 (z + t.1.2.2))
  | .inr _, Option.none => Option.none
  | .inr p, Option.some z => Option.some (p.1.1 * z + p.2)

lemma parEl_smul (p : Par) (x : OnePoint (ZMod 7)) : parEl p • x = parFun p x := by
  cases p with
  | inl t =>
    induction x using OnePoint.rec with
    | infty =>
      rw [parEl, mk_smul, smul_infty_eq_ite]
      change (if (1 : ZMod 7) = 0 then ∞ else ((t.1.1 / 1 : ZMod 7) : OnePoint (ZMod 7))) = _
      rw [if_neg one_ne_zero, div_one]; rfl
    | coe z =>
      rw [parEl, mk_smul, smul_some_eq_ite]
      change (if 1 * z + t.1.2.2 = 0 then ∞
        else (((t.1.1 * z + t.1.2.1) / (1 * z + t.1.2.2) : ZMod 7) : OnePoint (ZMod 7))) = _
      rw [one_mul, div_eq_mul_inv, inv7_eq]; rfl
  | inr q =>
    induction x using OnePoint.rec with
    | infty => exact aff_infty (Units.mk0 q.1.1 q.1.2) q.2
    | coe z => exact aff_coe (Units.mk0 q.1.1 q.1.2) q.2 z

lemma parEl_bij : Function.Bijective parEl := by
  constructor
  · rintro (⟨⟨a, b, d⟩, h⟩ | ⟨⟨a, ha⟩, b⟩) (⟨⟨a', b', d'⟩, h'⟩ | ⟨⟨a', ha'⟩, b'⟩) e <;>
      obtain ⟨u, hu⟩ := mk_eq.1 e
    · have h10 : (1 : ZMod 7) * u = 1 := hu 1 0
      have h00 : a * u = a' := hu 0 0
      have h01 : b * u = b' := hu 0 1
      have h11 : d * u = d' := hu 1 1
      rw [one_mul] at h10
      rw [h10, mul_one] at h00 h01 h11
      subst h00 h01 h11; rfl
    · have h10 : (1 : ZMod 7) * u = 0 := hu 1 0
      rw [one_mul] at h10
      exact absurd h10 u.ne_zero
    · have h10 : (0 : ZMod 7) * u = 1 := hu 1 0
      rw [zero_mul] at h10
      exact absurd h10 zero_ne_one
    · have h11 : (1 : ZMod 7) * u = 1 := hu 1 1
      have h00 : a * u = a' := hu 0 0
      have h01 : b * u = b' := hu 0 1
      rw [one_mul] at h11
      rw [h11, mul_one] at h00 h01
      subst h00 h01; rfl
  · intro g
    obtain ⟨A, rfl⟩ := ProjGenLinGroup.mk_surjective g
    have hd := det_ne A
    by_cases hc : A 1 0 = 0
    · rw [hc, mul_zero, sub_zero] at hd
      have h11 : A 1 1 ≠ 0 := right_ne_zero_of_mul hd
      have h00 : A 0 0 ≠ 0 := left_ne_zero_of_mul hd
      refine ⟨.inr (⟨A 0 0 / A 1 1, div_ne_zero h00 h11⟩, A 0 1 / A 1 1), ?_⟩
      refine mk_eq.2 ⟨Units.mk0 _ h11, fun i j => ?_⟩
      fin_cases i <;> fin_cases j
      · exact div_mul_cancel₀ _ h11
      · exact div_mul_cancel₀ _ h11
      · change 0 * A 1 1 = A 1 0
        rw [zero_mul, hc]
      · exact one_mul _
    · refine ⟨.inl ⟨(A 0 0 / A 1 0, A 0 1 / A 1 0, A 1 1 / A 1 0), ?_⟩, ?_⟩
      · have e : A 0 0 / A 1 0 * (A 1 1 / A 1 0) - A 0 1 / A 1 0 =
            (A 0 0 * A 1 1 - A 0 1 * A 1 0) / (A 1 0 * A 1 0) := by field_simp
        change A 0 0 / A 1 0 * (A 1 1 / A 1 0) - A 0 1 / A 1 0 ≠ 0
        rw [e]; exact div_ne_zero hd (mul_ne_zero hc hc)
      · refine mk_eq.2 ⟨Units.mk0 _ hc, fun i j => ?_⟩
        fin_cases i <;> fin_cases j
        · exact div_mul_cancel₀ _ hc
        · exact div_mul_cancel₀ _ hc
        · exact one_mul _
        · exact div_mul_cancel₀ _ hc

/-- The computable test for "order `d` and `8 - k d` fixed points". -/
def Test (d k : ℕ) (p : Par) : Prop :=
  (∀ x, (parFun p)^[d] x = x) ∧ (∀ j ∈ Finset.range d, 0 < j → ¬ ∀ x, (parFun p)^[j] x = x) ∧
    (Finset.univ.filter fun x => parFun p x ≠ x).card = k * d

instance (d k : ℕ) : DecidablePred (Test d k) := fun p => by unfold Test; infer_instance

lemma order_iff (p : Par) (d : ℕ) (hd : 0 < d) : orderOf (parEl p) = d ↔
    (∀ x, (parFun p)^[d] x = x) ∧ (∀ j ∈ Finset.range d, 0 < j → ¬ ∀ x, (parFun p)^[j] x = x) := by
  have key : ∀ j, parEl p ^ j = 1 ↔ ∀ x, (parFun p)^[j] x = x := by
    intro j
    have e : ∀ x : OnePoint (ZMod 7), parEl p ^ j • x = (parFun p)^[j] x := by
      intro x
      have f : (fun y : OnePoint (ZMod 7) => parEl p • y) = parFun p := funext (parEl_smul p)
      rw [← smul_iterate_apply, f]
    constructor
    · intro h x
      have := e x
      simp only [h, one_smul] at this
      exact this.symm
    · intro h
      apply pgl_faithful
      intro x
      rw [e]; exact h x
  rw [orderOf_eq_iff hd]
  simp only [ne_eq, key, Finset.mem_range]

lemma class_count (d k n : ℕ) (hd : 0 < d) (h : (Finset.univ.filter (Test d k)).card = n) :
    Nat.card {g : PGL(2, ZMod 7) // orderOf g = d ∧
      (MulAction.toPerm g : Equiv.Perm (OnePoint (ZMod 7))).cycleType = Multiset.replicate k d} = n := by
  have key : ∀ p : Par, Test d k p ↔ (orderOf (parEl p) = d ∧
      (MulAction.toPerm (parEl p) : Equiv.Perm (OnePoint (ZMod 7))).cycleType
        = Multiset.replicate k d) := by
    intro p
    unfold Test
    rw [← and_assoc, ← order_iff p d hd]
    apply and_congr_right
    intro ho
    have hfin : IsOfFinOrder (parEl p) := orderOf_pos_iff.1 (ho ▸ hd)
    have hper : ∀ x : OnePoint (ZMod 7), (MulAction.toPerm (parEl p) : Equiv.Perm _) x ≠ x →
        Function.minimalPeriod (MulAction.toPerm (parEl p) : Equiv.Perm (OnePoint (ZMod 7))) x = d :=
      fun x hx => (period_eq_order _ hfin x hx).trans ho
    rw [cycleType_iff _ d k hd hper]
    have : (MulAction.toPerm (parEl p) : Equiv.Perm (OnePoint (ZMod 7))).supportFinset
        = Finset.univ.filter fun x => parFun p x ≠ x := by
      ext x
      rw [Equiv.Perm.mem_supportFinset_iff, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      change parEl p • x ≠ x ↔ _
      rw [parEl_smul]
    rw [this]
  rw [← h, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact (Nat.card_congr ((Equiv.ofBijective parEl parEl_bij).subtypeEquiv key)).symm

set_option maxRecDepth 100000 in
lemma t1 : (Finset.univ.filter (Test 1 0)).card = 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma t2 : (Finset.univ.filter (Test 2 3)).card = 28 := by decide +kernel
set_option maxRecDepth 100000 in
lemma t2' : (Finset.univ.filter (Test 2 4)).card = 21 := by decide +kernel
set_option maxRecDepth 100000 in
lemma t3 : (Finset.univ.filter (Test 3 2)).card = 56 := by decide +kernel
set_option maxRecDepth 100000 in
lemma t4 : (Finset.univ.filter (Test 4 2)).card = 42 := by decide +kernel
set_option maxRecDepth 100000 in
lemma t6 : (Finset.univ.filter (Test 6 1)).card = 56 := by decide +kernel
set_option maxRecDepth 100000 in
lemma t7 : (Finset.univ.filter (Test 7 1)).card = 48 := by decide +kernel
set_option maxRecDepth 100000 in
lemma t8 : (Finset.univ.filter (Test 8 1)).card = 84 := by decide +kernel

/-- The number of elements of `PGL₂(F₇)` of order `d` with `k` cycles of length `d`
(and `8 - k d` fixed points). -/
noncomputable def cls (d k : ℕ) : ℕ := Nat.card {g : PGL(2, ZMod 7) // orderOf g = d ∧
  (MulAction.toPerm g : Equiv.Perm (OnePoint (ZMod 7))).cycleType = Multiset.replicate k d}

/-- x.grp.linear.projective-line.16.solution -/
theorem line16 :
    (Nat.card PGL(2, ZMod 7) = 336 ∧ Nat.card (OnePoint (ZMod 7)) = 8 ∧
      cls 1 0 = 1 ∧ cls 2 3 = 28 ∧ cls 2 4 = 21 ∧ cls 3 2 = 56 ∧ cls 4 2 = 42 ∧ cls 6 1 = 56 ∧
      cls 7 1 = 48 ∧ cls 8 1 = 84 ∧ 1 + 28 + 21 + 56 + 42 + 56 + 48 + 84 = 336) ∧
    ∀ (F : Type) [Field F] [DecidableEq F] (g : PGL(2, F)), IsOfFinOrder g →
      ∀ x : OnePoint F, g • x ≠ x → Function.minimalPeriod (g • ·) x = orderOf g := by
  refine ⟨⟨?_, ?_, class_count 1 0 1 (by norm_num) t1, class_count 2 3 28 (by norm_num) t2,
    class_count 2 4 21 (by norm_num) t2', class_count 3 2 56 (by norm_num) t3,
    class_count 4 2 42 (by norm_num) t4, class_count 6 1 56 (by norm_num) t6,
    class_count 7 1 48 (by norm_num) t7, class_count 8 1 84 (by norm_num) t8, rfl⟩,
    fun F _ _ g hg x hx => period_eq_order g hg x hx⟩
  · rw [← Nat.card_congr (Equiv.ofBijective parEl parEl_bij), Nat.card_eq_fintype_card]
    decide +kernel
  · rw [card_line, Nat.card_zmod]

/-! ## The quadratic extension -/

section Quadratic

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite F] [Finite E] [DecidableEq F]
  [DecidableEq E]

/-- x.grp.linear.projective-line.17.solution -/
theorem line17 (hE : Nat.card E = Nat.card F ^ 2) :
    ∃ φ : PGL(2, F) →* PGL(2, E),
      (∀ A : GL (Fin 2) F, φ (mk A) = mk (GeneralLinearGroup.map (algebraMap F E) A)) ∧
      Function.Injective φ ∧
      (∀ z : E, z ∉ Set.range (algebraMap F E) →
        IsCyclic ((MulAction.stabilizer PGL(2, E) (z : OnePoint E)).comap φ) ∧
        Nat.card ((MulAction.stabilizer PGL(2, E) (z : OnePoint E)).comap φ) = Nat.card F + 1 ∧
        ∀ w : E, w ∉ Set.range (algebraMap F E) →
          ∃ g : PGL(2, F), φ g • (z : OnePoint E) = (w : OnePoint E)) ∧
      (∀ g : PGL(2, F), (∀ x : OnePoint F, g • x ≠ x) → orderOf g ∣ Nat.card F + 1) := by
  set i := algebraMap F E with hi
  set M : GL (Fin 2) F →* GL (Fin 2) E := GeneralLinearGroup.map i with hM
  have Mval : ∀ (A : GL (Fin 2) F) (a b : Fin 2), M A a b = i (A a b) := fun A a b => rfl
  have hker : Subgroup.center (GL (Fin 2) F) ≤
      ((mk : GL (Fin 2) E →* PGL(2, E)).comp M).ker := by
    intro g hg
    rw [GeneralLinearGroup.center_eq_range_scalar] at hg
    obtain ⟨u, rfl⟩ := hg
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ProjGenLinGroup.mk_eq_one,
      GeneralLinearGroup.center_eq_range_scalar]
    refine ⟨Units.map i.toMonoidHom u, ?_⟩
    apply Units.ext
    ext a b
    change (Matrix.scalar (Fin 2) (i u)) a b = i ((Matrix.scalar (Fin 2) (u : F)) a b)
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply]
    split <;> simp
  let φ : PGL(2, F) →* PGL(2, E) := QuotientGroup.lift (Subgroup.center (GL (Fin 2) F))
    ((mk : GL (Fin 2) E →* PGL(2, E)).comp M) hker
  have hφ : ∀ A : GL (Fin 2) F, φ (mk A) = mk (M A) := fun A => rfl
  have φinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro g hg
    obtain ⟨A, rfl⟩ := ProjGenLinGroup.mk_surjective g
    rw [hφ, ← map_one (mk : GL (Fin 2) E →* PGL(2, E)), mk_eq] at hg
    obtain ⟨u, hu⟩ := hg
    have h00 : i (A 0 0) * u = 1 := hu 0 0
    have h01 : i (A 0 1) * u = 0 := hu 0 1
    have h10 : i (A 1 0) * u = 0 := hu 1 0
    have h11 : i (A 1 1) * u = 1 := hu 1 1
    have z01 : A 0 1 = 0 := by
      have := (mul_eq_zero.1 h01).resolve_right u.ne_zero
      exact i.injective (by rw [this, map_zero])
    have z10 : A 1 0 = 0 := by
      have := (mul_eq_zero.1 h10).resolve_right u.ne_zero
      exact i.injective (by rw [this, map_zero])
    have d : A 0 0 = A 1 1 := i.injective (mul_right_cancel₀ u.ne_zero (h00.trans h11.symm))
    have d0 : A 0 0 ≠ 0 := by
      intro h
      rw [h, map_zero, zero_mul] at h00
      exact zero_ne_one h00
    rw [← map_one (mk : GL (Fin 2) F →* PGL(2, F)), mk_eq]
    refine ⟨(Units.mk0 _ d0)⁻¹, fun a b => ?_⟩
    rw [Units.val_inv_eq_inv_val, Units.val_mk0]
    fin_cases a <;> fin_cases b
    · change A 0 0 * (A 0 0)⁻¹ = 1
      exact mul_inv_cancel₀ d0
    · change A 0 1 * (A 0 0)⁻¹ = 0
      rw [z01, zero_mul]
    · change A 1 0 * (A 0 0)⁻¹ = 0
      rw [z10, zero_mul]
    · change A 1 1 * (A 0 0)⁻¹ = 1
      rw [← d]
      exact mul_inv_cancel₀ d0
  have act : ∀ (A : GL (Fin 2) F) (z : E), z ∉ Set.range i →
      i (A 1 0) * z + i (A 1 1) ≠ 0 ∧
      (mk (M A) • (z : OnePoint E) = z ↔
        i (A 0 0) * z + i (A 0 1) = z * (i (A 1 0) * z + i (A 1 1))) := by
    intro A z hz
    have nz : i (A 1 0) * z + i (A 1 1) ≠ 0 := by
      intro h
      by_cases hc : A 1 0 = 0
      · rw [hc, map_zero, zero_mul, zero_add] at h
        have h11 : A 1 1 = 0 := i.injective (by rw [h, map_zero])
        have := det_ne A
        rw [hc, h11] at this
        simp at this
      · have hc' : i (A 1 0) ≠ 0 := (map_ne_zero i).2 hc
        apply hz
        refine ⟨-(A 1 1) / A 1 0, ?_⟩
        rw [map_div₀, map_neg, div_eq_iff hc']
        linear_combination (-1 : E) * h
    refine ⟨nz, ?_⟩
    rw [mk_smul, smul_some_eq_ite, Mval, Mval, Mval, Mval, if_neg nz, coe_eq_coe, div_eq_iff nz]
  have hfr : Module.finrank F E = 2 := by
    have h := Module.natCard_eq_pow_finrank (K := F) (V := E)
    rw [hE] at h
    exact (Nat.pow_right_injective Finite.one_lt_card h).symm
  have stab : ∀ z : E, z ∉ Set.range i →
      IsCyclic ((MulAction.stabilizer PGL(2, E) (z : OnePoint E)).comap φ) ∧
      Nat.card ((MulAction.stabilizer PGL(2, E) (z : OnePoint E)).comap φ) = Nat.card F + 1 ∧
      ∀ w : E, w ∉ Set.range i → ∃ g : PGL(2, F), φ g • (z : OnePoint E) = (w : OnePoint E) := by
    intro z hz
    set S := (MulAction.stabilizer PGL(2, E) (z : OnePoint E)).comap φ with hS
    have memS : ∀ A : GL (Fin 2) F, mk A ∈ S ↔ mk (M A) • (z : OnePoint E) = z := fun A => Iff.rfl
    let T : Subgroup (GL (Fin 2) F) := S.comap mk
    have eqv : ∀ A : T, i (A.1 0 0) * z + i (A.1 0 1) = z * (i (A.1 1 0) * z + i (A.1 1 1)) :=
      fun A => (act A.1 z hz).2.1 ((memS A.1).1 A.2)
    let lam : T →* Eˣ :=
      { toFun := fun A => Units.mk0 _ (act A.1 z hz).1
        map_one' := by
          apply Units.ext
          change i ((1 : Matrix (Fin 2) (Fin 2) F) 1 0) * z + i ((1 : Matrix (Fin 2) (Fin 2) F) 1 1) = 1
          simp
        map_mul' := by
          intro A B
          apply Units.ext
          change i ((A.1.val * B.1.val) 1 0) * z + i ((A.1.val * B.1.val) 1 1) =
            (i (A.1 1 0) * z + i (A.1 1 1)) * (i (B.1 1 0) * z + i (B.1 1 1))
          simp only [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
          linear_combination i (A.1 1 0) * eqv B }
    let N : Subgroup Eˣ := (Units.map i.toMonoidHom).range
    let ψ : T →* Eˣ ⧸ N := (QuotientGroup.mk' N).comp lam
    let π : T →* S :=
      { toFun := fun A => ⟨mk A.1, A.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have πs : Function.Surjective π := by
      rintro ⟨g, hg⟩
      obtain ⟨A, rfl⟩ := ProjGenLinGroup.mk_surjective g
      exact ⟨⟨A, hg⟩, rfl⟩
    have kk : π.ker = ψ.ker := by
      ext A
      have e1 : A ∈ π.ker ↔ A.1 ∈ Subgroup.center (GL (Fin 2) F) := by
        rw [MonoidHom.mem_ker, ← ProjGenLinGroup.mk_eq_one, Subtype.ext_iff]; rfl
      have e2 : A ∈ ψ.ker ↔ lam A ∈ N := by
        rw [MonoidHom.mem_ker]
        exact QuotientGroup.eq_one_iff _
      rw [e1, e2, GeneralLinearGroup.center_eq_range_scalar]
      constructor
      · rintro ⟨u, hu⟩
        refine ⟨u, ?_⟩
        apply Units.ext
        change i u = i (A.1 1 0) * z + i (A.1 1 1)
        rw [← hu]
        change i u = i ((Matrix.scalar (Fin 2) (u : F)) 1 0) * z +
          i ((Matrix.scalar (Fin 2) (u : F)) 1 1)
        simp
      · rintro ⟨u, hu⟩
        have h : i u = i (A.1 1 0) * z + i (A.1 1 1) := congrArg Units.val hu
        have c0 : A.1 1 0 = 0 := by
          by_contra hc
          have hc' : i (A.1 1 0) ≠ 0 := (map_ne_zero i).2 hc
          apply hz
          refine ⟨((u : F) - A.1 1 1) / A.1 1 0, ?_⟩
          rw [map_div₀, map_sub, div_eq_iff hc']
          linear_combination h
        have d : A.1 1 1 = u := by
          rw [c0, map_zero, zero_mul, zero_add] at h
          exact i.injective h.symm
        have q := eqv A
        rw [← h] at q
        have a0 : A.1 0 0 = u := by
          by_contra ha
          have ha' : i (A.1 0 0 - u) ≠ 0 := (map_ne_zero i).2 (sub_ne_zero.2 ha)
          apply hz
          refine ⟨-(A.1 0 1) / (A.1 0 0 - u), ?_⟩
          rw [map_div₀, map_neg, div_eq_iff ha', map_sub]
          linear_combination (-1 : E) * q
        have b0 : A.1 0 1 = 0 := by
          rw [a0] at q
          apply i.injective
          rw [map_zero]
          linear_combination q
        refine ⟨u, ?_⟩
        apply Units.ext
        ext a b
        change (Matrix.scalar (Fin 2) (u : F)) a b = A.1 a b
        fin_cases a <;> fin_cases b <;>
          simp only [Fin.zero_eta, Fin.mk_one, c0, d, a0, b0, Matrix.scalar_apply,
            Matrix.diagonal_apply_eq, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
            Matrix.diagonal_apply_ne]
    let f : S →* Eˣ ⧸ N := (QuotientGroup.kerLift ψ).comp
      (((QuotientGroup.quotientKerEquivOfSurjective π πs).symm.trans
        (QuotientGroup.quotientMulEquivOfEq kk)).toMonoidHom)
    have finj : Function.Injective f := by
      intro x y h
      exact ((QuotientGroup.quotientKerEquivOfSurjective π πs).symm.trans
        (QuotientGroup.quotientMulEquivOfEq kk)).injective (QuotientGroup.kerLift_injective ψ h)
    have : IsCyclic (Eˣ ⧸ N) :=
      isCyclic_of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
    have cyc : IsCyclic S := isCyclic_of_injective f finj
    have q1 : 1 < Nat.card F := Finite.one_lt_card
    have cN : Nat.card N = Nat.card F - 1 := by
      have inj : Function.Injective (Units.map i.toMonoidHom) :=
        Units.map_injective i.injective
      rw [← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv, Nat.card_units]
    have cQ : Nat.card (Eˣ ⧸ N) = Nat.card F + 1 := by
      have h := Subgroup.card_eq_card_quotient_mul_card_subgroup N
      rw [Nat.card_units, hE, cN] at h
      have e : Nat.card F ^ 2 - 1 = (Nat.card F + 1) * (Nat.card F - 1) := by
        have := Nat.sq_sub_sq (Nat.card F) 1
        simpa using this
      rw [e] at h
      exact (Nat.eq_of_mul_eq_mul_right (by omega) h).symm
    have up : Nat.card S ≤ Nat.card F + 1 :=
      cQ ▸ Nat.card_le_card_of_injective f finj
    letI := MulAction.compHom (OnePoint E) φ
    have orb := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup PGL(2, F)
      (z : OnePoint E))
    rw [Nat.card_prod, card_pgl] at orb
    have st : Nat.card (MulAction.stabilizer PGL(2, F) (z : OnePoint E)) = Nat.card S :=
      Nat.card_congr (Equiv.subtypeEquivRight fun g => Iff.rfl)
    rw [st] at orb
    set C : Set (OnePoint E) := (fun w : E => (w : OnePoint E)) '' (Set.range i)ᶜ with hC
    have cC : Nat.card C = Nat.card F ^ 2 - Nat.card F := by
      rw [hC, Nat.card_image_of_injective (fun a b h => coe_eq_coe.1 h), Nat.card_coe_set_eq,
        Set.ncard_compl, Set.ncard_range_of_injective i.injective, hE]
    have sub : MulAction.orbit PGL(2, F) (z : OnePoint E) ⊆ C := by
      rintro _ ⟨g, rfl⟩
      obtain ⟨A, rfl⟩ := ProjGenLinGroup.mk_surjective g
      change mk (M A) • (z : OnePoint E) ∈ C
      have nz := (act A z hz).1
      rw [mk_smul, smul_some_eq_ite, Mval, Mval, Mval, Mval, if_neg nz]
      refine ⟨_, ?_, rfl⟩
      rintro ⟨t, ht⟩
      rw [eq_div_iff nz] at ht
      have key : i (t * A 1 0 - A 0 0) * z = i (A 0 1 - t * A 1 1) := by
        rw [map_sub, map_sub, map_mul, map_mul]
        linear_combination ht
      by_cases hk : t * A 1 0 - A 0 0 = 0
      · rw [hk, map_zero, zero_mul] at key
        have hk2 : A 0 1 - t * A 1 1 = 0 := i.injective (by rw [← key, map_zero])
        apply det_ne A
        linear_combination (-(A 1 1)) * hk + A 1 0 * (-1 : F) * hk2
      · apply hz
        refine ⟨(A 0 1 - t * A 1 1) / (t * A 1 0 - A 0 0), ?_⟩
        rw [map_div₀, div_eq_iff ((map_ne_zero i).2 hk), ← key, mul_comm]
    have oC : Nat.card (MulAction.orbit PGL(2, F) (z : OnePoint E)) ≤ Nat.card C :=
      Nat.card_mono (Set.toFinite _) sub
    rw [cC] at oC
    have e : (Nat.card F + 1) * Nat.card F * (Nat.card F - 1) =
        (Nat.card F ^ 2 - Nat.card F) * (Nat.card F + 1) := by
      have : Nat.card F ^ 2 - Nat.card F = Nat.card F * (Nat.card F - 1) := by
        rw [Nat.mul_sub_one, sq]
      rw [this]; ring
    have pos : 0 < Nat.card F ^ 2 - Nat.card F := by
      have : Nat.card F < Nat.card F ^ 2 := by nlinarith
      omega
    have lo : Nat.card F + 1 ≤ Nat.card S := by
      apply Nat.le_of_mul_le_mul_left _ pos
      rw [← e, ← orb]
      exact Nat.mul_le_mul_right _ oC
    have cS : Nat.card S = Nat.card F + 1 := le_antisymm up lo
    refine ⟨cyc, cS, fun w hw => ?_⟩
    have oe : Nat.card (MulAction.orbit PGL(2, F) (z : OnePoint E)) =
        Nat.card F ^ 2 - Nat.card F := by
      rw [cS, e] at orb
      exact Nat.eq_of_mul_eq_mul_right (by omega) orb
    have : MulAction.orbit PGL(2, F) (z : OnePoint E) = C := by
      apply Set.eq_of_subset_of_ncard_le sub _ (Set.toFinite _)
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, cC, oe]
    have mem : (w : OnePoint E) ∈ C := ⟨w, hw, rfl⟩
    rw [← this] at mem
    exact mem
  refine ⟨φ, hφ, φinj, stab, ?_⟩
  intro g hg
  obtain ⟨A, rfl⟩ := ProjGenLinGroup.mk_surjective g
  have hc : A 1 0 ≠ 0 := fun h => hg ∞ ((fix_infty A).2 h)
  set a := A 0 0
  set b := A 0 1
  set c := A 1 0
  set d := A 1 1
  set χ : Polynomial F := Polynomial.X ^ 2 - Polynomial.C (a + d) * Polynomial.X
    + Polynomial.C (a * d - b * c) with hχ
  have hdeg : χ.natDegree = 2 := by rw [hχ]; compute_degree!
  have hmon : χ.Monic := by rw [hχ]; monicity!
  have noroot : ∀ μ : F, ¬χ.IsRoot μ := by
    intro μ h
    have h' : μ ^ 2 - (a + d) * μ + (a * d - b * c) = 0 := by
      simpa [hχ, Polynomial.IsRoot] using h
    apply hg (((μ - d) / c : F) : OnePoint F)
    have den : c * ((μ - d) / c) + d = μ := by field_simp; ring
    have num : a * ((μ - d) / c) + b = μ * ((μ - d) / c) := by
      field_simp
      linear_combination (-1 : F) * h'
    have μ0 : μ ≠ 0 := by
      intro h0
      apply det_ne A
      change a * d - b * c = 0
      rw [h0] at h'
      linear_combination h'
    rw [mk_smul, smul_some_eq_ite]
    change (if c * ((μ - d) / c) + d = 0 then ∞ else
      (((a * ((μ - d) / c) + b) / (c * ((μ - d) / c) + d) : F) : OnePoint F)) = _
    rw [den, if_neg μ0, num, mul_div_cancel_left₀ _ μ0]
  have irr : Irreducible χ := by
    rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro μ hμ
    exact noroot μ (Polynomial.mem_roots'.1 hμ).2
  have : Fact (Irreducible χ) := ⟨irr⟩
  have : Module.Finite F (AdjoinRoot χ) := hmon.finite_adjoinRoot
  have : Finite (AdjoinRoot χ) := Module.finite_of_finite F
  have fr : Module.finrank F (AdjoinRoot χ) = 2 := by
    rw [(AdjoinRoot.powerBasis irr.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hdeg]
  obtain ⟨ρ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := F) (K := AdjoinRoot χ) (L := E)
    (by rw [fr, hfr])
  set l := ρ (AdjoinRoot.root χ) with hl
  have lroot : l ^ 2 - (i a + i d) * l + (i a * i d - i b * i c) = 0 := by
    have h : Polynomial.aeval l χ = 0 := by
      rw [hl, Polynomial.aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
    simpa [hχ, ← hi] using h
  have lF : l ∉ Set.range i := by
    rintro ⟨μ, hμ⟩
    apply noroot μ
    apply i.injective
    rw [← hμ] at lroot
    simpa [hχ] using lroot
  have ic : i c ≠ 0 := (map_ne_zero i).2 hc
  set z := (l - i d) / i c with hz
  have zl : i c * z + i d = l := by rw [hz]; field_simp; ring
  have zF : z ∉ Set.range i := by
    rintro ⟨t, ht⟩
    apply lF
    exact ⟨c * t + d, by rw [map_add, map_mul, ht, zl]⟩
  have fz : mk (M A) • (z : OnePoint E) = z := by
    refine (act A z zF).2.2 ?_
    change i a * z + i b = z * (i c * z + i d)
    rw [zl, hz]
    field_simp
    linear_combination (-1 : E) * lroot
  obtain ⟨-, cS, -⟩ := stab z zF
  have mem : mk A ∈ (MulAction.stabilizer PGL(2, E) (z : OnePoint E)).comap φ := fz
  have := orderOf_dvd_natCard (⟨mk A, mem⟩ :
    (MulAction.stabilizer PGL(2, E) (z : OnePoint E)).comap φ)
  rwa [Subgroup.orderOf_mk, cS] at this

end Quadratic

/-! ## The subgroup `PGL₂(F₅)` of `S₆` -/

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- x.grp.linear.projective-line.18.solution -/
theorem line18 :
    let X := OnePoint (ZMod 5)
    let H5 : Subgroup (Equiv.Perm X) := (MulAction.toPermHom PGL(2, ZMod 5) X).range
    Nat.card X = 6 ∧ Function.Injective (MulAction.toPermHom PGL(2, ZMod 5) X) ∧
    Nat.card H5 = 120 ∧ H5.index = 6 ∧
    (∀ x y : X, ∃ h ∈ H5, h x = y) ∧ (∀ x : X, ∃ h ∈ H5, h x ≠ x) ∧
    (∀ (σ : Equiv.Perm X) (x : X),
      H5.map (MulAut.conj σ).toMonoidHom ≠ MulAction.stabilizer (Equiv.Perm X) x) ∧
    ¬ H5 ≤ alternatingGroup X ∧
    Nat.card (H5 ⊓ alternatingGroup X : Subgroup (Equiv.Perm X)) = 60 ∧
    H5 ⊓ alternatingGroup X = (H (ZMod 5)).map (MulAction.toPermHom PGL(2, ZMod 5) X) := by
  intro X H5
  set f := MulAction.toPermHom PGL(2, ZMod 5) X with hf
  have cX : Nat.card X = 6 := by
    change Nat.card (OnePoint (ZMod 5)) = 6
    rw [card_line, Nat.card_zmod]
  have finj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro g hg
    apply pgl_faithful
    intro x
    exact congrArg (fun σ : Equiv.Perm X => σ x) hg
  have cG : Nat.card PGL(2, ZMod 5) = 120 := by rw [card_pgl, Nat.card_zmod]
  have cH : Nat.card H5 = 120 := by
    rw [← cG]; exact (Nat.card_congr (MonoidHom.ofInjective finj).toEquiv).symm
  have cS : Nat.card (Equiv.Perm X) = 720 := by
    have : Finite X := inferInstanceAs (Finite (Option (ZMod 5)))
    rw [Nat.card_perm, cX]; rfl
  have idx : H5.index = 6 := by
    have h := H5.card_mul_index
    rw [cH, cS] at h
    omega
  have trans : ∀ x y : X, ∃ h ∈ H5, h x = y := by
    intro x y
    obtain ⟨g1, -, h1⟩ := from_infty (F := ZMod 5) x
    obtain ⟨g2, -, h2⟩ := from_infty (F := ZMod 5) y
    refine ⟨f (g2 * g1⁻¹), ⟨_, rfl⟩, ?_⟩
    change (g2 * g1⁻¹) • x = y
    rw [mul_smul, ← h1, inv_smul_smul, h2]
  have nofix : ∀ x : X, ∃ h ∈ H5, h x ≠ x := by
    intro x
    have : ∃ y : X, y ≠ x := by
      change ∃ y : OnePoint (ZMod 5), y ≠ x
      induction x using OnePoint.rec with
      | infty => exact ⟨((0 : ZMod 5) : OnePoint (ZMod 5)), coe_ne_infty _⟩
      | coe z => exact ⟨∞, (coe_ne_infty _).symm⟩
    obtain ⟨y, hy⟩ := this
    obtain ⟨h, hh, e⟩ := trans x y
    exact ⟨h, hh, e ▸ hy⟩
  have notconj : ∀ (σ : Equiv.Perm X) (x : X),
      H5.map (MulAut.conj σ).toMonoidHom ≠ MulAction.stabilizer (Equiv.Perm X) x := by
    intro σ x h
    obtain ⟨k, hk, hne⟩ := nofix (σ⁻¹ x)
    have : MulAut.conj σ k ∈ H5.map (MulAut.conj σ).toMonoidHom := ⟨k, hk, rfl⟩
    rw [h] at this
    change (σ * k * σ⁻¹) x = x at this
    apply hne
    apply σ.injective
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at this
    rw [this]; simp
  have odd2 : Nat.card (ZMod 5) ≠ 2 := by rw [Nat.card_zmod]; decide
  have h5odd : Odd (Nat.card (ZMod 5)) := by rw [Nat.card_zmod]; decide
  have le : (H (ZMod 5)).map f ≤ H5 ⊓ alternatingGroup X := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨⟨g, rfl⟩, Equiv.Perm.mem_alternatingGroup.2 (sg_H odd2 g hg)⟩
  have nle : ¬ H5 ≤ alternatingGroup X := by
    intro h
    obtain ⟨g, hg⟩ := odd_element (F := ZMod 5) h5odd
    have := Equiv.Perm.mem_alternatingGroup.1 (h ⟨g, rfl⟩)
    change sg g = 1 at this
    rw [hg] at this
    exact absurd this (by decide)
  have cP : Nat.card ((H (ZMod 5)).map f) = 60 := by
    rw [← Nat.card_congr ((H (ZMod 5)).equivMapOfInjective f finj).toEquiv]
    have h := (H (ZMod 5)).card_mul_index
    rw [cG, index_H, squares_odd h5odd] at h
    omega
  have eq : H5 ⊓ alternatingGroup X = (H (ZMod 5)).map f := by
    symm
    apply Subgroup.eq_of_le_of_card_ge le
    rw [cP]
    have d1 : Nat.card (H5 ⊓ alternatingGroup X : Subgroup (Equiv.Perm X)) ∣ 120 :=
      cH ▸ Subgroup.card_dvd_of_le inf_le_left
    have d2 : 60 ∣ Nat.card (H5 ⊓ alternatingGroup X : Subgroup (Equiv.Perm X)) :=
      cP ▸ Subgroup.card_dvd_of_le le
    have ne : Nat.card (H5 ⊓ alternatingGroup X : Subgroup (Equiv.Perm X)) ≠ 120 := by
      intro h
      have : H5 ⊓ alternatingGroup X = H5 :=
        Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [h, cH])
      exact nle (this ▸ inf_le_right)
    obtain ⟨k, hk⟩ := d2
    rw [hk] at d1 ne ⊢
    have : k ∣ 2 := Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 60) d1
    have := Nat.le_of_dvd two_pos this
    have : k ≠ 0 := by rintro rfl; simp at d1
    omega
  exact ⟨cX, finj, cH, idx, trans, nofix, notconj, nle, eq ▸ cP, eq⟩

/-! ## Counting in projective space -/

section Space

open Arche.Lessons.Astra.LinearProjectiveSpace1.Duality
  Arche.Lessons.Astra.LinearProjectiveSpace1.Hyperplanes
  Arche.Lessons.Astra.LinearProjectiveSpace1.Space
  Arche.Lessons.Astra.LinearProjectiveSpace1
open Module Projectivization
open scoped LinearAlgebra.Projectivization

lemma card_sigma_const {α : Type*} [Finite α] {β : α → Type*} [∀ a, Finite (β a)] (k : ℕ)
    (h : ∀ a, Nat.card (β a) = k) : Nat.card (Σ a, β a) = Nat.card α * k := by
  have := Fintype.ofFinite α
  rw [Nat.card_sigma, Finset.sum_congr rfl fun a _ => h a, Finset.sum_const, Finset.card_univ,
    Nat.card_eq_fintype_card, smul_eq_mul]

/-- The hyperplanes of `F⁴` through a line are as many as the points of the line. -/
lemma planes_through {F : Type*} [Field F] [Finite F] (hq : Nat.card F = 2) (L : Line 4 F) :
    Nat.card {P : Hyper 4 F // L.val ≤ P.val} = 3 := by
  have dimQ : finrank F (Vec 4 F ⧸ L.val) = 2 := by
    have h := Submodule.finrank_quotient_add_finrank L.val
    have e : finrank F (Vec 4 F) = 4 := by simp [Vec]
    rw [L.property, e] at h; omega
  have dimc : ∀ W : Submodule F (Vec 4 F ⧸ L.val),
      finrank F (W.comap L.val.mkQ) = finrank F W + 2 := by
    intro W
    have hle : L.val ≤ W.comap L.val.mkQ := by
      intro x hx
      rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hx]
      exact zero_mem _
    have h := LinearMap.finrank_range_add_finrank_ker
      (L.val.mkQ.comp (W.comap L.val.mkQ).subtype)
    rw [LinearMap.range_comp, Submodule.range_subtype,
      Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective _), LinearMap.ker_comp,
      Submodule.ker_mkQ, (Submodule.comapSubtypeEquivOfLe hle).finrank_eq, L.property] at h
    omega
  let f : {W : Submodule F (Vec 4 F ⧸ L.val) // finrank F W = 1} →
      {P : Hyper 4 F // L.val ≤ P.val} := fun W =>
    ⟨⟨W.val.comap L.val.mkQ, by rw [dimc, W.property]⟩, by
      intro x hx
      change x ∈ W.val.comap L.val.mkQ
      rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hx]
      exact zero_mem _⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b h
      have : a.val.comap L.val.mkQ = b.val.comap L.val.mkQ := congrArg (fun x => x.val.val) h
      exact Subtype.ext (Submodule.comap_injective_of_surjective (Submodule.mkQ_surjective _) this)
    · rintro ⟨⟨P, hP⟩, hL⟩
      have e : (P.map L.val.mkQ).comap L.val.mkQ = P := by
        rw [Submodule.comap_map_mkQ, sup_eq_right.2 hL]
      have d := dimc (P.map L.val.mkQ)
      rw [e] at d
      exact ⟨⟨P.map L.val.mkQ, by omega⟩, Subtype.ext (Subtype.ext e)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij),
    ← Nat.card_congr (Projectivization.equivSubmodule F (Vec 4 F ⧸ L.val)),
    Projectivization.card_of_finrank F _ dimQ, hq]
  decide

/-- x.grp.linear.projective-space.01.solution -/
theorem space01 :
    (∀ (F : Type) [Field F] [Finite F], Nat.card F = 4 →
      Nat.card (Point 3 F) = 21 ∧ Nat.card (Line 3 F) = 21 ∧
      (∀ L : Line 3 F, Nat.card (On L.val) = 5) ∧ (∀ p : Point 3 F, Nat.card (Through p) = 5)) ∧
    (∀ (F : Type) [Field F] [Finite F], Nat.card F = 3 →
      Nat.card (Point 4 F) = 40 ∧ Nat.card (Line 4 F) = 130 ∧
      Nat.card {P : Submodule F (Fin 4 → F) // finrank F P = 3} = 40 ∧
      (∀ p : Point 4 F, Nat.card (Through p) = 13) ∧
      (∀ L : Line 4 F, Nat.card (On L.val) = 4) ∧
      Nat.card {x : Point 4 F × Line 4 F // x.1.submodule ≤ x.2.val} = 520) ∧
    (∀ (F : Type) [Field F] [Finite F], Nat.card F = 2 →
      Nat.card (Point 4 F) = 15 ∧ (∀ p : Point 4 F, Nat.card (Through p) = 7) ∧
      (∀ L : Line 4 F, Nat.card {P : Hyper 4 F // L.val ≤ P.val} = 3) ∧
      Nat.card {t : Point 4 F × Line 4 F × Hyper 4 F //
        t.1.submodule ≤ t.2.1.val ∧ t.2.1.val ≤ t.2.2.val} = 315) := by
  refine ⟨?_, ?_, ?_⟩
  · intro F _ _ hq
    have C := counts (n := 3) (F := F) (by norm_num)
    obtain ⟨-, hp, -, -, hon, hl, hth, -⟩ := C
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hp, hq]; norm_num
    · rw [hq] at hl
      have : (Nat.card (Line 3 F) : ℚ) = 21 := by rw [hl]; norm_num
      exact_mod_cast this
    · intro L; rw [hon L, hq]
    · intro p; rw [hth p, hq]; norm_num
  · intro F _ _ hq
    have C := counts (n := 4) (F := F) (by norm_num)
    obtain ⟨-, hp, -, hh, hon, hl, hth, -⟩ := C
    have np : Nat.card (Point 4 F) = 40 := by rw [hp, hq]; norm_num
    have t13 : ∀ p : Point 4 F, Nat.card (Through p) = 13 := fun p => by rw [hth p, hq]; norm_num
    refine ⟨np, ?_, ?_, t13, ?_, ?_⟩
    · rw [hq] at hl
      have : (Nat.card (Line 4 F) : ℚ) = 130 := by rw [hl]; norm_num
      exact_mod_cast this
    · rw [← np, ← hh]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun P =>
        ⟨fun h => congrArg (· + 1) h, fun h => Nat.succ.inj h⟩)
    · intro L; rw [hon L, hq]
    · rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype
        (fun (p : Point 4 F) (L : Line 4 F) => p.submodule ≤ L.val)),
        card_sigma_const 13 t13, np]
  · intro F _ _ hq
    have C := counts (n := 4) (F := F) (by norm_num)
    obtain ⟨-, hp, -, -, -, -, hth, -⟩ := C
    have np : Nat.card (Point 4 F) = 15 := by rw [hp, hq]; decide
    have t7 : ∀ p : Point 4 F, Nat.card (Through p) = 7 := fun p => by rw [hth p, hq]; decide
    refine ⟨np, t7, planes_through hq, ?_⟩
    let e : {t : Point 4 F × Line 4 F × Hyper 4 F //
        t.1.submodule ≤ t.2.1.val ∧ t.2.1.val ≤ t.2.2.val} ≃
        Σ p : Point 4 F, Σ L : Through p, {P : Hyper 4 F // L.val.val ≤ P.val} :=
      { toFun := fun t => ⟨t.val.1, ⟨t.val.2.1, t.property.1⟩, ⟨t.val.2.2, t.property.2⟩⟩
        invFun := fun s => ⟨(s.1, s.2.1.val, s.2.2.val), s.2.1.property, s.2.2.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have inner : ∀ p : Point 4 F,
        Nat.card (Σ L : Through p, {P : Hyper 4 F // L.val.val ≤ P.val}) = 21 := fun p => by
      rw [card_sigma_const 3 (fun L : Through p => planes_through hq L.val), t7 p]
    rw [Nat.card_congr e, card_sigma_const 21 inner, np]

/-! ### Fixed points and fixed lines -/

lemma eigen_count {F : Type*} [Field F] [Finite F] (g : GL (Fin 3) F) :
    Nat.card {v : Fin 3 → F // v ≠ 0 ∧ ∃ a : F, a ≠ 0 ∧ g.val *ᵥ v = a • v} =
      Nat.card {p : Point 3 F // g • p = p} * (Nat.card F - 1) := by
  have key : ∀ (v : Fin 3 → F) (hv : v ≠ 0), g • Projectivization.mk F v hv =
      Projectivization.mk F v hv ↔ ∃ a : F, a ≠ 0 ∧ g.val *ᵥ v = a • v := by
    intro v hv
    rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, a.ne_zero, ha.symm⟩
    · rintro ⟨a, ha, h⟩
      exact ⟨Units.mk0 a ha, h.symm⟩
  have hp : ∀ p : {p : Point 3 F // g • p = p}, ∃ a : F, a ≠ 0 ∧ g.val *ᵥ p.val.rep = a • p.val.rep :=
    fun p => (key _ p.val.rep_ne_zero).1 (by rw [mk_rep]; exact p.property)
  let f : {p : Point 3 F // g • p = p} × Fˣ →
      {v : Fin 3 → F // v ≠ 0 ∧ ∃ a : F, a ≠ 0 ∧ g.val *ᵥ v = a • v} := fun x =>
    ⟨(x.2 : F) • x.1.val.rep, smul_ne_zero x.2.ne_zero x.1.val.rep_ne_zero, by
      obtain ⟨a, ha, h⟩ := hp x.1
      exact ⟨a, ha, by rw [mulVec_smul, h, smul_comm]⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨p, a⟩ ⟨q, b⟩ h
      have h' : (a : F) • p.val.rep = (b : F) • q.val.rep := congrArg Subtype.val h
      have pq : p.val = q.val := by
        rw [← mk_rep p.val, ← mk_rep q.val, Projectivization.mk_eq_mk_iff]
        refine ⟨a⁻¹ * b, ?_⟩
        change ((a⁻¹ * b : Fˣ) : F) • q.val.rep = p.val.rep
        rw [Units.val_mul, mul_smul, ← h', smul_smul, Units.inv_mul, one_smul]
      have pq' : p = q := Subtype.ext pq
      subst pq'
      have ab : a = b := Units.ext (smul_left_injective F p.val.rep_ne_zero h')
      rw [ab]
    · rintro ⟨v, hv, he⟩
      let p : {p : Point 3 F // g • p = p} := ⟨Projectivization.mk F v hv, (key v hv).2 he⟩
      obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F v hv
      refine ⟨(p, a⁻¹), Subtype.ext ?_⟩
      change ((a⁻¹ : Fˣ) : F) • (Projectivization.mk F v hv).rep = v
      rw [← ha]
      exact inv_smul_smul a v
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_prod, Nat.card_units]

/-- Fixed points and fixed lines of `g` on the projective plane are both `n`. -/
def Fixes {F : Type*} [Field F] (g : GL (Fin 3) F) (n : ℕ) : Prop :=
  Nat.card {p : Point 3 F // g • p = p} = n ∧
    Nat.card {L : Line 3 F // image g L.val = L.val} = n

lemma fixes_of_count {F : Type*} [Field F] [Finite F] (g : GL (Fin 3) F) (n : ℕ)
    (hq : 1 < Nat.card F)
    (h : Nat.card {v : Fin 3 → F // v ≠ 0 ∧ ∃ a : F, a ≠ 0 ∧ g.val *ᵥ v = a • v} =
      n * (Nat.card F - 1)) : Fixes g n := by
  rw [eigen_count] at h
  have hp : Nat.card {p : Point 3 F // g • p = p} = n :=
    Nat.eq_of_mul_eq_mul_right (by omega) h
  refine ⟨hp, ?_⟩
  have e : FixedH g ≃ {L : Line 3 F // image g L.val = L.val} :=
    { toFun := fun H => ⟨⟨H.val.val, by have := H.val.property; omega⟩,
        congrArg Subtype.val H.property⟩
      invFun := fun L => ⟨⟨L.val.val, by have := L.val.property; omega⟩, Subtype.ext L.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr ((fixed g).trans e)).symm.trans hp

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

def gl {p : ℕ} [Fact p.Prime] (M : Matrix (Fin 3) (Fin 3) (ZMod p)) (h : M.det ≠ 0) :
    GL (Fin 3) (ZMod p) := GeneralLinearGroup.mkOfDetNeZero M h

lemma fixes_gl {p : ℕ} [Fact p.Prime] (M : Matrix (Fin 3) (Fin 3) (ZMod p)) (h : M.det ≠ 0)
    (n : ℕ) (hc : Fintype.card {v : Fin 3 → ZMod p //
      v ≠ 0 ∧ ∃ a : ZMod p, a ≠ 0 ∧ M *ᵥ v = a • v} = n * (p - 1)) : Fixes (gl M h) n := by
  apply fixes_of_count
  · rw [Nat.card_zmod]; exact (Fact.out : p.Prime).one_lt
  · rw [Nat.card_zmod, Nat.card_eq_fintype_card]; exact hc

def Ma : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![0, 0, 1; 1, 0, 0; 0, 1, 0]
def Mb : Matrix (Fin 3) (Fin 3) (ZMod 3) := !![1, 0, 0; 0, 1, 0; 0, 0, 2]
def Mc : Matrix (Fin 3) (Fin 3) (ZMod 3) := !![1, 1, 0; 0, 1, 0; 0, 0, 1]
def Md : Matrix (Fin 3) (Fin 3) (ZMod 3) := !![1, 1, 0; 0, 1, 1; 0, 0, 1]
def Me : Matrix (Fin 3) (Fin 3) (ZMod 3) := !![0, 2, 0; 1, 0, 0; 0, 0, 1]
def Mf : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![0, 0, 1; 1, 0, 1; 0, 1, 0]

lemma da : Ma.det ≠ 0 := by rw [det_fin_three]; decide
lemma db : Mb.det ≠ 0 := by rw [det_fin_three]; decide
lemma dc : Mc.det ≠ 0 := by rw [det_fin_three]; decide
lemma dd : Md.det ≠ 0 := by rw [det_fin_three]; decide
lemma de : Me.det ≠ 0 := by rw [det_fin_three]; decide
lemma df : Mf.det ≠ 0 := by rw [det_fin_three]; decide

/-- x.grp.linear.projective-space.02.solution -/
theorem space02 :
    Fixes (gl Ma da) 1 ∧ Fixes (gl Mb db) 5 ∧ Fixes (gl Mc dc) 4 ∧ Fixes (gl Md dd) 1 ∧
      Fixes (gl Me de) 1 ∧ Fixes (gl Mf df) 0 :=
  ⟨fixes_gl _ _ _ (by decide +kernel), fixes_gl _ _ _ (by decide +kernel),
    fixes_gl _ _ _ (by decide +kernel), fixes_gl _ _ _ (by decide +kernel),
    fixes_gl _ _ _ (by decide +kernel), fixes_gl _ _ _ (by decide +kernel)⟩

/-- x.grp.linear.projective-space.03.solution -/
theorem space03 {n : ℕ} {F : Type*} [Field F] (g : GL (Fin n) F) (d : Fin n → Fˣ) (c : Fˣ)
    (h1 : ∀ i, g.val *ᵥ Pi.single i 1 = (d i : F) • Pi.single i 1)
    (h2 : g.val *ᵥ (∑ i, Pi.single i 1) = (c : F) • ∑ i, Pi.single i 1) :
    (∀ i, d i = c) ∧ g.val = (c : F) • (1 : Matrix (Fin n) (Fin n) F) := by
  have sum : ∀ (a : Fin n → F) (j : Fin n),
      (∑ i, a i • Pi.single (M := fun _ => F) i 1) j = a j := by
    intro a j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hd : ∀ i, d i = c := by
    intro j
    apply Units.ext
    rw [mulVec_sum, Finset.sum_congr rfl fun i _ => h1 i, Finset.smul_sum] at h2
    have := congrFun h2 j
    rwa [sum, sum] at this
  refine ⟨hd, ?_⟩
  ext i j
  have := congrFun (h1 j) i
  rw [mulVec_single_one] at this
  change g.val i j = _ at this
  rw [this, hd]
  simp [Matrix.smul_apply, Matrix.one_apply, Pi.single_apply]

/-! ### Frames -/

open Arche.Lessons.Astra.LinearProjectiveSpace1.Frames

variable {F : Type*} [Field F] {n : ℕ}

/-- No `n` of the `n + 1` points lie on a hyperplane. -/
def General (f : Fin (n + 1) → Point n F) : Prop :=
  Function.Injective f ∧ ∀ s, ¬∃ P : Hyper n F, ∀ i, i ≠ s → (f i).submodule ≤ P.val

lemma spans_iff [NeZero n] (y : Fin n → Point n F) :
    spans y ↔ ¬∃ P : Hyper n F, ∀ i, (y i).submodule ≤ P.val := by
  have e : finrank F (Fin n → F) = n := by simp
  constructor
  · rintro h ⟨P, hP⟩
    have : (⊤ : Submodule F (Fin n → F)) ≤ P.val := h ▸ iSup_le hP
    have hP' := P.property
    rw [top_le_iff.1 this, finrank_top, e] at hP'
    omega
  · intro h
    by_contra hs
    obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hs)
    have d := Module.Dual.finrank_ker_add_one_of_ne_zero hφ
    rw [e] at d
    exact h ⟨⟨LinearMap.ker φ, d⟩, fun i =>
      (le_iSup (fun i => (y i).submodule) i).trans hle⟩

lemma general_iff (hn : 2 ≤ n) (f : Fin (n + 1) → Point n F) :
    General f ↔ frame (fun i => f i.castSucc, f (Fin.last n)) := by
  have : NeZero n := ⟨by omega⟩
  have upd : ∀ (j : Fin n) (P : Hyper n F),
      (∀ k, (Function.update (fun i : Fin n => f i.castSucc) j (f (Fin.last n)) k).submodule ≤ P.val)
        ↔ ∀ i, i ≠ j.castSucc → (f i).submodule ≤ P.val := by
    intro j P
    constructor
    · intro h i hi
      induction i using Fin.lastCases with
      | last => simpa using h j
      | cast k =>
        have hk : k ≠ j := fun e => hi (by rw [e])
        simpa [Function.update_of_ne hk] using h k
    · intro h k
      by_cases hk : k = j
      · subst hk
        rw [Function.update_self]
        exact h _ (Fin.castSucc_lt_last k).ne'
      · rw [Function.update_of_ne hk]
        exact h _ (fun e => hk (Fin.castSucc_injective _ e))
  have lst : ∀ (P : Hyper n F), (∀ k : Fin n, (f k.castSucc).submodule ≤ P.val)
      ↔ ∀ i, i ≠ Fin.last n → (f i).submodule ≤ P.val := by
    intro P
    constructor
    · intro h i hi
      induction i using Fin.lastCases with
      | last => exact absurd rfl hi
      | cast k => exact h k
    · intro h k
      exact h _ (Fin.castSucc_lt_last k).ne
  have main : frame (fun i => f i.castSucc, f (Fin.last n)) ↔
      ∀ s, ¬∃ P : Hyper n F, ∀ i, i ≠ s → (f i).submodule ≤ P.val := by
    unfold frame
    constructor
    · rintro ⟨h0, h⟩ s
      induction s using Fin.lastCases with
      | last =>
        rintro ⟨P, hP⟩
        exact (spans_iff _).1 h0 ⟨P, (lst P).2 hP⟩
      | cast j =>
        rintro ⟨P, hP⟩
        exact (spans_iff _).1 (h j) ⟨P, (upd j P).2 hP⟩
    · intro h
      refine ⟨(spans_iff _).2 fun ⟨P, hP⟩ => h (Fin.last n) ⟨P, (lst P).1 hP⟩,
        fun j => (spans_iff _).2 fun ⟨P, hP⟩ => h j.castSucc ⟨P, (upd j P).1 hP⟩⟩
  rw [main]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  intro i k hik
  by_contra ne
  have : ∃ s : Fin (n + 1), s ≠ i ∧ s ≠ k := by
    have : ({i, k} : Finset (Fin (n + 1))).card < (Finset.univ : Finset (Fin (n + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt Finset.card_le_two (by omega)
    obtain ⟨s, -, hs⟩ := Finset.exists_mem_notMem_of_card_lt_card this
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    exact ⟨s, hs⟩
  obtain ⟨s, si, sk⟩ := this
  set A : Finset (Fin (n + 1)) := (Finset.univ.erase s).erase k with hA
  have cA : A.card = n - 1 := by
    rw [hA, Finset.card_erase_of_mem (by simp [Ne.symm sk]),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  set S := Submodule.span F (Set.range fun t : A => (f t.val).rep) with hS
  have small : finrank F S < n := by
    have h1 : finrank F S ≤ Fintype.card A :=
      finrank_range_le_card (R := F) (fun t : A => (f t.val).rep)
    rw [Fintype.card_coe, cA] at h1
    omega
  have lt : S < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro h
    rw [h, finrank_top, Module.finrank_fin_fun] at small
    omega
  obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ lt
  have d := Module.Dual.finrank_ker_add_one_of_ne_zero hφ
  rw [Module.finrank_fin_fun] at d
  have inA : ∀ t ∈ A, (f t).submodule ≤ LinearMap.ker φ := by
    intro t ht
    rw [← mk_rep (f t), submodule_mk, Submodule.span_singleton_le_iff_mem]
    exact hle (Submodule.subset_span ⟨⟨t, ht⟩, rfl⟩)
  refine h s ⟨⟨LinearMap.ker φ, d⟩, fun t ht => ?_⟩
  by_cases tk : t = k
  · rw [tk, ← hik]
    exact inA i (by simp [hA, ne, Ne.symm si])
  · exact inA t (by simp [hA, tk, ht])

lemma general_count [Finite F] (hn : 2 ≤ n) :
    Nat.card {f : Fin (n + 1) → Point n F // General f} =
      Nat.card (GL (Fin n) F) / (Nat.card F - 1) := by
  have : NeZero n := ⟨by omega⟩
  have : Nonempty (Fin n) := ⟨0⟩
  have c := count (F := F) (n := n)
  rw [← c.2, ← c.1]
  refine Nat.card_congr
    { toFun := fun f => ⟨(fun i => f.val i.castSucc, f.val (Fin.last n)), (general_iff hn _).1 f.2⟩
      invFun := fun x => ⟨Fin.snoc x.val.1 x.val.2, (general_iff hn _).2 (by
        simpa using x.2)⟩
      left_inv := fun f => Subtype.ext (Fin.snoc_init_self f.val)
      right_inv := fun x => Subtype.ext (by simp) }

/-- The class of `diag(1, x, y)`. -/
def dg (x y : (ZMod 3)ˣ) : PGL(Fin 3, ZMod 3) :=
  mk (GeneralLinearGroup.mkOfDetNeZero (diagonal ![1, (x : ZMod 3), y]) (by
    rw [det_diagonal, Fin.prod_univ_three]
    simp))

def e3 (i : Fin 3) : Point 3 (ZMod 3) :=
  Projectivization.mk (ZMod 3) (Pi.single i 1) (by simp)

def u3 (a b c : ZMod 3) (h : (![a, b, c] : Fin 3 → ZMod 3) ≠ 0) : Point 3 (ZMod 3) :=
  Projectivization.mk (ZMod 3) ![a, b, c] h

lemma dg_point (x y : (ZMod 3)ˣ) (v : Fin 3 → ZMod 3) (hv : v ≠ 0) (w : Fin 3 → ZMod 3)
    (hw : w ≠ 0) : dg x y • Projectivization.mk (ZMod 3) v hv = Projectivization.mk (ZMod 3) w hw ↔
      ∃ a : (ZMod 3)ˣ, a • w = diagonal ![1, (x : ZMod 3), y] *ᵥ v := by
  change (GeneralLinearGroup.mkOfDetNeZero (diagonal ![1, (x : ZMod 3), y]) _ :
    GL (Fin 3) (ZMod 3)) • Projectivization.mk (ZMod 3) v hv = _ ↔ _
  rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff]
  rfl

lemma dg_fixes (x y : (ZMod 3)ˣ) (i : Fin 3) : dg x y • e3 i = e3 i := by
  rw [e3, dg_point]
  have u : ∀ j : Fin 3, ∃ a : (ZMod 3)ˣ, (a : ZMod 3) = ![1, (x : ZMod 3), y] j := by
    intro j
    fin_cases j
    · exact ⟨1, rfl⟩
    · exact ⟨x, rfl⟩
    · exact ⟨y, rfl⟩
  obtain ⟨a, ha⟩ := u i
  refine ⟨a, ?_⟩
  ext j
  rw [mulVec_diagonal]
  change (a : ZMod 3) * _ = _
  by_cases h : j = i
  · subst h; rw [ha]
  · simp [h]

lemma dg_injective (x y x' y' : (ZMod 3)ˣ) (h : dg x y = dg x' y') : x = x' ∧ y = y' := by
  have h0 := QuotientGroup.eq.1 h
  rw [GeneralLinearGroup.center_eq_range_scalar] at h0
  obtain ⟨A, e⟩ := h0
  have key : ∀ j : Fin 3, ![1, (x : ZMod 3), y] j * (A : ZMod 3) = ![1, (x' : ZMod 3), y'] j := by
    have h' : (GeneralLinearGroup.mkOfDetNeZero (diagonal ![1, (x : ZMod 3), y]) (by
          rw [det_diagonal, Fin.prod_univ_three]; simp) : GL (Fin 3) (ZMod 3)) *
        GeneralLinearGroup.scalar (Fin 3) A =
        GeneralLinearGroup.mkOfDetNeZero (diagonal ![1, (x' : ZMod 3), y']) (by
          rw [det_diagonal, Fin.prod_univ_three]; simp) := by
      rw [e, mul_inv_cancel_left]
    intro j
    have := congrArg (fun M : GL (Fin 3) (ZMod 3) => M.val j j) h'
    change (diagonal ![1, (x : ZMod 3), y] * Matrix.scalar (Fin 3) (A : ZMod 3)) j j =
      diagonal ![1, (x' : ZMod 3), y'] j j at this
    rw [Matrix.scalar_apply, diagonal_mul_diagonal, diagonal_apply_eq, diagonal_apply_eq] at this
    exact this
  have a1 : (A : ZMod 3) = 1 := by simpa using key 0
  constructor
  · apply Units.ext
    have := key 1
    rw [a1, mul_one] at this
    exact this
  · apply Units.ext
    have := key 2
    rw [a1, mul_one] at this
    exact this

lemma dg_onto (g : PGL(Fin 3, ZMod 3)) (h : ∀ i, g • e3 i = e3 i) : ∃ x y, dg x y = g := by
  obtain ⟨A, rfl⟩ := ProjGenLinGroup.mk_surjective g
  have col : ∀ i : Fin 3, ∃ a : (ZMod 3)ˣ, A.val *ᵥ Pi.single i 1 = (a : ZMod 3) • Pi.single i 1 := by
    intro i
    have hne : (Pi.single i 1 : Fin 3 → ZMod 3) ≠ 0 := by simp
    have : A • Projectivization.mk (ZMod 3) (Pi.single i 1 : Fin 3 → ZMod 3) hne =
        Projectivization.mk (ZMod 3) (Pi.single i 1 : Fin 3 → ZMod 3) hne := h i
    rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff] at this
    obtain ⟨a, ha⟩ := this
    exact ⟨a, ha.symm⟩
  choose d hd using col
  have entry : ∀ i j, A.val i j = if i = j then (d j : ZMod 3) else 0 := by
    intro i j
    have := congrFun (hd j) i
    rw [mulVec_single_one] at this
    change A.val i j = _ at this
    rw [this]
    simp [Pi.single_apply]
  have sq : ∀ u : (ZMod 3)ˣ, (u : ZMod 3) * u = 1 := by
    intro u
    have : ∀ a : ZMod 3, a ≠ 0 → a * a = 1 := by decide
    exact this _ u.ne_zero
  refine ⟨d 0 * d 1, d 0 * d 2, ?_⟩
  refine (QuotientGroup.eq).2 ?_
  rw [GeneralLinearGroup.center_eq_range_scalar]
  refine ⟨d 0, ?_⟩
  rw [eq_inv_mul_iff_mul_eq]
  apply Units.ext
  ext i j
  change (diagonal ![1, ((d 0 * d 1 : (ZMod 3)ˣ) : ZMod 3), ((d 0 * d 2 : (ZMod 3)ˣ) : ZMod 3)] *
    Matrix.scalar (Fin 3) (d 0 : ZMod 3)) i j = A.val i j
  rw [Matrix.scalar_apply, diagonal_mul_diagonal, entry, diagonal_apply]
  split
  · next hij =>
    subst hij
    fin_cases i
    · simp
    · change (d 0 : ZMod 3) * d 1 * d 0 = d 1
      linear_combination (d 1 : ZMod 3) * sq (d 0)
    · change (d 0 : ZMod 3) * d 2 * d 0 = d 2
      linear_combination (d 2 : ZMod 3) * sq (d 0)
  · rfl

/-- x.grp.linear.projective-space.04.solution -/
theorem space04 :
    Nat.card {f : Fin 4 → Point 3 (ZMod 3) // Function.Injective f ∧
      ∀ s, ¬∃ L : Line 3 (ZMod 3), ∀ i, i ≠ s → (f i).submodule ≤ L.val} = 5616 ∧
    Nat.card (Point 3 (ZMod 3)) = 13 ∧
    (∀ L : Line 3 (ZMod 3), Nat.card (On L.val) = 4) ∧
    Nat.card PGL(Fin 3, ZMod 3) = 5616 ∧
    Nat.card {g : PGL(Fin 3, ZMod 3) // ∀ i, g • e3 i = e3 i} = 4 ∧
    (∀ g : PGL(Fin 3, ZMod 3), (∀ i, g • e3 i = e3 i) ↔
      g = dg 1 1 ∨ g = dg 1 (-1) ∨ g = dg (-1) 1 ∨ g = dg (-1) (-1)) ∧
    (∀ g : PGL(Fin 3, ZMod 3), ((∀ i, g • e3 i = e3 i) ∧
      g • u3 1 1 1 (by decide) = u3 1 1 2 (by decide)) ↔ g = dg 1 (-1)) ∧
    (∀ p : Point 3 (ZMod 3), General (Fin.snoc e3 p) ↔
      ∃ g : PGL(Fin 3, ZMod 3), (∀ i, g • e3 i = e3 i) ∧ g • u3 1 1 1 (by decide) = p) ∧
    Nat.card {f : Fin 5 → Point 4 (ZMod 2) // Function.Injective f ∧
      ∀ s, ¬∃ P : Hyper 4 (ZMod 2), ∀ i, i ≠ s → (f i).submodule ≤ P.val} = 20160 ∧
    Nat.card (GL (Fin 4) (ZMod 2)) = 20160 ∧ Nat.card PGL(Fin 4, ZMod 2) = 20160 := by
  have gl3 : Nat.card (GL (Fin 3) (ZMod 3)) = 11232 := by
    rw [card_GL_field, Fin.prod_univ_three, ← Nat.card_eq_fintype_card, Nat.card_zmod]; rfl
  have gl4 : Nat.card (GL (Fin 4) (ZMod 2)) = 20160 := by
    rw [card_GL_field, Fin.prod_univ_four, ← Nat.card_eq_fintype_card, Nat.card_zmod]; rfl
  have C := counts (n := 3) (F := ZMod 3) (by norm_num)
  obtain ⟨-, hp, -, -, hon, -, -, -⟩ := C
  have pgl3 : Nat.card PGL(Fin 3, ZMod 3) = 5616 := by
    have c := count (F := ZMod 3) (n := 3)
    rw [c.2, gl3, Nat.card_zmod]
  have pgl4 : Nat.card PGL(Fin 4, ZMod 2) = 20160 := by
    have c := count (F := ZMod 2) (n := 4)
    rw [c.2, gl4, Nat.card_zmod]
  have iffg : ∀ g : PGL(Fin 3, ZMod 3), (∀ i, g • e3 i = e3 i) ↔ ∃ x y, dg x y = g :=
    fun g => ⟨dg_onto g, fun ⟨x, y, h⟩ i => h ▸ dg_fixes x y i⟩
  have units : ∀ u : (ZMod 3)ˣ, u = 1 ∨ u = -1 := by decide
  refine ⟨?_, by rw [hp, Nat.card_zmod]; norm_num, fun L => by rw [hon L, Nat.card_zmod], pgl3,
    ?_, ?_, ?_, ?_, ?_, gl4, pgl4⟩
  · have := general_count (F := ZMod 3) (n := 3) (by norm_num)
    rw [gl3, Nat.card_zmod] at this
    refine (Nat.card_congr (Equiv.subtypeEquivRight fun f => ?_)).trans this
    refine and_congr_right fun _ => forall_congr' fun s => not_congr ?_
    exact ⟨fun ⟨L, h⟩ => ⟨⟨L.val, by rw [L.property]⟩, h⟩,
      fun ⟨P, h⟩ => ⟨⟨P.val, by have := P.property; omega⟩, h⟩⟩
  · have bij : Function.Bijective (fun x : (ZMod 3)ˣ × (ZMod 3)ˣ =>
        (⟨dg x.1 x.2, dg_fixes x.1 x.2⟩ : {g : PGL(Fin 3, ZMod 3) // ∀ i, g • e3 i = e3 i})) := by
      constructor
      · intro a b h
        obtain ⟨h1, h2⟩ := dg_injective _ _ _ _ (congrArg Subtype.val h)
        exact Prod.ext h1 h2
      · rintro ⟨g, hg⟩
        obtain ⟨x, y, h⟩ := dg_onto g hg
        exact ⟨(x, y), Subtype.ext h⟩
    rw [← Nat.card_congr (Equiv.ofBijective _ bij), Nat.card_prod, Nat.card_eq_fintype_card,
      ZMod.card_units]
  · intro g
    rw [iffg]
    constructor
    · rintro ⟨x, y, rfl⟩
      rcases units x with rfl | rfl <;> rcases units y with rfl | rfl <;> simp
    · rintro (h | h | h | h) <;> exact ⟨_, _, h.symm⟩
  · intro g
    have key : ∀ x y, dg x y • u3 1 1 1 (by decide) = u3 1 1 2 (by decide) ↔ x = 1 ∧ y = -1 := by
      intro x y
      rw [u3, u3, dg_point]
      have d : ∀ x y : (ZMod 3)ˣ, (∃ a : (ZMod 3)ˣ, a • (![1, 1, 2] : Fin 3 → ZMod 3) =
          diagonal ![1, (x : ZMod 3), y] *ᵥ ![1, 1, 1]) ↔ (x : ZMod 3) = 1 ∧ (y : ZMod 3) = 2 := by
        decide +kernel
      rw [d]
      have two : ((-1 : (ZMod 3)ˣ) : ZMod 3) = 2 := by decide
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨Units.ext h1, Units.ext (h2.trans two.symm)⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, two⟩
    constructor
    · rintro ⟨h, e⟩
      obtain ⟨x, y, rfl⟩ := (iffg g).1 h
      obtain ⟨rfl, rfl⟩ := (key x y).1 e
      rfl
    · rintro rfl
      exact ⟨dg_fixes 1 (-1), (key 1 (-1)).2 ⟨rfl, rfl⟩⟩
  · intro p
    have : Nonempty (Fin 3) := ⟨0⟩
    set b := Pi.basisFun (ZMod 3) (Fin 3) with hb
    have t1 : (tuple b).1 = e3 := by
      funext i
      change Projectivization.mk _ (b i) _ = e3 i
      unfold e3
      congr 1
      simp [hb]
    have t2 : (tuple b).2 = u3 1 1 1 (by decide) := by
      have s : ∑ i, b i = ![1, 1, 1] := by
        funext j
        rw [Fin.sum_univ_three]
        fin_cases j <;> simp [hb]
      change Projectivization.mk _ (∑ i, b i) _ = Projectivization.mk _ ![1, 1, 1] _
      congr 1
    have tb : tuple b = (e3, u3 1 1 1 (by decide)) := Prod.ext t1 t2
    have std : frame (e3, u3 1 1 1 (by decide)) := tb ▸ standard b
    have gp : General (Fin.snoc e3 p) ↔ frame (e3, p) := by
      rw [general_iff (by norm_num)]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [gp]
    constructor
    · intro h
      obtain ⟨g, hg, -⟩ := sharp _ _ std h
      exact ⟨g, fun i => congrFun (congrArg Prod.fst hg) i, congrArg Prod.snd hg⟩
    · rintro ⟨g, h1, h2⟩
      have : g • (e3, u3 1 1 1 (by decide)) = (e3, p) := Prod.ext (funext h1) h2
      rw [← this]
      exact closed _ std g
  · have := general_count (F := ZMod 2) (n := 4) (by norm_num)
    rwa [gl4, Nat.card_zmod] at this

end Space

end Arche.Lessons.Sol.L4.B33
