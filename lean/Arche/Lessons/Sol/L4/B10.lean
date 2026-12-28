import Mathlib
import Arche.Lessons.CertFour.LinBasics.Shared
import Arche.Lessons.CertFour.LinIwasawa.Line
import Arche.Lessons.Astra.LinearGlAndSl1.Shared
import Arche.Lessons.Astra.LinearPslSimple1.Normal
import Arche.Lessons.Astra.LinearCentresAndProjectiveGroups1.Lines
import Arche.Lessons.Catalogue.Sylow.NoSimpleGroupBelowSixty

/-! Witnesses of false claims about linear groups. -/

namespace Arche.Lessons.Sol.L4.B10

open Matrix
open scoped MatrixGroups

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-! ### The normaliser of the torus over the field with two elements -/

section Torus

/-- The permutation matrices. -/
def permMat (n : ℕ) : Equiv.Perm (Fin n) →* Matrix (Fin n) (Fin n) (ZMod 2) where
  toFun σ := Matrix.of fun i j => if i = σ j then 1 else 0
  map_one' := by
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.one_apply]
  map_mul' σ τ := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (τ j)]
    · by_cases h : i = σ (τ j) <;> simp [h]
    · intro k _ hk
      simp [hk]
    · simp

/-- The monomial group: one non-zero entry in each row and column. -/
def monomialSet (n : ℕ) : Set (GL (Fin n) (ZMod 2)) :=
  {g | ∃ σ : Equiv.Perm (Fin n), ∀ i j, g.val i j ≠ 0 ↔ i = σ j}

lemma monomial_eq_range (n : ℕ) : monomialSet n = Set.range (permMat n).toHomUnits := by
  have two : ∀ x y : ZMod 2, (x ≠ 0 ↔ y ≠ 0) → x = y := by decide
  ext g
  constructor
  · rintro ⟨σ, h⟩
    refine ⟨σ, Units.ext ?_⟩
    ext i j
    change (if i = σ j then (1 : ZMod 2) else 0) = g.val i j
    apply two
    rw [h i j]
    split_ifs with e <;> simp [e]
  · rintro ⟨σ, rfl⟩
    refine ⟨σ, fun i j => ?_⟩
    change (if i = σ j then (1 : ZMod 2) else 0) ≠ 0 ↔ _
    split_ifs with e <;> simp [e]

lemma card_monomial (n : ℕ) : Nat.card (monomialSet n) = n.factorial := by
  have inj : Function.Injective (permMat n).toHomUnits := by
    intro σ τ h
    ext1 j
    have := congrArg (fun g : GL (Fin n) (ZMod 2) => g.val (σ j) j) h
    change (if σ j = σ j then (1 : ZMod 2) else 0) = (if σ j = τ j then 1 else 0) at this
    by_contra hne
    rw [ite_eq_left rfl, ite_eq_right hne] at this
    exact one_ne_zero this
  rw [monomial_eq_range, Nat.card_range_of_injective inj, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]

open Arche.Lessons.Astra.LinearGlAndSl1 in
/-- `grp.linear.false-normaliser-of-torus-over-f2.witness` -/
theorem torus_over_f2 :
    (∀ (n : ℕ) (g : GL (Fin n) (ZMod 2)),
      ((∀ i j, i ≠ j → g.val i j = 0) ∧ (∀ i, g.val i i ≠ 0)) ↔ g = 1) ∧
    (∀ n, Shared.T n (ZMod 2) = ⊥) ∧
    (∀ n, Subgroup.normalizer (Shared.T n (ZMod 2) : Set (GL (Fin n) (ZMod 2))) = ⊤) ∧
    (∀ n, monomialSet n = Set.range (permMat n).toHomUnits ∧
      Nat.card (monomialSet n) = n.factorial) ∧
    (Nat.card (monomialSet 2) = 2 ∧ Nat.card (GL (Fin 2) (ZMod 2)) = 6 ∧
      Nat.card (monomialSet 3) = 6 ∧ Nat.card (GL (Fin 3) (ZMod 2)) = 168) ∧
    (∀ a : (ZMod 2)ˣ, a = 1) ∧
    (∀ (n : ℕ), ∀ t ∈ Shared.T n (ZMod 2), ∀ v : Fin n → ZMod 2, t.val *ᵥ v = v) ∧
    (∀ n, 2 ≤ n → (Subgroup.normalizer (Shared.T n (ZMod 2) : Set (GL (Fin n) (ZMod 2))) :
      Set (GL (Fin n) (ZMod 2))) ≠ monomialSet n) ∧
    ¬ ∀ (F : Type) [Field F] (n : ℕ),
      (Subgroup.normalizer (Shared.T n F : Set (GL (Fin n) F)) : Set (GL (Fin n) F)) =
        {g | ∃ σ : Equiv.Perm (Fin n), ∀ i j, g.val i j ≠ 0 ↔ i = σ j} := by
  have two : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  have diag : ∀ (n : ℕ) (g : GL (Fin n) (ZMod 2)),
      ((∀ i j, i ≠ j → g.val i j = 0) ∧ (∀ i, g.val i i ≠ 0)) ↔ g = 1 := by
    intro n g
    constructor
    · rintro ⟨h0, h1⟩
      apply Units.ext
      ext i j
      by_cases e : i = j
      · subst e
        simp [two _ (h1 i)]
      · simp [h0 i j e, e]
    · rintro rfl
      exact ⟨fun i j e => by simp [e], fun i => by simp⟩
  have bot : ∀ n, Shared.T n (ZMod 2) = ⊥ := by
    intro n
    rw [eq_bot_iff]
    intro g hg
    have h0 := ((Shared.certificate n (ZMod 2)).1 g).2.2.2.mp hg
    refine (diag n g).mp ⟨h0, fun i hi => ?_⟩
    have hdet : g.val.det ≠ 0 := g.det_ne_zero
    apply hdet
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    by_cases e : i = j
    · exact e ▸ hi
    · exact h0 i j e
  have norm : ∀ n, Subgroup.normalizer (Shared.T n (ZMod 2) : Set (GL (Fin n) (ZMod 2))) = ⊤ := by
    intro n
    rw [bot]
    exact Subgroup.normalizer_eq_top (H := (⊥ : Subgroup (GL (Fin n) (ZMod 2))))
  have ne : ∀ n, 2 ≤ n → (Subgroup.normalizer (Shared.T n (ZMod 2) : Set (GL (Fin n) (ZMod 2))) :
      Set (GL (Fin n) (ZMod 2))) ≠ monomialSet n := by
    intro n hn h
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    let M : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.transvection i0 i1 1
    have hM : M.det ≠ 0 := by
      rw [det_transvection_of_ne i0 i1 h01]
      exact one_ne_zero
    let g : GL (Fin n) (ZMod 2) := GeneralLinearGroup.mkOfDetNeZero M hM
    have mem : g ∈ monomialSet n := by
      rw [← h, norm]
      trivial
    obtain ⟨σ, hσ⟩ := mem
    have a : g.val i0 i1 ≠ 0 := by
      change M i0 i1 ≠ 0
      simp [M, Matrix.transvection, h01]
    have b : g.val i1 i1 ≠ 0 := by
      change M i1 i1 ≠ 0
      simp [M, Matrix.transvection, h01]
    exact h01 (((hσ _ _).mp a).trans ((hσ _ _).mp b).symm)
  refine ⟨diag, bot, norm, fun n => ⟨monomial_eq_range n, card_monomial n⟩,
    ⟨by rw [card_monomial]; rfl, ?_, by rw [card_monomial]; rfl, ?_⟩, by decide, ?_, ne, ?_⟩
  · rw [Matrix.card_GL_field]
    simp [Fin.prod_univ_succ]
  · rw [Matrix.card_GL_field]
    simp [Fin.prod_univ_succ]
  · intro n t ht v
    rw [bot, Subgroup.mem_bot] at ht
    simp [ht]
  · intro h
    exact ne 2 le_rfl (h (ZMod 2) 2)

end Torus

/-! ### The odd Sylow subgroups of `GL₂` -/

section Sylow3

lemma fac {p k m : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) : (p ^ k * m).factorization p = k := by
  have m0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) m0, add_apply, hp.factorization_pow,
    Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hm, add_zero]

lemma card_gl2 (F : Type*) [Field F] [Fintype F] :
    Nat.card (GL (Fin 2) F) = (Fintype.card F ^ 2 - 1) * (Fintype.card F ^ 2 - Fintype.card F) := by
  rw [Matrix.card_GL_field]
  simp [Fin.prod_univ_two]

/-- Diagonal matrices. -/
def dg (F : Type*) [Field F] : Fˣ × Fˣ →* GL (Fin 2) F :=
  MonoidHom.toHomUnits
    { toFun := fun p => Matrix.diagonal ![(p.1 : F), (p.2 : F)]
      map_one' := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      map_mul' := fun p q => by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1
        ext i
        fin_cases i <;> simp }

lemma dg_val (F : Type*) [Field F] (p : Fˣ × Fˣ) :
    (dg F p).val = Matrix.diagonal ![(p.1 : F), (p.2 : F)] := rfl

lemma dg_injective (F : Type*) [Field F] : Function.Injective (dg F) := by
  intro p q h
  have h' := congrArg Units.val h
  rw [dg_val, dg_val] at h'
  have h0 := congrFun (congrFun h' 0) 0
  have h1 := congrFun (congrFun h' 1) 1
  simp at h0 h1
  exact Prod.ext (Units.ext h0) (Units.ext h1)

lemma dg_range (F : Type*) [Field F] (g : GL (Fin 2) F) :
    g ∈ (dg F).range ↔ ∀ i j, i ≠ j → g.val i j = 0 := by
  constructor
  · rintro ⟨p, rfl⟩ i j h
    rw [dg_val, Matrix.diagonal_apply_ne _ h]
  · intro h
    have hd : g.val.det ≠ 0 := g.det_ne_zero
    rw [det_fin_two, h 0 1 (by decide), zero_mul, sub_zero] at hd
    refine ⟨(Units.mk0 _ (left_ne_zero_of_mul hd), Units.mk0 _ (right_ne_zero_of_mul hd)), ?_⟩
    apply Units.ext
    rw [dg_val]
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact (h 0 1 (by decide)).symm
    · exact (h 1 0 (by decide)).symm
    · rfl

/-- The general shape of the odd Sylow subgroup when `r ∣ q - 1`. -/
lemma shape (F : Type*) [Field F] [Fintype F] (r : ℕ) [Fact r.Prime] (odd : r ≠ 2)
    (div : r ∣ Fintype.card F - 1) :
    let e := (Fintype.card F - 1).factorization r
    ∃ H : Subgroup Fˣ, (∀ x, x ∈ H ↔ x ^ (r ^ e) = 1) ∧ IsCyclic H ∧ Nat.card H = r ^ e ∧
      (Nat.card (GL (Fin 2) F)).factorization r = 2 * e ∧
      ∃ P : Sylow r (GL (Fin 2) F), (P : Subgroup (GL (Fin 2) F)) = (H.prod H).map (dg F) ∧
        Nonempty (P ≃* Multiplicative (ZMod (r ^ e)) × Multiplicative (ZMod (r ^ e))) := by
  intro e
  classical
  have hr : r.Prime := Fact.out
  have r3 : 3 ≤ r := by have := hr.two_le; omega
  have q1 : 1 < Fintype.card F := Fintype.one_lt_card
  let H : Subgroup Fˣ := (powMonoidHom (r ^ e) : Fˣ →* Fˣ).ker
  have memH : ∀ x, x ∈ H ↔ x ^ (r ^ e) = 1 := fun x => by
    simp [H, MonoidHom.mem_ker]
  have cardU : Nat.card Fˣ = Fintype.card F - 1 := by
    rw [Nat.card_units, Nat.card_eq_fintype_card]
  have cardH : Nat.card H = r ^ e := by
    rw [IsCyclic.card_powMonoidHom_ker, cardU]
    exact Nat.gcd_eq_right (Nat.ordProj_dvd _ _)
  have cyc : IsCyclic H := inferInstance
  have eq0 : Fintype.card F - 1 ≠ 0 := by omega
  obtain ⟨m, hm⟩ : r ^ e ∣ Fintype.card F - 1 := Nat.ordProj_dvd _ _
  have nm : ¬ r ∣ m := by
    intro h
    obtain ⟨k, hk⟩ := h
    exact Nat.pow_succ_factorization_not_dvd eq0 hr
      ⟨k, by rw [pow_succ]; change _ = r ^ e * r * k; rw [hm, hk]; ring⟩
  have nq : ¬ r ∣ Fintype.card F := by
    intro h
    have := Nat.dvd_sub h div
    rw [show Fintype.card F - (Fintype.card F - 1) = 1 by omega] at this
    exact hr.one_lt.ne' (Nat.dvd_one.mp this)
  have nq1 : ¬ r ∣ Fintype.card F + 1 := by
    intro h
    have := Nat.dvd_sub h div
    rw [show Fintype.card F + 1 - (Fintype.card F - 1) = 2 by omega] at this
    have := Nat.le_of_dvd two_pos this
    omega
  have order : Nat.card (GL (Fin 2) F) = r ^ (2 * e) * (m ^ 2 * Fintype.card F * (Fintype.card F + 1)) := by
    rw [card_gl2]
    obtain ⟨k, hk⟩ : ∃ k, Fintype.card F = k + 1 := ⟨Fintype.card F - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel] at hm
    rw [hk, show (k + 1) ^ 2 - 1 = k * (k + 2) by
        rw [show (k + 1) ^ 2 = k * (k + 2) + 1 by ring, Nat.add_sub_cancel],
      show (k + 1) ^ 2 - (k + 1) = k * (k + 1) by
        rw [show (k + 1) ^ 2 = k * (k + 1) + (k + 1) by ring, Nat.add_sub_cancel], hm]
    ring
  have hfac : (Nat.card (GL (Fin 2) F)).factorization r = 2 * e := by
    rw [order]
    refine fac hr fun h => ?_
    rcases hr.dvd_mul.mp h with h | h
    · rcases hr.dvd_mul.mp h with h | h
      · exact nm (hr.dvd_of_dvd_pow h)
      · exact nq h
    · exact nq1 h
  let eqv : (H.prod H).map (dg F) ≃* H × H :=
    ((H.prod H).equivMapOfInjective (dg F) (dg_injective F)).symm.trans (Subgroup.prodEquiv H H)
  have cardP : Nat.card ((H.prod H).map (dg F)) = r ^ (Nat.card (GL (Fin 2) F)).factorization r := by
    rw [Nat.card_congr eqv.toEquiv, Nat.card_prod, cardH, hfac, two_mul, pow_add]
  refine ⟨H, memH, cyc, cardH, hfac, Sylow.ofCard _ cardP, rfl, ⟨?_⟩⟩
  have c : Multiplicative (ZMod (r ^ e)) ≃* H := cardH ▸ zmodCyclicMulEquiv cyc
  exact eqv.trans (c.symm.prodCongr c.symm)

lemma small_cyclic {G : Type*} [Group G] [Finite G] (r : ℕ) [Fact r.Prime] (P : Sylow r G)
    (h : (Nat.card G).factorization r ≤ 1) : IsCyclic P := by
  have c := P.card_eq_multiplicity
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h | h
  · rw [h, pow_zero] at c
    have := (Nat.card_eq_one_iff_unique.mp c).1
    infer_instance
  · rw [h, pow_one] at c
    exact isCyclic_of_prime_card c

/-- In `SL₂` the diagonal matrices are cyclic of order `q - 1` and contain a Sylow `r`-subgroup. -/
lemma special (F : Type*) [Field F] [Fintype F] (r : ℕ) [Fact r.Prime] (odd : r ≠ 2)
    (div : r ∣ Fintype.card F - 1) :
    Nat.card (SpecialLinearGroup (Fin 2) F) =
      Fintype.card F * (Fintype.card F - 1) * (Fintype.card F + 1) ∧
    ∃ C : Subgroup (SpecialLinearGroup (Fin 2) F), IsCyclic C ∧ Nat.card C = Fintype.card F - 1 ∧
      (∀ g ∈ C, ∀ i j, i ≠ j → g.val i j = 0) ∧
      (∃ P : Sylow r (SpecialLinearGroup (Fin 2) F),
        (P : Subgroup (SpecialLinearGroup (Fin 2) F)) ≤ C) ∧
      ∀ P : Sylow r (SpecialLinearGroup (Fin 2) F), IsCyclic P := by
  classical
  have hr : r.Prime := Fact.out
  have q1 : 1 < Fintype.card F := Fintype.one_lt_card
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card F = k + 1 := ⟨Fintype.card F - 1, by omega⟩
  have k0 : k ≠ 0 := by omega
  have sl : Nat.card (SpecialLinearGroup (Fin 2) F) = k * ((k + 1) * (k + 2)) := by
    rw [Matrix.card_SL_field, hk, Nat.add_sub_cancel]
    simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one]
    rw [show (k + 1) ^ 2 - 1 = k * (k + 2) by
        rw [show (k + 1) ^ 2 = k * (k + 2) + 1 by ring, Nat.add_sub_cancel],
      show (k + 1) ^ 2 - (k + 1) = k * (k + 1) by
        rw [show (k + 1) ^ 2 = k * (k + 1) + (k + 1) by ring, Nat.add_sub_cancel],
      show k * (k + 2) * (k * (k + 1)) = k * (k * ((k + 1) * (k + 2))) by ring,
      Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero k0)]
  refine ⟨by rw [sl, hk, Nat.add_sub_cancel]; ring, ?_⟩
  let ψ : Fˣ →* SpecialLinearGroup (Fin 2) F :=
    { toFun := fun a => ⟨Matrix.diagonal ![(a : F), ((a⁻¹ : Fˣ) : F)], by
        simp [det_diagonal, Fin.prod_univ_two]⟩
      map_one' := by
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      map_mul' := fun a b => by
        apply Subtype.ext
        change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
        rw [Matrix.diagonal_mul_diagonal]
        congr 1
        ext i
        fin_cases i <;> simp [mul_comm] }
  have inj : Function.Injective ψ := by
    intro a b h
    have := congrArg (fun g : SpecialLinearGroup (Fin 2) F => g.1 0 0) h
    change (a : F) = b at this
    exact Units.ext this
  have cardC : Nat.card ψ.range = k := by
    rw [← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv, Nat.card_units,
      Nat.card_eq_fintype_card, hk, Nat.add_sub_cancel]
  have cyc : IsCyclic ψ.range :=
    isCyclic_of_surjective ψ.rangeRestrict ψ.rangeRestrict_surjective
  rw [hk, Nat.add_sub_cancel] at div
  have nq : ¬ r ∣ (k + 1) * (k + 2) := by
    intro h
    rcases hr.dvd_mul.mp h with h | h
    · have := Nat.dvd_sub h div
      rw [Nat.add_sub_cancel_left] at this
      exact hr.one_lt.ne' (Nat.dvd_one.mp this)
    · have := Nat.dvd_sub h div
      rw [Nat.add_sub_cancel_left] at this
      have := Nat.le_of_dvd two_pos this
      have := hr.two_le
      omega
  obtain ⟨m, hm⟩ : r ^ k.factorization r ∣ k := Nat.ordProj_dvd _ _
  have nm : ¬ r ∣ m := by
    rintro ⟨j, hj⟩
    exact Nat.pow_succ_factorization_not_dvd k0 hr
      ⟨j, by rw [pow_succ]; conv_lhs => rw [hm]
             rw [hj]; ring⟩
  have facsl : (Nat.card (SpecialLinearGroup (Fin 2) F)).factorization r = k.factorization r := by
    have : Nat.card (SpecialLinearGroup (Fin 2) F) =
        r ^ k.factorization r * (m * ((k + 1) * (k + 2))) := by
      rw [sl, ← mul_assoc (r ^ _), ← hm]
    rw [this]
    refine fac hr fun h => ?_
    rcases hr.dvd_mul.mp h with h | h
    · exact nm h
    · exact nq h
  have : IsCyclic Fˣ := inferInstance
  let H : Subgroup Fˣ := (powMonoidHom (r ^ k.factorization r) : Fˣ →* Fˣ).ker
  have cardH : Nat.card H = r ^ k.factorization r := by
    rw [IsCyclic.card_powMonoidHom_ker, Nat.card_units, Nat.card_eq_fintype_card, hk,
      Nat.add_sub_cancel]
    exact Nat.gcd_eq_right (Nat.ordProj_dvd _ _)
  have cardM : Nat.card (H.map ψ) = r ^ (Nat.card (SpecialLinearGroup (Fin 2) F)).factorization r := by
    rw [← Nat.card_congr (H.equivMapOfInjective ψ inj).toEquiv, cardH, facsl]
  let P0 : Sylow r (SpecialLinearGroup (Fin 2) F) := Sylow.ofCard (H.map ψ) cardM
  have le : (P0 : Subgroup (SpecialLinearGroup (Fin 2) F)) ≤ ψ.range := by
    rintro _ ⟨a, -, rfl⟩
    exact ⟨a, rfl⟩
  refine ⟨ψ.range, cyc, by rw [cardC, hk, Nat.add_sub_cancel], ?_, ⟨P0, le⟩, fun P => ?_⟩
  · rintro _ ⟨a, rfl⟩ i j h
    exact Matrix.diagonal_apply_ne _ h
  · have : IsCyclic H := inferInstance
    have c0 : IsCyclic (H.map ψ) :=
      isCyclic_of_surjective (H.equivMapOfInjective ψ inj) (MulEquiv.surjective _)
    let e : (H.map ψ) ≃* P := Sylow.equiv P0 P
    exact isCyclic_of_surjective e e.surjective

/-- `grp.linear.false-odd-sylow-of-gl2-cyclic.witness` -/
theorem odd_sylow :
    (∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = 4) ∧
    (∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 4 →
      Nat.card (GL (Fin 2) F) = 180 ∧ (180 = 2 ^ 2 * 3 ^ 2 * 5) ∧
      (∀ g : GL (Fin 2) F, g ∈ (dg F).range ↔ ∀ i j, i ≠ j → g.val i j = 0) ∧
      Nat.card (dg F).range = (4 - 1) ^ 2 ∧
      (∃ P : Sylow 3 (GL (Fin 2) F), (P : Subgroup (GL (Fin 2) F)) = (dg F).range) ∧
      (∀ g ∈ (dg F).range, g ^ 3 = 1) ∧
      (¬ IsCyclic (dg F).range) ∧
      Nonempty ((dg F).range ≃* Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) ∧
      (∀ P : Sylow 3 (GL (Fin 2) F), Nat.card P = 9 ∧ ¬ IsCyclic P) ∧
      Nat.card (SpecialLinearGroup (Fin 2) F) = 60 ∧
      (∀ P : Sylow 3 (SpecialLinearGroup (Fin 2) F), Nat.card P = 3)) ∧
    (∀ (F : Type) [Field F] [Fintype F] (r : ℕ) [Fact r.Prime], r ≠ 2 → r ∣ Fintype.card F - 1 →
      let e := (Fintype.card F - 1).factorization r
      ∃ H : Subgroup Fˣ, (∀ x, x ∈ H ↔ x ^ (r ^ e) = 1) ∧ IsCyclic H ∧ Nat.card H = r ^ e ∧
        (Nat.card (GL (Fin 2) F)).factorization r = 2 * e ∧
        ∃ P : Sylow r (GL (Fin 2) F), (P : Subgroup (GL (Fin 2) F)) = (H.prod H).map (dg F) ∧
          Nonempty (P ≃* Multiplicative (ZMod (r ^ e)) × Multiplicative (ZMod (r ^ e)))) ∧
    (∀ (F : Type) [Field F] [Fintype F] (r : ℕ) [Fact r.Prime], r ≠ 2 → r ∣ Fintype.card F - 1 →
      Nat.card (SpecialLinearGroup (Fin 2) F) =
        Fintype.card F * (Fintype.card F - 1) * (Fintype.card F + 1) ∧
      ∃ C : Subgroup (SpecialLinearGroup (Fin 2) F), IsCyclic C ∧ Nat.card C = Fintype.card F - 1 ∧
        (∀ g ∈ C, ∀ i j, i ≠ j → g.val i j = 0) ∧
        (∃ P : Sylow r (SpecialLinearGroup (Fin 2) F),
          (P : Subgroup (SpecialLinearGroup (Fin 2) F)) ≤ C) ∧
        ∀ P : Sylow r (SpecialLinearGroup (Fin 2) F), IsCyclic P) ∧
    (∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 2 →
      Nat.card (GL (Fin 2) F) = 6 ∧ ∀ P : Sylow 3 (GL (Fin 2) F), Nat.card P = 3) ∧
    (∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 3 →
      Nat.card (GL (Fin 2) F) = 48 ∧ 48 = 2 ^ 4 * 3) ∧
    (∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 2 ∨ Fintype.card F = 3 →
      ∀ (r : ℕ) [Fact r.Prime], r ≠ 2 → r ≠ ringChar F →
        ∀ P : Sylow r (GL (Fin 2) F), IsCyclic P) ∧
    ¬ ∀ (F : Type) [Field F] [Fintype F] (r : ℕ) [Fact r.Prime], r ≠ 2 → r ≠ ringChar F →
        ∀ P : Sylow r (GL (Fin 2) F), IsCyclic P := by
  have ex : ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = 4 := by
    have : Fintype (GaloisField 2 2) := Fintype.ofFinite _
    refine ⟨GaloisField 2 2, inferInstance, this, ?_⟩
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 two_ne_zero]
    norm_num
  have main : ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 4 →
      Nat.card (GL (Fin 2) F) = 180 ∧ (180 = 2 ^ 2 * 3 ^ 2 * 5) ∧
      (∀ g : GL (Fin 2) F, g ∈ (dg F).range ↔ ∀ i j, i ≠ j → g.val i j = 0) ∧
      Nat.card (dg F).range = (4 - 1) ^ 2 ∧
      (∃ P : Sylow 3 (GL (Fin 2) F), (P : Subgroup (GL (Fin 2) F)) = (dg F).range) ∧
      (∀ g ∈ (dg F).range, g ^ 3 = 1) ∧
      (¬ IsCyclic (dg F).range) ∧
      Nonempty ((dg F).range ≃* Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) ∧
      (∀ P : Sylow 3 (GL (Fin 2) F), Nat.card P = 9 ∧ ¬ IsCyclic P) ∧
      Nat.card (SpecialLinearGroup (Fin 2) F) = 60 ∧
      (∀ P : Sylow 3 (SpecialLinearGroup (Fin 2) F), Nat.card P = 3) := by
    intro F _ _ h4
    classical
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have gl : Nat.card (GL (Fin 2) F) = 180 := by rw [card_gl2, h4]; rfl
    have cardU : Nat.card Fˣ = 3 := by rw [Nat.card_units, Nat.card_eq_fintype_card, h4]
    have cube : ∀ x : Fˣ, x ^ 3 = 1 := fun x => by rw [← cardU]; exact pow_card_eq_one'
    have cardR : Nat.card (dg F).range = 9 := by
      rw [← Nat.card_congr (MonoidHom.ofInjective (dg_injective F)).toEquiv, Nat.card_prod, cardU]
    have cubeR : ∀ g ∈ (dg F).range, g ^ 3 = 1 := by
      rintro _ ⟨p, rfl⟩
      rw [← map_pow, show p ^ 3 = 1 from Prod.ext (cube _) (cube _), map_one]
    have ncyc : ¬ IsCyclic (dg F).range := by
      intro h
      have h1 : Monoid.exponent (dg F).range ∣ 3 :=
        Monoid.exponent_dvd_of_forall_pow_eq_one fun g => Subtype.ext (cubeR g.1 g.2)
      rw [IsCyclic.exponent_eq_card, cardR] at h1
      exact absurd (Nat.le_of_dvd (by norm_num) h1) (by norm_num)
    have f180 : (180 : ℕ).factorization 3 = 2 := by
      rw [show (180 : ℕ) = 3 ^ 2 * 20 by norm_num]
      exact fac Nat.prime_three (by norm_num)
    let P0 : Sylow 3 (GL (Fin 2) F) := Sylow.ofCard (dg F).range (by rw [cardR, gl, f180]; rfl)
    have iso : Nonempty ((dg F).range ≃* Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) := by
      have c : IsCyclic Fˣ := inferInstance
      have c3 : Multiplicative (ZMod 3) ≃* Fˣ :=
        mulEquivOfCyclicCardEq (by rw [cardU]; exact (Nat.card_zmod 3))
      exact ⟨(MonoidHom.ofInjective (dg_injective F)).symm.trans (c3.symm.prodCongr c3.symm)⟩
    have all : ∀ P : Sylow 3 (GL (Fin 2) F), Nat.card P = 9 ∧ ¬ IsCyclic P := by
      intro P
      refine ⟨by rw [P.card_eq_multiplicity, gl, f180]; rfl, fun h => ncyc ?_⟩
      let e : P ≃* (dg F).range := Sylow.equiv P P0
      exact isCyclic_of_surjective e e.surjective
    have sl : Nat.card (SpecialLinearGroup (Fin 2) F) = 60 := by
      rw [Matrix.card_SL_field, h4]
      simp [Fin.prod_univ_two]
    have f60 : (60 : ℕ).factorization 3 = 1 := by
      rw [show (60 : ℕ) = 3 ^ 1 * 20 by norm_num]
      exact fac Nat.prime_three (by norm_num)
    exact ⟨gl, by norm_num, dg_range F, cardR, ⟨P0, rfl⟩, cubeR, ncyc, iso, all, sl,
      fun P => by rw [P.card_eq_multiplicity, sl, f60, pow_one]⟩
  have two : ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 2 →
      Nat.card (GL (Fin 2) F) = 6 ∧ ∀ P : Sylow 3 (GL (Fin 2) F), Nat.card P = 3 := by
    intro F _ _ h
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have c : Nat.card (GL (Fin 2) F) = 6 := by rw [card_gl2, h]; rfl
    refine ⟨c, fun P => ?_⟩
    rw [P.card_eq_multiplicity, c, show (6 : ℕ) = 3 ^ 1 * 2 by norm_num,
      fac Nat.prime_three (by norm_num), pow_one]
  refine ⟨ex, main, fun F _ _ r _ h2 hd => shape F r h2 hd,
    fun F _ _ r _ h2 hd => special F r h2 hd, two,
    fun F _ _ h => ⟨by rw [card_gl2, h]; rfl, by norm_num⟩, ?_, ?_⟩
  · intro F _ _ hq r _ h2 hp P
    have hr : r.Prime := Fact.out
    apply small_cyclic r P
    rcases hq with h | h
    · rw [card_gl2, h, show (2 ^ 2 - 1) * (2 ^ 2 - 2) = 6 from rfl]
      by_cases d : r ∣ 6
      · have : r ∣ 2 * 3 := d
        rcases hr.dvd_mul.mp this with d | d
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp d) h2
        · rw [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp d,
            show (6 : ℕ) = 3 ^ 1 * 2 by norm_num, fac Nat.prime_three (by norm_num)]
      · rw [Nat.factorization_eq_zero_of_not_dvd d]
        exact zero_le_one
    · have h3 : ringChar F = 3 := by
        have : CharP F 3 := charP_of_card_eq_prime_pow (p := 3) (f := 1) (by rw [h, pow_one])
        exact ringChar.eq F 3
      rw [h3] at hp
      rw [card_gl2, h, show (3 ^ 2 - 1) * (3 ^ 2 - 3) = 48 from rfl,
        Nat.factorization_eq_zero_of_not_dvd]
      · exact zero_le_one
      intro d
      have : r ∣ 2 ^ 4 * 3 := d
      rcases hr.dvd_mul.mp this with d | d
      · exact h2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow d))
      · exact hp ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp d)
  · intro h
    obtain ⟨F, _, _, h4⟩ := ex
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have h2 : ringChar F = 2 := by
      have : CharP F 2 := charP_of_card_eq_prime_pow (p := 2) (f := 2) (by rw [h4]; rfl)
      exact ringChar.eq F 2
    obtain ⟨-, -, -, -, ⟨P, -⟩, -, -, -, all, -⟩ := main F h4
    exact (all P).2 (h F 3 (by norm_num) (by rw [h2]; norm_num) P)

end Sylow3

/-! ### The order formula over `ℤ/m` -/

section ZMod4

lemma card_one : Nat.card (GL (Fin 1) (ZMod 4)) = 2 := by
  have e : GL (Fin 1) (ZMod 4) ≃* (ZMod 4)ˣ :=
    Units.mapEquiv (Matrix.uniqueRingEquiv (m := Fin 1) (A := ZMod 4)).toMulEquiv
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  rfl

lemma card_two : Nat.card (GL (Fin 2) (ZMod 4)) = 96 := by
  have unit : ∀ x : ZMod 4, IsUnit x ↔ x = 1 ∨ x = 3 := by
    intro x
    rw [isUnit_iff_exists_inv]
    revert x
    decide
  let e : GL (Fin 2) (ZMod 4) ≃ {p : (ZMod 4 × ZMod 4) × (ZMod 4 × ZMod 4) //
      p.1.1 * p.2.2 - p.1.2 * p.2.1 = 1 ∨ p.1.1 * p.2.2 - p.1.2 * p.2.1 = 3} :=
    { toFun := fun g => ⟨((g.val 0 0, g.val 0 1), (g.val 1 0, g.val 1 1)), by
        have := (Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit
        rwa [det_fin_two, unit] at this⟩
      invFun := fun p => ((Matrix.isUnit_iff_isUnit_det
          !![p.1.1.1, p.1.1.2; p.1.2.1, p.1.2.2]).mpr (by
          rw [det_fin_two_of, unit]
          exact p.2)).unit
      left_inv := fun g => by
        apply Units.ext
        exact (Matrix.eta_fin_two g.val).symm
      right_inv := fun p => by
        apply Subtype.ext
        rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide +kernel

/-- `grp.linear.false-order-formula-over-z-mod-m.witness` -/
theorem order_over_z4 :
    (∀ a : ZMod 4, (∃ b, a * b = 1) ↔ a = 1 ∨ a = 3) ∧
    Nat.card (GL (Fin 1) (ZMod 4)) = 2 ∧ (∏ i ∈ Finset.range 1, (4 ^ 1 - 4 ^ i)) = 3 ∧
    Nat.card (GL (Fin 2) (ZMod 4)) = 96 ∧ (∏ i ∈ Finset.range 2, (4 ^ 2 - 4 ^ i)) = 180 ∧
    ((2 : ZMod 4) ≠ 0 ∧ ¬ IsUnit (2 : ZMod 4)) ∧
    (∀ A : GL (Fin 2) (ZMod 4), (fun i => A.val i 0) ≠ ![2, 0]) ∧
    (∀ A : Matrix (Fin 2) (Fin 2) (ZMod 4), A 0 0 = 2 → A 1 0 = 0 → A.det = 2 * A 1 1) ∧
    (∀ A B : Matrix (Fin 2) (Fin 2) (ZMod 4), A * B = 1 →
      A.det * B.det = 1 ∧ (A.det = 1 ∨ A.det = 3)) ∧
    (∀ (R : Type) [CommRing R] (n : ℕ) (a : R), a ≠ 0 → ¬ IsUnit a → ∀ k : Fin n,
      (Pi.single k a : Fin n → R) ≠ 0 ∧ ∀ A : GL (Fin n) R, ∀ j, (fun i => A.val i j) ≠ (Pi.single k a : Fin n → R)) ∧
    ¬ ∀ m, 2 ≤ m → ∀ n, Nat.card (GL (Fin n) (ZMod m)) = ∏ i ∈ Finset.range n, (m ^ n - m ^ i) := by
  have gen : ∀ (R : Type) [CommRing R] (n : ℕ) (a : R), a ≠ 0 → ¬ IsUnit a → ∀ k : Fin n,
      (Pi.single k a : Fin n → R) ≠ 0 ∧ ∀ A : GL (Fin n) R, ∀ j, (fun i => A.val i j) ≠ (Pi.single k a : Fin n → R) := by
    intro R _ n a ha hu k
    refine ⟨fun h => ha (by simpa using congrFun h k), fun A j h => hu ?_⟩
    have := congrFun (congrFun (show (A⁻¹).val * A.val = 1 by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]) j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    simp only [congrFun h] at this
    rw [Finset.sum_eq_single k] at this
    · rw [Pi.single_eq_same, mul_comm] at this
      exact IsUnit.of_mul_eq_one _ this
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, mul_zero]
    · simp
  have nu : ¬ IsUnit (2 : ZMod 4) := by
    rw [isUnit_iff_exists_inv]
    decide
  have p1 : (∏ i ∈ Finset.range 1, (4 ^ 1 - 4 ^ i)) = 3 := by decide
  refine ⟨by decide, card_one, p1, card_two, by decide, ⟨by decide, nu⟩, ?_, ?_, ?_, gen, ?_⟩
  · intro A h
    refine (gen (ZMod 4) 2 2 (by decide) nu 0).2 A 0 (h.trans ?_)
    decide
  · intro A h0 h1
    rw [det_fin_two, h0, h1, mul_zero, sub_zero]
  · intro A B h
    have d : A.det * B.det = 1 := by rw [← det_mul, h, det_one]
    refine ⟨d, ?_⟩
    have : ∀ x y : ZMod 4, x * y = 1 → x = 1 ∨ x = 3 := by decide
    exact this _ _ d
  · intro h
    have := h 4 (by norm_num) 1
    rw [card_one, p1] at this
    exact absurd this (by norm_num)

end ZMod4

/-! ### The order of `GL_n` without the power of `q` -/

section NoPower

open Arche.Lessons.Astra.LinearGlAndSl1

lemma card_unitriangular (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    Nat.card (Shared.U n F) = Fintype.card F ^ (n * (n - 1) / 2) := by
  classical
  have mem : ∀ g : GL (Fin n) F, g ∈ Shared.U n F ↔ Shared.Uni g.val := fun g =>
    ((Shared.certificate n F).1 g).2.2.1
  let M : ({p : Fin n × Fin n // p.1 < p.2} → F) → Matrix (Fin n) (Fin n) F := fun f =>
    Matrix.of fun i j => if h : i < j then f ⟨(i, j), h⟩ else if i = j then 1 else 0
  have uni : ∀ f, Shared.Uni (M f) := by
    intro f
    refine ⟨fun i j h => ?_, fun i => ?_⟩
    · simp [M, not_lt.mpr h.le, h.ne']
    · simp [M]
  have det : ∀ f, (M f).det ≠ 0 := by
    intro f
    rw [Matrix.det_of_isUpperTriangular (fun i j h => (uni f).1 i j h)]
    simp [(uni f).2]
  let e : Shared.U n F ≃ ({p : Fin n × Fin n // p.1 < p.2} → F) :=
    { toFun := fun g p => g.1.val p.1.1 p.1.2
      invFun := fun f => ⟨GeneralLinearGroup.mkOfDetNeZero (M f) (det f), (mem _).mpr (uni f)⟩
      left_inv := fun g => by
        apply Subtype.ext
        apply Units.ext
        have h := (mem _).mp g.2
        ext i j
        change M (fun p => g.1.val p.1.1 p.1.2) i j = g.1.val i j
        rcases lt_trichotomy i j with c | c | c
        · simp [M, c]
        · subst c
          simp [M, h.2]
        · simp [M, not_lt.mpr c.le, c.ne', h.1 i j c]
      right_inv := fun f => by
        funext p
        change M f p.1.1 p.1.2 = f p
        simp [M, p.2] }
  have count : Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n * (n - 1) / 2 := by
    let e' : {p : Fin n × Fin n // p.1 < p.2} ≃ Σ j : Fin n, Fin j.val :=
      { toFun := fun p => ⟨p.1.2, ⟨p.1.1.val, p.2⟩⟩
        invFun := fun s => ⟨(⟨s.2.val, s.2.isLt.trans s.1.isLt⟩, s.1), s.2.isLt⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e', Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, count]

/-- `grp.linear.false-order-of-gl-without-the-power-of-q.witness` -/
theorem order_without_power :
    (∏ i ∈ Finset.Icc 1 2, (2 ^ i - 1)) = 3 ∧ Nat.card (GL (Fin 2) (ZMod 2)) = 6 ∧
    (∀ (F : Type) [Field F] [Fintype F] (n i : ℕ) (v : Fin i → Fin n → F), LinearIndependent F v →
      let q := Fintype.card F
      Nat.card {w : Fin n → F // w ∉ Submodule.span F (Set.range v)} = q ^ n - q ^ i ∧
      q ^ n - q ^ i = q ^ i * (q ^ (n - i) - 1)) ∧
    (∀ q : ℕ, q ^ 2 - q = q * (q - 1)) ∧
    (∀ (F : Type) [Field F] [Fintype F] (n : ℕ),
      let q := Fintype.card F
      Nat.card (GL (Fin n) F) = q ^ (n * (n - 1) / 2) * ∏ i ∈ Finset.Icc 1 n, (q ^ i - 1) ∧
      Nat.card (Shared.U n F) = q ^ (n * (n - 1) / 2) ∧
      (Shared.U n F).index = ∏ i ∈ Finset.Icc 1 n, (q ^ i - 1)) ∧
    ¬ ∀ (F : Type) [Field F] [Fintype F] (n : ℕ),
      Nat.card (GL (Fin n) F) = ∏ i ∈ Finset.Icc 1 n, (Fintype.card F ^ i - 1) := by
  have p3 : (∏ i ∈ Finset.Icc 1 2, (2 ^ i - 1)) = 3 := by decide
  have gl2 : Nat.card (GL (Fin 2) (ZMod 2)) = 6 := by
    rw [Matrix.card_GL_field]
    simp [Fin.prod_univ_succ]
  refine ⟨p3, gl2, ?_, ?_, ?_, ?_⟩
  · intro F _ _ n i v hv q
    classical
    have span : Nat.card (Submodule.span F (Set.range v)) = q ^ i := by
      rw [Module.natCard_eq_pow_finrank (K := F), finrank_span_eq_card hv, Fintype.card_fin,
        Nat.card_eq_fintype_card]
    have hi : i ≤ n := by
      have := hv.fintype_card_le_finrank
      simpa using this
    refine ⟨?_, ?_⟩
    · rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fun, Fintype.card_fin,
        ← Nat.card_eq_fintype_card (α := {w // w ∈ Submodule.span F (Set.range v)})]
      exact congrArg _ span
    · rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hi]
  · intro q
    rw [Nat.mul_sub, mul_one, sq]
  · intro F _ _ n q
    have gl : Nat.card (GL (Fin n) F) =
        q ^ (n * (n - 1) / 2) * ∏ i ∈ Finset.Icc 1 n, (q ^ i - 1) := by
      rw [← Arche.Lessons.CertFour.LinBasics.Shared.second_form, Matrix.card_GL_field,
        Arche.Lessons.CertFour.LinBasics.Shared.N,
        Fin.prod_univ_eq_prod_range (fun i => Fintype.card F ^ n - Fintype.card F ^ i)]
    refine ⟨gl, card_unitriangular n F, ?_⟩
    have h := (Shared.U n F).card_mul_index
    rw [card_unitriangular, gl] at h
    exact Nat.eq_of_mul_eq_mul_left (pow_pos Fintype.card_pos _) h
  · intro h
    have := h (ZMod 2) 2
    rw [gl2, ZMod.card, p3] at this
    exact absurd this (by norm_num)

end NoPower

/-! ### Perfect groups need not be simple -/

section Perfect

lemma order_at_least (G : Type) [Group G] [Nontrivial G] (hp : commutator G = ⊤)
    (ns : ¬ IsSimpleGroup G) : Infinite G ∨ 120 ≤ Nat.card G := by
  rcases finite_or_infinite G with hf | hi
  swap
  · exact .inl hi
  right
  obtain ⟨N, ⟨hN, hNt⟩, max⟩ := Set.Finite.exists_maximal
    (Set.toFinite {N : Subgroup G | N.Normal ∧ N ≠ ⊤}) ⟨⊥, inferInstance, bot_ne_top⟩
  let f := QuotientGroup.mk' N
  have fs : Function.Surjective f := QuotientGroup.mk'_surjective N
  have nt : Nontrivial (G ⧸ N) := QuotientGroup.nontrivial_iff.mpr hNt
  have simple : IsSimpleGroup (G ⧸ N) := by
    refine IsSimpleGroup.mk fun K hK => ?_
    by_cases h : K.comap f = ⊤
    · right
      apply Subgroup.comap_injective fs
      rw [h, Subgroup.comap_top]
    · left
      have le : N ≤ K.comap f := by
        intro x hx
        rw [Subgroup.mem_comap, show f x = 1 from (QuotientGroup.eq_one_iff x).mpr hx]
        exact one_mem K
      have : K.comap f ≤ N := max ⟨hK.comap f, h⟩ le
      apply Subgroup.comap_injective fs
      rw [MonoidHom.comap_bot, QuotientGroup.ker_mk']
      exact le_antisymm this le
  have big : 60 ≤ Nat.card (G ⧸ N) := by
    by_contra h
    have comm := (Arche.Lessons.Catalogue.Sylow.NoSimpleGroupBelowSixty.order_by_order
      (G := G ⧸ N) (not_le.mp h)).2.2
    have perf : commutator (G ⧸ N) = ⊤ := by
      have : (commutator G).map f = commutator (G ⧸ N) := by
        rw [commutator_def, commutator_def, Subgroup.map_commutator,
          Subgroup.map_top_of_surjective f fs]
      rw [← this, hp, Subgroup.map_top_of_surjective f fs]
    have : commutator (G ⧸ N) = ⊥ := by
      rw [commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
      intro x _
      exact Subgroup.mem_centralizer_iff.mpr fun y _ => comm y x
    rw [this] at perf
    exact bot_ne_top perf
  have two : 2 ≤ Nat.card N := by
    have hb : N ≠ ⊥ := by
      intro h
      apply ns
      have e : G ≃* G ⧸ N := MulEquiv.ofBijective f ⟨(MonoidHom.ker_eq_bot_iff f).mp
        (by rw [QuotientGroup.ker_mk', h]), fs⟩
      exact e.isSimpleGroup
    have := (Subgroup.one_lt_card_iff_ne_bot N).mpr hb
    omega
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup N]
  exact Nat.mul_le_mul big two

/-- `grp.linear.false-perfect-implies-simple.witness` -/
theorem perfect_not_simple :
    Nat.card (SpecialLinearGroup (Fin 2) (ZMod 5)) = 120 ∧
    commutator (SpecialLinearGroup (Fin 2) (ZMod 5)) = ⊤ ∧
    (∃ N : Subgroup (SpecialLinearGroup (Fin 2) (ZMod 5)), N.Normal ∧
      (N : Set (SpecialLinearGroup (Fin 2) (ZMod 5))) = {1, -1} ∧ N ≠ ⊥ ∧ N ≠ ⊤ ∧
      N = Subgroup.center (SpecialLinearGroup (Fin 2) (ZMod 5))) ∧
    (¬ ∀ x y : PSL(2, ZMod 5), x * y = y * x) ∧
    ¬ IsSimpleGroup (SpecialLinearGroup (Fin 2) (ZMod 5)) ∧
    (∀ (G : Type) [Group G] [Nontrivial G], commutator G = ⊤ → ¬ IsSimpleGroup G →
      Infinite G ∨ 120 ≤ Nat.card G) ∧
    (commutator (alternatingGroup (Fin 5) × alternatingGroup (Fin 5)) = ⊤ ∧
      ¬ IsSimpleGroup (alternatingGroup (Fin 5) × alternatingGroup (Fin 5))) ∧
    (∀ (G : Type) [Group G], commutator G = ⊤ → ∀ (N : Subgroup G) [N.Normal],
      (∀ x y : G ⧸ N, x * y = y * x) → N = ⊤) ∧
    ¬ ∀ (G : Type) [Group G] [Nontrivial G], commutator G = ⊤ → IsSimpleGroup G := by
  have card : Nat.card (SpecialLinearGroup (Fin 2) (ZMod 5)) = 120 := by
    rw [Matrix.card_SL_field, ZMod.card]
    simp [Fin.prod_univ_two]
  have good : Arche.Lessons.Astra.LinearPslSimple1.Shared.Good 2 (ZMod 5) := fun _ => by
    rw [Nat.card_zmod]; decide
  have perf : commutator (SpecialLinearGroup (Fin 2) (ZMod 5)) = ⊤ :=
    Arche.Lessons.Astra.LinearPslSimple1.Shared.perfect le_rfl good
  have psl : IsSimpleGroup PSL(2, ZMod 5) :=
    Arche.Lessons.Astra.LinearPslSimple1.Shared.simple le_rfl good
  let S := SpecialLinearGroup (Fin 2) (ZMod 5)
  have val : ((-1 : S) : Matrix (Fin 2) (Fin 2) (ZMod 5)) = -1 := by
    rfl
  have centre : (Subgroup.center S : Set S) = {1, -1} := by
    ext g
    constructor
    · intro hg
      have c := Subgroup.mem_center_iff.mp hg
      have c1 := congrArg Subtype.val (c ⟨!![1, 1; 0, 1], by simp [det_fin_two_of]⟩)
      have c2 := congrArg Subtype.val (c ⟨!![1, 0; 1, 1], by simp [det_fin_two_of]⟩)
      change !![1, 1; 0, 1] * g.1 = g.1 * !![1, 1; 0, 1] at c1
      change !![1, 0; 1, 1] * g.1 = g.1 * !![1, 0; 1, 1] at c2
      have a := congrFun (congrFun c1 0) 0
      have b := congrFun (congrFun c1 0) 1
      have d := congrFun (congrFun c2 0) 0
      simp [Matrix.mul_apply, Fin.sum_univ_two] at a b d
      have det := g.2
      rw [det_fin_two, a, d, mul_zero, sub_zero] at det
      have e : g.1 1 1 = g.1 0 0 := by linear_combination b
      rw [e] at det
      have sq : ∀ x : ZMod 5, x * x = 1 → x = 1 ∨ x = -1 := by decide
      rcases sq _ det with h | h
      · left
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h, a, d, e]
      · right
        rw [Set.mem_singleton_iff]
        apply Subtype.ext
        rw [val]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h, a, d, e]
    · rintro (rfl | h)
      · exact one_mem _
      rw [Set.mem_singleton_iff.mp h]
      exact Subgroup.mem_center_iff.mpr fun x => by rw [mul_neg, neg_mul, mul_one, one_mul]
  have ne1 : (-1 : S) ≠ 1 := by
    intro h
    have := congrFun (congrFun (congrArg Subtype.val h) 0) 0
    rw [val] at this
    have h' : (-1 : ZMod 5) = 1 := by simpa using this
    exact absurd h' (by decide)
  have nbot : Subgroup.center S ≠ ⊥ := by
    intro h
    have : (-1 : S) ∈ Subgroup.center S := by
      rw [← SetLike.mem_coe, centre]; exact .inr rfl
    rw [h, Subgroup.mem_bot] at this
    exact ne1 this
  have ntop : Subgroup.center S ≠ ⊤ := by
    intro h
    have h1 : Nat.card (Subgroup.center S) = 120 := by rw [h, Subgroup.card_top]; exact card
    have h2 : Nat.card (Subgroup.center S) ≤ 2 := by
      change Nat.card (Subgroup.center S : Set S) ≤ 2
      rw [Nat.card_coe_set_eq, centre]
      exact (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
    omega
  have nsimple : ¬ IsSimpleGroup S := by
    intro h
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) with h | h
    · exact nbot h
    · exact ntop h
  have nab : ¬ ∀ x y : PSL(2, ZMod 5), x * y = y * x := by
    intro h
    have : commutator PSL(2, ZMod 5) = ⊤ := by
      let f := QuotientGroup.mk' (Subgroup.center S)
      have fs : Function.Surjective f := QuotientGroup.mk'_surjective _
      have : (commutator S).map f = commutator PSL(2, ZMod 5) := by
        rw [commutator_def, commutator_def, Subgroup.map_commutator,
          Subgroup.map_top_of_surjective f fs]
      rw [← this, perf, Subgroup.map_top_of_surjective f fs]
    have b : commutator PSL(2, ZMod 5) = ⊥ := by
      rw [commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
      intro x _
      exact Subgroup.mem_centralizer_iff.mpr fun y _ => h y x
    rw [b] at this
    exact bot_ne_top this
  have a5 : commutator (alternatingGroup (Fin 5)) = ⊤ := by
    have := alternatingGroup.isSimpleGroup (α := Fin 5) (by simp)
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator (alternatingGroup (Fin 5)))
      with h | h
    · exfalso
      rw [commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer] at h
      have c : ∀ x y : alternatingGroup (Fin 5), x * y = y * x := fun x y =>
        Subgroup.mem_centralizer_iff.mp (h (Subgroup.mem_top y)) x (Subgroup.mem_top x)
      exact absurd c (by decide +kernel)
    · exact h
  have prod : commutator (alternatingGroup (Fin 5) × alternatingGroup (Fin 5)) = ⊤ := by
    rw [commutator_def, ← Subgroup.top_prod_top, Subgroup.commutator_prod_prod, ← commutator_def, a5]
  have nprod : ¬ IsSimpleGroup (alternatingGroup (Fin 5) × alternatingGroup (Fin 5)) := by
    intro h
    have := alternatingGroup.isSimpleGroup (α := Fin 5) (by simp)
    have nt : Nontrivial (alternatingGroup (Fin 5)) := IsSimpleGroup.toNontrivial
    obtain ⟨x, hx⟩ := exists_ne (1 : alternatingGroup (Fin 5))
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal
      (MonoidHom.fst (alternatingGroup (Fin 5)) (alternatingGroup (Fin 5))).ker
      with h | h
    · have : (1, x) ∈ (MonoidHom.fst (alternatingGroup (Fin 5)) (alternatingGroup (Fin 5))).ker :=
        rfl
      rw [h, Subgroup.mem_bot] at this
      exact hx (Prod.ext_iff.mp this).2
    · have : (x, 1) ∈ (MonoidHom.fst (alternatingGroup (Fin 5)) (alternatingGroup (Fin 5))).ker := by
        rw [h]; trivial
      exact hx this
  refine ⟨card, perf, ⟨Subgroup.center S, inferInstance, centre, nbot, ntop, rfl⟩, nab, nsimple,
    fun G _ _ h1 h2 => order_at_least G h1 h2, ⟨prod, nprod⟩, ?_, ?_⟩
  · intro G _ h N _ c
    have le : commutator G ≤ N :=
      (Subgroup.Normal.quotient_commutative_iff_commutator_le (N := N)).mp ⟨⟨c⟩⟩
    rw [h] at le
    exact top_le_iff.mp le
  · intro h
    have : Nontrivial S := ⟨⟨-1, 1, ne1⟩⟩
    exact nsimple (h S perf)

end Perfect

/-! ### `PGL_n` is not `PSL_n × C_d` -/

section Direct

lemma not_direct (F : Type) [Field F] (n d : ℕ) (hn : 1 ≤ n) (hd : 1 < d) :
    ¬ Nonempty (PGL(n, F) ≃* PSL(n, F) × Multiplicative (ZMod d)) := by
  rintro ⟨e⟩
  have : Fact (1 < d) := ⟨hd⟩
  have z : Subgroup.center PGL(n, F) = ⊥ :=
    (Arche.Lessons.Astra.LinearCentresAndProjectiveGroups1.Lines.certificate F n hn).2.1
  let c : PSL(n, F) × Multiplicative (ZMod d) := (1, Multiplicative.ofAdd 1)
  have : e.symm c ∈ Subgroup.center PGL(n, F) := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    apply e.injective
    rw [map_mul, map_mul, e.apply_symm_apply]
    exact Prod.ext (by simp [c]) (mul_comm _ _)
  rw [z, Subgroup.mem_bot] at this
  have h := congrArg e this
  rw [e.apply_symm_apply, map_one] at h
  have : (1 : ZMod d) = 0 := Multiplicative.ofAdd.injective (Prod.ext_iff.mp h).2
  exact one_ne_zero this

/-- `grp.linear.false-pgl-is-psl-times-cyclic.witness` -/
theorem pgl_not_direct :
    Nat.gcd 2 (3 - 1) = 2 ∧
    Subgroup.center PGL(2, ZMod 3) = ⊥ ∧
    (∃ z : PSL(2, ZMod 3) × Multiplicative (ZMod 2), z ≠ 1 ∧ z ∈ Subgroup.center _) ∧
    (¬ Nonempty (PGL(2, ZMod 3) ≃* PSL(2, ZMod 3) × Multiplicative (ZMod 2))) ∧
    (∀ (F : Type) [Field F] [Finite F] (n : ℕ), 2 ≤ n →
      Subgroup.center PGL(n, F) = ⊥ ∧
      (1 < n.gcd (Nat.card F - 1) → ¬ Nonempty (PGL(n, F) ≃*
        PSL(n, F) × Multiplicative (ZMod (n.gcd (Nat.card F - 1)))))) ∧
    (∃ (G : Type) (_ : CommGroup G) (N : Subgroup G), IsCyclic (G ⧸ N) ∧
      ¬ Nonempty (G ≃* N × (G ⧸ N))) ∧
    ¬ ∀ (F : Type) [Field F] [Finite F] (n : ℕ), 2 ≤ n → Nonempty (PGL(n, F) ≃*
        PSL(n, F) × Multiplicative (ZMod (n.gcd (Nat.card F - 1)))) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have nd := not_direct (ZMod 3) 2 2 (by norm_num) one_lt_two
  refine ⟨by decide,
    (Arche.Lessons.Astra.LinearCentresAndProjectiveGroups1.Lines.certificate (ZMod 3) 2
      one_le_two).2.1, ?_, nd, ?_, ?_, ?_⟩
  · refine ⟨(1, Multiplicative.ofAdd 1), ?_, ?_⟩
    · intro h
      have : (1 : ZMod 2) = 0 := Multiplicative.ofAdd.injective (Prod.ext_iff.mp h).2
      exact one_ne_zero this
    · exact Subgroup.mem_center_iff.mpr fun g => Prod.ext (by simp) (mul_comm _ _)
  · intro F _ _ n hn
    exact ⟨(Arche.Lessons.Astra.LinearCentresAndProjectiveGroups1.Lines.certificate F n
      (by omega)).2.1, fun h => not_direct F n _ (by omega) h⟩
  · let G := Multiplicative (ZMod 4)
    let N : Subgroup G := Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4))
    refine ⟨G, inferInstance, N, isCyclic_of_surjective (QuotientGroup.mk' N)
      (QuotientGroup.mk'_surjective N), ?_⟩
    rintro ⟨e⟩
    have cN : Nat.card N = 2 := by
      rw [Nat.card_zpowers, orderOf_ofAdd_eq_addOrderOf]
      exact addOrderOf_eq_prime (p := 2) (by decide) (by decide)
    have cQ : Nat.card (G ⧸ N) = 2 := by
      have h := Subgroup.card_eq_card_quotient_mul_card_subgroup N
      rw [cN, show Nat.card G = 4 from Nat.card_zmod 4] at h
      omega
    have sq : ∀ x : N × (G ⧸ N), x ^ 2 = 1 := by
      intro x
      refine Prod.ext ?_ ?_
      · rw [Prod.pow_fst, ← cN]
        exact pow_card_eq_one'
      · rw [Prod.pow_snd, ← cQ]
        exact pow_card_eq_one'
    have h := sq (e (Multiplicative.ofAdd (1 : ZMod 4)))
    rw [← map_pow, ← map_one e] at h
    exact absurd (e.injective h) (by decide)
  · intro h
    exact nd (by
      have := h (ZMod 3) 2 le_rfl
      rwa [Nat.card_zmod] at this)

end Direct

/-! ### `PGL_n` need not be simple when `PSL_n` is -/

section NotSimple

open Arche.Lessons.CertFour.LinIwasawa
open Arche.Lessons.Astra.LinearPslSimple1
open MulAction


/-- `grp.linear.false-pgl-simple.witness` -/
theorem pgl_not_simple :
    let G := PGL(2, ZMod 5)
    let P : Subgroup G := (Matrix.SpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod 5)).range
    let Q : Subgroup G := Subgroup.closure (Set.range (Line.aff (1 : (ZMod 5)ˣ)))
    Nat.card G = 120 ∧ P.Normal ∧ P.index = Nat.gcd 2 4 ∧ P.index = 2 ∧ Nat.card P = 60 ∧
    Nonempty (P ≃* PSL(2, ZMod 5)) ∧ IsSimpleGroup PSL(2, ZMod 5) ∧ ¬ IsSimpleGroup G ∧
    IsPreprimitive G (OnePoint (ZMod 5)) ∧
    Q ≤ stabilizer G (OnePoint.infty : OnePoint (ZMod 5)) ∧
    (∀ x ∈ Q, ∀ y ∈ Q, x * y = y * x) ∧
    (∀ g ∈ stabilizer G (OnePoint.infty : OnePoint (ZMod 5)), ∀ x ∈ Q, g * x * g⁻¹ ∈ Q) ∧
    Subgroup.normalClosure (Q : Set G) = P ∧ commutator G ≠ ⊤ ∧
    (∀ (F : Type) [Field F] [Finite F] (n : ℕ), 2 ≤ n →
      (n = 2 → Nat.card F ≠ 2 ∧ Nat.card F ≠ 3) →
      (IsSimpleGroup PGL(n, F) ↔ n.gcd (Nat.card F - 1) = 1) ∧
      (IsSimpleGroup PGL(n, F) →
        (Matrix.SpecialLinearGroup.toPGL (n := Fin n) (R := F)).range = ⊤ ∧
        Nonempty (PGL(n, F) ≃* PSL(n, F)))) ∧
    ¬ ∀ (F : Type) [Field F] [Finite F] (n : ℕ), 2 ≤ n →
      IsSimpleGroup PSL(n, F) → IsSimpleGroup PGL(n, F) := by
  intro G P Q
  have good : Shared.Good 2 (ZMod 5) := fun _ => by rw [Nat.card_zmod]; decide
  have general : ∀ (F : Type) [Field F] [Finite F] (n : ℕ), 2 ≤ n → Shared.Good n F →
      (IsSimpleGroup PGL(n, F) ↔ n.gcd (Nat.card F - 1) = 1) ∧
      (IsSimpleGroup PGL(n, F) →
        (Matrix.SpecialLinearGroup.toPGL (n := Fin n) (R := F)).range = ⊤ ∧
        Nonempty (PGL(n, F) ≃* PSL(n, F))) := by
    intro F _ _ n hn hf
    obtain ⟨-, -, -, -, -, -, -, cl, -, fin⟩ := Normal.classification (F := F) hn hf
    refine ⟨(fin inferInstance).2.2.2.2, fun hs => ?_⟩
    have top : (Matrix.SpecialLinearGroup.toPGL (n := Fin n) (R := F)).range = ⊤ := by
      have nm : (Normal.P n F).Normal := (cl _).mpr (.inr le_rfl)
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Normal.P n F) with h | h
      · exfalso
        have := Shared.simple hn hf
        have : Nontrivial PSL(n, F) := IsSimpleGroup.toNontrivial
        obtain ⟨x, hx⟩ := exists_ne (1 : PSL(n, F))
        obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective x
        have m : Matrix.SpecialLinearGroup.toPGL s ∈ Normal.P n F := ⟨s, rfl⟩
        rw [h, Subgroup.mem_bot] at m
        exact hx (Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
          (by rw [map_one]; exact m))
      · exact h
    refine ⟨top, ?_⟩
    have surj : Function.Surjective
        (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin n) (R := F)) := by
      intro y
      have : y ∈ (Matrix.SpecialLinearGroup.toPGL (n := Fin n) (R := F)).range := by
        rw [top]; trivial
      obtain ⟨s, rfl⟩ := this
      exact ⟨QuotientGroup.mk s, rfl⟩
    exact ⟨(MulEquiv.ofBijective _
      ⟨Matrix.ProjectiveSpecialLinearGroup.toPGL_injective, surj⟩).symm⟩
  have psl : IsSimpleGroup PSL(2, ZMod 5) := Shared.simple le_rfl good
  have cardG : Nat.card G = 120 := by
    have z : Nat.card (Subgroup.center (GL (Fin 2) (ZMod 5))) = 4 := by
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar,
        ← Nat.card_congr (MonoidHom.ofInjective (f := Matrix.GeneralLinearGroup.scalar (Fin 2))
          (fun a b h => by
            have := congrArg (fun g : GL (Fin 2) (ZMod 5) => g.val 0 0) h
            exact Units.ext (by simpa using this))).toEquiv,
        Nat.card_units, Nat.card_zmod]
    have gl : Nat.card (GL (Fin 2) (ZMod 5)) = 480 := by
      rw [Matrix.card_GL_field, ZMod.card]
      simp [Fin.prod_univ_two]
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup
      (Subgroup.center (GL (Fin 2) (ZMod 5)))
    rw [z, gl] at h
    change Nat.card (GL (Fin 2) (ZMod 5) ⧸ Subgroup.center (GL (Fin 2) (ZMod 5))) = 120
    omega
  have inj : Function.Injective
      (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod 5)) :=
    Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
  have range : (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod 5)).range = P := by
    ext g
    constructor
    · rintro ⟨s, rfl⟩
      obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective s
      exact ⟨s, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨QuotientGroup.mk s, rfl⟩
  have isoP : Nonempty (P ≃* PSL(2, ZMod 5)) := by
    rw [← range]
    exact ⟨(MonoidHom.ofInjective inj).symm⟩
  have cardP : Nat.card P = 60 := by
    obtain ⟨e⟩ := isoP
    rw [Nat.card_congr e.toEquiv]
    have sl : Nat.card (SpecialLinearGroup (Fin 2) (ZMod 5)) = 120 := by
      rw [Matrix.card_SL_field, ZMod.card]
      simp [Fin.prod_univ_two]
    have z : Nat.card (Subgroup.center (SpecialLinearGroup (Fin 2) (ZMod 5))) = 2 := by
      obtain ⟨-, -, ⟨N, -, hN, -, -, rfl⟩, -⟩ := perfect_not_simple
      change Nat.card (Subgroup.center (SpecialLinearGroup (Fin 2) (ZMod 5)) :
        Set (SpecialLinearGroup (Fin 2) (ZMod 5))) = 2
      rw [Nat.card_coe_set_eq, hN, Set.ncard_pair]
      intro h
      have := congrArg (fun g : SpecialLinearGroup (Fin 2) (ZMod 5) => g.1 0 0) h
      have h' : (1 : ZMod 5) = -1 := by simpa using this
      exact absurd h' (by decide)
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup
      (Subgroup.center (SpecialLinearGroup (Fin 2) (ZMod 5)))
    rw [z, sl] at h
    change Nat.card (SpecialLinearGroup (Fin 2) (ZMod 5) ⧸
      Subgroup.center (SpecialLinearGroup (Fin 2) (ZMod 5))) = 60
    omega
  have index : P.index = 2 := by
    have h := P.card_mul_index
    rw [cardP, cardG] at h
    omega
  have cl := Normal.pgl (F := ZMod 5) (n := 2) le_rfl good
  have normal : P.Normal := (cl P).mpr (.inr le_rfl)
  have ns : ¬ IsSimpleGroup G := by
    intro h
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P with h | h
    · rw [h, Subgroup.card_bot] at cardP
      omega
    · rw [h, Subgroup.index_top] at index
      omega
  have two : IsMultiplyPretransitive G (OnePoint (ZMod 5)) 2 := by
    have three : IsMultiplyPretransitive G (OnePoint (ZMod 5)) 3 := by
      refine ⟨fun a b => ?_⟩
      obtain ⟨g, hg⟩ := Line.to_std a
      obtain ⟨h, hh⟩ := Line.to_std b
      exact ⟨h⁻¹ * g, by rw [mul_smul, hg, ← hh, inv_smul_smul]⟩
    refine isMultiplyPretransitive_of_le (n := 3) (by norm_num) ?_
    change 3 ≤ Nat.card (Option (ZMod 5))
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ZMod.card]
    norm_num
  have prim : IsPreprimitive G (OnePoint (ZMod 5)) := isPreprimitive_of_is_two_pretransitive two
  have affQ : ∀ b, Line.aff 1 b ∈ Q := fun b => Subgroup.subset_closure ⟨b, rfl⟩
  have trans : ∀ x ∈ Q, ∃ b : ZMod 5, x = Line.aff 1 b := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x h => obtain ⟨b, rfl⟩ := h; exact ⟨b, rfl⟩
    | one =>
      refine ⟨0, ?_⟩
      have h : Line.aff (1 : (ZMod 5)ˣ) 0 * Line.aff 1 0 = Line.aff 1 0 := by
        rw [Line.aff_mul]; simp
      exact (mul_eq_right.mp h).symm
    | mul x y _ _ hx hy =>
      obtain ⟨b, rfl⟩ := hx
      obtain ⟨c, rfl⟩ := hy
      exact ⟨c + b, by rw [Line.aff_mul]; simp⟩
    | inv x _ hx =>
      obtain ⟨b, rfl⟩ := hx
      refine ⟨-b, inv_eq_of_mul_eq_one_right ?_⟩
      have h : Line.aff (1 : (ZMod 5)ˣ) 0 * Line.aff 1 0 = Line.aff 1 0 := by
        rw [Line.aff_mul]; simp
      rw [Line.aff_mul]
      simpa using mul_eq_right.mp h
  have stab : Q ≤ stabilizer G (OnePoint.infty : OnePoint (ZMod 5)) :=
    (Subgroup.closure_le _).mpr (by rintro _ ⟨b, rfl⟩; exact Line.aff_infty 1 b)
  have abel : ∀ x ∈ Q, ∀ y ∈ Q, x * y = y * x := by
    intro x hx y hy
    obtain ⟨b, rfl⟩ := trans x hx
    obtain ⟨c, rfl⟩ := trans y hy
    rw [Line.aff_mul, Line.aff_mul]
    simp [add_comm]
  have conj : ∀ g ∈ stabilizer G (OnePoint.infty : OnePoint (ZMod 5)), ∀ x ∈ Q,
      g * x * g⁻¹ ∈ Q := by
    intro g hg x hx
    obtain ⟨b, rfl⟩ := trans x hx
    obtain ⟨A, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
    obtain ⟨a, c, -, -, e⟩ := Line.eq_aff ((Line.fix_infty A).1 hg)
    have : Line.aff a c * Line.aff 1 b = Line.aff 1 (a * b) * Line.aff a c := by
      rw [Line.aff_mul, Line.aff_mul]
      simp [add_comm]
    rw [e, this, mul_inv_cancel_right]
    exact affQ _
  have closure : Subgroup.normalClosure (Q : Set G) = P := by
    apply le_antisymm
    · refine Subgroup.normalClosure_le_normal ?_
      intro x hx
      obtain ⟨b, rfl⟩ := trans x hx
      exact Line.translation_mem b
    · rcases (cl _).mp Subgroup.normalClosure_normal with h | h
      · exfalso
        have m : Line.aff (1 : (ZMod 5)ˣ) 1 ∈ Subgroup.normalClosure (Q : Set G) :=
          Subgroup.subset_normalClosure (affQ 1)
        rw [h, Subgroup.mem_bot] at m
        have := congrArg (fun g : G => g • ((0 : ZMod 5) : OnePoint (ZMod 5))) m
        simp only [one_smul] at this
        rw [Line.aff_coe] at this
        exact absurd (OnePoint.coe_injective this) (by simp)
      · exact h
  have nperf : commutator G ≠ ⊤ := by
    have le : commutator G ≤ P := by
      have c : IsCyclic (G ⧸ P) := isCyclic_of_prime_card (p := 2) index
      exact (Subgroup.Normal.quotient_commutative_iff_commutator_le (N := P)).mp
        ⟨⟨IsCyclic.commGroup.mul_comm⟩⟩
    intro h
    rw [h, top_le_iff] at le
    rw [le, Subgroup.index_top] at index
    omega
  refine ⟨cardG, normal, by rw [index]; decide, index, cardP, isoP, psl, ns, prim, stab, abel,
    conj, closure, nperf, fun F _ _ n hn h => general F n hn h, ?_⟩
  intro h
  exact ns (h (ZMod 5) 2 le_rfl psl)

end NotSimple

/-! ### `PGL₂(F₉)` is not `S₆` -/

section Nine

open Arche.Lessons.CertFour.LinIwasawa

lemma central {F : Type*} [Field F] [DecidableEq F] (g : GL (Fin 2) F) :
    (Matrix.ProjGenLinGroup.mk g : PGL(2, F)) = 1 ↔
      g.val 0 1 = 0 ∧ g.val 1 0 = 0 ∧ g.val 0 0 = g.val 1 1 := by
  rw [← map_one (Matrix.ProjGenLinGroup.mk (n := Fin 2) (R := F)), Line.mk_eq]
  constructor
  · rintro ⟨u, h⟩
    have h00 := h 0 0
    have h01 := h 0 1
    have h10 := h 1 0
    have h11 := h 1 1
    simp at h00 h01 h10 h11
    exact ⟨h01, h10, mul_right_cancel₀ u.ne_zero (h00.trans h11.symm)⟩
  · rintro ⟨h01, h10, e⟩
    have d := Line.det_ne g
    rw [h01, zero_mul, sub_zero] at d
    refine ⟨(Units.mk0 _ (left_ne_zero_of_mul d))⁻¹, fun i j => ?_⟩
    have z := left_ne_zero_of_mul d
    fin_cases i <;> fin_cases j
    · simp [z]
    · simp [h01]
    · simp [h10]
    · simp [← e, z]

lemma s6_orders : ∀ σ : Equiv.Perm (Fin 6), ∃ k ∈ Finset.Icc 1 6, σ ^ k = 1 := by
  decide +kernel

lemma nine (F : Type*) [Field F] [Fintype F] [DecidableEq F] (h9 : Fintype.card F = 9) (i : F) (hi : i ^ 2 = -1) :
    (1 + i) ^ 2 = -i ∧ (1 + i) ^ 4 = -1 ∧ orderOf (1 + i) = 8 ∧
    ∃ z w : PGL(2, F),
      (∀ x : F, z • (x : OnePoint F) = (((1 + i) * x : F) : OnePoint F)) ∧
      (∀ x : F, x + 1 ≠ 0 → w • (x : OnePoint F) = (((1 + i) / (x + 1) : F) : OnePoint F)) ∧
      orderOf z = 8 ∧ orderOf w = 10 := by
  have : CharP F 3 := charP_of_card_eq_prime_pow (p := 3) (f := 2) (by rw [h9]; rfl)
  have three : (3 : F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 3
  have one2 : (-1 : F) ≠ 1 := by
    intro h
    have : (1 : F) = 0 := by linear_combination three + h
    exact one_ne_zero this
  have a2 : (1 + i) ^ 2 = -i := by linear_combination hi + i * three
  have a4 : (1 + i) ^ 4 = -1 := by
    rw [show (1 + i) ^ 4 = ((1 + i) ^ 2) ^ 2 by ring, a2, neg_sq, hi]
  have a8 : (1 + i) ^ 8 = 1 := by
    rw [show (1 + i) ^ 8 = ((1 + i) ^ 4) ^ 2 by ring, a4]; ring
  have ord : orderOf (1 + i) = 8 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime_pow (p := 2) (n := 2) (by rw [show 2 ^ 2 = 4 from rfl, a4]; exact one2) a8
  have a0 : 1 + i ≠ 0 := by
    intro h
    rw [h] at a8
    exact zero_ne_one ((zero_pow (by norm_num : (8 : ℕ) ≠ 0)).symm.trans a8)
  refine ⟨a2, a4, ord, ?_⟩
  set a := 1 + i with ha
  let A : GL (Fin 2) F := Line.mat a 0 0 1 (by simpa using a0)
  let B : GL (Fin 2) F := Line.mat 0 a 1 1 (by simpa using a0)
  refine ⟨Matrix.ProjGenLinGroup.mk A, Matrix.ProjGenLinGroup.mk B, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [Line.mk_smul, OnePoint.smul_some_eq_ite]
    change (if (0 : F) * x + 1 = 0 then OnePoint.infty else
      (((a * x + 0) / (0 * x + 1) : F) : OnePoint F)) = _
    simp
  · intro x hx
    rw [Line.mk_smul, OnePoint.smul_some_eq_ite]
    change (if (1 : F) * x + 1 = 0 then OnePoint.infty else
      (((0 * x + a) / (1 * x + 1) : F) : OnePoint F)) = _
    simp [hx]
  · have pw : ∀ k : ℕ, A.val ^ k = !![a ^ k, 0; 0, 1] := by
      intro k
      induction k with
      | zero => simp [Matrix.one_fin_two]
      | succ k ih =>
        rw [pow_succ, ih, show A.val = !![a, 0; 0, 1] from rfl, Matrix.mul_fin_two]
        simp [pow_succ]
    have iff : ∀ k : ℕ, (Matrix.ProjGenLinGroup.mk A : PGL(2, F)) ^ k = 1 ↔ a ^ k = 1 := by
      intro k
      rw [← map_pow, central, Units.val_pow_eq_pow_val, pw]
      simp
    have e : orderOf (Matrix.ProjGenLinGroup.mk A : PGL(2, F)) = orderOf a :=
      orderOf_eq_orderOf_iff.mpr iff
    rw [e, ord]
  · have m2 : B.val ^ 2 = !![a, a; 1, a + 1] := by
      rw [sq, show B.val = !![0, a; 1, 1] from rfl, Matrix.mul_fin_two]
      congr 1; simp
    have m4 : B.val ^ 4 = !![1, 1 - i; -i, 1 - i] := by
      rw [show B.val ^ 4 = B.val ^ 2 * B.val ^ 2 by rw [← pow_add], m2, Matrix.mul_fin_two]
      have e0 : a * a + a * 1 = 1 := by rw [ha]; linear_combination hi + i * three
      have e1 : a * a + a * (a + 1) = 1 - i := by
        rw [ha]; linear_combination 2 * hi + (2 * i) * three
      have e2 : 1 * a + (a + 1) * 1 = -i := by rw [ha]; linear_combination (i + 1) * three
      have e3 : 1 * a + (a + 1) * (a + 1) = 1 - i := by
        rw [ha]; linear_combination hi + (2 * i + 1) * three
      rw [e0, e1, e2, e3]
    have m5 : B.val ^ 5 = !![1 - i, 2; 1 - i, 2 - 2 * i] := by
      rw [pow_succ, m4, show B.val = !![0, a; 1, 1] from rfl, Matrix.mul_fin_two]
      have e0 : 1 * a + (1 - i) * 1 = 2 := by rw [ha]; ring
      have e1 : -i * a + (1 - i) * 1 = 2 - 2 * i := by rw [ha]; linear_combination -hi
      rw [e0, e1]
      congr 1; simp
    have m10 : B.val ^ 10 = !![2 + 2 * i, 0; 0, 2 + 2 * i] := by
      rw [show B.val ^ 10 = B.val ^ 5 * B.val ^ 5 by rw [← pow_add], m5, Matrix.mul_fin_two]
      have e0 : (1 - i) * (1 - i) + 2 * (1 - i) = 2 + 2 * i := by
        linear_combination hi - (2 * i) * three
      have e1 : (1 - i) * 2 + 2 * (2 - 2 * i) = 0 := by linear_combination (2 - 2 * i) * three
      have e2 : (1 - i) * (1 - i) + (2 - 2 * i) * (1 - i) = 0 := by
        linear_combination 3 * hi - (2 * i) * three
      have e3 : (1 - i) * 2 + (2 - 2 * i) * (2 - 2 * i) = 2 + 2 * i := by
        linear_combination 4 * hi - (4 * i) * three
      rw [e0, e1, e2, e3]
    have i1 : 1 - i ≠ 0 := by
      intro h
      have e : i = 1 := by linear_combination -h
      rw [e, one_pow] at hi
      exact one2 hi.symm
    have i0 : i ≠ 0 := by
      intro h
      rw [h] at hi
      have : (1 : F) = 0 := by linear_combination hi
      exact one_ne_zero this
    set w : PGL(2, F) := Matrix.ProjGenLinGroup.mk B with hw
    have w10 : w ^ 10 = 1 := by
      rw [hw, ← map_pow, central, Units.val_pow_eq_pow_val, m10]
      simp
    have w5 : w ^ 5 ≠ 1 := by
      rw [hw, Ne, ← map_pow, central, Units.val_pow_eq_pow_val, m5]
      rintro ⟨-, h, -⟩
      exact i1 (by simpa using h)
    have w2 : w ^ 2 ≠ 1 := by
      rw [hw, Ne, ← map_pow, central, Units.val_pow_eq_pow_val, m2]
      rintro ⟨-, h, -⟩
      exact one_ne_zero (show (1 : F) = 0 by simp at h)
    have d := orderOf_dvd_of_pow_eq_one w10
    have le := Nat.le_of_dvd (by norm_num) d
    have n5 : ¬ orderOf w ∣ 5 := fun h => w5 (orderOf_dvd_iff_pow_eq_one.mp h)
    have n2 : ¬ orderOf w ∣ 2 := fun h => w2 (orderOf_dvd_iff_pow_eq_one.mp h)
    revert d n5 n2
    generalize orderOf w = k at le ⊢
    interval_cases k <;> decide

/-- `grp.linear.false-pgl2-f9-is-s6.witness` -/
theorem pgl2_f9 :
    (∃ (F : Type) (_ : Field F) (_ : Fintype F) (i : F), Fintype.card F = 9 ∧ i ^ 2 = -1) ∧
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 9 → ∀ i : F, i ^ 2 = -1 →
      (1 + i) ^ 2 = -i ∧ (1 + i) ^ 4 = -1 ∧ orderOf (1 + i) = 8 ∧
      ∃ z w : PGL(2, F),
        (∀ x : F, z • (x : OnePoint F) = (((1 + i) * x : F) : OnePoint F)) ∧
        (∀ x : F, x + 1 ≠ 0 → w • (x : OnePoint F) = (((1 + i) / (x + 1) : F) : OnePoint F)) ∧
        orderOf z = 8 ∧ orderOf w = 10) ∧
    (∀ σ : Equiv.Perm (Fin 6), orderOf σ ∈ Finset.Icc 1 6) ∧
    (∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 9 →
      ¬ Nonempty (PGL(2, F) ≃* Equiv.Perm (Fin 6))) := by
  have ex : ∃ (F : Type) (_ : Field F) (_ : Fintype F) (i : F), Fintype.card F = 9 ∧ i ^ 2 = -1 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let F := GaloisField 3 2
    have : Fintype F := Fintype.ofFinite _
    have h9 : Fintype.card F = 9 := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 two_ne_zero]
      norm_num
    obtain ⟨i, hi⟩ := (FiniteField.isSquare_neg_one_iff (F := F)).mpr (by rw [h9]; norm_num)
    exact ⟨F, inferInstance, inferInstance, i, h9, by rw [sq, ← hi]⟩
  have orders : ∀ σ : Equiv.Perm (Fin 6), orderOf σ ∈ Finset.Icc 1 6 := by
    intro σ
    obtain ⟨k, hk, h⟩ := s6_orders σ
    rw [Finset.mem_Icc] at hk ⊢
    exact ⟨orderOf_pos σ, (orderOf_le_of_pow_eq_one (by omega) h).trans hk.2⟩
  refine ⟨ex, fun F _ _ _ h9 i hi => ?_, orders, ?_⟩
  · exact nine F h9 i hi
  · rintro F _ _ h9 ⟨e⟩
    classical
    obtain ⟨i, hi⟩ := (FiniteField.isSquare_neg_one_iff (F := F)).mpr (by rw [h9]; norm_num)
    obtain ⟨-, -, -, z, -, -, -, hz, -⟩ := nine F h9 i (by rw [sq, ← hi])
    have := orders (e z)
    rw [MulEquiv.orderOf_eq, hz] at this
    exact absurd (Finset.mem_Icc.mp this).2 (by norm_num)

end Nine

end Arche.Lessons.Sol.L4.B10
