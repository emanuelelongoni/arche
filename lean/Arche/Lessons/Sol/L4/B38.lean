import Mathlib
import Arche.Lessons.Astra.LinearTransvections1.Properties
import Arche.Lessons.Astra.LinearTransvections1.Conjugate
import Arche.Lessons.Astra.LinearPslSimple1.Shared
import Arche.Lessons.Astra.LinearPslSimple1.Normal
import Arche.Lessons.Astra.LinearPslSimple1.Orders
import Arche.Lessons.Astra.LinearPslSimple1.Classes
import Arche.Lessons.CertFour.LinIwasawa.SL2Integers
import Arche.Lessons.Linear.SylowOfSL2
import Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Simple
import Arche.Lessons.Astra.LinearExceptionalIsomorphisms2.Icosa
import Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Polyhedral

/-! Solutions of exercises on transvections and on the simplicity of `PSLₙ`. -/

set_option linter.all false

namespace Arche.Lessons.Sol.L4.B38

open Matrix Matrix.SpecialLinearGroup Subgroup
open scoped MatrixGroups commutatorElement
open Arche.Lessons.Astra.LinearTransvections1.Conjugate
open Arche.Lessons.Astra.LinearPslSimple1
open Arche.Lessons.CertFour.LinIwasawa.SL2Integers (E12 E21)

/-! ### Transvections as matrices -/

section Tv
variable {F : Type*} [Field F] {n : ℕ}

lemma tv_mulVec (u w x : Fin n → F) : (1 + vecMulVec u w) *ᵥ x = x + (w ⬝ᵥ x) • u := by
  rw [add_mulVec, one_mulVec]
  congr 1
  funext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma form_eq (f : (Fin n → F) →ₗ[F] F) (x : Fin n → F) :
    f x = (fun i => f (Pi.single i 1)) ⬝ᵥ x := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : Pi.single i (x i) = x i • (Pi.single i 1 : Fin n → F) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [this, map_smul, smul_eq_mul, mul_comm]

def dotF (w : Fin n → F) : (Fin n → F) →ₗ[F] F where
  toFun x := w ⬝ᵥ x
  map_add' := dotProduct_add w
  map_smul' c x := by simp [dotProduct_smul]

lemma dotF_apply (w x : Fin n → F) : dotF w x = w ⬝ᵥ x := rfl

lemma dotF_ne {w : Fin n → F} (hw : w ≠ 0) : dotF w ≠ 0 := by
  intro h
  apply hw
  funext i
  have := LinearMap.congr_fun h (Pi.single i 1)
  simpa [dotF_apply] using this

lemma val_of_action {A : Matrix (Fin n) (Fin n) F} {u w : Fin n → F}
    (h : ∀ x, A *ᵥ x = x + (w ⬝ᵥ x) • u) : A = 1 + vecMulVec u w := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun x => ?_
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, h, tv_mulVec]

lemma isTrans_iff (A : SL(n,F)) : IsTrans A ↔
    ∃ u w : Fin n → F, u ≠ 0 ∧ w ≠ 0 ∧ w ⬝ᵥ u = 0 ∧ A.val = 1 + vecMulVec u w := by
  constructor
  · rintro ⟨u, f, hf, hu, h, ha⟩
    refine ⟨u, fun i => f (Pi.single i 1), hu, ?_, ?_, val_of_action fun x => ?_⟩
    · intro h0
      apply hf
      refine LinearMap.ext fun x => ?_
      rw [form_eq f x, h0, zero_dotProduct, LinearMap.zero_apply]
    · rw [← form_eq]; exact h
    · rw [← form_eq]; exact ha x
  · rintro ⟨u, w, hu, hw, h, ha⟩
    exact ⟨u, dotF w, dotF_ne hw, hu, h, fun x => by rw [ha, tv_mulVec]; rfl⟩

lemma vmv_ne {u w : Fin n → F} (hu : u ≠ 0) (hw : w ≠ 0) : vecMulVec u w ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
  intro h
  have := congrFun (congrFun h i) j
  rw [vecMulVec_apply] at this
  exact mul_ne_zero hi hj this

lemma vmv_mul (u w u' w' : Fin n → F) :
    vecMulVec u w * vecMulVec u' w' = (w ⬝ᵥ u') • vecMulVec u w' := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma det_tv (u w : Fin n → F) (h : w ⬝ᵥ u = 0) : (1 + vecMulVec u w).det = 1 := by
  rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, h, add_zero]

def tv (u w : Fin n → F) (h : w ⬝ᵥ u = 0) : SL(n,F) := ⟨1 + vecMulVec u w, det_tv u w h⟩

end Tv

/-! ### Two by two -/

section Two
variable {F : Type*} [Field F]

lemma det2 (g : SL(2,F)) : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
  rw [← det_fin_two]; exact g.2

lemma cayley (g : SL(2,F)) : g.val * g.val = (g.val.trace) • g.val - 1 := by
  have h := det2 g
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two] <;>
    first
      | linear_combination -h
      | ring

lemma sq_sub (g : SL(2,F)) :
    (g.val - 1) ^ 2 = (g.val.trace - 2) • g.val := by
  have : (g.val - 1) ^ 2 = g.val * g.val - (2:F) • g.val + 1 := by
    rw [two_smul, pow_two]; noncomm_ring
  rw [this, cayley, sub_smul]
  abel

lemma val_ne_zero (g : SL(2,F)) : g.val ≠ 0 := by
  intro h
  have := g.2
  rw [h] at this
  simp at this

lemma val_eq_one (g : SL(2,F)) : g.val = 1 ↔ g = 1 :=
  ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩

lemma trace_of_sq (g : SL(2,F)) (h : (g.val - 1) ^ 2 = 0) : g.val.trace = 2 := by
  rw [sq_sub] at h
  rcases smul_eq_zero.mp h with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h (val_ne_zero g)

lemma isTrans_two (g : SL(2,F)) : IsTrans g ↔ g ≠ 1 ∧ g.val.trace = 2 := by
  rw [isTrans_iff]
  constructor
  · rintro ⟨u, w, hu, hw, h, ha⟩
    refine ⟨fun e => vmv_ne hu hw ?_, ?_⟩
    · rw [(val_eq_one g).mpr e] at ha
      exact left_eq_add.mp ha
    · rw [ha, trace_add, trace_one, trace_vecMulVec, dotProduct_comm, h]
      simp
  · rintro ⟨h1, ht⟩
    have hd := det2 g
    rw [trace_fin_two] at ht
    have sq : (g.val 0 0 - 1) ^ 2 + g.val 0 1 * g.val 1 0 = 0 := by
      linear_combination (g.val 0 0) * ht - hd
    have h11 : g.val 1 1 = 2 - g.val 0 0 := by linear_combination ht
    by_cases hc : g.val 1 0 = 0
    · have ha : g.val 0 0 = 1 := by
        rw [hc, mul_zero, add_zero] at sq
        exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp sq)
      have hb : g.val 0 1 ≠ 0 := by
        intro hb
        apply h1
        rw [← val_eq_one]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, h11] <;> norm_num
      refine ⟨![g.val 0 1, 0], ![0, 1], ?_, ?_, ?_, ?_⟩
      · intro e; exact hb (by simpa using congrFun e 0)
      · intro e; simpa using congrFun e 1
      · simp [dotProduct, Fin.sum_univ_two]
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply, ha, hc, h11] <;> norm_num
    · refine ⟨![g.val 0 0 - 1, g.val 1 0], ![1, -(g.val 0 0 - 1) / g.val 1 0], ?_, ?_, ?_, ?_⟩
      · intro e; exact hc (by simpa using congrFun e 1)
      · intro e; simpa using congrFun e 0
      · simp [dotProduct, Fin.sum_univ_two]
        field_simp
        ring
      · have hb : g.val 0 1 = -(g.val 0 0 - 1) ^ 2 / g.val 1 0 := by
          rw [eq_div_iff hc]; linear_combination sq
        ext i j
        fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply, h11, hb]
        all_goals (field_simp; try ring)

end Two

/-! ### Transvections 1 -/

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩

/-- x.grp.linear.transvections.01.solution -/
theorem tr01 :
    (let A : Matrix (Fin 2) (Fin 2) (ZMod 7) := !![3,2;5,6]
     A.det = 1 ∧ !![1,0;2,1] * !![1,1;0,1] * A = (!![1,1;0,1] : Matrix _ _ (ZMod 7)) ∧
     A = !![1,6;0,1] * !![1,0;5,1] * !![1,1;0,1]) ∧
    (let B : Matrix (Fin 2) (Fin 2) ℤ := !![4,7;1,2]
     B.det = 1 ∧ !![1,0;-1,1] * !![1,1;0,1] * !![1,-4;0,1] * B = (!![1,1;0,1] : Matrix _ _ ℤ) ∧
     B = !![1,3;0,1] * !![1,0;1,1] * !![1,1;0,1]) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [det_fin_two_of]; decide
  · decide
  · decide
  · rw [det_fin_two_of]; decide
  · decide
  · decide

/-! ### Transvections 2 and 4 -/

lemma trace_prod (F : Type*) [Field F] :
    (E12 (1:F) * E21 1).val = !![2,1;1,1] := by
  change !![(1:F),1;0,1] * !![1,0;1,1] = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, one_add_one_eq_two]

lemma E12_trans {F : Type*} [Field F] (c : F) (hc : c ≠ 0) : IsTrans (E12 c) := by
  rw [isTrans_two]
  constructor
  · intro h
    apply hc
    exact congrArg (fun g : SL(2,F) => g.val 0 1) h
  · change !![(1:F),c;0,1].trace = 2
    rw [trace_fin_two_of, one_add_one_eq_two]

lemma E21_trans {F : Type*} [Field F] (c : F) (hc : c ≠ 0) : IsTrans (E21 c) := by
  rw [isTrans_two]
  constructor
  · intro h
    apply hc
    exact congrArg (fun g : SL(2,F) => g.val 1 0) h
  · change !![(1:F),0;c,1].trace = 2
    rw [trace_fin_two_of, one_add_one_eq_two]

lemma pow_one_add {R : Type*} [Ring R] (N : R) (h : N * N = 0) (k : ℕ) :
    (1 + N) ^ k = 1 + k • N := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, h, smul_zero,
      add_zero, succ_nsmul]
    abel

/-- x.grp.linear.transvections.02.solution -/
theorem tr02 :
    (∀ (F : Type*) [Field F] (g : SL(2,F)), g ≠ 1 → (g.val - 1) ^ 2 = 0 → IsTrans g) ∧
    (∀ (F : Type*) [Field F],
      IsTrans (E12 (1:F)) ∧ IsTrans (E21 (1:F)) ∧ (E12 (1:F) * E21 1).val = !![2,1;1,1] ∧
      (E12 (1:F) * E21 1).val.trace = 3 ∧ E12 (1:F) * E21 1 ≠ 1 ∧ ¬ IsTrans (E12 (1:F) * E21 1) ∧
      ¬ ∃ H : Subgroup SL(2,F), (H : Set SL(2,F)) = {g | g = 1 ∨ IsTrans g}) ∧
    ((-1 : SL(2, ZMod 3)) ≠ 1 ∧ ¬ IsTrans (-1 : SL(2, ZMod 3)) ∧
      ∀ t₁ t₂ : SL(2, ZMod 3), IsTrans t₁ → IsTrans t₂ → t₁ * t₂ ≠ -1) ∧
    (∀ (n : ℕ) (A : SL(n,ℝ)), IsTrans A → orderOf A = 0) := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro F _ g h1 h2
    exact (isTrans_two g).mpr ⟨h1, trace_of_sq g h2⟩
  · intro F _
    have h1 := E12_trans (1:F) one_ne_zero
    have h2 := E21_trans (1:F) one_ne_zero
    have hv := trace_prod F
    have ht : (E12 (1:F) * E21 1).val.trace = 3 := by
      rw [hv, trace_fin_two_of]; norm_num
    have ne : E12 (1:F) * E21 1 ≠ 1 := by
      intro h
      have := congrArg (fun g : SL(2,F) => g.val 0 1) h
      simp only [hv] at this
      simp at this
    have nt : ¬ IsTrans (E12 (1:F) * E21 1) := by
      rw [isTrans_two, ht]
      rintro ⟨-, h⟩
      apply one_ne_zero (α := F)
      linear_combination h
    refine ⟨h1, h2, hv, ht, ne, nt, ?_⟩
    rintro ⟨H, hH⟩
    have m1 : E12 (1:F) ∈ (H : Set SL(2,F)) := by rw [hH]; exact Or.inr h1
    have m2 : E21 (1:F) ∈ (H : Set SL(2,F)) := by rw [hH]; exact Or.inr h2
    have m : E12 (1:F) * E21 1 ∈ (H : Set SL(2,F)) := H.mul_mem m1 m2
    rw [hH] at m
    exact m.elim ne nt
  · decide
  · rw [isTrans_two]
    rintro ⟨-, h⟩
    revert h
    change ¬ (-1 : Matrix (Fin 2) (Fin 2) (ZMod 3)).trace = 2
    decide
  · intro t₁ t₂ h₁ h₂
    have k : ∀ a b : SL(2, ZMod 3), a.val.trace = 2 → b.val.trace = 2 → a * b ≠ -1 := by decide
    exact k t₁ t₂ ((isTrans_two t₁).mp h₁).2 ((isTrans_two t₂).mp h₂).2
  · intro n A hA
    obtain ⟨u, w, hu, hw, h, ha⟩ := (isTrans_iff A).mp hA
    rw [orderOf_eq_zero_iff']
    intro k hk e
    have e' := congrArg Subtype.val e
    rw [Matrix.SpecialLinearGroup.coe_pow, ha, pow_one_add _ (by rw [vmv_mul, h, zero_smul]),
      Matrix.SpecialLinearGroup.coe_one, add_eq_left, ← Nat.cast_smul_eq_nsmul ℝ] at e'
    rcases smul_eq_zero.mp e' with c | c
    · exact (Nat.cast_ne_zero.mpr hk.ne') c
    · exact vmv_ne hu hw c

/-- x.grp.linear.transvections.04.solution -/
theorem tr04 :
    (∀ (F : Type*) [Field F] (g : SL(2,F)),
      g.val * g.val = g.val.trace • g.val - 1 ∧
      (g.val - 1) ^ 2 = (g.val.trace - 2) • g.val ∧
      (g ≠ 1 → (IsTrans g ↔ g.val.trace = 2))) ∧
    ((!![2,0;0,(2:ℚ)⁻¹] : Matrix (Fin 2) (Fin 2) ℚ).det = 1 ∧
      (!![2,0;0,(2:ℚ)⁻¹] : Matrix (Fin 2) (Fin 2) ℚ).trace = 5/2) ∧
    (∀ (F : Type*) [Field F],
      (E12 (1:F)).val - 1 ≠ 0 ∧ ((E12 (1:F)).val - 1) ^ 2 = 0) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro F _ g
    refine ⟨cayley g, sq_sub g, fun h => ?_⟩
    rw [isTrans_two]
    exact and_iff_right h
  · rw [det_fin_two_of]; norm_num
  · rw [trace_fin_two_of]; norm_num
  · intro F _
    have e : (E12 (1:F)).val - 1 = !![0,1;0,0] := by
      change !![(1:F),1;0,1] - 1 = _
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [e]
    constructor
    · intro h
      have := congrFun (congrFun h 0) 1
      simp at this
    · rw [pow_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-! ### Transvections 3: counting -/

section Count
variable (F : Type*) [Field F] [Finite F] (n : ℕ)

abbrev Pairs := {p : (Fin n → F) × (Fin n → F) // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ⬝ᵥ p.1 = 0}

abbrev Trans := {A : SL(n,F) // IsTrans A}

lemma card_pairs (hn : 1 ≤ n) :
    Nat.card (Pairs F n) = (Nat.card F ^ n - 1) * (Nat.card F ^ (n - 1) - 1) := by
  classical
  have := Fintype.ofFinite F
  let e : Pairs F n ≃ Σ u : {u : Fin n → F // u ≠ 0},
      {w : Fin n → F // w ≠ 0 ∧ w ⬝ᵥ u.1 = 0} :=
    { toFun := fun p => ⟨⟨p.1.1, p.2.1⟩, p.1.2, p.2.2⟩
      invFun := fun x => ⟨(x.1.1, x.2.1), x.1.2, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have fib : ∀ u : {u : Fin n → F // u ≠ 0},
      Nat.card {w : Fin n → F // w ≠ 0 ∧ w ⬝ᵥ u.1 = 0} = Nat.card F ^ (n - 1) - 1 := by
    intro u
    let L : (Fin n → F) →ₗ[F] F := dotF u.1
    have Lne : L ≠ 0 := dotF_ne u.2
    have rank := Module.Dual.finrank_ker_add_one_of_ne_zero Lne
    rw [Module.finrank_fin_fun] at rank
    have ck : Nat.card (LinearMap.ker L) = Nat.card F ^ (n - 1) := by
      rw [Module.natCard_eq_pow_finrank (K := F)]
      congr 1; omega
    have e2 : {w : Fin n → F // w ≠ 0 ∧ w ⬝ᵥ u.1 = 0} ≃
        {x : LinearMap.ker L // x ≠ 0} :=
      { toFun := fun w => ⟨⟨w.1, by
            rw [LinearMap.mem_ker]; change u.1 ⬝ᵥ w.1 = 0
            rw [dotProduct_comm]; exact w.2.2⟩,
          fun h => w.2.1 (congrArg Subtype.val h)⟩
        invFun := fun x => ⟨x.1.1, fun h => x.2 (Subtype.ext h), by
          have := x.1.2
          rw [LinearMap.mem_ker] at this
          rw [dotProduct_comm]; exact this⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e2, ← ck]
    have := Fintype.ofFinite (LinearMap.ker L)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq]
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [fib]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, Fintype.card_fun, Fintype.card_fin, Nat.card_eq_fintype_card]

lemma card_trans (hn : 1 ≤ n) :
    Nat.card (Trans F n) * (Nat.card F - 1) =
      (Nat.card F ^ n - 1) * (Nat.card F ^ (n - 1) - 1) := by
  classical
  rw [← card_pairs F n hn, ← Nat.card_units, ← Nat.card_prod]
  have ex : ∀ A : Trans F n, ∃ p : Pairs F n, A.1.val = 1 + vecMulVec p.1.1 p.1.2 := by
    intro A
    obtain ⟨u, w, hu, hw, h, ha⟩ := (isTrans_iff A.1).mp A.2
    exact ⟨⟨(u, w), hu, hw, h⟩, ha⟩
  choose r hr using ex
  let φ : Trans F n × Fˣ → Pairs F n := fun x =>
    ⟨((x.2 : F) • (r x.1).1.1, (x.2 : F)⁻¹ • (r x.1).1.2),
      smul_ne_zero x.2.ne_zero (r x.1).2.1,
      smul_ne_zero (inv_ne_zero x.2.ne_zero) (r x.1).2.2.1, by
        rw [smul_dotProduct, dotProduct_smul, (r x.1).2.2.2, smul_zero, smul_zero]⟩
  have same : ∀ (c : F) (hc : c ≠ 0) (u w : Fin n → F),
      vecMulVec (c • u) (c⁻¹ • w) = vecMulVec u w := by
    intro c hc u w
    ext i j
    simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
  refine (Nat.card_congr (Equiv.ofBijective φ ⟨?_, ?_⟩)).symm ▸ rfl
  · rintro ⟨A, c⟩ ⟨B, d⟩ h
    have h1 := congrArg (fun p : Pairs F n => p.1.1) h
    have h2 := congrArg (fun p : Pairs F n => p.1.2) h
    simp only [φ] at h1 h2
    have AB : A = B := by
      apply Subtype.ext; apply Subtype.ext
      rw [hr A, hr B, ← same c c.ne_zero, h1, h2, same d d.ne_zero]
    subst AB
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (r A).2.1
    have := congrFun h1 i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact Prod.ext rfl (Units.ext (mul_right_cancel₀ hi this))
  · rintro ⟨⟨u, w⟩, hu, hw, h⟩
    dsimp only at hu hw h
    let A : Trans F n := ⟨tv u w h, (isTrans_iff _).mpr ⟨u, w, hu, hw, h, rfl⟩⟩
    have eq : vecMulVec (r A).1.1 (r A).1.2 = vecMulVec u w :=
      add_left_cancel ((hr A).symm)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
    simp only [Pi.zero_apply] at hi hj
    set u' := (r A).1.1 with hu'
    set w' := (r A).1.2 with hw'
    have E : ∀ k l, u' k * w' l = u k * w l := fun k l => by
      have := congrFun (congrFun eq k) l
      simpa only [vecMulVec_apply] using this
    have nz : u' i * w' j ≠ 0 := by rw [E]; exact mul_ne_zero hi hj
    have ui : u' i ≠ 0 := left_ne_zero_of_mul nz
    have wj : w' j ≠ 0 := right_ne_zero_of_mul nz
    have c0 : w' j / w j ≠ 0 := div_ne_zero wj hj
    refine ⟨(A, Units.mk0 _ c0), Subtype.ext (Prod.ext ?_ ?_)⟩
    · funext k
      change w' j / w j * u' k = u k
      field_simp
      linear_combination E k j
    · funext l
      change (w' j / w j)⁻¹ * w' l = w l
      rw [inv_div]
      field_simp
      have h1 := E i j
      have h2 := E i l
      apply mul_left_cancel₀ ui
      linear_combination (w j) * h2 - (w l) * h1

end Count

lemma centraliser_iff {F : Type*} [Field F] (g : SL(2,F)) :
    g * E12 1 = E12 1 * g ↔ g.val 1 0 = 0 ∧ g.val 0 0 = g.val 1 1 := by
  have e : g * E12 1 = E12 1 * g ↔ g.val * !![1,1;0,1] = !![1,1;0,1] * g.val :=
    ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  rw [e]
  constructor
  · intro h
    have h1 := congrFun (congrFun h 0) 0
    have h2 := congrFun (congrFun h 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h1 h2
    refine ⟨h1, ?_⟩
    linear_combination h2
  · rintro ⟨h1, h2⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, add_comm]

lemma centraliser_form {F : Type*} [Field F] (g : SL(2,F)) :
    g * E12 1 = E12 1 * g ↔ ∃ b : F, g = E12 b ∨ g = -E12 b := by
  rw [centraliser_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hd := det2 g
    rw [h1, mul_zero, sub_zero, ← h2] at hd
    rcases mul_self_eq_one_iff.mp hd with e | e
    · refine ⟨g.val 0 1, Or.inl (Subtype.ext ?_)⟩
      change g.val = !![1, g.val 0 1; 0, 1]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h1, ← h2, e]
    · refine ⟨-g.val 0 1, Or.inr (Subtype.ext ?_)⟩
      change g.val = -!![1, -g.val 0 1; 0, 1]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h1, ← h2, e]
  · rintro ⟨b, rfl | rfl⟩
    · exact ⟨rfl, rfl⟩
    · refine ⟨?_, rfl⟩
      change -(0:F) = 0
      rw [neg_zero]

lemma card_centraliser (F : Type*) [Field F] [Finite F] :
    Nat.card (centralizer {(E12 (1:F))}) = Nat.card {a : F // a * a = 1} * Nat.card F := by
  rw [← Nat.card_prod]
  have mem : ∀ g : SL(2,F), g ∈ centralizer {(E12 (1:F))} ↔ g.val 1 0 = 0 ∧ g.val 0 0 = g.val 1 1 :=
    fun g => by
      rw [mem_centralizer_singleton_iff, ← centraliser_iff]
      exact Iff.rfl
  let f : {a : F // a * a = 1} × F → centralizer {(E12 (1:F))} := fun x =>
    ⟨⟨!![x.1.1, x.2; 0, x.1.1], by rw [det_fin_two_of, mul_zero, sub_zero]; exact x.1.2⟩,
      (mem _).mpr ⟨rfl, rfl⟩⟩
  refine (Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)).symm
  · intro x y h
    have h' := congrArg Subtype.val h
    exact Prod.ext (Subtype.ext (congrArg (fun g : SL(2,F) => g.val 0 0) h'))
      (congrArg (fun g : SL(2,F) => g.val 0 1) h')
  · rintro ⟨g, hg⟩
    obtain ⟨h1, h2⟩ := (mem g).mp hg
    have hd := det2 g
    rw [h1, mul_zero, sub_zero, ← h2] at hd
    refine ⟨(⟨g.val 0 0, hd⟩, g.val 0 1), Subtype.ext (Subtype.ext ?_)⟩
    change !![g.val 0 0, g.val 0 1; 0, g.val 0 0] = g.val
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h1, ← h2]

lemma card_sq_odd (F : Type*) [Field F] (h : (-1:F) ≠ 1) :
    Nat.card {a : F // a * a = 1} = 2 := by
  have e : {a : F | a * a = 1} = {1, -1} := by ext; exact mul_self_eq_one_iff
  change Nat.card ({a : F | a * a = 1} : Set F) = 2
  rw [e, Nat.card_coe_set_eq, Set.ncard_pair h.symm]

lemma card_sq_even (F : Type*) [Field F] (h : (-1:F) = 1) :
    Nat.card {a : F // a * a = 1} = 1 := by
  have : Unique {a : F // a * a = 1} :=
    { default := ⟨1, one_mul 1⟩
      uniq := fun a => Subtype.ext (by
        rcases mul_self_eq_one_iff.mp a.2 with e | e
        · exact e
        · rw [e, h]) }
  exact Nat.card_unique

lemma neg_one_parity (F : Type*) [Field F] [Finite F] :
    (-1:F) = 1 ↔ Even (Nat.card F) := by
  have := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card, Nat.even_iff, ← FiniteField.even_card_iff_char_two,
    ← neg_one_eq_one_iff]

lemma class_data (F : Type*) [Field F] [Finite F] :
    (conjugatesOf (E12 (1:F))).ncard * (Nat.card {a : F // a * a = 1}) =
      Nat.card F ^ 2 - 1 := by
  have e := (centralizer {(E12 (1:F))}).card_mul_index
  rw [card_centraliser, index_centralizer_eq_ncard, Arche.Lessons.Linear.SylowOfSL2.cardSL2] at e
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have id : (Nat.card F - 1) * (Nat.card F + 1) = Nat.card F ^ 2 - 1 := by
    rw [Nat.sub_mul, one_mul, mul_add, mul_one, pow_two]; omega
  rw [mul_assoc (Nat.card F), id] at e
  have e' : Nat.card F * (Nat.card {a : F // a * a = 1} * (conjugatesOf (E12 (1:F))).ncard) =
      Nat.card F * (Nat.card F ^ 2 - 1) := by
    rw [← e]; ring
  have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < Nat.card F) e'
  rw [mul_comm]; exact this

lemma card_trans_two (F : Type*) [Field F] [Finite F] :
    Nat.card (Trans F 2) = Nat.card F ^ 2 - 1 := by
  have h := card_trans F 2 (by norm_num)
  rw [show (2:ℕ) - 1 = 1 from rfl, pow_one] at h
  have hq : 1 < Nat.card F := Finite.one_lt_card
  exact Nat.eq_of_mul_eq_mul_right (by omega) h

lemma count_trans (F : Type*) [Field F] [Finite F] (n : ℕ) (hn : 1 ≤ n) :
    Nat.card (Trans F n) =
      (Nat.card F ^ n - 1) * (Nat.card F ^ (n - 1) - 1) / (Nat.card F - 1) := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  rw [← card_trans F n hn, Nat.mul_div_cancel _ (by omega)]

/-- x.grp.linear.transvections.03.solution -/
theorem tr03 :
    (∀ (F : Type*) [Field F] [Finite F] (n : ℕ), 1 ≤ n →
      Nat.card (Trans F n) =
        (Nat.card F ^ n - 1) * (Nat.card F ^ (n - 1) - 1) / (Nat.card F - 1)) ∧
    (∀ (F : Type*) [Field F] [Finite F],
      (Nat.card F = 4 → Nat.card (Trans F 2) = 15) ∧
      (Nat.card F = 5 → Nat.card (Trans F 2) = 24) ∧
      (Nat.card F = 3 → Nat.card (Trans F 3) = 104) ∧
      (Nat.card F = 2 → Nat.card (Trans F 4) = 105)) ∧
    (∀ (F : Type*) [Field F] (g : SL(2,F)),
      (g * E12 1 = E12 1 * g ↔ g.val 1 0 = 0 ∧ g.val 0 0 = g.val 1 1) ∧
      (g ∈ centralizer {(E12 (1:F))} ↔ ∃ b : F, g = E12 b ∨ g = -E12 b)) ∧
    (∀ (F : Type*) [Field F] [Finite F],
      (Odd (Nat.card F) → Nat.card (centralizer {(E12 (1:F))}) = 2 * Nat.card F ∧
        (conjugatesOf (E12 (1:F))).ncard = (Nat.card F ^ 2 - 1) / 2 ∧
        conjugatesOf (E12 (1:F)) ⊆ {A | IsTrans A} ∧
        2 * (conjugatesOf (E12 (1:F))).ncard = Nat.card (Trans F 2)) ∧
      (Even (Nat.card F) → Nat.card (centralizer {(E12 (1:F))}) = Nat.card F ∧
        (conjugatesOf (E12 (1:F))).ncard = Nat.card F ^ 2 - 1 ∧
        conjugatesOf (E12 (1:F)) = {A | IsTrans A}) ∧
      Nat.card (Trans F 2) = Nat.card F ^ 2 - 1) := by
  refine ⟨fun F _ _ n hn => count_trans F n hn, ?_, ?_, ?_⟩
  · intro F _ _
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      rw [count_trans F _ (by norm_num), h] <;> norm_num
  · intro F _ g
    refine ⟨centraliser_iff g, ?_⟩
    rw [mem_centralizer_singleton_iff, ← centraliser_form]
    exact Iff.rfl
  · intro F _ _
    have sub : conjugatesOf (E12 (1:F)) ⊆ {A | IsTrans A} := by
      intro A hA
      obtain ⟨c, hc⟩ := isConj_iff.mp hA
      have t := E12_trans (1:F) one_ne_zero
      rw [isTrans_two] at t
      change IsTrans A
      rw [isTrans_two, ← hc]
      refine ⟨fun h => t.1 (conj_eq_one_iff.mp h), ?_⟩
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
        ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_left]
      exact t.2
    have cd := class_data F
    have ct := card_trans_two F
    refine ⟨fun h => ?_, fun h => ?_, ct⟩
    · have ne : (-1:F) ≠ 1 := fun e => Nat.not_even_iff_odd.mpr h ((neg_one_parity F).mp e)
      rw [card_sq_odd F ne] at cd
      refine ⟨by rw [card_centraliser, card_sq_odd F ne], by omega, sub, by omega⟩
    · have e := (neg_one_parity F).mpr h
      rw [card_sq_even F e, mul_one] at cd
      refine ⟨by rw [card_centraliser, card_sq_even F e, one_mul], cd, ?_⟩
      refine Set.eq_of_subset_of_ncard_le sub ?_ (Set.toFinite _)
      rw [cd, ← Nat.card_coe_set_eq]
      exact ct.le

/-! ### Transvections 5 -/

lemma om (F : Type*) [Field F] : (E12 (1:F) * E21 (-1) * E12 1).val = !![0,1;-1,0] := by
  change !![(1:F),1;0,1] * !![1,0;-1,1] * !![1,1;0,1] = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- x.grp.linear.transvections.05.solution -/
theorem tr05 :
    (∀ (F : Type*) [Field F], (2:F) ≠ 0 →
      (E12 (1:F) * E21 (-1) * E12 1).val = !![0,1;-1,0] ∧
      (E12 (1:F) * E21 (-1) * E12 1).val ≠ !![0,1;1,0] ∧
      (!![0,1;1,0] : Matrix (Fin 2) (Fin 2) F).det = -1 ∧ (-1:F) ≠ 1 ∧
      (∀ g : SL(2,F), g.val ≠ !![0,1;1,0]) ∧
      (∀ L : List SL(2,F), (∀ t ∈ L, IsTrans t) → L.prod.val ≠ !![0,1;1,0]) ∧
      (∀ A : SL(2,F), (!![0,1;1,0] * A.val).det = -1)) ∧
    (∀ (F : Type*) [Field F] (a b c d : F), a * d - b * c = 1 →
      (a = 0 → -(b * c) = 1 ∧ c ≠ 0) ∧
      (!![0,1;-1,0] * !![a,b;c,d] = !![c,d;-a,-b] ∧ (!![c,d;-a,-b]).det = 1) ∧
      (a ≠ 0 → !![1,0;-c/a,1] * !![a,b;c,d] = !![a,b;0,a⁻¹] ∧
        !![a,b;0,a⁻¹] * !![1,-b/a;0,1] = !![a,0;0,a⁻¹])) ∧
    (∀ (F : Type*) [Field F] (a : F), a ≠ 0 →
      !![a,0;0,a⁻¹] = !![1,a-1;0,1] * !![1,0;1,1] * !![1,a⁻¹-1;0,1] * !![1,0;-a,1]) ∧
    (∀ (F : Type*) [Field F] (A : SL(2,F)),
      A ∈ Subgroup.closure {g : SL(2,F) | ∃ c : F, g = E12 c ∨ g = E21 c}) ∧
    (∀ (F : Type*) [Field F], (2:F) = 0 →
      (E12 (1:F) * E21 (-1) * E12 1).val = !![0,1;1,0]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro F _ h2
    have ne : (-1:F) ≠ 1 := fun e => h2 (by linear_combination -e)
    have ds : (!![0,1;1,0] : Matrix (Fin 2) (Fin 2) F).det = -1 := by
      rw [det_fin_two_of]; ring
    have no : ∀ g : SL(2,F), g.val ≠ !![0,1;1,0] := by
      intro g h
      apply ne
      have := g.2
      rw [h, ds] at this
      exact this
    refine ⟨om F, ?_, ds, ne, no, fun L _ => no _, fun A => ?_⟩
    · rw [om F]
      intro h
      exact ne (congrFun (congrFun h 1) 0)
    · rw [det_mul, ds, A.2, mul_one]
  · intro F _ a b c d h
    refine ⟨fun ha => ?_, ⟨?_, ?_⟩, fun ha => ⟨?_, ?_⟩⟩
    · rw [ha, zero_mul, zero_sub] at h
      refine ⟨h, fun hc => ?_⟩
      rw [hc, mul_zero, neg_zero] at h
      exact zero_ne_one h
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · rw [det_fin_two_of]; linear_combination h
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
      · ring
      · linear_combination h
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
      ring
  · intro F _ a ha
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    all_goals (field_simp; try ring_nf)
    all_goals simp [ha]
  · intro F _ A
    have : Subgroup.closure {g : SL(2,F) | ∃ c : F, g = E12 c ∨ g = E21 c} = ⊤ := by
      apply Shared.generate
      intro i j hij c
      apply Subgroup.subset_closure
      refine ⟨c, ?_⟩
      fin_cases i <;> fin_cases j <;> simp at hij
      · left
        apply Subtype.ext
        change Matrix.transvection (0 : Fin 2) 1 c = !![1,c;0,1]
        ext k l
        fin_cases k <;> fin_cases l <;> simp [Matrix.transvection, Matrix.single]
      · right
        apply Subtype.ext
        change Matrix.transvection (1 : Fin 2) 0 c = !![1,0;c,1]
        ext k l
        fin_cases k <;> fin_cases l <;> simp [Matrix.transvection, Matrix.single]
    rw [this]; exact mem_top _
  · intro F _ h2
    rw [om F]
    have : (-1:F) = 1 := by linear_combination -h2
    rw [this]

/-! ### Transvections 8 -/

/-- x.grp.linear.transvections.08.solution -/
theorem tr08 (F : Type*) [Field F] (n : ℕ) (hn : 2 ≤ n) :
    Subgroup.closure {g : SL(n,F) | ∃ (i j : Fin n) (h : i ≠ j) (a : F),
      (i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧ g = transvection h a} = ⊤ ∧
    Subgroup.closure ({A : SL(n,F) | (∀ i j : Fin n, j < i → A.val i j = 0) ∧ ∀ i, A.val i i = 1} ∪
      {A : SL(n,F) | (∀ i j : Fin n, i < j → A.val i j = 0) ∧ ∀ i, A.val i i = 1}) = ⊤ := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  constructor
  · apply Shared.generate
    set H := Subgroup.closure {g : SL(n,F) | ∃ (i j : Fin n) (h : i ≠ j) (a : F),
      (i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧ g = transvection h a} with hH
    have key : ∀ d : ℕ, ∀ (i j : Fin n) (h : i ≠ j) (a : F), Nat.dist i.val j.val = d →
        transvection h a ∈ H := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro i j h a hd
        by_cases adj : i.val + 1 = j.val ∨ j.val + 1 = i.val
        · exact Subgroup.subset_closure ⟨i, j, h, a, adj, rfl⟩
        have ne : i.val ≠ j.val := fun e => h (Fin.ext e)
        obtain ⟨k, hik, hkj, d1, d2⟩ : ∃ k : Fin n, i ≠ k ∧ k ≠ j ∧
            Nat.dist i.val k.val < d ∧ (k.val + 1 = j.val ∨ j.val + 1 = k.val) := by
          rcases lt_or_gt_of_ne ne with l | l
          · refine ⟨⟨j.val - 1, by omega⟩, ?_, ?_, ?_, ?_⟩
            · intro e; have := congrArg Fin.val e; simp at this; omega
            · intro e; have := congrArg Fin.val e; simp at this; omega
            · simp only [Nat.dist] at hd ⊢; omega
            · left; simp; omega
          · refine ⟨⟨j.val + 1, by omega⟩, ?_, ?_, ?_, ?_⟩
            · intro e; have := congrArg Fin.val e; simp at this; omega
            · intro e; have := congrArg Fin.val e; simp at this
            · simp only [Nat.dist] at hd ⊢; omega
            · right; simp
        rw [← Shared.elementary_comm h hik hkj a, commutatorElement_def]
        have m1 := ih _ d1 i k hik a rfl
        have m2 : transvection hkj (1:F) ∈ H := Subgroup.subset_closure ⟨k, j, hkj, 1, d2, rfl⟩
        exact H.mul_mem (H.mul_mem (H.mul_mem m1 m2) (H.inv_mem m1)) (H.inv_mem m2)
    exact fun i j h a => key _ i j h a rfl
  · apply Shared.generate
    intro i j h a
    apply Subgroup.subset_closure
    have diag : ∀ k : Fin n, (transvection h a).val k k = 1 := by
      intro k
      change Matrix.transvection i j a k k = 1
      have : ¬ (i = k ∧ j = k) := fun e => h (e.1.trans e.2.symm)
      simp [Matrix.transvection, Matrix.single, this]
    have off : ∀ k l : Fin n, k ≠ l → ¬ (i = k ∧ j = l) → (transvection h a).val k l = 0 := by
      intro k l kl e
      change Matrix.transvection i j a k l = 0
      simp [Matrix.transvection, Matrix.single, Matrix.one_apply_ne kl, e]
    rcases lt_or_gt_of_ne h with l | l
    · left
      refine ⟨fun k m hkm => off k m (ne_of_gt hkm) ?_, diag⟩
      rintro ⟨rfl, rfl⟩
      exact lt_asymm l hkm
    · right
      refine ⟨fun k m hkm => off k m (ne_of_lt hkm) ?_, diag⟩
      rintro ⟨rfl, rfl⟩
      exact lt_asymm l hkm

/-! ### Transvections 9 -/

lemma closure_map {R : Type*} [CommRing R] (f : SL(2,ℤ) →* SL(2,R)) :
    Subgroup.closure {f (E12 1), f (E21 1)} = f.range := by
  rw [MonoidHom.range_eq_map, ← Arche.Lessons.CertFour.LinIwasawa.SL2Integers.sl2Integers.1,
    MonoidHom.map_closure, Set.image_pair]

lemma map_E {R : Type*} [CommRing R] (f : ℤ →+* R) :
    Matrix.SpecialLinearGroup.map f (E12 1) = E12 (1:R) ∧
    Matrix.SpecialLinearGroup.map f (E21 1) = E21 (1:R) := by
  constructor <;> apply Subtype.ext
  · change (!![1,1;0,1] : Matrix (Fin 2) (Fin 2) ℤ).map f = !![1,1;0,1]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · change (!![1,0;1,1] : Matrix (Fin 2) (Fin 2) ℤ).map f = !![1,0;1,1]
    ext i j; fin_cases i <;> fin_cases j <;> simp

lemma gen_zmod (p : ℕ) (hp : 2 ≤ p) :
    Subgroup.closure {(E12 (1 : ZMod p)), E21 1} = ⊤ := by
  have m := map_E (Int.castRingHom (ZMod p))
  rw [← m.1, ← m.2, closure_map, MonoidHom.range_eq_top]
  exact Arche.Lessons.CertFour.LinIwasawa.SL2Integers.sl2Integers.2 p hp

/-- x.grp.linear.transvections.09.solution -/
theorem tr09 :
    (∀ (p : ℕ) [Fact p.Prime], Subgroup.closure {(E12 (1 : ZMod p)), E21 1} = ⊤ ∧
      Nat.card SL(2, ZMod p) = p * (p - 1) * (p + 1)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Finite F] [CharP F p],
      Nat.card F = p ^ 2 →
      let H := Subgroup.closure {(E12 (1 : F)), E21 1}
      H = (Matrix.SpecialLinearGroup.map (ZMod.castHom (dvd_refl p) F) :
        SL(2, ZMod p) →* SL(2, F)).range ∧
      Nat.card H = p * (p - 1) * (p + 1) ∧ Nat.card SL(2,F) = p ^ 2 * (p ^ 2 - 1) * (p ^ 2 + 1) ∧
      H.index = p * (p ^ 2 + 1) ∧
      (p = 2 → Nat.card H = 6 ∧ Nat.card SL(2,F) = 60 ∧ H.index = 10) ∧
      (p = 3 → Nat.card H = 24 ∧ Nat.card SL(2,F) = 720 ∧ H.index = 30)) ∧
    (Subgroup.closure {(E12 (1:ℚ)), E21 1} =
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ) : SL(2,ℤ) →* SL(2,ℚ)).range ∧
      (∀ g : SL(2,ℚ), g ∈ Subgroup.closure {(E12 (1:ℚ)), E21 1} ↔ ∀ i j, ∃ m : ℤ, g.val i j = m) ∧
      (Subgroup.closure {(E12 (1:ℚ)), E21 1}).index = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    refine ⟨gen_zmod p hp.out.two_le, ?_⟩
    rw [Arche.Lessons.Linear.SylowOfSL2.cardSL2, Nat.card_zmod]
  · intro p hp F _ _ _ hF
    intro H
    set f : SL(2, ZMod p) →* SL(2, F) :=
      Matrix.SpecialLinearGroup.map (ZMod.castHom (dvd_refl p) F) with hf
    have inj : Function.Injective f := by
      intro a b h
      apply Subtype.ext
      ext i j
      have := congrArg (fun g : SL(2,F) => g.val i j) h
      exact (ZMod.castHom (dvd_refl p) F).injective this
    have e1 : f (E12 1) = E12 (1:F) ∧ f (E21 1) = E21 (1:F) := by
      constructor <;> apply Subtype.ext
      · change (!![1,1;0,1] : Matrix (Fin 2) (Fin 2) (ZMod p)).map (ZMod.castHom (dvd_refl p) F)
          = !![1,1;0,1]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      · change (!![1,0;1,1] : Matrix (Fin 2) (Fin 2) (ZMod p)).map (ZMod.castHom (dvd_refl p) F)
          = !![1,0;1,1]
        ext i j; fin_cases i <;> fin_cases j <;> simp
    have HR : H = f.range := by
      change Subgroup.closure _ = _
      rw [← e1.1, ← e1.2, MonoidHom.range_eq_map, ← gen_zmod p hp.out.two_le,
        MonoidHom.map_closure, Set.image_pair]
    have cH : Nat.card H = p * (p - 1) * (p + 1) := by
      rw [HR, ← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv,
        Arche.Lessons.Linear.SylowOfSL2.cardSL2, Nat.card_zmod]
    have cS : Nat.card SL(2,F) = p ^ 2 * (p ^ 2 - 1) * (p ^ 2 + 1) := by
      rw [Arche.Lessons.Linear.SylowOfSL2.cardSL2, hF]
    have idx : H.index = p * (p ^ 2 + 1) := by
      have h := H.index_mul_card
      rw [cH, cS] at h
      have h2 := hp.out.two_le
      have fac : p ^ 2 - 1 = (p - 1) * (p + 1) := by
        rw [Nat.sub_mul, one_mul, mul_add, mul_one, pow_two]; omega
      have pos : 0 < p * (p - 1) * (p + 1) :=
        Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
      apply Nat.eq_of_mul_eq_mul_right pos
      rw [h, fac]; ring
    refine ⟨HR, cH, cS, idx, ?_, ?_⟩
    · rintro rfl
      exact ⟨by rw [cH], by rw [cS]; rfl, by rw [idx]; rfl⟩
    · rintro rfl
      exact ⟨by rw [cH], by rw [cS]; rfl, by rw [idx]; rfl⟩
  · set f : SL(2,ℤ) →* SL(2,ℚ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ) with hf
    have m := map_E (Int.castRingHom ℚ)
    have HR : Subgroup.closure {(E12 (1:ℚ)), E21 1} = f.range := by
      rw [← m.1, ← m.2]; exact closure_map f
    have mem : ∀ g : SL(2,ℚ), g ∈ Subgroup.closure {(E12 (1:ℚ)), E21 1} ↔
        ∀ i j, ∃ m : ℤ, g.val i j = m := by
      intro g
      rw [HR]
      constructor
      · rintro ⟨a, rfl⟩ i j
        exact ⟨a.val i j, rfl⟩
      · intro h
        choose A hA using h
        have gA : g.val = (Matrix.of A).map (Int.castRingHom ℚ) := by
          ext i j; simpa using hA i j
        have dA : (Matrix.of A).det = 1 := by
          have := g.2
          rw [gA] at this
          have e : ((Matrix.of A).map (Int.castRingHom ℚ)).det = ((Matrix.of A).det : ℚ) :=
            ((Int.castRingHom ℚ).map_det (Matrix.of A)).symm
          rw [e] at this
          exact_mod_cast this
        exact ⟨⟨Matrix.of A, dA⟩, Subtype.ext gA.symm⟩
    refine ⟨HR, mem, ?_⟩
    set H := Subgroup.closure {(E12 (1:ℚ)), E21 1} with hH
    have inj : Function.Injective (fun k : ℕ =>
        (QuotientGroup.mk (E12 (1 / ((k:ℚ) + 1))) : SL(2,ℚ) ⧸ H)) := by
      intro k l h
      rw [QuotientGroup.eq] at h
      have inv : (E12 (1 / ((k:ℚ) + 1)))⁻¹ = E12 (-(1 / ((k:ℚ) + 1))) := by
        apply inv_eq_of_mul_eq_one_right
        rw [Arche.Lessons.CertFour.LinIwasawa.SL2Integers.E12_add, add_neg_cancel]
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j <;> rfl
      rw [inv, Arche.Lessons.CertFour.LinIwasawa.SL2Integers.E12_add] at h
      obtain ⟨z, hz⟩ := (mem _).mp h 0 1
      change -(1 / ((k:ℚ) + 1)) + 1 / ((l:ℚ) + 1) = z at hz
      have bk : 0 < 1 / ((k:ℚ) + 1) ∧ 1 / ((k:ℚ) + 1) ≤ 1 := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_one (by positivity)]; have := (Nat.cast_nonneg k : (0:ℚ) ≤ k); linarith
      have bl : 0 < 1 / ((l:ℚ) + 1) ∧ 1 / ((l:ℚ) + 1) ≤ 1 := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_one (by positivity)]; have := (Nat.cast_nonneg l : (0:ℚ) ≤ l); linarith
      have z1 : (-1:ℚ) < z := by linarith [bk.2, bl.1]
      have z2 : (z:ℚ) < 1 := by linarith [bk.1, bl.2]
      have z1' : -1 < z := by exact_mod_cast z1
      have z2' : z < 1 := by exact_mod_cast z2
      have z0 : z = 0 := by omega
      rw [z0, Int.cast_zero, neg_add_eq_zero, one_div, one_div, _root_.inv_inj, add_left_inj] at hz
      exact_mod_cast hz
    have : Infinite (SL(2,ℚ) ⧸ H) := Infinite.of_injective _ inj
    exact Nat.card_eq_zero_of_infinite

/-! ### Transvections 7 -/

open Arche.Lessons.CertFour.LinIwasawa.Line (squares)

lemma conj_iff_square {F : Type*} [Field F] :
    IsConj (E12 (1:F)) (E12 (-1)) ↔ IsSquare (-1 : F) := by
  have e1 : E12 (1:F) = T 1 := rfl
  have e2 : E12 (-1:F) = T (-1) := Subtype.ext (by
    change !![(1:F),-1;0,1] = !![1,((-1 : Fˣ) : F);0,1]
    rw [Units.val_neg, Units.val_one])
  rw [e1, e2, criterion, div_one]
  constructor
  · rintro ⟨y, hy⟩
    have := congrArg Units.val hy
    simp at this
    exact ⟨y.val, by rw [← this, pow_two]⟩
  · rintro ⟨x, hx⟩
    have x0 : x ≠ 0 := by
      rintro rfl
      rw [mul_zero, neg_eq_zero] at hx
      exact one_ne_zero hx
    refine ⟨Units.mk0 x x0, Units.ext ?_⟩
    simp [hx, pow_two]

/-- x.grp.linear.transvections.07.solution -/
theorem tr07 :
    (∀ (F : Type*) [Field F] [Finite F], Nat.card F = 7 →
      Nat.card (Classes F) = 2 ∧ ¬ IsConj (E12 (1:F)) (E12 (-1))) ∧
    (∀ (F : Type*) [Field F] [Finite F], Nat.card F = 8 →
      Nat.card (Classes F) = 1 ∧ IsConj (E12 (1:F)) (E12 (-1))) ∧
    (∀ (F : Type*) [Field F] [Finite F], Nat.card F = 13 →
      Nat.card (Classes F) = 2 ∧ IsConj (E12 (1:F)) (E12 (-1))) ∧
    (Nat.card (Classes ℝ) = 2 ∧ ¬ IsConj (E12 (1:ℝ)) (E12 (-1))) ∧
    (Nat.card (Classes ℂ) = 1 ∧ IsConj (E12 (1:ℂ)) (E12 (-1))) ∧
    (Infinite (Classes ℚ) ∧ ¬ IsConj (E12 (1:ℚ)) (E12 (-1))) := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro F _ _ h
    have := Fintype.ofFinite F
    have h' : Fintype.card F = 7 := by rwa [← Nat.card_eq_fintype_card]
    refine ⟨(((conjugacy F).2.2.2.2).2 (by rw [h]; decide)).1, ?_⟩
    rw [conj_iff_square, FiniteField.isSquare_neg_one_iff, h']
    decide
  · intro F _ _ h
    refine ⟨((conjugacy F).2.2.2.2).1 (by rw [h]; decide), ?_⟩
    have e : (-1:F) = 1 := (neg_one_parity F).mpr (by rw [h]; decide)
    rw [e]
  · intro F _ _ h
    have := Fintype.ofFinite F
    have h' : Fintype.card F = 13 := by rwa [← Nat.card_eq_fintype_card]
    refine ⟨(((conjugacy F).2.2.2.2).2 (by rw [h]; decide)).1, ?_⟩
    rw [conj_iff_square, FiniteField.isSquare_neg_one_iff, h']
    decide
  · obtain ⟨e, -⟩ := classify ℝ
    rw [Nat.card_congr e, ← Subgroup.index_eq_card, Subgroup.index_eq_two_iff]
    have mem : ∀ u : ℝˣ, u ∈ squares ℝ ↔ 0 < (u:ℝ) := by
      intro u
      constructor
      · rintro ⟨y, rfl⟩
        change 0 < ((y^2 : ℝˣ) : ℝ)
        rw [Units.val_pow_eq_pow_val]
        exact pow_two_pos_of_ne_zero y.ne_zero
      · intro h
        refine ⟨Units.mk0 (Real.sqrt u) (Real.sqrt_ne_zero'.mpr h), Units.ext ?_⟩
        change Real.sqrt u ^ 2 = u
        exact Real.sq_sqrt h.le
    refine ⟨-1, fun b => ?_⟩
    rw [mem, mem, Units.val_mul, Units.val_neg, Units.val_one]
    rcases lt_or_gt_of_ne b.ne_zero with h | h
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨h, by linarith⟩
  · rw [conj_iff_square]
    rintro ⟨x, hx⟩
    nlinarith [mul_self_nonneg x]
  · obtain ⟨e, -⟩ := classify ℂ
    rw [Nat.card_congr e, ← Subgroup.index_eq_card, Subgroup.index_eq_one, eq_top_iff]
    intro u _
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (u:ℂ) two_pos
    have z0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero] at hz
      exact u.ne_zero hz.symm
    exact ⟨Units.mk0 z z0, Units.ext hz⟩
  · rw [conj_iff_square]
    exact ⟨Complex.I, by rw [Complex.I_mul_I]⟩
  · obtain ⟨e, -⟩ := classify ℚ
    have : Infinite (ℚˣ ⧸ squares ℚ) := by
      let f : Nat.Primes → ℚˣ ⧸ squares ℚ := fun l =>
        QuotientGroup.mk (Units.mk0 (l.1:ℚ) (Nat.cast_ne_zero.mpr l.2.ne_zero))
      have inj : Function.Injective f := by
        intro a b h
        obtain ⟨y, hy⟩ := QuotientGroup.eq.mp h
        have hy' := congrArg Units.val hy
        change (y.val)^2 = ((a.1:ℚ))⁻¹ * (b.1:ℚ) at hy'
        have a0 : (a.1:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.2.ne_zero
        have sq : IsSquare (((a.1 * b.1 : ℕ)) : ℚ) := by
          refine ⟨(a.1:ℚ) * y.val, ?_⟩
          have : (b.1:ℚ) = a.1 * y.val^2 := by rw [hy']; field_simp
          rw [Nat.cast_mul, this]; ring
        rw [Rat.isSquare_natCast_iff] at sq
        obtain ⟨r, hr⟩ := sq
        have ar : a.1 ∣ r := by
          rcases (Nat.Prime.dvd_mul a.2).mp (show a.1 ∣ r * r from ⟨b.1, hr.symm⟩) with h | h <;>
            exact h
        have ab : a.1 ∣ b.1 := by
          have : a.1 * a.1 ∣ a.1 * b.1 := hr ▸ mul_dvd_mul ar ar
          exact (Nat.mul_dvd_mul_iff_left a.2.pos).mp this
        exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq a.2 b.2).mp ab)
      have : Infinite Nat.Primes := Nat.Primes.infinite
      exact Infinite.of_injective f inj
    exact e.symm.infinite_iff.mp this
  · rw [conj_iff_square]
    rintro ⟨x, hx⟩
    nlinarith [mul_self_nonneg x]

/-! ### Transvections 6 -/

section Groups
variable {F : Type*} [Field F] {n : ℕ}

def phiU (w : Fin n → F) (W : Submodule F (Fin n → F)) (h : ∀ u ∈ W, w ⬝ᵥ u = 0) :
    Multiplicative W →* SL(n,F) where
  toFun u := tv u.toAdd.1 w (h _ u.toAdd.2)
  map_one' := Subtype.ext (by
    change 1 + vecMulVec (0 : Fin n → F) w = 1
    rw [zero_vecMulVec, add_zero])
  map_mul' a b := Subtype.ext (by
    change 1 + vecMulVec (a.toAdd.1 + b.toAdd.1) w =
      (1 + vecMulVec a.toAdd.1 w) * (1 + vecMulVec b.toAdd.1 w)
    rw [add_mul, one_mul, mul_add, mul_one, vmv_mul, h _ b.toAdd.2, zero_smul, add_zero,
      add_vecMulVec]
    abel)

def phiF (u : Fin n → F) (W : Submodule F (Fin n → F)) (h : ∀ w ∈ W, w ⬝ᵥ u = 0) :
    Multiplicative W →* SL(n,F) where
  toFun w := tv u w.toAdd.1 (h _ w.toAdd.2)
  map_one' := Subtype.ext (by
    change 1 + vecMulVec u (0 : Fin n → F) = 1
    rw [vecMulVec_zero, add_zero])
  map_mul' a b := Subtype.ext (by
    change 1 + vecMulVec u (a.toAdd.1 + b.toAdd.1) =
      (1 + vecMulVec u a.toAdd.1) * (1 + vecMulVec u b.toAdd.1)
    rw [add_mul, one_mul, mul_add, mul_one, vmv_mul, h _ a.toAdd.2, zero_smul, add_zero,
      vecMulVec_add]
    abel)

lemma phiU_inj (w : Fin n → F) (hw : w ≠ 0) (W : Submodule F (Fin n → F))
    (h : ∀ u ∈ W, w ⬝ᵥ u = 0) : Function.Injective (phiU w W h) := by
  rw [injective_iff_map_eq_one]
  intro u hu
  by_contra ne
  have u0 : u.toAdd.1 ≠ 0 := fun e => ne (Multiplicative.toAdd.injective (Subtype.ext e))
  have e : 1 + vecMulVec u.toAdd.1 w = 1 := congrArg Subtype.val hu
  exact vmv_ne u0 hw (add_eq_left.mp e)

lemma phiF_inj (u : Fin n → F) (hu : u ≠ 0) (W : Submodule F (Fin n → F))
    (h : ∀ w ∈ W, w ⬝ᵥ u = 0) : Function.Injective (phiF u W h) := by
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra ne
  have w0 : w.toAdd.1 ≠ 0 := fun e => ne (Multiplicative.toAdd.injective (Subtype.ext e))
  have e : 1 + vecMulVec u w.toAdd.1 = 1 := congrArg Subtype.val hw
  exact vmv_ne hu w0 (add_eq_left.mp e)

lemma range_iso {W : Submodule F (Fin n → F)} (φ : Multiplicative W →* SL(n,F))
    (inj : Function.Injective φ) (d : ℕ) (hd : Module.finrank F W = d) :
    Nonempty (φ.range ≃* Multiplicative (Fin d → F)) := by
  let e : W ≃ₗ[F] (Fin d → F) := LinearEquiv.ofFinrankEq _ _ (by rw [hd, Module.finrank_fin_fun])
  exact ⟨(MonoidHom.ofInjective inj).symm.trans (AddEquiv.toMultiplicative e.toAddEquiv)⟩

/-- The set of `1` and the transvections `x ↦ x + f(x) v` with `f`, `v` satisfying `P`. -/
def TSet (P : ((Fin n → F) →ₗ[F] F) → (Fin n → F) → Prop) : Set SL(n,F) :=
  {A | A = 1 ∨ ∃ (f : (Fin n → F) →ₗ[F] F) (v : Fin n → F),
    f ≠ 0 ∧ v ≠ 0 ∧ f v = 0 ∧ P f v ∧ ∀ x, A.val *ᵥ x = x + f x • v}

lemma act_tv {A : SL(n,F)} {f : (Fin n → F) →ₗ[F] F} {v : Fin n → F}
    (h : ∀ x, A.val *ᵥ x = x + f x • v) :
    A.val = 1 + vecMulVec v (fun i => f (Pi.single i 1)) :=
  val_of_action fun x => by rw [← form_eq]; exact h x

lemma hyperplane_form (H : Submodule F (Fin n → F)) (hH : Module.finrank F H + 1 = n) :
    ∃ f : (Fin n → F) →ₗ[F] F, f ≠ 0 ∧ LinearMap.ker f = H := by
  have q : Module.finrank F ((Fin n → F) ⧸ H) = 1 := by
    have := H.finrank_quotient_add_finrank
    rw [Module.finrank_fin_fun] at this; omega
  let e : ((Fin n → F) ⧸ H) ≃ₗ[F] F := LinearEquiv.ofFinrankEq _ _ (by rw [q, Module.finrank_self])
  have k : LinearMap.ker (e.toLinearMap.comp H.mkQ) = H := by
    rw [LinearEquiv.ker_comp, Submodule.ker_mkQ]
  refine ⟨_, fun h => ?_, k⟩
  rw [h, LinearMap.ker_zero] at k
  rw [← k, finrank_top, Module.finrank_fin_fun] at hH
  omega

lemma proportional {f f₀ : (Fin n → F) →ₗ[F] F} (h0 : f₀ ≠ 0)
    (k : LinearMap.ker f = LinearMap.ker f₀) : ∃ c : F, f = c • f₀ := by
  obtain ⟨v, hv⟩ : ∃ v, f₀ v ≠ 0 := by
    by_contra! h
    exact h0 (LinearMap.ext h)
  refine ⟨f v / f₀ v, LinearMap.ext fun x => ?_⟩
  have m : x - (f₀ x / f₀ v) • v ∈ LinearMap.ker f₀ := by
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv, sub_self]
  rw [← k, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at m
  rw [LinearMap.smul_apply, smul_eq_mul, m]
  ring

end Groups

/-- x.grp.linear.transvections.06.solution -/
theorem tr06 :
    (∀ (F : Type*) [Field F] (n : ℕ), 2 ≤ n →
      (∀ H : Submodule F (Fin n → F), Module.finrank F H + 1 = n →
        ∃ K : Subgroup SL(n,F), (K : Set SL(n,F)) = TSet (fun f _ => LinearMap.ker f = H) ∧
          Nonempty (K ≃* Multiplicative (Fin (n-1) → F))) ∧
      (∀ u : Fin n → F, u ≠ 0 →
        ∃ K : Subgroup SL(n,F),
          (K : Set SL(n,F)) = TSet (fun _ v => v ∈ Submodule.span F {u}) ∧
          Nonempty (K ≃* Multiplicative (Fin (n-1) → F))) ∧
      (∀ H : Submodule F (Fin n → F), Module.finrank F H + 1 = n → ∀ u ∈ H, u ≠ 0 →
        ∃ K : Subgroup SL(n,F),
          (K : Set SL(n,F)) =
            TSet (fun f v => LinearMap.ker f = H ∧ v ∈ Submodule.span F {u}) ∧
          Nonempty (K ≃* Multiplicative F))) ∧
    (∀ (F : Type*) [Field F] (H : Submodule F (Fin 2 → F)) (u : Fin 2 → F), u ≠ 0 →
      H = Submodule.span F {u} →
      TSet (fun f _ => LinearMap.ker f = H) =
        TSet (fun f v => LinearMap.ker f = H ∧ v ∈ Submodule.span F {u}) ∧
      TSet (fun _ v => v ∈ Submodule.span F {u}) =
        TSet (fun f v => LinearMap.ker f = H ∧ v ∈ Submodule.span F {u})) ∧
    (∀ (F : Type*) [Field F],
      TSet (fun f _ => LinearMap.ker f = Submodule.span F {![(1:F),0]}) = Set.range (E12 (R := F)) ∧
      Set.range (E12 (R := F)) =
        {A : SL(2,F) | A.val 1 0 = 0 ∧ A.val 0 0 = 1 ∧ A.val 1 1 = 1}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro F _ n hn
    have partA : ∀ H : Submodule F (Fin n → F), Module.finrank F H + 1 = n →
        ∃ (w : Fin n → F) (f₀ : (Fin n → F) →ₗ[F] F) (h : ∀ u ∈ H, w ⬝ᵥ u = 0),
          w ≠ 0 ∧ f₀ ≠ 0 ∧ LinearMap.ker f₀ = H ∧ (∀ x, f₀ x = w ⬝ᵥ x) ∧
          ((phiU w H h).range : Set SL(n,F)) = TSet (fun f _ => LinearMap.ker f = H) := by
      intro H hH
      obtain ⟨f₀, f0, k⟩ := hyperplane_form H hH
      set w : Fin n → F := fun i => f₀ (Pi.single i 1) with hw
      have fw : ∀ x, f₀ x = w ⬝ᵥ x := form_eq f₀
      have h : ∀ u ∈ H, w ⬝ᵥ u = 0 := by
        intro u hu
        rw [← fw, ← LinearMap.mem_ker, k]; exact hu
      have w0 : w ≠ 0 := by
        intro e
        exact f0 (LinearMap.ext fun x => by rw [fw, e, zero_dotProduct, LinearMap.zero_apply])
      refine ⟨w, f₀, h, w0, f0, k, fw, ?_⟩
      ext A
      constructor
      · rintro ⟨u, rfl⟩
        by_cases u0 : u.toAdd.1 = 0
        · left
          have : u = 1 := Multiplicative.toAdd.injective (Subtype.ext u0)
          rw [this, map_one]
        · right
          refine ⟨f₀, u.toAdd.1, f0, u0, ?_, k, fun x => ?_⟩
          · rw [fw]; exact h _ u.toAdd.2
          · rw [fw]; exact tv_mulVec _ _ _
      · rintro (rfl | ⟨f, v, fne, v0, fv, kf, act⟩)
        · exact one_mem _
        obtain ⟨c, rfl⟩ := proportional f0 (kf.trans k.symm)
        have c0 : c ≠ 0 := by
          rintro rfl
          exact fne (zero_smul _ _)
        have vH : c • v ∈ H := by
          apply H.smul_mem
          rw [← kf]; exact fv
        refine ⟨Multiplicative.ofAdd ⟨c • v, vH⟩, Subtype.ext ?_⟩
        change 1 + vecMulVec (c • v) w = A.val
        refine (val_of_action (A := A.val) (u := c • v) (w := w) fun x => ?_).symm
        rw [act, LinearMap.smul_apply, fw, smul_eq_mul, mul_comm, mul_smul]
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      obtain ⟨w, f₀, h, w0, -, -, -, e⟩ := partA H hH
      exact ⟨_, e, range_iso _ (phiU_inj w w0 H h) (n-1) (by omega)⟩
    · intro u u0
      set W : Submodule F (Fin n → F) := LinearMap.ker (dotF u) with hW
      have h : ∀ w ∈ W, w ⬝ᵥ u = 0 := by
        intro w hw
        rw [dotProduct_comm]; exact hw
      have dim : Module.finrank F W = n - 1 := by
        have := Module.Dual.finrank_ker_add_one_of_ne_zero (dotF_ne u0)
        rw [Module.finrank_fin_fun] at this
        rw [hW]; omega
      refine ⟨(phiF u W h).range, ?_, range_iso _ (phiF_inj u u0 W h) _ dim⟩
      ext A
      constructor
      · rintro ⟨w, rfl⟩
        by_cases w0 : w.toAdd.1 = 0
        · left
          have : w = 1 := Multiplicative.toAdd.injective (Subtype.ext w0)
          rw [this, map_one]
        · right
          refine ⟨dotF w.toAdd.1, u, dotF_ne w0, u0, h _ w.toAdd.2,
            Submodule.mem_span_singleton_self u, fun x => tv_mulVec _ _ _⟩
      · rintro (rfl | ⟨f, v, fne, v0, fv, span, act⟩)
        · exact one_mem _
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp span
        have c0 : c ≠ 0 := by
          rintro rfl
          exact v0 (zero_smul _ _)
        set w : Fin n → F := fun i => f (Pi.single i 1) with hw
        have fu : f u = 0 := by
          rw [map_smul] at fv
          exact (smul_eq_zero.mp fv).resolve_left c0
        have wW : c • w ∈ W := by
          rw [hW, LinearMap.mem_ker, dotF_apply, dotProduct_comm, smul_dotProduct,
            ← form_eq, fu, smul_zero]
        refine ⟨Multiplicative.ofAdd ⟨c • w, wW⟩, Subtype.ext ?_⟩
        change 1 + vecMulVec u (c • w) = A.val
        refine (val_of_action (A := A.val) (u := u) (w := c • w) fun x => ?_).symm
        rw [act, smul_dotProduct, ← form_eq, smul_smul, smul_eq_mul, mul_comm]
    · intro H hH u uH u0
      obtain ⟨w, f₀, h, w0, f0, k, fw, e⟩ := partA H hH
      let ψ : Multiplicative (Submodule.span F {u}) →* SL(n,F) :=
        phiU w (Submodule.span F {u}) (fun v hv => by
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
          rw [dotProduct_smul, h u uH, smul_zero])
      have inj : Function.Injective ψ := phiU_inj w w0 _ _
      refine ⟨ψ.range, ?_, ?_⟩
      · ext A
        constructor
        · rintro ⟨v, rfl⟩
          by_cases v0 : v.toAdd.1 = 0
          · left
            have : v = 1 := Multiplicative.toAdd.injective (Subtype.ext v0)
            rw [this, map_one]
          · right
            refine ⟨f₀, v.toAdd.1, f0, v0, ?_, ⟨k, v.toAdd.2⟩, fun x => ?_⟩
            · have := Submodule.mem_span_singleton.mp v.toAdd.2
              obtain ⟨c, hc⟩ := this
              rw [← hc, map_smul, fw, h u uH, smul_zero]
            · rw [fw]; exact tv_mulVec _ _ _
        · rintro (rfl | ⟨f, v, fne, v0, fv, ⟨kf, span⟩, act⟩)
          · exact one_mem _
          obtain ⟨c, rfl⟩ := proportional f0 (kf.trans k.symm)
          have vS : c • v ∈ Submodule.span F {u} := Submodule.smul_mem _ _ span
          refine ⟨Multiplicative.ofAdd ⟨c • v, vS⟩, Subtype.ext ?_⟩
          change 1 + vecMulVec (c • v) w = A.val
          refine (val_of_action (A := A.val) (u := c • v) (w := w) fun x => ?_).symm
          rw [act, LinearMap.smul_apply, fw, smul_eq_mul, mul_comm, mul_smul]
      · let ε : F ≃ₗ[F] Submodule.span F {u} := LinearEquiv.toSpanNonzeroSingleton F _ u u0
        exact ⟨(MonoidHom.ofInjective inj).symm.trans
          (AddEquiv.toMultiplicative ε.symm.toAddEquiv)⟩
  · intro F _ H u u0 hH
    have dimH : Module.finrank F H = 1 := by rw [hH, finrank_span_singleton u0]
    have ker_eq : ∀ (f : (Fin 2 → F) →ₗ[F] F) (v : Fin 2 → F), f ≠ 0 → v ≠ 0 → f v = 0 →
        (LinearMap.ker f = H ↔ v ∈ H) := by
      intro f v fne v0 fv
      have dk : Module.finrank F (LinearMap.ker f) = 1 := by
        have := Module.Dual.finrank_ker_add_one_of_ne_zero fne
        rw [Module.finrank_fin_fun] at this; omega
      have sp : Submodule.span F {v} = LinearMap.ker f :=
        Submodule.eq_of_le_of_finrank_eq
          ((Submodule.span_singleton_le_iff_mem _ _).mpr fv) (by rw [finrank_span_singleton v0, dk])
      constructor
      · intro k; rw [← k]; exact fv
      · intro vH
        rw [← sp]
        exact Submodule.eq_of_le_of_finrank_eq
          ((Submodule.span_singleton_le_iff_mem _ _).mpr vH)
          (by rw [finrank_span_singleton v0, dimH])
    constructor
    · ext A
      refine or_congr_right (exists_congr fun f => exists_congr fun v =>
        and_congr_right fun fne => and_congr_right fun v0 => and_congr_right fun fv =>
          and_congr_left fun _ => ?_)
      exact ⟨fun k => ⟨k, hH ▸ (ker_eq f v fne v0 fv).mp k⟩, fun k => k.1⟩
    · ext A
      refine or_congr_right (exists_congr fun f => exists_congr fun v =>
        and_congr_right fun fne => and_congr_right fun v0 => and_congr_right fun fv =>
          and_congr_left fun _ => ?_)
      exact ⟨fun s => ⟨(ker_eq f v fne v0 fv).mpr (hH ▸ s), s⟩, fun k => k.2⟩
  · intro F _
    have e1 : ![(1:F),0] ≠ 0 := fun h => one_ne_zero (congrFun h 0)
    constructor
    · ext A
      constructor
      · rintro (rfl | ⟨f, v, fne, v0, fv, kf, act⟩)
        · refine ⟨0, Subtype.ext ?_⟩
          change !![(1:F),0;0,1] = 1
          rw [one_fin_two]
        have k1 : f ![1,0] = 0 := by
          rw [← LinearMap.mem_ker, kf]; exact Submodule.mem_span_singleton_self _
        have vs : v ∈ Submodule.span F {![(1:F),0]} := by rw [← kf]; exact fv
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp vs
        refine ⟨c * f ![0,1], Subtype.ext ?_⟩
        change !![(1:F), c * f ![0,1];0,1] = A.val
        have h0 := act ![1,0]
        have h1 := act ![0,1]
        rw [k1, zero_smul, add_zero] at h0
        have a0 := congrFun h0 0
        have a1 := congrFun h0 1
        have b0 := congrFun h1 0
        have b1 := congrFun h1 1
        simp [mulVec, dotProduct, Fin.sum_univ_two] at a0 a1 b0 b1
        ext i j
        fin_cases i <;> fin_cases j <;> simp [a0, a1, b0, b1, mul_comm]
      · rintro ⟨c, rfl⟩
        by_cases c0 : c = 0
        · left
          apply Subtype.ext
          change !![(1:F),c;0,1] = 1
          rw [c0, one_fin_two]
        right
        have d0 : dotF ![(0:F),1] ≠ 0 := dotF_ne (fun h => one_ne_zero (congrFun h 1))
        refine ⟨dotF ![0,c], ![1,0], dotF_ne (fun h => c0 (by simpa using congrFun h 1)), e1,
          by simp [dotF_apply, dotProduct, Fin.sum_univ_two], ?_, fun x => ?_⟩
        · ext x
          rw [LinearMap.mem_ker, Submodule.mem_span_singleton, dotF_apply]
          simp [dotProduct, Fin.sum_univ_two, c0]
          constructor
          · intro h
            exact ⟨x 0, by ext i; fin_cases i <;> simp [h]⟩
          · rintro ⟨a, rfl⟩; simp
        · change !![(1:F),c;0,1] *ᵥ x = x + (![0,c] ⬝ᵥ x) • ![1,0]
          ext i
          fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
    · ext A
      constructor
      · rintro ⟨c, rfl⟩
        exact ⟨rfl, rfl, rfl⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨A.val 0 1, Subtype.ext ?_⟩
        change !![(1:F), A.val 0 1;0,1] = A.val
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h1, h2, h3]

/-! ### Simplicity 18 -/

/-- x.grp.linear.psl-simple.18.solution -/
theorem psl18 :
    (∀ (G : Type*) [Group G] (Z : Subgroup G) [Z.Normal], Z ≤ center G →
      commutator G = ⊤ → IsSimpleGroup (G ⧸ Z) →
      (∀ x y : G, ∀ z ∈ Z, ∀ z' ∈ Z, ⁅x * z, y * z'⁆ = ⁅x, y⁆) ∧
      (∀ N : Subgroup G, N.Normal → N ⊔ Z = ⊤ → N = ⊤) ∧
      (∀ N : Subgroup G, N.Normal → N ≤ Z ∨ N = ⊤) ∧
      Z = center G) ∧
    (∃ (Z : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))),
      Z ≤ center _ ∧ IsSimpleGroup ((Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ⧸ Z) ∧
      commutator (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ≠ ⊤ ∧
      ∃ N : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)),
        N.Normal ∧ ¬ N ≤ Z ∧ N ≠ ⊤) := by
  constructor
  · intro G _ Z _ hZ perf simp
    have com : ∀ x y : G, ∀ z ∈ Z, ∀ z' ∈ Z, ⁅x * z, y * z'⁆ = ⁅x, y⁆ := by
      intro x y z hz z' hz'
      have c := Subgroup.mem_center_iff.mp (hZ hz)
      have c' := Subgroup.mem_center_iff.mp (hZ hz')
      have h1 : ∀ a b : G, ∀ w : G, (∀ g, g * w = w * g) → ⁅a * w, b⁆ = ⁅a, b⁆ := by
        intro a b w hw
        simp only [commutatorElement_def, _root_.mul_inv_rev]
        rw [mul_assoc a w b, ← hw b]
        group
      have h2 : ∀ a b : G, ∀ w : G, (∀ g, g * w = w * g) → ⁅a, b * w⁆ = ⁅a, b⁆ := by
        intro a b w hw
        rw [← commutatorElement_inv, h1 b a w hw, commutatorElement_inv]
      rw [h1 x _ z c, h2 x y z' c']
    have step : ∀ N : Subgroup G, N.Normal → N ⊔ Z = ⊤ → N = ⊤ := by
      intro N hN h
      rw [eq_top_iff, ← perf, _root_.commutator_def, commutator_le]
      intro a _ b _
      have dec : ∀ g : G, ∃ x ∈ N, ∃ z ∈ Z, x * z = g := fun g =>
        mem_sup_of_normal_left.mp (by rw [h]; exact mem_top g)
      obtain ⟨x, hx, z, hz, rfl⟩ := dec a
      obtain ⟨y, hy, z', hz', rfl⟩ := dec b
      rw [com x y z hz z' hz', commutatorElement_def]
      exact N.mul_mem (N.mul_mem (N.mul_mem hx hy) (N.inv_mem hx)) (N.inv_mem hy)
    have claim : ∀ N : Subgroup G, N.Normal → N ≤ Z ∨ N = ⊤ := by
      intro N hN
      have := simp
      have nm : (N.map (QuotientGroup.mk' Z)).Normal :=
        hN.map _ (QuotientGroup.mk'_surjective Z)
      rcases nm.eq_bot_or_eq_top with h | h
      · left
        rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h
        exact h
      · right
        refine step N hN ?_
        have := congrArg (Subgroup.comap (QuotientGroup.mk' Z)) h
        rwa [comap_map_eq, QuotientGroup.ker_mk', comap_top] at this
    refine ⟨com, step, claim, le_antisymm hZ ?_⟩
    rcases claim (center G) inferInstance with h | h
    · exact h
    exfalso
    have comm : commutator G = ⊥ := by
      rw [_root_.commutator_def, eq_bot_iff, commutator_le]
      intro a _ b _
      rw [mem_bot, commutatorElement_eq_one_iff_mul_comm]
      exact Subgroup.mem_center_iff.mp (h ▸ mem_top b) a
    have triv : ∀ g : G, g = 1 := fun g => by
      have : g ∈ commutator G := by rw [perf]; exact mem_top g
      rwa [comm, mem_bot] at this
    have := simp
    obtain ⟨a, b, ab⟩ := (inferInstance : Nontrivial (G ⧸ Z))
    induction a using QuotientGroup.induction_on with
    | _ a =>
      induction b using QuotientGroup.induction_on with
      | _ b => exact ab (by rw [triv a, triv b])
  · let C := Multiplicative (ZMod 2)
    let Z : Subgroup (C × C) := (MonoidHom.snd C C).ker
    refine ⟨Z, fun x _ => Subgroup.mem_center_iff.mpr fun g => mul_comm _ _, ?_, ?_, ?_⟩
    · have e : (C × C) ⧸ Z ≃* C :=
        QuotientGroup.quotientKerEquivOfSurjective (MonoidHom.snd C C) (fun c => ⟨(1, c), rfl⟩)
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have : Nat.card ((C × C) ⧸ Z) = 2 := by
        rw [Nat.card_congr e.toEquiv]; exact Nat.card_zmod 2
      exact isSimpleGroup_of_prime_card this
    · rw [show commutator (C × C) = ⊥ by
        rw [_root_.commutator_def, eq_bot_iff, commutator_le]
        intro a _ b _
        rw [mem_bot, commutatorElement_eq_one_iff_mul_comm, mul_comm]]
      intro h
      have : (Multiplicative.ofAdd (1:ZMod 2), (1:C)) ∈ (⊥ : Subgroup (C × C)) := by
        rw [h]; exact mem_top _
      rw [mem_bot] at this
      exact absurd (congrArg Prod.fst this) (by decide)
    · refine ⟨(MonoidHom.fst C C).ker, inferInstance, fun h => ?_, fun h => ?_⟩
      · have m : ((1:C), Multiplicative.ofAdd (1:ZMod 2)) ∈ (MonoidHom.fst C C).ker := by
          rw [MonoidHom.mem_ker]; rfl
        have := h m
        exact absurd (MonoidHom.mem_ker.mp this) (by
          change Multiplicative.ofAdd (1:ZMod 2) ≠ 1; decide)
      · have : (Multiplicative.ofAdd (1:ZMod 2), (1:C)) ∈ (MonoidHom.fst C C).ker := by
          rw [h]; exact mem_top _
        exact absurd (MonoidHom.mem_ker.mp this) (by
          change Multiplicative.ofAdd (1:ZMod 2) ≠ 1; decide)

/-! ### Simplicity 3 -/

/-- x.grp.linear.psl-simple.03.solution -/
theorem psl03 :
    (∀ (F : Type*) [Field F] [Finite F] (n : ℕ), 2 ≤ n →
      ¬(n = 2 ∧ Nat.card F = 2) → ¬(n = 2 ∧ Nat.card F = 3) →
      (IsSimpleGroup SL(n,F) ↔ Nat.Coprime n (Nat.card F - 1)) ∧
      IsCyclic (center SL(n,F)) ∧ Nat.card (center SL(n,F)) = n.gcd (Nat.card F - 1) ∧
      ∀ N : Subgroup SL(n,F), N.Normal ↔ N ≤ center SL(n,F) ∨ N = ⊤) ∧
    (Nat.gcd 2 (2 - 1) = 1 ∧ ¬ IsSimpleGroup SL(2, ZMod 2)) ∧
    (Nat.gcd 2 (3 - 1) = 2 ∧ ¬ IsSimpleGroup SL(2, ZMod 3) ∧
      (center SL(2, ZMod 3) : Set SL(2, ZMod 3)) = {1, -1} ∧
      (center SL(2, ZMod 3)).Normal ∧ center SL(2, ZMod 3) ≠ ⊥ ∧
      center SL(2, ZMod 3) ≠ ⊤) := by
  refine ⟨?_, ⟨by decide, ?_⟩, ?_⟩
  · intro F _ _ n hn h2 h3
    have good : Shared.Good n F := fun e => ⟨fun h => h2 ⟨e, h⟩, fun h => h3 ⟨e, h⟩⟩
    have c := Arche.Lessons.Astra.LinearPslSimple1.Normal.classification hn good
    have cyc : IsCyclic (center SL(n,F)) ∧
        Nat.card (center SL(n,F)) = n.gcd (Nat.card F - 1) := by
      have : NeZero n := ⟨by omega⟩
      have e := Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity (n := Fin n) (R := F)
      have hm : max (Fintype.card (Fin n)) 1 = n := by rw [Fintype.card_fin]; omega
      refine ⟨isCyclic_of_surjective e.symm e.symm.surjective, ?_⟩
      rw [Nat.card_congr e.toEquiv, hm]
      change Nat.card (powMonoidHom n : Fˣ →* Fˣ).ker = _
      rw [IsCyclic.card_powMonoidHom_ker, Nat.card_units, Nat.gcd_comm]
    exact ⟨(c.2.2.2.2.2.2.2.2.2 inferInstance).2.2.2.1, cyc.1, cyc.2, c.1⟩
  · intro s
    let K : Subgroup SL(2, ZMod 2) :=
      { carrier := {g | g ^ 3 = 1}
        one_mem' := one_pow 3
        mul_mem' := by
          have k : ∀ a b : SL(2, ZMod 2), a ^ 3 = 1 → b ^ 3 = 1 → (a * b) ^ 3 = 1 := by decide
          intro a b ha hb
          exact k a b ha hb
        inv_mem' := fun {a} (ha : a ^ 3 = 1) => show a⁻¹ ^ 3 = 1 by rw [inv_pow, ha, inv_one] }
    have nK : K.Normal := ⟨fun a (ha : a ^ 3 = 1) g => show (g * a * g⁻¹) ^ 3 = 1 by
      rw [conj_pow, ha, mul_one, mul_inv_cancel]⟩
    rcases nK.eq_bot_or_eq_top with h | h
    · let a : SL(2, ZMod 2) := ⟨!![0,1;1,1], by rw [det_fin_two_of]; decide⟩
      have m : a ∈ K := show a ^ 3 = 1 by decide
      rw [h, mem_bot] at m
      exact absurd (congrArg (fun g : SL(2, ZMod 2) => g.val 0 0) m) (by
        change ¬ (0 : ZMod 2) = 1
        decide)
    · let b : SL(2, ZMod 2) := ⟨!![1,1;0,1], by rw [det_fin_two_of]; decide⟩
      have m : b ∈ K := by rw [h]; exact mem_top _
      exact absurd (show b ^ 3 = 1 from m) (by decide)
  · have cen : (center SL(2, ZMod 3) : Set SL(2, ZMod 3)) = {1, -1} := by
      ext g
      rw [SetLike.mem_coe, Subgroup.mem_center_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      revert g
      decide
    have nb : center SL(2, ZMod 3) ≠ ⊥ := by
      intro h
      have m : (-1 : SL(2, ZMod 3)) ∈ (center SL(2, ZMod 3) : Set _) := by
        rw [cen]; exact Or.inr rfl
      rw [h, SetLike.mem_coe, mem_bot] at m
      exact absurd m (by decide)
    have nt : center SL(2, ZMod 3) ≠ ⊤ := by
      intro h
      have m : (E12 (1 : ZMod 3)) ∈ (center SL(2, ZMod 3) : Set _) := by
        rw [h]; exact mem_top _
      rw [cen] at m
      rcases m with m | m
      · exact absurd m (by decide)
      · exact absurd (show E12 (1 : ZMod 3) = -1 from m) (by decide)
    refine ⟨by decide, fun s => ?_, cen, inferInstance, nb, nt⟩
    rcases (inferInstance : (center SL(2, ZMod 3)).Normal).eq_bot_or_eq_top with h | h
    · exact nb h
    · exact nt h

/-! ### Simplicity 6 -/

lemma scal (F : Type*) [Field F] (n : ℕ) (hn : 2 ≤ n) (good : Shared.Good n F) (g : GL (Fin n) F)
  (hg : ∀ h : SL(n,F), ⁅g, toGL h⁆ ∈ center (GL (Fin n) F)) : g ∈ center (GL (Fin n) F) := by
  let φ : SL(n,F) →* GL (Fin n) F :=
    { toFun := fun h => ⁅g, toGL h⁆
      map_one' := by rw [map_one, commutatorElement_one_right]
      map_mul' := by
        intro a b
        have cb := Subgroup.mem_center_iff.mp (hg b) (toGL a)
        have e : ⁅g, toGL (a * b)⁆ = ⁅g, toGL a⁆ * (toGL a * ⁅g, toGL b⁆ * (toGL a)⁻¹) := by
          rw [map_mul]
          simp only [commutatorElement_def]
          group
        rw [e, cb, mul_inv_cancel_right] }
  have im : ∀ a b : SL(n,F), φ a * φ b = φ b * φ a := fun a b =>
    Subgroup.mem_center_iff.mp (hg b) (φ a)
  have triv : ∀ h : SL(n,F), φ h = 1 := by
    intro h
    have le : commutator SL(n,F) ≤ φ.ker := by
      rw [_root_.commutator_def, commutator_le]
      intro a _ b _
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, im]
    rw [Shared.perfect hn good] at le
    exact le (mem_top h)
  have cm : ∀ h : SL(n,F), toGL h * g = g * toGL h := fun h =>
    (commutatorElement_eq_one_iff_mul_comm.mp (triv h)).symm
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have com : ∀ (i j : Fin n), i ≠ j → Commute (Matrix.single i j (1:F)) g.val := by
    intro i j hij
    have e := congrArg Units.val (cm (transvection hij 1))
    change Matrix.transvection i j 1 * g.val = g.val * Matrix.transvection i j 1 at e
    rw [Matrix.transvection, add_mul, one_mul, mul_add, mul_one, add_right_inj] at e
    exact e
  obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_of_commute_single (M := g.val) com
  rw [Subgroup.mem_center_iff]
  intro k
  apply Units.ext
  change k.val * g.val = g.val * k.val
  rw [← hc]
  exact (Matrix.scalar_commute c (fun _ => Commute.all _ _) k.val).eq.symm

/-- x.grp.linear.psl-simple.06.solution -/
theorem psl06 :
    (∀ (F : Type*) [Field F] (n : ℕ), 2 ≤ n → Shared.Good n F →
      let S : Subgroup (GL (Fin n) F) := (toGL : SL(n,F) →* GL (Fin n) F).range
      ∀ N : Subgroup (GL (Fin n) F), N.Normal →
        (N.comap (toGL : SL(n,F) →* GL (Fin n) F)).Normal ∧
        (N.comap (toGL : SL(n,F) →* GL (Fin n) F) = ⊤ ∨
          N.comap (toGL : SL(n,F) →* GL (Fin n) F) ≤ center SL(n,F)) ∧
        (N.comap (toGL : SL(n,F) →* GL (Fin n) F) = ⊤ → S ≤ N) ∧
        (∀ g ∈ N, ∀ h ∈ S, ⁅g, h⁆ ∈ N ∧ GeneralLinearGroup.det ⁅g, h⁆ = 1) ∧
        (N.comap (toGL : SL(n,F) →* GL (Fin n) F) ≤ center SL(n,F) →
          (∀ g ∈ N, ∀ h : SL(n,F),
            ⁅g, toGL h⁆ ∈ (center SL(n,F)).map (toGL : SL(n,F) →* GL (Fin n) F)) ∧
          N ≤ center (GL (Fin n) F)) ∧
        (N ≤ center (GL (Fin n) F) ∨ S ≤ N)) ∧
    (∀ (F : Type*) [Field F] (n : ℕ), 2 ≤ n → Shared.Good n F → ∀ g : GL (Fin n) F,
      (∀ h : SL(n,F), ⁅g, toGL h⁆ ∈ center (GL (Fin n) F)) → g ∈ center (GL (Fin n) F)) ∧
    (∀ (F : Type*) [Field F] (n : ℕ), 1 ≤ n → (∃ d : F, d ≠ 0 ∧ d ≠ 1) →
      ¬ (⊤ : Subgroup (GL (Fin n) F)) ≤ (toGL : SL(n,F) →* GL (Fin n) F).range) ∧
    (∀ (F : Type*) [Field F] (n : ℕ) (a : Fˣ), a ^ n ≠ 1 →
      GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin n) a) = a ^ n ∧
      ¬ (GeneralLinearGroup.scalar (Fin n) : Fˣ →* GL (Fin n) F).range ≤
        (toGL : SL(n,F) →* GL (Fin n) F).range) ∧
    (let g : GL (Fin 2) (ZMod 5) :=
        GeneralLinearGroup.mkOfDetNeZero !![1,0;0,-1] (by rw [det_fin_two_of]; decide)
      let h : GL (Fin 2) (ZMod 5) :=
        GeneralLinearGroup.mkOfDetNeZero !![0,1;-1,0] (by rw [det_fin_two_of]; decide)
      (⁅g, h⁆).val = -1 ∧ ⁅g, h⁆ ≠ 1) := by
  refine ⟨?_, fun F _ n hn good g => scal F n hn good g, ?_, ?_, ?_⟩
  · intro F _ n hn good S N hN
    have c := Arche.Lessons.Astra.LinearPslSimple1.Normal.classification hn good
    have dich : N ≤ center (GL (Fin n) F) ∨ S ≤ N := (c.2.1 N).mp hN
    have nc : (N.comap (toGL : SL(n,F) →* GL (Fin n) F)).Normal := hN.comap _
    have com : ∀ g ∈ N, ∀ h ∈ S, ⁅g, h⁆ ∈ N ∧ GeneralLinearGroup.det ⁅g, h⁆ = 1 := by
      intro g hg h _
      refine ⟨?_, ?_⟩
      · rw [commutatorElement_def, mul_assoc, mul_assoc]
        refine N.mul_mem hg ?_
        rw [← mul_assoc]
        exact hN.conj_mem _ (N.inv_mem hg) h
      · rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
    refine ⟨nc, ((c.1 _).mp nc).symm, ?_, com, ?_, dich⟩
    · rintro h _ ⟨x, rfl⟩
      have : x ∈ N.comap (toGL : SL(n,F) →* GL (Fin n) F) := by rw [h]; exact mem_top x
      exact this
    · intro low
      have A : ∀ g ∈ N, ∀ h : SL(n,F),
          ⁅g, toGL h⁆ ∈ (center SL(n,F)).map (toGL : SL(n,F) →* GL (Fin n) F) := by
        intro g hg h
        have m := com g hg (toGL h) ⟨h, rfl⟩
        have d : (⁅g, toGL h⁆).val.det = 1 := congrArg Units.val m.2
        let x : SL(n,F) := ⟨(⁅g, toGL h⁆).val, d⟩
        have ex : toGL x = ⁅g, toGL h⁆ := Units.ext rfl
        refine ⟨x, low ?_, ex⟩
        change toGL x ∈ N
        rw [ex]; exact m.1
      refine ⟨A, fun g hg => scal F n hn good g (fun h => ?_)⟩
      obtain ⟨z, hz, e⟩ := A g hg h
      rw [← e, Subgroup.mem_center_iff]
      intro k
      obtain ⟨r, hr, hs⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hz
      apply Units.ext
      change k.val * z.val = z.val * k.val
      rw [← hs]
      exact (Matrix.scalar_commute r (fun _ => Commute.all _ _) k.val).eq.symm
  · intro F _ n hn ⟨d, d0, d1⟩ le
    have h : (diagonal (Pi.mulSingle (⟨0, hn⟩ : Fin n) d)).det = d := by
      rw [det_diagonal]
      simp [Finset.prod_pi_mulSingle']
    obtain ⟨x, hx⟩ := le (mem_top
      (GeneralLinearGroup.mkOfDetNeZero (diagonal (Pi.mulSingle (⟨0, hn⟩ : Fin n) d))
        (by rw [h]; exact d0)))
    have e' := congrArg (fun g : GL (Fin n) F => g.val.det) hx
    exact d1 ((h.symm.trans e'.symm).trans x.2)
  · intro F _ n a ha
    have d : GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin n) a) = a ^ n := by
      apply Units.ext
      change (Matrix.scalar (Fin n) (a:F)).det = ((a ^ n : Fˣ) : F)
      rw [Units.val_pow_eq_pow_val, Matrix.scalar_apply, det_diagonal, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    refine ⟨d, fun le => ha ?_⟩
    obtain ⟨x, hx⟩ := le ⟨a, rfl⟩
    rw [← d, ← hx]
    exact Units.ext x.2
  · intro g h
    have e : (⁅g, h⁆).val = -1 := by
      have k : ⁅g, h⁆ * (h * g) = g * h := by
        rw [commutatorElement_def]; group
      have k' := congrArg Units.val k
      have gh : (g * h).val = -(h * g).val := by
        change !![1,0;0,-1] * !![0,1;-1,0] =
          -((!![0,1;-1,0] : Matrix (Fin 2) (Fin 2) (ZMod 5)) * !![1,0;0,-1])
        decide
      rw [Units.val_mul, gh, ← neg_one_mul] at k'
      exact (Units.isUnit (h * g)).mul_right_cancel k'
    refine ⟨e, fun c => ?_⟩
    rw [c] at e
    exact absurd (congrFun (congrFun e 0) 0) (by decide)

/-! ### Simplicity 13 -/

/-- The numbers `1 + 63a + 72b + 56c`. -/
def orders13 : Finset ℕ := (Finset.range 2 ×ˢ Finset.range 4 ×ˢ Finset.range 5).image
  fun t => 1 + 63 * t.1 + 72 * t.2.1 + 56 * t.2.2

/-- x.grp.linear.psl-simple.13.solution -/
theorem psl13 :
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G = 504 → ∀ v : Fin 9 → G, v 0 = 1 →
      (∀ i, (conjugatesOf (v i)).ncard = ![1,63,56,56,56,56,72,72,72] i) →
      (∀ i j, i ≠ j → ¬ IsConj (v i) (v j)) → IsSimpleGroup G) ∧
    (orders13.card = 40 ∧ orders13.filter (· ∣ 504) = {1, 504} ∧
      (orders13 \ {1, 504}).card = 38) ∧
    (∀ (F : Type*) [Field F] [Finite F], Nat.card F = 8 →
      Nat.card PSL(2,F) = 504 ∧ IsSimpleGroup PSL(2,F)) := by
  refine ⟨?_, by decide +kernel, ?_⟩
  · intro G _ _ hG v v0 size sep
    refine Arche.Lessons.Astra.LinearPslSimple1.Classes.simple v ![1,63,56,56,56,56,72,72,72]
      size sep ?_ (by omega) ?_ ⟨0, v0, rfl⟩
    · rw [hG]; decide
    · have : ∀ s : Finset (Fin 9),
          (∑ i ∈ s, ![1,63,56,56,56,56,72,72,72] i) ∣ 504 →
          (∑ i ∈ s, ![1,63,56,56,56,56,72,72,72] i) = 1 ∨
          (∑ i ∈ s, ![1,63,56,56,56,56,72,72,72] i) = 504 ∨
          (∀ i ∈ s, ![1,63,56,56,56,56,72,72,72] i ≠ 1) := by decide +kernel
      have t : ∑ i, ![1,63,56,56,56,56,72,72,72] i = 504 := by decide
      rw [t]; exact this
  · intro F _ _ h
    exact Arche.Lessons.Astra.LinearPslSimple1.Orders.tabulated (F := F) (n := 2) (m := 504)
      (by rw [h]; decide)

/-! ### Simplicity 19 -/

open scoped LinearAlgebra.Projectivization
open Equiv

lemma line_action {F : Type*} [Field F] (g : SL(2,F))
    (h : ∀ p : ℙ F (Fin 2 → F), g • p = p) : ∃ a : F, a * a = 1 ∧ g.val = !![a,0;0,a] := by
  have key : ∀ v : Fin 2 → F, v ≠ 0 → ∃ a : F, a • v = g.val *ᵥ v := by
    intro v hv
    have := h (Projectivization.mk F v hv)
    rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff'] at this
    exact this
  obtain ⟨a, ha⟩ := key ![1,0] (fun h => one_ne_zero (congrFun h 0))
  obtain ⟨b, hb⟩ := key ![0,1] (fun h => one_ne_zero (congrFun h 1))
  obtain ⟨c, hc⟩ := key ![1,1] (fun h => one_ne_zero (congrFun h 0))
  have a0 := congrFun ha 0
  have a1 := congrFun ha 1
  have b0 := congrFun hb 0
  have b1 := congrFun hb 1
  have c0 := congrFun hc 0
  have c1 := congrFun hc 1
  simp [mulVec, dotProduct, Fin.sum_univ_two] at a0 a1 b0 b1 c0 c1
  have ab : a = b := by
    have x : c = a := by rw [c0, ← a0, ← b0, add_zero]
    have y : c = b := by rw [c1, ← a1, ← b1, zero_add]
    rw [← x, ← y]
  have m : g.val = !![a,0;0,a] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [← a0, ← a1, ← b0, ab] <;> simp [ab, ← b1]
  refine ⟨a, ?_, m⟩
  have d := g.2
  rw [m, det_fin_two_of, mul_zero, sub_zero] at d
  exact d

lemma four_facts {F : Type*} [Field F] [Finite F] (h : Nat.card F = 4) :
    (∀ a : Fˣ, a ^ 3 = 1) ∧ (∀ a : F, a * a = 1 → a = 1) ∧ center SL(2,F) = ⊥ ∧
    Nat.card SL(2,F) = 60 := by
  have cube : ∀ a : Fˣ, a ^ 3 = 1 := by
    intro a
    have : Nat.card Fˣ = 3 := by rw [Nat.card_units, h]
    rw [← this]; exact pow_card_eq_one'
  have e : (-1:F) = 1 := (neg_one_parity F).mpr (by rw [h]; decide)
  have sq : ∀ a : F, a * a = 1 → a = 1 := by
    intro a ha
    rcases mul_self_eq_one_iff.mp ha with k | k
    · exact k
    · rw [k, e]
  refine ⟨cube, sq, ?_, ?_⟩
  · rw [eq_bot_iff]
    intro g hg
    obtain ⟨r, hr, hs⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hg
    rw [Fintype.card_fin, pow_two] at hr
    rw [mem_bot]
    apply Subtype.ext
    rw [← hs, sq r hr, map_one]
    rfl
  · rw [Arche.Lessons.Linear.SylowOfSL2.cardSL2, h]

lemma line_inj {F : Type*} [Field F] [Finite F] (h : Nat.card F = 4) :
    ∃ φ : SL(2,F) →* Perm (Fin 5), Function.Injective φ := by
  have np : Nat.card (ℙ F (Fin 2 → F)) = 5 := by
    rw [Projectivization.card_of_finrank_two F (Fin 2 → F) (Module.finrank_fin_fun F), h]
  have : Finite (ℙ F (Fin 2 → F)) := Nat.finite_of_card_ne_zero (by omega)
  let e : ℙ F (Fin 2 → F) ≃ Fin 5 := Finite.equivFinOfCardEq np
  refine ⟨e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom SL(2,F) (ℙ F (Fin 2 → F))), ?_⟩
  refine e.permCongrHom.injective.comp ?_
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨a, ha, m⟩ := line_action g (fun p => by
    have := congrFun (congrArg (fun s : Perm (ℙ F (Fin 2 → F)) => (s : _ → _)) hg) p
    exact this)
  apply Subtype.ext
  rw [m, (four_facts h).2.1 a ha]
  exact one_fin_two.symm

lemma sl4_a5 (F : Type*) [Field F] [Finite F] (h : Nat.card F = 4) :
    Nonempty (SL(2,F) ≃* alternatingGroup (Fin 5)) := by
  obtain ⟨φ, inj⟩ := line_inj h
  have cr : Nat.card φ.range = 60 := by
    rw [← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv, (four_facts h).2.2.2]
  have idx : φ.range.index = 2 := by
    have m := φ.range.index_mul_card
    rw [cr, Nat.card_perm, Nat.card_fin, show Nat.factorial 5 = 120 from rfl] at m
    omega
  have e := Equiv.Perm.eq_alternatingGroup_of_index_eq_two idx
  exact ⟨(MonoidHom.ofInjective inj).trans (MulEquiv.subgroupCongr e)⟩

/-- x.grp.linear.psl-simple.19.solution -/
theorem psl19 :
    (∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = 4) ∧
    (∀ H : Subgroup (Perm (Fin 5)), H.index = 2 → H = alternatingGroup (Fin 5)) ∧
    (∀ (F : Type*) [Field F] [Finite F], Nat.card F = 4 →
      (∀ a : Fˣ, a ^ 3 = 1) ∧ (∀ a : F, a * a = 1 → a = 1) ∧ center SL(2,F) = ⊥ ∧
      Nat.card (ℙ F (Fin 2 → F)) = 5 ∧
      (∀ g : SL(2,F), (∀ p : ℙ F (Fin 2 → F), g • p = p) ↔ g = 1) ∧
      Nat.card SL(2,F) = 60 ∧
      Nonempty (SL(2,F) ≃* alternatingGroup (Fin 5)) ∧
      Nonempty (PSL(2,F) ≃* SL(2,F)) ∧
      IsSimpleGroup SL(2,F) ∧ IsSimpleGroup (alternatingGroup (Fin 5))) := by
  refine ⟨?_, fun H h => Equiv.Perm.eq_alternatingGroup_of_index_eq_two h, ?_⟩
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact ⟨GaloisField 2 2, inferInstance, inferInstance, GaloisField.card 2 2 two_ne_zero⟩
  · intro F _ _ h
    obtain ⟨c, sq, cen, card⟩ := four_facts h
    have eP : Nonempty (PSL(2,F) ≃* SL(2,F)) :=
      ⟨(QuotientGroup.quotientMulEquivOfEq cen).trans QuotientGroup.quotientBot⟩
    have good : Shared.Good 2 F := fun _ => by omega
    have simpP := Shared.simple (F := F) (n := 2) le_rfl good
    obtain ⟨e⟩ := eP
    have simpS : IsSimpleGroup SL(2,F) := by
      have := simpP
      exact e.symm.isSimpleGroup
    refine ⟨c, sq, cen, ?_, ?_, card, sl4_a5 F h, ⟨e⟩, simpS, ?_⟩
    · rw [Projectivization.card_of_finrank_two F (Fin 2 → F) (Module.finrank_fin_fun F), h]
    · intro g
      constructor
      · intro hg
        obtain ⟨a, ha, m⟩ := line_action g hg
        apply Subtype.ext
        rw [m, sq a ha]
        exact one_fin_two.symm
      · rintro rfl p
        exact one_smul _ p
    · obtain ⟨f⟩ := sl4_a5 F h
      have := simpS
      exact f.symm.isSimpleGroup

/-! ### Exceptional isomorphisms 6 -/

lemma into_alternating {G : Type*} [Group G] [IsSimpleGroup G] {X : Type*} [Fintype X]
    [DecidableEq X] (φ : G →* Perm X) (inj : Function.Injective φ) (nc : ∃ a b : G, a * b ≠ b * a) :
    φ.range ≤ alternatingGroup X := by
  have : (Perm.sign.comp φ).ker.Normal := inferInstance
  rcases this.eq_bot_or_eq_top with h | h
  · exfalso
    obtain ⟨a, b, ab⟩ := nc
    apply ab
    have i : Function.Injective (Perm.sign.comp φ) := (MonoidHom.ker_eq_bot_iff _).mp h
    apply i
    rw [map_mul, map_mul, mul_comm]
  · rintro _ ⟨g, rfl⟩
    have : g ∈ (Perm.sign.comp φ).ker := by rw [h]; exact mem_top _
    exact Perm.mem_alternatingGroup.mpr this

lemma coset_inj {G : Type*} [Group G] [IsSimpleGroup G] (H : Subgroup G) (h : H ≠ ⊤) :
    Function.Injective (MulAction.toPermHom G (G ⧸ H)) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  have : (MulAction.toPermHom G (G ⧸ H)).ker.Normal := inferInstance
  rcases this.eq_bot_or_eq_top with k | k
  · exact k
  exfalso
  have le : (MulAction.toPermHom G (G ⧸ H)).ker ≤ H := by
    intro g hg
    have := congrFun (congrArg (fun s : Perm (G ⧸ H) => (s : _ → _)) (MonoidHom.mem_ker.mp hg))
      (QuotientGroup.mk 1)
    change (QuotientGroup.mk (g * 1) : G ⧸ H) = QuotientGroup.mk 1 at this
    have m := QuotientGroup.eq.mp this.symm
    simpa using m
  rw [k] at le
  exact h (top_le_iff.mp le)

lemma not_comm_of_card {G : Type*} [Group G] [IsSimpleGroup G]
    (h : ¬ (Nat.card G).Prime) (h1 : Nat.card G ≠ 0) : ∃ a b : G, a * b ≠ b * a := by
  by_contra! c
  have : Finite G := (Nat.card_ne_zero.mp h1).2
  let : CommGroup G := { (inferInstance : Group G) with mul_comm := c }
  exact h IsSimpleGroup.prime_card

/-- x.grp.linear.exceptional-isomorphisms.06.solution -/
theorem ex06 :
    (∀ (G : Type*) [Group G] [IsSimpleGroup G], Nat.card G = 360 → ∀ H : Subgroup G,
      Nat.card H = 60 →
      ¬ H.Normal ∧ Nat.card (G ⧸ H) = 6 ∧
      (MulAction.toPermHom G (G ⧸ H)).ker ≤ H ∧ (MulAction.toPermHom G (G ⧸ H)).ker = ⊥ ∧
      (∀ [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)],
        ((alternatingGroup (G ⧸ H)).subgroupOf (MulAction.toPermHom G (G ⧸ H)).range).index ∣ 2 ∧
        (MulAction.toPermHom G (G ⧸ H)).range = alternatingGroup (G ⧸ H)) ∧
      Nonempty (G ≃* alternatingGroup (Fin 6))) ∧
    (Nat.factorial 6 = 720 ∧ 720 = 2 * 360 ∧ 360 ∣ Nat.factorial 6) ∧
    (∀ (F : Type*) [Field F] [Finite F], Nat.card F = 9 →
      IsSimpleGroup PSL(2,F) ∧ Nat.card PSL(2,F) = 360 ∧
      (∃ H : Subgroup PSL(2,F), Nat.card H = 60) ∧
      Nonempty (PSL(2,F) ≃* alternatingGroup (Fin 6))) := by
  refine ⟨?_, ⟨rfl, rfl, by decide⟩, ?_⟩
  · intro G _ _ hG H hH
    have : Finite G := (Nat.card_ne_zero.mp (by omega)).2
    have idx : H.index = 6 := by
      have := H.index_mul_card
      rw [hH, hG] at this
      omega
    have c6 : Nat.card (G ⧸ H) = 6 := idx
    have ne : H ≠ ⊤ := by
      rintro rfl
      rw [card_top] at hH
      omega
    have nn : ¬ H.Normal := by
      intro n
      rcases n.eq_bot_or_eq_top with k | k
      · rw [k, card_bot] at hH
        omega
      · exact ne k
    have inj := coset_inj H ne
    have ker := (MonoidHom.ker_eq_bot_iff _).mpr inj
    have nc : ∃ a b : G, a * b ≠ b * a :=
      not_comm_of_card (by rw [hG]; norm_num) (by omega)
    have key : ∀ [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)],
        (MulAction.toPermHom G (G ⧸ H)).range ≤ alternatingGroup (G ⧸ H) ∧
        (MulAction.toPermHom G (G ⧸ H)).range = alternatingGroup (G ⧸ H) := by
      intro _ _
      have le := into_alternating _ inj nc
      have fx : Fintype.card (G ⧸ H) = 6 := by rw [← Nat.card_eq_fintype_card, c6]
      have : Nontrivial (G ⧸ H) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      have cA : Nat.card (alternatingGroup (G ⧸ H)) = 360 := by
        rw [nat_card_alternatingGroup, c6]; rfl
      refine ⟨le, eq_of_le_of_card_ge le ?_⟩
      rw [cA, ← hG]
      exact (Nat.card_congr (MonoidHom.ofInjective inj).toEquiv).le
    refine ⟨nn, c6, ker ▸ bot_le, ker, ?_, ?_⟩
    · intro _ _
      obtain ⟨le, eq⟩ := key
      refine ⟨?_, eq⟩
      have : (alternatingGroup (G ⧸ H)).subgroupOf (MulAction.toPermHom G (G ⧸ H)).range = ⊤ :=
        subgroupOf_eq_top.mpr le
      rw [this, index_top]
      exact one_dvd _
    · classical
      have := Fintype.ofFinite (G ⧸ H)
      let e : G ⧸ H ≃ Fin 6 := Finite.equivFinOfCardEq c6
      exact ⟨((MonoidHom.ofInjective inj).trans (MulEquiv.subgroupCongr key.2)).trans
        e.altCongrHom⟩
  · intro F _ _ h
    obtain ⟨H, ⟨i⟩, -, -, φ, -⟩ :=
      Arche.Lessons.Astra.LinearExceptionalIsomorphisms2.Icosa.certificate (F := F) h
    have t := Arche.Lessons.Astra.LinearPslSimple1.Orders.tabulated (F := F) (n := 2) (m := 360)
      (by rw [h]; decide)
    refine ⟨t.2, t.1, ⟨H, ?_⟩, ⟨φ⟩⟩
    rw [← Nat.card_congr i.toEquiv, nat_card_alternatingGroup, Nat.card_fin]
    rfl

/-! ### Simplicity 20 -/

/-- `G` acts faithfully on some set of `m` points. -/
def Acts (G : Type*) [Group G] (m : ℕ) : Prop := ∃ φ : G →* Perm (Fin m), Function.Injective φ

lemma divides {G : Type*} [Group G] [IsSimpleGroup G] (nc : ∃ a b : G, a * b ≠ b * a) (m : ℕ)
    (h : Acts G m) : Nat.card G ∣ m.factorial / 2 ∧ 2 ≤ m := by
  obtain ⟨φ, inj⟩ := h
  have le := into_alternating φ inj nc
  have m2 : 2 ≤ m := by
    by_contra c
    have : Subsingleton (Fin m) := Fin.subsingleton_iff_le_one.mpr (by omega)
    obtain ⟨a, b, ab⟩ := nc
    exact ab (inj (Subsingleton.elim _ _))
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr m2
  refine ⟨?_, m2⟩
  have d := card_dvd_of_le le
  rw [nat_card_alternatingGroup, Nat.card_fin,
    ← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv] at d
  exact d

lemma acts_of_index {G : Type*} [Group G] [IsSimpleGroup G] (H : Subgroup G) (m : ℕ)
    (h : H.index = m) (hm : 1 < m) : Acts G m := by
  have ne : H ≠ ⊤ := by
    rintro rfl
    rw [index_top] at h
    omega
  have : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero (show H.index ≠ 0 by omega)
  let e : G ⧸ H ≃ Fin m := Finite.equivFinOfCardEq h
  exact ⟨e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G (G ⧸ H)),
    e.permCongrHom.injective.comp (coset_inj H ne)⟩

lemma small_index {G : Type*} [Group G] [Nontrivial G] (m : ℕ) (h : Acts G m) :
    ∃ H : Subgroup G, H ≠ ⊤ ∧ 1 < H.index ∧ H.index ≤ m := by
  obtain ⟨φ, inj⟩ := h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have : φ g ≠ 1 := fun e => hg (inj (by rw [e, map_one]))
  obtain ⟨x, hx⟩ : ∃ x, φ g x ≠ x := by
    by_contra! c
    exact this (Equiv.ext c)
  let : MulAction G (Fin m) := MulAction.compHom _ φ
  have ne : MulAction.stabilizer G x ≠ ⊤ := by
    intro e
    have : g ∈ MulAction.stabilizer G x := by rw [e]; exact mem_top _
    exact hx this
  have orb : (MulAction.stabilizer G x).index = (MulAction.orbit G x).ncard :=
    MulAction.index_stabilizer G x
  have le : (MulAction.orbit G x).ncard ≤ m := by
    refine (Set.ncard_le_ncard (Set.subset_univ _)).trans ?_
    rw [Set.ncard_univ, Nat.card_fin]
  have pos : (MulAction.orbit G x).ncard ≠ 0 := by
    rw [Ne, Set.ncard_eq_zero]
    exact (MulAction.nonempty_orbit x).ne_empty
  have n1 : (MulAction.stabilizer G x).index ≠ 1 := fun e => ne (index_eq_one.mp e)
  exact ⟨_, ne, by omega, by omega⟩

/-- The least degree allowed by divisibility. -/
lemma bound (N b : ℕ) (hb : 2 ≤ b) (h : N ∣ b.factorial / 2)
    (low : ∀ m < b, 2 ≤ m → ¬ N ∣ m.factorial / 2) :
    IsLeast {m | 2 ≤ m ∧ N ∣ m.factorial / 2} b :=
  ⟨⟨hb, h⟩, fun m hm => by
    by_contra c
    exact low m (by omega) hm.1 hm.2⟩

lemma least_acts {G : Type*} [Group G] [IsSimpleGroup G] (nc : ∃ a b : G, a * b ≠ b * a)
    (b : ℕ) (hb : IsLeast {m | 2 ≤ m ∧ Nat.card G ∣ m.factorial / 2} b) (h : Acts G b) :
    IsLeast {m | Acts G m} b :=
  ⟨h, fun m hm => by
    have := divides nc m hm
    exact hb.2 ⟨this.2, this.1⟩⟩

open Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Polyhedral in
lemma two_generated {H : Type*} [Group H] (n k : ℕ) (x y : H) (model : Model n k x y)
    (sep : ∀ k : H, k ≠ 1 → ∃ g : H,
      g * k * g⁻¹ = x ∨ g * k * g⁻¹ = y ∨ g * k * g⁻¹ = x * y ∨ g * k * g⁻¹ = (x * y) ^ 2 ∨
      g * k ^ 2 * g⁻¹ = x * y ∨ g * k ^ 2 * g⁻¹ = (x * y) ^ 2 ∨ g * k⁻¹ * g⁻¹ = y)
    (hn : 3 ≤ n) {G : Type*} [Group G] (a b : G) (ha : orderOf a = 2) (hb : orderOf b = 3)
    (hab : orderOf (a * b) = n) : Nat.card (Subgroup.closure {a, b}) = k := by
  obtain ⟨cardP, e, ea, eb⟩ := model
  have a2 : a ^ 2 = 1 := by rw [← ha, pow_orderOf_eq_one]
  have b3 : b ^ 3 = 1 := by rw [← hb, pow_orderOf_eq_one]
  have abn : (a * b) ^ n = 1 := by rw [← hab, pow_orderOf_eq_one]
  let f : H →* G :=
    (Arche.Lessons.Next.N2Obey.ThreeOrders.toGroup a b a2 b3 abn).comp e.symm.toMonoidHom
  have fx : f x = a := by
    change Arche.Lessons.Next.N2Obey.ThreeOrders.toGroup a b a2 b3 abn (e.symm x) = a
    rw [← ea, e.symm_apply_apply]; exact Arche.Lessons.Next.N2Obey.ThreeOrders.toGroup_a _ _ _ _ _
  have fy : f y = b := by
    change Arche.Lessons.Next.N2Obey.ThreeOrders.toGroup a b a2 b3 abn (e.symm y) = b
    rw [← eb, e.symm_apply_apply]; exact Arche.Lessons.Next.N2Obey.ThreeOrders.toGroup_b _ _ _ _ _
  have inj : Function.Injective f := by
    refine (injective_iff_map_eq_one f).2 fun z hz => ?_
    by_contra h
    have na : a ≠ 1 := by rw [Ne, ← orderOf_eq_one_iff, ha]; omega
    have nb : b ≠ 1 := by rw [Ne, ← orderOf_eq_one_iff, hb]; omega
    have nab : a * b ≠ 1 := by rw [Ne, ← orderOf_eq_one_iff, hab]; omega
    have nab2 : (a * b) ^ 2 ≠ 1 := by
      intro h2
      have := orderOf_le_of_pow_eq_one two_pos h2
      omega
    have conj : ∀ g t : H, f t = 1 → f (g * t * g⁻¹) = 1 := fun g t ht => by
      rw [map_mul, map_mul, ht, mul_one, ← map_mul, mul_inv_cancel, map_one]
    have z2 : f (z ^ 2) = 1 := by rw [map_pow, hz, one_pow]
    have zi : f z⁻¹ = 1 := by rw [map_inv, hz, inv_one]
    have fxy : f (x * y) = a * b := by rw [map_mul, fx, fy]
    have fxy2 : f ((x * y) ^ 2) = (a * b) ^ 2 := by rw [map_pow, fxy]
    obtain ⟨g, c | c | c | c | c | c | c⟩ := sep z h
    · have := conj g z hz; rw [c, fx] at this; exact na this
    · have := conj g z hz; rw [c, fy] at this; exact nb this
    · have := conj g z hz; rw [c, fxy] at this; exact nab this
    · have := conj g z hz; rw [c, fxy2] at this; exact nab2 this
    · have := conj g _ z2; rw [c, fxy] at this; exact nab this
    · have := conj g _ z2; rw [c, fxy2] at this; exact nab2 this
    · have := conj g _ zi; rw [c, fy] at this; exact nb this
  have gen : Subgroup.closure {x, y} = ⊤ := by
    have P : Subgroup.closure {A n, B n} = ⊤ := by
      have r := PresentedGroup.closure_range_of
        (Arche.Lessons.Next.N2Obey.ThreeOrders.rels 2 3 n)
      refine top_unique (r ▸ (Subgroup.closure_le _).mpr ?_)
      rintro _ ⟨i, rfl⟩
      apply Subgroup.subset_closure
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    have := congrArg (Subgroup.map e.toMonoidHom) P
    rw [MonoidHom.map_closure, Set.image_pair, Subgroup.map_top_of_surjective _ e.surjective]
      at this
    rw [← ea, ← eb]; exact this
  have img : Subgroup.closure {a, b} = f.range := by
    rw [MonoidHom.range_eq_map, ← gen, MonoidHom.map_closure, Set.image_pair, fx, fy]
  rw [img, ← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv, ← Nat.card_congr e.toEquiv,
    cardP]

open Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Polyhedral in
lemma gen12 {G : Type*} [Group G] (a b : G) (ha : orderOf a = 2) (hb : orderOf b = 3)
    (hab : orderOf (a * b) = 3) : Nat.card (Subgroup.closure {a, b}) = 12 :=
  two_generated 3 12 x3 y3 certificate.2.1 (by decide +kernel) le_rfl a b ha hb hab

open Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Polyhedral in
lemma gen24 {G : Type*} [Group G] (a b : G) (ha : orderOf a = 2) (hb : orderOf b = 3)
    (hab : orderOf (a * b) = 4) : Nat.card (Subgroup.closure {a, b}) = 24 :=
  two_generated 4 24 x4 y4 certificate.2.2.1 (by decide +kernel) (by norm_num) a b ha hb hab

open Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Polyhedral in
lemma gen60 {G : Type*} [Group G] (a b : G) (ha : orderOf a = 2) (hb : orderOf b = 3)
    (hab : orderOf (a * b) = 5) : Nat.card (Subgroup.closure {a, b}) = 60 :=
  two_generated 5 60 x5 y5 certificate.2.2.2.1 (by decide +kernel) (by norm_num) a b ha hb hab

lemma one_iff {F : Type*} [Field F] (g : SL(2,F)) :
    (QuotientGroup.mk g : PSL(2,F)) = 1 ↔ g.val = 1 ∨ g.val = -1 := by
  rw [QuotientGroup.eq_one_iff, Matrix.SpecialLinearGroup.mem_center_iff]
  constructor
  · rintro ⟨r, hr, hs⟩
    rw [Fintype.card_fin, pow_two] at hr
    rcases mul_self_eq_one_iff.mp hr with rfl | rfl
    · left; rw [← hs, map_one]
    · right; rw [← hs, map_neg, map_one]
  · rintro (h | h)
    · exact ⟨1, one_pow _, by rw [map_one, h]⟩
    · exact ⟨-1, by rw [Fintype.card_fin]; ring, by rw [map_neg, map_one, h]⟩

lemma ord {F : Type*} [Field F] (p : ℕ) [Fact p.Prime] (g : SL(2,F))
    (h : (g.val ^ p = 1 ∨ g.val ^ p = -1) ∧ ¬ (g.val = 1 ∨ g.val = -1)) :
    orderOf (QuotientGroup.mk g : PSL(2,F)) = p := by
  refine orderOf_eq_prime ?_ ?_
  · rw [← QuotientGroup.mk_pow, one_iff, Matrix.SpecialLinearGroup.coe_pow]; exact h.1
  · rw [Ne, one_iff]; exact h.2

lemma ord4 {F : Type*} [Field F] (g : SL(2,F))
    (h : (g.val ^ 4 = 1 ∨ g.val ^ 4 = -1) ∧ ¬ (g.val ^ 2 = 1 ∨ g.val ^ 2 = -1)) :
    orderOf (QuotientGroup.mk g : PSL(2,F)) = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  change _ = 2 ^ (1 + 1)
  refine orderOf_eq_prime_pow ?_ ?_
  · rw [← QuotientGroup.mk_pow, one_iff, Matrix.SpecialLinearGroup.coe_pow]; exact h.2
  · rw [← QuotientGroup.mk_pow, one_iff, Matrix.SpecialLinearGroup.coe_pow]; exact h.1

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

lemma psl_nc {F : Type*} [Field F] [Finite F] (N : ℕ) (hN : Nat.card PSL(2,F) = N)
    [IsSimpleGroup PSL(2,F)] (h : ¬ N.Prime) (h0 : N ≠ 0) :
    ∃ a b : PSL(2,F), a * b ≠ b * a :=
  not_comm_of_card (by rw [hN]; exact h) (by rw [hN]; exact h0)

lemma conclude {G : Type*} [Group G] [IsSimpleGroup G] (nc : ∃ a b : G, a * b ≠ b * a)
    (N k m : ℕ) (hG : Nat.card G = N) (a b : G) (hk : Nat.card (Subgroup.closure {a, b}) = k)
    (hm : m * k = N) (k0 : 0 < k) (hb : IsLeast {j | 2 ≤ j ∧ N ∣ j.factorial / 2} m) :
    Nat.card (Subgroup.closure {a, b}) = k ∧ (Subgroup.closure {a, b}).index = m ∧
      IsLeast {j | Acts G j} m := by
  have idx : (Subgroup.closure {a, b}).index = m := by
    have := (Subgroup.closure {a, b}).index_mul_card
    rw [hk, hG, ← hm] at this
    exact Nat.eq_of_mul_eq_mul_right k0 this
  refine ⟨hk, idx, least_acts nc m (hG ▸ hb) (acts_of_index _ m idx ?_)⟩
  have := hb.1.1
  omega

lemma b5 : IsLeast {j | 2 ≤ j ∧ 60 ∣ j.factorial / 2} 5 := bound 60 5 (by norm_num) (by decide) (by decide)
lemma b7 : IsLeast {j | 2 ≤ j ∧ 168 ∣ j.factorial / 2} 7 := bound 168 7 (by norm_num) (by decide) (by decide)
lemma b6 : IsLeast {j | 2 ≤ j ∧ 360 ∣ j.factorial / 2} 6 := bound 360 6 (by norm_num) (by decide) (by decide)
lemma b11 : IsLeast {j | 2 ≤ j ∧ 660 ∣ j.factorial / 2} 11 := bound 660 11 (by norm_num) (by decide) (by decide)
lemma b8 : IsLeast {j | 2 ≤ j ∧ 504 ∣ j.factorial / 2} 7 := bound 504 7 (by norm_num) (by decide) (by decide)
lemma b13 : IsLeast {j | 2 ≤ j ∧ 1092 ∣ j.factorial / 2} 13 :=
  bound 1092 13 (by norm_num) (by decide) (by decide)

lemma order_psl (F : Type*) [Field F] [Finite F] (q N : ℕ) (hq : Nat.card F = q)
    (h : (2,q,N) ∈ Arche.Lessons.Astra.LinearPslSimple1.Orders.table) :
    Nat.card PSL(2,F) = N ∧ IsSimpleGroup PSL(2,F) :=
  Arche.Lessons.Astra.LinearPslSimple1.Orders.tabulated (F := F) (n := 2) (m := N)
    (by rw [hq]; exact h)

lemma nine (F : Type*) [Field F] [Finite F] (h9 : Nat.card F = 9) (i : F) (hi : i ^ 2 = -1) :
    ∃ a b : SL(2,F), a.val = !![0,-1;1,0] ∧ b.val = !![1,1+i;0,1] ∧
      orderOf (QuotientGroup.mk a : PSL(2,F)) = 2 ∧
      orderOf (QuotientGroup.mk b : PSL(2,F)) = 3 ∧
      orderOf (QuotientGroup.mk a * QuotientGroup.mk b : PSL(2,F)) = 5 := by
  have nine : (9 : F) = 0 := by
    have := Fintype.ofFinite F
    have h := FiniteField.cast_card_eq_zero F
    rw [← Nat.card_eq_fintype_card, h9] at h
    exact_mod_cast h
  have three : (3 : F) = 0 := mul_self_eq_zero.1 (by linear_combination nine)
  have two : (2 : F) ≠ 0 := fun h => one_ne_zero (α := F) (by linear_combination three - h)
  have u0 : 1 + i ≠ 0 := by
    intro h
    apply two
    have : i = -1 := by linear_combination h
    rw [this] at hi
    linear_combination hi
  have no : ∀ A : Matrix (Fin 2) (Fin 2) F, A 0 1 ≠ 0 → ¬ (A = 1 ∨ A = -1) := by
    rintro A h (e | e) <;> apply h <;> rw [e] <;> simp
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  let a : SL(2,F) := ⟨!![0,-1;1,0], by rw [det_fin_two_of]; ring⟩
  let b : SL(2,F) := ⟨!![1,1+i;0,1], by rw [det_fin_two_of]; ring⟩
  have av : a.val = !![0,-1;1,0] := rfl
  have bv : b.val = !![1,1+i;0,1] := rfl
  refine ⟨a, b, av, bv, ?_, ?_, ?_⟩
  · refine ord 2 a ⟨Or.inr ?_, no _ ?_⟩
    · rw [av, pow_two, one_fin_two]
      ext k l; fin_cases k <;> fin_cases l <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · rw [av]; simp
  · refine ord 3 b ⟨Or.inl ?_, no _ (by rw [bv]; exact u0)⟩
    have c : b.val ^ 3 = !![1, 3 * (1+i);0,1] := by
      rw [bv, pow_succ, pow_two]
      ext k l
      fin_cases k <;> fin_cases l <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [c, three, zero_mul, one_fin_two]
  · rw [← QuotientGroup.mk_mul]
    have ab : (a * b).val = !![0,-1;1,1+i] := by
      rw [Matrix.SpecialLinearGroup.coe_mul, av, bv]
      ext k l; fin_cases k <;> fin_cases l <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have c5 : (a * b).val ^ 5 = -1 ∨ (a * b).val ^ 5 = 1 := by
      have ch : (a*b).val * (a*b).val = (1+i) • (a*b).val - 1 := by
        have := cayley (a*b)
        rwa [show (a*b).val.trace = 1+i by rw [ab, trace_fin_two_of, zero_add]] at this
      set M := (a*b).val with hM
      set t := 1+i with ht
      have t2 : t * t = -t + 1 := by
        rw [ht]; linear_combination hi + i * three
      have p : ∀ x y : F, (x • M + y • (1 : Matrix (Fin 2) (Fin 2) F)) * M =
          (x * t + y) • M + (-x) • 1 := by
        intro x y
        rw [add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, ch]
        module
      have m2 : M ^ 2 = t • M + (-1 : F) • 1 := by
        rw [pow_two, ch, neg_one_smul, sub_eq_add_neg]
      have m3 : M ^ 3 = (t * t + -1) • M + (-t) • 1 := by rw [pow_succ, m2, p]
      have m4 : M ^ 4 = ((t * t + -1) * t + -t) • M + (-(t * t + -1)) • 1 := by
        rw [pow_succ, m3, p]
      have m5 : M ^ 5 = (((t * t + -1) * t + -t) * t + -(t * t + -1)) • M +
          (-((t * t + -1) * t + -t)) • 1 := by rw [pow_succ, m4, p]
      have c1 : ((t * t + -1) * t + -t) * t + -(t * t + -1) = 0 := by
        linear_combination (t^2 - t - 1) * t2
      have c0 : -((t * t + -1) * t + -t) = 1 ∨ -((t * t + -1) * t + -t) = -1 := by
        have e : -((t * t + -1) * t + -t) = 1 := by
          linear_combination (1 - t) * t2
        exact Or.inl e
      rcases c0 with e | e
      · right; rw [m5, c1, e, zero_smul, zero_add, one_smul]
      · left; rw [m5, c1, e, zero_smul, zero_add, neg_one_smul]
    refine ord 5 (a * b) ⟨c5.symm, no _ ?_⟩
    rw [ab]; simp

/-- x.grp.linear.psl-simple.20.solution -/
theorem psl20 :
    (∀ (G : Type*) [Group G] [IsSimpleGroup G], (∃ a b : G, a * b ≠ b * a) → ∀ m : ℕ,
      Acts G m → Nat.card G ∣ m.factorial / 2) ∧
    (∀ (G : Type*) [Group G] [IsSimpleGroup G] (H : Subgroup G), 1 < H.index → Acts G H.index) ∧
    (∀ (G : Type*) [Group G] [Nontrivial G] (m : ℕ), Acts G m →
      ∃ H : Subgroup G, H ≠ ⊤ ∧ 1 < H.index ∧ H.index ≤ m) ∧
    (∀ (G : Type*) [Group G] [Finite G] [IsSimpleGroup G], sInf {m | Acts G m} =
      sInf {i | ∃ H : Subgroup G, H ≠ ⊤ ∧ H.index = i}) ∧
    (IsLeast {j | 2 ≤ j ∧ 60 ∣ j.factorial / 2} 5 ∧
      IsLeast {j | 2 ≤ j ∧ 168 ∣ j.factorial / 2} 7 ∧
      IsLeast {j | 2 ≤ j ∧ 360 ∣ j.factorial / 2} 6 ∧
      IsLeast {j | 2 ≤ j ∧ 660 ∣ j.factorial / 2} 11 ∧
      IsLeast {j | 2 ≤ j ∧ 504 ∣ j.factorial / 2} 7 ∧
      IsLeast {j | 2 ≤ j ∧ 1092 ∣ j.factorial / 2} 13) ∧
    (∃ (a b : SL(2, ZMod 5)), a.val = !![0,-1;1,0] ∧ b.val = !![1,1;2,3] ∧
      Nat.card PSL(2, ZMod 5) = 60 ∧
      let H := Subgroup.closure {(QuotientGroup.mk a : PSL(2, ZMod 5)), QuotientGroup.mk b}
      Nat.card H = 12 ∧ H.index = 5 ∧ IsLeast {j | Acts PSL(2, ZMod 5) j} 5 ∧ 5 < 5 + 1) ∧
    (∃ (a b : SL(2, ZMod 7)), a.val = !![0,-1;1,0] ∧ b.val = !![1,4;1,5] ∧
      Nat.card PSL(2, ZMod 7) = 168 ∧
      let H := Subgroup.closure {(QuotientGroup.mk a : PSL(2, ZMod 7)), QuotientGroup.mk b}
      Nat.card H = 24 ∧ H.index = 7 ∧ IsLeast {j | Acts PSL(2, ZMod 7) j} 7 ∧ 7 < 7 + 1) ∧
    (∀ (F : Type*) [Field F] [Finite F], Nat.card F = 9 → (∃ i : F, i ^ 2 = -1) ∧
      ∀ i : F, i ^ 2 = -1 → ∃ (a b : SL(2,F)), a.val = !![0,-1;1,0] ∧ b.val = !![1,1+i;0,1] ∧
      Nat.card PSL(2,F) = 360 ∧
      let H := Subgroup.closure {(QuotientGroup.mk a : PSL(2,F)), QuotientGroup.mk b}
      Nat.card H = 60 ∧ H.index = 6 ∧ IsLeast {j | Acts PSL(2,F) j} 6 ∧ 6 < 9 + 1) ∧
    (∃ (a b : SL(2, ZMod 11)), a.val = !![0,-1;1,0] ∧ b.val = !![0,2;5,1] ∧
      Nat.card PSL(2, ZMod 11) = 660 ∧
      let H := Subgroup.closure {(QuotientGroup.mk a : PSL(2, ZMod 11)), QuotientGroup.mk b}
      Nat.card H = 60 ∧ H.index = 11 ∧ IsLeast {j | Acts PSL(2, ZMod 11) j} 11 ∧ 11 < 11 + 1) ∧
    ((∀ (F : Type*) [Field F] [Finite F], Nat.card F = 4 →
        Nat.card PSL(2,F) = 60 ∧ Nat.card (ℙ F (Fin 2 → F)) = 5 ∧
        IsLeast {j | Acts PSL(2,F) j} 5) ∧
      (∀ (F : Type*) [Field F] [Finite F], Nat.card F = 8 →
        Nat.card PSL(2,F) = 504 ∧ Nat.card (ℙ F (Fin 2 → F)) = 9) ∧
      (Nat.card PSL(2, ZMod 13) = 1092 ∧ Nat.card (ℙ (ZMod 13) (Fin 2 → ZMod 13)) = 14)) ∧
    (Nonempty (PSL(2, ZMod 5) ≃* alternatingGroup (Fin 5)) ∧
      (∀ (F : Type*) [Field F] [Finite F], Nat.card F = 9 →
        Nonempty (PSL(2,F) ≃* alternatingGroup (Fin 6))) ∧
      (∃ f : PSL(2, ZMod 7) →* alternatingGroup (Fin 7), Function.Injective f)) ∧
    (∀ (F : Type*) [Field F], (-1 : F) ≠ 1 → ∀ H : Subgroup SL(2,F), (-1 : SL(2,F)) ∈ H →
      ¬ Function.Injective (MulAction.toPermHom SL(2,F) (SL(2,F) ⧸ H))) := by
  have s5 := order_psl (ZMod 5) 5 60 (Nat.card_zmod 5) (by decide)
  have s7 := order_psl (ZMod 7) 7 168 (Nat.card_zmod 7) (by decide)
  have s11 := order_psl (ZMod 11) 11 660 (Nat.card_zmod 11) (by decide)
  have s13 := order_psl (ZMod 13) 13 1092 (Nat.card_zmod 13) (by decide)
  have := s5.2
  have := s7.2
  have := s11.2
  have n5 := psl_nc (F := ZMod 5) 60 s5.1 (by norm_num) (by norm_num)
  have n7 := psl_nc (F := ZMod 7) 168 s7.1 (by norm_num) (by norm_num)
  have n11 := psl_nc (F := ZMod 11) 660 s11.1 (by norm_num) (by norm_num)
  refine ⟨fun G _ _ nc m h => (divides nc m h).1,
    fun G _ _ H h => acts_of_index H _ rfl h,
    fun G _ _ m h => small_index m h, ?_, ⟨b5, b7, b6, b11, b8, b13⟩, ?_, ?_, ?_, ?_,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro G _ _ _
    have : Nontrivial G := IsSimpleGroup.toNontrivial
    set A := {m | Acts G m}
    set B := {i | ∃ H : Subgroup G, H ≠ ⊤ ∧ H.index = i}
    have Ane : A.Nonempty := by
      have : (⊥ : Subgroup G) ≠ ⊤ := bot_ne_top
      refine ⟨_, acts_of_index ⊥ _ rfl ?_⟩
      rw [index_bot]; exact Finite.one_lt_card
    have Bne : B.Nonempty := ⟨_, ⊥, bot_ne_top, rfl⟩
    apply le_antisymm
    · obtain ⟨H, h, e⟩ := Nat.sInf_mem Bne
      refine Nat.sInf_le (e ▸ acts_of_index H _ rfl ?_)
      have n1 : H.index ≠ 1 := fun c => h (index_eq_one.mp c)
      have n0 : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
      omega
    · obtain ⟨H, h, -, le⟩ := small_index _ (Nat.sInf_mem Ane)
      exact (Nat.sInf_le (show H.index ∈ B from ⟨H, h, rfl⟩)).trans le
  · let a : SL(2, ZMod 5) := ⟨!![0,-1;1,0], by rw [det_fin_two_of]; decide⟩
    let b : SL(2, ZMod 5) := ⟨!![1,1;2,3], by rw [det_fin_two_of]; decide⟩
    have h := gen12 (QuotientGroup.mk a : PSL(2, ZMod 5)) (QuotientGroup.mk b)
      (ord 2 a (by decide +kernel)) (ord 3 b (by decide +kernel))
      (by rw [← QuotientGroup.mk_mul]; exact ord 3 (a * b) (by decide +kernel))
    have c := conclude n5 60 12 5 s5.1 _ _ h (by norm_num) (by norm_num) b5
    exact ⟨a, b, rfl, rfl, s5.1, c.1, c.2.1, c.2.2, by norm_num⟩
  · let a : SL(2, ZMod 7) := ⟨!![0,-1;1,0], by rw [det_fin_two_of]; decide⟩
    let b : SL(2, ZMod 7) := ⟨!![1,4;1,5], by rw [det_fin_two_of]; decide⟩
    have h := gen24 (QuotientGroup.mk a : PSL(2, ZMod 7)) (QuotientGroup.mk b)
      (ord 2 a (by decide +kernel)) (ord 3 b (by decide +kernel))
      (by rw [← QuotientGroup.mk_mul]; exact ord4 (a * b) (by decide +kernel))
    have c := conclude n7 168 24 7 s7.1 _ _ h (by norm_num) (by norm_num) b7
    exact ⟨a, b, rfl, rfl, s7.1, c.1, c.2.1, c.2.2, by norm_num⟩
  · intro F _ _ h9
    refine ⟨?_, fun i hi => ?_⟩
    · have := Fintype.ofFinite F
      have h' : Fintype.card F = 9 := by rwa [← Nat.card_eq_fintype_card]
      obtain ⟨x, hx⟩ := (FiniteField.isSquare_neg_one_iff (F := F)).mpr (by rw [h']; decide)
      exact ⟨x, by rw [pow_two]; exact hx.symm⟩
    have s9 := order_psl F 9 360 h9 (by decide)
    have := s9.2
    have n9 := psl_nc (F := F) 360 s9.1 (by norm_num) (by norm_num)
    obtain ⟨a, b, av, bv, oa, ob, oab⟩ := nine F h9 i hi
    have h := gen60 _ _ oa ob oab
    have c := conclude n9 360 60 6 s9.1 _ _ h (by norm_num) (by norm_num) b6
    exact ⟨a, b, av, bv, s9.1, c.1, c.2.1, c.2.2, by norm_num⟩
  · have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    let a : SL(2, ZMod 11) := ⟨!![0,-1;1,0], by rw [det_fin_two_of]; decide⟩
    let b : SL(2, ZMod 11) := ⟨!![0,2;5,1], by rw [det_fin_two_of]; decide⟩
    have h := gen60 (QuotientGroup.mk a : PSL(2, ZMod 11)) (QuotientGroup.mk b)
      (ord 2 a (by decide +kernel)) (ord 3 b (by decide +kernel))
      (by rw [← QuotientGroup.mk_mul]; exact ord 5 (a * b) (by decide +kernel))
    have c := conclude n11 660 60 11 s11.1 _ _ h (by norm_num) (by norm_num) b11
    exact ⟨a, b, rfl, rfl, s11.1, c.1, c.2.1, c.2.2, by norm_num⟩
  · intro F _ _ h
    have s4 := order_psl F 4 60 h (by decide)
    have := s4.2
    have n4 := psl_nc (F := F) 60 s4.1 (by norm_num) (by norm_num)
    refine ⟨s4.1, by rw [Projectivization.card_of_finrank_two F (Fin 2 → F)
      (Module.finrank_fin_fun F), h], least_acts n4 5 (s4.1 ▸ b5) ?_⟩
    obtain ⟨φ, inj⟩ := line_inj h
    have e : PSL(2,F) ≃* SL(2,F) :=
      (QuotientGroup.quotientMulEquivOfEq (four_facts h).2.2.1).trans QuotientGroup.quotientBot
    exact ⟨φ.comp e.toMonoidHom, inj.comp e.injective⟩
  · intro F _ _ h
    refine ⟨(order_psl F 8 504 h (by decide)).1, ?_⟩
    rw [Projectivization.card_of_finrank_two F (Fin 2 → F) (Module.finrank_fin_fun F), h]
  · refine ⟨s13.1, ?_⟩
    rw [Projectivization.card_of_finrank_two (ZMod 13) (Fin 2 → ZMod 13)
      (Module.finrank_fin_fun _), Nat.card_zmod]
  · exact Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Simple.five
  · intro F _ _ h
    obtain ⟨H, -, -, -, φ, -⟩ :=
      Arche.Lessons.Astra.LinearExceptionalIsomorphisms2.Icosa.certificate (F := F) h
    exact ⟨φ⟩
  · let a : SL(2, ZMod 7) := ⟨!![0,-1;1,0], by rw [det_fin_two_of]; decide⟩
    let b : SL(2, ZMod 7) := ⟨!![1,4;1,5], by rw [det_fin_two_of]; decide⟩
    have h := gen24 (QuotientGroup.mk a : PSL(2, ZMod 7)) (QuotientGroup.mk b)
      (ord 2 a (by decide +kernel)) (ord 3 b (by decide +kernel))
      (by rw [← QuotientGroup.mk_mul]; exact ord4 (a * b) (by decide +kernel))
    have c := conclude n7 168 24 7 s7.1 _ _ h (by norm_num) (by norm_num) b7
    obtain ⟨φ, inj⟩ := c.2.2.1
    have le := into_alternating φ inj n7
    exact ⟨φ.codRestrict (alternatingGroup (Fin 7)) (fun g => le ⟨g, rfl⟩),
      fun x y e => inj (congrArg Subtype.val e)⟩
  · intro F _ ne H mem inj
    have m1 : (-1 : SL(2,F)) ≠ 1 := by
      intro e
      exact ne (congrArg (fun g : SL(2,F) => g.val 0 0) e)
    refine m1 (inj ?_)
    rw [map_one]
    refine Equiv.ext fun x => ?_
    induction x using QuotientGroup.induction_on with
    | _ g =>
      change (QuotientGroup.mk (-1 * g) : SL(2,F) ⧸ H) = QuotientGroup.mk g
      rw [QuotientGroup.eq]
      have : (-1 * g)⁻¹ * g = -1 := by
        rw [neg_one_mul, inv_eq_iff_mul_eq_one.mpr (show (-g) * (-g⁻¹) = 1 by
          rw [neg_mul_neg, mul_inv_cancel]), neg_mul, inv_mul_cancel]
      rw [this]; exact mem

end Arche.Lessons.Sol.L4.B38
