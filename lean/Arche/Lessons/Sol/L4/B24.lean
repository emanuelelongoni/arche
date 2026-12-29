import Mathlib
import Arche.Lessons.Astra.LinearGlAndSl1.Shared

/-!
Certificates for worked solutions: exercises 13 to 16 on `GL_n` and 1 to 4 on the Iwasawa
criterion.
-/

namespace Arche.Lessons.Sol.L4.B24

open Matrix
open Arche.Lessons.Astra.LinearGlAndSl1

section Thirteen
variable {n : ℕ} {F : Type*} [Field F]

lemma diag_mul (b c : Matrix (Fin n) (Fin n) F) (hb : Shared.Upper b) (hc : Shared.Upper c)
    (i : Fin n) : (b * c) i i = b i i * c i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · exact mul_eq_zero_of_left (hb i k h) _
    · exact mul_eq_zero_of_right _ (hc k i h)
  · simp

/-- x.grp.linear.gl-and-sl.13.solution -/
theorem glsl13 (n : ℕ) (F : Type*) [Field F] :
    (∃ δ : Shared.B n F →* (Fin n → Fˣ),
      (∀ b i, (δ b i : F) = (b : Shared.GLn n F).val i i) ∧ Function.Surjective δ ∧
      δ.ker = (Shared.U n F).subgroupOf (Shared.B n F)) ∧
    (∃ _ : ((Shared.U n F).subgroupOf (Shared.B n F)).Normal,
      Nonempty (Shared.B n F ⧸ (Shared.U n F).subgroupOf (Shared.B n F) ≃* (Fin n → Fˣ))) ∧
    (2 ≤ n → (∃ c : F, c ≠ 0 ∧ c ≠ 1) →
      ¬ ((Shared.T n F).subgroupOf (Shared.B n F)).Normal) := by
  have nz : ∀ (b : Shared.B n F) (i : Fin n), (b : Shared.GLn n F).val i i ≠ 0 := by
    intro b i
    have d := GeneralLinearGroup.det_ne_zero (b : Shared.GLn n F)
    rw [det_of_isUpperTriangular (show Shared.Upper (b : Shared.GLn n F).val from b.2)] at d
    exact Finset.prod_ne_zero_iff.mp d i (Finset.mem_univ _)
  let δ : Shared.B n F →* (Fin n → Fˣ) :=
    MonoidHom.mk' (fun b i => Units.mk0 _ (nz b i)) (by
      intro b c
      funext i
      apply Units.ext
      exact diag_mul _ _ b.2 c.2 i)
  have surj : Function.Surjective δ := by
    intro t
    have mem : GeneralLinearGroup.diagonal t ∈ Shared.B n F := by
      intro i j h
      rw [GeneralLinearGroup.coe_diagonal_apply_apply, ite_eq_right (ne_of_gt h)]
    refine ⟨⟨_, mem⟩, ?_⟩
    funext i
    apply Units.ext
    change (GeneralLinearGroup.diagonal t : Shared.GLn n F).val i i = _
    rw [GeneralLinearGroup.coe_diagonal_apply_apply, ite_eq_left rfl]
  have ker : δ.ker = (Shared.U n F).subgroupOf (Shared.B n F) := by
    ext b
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    constructor
    · intro h
      refine ⟨b.2, fun i => ?_⟩
      exact congrArg Units.val (congrFun h i)
    · intro h
      funext i
      apply Units.ext
      exact h.2 i
  have normal : ((Shared.U n F).subgroupOf (Shared.B n F)).Normal := ker ▸ δ.normal_ker
  refine ⟨⟨δ, fun _ _ => rfl, surj, ker⟩, ⟨normal, ⟨?_⟩⟩, ?_⟩
  · exact (QuotientGroup.quotientMulEquivOfEq ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective δ surj)
  · rintro hn ⟨c, c0, c1⟩ nrm
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have ij : i ≠ j := by simp [i, j, Fin.ext_iff]
    let b : Shared.GLn n F := GeneralLinearGroup.mkOfDetNeZero (transvection i j 1)
      (by rw [det_transvection_of_ne _ _ ij]; exact one_ne_zero)
    have bv : b.val = transvection i j (1 : F) := rfl
    have bB : b ∈ Shared.B n F := by
      intro k l h
      have : ¬(i = k ∧ j = l) := by
        rintro ⟨rfl, rfl⟩
        exact absurd h (by simp [i, j, Fin.lt_def])
      rw [bv, transvection, Matrix.add_apply, one_apply_ne (ne_of_gt h),
        single_apply_of_ne _ _ _ _ _ this, add_zero]
    let t : Fin n → Fˣ := Function.update 1 i (Units.mk0 c c0)
    have tB : GeneralLinearGroup.diagonal t ∈ Shared.B n F := by
      intro k l h
      rw [GeneralLinearGroup.coe_diagonal_apply_apply, ite_eq_right (ne_of_gt h)]
    have mem : (⟨_, tB⟩ : Shared.B n F) ∈ (Shared.T n F).subgroupOf (Shared.B n F) := ⟨t, rfl⟩
    obtain ⟨s, hs⟩ := nrm.conj_mem _ mem ⟨b, bB⟩
    have hs' : GeneralLinearGroup.diagonal s = b * GeneralLinearGroup.diagonal t * b⁻¹ := hs
    have e : GeneralLinearGroup.diagonal s * b = b * GeneralLinearGroup.diagonal t := by
      rw [hs']; group
    have dv : ∀ u : Fin n → Fˣ, (GeneralLinearGroup.diagonal u : Shared.GLn n F).val
        = Matrix.diagonal (fun k => (u k : F)) := by
      intro u
      ext k l
      rw [GeneralLinearGroup.coe_diagonal_apply_apply, diagonal_apply]
    have m := congrArg Units.val e
    rw [Units.val_mul, Units.val_mul, dv, dv] at m
    have m00 := congrFun (congrFun m i) i
    have m01 := congrFun (congrFun m i) j
    rw [diagonal_mul, mul_diagonal, bv] at m00 m01
    have ti : t i = Units.mk0 c c0 := by simp [t]
    have tj : t j = 1 := by simp [t, Function.update_of_ne ij.symm]
    have v00 : transvection i j (1 : F) i i = 1 := by
      simp [transvection, ij.symm]
    have v01 : transvection i j (1 : F) i j = 1 := by
      simp [transvection, one_apply_ne ij]
    rw [v00, ti] at m00
    rw [v01, tj] at m01
    simp at m00 m01
    rw [m01] at m00
    exact c1 (by simpa using m00.symm)

end Thirteen


section Fourteen
variable (n : ℕ) (F : Type*) [Field F]

/-- The automorphism `A ↦ (Aᵀ)⁻¹`. -/
noncomputable def theta : Shared.GLn n F ≃* Shared.GLn n F where
  toFun g := ⟨(g⁻¹).valᵀ, g.valᵀ, by rw [← transpose_mul, Units.mul_inv, transpose_one],
    by rw [← transpose_mul, Units.inv_mul, transpose_one]⟩
  invFun g := ⟨(g⁻¹).valᵀ, g.valᵀ, by rw [← transpose_mul, Units.mul_inv, transpose_one],
    by rw [← transpose_mul, Units.inv_mul, transpose_one]⟩
  left_inv g := Units.ext (transpose_transpose _)
  right_inv g := Units.ext (transpose_transpose _)
  map_mul' a b := Units.ext (by
    change ((a * b)⁻¹).valᵀ = (a⁻¹).valᵀ * (b⁻¹).valᵀ
    rw [_root_.mul_inv_rev, Units.val_mul, transpose_mul])

variable {n F}

lemma theta_val (g : Shared.GLn n F) : (theta n F g).val = (g.valᵀ)⁻¹ := by
  change (g⁻¹).valᵀ = _
  rw [coe_units_inv, transpose_nonsing_inv]

lemma theta_theta (g : Shared.GLn n F) : theta n F (theta n F g) = g :=
  Units.ext (transpose_transpose _)

lemma theta_det (g : Shared.GLn n F) : (theta n F g).val.det = (g.val.det)⁻¹ := by
  change ((g⁻¹).valᵀ).det = _
  rw [det_transpose, coe_units_inv, det_nonsing_inv, Ring.inverse_eq_inv']

lemma inner_det (X g : Shared.GLn n F) : (X * g * X⁻¹).val.det = g.val.det := by
  rw [Units.val_mul, Units.val_mul, coe_units_inv]
  exact det_conj X.isUnit _

lemma inner_trace (X g : Shared.GLn n F) : (X * g * X⁻¹).val.trace = g.val.trace := by
  rw [Units.val_mul, Units.val_mul, trace_mul_cycle, Units.inv_mul, one_mul]

/-- No inner automorphism agrees with `theta` if some `A` changes trace under `theta`. -/
lemma not_inner_of_trace (A B : Matrix (Fin n) (Fin n) F) (h1 : A * B = 1) (h2 : B * A = 1)
    (ht : A.trace ≠ B.trace) :
    ¬ ∃ X : Shared.GLn n F, ∀ g, theta n F g = X * g * X⁻¹ := by
  rintro ⟨X, h⟩
  let g : Shared.GLn n F := ⟨A, B, h1, h2⟩
  have := congrArg (fun u : Shared.GLn n F => u.val.trace) (h g)
  simp only [inner_trace] at this
  change Bᵀ.trace = A.trace at this
  rw [trace_transpose] at this
  exact ht this.symm

def J (F : Type*) [Field F] : Matrix (Fin 2) (Fin 2) F := !![0, 1; -1, 0]

lemma J_det : (J F).det = 1 := by simp [J, det_fin_two_of]

lemma theta_two (g : Shared.GLn 2 F) :
    (theta 2 F g).val = (g.val.det)⁻¹ • (J F * g.val * (J F)⁻¹) := by
  have hJ : (J F)⁻¹ = !![0, -1; 1, 0] := by
    apply inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]
  have key : (g.val.adjugate)ᵀ = J F * g.val * (J F)⁻¹ := by
    rw [hJ, eta_fin_two g.val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, adjugate_fin_two_of, Matrix.mul_apply, Fin.sum_univ_two]
  change ((g⁻¹).val)ᵀ = _
  rw [coe_units_inv, inv_def, transpose_smul, key, Ring.inverse_eq_inv']

lemma inner_two (g : Shared.GLn 2 F) (h : g.val.det = 1) :
    theta 2 F g = GeneralLinearGroup.mkOfDetNeZero (J F) (by rw [J_det]; exact one_ne_zero) * g *
      (GeneralLinearGroup.mkOfDetNeZero (J F) (by rw [J_det]; exact one_ne_zero))⁻¹ := by
  apply Units.ext
  rw [theta_two, h, inv_one, one_smul, Units.val_mul, Units.val_mul, coe_units_inv]
  rfl

/-- x.grp.linear.gl-and-sl.14.solution -/
theorem glsl14 :
    (∀ (n : ℕ) (F : Type) [Field F], ∃ θ : Shared.GLn n F ≃* Shared.GLn n F,
      (∀ g, (θ g).val = (g.valᵀ)⁻¹) ∧ (∀ g, θ (θ g) = g) ∧
      (∀ g, (θ g).val.det = (g.val.det)⁻¹) ∧
      θ '' {g | g.val.det = 1} = {g | g.val.det = 1} ∧
      (Shared.B n F).map θ.toMonoidHom = Shared.L n F ∧
      (1 ≤ n → 3 < Cardinal.mk F → ¬ ∃ X : Shared.GLn n F, ∀ g, θ g = X * g * X⁻¹) ∧
      (∀ X g : Shared.GLn n F, (X * g * X⁻¹).val.det = g.val.det ∧
        (X * g * X⁻¹).val.trace = g.val.trace)) ∧
    (¬ ∃ X : Shared.GLn 2 (ZMod 3), ∀ g, theta 2 (ZMod 3) g = X * g * X⁻¹) ∧
    (¬ ∃ X : Shared.GLn 3 (ZMod 2), ∀ g, theta 3 (ZMod 2) g = X * g * X⁻¹) ∧
    (∀ g : Shared.GLn 1 (ZMod 2), theta 1 (ZMod 2) g = g) ∧
    (∀ g : Shared.GLn 1 (ZMod 3), theta 1 (ZMod 3) g = g) ∧
    (∃ X : Shared.GLn 2 (ZMod 2), ∀ g, theta 2 (ZMod 2) g = X * g * X⁻¹) ∧
    (∀ (F : Type) [Field F], ∃ X : Shared.GLn 2 F, X.val = !![0, 1; -1, 0] ∧ X.val.det = 1 ∧
      (∀ g : Shared.GLn 2 F, g.val.det = 1 → (g.valᵀ)⁻¹ = X.val * g.val * X.val⁻¹) ∧
      (∀ g : Shared.GLn 2 F, (g.valᵀ)⁻¹ = (g.val.det)⁻¹ • (X.val * g.val * X.val⁻¹))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n F _
    refine ⟨theta n F, theta_val, theta_theta, theta_det, ?_, ?_, ?_,
      fun X g => ⟨inner_det X g, inner_trace X g⟩⟩
    · have sub : ∀ g : Shared.GLn n F, g.val.det = 1 → (theta n F g).val.det = 1 := by
        intro g h
        rw [theta_det, h, inv_one]
      ext g
      constructor
      · rintro ⟨h, hh, rfl⟩
        exact sub h hh
      · intro h
        exact ⟨theta n F g, sub g h, theta_theta g⟩
    · have one : ∀ g ∈ Shared.B n F, theta n F g ∈ Shared.L n F := by
        intro g hg
        change Shared.Upper ((g⁻¹).valᵀ)ᵀ
        rw [transpose_transpose]
        exact (Shared.B n F).inv_mem hg
      have two : ∀ g ∈ Shared.L n F, theta n F g ∈ Shared.B n F := by
        intro g hg
        change Shared.Upper ((g⁻¹).valᵀ)
        exact Shared.inv (GeneralLinearGroup.transposeMulEquiv _ g).unop hg
      ext g
      constructor
      · rintro ⟨h, hh, rfl⟩
        exact one h hh
      · intro h
        exact ⟨theta n F g, two g h, theta_theta g⟩
    · intro hn h3
      have : NeZero n := ⟨by omega⟩
      have ex : ∃ d : F, d ≠ 0 ∧ d⁻¹ ≠ d := by
        classical
        by_contra hc
        push Not at hc
        have sub : (Set.univ : Set F) ⊆ ({0, 1, -1} : Finset F) := by
          intro d _
          by_cases d0 : d = 0
          · simp [d0]
          have e := hc d d0
          have s : d * d = 1 := by
            nth_rw 1 [← e]
            exact inv_mul_cancel₀ d0
          rcases mul_self_eq_one_iff.mp s with h | h <;> simp [h]
        have le := Cardinal.mk_le_mk_of_subset sub
        rw [Cardinal.mk_univ] at le
        replace le : Cardinal.mk F ≤ (({0, 1, -1} : Finset F).card : Cardinal) :=
          le.trans_eq Cardinal.mk_coe_finset
        have c3 : ({0, 1, -1} : Finset F).card ≤ 3 := Finset.card_le_three
        exact absurd (lt_of_lt_of_le h3 (le.trans (by exact_mod_cast c3))) (lt_irrefl _)
      obtain ⟨d, d0, dne⟩ := ex
      rintro ⟨X, h⟩
      let t : Fin n → F := Function.update 1 0 d
      have dt : (Matrix.diagonal t).det = d := by
        rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
        simp
      let g : Shared.GLn n F := GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal t) (by rwa [dt])
      have gd : g.val.det = d := dt
      have := congrArg (fun u : Shared.GLn n F => u.val.det) (h g)
      simp only [inner_det, theta_det, gd] at this
      exact dne this
  · exact not_inner_of_trace (F := ZMod 3) !![1, 1; 1, 0] !![0, 1; 1, 2]
      (by decide) (by decide) (by decide)
  · exact not_inner_of_trace (F := ZMod 2) !![0, 0, 1; 1, 0, 1; 0, 1, 0]
      !![1, 1, 0; 0, 0, 1; 1, 0, 0] (by decide) (by decide) (by decide)
  · intro g
    apply Units.ext
    have h : ∀ a b : Matrix (Fin 1) (Fin 1) (ZMod 2), a * b = 1 → bᵀ = a := by decide
    exact h _ _ g.mul_inv
  · intro g
    apply Units.ext
    have h : ∀ a b : Matrix (Fin 1) (Fin 1) (ZMod 3), a * b = 1 → bᵀ = a := by decide
    exact h _ _ g.mul_inv
  · refine ⟨_, fun g => inner_two g ?_⟩
    have h : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    exact h _ (GeneralLinearGroup.det_ne_zero g)
  · intro F _
    refine ⟨GeneralLinearGroup.mkOfDetNeZero (J F) (by rw [J_det]; exact one_ne_zero), rfl,
      J_det, fun g hg => ?_, fun g => ?_⟩
    · rw [← theta_val, inner_two g hg, Units.val_mul, Units.val_mul, coe_units_inv]
    · rw [← theta_val, theta_two]
      rfl

end Fourteen


section Fifteen
variable {n p : ℕ} [Fact p.Prime]

lemma sub_one_pow {F : Type*} [Field F] (A : Matrix (Fin n) (Fin n) F) (h : Shared.Uni A) :
    (A - 1) ^ n = 0 := by
  have key : ∀ (m : ℕ) (v : Fin n → F), ((A - 1) ^ m) *ᵥ v ∈ Shared.V n F (n - m) := by
    intro m
    induction m with
    | zero => intro v i hi; exact absurd i.isLt (by omega)
    | succ m ih =>
      intro v
      rw [pow_succ', ← mulVec_mulVec]
      have hv := ih v
      generalize ((A - 1) ^ m) *ᵥ v = w at hv ⊢
      by_cases hm : m < n
      · rw [show n - m = (n - (m + 1)) + 1 by omega] at hv
        rw [sub_mulVec, one_mulVec]
        exact (Shared.uni A).mp h _ w hv
      · have : w = 0 := by
          funext i
          exact hv i (by omega)
        rw [this, mulVec_zero]
        exact Submodule.zero_mem _
  apply ext_of_mulVec_single
  intro j
  rw [zero_mulVec]
  funext i
  exact key n _ i (by omega)

lemma frob (A : Matrix (Fin n) (Fin n) (ZMod p)) (j : ℕ) :
    A ^ (p ^ j) = 1 + (A - 1) ^ (p ^ j) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; exact Subsingleton.elim _ _
  have : Nonempty (Fin n) := ⟨⟨0, h⟩⟩
  have := add_pow_char_pow_of_commute p j (Commute.one_left (A - 1))
  rwa [add_sub_cancel, one_pow] at this

lemma pow_eq_one (A : Matrix (Fin n) (Fin n) (ZMod p)) (h : Shared.Uni A) (k : ℕ)
    (hk : n ≤ p ^ k) : A ^ (p ^ k) = 1 := by
  rw [frob, pow_eq_zero_of_le hk (sub_one_pow A h), add_zero]

def N0 (n : ℕ) (F : Type*) [Field F] : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => if j.val = i.val + 1 then 1 else 0

lemma N0_step {F : Type*} [Field F] (k : ℕ) (h : k + 1 < n) :
    N0 n F *ᵥ Pi.single ⟨k + 1, h⟩ 1 = Pi.single ⟨k, by omega⟩ 1 := by
  rw [mulVec_single_one]
  funext i
  simp only [col_apply, N0, of_apply, Pi.single_apply, Fin.ext_iff]
  congr 1
  exact propext ⟨fun e => by omega, fun e => by omega⟩

lemma N0_pow {F : Type*} [Field F] (m : ℕ) (h : m < n) :
    (N0 n F) ^ m *ᵥ Pi.single ⟨m, h⟩ 1 = Pi.single ⟨0, by omega⟩ 1 := by
  induction m with
  | zero => rw [pow_zero, one_mulVec]
  | succ m ih =>
    rw [pow_succ, ← mulVec_mulVec, N0_step m h]
    exact ih (by omega)

lemma N0_uni {F : Type*} [Field F] : Shared.Uni (1 + N0 n F) := by
  constructor
  · intro i j h
    have h' : j.val < i.val := h
    rw [Matrix.add_apply, one_apply_ne (ne_of_gt h)]
    simp [N0, show ¬ j.val = i.val + 1 by omega]
  · intro i
    simp [N0]

lemma largest (k : ℕ) (hk : IsLeast {k | n ≤ p ^ k} k) :
    (∀ A : Matrix (Fin n) (Fin n) (ZMod p), Shared.Uni A → orderOf A ∣ p ^ k) ∧
    IsGreatest (orderOf '' {A : Matrix (Fin n) (Fin n) (ZMod p) | Shared.Uni A}) (p ^ k) := by
  have hp : p.Prime := Fact.out
  have dvd : ∀ A : Matrix (Fin n) (Fin n) (ZMod p), Shared.Uni A → orderOf A ∣ p ^ k :=
    fun A h => orderOf_dvd_of_pow_eq_one (pow_eq_one A h k hk.1)
  refine ⟨dvd, ?_, ?_⟩
  · cases k with
    | zero =>
      refine ⟨1, ⟨fun i j h => one_apply_ne (ne_of_gt h), fun i => one_apply_eq _⟩, ?_⟩
      rw [orderOf_one, pow_zero]
    | succ k =>
      have lt : p ^ k < n := by
        by_contra hc
        have := hk.2 (show k ∈ {k | n ≤ p ^ k} by simpa using not_lt.mp hc)
        omega
      refine ⟨1 + N0 n (ZMod p), N0_uni, ?_⟩
      apply orderOf_eq_prime_pow
      · intro e
        rw [frob, add_sub_cancel_left, add_eq_left] at e
        have := N0_pow (F := ZMod p) (p ^ k) lt
        rw [e, zero_mulVec] at this
        have := congrFun this ⟨0, by omega⟩
        rw [Pi.single_eq_same] at this
        exact zero_ne_one this
      · exact pow_eq_one _ N0_uni _ hk.1
  · rintro _ ⟨A, hA, rfl⟩
    exact Nat.le_of_dvd (pow_pos hp.pos _) (dvd A hA)

lemma least_exists : ∃ k, IsLeast {k | n ≤ p ^ k} k := by
  have hp : p.Prime := Fact.out
  have ex : ∃ k, n ≤ p ^ k := ⟨n, (Nat.lt_pow_self hp.one_lt).le⟩
  exact ⟨Nat.find ex, Nat.find_spec ex, fun k hk => Nat.find_min' ex hk⟩

lemma uni_two {F : Type*} [Field F] (A : Matrix (Fin 2) (Fin 2) F) (h : Shared.Uni A) :
    ∃ x, A = !![1, x; 0, 1] := by
  refine ⟨A 0 1, ?_⟩
  have h10 := h.1 1 0 (by decide)
  have h00 := h.2 0
  have h11 := h.2 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h10, h00, h11]

lemma uni_three {F : Type*} [Field F] (A : Matrix (Fin 3) (Fin 3) F) (h : Shared.Uni A) :
    A = !![1, A 0 1, A 0 2; 0, 1, A 1 2; 0, 0, 1] := by
  have h10 := h.1 1 0 (by decide)
  have h20 := h.1 2 0 (by decide)
  have h21 := h.1 2 1 (by decide)
  have h00 := h.2 0
  have h11 := h.2 1
  have h22 := h.2 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h10, h20, h21, h00, h11, h22]

lemma binomial {R : Type*} [Ring R] (N : R) (h : N ^ 3 = 0) (k : ℕ) :
    (1 + N) ^ k = 1 + k • N + (k.choose 2) • N ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h' : N ^ 2 * N = 0 := by rw [← pow_succ]; exact h
    rw [pow_succ, ih, Nat.choose_succ_succ', Nat.choose_one_right]
    simp only [add_mul, mul_add, mul_one, one_mul, smul_mul_assoc, h', smul_zero,
      add_zero, ← pow_two, add_smul, one_smul]
    abel

lemma char_zero_torsion {K : Type*} [Field K] [CharZero K] (A : Matrix (Fin n) (Fin n) K)
    (h : Shared.Uni A) (k : ℕ) (hk : 1 ≤ k) (e : A ^ k = 1) : A = 1 := by
  obtain ⟨N, rfl⟩ : ∃ N, A = 1 + N := ⟨A - 1, (add_sub_cancel _ _).symm⟩
  have nil : N ^ n = 0 := by
    have := sub_one_pow _ h
    rwa [add_sub_cancel_left] at this
  have ex : ∀ k : ℕ, ∃ c, (1 + N) ^ k = 1 + (k : K) • N + N ^ 2 * c := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨c * (1 + N) + (k : K) • 1, ?_⟩
      rw [pow_succ, hc]
      push_cast
      simp only [add_mul, mul_add, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, ← pow_two,
        add_smul, one_smul, mul_assoc]
      abel
  obtain ⟨c, hc⟩ := ex k
  rw [e] at hc
  have z : (k : K) • N + N ^ 2 * c = 0 := by
    rw [add_assoc] at hc
    exact left_eq_add.mp hc
  have down : ∀ m, N ^ (m + 1) = 0 → N = 0 := by
    intro m
    induction m with
    | zero => intro h; simpa using h
    | succ m ih =>
      intro h
      apply ih
      have := congrArg (fun X => N ^ m * X) z
      simp only [mul_add, mul_smul_comm, ← mul_assoc, ← pow_add, ← pow_succ, mul_zero] at this
      rw [show m + 2 = m + 1 + 1 from rfl, h, zero_mul, add_zero] at this
      exact (smul_eq_zero.mp this).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  have : N = 0 := down n (by rw [pow_succ, nil, zero_mul])
  rw [this, add_zero]

lemma uni_iff (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) : Shared.Uni A ↔
    A 1 0 = 0 ∧ A 2 0 = 0 ∧ A 2 1 = 0 ∧ A 0 0 = 1 ∧ A 1 1 = 1 ∧ A 2 2 = 1 := by
  constructor
  · intro h
    exact ⟨h.1 1 0 (by decide), h.1 2 0 (by decide), h.1 2 1 (by decide), h.2 0, h.2 1, h.2 2⟩
  · rintro ⟨h10, h20, h21, h00, h11, h22⟩
    constructor
    · intro i j h
      fin_cases i <;> fin_cases j <;> first | assumption | exact absurd h (by decide)
    · intro i
      fin_cases i <;> assumption

instance : DecidablePred (fun A : Matrix (Fin 3) (Fin 3) (ZMod 2) => Shared.Uni A) := fun A =>
  decidable_of_iff _ (uni_iff A).symm

def R4 : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, 1, 0; 0, 1, 1; 0, 0, 1]
def S4 : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, 1, 0; 0, 1, 0; 0, 0, 1]

def d4 : DihedralGroup 4 → Matrix (Fin 3) (Fin 3) (ZMod 2)
  | .r i => R4 ^ i.val
  | .sr i => S4 * R4 ^ i.val

lemma d4_mul : ∀ a b, d4 (a * b) = d4 a * d4 b := by decide +kernel
lemma d4_one : d4 1 = 1 := by decide +kernel
lemma d4_inj : ∀ a b, d4 a = d4 b → a = b := by decide +kernel
lemma d4_uni : ∀ a, Shared.Uni (d4 a) := by decide +kernel
lemma d4_surj : ∀ A, Shared.Uni A → ∃ a, d4 a = A := by decide +kernel

lemma dihedral_iso : Nonempty (DihedralGroup 4 ≃* Shared.U 3 (ZMod 2)) := by
  let f : DihedralGroup 4 →* Shared.GLn 3 (ZMod 2) :=
    (MonoidHom.mk ⟨d4, d4_one⟩ d4_mul).toHomUnits
  have fv : ∀ a, (f a).val = d4 a := fun _ => rfl
  let g : DihedralGroup 4 →* Shared.U 3 (ZMod 2) :=
    f.codRestrict _ (fun a => show Shared.Uni (f a).val from d4_uni a)
  refine ⟨MulEquiv.ofBijective g ⟨fun a b h => ?_, fun u => ?_⟩⟩
  · exact d4_inj a b (congrArg (fun u : Shared.U 3 (ZMod 2) => u.val.val) h)
  · obtain ⟨a, ha⟩ := d4_surj u.val.val u.2
    exact ⟨a, Subtype.ext (Units.ext ha)⟩

/-- x.grp.linear.gl-and-sl.15.solution -/
theorem glsl15 :
    (∀ (p : ℕ) [Fact p.Prime],
      (∀ A : Matrix (Fin 2) (Fin 2) (ZMod p), Shared.Uni A → ∃ x, A = !![1, x; 0, 1]) ∧
      (∀ x y : ZMod p, !![1, x; 0, 1] * !![1, y; 0, 1] = !![1, x + y; 0, 1]) ∧
      (∀ (x : ZMod p) (k : ℕ), !![1, x; 0, 1] ^ k = !![1, (k : ZMod p) * x; 0, 1]) ∧
      (∀ A : Matrix (Fin 2) (Fin 2) (ZMod p), Shared.Uni A → A ≠ 1 → orderOf A = p) ∧
      (∀ A : Matrix (Fin 3) (Fin 3) (ZMod p), Shared.Uni A → (A - 1) ^ 3 = 0 ∧
        ∀ k : ℕ, A ^ k = 1 + k • (A - 1) + (k.choose 2) • (A - 1) ^ 2) ∧
      (p ≠ 2 → ∀ A : Matrix (Fin 3) (Fin 3) (ZMod p), Shared.Uni A → A ≠ 1 → orderOf A = p) ∧
      (∀ n : ℕ,
        (∀ A : Matrix (Fin n) (Fin n) (ZMod p), Shared.Uni A → (A - 1) ^ n = 0 ∧
          ∀ j : ℕ, A ^ (p ^ j) = 1 + (A - 1) ^ (p ^ j)) ∧
        (∃ k, IsLeast {k | n ≤ p ^ k} k) ∧
        (∀ k, IsLeast {k | n ≤ p ^ k} k →
          (∀ A : Matrix (Fin n) (Fin n) (ZMod p), Shared.Uni A → orderOf A ∣ p ^ k) ∧
          IsGreatest (orderOf '' {A : Matrix (Fin n) (Fin n) (ZMod p) | Shared.Uni A}) (p ^ k)) ∧
        IsPGroup p (Shared.U n (ZMod p)))) ∧
    (∀ a b c : ZMod 2,
      (a = 1 ∧ b = 1 → orderOf (!![1, a, c; 0, 1, b; 0, 0, 1] :
        Matrix (Fin 3) (Fin 3) (ZMod 2)) = 4) ∧
      (¬ (a = 1 ∧ b = 1) → (!![1, a, c; 0, 1, b; 0, 0, 1] :
        Matrix (Fin 3) (Fin 3) (ZMod 2)) ≠ 1 → orderOf (!![1, a, c; 0, 1, b; 0, 0, 1] :
        Matrix (Fin 3) (Fin 3) (ZMod 2)) = 2)) ∧
    {A : Matrix (Fin 3) (Fin 3) (ZMod 2) | Shared.Uni A ∧ orderOf A = 2}.ncard = 5 ∧
    {A : Matrix (Fin 3) (Fin 3) (ZMod 2) | Shared.Uni A ∧ orderOf A = 4}.ncard = 2 ∧
    Nonempty (DihedralGroup 4 ≃* Shared.U 3 (ZMod 2)) ∧
    (∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (A : Matrix (Fin n) (Fin n) K),
      Shared.Uni A → ∀ k : ℕ, 1 ≤ k → A ^ k = 1 → A = 1) := by
  refine ⟨?_, ?_, ?_, ?_, dihedral_iso,
    fun K _ _ n A h k hk e => char_zero_torsion A h k hk e⟩
  · intro p _
    have hp : p.Prime := Fact.out
    have mulE : ∀ x y : ZMod p, !![1, x; 0, 1] * !![1, y; 0, 1] = !![1, x + y; 0, 1] := by
      intro x y
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]
    have prime : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) (ZMod p)), Shared.Uni A → n ≤ p →
        A ≠ 1 → orderOf A = p := by
      intro n A h le ne
      exact orderOf_eq_prime (by simpa using pow_eq_one A h 1 (by simpa using le)) ne
    refine ⟨uni_two, mulE, ?_, fun A h => prime 2 A h hp.two_le, ?_, ?_, ?_⟩
    · intro x k
      induction k with
      | zero => simp [one_fin_two]
      | succ k ih => rw [pow_succ, ih, mulE]; push_cast; rw [add_mul, one_mul]
    · intro A h
      have z := sub_one_pow A h
      refine ⟨z, fun k => ?_⟩
      have := binomial (A - 1) z k
      rwa [add_sub_cancel] at this
    · intro p2 A h
      have := hp.two_le
      exact prime 3 A h (by omega)
    · intro n
      refine ⟨fun A h => ⟨sub_one_pow A h, frob A⟩, least_exists, largest, ?_⟩
      intro u
      obtain ⟨k, hk⟩ := least_exists (n := n) (p := p)
      refine ⟨k, Subtype.ext (Units.ext ?_)⟩
      rw [SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val]
      exact pow_eq_one _ u.2 k hk.1
  · intro a b c
    have sq : ∀ a b c : ZMod 2, (a = 1 ∧ b = 1 →
        (!![1, a, c; 0, 1, b; 0, 0, 1] : Matrix (Fin 3) (Fin 3) (ZMod 2)) ^ 2 ≠ 1 ∧
        (!![1, a, c; 0, 1, b; 0, 0, 1] : Matrix (Fin 3) (Fin 3) (ZMod 2)) ^ 4 = 1) ∧
        (¬ (a = 1 ∧ b = 1) →
        (!![1, a, c; 0, 1, b; 0, 0, 1] : Matrix (Fin 3) (Fin 3) (ZMod 2)) ^ 2 = 1) := by
      decide +kernel
    exact ⟨fun h => orderOf_eq_prime_pow (p := 2) (n := 1) ((sq a b c).1 h).1 ((sq a b c).1 h).2,
      fun h ne => orderOf_eq_prime ((sq a b c).2 h) ne⟩
  · have e : {A : Matrix (Fin 3) (Fin 3) (ZMod 2) | Shared.Uni A ∧ orderOf A = 2} =
        (Finset.univ.filter fun A : Matrix (Fin 3) (Fin 3) (ZMod 2) =>
          Shared.Uni A ∧ A ^ 2 = 1 ∧ A ≠ 1) := by
      ext A
      rw [Finset.coe_filter_univ, Set.mem_ofPred_eq, Set.mem_ofPred_eq, orderOf_eq_prime_iff]
    rw [e, Set.ncard_coe_finset]
    decide +kernel
  · have e : {A : Matrix (Fin 3) (Fin 3) (ZMod 2) | Shared.Uni A ∧ orderOf A = 4} =
        (Finset.univ.filter fun A : Matrix (Fin 3) (Fin 3) (ZMod 2) =>
          Shared.Uni A ∧ A ^ 2 ≠ 1 ∧ A ^ 4 = 1) := by
      ext A
      rw [Finset.coe_filter_univ, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
      refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
      · refine ⟨fun h2 => ?_, h ▸ pow_orderOf_eq_one A⟩
        have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h2)
        omega
      · exact orderOf_eq_prime_pow (p := 2) (n := 1) h.1 h.2
    rw [e, Set.ncard_coe_finset]
    decide +kernel

end Fifteen

section Sixteen
variable {n : ℕ} {F : Type*} [Field F]

/-- The subspaces `W_k(H)`. -/
def W (H : Subgroup (Shared.GLn n F)) : ℕ → Submodule F (Fin n → F)
  | 0 => ⊥
  | k + 1 => ⨅ h : H, (W H k).comap (h.val.val.mulVecLin - LinearMap.id)

lemma mem_W_succ (H : Subgroup (Shared.GLn n F)) (k : ℕ) (v : Fin n → F) :
    v ∈ W H (k + 1) ↔ ∀ h ∈ H, h.val *ᵥ v - v ∈ W H k := by
  simp [W, Submodule.mem_iInf]

lemma claim1 (k : ℕ) (hk : k ≤ n) : W (Shared.U n F) k = Shared.V n F k := by
  induction k with
  | zero =>
    ext v
    simp only [W, Submodule.mem_bot]
    constructor
    · rintro rfl; exact Submodule.zero_mem _
    · intro h; funext i; exact h i (Nat.zero_le _)
  | succ k ih =>
    ext v
    rw [mem_W_succ, ih (by omega)]
    constructor
    · intro h j hj
      let i : Fin n := ⟨k, by omega⟩
      have ij : i < j := by
        rw [Fin.lt_def]; change k < j.val; omega
      let g : Shared.GLn n F := GeneralLinearGroup.mkOfDetNeZero (transvection i j 1)
        (by rw [det_transvection_of_ne _ _ (ne_of_lt ij)]; exact one_ne_zero)
      have gv : g.val = transvection i j (1 : F) := rfl
      have gU : g ∈ Shared.U n F := by
        refine ⟨fun a b h => ?_, fun a => ?_⟩
        · have : ¬(i = a ∧ j = b) := by
            rintro ⟨rfl, rfl⟩
            exact absurd h (not_lt.mpr ij.le)
          rw [gv, transvection, Matrix.add_apply, one_apply_ne (ne_of_gt h),
            single_apply_of_ne _ _ _ _ _ this, add_zero]
        · have : ¬(i = a ∧ j = a) := by
            rintro ⟨rfl, e⟩
            exact (ne_of_lt ij) e.symm
          rw [gv, transvection, Matrix.add_apply, one_apply_eq,
            single_apply_of_ne _ _ _ _ _ this, add_zero]
      have m := h g gU i (le_refl k)
      rw [gv, transvection, add_mulVec, one_mulVec, add_sub_cancel_left, single_mulVec] at m
      simpa using m
    · intro hv h hh
      exact (Shared.uni h.val).mp hh k v hv

lemma claim2 (H : Subgroup (Shared.GLn n F)) (g : Shared.GLn n F) (k : ℕ) (v : Fin n → F) :
    v ∈ W (H.map (MulAut.conj g).toMonoidHom) k ↔ (g⁻¹).val *ᵥ v ∈ W H k := by
  induction k generalizing v with
  | zero =>
    simp only [W, Submodule.mem_bot]
    constructor
    · rintro rfl; rw [mulVec_zero]
    · intro h
      have := congrArg (fun w => g.val *ᵥ w) h
      simpa [mulVec_mulVec] using this
  | succ k ih =>
    have key : ∀ h : Shared.GLn n F,
        (g⁻¹).val *ᵥ ((g * h * g⁻¹).val *ᵥ v - v) =
          h.val *ᵥ ((g⁻¹).val *ᵥ v) - (g⁻¹).val *ᵥ v := by
      intro h
      have e : g⁻¹ * (g * h * g⁻¹) = h * g⁻¹ := by group
      rw [mulVec_sub, mulVec_mulVec, ← Units.val_mul, e, Units.val_mul, ← mulVec_mulVec]
    rw [mem_W_succ, mem_W_succ]
    constructor
    · intro m h hh
      have := (ih _).mp (m _ (Subgroup.mem_map_of_mem (MulAut.conj g).toMonoidHom hh))
      rw [← key]
      exact this
    · rintro m _ ⟨h, hh, rfl⟩
      apply (ih _).mpr
      change (g⁻¹).val *ᵥ ((g * h * g⁻¹).val *ᵥ v - v) ∈ W H k
      rw [key]
      exact m h hh

lemma B_normalises (g : Shared.GLn n F) (hg : g ∈ Shared.B n F) (u : Shared.GLn n F)
    (hu : u ∈ Shared.U n F) : g * u * g⁻¹ ∈ Shared.U n F := by
  change Shared.Uni (g.val * u.val * (g⁻¹).val)
  apply (Shared.uni _).mpr
  intro k v hv
  have hg' : Shared.Upper g.val := hg
  have w := (Shared.upper _).mp (Shared.inv g hg') _ v hv
  have diff := (Shared.uni u.val).mp hu k _ w
  have out := (Shared.upper _).mp hg' k _ diff
  rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, Units.mul_inv, one_mulVec] at out
  exact out

/-- x.grp.linear.gl-and-sl.16.solution -/
theorem glsl16 (n : ℕ) (F : Type*) [Field F] :
    Subgroup.normalizer (Shared.U n F : Set (Shared.GLn n F)) = Shared.B n F ∧
    (∀ k ≤ n, W (Shared.U n F) k = Shared.V n F k) ∧
    (∀ (H : Subgroup (Shared.GLn n F)) (g : Shared.GLn n F) (k : ℕ),
      W (H.map (MulAut.conj g).toMonoidHom) k = (W H k).map g.val.mulVecLin) := by
  refine ⟨?_, claim1, ?_⟩
  · apply le_antisymm
    · intro g hg
      rw [Subgroup.mem_normalizer_iff] at hg
      have e : (Shared.U n F).map (MulAut.conj g).toMonoidHom = Shared.U n F := by
        ext x
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact (hg u).mp hu
        · intro hx
          have ex : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
          exact ⟨g⁻¹ * x * g, (hg _).mpr (by rw [ex]; exact hx), ex⟩
      change Shared.Upper g.val
      apply (Shared.upper _).mpr
      intro k v hv
      by_cases hk : k ≤ n
      · rw [← claim1 k hk] at hv ⊢
        rw [← e, claim2, mulVec_mulVec, Units.inv_mul, one_mulVec]
        exact hv
      · intro i hi
        exact absurd i.isLt (by omega)
    · intro g hg
      rw [Subgroup.mem_normalizer_iff]
      intro u
      refine ⟨B_normalises g hg u, fun h => ?_⟩
      have := B_normalises g⁻¹ ((Shared.B n F).inv_mem hg) _ h
      have ex : g⁻¹ * (g * u * g⁻¹) * g⁻¹⁻¹ = u := by group
      rwa [ex] at this
  · intro H g k
    ext v
    rw [claim2, Submodule.mem_map]
    constructor
    · intro h
      exact ⟨_, h, by rw [mulVecLin_apply, mulVec_mulVec, Units.mul_inv, one_mulVec]⟩
    · rintro ⟨w, hw, rfl⟩
      rwa [mulVecLin_apply, mulVec_mulVec, Units.inv_mul, one_mulVec]

end Sixteen


section IwasawaOne
open DihedralGroup MulAction
open scoped commutatorElement

/-- The symmetries of the pentagon acting on its vertices, numbered by `ZMod 5`. -/
instance pentagon : MulAction (DihedralGroup 5) (ZMod 5) where
  smul g v := match g with
    | .r i => v + i
    | .sr i => -v - i
  one_smul v := by
    change v + 0 = v
    rw [add_zero]
  mul_smul := by
    change ∀ (a b : DihedralGroup 5) (v : ZMod 5), _
    decide +kernel

lemma r_smul (i v : ZMod 5) : (r i : DihedralGroup 5) • v = v + i := rfl
lemma sr_smul (i v : ZMod 5) : (sr i : DihedralGroup 5) • v = -v - i := rfl

lemma mem_stab (v : ZMod 5) (g : DihedralGroup 5) :
    g ∈ stabilizer (DihedralGroup 5) v ↔ g = 1 ∨ g = sr (-2 * v) := by
  rw [mem_stabilizer_iff]
  revert v g
  decide +kernel

lemma mem_R (g : DihedralGroup 5) :
    g ∈ Subgroup.zpowers (r 1 : DihedralGroup 5) ↔ ∃ i, g = r i := by
  rw [Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨(k : ZMod 5), r_one_zpow k⟩
  · rintro ⟨i, rfl⟩
    refine ⟨(i.val : ℤ), ?_⟩
    rw [r_one_zpow]
    simp

lemma card_R : Nat.card (Subgroup.zpowers (r 1 : DihedralGroup 5)) = 5 := by
  rw [Nat.card_zpowers, orderOf_r_one]

lemma normal_classify (H : Subgroup (DihedralGroup 5)) (hH : H.Normal) :
    H = ⊥ ∨ H = Subgroup.zpowers (r 1) ∨ H = ⊤ := by
  by_cases h : ∃ j, (sr j : DihedralGroup 5) ∈ H
  · obtain ⟨j, hj⟩ := h
    right; right
    have refl : ∀ k : ZMod 5, (sr k : DihedralGroup 5) ∈ H := by
      intro k
      have e : ∀ j k : ZMod 5, ∃ g : DihedralGroup 5, g * sr j * g⁻¹ = sr k := by decide +kernel
      obtain ⟨g, hg⟩ := e j k
      rw [← hg]
      exact hH.conj_mem _ hj g
    rw [eq_top_iff]
    rintro (i | i) -
    · have : (sr 0 : DihedralGroup 5) * sr i = r i := by rw [sr_mul_sr, sub_zero]
      rw [← this]
      exact H.mul_mem (refl 0) (refl i)
    · exact refl i
  · have le : H ≤ Subgroup.zpowers (r 1) := by
      rintro (i | i) hg
      · exact (mem_R _).mpr ⟨i, rfl⟩
      · exact absurd ⟨i, hg⟩ h
    have dvd := Subgroup.card_dvd_of_le le
    rw [card_R] at dvd
    rcases (Nat.dvd_prime Nat.prime_five).mp dvd with h1 | h5
    · exact Or.inl (Subgroup.eq_bot_of_card_eq _ h1)
    · exact Or.inr (Or.inl (Subgroup.eq_of_le_of_card_ge le (by rw [card_R, h5])))

/-- x.grp.linear.iwasawa.01.solution -/
theorem iwasawa01 :
    (∀ (i v : ZMod 5), (r i : DihedralGroup 5) • v = v + i ∧
      (sr i : DihedralGroup 5) • v = -v - i) ∧
    (∀ v : ZMod 5,
      (stabilizer (DihedralGroup 5) v : Set (DihedralGroup 5)) = {1, sr (-2 * v)} ∧
      Nat.card (stabilizer (DihedralGroup 5) v) = 2 ∧
      (∀ w, ∃ i : ZMod 5, (r i : DihedralGroup 5) • v = w) ∧
      IsCoatom (stabilizer (DihedralGroup 5) v) ∧
      IsMulCommutative (stabilizer (DihedralGroup 5) v)) ∧
    IsPreprimitive (DihedralGroup 5) (ZMod 5) ∧
    (∀ g : DihedralGroup 5, (∀ v : ZMod 5, g • v = v) → g = 1) ∧
    (∀ (g : DihedralGroup 5) (v : ZMod 5), stabilizer (DihedralGroup 5) (g • v) =
      (stabilizer (DihedralGroup 5) v).map (MulAut.conj g).toMonoidHom) ∧
    Subgroup.closure (⋃ v : ZMod 5,
      (stabilizer (DihedralGroup 5) v : Set (DihedralGroup 5))) = ⊤ ∧
    commutator (DihedralGroup 5) = Subgroup.zpowers (r 1) ∧
    (∀ H : Subgroup (DihedralGroup 5),
      H.Normal ↔ H = ⊥ ∨ H = Subgroup.zpowers (r 1) ∨ H = ⊤) ∧
    Nat.card (⊥ : Subgroup (DihedralGroup 5)) = 1 ∧
    Nat.card (Subgroup.zpowers (r 1 : DihedralGroup 5)) = 5 ∧
    Nat.card (⊤ : Subgroup (DihedralGroup 5)) = 10 := by
  have set_eq : ∀ v : ZMod 5,
      (stabilizer (DihedralGroup 5) v : Set (DihedralGroup 5)) = {1, sr (-2 * v)} := by
    intro v
    ext g
    exact mem_stab v g
  have card2 : ∀ v : ZMod 5, Nat.card (stabilizer (DihedralGroup 5) v) = 2 := by
    intro v
    have ne : (1 : DihedralGroup 5) ≠ sr (-2 * v) := by
      rw [one_def]
      exact fun h => by cases h
    rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, set_eq, Set.ncard_pair ne]
  have trans : ∀ v w : ZMod 5, ∃ i : ZMod 5, (r i : DihedralGroup 5) • v = w :=
    fun v w => ⟨w - v, by rw [r_smul, add_sub_cancel]⟩
  have pre_t : IsPretransitive (DihedralGroup 5) (ZMod 5) :=
    ⟨fun v w => let ⟨i, hi⟩ := trans v w; ⟨_, hi⟩⟩
  have prim : IsPreprimitive (DihedralGroup 5) (ZMod 5) :=
    IsPreprimitive.of_prime_card (by rw [Nat.card_zmod]; exact Nat.prime_five)
  have : Fact (1 < 5) := ⟨by norm_num⟩
  have coatom : ∀ v : ZMod 5, IsCoatom (stabilizer (DihedralGroup 5) v) :=
    fun v => IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive (DihedralGroup 5) v
  have faithful : ∀ g : DihedralGroup 5, (∀ v : ZMod 5, g • v = v) → g = 1 := by decide +kernel
  have gen : Subgroup.closure (⋃ v : ZMod 5,
      (stabilizer (DihedralGroup 5) v : Set (DihedralGroup 5))) = ⊤ := by
    rw [eq_top_iff]
    have refl : ∀ k : ZMod 5, (sr k : DihedralGroup 5) ∈ Subgroup.closure (⋃ v : ZMod 5,
        (stabilizer (DihedralGroup 5) v : Set (DihedralGroup 5))) := by
      intro k
      apply Subgroup.subset_closure
      have e : ∀ k : ZMod 5, ∃ v : ZMod 5, -v - k = v := by decide
      obtain ⟨v, hv⟩ := e k
      exact Set.mem_iUnion.mpr ⟨v, hv⟩
    rintro (i | i) -
    · have : (sr 0 : DihedralGroup 5) * sr i = r i := by rw [sr_mul_sr, sub_zero]
      rw [← this]
      exact Subgroup.mul_mem _ (refl 0) (refl i)
    · exact refl i
  have nc : ∀ H : Subgroup (DihedralGroup 5),
      H.Normal ↔ H = ⊥ ∨ H = Subgroup.zpowers (r 1) ∨ H = ⊤ := by
    intro H
    refine ⟨normal_classify H, ?_⟩
    rintro (rfl | rfl | rfl)
    · infer_instance
    · refine ⟨fun x hx g => ?_⟩
      obtain ⟨i, rfl⟩ := (mem_R _).mp hx
      apply (mem_R _).mpr
      have e : ∀ (i : ZMod 5) (g : DihedralGroup 5), ∃ j, g * r i * g⁻¹ = r j := by decide +kernel
      exact e i g
    · infer_instance
  have comm : commutator (DihedralGroup 5) = Subgroup.zpowers (r 1) := by
    rcases (nc _).mp (inferInstance : (commutator (DihedralGroup 5)).Normal) with h | h | h
    · have c : (⁅(sr 0 : DihedralGroup 5), r 1⁆) ∈ commutator (DihedralGroup 5) := by
        rw [commutator_def]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      rw [h, Subgroup.mem_bot] at c
      exact absurd c (by decide +kernel)
    · exact h
    · have le : commutator (DihedralGroup 5) ≤ Subgroup.zpowers (r 1) := by
        rw [commutator_def, Subgroup.commutator_le]
        intro a _ b _
        apply (mem_R _).mpr
        have e : ∀ a b : DihedralGroup 5, ∃ j, a * b * a⁻¹ * b⁻¹ = r j := by decide +kernel
        exact e a b
      rw [h] at le
      obtain ⟨i, hi⟩ := (mem_R _).mp (le (Subgroup.mem_top (sr 0)))
      cases hi
  refine ⟨fun i v => ⟨r_smul i v, sr_smul i v⟩, fun v => ⟨set_eq v, card2 v, trans v, coatom v, ?_⟩,
    prim, faithful, fun g v => stabilizer_smul_eq_stabilizer_map_conj g v, gen, comm, nc,
    Subgroup.card_bot, card_R, ?_⟩
  · refine ⟨⟨fun a b => Subtype.ext ?_⟩⟩
    have ha := (mem_stab v a.val).mp a.2
    have hb := (mem_stab v b.val).mp b.2
    change a.val * b.val = b.val * a.val
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]
  · rw [Subgroup.card_top, DihedralGroup.nat_card]

end IwasawaOne


section IwasawaTwo
open Equiv Equiv.Perm

abbrev A5 := alternatingGroup (Fin 5)

def va : A5 := ⟨swap 0 1 * swap 2 3, by rw [mem_alternatingGroup]; decide⟩
def vb : A5 := ⟨swap 0 2 * swap 1 3, by rw [mem_alternatingGroup]; decide⟩
def vc : A5 := ⟨swap 0 3 * swap 1 2, by rw [mem_alternatingGroup]; decide⟩
def cyc : A5 := ⟨finRotate 5, by rw [mem_alternatingGroup]; decide⟩

def Vf : Finset A5 := {1, va, vb, vc}

def V : Subgroup A5 where
  carrier := Vf
  one_mem' := by change (1 : A5) ∈ Vf; decide
  mul_mem' := by
    have h : ∀ a ∈ Vf, ∀ b ∈ Vf, a * b ∈ Vf := by decide +kernel
    intro a b ha hb
    exact h a ha b hb
  inv_mem' := by
    have h : ∀ a ∈ Vf, a⁻¹ ∈ Vf := by decide +kernel
    intro a ha
    exact h a ha

def P : Subgroup A5 := Subgroup.zpowers cyc

def Pf : Finset A5 := {1, cyc, cyc ^ 2, cyc ^ 3, cyc ^ 4}

lemma zpowers_five (x : A5) (h5 : x ^ 5 = 1) (h1 : x ≠ 1) :
    (Subgroup.zpowers x : Set A5) = ({1, x, x ^ 2, x ^ 3, x ^ 4} : Finset A5) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have o : orderOf x = 5 := orderOf_eq_prime h5 h1
  ext y
  have fin : IsOfFinOrder x := isOfFinOrder_of_finite x
  rw [SetLike.mem_coe, ← fin.mem_powers_iff_mem_zpowers, fin.mem_powers_iff_mem_range_orderOf, o]
  simp [Finset.range_add_one]
  tauto

lemma cyc_five : cyc ^ 5 = 1 := by decide +kernel
lemma cyc_ne : cyc ≠ 1 := by decide +kernel

lemma coe_P : (P : Set A5) = (Pf : Set A5) := zpowers_five cyc cyc_five cyc_ne

def cf (S : Finset A5) (g : A5) : Finset A5 := S.image fun x => g * x * g⁻¹

lemma coe_conj (H : Subgroup A5) (S : Finset A5) (h : (H : Set A5) = S) (g : A5) :
    ((H.map (MulAut.conj g).toMonoidHom : Subgroup A5) : Set A5) = (cf S g : Set A5) := by
  rw [Subgroup.coe_map, h, cf, Finset.coe_image]
  rfl

lemma ncard_conj (H : Subgroup A5) (S : Finset A5) (h : (H : Set A5) = S) :
    (Set.range fun g : A5 => H.map (MulAut.conj g).toMonoidHom).ncard =
      (Finset.univ.image (cf S)).card := by
  have e : (fun K : Subgroup A5 => (K : Set A5)) ''
      (Set.range fun g : A5 => H.map (MulAut.conj g).toMonoidHom) =
      (fun T : Finset A5 => (T : Set A5)) '' (Finset.univ.image (cf S) : Set (Finset A5)) := by
    rw [← Set.range_comp, Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp]
    exact congrArg Set.range (funext fun g => coe_conj H S h g)
  have := congrArg Set.ncard e
  rw [Set.ncard_image_of_injective _ SetLike.coe_injective,
    Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset] at this
  exact this

lemma union_conj (H : Subgroup A5) (S : Finset A5) (h : (H : Set A5) = S) :
    (⋃ g : A5, ((H.map (MulAut.conj g).toMonoidHom : Subgroup A5) : Set A5)) =
      (Finset.univ.biUnion (cf S) : Set A5) := by
  rw [Finset.coe_biUnion]
  simp only [coe_conj H S h, Finset.coe_univ, Set.mem_univ, Set.iUnion_true]

lemma V_count : (Finset.univ.image (cf Vf)).card = 5 := by decide +kernel
lemma V_union : Finset.univ.biUnion (cf Vf) = Finset.univ.filter fun x : A5 => x ^ 2 = 1 := by
  decide +kernel
lemma V_union_card : (Finset.univ.filter fun x : A5 => x ^ 2 = 1).card = 16 := by decide +kernel
lemma P_count : (Finset.univ.image (cf Pf)).card = 6 := by decide +kernel
lemma P_union : Finset.univ.biUnion (cf Pf) = Finset.univ.filter fun x : A5 => x ^ 5 = 1 := by
  decide +kernel
lemma P_union_card : (Finset.univ.filter fun x : A5 => x ^ 5 = 1).card = 25 := by decide +kernel
lemma five_conj : ∀ x : A5, x ^ 5 = 1 → x ≠ 1 →
    ∃ g : A5, cf Pf g = {1, x, x ^ 2, x ^ 3, x ^ 4} := by decide +kernel
lemma five_count : (Finset.univ.filter fun σ : Perm (Fin 5) => σ ^ 5 = 1 ∧ σ ≠ 1).card = 24 := by
  decide +kernel
lemma five_even : ∀ σ : Perm (Fin 5), σ ^ 5 = 1 → sign σ = 1 := by decide +kernel

def dcyc : A5 := ⟨cycleOf (swap 0 4 * swap 4 3 * swap 3 1 * swap 1 2) 0, by
  rw [mem_alternatingGroup]; decide +kernel⟩

lemma without_simplicity :
    ((dcyc : Perm (Fin 5)) 0 = 4 ∧ (dcyc : Perm (Fin 5)) 4 = 3 ∧ (dcyc : Perm (Fin 5)) 3 = 1 ∧
      (dcyc : Perm (Fin 5)) 1 = 2 ∧ (dcyc : Perm (Fin 5)) 2 = 0) ∧ dcyc ^ 5 = 1 ∧
    (((cyc * dcyc : A5) : Perm (Fin 5)) = swap 1 3 * swap 3 2) ∧
    (∀ x y : A5, x ^ 3 = 1 → x ≠ 1 → y ^ 3 = 1 → y ≠ 1 → ∃ g : A5, g * x * g⁻¹ = y) ∧
    Subgroup.closure {σ : Perm (Fin 5) | σ.IsThreeCycle} = alternatingGroup (Fin 5) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    closure_three_cycles_eq_alternating⟩

lemma five_conj_sym (σ τ : Perm (Fin 5)) (s5 : σ ^ 5 = 1) (s1 : σ ≠ 1) (t5 : τ ^ 5 = 1)
    (t1 : τ ≠ 1) : IsConj σ τ := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have cy : ∀ x : Perm (Fin 5), x ^ 5 = 1 → x ≠ 1 → x.IsCycle ∧ x.supportFinset.card = 5 := by
    intro x h5 h1
    have o : orderOf x = 5 := orderOf_eq_prime h5 h1
    have c : x.IsCycle := isCycle_of_prime_order'' (by simpa using Nat.prime_five) (by simpa using o)
    exact ⟨c, c.orderOf.symm.trans o⟩
  exact (cy σ s5 s1).1.isConj (cy τ t5 t1).1 ((cy σ s5 s1).2.trans (cy τ t5 t1).2.symm)

lemma V_family : Finset.univ.image (cf Vf) =
    Finset.univ.image fun j : Fin 5 => Finset.univ.filter fun x : A5 =>
      x ^ 2 = 1 ∧ (x : Perm (Fin 5)) j = j := by decide +kernel

lemma rho : sign (swap 1 2 * swap 2 4 * swap 4 3 : Perm (Fin 5)) = -1 ∧
    (swap 1 2 * swap 2 4 * swap 4 3) * finRotate 5 * (swap 1 2 * swap 2 4 * swap 4 3)⁻¹ =
      finRotate 5 ^ 2 := by decide +kernel

/-- x.grp.linear.iwasawa.02.solution -/
theorem iwasawa02 :
    ((V : Set A5) = {1, va, vb, vc}) ∧ P = Subgroup.zpowers cyc ∧
    (Set.range fun g : A5 => V.map (MulAut.conj g).toMonoidHom).ncard = 5 ∧
    (⋃ g : A5, ((V.map (MulAut.conj g).toMonoidHom : Subgroup A5) : Set A5)) = {x | x ^ 2 = 1} ∧
    {x : A5 | x ^ 2 = 1}.ncard = 16 ∧
    (Set.range fun g : A5 => P.map (MulAut.conj g).toMonoidHom).ncard = 6 ∧
    (⋃ g : A5, ((P.map (MulAut.conj g).toMonoidHom : Subgroup A5) : Set A5)) = {x | x ^ 5 = 1} ∧
    {x : A5 | x ^ 5 = 1}.ncard = 25 ∧
    {H : Subgroup A5 | Nat.card H = 5} =
      (Set.range fun g : A5 => P.map (MulAut.conj g).toMonoidHom) ∧
    (∀ H K : Subgroup A5, Nat.card H = 5 → Nat.card K = 5 → H ≠ K → H ⊓ K = ⊥) ∧
    {σ : Perm (Fin 5) | σ ^ 5 = 1 ∧ σ ≠ 1}.ncard = 24 ∧
    (∀ σ : Perm (Fin 5), σ ^ 5 = 1 → sign σ = 1) ∧
    Subgroup.closure (⋃ g : A5, ((P.map (MulAut.conj g).toMonoidHom : Subgroup A5) : Set A5)) = ⊤ ∧
    (Set.range fun g : A5 => ((V.map (MulAut.conj g).toMonoidHom : Subgroup A5) : Set A5)) =
      (Set.range fun j : Fin 5 => {x : A5 | x ^ 2 = 1 ∧ (x : Perm (Fin 5)) j = j}) ∧
    (∀ H : Subgroup A5, Nat.card H = 5 → ∀ x ∈ H, x ≠ 1 → Subgroup.zpowers x = H) ∧
    (∀ σ τ : Perm (Fin 5), σ ^ 5 = 1 → σ ≠ 1 → τ ^ 5 = 1 → τ ≠ 1 → IsConj σ τ) ∧
    (sign (swap 1 2 * swap 2 4 * swap 4 3 : Perm (Fin 5)) = -1 ∧
      (swap 1 2 * swap 2 4 * swap 4 3) * finRotate 5 * (swap 1 2 * swap 2 4 * swap 4 3)⁻¹ =
        finRotate 5 ^ 2) ∧
    (((dcyc : Perm (Fin 5)) 0 = 4 ∧ (dcyc : Perm (Fin 5)) 4 = 3 ∧ (dcyc : Perm (Fin 5)) 3 = 1 ∧
      (dcyc : Perm (Fin 5)) 1 = 2 ∧ (dcyc : Perm (Fin 5)) 2 = 0) ∧ dcyc ^ 5 = 1 ∧
      (((cyc * dcyc : A5) : Perm (Fin 5)) = swap 1 3 * swap 3 2) ∧
      (∀ x y : A5, x ^ 3 = 1 → x ≠ 1 → y ^ 3 = 1 → y ≠ 1 → ∃ g : A5, g * x * g⁻¹ = y) ∧
      Subgroup.closure {σ : Perm (Fin 5) | σ.IsThreeCycle} = alternatingGroup (Fin 5)) ∧
    cyc * dcyc ∈ Subgroup.closure
      (⋃ g : A5, ((P.map (MulAut.conj g).toMonoidHom : Subgroup A5) : Set A5)) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have cV : (V : Set A5) = (Vf : Set A5) := rfl
  have sq : (⋃ g : A5, ((V.map (MulAut.conj g).toMonoidHom : Subgroup A5) : Set A5))
      = {x : A5 | x ^ 2 = 1} := by
    rw [union_conj V Vf cV, V_union, Finset.coe_filter_univ]
  have fi : (⋃ g : A5, ((P.map (MulAut.conj g).toMonoidHom : Subgroup A5) : Set A5))
      = {x : A5 | x ^ 5 = 1} := by
    rw [union_conj P Pf coe_P, P_union, Finset.coe_filter_univ]
  have Pcard : Nat.card P = 5 := by
    rw [P, Nat.card_zpowers, orderOf_eq_prime cyc_five cyc_ne]
  have conj_card : ∀ g : A5, Nat.card (P.map (MulAut.conj g).toMonoidHom : Subgroup A5) = 5 := by
    intro g
    exact (Nat.card_congr
      (P.equivMapOfInjective _ (MulAut.conj g).injective).toEquiv).symm.trans Pcard
  refine ⟨by simp [V, Vf], rfl, by rw [ncard_conj V Vf cV, V_count], sq, ?_,
    by rw [ncard_conj P Pf coe_P, P_count], fi, ?_, ?_, ?_, ?_, five_even, ?top, ?fam, ?gen,
    five_conj_sym, rho, without_simplicity, ?mem⟩
  case fam =>
    have e1 : (Set.range fun g : A5 => ((V.map (MulAut.conj g).toMonoidHom : Subgroup A5) : Set A5))
        = (fun T : Finset A5 => (T : Set A5)) '' (Finset.univ.image (cf Vf) : Set (Finset A5)) := by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp]
      exact congrArg Set.range (funext fun g => coe_conj V Vf cV g)
    rw [e1, V_family, Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp]
    exact congrArg Set.range (funext fun j => Finset.coe_filter_univ _)
  case gen =>
    intro H hH x hx x1
    have x5 : x ^ 5 = 1 := by
      have := pow_card_eq_one' (G := H) (x := ⟨x, hx⟩)
      rw [hH] at this
      simpa using congrArg Subtype.val this
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hx)
    rw [Nat.card_zpowers, orderOf_eq_prime x5 x1]
    exact le_of_eq hH
  case mem =>
    apply Subgroup.mul_mem <;> apply Subgroup.subset_closure <;> rw [fi]
    · exact cyc_five
    · exact without_simplicity.2.1
  · rw [← V_union_card, ← Set.ncard_coe_finset, Finset.coe_filter_univ]
  · rw [← P_union_card, ← Set.ncard_coe_finset, Finset.coe_filter_univ]
  · ext H
    constructor
    · intro hH
      have nb : H ≠ ⊥ := by
        rintro rfl
        change Nat.card (⊥ : Subgroup A5) = 5 at hH
        rw [Subgroup.card_bot] at hH
        omega
      obtain ⟨x, hx, x1⟩ := H.bot_or_exists_ne_one.resolve_left nb
      have x5 : x ^ 5 = 1 := by
        have := pow_card_eq_one' (G := H) (x := ⟨x, hx⟩)
        rw [show Nat.card H = 5 from hH] at this
        simpa using congrArg Subtype.val this
      have zx : Subgroup.zpowers x = H := by
        apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hx)
        rw [Nat.card_zpowers, orderOf_eq_prime x5 x1]
        exact le_of_eq hH
      obtain ⟨g, hg⟩ := five_conj x x5 x1
      refine ⟨g, SetLike.coe_injective ?_⟩
      change ((P.map (MulAut.conj g).toMonoidHom : Subgroup A5) : Set A5) = H
      rw [coe_conj P Pf coe_P, hg]
      exact (zpowers_five x x5 x1).symm.trans (congrArg (fun L : Subgroup A5 => (L : Set A5)) zx)
    · rintro ⟨g, rfl⟩
      exact conj_card g
  · intro H K hH hK ne
    have d : Nat.card (H ⊓ K : Subgroup A5) ∣ 5 := 
      (Subgroup.card_dvd_of_le (inf_le_left : H ⊓ K ≤ H)).trans (dvd_of_eq hH)
    rcases (Nat.dvd_prime Nat.prime_five).mp d with h | h
    · exact Subgroup.eq_bot_of_card_eq _ h
    · have e1 : H ⊓ K = H := Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [h, hH])
      have e2 : H ⊓ K = K := Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [h, hK])
      exact absurd (e1.symm.trans e2) ne
  · rw [← five_count, ← Set.ncard_coe_finset, Finset.coe_filter_univ]
  · rw [fi]
    have simple : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)
    have nrm : (Subgroup.closure {x : A5 | x ^ 5 = 1}).Normal := by
      have : Subgroup.normalClosure {x : A5 | x ^ 5 = 1} =
          Subgroup.closure {x : A5 | x ^ 5 = 1} := by
        apply le_antisymm
        · apply (Subgroup.closure_le _).mpr
          intro y hy
          obtain ⟨x, hx, hxy⟩ := Group.mem_conjugatesOfSet_iff.mp hy
          obtain ⟨c, rfl⟩ := isConj_iff.mp hxy
          apply Subgroup.subset_closure
          change (c * x * c⁻¹) ^ 5 = 1
          rw [conj_pow, show x ^ 5 = 1 from hx, mul_one, mul_inv_cancel]
        · exact Subgroup.closure_le_normalClosure
      rw [← this]
      infer_instance
    rcases nrm.eq_bot_or_eq_top with h | h
    · have : cyc ∈ Subgroup.closure {x : A5 | x ^ 5 = 1} := Subgroup.subset_closure cyc_five
      rw [h, Subgroup.mem_bot] at this
      exact absurd this cyc_ne
    · exact h

end IwasawaTwo

section IwasawaThree
open Equiv Equiv.Perm MulAction

def tt : A5 := ⟨swap 1 4 * swap 2 3, by rw [mem_alternatingGroup]; decide⟩

def Df : Finset A5 := Pf ∪ Pf.image (tt * ·)

def D : Subgroup A5 where
  carrier := Df
  one_mem' := by change (1 : A5) ∈ Df; decide +kernel
  mul_mem' := by
    have h : ∀ a ∈ Df, ∀ b ∈ Df, a * b ∈ Df := by decide +kernel
    intro a b ha hb
    exact h a ha b hb
  inv_mem' := by
    have h : ∀ a ∈ Df, a⁻¹ ∈ Df := by decide +kernel
    intro a ha
    exact h a ha

lemma simple_regular (G : Type*) [Group G] [IsSimpleGroup G] (h : ¬ (Nat.card G).Prime) :
    ¬ IsPreprimitive G G := by
  intro pr
  have st : stabilizer G (1 : G) = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    rw [mem_stabilizer_iff, smul_eq_mul, mul_one] at hg
    exact hg
  have co := IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive G (1 : G)
  rw [st] at co
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  have top : Subgroup.zpowers x = ⊤ :=
    co.2 _ (bot_lt_iff_ne_bot.mpr (Subgroup.zpowers_ne_bot.mpr hx))
  have cyc : IsCyclic G := ⟨x, fun y => by
    change y ∈ Subgroup.zpowers x
    rw [top]; trivial⟩
  let : CommGroup G := IsCyclic.commGroup
  exact h IsSimpleGroup.prime_card

lemma primitive_is_cosets (G X : Type*) [Group G] [MulAction G X] [IsPreprimitive G X]
    [Nontrivial X] (a : X) : IsCoatom (stabilizer G a) ∧
      ∃ e : G ⧸ stabilizer G a ≃ X, ∀ (g : G) (q : G ⧸ stabilizer G a), e (g • q) = g • e q := by
  refine ⟨IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive G a, ?_⟩
  refine ⟨Equiv.ofBijective (ofQuotientStabilizer G a)
    ⟨injective_ofQuotientStabilizer G a, fun y => ?_⟩, fun g q => ?_⟩
  · obtain ⟨g, hg⟩ := exists_smul_eq G a y
    exact ⟨(g : G ⧸ stabilizer G a), hg⟩
  · exact ofQuotientStabilizer_smul G a g q

lemma cosets_primitive (G : Type*) [Group G] (M : Subgroup G) (h : IsCoatom M) :
    IsPreprimitive G (G ⧸ M) := by
  have : Nontrivial (G ⧸ M) := by
    obtain ⟨g, -, hg⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr h.1)
    refine ⟨⟨((1 : G) : G ⧸ M), (g : G ⧸ M), fun e => hg ?_⟩⟩
    simpa using QuotientGroup.eq.mp e
  rw [← isCoatom_stabilizer_iff_preprimitive G ((1 : G) : G ⧸ M), stabilizer_quotient]
  exact h

/-- x.grp.linear.iwasawa.03.solution -/
theorem iwasawa03 :
    (¬ ∀ (G : Type) [Group G] [IsSimpleGroup G] (X : Type) [MulAction G X]
      [IsPretransitive G X] [Nontrivial X], IsPreprimitive G X) ∧
    (IsSimpleGroup A5 ∧ Nat.card (A5 ⧸ P) = 12 ∧ IsPretransitive A5 (A5 ⧸ P) ∧
      stabilizer A5 ((1 : A5) : A5 ⧸ P) = P ∧ tt * cyc * tt⁻¹ = cyc⁻¹ ∧
      (D : Set A5) = (P : Set A5) ∪ (tt * ·) '' (P : Set A5) ∧ Nat.card D = 10 ∧
      P < D ∧ D < ⊤ ∧ ¬ IsPreprimitive A5 (A5 ⧸ P) ∧
      IsBlock A5 ({((1 : A5) : A5 ⧸ P), (tt : A5 ⧸ P)} : Set (A5 ⧸ P)) ∧
      ({((1 : A5) : A5 ⧸ P), (tt : A5 ⧸ P)} : Set (A5 ⧸ P)).ncard = 2) ∧
    (∀ (G : Type) [Group G] [IsSimpleGroup G], ¬ (Nat.card G).Prime →
      Nontrivial G ∧ (∀ x : G, stabilizer G x = ⊥) ∧ ¬ IsCoatom (⊥ : Subgroup G) ∧
      ¬ IsPreprimitive G G) ∧
    (∀ (G X : Type) [Group G] [IsSimpleGroup G] [MulAction G X] [IsPreprimitive G X]
      [Nontrivial X] (a : X), IsCoatom (stabilizer G a) ∧
      ∃ e : G ⧸ stabilizer G a ≃ X, ∀ (g : G) (q : G ⧸ stabilizer G a), e (g • q) = g • e q) ∧
    (∀ (G : Type) [Group G] [IsSimpleGroup G] (M : Subgroup G), IsCoatom M →
      IsPreprimitive G (G ⧸ M)) := by
  have simple : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)
  have Pcard : Nat.card P = 5 := by
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    rw [P, Nat.card_zpowers, orderOf_eq_prime cyc_five cyc_ne]
  have A5card : Nat.card A5 = 60 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have idx : Nat.card (A5 ⧸ P) = 12 := by
    have := Subgroup.card_eq_card_quotient_mul_card_subgroup P
    rw [A5card, Pcard] at this
    omega
  have nt : Nontrivial (A5 ⧸ P) :=
    Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have st : stabilizer A5 ((1 : A5) : A5 ⧸ P) = P := stabilizer_quotient P
  have Dset : (D : Set A5) = (P : Set A5) ∪ (tt * ·) '' (P : Set A5) := by
    rw [coe_P, ← Finset.coe_image, ← Finset.coe_union]
    rfl
  have Dcard : Nat.card D = 10 := by
    have : Nat.card D = Df.card := by
      rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq]
      exact Set.ncard_coe_finset Df
    rw [this]; decide +kernel
  have PD : P < D := by
    refine lt_of_le_of_ne (fun x hx => ?_) (fun e => ?_)
    · change x ∈ (D : Set A5)
      rw [Dset]; exact Or.inl hx
    · rw [e, Dcard] at Pcard
      omega
  have Dtop : D < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun e => ?_
    rw [e, Subgroup.card_top, A5card] at Dcard
    omega
  have npr : ¬ IsPreprimitive A5 (A5 ⧸ P) := by
    intro h
    have co := IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive A5 ((1 : A5) : A5 ⧸ P)
    rw [st] at co
    exact (ne_of_lt Dtop) (co.2 D PD)
  have ttP : tt ∉ P := by
    intro h
    change tt ∈ (P : Set A5) at h
    rw [coe_P] at h
    revert h
    rw [Finset.mem_coe]
    decide +kernel
  have ne : ((1 : A5) : A5 ⧸ P) ≠ (tt : A5 ⧸ P) := by
    intro e
    apply ttP
    simpa using QuotientGroup.eq.mp e
  have orb : orbit D ((1 : A5) : A5 ⧸ P) = {((1 : A5) : A5 ⧸ P), (tt : A5 ⧸ P)} := by
    have act : ∀ d : A5, d • ((1 : A5) : A5 ⧸ P) = (d : A5 ⧸ P) := fun d => by
      rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
    ext q
    constructor
    · rintro ⟨⟨d, hd⟩, rfl⟩
      change d • ((1 : A5) : A5 ⧸ P) ∈ _
      rw [act]
      change d ∈ (D : Set A5) at hd
      rw [Dset] at hd
      rcases hd with hd | ⟨p, hp, rfl⟩
      · left
        exact (QuotientGroup.eq.mpr (by simpa using hd)).symm
      · right
        exact QuotientGroup.mk_mul_of_mem tt hp
    · rintro (rfl | rfl)
      · exact mem_orbit_self _
      · have : tt ∈ D := by
          change tt ∈ Df
          decide +kernel
        exact ⟨⟨tt, this⟩, act tt⟩
  have blk : IsBlock A5 ({((1 : A5) : A5 ⧸ P), (tt : A5 ⧸ P)} : Set (A5 ⧸ P)) := by
    rw [← orb]
    exact IsBlock.of_orbit (by rw [st]; exact PD.le)
  refine ⟨?_, ⟨simple, idx, inferInstance, st, by decide +kernel, Dset, Dcard, PD, Dtop, npr, blk,
    Set.ncard_pair ne⟩, ?_, ?_, ?_⟩
  · intro h
    exact npr (h A5 (A5 ⧸ P))
  · intro G _ _ hp
    have free : ∀ x : G, stabilizer G x = ⊥ := by
      intro x
      rw [eq_bot_iff]
      intro g hg
      rw [mem_stabilizer_iff, smul_eq_mul] at hg
      exact mul_eq_right.mp hg
    have np := simple_regular G hp
    refine ⟨inferInstance, free, fun co => np ?_, np⟩
    rw [← isCoatom_stabilizer_iff_preprimitive G (1 : G), free]
    exact co
  · intro G X _ _ _ _ _ a
    exact primitive_is_cosets G X a
  · intro G _ _ M hM
    exact cosets_primitive G M hM

end IwasawaThree

section IwasawaFour
open Equiv Equiv.Perm MulAction
open scoped Pointwise

abbrev A4 := alternatingGroup (Fin 4)

def Kf : Finset A4 :=
  {1, ⟨swap 0 1 * swap 2 3, by rw [mem_alternatingGroup]; decide⟩,
    ⟨swap 0 2 * swap 1 3, by rw [mem_alternatingGroup]; decide⟩,
    ⟨swap 0 3 * swap 1 2, by rw [mem_alternatingGroup]; decide⟩}

def K : Subgroup A4 where
  carrier := Kf
  one_mem' := by change (1 : A4) ∈ Kf; decide +kernel
  mul_mem' := by
    have h : ∀ a ∈ Kf, ∀ b ∈ Kf, a * b ∈ Kf := by decide +kernel
    intro a b ha hb
    exact h a ha b hb
  inv_mem' := by
    have h : ∀ a ∈ Kf, a⁻¹ ∈ Kf := by decide +kernel
    intro a ha
    exact h a ha

/-- x.grp.linear.iwasawa.04.solution -/
theorem iwasawa04 :
    (¬ ∀ (G X : Type) [Group G] [MulAction G X] [IsPreprimitive G X] (N : Subgroup G) [N.Normal]
      [IsPretransitive N X], IsPreprimitive N X) ∧
    ((∀ a b c d : Fin 4, a ≠ b → c ≠ d → ∃ σ : A4, σ • a = c ∧ σ • b = d) ∧
      IsPreprimitive A4 (Fin 4) ∧ K.Normal ∧ Nat.card K = 4 ∧
      (∀ x : Fin 4, ∃ k : K, k • (0 : Fin 4) = x) ∧ IsPretransitive K (Fin 4) ∧
      IsBlock K ({0, 1} : Set (Fin 4)) ∧ ¬ IsPreprimitive K (Fin 4)) ∧
    (∀ (G X : Type) [Group G] [MulAction G X] [IsPretransitive G X],
      Nat.card X = 2 ∨ Nat.card X = 3 → IsPreprimitive G X) := by
  have two : ∀ a b c d : Fin 4, a ≠ b → c ≠ d → ∃ σ : A4, σ • a = c ∧ σ • b = d := by
    decide +kernel
  have pt : IsPretransitive A4 (Fin 4) := by
    refine ⟨fun a c => ?_⟩
    have e : ∀ a : Fin 4, ∃ b, a ≠ b := by decide
    obtain ⟨b, hb⟩ := e a
    obtain ⟨d, hd⟩ := e c
    obtain ⟨σ, h, -⟩ := two a b c d hb hd
    exact ⟨σ, h⟩
  have prim : IsPreprimitive A4 (Fin 4) := by
    apply isPreprimitive_of_is_two_pretransitive
    rw [is_two_pretransitive_iff]
    intro a b c d h h'
    exact two a b c d h h'
  have nrm : K.Normal := by
    refine ⟨fun x hx g => ?_⟩
    have h : ∀ x ∈ Kf, ∀ g : A4, g * x * g⁻¹ ∈ Kf := by decide +kernel
    exact h x hx g
  have Kc : Nat.card K = 4 := by
    have : Nat.card K = Kf.card := by
      rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq]
      exact Set.ncard_coe_finset Kf
    rw [this]; decide +kernel
  have orb : ∀ a x : Fin 4, ∃ k ∈ Kf, k • a = x := by decide +kernel
  have Kt : IsPretransitive K (Fin 4) := ⟨fun a x => by
    obtain ⟨k, hk, e⟩ := orb a x
    exact ⟨⟨k, hk⟩, e⟩⟩
  have blk : IsBlock K ({0, 1} : Set (Fin 4)) := by
    rw [isBlock_iff_smul_eq_or_disjoint]
    have h : ∀ k ∈ Kf, ({0, 1} : Finset (Fin 4)).image (fun x => k • x) = {0, 1} ∨
        Disjoint (({0, 1} : Finset (Fin 4)).image (fun x => k • x)) {0, 1} := by decide +kernel
    rintro ⟨k, hk⟩
    have c : (⟨k, hk⟩ : K) • ({0, 1} : Set (Fin 4)) =
        (({0, 1} : Finset (Fin 4)).image (fun x => k • x) : Set (Fin 4)) := by
      rw [Finset.coe_image, Finset.coe_pair]
      rfl
    have c' : ({0, 1} : Set (Fin 4)) = (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := by
      rw [Finset.coe_pair]
    rw [c]
    conv => enter [1, 2]; rw [c']
    conv => enter [2, 2]; rw [c']
    rw [Finset.coe_inj, Finset.disjoint_coe]
    exact h k hk
  have np : ¬ IsPreprimitive K (Fin 4) := by
    intro h
    rcases h.isTrivialBlock_of_isBlock blk with s | t
    · have : (0 : Fin 4) = 1 := s (by simp) (by simp)
      exact absurd this (by decide)
    · have : (2 : Fin 4) ∈ ({0, 1} : Set (Fin 4)) := t ▸ Set.mem_univ _
      rcases this with h | h
      · exact absurd h (by decide)
      · exact absurd (Set.mem_singleton_iff.mp h) (by decide)
  refine ⟨fun h => np (h A4 (Fin 4) K), ⟨two, prim, nrm, Kc,
    fun x => let ⟨k, hk, e⟩ := orb 0 x; ⟨⟨k, hk⟩, e⟩, Kt, blk, np⟩, ?_⟩
  intro G X _ _ _ h
  apply IsPreprimitive.of_prime_card (G := G)
  rcases h with h | h <;> rw [h]
  · exact Nat.prime_two
  · exact Nat.prime_three

end IwasawaFour

end Arche.Lessons.Sol.L4.B24
