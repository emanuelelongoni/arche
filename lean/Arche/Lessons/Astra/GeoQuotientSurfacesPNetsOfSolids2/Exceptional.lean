import Mathlib

/-! Steps 3–4 of three-invariants. Combining the three character factors
before reducing modulo 2π avoids choosing a primitive third root by name. -/

namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids2.Exceptional

open MvPolynomial
noncomputable section

abbrev Form := MvPolynomial (Fin 2) ℂ
def phase (m d : ℕ) := Complex.exp (-(Real.pi * Complex.I / m) * d)

/-- At a pole generator of index m, the exponents x,y,z are the orbit
degrees with two subtracted at the orbit of that pole. -/
def test (m x y z a b c : ℕ) :=
  phase m x ^ a * phase m y ^ b * phase m z ^ c = 1

def passes (N n a b c : ℕ) :=
  test 2 (N/2 - 2) (N/3) (N/n) a b c ∧
  test 3 (N/2) (N/3 - 2) (N/n) a b c ∧
  test n (N/2) (N/3) (N/n - 2) a b c

/-- The cited orbit-form facts in three-orbit coordinates. The span
statement collects the homogeneous components of an invariant. As the
forms are eigenvectors, checking one generator from each orbit suffices
by the conjugacy and power description in poles. -/
structure Data (N n : ℕ) (S : Subalgebra ℂ Form) (F G H : Form) : Prop where
  homF : F.IsHomogeneous (N/2)
  homG : G.IsHomogeneous (N/3)
  homH : H.IsHomogeneous (N/n)
  rel : F^2 + G^3 + H^n = 0
  invariant : ∀ a b c : ℕ, F^a * G^b * H^c ∈ S ↔ passes N n a b c
  span : S.toSubmodule ≤ Submodule.span ℂ
    {p : Form | p ∈ S ∧ ∃ a b c : ℕ, p = F^a * G^b * H^c}

lemma check_test (m x y z a b c : ℕ) (hm : m ≠ 0) :
    test m x y z a b c ↔ 2*m ∣ a*x + b*y + c*z := by
  unfold test phase
  rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul,
    ← Complex.exp_add, ← Complex.exp_add]
  rw [show (a : ℂ) * (-(Real.pi * Complex.I / m) * x) +
      (b : ℂ) * (-(Real.pi * Complex.I / m) * y) +
      (c : ℂ) * (-(Real.pi * Complex.I / m) * z) =
      -(2 * Real.pi * Complex.I * ((a*x + b*y + c*z : ℕ) : ℂ) / ((2*m : ℕ) : ℂ)) by
        push_cast
        ring,
    Complex.exp_neg, inv_eq_one,
    Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (Nat.mul_ne_zero (by decide) hm)]

lemma test_tetra (a b c : ℕ) : passes 12 3 a b c ↔ b % 3 = c % 3 := by
  unfold passes
  rw [check_test _ _ _ _ _ _ _ (by decide), check_test _ _ _ _ _ _ _ (by decide),
    check_test _ _ _ _ _ _ _ (by decide)]
  norm_num
  omega

lemma test_octa (a b c : ℕ) : passes 24 4 a b c ↔ a % 2 = c % 2 := by
  unfold passes
  rw [check_test _ _ _ _ _ _ _ (by decide), check_test _ _ _ _ _ _ _ (by decide),
    check_test _ _ _ _ _ _ _ (by decide)]
  norm_num
  omega

lemma test_icosa (a b c : ℕ) : passes 60 5 a b c := by
  unfold passes
  rw [check_test _ _ _ _ _ _ _ (by decide), check_test _ _ _ _ _ _ _ (by decide),
    check_test _ _ _ _ _ _ _ (by decide)]
  norm_num
  omega

variable {S : Subalgebra ℂ Form} {F G H A B T : Form} {N n : ℕ}

lemma generated (D : Data N n S F G H) (ha : A ∈ S) (hb : B ∈ S) (ht : T ∈ S)
    (h : ∀ U : Subalgebra ℂ Form, A ∈ U → B ∈ U → T ∈ U →
      ∀ a b c, passes N n a b c → F^a * G^b * H^c ∈ U) :
    Algebra.adjoin ℂ {A,B,T} = S := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro p (rfl | rfl | rfl)
    · exact ha
    · exact hb
    · exact ht
  · let U := Algebra.adjoin ℂ {A,B,T}
    have h' := h U (Algebra.subset_adjoin (by simp)) (Algebra.subset_adjoin (by simp))
      (Algebra.subset_adjoin (by simp))
    suffices hle : S.toSubmodule ≤ U.toSubmodule from fun _ hp => hle hp
    apply D.span.trans
    apply Submodule.span_le.mpr
    rintro p ⟨hp,a,b,c,rfl⟩
    exact h' a b c ((D.invariant a b c).mp hp)

lemma scalar (S : Subalgebra ℂ Form) (r : ℂ) : C r ∈ S := S.algebraMap_mem r

lemma unscale {r : ℂ} (hr : r ≠ 0) (h : C r * F ∈ S) : F ∈ S := by
  have h' := S.mul_mem (scalar S r⁻¹) h
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hr, map_one, one_mul] at h'

/-- Remove a common remainder, then use the two pure powers. -/
lemma paired (hf : F^n ∈ S) (hg : G^n ∈ S) (hfg : F*G ∈ S)
    (a b : ℕ) (h : a % n = b % n) : F^a * G^b ∈ S := by
  have e : F^a * G^b = (F^n)^(a/n) * (G^n)^(b/n) * (F*G)^(a%n) := by
    rw [← pow_mul, ← pow_mul, mul_pow, mul_mul_mul_comm,
      ← pow_add, ← pow_add, Nat.div_add_mod, h, Nat.div_add_mod]
  rw [e]
  exact S.mul_mem (S.mul_mem (S.pow_mem hf _) (S.pow_mem hg _)) (S.pow_mem hfg _)

lemma root : ∃ r : ℂ, r^3 = -4 := IsAlgClosed.exists_pow_nat_eq _ (by decide)

theorem tetra (D : Data 12 3 S F G H) (r : ℂ) (hr : r^3 = -4) :
    let A := C Complex.I * (G^3 - H^3)
    let B := C r * (G*H)
    let T := F
    Algebra.adjoin ℂ {A,B,T} = S ∧ A.IsHomogeneous 12 ∧ B.IsHomogeneous 8 ∧
      T.IsHomogeneous 6 ∧ A^2 + B^3 + T^4 = 0 := by
  dsimp only
  refine ⟨?_, ((D.homG.pow 3).sub (D.homH.pow 3)).C_mul _, (D.homG.mul D.homH).C_mul _,
    D.homF, ?_⟩
  · have fixed (a b c : ℕ) (h : b % 3 = c % 3) :=
      (D.invariant a b c).mpr ((test_tetra a b c).mpr h)
    have hf : F ∈ S := by simpa using fixed 1 0 0 rfl
    have hg : G^3 ∈ S := by simpa using fixed 0 3 0 rfl
    have hh : H^3 ∈ S := by simpa using fixed 0 0 3 rfl
    have hgh : G*H ∈ S := by simpa using fixed 0 1 1 rfl
    refine generated D (S.mul_mem (scalar S _) (S.sub_mem hg hh))
      (S.mul_mem (scalar S _) hgh) hf ?_
    intro U ha hb ht a b c he
    have hr0 : r ≠ 0 := by
      intro h
      rw [h] at hr
      norm_num at hr
    have diff := unscale Complex.I_ne_zero ha
    have prod := unscale hr0 hb
    have sum : G^3 + H^3 ∈ U := by
      rw [show G^3 + H^3 = -(F^2) by linear_combination D.rel]
      exact U.neg_mem (U.pow_mem ht _)
    have g : G^3 ∈ U := by
      apply unscale (r := 2) (by norm_num)
      rw [map_ofNat, show 2 * G^3 = G^3 + H^3 + (G^3 - H^3) by ring]
      exact U.add_mem sum diff
    have h : H^3 ∈ U := by
      rw [show H^3 = G^3 + H^3 - G^3 by ring]
      exact U.sub_mem sum g
    rw [mul_assoc]
    exact U.mul_mem (U.pow_mem ht _) (paired g h prod b c ((test_tetra a b c).mp he))
  · rw [mul_pow, ← map_pow, Complex.I_sq, map_neg, map_one,
      mul_pow (C r), ← map_pow, hr, map_neg, map_ofNat]
    linear_combination (F^2 - G^3 - H^3) * D.rel

theorem octa (D : Data 24 4 S F G H) :
    let A := F*H
    let B := H^2
    let T := G
    Algebra.adjoin ℂ {A,B,T} = S ∧ A.IsHomogeneous 18 ∧ B.IsHomogeneous 12 ∧
      T.IsHomogeneous 8 ∧ A^2 + B^3 + B*T^3 = 0 := by
  dsimp only
  refine ⟨?_, D.homF.mul D.homH, D.homH.pow 2, D.homG, ?_⟩
  · have fixed (a b c : ℕ) (h : a % 2 = c % 2) :=
      (D.invariant a b c).mpr ((test_octa a b c).mpr h)
    have ha : F*H ∈ S := by simpa using fixed 1 0 1 rfl
    have hb : H^2 ∈ S := by simpa using fixed 0 0 2 rfl
    have ht : G ∈ S := by simpa using fixed 0 1 0 rfl
    refine generated D ha hb ht ?_
    intro U u v w a b c he
    have hf : F^2 ∈ U := by
      rw [show F^2 = -(G^3 + (H^2)^2) by linear_combination D.rel]
      exact U.neg_mem (U.add_mem (U.pow_mem w _) (U.pow_mem v _))
    rw [mul_right_comm]
    exact U.mul_mem (paired hf v u a c ((test_octa a b c).mp he)) (U.pow_mem w _)
  · linear_combination H^2 * D.rel

theorem icosa (D : Data 60 5 S F G H) :
    Algebra.adjoin ℂ {F,G,H} = S ∧ F.IsHomogeneous 30 ∧ G.IsHomogeneous 20 ∧
      H.IsHomogeneous 12 ∧ F^2 + G^3 + H^5 = 0 := by
  refine ⟨?_, D.homF, D.homG, D.homH, D.rel⟩
  have fixed (a b c : ℕ) := (D.invariant a b c).mpr (test_icosa a b c)
  have hf : F ∈ S := by simpa using fixed 1 0 0
  have hg : G ∈ S := by simpa using fixed 0 1 0
  have hh : H ∈ S := by simpa using fixed 0 0 1
  exact generated D hf hg hh fun U u v w a b c _ =>
    U.mul_mem (U.mul_mem (U.pow_mem u a) (U.pow_mem v b)) (U.pow_mem w c)

end
end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids2.Exceptional
