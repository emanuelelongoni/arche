import Mathlib
import Arche.Lessons.Permutations.SymmetricNormal

/-!
Worked solutions of the exercises `x.tech.define-on-generators-and-check-relations.06` to `.13`
(without `.11`). Permutations of `{1, …, n}` are permutations of `Fin n`, the point `k` being `k - 1`.
`Q_8` is `QuaternionGroup 2`, with `i = a 1`, `j = xa 0` and `-1 = a 2`.
-/

namespace Arche.Lessons.Sol.L8.B66

open Equiv QuaternionGroup Matrix

/-- `x.tech.define-on-generators-and-check-relations.06.solution` -/
theorem circle_quotient :
    ∃ f : Multiplicative ℝ →* Circle,
      (∀ x : ℝ, (f (Multiplicative.ofAdd x) : ℂ) =
        (Real.cos (2 * Real.pi * x) : ℂ) + (Real.sin (2 * Real.pi * x) : ℂ) * Complex.I) ∧
      Function.Surjective f ∧
      (∀ x : ℝ, f (Multiplicative.ofAdd x) = 1 ↔ x ∈ AddSubgroup.zmultiples (1 : ℝ)) ∧
      ∃ e : Multiplicative (ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)) ≃* Circle,
        ∀ x : ℝ, e (Multiplicative.ofAdd (x : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ))) =
          f (Multiplicative.ofAdd x) := by
  let f : Multiplicative ℝ →* Circle :=
    { toFun := fun x => Circle.exp (2 * Real.pi * x.toAdd)
      map_one' := by simp
      map_mul' := fun x y => by
        rw [← Circle.exp_add, ← mul_add, toAdd_mul] }
  have hf : ∀ x : ℝ, f (Multiplicative.ofAdd x) = Circle.exp (2 * Real.pi * x) := fun _ => rfl
  have hsurj : Function.Surjective f := by
    intro z
    refine ⟨Multiplicative.ofAdd (Complex.arg z / (2 * Real.pi)), ?_⟩
    rw [hf, mul_div_cancel₀ _ (by positivity), Circle.exp_arg]
  have hker : ∀ x : ℝ, f (Multiplicative.ofAdd x) = 1 ↔ x ∈ AddSubgroup.zmultiples (1 : ℝ) := by
    intro x
    rw [hf, Circle.exp_eq_one, AddSubgroup.mem_zmultiples_iff]
    have h2 : (2 * Real.pi) ≠ 0 := by positivity
    refine exists_congr fun n => ?_
    rw [zsmul_eq_mul, mul_one, mul_comm (n : ℝ), mul_right_inj' h2, eq_comm]
  refine ⟨f, fun x => ?_, hsurj, hker, ?_⟩
  · rw [hf, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  let g : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ) →+ Additive Circle :=
    QuotientAddGroup.lift _ (MonoidHom.toAdditiveRight f) (fun x hx => (hker x).2 hx)
  let h : Multiplicative (ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)) →* Circle :=
    AddMonoidHom.toMultiplicativeLeft g
  have hh : ∀ x : ℝ, h (Multiplicative.ofAdd (x : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ))) =
      f (Multiplicative.ofAdd x) := fun _ => rfl
  have hbij : Function.Bijective h := by
    constructor
    · rw [injective_iff_map_eq_one]
      intro q hq
      obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective q.toAdd
      have hq' : q = Multiplicative.ofAdd (x : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)) := by
        rw [hx]; rfl
      rw [hq', hh, hker] at hq
      rw [hq', (QuotientAddGroup.eq_zero_iff x).2 hq]
      rfl
    · intro z
      obtain ⟨x, hx⟩ := hsurj z
      exact ⟨Multiplicative.ofAdd (x.toAdd : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)), by
        rw [hh]; exact hx⟩
  exact ⟨MulEquiv.ofBijective h hbij, hh⟩

/-! ### Exercise 07 -/

section S3

variable {G : Type*} [Group G]

def cyc : Perm (Fin 3) := finRotate 3
def tr : Perm (Fin 3) := swap 0 1

lemma pow_val_add {a : G} (ha : a ^ 3 = 1) (i j : ZMod 3) :
    a ^ (i + j).val = a ^ i.val * a ^ j.val := by
  rw [← pow_add, ZMod.val_add, ← pow_eq_pow_mod _ ha]

lemma pow_val_sub {a : G} (ha : a ^ 3 = 1) (i j : ZMod 3) :
    a ^ (j - i).val = (a ^ i.val)⁻¹ * a ^ j.val := by
  rw [eq_inv_mul_iff_mul_eq, ← pow_val_add ha, add_sub_cancel]

lemma dihedral_hom (a b : G) (ha : a ^ 3 = 1) (hb : b ^ 2 = 1) (h : b * a * b * a = 1) :
    ∃ f : DihedralGroup 3 →* G, f (.r 1) = a ∧ f (.sr 0) = b := by
  have hbb : b * b = 1 := by rw [← pow_two]; exact hb
  have hbinv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hbb
  have h1 : b * a * b⁻¹ = a⁻¹ := by
    rw [hbinv]; exact eq_inv_of_mul_eq_one_left h
  have h2 : ∀ k : ℕ, a ^ k * b = b * (a ^ k)⁻¹ := by
    intro k
    have : b * a ^ k * b⁻¹ = (a ^ k)⁻¹ := by
      rw [← conj_pow, h1, inv_pow]
    rw [← this, hbinv, ← mul_assoc, ← mul_assoc, hbb, one_mul]
  let F : DihedralGroup 3 → G := fun x => match x with
    | .r i => a ^ i.val
    | .sr i => b * a ^ i.val
  have hmul : ∀ x y, F (x * y) = F x * F y := by
    rintro (i | i) (j | j)
    · exact pow_val_add ha i j
    · show b * a ^ (j - i).val = a ^ i.val * (b * a ^ j.val)
      rw [pow_val_sub ha, ← mul_assoc (a ^ i.val), h2, mul_assoc]
    · show b * a ^ (i + j).val = b * a ^ i.val * a ^ j.val
      rw [pow_val_add ha, mul_assoc]
    · show a ^ (j - i).val = b * a ^ i.val * (b * a ^ j.val)
      rw [pow_val_sub ha, mul_assoc b, ← mul_assoc (a ^ i.val), h2,
        mul_assoc b, ← mul_assoc b b, hbb, one_mul]
  refine ⟨MonoidHom.mk' F hmul, ?_, ?_⟩
  · show a ^ (1 : ZMod 3).val = a
    rw [ZMod.val_one, pow_one]
  · show b * a ^ (0 : ZMod 3).val = b
    simp

lemma s3_hom (a b : G) (ha : a ^ 3 = 1) (hb : b ^ 2 = 1) (h : b * a * b * a = 1) :
    ∃ φ : Perm (Fin 3) →* G, φ cyc = a ∧ φ tr = b := by
  obtain ⟨d, hd1, hd2⟩ := dihedral_hom (G := Perm (Fin 3)) cyc tr (by decide) (by decide) (by decide)
  have hbij : Function.Bijective d := by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨?_, by rw [DihedralGroup.card, Fintype.card_perm]; rfl⟩
    have key : ∀ σ : Perm (Fin 3), ∃ i : Fin 3, σ = cyc ^ i.val ∨ σ = tr * cyc ^ i.val := by
      decide
    intro σ
    obtain ⟨i, hi | hi⟩ := key σ
    · exact ⟨.r 1 ^ i.val, by rw [map_pow, hd1, ← hi]⟩
    · exact ⟨.sr 0 * .r 1 ^ i.val, by rw [map_mul, map_pow, hd1, hd2, ← hi]⟩
  obtain ⟨f, hf1, hf2⟩ := dihedral_hom a b ha hb h
  let e := MulEquiv.ofBijective d hbij
  have e1 : e.symm cyc = .r 1 := e.symm_apply_eq.2 hd1.symm
  have e2 : e.symm tr = .sr 0 := e.symm_apply_eq.2 hd2.symm
  refine ⟨f.comp e.symm.toMonoidHom, ?_, ?_⟩
  · show f (e.symm cyc) = a
    rw [e1, hf1]
  · show f (e.symm tr) = b
    rw [e2, hf2]

end S3

def s3Rels : Set (FreeGroup (Fin 2)) :=
  {.of 0 ^ 3, .of 1 ^ 2, .of 1 * .of 0 * .of 1 * .of 0}

/-- `x.tech.define-on-generators-and-check-relations.07.solution` -/
theorem missing_step :
    (cyc 0 = 1 ∧ cyc 1 = 2 ∧ cyc 2 = 0 ∧ tr = swap 0 1) ∧
    (∃ e : PresentedGroup s3Rels ≃* Perm (Fin 3),
      e (PresentedGroup.of 0) = cyc ∧ e (PresentedGroup.of 1) = tr) ∧
    ∀ (G : Type*) [Group G] (a b : G), a ^ 3 = 1 → b ^ 2 = 1 → b * a * b⁻¹ = a⁻¹ →
      b * a * b * a = 1 ∧ ∃ φ : Perm (Fin 3) →* G, φ cyc = a ∧ φ tr = b := by
  refine ⟨⟨by decide, by decide, by decide, rfl⟩, ?_, ?_⟩
  · have rel : ∀ x ∈ s3Rels, FreeGroup.lift ![cyc, tr] x = 1 := by
      rintro x (rfl | rfl | rfl)
      · simp only [map_pow, FreeGroup.lift_apply_of]; decide
      · simp only [map_pow, FreeGroup.lift_apply_of]; decide
      · simp only [map_mul, FreeGroup.lift_apply_of]; decide
    let F := PresentedGroup.toGroup rel
    have F0 : F (PresentedGroup.of 0) = cyc := PresentedGroup.toGroup.of rel
    have F1 : F (PresentedGroup.of 1) = tr := PresentedGroup.toGroup.of rel
    have m : ∀ x ∈ s3Rels, PresentedGroup.mk s3Rels x = 1 := fun x hx => PresentedGroup.one_of_mem hx
    obtain ⟨B, B0, B1⟩ := s3_hom (G := PresentedGroup s3Rels)
      (PresentedGroup.of 0) (PresentedGroup.of 1)
      (m (.of 0 ^ 3) (Or.inl rfl)) (m (.of 1 ^ 2) (Or.inr (Or.inl rfl)))
      (m (.of 1 * .of 0 * .of 1 * .of 0) (Or.inr (Or.inr rfl)))
    have BF : B.comp F = MonoidHom.id _ := by
      refine PresentedGroup.ext fun i => ?_
      fin_cases i
      · show B (F (PresentedGroup.of 0)) = PresentedGroup.of 0
        rw [F0, B0]
      · show B (F (PresentedGroup.of 1)) = PresentedGroup.of 1
        rw [F1, B1]
    have gen : ∀ σ : Perm (Fin 3), ∃ i : Fin 3, σ = cyc ^ i.val ∨ σ = tr * cyc ^ i.val := by
      decide
    have FB : ∀ σ, F (B σ) = σ := by
      intro σ
      obtain ⟨i, hi | hi⟩ := gen σ
      · conv_lhs => rw [hi, map_pow, B0, map_pow, F0]
        exact hi.symm
      · conv_lhs => rw [hi, map_mul, map_pow, B0, B1, map_mul, map_pow, F0, F1]
        exact hi.symm
    exact ⟨{ F with
      invFun := B
      left_inv := fun x => DFunLike.congr_fun BF x
      right_inv := FB }, F0, F1⟩
  · intro G _ a b ha hb hc
    have h : b * a * b * a = 1 := by
      have hbb : b * b = 1 := by rw [← pow_two]; exact hb
      rw [inv_eq_of_mul_eq_one_right hbb] at hc
      rw [hc, inv_mul_cancel]
    exact ⟨h, s3_hom a b ha hb h⟩

/-! ### Exercise 08 -/

/-- `x.tech.define-on-generators-and-check-relations.08.solution` -/
theorem aut_s3 :
    Nat.card (MulAut (Perm (Fin 3))) = 6 ∧
    (∀ φ : MulAut (Perm (Fin 3)), ∃ c, φ = MulAut.conj c) ∧
    Function.Injective (MulAut.conj : Perm (Fin 3) →* MulAut (Perm (Fin 3))) ∧
    Subgroup.center (Perm (Fin 3)) = ⊥ ∧
    Subgroup.closure ({tr, cyc} : Set (Perm (Fin 3))) = ⊤ ∧
    Nat.card {x : Perm (Fin 3) // orderOf x = 2} = 3 ∧
    Nat.card {x : Perm (Fin 3) // orderOf x = 3} = 2 ∧
    (∀ z : Perm (Fin 3), z * cyc = cyc * z ↔ z = 1 ∨ z = cyc ∨ z = cyc ^ 2) ∧
    Nat.card {z : Perm (Fin 3) // IsConj cyc z} = 2 := by
  have ord : ∀ (p : ℕ) [Fact p.Prime] (x : Perm (Fin 3)), orderOf x = p ↔ x ^ p = 1 ∧ x ≠ 1 :=
    fun p _ x => orderOf_eq_prime_iff
  have o2 : Nat.card {x : Perm (Fin 3) // orderOf x = 2} = 3 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight (ord 2)), Nat.card_eq_fintype_card]; decide
  have o3 : Nat.card {x : Perm (Fin 3) // orderOf x = 3} = 2 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight (ord 3)), Nat.card_eq_fintype_card]; decide
  have cent : ∀ z : Perm (Fin 3), z * cyc = cyc * z ↔ z = 1 ∨ z = cyc ∨ z = cyc ^ 2 := by decide
  have cls : Nat.card {z : Perm (Fin 3) // IsConj cyc z} = 2 := by
    have : ∀ z : Perm (Fin 3), IsConj cyc z ↔ ∃ c : Perm (Fin 3), c * cyc * c⁻¹ = z :=
      fun z => isConj_iff
    rw [Nat.card_congr (Equiv.subtypeEquivRight this), Nat.card_eq_fintype_card]; decide
  have clos : Subgroup.closure ({tr, cyc} : Set (Perm (Fin 3))) = ⊤ := by
    rw [eq_top_iff]
    intro σ _
    have gen : ∀ σ : Perm (Fin 3), ∃ i : Fin 3, σ = cyc ^ i.val ∨ σ = tr * cyc ^ i.val := by
      decide
    have ht : tr ∈ Subgroup.closure ({tr, cyc} : Set (Perm (Fin 3))) :=
      Subgroup.subset_closure (Or.inl rfl)
    have hc : cyc ∈ Subgroup.closure ({tr, cyc} : Set (Perm (Fin 3))) :=
      Subgroup.subset_closure (Or.inr rfl)
    obtain ⟨i, hi | hi⟩ := gen σ
    · rw [hi]; exact pow_mem hc _
    · rw [hi]; exact mul_mem ht (pow_mem hc _)
  have gen : ∀ σ : Perm (Fin 3), ∃ i : Fin 3, σ = cyc ^ i.val ∨ σ = tr * cyc ^ i.val := by
    decide
  have hinj : Function.Injective (MulAut.conj : Perm (Fin 3) →* MulAut (Perm (Fin 3))) := by
    have key : ∀ c d : Perm (Fin 3), c * tr * c⁻¹ = d * tr * d⁻¹ →
        c * cyc * c⁻¹ = d * cyc * d⁻¹ → c = d := by decide
    intro c d h
    exact key c d (DFunLike.congr_fun h tr) (DFunLike.congr_fun h cyc)
  let T := {x : Perm (Fin 3) // x ^ 2 = 1 ∧ x ≠ 1} × {x : Perm (Fin 3) // x ^ 3 = 1 ∧ x ≠ 1}
  let r : MulAut (Perm (Fin 3)) → T := fun φ =>
    (⟨φ tr, by rw [← map_pow, show tr ^ 2 = 1 by decide, map_one],
        fun h => (show tr ≠ 1 by decide) (φ.injective (h.trans (map_one φ).symm))⟩,
     ⟨φ cyc, by rw [← map_pow, show cyc ^ 3 = 1 by decide, map_one],
        fun h => (show cyc ≠ 1 by decide) (φ.injective (h.trans (map_one φ).symm))⟩)
  have rinj : Function.Injective r := by
    intro φ ψ h
    have h1 : φ tr = ψ tr := congrArg (fun p : T => p.1.1) h
    have h2 : φ cyc = ψ cyc := congrArg (fun p : T => p.2.1) h
    refine MulEquiv.ext fun σ => ?_
    obtain ⟨i, hi | hi⟩ := gen σ
    · rw [hi, map_pow, map_pow, h2]
    · rw [hi, map_mul, map_mul, map_pow, map_pow, h1, h2]
  have hT : Nat.card T = 6 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hS : Nat.card (Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hfin : Finite (MulAut (Perm (Fin 3))) := Finite.of_injective r rinj
  have hcard : Nat.card (MulAut (Perm (Fin 3))) = 6 :=
    le_antisymm (hT ▸ Nat.card_le_card_of_injective r rinj)
      (hS ▸ Nat.card_le_card_of_injective _ hinj)
  have hbij := hinj.bijective_of_nat_card_le (by rw [hcard, hS])
  refine ⟨hcard, fun φ => ?_, hinj, ?_, clos, o2, o3, cent, cls⟩
  · obtain ⟨c, hc⟩ := hbij.2 φ
    exact ⟨c, hc.symm⟩
  · rw [eq_bot_iff]
    intro z hz
    rw [Subgroup.mem_bot]
    have key : ∀ z : Perm (Fin 3), cyc * z = z * cyc → tr * z = z * tr → z = 1 := by decide
    exact key z (Subgroup.mem_center_iff.1 hz _) (Subgroup.mem_center_iff.1 hz _)

/-! ### Exercise 09 -/

def mA : SpecialLinearGroup (Fin 2) (ZMod 3) := ⟨!![0, -1; 1, 0], by rw [det_fin_two_of]; decide⟩
def mB : SpecialLinearGroup (Fin 2) (ZMod 3) := ⟨!![1, 1; 1, -1], by rw [det_fin_two_of]; decide⟩

def qF : QuaternionGroup 2 → SpecialLinearGroup (Fin 2) (ZMod 3)
  | .a i => mA ^ (show Fin 4 from i).val
  | .xa i => mB * mA ^ (show Fin 4 from i).val

lemma q8_sq : ∀ g : QuaternionGroup 2, g ≠ 1 → g ≠ a 2 → g ^ 2 = a 2 := by decide

/-- `x.tech.define-on-generators-and-check-relations.09.solution` -/
theorem q8_in_sl2 :
    (mA.1 = !![0, -1; 1, 0] ∧ mB.1 = !![1, 1; 1, -1]) ∧
    (mA ^ 2 = -1 ∧ mB ^ 2 = -1 ∧ mA ^ 4 = 1 ∧ mA ^ 2 = mB ^ 2 ∧ mB * mA * mB⁻¹ = mA⁻¹) ∧
    (∃ φ : QuaternionGroup 2 →* SpecialLinearGroup (Fin 2) (ZMod 3),
      Function.Injective φ ∧ φ (a 1) = mA ∧ φ (xa 0) = mB) ∧
    (∀ H : Subgroup (QuaternionGroup 2), H ≠ ⊥ → (a 2 : QuaternionGroup 2) ∈ H) ∧
    (∀ g : QuaternionGroup 2, g ≠ 1 → g ≠ a 2 → g ^ 2 = a 2) ∧
    (mA⁻¹ = -mA ∧ (mB * mA).1 = !![1, -1; -1, -1] ∧ mB * mA = mA⁻¹ * mB ∧ -mA ^ 2 = 1 ∧
      (-1 : SpecialLinearGroup (Fin 2) (ZMod 3)) ≠ 1) := by
  refine ⟨⟨rfl, rfl⟩, ⟨by decide, by decide, by decide, by decide, by decide⟩, ?_, ?_, q8_sq,
    by decide, by decide, by decide, by decide, by decide⟩
  · have hmul : ∀ x y, qF (x * y) = qF x * qF y := by decide
    refine ⟨MonoidHom.mk' qF hmul, ?_, by show qF (a 1) = mA; decide,
      by show qF (xa 0) = mB; decide⟩
    have : ∀ x y, qF x = qF y → x = y := by decide
    exact fun x y h => this x y h
  · intro H hH
    obtain ⟨⟨g, hg⟩, hne⟩ := H.ne_bot_iff_exists_ne_one.1 hH
    have h1 : g ≠ 1 := fun h => hne (Subtype.ext h)
    by_cases h2 : g = a 2
    · exact h2 ▸ hg
    · exact q8_sq g h1 h2 ▸ H.pow_mem hg 2

/-! ### Exercise 10 -/

def bsRels : Set (FreeGroup (Fin 2)) := {.of 0 * .of 1 * (.of 0)⁻¹ * (.of 1 ^ 2)⁻¹}

/-- `x.tech.define-on-generators-and-check-relations.10.solution` -/
theorem bs_group :
    (∀ n : ℕ, 1 ≤ n → (PresentedGroup.of 1 : PresentedGroup bsRels) ^ n ≠ 1) ∧
    orderOf (PresentedGroup.of 1 : PresentedGroup bsRels) = 0 ∧
    (PresentedGroup.of 0 * PresentedGroup.of 1 : PresentedGroup bsRels) ≠
      PresentedGroup.of 1 * PresentedGroup.of 0 ∧
    (¬ ∀ u v : PresentedGroup bsRels, u * v = v * u) ∧
    ∃ X Y : Perm ℚ, ∃ φ : PresentedGroup bsRels →* Perm ℚ,
      φ (PresentedGroup.of 0) = X ∧ φ (PresentedGroup.of 1) = Y ∧
      (∀ q, X q = 2 * q) ∧ (∀ q, Y q = q + 1) ∧ (∀ q, X⁻¹ q = q / 2) ∧ X * Y * X⁻¹ = Y ^ 2 ∧
      (∀ (n : ℕ) (q : ℚ), (Y ^ n) q = q + n) ∧
      (∀ q, (X * Y) q = 2 * q + 2) ∧ (∀ q, (Y * X) q = 2 * q + 1) := by
  let X : Perm ℚ := Equiv.mulLeft₀ 2 two_ne_zero
  let Y : Perm ℚ := Equiv.addRight 1
  have hX : ∀ q, X q = 2 * q := fun _ => rfl
  have hY : ∀ q, Y q = q + 1 := fun _ => rfl
  have rel : ∀ x ∈ bsRels, FreeGroup.lift ![X, Y] x = 1 := by
    rintro x rfl
    simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of]
    show X * Y * X⁻¹ * (Y ^ 2)⁻¹ = 1
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
    refine Equiv.ext fun q => ?_
    simp only [pow_two, Perm.mul_apply, hX, hY]
    ring
  let F := PresentedGroup.toGroup rel
  have F0 : F (PresentedGroup.of 0) = X := PresentedGroup.toGroup.of rel
  have F1 : F (PresentedGroup.of 1) = Y := PresentedGroup.toGroup.of rel
  have hpow : ∀ (n : ℕ) (q : ℚ), (Y ^ n) q = q + n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      intro q
      rw [pow_succ, Perm.mul_apply, ih, hY]; push_cast; ring
  have h1 : ∀ n : ℕ, 1 ≤ n → (PresentedGroup.of 1 : PresentedGroup bsRels) ^ n ≠ 1 := by
    intro n hn h
    have := congrArg F h
    rw [map_pow, F1, map_one] at this
    have := DFunLike.congr_fun this 0
    rw [hpow, Perm.one_apply, zero_add, Nat.cast_eq_zero] at this
    omega
  have h2 : (PresentedGroup.of 0 * PresentedGroup.of 1 : PresentedGroup bsRels) ≠
      PresentedGroup.of 1 * PresentedGroup.of 0 := by
    intro h
    have := congrArg F h
    rw [map_mul, map_mul, F0, F1] at this
    have := DFunLike.congr_fun this 0
    rw [Perm.mul_apply, Perm.mul_apply, hX, hY, hY, hX] at this
    norm_num at this
  have hconj : X * Y * X⁻¹ = Y ^ 2 := by
    have := rel _ rfl
    simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of] at this
    exact mul_inv_eq_one.1 this
  have hXinv : ∀ q, X⁻¹ q = q / 2 := by
    intro q
    rw [Perm.coe_inv, Equiv.symm_apply_eq, hX]; ring
  refine ⟨h1, ?_, h2, fun h => h2 (h _ _), X, Y, F, F0, F1, hX, hY, hXinv, hconj, hpow, ?_, ?_⟩
  · rw [orderOf_eq_zero_iff']
    exact fun n hn => h1 n hn
  · intro q
    rw [Perm.mul_apply, hY, hX]; ring
  · intro q
    rw [Perm.mul_apply, hX, hY]

/-! ### Exercise 12 -/

def pairing : Fin 3 → Finset (Finset (Fin 4)) :=
  ![{{0, 3}, {1, 2}}, {{0, 2}, {1, 3}}, {{0, 1}, {2, 3}}]

def move (σ : Perm (Fin 4)) (P : Finset (Finset (Fin 4))) : Finset (Finset (Fin 4)) :=
  P.image fun s => s.image σ

def lab (σ : Perm (Fin 4)) (k : Fin 3) : Fin 3 :=
  if move σ (pairing k) = pairing 0 then 0
  else if move σ (pairing k) = pairing 1 then 1 else 2

lemma pairing_lab : ∀ σ k, pairing (lab σ k) = move σ (pairing k) := by decide
lemma pairing_inj : Function.Injective pairing := by decide

lemma move_mul (σ τ : Perm (Fin 4)) (P) : move (σ * τ) P = move σ (move τ P) := by
  simp only [move, Finset.image_image]
  congr 1
  funext s
  simp only [Function.comp, Finset.image_image]
  rfl

lemma lab_mul (σ τ : Perm (Fin 4)) (k) : lab (σ * τ) k = lab σ (lab τ k) :=
  pairing_inj (by rw [pairing_lab, pairing_lab, pairing_lab, move_mul])

lemma lab_one : ∀ k, lab 1 k = k := by decide

def pairHom : Perm (Fin 4) →* Perm (Fin 3) where
  toFun σ := ⟨lab σ, lab σ⁻¹,
    fun k => by rw [← lab_mul, inv_mul_cancel, lab_one],
    fun k => by rw [← lab_mul, mul_inv_cancel, lab_one]⟩
  map_one' := Equiv.ext lab_one
  map_mul' σ τ := Equiv.ext (lab_mul σ τ)

/-- `x.tech.define-on-generators-and-check-relations.12.solution` -/
theorem s4_s5_onto_s3 :
    (∃ φ : Perm (Fin 4) →* Perm (Fin 3), Function.Surjective φ ∧
      φ (swap 0 1) = swap 0 1 ∧ φ (swap 1 2) = swap 1 2 ∧ φ (swap 2 3) = swap 0 1 ∧
      (∀ σ, σ ∈ φ.ker ↔ σ = 1 ∨ σ = swap 0 1 * swap 2 3 ∨ σ = swap 0 2 * swap 1 3 ∨
        σ = swap 0 3 * swap 1 2) ∧
      Nat.card φ.ker = 4 ∧ Function.Injective pairing ∧
      (∀ σ k, pairing (φ σ k) = move σ (pairing k)) ∧
      (∀ σ : Perm (Fin 4), IsConj (swap 0 1 * swap 2 3) σ ↔ σ = swap 0 1 * swap 2 3 ∨
        σ = swap 0 2 * swap 1 3 ∨ σ = swap 0 3 * swap 1 2)) ∧
    (let t₁ : Perm (Fin 3) := swap 0 1
     let t₂ : Perm (Fin 3) := swap 1 2
     let t₃ : Perm (Fin 3) := swap 0 1
     t₁ ^ 2 = 1 ∧ t₂ ^ 2 = 1 ∧ t₃ ^ 2 = 1 ∧
     t₁ * t₂ = finRotate 3 ∧ t₂ * t₃ = (finRotate 3)⁻¹ ∧
     (t₁ * t₂) ^ 3 = 1 ∧ (t₂ * t₃) ^ 3 = 1 ∧ (t₁ * t₃) ^ 2 = 1) ∧
    ¬ ∃ φ : Perm (Fin 5) →* Perm (Fin 3), Function.Surjective φ := by
  refine ⟨?_, by decide, ?_⟩
  · have hker : ∀ σ, σ ∈ pairHom.ker ↔ σ = 1 ∨ σ = swap 0 1 * swap 2 3 ∨
        σ = swap 0 2 * swap 1 3 ∨ σ = swap 0 3 * swap 1 2 := by
      simp only [MonoidHom.mem_ker]; decide
    have hconj : ∀ σ : Perm (Fin 4), IsConj (swap 0 1 * swap 2 3) σ ↔ σ = swap 0 1 * swap 2 3 ∨
        σ = swap 0 2 * swap 1 3 ∨ σ = swap 0 3 * swap 1 2 := by
      simp only [isConj_iff]; decide
    refine ⟨pairHom, ?_, by decide, by decide, by decide, hker, ?_, pairing_inj, pairing_lab,
      hconj⟩
    · show ∀ b, ∃ a, pairHom a = b
      decide
    · rw [Nat.card_congr (Equiv.subtypeEquivRight hker), Nat.card_eq_fintype_card]
      decide
  · rintro ⟨φ, hφ⟩
    have h120 : Nat.card (Perm (Fin 5)) = 120 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
    have h6 : Nat.card (Perm (Fin 3)) = 6 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
    have hidx : φ.ker.index = 6 := by
      rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 hφ, Subgroup.card_top, h6]
    have h20 : Nat.card φ.ker = 20 := by
      have := φ.ker.card_mul_index
      rw [hidx, h120] at this
      omega
    rcases (Arche.Lessons.Permutations.SymmetricNormal.normalSubgroupsFromFive (le_refl 5)
      φ.ker).1 inferInstance with h | h | h
    · rw [h, Subgroup.card_bot] at h20; omega
    · have h2 := (alternatingGroup (Fin 5)).card_mul_index
      rw [alternatingGroup.index_eq_two, h120] at h2
      rw [h] at h20; omega
    · rw [h, Subgroup.card_top, h120] at h20; omega

/-! ### Exercise 13 -/

/-- `x.tech.define-on-generators-and-check-relations.13.solution` -/
theorem q8_into_sn :
    (∃ φ : QuaternionGroup 2 →* Perm (Fin 8), Function.Injective φ) ∧
    (∀ φ : QuaternionGroup 2 →* Perm (Fin 7),
      (∀ x : Fin 7, ∃ g : QuaternionGroup 2, g ≠ 1 ∧ φ g x = x) ∧
      (letI := MulAction.compHom (Fin 7) φ
       ∀ x : Fin 7,
        (Nat.card (MulAction.orbit (QuaternionGroup 2) x) = 1 ∨
          Nat.card (MulAction.orbit (QuaternionGroup 2) x) = 2 ∨
          Nat.card (MulAction.orbit (QuaternionGroup 2) x) = 4) ∧
        (Nat.card (MulAction.stabilizer (QuaternionGroup 2) x) = 8 ∨
          Nat.card (MulAction.stabilizer (QuaternionGroup 2) x) = 4 ∨
          Nat.card (MulAction.stabilizer (QuaternionGroup 2) x) = 2)) ∧
      φ (a 2) = 1 ∧ ¬ Function.Injective φ) := by
  have h8 : Fintype.card (QuaternionGroup 2) = 8 := by rw [QuaternionGroup.card]
  constructor
  · let e : QuaternionGroup 2 ≃ Fin 8 := Fintype.equivFinOfCardEq h8
    refine ⟨e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom (QuaternionGroup 2)
      (QuaternionGroup 2)), e.permCongrHom.injective.comp fun g h hgh => ?_⟩
    have := DFunLike.congr_fun hgh 1
    simpa using this
  · intro φ
    have stab : ∀ x : Fin 7, ∃ g : QuaternionGroup 2, g ≠ 1 ∧ φ g x = x := by
      intro x
      obtain ⟨g, h, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun g => φ g x) (by rw [h8, Fintype.card_fin]; omega)
      refine ⟨g⁻¹ * h, fun hh => hne (inv_mul_eq_one.1 hh), ?_⟩
      rw [map_mul, map_inv, Perm.mul_apply, ← heq, Perm.coe_inv, Equiv.symm_apply_apply]
    have m1 : φ (a 2) = 1 := by
      refine Equiv.ext fun x => ?_
      obtain ⟨g, hg, hx⟩ := stab x
      rw [Perm.one_apply]
      by_cases h2 : g = a 2
      · exact h2 ▸ hx
      · rw [← q8_sq g hg h2, map_pow, pow_two, Perm.mul_apply, hx, hx]
    refine ⟨stab, ?_, m1, fun hi => ?_⟩
    · let := MulAction.compHom (Fin 7) φ
      intro x
      have hos : Nat.card (MulAction.orbit (QuaternionGroup 2) x) *
          Nat.card (MulAction.stabilizer (QuaternionGroup 2) x) = 8 := by
        rw [← Nat.card_prod, Nat.card_congr
          (MulAction.orbitProdStabilizerEquivGroup (QuaternionGroup 2) x),
          Nat.card_eq_fintype_card, h8]
      have h7 : Nat.card (MulAction.orbit (QuaternionGroup 2) x) ≤ 7 := by
        have := Finite.card_subtype_le (fun y => y ∈ MulAction.orbit (QuaternionGroup 2) x)
        rwa [Nat.card_fin] at this
      generalize Nat.card (MulAction.orbit (QuaternionGroup 2) x) = m at hos h7 ⊢
      generalize Nat.card (MulAction.stabilizer (QuaternionGroup 2) x) = k at hos ⊢
      have hk : k ≤ 8 := Nat.le_of_dvd (by omega) (Dvd.intro_left m hos)
      interval_cases m <;> omega
    exact (show (a 2 : QuaternionGroup 2) ≠ 1 by decide) (hi (m1.trans (map_one φ).symm))

end Arche.Lessons.Sol.L8.B66
