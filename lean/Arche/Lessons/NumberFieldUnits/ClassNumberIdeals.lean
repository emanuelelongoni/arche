import Arche.Lessons.NumberFieldUnits.ClassNumberLattice
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.QuadraticAlgebra
import Mathlib.Algebra.QuadraticAlgebra.Int
import Mathlib.Tactic

/-! Step 1 of nt.units.class-number-formula.proof: the ideals of norm at most `N` in an imaginary
quadratic ring of integers `ℤ[ω]`, `ω² = a + bω`, `D = b² + 4a < 0`, are counted class by class. -/

open Real Ideal QuadraticAlgebra
open scoped nonZeroDivisors
noncomputable section
namespace Arche.Lessons.NumberFieldUnits.ClassNumberIdeals
open ClassNumberLattice (point disc area)

variable {a b : ℤ}

/-! ### The ring as a lattice in `ℂ` -/

/-- `ω = (b + √D)/2`. -/
def emb (x : QuadraticAlgebra ℤ a b) : ℂ := ⟨x.re + x.im*b/2, x.im*√(-(b^2+4*a : ℤ))/2⟩

lemma emb_add (x y : QuadraticAlgebra ℤ a b) : emb (x + y) = emb x + emb y := by
  apply Complex.ext <;> simp [emb] <;> ring

lemma emb_smul (n : ℤ) (x : QuadraticAlgebra ℤ a b) : emb (n • x) = n * emb x := by
  apply Complex.ext <;> simp [emb] <;> ring

/-- The norm is the square of the absolute value. -/
lemma emb_norm (neg : b^2+4*a < 0) (x : QuadraticAlgebra ℤ a b) :
    ‖emb x‖^2 = ((QuadraticAlgebra.norm x : ℤ) : ℝ) := by
  have s := Real.sq_sqrt (show (0:ℝ) ≤ (-(b^2+4*a) : ℤ) by exact_mod_cast by omega)
  rw [Complex.sq_norm, Complex.normSq_apply, norm_def]
  simp only [emb]
  push_cast at s ⊢
  linear_combination ((x.im:ℝ)^2/4)*s

lemma norm_nonneg (neg : b^2+4*a < 0) (x : QuadraticAlgebra ℤ a b) : 0 ≤ QuadraticAlgebra.norm x := by
  have := emb_norm neg x
  have h : (0:ℝ) ≤ ((QuadraticAlgebra.norm x : ℤ) : ℝ) := by rw [← this]; positivity
  exact_mod_cast h

variable [IsDedekindDomain (QuadraticAlgebra ℤ a b)]
local notation "R" => QuadraticAlgebra ℤ a b
instance : Ring.HasFiniteQuotients R := .of_module_finite ℤ R

lemma absNorm_elem (neg : b^2+4*a < 0) (x : R) :
    (absNorm (span {x}) : ℤ) = QuadraticAlgebra.norm x := by
  rw [absNorm_span_singleton, Algebra.norm_quadraticAlgebra_apply]
  exact Int.natAbs_of_nonneg (norm_nonneg neg x)

/-- An ideal `J` is a lattice of covolume `N(J) √|D| / 2`, so it contains
`2πX/√|D| + O(√X)` numbers of norm at most `X N(J)`. -/
lemma idealPoints (neg : b^2+4*a < 0) (J : Ideal R) (hJ : J ≠ ⊥) :
    (∀ X : ℝ, 0 ≤ X → {x : R | x ∈ J ∧ ((QuadraticAlgebra.norm x : ℤ) : ℝ) ≤ X*absNorm J}.Finite) ∧
    ∃ C : ℝ, ∀ X : ℝ, 0 ≤ X →
      |(({x : R | x ∈ J ∧ ((QuadraticAlgebra.norm x : ℤ) : ℝ) ≤ X*absNorm J}.ncard : ℕ) : ℝ)
        - 2*π*X/√(-(b^2+4*a : ℤ))| ≤ C*(√X+1) := by
  set s := √(-(b^2+4*a : ℤ)) with hs
  have s0 : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast by omega)
  let B := selfBasis (QuadraticAlgebra.basis a b) J hJ
  set e := (B 0 : R) with he
  set f := (B 1 : R) with hf
  let v := emb e
  let w := emb f
  have N0 : 0 < absNorm J := Nat.pos_of_ne_zero (fun h => hJ (absNorm_eq_zero_iff.mp h))
  -- the area of the fundamental parallelogram
  have ar : |area v w| = absNorm J*s/2 := by
    have d := natAbs_det_basis_change (QuadraticAlgebra.basis a b) J B
    rw [Module.Basis.det_apply, Matrix.det_fin_two] at d
    simp only [Module.Basis.toMatrix_apply, basis_repr_apply, Function.comp] at d
    change (e.re*f.im - f.re*e.im).natAbs = absNorm J at d
    have : area v w = ((e.re*f.im - f.re*e.im : ℤ) : ℝ)*(s/2) := by
      simp only [area, v, w, emb, ← hs]; push_cast; ring
    rw [this, abs_mul, abs_of_pos (half_pos s0), ← d, Nat.cast_natAbs, Int.cast_abs]
    ring
  have ar0 : area v w ≠ 0 := by
    rw [← abs_pos, ar]; positivity
  -- coordinates with respect to the basis
  let g : ℤ × ℤ → R := fun p => p.1•e + p.2•f
  have ginj : Function.Injective g := by
    intro p q h
    have h' : p.1•B 0 + p.2•B 1 = q.1•B 0 + q.2•B 1 := Subtype.ext (by simpa [g, he, hf] using h)
    have c0 := congrArg (fun x => B.repr x 0) h'
    have c1 := congrArg (fun x => B.repr x 1) h'
    simp at c0 c1
    exact Prod.ext c0 c1
  have image (X : ℝ) (hX : 0 ≤ X) : {x : R | x ∈ J ∧ ((QuadraticAlgebra.norm x : ℤ) : ℝ) ≤ X*absNorm J}
      = g '' disc v w (√(X*absNorm J)) := by
    have pt (p : ℤ × ℤ) : point v w p = emb (g p) := by
      rw [emb_add, emb_smul, emb_smul]; rfl
    have crit (p : ℤ × ℤ) : p ∈ disc v w (√(X*absNorm J)) ↔
        ((QuadraticAlgebra.norm (g p) : ℤ) : ℝ) ≤ X*absNorm J := by
      change ‖point v w p‖ ≤ _ ↔ _
      rw [pt, ← emb_norm neg, Real.le_sqrt (_root_.norm_nonneg _) (by positivity)]
    ext x
    constructor
    · rintro ⟨hx, hn⟩
      have e1 : g (B.repr ⟨x, hx⟩ 0, B.repr ⟨x, hx⟩ 1) = x := by
        have := congrArg (Subtype.val : J → R) (B.sum_repr ⟨x, hx⟩)
        rw [Fin.sum_univ_two] at this
        simpa [g, he, hf] using this
      exact ⟨_, (crit _).mpr (by rw [e1]; exact hn), e1⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨J.add_mem (J.smul_of_tower_mem _ (B 0).2) (J.smul_of_tower_mem _ (B 1).2),
        (crit p).mp hp⟩
  refine ⟨fun X hX => by rw [image X hX]; exact (ClassNumberLattice.finiteDisc ar0 _).image g, ?_⟩
  set d := ‖v‖ + ‖w‖ with hd
  refine ⟨π*(2*d*√(absNorm J) + d^2)/|area v w|, fun X hX => ?_⟩
  have c := ClassNumberLattice.count ar0 (Real.sqrt_nonneg (X*absNorm J))
  have N0' : (0:ℝ) < absNorm J := by exact_mod_cast N0
  rw [image X hX, Set.ncard_image_of_injective _ ginj]
  rw [Real.sq_sqrt (by positivity)] at c
  have main : π*(X*absNorm J)/|area v w| = 2*π*X/s := by rw [ar]; field_simp
  rw [main] at c
  refine c.trans ?_
  rw [div_mul_eq_mul_div]
  have : 2*d*√(X*absNorm J) + d^2 ≤ (2*d*√(absNorm J) + d^2)*(√X+1) := by
    rw [Real.sqrt_mul hX]
    have := Real.sqrt_nonneg X
    have := Real.sqrt_nonneg (absNorm J : ℝ)
    have : 0 ≤ d := by positivity
    nlinarith [mul_nonneg (mul_nonneg this (Real.sqrt_nonneg (absNorm J : ℝ))) zero_le_one,
      mul_nonneg (sq_nonneg d) (Real.sqrt_nonneg X)]
  rw [show π*(2*d*√(absNorm J) + d^2)*(√X+1) = π*((2*d*√(absNorm J) + d^2)*(√X+1)) by ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this Real.pi_pos.le) (abs_nonneg _)

/-! ### One class -/

/-- Let `J` be in the inverse of the class `C`. The ideals `I` of the class correspond to the
principal ideals `(α) = IJ` with `0 ≠ α ∈ J`, and each of these has as many generators as there are
units. Here for the ideals with a property `P`, in any Dedekind domain. -/
lemma generators {A : Type*} [CommRing A] [IsDedekindDomain A] (P : Ideal A → Prop)
    (C : ClassGroup A) (J : (Ideal A)⁰) (hJ : ClassGroup.mk0 J = C⁻¹) :
    Nat.card {I : (Ideal A)⁰ // ClassGroup.mk0 I = C ∧ P I.val} * Nat.card Aˣ
      = Nat.card {x : A // x ≠ 0 ∧ ∃ I : Ideal A, span {x} = I*J.val ∧ P I} := by
  have J0 : J.val ≠ ⊥ := nonZeroDivisors.coe_ne_zero J
  have gen (I : {I : (Ideal A)⁰ // ClassGroup.mk0 I = C ∧ P I.val}) :
      ∃ x : A, x ≠ 0 ∧ I.val.val*J.val = span {x} := by
    apply ClassGroup.mk0_eq_mk0_inv_iff.mp
    rw [I.2.1, hJ, inv_inv]
  choose g g0 hg using gen
  let F : {I : (Ideal A)⁰ // ClassGroup.mk0 I = C ∧ P I.val} × Aˣ →
      {x : A // x ≠ 0 ∧ ∃ I : Ideal A, span {x} = I*J.val ∧ P I} := fun q =>
    ⟨g q.1*q.2, mul_ne_zero (g0 q.1) q.2.ne_zero, q.1.val.val, by
      rw [hg]; exact (span_singleton_eq_span_singleton.mpr ⟨q.2, rfl⟩).symm, q.1.2.2⟩
  have bij : Function.Bijective F := by
    constructor
    · rintro ⟨I, u⟩ ⟨I', u'⟩ h
      have h : g I*u = g I'*u' := congrArg Subtype.val h
      have s : span {g I} = span {g I'} := span_singleton_eq_span_singleton.mpr
        ⟨u*u'⁻¹, by rw [Units.val_mul, ← mul_assoc, h, mul_assoc, Units.mul_inv, mul_one]⟩
      have II : I = I' := by
        rw [← hg, ← hg] at s
        exact Subtype.ext (Subtype.ext (mul_right_cancel₀ J0 s))
      subst II
      exact Prod.ext rfl (Units.ext (mul_left_cancel₀ (g0 I) h))
    · rintro ⟨x, x0, I, hI, pI⟩
      have I0 : I ≠ 0 := by
        rintro rfl
        rw [zero_mul, zero_eq_bot, span_singleton_eq_bot] at hI
        exact x0 hI
      let I' : (Ideal A)⁰ := ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr I0⟩
      have cl : ClassGroup.mk0 I' = C := by
        have := (ClassGroup.mk0_eq_mk0_inv_iff (I := I') (J := J)).mpr ⟨x, x0, hI.symm⟩
        rw [this, hJ, inv_inv]
      have s : span {g ⟨I', cl, pI⟩} = span {x} := by rw [← hg, hI]
      obtain ⟨u, hu⟩ := span_singleton_eq_span_singleton.mp s
      exact ⟨(⟨I', cl, pI⟩, u), Subtype.ext hu⟩
  rw [← Nat.card_prod, Nat.card_congr (Equiv.ofBijective F bij)]

/-- The number of ideals of a class with norm at most `X`. -/
def classCard (C : ClassGroup R) (X : ℝ) : ℕ :=
  Nat.card {I : (Ideal R)⁰ // ClassGroup.mk0 I = C ∧ (absNorm I.val : ℝ) ≤ X}

lemma classGenerators (neg : b^2+4*a < 0) (C : ClassGroup R) (J : (Ideal R)⁰)
    (hJ : ClassGroup.mk0 J = C⁻¹) (X : ℝ) :
    classCard C X * Nat.card Rˣ
      = {x : R | x ≠ 0 ∧ x ∈ J.val ∧ ((QuadraticAlgebra.norm x : ℤ) : ℝ) ≤ X*absNorm J.val}.ncard := by
  have J0 : J.val ≠ ⊥ := nonZeroDivisors.coe_ne_zero J
  have JN : 0 < (absNorm J.val : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h => J0 (absNorm_eq_zero_iff.mp h))
  -- `N(α) = N(I) N(J)`
  have norm_eq (I : Ideal R) (x : R) (h : span {x} = I*J.val) :
      ((QuadraticAlgebra.norm x : ℤ) : ℝ) = absNorm I*absNorm J.val := by
    have := absNorm_elem neg x
    rw [h, map_mul] at this
    rw [← this]; push_cast; ring
  rw [classCard, generators (fun I => (absNorm I : ℝ) ≤ X) C J hJ, ← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => and_congr_right fun _ => ?_)
  constructor
  · rintro ⟨I, hI, le⟩
    refine ⟨Ideal.mul_le_right (hI ▸ mem_span_singleton_self x), ?_⟩
    rw [norm_eq I x hI]
    exact mul_le_mul_of_nonneg_right le JN.le
  · rintro ⟨xJ, xn⟩
    obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.mpr ((span_singleton_le_iff_mem J.val).mpr xJ)
    rw [mul_comm] at hI
    refine ⟨I, hI, ?_⟩
    rw [norm_eq I x hI] at xn
    exact le_of_mul_le_mul_right xn JN

/-- The group of units is finite: its elements have the norm one. -/
lemma units_finite (neg : b^2+4*a < 0) : Finite Rˣ := by
  have fin := (idealPoints neg (⊤ : Ideal R) (by simp)).1 1 zero_le_one
  have mem (u : Rˣ) : (u : R) ∈ {x : R | x ∈ (⊤ : Ideal R) ∧
      ((QuadraticAlgebra.norm x : ℤ) : ℝ) ≤ 1*absNorm (⊤ : Ideal R)} := by
    refine ⟨Submodule.mem_top, ?_⟩
    have := absNorm_elem neg (u : R)
    rw [span_singleton_eq_top.mpr u.isUnit] at this
    rw [← this]; simp
  have := fin.to_subtype
  exact Finite.of_injective (fun u : Rˣ => (⟨u, mem u⟩ : {x : R | x ∈ (⊤ : Ideal R) ∧
    ((QuadraticAlgebra.norm x : ℤ) : ℝ) ≤ 1*absNorm (⊤ : Ideal R)}))
    (fun u u' h => Units.ext (congrArg Subtype.val h))

/-- `w #{I : N(I) ≤ X} = 2πX/√|D| + O(√X)` in every class. -/
lemma classCount (neg : b^2+4*a < 0) (C : ClassGroup R) : ∃ K : ℝ, ∀ X : ℝ, 0 ≤ X →
    |(classCard C X : ℝ)*Nat.card Rˣ - 2*π*X/√(-(b^2+4*a : ℤ))| ≤ K*(√X+1) := by
  obtain ⟨J, hJ⟩ := ClassGroup.mk0_surjective C⁻¹
  obtain ⟨fin, K, hK⟩ := idealPoints neg J.val (nonZeroDivisors.coe_ne_zero J)
  refine ⟨K + 1, fun X hX => ?_⟩
  have h := classGenerators neg C J hJ X
  -- remove the number zero
  have z : ({x : R | x ∈ J.val ∧ ((QuadraticAlgebra.norm x : ℤ) : ℝ) ≤ X*absNorm J.val}.ncard)
      = {x : R | x ≠ 0 ∧ x ∈ J.val ∧ ((QuadraticAlgebra.norm x : ℤ) : ℝ) ≤ X*absNorm J.val}.ncard + 1 := by
    rw [← Set.ncard_sdiff_singleton_add_one (a := (0:R)) _ (fin X hX)]
    · congr 2
      ext x
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      tauto
    · exact ⟨J.val.zero_mem, by simp; positivity⟩
  have k := hK X hX
  rw [z, ← h] at k
  generalize 2*π*X/√(-(b^2+4*a : ℤ)) = t at *
  push_cast at k
  have := Real.sqrt_nonneg X
  rw [abs_le] at k ⊢
  constructor <;> nlinarith [k.1, k.2]

/-! ### All classes -/

/-- `a(n)`, the number of ideals of norm `n`. -/
def idealCount (A : Type*) [CommRing A] [IsDedekindDomain A] (n : ℕ) : ℕ :=
  Nat.card {I : Ideal A // absNorm I = n}

/-- The ideals of norm at most `N`, sorted by the norm and by the class. -/
lemma sortIdeals [Fintype (ClassGroup R)] (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, idealCount R n = ∑ C : ClassGroup R, classCard C N := by
  classical
  have fin : {I : (Ideal R)⁰ | absNorm I.val ≤ N}.Finite :=
    Ring.HasFiniteQuotients.finite_absNorm_le₀ N
  let T := fin.toFinset
  have mem (I : (Ideal R)⁰) : I ∈ T ↔ absNorm I.val ≤ N := fin.mem_toFinset
  have pos (I : (Ideal R)⁰) : 1 ≤ absNorm I.val := Nat.pos_of_ne_zero fun h =>
    nonZeroDivisors.coe_ne_zero I (absNorm_eq_zero_iff.mp h)
  have one : T.card = ∑ n ∈ Finset.Icc 1 N, idealCount R n := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun I : (Ideal R)⁰ => absNorm I.val)
      (t := Finset.Icc 1 N) fun I hI => Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨pos I, (mem I).mp hI⟩)]
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨n1, nN⟩ := Finset.mem_Icc.mp hn
    rw [idealCount, ← Nat.card_eq_finsetCard]
    exact Nat.card_congr
      { toFun := fun I => ⟨I.val.val, (Finset.mem_filter.mp I.2).2⟩
        invFun := fun I => ⟨⟨I.val, absNorm_pos_iff_mem_nonZeroDivisors.mp (I.2.symm ▸ n1)⟩,
          Finset.mem_filter.mpr ⟨(mem _).mpr (I.2.symm ▸ nN), I.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have two : T.card = ∑ C : ClassGroup R, classCard C N := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun I : (Ideal R)⁰ => ClassGroup.mk0 I)
      (t := Finset.univ) fun I _ => Finset.mem_coe.mpr (Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [classCard, ← Nat.card_eq_finsetCard]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun I => ?_)
    rw [Finset.mem_filter, mem, and_comm, Nat.cast_le]
  rw [← one, two]

/-- Step 1. `∑_{n ≤ N} a(n) = c N + O(√N)` with `c = 2πh/(w√|D|)`. -/
theorem idealSum [Fintype (ClassGroup R)] (neg : b^2+4*a < 0) : ∃ K : ℝ, ∀ N : ℕ,
    |(∑ n ∈ Finset.Icc 1 N, idealCount R n : ℕ)
      - 2*π*Fintype.card (ClassGroup R)/(Nat.card Rˣ*√(-(b^2+4*a : ℤ)))*N| ≤ K*(√N+1) := by
  have := units_finite (a := a) (b := b) neg
  have w0 : (0:ℝ) < Nat.card Rˣ := by exact_mod_cast Nat.card_pos
  choose K hK using classCount (a := a) (b := b) neg
  refine ⟨(∑ C, K C)/Nat.card Rˣ, fun N => ?_⟩
  rw [sortIdeals]
  have e : ((∑ C : ClassGroup R, classCard C N : ℕ) : ℝ)
      - 2*π*Fintype.card (ClassGroup R)/(Nat.card Rˣ*√(-(b^2+4*a : ℤ)))*N
      = (∑ C : ClassGroup R, ((classCard C N : ℝ)*Nat.card Rˣ - 2*π*N/√(-(b^2+4*a : ℤ))))
        /Nat.card Rˣ := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      sub_div, mul_div_cancel_right₀ _ w0.ne', Nat.cast_sum]
    congr 1
    have s0 : 0 < √(-(b^2+4*a : ℤ)) := Real.sqrt_pos.mpr (by exact_mod_cast by omega)
    generalize √(-(b^2+4*a : ℤ)) = s at *
    field_simp
  rw [e, abs_div, abs_of_pos w0, div_mul_eq_mul_div, Finset.sum_mul]
  exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun C _ => hK C N (Nat.cast_nonneg N))) w0.le
end Arche.Lessons.NumberFieldUnits.ClassNumberIdeals
