import Arche.Lessons.EllipticCurves.FrobeniusDegrees

namespace Arche.Lessons.EllipticCurves.Hasse
open WeierstrassCurve Affine TwoTorsion FrobeniusConjugation FrobeniusPolynomials FrobeniusDegrees

/-- The number of points of `y² = x³+ax+b`, with the point at infinity. -/
noncomputable def count {F : Type*} [Field F] (a b : F) : ℕ :=
  Nat.card {P : F × F // P.2^2 = P.1^3+a*P.1+b}+1

/-- The affine solutions and `O` are the points of the group. -/
lemma countPoints {F : Type*} [Field F] [Finite F] {a b : F} (two : (2:F) ≠ 0)
    (disc : 4*a^3+27*b^2 ≠ 0) : Nat.card (E a b).Point = count a b := by
  let e : (E a b).Point ≃ Option {P : F × F // P.2^2 = P.1^3+a*P.1+b} :=
    { toFun := fun P => match P with
        | .zero => none
        | .some x y h => some ⟨(x,y),eqn.mp h.1⟩
      invFun := fun P => match P with
        | none => .zero
        | some ⟨(x,y),h⟩ => .some x y (smooth two disc h)
      left_inv := by rintro (_|_) <;> rfl
      right_inv := by rintro (_|⟨⟨_,_⟩,_⟩) <;> rfl }
  rw [Nat.card_congr e,Finite.card_option]
  rfl

lemma twoNe {F : Type*} [Field F] [Fintype F] (odd : Odd (Fintype.card F)) : (2:F) ≠ 0 := by
  obtain ⟨m,hm⟩ := odd
  intro z
  have c := Nat.cast_card_eq_zero F
  rw [hm] at c
  push_cast at c
  rw [z,zero_mul,zero_add] at c
  exact one_ne_zero c

/-- The values `n²+cn+q` are degrees, so they are not negative. -/
lemma values {F : Type*} [Field F] [Fintype F] (odd : Odd (Fintype.card F)) {a b : F}
    (disc : 4*a^3+27*b^2 ≠ 0) (n : ℤ) :
    0 ≤ n^2+((Fintype.card F : ℤ)+1-count a b)*n+Fintype.card F := by
  classical
  -- The field `L = K(s)` with `s² = f(t)`.
  let f := algebraMap (Polynomial F) (RatFunc F) (cubic a b)
  have : Fact (Irreducible (Polynomial.X^2-Polynomial.C f)) := ⟨by
    apply irreducible_X_pow_sub_C_of_prime Nat.prime_two
    exact fun w e => notSquare ⟨w,by rw [← pow_two]; exact e.symm⟩⟩
  let s := AdjoinRoot.root (Polynomial.X^2-Polynomial.C f)
  have hs : s^2 = algebraMap (RatFunc F) _ f := by
    have := AdjoinRoot.eval₂_root (Polynomial.X^2-Polynomial.C f)
    rw [Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,Polynomial.eval₂_C,
      sub_eq_zero] at this
    exact this
  obtain ⟨_,_,d,_,_,_,_,_,h⟩ := frobeniusDegrees odd disc hs
    (IntermediateField.adjoin_root_eq_top _)
  rw [countPoints (twoNe odd) disc] at h
  rw [← h n]
  exact Int.natCast_nonneg _

/-- Step 1. A quadratic polynomial that is not negative at any integer. -/
lemma discriminant {c q : ℤ} (odd : Odd q) (nonneg : ∀ n : ℤ, 0 ≤ n^2+c*n+q) :
    c^2 ≤ 4*q := by
  by_contra! lt
  have pos : (0:ℝ) < (c:ℝ)^2-4*q := by exact_mod_cast (by omega : 0 < c^2-4*q)
  -- The two real roots `α < β`.
  let r := √((c:ℝ)^2-4*q)
  have hr : r^2 = (c:ℝ)^2-4*q := Real.sq_sqrt pos.le
  have rpos : 0 < r := Real.sqrt_pos.mpr pos
  let α := (-(c:ℝ)-r)/2
  let β := (-(c:ℝ)+r)/2
  have fac (x : ℝ) : x^2+c*x+q = (x-α)*(x-β) := by
    unfold α β; linear_combination (1/4)*hr
  -- No integer lies between them.
  have none (n : ℤ) : ¬ (α < n ∧ (n:ℝ) < β) := by
    rintro ⟨h₁,h₂⟩
    have neg : ((n:ℝ))^2+c*n+q < 0 := by
      rw [fac]
      exact mul_neg_of_pos_of_neg (sub_pos.mpr h₁) (sub_neg.mpr h₂)
    have := nonneg n
    have : (0:ℝ) ≤ (n:ℝ)^2+c*n+q := by exact_mod_cast this
    linarith
  have short : β-α ≤ 1 := by
    by_contra! g
    exact none (⌊α⌋+1) ⟨by push_cast; exact Int.lt_floor_add_one α,by
      push_cast; linarith [Int.floor_le α]⟩
  have width : (β-α)^2 = (c:ℝ)^2-4*q := by rw [← hr]; unfold α β; ring
  have le : (c:ℝ)^2-4*q ≤ 1 := by
    rw [← width]
    have : 0 < β-α := by unfold α β; linarith
    nlinarith
  have le' : c^2-4*q ≤ 1 := by exact_mod_cast le
  have one : c^2-4*q = 1 := by omega
  -- So `c` is odd and `4q = (c-1)(c+1)` is divisible by 8.
  have co : Odd c := by
    have : Odd (c^2) := ⟨2*q,by omega⟩
    exact (Int.odd_pow' two_ne_zero).mp this
  obtain ⟨k,rfl⟩ := co
  have prod : 4*q = 4*(k*(k+1)) := by linear_combination -one
  have ev := Int.even_mul_succ_self k
  have : q = k*(k+1) := by omega
  exact (Int.not_even_iff_odd.mpr odd) (this ▸ ev)

/-- nt.elliptic.hasse.proof, part (a), Steps 1 and 2. -/
theorem hasse {F : Type*} [Field F] [Fintype F] (odd : Odd (Fintype.card F)) {a b : F}
    (disc : 4*a^3+27*b^2 ≠ 0) :
    |(count a b : ℝ)-(Fintype.card F+1)| ≤ 2*√(Fintype.card F) := by
  have h := discriminant (by exact_mod_cast odd) (values odd disc)
  have h' : ((count a b : ℝ)-(Fintype.card F+1))^2 ≤ 4*Fintype.card F := by
    have : (((Fintype.card F : ℝ)+1-count a b))^2 ≤ 4*Fintype.card F := by exact_mod_cast h
    nlinarith
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  linarith

section General
variable {p : ℕ} [Fact p.Prime]

/-- The general cubic equation. -/
def General {K : Type*} [Field K] (a₁ a₂ a₃ a₄ a₆ x y : K) : Prop :=
  y^2+a₁*x*y+a₃*y = x^3+a₂*x^2+a₄*x+a₆

/-- A singular point: a point of the curve at which both partial derivatives vanish. -/
def Singular {K : Type*} [Field K] (a₁ a₂ a₃ a₄ a₆ x y : K) : Prop :=
  General a₁ a₂ a₃ a₄ a₆ x y ∧ a₁*y = 3*x^2+2*a₂*x+a₄ ∧ 2*y+a₁*x+a₃ = 0

/-- The number of solutions, increased by 1 for the point at infinity. -/
noncomputable def solutions {K : Type*} [Field K] (a₁ a₂ a₃ a₄ a₆ : K) : ℕ :=
  Nat.card {P : K × K // General a₁ a₂ a₃ a₄ a₆ P.1 P.2}+1

/-- Step 3. The two substitutions, as a bijection of the plane, and what they do to the
equation and to singular points. -/
lemma substitution {K : Type*} [Field K] (two : (2:K) ≠ 0) (three : (3:K) ≠ 0)
    (a₁ a₂ a₃ a₄ a₆ : K) : ∃ (T : K × K ≃ K × K) (a b : K),
      (∀ P, General a₁ a₂ a₃ a₄ a₆ (T P).1 (T P).2 ↔ P.2^2 = P.1^3+a*P.1+b) ∧
      ∀ e, e^3+a*e+b = 0 → 3*e^2+a = 0 →
        Singular a₁ a₂ a₃ a₄ a₆ (T (e,0)).1 (T (e,0)).2 := by
  -- `y = y' - (a₁x+a₃)/2`
  let T₁ : K × K ≃ K × K :=
    { toFun := fun P => (P.1,P.2-(a₁*P.1+a₃)/2)
      invFun := fun P => (P.1,P.2+(a₁*P.1+a₃)/2)
      left_inv := fun P => by simp
      right_inv := fun P => by simp }
  let b₂ := a₂+a₁^2/4
  let b₄ := a₄+a₁*a₃/2
  let b₆ := a₆+a₃^2/4
  have four : (4:K) ≠ 0 := by rw [show (4:K)=2^2 by ring]; exact pow_ne_zero 2 two
  have h₁ (P : K × K) : General a₁ a₂ a₃ a₄ a₆ (T₁ P).1 (T₁ P).2 ↔
      P.2^2 = P.1^3+b₂*P.1^2+b₄*P.1+b₆ := by
    obtain ⟨x,y⟩ := P
    change (y-(a₁*x+a₃)/2)^2+a₁*x*(y-(a₁*x+a₃)/2)+a₃*(y-(a₁*x+a₃)/2) = _ ↔ _
    have id : (y-(a₁*x+a₃)/2)^2+a₁*x*(y-(a₁*x+a₃)/2)+a₃*(y-(a₁*x+a₃)/2) =
        y^2-(a₁*x+a₃)^2/4 := by field_simp; ring
    rw [id]
    unfold b₂ b₄ b₆
    have id' : (a₁*x+a₃)^2/4 = a₁^2/4*x^2+a₁*a₃/2*x+a₃^2/4 := by field_simp; ring
    rw [id']
    constructor <;> intro h <;> linear_combination h
  -- `x = x' - b₂/3`
  let T₂ : K × K ≃ K × K :=
    { toFun := fun P => (P.1-b₂/3,P.2)
      invFun := fun P => (P.1+b₂/3,P.2)
      left_inv := fun P => by simp
      right_inv := fun P => by simp }
  let a := b₄-b₂^2/3
  let b := b₆-b₂*b₄/3+2*b₂^3/27
  have n27 : (27:K) ≠ 0 := by rw [show (27:K)=3^3 by ring]; exact pow_ne_zero 3 three
  have cub (x : K) : (x-b₂/3)^3+b₂*(x-b₂/3)^2+b₄*(x-b₂/3)+b₆ = x^3+a*x+b := by
    unfold a b; field_simp; ring
  have h₂ (P : K × K) : (T₂ P).2^2 = (T₂ P).1^3+b₂*(T₂ P).1^2+b₄*(T₂ P).1+b₆ ↔
      P.2^2 = P.1^3+a*P.1+b := by
    change P.2^2 = _ ↔ _
    rw [← cub]
    exact Iff.rfl
  have eqv (P : K × K) := (h₁ (T₂ P)).trans (h₂ P)
  refine ⟨T₂.trans T₁,a,b,eqv,fun e z z' => ?_⟩
  refine ⟨(eqv (e,0)).mpr (by simp [z]),?_,?_⟩
  · change a₁*(0-(a₁*(e-b₂/3)+a₃)/2) = 3*(e-b₂/3)^2+2*a₂*(e-b₂/3)+a₄
    have d : 3*(e-b₂/3)^2+2*b₂*(e-b₂/3)+b₄ = 0 := by
      rw [← z']; unfold a; field_simp; ring
    generalize e-b₂/3 = x at d ⊢
    unfold b₂ b₄ at d
    field_simp at d ⊢
    apply mul_left_cancel₀ four
    linear_combination -d
  · change 2*(0-(a₁*(e-b₂/3)+a₃)/2)+a₁*(e-b₂/3)+a₃ = 0
    field_simp
    ring

/-- A cubic polynomial with vanishing discriminant has a multiple root. -/
lemma multipleRoot {K : Type*} [Field K] (two : (2:K) ≠ 0) (three : (3:K) ≠ 0) {a b : K}
    (disc : 4*a^3+27*b^2 = 0) : ∃ e, e^3+a*e+b = 0 ∧ 3*e^2+a = 0 := by
  have n27 : (27:K) ≠ 0 := by rw [show (27:K)=3^3 by ring]; exact pow_ne_zero 3 three
  by_cases za : a = 0
  · subst za
    have : b = 0 := by simpa [n27] using disc
    exact ⟨0,by simp [this],by simp⟩
  · refine ⟨-3*b/(2*a),?_,?_⟩
    · field_simp
      linear_combination -b*disc
    · field_simp
      linear_combination disc

/-- Step 3. Part (b) for `p ≥ 5`. -/
lemma largePrimes (hp : 5 ≤ p) (a₁ a₂ a₃ a₄ a₆ : ZMod p)
    (ns : ∀ x y, ¬ Singular a₁ a₂ a₃ a₄ a₆ x y) :
    |(solutions a₁ a₂ a₃ a₄ a₆ : ℝ)-(p+1)| ≤ 2*√p := by
  have small (n : ℕ) (h0 : 0 < n) (h : n < p) : (n : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun d => absurd (Nat.le_of_dvd h0 d) (by omega)
  have two : (2:ZMod p) ≠ 0 := by exact_mod_cast small 2 (by omega) (by omega)
  have three : (3:ZMod p) ≠ 0 := by exact_mod_cast small 3 (by omega) (by omega)
  obtain ⟨T,a,b,eqv,sing⟩ := substitution two three a₁ a₂ a₃ a₄ a₆
  have disc : 4*a^3+27*b^2 ≠ 0 := by
    intro z
    obtain ⟨e,z₁,z₂⟩ := multipleRoot two three z
    exact ns _ _ (sing e z₁ z₂)
  have same : solutions a₁ a₂ a₃ a₄ a₆ = count a b := by
    unfold solutions count
    rw [← Nat.card_congr (T.subtypeEquiv fun P => (eqv P).symm)]
  have odd : Odd (Fintype.card (ZMod p)) := by
    rw [ZMod.card]
    exact (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have := hasse odd disc
  rwa [ZMod.card,← same] at this

/-- Step 4. Part (b) for `p = 2` and `p = 3`: at most two solutions for each `x`. -/
lemma smallPrimes (hp : p ≤ 4) (a₁ a₂ a₃ a₄ a₆ : ZMod p) :
    |(solutions a₁ a₂ a₃ a₄ a₆ : ℝ)-(p+1)| ≤ 2*√p := by
  classical
  have fib (x : ZMod p) : Nat.card {y : ZMod p // General a₁ a₂ a₃ a₄ a₆ x y} ≤ 2 := by
    by_cases ex : ∃ y, General a₁ a₂ a₃ a₄ a₆ x y
    · obtain ⟨z,hz⟩ := ex
      -- A second solution is the other root of the quadratic equation.
      have sub : {y | General a₁ a₂ a₃ a₄ a₆ x y} ⊆ {z,-z-a₁*x-a₃} := by
        intro y hy
        change General a₁ a₂ a₃ a₄ a₆ x y at hy
        unfold General at hy hz
        have : (y-z)*(y-(-z-a₁*x-a₃)) = 0 := by linear_combination hy-hz
        rcases mul_eq_zero.mp this with h|h
        · exact Or.inl (sub_eq_zero.mp h)
        · exact Or.inr (sub_eq_zero.mp h)
      exact (Set.ncard_le_ncard sub (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans
        (by rw [Set.ncard_singleton]))
    · have : IsEmpty {y : ZMod p // General a₁ a₂ a₃ a₄ a₆ x y} :=
        ⟨fun y => ex ⟨y.1,y.2⟩⟩
      simp
  have up : Nat.card {P : ZMod p × ZMod p // General a₁ a₂ a₃ a₄ a₆ P.1 P.2} ≤ 2*p := by
    rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype (General a₁ a₂ a₃ a₄ a₆)),
      Nat.card_sigma]
    refine (Finset.sum_le_sum fun x _ => fib x).trans ?_
    simp [ZMod.card,mul_comm]
  have diff : |(solutions a₁ a₂ a₃ a₄ a₆ : ℝ)-(p+1)| ≤ p := by
    unfold solutions
    have : (Nat.card {P : ZMod p × ZMod p // General a₁ a₂ a₃ a₄ a₆ P.1 P.2} : ℝ) ≤ 2*p := by
      exact_mod_cast up
    rw [abs_le]
    push_cast
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ)
      (Nat.card {P : ZMod p × ZMod p // General a₁ a₂ a₃ a₄ a₆ P.1 P.2})]
  refine diff.trans ?_
  have hp' : (p:ℝ) ≤ 4 := by exact_mod_cast hp
  have s2 : √(p:ℝ) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  calc (p:ℝ) = √p*√p := (Real.mul_self_sqrt (Nat.cast_nonneg p)).symm
    _ ≤ 2*√p := by gcongr

end General

/-- nt.elliptic.hasse.proof, both parts. In (b) no singular point over any larger field
is assumed, as in the statement. -/
theorem hasseBound :
    (∀ (F : Type) [Field F] [Fintype F], Odd (Fintype.card F) → ∀ a b : F,
      4*a^3+27*b^2 ≠ 0 → |(count a b : ℝ)-(Fintype.card F+1)| ≤ 2*√(Fintype.card F)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (a₁ a₂ a₃ a₄ a₆ : ZMod p),
      (∀ (L : Type) [Field L] [Algebra (ZMod p) L], ∀ x y : L,
        let i := algebraMap (ZMod p) L
        ¬ Singular (i a₁) (i a₂) (i a₃) (i a₄) (i a₆) x y) →
      |(solutions a₁ a₂ a₃ a₄ a₆ : ℝ)-(p+1)| ≤ 2*√p) := by
  refine ⟨fun F _ _ odd a b disc => hasse odd disc,fun p _ a₁ a₂ a₃ a₄ a₆ ns => ?_⟩
  by_cases h : p ≤ 4
  · exact smallPrimes h a₁ a₂ a₃ a₄ a₆
  · exact largePrimes (by omega) a₁ a₂ a₃ a₄ a₆ (ns (ZMod p))

end Arche.Lessons.EllipticCurves.Hasse
