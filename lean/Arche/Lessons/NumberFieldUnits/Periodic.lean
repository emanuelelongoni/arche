import Arche.Lessons.NumberFieldUnits.SharedA

/-!
Lagrange's and Galois' theorems on periodic continued fractions. `t x k` is the complete quotient
`α_k`, `a x k` the partial quotient, and `p x (k+1)`, `q x (k+1)` are `p_k`, `q_k`.
-/

namespace Arche.Lessons.NumberFieldUnits.Periodic

open Arche.Lessons.Approximation.ContinuedFraction SharedA

variable {x y z : ℝ}

/-! ### A number is determined by its partial quotients -/

lemma tail (x : ℝ) (k n : ℕ) : t (t x k) n = t x (k+n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [t, ih, ← add_assoc, t]

lemma tailDigit (x : ℝ) (k n : ℕ) : a (t x k) n = a x (k+n) := by unfold a; rw [tail]

lemma sameConvergents (e : ∀ n, a x n = a y n) (n : ℕ) :
    (p x n = p y n ∧ q x n = q y n) ∧ p x (n+1) = p y (n+1) ∧ q x (n+1) = q y (n+1) := by
  induction n with
  | zero => simp [p, q, e]
  | succ n ih =>
    refine ⟨ih.2, ?_, ?_⟩
    · rw [p, p, e, ih.2.1, ih.1.1]
    · rw [q, q, e, ih.2.2, ih.1.2]

lemma determined (hx : Irrational x) (hy : Irrational y) (e : ∀ n, a x n = a y n) : x = y := by
  by_contra ne
  have D : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / |x - y|)
  have near {w : ℝ} (hw : Irrational w) :
      |w - p w (n+2) / (q w (n+2) : ℝ)| < 1 / (n+1) := by
    refine (convergents hw (n+1)).2.2.2.1.trans_le ?_
    have A : ((n+1 : ℕ) : ℝ) ≤ q w (n+2) := by exact_mod_cast growth hw (n+1)
    have B : (1:ℝ) ≤ q w (n+1+2) := by exact_mod_cast (pos hw (n+2)).2
    push_cast at A
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have X := near hx
  have Y := near hy
  obtain ⟨-, P, Q⟩ := sameConvergents e (n+1)
  rw [← P, ← Q] at Y
  have T : |x - y| < 2 / (n+1) := by
    have := abs_sub_le x (p x (n+2) / (q x (n+2) : ℝ)) y
    rw [abs_sub_comm (p x (n+2) / (q x (n+2) : ℝ)) y] at this
    have E : (2:ℝ) / (n+1) = 1/(n+1) + 1/(n+1) := by ring
    linarith
  have N : (0:ℝ) < n+1 := by positivity
  rw [lt_div_iff₀ N] at T
  rw [div_lt_iff₀ D] at hn
  nlinarith

/-- Periodic partial quotients give equal complete quotients. -/
lemma equalTails (h : Irrational x) {l k₀ : ℕ} (H : ∀ k ≥ k₀, a x (k+l) = a x k) :
    t x (k₀+l) = t x k₀ := by
  apply determined (irr h _) (irr h _)
  intro n
  rw [tailDigit, tailDigit, show k₀+l+n = k₀+n+l by omega]
  exact H _ (by omega)

/-- If two complete quotients agree, everything after them repeats. -/
lemma repeats {j k : ℕ} (e : t x j = t x k) (n : ℕ) : a x (j+n) = a x (k+n) := by
  rw [← tailDigit, ← tailDigit, e]

/-! ### Quadratic equations and the other root -/

/-- `z` is the other root of a quadratic equation of `y` with integer coefficients. -/
def OtherRoot (y z : ℝ) : Prop :=
  ∃ A B C : ℤ, A ≠ 0 ∧ ∀ X : ℝ, A*X^2 + B*X + C = A*(X-y)*(X-z)

lemma otherOf {A B C : ℤ} (hA : A ≠ 0) (e : (A:ℝ)*y^2 + B*y + C = 0) :
    ∀ X : ℝ, A*X^2 + B*X + C = A*(X-y)*(X-(-B/A-y)) := by
  intro X
  have A0 : (A:ℝ) ≠ 0 := by exact_mod_cast hA
  field_simp
  linear_combination e

lemma otherSum {A B C : ℤ} (h : ∀ X : ℝ, A*X^2 + B*X + C = A*(X-y)*(X-z)) :
    A*(y+z) = -(B:ℝ) ∧ A*(y*z) = (C:ℝ) := by
  have h0 := h 0
  have h1 := h 1
  constructor <;> linarith

lemma otherIrrational (hy : Irrational y) (H : OtherRoot y z) : Irrational z := by
  obtain ⟨A, B, C, hA, h⟩ := H
  have A0 : (A:ℝ) ≠ 0 := by exact_mod_cast hA
  have s := (otherSum h).1
  have : z = ((-B/A : ℚ) : ℝ) - y := by
    push_cast; field_simp; linarith
  rw [this]
  exact hy.ratCast_sub _

/-- An irrational number has only one other root. -/
lemma otherUnique (hy : Irrational y) {w : ℝ} (H : OtherRoot y z) (G : OtherRoot y w) :
    z = w := by
  obtain ⟨A, B, C, hA, h⟩ := H
  obtain ⟨A', B', C', hA', g⟩ := G
  have A0 : (A:ℝ) ≠ 0 := by exact_mod_cast hA
  have A0' : (A':ℝ) ≠ 0 := by exact_mod_cast hA'
  obtain ⟨s, m⟩ := otherSum h
  obtain ⟨s', m'⟩ := otherSum g
  have lin : ((A*B' - A'*B : ℤ) : ℝ) * y = ((A'*C - A*C' : ℤ) : ℝ) := by
    push_cast
    linear_combination (A*y)*s' - (A'*y)*s + A'*m - A*m'
  have zero : A*B' - A'*B = 0 := by
    by_contra ne
    apply hy.ne_rational (A'*C - A*C') (A*B' - A'*B)
    exact (eq_div_iff (by exact_mod_cast ne)).mpr (by linarith)
  have zero' : (A:ℝ)*B' - A'*B = 0 := by exact_mod_cast zero
  apply mul_left_cancel₀ (mul_ne_zero A0 A0')
  linear_combination A'*s - A*s' + zero'

/-- A form with an irrational root has no rational zero. -/
lemma noZero (hy : Irrational y) {A B C : ℤ} (hA : A ≠ 0) (e : (A:ℝ)*y^2 + B*y + C = 0)
    {u v : ℤ} (huv : ¬ (u = 0 ∧ v = 0)) : A*u^2 + B*u*v + C*v^2 ≠ 0 := by
  intro H
  have A0 : (A:ℝ) ≠ 0 := by exact_mod_cast hA
  have h := otherOf hA e
  obtain ⟨s, m⟩ := otherSum h
  have hz := otherIrrational hy ⟨A, B, C, hA, h⟩
  set z := -(B:ℝ)/A - y
  have V : v ≠ 0 := by
    rintro rfl
    have : A*u^2 = 0 := by linarith
    exact huv ⟨by simpa [hA] using this, rfl⟩
  have V0 : (v:ℝ) ≠ 0 := by exact_mod_cast V
  have H' : (A:ℝ)*u^2 + B*u*v + C*v^2 = 0 := by exact_mod_cast H
  have F : (A:ℝ) * ((u - y*v) * (u - z*v)) = 0 := by
    linear_combination H' - (u:ℝ)*v*s + (v:ℝ)^2*m
  rcases mul_eq_zero.mp ((mul_eq_zero.mp F).resolve_left A0) with K | K
  · exact hy.ne_rational u v ((eq_div_iff V0).mpr (by linarith))
  · exact hz.ne_rational u v ((eq_div_iff V0).mpr (by linarith))

/-- The other root moves along: `conj α_{k+1} = 1 / (conj α_k - a_k)`. -/
lemma otherNext (hy : Irrational y) (H : OtherRoot y z) (n : ℤ) :
    OtherRoot (1/(y-n)) (1/(z-n)) := by
  have hz := otherIrrational hy H
  obtain ⟨A, B, C, hA, h⟩ := H
  obtain ⟨s, m⟩ := otherSum h
  have Y : y - n ≠ 0 := sub_ne_zero.mpr (hy.ne_int n)
  have Z : z - n ≠ 0 := sub_ne_zero.mpr (hz.ne_int n)
  have e : (A:ℝ)*y^2 + B*y + C = 0 := by rw [h y]; ring
  have N := noZero hy hA e (u := n) (v := 1) (by simp)
  refine ⟨A*n^2 + B*n*1 + C*1^2, 2*A*n+B, A, N, fun X => ?_⟩
  field_simp
  push_cast
  have B' : (B:ℝ) = -(A*(y+z)) := by linarith
  rw [B', ← m]
  ring

/-! ### Step 1 -/

/-- A purely periodic number `y = α_l` satisfies `q y² + (q' - p) y - p' = 0`. -/
lemma pureEquation (hy : Irrational y) (l : ℕ) (e : t y (l+1) = y) :
    (q y (l+1) : ℝ)*y^2 + ((q y l - p y (l+1) : ℤ) : ℝ)*y + ((-p y l : ℤ) : ℝ) = 0 := by
  have V := value hy l
  rw [e] at V
  have D := (Int.cast_pos (R := ℝ).mpr (pos hy (l+1)).2).trans (den hy l)
  rw [e] at D
  have := (eq_div_iff D.ne').mp V
  push_cast
  linear_combination this

/-- Step 1. If the fraction becomes periodic, the number is quadratic. -/
theorem periodicQuadratic (h : Irrational x) {l k₀ : ℕ} (hl : 1 ≤ l)
    (H : ∀ k ≥ k₀, a x (k+l) = a x k) :
    ∃ A B C : ℤ, A ≠ 0 ∧ (A:ℝ)*x^2 + B*x + C = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m+1 := ⟨l-1, by omega⟩
  -- the equation of `β = α_{k₀+1}`
  set β := t x (k₀+1) with hβ
  have iβ : Irrational β := irr h _
  have e : t β (m+1) = β := by
    rw [hβ, tail]
    exact equalTails h (k₀ := k₀+1) fun k hk => H k (by omega)
  have E := pureEquation iβ m e
  have hA : q β (m+1) ≠ 0 := (pos iβ m).2.ne'
  -- `x` is a quotient of two integer linear expressions in `β`
  have V := value h k₀
  rw [← hβ] at V
  have D := (Int.cast_pos (R := ℝ).mpr (pos h (k₀+1)).2).trans (den h k₀)
  rw [← hβ] at D
  have V' := (eq_div_iff D.ne').mp V
  generalize q β (m+1) = A at *
  generalize q β m - p β (m+1) = B at *
  generalize -p β m = C at *
  have N := noZero iβ hA E (u := q x k₀) (v := -q x (k₀+1)) (by
    rintro ⟨-, h2⟩
    have := (pos h k₀).2
    omega)
  refine ⟨_, -2*A*p x k₀*q x k₀ + B*(p x k₀*q x (k₀+1) + p x (k₀+1)*q x k₀)
    - 2*C*p x (k₀+1)*q x (k₀+1),
    A*p x k₀^2 - B*p x k₀*p x (k₀+1) + C*p x (k₀+1)^2, N, ?_⟩
  -- insert `β (q x - p) = p' - q' x`
  have R : β * (q x (k₀+1)*x - p x (k₀+1)) = p x k₀ - q x k₀*x := by linear_combination V'
  push_cast
  have G : (A:ℝ)*(p x k₀ - q x k₀*x)^2 + B*(p x k₀ - q x k₀*x)*(q x (k₀+1)*x - p x (k₀+1))
      + C*(q x (k₀+1)*x - p x (k₀+1))^2 = 0 := by
    rw [← R]
    linear_combination (q x (k₀+1)*x - p x (k₀+1))^2 * E
  linear_combination G

/-! ### Step 2 -/

/-- The value of the form `f(X,Y) = AX² + BXY + CY²`. -/
def form (A B C u v : ℤ) : ℤ := A*u^2 + B*u*v + C*v^2

/-- The middle coefficient after the substitution. -/
noncomputable def middle (A B C : ℤ) (x : ℝ) (k : ℕ) : ℤ :=
  2*A*p x (k+1)*p x k + B*(p x (k+1)*q x k + p x k*q x (k+1)) + 2*C*q x (k+1)*q x k

/-- `α_{k+1}` satisfies the transformed equation. -/
lemma nextEquation (h : Irrational x) {A B C : ℤ} (e : (A:ℝ)*x^2 + B*x + C = 0) (k : ℕ) :
    (form A B C (p x (k+1)) (q x (k+1)) : ℝ)*t x (k+1)^2 + middle A B C x k*t x (k+1)
      + form A B C (p x k) (q x k) = 0 := by
  have D := (Int.cast_pos (R := ℝ).mpr (pos h (k+1)).2).trans (den h k)
  have V := (eq_div_iff D.ne').mp (value h k)
  unfold form middle
  push_cast
  have G : (A:ℝ)*(t x (k+1)*p x (k+1)+p x k)^2
      + B*(t x (k+1)*p x (k+1)+p x k)*(t x (k+1)*q x (k+1)+q x k)
      + C*(t x (k+1)*q x (k+1)+q x k)^2 = 0 := by
    rw [← V]
    linear_combination (t x (k+1)*q x (k+1)+q x k)^2 * e
  linear_combination G

/-- The discriminant stays the same. -/
lemma sameDiscriminant (A B C : ℤ) (x : ℝ) (k : ℕ) :
    middle A B C x k^2 - 4*form A B C (p x (k+1)) (q x (k+1))*form A B C (p x k) (q x k)
      = B^2 - 4*A*C := by
  have D := det x k
  have S : ((-1:ℤ)^k)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have D2 : (p x (k+1)*q x k-p x k*q x (k+1))^2 = 1 := by rw [D]; linear_combination S
  unfold form middle
  linear_combination (B^2 - 4*A*C)*D2

/-- The outer coefficients are bounded by `|A| (1 + |α - ᾱ|)`. -/
lemma bounded (h : Irrational x) {A B C : ℤ}
    (H : ∀ X : ℝ, A*X^2 + B*X + C = A*(X-x)*(X-z)) (k : ℕ) :
    |(form A B C (p x k) (q x k) : ℝ)| ≤ |(A:ℝ)| * (1+|x-z|) := by
  cases k with
  | zero =>
    simp only [form, p, q]
    rw [show ((A*1^2+B*1*0+C*0^2 : ℤ) : ℝ) = A by push_cast; ring]
    exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [abs_nonneg (x-z)])
  | succ k =>
    have Q : (1:ℝ) ≤ q x (k+1) := by exact_mod_cast (pos h k).2
    have Q0 : (0:ℝ) < q x (k+1) := by linarith
    have near : |(p x (k+1):ℝ)/q x (k+1) - x| ≤ 1/(q x (k+1):ℝ)^2 := by
      rw [abs_sub_comm]
      refine (convergents h k).2.2.2.1.le.trans ?_
      have M : (q x (k+1):ℝ) ≤ q x (k+2) := by
        have ha : 1 ≤ a x (k+1) := Int.le_floor.mpr (by push_cast; exact (large h k).le)
        have : q x (k+1) ≤ q x (k+2) := by rw [q]; nlinarith [pos h k]
        exact_mod_cast this
      apply one_div_le_one_div_of_le (by positivity)
      rw [sq]; gcongr
    have far : |(p x (k+1):ℝ)/q x (k+1) - z| ≤ 1 + |x-z| := by
      refine (abs_sub_le _ x _).trans ?_
      gcongr
      refine near.trans ?_
      rw [div_le_one (by positivity)]
      nlinarith
    have F : (form A B C (p x (k+1)) (q x (k+1)) : ℝ) = (q x (k+1):ℝ)^2*
        (A*((p x (k+1):ℝ)/q x (k+1) - x)*((p x (k+1):ℝ)/q x (k+1) - z)) := by
      rw [← H]; unfold form; push_cast; field_simp
    rw [F, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (q x (k+1):ℝ)^2)]
    calc _ ≤ (q x (k+1):ℝ)^2*(|(A:ℝ)| * (1/(q x (k+1):ℝ)^2)*(1+|x-z|)) := by gcongr
      _ = _ := by field_simp

/-- A quadratic equation has finitely many roots. -/
lemma finiteRoots {A B C : ℤ} (hA : A ≠ 0) : {y : ℝ | (A:ℝ)*y^2 + B*y + C = 0}.Finite := by
  by_cases he : ∃ y : ℝ, (A:ℝ)*y^2 + B*y + C = 0
  · obtain ⟨y, hy⟩ := he
    apply (Set.toFinite ({y, -B/A-y} : Set ℝ)).subset
    intro w hw
    have A0 : (A:ℝ) ≠ 0 := by exact_mod_cast hA
    have := otherOf hA hy w
    rw [show (A:ℝ)*w^2 + B*w + C = 0 from hw] at this
    rcases mul_eq_zero.mp this.symm with K | K
    · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp K).resolve_left A0))
    · exact Or.inr (sub_eq_zero.mp K)
  · rw [Set.eq_empty_of_forall_notMem (s := {y : ℝ | (A:ℝ)*y^2 + B*y + C = 0})
      fun y hy => he ⟨y, hy⟩]
    exact Set.finite_empty

/-- Step 2, first half. Two complete quotients of a quadratic number agree. -/
theorem coincidence (h : Irrational x) {A B C : ℤ} (hA : A ≠ 0)
    (e : (A:ℝ)*x^2 + B*x + C = 0) : ∃ j k, j < k ∧ t x j = t x k := by
  have H := otherOf hA e
  set z := -(B:ℝ)/A-x
  -- a common integer bound for all three coefficients
  obtain ⟨M, hM⟩ := exists_int_gt (|(A:ℝ)| * (1+|x-z|))
  have outer (k : ℕ) : |form A B C (p x k) (q x k)| ≤ M := by
    have := (bounded h H k).trans hM.le
    exact_mod_cast this
  have M0 : 0 ≤ M := (abs_nonneg _).trans (outer 0)
  let N := |B^2-4*A*C| + 4*M*M + 1
  have mid (k : ℕ) : |middle A B C x k| ≤ N := by
    have D := sameDiscriminant A B C x k
    have P : |form A B C (p x (k+1)) (q x (k+1))*form A B C (p x k) (q x k)| ≤ M*M := by
      rw [abs_mul]; exact mul_le_mul (outer _) (outer _) (abs_nonneg _) M0
    have sq' : middle A B C x k^2 ≤ |B^2-4*A*C| + 4*(M*M) := by
      linarith [le_abs_self (B^2-4*A*C),
        le_abs_self (form A B C (p x (k+1)) (q x (k+1))*form A B C (p x k) (q x k))]
    have s := sq_abs (middle A B C x k)
    have : |middle A B C x k| ≤ |middle A B C x k|^2 + 1 := by
      nlinarith [sq_nonneg (|middle A B C x k|-1), abs_nonneg (middle A B C x k)]
    change _ ≤ |B^2-4*A*C| + 4*M*M + 1
    linarith
  -- finitely many equations, each with finitely many roots
  let T : Set (ℤ × ℤ × ℤ) :=
    (Set.Icc (-M) M ×ˢ Set.Icc (-N) N ×ˢ Set.Icc (-M) M) ∩ {c | c.1 ≠ 0}
  have fT : T.Finite :=
    ((Set.finite_Icc _ _).prod ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _))).inter_of_left _
  let S : Set ℝ := ⋃ c ∈ T, {y : ℝ | (c.1:ℝ)*y^2 + c.2.1*y + c.2.2 = 0}
  have fS : S.Finite := fT.biUnion fun c hc => finiteRoots hc.2
  have inS (k : ℕ) : t x (k+1) ∈ S := by
    have nz : form A B C (p x (k+1)) (q x (k+1)) ≠ 0 :=
      noZero h hA e (by rintro ⟨-, h2⟩; have := (pos h k).2; omega)
    exact Set.mem_biUnion (x := (form A B C (p x (k+1)) (q x (k+1)), middle A B C x k,
      form A B C (p x k) (q x k)))
      ⟨⟨abs_le.mp (outer _), abs_le.mp (mid _), abs_le.mp (outer _)⟩, nz⟩ (nextEquation h e k)
  have ninj : ¬ Function.Injective fun k => t x (k+1) := fun inj =>
    Set.infinite_range_of_injective inj (fS.subset (Set.range_subset_iff.mpr inS))
  simp only [Function.Injective, not_forall] at ninj
  obtain ⟨j, k, E, ne⟩ := ninj
  rcases lt_or_gt_of_ne ne with L | L
  · exact ⟨j+1, k+1, by omega, E⟩
  · exact ⟨k+1, j+1, by omega, E.symm⟩

/-- Step 2. If the number is quadratic, the fraction becomes periodic. -/
theorem quadraticPeriodic (h : Irrational x) {A B C : ℤ} (hA : A ≠ 0)
    (e : (A:ℝ)*x^2 + B*x + C = 0) :
    ∃ l ≥ 1, ∃ k₀, ∀ k ≥ k₀, a x (k+l) = a x k := by
  obtain ⟨j, k, L, E⟩ := coincidence h hA e
  refine ⟨k-j, by omega, j, fun i hi => ?_⟩
  have := repeats E (i-j)
  rw [show j+(i-j) = i by omega, show k+(i-j) = i+(k-j) by omega] at this
  exact this.symm

/-! ### Step 3 -/

/-- `y` with the other root `z` is reduced. -/
def Reduced (y z : ℝ) : Prop := 1 < y ∧ -1 < z ∧ z < 0

/-- Step 3. The next complete quotient is reduced, and it determines the partial quotient. -/
theorem reducedNext (hy : Irrational y) (R : Reduced y z) :
    Reduced (1/(y-⌊y⌋)) (1/(z-⌊y⌋)) ∧ ⌊y⌋ = ⌊-1/(1/(z-⌊y⌋))⌋ := by
  obtain ⟨r1, r2, r3⟩ := R
  have fl : (1:ℝ) ≤ ⌊y⌋ := by exact_mod_cast Int.le_floor.mpr (by simpa using r1.le)
  have g : (⌊y⌋:ℝ) < y := lt_of_le_of_ne (Int.floor_le y) (hy.ne_int _).symm
  have g' := Int.lt_floor_add_one y
  have s : z - ⌊y⌋ < -1 := by linarith
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [lt_div_iff_of_neg (by linarith)]; linarith
  · exact one_div_neg.mpr (by linarith)
  · rw [show -1/(1/(z-⌊y⌋)) = ⌊y⌋ - z by
      have : z - ⌊y⌋ ≠ 0 := by linarith
      field_simp; ring]
    symm
    rw [Int.floor_eq_iff]
    constructor <;> linarith

/-- The other roots of the complete quotients. -/
noncomputable def conj (x z : ℝ) : ℕ → ℝ
  | 0 => z
  | n+1 => 1/(conj x z n - a x n)

lemma conjOther (h : Irrational x) (H : OtherRoot x z) (n : ℕ) :
    OtherRoot (t x n) (conj x z n) := by
  induction n with
  | zero => exact H
  | succ n ih => exact otherNext (irr h n) ih _

lemma conjReduced (h : Irrational x) (R : Reduced x z) (n : ℕ) :
    Reduced (t x n) (conj x z n) := by
  induction n with
  | zero => exact R
  | succ n ih => exact (reducedNext (irr h n) ih).1

lemma digitBack (h : Irrational x) (R : Reduced x z) (n : ℕ) :
    a x n = ⌊-1/conj x z (n+1)⌋ := (reducedNext (irr h n) (conjReduced h R n)).2

/-! ### Step 4 -/

lemma stepBack (h : Irrational x) (n : ℕ) : t x n = a x n + 1/t x (n+1) := by
  have := sub_pos.mpr (gap h n)
  rw [t, one_div_one_div]; unfold a; ring

/-- Step 4, first half. A reduced number is periodic from the beginning. -/
theorem reducedPure (h : Irrational x) (H : OtherRoot x z) (R : Reduced x z) :
    ∃ l ≥ 1, t x l = x := by
  obtain ⟨j, k, L, E⟩ : ∃ j k, j < k ∧ t x j = t x k := by
    obtain ⟨A, B, C, hA, e⟩ := H
    exact coincidence h hA (by rw [e x]; ring)
  induction j generalizing k with
  | zero => exact ⟨k, L, E.symm⟩
  | succ j ih =>
    obtain ⟨m, rfl⟩ : ∃ m, k = m+1 := ⟨k-1, by omega⟩
    have c : conj x z (j+1) = conj x z (m+1) :=
      otherUnique (irr h (j+1)) (conjOther h H _) (E ▸ conjOther h H _)
    refine ih m (by omega) ?_
    rw [stepBack h j, stepBack h m, digitBack h R j, digitBack h R m, c, E]

lemma pureShift {l : ℕ} (e : t x l = x) (k : ℕ) : a x (k+l) = a x k := by
  have := repeats (x := x) (j := l) (k := 0) e k
  rwa [add_comm l k, zero_add] at this

/-- The numerators are positive and grow when `a₀ ≥ 1`. -/
lemma numerators (h : Irrational x) (h0 : 1 ≤ a x 0) (n : ℕ) :
    0 < p x n ∧ 0 < p x (n+1) ∧ p x (n+1) < p x (n+2) := by
  have ha (n : ℕ) : 1 ≤ a x (n+1) := Int.le_floor.mpr (by push_cast; exact (large h n).le)
  have P (n : ℕ) : 0 < p x n ∧ 0 < p x (n+1) := by
    induction n with
    | zero => simp [p]; omega
    | succ n ih => rw [p]; exact ⟨ih.2, by nlinarith [ha n]⟩
  refine ⟨(P n).1, (P n).2, ?_⟩
  rw [p]
  nlinarith [ha n, P n]

/-- Step 4, second half. A purely periodic number is reduced. -/
theorem pureReduced (h : Irrational x) (H : OtherRoot x z) {l : ℕ} (hl : 1 ≤ l)
    (per : ∀ k, a x (k+l) = a x k) : Reduced x z := by
  have h0 : 1 ≤ a x 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, l = m+1 := ⟨l-1, by omega⟩
    rw [← per 0, zero_add]
    exact Int.le_floor.mpr (by push_cast; exact (large h m).le)
  have x1 : 1 < x := lt_of_le_of_lt (by exact_mod_cast h0) (gap h 0)
  -- three periods are a period of length at least three
  have per3 (k : ℕ) : a x (k+3*l) = a x k := by
    rw [show k+3*l = k+l+l+l by omega, per, per, per]
  have e := equalTails h (k₀ := 0) fun k _ => per3 k
  obtain ⟨m, hm⟩ : ∃ m, 3*l = m+2 := ⟨3*l-2, by omega⟩
  rw [zero_add, hm] at e
  have G := pureEquation h (m+1) e
  have Q := (pos h (m+1)).2
  have q0 := (pos h m).1
  have q1 := (pos h m).2
  have ha : 1 ≤ a x (m+1) := Int.le_floor.mpr (by push_cast; exact (large h m).le)
  have qq : q x (m+1) ≤ q x (m+2) := by rw [q]; nlinarith
  obtain ⟨-, p1, p2⟩ := numerators h h0 m
  have F := otherOf Q.ne' G
  rw [← otherUnique h H ⟨_, _, _, Q.ne', F⟩] at F
  have Q' : (0:ℝ) < q x (m+2) := by exact_mod_cast Q
  -- the signs of the polynomial at `0` and at `-1`
  have g0 := F 0
  have g1 := F (-1)
  have s0 : (q x (m+2):ℝ)*(x*z) < 0 := by
    have : (0:ℝ) < p x (m+1) := by exact_mod_cast p1
    push_cast at g0
    nlinarith
  have s1 : 0 < (q x (m+2):ℝ)*((1+x)*(1+z)) := by
    have A : (p x (m+1):ℝ) < p x (m+2) := by exact_mod_cast p2
    have B : (q x (m+1):ℝ) ≤ q x (m+2) := by exact_mod_cast qq
    push_cast at g1
    nlinarith
  refine ⟨x1, ?_, ?_⟩
  · have := (pos_iff_pos_of_mul_pos ((mul_pos_iff_of_pos_left Q').mp s1)).mp (by linarith)
    linarith
  · by_contra! hz
    have : 0 ≤ (q x (m+2):ℝ)*(x*z) := by positivity
    linarith

/-- nt.units.periodic.proof. (a) The partial quotients become periodic exactly if the number is a
root of a quadratic polynomial with integer coefficients. (b) If `z` is the other root of such a
polynomial, they are periodic from the beginning exactly if `x > 1` and `-1 < z < 0`. -/
theorem certificate (h : Irrational x) :
    ((∃ l ≥ 1, ∃ k₀, ∀ k ≥ k₀, a x (k+l) = a x k) ↔
      ∃ A B C : ℤ, A ≠ 0 ∧ (A:ℝ)*x^2 + B*x + C = 0) ∧
    ∀ (A B C : ℤ) (z : ℝ), A ≠ 0 → (∀ X : ℝ, A*X^2 + B*X + C = A*(X-x)*(X-z)) →
      ((∃ l ≥ 1, ∀ k, a x (k+l) = a x k) ↔ 1 < x ∧ -1 < z ∧ z < 0) := by
  refine ⟨⟨?_, ?_⟩, fun A B C z hA H => ⟨?_, fun R => ?_⟩⟩
  · rintro ⟨l, hl, k₀, H⟩
    exact periodicQuadratic h hl H
  · rintro ⟨A, B, C, hA, e⟩
    exact quadraticPeriodic h hA e
  · rintro ⟨l, hl, per⟩
    exact pureReduced h ⟨A, B, C, hA, H⟩ hl per
  · obtain ⟨l, hl, e⟩ := reducedPure h ⟨A, B, C, hA, H⟩ R
    exact ⟨l, hl, pureShift e⟩

end Arche.Lessons.NumberFieldUnits.Periodic
