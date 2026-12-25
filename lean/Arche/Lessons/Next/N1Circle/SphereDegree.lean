import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic

/-!
# The degree on the sphere

Steps 2 and 3 of the proof of `ring.circle.sphere`: the ring `S_K = K[x,y,z]/(x² + y² + z² - 1)` has
a degree that is additive, and over a field with a square root of `-1` its factorisation is not
unique.
-/

namespace Arche.Lessons.Next.N1Circle.SphereDegree

open MvPolynomial

noncomputable section

variable (K : Type*) [Field K]

/-- The polynomial `h = x² + y² + z²`. -/
def h : MvPolynomial (Fin 3) K := X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2

/-- The ring `S_K = K[x,y,z]/(x² + y² + z² - 1)`. -/
abbrev S := MvPolynomial (Fin 3) K ⧸ Ideal.span {(h K - 1 : MvPolynomial (Fin 3) K)}

variable {K}

/-- The element of `S_K` that a polynomial represents. -/
def mk : MvPolynomial (Fin 3) K →+* S K := Ideal.Quotient.mk _

theorem mk_surj (f : S K) : ∃ F, mk F = f := Ideal.Quotient.mk_surjective f

theorem mk_eq {F G : MvPolynomial (Fin 3) K} : mk F = mk G ↔ ∃ L, F - G = (h K - 1) * L := by
  rw [mk, Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton]
  rfl

/-- The equation of the sphere. -/
theorem sphere_eq : mk (X 0) ^ 2 + mk (X 1) ^ 2 + mk (X 2) ^ 2 = (1 : S K) := by
  rw [← map_pow, ← map_pow, ← map_pow, ← map_add, ← map_add, ← map_one mk, mk_eq]
  exact ⟨1, by rw [mul_one]; rfl⟩

/-! ## The polynomial `h` is prime -/

/-- If `l² = -(y² + z²)` and `l` has the linear part `b y + c z`, then `b² = c² = -1` and
`2 b c = 0`. The numbers `b`, `c` are the derivatives of `l` at `0`. -/
theorem no_root [CharZero K] (l : MvPolynomial (Fin 2) K) : l ^ 2 ≠ -(X 0 ^ 2 + X 1 ^ 2) := by
  intro e
  have l0 : constantCoeff l = 0 := by simpa using congrArg (eval 0) e
  have two : (2 : K) ≠ 0 := two_ne_zero
  -- the second derivatives of both sides at `0`
  have d (i j : Fin 2) := congrArg (fun p => eval 0 (pderiv i (pderiv j p))) e
  have d00 := d 0 0
  have d11 := d 1 1
  have d01 := d 0 1
  simp [pow_two, Derivation.leibniz, l0, pderiv_X] at d00 d11 d01
  have b2 : constantCoeff (pderiv 0 l) ^ 2 = -1 := mul_left_cancel₀ two (by linear_combination d00)
  have c2 : constantCoeff (pderiv 1 l) ^ 2 = -1 := mul_left_cancel₀ two (by linear_combination d11)
  have bc : constantCoeff (pderiv 0 l) * constantCoeff (pderiv 1 l) = 0 := by
    rcases d01 with e | e <;> simp [e]
  have : (1 : K) = 0 := by
    linear_combination c2 - constantCoeff (pderiv 1 l) ^ 2 * b2 +
      constantCoeff (pderiv 0 l) * constantCoeff (pderiv 1 l) * bc
  exact one_ne_zero this

/-- Step 2. `h` is irreducible: as a polynomial in `x` over `K[y,z]` it is `x² + (y² + z²)`, and a
factorisation would be `(x + l)(x - l)`. -/
theorem h_irreducible [CharZero K] : Irreducible (h K) := by
  let e := finSuccEquiv K 2
  rw [← MulEquiv.irreducible_iff e]
  have he : e (h K) = Polynomial.X ^ 2 + Polynomial.C (X 0 ^ 2 + X 1 ^ 2) := by
    have h1 : e (X 1) = Polynomial.C (X 0) := finSuccEquiv_X_succ (j := 0)
    have h2 : e (X 2) = Polynomial.C (X 1) := finSuccEquiv_X_succ (j := 1)
    simp only [h, map_add, map_pow, h1, h2]
    rw [show e (X 0) = Polynomial.X from finSuccEquiv_X_zero]
    ring
  rw [he]
  have hd : (Polynomial.X ^ 2 + Polynomial.C (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) K)).natDegree
      = 2 := Polynomial.natDegree_X_pow_add_C
  rw [(Polynomial.monic_X_pow_add_C _ two_ne_zero).irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [hd]) (by rw [hd]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun l hl => no_root l ?_
  have := (Polynomial.mem_roots'.mp hl).2
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] at this
  linear_combination this

/-- `K[x,y,z]` has unique factorisation, so `h` is prime. -/
theorem h_prime [CharZero K] : Prime (h K) := h_irreducible.prime

theorem h_homogeneous : (h K).IsHomogeneous 2 :=
  ((isHomogeneous_X_pow 0 2).add (isHomogeneous_X_pow 1 2)).add (isHomogeneous_X_pow 2 2)

theorem deg_h [CharZero K] : (h K).totalDegree = 2 := h_homogeneous.totalDegree h_prime.ne_zero

theorem deg_h_sub [CharZero K] : (h K - 1).totalDegree = 2 := by
  rw [sub_eq_add_neg, totalDegree_add_eq_left_of_totalDegree_lt, deg_h]
  rw [totalDegree_neg, totalDegree_one, deg_h]
  norm_num

theorem h_sub_ne [CharZero K] : h K - 1 ≠ 0 := fun e => by
  have := deg_h_sub (K := K)
  rw [e, totalDegree_zero] at this
  omega

/-! ## Parts of highest degree -/

/-- The part of degree `m + n` of a product of polynomials of degrees at most `m` and `n`. -/
theorem top_mul {F G : MvPolynomial (Fin 3) K} {m n : ℕ} (hF : F.totalDegree ≤ m)
    (hG : G.totalDegree ≤ n) : homogeneousComponent (m + n) (F * G) =
      homogeneousComponent m F * homogeneousComponent n G := by
  classical
  ext d
  have low {P : MvPolynomial (Fin 3) K} {k : ℕ} (hP : P.totalDegree ≤ k) {a : Fin 3 →₀ ℕ}
      (ha : k < a.degree) : P.coeff a = 0 := by
    by_contra ne
    have := le_totalDegree (mem_support_iff.mpr ne)
    exact absurd (this.trans hP) (not_le.mpr ha)
  rw [coeff_homogeneousComponent, coeff_mul, coeff_mul]
  split_ifs with hd
  · refine Finset.sum_congr rfl fun ⟨a, b⟩ hab => ?_
    have hs : a.degree + b.degree = m + n := by
      rw [← hd, ← Finset.mem_antidiagonal.mp hab, map_add]
    simp only [coeff_homogeneousComponent]
    by_cases ha : a.degree = m
    · rw [ite_eq_left ha, ite_eq_left (by omega)]
    · rw [ite_eq_right ha, zero_mul]
      rcases lt_or_gt_of_ne ha with h | h
      · rw [low hG (by omega), mul_zero]
      · rw [low hF h, zero_mul]
  · refine (Finset.sum_eq_zero fun ⟨a, b⟩ hab => ?_).symm
    simp only [coeff_homogeneousComponent]
    by_cases ha : a.degree = m
    · by_cases hb : b.degree = n
      · exact absurd (by rw [← Finset.mem_antidiagonal.mp hab, map_add, ha, hb]) hd
      · rw [ite_eq_right hb, mul_zero]
    · rw [ite_eq_right ha, zero_mul]

/-- The part of highest degree of a multiple of `h - 1` is a multiple of `h`. -/
theorem top_multiple [CharZero K] {L : MvPolynomial (Fin 3) K} {N : ℕ}
    (hN : ((h K - 1) * L).totalDegree ≤ N) : h K ∣ homogeneousComponent N ((h K - 1) * L) := by
  by_cases hL : L = 0
  · simp [hL]
  rw [totalDegree_mul_of_isDomain h_sub_ne hL, deg_h_sub] at hN
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ N by omega)
  rw [top_mul deg_h_sub.le (by omega), map_sub, homogeneousComponent_eq_zero (n := 2) (φ := 1)
    (by rw [totalDegree_one]; norm_num), sub_zero,
    homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr h_homogeneous), ite_eq_left rfl]
  exact dvd_mul_right _ _

/-- A polynomial minus its part of highest degree. -/
theorem sub_top (F : MvPolynomial (Fin 3) K) (n : ℕ) (hF : F.totalDegree ≤ n) (hn : 0 < n) :
    (F - homogeneousComponent n F).totalDegree < n := by
  rw [totalDegree, Finset.sup_lt_iff hn]
  intro d hd
  rw [mem_support_iff, AddMonoidAlgebra.coeff_sub_apply, coeff_homogeneousComponent] at hd
  change d.degree < n
  by_contra hlt
  by_cases e : d.degree = n
  · simp [e] at hd
  · rw [ite_eq_right e, sub_zero] at hd
    have := le_totalDegree (mem_support_iff.mpr hd)
    exact hlt (lt_of_le_of_ne (this.trans hF) e)

/-! ## The degree -/

/-- `deg f` is the least degree of a polynomial that represents `f`. -/
def deg (f : S K) : ℕ := sInf {n | ∃ F, mk F = f ∧ F.totalDegree = n}

theorem exists_rep (f : S K) : ∃ F, mk F = f ∧ F.totalDegree = deg f := by
  obtain ⟨F, hF⟩ := mk_surj f
  exact Nat.sInf_mem (s := {n | ∃ F, mk F = f ∧ F.totalDegree = n}) ⟨_, F, hF, rfl⟩

theorem deg_le (F : MvPolynomial (Fin 3) K) : deg (mk F) ≤ F.totalDegree :=
  Nat.sInf_le ⟨F, rfl, rfl⟩

variable [CharZero K]

/-- `h` does not divide the part `F_m` of highest degree: if `F_m = h L`, then `F - (h-1) L`
represents `f` with a smaller degree. -/
theorem not_dvd_top {F : MvPolynomial (Fin 3) K} (h0 : mk F ≠ 0) (hF : F.totalDegree = deg (mk F)) :
    ¬ h K ∣ homogeneousComponent F.totalDegree F := by
  rintro ⟨L, hL⟩
  have F0 : F ≠ 0 := by rintro rfl; exact h0 (map_zero _)
  have L0 : L ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hL
    by_cases hm : F.totalDegree = 0
    · rw [hm, totalDegree_eq_zero_iff_eq_C.mp hm] at hL
      rw [homogeneousComponent_zero, coeff_C, ite_eq_left rfl,
        ← totalDegree_eq_zero_iff_eq_C.mp hm] at hL
      exact F0 hL
    · have := sub_top F _ le_rfl (Nat.pos_of_ne_zero hm)
      rw [hL, sub_zero] at this
      exact lt_irrefl _ this
  have dL : 2 + L.totalDegree ≤ F.totalDegree := by
    rw [← deg_h (K := K), ← totalDegree_mul_of_isDomain h_prime.ne_zero L0, ← hL]
    exact (homogeneousComponent_isHomogeneous _ F).totalDegree_le
  have small : (F - (h K - 1) * L).totalDegree < F.totalDegree := by
    have e : F - (h K - 1) * L = (F - homogeneousComponent F.totalDegree F) + L := by rw [hL]; ring
    rw [e]
    exact (totalDegree_add _ _).trans_lt
      (max_lt (sub_top F _ le_rfl (by omega)) (by omega))
  have same : mk (F - (h K - 1) * L) = mk F := mk_eq.mpr ⟨-L, by ring⟩
  have := deg_le (F - (h K - 1) * L)
  rw [same, ← hF] at this
  omega

/-- Step 2. If `FG` represents the same element as `H`, the degree of `H` is at least `m + n`. -/
theorem deg_product {f g : S K} (hf : f ≠ 0) (hg : g ≠ 0) (H : MvPolynomial (Fin 3) K)
    (hH : mk H = f * g) (hlt : H.totalDegree < deg f + deg g ∨ H = 0) : False := by
  obtain ⟨F, rfl, hF⟩ := exists_rep f
  obtain ⟨G, rfl, hG⟩ := exists_rep g
  rw [← hF, ← hG] at hlt
  rw [← map_mul] at hH
  obtain ⟨L, hL⟩ := mk_eq.mp hH.symm
  have top : homogeneousComponent (F.totalDegree + G.totalDegree) ((h K - 1) * L) =
      homogeneousComponent F.totalDegree F * homogeneousComponent G.totalDegree G := by
    rw [← hL, map_sub, top_mul le_rfl le_rfl]
    rcases hlt with hlt | rfl
    · rw [homogeneousComponent_eq_zero _ _ hlt, sub_zero]
    · rw [map_zero, sub_zero]
  have bound : ((h K - 1) * L).totalDegree ≤ F.totalDegree + G.totalDegree := by
    rw [← hL]
    refine (totalDegree_sub _ _).trans (max_le (totalDegree_mul _ _) ?_)
    rcases hlt with hlt | rfl
    · exact hlt.le
    · simp
  have dvd := top_multiple bound
  rw [top] at dvd
  exact (h_prime.dvd_or_dvd dvd).elim (not_dvd_top hf hF) (not_dvd_top hg hG)

/-- Step 2. `f g ≠ 0` if `f, g ≠ 0`. -/
theorem mul_ne {f g : S K} (hf : f ≠ 0) (hg : g ≠ 0) : f * g ≠ 0 := fun e =>
  deg_product hf hg 0 (by rw [map_zero, e]) (Or.inr rfl)

/-- Step 2. Degrees add. -/
theorem deg_mul {f g : S K} (hf : f ≠ 0) (hg : g ≠ 0) : deg (f * g) = deg f + deg g := by
  apply le_antisymm
  · obtain ⟨F, rfl, hF⟩ := exists_rep f
    obtain ⟨G, rfl, hG⟩ := exists_rep g
    rw [← map_mul, ← hF, ← hG]
    exact (deg_le _).trans (totalDegree_mul _ _)
  · obtain ⟨H, hH, e⟩ := exists_rep (f * g)
    by_contra hlt
    exact deg_product hf hg H hH (Or.inl (by omega))

/-- A multiple of `h - 1` other than `0` has degree at least `2`. -/
theorem eq_of_mk_eq {F G : MvPolynomial (Fin 3) K} (hF : F.totalDegree < 2)
    (hG : G.totalDegree < 2) (e : mk F = mk G) : F = G := by
  obtain ⟨L, hL⟩ := mk_eq.mp e
  by_cases L0 : L = 0
  · rw [L0, mul_zero] at hL
    exact sub_eq_zero.mp hL
  · have h1 := totalDegree_mul_of_isDomain h_sub_ne L0
    have h2 := totalDegree_sub F G
    rw [← hL, deg_h_sub] at h1
    have := max_lt hF hG
    omega

/-- Step 2. `S_K` is an integral domain. -/
instance : IsDomain (S K) :=
  have : NoZeroDivisors (S K) := ⟨fun {f g} e => by
    by_contra no
    rw [not_or] at no
    exact mul_ne no.1 no.2 e⟩
  have : Nontrivial (S K) := ⟨0, 1, fun e => by
    have := eq_of_mk_eq (K := K) (F := 0) (G := 1) (by simp) (by simp) (by simpa using e)
    exact zero_ne_one this⟩
  NoZeroDivisors.to_isDomain _

omit [CharZero K] in
theorem deg_eq_zero_iff (f : S K) : deg f = 0 ↔ ∃ c : K, f = mk (C c) := by
  constructor
  · intro e
    obtain ⟨F, rfl, hF⟩ := exists_rep f
    exact ⟨_, congrArg mk (totalDegree_eq_zero_iff_eq_C.mp (hF.trans e))⟩
  · rintro ⟨c, rfl⟩
    exact Nat.le_zero.mp ((deg_le _).trans (totalDegree_C c).le)

/-- Step 2. The units are the elements of degree `0` other than `0`. -/
theorem isUnit_iff_deg {f : S K} (hf : f ≠ 0) : IsUnit f ↔ deg f = 0 := by
  constructor
  · intro hu
    obtain ⟨g, e⟩ := hu.exists_right_inv
    have hg : g ≠ 0 := by rintro rfl; simp at e
    have h1 := deg_mul hf hg
    have h2 : deg (1 : S K) = 0 := (deg_eq_zero_iff _).mpr ⟨1, by simp⟩
    rw [e, h2] at h1
    omega
  · intro e
    obtain ⟨c, rfl⟩ := (deg_eq_zero_iff f).mp e
    have hc : c ≠ 0 := by rintro rfl; simp at hf
    exact ((isUnit_iff_ne_zero.mpr hc).map (C : K →+* MvPolynomial (Fin 3) K)).map mk

/-- Step 2. The units are the constants other than `0`. -/
theorem isUnit_iff (f : S K) : IsUnit f ↔ ∃ c : K, c ≠ 0 ∧ f = mk (C c) := by
  constructor
  · intro hu
    obtain ⟨c, rfl⟩ := (deg_eq_zero_iff f).mp ((isUnit_iff_deg hu.ne_zero).mp hu)
    exact ⟨c, by rintro rfl; simp at hu, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ((isUnit_iff_ne_zero.mpr hc).map (C : K →+* MvPolynomial (Fin 3) K)).map mk

/-- Elements of degree `1` are irreducible. -/
theorem irreducible_of_deg {f : S K} (hf : f ≠ 0) (h1 : deg f = 1) : Irreducible f := by
  refine ⟨fun hu => by rw [isUnit_iff_deg hf] at hu; omega, fun a b e => ?_⟩
  subst e
  have ha := left_ne_zero_of_mul hf
  have hb := right_ne_zero_of_mul hf
  rw [deg_mul ha hb] at h1
  rw [isUnit_iff_deg ha, isUnit_iff_deg hb]
  omega

/-- Step 2. Every nonzero nonunit is a product of irreducible elements, because a splitting into
nonunits lowers the degree. -/
theorem factors (f : S K) (hf : f ≠ 0) (hu : ¬ IsUnit f) :
    ∃ s : Multiset (S K), (∀ q ∈ s, Irreducible q) ∧ s.prod = f := by
  induction hn : deg f using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    by_cases irr : Irreducible f
    · exact ⟨{f}, by simpa using irr, by simp⟩
    · obtain ⟨a, b, e, ua, ub⟩ : ∃ a b, f = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
        by_contra no
        push Not at no
        exact irr ⟨hu, fun a b e => or_iff_not_imp_left.mpr (no a b e)⟩
      subst e
      have ha := left_ne_zero_of_mul hf
      have hb := right_ne_zero_of_mul hf
      rw [deg_mul ha hb] at hn
      have da := mt (isUnit_iff_deg ha).mpr ua
      have db := mt (isUnit_iff_deg hb).mpr ub
      obtain ⟨s, hs, rfl⟩ := ih (deg a) (by omega) a ha ua rfl
      obtain ⟨t, ht, rfl⟩ := ih (deg b) (by omega) b hb ub rfl
      refine ⟨s + t, fun q hq => ?_, Multiset.prod_add s t⟩
      exact (Multiset.mem_add.mp hq).elim (hs q) (ht q)

/-! ## Two factorisations over a field with `i² = -1` -/

/-- The linear polynomial `d + a x + b y + c z`. -/
def linear (d a b c : K) : MvPolynomial (Fin 3) K := C d + C a * X 0 + C b * X 1 + C c * X 2

omit [CharZero K] in
theorem linear_deg (d a b c : K) : (linear d a b c).totalDegree < 2 := by
  have hX (a : K) (i : Fin 3) : (C a * X i : MvPolynomial (Fin 3) K).totalDegree ≤ 1 :=
    (totalDegree_mul _ _).trans (by simp)
  have : (linear d a b c).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le
      ((totalDegree_add _ _).trans (max_le (by simp) (hX a 0))) (hX b 1))) (hX c 2))
  omega

/-- Step 3. No combination of `1, x, y, z` with coefficients that are not all `0` represents `0`. -/
theorem linear_unique {d a b c d' a' b' c' : K}
    (e : mk (linear d a b c) = mk (linear d' a' b' c')) : d = d' ∧ a = a' ∧ b = b' ∧ c = c' := by
  have h := eq_of_mk_eq (linear_deg _ _ _ _) (linear_deg _ _ _ _) e
  have v (x y z : K) := congrArg (eval ![x, y, z]) h
  have h0 := v 0 0 0
  have h1 := v 1 0 0
  have h2 := v 0 1 0
  have h3 := v 0 0 1
  simp [linear] at h0 h1 h2 h3
  subst h0
  exact ⟨rfl, add_left_cancel h1, add_left_cancel h2, add_left_cancel h3⟩

theorem linear_ne {d a b c : K} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) : mk (linear d a b c) ≠ 0 := by
  intro e
  have := linear_unique (d' := 0) (a' := 0) (b' := 0) (c' := 0) (e.trans (by simp [linear]))
  tauto

theorem linear_deg_one {d a b c : K} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    deg (mk (linear d a b c)) = 1 := by
  have h1 := (deg_le (linear d a b c)).trans_lt (linear_deg _ _ _ _)
  have h2 : deg (mk (linear d a b c)) ≠ 0 := fun e => by
    obtain ⟨k, hk⟩ := (deg_eq_zero_iff _).mp e
    have := linear_unique (d' := k) (a' := 0) (b' := 0) (c' := 0) (hk.trans (by simp [linear]))
    tauto
  omega

/-- If a linear element divides a linear element, they are proportional. -/
theorem linear_dvd {d a b c d' a' b' c' : K} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (h' : a' ≠ 0 ∨ b' ≠ 0 ∨ c' ≠ 0) (dvd : mk (linear d a b c) ∣ mk (linear d' a' b' c')) :
    ∃ k : K, d' = k * d ∧ a' = k * a ∧ b' = k * b ∧ c' = k * c := by
  obtain ⟨g, e⟩ := dvd
  have hg : g ≠ 0 := by
    rintro rfl
    exact linear_ne h' (by rw [e, mul_zero])
  have dg := deg_mul (linear_ne (d := d) h) hg
  rw [← e, linear_deg_one h, linear_deg_one h'] at dg
  obtain ⟨k, rfl⟩ := (deg_eq_zero_iff g).mp (by omega)
  refine ⟨k, linear_unique (e.trans ?_)⟩
  rw [← map_mul]
  congr 1
  simp only [linear, C_mul]
  ring

/-- Step 3. If `i² = -1` in `K`, then `(x + iy)(x - iy) = (1 - z)(1 + z)` are two factorisations of
one element of `S_K` into irreducible elements, and no two of the four factors are associates. -/
theorem two_factorisations {i : K} (hi : i * i = -1) :
    let p := mk (linear 0 1 i 0)
    let q := mk (linear 0 1 (-i) 0)
    let r := mk (linear 1 0 0 (-1))
    let s := mk (linear 1 0 0 1)
    p * q = r * s ∧ (Irreducible p ∧ Irreducible q ∧ Irreducible r ∧ Irreducible s) ∧
      ([p, q, r, s].Pairwise fun a b => ¬ a ∣ b) := by
  have i0 : i ≠ 0 := by rintro rfl; simp at hi
  have irr {d a b c : K} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) : Irreducible (mk (linear d a b c)) :=
    irreducible_of_deg (linear_ne h) (linear_deg_one h)
  have o : (1 : K) ≠ 0 := one_ne_zero
  have o' : (-1 : K) ≠ 0 := neg_ne_zero.mpr o
  refine ⟨?_, ⟨irr (by simp), irr (by simp), irr (by simp), irr (by simp)⟩, ?_⟩
  · have hi' : (C i * C i : MvPolynomial (Fin 3) K) = -1 := by rw [← C_mul, hi]; simp
    rw [← map_mul, ← map_mul, mk_eq]
    refine ⟨1, ?_⟩
    simp only [linear, h, C_0, C_1, C_neg]
    linear_combination (-X 1 ^ 2) * hi'
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
    refine ⟨⟨fun e => ?_, fun e => ?_, fun e => ?_⟩, ⟨fun e => ?_, fun e => ?_⟩, fun e => ?_⟩ <;>
      obtain ⟨k, h1, h2, h3, h4⟩ := linear_dvd (by simp) (by simp) e
    · have : (2 : K) * i = 0 := by linear_combination h3 * (-1) + i * h2
      exact mul_ne_zero two_ne_zero i0 this
    · simp at h1
    · simp at h1
    · simp at h1
    · simp at h1
    · have : (2 : K) = 0 := by linear_combination h4 + h1
      exact two_ne_zero this

/-- Step 3. So factorisation is not unique in `S_K`. -/
theorem not_unique {i : K} (hi : i * i = -1) : ¬ UniqueFactorizationMonoid (S K) := by
  intro _
  obtain ⟨e, ⟨hp, -, -, -⟩, no⟩ := two_factorisations hi
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at no
  rcases hp.prime.dvd_or_dvd (Dvd.intro _ e) with h | h
  · exact no.1.2.1 h
  · exact no.1.2.2 h

end

end Arche.Lessons.Next.N1Circle.SphereDegree
