import Arche.Lessons.Next.N1Circle.SphereDegree
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
The cooling tower, adapted from Arche.Lessons.Next.N1Circle.SphereDegree.
The leading form is now x² + y² - z². Evaluating a putative root
at (y,z) = (1,0) suffices over the reals.
-/

namespace Arche.Lessons.Astra.ClaimsDevRingCircleSphereOneMinusHeight1.Tower
open MvPolynomial
open Arche.Lessons.Next.N1Circle.SphereDegree (linear linear_deg top_mul sub_top)
noncomputable section

variable (K : Type*) [Field K]

/-- The polynomial `h = x² + y² - z²`. -/
def h : MvPolynomial (Fin 3) K := X 0 ^ 2 + X 1 ^ 2 - X 2 ^ 2

/-- The ring `S_K = K[x,y,z]/(x² + y² - z² - 1)`. -/
abbrev S := MvPolynomial (Fin 3) K ⧸ Ideal.span {(h K - 1 : MvPolynomial (Fin 3) K)}

variable {K}

/-- The element of `S_K` that a polynomial represents. -/
def mk : MvPolynomial (Fin 3) K →+* S K := Ideal.Quotient.mk _

theorem mk_surj (f : S K) : ∃ F, mk F = f := Ideal.Quotient.mk_surjective f

theorem mk_eq {F G : MvPolynomial (Fin 3) K} : mk F = mk G ↔ ∃ L, F - G = (h K - 1) * L := by
  rw [mk, Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton]
  rfl

theorem no_root [LinearOrder K] [IsStrictOrderedRing K] (l : MvPolynomial (Fin 2) K) :
    l ^ 2 ≠ -(X 0 ^ 2 - X 1 ^ 2) := by
  intro e
  have E := congrArg (eval ![(1 : K),0]) e
  simp at E
  exact (not_lt_of_ge (sq_nonneg _)) (E.trans_lt (by norm_num))

theorem h_irreducible [LinearOrder K] [IsStrictOrderedRing K] : Irreducible (h K) := by
  let e := finSuccEquiv K 2
  rw [← MulEquiv.irreducible_iff e]
  have he : e (h K) = Polynomial.X ^ 2 + Polynomial.C (X 0 ^ 2 - X 1 ^ 2) := by
    have h1 : e (X 1) = Polynomial.C (X 0) := finSuccEquiv_X_succ (j := 0)
    have h2 : e (X 2) = Polynomial.C (X 1) := finSuccEquiv_X_succ (j := 1)
    simp only [h, map_sub, map_add, map_pow, h1, h2]
    rw [show e (X 0) = Polynomial.X from finSuccEquiv_X_zero]
    ring
  rw [he]
  have hd : (Polynomial.X ^ 2 + Polynomial.C (X 0 ^ 2 - X 1 ^ 2 : MvPolynomial (Fin 2) K)).natDegree
      = 2 := Polynomial.natDegree_X_pow_add_C
  rw [(Polynomial.monic_X_pow_add_C _ two_ne_zero).irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [hd]) (by rw [hd]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun l hl => no_root l ?_
  have := (Polynomial.mem_roots'.mp hl).2
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] at this
  linear_combination this

/-- `K[x,y,z]` has unique factorisation, so `h` is prime. -/
theorem h_prime [LinearOrder K] [IsStrictOrderedRing K] : Prime (h K) := h_irreducible.prime

theorem h_homogeneous : (h K).IsHomogeneous 2 :=
  ((isHomogeneous_X_pow 0 2).add (isHomogeneous_X_pow 1 2)).sub (isHomogeneous_X_pow 2 2)

theorem deg_h [LinearOrder K] [IsStrictOrderedRing K] : (h K).totalDegree = 2 := h_homogeneous.totalDegree h_prime.ne_zero

theorem deg_h_sub [LinearOrder K] [IsStrictOrderedRing K] : (h K - 1).totalDegree = 2 := by
  rw [sub_eq_add_neg, totalDegree_add_eq_left_of_totalDegree_lt, deg_h]
  rw [totalDegree_neg, totalDegree_one, deg_h]
  norm_num

theorem h_sub_ne [LinearOrder K] [IsStrictOrderedRing K] : h K - 1 ≠ 0 := fun e => by
  have := deg_h_sub (K := K)
  rw [e, totalDegree_zero] at this
  omega

/-! ## Parts of highest degree -/

/-- The part of highest degree of a multiple of `h - 1` is a multiple of `h`. -/
theorem top_multiple [LinearOrder K] [IsStrictOrderedRing K] {L : MvPolynomial (Fin 3) K} {N : ℕ}
    (hN : ((h K - 1) * L).totalDegree ≤ N) : h K ∣ homogeneousComponent N ((h K - 1) * L) := by
  by_cases hL : L = 0
  · simp [hL]
  rw [totalDegree_mul_of_isDomain h_sub_ne hL, deg_h_sub] at hN
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ N by omega)
  rw [top_mul deg_h_sub.le (by omega), map_sub, homogeneousComponent_eq_zero (n := 2) (φ := 1)
    (by rw [totalDegree_one]; norm_num), sub_zero,
    homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr h_homogeneous), ite_eq_left rfl]
  exact dvd_mul_right _ _

/-! ## The degree -/

/-- `deg f` is the least degree of a polynomial that represents `f`. -/
def deg (f : S K) : ℕ := sInf {n | ∃ F, mk F = f ∧ F.totalDegree = n}

theorem exists_rep (f : S K) : ∃ F, mk F = f ∧ F.totalDegree = deg f := by
  obtain ⟨F, hF⟩ := mk_surj f
  exact Nat.sInf_mem (s := {n | ∃ F, mk F = f ∧ F.totalDegree = n}) ⟨_, F, hF, rfl⟩

theorem deg_le (F : MvPolynomial (Fin 3) K) : deg (mk F) ≤ F.totalDegree :=
  Nat.sInf_le ⟨F, rfl, rfl⟩

variable [LinearOrder K] [IsStrictOrderedRing K]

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

/-- If `FG` represents the same element as `H`, the degree of `H` is at least `m + n`. -/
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

/-- `f g ≠ 0` if `f, g ≠ 0`. -/
theorem mul_ne {f g : S K} (hf : f ≠ 0) (hg : g ≠ 0) : f * g ≠ 0 := fun e =>
  deg_product hf hg 0 (by rw [map_zero, e]) (Or.inr rfl)

/-- Degrees add. -/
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

/-- `S_K` is an integral domain. -/
instance : IsDomain (S K) :=
  have : NoZeroDivisors (S K) := ⟨fun {f g} e => by
    by_contra no
    rw [not_or] at no
    exact mul_ne no.1 no.2 e⟩
  have : Nontrivial (S K) := ⟨0, 1, fun e => by
    have := eq_of_mk_eq (K := K) (F := 0) (G := 1) (by simp) (by simp) (by simpa using e)
    exact zero_ne_one this⟩
  NoZeroDivisors.to_isDomain _

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem deg_eq_zero_iff (f : S K) : deg f = 0 ↔ ∃ c : K, f = mk (C c) := by
  constructor
  · intro e
    obtain ⟨F, rfl, hF⟩ := exists_rep f
    exact ⟨_, congrArg mk (totalDegree_eq_zero_iff_eq_C.mp (hF.trans e))⟩
  · rintro ⟨c, rfl⟩
    exact Nat.le_zero.mp ((deg_le _).trans (totalDegree_C c).le)

/-- The units are the elements of degree `0` other than `0`. -/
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

/-- Elements of degree `1` are irreducible. -/
theorem irreducible_of_deg {f : S K} (hf : f ≠ 0) (h1 : deg f = 1) : Irreducible f := by
  refine ⟨fun hu => by rw [isUnit_iff_deg hf] at hu; omega, fun a b e => ?_⟩
  subst e
  have ha := left_ne_zero_of_mul hf
  have hb := right_ne_zero_of_mul hf
  rw [deg_mul ha hb] at h1
  rw [isUnit_iff_deg ha, isUnit_iff_deg hb]
  omega

/-- No combination of `1, x, y, z` with coefficients that are not all `0` represents `0`. -/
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

theorem factors :
    let p : S ℝ := mk (linear 0 1 0 (-1))
    let q : S ℝ := mk (linear 0 1 0 1)
    let r : S ℝ := mk (linear 1 0 (-1) 0)
    let s : S ℝ := mk (linear 1 0 1 0)
    p * q = r * s ∧ (Irreducible p ∧ Irreducible q ∧ Irreducible r ∧ Irreducible s) ∧
      ([p, q, r, s].Pairwise fun a b => ¬ a ∣ b) ∧ ¬ Prime r := by
  have irr {d a b c : ℝ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) : Irreducible (mk (linear d a b c)) :=
    irreducible_of_deg (linear_ne h) (linear_deg_one h)
  intro p q r s
  have E : p * q = r * s := by
    unfold p q r s
    rw [← map_mul, ← map_mul, mk_eq]
    refine ⟨1, ?_⟩
    simp only [linear, h, C_0, C_1, C_neg]
    ring
  refine ⟨E, ⟨irr (by simp), irr (by simp), irr (by simp), irr (by simp)⟩, ?_, ?_⟩
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
    refine ⟨⟨fun e => ?_, fun e => ?_, fun e => ?_⟩, ⟨fun e => ?_, fun e => ?_⟩, fun e => ?_⟩ <;>
      obtain ⟨k, h1, h2, h3, h4⟩ := linear_dvd (by simp) (by simp) e <;> linarith
  · intro P
    rcases P.dvd_or_dvd (show r ∣ p*q from ⟨s,E⟩) with e|e <;>
      obtain ⟨k, _, h2, _⟩ := linear_dvd (by simp) (by simp) e <;> simp at h2

theorem tower :
    let x : S ℝ := mk (X 0)
    let y : S ℝ := mk (X 1)
    let z : S ℝ := mk (X 2)
    ¬ Prime (1-y) ∧ (x-z)*(x+z) = (1-y)*(1+y) ∧
      (Irreducible (x-z) ∧ Irreducible (x+z) ∧ Irreducible (1-y) ∧ Irreducible (1+y)) ∧
      ([x-z,x+z,1-y,1+y].Pairwise fun a b => ¬ a ∣ b) ∧
      ∀ f t z' : ℝ, z' = t ∨ z' = -t →
        (Real.cos f + t * Real.sin f)^2 + (Real.sin f - t * Real.cos f)^2 - z'^2 = 1 := by
  have F := factors
  simp only [linear, C_0, zero_mul, one_mul, neg_mul, zero_add, add_zero,
    map_add, map_neg, map_one, ← sub_eq_add_neg, map_sub] at F
  refine ⟨F.2.2.2,F.1,F.2.1,F.2.2.1,?_⟩
  rintro f t z' (e|e) <;> rw [e] <;> linear_combination (1+t^2) * Real.sin_sq_add_cos_sq f

end
end Arche.Lessons.Astra.ClaimsDevRingCircleSphereOneMinusHeight1.Tower
