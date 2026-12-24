import Arche.Lessons.EllipticCurves.GroupIdeals
namespace Arche.Lessons.EllipticCurves.GroupClasses
open Ideal Polynomial GroupIdeals
variable {K : Type*} [Field K]

/-- The cubic `f`. -/
noncomputable def cubic (a b : K) : K[X] := X^3+C a*X+C b

/-- The ring `A = K[x,y]/(y²-f)`: its elements are the pairs `u+vy` with `u,v ∈ K[x]`,
and `y² = f`. -/
abbrev A (a b : K) := QuadraticAlgebra K[X] (cubic a b) 0

variable {a b : K}
/-- The function `x`. -/
noncomputable def x' (a b : K) : A a b := algebraMap K[X] _ X
/-- The function `y`. -/
noncomputable def y' (a b : K) : A a b := QuadraticAlgebra.omega

lemma const (t : K) : algebraMap K (A a b) t = algebraMap K[X] _ (C t) := rfl

lemma curve : (y' a b)^2 = (x' a b)^3+algebraMap K _ a*x' a b+algebraMap K _ b := by
  rw [const, const, x', ← map_pow, ← map_mul, ← map_add, ← map_add]
  rw [pow_two, y', QuadraticAlgebra.omega_mul_omega_eq_mk]
  rfl

/-- `N(u+vy) = u²-fv²`. -/
noncomputable def N (g : A a b) : K[X] := g.re^2-cubic a b*g.im^2

lemma norm_eq (g : A a b) : algebraMap K[X] _ (N g) = g*star g := by
  apply QuadraticAlgebra.ext
  · rw [QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, N]
    ring
  · rw [QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
    ring

lemma cubicMonic : (cubic a b).Monic := by unfold cubic; monicity!
lemma cubicDegree : (cubic a b).natDegree = 3 := by unfold cubic; compute_degree!

/-- The degrees of `u²` and `fv²` are even and odd, so the larger one survives. -/
lemma norm_degree (g : A a b) (h : g.im ≠ 0) :
    (N g).natDegree = max (2*g.re.natDegree) (3+2*g.im.natDegree) := by
  have e : (cubic a b*g.im^2).natDegree = 3+2*g.im.natDegree := by
    rw [cubicMonic.natDegree_mul' (pow_ne_zero 2 h), cubicDegree, natDegree_pow]
  have e' : (g.re^2).natDegree = 2*g.re.natDegree := natDegree_pow _ _
  rcases lt_or_gt_of_ne (show 2*g.re.natDegree ≠ 3+2*g.im.natDegree by omega) with l | l
  · rw [N, natDegree_sub_eq_right_of_natDegree_lt (by omega), e, max_eq_right l.le]
  · rw [N, natDegree_sub_eq_left_of_natDegree_lt (by omega), e', max_eq_left l.le]

lemma norm_degree_zero (g : A a b) (h : g.im = 0) : (N g).natDegree = 2*g.re.natDegree := by
  simp [N, h, natDegree_pow]

/-- The norm never has the degree one. -/
lemma norm_degree_ne_one (g : A a b) : (N g).natDegree ≠ 1 := by
  by_cases h : g.im = 0
  · rw [norm_degree_zero g h]; omega
  · rw [norm_degree g h]; omega

lemma eq_zero_of_norm {g : A a b} (h : N g = 0) : g = 0 := by
  by_cases e : g.im = 0
  · have : g.re = 0 := by simpa [N, e] using h
    exact QuadraticAlgebra.ext this e
  · have := norm_degree g e
    rw [h, natDegree_zero] at this
    omega

/-- `A` has no zero divisors. -/
instance : IsDomain (A a b) := by
  have : NoZeroDivisors (A a b) := ⟨fun {g h} e => by
    have : N g*N h = 0 := by
      apply QuadraticAlgebra.algebraMap_injective (a := cubic a b) (b := 0)
      rw [map_mul, norm_eq, norm_eq, map_zero]
      linear_combination star g*star h*e
    exact (mul_eq_zero.mp this).imp eq_zero_of_norm eq_zero_of_norm⟩
  exact NoZeroDivisors.to_isDomain _

/-- The ideal of the point `(x,y)`. -/
noncomputable abbrev I (a b x y : K) : Ideal (A a b) := pointIdeal (x' a b) (y' a b) x y

lemma x_sub (x : K) : x' a b-algebraMap K _ x = algebraMap K[X] _ (X-C x) := by
  rw [x', const, map_sub]

/-- Conjugation sends `I_P` to `I_{-P}`. -/
lemma conj_I (x y : K) : Ideal.map (starRingEnd (A a b)) (I a b x y) = I a b x (-y) := by
  have s1 : starRingEnd (A a b) (x' a b-algebraMap K _ x) = x' a b-algebraMap K _ x := by
    rw [x_sub]; ext <;> simp [starRingEnd_apply]
  have s2 : starRingEnd (A a b) (y' a b-algebraMap K _ y) =
      -(y' a b-algebraMap K _ (-y)) := by
    rw [const, const]; ext <;> simp [starRingEnd_apply, y']
  rw [I, pointIdeal, map_span, Set.image_insert_eq, Set.image_singleton, s1, s2,
    span_insert, span_singleton_neg, ← span_insert, I, pointIdeal]

/-- Polynomials in `x` with one ideal in `A` differ by a constant factor. -/
lemma associated_of_span {p q : K[X]}
    (h : span {algebraMap K[X] (A a b) p} = span {algebraMap K[X] (A a b) q}) :
    Associated p q := by
  have := span_singleton_eq_span_singleton.mp h
  exact associated_of_dvd_dvd (QuadraticAlgebra.algebraMap_dvd_iff_dvd.mp this.dvd)
    (QuadraticAlgebra.algebraMap_dvd_iff_dvd.mp this.symm.dvd)

/-- Ideals are equivalent if `gI = hJ` with `g,h ≠ 0`; products respect this. -/
noncomputable def equivalence (a b : K) : Con (Ideal (A a b)) where
  r I J := ∃ g h : A a b, g ≠ 0 ∧ h ≠ 0 ∧ span {g}*I = span {h}*J
  iseqv := {
    refl := fun _ => ⟨1, 1, one_ne_zero, one_ne_zero, rfl⟩
    symm := fun ⟨g, h, ng, nh, e⟩ => ⟨h, g, nh, ng, e.symm⟩
    trans := fun {I J M} ⟨g, h, ng, nh, e⟩ ⟨g', h', ng', nh', e'⟩ =>
      ⟨g*g', h*h', mul_ne_zero ng ng', mul_ne_zero nh nh', by
        rw [← span_singleton_mul_span_singleton, ← span_singleton_mul_span_singleton]
        calc _ = span {g'}*(span {g}*I) := by ac_rfl
          _ = span {h}*(span {g'}*J) := by rw [e]; ac_rfl
          _ = _ := by rw [e']; ac_rfl⟩ }
  mul' := fun {I J M L} ⟨g, h, ng, nh, e⟩ ⟨g', h', ng', nh', e'⟩ =>
    ⟨g*g', h*h', mul_ne_zero ng ng', mul_ne_zero nh nh', by
      rw [← span_singleton_mul_span_singleton, ← span_singleton_mul_span_singleton]
      calc _ = (span {g}*I)*(span {g'}*M) := by ac_rfl
        _ = (span {h}*J)*(span {h'}*L) := by rw [e, e']
        _ = _ := by ac_rfl⟩

/-- The class of an ideal. -/
noncomputable def cls (J : Ideal (A a b)) : (equivalence a b).Quotient := (J : (equivalence a b).Quotient)

lemma cls_mul (J M : Ideal (A a b)) : cls (J*M) = cls J*cls M := rfl

lemma cls_principal {g : A a b} (h : g ≠ 0) : cls (span {g}) = 1 := by
  refine (Con.eq _).mpr ⟨1, g, one_ne_zero, h, ?_⟩
  simp

/-- An ideal equivalent to `A` is principal. -/
lemma principal {J : Ideal (A a b)} (h : cls J = 1) : ∃ k, J = span {k} := by
  obtain ⟨g, h, ng, -, e⟩ := (Con.eq _).mp h
  rw [mul_one] at e
  have m : h ∈ span {g}*J := by rw [e]; exact mem_span_singleton_self h
  obtain ⟨k, -, hk⟩ := Ideal.mem_span_singleton_mul.mp m
  refine ⟨k, span_singleton_mul_right_injective ng ?_⟩
  change span {g}*J = span {g}*span {k}
  rw [span_singleton_mul_span_singleton, hk, e]

/-- If `J = (k)`, then `J` times its conjugate is `(N(k))`. -/
lemma conj_product {J : Ideal (A a b)} {k : A a b} (h : J = span {k}) :
    J*Ideal.map (starRingEnd (A a b)) J = span {algebraMap K[X] _ (N k)} := by
  rw [h, map_span, Set.image_singleton, span_singleton_mul_span_singleton, norm_eq]; rfl

section
variable (two : (2:K) ≠ 0) (disc : 4*a^3+27*b^2 ≠ 0)
include two disc

/-- Step 1 in `A`. -/
lemma step1 {x y : K} (h : y^2 = x^3+a*x+b) :
    I a b x y*I a b x (-y) = span {algebraMap K[X] _ (X-C x)} := by
  rw [← x_sub]; exact opposite two disc h curve

/-- nt.elliptic.group.proof step 3, first half: `I_P` is not equivalent to `A`. -/
theorem not_trivial {x y : K} (h : y^2 = x^3+a*x+b) : cls (I a b x y) ≠ 1 := by
  intro e
  obtain ⟨k, hk⟩ := principal e
  have p := conj_product hk
  rw [conj_I, step1 two disc h] at p
  apply norm_degree_ne_one k
  rw [← natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (associated_of_span p)),
    natDegree_X_sub_C]

/-- Step 1, the consequence: `I_P` can be cancelled. -/
lemma cancel {x y : K} (h : y^2 = x^3+a*x+b) {J M : Ideal (A a b)}
    (e : I a b x y*J = I a b x y*M) : J = M := by
  have n : algebraMap K[X] (A a b) (X-C x) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ QuadraticAlgebra.algebraMap_injective]; exact X_sub_C_ne_zero x
  apply span_singleton_mul_right_injective n
  change span {_}*J = span {_}*M
  rw [← step1 two disc h, mul_comm (I a b x y), mul_assoc, e, mul_assoc]

lemma ideal_injective {x y z w : K} (h : y^2 = x^3+a*x+b) (k : w^2 = z^3+a*z+b)
    (hx : x = z) (e : I a b x y = I a b z w) : y = w := by
  subst hx
  have yw : (y-w)*(y+w) = 0 := by linear_combination h-k
  by_contra n
  have s := (mul_eq_zero.mp yw).resolve_left (sub_ne_zero.mpr n)
  -- the ideal contains `y - y₀` and `y - w`, hence a constant
  have m : algebraMap K (A a b) (y-w) ∈ I a b x y := by
    have m1 : y' a b-algebraMap K _ w ∈ I a b x y := by rw [e]; exact subset_span (by simp)
    have m2 : y' a b-algebraMap K _ y ∈ I a b x y := subset_span (by simp)
    convert Ideal.sub_mem _ m1 m2 using 1
    rw [map_sub]; ring
  have t : I a b x y = ⊤ := (Ideal.eq_top_of_isUnit_mem _ m
    ((IsUnit.mk0 _ (sub_ne_zero.mpr n)).map _))
  apply not_trivial two disc h
  rw [t, ← Ideal.one_eq_top]; rfl

/-- nt.elliptic.group.proof step 3, second half: equivalent `I_P`, `I_Q` have `P = Q`. -/
theorem class_injective {x y z w : K} (h : y^2 = x^3+a*x+b) (k : w^2 = z^3+a*z+b)
    (e : cls (I a b x y) = cls (I a b z w)) : x = z ∧ y = w := by
  have k' : (-w)^2 = z^3+a*z+b := by rw [neg_sq, k]
  have h' : (-y)^2 = x^3+a*x+b := by rw [neg_sq, h]
  have nz (t : K) : algebraMap K[X] (A a b) (X-C t) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ QuadraticAlgebra.algebraMap_injective]; exact X_sub_C_ne_zero t
  -- `I_P I_{-Q}` is equivalent to `I_Q I_{-Q}`, so it is principal
  have pr : cls (I a b x y*I a b z (-w)) = 1 := by
    rw [cls_mul, e, ← cls_mul, step1 two disc k, cls_principal (nz z)]
  obtain ⟨g, hg⟩ := principal pr
  have p := conj_product hg
  rw [Ideal.map_mul, conj_I, conj_I, neg_neg] at p
  have as : Associated ((X-C x)*(X-C z)) (N g) := by
    apply associated_of_span (a := a) (b := b)
    rw [← p, map_mul, ← span_singleton_mul_span_singleton, ← step1 two disc h,
      ← step1 two disc k]
    ac_rfl
  have deg : (N g).natDegree = 2 := by
    rw [← natDegree_eq_of_degree_eq (degree_eq_degree_of_associated as),
      natDegree_mul (X_sub_C_ne_zero x) (X_sub_C_ne_zero z)]
    simp
  have v : g.im = 0 := by
    by_contra v
    rw [norm_degree g v] at deg
    omega
  have du : g.re.natDegree = 1 := by rw [norm_degree_zero g v] at deg; omega
  have sq : N g = g.re^2 := by simp [N, v]
  rw [sq] at as
  have rx : X-C x ∣ g.re := (prime_X_sub_C x).dvd_of_dvd_pow ((dvd_mul_right _ _).trans as.dvd)
  have rz : X-C z ∣ g.re := (prime_X_sub_C z).dvd_of_dvd_pow ((dvd_mul_left _ _).trans as.dvd)
  have nu : g.re ≠ 0 := by intro t; rw [t, natDegree_zero] at du; omega
  have ax : Associated (X-C x) g.re :=
    associated_of_dvd_of_natDegree_le rx nu (by rw [du, natDegree_X_sub_C])
  have az : Associated (X-C z) g.re :=
    associated_of_dvd_of_natDegree_le rz nu (by rw [du, natDegree_X_sub_C])
  have xz : x = z := by
    have := eq_of_monic_of_associated (monic_X_sub_C x) (monic_X_sub_C z) (ax.trans az.symm)
    simpa using this
  have gg : g = algebraMap K[X] _ g.re := QuadraticAlgebra.ext rfl v
  have same : I a b x y*I a b x (-y) = I a b x y*I a b z (-w) := by
    rw [step1 two disc h, hg, gg]
    exact span_singleton_eq_span_singleton.mpr (ax.map (algebraMap K[X] (A a b)))
  have := ideal_injective two disc h' k' xz (cancel two disc h same)
  exact ⟨xz, neg_injective this⟩
end

end Arche.Lessons.EllipticCurves.GroupClasses
