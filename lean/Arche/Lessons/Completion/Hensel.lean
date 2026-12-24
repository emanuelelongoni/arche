import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic

/-! Lifting a factorisation over a complete ring, one power of the ideal at a time. -/

namespace Arche.Lessons.Completion.Hensel

open Polynomial

section SquareZero

variable {S T : Type*} [CommRing S] [CommRing T] (π : S →+* T)

/-- Two polynomials with coefficients in an ideal of square zero have the product zero. -/
theorem mul_zero_of (hJ : ∀ x y, π x = 0 → π y = 0 → x * y = 0) {p q : S[X]}
    (hp : p.map π = 0) (hq : q.map π = 0) : p * q = 0 := by
  ext k
  rw [coeff_mul, coeff_zero]
  refine Finset.sum_eq_zero fun x _ => hJ _ _ ?_ ?_
  · rw [← coeff_map, hp, coeff_zero]
  · rw [← coeff_map, hq, coeff_zero]

/-- Step 1, first part: any lifts of coprime polynomials are coprime. -/
theorem coprime_lift (hπ : Function.Surjective π)
    (hJ : ∀ x y, π x = 0 → π y = 0 → x * y = 0) {g h : S[X]}
    (hc : IsCoprime (g.map π) (h.map π)) : IsCoprime g h := by
  obtain ⟨u₀, v₀, huv⟩ := hc
  obtain ⟨u, rfl⟩ := map_surjective π hπ u₀
  obtain ⟨v, rfl⟩ := map_surjective π hπ v₀
  obtain ⟨j, hj⟩ : ∃ j, j = u * g + v * h - 1 := ⟨_, rfl⟩
  have hj0 : j.map π = 0 := by
    rw [hj]; simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_one, huv, sub_self]
  have hjj : j * j = 0 := mul_zero_of π hJ hj0 hj0
  refine ⟨(1 - j) * u, (1 - j) * v, ?_⟩
  have : u * g + v * h = 1 + j := by rw [hj]; ring
  calc (1 - j) * u * g + (1 - j) * v * h = (1 - j) * (u * g + v * h) := by ring
    _ = 1 - j * j := by rw [this]; ring
    _ = 1 := by rw [hjj, sub_zero]

/-- Step 1, uniqueness: the linear equation for the corrections has only the zero solution. -/
theorem correction_unique {g h a b : S[X]} (hg : g.Monic)
    (hc : IsCoprime g h) (ha : a.degree < g.degree) (e : a * h + b * g = 0) :
    a = 0 ∧ b = 0 := by
  obtain ⟨u, v, huv⟩ := hc
  have h1 : a = g * (a * u - b * v) := by
    calc a = a * (u * g + v * h) := by rw [huv, mul_one]
      _ = a * u * g + v * (a * h + b * g) - b * v * g := by ring
      _ = _ := by rw [e]; ring
  have ha0 : a = 0 := by
    by_contra hne
    exact hg.not_dvd_of_degree_lt hne ha ⟨_, h1⟩
  refine ⟨ha0, ?_⟩
  rw [ha0, zero_mul, zero_add] at e
  exact hg.isRegular.right (by simpa using e)

/-- Step 1, existence: the linear equation for the corrections is solved by division. -/
theorem correction_exists {g h e : S[X]} [Nontrivial S] (hg : g.Monic) (hh : h.Monic)
    (hc : IsCoprime g h) (he : e.map π = 0) (hdeg : e.degree < g.degree + h.degree) :
    ∃ a b : S[X], a.map π = 0 ∧ b.map π = 0 ∧ a.degree < g.degree ∧ b.degree < h.degree ∧
      a * h + b * g = e := by
  obtain ⟨u, v, huv⟩ := hc
  have hdiv := modByMonic_add_div (e * v) g
  have ha : ((e * v) %ₘ g).map π = 0 := by
    rw [map_modByMonic π hg, Polynomial.map_mul, he, zero_mul, zero_modByMonic]
  have hq : ((e * v) /ₘ g).map π = 0 := by
    rw [map_divByMonic π hg, Polynomial.map_mul, he, zero_mul, zero_divByMonic]
  have hda := degree_modByMonic_lt (e * v) hg
  generalize (e * v) %ₘ g = a at *
  generalize (e * v) /ₘ g = q at *
  have hsum : a * h + (e * u + q * h) * g = e := by
    calc a * h + (e * u + q * h) * g = (a + g * q) * h + e * u * g := by ring
      _ = e * (u * g + v * h) := by rw [hdiv]; ring
      _ = e := by rw [huv, mul_one]
  refine ⟨a, e * u + q * h, ha, by simp [he, hq], hda, ?_, hsum⟩
  have hlt : ((e * u + q * h) * g).degree < g.degree + h.degree := by
    rw [← eq_sub_iff_add_eq'] at hsum
    rw [hsum]
    refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt hdeg ?_)
    rw [hh.degree_mul]
    exact WithBot.add_lt_add_right (by simpa using hh.ne_zero) hda
  rw [hg.degree_mul, add_comm] at hlt
  exact lt_of_add_lt_add_left hlt

/-- Step 1. Through an ideal of square zero (the kernel of `π`) a factorisation into coprime
monic polynomials lifts in exactly one way. -/
theorem squareZero (hπ : Function.Surjective π)
    (hJ : ∀ x y, π x = 0 → π y = 0 → x * y = 0) {E : S[X]} (hE : E.Monic) {g₀ h₀ : T[X]}
    (hg₀ : g₀.Monic) (hh₀ : h₀.Monic) (hc : IsCoprime g₀ h₀) (he : E.map π = g₀ * h₀) :
    ∃! p : S[X] × S[X], p.1.Monic ∧ p.2.Monic ∧ p.1.map π = g₀ ∧ p.2.map π = h₀ ∧
      p.1 * p.2 = E := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact ⟨(1, 1), ⟨monic_one, monic_one, by
      have := hπ.subsingleton; exact Subsingleton.elim _ _, by
      have := hπ.subsingleton; exact Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun _ _ => Subsingleton.elim _ _⟩
  have hT : Nontrivial T := by
    by_contra hT
    rw [not_nontrivial_iff_subsingleton] at hT
    have h1 := hJ 1 1 (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    rw [mul_one] at h1
    exact one_ne_zero h1
  have lift : ∀ p₀ : T[X], p₀.Monic → ∃ p : S[X], p.map π = p₀ ∧ p.degree = p₀.degree ∧
      p.Monic := fun p₀ hp₀ =>
    lifts_and_degree_eq_and_monic ((mem_lifts _).2 (map_surjective π hπ p₀)) hp₀
  obtain ⟨g, hgm, -, hg⟩ := lift g₀ hg₀
  obtain ⟨h, hhm, -, hh⟩ := lift h₀ hh₀
  have hcop : IsCoprime g h := coprime_lift π hπ hJ (by rwa [hgm, hhm])
  have hred : (E - g * h).map π = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_mul, he, hgm, hhm, sub_self]
  have hdeg : (E - g * h).degree < g.degree + h.degree := by
    have h1 : E.degree = (g * h).degree := by
      rw [← hE.degree_map π, he, ← hgm, ← hhm, ← Polynomial.map_mul,
        (hg.mul hh).degree_map]
    rw [← hh.degree_mul, ← h1]
    exact degree_sub_lt_left h1 hE.ne_zero (by rw [hE.leadingCoeff, (hg.mul hh).leadingCoeff])
  obtain ⟨a, b, ha, hb, hda, hdb, hab⟩ := correction_exists π hg hh hcop hred hdeg
  have hab0 : a * b = 0 := mul_zero_of π hJ ha hb
  refine ⟨(g + a, h + b), ⟨hg.add_of_left hda, hh.add_of_left hdb, by simp [hgm, ha],
    by simp [hhm, hb], ?_⟩, ?_⟩
  · calc (g + a) * (h + b) = g * h + (a * h + b * g) + a * b := by ring
      _ = E := by rw [hab, hab0]; ring
  · rintro ⟨g', h'⟩ ⟨hg', hh', hgm', hhm', hE'⟩
    dsimp only at *
    -- The corrections of the second pair solve the same linear equation.
    have hda' : (g' - g).degree < g.degree := by
      have h1 : g'.degree = g.degree := by
        rw [← hg'.degree_map π, hgm', ← hgm, hg.degree_map]
      rw [← h1]
      exact degree_sub_lt_left h1 hg'.ne_zero (by rw [hg'.leadingCoeff, hg.leadingCoeff])
    have hz : (g' - g) * (h' - h) = 0 :=
      mul_zero_of π hJ (by simp [hgm, hgm']) (by simp [hhm, hhm'])
    have hlin : (g' - g) * h + (h' - h) * g = E - g * h := by
      rw [← hE']
      calc (g' - g) * h + (h' - h) * g = g' * h' - g * h - (g' - g) * (h' - h) := by ring
        _ = _ := by rw [hz, sub_zero]
    obtain ⟨h1, h2⟩ := correction_unique (a := g' - g - a) (b := h' - h - b) hg hcop
      (lt_of_le_of_lt (degree_sub_le _ _) (max_lt hda' hda))
      (by linear_combination hlin - hab)
    ext1
    · linear_combination h1
    · linear_combination h2

end SquareZero

variable {R : Type*} [CommRing R] (I : Ideal R)

/-- The reduction from `R/Iᵐ` to `R/Iⁿ` for `n ≤ m`. -/
abbrev down {m n : ℕ} (h : n ≤ m) : R ⧸ I ^ m →+* R ⧸ I ^ n :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right h)

/-- The reduction from `R/Iⁿ⁺¹` to `R/I`. -/
abbrev bottom (n : ℕ) : R ⧸ I ^ (n + 1) →+* R ⧸ I :=
  Ideal.Quotient.factor (Ideal.pow_le_self n.succ_ne_zero)

/-- The property of a pair over `R/Iⁿ⁺¹` in step 2. -/
def Good (F : R[X]) (g₀ h₀ : (R ⧸ I)[X]) (n : ℕ)
    (p : (R ⧸ I ^ (n + 1))[X] × (R ⧸ I ^ (n + 1))[X]) : Prop :=
  p.1.Monic ∧ p.2.Monic ∧ p.1.map (bottom I n) = g₀ ∧ p.2.map (bottom I n) = h₀ ∧
    p.1 * p.2 = F.map (Ideal.Quotient.mk _)

/-- A pair over `R/Iⁿ⁺²` reduces to a pair over `R/Iⁿ⁺¹`. -/
theorem Good.reduce {F : R[X]} {g₀ h₀ : (R ⧸ I)[X]} {n : ℕ} {p}
    (h : Good I F g₀ h₀ (n + 1) p) :
    Good I F g₀ h₀ n (p.1.map (down I (n + 1).le_succ), p.2.map (down I (n + 1).le_succ)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hc : (bottom I n).comp (down I (n + 1).le_succ) = bottom I (n + 1) :=
    Ideal.Quotient.ringHom_ext rfl
  refine ⟨h1.map _, h2.map _, ?_, ?_, ?_⟩
  · rw [Polynomial.map_map, hc, h3]
  · rw [Polynomial.map_map, hc, h4]
  · rw [← Polynomial.map_mul, h5, Polynomial.map_map]
    rfl

/-- Step 2. Over every `R/Iⁿ`, `n ≥ 1`, there is exactly one pair, and it is coprime. -/
theorem quotients {F : R[X]} (hF : F.Monic) {g₀ h₀ : (R ⧸ I)[X]} (hg₀ : g₀.Monic)
    (hh₀ : h₀.Monic) (hc : IsCoprime g₀ h₀) (he : F.map (Ideal.Quotient.mk I) = g₀ * h₀)
    (n : ℕ) : (∃! p, Good I F g₀ h₀ n p) ∧ ∀ p, Good I F g₀ h₀ n p → IsCoprime p.1 p.2 := by
  induction n with
  | zero =>
    -- Here the reduction to `R/I` is an isomorphism; its kernel is zero.
    have hs : Function.Surjective (bottom I 0) := Ideal.Quotient.factor_surjective _
    have hJ : ∀ x y, bottom I 0 x = 0 → bottom I 0 y = 0 → x * y = 0 := by
      intro x y hx _
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
      rw [Ideal.Quotient.eq_zero_iff_mem.2 (by simpa using hx), zero_mul]
    refine ⟨squareZero (bottom I 0) hs hJ (hF.map _) hg₀ hh₀ hc (by
      rw [Polynomial.map_map, ← he]; rfl), fun p hp => coprime_lift _ hs hJ ?_⟩
    rw [hp.2.2.1, hp.2.2.2.1]; exact hc
  | succ n ih =>
    obtain ⟨⟨q, hq, hqu⟩, hqc⟩ := ih
    have hs : Function.Surjective (down I (n + 1).le_succ) := Ideal.Quotient.factor_surjective _
    have hJ : ∀ x y, down I (n + 1).le_succ x = 0 → down I (n + 1).le_succ y = 0 →
        x * y = 0 := by
      intro x y hx hy
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at hx hy
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      have := Ideal.mul_mem_mul hx hy
      rw [← pow_add] at this
      exact Ideal.pow_le_pow_right (by omega) this
    have hred : ∀ p, Good I F g₀ h₀ (n + 1) p →
        p.1.map (down I (n + 1).le_succ) = q.1 ∧ p.2.map (down I (n + 1).le_succ) = q.2 := by
      intro p hp
      have := hqu _ hp.reduce
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
    obtain ⟨p, hp, hpu⟩ := squareZero (down I (n + 1).le_succ) hs hJ
      (hF.map (Ideal.Quotient.mk (I ^ (n + 1 + 1)))) hq.1 hq.2.1 (hqc q hq) (by
        rw [Polynomial.map_map, hq.2.2.2.2]; rfl)
    have hcomp : (bottom I n).comp (down I (n + 1).le_succ) = bottom I (n + 1) :=
      Ideal.Quotient.ringHom_ext rfl
    refine ⟨⟨p, ⟨hp.1, hp.2.1, ?_, ?_, hp.2.2.2.2⟩, ?_⟩, ?_⟩
    · rw [← hcomp, ← Polynomial.map_map, hp.2.2.1, hq.2.2.1]
    · rw [← hcomp, ← Polynomial.map_map, hp.2.2.2.1, hq.2.2.2.1]
    · intro p' hp'
      exact hpu p' ⟨hp'.1, hp'.2.1, (hred p' hp').1, (hred p' hp').2, hp'.2.2.2.2⟩
    · intro p' hp'
      refine coprime_lift _ hs hJ ?_
      rw [(hred p' hp').1, (hred p' hp').2]
      exact hqc q hq

/-- In a complete ring compatible classes modulo `Iⁿ⁺¹` are the classes of one element. -/
theorem element_of_system [IsPrecomplete I R] (c : ∀ n, R ⧸ I ^ (n + 1))
    (hc : ∀ n, down I (n + 1).le_succ (c (n + 1)) = c n) :
    ∃ x : R, ∀ n, Ideal.Quotient.mk (I ^ (n + 1)) x = c n := by
  choose f hf using fun n => Ideal.Quotient.mk_surjective (c n)
  have step : ∀ n, f (n + 1) - f n ∈ I ^ (n + 1) := by
    intro n
    rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem, hf n, ← hc n, ← hf (n + 1)]
    rfl
  have far : ∀ m n, m ≤ n → f n - f m ∈ I ^ (m + 1) := by
    intro m n h
    induction n, h using Nat.le_induction with
    | base => simp
    | succ n h ih =>
      have := add_mem (Ideal.pow_le_pow_right (Nat.succ_le_succ h) (step n)) ih
      rwa [sub_add_sub_cancel] at this
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := I) (M := R) inferInstance (f := f) (by
    intro m n h
    rw [SModEq.comm, SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    exact Ideal.pow_le_pow_right m.le_succ (far m n h))
  refine ⟨L, fun n => ?_⟩
  have h1 := hL (n + 1)
  rw [SModEq.comm, SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h1
  rw [← hf n, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  have := add_mem h1 (step n)
  rwa [sub_add_sub_cancel] at this

/-- In a complete ring an element is known by its classes modulo all powers of the ideal. -/
theorem eq_of_classes [IsHausdorff I R] {x y : R}
    (h : ∀ n, Ideal.Quotient.mk (I ^ (n + 1)) x = Ideal.Quotient.mk (I ^ (n + 1)) y) :
    x = y := by
  rw [← sub_eq_zero]
  refine IsHausdorff.haus (I := I) (M := R) inferInstance _ fun n => ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  exact Ideal.pow_le_pow_right n.le_succ ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).1 (h n))

theorem poly_eq_of_classes [IsHausdorff I R] {p q : R[X]}
    (h : ∀ n, p.map (Ideal.Quotient.mk (I ^ (n + 1))) = q.map (Ideal.Quotient.mk (I ^ (n + 1)))) :
    p = q := by
  ext k
  refine eq_of_classes I fun n => ?_
  rw [← coeff_map, h n, coeff_map]

theorem coeff_sum_range (x : ℕ → R) (d : ℕ) :
    (∑ k ∈ Finset.range (d + 1), monomial k (x k)).coeff d = x d := by
  have h : (∑ k ∈ Finset.range (d + 1), monomial k (x k)).coeff d =
      ∑ k ∈ Finset.range (d + 1), (monomial k (x k)).coeff d :=
    map_sum (lcoeff R d) _ _
  rw [h]
  rw [Finset.sum_eq_single d (fun k _ hk => coeff_monomial_of_ne _ hk.symm) (by simp)]
  exact coeff_monomial_same d (x d)

/-- Step 3: compatible monic polynomials are the reductions of one monic polynomial. -/
theorem poly_of_system [IsAdicComplete I R] (P : ∀ n, (R ⧸ I ^ (n + 1))[X])
    (hP : ∀ n, (P n).Monic) (hc : ∀ n, (P (n + 1)).map (down I (n + 1).le_succ) = P n) :
    ∃ G : R[X], G.Monic ∧ ∀ n, G.map (Ideal.Quotient.mk (I ^ (n + 1))) = P n := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · refine ⟨1, monic_one, fun n => ?_⟩
    have := (Ideal.Quotient.mk_surjective (I := I ^ (n + 1))).subsingleton
    exact Subsingleton.elim _ _
  have hnt : ∀ n, Nontrivial (R ⧸ I ^ (n + 1)) := by
    intro n
    by_contra hn
    rw [not_nontrivial_iff_subsingleton, Ideal.Quotient.subsingleton_iff] at hn
    have hI : I = ⊤ := top_le_iff.1 (hn ▸ Ideal.pow_le_self n.succ_ne_zero)
    refine one_ne_zero (α := R) (eq_of_classes I fun m => ?_)
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, hI, Ideal.top_pow]
    trivial
  have hdeg : ∀ n, (P n).natDegree = (P 0).natDegree := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [← ih, ← hc n, (hP (n + 1)).natDegree_map]
  choose x hx using fun k => element_of_system I (fun n => (P n).coeff k) (fun n => by
    rw [← coeff_map, hc n])
  obtain ⟨d, hd⟩ : ∃ d, d = (P 0).natDegree := ⟨_, rfl⟩
  have hmap : ∀ n, (∑ k ∈ Finset.range (d + 1), monomial k (x k)).map
      (Ideal.Quotient.mk (I ^ (n + 1))) = P n := by
    intro n
    rw [Polynomial.map_sum, (P n).as_sum_range' (d + 1) (by rw [hdeg n, hd]; omega)]
    exact Finset.sum_congr rfl fun k _ => by rw [map_monomial, hx k n]
  refine ⟨_, ?_, hmap⟩
  have hx1 : x d = 1 := by
    refine eq_of_classes I fun n => ?_
    rw [hx d n, map_one, hd, ← hdeg n]
    exact hP n
  refine monic_of_natDegree_le_of_coeff_eq_one d ?_ ?_
  · exact natDegree_sum_le_of_forall_le _ _ fun k hk =>
      (natDegree_monomial_le _).trans (by simpa [Nat.lt_succ_iff] using hk)
  · rw [coeff_sum_range x d, hx1]

/-- Step 3, part (a): over a complete ring a factorisation of a monic polynomial modulo the
ideal into coprime monic factors lifts in exactly one way. -/
theorem factorisation [IsAdicComplete I R] {F : R[X]} (hF : F.Monic) {g₀ h₀ : (R ⧸ I)[X]}
    (hg₀ : g₀.Monic) (hh₀ : h₀.Monic) (hc : IsCoprime g₀ h₀)
    (he : F.map (Ideal.Quotient.mk I) = g₀ * h₀) :
    ∃! p : R[X] × R[X], p.1.Monic ∧ p.2.Monic ∧ F = p.1 * p.2 ∧
      p.1.map (Ideal.Quotient.mk I) = g₀ ∧ p.2.map (Ideal.Quotient.mk I) = h₀ := by
  have hq := quotients I hF hg₀ hh₀ hc he
  choose P hP hPu using fun n => (hq n).1
  have hcompat : ∀ n, ((P (n + 1)).1.map (down I (n + 1).le_succ),
      (P (n + 1)).2.map (down I (n + 1).le_succ)) = P n := fun n => hPu n _ (hP (n + 1)).reduce
  obtain ⟨G, hG, hGm⟩ := poly_of_system I (fun n => (P n).1) (fun n => (hP n).1)
    (fun n => congrArg Prod.fst (hcompat n))
  obtain ⟨H, hH, hHm⟩ := poly_of_system I (fun n => (P n).2) (fun n => (hP n).2.1)
    (fun n => congrArg Prod.snd (hcompat n))
  have hb : ∀ p : R[X], (p.map (Ideal.Quotient.mk (I ^ (0 + 1)))).map (bottom I 0) =
      p.map (Ideal.Quotient.mk I) := fun p => by rw [Polynomial.map_map]; rfl
  refine ⟨(G, H), ⟨hG, hH, ?_, ?_, ?_⟩, ?_⟩
  · refine poly_eq_of_classes I fun n => ?_
    rw [Polynomial.map_mul, hGm n, hHm n, (hP n).2.2.2.2]
  · rw [← hb, hGm 0, (hP 0).2.2.1]
  · rw [← hb, hHm 0, (hP 0).2.2.2.1]
  · rintro ⟨G', H'⟩ ⟨hG', hH', hF', hg', hh'⟩
    have key : ∀ n, (G'.map (Ideal.Quotient.mk (I ^ (n + 1))),
        H'.map (Ideal.Quotient.mk (I ^ (n + 1)))) = P n := by
      intro n
      refine hPu n _ ⟨hG'.map _, hH'.map _, ?_, ?_, ?_⟩
      · rw [Polynomial.map_map, ← hg']; rfl
      · rw [Polynomial.map_map, ← hh']; rfl
      · rw [← Polynomial.map_mul, ← hF']
    ext1
    · exact poly_eq_of_classes I fun n => (congrArg Prod.fst (key n)).trans (hGm n).symm
    · exact poly_eq_of_classes I fun n => (congrArg Prod.snd (key n)).trans (hHm n).symm

/-- Step 4, part (b): a simple root modulo the ideal lifts to exactly one root. -/
theorem simpleRoot [IsAdicComplete I R] {F : R[X]} (hF : F.Monic) {α : R ⧸ I}
    (h0 : (F.map (Ideal.Quotient.mk I)).eval α = 0)
    (h1 : IsUnit ((derivative (F.map (Ideal.Quotient.mk I))).eval α)) :
    ∃! a : R, F.eval a = 0 ∧ Ideal.Quotient.mk I a = α := by
  -- Division by `X - α`.
  obtain ⟨h₀, hh⟩ := dvd_iff_isRoot.2 h0
  have hh₀ : h₀.Monic := (monic_X_sub_C α).of_mul_monic_left (hh ▸ hF.map _)
  have hval : h₀.eval α = (derivative (F.map (Ideal.Quotient.mk I))).eval α := by
    rw [hh, derivative_mul]; simp
  -- `h₀ = (X - α) k + h₀(α)`, so the two factors are coprime.
  have hcop : IsCoprime (X - C α) h₀ := by
    obtain ⟨k, hk⟩ := X_sub_C_dvd_sub_C_eval (p := h₀) (a := α)
    obtain ⟨w, hw⟩ := h1
    refine ⟨-(C (↑w⁻¹ : R ⧸ I) * k), C (↑w⁻¹ : R ⧸ I), ?_⟩
    have h2 : C (↑w⁻¹ : R ⧸ I) * C (h₀.eval α) = 1 := by
      rw [← C_mul, hval, ← hw, Units.inv_mul, C_1]
    linear_combination (C (↑w⁻¹ : R ⧸ I)) * hk + h2
  obtain ⟨⟨G, H⟩, ⟨hG, hH, hGH, hGm, hHm⟩, huniq⟩ :=
    factorisation I hF (monic_X_sub_C α) hh₀ hcop hh
  dsimp only at *
  -- The monic lift of `X - α` is `X - a`.
  have hroot : ∃ a : R, G = X - C a ∧ Ideal.Quotient.mk I a = α := by
    rcases subsingleton_or_nontrivial (R ⧸ I) with hs | hs
    · have hR : Subsingleton R := by
        rw [Ideal.Quotient.subsingleton_iff] at hs
        refine subsingleton_of_zero_eq_one (eq_of_classes I fun m => ?_)
        rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, hs, Ideal.top_pow]
        trivial
      exact ⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    · have hd : G.natDegree = 1 := by
        rw [← hG.natDegree_map (Ideal.Quotient.mk I), hGm, natDegree_X_sub_C]
      have hG' : G = X + C (G.coeff 0) := hG.eq_X_add_C hd
      refine ⟨-G.coeff 0, by rw [C_neg, sub_neg_eq_add]; exact hG', ?_⟩
      have := congrArg (fun p => p.coeff 0) hGm
      simp only [coeff_map, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub] at this
      rw [map_neg, this, neg_neg]
  obtain ⟨a, rfl, ha⟩ := hroot
  refine ⟨a, ⟨by rw [hGH]; simp, ha⟩, ?_⟩
  rintro a' ⟨ha'0, ha'⟩
  obtain ⟨H', hH'⟩ := dvd_iff_isRoot.2 (show F.IsRoot a' from ha'0)
  have hH'm : H'.Monic := (monic_X_sub_C a').of_mul_monic_left (hH' ▸ hF)
  have hred : (X - C α) * H'.map (Ideal.Quotient.mk I) = (X - C α) * h₀ := by
    rw [← hh, hH']; simp [ha']
  have := huniq (X - C a', H') ⟨monic_X_sub_C a', hH'm, hH', by simp [ha'],
    (monic_X_sub_C α).isRegular.left hred⟩
  have h3 := congrArg (fun p : R[X] × R[X] => p.1.eval a) this
  simp only [eval_sub, eval_X, eval_C, sub_self] at h3
  exact (sub_eq_zero.1 h3).symm

/-- The remark: for a local ring and its maximal ideal, coprime means that there is no common
factor of positive degree. -/
theorem coprime_iff_local [I.IsMaximal] {g₀ h₀ : (R ⧸ I)[X]} (hg₀ : g₀.Monic) :
    IsCoprime g₀ h₀ ↔ ¬ ∃ d : (R ⧸ I)[X], 0 < d.natDegree ∧ d ∣ g₀ ∧ d ∣ h₀ := by
  let _ : Field (R ⧸ I) := Ideal.Quotient.field I
  constructor
  · rintro hc ⟨d, hd, h1, h2⟩
    exact hd.ne' (natDegree_eq_zero_of_isUnit (hc.isUnit_of_dvd' h1 h2))
  · intro h
    refine isCoprime_of_irreducible_dvd (fun h0 => hg₀.ne_zero h0.1) fun z hz h1 h2 =>
      h ⟨z, ?_, h1, h2⟩
    exact natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hz)

/-- ring.completion.hensel.proof. Lifting a factorisation and a simple root over a commutative
ring that is complete with respect to an ideal, with the remark on local rings. -/
theorem hensel (R : Type*) [CommRing R] (I : Ideal R) :
    (IsAdicComplete I R → ∀ F : R[X], F.Monic →
      (∀ g₀ h₀ : (R ⧸ I)[X], g₀.Monic → h₀.Monic → (∃ u₀ v₀, u₀ * g₀ + v₀ * h₀ = 1) →
        F.map (Ideal.Quotient.mk I) = g₀ * h₀ →
        ∃! p : R[X] × R[X], p.1.Monic ∧ p.2.Monic ∧ F = p.1 * p.2 ∧
          p.1.map (Ideal.Quotient.mk I) = g₀ ∧ p.2.map (Ideal.Quotient.mk I) = h₀) ∧
      (∀ α : R ⧸ I, (F.map (Ideal.Quotient.mk I)).eval α = 0 →
        IsUnit ((derivative (F.map (Ideal.Quotient.mk I))).eval α) →
        ∃! a : R, F.eval a = 0 ∧ Ideal.Quotient.mk I a = α)) ∧
    (∀ [IsLocalRing R], I = IsLocalRing.maximalIdeal R → IsField (R ⧸ I) ∧
      ∀ g₀ h₀ : (R ⧸ I)[X], g₀.Monic → h₀.Monic → ((∃ u₀ v₀, u₀ * g₀ + v₀ * h₀ = 1) ↔
        ¬ ∃ d : (R ⧸ I)[X], 0 < d.natDegree ∧ d ∣ g₀ ∧ d ∣ h₀)) := by
  refine ⟨fun hR F hF => ⟨fun g₀ h₀ hg hh hc he => factorisation I hF hg hh hc he,
    fun α h0 h1 => simpleRoot I hF h0 h1⟩, ?_⟩
  rintro _ rfl
  exact ⟨(Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1 inferInstance,
    fun g₀ h₀ hg _ => coprime_iff_local _ hg⟩

end Arche.Lessons.Completion.Hensel
