import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Lifts
import Arche.Lessons.Completion.OneSeries
import Arche.Lessons.Completion.PuiseuxSeries

/-!
# The field of Puiseux series is an algebraic closure of the field of Laurent series
-/

namespace Arche.Lessons.Completion.Puiseux

open Polynomial PuiseuxSeries
open HahnSeries (coeff_single_of_ne coeff_eq_zero_of_lt_order coeff_order_eq_zero)

variable {k : Type*} [Field k]

/-- The polynomial `t ^ (-n * ρ) * f (t ^ ρ * Y)` for `n = deg f`. -/
noncomputable def substitute (f : (series k)[X]) (ρ : ℚ) : (series k)[X] :=
  C (tpow (-(f.natDegree * ρ))) * f.comp (C (tpow ρ) * X)

/-- Its coefficient of `Y ^ (n - i)` is `c_i * t ^ (-i * ρ)`. -/
theorem substitute_eq (f : (series k)[X]) (ρ : ℚ) : substitute f ρ = f.scaleRoots (tpow (-ρ)) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun j => ?_)
  rw [substitute, coeff_C_mul, comp_C_mul_X_coeff, coeff_scaleRoots, tpow_pow, tpow_pow]
  by_cases hj : j ≤ f.natDegree
  · rw [mul_left_comm, ← tpow_add]
    congr 2
    push_cast [Nat.cast_sub hj]; ring
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hj)]; simp

theorem coeff_X_sub_C_pow {K : Type*} [CommRing K] (a : K) (n j : ℕ) :
    ((X - C a) ^ n).coeff j = (-a) ^ (n - j) * n.choose j := by
  rw [sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]

/-- A monic polynomial over an algebraically closed field of characteristic `0` that is not `Y ^ n`
and has no term of degree `n - 1` has two different roots. -/
theorem two_roots [IsAlgClosed k] [CharZero k] {Q : k[X]} (hQ : Q.Monic) {n : ℕ}
    (hn : Q.natDegree = n) (h1 : 1 ≤ n) (hc : Q.coeff (n - 1) = 0) (hne : Q ≠ X ^ n) :
    ∃ a b, a ≠ b ∧ Q.IsRoot a ∧ Q.IsRoot b := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root Q (by
    rw [degree_eq_natDegree hQ.ne_zero, hn]; exact_mod_cast (by omega : n ≠ 0))
  by_contra hcon
  push Not at hcon
  have hall : ∀ b ∈ Q.roots, b = a := fun b hb => by
    by_contra hba
    exact hcon a b (Ne.symm hba) ha (isRoot_of_mem_roots hb)
  have hs := IsAlgClosed.splits Q
  -- then `Q = (Y - a) ^ n`
  have hpow : Q = (X - C a) ^ n := by
    conv_lhs => rw [hs.eq_prod_roots_of_monic hQ, Multiset.eq_replicate_card.mpr hall]
    rw [Multiset.map_replicate, Multiset.prod_replicate, ← hs.natDegree_eq_card_roots, hn]
  rw [hpow, coeff_X_sub_C_pow, show n - (n - 1) = 1 by omega, pow_one,
    Nat.choose_symm h1, Nat.choose_one_right] at hc
  have ha0 : a = 0 := by
    rcases mul_eq_zero.mp hc with h | h
    · exact neg_eq_zero.mp h
    · exact absurd h (Nat.cast_ne_zero.mpr (by omega))
  exact hne (by rw [hpow, ha0, C_0, sub_zero])

/-- Step 1. For a monic `f` of degree `n ≥ 2` with `c₁ = 0` and not all `c_i = 0` there are `ρ` and
`m` such that `F = t ^ (-n * ρ) * f (t ^ ρ * Y)` has its coefficients in `k⟦t ^ (1/m)⟧`, and its
reduction has two different roots. -/
theorem exists_substitution [IsAlgClosed k] [CharZero k] {f : (series k)[X]} (hf : f.Monic) {n : ℕ}
    (hn : f.natDegree = n) (h2 : 2 ≤ n) (hc1 : f.coeff (n - 1) = 0)
    (hne : ∃ i ∈ Finset.Icc 1 n, f.coeff (n - i) ≠ 0) :
    ∃ (ρ : ℚ) (m : ℕ+) (P : (PowerSeries k)[X]), P.Monic ∧ P.map (integral k m) = substitute f ρ ∧
      ∃ a b, a ≠ b ∧ (P.map (PowerSeries.constantCoeff (R := k))).IsRoot a ∧
        (P.map (PowerSeries.constantCoeff (R := k))).IsRoot b := by
  classical
  -- `v c` is the smallest exponent of `c`
  let v : series k → ℚ := fun c => (c : HahnSeries ℚ k).order
  -- `ρ` is the smallest of the numbers `v (c_i) / i`
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image
    ((Finset.Icc 1 n).filter fun i => f.coeff (n - i) ≠ 0) (fun i => v (f.coeff (n - i)) / i)
    (by obtain ⟨i, hi, h⟩ := hne; exact ⟨i, Finset.mem_filter.mpr ⟨hi, h⟩⟩)
  obtain ⟨hi₀', hci₀⟩ := Finset.mem_filter.mp hi₀
  obtain ⟨hi1, hin⟩ := Finset.mem_Icc.mp hi₀'
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℚ, ρ = v (f.coeff (n - i₀)) / i₀ := ⟨_, rfl⟩
  have hi0Q : (0 : ℚ) < i₀ := by exact_mod_cast hi1
  have hvi : v (f.coeff (n - i₀)) = i₀ * ρ := by rw [hρ]; field_simp
  have hle : ∀ i, 1 ≤ i → i ≤ n → f.coeff (n - i) ≠ 0 → i * ρ ≤ v (f.coeff (n - i)) := by
    intro i h1 h2 h3
    have h := hmin i (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, h3⟩)
    have hiQ : (0 : ℚ) < i := by exact_mod_cast h1
    rw [← hρ, le_div_iff₀ hiQ] at h
    linarith
  -- `m` is a common denominator
  choose μ hμ using fun j => (f.coeff j).2
  obtain ⟨d, hd⟩ := (tpow (k := k) (-ρ)).2
  let m : ℕ+ := (∏ j ∈ Finset.range (n + 1), μ j) * d
  let F := substitute f ρ
  have hFc : ∀ j, F.coeff j = f.coeff j * tpow ((n - j : ℕ) * -ρ) := fun j => by
    rw [show F = _ from substitute_eq f ρ, coeff_scaleRoots, tpow_pow, hn]
  have hlevel : ∀ j, (F.coeff j : HahnSeries ℚ k) ∈ level k m := by
    intro j
    by_cases hj : j ≤ n
    · rw [show F = _ from substitute_eq f ρ, coeff_scaleRoots]
      refine mul_mem ?_ (pow_mem ?_ _)
      · refine level_mono (Dvd.dvd.mul_right (Finset.dvd_prod_of_mem μ ?_) d) (hμ j)
        exact Finset.mem_range.mpr (by omega)
      · exact level_mono (dvd_mul_left _ _) hd
    · rw [hFc, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
      exact zero_mem _
  have hpos : ∀ j, ∀ q < 0, (F.coeff j : HahnSeries ℚ k).coeff q = 0 := by
    intro j q hq
    rw [hFc, coeff_mul_tpow]
    by_cases h0 : f.coeff j = 0
    · rw [h0]; rfl
    have hj : j ≤ n := hn ▸ le_natDegree_of_ne_zero h0
    rcases Nat.lt_or_ge j n with hjn | hjn
    · have h := hle (n - j) (by omega) (by omega) (by rwa [Nat.sub_sub_self hj])
      rw [Nat.sub_sub_self hj] at h
      refine coeff_eq_zero_of_lt_order (lt_of_lt_of_le ?_ h)
      linarith
    · obtain rfl : j = n := le_antisymm hj hjn
      have h1 : f.coeff j = 1 := by rw [← hn]; exact hf
      rw [h1, Nat.sub_self]
      exact coeff_single_of_ne (by simpa using hq.ne)
  -- so the coefficients of `F` are in `k⟦t ^ (1/m)⟧`
  have hFmonic : F.Monic := by
    rw [show F = _ from substitute_eq f ρ]; exact (monic_scaleRoots_iff _).mpr hf
  obtain ⟨P, hPF, hPdeg, hP⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts F).mpr fun j => exists_integral (hlevel j) (hpos j)) hFmonic
  have hFdeg : F.natDegree = n := by
    rw [show F = _ from substitute_eq f ρ, natDegree_scaleRoots, hn]
  refine ⟨ρ, m, P, hP, hPF, ?_⟩
  have hred : ∀ j, (P.map (PowerSeries.constantCoeff (R := k))).coeff j =
      (f.coeff j : HahnSeries ℚ k).coeff ((n - j : ℕ) * ρ) := by
    intro j
    rw [coeff_map, ← coeff_integral_zero m, ← coeff_map, hPF, hFc,
      coeff_mul_tpow]
    congr 1; ring
  refine two_roots (hP.map _) (n := n) (by rw [hP.natDegree_map, hPdeg, hFdeg]) (by omega) ?_ ?_
  · rw [hred, hc1]; rfl
  · -- equality `v (c_i) = i * ρ` holds for `i = i₀`
    intro h
    have h3 := hred (n - i₀)
    rw [h, coeff_X_pow, ite_eq_right (by omega), Nat.sub_sub_self hin, ← hvi] at h3
    exact hci₀ (Subtype.ext (coeff_order_eq_zero.mp h3.symm))

/-- A monic polynomial with two different roots is a product of two coprime monic polynomials of
positive degree: all factors `Y - a` for one root `a`, and the others. -/
theorem exists_coprime_factors {Q : k[X]} (hQ : Q.Monic) {a b : k} (hab : a ≠ b)
    (ha : Q.IsRoot a) (hb : Q.IsRoot b) :
    ∃ g h : k[X], g.Monic ∧ h.Monic ∧ IsCoprime g h ∧ Q = g * h ∧
      0 < g.natDegree ∧ 0 < h.natDegree := by
  obtain ⟨h, hh, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q hQ.ne_zero a
  have hg : ((X - C a) ^ rootMultiplicity a Q).Monic := (monic_X_sub_C a).pow _
  have hhm : h.Monic := hg.of_mul_monic_left (hh ▸ hQ)
  refine ⟨_, h, hg, hhm, ?_, hh, ?_, ?_⟩
  · exact (((irreducible_X_sub_C a).coprime_iff_not_dvd).mpr hnd).pow_left
  · rw [(monic_X_sub_C a).natDegree_pow, natDegree_X_sub_C, mul_one]
    exact (rootMultiplicity_pos hQ.ne_zero).mpr ha
  · have hb' : h.eval b = 0 := by
      have := hb
      rw [IsRoot, hh, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at this
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hab.symm))
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [hhm.natDegree_eq_zero.mp h0, eval_one] at hb'
    exact one_ne_zero hb'

/-- `f` is a product of two monic polynomials of positive degree, which then have smaller degree. -/
def Splitting (f : (series k)[X]) : Prop :=
  ∃ G H : (series k)[X], G.Monic ∧ H.Monic ∧ f = G * H ∧ 0 < G.natDegree ∧ 0 < H.natDegree

/-- Step 2 for a polynomial with `c₁ = 0`. -/
theorem splitting_of_coeff_eq_zero [IsAlgClosed k] [CharZero k] {f : (series k)[X]} (hf : f.Monic)
    {n : ℕ} (hn : f.natDegree = n) (h2 : 2 ≤ n) (hc1 : f.coeff (n - 1) = 0) : Splitting f := by
  by_cases hne : ∃ i ∈ Finset.Icc 1 n, f.coeff (n - i) ≠ 0
  · obtain ⟨ρ, m, P, hP, hPF, a, b, hab, ha, hb⟩ := exists_substitution hf hn h2 hc1 hne
    obtain ⟨g, h, hg, hh, hc, he, hg0, hh0⟩ := exists_coprime_factors (hP.map _) hab ha hb
    obtain ⟨G, H, hG, hH, hGH, hGd, hHd⟩ := OneSeries.lift_factorisation hP hg hh hc he
    -- undo the substitution
    have hback : f = (f.scaleRoots (tpow (-ρ))).scaleRoots (tpow ρ) := by
      rw [← scaleRoots_mul, ← tpow_add, neg_add_cancel, tpow_zero, scaleRoots_one]
    refine ⟨(G.map (integral k m)).scaleRoots (tpow ρ), (H.map (integral k m)).scaleRoots (tpow ρ),
      (monic_scaleRoots_iff _).mpr (hG.map _), (monic_scaleRoots_iff _).mpr (hH.map _), ?_, ?_, ?_⟩
    · rw [← mul_scaleRoots_of_noZeroDivisors, ← Polynomial.map_mul, ← hGH, hPF, substitute_eq]
      exact hback
    · rw [natDegree_scaleRoots, hG.natDegree_map, hGd]; exact hg0
    · rw [natDegree_scaleRoots, hH.natDegree_map, hHd]; exact hh0
  · -- all `c_i` are `0`, and the polynomial is `Y ^ n`
    push Not at hne
    have : f = X ^ n := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun j => ?_)
      rw [coeff_X_pow]
      split_ifs with hj
      · rw [hj, ← hn]; exact hf
      · rcases Nat.lt_or_ge n j with h | h
        · exact coeff_eq_zero_of_natDegree_lt (by omega)
        · have := hne (n - j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          rwa [Nat.sub_sub_self h] at this
    refine ⟨X, X ^ (n - 1), monic_X, monic_X_pow _, ?_, by simp, by
      rw [natDegree_X_pow]; omega⟩
    rw [this, ← pow_succ']; congr 1; omega

/-- The coefficient of `Y ^ (n - 1)` in `f (Y - a)`. -/
theorem coeff_comp_X_sub_C {K : Type*} [Field K] {f : K[X]} (hf : f.Monic) {n : ℕ}
    (hn : f.natDegree = n) (h2 : 2 ≤ n) (a : K) :
    (f.comp (X - C a)).coeff (n - 1) = f.coeff (n - 1) - n * a := by
  rw [comp, eval₂_eq_sum_range, hn, finsetSum_coeff, Finset.sum_range_succ,
    show n = (n - 1) + 1 by omega, Finset.sum_range_succ]
  have hlow : ∀ i ∈ Finset.range (n - 1), (C (f.coeff i) * (X - C a) ^ i).coeff (n - 1) = 0 := by
    intro i hi
    rw [coeff_C_mul, coeff_X_sub_C_pow, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]
    simp
  rw [show n - 1 + 1 - 1 = n - 1 by omega, Finset.sum_eq_zero hlow, coeff_C_mul, coeff_C_mul,
    coeff_X_sub_C_pow, coeff_X_sub_C_pow, show n - 1 + 1 = n by omega]
  have h1 : f.coeff n = 1 := by rw [← hn]; exact hf
  rw [h1, Nat.sub_self, Nat.choose_self, show n - (n - 1) = 1 by omega,
    Nat.choose_symm (by omega : 1 ≤ n), Nat.choose_one_right]
  ring

/-- Step 2. Every monic polynomial over `L` of degree `n ≥ 2` is a product of two monic polynomials
of positive degree. -/
theorem splitting [IsAlgClosed k] [CharZero k] {f : (series k)[X]} (hf : f.Monic)
    (h2 : 2 ≤ f.natDegree) : Splitting f := by
  have : CharZero (series k) :=
    charZero_of_injective_ringHom (integral k 1 |>.comp (PowerSeries.C (R := k))).injective
  obtain ⟨n, hn⟩ : ∃ n, f.natDegree = n := ⟨_, rfl⟩
  rw [hn] at h2
  let a : series k := f.coeff (n - 1) / n
  have hn0 : (n : series k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨G, H, hG, hH, hGH, hG0, hH0⟩ := splitting_of_coeff_eq_zero (hf.comp_X_sub_C a) (n := n)
    (by rw [natDegree_comp, natDegree_X_sub_C, mul_one, hn]) h2 (by
      rw [coeff_comp_X_sub_C hf hn h2, sub_eq_zero]
      exact (mul_div_cancel₀ _ hn0).symm)
  refine ⟨G.comp (X + C a), H.comp (X + C a), hG.comp_X_add_C a, hH.comp_X_add_C a, ?_, ?_, ?_⟩
  · rw [← mul_comp, ← hGH, comp_assoc, sub_comp, X_comp, C_comp, add_sub_cancel_right, comp_X]
  · rwa [natDegree_comp, natDegree_X_add_C, mul_one]
  · rwa [natDegree_comp, natDegree_X_add_C, mul_one]

/-- Step 3. Every monic polynomial of degree at least `1` has a root in `L`. -/
theorem exists_root_of_monic [IsAlgClosed k] [CharZero k] :
    ∀ (n : ℕ) (f : (series k)[X]), f.Monic → f.natDegree = n → 1 ≤ n → ∃ y, f.IsRoot y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f hf hn h1
    rcases Nat.lt_or_ge n 2 with h | h
    · have hn1 : f.natDegree = 1 := by omega
      refine ⟨-f.coeff 0, ?_⟩
      have := hf.eq_X_add_C hn1
      rw [IsRoot, this]
      simp
    · obtain ⟨G, H, hG, hH, rfl, hG0, hH0⟩ := splitting hf (hn ▸ h)
      rw [hG.natDegree_mul hH] at hn
      obtain ⟨y, hy⟩ := ih G.natDegree (by omega) G hG rfl hG0
      exact ⟨y, by rw [IsRoot, eval_mul, hy, zero_mul]⟩

/-- Step 4. `L_m` is contained in the space spanned over `k((t))` by the powers `t ^ (j/m)` with
`0 ≤ j < m`. -/
theorem level_le_span (m : ℕ+) {c : series k} (hc : (c : HahnSeries ℚ k) ∈ level k m) :
    c ∈ Submodule.span (LaurentSeries k)
      (Set.range fun j : Fin m => (tpow ((j : ℕ) / m : ℚ) : series k)) := by
  obtain ⟨x, hx⟩ := hc
  -- sort the exponents by the remainder modulo `m`
  let D : ℕ → LaurentSeries k := fun j => ⟨fun i => x.coeff (m * i + j),
    isPWO_preimage (f := fun i : ℤ => (m : ℤ) * i + j) x.isPWO_support fun a b hab => by
      have : (0 : ℤ) < m := by exact_mod_cast m.pos
      dsimp only
      nlinarith⟩
  have hsum : c = ∑ j : Fin m, D j • (tpow ((j : ℕ) / m : ℚ) : series k) := by
    have hterm : ∀ (j : Fin m) (q : ℚ),
        ((D j • (tpow ((j : ℕ) / m : ℚ) : series k) : series k) : HahnSeries ℚ k).coeff q =
          (embed k 1 (D j)).coeff (q - (j : ℕ) / m) := fun j q => coeff_mul_tpow (incl k 1 (D j)) _ q
    have hm := pos_rat m
    refine Subtype.ext ?_
    ext q
    have hs : ((∑ j : Fin m, D j • (tpow ((j : ℕ) / m : ℚ) : series k) : series k) :
        HahnSeries ℚ k).coeff q = ∑ j : Fin m, (embed k 1 (D j)).coeff (q - (j : ℕ) / m) := by
      rw [← Subfield.coe_subtype, map_sum, HahnSeries.coeff_sum]
      exact Finset.sum_congr rfl fun j _ => hterm j q
    rw [hs, ← hx]
    by_cases hq : ∃ i : ℤ, q = i / m
    · obtain ⟨i, rfl⟩ := hq
      have hmZ : (0 : ℤ) < m := by exact_mod_cast m.pos
      have hr0 := Int.emod_nonneg i hmZ.ne'
      have hrm := Int.emod_lt_of_pos i hmZ
      have hdiv := Int.mul_ediv_add_emod i m
      let j₀ : Fin m := ⟨(i % m).toNat, by omega⟩
      have hj₀ : ((j₀ : ℕ) : ℤ) = i % m := Int.toNat_of_nonneg hr0
      rw [coeff_embed, Finset.sum_eq_single j₀]
      · have e : ((i : ℚ) / m - (j₀ : ℕ) / m) = ((i / m : ℤ) : ℚ) / ((1 : ℕ+) : ℕ) := by
          have h1 : (i : ℚ) = m * ((i / m : ℤ) : ℚ) + (j₀ : ℕ) := by
            have : i = m * (i / m) + (j₀ : ℕ) := by rw [hj₀]; exact hdiv.symm
            exact_mod_cast this
          rw [← sub_div, div_eq_iff hm.ne', h1]
          simp; ring
        rw [e, coeff_embed]
        change _ = x.coeff (m * (i / m) + (j₀ : ℕ))
        rw [hj₀, hdiv]
      · intro j _ hj
        refine coeff_embed_eq_zero 1 _ fun l hl => hj (Fin.ext ?_)
        have h1 : (i : ℚ) = m * l + (j : ℕ) := by
          rw [← sub_div, div_eq_iff hm.ne'] at hl
          simp at hl
          linarith
        have h2 : i = m * l + (j : ℕ) := by exact_mod_cast h1
        have h3 : ((j : ℕ) : ℤ) = i % m := by
          rw [h2, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by exact_mod_cast j.2)]
        have : ((j : ℕ) : ℤ) = (j₀ : ℕ) := h3.trans hj₀.symm
        exact_mod_cast this
      · simp
    · rw [coeff_embed_eq_zero m x (not_exists.mp hq)]
      refine (Finset.sum_eq_zero fun j _ => coeff_embed_eq_zero 1 _ fun l hl => hq ?_).symm
      refine ⟨m * l + (j : ℕ), ?_⟩
      rw [sub_eq_iff_eq_add] at hl
      rw [hl]; push_cast; field_simp
  rw [hsum]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Step 4. The powers of an element of `L_m` lie in a space of finite dimension over `k((t))`, so
they are linearly dependent, and the element is algebraic. -/
theorem isAlgebraic (c : series k) : IsAlgebraic (LaurentSeries k) c := by
  obtain ⟨m, hm⟩ := c.2
  let V := Submodule.span (LaurentSeries k)
    (Set.range fun j : Fin m => (tpow ((j : ℕ) / m : ℚ) : series k))
  have : FiniteDimensional (LaurentSeries k) V :=
    FiniteDimensional.span_of_finite _ (Set.finite_range _)
  have hpow : ∀ i : ℕ, c ^ i ∈ V := fun i => level_le_span m (pow_mem hm i)
  by_contra htr
  have hli : LinearIndependent (LaurentSeries k) fun i : ℕ => c ^ i := by
    have h := (basisMonomials (LaurentSeries k)).linearIndependent.map' (aeval c).toLinearMap
      (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp htr))
    simpa [Function.comp_def] using h
  have hli' : LinearIndependent (LaurentSeries k) fun i : ℕ => (⟨c ^ i, hpow i⟩ : V) :=
    LinearIndependent.of_comp V.subtype hli
  exact not_finite_iff_infinite.mpr (inferInstanceAs (Infinite ℕ)) hli'.finite

/-- `ring.completion.puiseux`, proof `ring.completion.puiseux.proof`: for an algebraically closed
field `k` of characteristic `0`, (a) every polynomial over `L` of degree at least `1` has a root in
`L`, (b) every element of `L` is algebraic over `k((t))`, and `L` is an algebraic closure of
`k((t))`. -/
theorem puiseux (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] :
    (∀ f : (series k)[X], 1 ≤ f.natDegree → ∃ y, f.IsRoot y) ∧
    (∀ c : series k, IsAlgebraic (LaurentSeries k) c) ∧
    IsAlgClosure (LaurentSeries k) (series k) := by
  have ha : ∀ f : (series k)[X], 1 ≤ f.natDegree → ∃ y, f.IsRoot y := by
    intro f hf
    have h0 : f ≠ 0 := by rintro rfl; simp at hf
    have hl : f.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr h0)
    obtain ⟨y, hy⟩ := exists_root_of_monic _ (f * C f.leadingCoeff⁻¹)
      (monic_mul_leadingCoeff_inv h0) rfl (by rwa [natDegree_mul_C hl])
    refine ⟨y, ?_⟩
    rw [IsRoot, eval_mul, eval_C] at hy
    exact (mul_eq_zero.mp hy).resolve_right hl
  exact ⟨ha, isAlgebraic, ⟨IsAlgClosed.of_exists_root _ fun p _ hp => ha p hp.natDegree_pos,
    ⟨isAlgebraic⟩⟩⟩

end Arche.Lessons.Completion.Puiseux
