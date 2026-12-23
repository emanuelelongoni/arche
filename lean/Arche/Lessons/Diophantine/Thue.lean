import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.Perfect
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace Arche.Lessons.Diophantine.Thue
open Polynomial

section Form
variable {K : Type*} [Field K]

lemma form_ne {f : K[X]} {n : ℕ} (hd : f.natDegree ≤ n) (h0 : f ≠ 0) (hn : n ≠ 0) :
    ¬ IsUnit (f.homogenize n) := by
  intro u
  have t : (f.homogenize n).totalDegree = n := (isHomogeneous_homogenize f).totalDegree
    (fun e => h0 (eq_zero_of_homogenize_eq_zero hd e))
  rw [MvPolynomial.isUnit_iff_totalDegree_of_isReduced] at u
  exact hn (t.symm.trans u.2)

/-- The leading coefficient of an irreducible form is not zero. -/
lemma leading {f : K[X]} {n : ℕ} (hn : 2 ≤ n) (hd : f.natDegree ≤ n)
    (hi : Irreducible (f.homogenize n)) : f.natDegree = n := by
  by_contra ne
  have h0 : f ≠ 0 := by rintro rfl; simp at hi
  have e : f.homogenize n = f.homogenize (n - 1) * (1 : K[X]).homogenize 1 := by
    rw [← homogenize_mul _ _ (by omega) (by simp), mul_one, Nat.sub_add_cancel (by omega)]
  rcases hi.isUnit_or_isUnit e with u | u
  · exact form_ne (by omega) h0 (by omega) u
  · exact form_ne (by simp) one_ne_zero one_ne_zero u

/-- `F(t,1)` is irreducible when the form `F` is. -/
lemma dehomogenised {f : K[X]} {n : ℕ} (hn : 2 ≤ n) (hd : f.natDegree ≤ n)
    (hi : Irreducible (f.homogenize n)) : Irreducible f := by
  have h0 : f ≠ 0 := by rintro rfl; simp at hi
  have dn := leading hn hd hi
  refine ⟨fun u => by have := natDegree_eq_zero_of_isUnit u; omega, fun g h e => ?_⟩
  have g0 : g ≠ 0 := by rintro rfl; simp at e; exact h0 e
  have h0' : h ≠ 0 := by rintro rfl; simp at e; exact h0 e
  have deg : g.natDegree + h.natDegree = n := by rw [← natDegree_mul g0 h0', ← e, dn]
  have e' : f.homogenize n = g.homogenize g.natDegree * h.homogenize h.natDegree := by
    rw [← homogenize_mul _ _ le_rfl le_rfl, deg, ← e]
  have small {k : K[X]} (k0 : k ≠ 0) (u : IsUnit (k.homogenize k.natDegree)) : IsUnit k := by
    have : k.natDegree = 0 := by by_contra q; exact form_ne le_rfl k0 q u
    exact isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree k0, this]; rfl)
  exact (hi.isUnit_or_isUnit e').imp (small g0) (small h0')
end Form

/-- `F(x,y) = Σ cₖ xᵏ yⁿ⁻ᵏ`. -/
lemma eval_form {A : Type*} [CommRing A] (f : ℤ[X]) (n : ℕ) (x y : A) :
    MvPolynomial.aeval ![x, y] (f.homogenize n) =
      ∑ k ∈ Finset.range (n + 1), (f.coeff k : A) * x ^ k * y ^ (n - k) := by
  rw [homogenize, map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  simp [Fin.prod_univ_two, mul_assoc]

/-- `F(x,y) = yⁿ F(x/y,1)`. -/
lemma eval_quotient {f : ℤ[X]} {n : ℕ} (hd : f.natDegree ≤ n) {x y : ℂ} (hy : y ≠ 0) :
    MvPolynomial.aeval ![x, y] (f.homogenize n) = y ^ n * aeval (x / y) f := by
  rw [eval_form, aeval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have : y ^ n = y ^ k * y ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_cancel' (by simpa [Nat.lt_succ_iff] using hk)]
  rw [this, div_pow, zsmul_eq_mul]; field_simp

/-- The complex zeros of `F(t,1)`. -/
noncomputable def zeros (f : ℤ[X]) : Finset ℂ := (f.map (Int.castRingHom ℂ)).roots.toFinset

/-- The zeros are different, and `F(t,1)` is `cₙ` times the product of the `t - θ`. -/
lemma factorised {f : ℤ[X]} (hi : Irreducible (f.map (Int.castRingHom ℚ))) :
    (zeros f).card = f.natDegree ∧
      ∀ t : ℂ, aeval t f = f.leadingCoeff * ∏ θ ∈ zeros f, (t - θ) := by
  have comp : f.map (Int.castRingHom ℂ) =
      (f.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
    rw [Polynomial.map_map]; congr 1
  have sep : (f.map (Int.castRingHom ℂ)).Separable := by
    rw [comp]; exact hi.separable.map
  have nd := nodup_roots sep
  have inj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have sp := IsAlgClosed.splits (f.map (Int.castRingHom ℂ))
  constructor
  · rw [zeros, Multiset.toFinset_card_of_nodup nd, ← sp.natDegree_eq_card_roots,
      natDegree_map_eq_of_injective inj]
  · intro t
    have e := congrArg (Polynomial.eval t) sp.eq_prod_roots
    rw [eval_map] at e
    rw [aeval_def, show algebraMap ℤ ℂ = Int.castRingHom ℂ from rfl, e, eval_mul, eval_C,
      leadingCoeff_map_of_injective inj, eval_multiset_prod, Multiset.map_map, zeros,
      Finset.prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr nd]
    simp

/-- Step 1: there is a zero close to `x / y`. -/
lemma closeZero {f : ℤ[X]} {n : ℕ} (hn : 1 ≤ n) (hd : f.natDegree = n)
    (hi : Irreducible (f.map (Int.castRingHom ℚ))) (m : ℤ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y : ℤ, y ≠ 0 → MvPolynomial.aeval ![x, y] (f.homogenize n) = m →
      ∃ θ ∈ zeros f, ‖(x / y : ℂ) - θ‖ ≤ K / |(y : ℝ)| ^ n := by
  obtain ⟨card, fac⟩ := factorised hi
  -- the smallest distance of two zeros
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ θ ∈ zeros f, ∀ η ∈ zeros f, θ ≠ η → δ ≤ ‖θ - η‖ := by
    by_cases ne : (zeros f).offDiag.Nonempty
    · obtain ⟨q, hq, min⟩ := (zeros f).offDiag.exists_min_image (fun q => ‖q.1 - q.2‖) ne
      refine ⟨‖q.1 - q.2‖, norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_offDiag.mp hq).2.2), ?_⟩
      exact fun θ h η k d => min (θ, η) (Finset.mem_offDiag.mpr ⟨h, k, d⟩)
    · exact ⟨1, one_pos, fun θ h η k d => (ne ⟨(θ, η), Finset.mem_offDiag.mpr ⟨h, k, d⟩⟩).elim⟩
  have c0 : f.leadingCoeff ≠ 0 := by
    intro e; rw [leadingCoeff_eq_zero] at e; rw [e] at hd; simp at hd; omega
  have c0' : 0 < ‖(f.leadingCoeff : ℂ)‖ := by simpa using c0
  refine ⟨(|(m : ℝ)| + 1) / ‖(f.leadingCoeff : ℂ)‖ * (2 / δ) ^ (n - 1), by positivity, ?_⟩
  intro x y hy h
  have y0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy
  have ypos : 0 < |(y : ℝ)| := by positivity
  set t : ℂ := x / y
  have ne : (zeros f).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨θ, hθ, near⟩ := (zeros f).exists_min_image (fun η => ‖t - η‖) ne
  refine ⟨θ, hθ, ?_⟩
  have far : ∀ η ∈ (zeros f).erase θ, δ / 2 ≤ ‖t - η‖ := by
    intro η hη
    obtain ⟨d, k⟩ := Finset.mem_erase.mp hη
    have a := hδ θ hθ η k d.symm
    have b := near η k
    have c : ‖θ - η‖ ≤ ‖t - θ‖ + ‖t - η‖ := by
      rw [show θ - η = (t - η) - (t - θ) by ring, add_comm]; exact norm_sub_le _ _
    linarith
  have value : (m : ℂ) = y ^ n * aeval t f := by
    rw [← eval_quotient hd.le y0, eval_form, ← h, eval_form]; push_cast; rfl
  have size : |(m : ℝ)| = |(y : ℝ)| ^ n * (‖(f.leadingCoeff : ℂ)‖ *
      (‖t - θ‖ * ∏ η ∈ (zeros f).erase θ, ‖t - η‖)) := by
    have := congrArg norm value
    rw [fac t, ← Finset.mul_prod_erase _ _ hθ] at this
    simpa [norm_prod] using this
  have low : (δ / 2) ^ (n - 1) ≤ ∏ η ∈ (zeros f).erase θ, ‖t - η‖ := by
    rw [← hd, ← card, ← Finset.card_erase_of_mem hθ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) far
  have main : |(y : ℝ)| ^ n * (‖(f.leadingCoeff : ℂ)‖ * (‖t - θ‖ * (δ / 2) ^ (n - 1))) ≤
      |(m : ℝ)| + 1 := by
    have : |(y : ℝ)| ^ n * (‖(f.leadingCoeff : ℂ)‖ * (‖t - θ‖ * (δ / 2) ^ (n - 1))) ≤
        |(m : ℝ)| := by rw [size]; gcongr
    linarith
  rw [le_div_iff₀ (by positivity)]
  have inv : (2 / δ) ^ (n - 1) = ((δ / 2) ^ (n - 1))⁻¹ := by rw [← inv_pow, inv_div]
  rw [inv, div_mul_eq_mul_div, le_div_iff₀ c0', ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith

/-- Step 2: near each zero the denominators are bounded. -/
lemma bounded {n : ℕ} (hn : 1 ≤ n) {K : ℝ} (hK : 0 < K) (θ : ℂ)
    (H : ∀ s : ℝ, (s : ℂ) = θ → ∃ κ : ℝ, κ < n ∧ ∃ C : ℝ, 0 < C ∧
      ∀ p q : ℤ, 1 ≤ q → C / (q : ℝ) ^ κ ≤ |s - p / q|) :
    ∃ B : ℝ, ∀ x y : ℤ, y ≠ 0 → ‖(x / y : ℂ) - θ‖ ≤ K / |(y : ℝ)| ^ n → |(y : ℝ)| ≤ B := by
  by_cases im : θ.im = 0
  · obtain ⟨κ, hκ, C, hC, low⟩ := H θ.re (by apply Complex.ext <;> simp [im])
    refine ⟨(K / C) ^ ((n - κ)⁻¹), fun x y hy h => ?_⟩
    have ypos : 0 < |(y : ℝ)| := by positivity
    -- write the quotient with a positive denominator
    obtain ⟨p, hp⟩ : ∃ p : ℤ, (x / y : ℝ) = p / (|y| : ℤ) := by
      rcases abs_choice y with e | e <;> rw [e]
      · exact ⟨x, rfl⟩
      · exact ⟨-x, by push_cast; rw [neg_div_neg_eq]⟩
    have a := low p |y| (Int.one_le_abs hy)
    rw [← hp, Int.cast_abs] at a
    have b : |θ.re - x / y| = ‖(x / y : ℂ) - θ‖ := by
      have : (x / y : ℂ) - θ = ((x / y - θ.re : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [← Complex.ofReal_intCast, ← Complex.ofReal_div]
        · simp [← Complex.ofReal_intCast, ← Complex.ofReal_div, im]
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    rw [b] at a
    have c := a.trans h
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos ypos _) (by positivity)] at c
    have d : |(y : ℝ)| ^ ((n : ℝ) - κ) ≤ K / C := by
      rw [Real.rpow_sub ypos, Real.rpow_natCast, div_le_div_iff₀ (Real.rpow_pos_of_pos ypos _) hC]
      linarith
    exact (Real.le_rpow_inv_iff_of_pos ypos.le (by positivity) (by linarith)).mpr d
  · refine ⟨K / |θ.im|, fun x y hy h => ?_⟩
    have one : 1 ≤ |(y : ℝ)| := by exact_mod_cast Int.one_le_abs hy
    have a : |θ.im| ≤ ‖(x / y : ℂ) - θ‖ := by
      have := Complex.abs_im_le_norm ((x / y : ℂ) - θ)
      have e : ((x / y : ℂ) - θ).im = -θ.im := by
        simp [← Complex.ofReal_intCast, ← Complex.ofReal_div]
      rwa [e, abs_neg] at this
    have b : K / |(y : ℝ)| ^ n ≤ K / |(y : ℝ)| := by
      gcongr; exact le_self_pow₀ one (by omega)
    have c := (a.trans h).trans b
    rw [le_div_iff₀ (by positivity)] at c ⊢
    linarith

/-- For each `y` there are only finitely many `x`. -/
lemma finiteRow {f : ℤ[X]} {n : ℕ} (hn : 1 ≤ n) (hc : f.coeff n ≠ 0) (m y : ℤ) :
    {x : ℤ | MvPolynomial.aeval ![x, y] (f.homogenize n) = m}.Finite := by
  let g : ℤ[X] := ∑ k ∈ Finset.range (n + 1), C (f.coeff k * y ^ (n - k)) * X ^ k - C m
  have g0 : g ≠ 0 := by
    intro e
    have := congrArg (fun q : ℤ[X] => q.coeff n) e
    simp only [g, coeff_sub, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_C, coeff_zero] at this
    rw [Finset.sum_eq_single n (by intro b _ hb; simp [hb.symm]) (by simp)] at this
    simp [show n ≠ 0 by omega] at this
    exact hc this
  refine (g.roots.toFinset.finite_toSet).subset fun x hx => ?_
  have hx : MvPolynomial.aeval ![x, y] (f.homogenize n) = m := hx
  simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots g0, IsRoot.def]
  rw [eval_form] at hx
  simp only [g, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  rw [sub_eq_zero, ← hx]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp; ring

/-- nt.diophantine.thue.proof -/
theorem thue {F : MvPolynomial (Fin 2) ℤ} {n : ℕ} (hn : 3 ≤ n) (hF : F.IsHomogeneous n)
    (hi : Irreducible (MvPolynomial.map (Int.castRingHom ℚ) F)) {m : ℤ} (_hm : m ≠ 0)
    (H : ∀ θ : ℝ, MvPolynomial.aeval ![θ, 1] F = 0 → ∃ κ : ℝ, κ < n ∧ ∃ C : ℝ, 0 < C ∧
      ∀ p q : ℤ, 1 ≤ q → C / (q : ℝ) ^ κ ≤ |θ - p / q|) :
    {v : ℤ × ℤ | MvPolynomial.eval ![v.1, v.2] F = m}.Finite := by
  -- `f = F(t,1)`
  set f : ℤ[X] := MvPolynomial.aeval ![X, 1] F with hf
  have Ff : F = f.homogenize n := (homogenize_eq_of_isHomogeneous hF hf.symm).symm
  have hd : f.natDegree ≤ n := by
    have : f = ∑ k ∈ Finset.range (n + 1), C (f.coeff k) * X ^ k := by
      have e := eval_form (A := ℤ[X]) f n X 1
      rw [← Ff] at e
      refine hf.trans (Eq.trans (by congr!) (e.trans ?_))
      simp
    rw [this]
    refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (by simpa [Nat.lt_succ_iff] using hk)
  clear_value f
  subst Ff
  rw [← homogenize_map] at hi
  have inj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hd' : (f.map (Int.castRingHom ℚ)).natDegree ≤ n := natDegree_map_le.trans hd
  have irr := dehomogenised (by omega) hd' hi
  have deg : f.natDegree = n := by
    rw [← natDegree_map_eq_of_injective inj]; exact leading (by omega) hd' hi
  have cn : f.coeff n ≠ 0 := by
    rw [← deg]; intro e
    have : f = 0 := leadingCoeff_eq_zero.mp e
    rw [this] at deg; simp at deg; omega
  obtain ⟨K, hK, near⟩ := closeZero (by omega) deg irr m
  have bd (θ : ℂ) (hθ : θ ∈ zeros f) := bounded (n := n) (by omega) hK θ (fun s hs => by
    apply H s
    have r : aeval θ f = 0 := by
      have := (mem_roots'.mp (Multiset.mem_toFinset.mp hθ)).2
      rwa [IsRoot.def, eval_map] at this
    rw [aeval_homogenize_of_eq_one hd _ (by simp)]
    have k : ((aeval s f : ℝ) : ℂ) = aeval (s : ℂ) f := by
      simpa using (aeval_algebraMap_apply ℂ s f).symm
    rw [hs, r] at k
    simpa using k)
  choose! B hB using bd
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ θ ∈ zeros f, B θ ≤ M := by
    obtain ⟨M, h⟩ := ((zeros f).image B).exists_le
    exact ⟨M, fun θ hθ => h _ (Finset.mem_image_of_mem B hθ)⟩
  have fin : (⋃ y ∈ Set.Icc (-⌈|M|⌉) ⌈|M|⌉, (fun x => (x, y)) ''
      {x : ℤ | MvPolynomial.aeval ![x, y] (f.homogenize n) = m}).Finite :=
    (Set.finite_Icc _ _).biUnion fun y _ => (finiteRow (by omega) cn m y).image _
  refine fin.subset ?_
  rintro ⟨x, y⟩ h
  have h : MvPolynomial.aeval ![x, y] (f.homogenize n) = m := h
  have hy : |y| ≤ ⌈|M|⌉ := by
    by_cases y0 : y = 0
    · rw [y0, abs_zero]; exact Int.ceil_nonneg (abs_nonneg M)
    · obtain ⟨θ, hθ, c⟩ := near x y y0 h
      have := ((hB θ hθ x y y0 c).trans (hM θ hθ)).trans (le_abs_self M)
      exact_mod_cast this.trans (Int.le_ceil |M|)
  simp only [Set.mem_iUnion]
  exact ⟨y, abs_le.mp hy, x, h, rfl⟩

end Arche.Lessons.Diophantine.Thue
