import Mathlib
open Filter Topology Finset
namespace Arche.Lessons.Padic.Ostrowski

open AbsoluteValue Rat.AbsoluteValue Real
variable {f : AbsoluteValue ℚ ℝ}

private lemma roots {x y C : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 < C)
    (bound : ∀ k : ℕ, 1 ≤ k → x^k ≤ C*k*y^k) : x ≤ y := by
  have t : Tendsto (fun k : ℕ => C ^ (k : ℝ)⁻¹) atTop (𝓝 1) :=
    ((continuous_iff_continuousAt.mpr fun _ => continuousAt_const_rpow hc.ne').tendsto'
      0 1 (rpow_zero C)).comp (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have u : Tendsto (fun k : ℕ => (k:ℝ) ^ (k:ℝ)⁻¹) atTop (𝓝 1) := by
    simp_rw [← one_div]
    exact tendsto_rpow_div.comp tendsto_natCast_atTop_atTop
  have lim := (t.mul u).mul_const y
  rw [one_mul, one_mul] at lim
  apply ge_of_tendsto lim
  filter_upwards [eventually_ge_atTop 1] with k hk
  have a := rpow_le_rpow (pow_nonneg hx k) (bound k hk) (inv_nonneg.mpr (Nat.cast_nonneg k))
  rw [mul_rpow (by positivity) (by positivity), mul_rpow hc.le (by positivity),
    ← rpow_natCast x, ← rpow_natCast y, rpow_rpow_inv hx (by positivity),
    rpow_rpow_inv hy (by positivity)] at a
  exact a

private lemma strong (bdd : ∀ n : ℕ, f n ≤ 1) (x y : ℚ) :
    f (x+y) ≤ max (f x) (f y) := by
  let M := max (f x) (f y)
  have hm : 0 ≤ M := le_max_of_le_left (f.nonneg _)
  apply roots (f.nonneg _) hm (by norm_num : (0:ℝ) < 2)
  intro k hk
  rw [← map_pow, add_pow]
  apply (f.sum_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ range (k+1), M^k := by
      refine sum_le_sum fun i hi => ?_
      have hi' : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [map_mul, map_mul, map_pow, map_pow]
      calc
        _ ≤ M^i * M^(k-i) * 1 := by
          have a : f x ≤ M := le_max_left _ _
          have b : f y ≤ M := le_max_right _ _
          gcongr
          exact bdd _
        _ = _ := by rw [mul_one, ← pow_add, Nat.add_sub_of_le hi']
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add_one]
      exact mul_le_mul_of_nonneg_right (by linarith [(Nat.one_le_cast (α := ℝ)).mpr hk])
        (pow_nonneg hm _)

private lemma smallPrime (nt : f.IsNontrivial) (bdd : ∀ n : ℕ, f n ≤ 1) :
    ∃ p : ℕ, p.Prime ∧ f p < 1 := by
  by_contra! h
  apply (isNontrivial_iff_ne_trivial f).mp nt
  apply eq_on_nat_iff_eq.mp
  refine induction_on_primes (by simp) (by simp) ?_
  intro p n hp ih
  have one := le_antisymm (bdd p) (h p hp)
  simp [map_mul, one, ih, hp.ne_zero]

private lemma other (bdd : ∀ n : ℕ, f n ≤ 1) {p q : ℕ} (hp : p.Prime)
    (low : f p < 1) (hq : q.Prime) (ne : p ≠ q) : f q = 1 := by
  obtain ⟨u,v,e⟩ : IsCoprime (p:ℤ) (q:ℤ) := ((Nat.coprime_primes hp hq).mpr ne).isCoprime
  have ez := congrArg (Int.cast : ℤ → ℚ) e
  push_cast at ez
  have H := strong bdd (u*p) (v*q)
  rw [ez, map_one, map_mul, map_mul, le_max_iff] at H
  have le (z : ℤ) (a : ℕ) : f z * f a ≤ f a :=
    mul_le_of_le_one_left (f.nonneg _) (by rw [← f.apply_natAbs_eq]; exact bdd _)
  exact le_antisymm (bdd q) ((H.resolve_left ((le u p).trans_lt low).not_ge).trans (le v q))

private lemma finitePlace (nt : f.IsNontrivial) (bdd : ∀ n : ℕ, f n ≤ 1) :
    ∃! p, ∃ (_ : Fact p.Prime), f.IsEquiv (padic p) := by
  obtain ⟨p,hp,low⟩ := smallPrime nt bdd
  let : Fact p.Prime := ⟨hp⟩
  have pp : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have fp := f.pos (Nat.cast_ne_zero.mpr hp.ne_zero)
  let s := -logb p (f p)
  have hs : 0 < s := neg_pos.mpr (logb_neg pp fp low)
  refine ⟨p, ⟨inferInstance, IsEquiv.symm (exists_nat_rpow_iff_isEquiv.mp ⟨s,hs,?_⟩)⟩, ?_⟩
  · have prime (q : ℕ) (hq : q.Prime) : padic p q ^ s = f q := by
      rw [padic_eq_padicNorm]
      by_cases e : p = q
      · subst q
        rw [padicNorm.padicNorm_p_of_prime, Rat.cast_inv, Rat.cast_natCast,
          inv_rpow (by positivity), ← rpow_neg (by positivity)]
        simpa [s] using rpow_logb (zero_lt_one.trans pp) pp.ne' fp
      rw [(padicNorm.nat_eq_one_iff _).mpr (hp.coprime_iff_not_dvd.mp
        ((Nat.coprime_primes hp hq).mpr e)), Rat.cast_one, one_rpow, other bdd hp low hq e]
    refine induction_on_primes (by simp [hs.ne']) (by simp) ?_
    intro q a hq ih
    rw [Nat.cast_mul, map_mul, map_mul, mul_rpow (by positivity) (by positivity), prime q hq, ih]
  rintro q ⟨hq,he⟩
  by_contra ne
  obtain ⟨c,_,hc⟩ := exists_nat_rpow_iff_isEquiv.mpr he
  have eq := hc q
  rw [other bdd hp low hq.out (Ne.symm ne), one_rpow, padic_eq_padicNorm,
    padicNorm.padicNorm_p_of_prime, Rat.cast_inv, Rat.cast_natCast] at eq
  exact (inv_lt_one_of_one_lt₀ (by exact_mod_cast hq.out.one_lt : (1:ℝ) < q)).ne eq.symm

private lemma compareBases {a b : ℕ} (ha : 1 < a) (hb : 1 < b) :
    f b ≤ (max 1 (f a)) ^ logb a b := by
  let M := max 1 (f a)
  let L := logb a b
  have hm : 1 ≤ M := le_max_left _ _
  have hm0 : 0 < M := zero_lt_one.trans_le hm
  have hl : 0 < L := logb_pos (by exact_mod_cast ha) (by exact_mod_cast hb)
  apply roots (f.nonneg _) (by positivity) (show 0 < (L+1)*a by positivity)
  intro k hk
  let d := Nat.log a (b^k)
  have hd : (d:ℝ) ≤ k*L := by
    simpa [L, logb_pow, d] using natLog_le_logb (b^k) a
  let digits := a.digits (b^k)
  have len : digits.length = d+1 := Nat.length_digits _ _ ha (by positivity)
  have top (i : ℕ) (hi : i < digits.length) : f a ^ i ≤ (M^L)^k := by
    have le : (i:ℝ) ≤ L*k := by
      rw [mul_comm]
      exact (Nat.cast_le.mpr (show i ≤ d by omega)).trans hd
    rw [← rpow_mul_natCast hm0.le]
    exact (pow_le_pow_left₀ (f.nonneg _) (le_max_right 1 (f a)) i).trans
      ((rpow_natCast M i).symm.le.trans (rpow_le_rpow_of_exponent_le hm le))
  let terms := digits.zipIdx.map fun t => (t.1 : ℚ)*(a:ℚ)^t.2
  have expansion : terms.sum = ((b^k : ℕ) : ℚ) := by
    have e := congrArg (Nat.cast : ℕ → ℚ) (Nat.eq_mapIdx_digits_sum a (b^k))
    simpa [terms, digits, List.mapIdx_eq_zipIdx_map, Function.comp_def] using e
  rw [← map_pow, ← Nat.cast_pow, ← expansion]
  apply (listSum_le f terms).trans
  unfold terms
  rw [List.map_map]
  apply (List.sum_le_length_nsmul _ ((a:ℝ)*(M^L)^k) ?_).trans
  · rw [List.length_map, List.length_zipIdx, len, nsmul_eq_mul, Nat.cast_add_one]
    calc
      _ ≤ ((L+1)*k) * ((a:ℝ)*(M^L)^k) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith [(Nat.one_le_cast (α := ℝ)).mpr hk]
      _ = _ := by ring
  intro x hx
  obtain ⟨⟨c,i⟩,hi,rfl⟩ := List.mem_map.mp hx
  have mem : c ∈ a.digits (b^k) := by
    obtain ⟨_,lt,eq⟩ := List.mem_zipIdx hi
    rw [eq]
    exact List.getElem_mem _
  have coeff : f c ≤ (a:ℝ) := (f.apply_nat_le_self c).trans
    (Nat.cast_le.mpr (Nat.digits_lt_base ha mem).le)
  simp only [Function.comp_apply, map_mul, map_pow]
  exact mul_le_mul coeff (top i (by simpa using (List.mem_zipIdx hi).2.1))
    (pow_nonneg (f.nonneg _) _) (Nat.cast_nonneg _)

private lemma infinitePlace (unb : ¬ ∀ n : ℕ, f n ≤ 1) : f.IsEquiv real := by
  push Not at unb
  obtain ⟨n,hn⟩ := unb
  have hn' : 1 < n := by
    by_contra! h
    interval_cases n <;> norm_num at hn
  have big (a : ℕ) (ha : 1 < a) : 1 < f a := by
    by_contra! h
    have := compareBases (f := f) ha hn'
    rw [max_eq_left h, one_rpow] at this
    exact hn.not_ge this
  have ratio (a b : ℕ) (ha : 1 < a) (hb : 1 < b) :
      logb b (f b) ≤ logb a (f a) := by
    have cmp := compareBases (f := f) ha hb
    rw [max_eq_right (big a ha).le] at cmp
    have l := log_le_log (zero_lt_one.trans (big b hb)) cmp
    rw [log_rpow (zero_lt_one.trans (big a ha)), ← log_div_log] at l
    rw [← log_div_log, ← log_div_log, div_le_iff₀ (log_pos (by exact_mod_cast hb))]
    exact l.trans_eq (by ring)
  refine IsEquiv.symm (exists_nat_rpow_iff_isEquiv.mp
    ⟨logb n (f n), logb_pos (by exact_mod_cast hn') hn, fun a => ?_⟩)
  have pos := logb_pos (by exact_mod_cast hn' : (1:ℝ) < n) hn
  by_cases ha : 1 < a
  · have eq := le_antisymm (ratio a n ha hn') (ratio n a hn' ha)
    have ar : (1:ℝ) < a := by exact_mod_cast ha
    rw [eq, real_eq_abs, Rat.cast_abs, Rat.cast_natCast, abs_of_nonneg (by positivity)]
    exact rpow_logb (zero_lt_one.trans ar) ar.ne' (zero_lt_one.trans (big a ha))
  have : a ≤ 1 := by omega
  interval_cases a <;> simp [pos.ne']

/-- nt.padic.ostrowski.proof -/
theorem classify (f : AbsoluteValue ℚ ℝ) (nt : f.IsNontrivial) :
    f.IsEquiv real ∨ ∃! p, ∃ (_ : Fact p.Prime), f.IsEquiv (padic p) := by
  by_cases h : ∀ n : ℕ, f n ≤ 1
  · exact Or.inr (finitePlace nt h)
  exact Or.inl (infinitePlace h)



end Arche.Lessons.Padic.Ostrowski
