import Mathlib
import Arche.Lessons.QuadraticForms.Shared

/-! nt.places.approximation.proof: one rational number is near to given numbers at finitely many places. -/

namespace Arche.Lessons.Places.Approximation
open QuadraticForms.Shared Filter Topology

/-- The absolute value `|·|_v` of `ℚ_v`. -/
noncomputable def abv : (v : Place) → AbsoluteValue v.Completion ℝ
  | .prime p => (NormedField.toAbsoluteValue ℚ_[p] : AbsoluteValue ℚ_[p] ℝ)
  | .infinite => (NormedField.toAbsoluteValue ℝ : AbsoluteValue ℝ ℝ)

lemma abv_prime (p : Nat.Primes) (q : ℚ) : abv (.prime p) (q : (Place.prime p).Completion) = ‖(q : ℚ_[p])‖ := rfl
lemma abv_infinite (q : ℚ) : abv .infinite (q : Place.infinite.Completion) = |(q : ℝ)| := rfl

/-- The prime of a place, and `1` for `∞`. -/
def base : Place → ℕ
  | .prime p => p
  | .infinite => 1

lemma base_pos (v : Place) : 0 < base v := by
  cases v with
  | prime p => exact p.2.pos
  | infinite => exact one_pos

lemma normDvd (l : Nat.Primes) {n : ℕ} (h : (l : ℕ) ∣ n) : ‖((n : ℚ) : ℚ_[l])‖ < 1 := by
  rw [Rat.cast_natCast]; exact Padic.norm_natCast_lt_one_iff.mpr h

lemma normOther (l : Nat.Primes) {n : ℕ} (h : Nat.Coprime l n) : ‖((n : ℚ) : ℚ_[l])‖ = 1 := by
  rw [Rat.cast_natCast]; exact Padic.norm_natCast_eq_one_iff.mpr h

open Classical in
/-- Step 1. A positive rational number that is large at `v` and small at the other places of `S`. -/
theorem large (S : Finset Place) (v : Place) :
    ∃ c : ℚ, 0 < c ∧ 1 < abv v c ∧ ∀ w ∈ S, w ≠ v → abv w c < 1 := by
  cases v with
  | infinite =>
    -- twice the product of the primes in `S`
    let n := 2*∏ w ∈ S, base w
    have pos : 1 ≤ ∏ w ∈ S, base w := Finset.prod_pos fun w _ => base_pos w
    refine ⟨n,by positivity,?_,fun w hw ne => ?_⟩
    · rw [abv_infinite,Rat.cast_natCast,abs_of_nonneg (by positivity)]
      exact_mod_cast (by omega : 1 < n)
    · cases w with
      | infinite => exact absurd rfl ne
      | prime l => exact normDvd l ((Finset.dvd_prod_of_mem base hw).mul_left 2)
  | prime p =>
    -- the product of the other primes in `S`, divided by a power of `p`
    let m := ∏ w ∈ S.erase (.prime p), base w
    have pos : 1 ≤ m := Finset.prod_pos fun w _ => base_pos w
    let k := m
    have hk : m < (p : ℕ)^k := Nat.lt_pow_self p.2.one_lt
    have cop : Nat.Coprime p m := Nat.Coprime.prod_right fun w hw => by
      cases w with
      | infinite => exact Nat.coprime_one_right _
      | prime l =>
        refine (Nat.coprime_primes p.2 l.2).mpr fun e => (Finset.mem_erase.mp hw).1 ?_
        rw [Subtype.ext e]
    have pk : (0 : ℝ) < ((p : ℕ) : ℝ)^k := pow_pos (by exact_mod_cast p.2.pos) _
    have pkQ : (0 : ℚ) < ((p : ℕ) : ℚ)^k := pow_pos (by exact_mod_cast p.2.pos) _
    refine ⟨m/((p : ℕ) : ℚ)^k,by positivity,?_,fun w hw ne => ?_⟩
    · -- `|c|_p = p^k`
      rw [abv_prime,Rat.cast_div,norm_div,normOther p cop,Rat.cast_pow,Rat.cast_natCast,norm_pow,Padic.norm_p,
        inv_pow,one_div,inv_inv]
      exact_mod_cast pos.trans_lt hk
    · cases w with
      | infinite =>
        rw [abv_infinite,abs_of_nonneg (by positivity)]
        push_cast
        rw [div_lt_one pk]; exact_mod_cast hk
      | prime l =>
        have ne' : l ≠ p := fun e => ne (by rw [e])
        have c : Nat.Coprime l ((p : ℕ)^k) :=
          Nat.Coprime.pow_right _ ((Nat.coprime_primes l.2 p.2).mpr fun e => ne' (Subtype.ext e))
        have := normOther l c
        push_cast at this
        change ‖((((m : ℕ) : ℚ)/((p : ℕ) : ℚ)^k : ℚ) : ℚ_[l])‖ < 1
        rw [Rat.cast_div,norm_div,Rat.cast_pow,Rat.cast_natCast (p : ℕ),this,div_one]
        exact normDvd l (Finset.dvd_prod_of_mem base (Finset.mem_erase.mpr ⟨ne,hw⟩))

section Limits
variable {K : Type*} [Field K] (A : AbsoluteValue K ℝ)

/-- Where `c` is large, `cⁿ/(1+cⁿ)` tends to `1`. -/
lemma nearOne {c : K} (h : 1 < A c) {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, A (c^n/(1+c^n)-1) < η := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt h).eventually_gt_atTop (1+1/η)] with n hn
  -- `|1+cⁿ| ≥ |c|ⁿ-1`
  have low : A c^n-1 ≤ A (1+c^n) := by
    have := A.add_le (1+c^n) (-1)
    rw [show 1+c^n+-1 = c^n by ring,map_pow,A.map_neg,map_one] at this; linarith
  have i : 0 < 1/η := by positivity
  have big : 1/η < A (1+c^n) := by linarith
  have ne : 1+c^n ≠ 0 := A.pos_iff.mp (i.trans big)
  rw [show c^n/(1+c^n)-1 = -(1/(1+c^n)) by field_simp; ring,A.map_neg,map_div₀,map_one]
  exact (one_div_lt (i.trans big) hη).mpr big

/-- Where `c` is small, `cⁿ/(1+cⁿ)` tends to `0`. -/
lemma nearZero {c : K} (h : A c < 1) {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, A (c^n/(1+c^n)) < η := by
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (A.nonneg c) h
  filter_upwards [t.eventually_lt_const (show 0 < η/(1+η) by positivity)] with n hn
  -- `|1+cⁿ| ≥ 1-|c|ⁿ`
  have low : 1-A c^n ≤ A (1+c^n) := by
    have := A.add_le (1+c^n) (-c^n)
    rw [show 1+c^n+-c^n = 1 by ring,map_one,A.map_neg,map_pow] at this; linarith
  rw [lt_div_iff₀ (by positivity)] at hn
  have a0 := pow_nonneg (A.nonneg c) n
  have : 0 < A (1+c^n) := by nlinarith
  rw [map_div₀,map_pow,div_lt_iff₀ this]
  nlinarith

end Limits

/-- Step 2. A rational number near to `1` at `v` and near to `0` at the other places of `S`. -/
theorem separate (S : Finset Place) (v : Place) {η : ℝ} (hη : 0 < η) :
    ∃ e : ℚ, abv v ((e : v.Completion)-1) < η ∧ ∀ w ∈ S, w ≠ v → abv w e < η := by
  classical
  obtain ⟨c,-,hv,hw⟩ := large S v
  have all : ∀ᶠ n : ℕ in atTop, ∀ w ∈ S, w ≠ v → abv w ((c : w.Completion)^n/(1+(c : w.Completion)^n)) < η := by
    rw [eventually_all_finset]
    intro w hS
    by_cases h : w = v
    · exact .of_forall fun n ne => absurd h ne
    · exact (nearZero (abv w) (hw w hS h) hη).mono fun n hn _ => hn
  obtain ⟨n,h1,h2⟩ := ((nearOne (abv v) hv hη).and all).exists
  refine ⟨c^n/(1+c^n),?_,fun w hS ne => ?_⟩
  · push_cast; exact h1
  · push_cast; exact h2 w hS ne

/-- Every element of `ℚ_v` is a limit of rational numbers. -/
lemma dense (v : Place) (x : v.Completion) {ε : ℝ} (hε : 0 < ε) : ∃ y : ℚ, abv v ((y : v.Completion)-x) < ε := by
  cases v with
  | prime p =>
    obtain ⟨y,hy⟩ := Padic.rat_dense p x hε
    exact ⟨y,by rw [AbsoluteValue.map_sub]; exact hy⟩
  | infinite =>
    obtain ⟨y,hy⟩ := exists_rat_near (show ℝ from x) hε
    exact ⟨y,by rw [AbsoluteValue.map_sub]; exact hy⟩

/-- nt.places.approximation.proof. Step 3: add up. -/
theorem approximation (S : Finset Place) (x : ∀ v : Place, v.Completion) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℚ, ∀ v ∈ S, abv v ((r : v.Completion)-x v) < ε := by
  classical
  choose y hy using fun v => dense v (x v) (half_pos hε)
  -- a bound for the finitely many numbers `|y_v|_w`
  let M := ∑ w ∈ S, ∑ v ∈ S, abv w (y v)
  have M0 : 0 ≤ M := Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun v _ => (abv w).nonneg _
  have hη : 0 < ε/(2*(M+1)) := by positivity
  choose e he he' using fun v => separate S v hη
  refine ⟨∑ v ∈ S, y v*e v,fun w hw => ?_⟩
  have split : ((∑ v ∈ S, y v*e v : ℚ) : w.Completion)-y w =
      y w*(e w-1)+∑ v ∈ S.erase w, (y v : w.Completion)*e v := by
    push_cast
    rw [← Finset.add_sum_erase S _ hw]; ring
  have bound : abv w (((∑ v ∈ S, y v*e v : ℚ) : w.Completion)-y w) < ε/2 := by
    rw [split]
    calc _ ≤ abv w (y w)*abv w ((e w : w.Completion)-1)+∑ v ∈ S.erase w, abv w (y v)*abv w (e v) := by
          refine ((abv w).add_le _ _).trans (add_le_add (map_mul _ _ _).le ?_)
          refine ((abv w).sum_le _ _).trans (Finset.sum_le_sum fun v _ => (map_mul _ _ _).le)
      _ ≤ abv w (y w)*(ε/(2*(M+1)))+∑ v ∈ S.erase w, abv w (y v)*(ε/(2*(M+1))) := by
          refine add_le_add (mul_le_mul_of_nonneg_left (he w).le ((abv w).nonneg _)) (Finset.sum_le_sum fun v hv => ?_)
          exact mul_le_mul_of_nonneg_left (he' v w hw (Finset.ne_of_mem_erase hv).symm).le ((abv w).nonneg _)
      _ = (∑ v ∈ S, abv w (y v))*(ε/(2*(M+1))) := by
          rw [← Finset.sum_mul,← add_mul,Finset.add_sum_erase S (fun v => abv w (y v)) hw]
      _ ≤ M*(ε/(2*(M+1))) := by
          refine mul_le_mul_of_nonneg_right ?_ hη.le
          exact Finset.single_le_sum (f := fun w => ∑ v ∈ S, abv w (y v))
            (fun w _ => Finset.sum_nonneg fun v _ => (abv w).nonneg _) hw
      _ < ε/2 := by
          rw [mul_div_assoc',div_lt_div_iff₀ (by positivity) two_pos]; nlinarith
  calc _ = abv w ((((∑ v ∈ S, y v*e v : ℚ) : w.Completion)-y w)+((y w : w.Completion)-x w)) := by congr 1; ring
    _ ≤ _ := (abv w).add_le _ _
    _ < ε/2+ε/2 := add_lt_add bound (hy w)
    _ = ε := add_halves ε

end Arche.Lessons.Places.Approximation
