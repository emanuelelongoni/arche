import Arche.Lessons.YesNoFunctions.InfluenceCoefficients

/-! A function of low degree has many values different from zero, and a yes-no function of low
degree depends on few coordinates. -/
namespace Arche.Lessons.YesNoFunctions.FewCoordinates
open Finset hiding inf
open Shared Expansion InfluenceCoefficients

/-- The points at which `p` is not zero. -/
noncomputable def support {ι : Type*} [Fintype ι] [DecidableEq ι] (p : Cube ι → ℝ) : Finset (Cube ι) :=
  univ.filter fun x => p x ≠ 0

section Cut
variable {n : ℕ}

/-- The point with the first signs `y` and the last sign `u`. -/
def put (y : Cube (Fin n)) (u : ℤˣ) : Cube (Fin (n + 1)) := Fin.snoc (α := fun _ => ℤˣ) y u

lemma sum_put {M : Type*} [AddCommMonoid M] (F : Cube (Fin (n + 1)) → M) :
    ∑ x, F x = ∑ y, F (put y 1) + ∑ y, F (put y (-1)) := by
  have units (G : ℤˣ → M) : ∑ u, G u = G 1 + G (-1) := by
    rw [show (univ : Finset ℤˣ) = {1, -1} by decide, sum_pair (by decide)]
  rw [← (Fin.snocEquiv fun _ : Fin (n + 1) => ℤˣ).sum_comp, Fintype.sum_prod_type, units]
  rfl

lemma put_surj (x : Cube (Fin (n + 1))) : ∃ y u, x = put y u :=
  ⟨Fin.init x, x (Fin.last n), (Fin.snoc_init_self x).symm⟩

lemma mean_put (F : Cube (Fin (n + 1)) → ℝ) :
    mean F = (mean (fun y => F (put y 1)) + mean fun y => F (put y (-1))) / 2 := by
  simp only [mean, sum_put, Fintype.card_fin, pow_succ]
  field_simp

/-- A set of places among the first `n`. -/
def up (S : Finset (Fin n)) : Finset (Fin (n + 1)) := S.map Fin.castSuccEmb

lemma last_up (S : Finset (Fin n)) : Fin.last n ∉ up S := by
  simp [up, Fin.castSucc_ne_last]

lemma chi_up (S : Finset (Fin n)) (y : Cube (Fin n)) (u : ℤˣ) : chi (up S) (put y u) = chi S y := by
  simp [chi, up, put]

lemma chi_last (S : Finset (Fin n)) (y : Cube (Fin n)) (u : ℤˣ) :
    chi (insert (Fin.last n) (up S)) (put y u) = sgn u * chi S y := by
  rw [← chi_up S y u, chi, prod_insert (last_up S), chi]
  simp [put]

/-- The part of `p` without the last variable. -/
noncomputable def without (p : Cube (Fin (n + 1)) → ℝ) (y : Cube (Fin n)) : ℝ :=
  (p (put y 1) + p (put y (-1))) / 2

/-- The factor of the last variable. -/
noncomputable def factor (p : Cube (Fin (n + 1)) → ℝ) (y : Cube (Fin n)) : ℝ :=
  (p (put y 1) - p (put y (-1))) / 2

/-- `p = g + x_n h`. -/
lemma separate (p : Cube (Fin (n + 1)) → ℝ) (y : Cube (Fin n)) (u : ℤˣ) :
    p (put y u) = without p y + sgn u * factor p y := by
  unfold without factor
  rcases Int.units_eq_one_or u with h | h <;> subst h <;> simp <;> ring

lemma coeff_without (p : Cube (Fin (n + 1)) → ℝ) (S : Finset (Fin n)) :
    coeff (without p) S = coeff p (up S) := by
  simp only [coeff, mean_put, chi_up, without]
  rw [← mean_add, div_eq_mul_inv, ← mean_mul_const]
  congr 1; funext y; ring

lemma coeff_factor (p : Cube (Fin (n + 1)) → ℝ) (S : Finset (Fin n)) :
    coeff (factor p) S = coeff p (insert (Fin.last n) (up S)) := by
  simp only [coeff, mean_put, chi_last, factor]
  rw [← mean_add, div_eq_mul_inv, ← mean_mul_const]
  congr 1; funext y; simp; ring

lemma support_put (p : Cube (Fin (n + 1)) → ℝ) :
    (support p).card = (support fun y => p (put y 1)).card
      + (support fun y => p (put y (-1))).card := by
  simp only [support, card_filter]
  exact sum_put fun x => if p x ≠ 0 then 1 else 0

end Cut

/-- Part (a): `p ≠ 0` with coefficients only at sets of at most `k` places is not zero at
`2^{n-k}` points at least. -/
theorem manyValues {n : ℕ} : ∀ (k : ℕ) (p : Cube (Fin n) → ℝ), p ≠ 0 →
    (∀ S : Finset (Fin n), k < #S → coeff p S = 0) →
    (2 : ℝ) ^ ((n : ℤ) - k) ≤ (support p).card := by
  induction n with
  | zero =>
    intro k p hp _
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hp
    have one : 1 ≤ (support p).card := card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ x, hx⟩⟩
    calc (2 : ℝ) ^ (((0 : ℕ) : ℤ) - k) ≤ 2 ^ (0 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by simp)
      _ = 1 := zpow_zero _
      _ ≤ _ := by exact_mod_cast one
  | succ n ih =>
    intro k p hp low
    have lg (S : Finset (Fin n)) (hS : k < #S) : coeff (without p) S = 0 := by
      rw [coeff_without]; exact low _ (by simpa [up] using hS)
    have lh (S : Finset (Fin n)) (hS : k < #S + 1) : coeff (factor p) S = 0 := by
      rw [coeff_factor]
      refine low _ ?_
      rw [card_insert_of_notMem (last_up S)]; simpa [up] using hS
    have e₁ : (fun y => p (put y 1)) = fun y => without p y + factor p y := by
      funext y; rw [separate p]; simp
    have e₂ : (fun y => p (put y (-1))) = fun y => without p y - factor p y := by
      funext y; rw [separate p]; simp; ring
    rw [support_put]
    by_cases h₁ : (fun y => p (put y 1)) = 0 ∨ (fun y => p (put y (-1))) = 0
    · -- one half is zero, the other one is `2h` or `-2h`
      have hh : factor p ≠ 0 := by
        intro h
        refine hp (funext fun x => ?_)
        obtain ⟨y, u, rfl⟩ := put_surj x
        rw [separate p, h]
        rcases h₁ with z | z
        · have := congrFun (e₁.symm.trans z) y; simpa [h] using this
        · have := congrFun (e₂.symm.trans z) y; simpa [h] using this
      have hk : 1 ≤ k := by
        by_contra k0
        exact hh (ext_coeff fun S => by rw [lh S (by omega)]; simp [coeff])
      have b := ih (k - 1) (factor p) hh fun S hS => lh S (by omega)
      have ex : ((n + 1 : ℕ) : ℤ) - k = (n : ℤ) - (k - 1 : ℕ) := by omega
      refine (congrArg _ ex).trans_le (b.trans ?_)
      have sub : (support (factor p)).card ≤ (support fun y => p (put y 1)).card
          + (support fun y => p (put y (-1))).card := by
        rcases h₁ with z | z
        · refine le_add_left (card_le_card fun y hy => ?_)
          have a := congrFun (e₁.symm.trans z) y
          have b := congrFun e₂ y
          simp only [support, mem_filter, mem_univ, true_and, Pi.zero_apply] at hy a b ⊢
          rw [b]; intro c; exact hy (by linarith)
        · refine le_add_right (card_le_card fun y hy => ?_)
          have a := congrFun (e₂.symm.trans z) y
          have b := congrFun e₁ y
          simp only [support, mem_filter, mem_univ, true_and, Pi.zero_apply] at hy a b ⊢
          rw [b]; intro c; exact hy (by linarith)
      exact_mod_cast sub
    · -- both halves are different from zero
      rw [not_or] at h₁
      have b₁ := ih k _ h₁.1 fun S hS => by
        rw [e₁]; simp only [coeff, add_mul, mean_add]
        change coeff (without p) S + coeff (factor p) S = 0
        rw [lg S hS, lh S (by omega), add_zero]
      have b₂ := ih k _ h₁.2 fun S hS => by
        rw [e₂]; simp only [coeff, sub_mul, mean_sub]
        change coeff (without p) S - coeff (factor p) S = 0
        rw [lg S hS, lh S (by omega), sub_zero]
      have ex : (2 : ℝ) ^ (((n + 1 : ℕ) : ℤ) - k) = 2 ^ ((n : ℤ) - k) + 2 ^ ((n : ℤ) - k) := by
        rw [show ((n + 1 : ℕ) : ℤ) - k = ((n : ℤ) - k) + 1 by push_cast; ring,
          zpow_add_one₀ (by norm_num)]
        ring
      exact (ex.trans_le (add_le_add b₁ b₂)).trans_eq (Nat.cast_add _ _).symm

variable {n : ℕ}

lemma coeff_above {f : Cube (Fin n) → ℝ} {S : Finset (Fin n)} (h : degree f < #S) :
    coeff f S = 0 := by
  classical
  by_contra c
  exact absurd (le_sup (f := card) (mem_filter.mpr ⟨mem_univ S, c⟩)) (not_le.mpr h)

/-- The function `p` with `D_i f = x_i p`. -/
noncomputable def rest (i : Fin n) (f : Cube (Fin n) → ℝ) (x : Cube (Fin n)) : ℝ :=
  ∑ S with i ∈ S, coeff f S * chi (S.erase i) x

lemma diff_rest (i : Fin n) (f : Cube (Fin n) → ℝ) (x : Cube (Fin n)) :
    diff i f x = sgn (x i) * rest i f x := by
  rw [diff_expansion, rest, mul_sum, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  split_ifs with h
  · rw [chi, ← mul_prod_erase S _ h, chi]; ring
  · ring

lemma coeff_rest (i : Fin n) (f : Cube (Fin n) → ℝ) (T : Finset (Fin n)) :
    coeff (rest i f) T = if i ∈ T then 0 else coeff f (insert i T) := by
  symm
  refine coeff_unique (c := fun T => if i ∈ T then 0 else coeff f (insert i T)) (fun x => ?_) T
  have rw₁ : ∑ T, (if i ∈ T then 0 else coeff f (insert i T)) * chi T x
      = ∑ T with i ∉ T, coeff f (insert i T) * chi T x := by
    rw [sum_filter]; exact sum_congr rfl fun T _ => by split_ifs <;> simp_all
  rw [rw₁, rest]
  refine sum_nbij' (fun S => S.erase i) (fun T => insert i T) ?_ ?_ ?_ ?_ ?_
  · intro S _; simp
  · intro T _; simp
  · intro S hS; exact insert_erase (mem_filter.mp hS).2
  · intro T hT; exact erase_insert (mem_filter.mp hT).2
  · intro S hS; rw [insert_erase (mem_filter.mp hS).2]

/-- Part (b), the lower bound: an influence that is not zero is at least `2^{1-d}`. -/
lemma influence_large {f : Cube (Fin n) → ℝ} (hf : YesNo f) {d : ℕ} (hd : 1 ≤ d)
    (deg : degree f = d) {i : Fin n} (dep : Shared.DependsOn f i) : (2 : ℝ) ^ (1 - (d : ℤ)) ≤ inf i f := by
  have ne : rest i f ≠ 0 := by
    intro h; exact dep (funext fun x => by rw [diff_rest, h]; simp)
  have many := manyValues (d - 1) (rest i f) ne fun S hS => by
    rw [coeff_rest]
    split_ifs with h
    · rfl
    · exact coeff_above (by rw [card_insert_of_notMem h]; omega)
  have sq (x) : diff i f x ^ 2 = if rest i f x ≠ 0 then 1 else 0 := by
    have z : diff i f x = 0 ↔ rest i f x = 0 := by
      rw [diff_rest]; rcases sgn_eq (x i) with h | h <;> simp [h]
    have v : diff i f x = 0 ∨ diff i f x ^ 2 = 1 := by
      unfold diff
      rcases hf x with a | a <;> rcases hf (Shared.flip i x) with b | b <;> rw [a, b] <;> norm_num
    rcases v with v | v
    · simp [v, z.mp v]
    · have : rest i f x ≠ 0 := fun c => by rw [z.mpr c] at v; norm_num at v
      simp [v, this]
  have value : inf i f = (support (rest i f)).card / 2 ^ n := by
    simp only [Shared.inf, sq, ← prob_eq_mean, prob, Fintype.card_fin, support]
  rw [value, le_div_iff₀ (by positivity), ← zpow_natCast, ← zpow_add₀ (by norm_num)]
  convert many using 2
  omega

/-- Part (b), the upper bound: `I(f) ≤ d`. -/
lemma total_le_degree {f : Cube (Fin n) → ℝ} (hf : YesNo f) : totalInf f ≤ degree f := by
  rw [totalInf_eq]
  calc _ ≤ ∑ S, (degree f : ℝ) * coeff f S ^ 2 := by
        refine sum_le_sum fun S _ => ?_
        rcases le_or_gt #S (degree f) with h | h
        · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (sq_nonneg _)
        · simp [coeff_above h]
    _ = degree f := by rw [← mul_sum, ← mean_sq, hf.mean_sq, mul_one]

open Classical in
/-- Part (b): a yes-no function of degree `d ≥ 1` depends on at most `d 2^{d-1}` coordinates. -/
theorem few {f : Cube (Fin n) → ℝ} (hf : YesNo f) {d : ℕ} (hd : 1 ≤ d) (deg : degree f = d) :
    (univ.filter fun i => Shared.DependsOn f i).card ≤ d * 2 ^ (d - 1) := by
  have b : ((univ.filter fun i => Shared.DependsOn f i).card : ℝ) * 2 ^ (1 - (d : ℤ)) ≤ d := by
    calc _ = ∑ i with Shared.DependsOn f i, (2 : ℝ) ^ (1 - (d : ℤ)) := by simp
      _ ≤ ∑ i with Shared.DependsOn f i, inf i f :=
          sum_le_sum fun i hi => influence_large hf hd deg (mem_filter.mp hi).2
      _ ≤ totalInf f :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => inf_nonneg i f
      _ ≤ d := deg ▸ total_le_degree hf
  have e : (2 : ℝ) ^ (1 - (d : ℤ)) * 2 ^ (d - 1) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num), show 1 - (d : ℤ) + (d - 1 : ℕ) = 0 by omega,
      zpow_zero]
  have := mul_le_mul_of_nonneg_right b (show (0 : ℝ) ≤ 2 ^ (d - 1) by positivity)
  rw [mul_assoc, e, mul_one] at this
  exact_mod_cast this

/-- The functions `x_i` and `-x_i` have the degree `1`. -/
lemma degree_sign {c : ℝ} (hc : c ≠ 0) (i : Fin n) : degree (fun x => c * sgn (x i)) = 1 := by
  classical
  have h (S : Finset (Fin n)) : coeff (fun x => c * sgn (x i)) S = if S = {i} then c else 0 := by
    symm
    refine coeff_unique (c := fun S => if S = {i} then c else 0) (fun x => ?_) S
    simp [chi]
  apply le_antisymm
  · refine Finset.sup_le fun S hS => ?_
    have := (mem_filter.mp hS).2
    rw [h] at this
    have : S = {i} := by by_contra e; simp [e] at this
    simp [this]
  · have m : ({i} : Finset (Fin n)) ∈
        ({S | coeff (fun x => c * sgn (x i)) S ≠ 0} : Finset (Finset (Fin n))) := by simp [h, hc]
    have := le_sup (f := card) m
    rwa [card_singleton] at this

/-- Part (c): the yes-no functions of degree `1` are `x_i` and `-x_i`. -/
theorem degreeOne {f : Cube (Fin n) → ℝ} (hf : YesNo f) :
    degree f = 1 ↔ ∃ i, (f = fun x => sgn (x i)) ∨ f = fun x => -sgn (x i) := by
  classical
  constructor
  · intro deg
    have one := few hf le_rfl deg
    -- `f` is not constant: some coefficient at a nonempty set is not zero
    obtain ⟨S, hS, cS⟩ : ∃ S : Finset (Fin n), S.Nonempty ∧ coeff f S ≠ 0 := by
      by_contra! c
      have : degree f = 0 := Nat.le_zero.mp (Finset.sup_le fun S hS => by
        rcases S.eq_empty_or_nonempty with e | e
        · simp [e]
        · exact absurd (c S e) (mem_filter.mp hS).2)
      omega
    obtain ⟨i, hi⟩ := hS
    have dep {j : Fin n} {T : Finset (Fin n)} (hj : j ∈ T) (hT : coeff f T ≠ 0) :
        Shared.DependsOn f j := by
      intro z
      have := coeff_diff j f T
      rw [z, ite_eq_left hj] at this
      exact hT (this.symm.trans (by simp [coeff]))
    have only (j) (hj : Shared.DependsOn f j) : j = i :=
      card_le_one.mp (by simpa using one) j (by simpa using hj) i (by simpa using dep hi cS)
    -- so `f` is a function of the sign `x_i`
    have form (x) : f x = coeff f ∅ + coeff f {i} * sgn (x i) := by
      rw [expansion f x, ← sum_subset (subset_univ ({∅, {i}} : Finset (Finset (Fin n))))]
      · rw [sum_pair (singleton_nonempty i).ne_empty.symm]; simp [chi]
      · intro T _ hT
        by_cases z : coeff f T = 0
        · simp [z]
        · refine absurd ?_ hT
          have : T ⊆ {i} := fun j hj => by simp [only j (dep hj z)]
          simpa using subset_singleton_iff.mp this
    have hb : coeff f {i} ≠ 0 := by
      have : S = {i} := by
        refine eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj => only j (dep hj cS)⟩
      exact this ▸ cS
    have u := hf fun _ => 1
    have v := hf fun _ => -1
    rw [form] at u v
    simp only [sgn_one, sgn_neg, mul_one, mul_neg] at u v
    refine ⟨i, ?_⟩
    rcases u with u | u <;> rcases v with v | v
    · exact absurd (by linarith) hb
    · left; funext x
      rw [form x, show coeff f ∅ = 0 by linarith, show coeff f {i} = 1 by linarith]; ring
    · right; funext x
      rw [form x, show coeff f ∅ = 0 by linarith, show coeff f {i} = -1 by linarith]; ring
    · exact absurd (by linarith) hb
  · rintro ⟨i, h | h⟩
    · rw [h]; simpa using degree_sign (one_ne_zero) i
    · rw [h]; simpa using degree_sign (c := -1) (by norm_num) i

open Classical in
/-- x.comb.boolean.few-coordinates.solution: parts (a), (b) and (c). -/
theorem fewCoordinates (n : ℕ) :
    (∀ (k : ℕ) (p : Cube (Fin n) → ℝ), p ≠ 0 →
      (∀ S : Finset (Fin n), k < #S → coeff p S = 0) →
      (2 : ℝ) ^ ((n : ℤ) - k) ≤ (univ.filter fun x => p x ≠ 0).card) ∧
    (∀ f : Cube (Fin n) → ℝ, YesNo f → ∀ d : ℕ, 1 ≤ d → degree f = d →
      (univ.filter fun i => Shared.DependsOn f i).card ≤ d * 2 ^ (d - 1)) ∧
    ∀ f : Cube (Fin n) → ℝ, YesNo f →
      (degree f = 1 ↔ ∃ i, (f = fun x => sgn (x i)) ∨ f = fun x => -sgn (x i)) :=
  ⟨fun k p hp h => by
      have := manyValues k p hp h
      unfold support at this
      convert this,
    fun _ hf _ hd deg => by convert few hf hd deg, fun _ hf => degreeOne hf⟩

end Arche.Lessons.YesNoFunctions.FewCoordinates
