import Arche.Lessons.GeoBlowUps.Shared
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Analytic.Polynomial

/-! Orders of the strict transform at the points of the exceptional curve: parts (a) and (b). -/

open Filter Topology Polynomial
namespace Arche.Lessons.GeoBlowUps.Points
open Shared
noncomputable section

/-- A point of the exceptional curve: `some c` is the direction `(1 : c)`, `none` is `(0 : 1)`. -/
abbrev Pt := Option ℂ

def dir : Pt → ℂ × ℂ
  | some c => (1, c)
  | none => (0, 1)

/-- The strict transform in a coordinate system around a point: `x`, `t` around `(1 : c)`, and `y`, `s`
around `(0 : 1)`. The second system is the first one after the exchange of `x` and `y`. -/
def chart (F : ℂ × ℂ → ℂ) (m : ℕ) : Pt → ℂ × ℂ → ℂ
  | some _ => strict F m
  | none => strict (F ∘ Prod.swap) m

/-- The coordinates of a point in its coordinate system. -/
def base : Pt → ℂ × ℂ
  | some c => (0, c)
  | none => (0, 0)

/-- The multiplicity of a point as a zero of the lowest form. -/
def mult (F : ℂ × ℂ → ℂ) (m : ℕ) : Pt → ℕ∞
  | some c => analyticOrderAt (fun t => form F 0 m (1, t)) c
  | none => analyticOrderAt (fun s => form F 0 m (s, 1)) 0

variable {F : ℂ × ℂ → ℂ} {m : ℕ}

lemma form_swap (F : ℂ × ℂ → ℂ) (k : ℕ) (z : ℂ × ℂ) :
    form (F ∘ Prod.swap) 0 k z = form F 0 k z.swap := by
  unfold form; congr 2

lemma swapped (h : HasOrder F 0 m) : HasOrder (F ∘ Prod.swap) 0 m := by
  refine ⟨?_, fun k hk z => by rw [form_swap]; exact h.low k hk _, ?_⟩
  · exact h.an.comp_of_eq (f := Prod.swap) (analyticAt_snd.prod analyticAt_fst) rfl
  · obtain ⟨z, hz⟩ := h.top; exact ⟨z.swap, by rwa [form_swap, Prod.swap_swap]⟩

/-- On the exceptional curve the strict transform is the lowest form. -/
lemma chart_base (F : ℂ × ℂ → ℂ) (m : ℕ) (e : Pt) : chart F m e (base e) = form F 0 m (dir e) := by
  cases e with
  | some c => exact strict_zero F m c
  | none => exact (strict_zero _ m 0).trans (form_swap F m _)

lemma chart_analytic (h : HasOrder F 0 m) (e : Pt) : AnalyticAt ℂ (chart F m e) (base e) := by
  cases e with
  | some c => exact strict_analytic h.an h.low c
  | none => exact strict_analytic (swapped h).an (swapped h).low 0

/-- An order can only grow by restriction to `x = x₀`. -/
lemma order_restrict {G : ℂ × ℂ → ℂ} {x c : ℂ} {k : ℕ} (h : AnalyticAt ℂ G (x, c))
    (l : ∀ i < k, ∀ z, form G (x, c) i z = 0) :
    (k : ℕ∞) ≤ analyticOrderAt (fun t => G (x, t)) c := by
  have an := line_analytic h (0, 1)
  have le : (k : ℕ∞) ≤ analyticOrderAt (fun lam : ℂ => G ((x, c) + lam • ((0 : ℂ), (1 : ℂ)))) 0 := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero an]
    intro i hi
    have := l i hi (0, 1)
    rw [form, div_eq_zero_iff] at this
    exact this.resolve_right (by exact_mod_cast i.factorial_ne_zero)
  have an' : AnalyticAt ℂ (fun t => G (x, t)) c :=
    h.comp_of_eq (f := fun t : ℂ => (x, t)) (analyticAt_const.prod analyticAt_id) rfl
  rw [natCast_le_analyticOrderAt an] at le
  rw [natCast_le_analyticOrderAt an']
  obtain ⟨g, ga, eg⟩ := le
  refine ⟨fun t => g (t - c), ga.comp_of_eq (f := fun t : ℂ => t - c) (by fun_prop) (by simp), ?_⟩
  have c0 : Tendsto (fun t : ℂ => t - c) (𝓝 c) (𝓝 0) := by
    have : Continuous fun t : ℂ => t - c := by fun_prop
    simpa using this.tendsto c
  filter_upwards [c0.eventually eg] with t ht
  simpa using ht

lemma order_le_mult' {e : Pt} {k : ℕ} (h : AnalyticAt ℂ (chart F m e) (base e))
    (l : ∀ i < k, ∀ z, form (chart F m e) (base e) i z = 0) : (k : ℕ∞) ≤ mult F m e := by
  cases e with
  | some c =>
    have := order_restrict h l
    simp only [chart, strict_zero] at this
    exact this
  | none =>
    have := order_restrict h l
    simp only [chart, strict_zero, form_swap] at this
    exact this

lemma order_le_mult {e : Pt} {k : ℕ} (h : HasOrder (chart F m e) (base e) k) :
    (k : ℕ∞) ≤ mult F m e := order_le_mult' h.an h.low

/-- The order of a zero of a polynomial. -/
lemma order_poly {R : ℂ[X]} (h : R ≠ 0) (c : ℂ) :
    analyticOrderAt (fun t => R.eval t) c = R.rootMultiplicity c := by
  have an : AnalyticAt ℂ (fun t => R.eval t) c := by
    have := (analyticAt_id (𝕜 := ℂ) (z := c)).aeval_polynomial R
    simpa using this
  obtain ⟨S, hS, nd⟩ := R.exists_eq_pow_rootMultiplicity_mul_and_not_dvd h c
  rw [an.analyticOrderAt_eq_natCast]
  have anS : AnalyticAt ℂ (fun t => S.eval t) c := by
    have := (analyticAt_id (𝕜 := ℂ) (z := c)).aeval_polynomial S
    simpa using this
  refine ⟨_, anS, fun z => nd (dvd_iff_isRoot.mpr z), Eventually.of_forall fun t => ?_⟩
  conv_lhs => rw [hS]
  simp

/-- The lowest form as a polynomial `Q` in `t = v / u`: the multiplicities of its zeros. -/
lemma lowest (h : HasOrder F 0 m) : ∃ Q : ℂ[X], Q ≠ 0 ∧
    (∀ u v, form F 0 m (u, v) = ∑ j ∈ Finset.range (m + 1), Q.coeff j * u ^ (m - j) * v ^ j) ∧
    (∀ c, mult F m (some c) = Q.rootMultiplicity c) ∧
    ∃ k : ℕ, mult F m none = k ∧ Q.natDegree + k ≤ m := by
  obtain ⟨a, ha⟩ := form_binary h.an m
  let Q : ℂ[X] := ∑ j ∈ Finset.range (m + 1), C (a j) * X ^ j
  let S : ℂ[X] := ∑ j ∈ Finset.range (m + 1), C (a j) * X ^ (m - j)
  have cQ (i : ℕ) : Q.coeff i = if i < m + 1 then a i else 0 := by
    simp [Q, coeff_X_pow]
  have cS (i : ℕ) (hi : i ≤ m) : S.coeff i = a (m - i) := by
    simp only [S, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (m - i)]
    · rw [ite_eq_left (by omega)]
    · intro j hj ne
      rw [Finset.mem_range] at hj
      exact ite_eq_right (by omega)
    · intro n; exact absurd (Finset.mem_range.mpr (by omega)) n
  obtain ⟨⟨u, v⟩, hz⟩ := h.top
  have ex : ∃ i ≤ m, a i ≠ 0 := by
    by_contra! n
    apply hz
    rw [ha]
    exact Finset.sum_eq_zero fun j hj => by
      rw [n j (by have := Finset.mem_range.mp hj; omega)]; ring
  obtain ⟨i, him, hi⟩ := ex
  have Q0 : Q ≠ 0 := by
    intro z
    have := cQ i
    rw [z, coeff_zero, ite_eq_left (by omega)] at this
    exact hi this.symm
  have S0 : S ≠ 0 := by
    intro z
    have := cS (m - i) (by omega)
    rw [z, coeff_zero, show m - (m - i) = i by omega] at this
    exact hi this.symm
  refine ⟨Q, Q0, fun u v => ?_, fun c => ?_, S.rootMultiplicity 0, ?_, ?_⟩
  · rw [ha]
    exact Finset.sum_congr rfl fun j hj => by rw [cQ, ite_eq_left (Finset.mem_range.mp hj)]
  · rw [← order_poly Q0, mult]
    congr 1; funext t
    rw [ha, eval_finsetSum]
    exact Finset.sum_congr rfl fun j _ => by simp
  · rw [← order_poly S0, mult]
    congr 1; funext s
    rw [ha, eval_finsetSum]
    exact Finset.sum_congr rfl fun j _ => by simp
  · -- the first coefficients of `S` are the last ones of `Q`
    have dv : X ^ S.rootMultiplicity 0 ∣ S := by
      simpa using S.pow_rootMultiplicity_dvd 0
    rw [X_pow_dvd_iff] at dv
    have km : S.rootMultiplicity 0 ≤ m - i := by
      by_contra! l
      have := dv (m - i) l
      rw [cS _ (by omega), show m - (m - i) = i by omega] at this
      exact hi this
    have : Q.natDegree ≤ m - S.rootMultiplicity 0 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rw [cQ]
      split_ifs with h'
      · have := dv (m - j) (by omega)
        rwa [cS _ (by omega), show m - (m - j) = j by omega] at this
      · rfl
    omega

/-- Step 1: the sum of the multiplicities is at most `m`. -/
lemma sum_mult (h : HasOrder F 0 m) (S : Finset Pt) (κ : Pt → ℕ) (hκ : ∀ e ∈ S, (κ e : ℕ∞) ≤ mult F m e) :
    ∑ e ∈ S, κ e ≤ m := by
  classical
  obtain ⟨Q, Q0, -, hc, k, hk, deg⟩ := lowest h
  have fin (T : Finset ℂ) (hT : ∀ c ∈ T, some c ∈ S) : ∑ c ∈ T, κ (some c) ≤ Q.natDegree := by
    calc ∑ c ∈ T, κ (some c) ≤ ∑ c ∈ T, Q.rootMultiplicity c := Finset.sum_le_sum fun c hcT => by
          have := hκ _ (hT c hcT); rw [hc] at this; exact_mod_cast this
      _ = ∑ c ∈ T, Q.roots.count c := by simp [count_roots]
      _ ≤ Q.roots.card := by
          rw [← Multiset.sum_count_eq_card (s := T ∪ Q.roots.toFinset) (fun a ha =>
            Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ha))]
          exact Finset.sum_le_sum_of_subset Finset.subset_union_left
      _ ≤ Q.natDegree := Q.card_roots'
  have split : ∑ e ∈ S, κ e ≤ (∑ c ∈ S.eraseNone, κ (some c)) + if none ∈ S then κ none else 0 := by
    have : S ⊆ (S.eraseNone.map Function.Embedding.some) ∪ (if none ∈ S then {none} else ∅) := by
      intro e he
      cases e with
      | some c => simp [he]
      | none => simp [he]
    refine (Finset.sum_le_sum_of_subset this).trans ?_
    refine (Nat.le_add_right _ _).trans (Finset.sum_union_inter (f := κ)).le |>.trans ?_
    rw [Finset.sum_map]
    split_ifs <;> simp
  have a := fin S.eraseNone fun c hc => by simpa using hc
  have b : (if none ∈ S then κ none else 0) ≤ k := by
    split_ifs with hn
    · have := hκ _ hn; rw [hk] at this; exact_mod_cast this
    · omega
  omega

/-- The strict transform has an order at each point. -/
lemma exists_order (h : HasOrder F 0 m) (e : Pt) : ∃ k, HasOrder (chart F m e) (base e) k := by
  classical
  have ex : ∃ k z, form (chart F m e) (base e) k z ≠ 0 := by
    by_contra! n
    -- otherwise the restriction to the exceptional curve would be zero
    have all (k : ℕ) : (k : ℕ∞) ≤ mult F m e :=
      order_le_mult' (chart_analytic h e) fun i _ z => n i z
    have := sum_mult h {e} (fun _ => m + 1) fun e' he => by
      rw [Finset.mem_singleton.mp he]; exact all _
    simp at this
  exact ⟨Nat.find ex, chart_analytic h e, fun k hk z => by
    by_contra n; exact Nat.find_min ex hk ⟨z, n⟩, Nat.find_spec ex⟩

/-- Parts (a) and (b) of the statement on orders. -/
theorem partsAB (h : HasOrder F 0 m) (m1 : 1 ≤ m) :
    (∀ e, chart F m e (base e) = 0 ↔ form F 0 m (dir e) = 0) ∧
    (∀ e, ∃ k, HasOrder (chart F m e) (base e) k ∧ (k : ℕ∞) ≤ mult F m e) ∧
    (∀ (S : Finset Pt) (κ : Pt → ℕ), (∀ e ∈ S, HasOrder (chart F m e) (base e) (κ e)) →
      ∑ e ∈ S, κ e ≤ m) ∧
    ∀ e, HasOrder (chart F m e) (base e) m →
      (∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧ (∀ u v, form F 0 m (u, v) = (α * u + β * v) ^ m) ∧
        α * (dir e).1 + β * (dir e).2 = 0) ∧
      ∀ e', e' ≠ e → chart F m e' (base e') ≠ 0 := by
  refine ⟨fun e => by rw [chart_base], fun e => ?_, fun S κ hκ =>
    sum_mult h S κ fun e he => order_le_mult (hκ e he), fun e he => ?_⟩
  · obtain ⟨k, hk⟩ := exists_order h e
    exact ⟨k, hk, order_le_mult hk⟩
  have le := order_le_mult he
  have nz : ∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧ (∀ u v, form F 0 m (u, v) = (α * u + β * v) ^ m) ∧
      ∀ e', α * (dir e').1 + β * (dir e').2 = 0 ↔ e' = e := by
    obtain ⟨Q, Q0, hQ, hc, k, hk, deg⟩ := lowest h
    cases e with
    | some c =>
      rw [hc] at le
      have le : m ≤ Q.rootMultiplicity c := by exact_mod_cast le
      -- `Q` is a constant times `(t - c) ^ m`
      obtain ⟨R, hR⟩ := (pow_dvd_pow (X - C c) le).trans (Q.pow_rootMultiplicity_dvd c)
      have R0 : R ≠ 0 := by rintro rfl; simp [Q0] at hR
      have dR : R.natDegree = 0 := by
        have := congrArg natDegree hR
        rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero c)) R0, natDegree_pow, natDegree_X_sub_C] at this
        omega
      rw [natDegree_eq_zero] at dR
      obtain ⟨b, rfl⟩ := dR
      have b0 : b ≠ 0 := by rintro rfl; simp at R0
      obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq b (show 0 < m by omega)
      have β0 : β ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hβ; exact b0 hβ.symm
      refine ⟨-β * c, β, Or.inr β0, fun u v => ?_, fun e' => ?_⟩
      · have top : ((X - C c) ^ m * C b : ℂ[X]).coeff m = b := by
          have : ((X - C c) ^ m : ℂ[X]).coeff m = 1 := by
            have := ((monic_X_sub_C c).pow m).coeff_natDegree
            rwa [natDegree_pow, natDegree_X_sub_C, mul_one] at this
          rw [coeff_mul_C, this, one_mul]
        rw [hQ, hR]
        by_cases u0 : u = 0
        · subst u0
          rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun j hj => by
            rw [zero_pow (by have := Finset.mem_range.mp hj; omega)]; ring), top, Nat.sub_self, ← hβ]
          ring
        · have ev : ((X - C c) ^ m * C b : ℂ[X]).eval (v / u) = (v / u - c) ^ m * b := by simp
          rw [eval_eq_sum_range' (n := m + 1) (by
            refine lt_of_le_of_lt natDegree_mul_le ?_
            rw [natDegree_pow, natDegree_X_sub_C, natDegree_C]; omega)] at ev
          have : ∑ j ∈ Finset.range (m + 1), ((X - C c) ^ m * C b : ℂ[X]).coeff j * u ^ (m - j) * v ^ j =
              u ^ m * ((v / u - c) ^ m * b) := by
            rw [← ev, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            have := Finset.mem_range.mp hj
            rw [show u ^ m = u ^ (m - j) * u ^ j by rw [← pow_add]; congr 1; omega, div_pow]
            field_simp
          rw [this, ← hβ, ← mul_pow, ← mul_pow]
          congr 1; field_simp; ring
      · cases e' with
        | some c' =>
          simp only [dir, mul_one, Option.some.injEq]
          rw [show -β * c + β * c' = β * (c' - c) by ring, mul_eq_zero, sub_eq_zero]
          simp [β0]
        | none => simp [dir, β0]
    | none =>
      rw [hk] at le
      have le : m ≤ k := by exact_mod_cast le
      have dQ : Q.natDegree = 0 := by omega
      rw [natDegree_eq_zero] at dQ
      obtain ⟨b, rfl⟩ := dQ
      have b0 : b ≠ 0 := by rintro rfl; simp at Q0
      obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq b (show 0 < m by omega)
      have α0 : α ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hα; exact b0 hα.symm
      refine ⟨α, 0, Or.inl α0, fun u v => ?_, fun e' => ?_⟩
      · rw [hQ, Finset.sum_eq_single 0 (fun j _ j0 => by rw [coeff_C, ite_eq_right j0]; ring)
          (fun n => absurd (Finset.mem_range.mpr (by omega)) n), coeff_C_zero, ← hα]
        rw [zero_mul, add_zero, mul_pow]; simp
      · cases e' <;> simp [dir, α0]
  obtain ⟨α, β, n, f, z⟩ := nz
  refine ⟨⟨α, β, n, f, (z e).mpr rfl⟩, fun e' ne => ?_⟩
  rw [chart_base, show dir e' = ((dir e').1, (dir e').2) from rfl, f]
  exact pow_ne_zero _ fun w => ne ((z e').mp w)

/-- The equation of the strict transform near the point `e`, with this point as the origin. -/
def next (F : ℂ × ℂ → ℂ) (m : ℕ) (e : Pt) (w : ℂ × ℂ) : ℂ := chart F m e (base e + w)

/-- For `a < b` the curve `y ^ a = x ^ b` has only the direction `(1 : 0)`. -/
lemma two_points {u : ℂ} (hu : u ≠ 0) {a b : ℕ} (a0 : 0 < a) (h : a < b) (e : Pt) :
    chart (two u a b) a e (base e) = 0 ↔ e = some 0 := by
  rw [chart_base, two_form]
  cases e <;> simp [dir, hu, h.ne, a0.ne']

lemma two_swap (u : ℂ) (a b : ℕ) : two u a b ∘ Prod.swap = two (-u) b a := by
  funext z; simp only [two, Function.comp_apply, Prod.fst_swap, Prod.snd_swap]; ring

/-- For `b < a` it has only the direction `(0 : 1)`. -/
lemma two_points' {u : ℂ} (hu : u ≠ 0) {a b : ℕ} (b0 : 0 < b) (h : b < a) (e : Pt) :
    chart (two u a b) b e (base e) = 0 ↔ e = none := by
  rw [chart_base, two_form]
  cases e <;> simp [dir, hu, h.ne, b0.ne']
end
end Arche.Lessons.GeoBlowUps.Points
