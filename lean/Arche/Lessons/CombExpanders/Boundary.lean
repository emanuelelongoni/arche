import Arche.Lessons.CombExpanders.Shared
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A gap forbids bottlenecks (comb.expanders.boundary) and gives short ways
(x.comb.expanders.diameter). -/

open Finset
namespace Arche.Lessons.CombExpanders.Boundary
set_option linter.unusedSectionVars false
universe u v
variable {V : Type u} {I : Type v}

/-- The vertex that one reaches from `v` along the edges with the numbers `l 0, l 1, …`. A walk with
`k` steps from `v` is given by the `k` numbers of its edges. -/
def endOf (G : LGraph V I) (v : V) : (k : ℕ) → (Fin k → I) → V
  | 0, _ => v
  | k + 1, l => endOf G (G.rho (v, l 0)).1 k (Fin.tail l)

variable [Fintype V] [DecidableEq V] [Fintype I] (G : LGraph V I)

/-- The function that is `1` on `S` and `0` elsewhere. -/
def ind (S : Finset V) (v : V) : ℝ := if v ∈ S then 1 else 0

/-- The pairs `(v, i)` with `v ∈ S` whose edge leads to a vertex outside of `S`. -/
def leaving [DecidableEq I] (S : Finset V) : Finset (V × I) :=
  univ.filter fun p => p.1 ∈ S ∧ (G.rho p).1 ∉ S

omit [DecidableEq V] in
lemma dot_const (g : V → ℝ) (c : ℝ) : dot g (fun _ => c) = c * ∑ v, g v := by
  rw [dot, mul_sum]; exact sum_congr rfl fun _ _ => mul_comm _ _

lemma dot_ind (S : Finset V) : dot (ind S) (ind S) = #S := by simp [dot, ind]

/-- The number of the pairs is `D⟨1_S, 1_S⟩ - D⟨M 1_S, 1_S⟩`. -/
lemma count [DecidableEq I] [Nonempty I] (S : Finset V) : (#(leaving G S) : ℝ) =
    Fintype.card I * dot (ind S) (ind S) - Fintype.card I * dot (G.M (ind S)) (ind S) := by
  have h1 : (Fintype.card I : ℝ) * dot (ind S) (ind S) = ∑ p : V × I, ind S p.1 * ind S p.1 := by
    rw [Fintype.sum_prod_type]; simp [dot, mul_sum]
  have h2 : (Fintype.card I : ℝ) * dot (G.M (ind S)) (ind S) =
      ∑ p : V × I, ind S (G.rho p).1 * ind S p.1 := by
    have : (Fintype.card I : ℝ) ≠ 0 := by simp
    rw [Fintype.sum_prod_type]
    simp only [dot, mul_sum, LGraph.M, LinearMap.coe_mk, AddHom.coe_mk, ← sum_mul]
    refine sum_congr rfl fun v _ => ?_
    rw [← mul_sum]; field_simp
  rw [h1, h2, ← sum_sub_distrib, leaving, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun p _ => ?_
  by_cases a : p.1 ∈ S <;> by_cases b : (G.rho p).1 ∈ S <;> simp [ind, a, b]

/-- Step 1: the function `f = 1_S - c` with `c = |S| / N` has the sum `0`. -/
lemma step1 [DecidableEq I] [Nonempty I] (S : Finset V) (h0 : 0 < #S)
    (h2 : 2 * #S ≤ Fintype.card V) :
    (1 - G.lam) / 2 * Fintype.card I * #S ≤ #(leaving G S) := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hD : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hS : (0 : ℝ) < #S := by exact_mod_cast h0
  set c : ℝ := #S / Fintype.card V with hc
  have c2 : 1 / 2 ≤ 1 - c := by
    have : (2 : ℝ) * #S ≤ Fintype.card V := by exact_mod_cast h2
    have : c ≤ 1 / 2 := by rw [hc, div_le_iff₀ hN]; linarith
    linarith
  let f : V → ℝ := ind S - fun _ => c
  have sum1 : ∑ v, ind S v = #S := by simp [ind]
  have hf : ∑ v, f v = 0 := by
    simp only [f, Pi.sub_apply, sum_sub_distrib, sum1, sum_const, card_univ, nsmul_eq_mul, hc]
    field_simp; ring
  have ff : dot f f = #S * (1 - c) := by
    calc dot f f = dot f (ind S) - dot f (fun _ => c) := dot_sub_right ..
      _ = dot (ind S) (ind S) - dot (ind S) (fun _ => c) := by
          rw [dot_const, hf, dot_sub_left, dot_comm (fun _ => c)]; ring
      _ = _ := by rw [dot_ind, dot_const, sum1]; ring
  have Mf : G.M f = G.M (ind S) - fun _ => c := by rw [map_sub, M_const]
  -- `D⟨1_S, 1_S⟩ - D⟨M 1_S, 1_S⟩ = D⟨f - M f, f⟩`, because constants disappear.
  have key : dot (ind S) (ind S) - dot (G.M (ind S)) (ind S) = dot (f - G.M f) f := by
    have e : f - G.M f = ind S - G.M (ind S) := by rw [Mf]; ext v; simp [f]
    have z : dot (f - G.M f) (fun _ => c) = 0 := by
      rw [dot_const]; simp [sum_sub_distrib, M_sum, hf]
    have : dot (f - G.M f) f = dot (f - G.M f) (ind S) - dot (f - G.M f) fun _ => c :=
      dot_sub_right ..
    rw [this, z, e, dot_sub_left, sub_zero]
  rw [count, ← mul_sub, key, dot_sub_left]
  have b := (abs_le.1 (abs_dot_M_le G hf)).2
  have step : (1 - G.lam) * dot f f ≤ dot f f - dot (G.M f) f := by linarith
  have l : 0 ≤ 1 - G.lam := by
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    linarith [(graph G).2.2.2.2.2]
  calc _ = Fintype.card I * ((1 - G.lam) * (#S * (1 / 2))) := by ring
    _ ≤ Fintype.card I * ((1 - G.lam) * (#S * (1 - c))) := by gcongr
    _ ≤ _ := by rw [← ff]; gcongr

/-- `D ^ k (M ^ k g) w` is the sum of `g` over the ends of the walks with `k` steps from `w`. -/
lemma walks [Nonempty I] (g : V → ℝ) (k : ℕ) (w : V) :
    (Fintype.card I : ℝ) ^ k * (G.M ^ k) g w = ∑ l : Fin k → I, g (endOf G w k l) := by
  have hD : (Fintype.card I : ℝ) ≠ 0 := by simp
  induction k generalizing w with
  | zero => simp [endOf]
  | succ k ih =>
    rw [← (Fin.consEquiv fun _ => I).sum_comp, Fintype.sum_prod_type, pow_succ' G.M]
    simp only [endOf, Fin.consEquiv_apply, Fin.cons_zero, Fin.tail_cons, ← ih]
    simp only [mul_apply_eq_comp, ← mul_sum]
    rw [LGraph.M, LinearMap.coe_mk, AddHom.coe_mk, pow_succ]
    field_simp

/-- Hence `D ^ k ⟨M ^ k δ_v, δ_w⟩` is the number of the walks with `k` steps from `w` to `v`. -/
lemma walk_count [Nonempty I] (k : ℕ) (v w : V) :
    (Fintype.card I : ℝ) ^ k * dot ((G.M ^ k) (ind {v})) (ind {w}) =
      #{l : Fin k → I | endOf G w k l = v} := by
  have : dot ((G.M ^ k) (ind {v})) (ind {w}) = (G.M ^ k) (ind {v}) w := by simp [dot, ind]
  rw [this, walks]
  simp [ind]

/-- `|M ^ k f| ≤ λ ^ k |f|` for `f` with the sum `0`. -/
lemma power [Nonempty I] {f : V → ℝ} (hf : ∑ v, f v = 0) (k : ℕ) :
    ∑ v, (G.M ^ k) f v = 0 ∧ nrm ((G.M ^ k) f) ≤ G.lam ^ k * nrm f := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    refine ⟨by rw [M_sum, ih.1], (nrm_M_le_lam G ih.1).trans ?_⟩
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left ih.2 (lam_nonneg G)

/-- Step 2: with `δ_v = 1/N + f_v` the number `⟨M ^ k δ_v, δ_w⟩` is at least `1/N - λ ^ k`. -/
lemma step2 [Nonempty I] (k : ℕ) (hk : G.lam ^ k < 1 / Fintype.card V) (w v : V) :
    ∃ l, endOf G w k l = v := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.2 ⟨v⟩
  set c : ℝ := 1 / Fintype.card V with hc
  let F (v : V) : V → ℝ := ind {v} - fun _ => c
  have sum1 (v : V) : ∑ x, ind {v} x = 1 := by simp [ind]
  have hF (v) : ∑ x, F v x = 0 := by
    simp only [F, Pi.sub_apply, sum_sub_distrib, sum1, sum_const, card_univ, nsmul_eq_mul, hc]
    field_simp; ring
  have split (v) : ind {v} = (fun _ => c) + F v := by ext; simp [F]
  have n1 (v) : nrm (F v) ≤ 1 := by
    refine Real.sqrt_le_one.2 ?_
    have : dot (F v) (F v) = dot (F v) (ind {v}) - dot (F v) (fun _ => c) := dot_sub_right ..
    rw [this, dot_const, hF, dot_sub_left, dot_ind, dot_comm, dot_const, sum1]
    simp only [card_singleton, Nat.cast_one]
    have : 0 < c := by positivity
    linarith
  have Mc (n : ℕ) : (G.M ^ n) (fun _ => c) = fun _ => c := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, M_const]
  have val : dot ((G.M ^ k) (ind {v})) (ind {w}) = c + dot ((G.M ^ k) (F v)) (F w) := by
    rw [split v, map_add, Mc, dot_add_left, dot_comm (fun _ => c), dot_const, sum1, split w,
      dot_add_right, dot_const, (power G (hF v) k).1]
    ring
  have small : |dot ((G.M ^ k) (F v)) (F w)| ≤ G.lam ^ k := by
    refine (abs_dot_le _ _).trans ?_
    have p := pow_nonneg (lam_nonneg G) k
    calc _ ≤ (G.lam ^ k * nrm (F v)) * nrm (F w) :=
          mul_le_mul_of_nonneg_right (power G (hF v) k).2 (nrm_nonneg _)
      _ ≤ (G.lam ^ k * 1) * 1 := by
          gcongr
          exacts [nrm_nonneg _, n1 v, n1 w]
      _ = _ := by ring
  have pos : 0 < dot ((G.M ^ k) (ind {v})) (ind {w}) := by
    rw [val]; linarith [(abs_le.1 small).1]
  have := mul_pos (pow_pos (by exact_mod_cast Fintype.card_pos : (0 : ℝ) < Fintype.card I) k) pos
  rw [walk_count, Nat.cast_pos, card_pos] at this
  obtain ⟨l, hl⟩ := this
  exact ⟨l, by simpa using hl⟩

/-- comb.expanders.boundary.proof -/
theorem boundary [DecidableEq I] [Nonempty I] [Nontrivial V] :
    (∀ S : Finset V, 0 < #S → (#S : ℝ) ≤ Fintype.card V / 2 →
      (1 - G.lam) / 2 * Fintype.card I * #S ≤
        #{p : V × I | p.1 ∈ S ∧ (G.rho p).1 ∉ S}) ∧
    ∀ k, 1 ≤ k → G.lam ^ k < 1 / Fintype.card V → ∀ w v : V, ∃ l, endOf G w k l = v :=
  ⟨fun S h0 h2 => step1 G S h0 (by
    have : (2 * #S : ℝ) ≤ Fintype.card V := by linarith
    exact_mod_cast this), fun k _ hk => step2 G k hk⟩

/-! ### Short ways -/

/-- Step 1 of the problem: `k = ⌊log N / log (5/2)⌋ + 1` steps are enough. -/
lemma short [Nonempty I] [Nontrivial V] (hl : G.lam ≤ 2 / 5) (w v : V) :
    ∃ l, endOf G w (⌊Real.log (Fintype.card V) / Real.log (5 / 2)⌋₊ + 1) l = v := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hlog : 0 < Real.log (5 / 2) := Real.log_pos (by norm_num)
  classical
  refine (boundary G).2 _ (by omega) ?_ w v
  set k := ⌊Real.log (Fintype.card V) / Real.log (5 / 2)⌋₊ + 1
  have hk : Real.log (Fintype.card V) / Real.log (5 / 2) < k := by
    simpa [k] using Nat.lt_floor_add_one (Real.log (Fintype.card V) / Real.log (5 / 2))
  have big : (Fintype.card V : ℝ) < (5 / 2) ^ k := by
    rw [← Real.log_lt_log_iff hN (by positivity), Real.log_pow]
    exact (div_lt_iff₀ hlog).1 hk
  calc G.lam ^ k ≤ (2 / 5) ^ k := pow_le_pow_left₀ (lam_nonneg G) hl k
    _ = 1 / (5 / 2) ^ k := by rw [← one_div_pow]; norm_num
    _ < _ := one_div_lt_one_div_of_lt hN big

/-- Step 2 of the problem: fewer than `D ^ (m+1)` vertices are reached with at most `m` steps. -/
lemma reached (hD : 2 ≤ Fintype.card I) (v : V) (m : ℕ)
    (all : ∀ w, ∃ j ≤ m, ∃ l, endOf G v j l = w) : Fintype.card V < Fintype.card I ^ (m + 1) := by
  classical
  have sur : Function.Surjective fun p : (j : Fin (m + 1)) × (Fin j → I) => endOf G v p.1 p.2 := by
    intro w
    obtain ⟨j, hj, l, h⟩ := all w
    exact ⟨⟨⟨j, by omega⟩, l⟩, h⟩
  have := Fintype.card_le_of_surjective _ sur
  simp only [Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin] at this
  rw [Fin.sum_univ_eq_sum_range fun j => Fintype.card I ^ j] at this
  exact this.trans_lt (Nat.geomSum_lt hD fun j hj => by simpa using hj)

/-- x.comb.expanders.diameter.solution -/
theorem diameter [Nontrivial V] :
    (G.lam ≤ 2 / 5 → Nonempty I → ∀ w v : V, ∃ k : ℕ,
      (k : ℝ) ≤ 1 + Real.log (Fintype.card V) / Real.log (5 / 2) ∧ ∃ l, endOf G w k l = v) ∧
    (2 ≤ Fintype.card I → ∃ v w : V, ∀ k : ℕ,
      (k : ℝ) < Real.log (Fintype.card V) / Real.log (Fintype.card I) - 1 →
        ¬ ∃ l, endOf G v k l = w) := by
  constructor
  · intro hl _ w v
    refine ⟨_, ?_, short G hl w v⟩
    have : 0 ≤ Real.log (Fintype.card V) / Real.log (5 / 2) :=
      div_nonneg (Real.log_natCast_nonneg _) (Real.log_nonneg (by norm_num))
    push_cast
    linarith [Nat.floor_le this]
  · intro hD
    obtain ⟨v⟩ := (inferInstance : Nonempty V)
    have hlog : 0 < Real.log (Fintype.card I) := Real.log_pos (by exact_mod_cast hD)
    have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    set L := Real.log (Fintype.card V) / Real.log (Fintype.card I)
    by_cases h : 0 ≤ L - 1
    · -- `m = ⌊L - 1⌋` is the largest number of steps in question.
      let m := ⌊L - 1⌋₊
      have : ¬ ∀ w, ∃ j ≤ m, ∃ l, endOf G v j l = w := by
        intro all
        have lt := reached G hD v m all
        have : (Fintype.card V : ℝ) < Fintype.card I ^ (m + 1) := by exact_mod_cast lt
        rw [← Real.log_lt_log_iff hN (by positivity), Real.log_pow, ← div_lt_iff₀ hlog] at this
        push_cast at this
        linarith [Nat.floor_le h]
      push Not at this
      obtain ⟨w, hw⟩ := this
      exact ⟨v, w, fun k hk ⟨l, hl⟩ => hw k (Nat.le_floor hk.le) l hl⟩
    · exact ⟨v, v, fun k hk => absurd (k.cast_nonneg.trans hk.le) h⟩

end Arche.Lessons.CombExpanders.Boundary
