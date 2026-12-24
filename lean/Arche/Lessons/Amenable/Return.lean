import Arche.Lessons.Amenable.Kesten
import Arche.Lessons.Geometric.FreeNotAmenable
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Arche.Lessons.Amenable.Return

open KestenNorm Filter Topology
open Geometric.FreeNotAmenable (Amen)

noncomputable section

/-- The free group with the basis `x = of true`, `y = of false`. -/
abbrev W := FreeGroup Bool

/-- The four letters `x, x⁻¹, y, y⁻¹`; the second entry tells whether the exponent is 1. -/
def letter (p : Bool × Bool) : W := Geometric.FreeNotAmenable.letter p.1 p.2

/-- The generating set. -/
def S : Finset W := {.of true, (.of true)⁻¹, .of false, (.of false)⁻¹}

lemma letter_inj : Function.Injective letter := by
  intro p q h
  have := congrArg FreeGroup.toWord h
  simpa [letter, Geometric.FreeNotAmenable.letter, FreeGroup.reduce] using this

lemma S_eq : S = Finset.univ.image letter := by decide

lemma S_card : S.card = 4 := by decide

lemma S_inv : ∀ s ∈ S, s⁻¹ ∈ S := by decide

lemma sum_S {A : Type*} [AddCommMonoid A] (φ : W → A) :
    ∑ s ∈ S, φ s = ∑ p, φ (letter p) := by
  rw [S_eq, Finset.sum_image fun _ _ _ _ h => letter_inj h]

lemma S_gen : Subgroup.closure (S : Set W) = ⊤ := by
  apply top_unique
  rw [← FreeGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨b, rfl⟩
  apply Subgroup.subset_closure
  cases b <;> simp [S]

/-- The length of the reduced word. -/
def len (x : W) : ℕ := x.toWord.length

lemma len_one : len 1 = 0 := by simp [len]

lemma len_letter (p : Bool × Bool) (x : W) : len (letter p * x) =
    if x.toWord.head? = some (p.1, !p.2) then len x - 1 else len x + 1 := by
  unfold len letter Geometric.FreeNotAmenable.letter
  rw [FreeGroup.toWord_mk_mul_eq]
  split <;> simp

/-- For `x ≠ 1` one of the four products has the length `|x| - 1`, and three have `|x| + 1`. -/
lemma neighbours {x : W} (hx : x ≠ 1) : 1 ≤ len x ∧ ∃ q, len (letter q * x) = len x - 1 ∧
    ∀ p, p ≠ q → len (letter p * x) = len x + 1 := by
  have h0 : x.toWord ≠ [] := by simpa using hx
  obtain ⟨⟨a, b⟩, w, hw⟩ := List.exists_cons_of_ne_nil h0
  refine ⟨by simp [len, hw], (a, !b), by simp [len_letter, hw], ?_⟩
  rintro ⟨c, d⟩ hp
  rw [len_letter, ite_eq_right]
  rw [hw]
  simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq]
  rintro ⟨rfl, rfl⟩
  simp at hp

lemma neighbours_one (p) : len (letter p * 1) = 1 := by
  rw [len_letter, len_one]; simp

/-! Step 1: the upper bound. -/

/-- The average on all functions. -/
def avg (φ : W → ℝ) (g : W) : ℝ := 1 / 4 * ∑ p, φ (letter p * g)

/-- The average has no negative coefficients. -/
lemma avg_mono {φ ψ : W → ℝ} (h : ∀ g, φ g ≤ ψ g) (g : W) : avg φ g ≤ avg ψ g := by
  unfold avg; gcongr; exact h _

/-- The function that decreases with the distance. -/
def f (g : W) : ℝ := (1 / √3) ^ len g

lemma avg_f (g : W) : avg f g ≤ √3 / 2 * f g := by
  have h3 : 0 < √3 := by positivity
  have hs : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  by_cases hg : g = 1
  · subst hg
    simp only [avg, f, neighbours_one, len_one]
    have : 1 / √3 ≤ √3 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    simpa using this
  · obtain ⟨hl, q, hq, hp⟩ := neighbours hg
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hl
    apply le_of_eq
    have e : ∑ p, f (letter p * g) = (1/√3) ^ k + 3 * (1/√3) ^ (k + 2) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q), Finset.sum_congr rfl fun p h => by
        rw [f, hp p (Finset.ne_of_mem_erase h)]]
      rw [f, hq, hk]
      simp [Finset.card_erase_of_mem, add_comm, add_left_comm]
    rw [avg, e, f, hk, pow_add, pow_add]
    field_simp
    nlinarith

lemma walk_eq (n : ℕ) (g : W) : walk S (n + 1) g = avg (walk S n) g := by
  rw [walk_succ, S_card, ← sum_inv S_inv]
  simp only [inv_inv]
  rw [sum_S fun s => walk S n (s * g)]; simp [avg]

/-- Step 1. -/
lemma upper (n : ℕ) : ret S n ≤ (√3 / 2) ^ n := by
  have h : ∀ g, walk S n g ≤ (√3 / 2) ^ n * f g := by
    induction n with
    | zero =>
      intro g
      rw [walk_zero]
      split
      · next h => subst h; simp [f, len_one]
      · simp [f]
    | succ n ih =>
      intro g
      rw [walk_eq]
      refine (avg_mono ih g).trans ?_
      have : avg (fun g => (√3 / 2) ^ n * f g) g = (√3 / 2) ^ n * avg f g := by
        simp only [avg, ← Finset.mul_sum]; ring
      rw [this, pow_succ, mul_assoc]
      gcongr
      exact avg_f g
  have := h 1
  rwa [f, len_one, pow_zero, mul_one] at this

/-! Step 2: the lower bound. A walk follows a pattern of steps away from 1 and steps back. -/

instance : Fintype DyckStep := ⟨{.U, .D}, fun s => by cases s <;> simp⟩

/-- The number of the walks from `g` to 1 that follow the pattern. -/
def follow : List DyckStep → W → ℕ
  | [], g => if g = 1 then 1 else 0
  | .U :: l, g => ∑ p, if len (letter p * g) = len g + 1 then follow l (letter p * g) else 0
  | .D :: l, g => ∑ p, if len (letter p * g) = len g + 1 then 0 else follow l (letter p * g)

/-- Every walk has a pattern. -/
lemma all_patterns (n : ℕ) (g : W) :
    4 ^ n * walk S n g = ∑ v : Fin n → DyckStep, (follow (List.ofFn v) g : ℝ) := by
  induction n generalizing g with
  | zero => rw [walk_zero]; simp [follow]
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ => DyckStep).sum_comp, Fintype.sum_prod_type]
    have two (φ : DyckStep → ℝ) : ∑ s, φ s = φ .U + φ .D := by
      rw [show (Finset.univ : Finset DyckStep) = {.U, .D} from rfl]; simp
    rw [two]
    simp only [Fin.consEquiv_apply, List.ofFn_cons, follow]
    push_cast
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin n → DyckStep)),
      ← Finset.sum_add_distrib, walk_eq, avg]
    calc _ = ∑ p, 4 ^ n * walk S n (letter p * g) := by rw [← Finset.mul_sum]; ring
      _ = _ := Finset.sum_congr rfl fun p _ => by rw [ih]; split <;> simp

/-- For a balanced pattern there are at least three choices for each step away and one for each
step back. -/
lemma follow_large (l : List DyckStep) (g : W) (h : l.count .D = len g + l.count .U)
    (hp : ∀ i, (l.take i).count .D ≤ len g + (l.take i).count .U) :
    3 ^ l.count .U ≤ follow l g := by
  induction l generalizing g with
  | nil =>
    have : g = 1 := by
      have : len g = 0 := by simpa using h.symm
      simpa [len] using this
    simp [follow, this]
  | cons s l ih =>
    have hp' (i) := hp (i + 1)
    simp only [List.take_succ_cons] at hp'
    cases s
    · simp at h hp' ⊢
      have next (p) (e : len (letter p * g) = len g + 1) :
          3 ^ l.count .U ≤ follow l (letter p * g) :=
        ih _ (by omega) fun i => by have := hp' i; omega
      have choices : 3 ≤ (Finset.univ.filter fun p => len (letter p * g) = len g + 1).card := by
        by_cases hg : g = 1
        · subst hg
          simp only [neighbours_one, len_one]
          simp
        · obtain ⟨-, q, -, hq⟩ := neighbours hg
          calc 3 = (Finset.univ.erase q).card := by simp [Finset.card_erase_of_mem]
            _ ≤ _ := Finset.card_le_card fun p hp =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq p (Finset.ne_of_mem_erase hp)⟩
      rw [follow, ← Finset.sum_filter, pow_succ']
      refine (Nat.mul_le_mul_right _ choices).trans ?_
      rw [← smul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ fun p hp => next p (Finset.mem_filter.mp hp).2
    · simp at h hp' ⊢
      have hg : g ≠ 1 := by
        rintro rfl
        have := hp' 0
        simp [len_one] at this
      obtain ⟨hl, q, hq, -⟩ := neighbours hg
      refine (ih (letter q * g) (by omega) fun i => by have := hp' i; omega).trans ?_
      rw [follow]
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum
        (f := fun p => if len (letter p * g) = len g + 1 then 0 else follow l (letter p * g))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ q))
      rw [ite_eq_right (by omega)]

/-- Step 2: there are at least `3^n C_n` walks of length `2n` from 1 to 1. -/
lemma many (n : ℕ) : (3 ^ n * catalan n : ℝ) ≤ 4 ^ (2 * n) * ret S (2 * n) := by
  rw [ret, all_patterns]
  let P := {p : DyckWord // p.semilength = n}
  have hl (p : P) : p.1.toList.length = 2 * n := by
    rw [← p.1.two_mul_semilength_eq_length, p.2]
  let v : P → Fin (2 * n) → DyckStep := fun p i => p.1.toList.get (i.cast (hl p).symm)
  have hv (p : P) : List.ofFn (v p) = p.1.toList := by
    apply List.ext_get (by simp [hl])
    intro i h1 h2; simp [v]
  have inj : Function.Injective v := fun p q h =>
    Subtype.ext (DyckWord.ext (by rw [← hv, h, hv]))
  calc (3 ^ n * catalan n : ℝ) = ∑ _p : P, (3 : ℝ) ^ n := by
        rw [Finset.sum_const, Finset.card_univ, DyckWord.card_dyckWord_semilength_eq_catalan,
          nsmul_eq_mul, mul_comm]
    _ ≤ ∑ p : P, (follow (List.ofFn (v p)) 1 : ℝ) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have := follow_large p.1.toList 1 (by rw [len_one, p.1.count_U_eq_count_D, zero_add])
          (fun i => by rw [len_one, zero_add]; exact p.1.count_D_le_count_U i)
        rw [show p.1.toList.count .U = n from p.2] at this
        rw [hv]
        exact_mod_cast this
    _ = ∑ w ∈ Finset.univ.image v, (follow (List.ofFn w) 1 : ℝ) := by
        rw [Finset.sum_image fun _ _ _ _ h => inj h]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ => Nat.cast_nonneg _

lemma lower (n : ℕ) : (3 / 4 : ℝ) ^ n / ((n + 1) * (2 * n + 1)) ≤ ret S (2 * n) := by
  have c : (4 : ℝ) ^ n ≤ (2 * n + 1) * ((n + 1) * catalan n) := by
    have h1 := Nat.four_pow_le_two_mul_add_one_mul_centralBinom n
    rw [← succ_mul_catalan_eq_centralBinom] at h1
    exact_mod_cast h1
  have m := many n
  have e : (4 : ℝ) ^ (2 * n) = 4 ^ n * 4 ^ n := by rw [two_mul, pow_add]
  rw [e] at m
  rw [div_pow, div_div, div_le_iff₀ (by positivity)]
  have p4 : (0 : ℝ) < 4 ^ n := by positivity
  refine le_of_mul_le_mul_right ?_ p4
  calc (3 : ℝ) ^ n * 4 ^ n ≤ 3 ^ n * ((2 * n + 1) * ((n + 1) * catalan n)) := by gcongr
    _ = (3 ^ n * catalan n) * ((n + 1) * (2 * n + 1)) := by ring
    _ ≤ (4 ^ n * 4 ^ n * ret S (2 * n)) * ((n + 1) * (2 * n + 1)) := by gcongr
    _ = _ := by ring

/-- Step 2: the limit. -/
lemma limit : Tendsto (fun n : ℕ => ret S (2 * n) ^ (1 / (2 * n : ℝ))) atTop (𝓝 (√3 / 2)) := by
  have base := (tendsto_rpow_div_mul_add (-2) 1 (-1) (by norm_num)).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n : ℕ => (by omega : n ≤ 2 * n + 1))
      tendsto_id))
  have low := base.const_mul (√3 / 2)
  rw [mul_one] at low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have q : (√3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have r : (√3 / 2) = ((3 / 4 : ℝ) ^ n) ^ (1 / (2 * n : ℝ)) := by
      rw [← q, ← pow_mul]
      have := Real.pow_rpow_inv_natCast (show 0 ≤ √3 / 2 by positivity) (n := 2 * n) (by omega)
      simpa [one_div] using this.symm
    have d : ((2 * n + 1 : ℕ) : ℝ) ^ (-2 / (1 * ((2 * n + 1 : ℕ) : ℝ) + -1)) =
        (((2 * n + 1 : ℝ) ^ 2)⁻¹) ^ (1 / (2 * n : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg (by positivity), ← Real.rpow_mul (by positivity)]
      push_cast
      congr 1
      field_simp
      ring
    simp only [Function.comp]
    rw [d]
    nth_rw 1 [r]
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) (le_trans ?_ (lower n)) (by positivity)
    rw [← div_eq_mul_inv]
    gcongr
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact root_le (by positivity) (ret_nonneg _ _) hn (upper (2 * n))

/-- x.grp.amenable.return.solution. For the free group with the basis `x, y` and
`S = {x, x⁻¹, y, y⁻¹}`: the bound for the probability of return, its exponential rate, the norm of
the average, and by the criterion of Kesten the group is not amenable. -/
theorem return_probability :
    let S : Finset (FreeGroup Bool) := {.of true, (.of true)⁻¹, .of false, (.of false)⁻¹}
    (∀ n, ret S n ≤ (√3 / 2) ^ n) ∧ (∀ n, ret S (2 * n) ≤ (√3 / 2) ^ (2 * n)) ∧
    Tendsto (fun n : ℕ => ret S (2 * n) ^ (1 / (2 * n : ℝ))) atTop (𝓝 (√3 / 2)) ∧
    √3 / 2 < 1 ∧ ‖M S‖ = √3 / 2 ∧ ¬ Amen (FreeGroup Bool) := by
  intro S'
  have hne : S.Nonempty := ⟨_, Finset.mem_insert_self _ _⟩
  obtain ⟨-, ⟨-, lim, -⟩, crit⟩ := Kesten.kesten S hne S_inv S_gen
  have norm := tendsto_nhds_unique lim limit
  have small : √3 / 2 < 1 := by
    rw [div_lt_one (by norm_num), Real.sqrt_lt' (by norm_num)]; norm_num
  exact ⟨upper, fun n => upper _, limit, small, norm, fun am => by
    have := crit.mp am
    linarith⟩

end

end Arche.Lessons.Amenable.Return
