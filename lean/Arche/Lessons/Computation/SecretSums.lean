import Arche.Lessons.Computation.Secret

/-!
# Calculating with shared secrets

Certifies `x.nt.computation.secret-sums.solution`. The scheme is the one of
`Arche.Lessons.Computation.Secret`.
-/

open Polynomial Finset Arche.Lessons.Computation.Secret
open scoped Classical

namespace Arche.Lessons.Computation.SecretSums

variable {F : Type*} [Field F] {M k : ℕ}

/-- Step 1: the sum of the two polynomials has the constant term `s + s'` and the coefficients
`c i + c' i`. -/
lemma poly_add (s s' : F) (c c' : Fin (k - 1) → F) :
    poly s c + poly s' c' = poly (s + s') (c + c') := by
  simp only [poly, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  ring

/-- Step 1: the sums `b_i + b_i'` are the shares of `s + s'` for the coefficients `c + c'`. -/
lemma share_add (a : Fin M → F) (s s' : F) (c c' : Fin (k - 1) → F) (i : Fin M) :
    share a s c i + share a s' c' i = share a (s + s') (c + c') i := by
  simp only [share]
  rw [← eval_add, poly_add]

section uniform
variable [Fintype F]

/-- Step 1: for a fixed second list the list of the sums takes each value exactly once, because
`c ↦ c + c'` is a bijection. -/
lemma fixed_second (n : ℕ) (c' e : Fin n → F) : #{c : Fin n → F | c + c' = e} = 1 := by
  rw [Finset.card_eq_one]
  obtain ⟨c, hc, huniq⟩ := (Equiv.addRight c').bijective.existsUnique e
  refine ⟨c, Finset.ext fun x => ?_⟩
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  exact ⟨fun h => huniq x h, fun h => h ▸ hc⟩

/-- Step 1: among the pairs of lists each sum occurs `q ^ n` times. -/
lemma pairs (n : ℕ) (e : Fin n → F) :
    #{x : (Fin n → F) × (Fin n → F) | x.1 + x.2 = e} = Fintype.card F ^ n := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) (by simp)]
  have h (c' : Fin n → F) :
      #{x ∈ ({x | x.1 + x.2 = e} : Finset ((Fin n → F) × (Fin n → F))) | x.2 = c'} = 1 := by
    rw [← fixed_second n c' e]
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · rintro ⟨c, d⟩ hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      exact hx.2 ▸ hx.1
    · rintro ⟨c, d⟩ hx ⟨c₂, d₂⟩ hy h
      exact Prod.ext h ((Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm)
    · intro c hc
      exact ⟨(c, c'), by simpa using hc, rfl⟩
  rw [Finset.sum_congr rfl fun c' _ => h c']
  simp

/-- Step 1: if the pair of lists is uniform, then the list of the sums is uniform. -/
lemma sums_uniform (n : ℕ) (e : Fin n → F) :
    (#{x : (Fin n → F) × (Fin n → F) | x.1 + x.2 = e} : ℚ) /
      Fintype.card ((Fin n → F) × (Fin n → F)) = 1 / (Fintype.card F : ℚ) ^ n := by
  have hq : (Fintype.card F : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [pairs]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
  field_simp

/-- Step 1: each single sum `c i + c' i` is uniform on `F`. -/
lemma single_uniform (n : ℕ) (i : Fin n) (y : F) :
    (#{x : (Fin n → F) × (Fin n → F) | x.1 i + x.2 i = y} : ℚ) /
      Fintype.card ((Fin n → F) × (Fin n → F)) = 1 / (Fintype.card F : ℚ) := by
  let f : (Fin n → F) × (Fin n → F) →+ F :=
    { toFun := fun x => x.1 i + x.2 i
      map_zero' := by simp
      map_add' := fun x y => by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring }
  have h := equal_fibres f (fun y => ⟨(fun _ => y, 0), by simp [f]⟩) y
  have hq : (Fintype.card F : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hG : (Fintype.card ((Fin n → F) × (Fin n → F)) : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [div_eq_div_iff hG hq, one_mul, mul_comm]
  exact_mod_cast h

end uniform

/-- Step 2: `g * g'` is zero or has degree at most `2 k - 2`. -/
lemma degree_product (hk : 1 ≤ k) (s s' : F) (c c' : Fin (k - 1) → F) :
    (poly s c * poly s' c').degree < (2 * k - 1 : ℕ) := by
  have h (s : F) (c : Fin (k - 1) → F) : (poly s c).natDegree ≤ k - 1 := by
    rw [natDegree_le_iff_degree_le]
    refine Order.le_of_lt_succ ((degree_poly hk s c).trans_le ?_)
    exact WithBot.coe_le_coe.2 (show k ≤ k - 1 + 1 by omega)
  have h2 := natDegree_mul_le_of_le (h s c) (h s' c')
  refine (degree_le_of_natDegree_le h2).trans_lt ?_
  exact WithBot.coe_lt_coe.2 (show k - 1 + (k - 1) < 2 * k - 1 by omega)

/-- Step 2: the secret `s * s'` from `2 k - 1` products. -/
lemma product (hk : 1 ≤ k) {a : Fin M → F} (ha : Function.Injective a) (s s' : F)
    (c c' : Fin (k - 1) → F) (I : Finset (Fin M)) (hI : I.card = 2 * k - 1) :
    s * s' = combine a I fun i => share a s c i * share a s' c' i := by
  have h := value_at_zero ha I (poly s c * poly s' c') (hI ▸ degree_product hk s s' c c')
  simp only [eval_mul, eval_poly_zero] at h
  exact h

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- Step 3: over `ℤ/5` with `k = 2`, `a₁ = 1`, `a₂ = 2` and `g = g' = X` the products are `1` and
`4`, and the formula for two participants gives `3` and not `0`. -/
lemma two_too_few :
    poly (k := 2) (0 : ZMod 5) (fun _ => 1) = X ∧
    (fun i => share (k := 2) (![1, 2] : Fin 2 → ZMod 5) 0 (fun _ => 1) i *
      share (k := 2) (![1, 2] : Fin 2 → ZMod 5) 0 (fun _ => 1) i) = ![1, 4] ∧
    combine (![1, 2] : Fin 2 → ZMod 5) univ ![1, 4] = 3 := by
  refine ⟨by simp [poly], ?_, ?_⟩
  · funext i
    fin_cases i
    · simp [share, eval_poly]
    · simp [share, eval_poly]
      decide
  · have h0 : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have h1 : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [combine, Fin.sum_univ_two, h0, h1, prod_singleton, prod_singleton]
    change (1 : ZMod 5) * (2 / (2 - 1)) + 4 * (1 / (1 - 2)) = 3
    rw [show (2 : ZMod 5) - 1 = 1 by decide, show (1 : ZMod 5) - 2 = -1 by decide, div_one,
      div_neg, div_one]
    decide

/-- `x.nt.computation.secret-sums.solution`. (a) The sums are shares of `s + s'` for the list of
coefficients `c + c'`. For a uniform pair of lists this list is uniform on `F ^ (k - 1)`, each of
its entries is uniform on `F`, and the entries are independent. (b) Any `2 k - 1` participants get
`s * s'` from the products. (c) For `k = 2` two participants can get a wrong value. -/
theorem secretSums :
    (∀ {F : Type*} [Field F] [Fintype F] {M k : ℕ} (_ : 1 ≤ k) (a : Fin M → F)
      (_ : Function.Injective a) (_ : ∀ i, a i ≠ 0),
      ((∀ (s s' : F) (c c' : Fin (k - 1) → F) (i : Fin M),
          share a s c i + share a s' c' i = share a (s + s') (c + c') i) ∧
        (∀ e : Fin (k - 1) → F,
          (#{x : (Fin (k - 1) → F) × (Fin (k - 1) → F) | x.1 + x.2 = e} : ℚ) /
            Fintype.card ((Fin (k - 1) → F) × (Fin (k - 1) → F)) =
              1 / (Fintype.card F : ℚ) ^ (k - 1)) ∧
        (∀ (i : Fin (k - 1)) (y : F),
          (#{x : (Fin (k - 1) → F) × (Fin (k - 1) → F) | x.1 i + x.2 i = y} : ℚ) /
            Fintype.card ((Fin (k - 1) → F) × (Fin (k - 1) → F)) = 1 / (Fintype.card F : ℚ)) ∧
        (∀ e : Fin (k - 1) → F,
          (#{x : (Fin (k - 1) → F) × (Fin (k - 1) → F) | x.1 + x.2 = e} : ℚ) /
            Fintype.card ((Fin (k - 1) → F) × (Fin (k - 1) → F)) =
          ∏ i, (#{x : (Fin (k - 1) → F) × (Fin (k - 1) → F) | x.1 i + x.2 i = e i} : ℚ) /
            Fintype.card ((Fin (k - 1) → F) × (Fin (k - 1) → F)))) ∧
      (∀ (s s' : F) (c c' : Fin (k - 1) → F) (I : Finset (Fin M)), I.card = 2 * k - 1 →
        s * s' = ∑ i ∈ I, share a s c i * share a s' c' i *
          ∏ j ∈ I.erase i, a j / (a j - a i))) ∧
    (∃ (a : Fin 2 → ZMod 5) (s s' : ZMod 5) (c c' : Fin (2 - 1) → ZMod 5),
      Function.Injective a ∧ (∀ i, a i ≠ 0) ∧
      ∑ i, share a s c i * share a s' c' i * ∏ j ∈ univ.erase i, a j / (a j - a i) ≠ s * s') := by
  refine ⟨fun hk a ha _ => ⟨⟨share_add a, sums_uniform _, single_uniform _, fun e => ?_⟩,
    fun s s' c c' I hI => product hk ha s s' c c' I hI⟩, ?_⟩
  · rw [sums_uniform, Finset.prod_congr rfl fun i _ => single_uniform _ i (e i)]
    simp
  · refine ⟨![1, 2], 0, 0, fun _ => 1, fun _ => 1, by decide, by decide, ?_⟩
    obtain ⟨_, hv, hc⟩ := two_too_few
    rw [← hv] at hc
    intro h
    have h3 : (3 : ZMod 5) = 0 * 0 := hc.symm.trans h
    exact absurd h3 (by decide)

end Arche.Lessons.Computation.SecretSums
