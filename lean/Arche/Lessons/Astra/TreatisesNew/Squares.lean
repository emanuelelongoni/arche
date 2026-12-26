import Mathlib

namespace Arche.Lessons.Astra.TreatisesNew.Squares

inductive Ends : ℕ → ℕ → ℕ → Prop
  | stop (a) : Ends a 0 a
  | cut {a b d} : 0 < b → Ends b (a % b) d → Ends a b d

theorem arithmetic (a b : ℕ) :
    Ends a b (a.gcd b) ∧ (∃ x y : ℤ, (a.gcd b : ℤ) = a*x + b*y) ∧
    (∀ p : ℕ, p.Prime → p ∣ a*b → p ∣ a ∨ p ∣ b) ∧
    (a ≠ 0 → ∃ l : List ℕ, l.prod = a ∧ (∀ p ∈ l, Nat.Prime p) ∧
      ∀ m : List ℕ, m.prod = a → (∀ p ∈ m, Nat.Prime p) → m.Perm l) := by
  refine ⟨?_, ⟨_, _, Nat.gcd_eq_gcd_ab a b⟩, fun _ hp => hp.dvd_mul.mp, fun ha =>
    ⟨_, Nat.prod_primeFactorsList ha, fun _ h => Nat.prime_of_mem_primeFactorsList h,
      fun _ h hp => Nat.primeFactorsList_unique h hp⟩⟩
  induction b, a using Nat.gcd.induction with
  | H0 a => simpa using Ends.stop a
  | H1 b a hb ih =>
    rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
    exact Ends.cut hb ih

open Real

theorem digits :
    (3 + 1 / (7 + 1 / (15 + 1 / (1 : ℝ)))) = 355/113 ∧
    ∃ x : ℝ, 292 < x ∧ x < 293 ∧
      π = 3 + 1 / (7 + 1 / (15 + 1 / (1 + 1 / x))) ∧ |π - 355/113| < 0.0000003 := by
  have l := pi_gt_d20
  have u := pi_lt_d20
  have h : 0 < 355 - 113*π := by linarith
  have t : 0 < 106*π - 333 := by linarith
  refine ⟨by norm_num, (106*π-333)/(355-113*π), (lt_div_iff₀ h).mpr (by linarith),
    (div_lt_iff₀ h).mpr (by linarith), ?_, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  have h₁ : 0 < 22 - 7*π := by linarith
  have h₂ : 0 < π - 3 := by linarith
  have a : 1 + 1 / ((106*π-333)/(355-113*π)) = (22-7*π)/(106*π-333) := by field_simp; ring
  have b : 15 + 1 / ((22-7*π)/(106*π-333)) = (π-3)/(22-7*π) := by field_simp; ring
  have c : 7 + 1 / ((π-3)/(22-7*π)) = 1/(π-3) := by field_simp; ring
  rw [a,b,c,one_div_one_div]
  ring

theorem error (p q r s x : ℝ) (hq : 0 < q) (hs : 0 ≤ s) (hx : 0 < x)
    (det : |p*s-r*q| = 1) :
    |(x*p+r)/(x*q+s) - p/q| ≤ 1/(x*q^2) := by
  have e : (x*p+r)/(x*q+s) - p/q = -(p*s-r*q)/(q*(x*q+s)) := by
    field_simp
    ring
  rw [e, abs_div, abs_neg, det, abs_of_pos (by positivity : 0 < q*(x*q+s))]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith [mul_nonneg hq.le hs])

/-- Extend every cut line. Each square occupies a product of sets of strips.
No positivity of the individual strips or contiguity of the sets is needed. -/
theorem dehn {m n t : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ)
    (X : Fin t → Finset (Fin m)) (Y : Fin t → Finset (Fin n))
    (cover : Finset.univ.biUnion (fun i => X i ×ˢ Y i) = Finset.univ)
    (disj : Set.PairwiseDisjoint (Set.univ : Set (Fin t)) (fun i => X i ×ˢ Y i))
    (square : ∀ i, ∑ j ∈ X i, a j = ∑ j ∈ Y i, b j)
    (hw : ∑ j, a j ≠ 0) : ∃ q : ℚ, (∑ j, b j) / (∑ j, a j) = q := by
  let w := ∑ j, a j
  let h := ∑ j, b j
  suffices w ∈ Submodule.span ℚ ({w+h} : Set ℝ) by
    obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp this
    rw [Rat.smul_def] at hq
    have hn : q ≠ 0 := by intro e; rw [e, Rat.cast_zero, zero_mul] at hq; exact hw hq.symm
    refine ⟨(1-q)/q, ?_⟩
    change h/w = _
    push_cast
    rw [div_eq_div_iff hw (by exact_mod_cast hn : (q:ℝ) ≠ 0)]
    linarith
  by_contra hn
  obtain ⟨f, ne, hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have eq : f w + f h = 0 := by
    rw [← map_add, ← Submodule.mem_bot ℚ, ← hz]
    exact ⟨_, Submodule.subset_span (Set.mem_singleton _), rfl⟩
  have area : f w * f h = ∑ i, f (∑ j ∈ X i, a j) ^ 2 := by
    let weight (p : Fin m × Fin n) := f (a p.1) * f (b p.2)
    calc
      _ = ∑ p : Fin m × Fin n, weight p := by
        simp [w,h,weight,map_sum,Finset.sum_mul_sum,Fintype.sum_prod_type]
      _ = ∑ i, ∑ p ∈ X i ×ˢ Y i, weight p := by
        rw [← Finset.sum_biUnion (by simpa using disj), cover]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_two, square i, Finset.sum_product]
        have e := congrArg f (square i)
        rw [← e]
        conv_rhs => rhs; rw [e]
        simp [weight, map_sum, Finset.sum_mul_sum]
  have pos := Finset.sum_nonneg (s := Finset.univ)
    (fun i _ => sq_nonneg (f (∑ j ∈ X i, a j)))
  rw [← area, show f h = -f w by linarith] at pos
  nlinarith [sq_pos_of_ne_zero ne]

def tile (a : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := !![(a:ℤ),1;1,0]

theorem powers (L : List ℕ) (x e : ℝ) :
    let M := (L.map tile).prod
    let a := M 0 0
    let b := M 0 1
    let c := M 1 0
    let d := M 1 1
    (a:ℝ)*x+b = e*x → (c:ℝ)*x+d = e →
    (a*d-b*c = 1 ∨ a*d-b*c = -1) ∧
    e^2 - (a+d : ℤ)*e + (a*d-b*c : ℤ) = 0 ∧
    ∀ k : ℕ, ∃ z : ℤ, e^k + ((a+d : ℤ) - e)^k = z := by
  intro M a b c d h₁ h₂
  have det (l : List ℕ) : (l.map tile).prod.det = (-1:ℤ)^l.length := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, Matrix.det_mul, ih, List.length_cons, pow_succ']
      simp [tile, Matrix.det_fin_two]
  have D : a*d-b*c = (-1:ℤ)^L.length := by
    change M 0 0 * M 1 1 - M 0 1 * M 1 0 = _
    rw [← Matrix.det_fin_two]
    exact det L
  have poly : e^2 - (a+d : ℤ)*e + (a*d-b*c : ℤ) = 0 := by
    push_cast
    linear_combination -(c:ℝ)*h₁ + ((a:ℝ)-e)*h₂
  refine ⟨?_, poly, ?_⟩
  · rw [D]
    rcases Nat.even_or_odd L.length with h|h
    · exact Or.inl (h.neg_one_pow)
    · exact Or.inr (h.neg_one_pow)
  intro k
  induction k using Nat.twoStepInduction with
  | zero => exact ⟨2, by norm_num⟩
  | one => exact ⟨a+d, by ring⟩
  | more k h g =>
    obtain ⟨u,hu⟩ := h
    obtain ⟨v,hv⟩ := g
    refine ⟨(a+d)*v-(a*d-b*c)*u, ?_⟩
    rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, ← hu, ← hv]
    linear_combination (e^k + ((a+d : ℤ)-e)^k)*poly

end Arche.Lessons.Astra.TreatisesNew.Squares
