import Mathlib

namespace Arche.Lessons.Counting.Vandermonde
open Finset

noncomputable section

def natural (m n k : ℕ) := (∑ i ∈ range (k+1), m.choose i * n.choose (k-i)) =
    (m+n).choose k

private lemma committees (m n k : ℕ) : natural m n k := by
  let M := range m
  let N := Ico m (m+n)
  have size : #M = m := card_range _
  have size' : #N = n := by simp [N]
  have d : Disjoint M N := by
    rw [disjoint_left]
    exact fun _ a b => (mem_range.mp a).not_ge (mem_Ico.mp b).1
  let P := (range (k+1)).sigma fun i => M.powersetCard i ×ˢ N.powersetCard (k-i)
  have pairs : #P = #((M ∪ N).powersetCard k) := by
    apply card_bij (fun p _ => p.2.1 ∪ p.2.2)
    · rintro ⟨i,a,b⟩ h
      simp only [P,mem_sigma,mem_product,mem_powersetCard] at h
      obtain ⟨hi,⟨ha,rfl⟩,hb,hb'⟩ := h
      exact mem_powersetCard.mpr ⟨union_subset_union ha hb, by
        rw [card_union_of_disjoint (d.mono ha hb),hb',Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]⟩
    · rintro ⟨i,a,b⟩ h ⟨j,c,e⟩ g eq
      simp only [P,mem_sigma,mem_product,mem_powersetCard] at h g
      change a ∪ b = c ∪ e at eq
      have ac : a = c := by
        ext x
        have : x ∈ M → x ∉ N := fun hx => disjoint_left.mp d hx
        have hx := congrArg (fun t : Finset ℕ => x ∈ t) eq
        simp only [mem_union] at hx
        grind
      have be : b = e := by
        ext x
        have : x ∈ M → x ∉ N := fun hx => disjoint_left.mp d hx
        have hx := congrArg (fun t : Finset ℕ => x ∈ t) eq
        simp only [mem_union] at hx
        grind
      have ij : i = j := by rw [← h.2.1.2, ac, g.2.1.2]
      subst i a b
      rfl
    · intro t ht
      obtain ⟨sub,sz⟩ := mem_powersetCard.mp ht
      have split : (t ∩ M) ∪ (t ∩ N) = t := by
        rw [← inter_union_distrib_left,inter_eq_left.mpr sub]
      have count := card_union_of_disjoint (d.mono (inter_subset_right (s₁ := t))
        (inter_subset_right (s₁ := t)))
      rw [split,sz] at count
      refine ⟨⟨#(t ∩ M),t ∩ M,t ∩ N⟩,?_,split⟩
      simp only [P,mem_sigma,mem_range,mem_product,mem_powersetCard]
      exact ⟨by omega,⟨inter_subset_right,trivial⟩,inter_subset_right,by omega⟩
  simpa [natural,P,card_sigma,size,size',card_union_of_disjoint d] using pairs

def squares (n : ℕ) := (∑ i ∈ range (n+1), n.choose i ^ 2) = (2*n).choose n

private lemma specialize (n : ℕ) (h : natural n n n) : squares n := by
  unfold squares
  rw [two_mul, ← show _ = (n+n).choose n from h]
  apply sum_congr rfl
  intro i hi
  rw [Nat.choose_symm (Nat.le_of_lt_succ (mem_range.mp hi)),sq]

variable {K : Type*} [Field K] [CharZero K]

def fieldIdentity (x y : K) (k : ℕ) :=
    (∑ i ∈ range (k+1), Ring.choose x i * Ring.choose y (k-i)) = Ring.choose (x+y) k

private lemma step (x : K) (k : ℕ) :
    (k+1 : K) * Ring.choose x (k+1) = Ring.choose x k * (x-k) := by
  simpa [nsmul_eq_mul] using Ring.choose_smul_choose x (Nat.le_succ k)

section Grid
open Polynomial

private def bin (z : K[X][X]) : ℕ → K[X][X]
  | 0 => 1
  | i+1 => bin z i * (z-i) * C (C ((i+1 : K)⁻¹))

private def atPoint (x y : K) : K[X][X] →+* K :=
  (evalRingHom x).comp (mapRingHom (evalRingHom y))

private lemma evalBin (x y : K) (z : K[X][X]) (i : ℕ) :
    atPoint x y (bin z i) = Ring.choose (atPoint x y z) i := by
  induction i with
  | zero => simp [bin]
  | succ i ih =>
    rw [bin,map_mul,map_mul,ih,map_sub,map_natCast,← step]
    have hn : (i+1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
    have hc (a : K) : atPoint x y (C (C a)) = a := by simp [atPoint]
    rw [hc]
    field_simp

private lemma grid (p q : K[X][X])
    (h : ∀ a b : ℕ, atPoint (a : K) b p = atPoint (a : K) b q) : p = q := by
  have inf : Set.Infinite (Set.range (Nat.cast : ℕ → K)) :=
    Set.infinite_range_of_injective Nat.cast_injective
  have fixed (b : ℕ) : p.map (evalRingHom (b : K)) = q.map (evalRingHom (b : K)) := by
    apply eq_of_infinite_eval_eq
    apply inf.mono
    rintro _ ⟨a,rfl⟩
    exact h a b
  ext1
  ext1 i
  apply eq_of_infinite_eval_eq
  apply inf.mono
  rintro _ ⟨b,rfl⟩
  simpa [coeff_map] using congrArg (fun r : K[X] => r.coeff i) (fixed b)

private lemma interpolate (x y : K) (k : ℕ) : fieldIdentity x y k := by
  let p : K[X][X] := ∑ i ∈ range (k+1), bin X i * bin (C X) (k-i)
  let q : K[X][X] := bin (X + C X) k
  have ex (a b : K) : atPoint a b X = a := by simp [atPoint]
  have ey (a b : K) : atPoint a b (C X) = b := by simp [atPoint]
  have e : p = q := by
    apply grid
    intro a b
    simp only [p,q,map_sum,map_mul,evalBin,map_add,ex,ey,← Nat.cast_add,Ring.choose_natCast]
    exact_mod_cast (show (∑ i ∈ range (k+1), a.choose i * b.choose (k-i)) =
      (a+b).choose k from committees a b k)
  simpa only [fieldIdentity,p,q,map_sum,map_mul,evalBin,map_add,ex,ey] using
    congrArg (atPoint x y) e
end Grid

/-- comb.count.vandermonde.proof-by-counting. Split committees, specialize, then interpolate. -/
theorem counting (m n k : ℕ) (x y : K) :
    natural m n k ∧ squares n ∧ fieldIdentity x y k :=
  ⟨committees m n k, specialize n (committees n n n), interpolate x y k⟩

private lemma comparePowers (m n k : ℕ) : natural m n k := by
  have e := congrArg (fun p : Polynomial ℕ => p.coeff k)
    (pow_add (1 + Polynomial.X : Polynomial ℕ) m n)
  simp only [Polynomial.coeff_mul, Polynomial.coeff_one_add_X_pow, Nat.cast_id] at e
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => m.choose i * n.choose j)] at e
  exact e.symm

open PowerSeries

private def B (x : K) : PowerSeries K := mk (Ring.choose x)
private def ode (x : K) (f : PowerSeries K) :=
  (1 + X) * derivative f = C x * f

private lemma lhsCoeff (f : PowerSeries K) (k : ℕ) :
    coeff k ((1 + X) * derivative f) =
    coeff (k+1) f * (k+1) + coeff k f * k := by
  rw [add_mul,one_mul,map_add,coeff_derivative,mul_comm X]
  cases k with
  | zero => simp
  | succ k => rw [coeff_succ_mul_X,coeff_derivative,Nat.cast_succ]

private lemma solves (x : K) : constantCoeff (B x) = 1 ∧ ode x (B x) := by
  refine ⟨by simp [B], ?_⟩
  apply PowerSeries.ext
  intro k
  rw [lhsCoeff,coeff_C_mul,B,coeff_mk,coeff_mk]
  linear_combination step x k

private lemma unique (x : K) (f : PowerSeries K) (h : constantCoeff f = 1)
    (e : ode x f) : f = B x := by
  apply PowerSeries.ext
  intro k
  induction k with
  | zero => rw [coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,h,(solves x).1]
  | succ k ih =>
    have recEq (g : PowerSeries K) (eg : ode x g) :
        coeff (k+1) g * (k+1) + coeff k g * k = x * coeff k g := by
      rw [← lhsCoeff,show (1+X)*derivative g = C x*g from eg,coeff_C_mul]
    have a := recEq f e
    rw [ih,← recEq (B x) (solves x).2] at a
    have hn : (k+1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    exact mul_right_cancel₀ hn (add_right_cancel a)

private lemma multiply (x y : K) : B x * B y = B (x+y) := by
  apply unique
  · rw [map_mul,(solves x).1,(solves y).1,one_mul]
  · have a : (1+X)*derivative (B x) = C x*B x := (solves x).2
    have b : (1+X)*derivative (B y) = C y*B y := (solves y).2
    unfold ode
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add]
    linear_combination B y * a + B x * b

private lemma compareSeries (x y : K) (k : ℕ) : fieldIdentity x y k := by
  have e := congrArg (coeff k) (multiply x y)
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (B x) * coeff j (B y))] at e
  simpa only [B,coeff_mk,fieldIdentity] using e

/-- comb.count.vandermonde.proof-by-polynomials. Compare powers, specialize, then use
the unique formal solution of the differential equation with constant term one. -/
theorem polynomials (m n k : ℕ) (x y : K) :
    natural m n k ∧ squares n ∧ fieldIdentity x y k :=
  ⟨comparePowers m n k, specialize n (comparePowers n n n), compareSeries x y k⟩

end

end Arche.Lessons.Counting.Vandermonde
