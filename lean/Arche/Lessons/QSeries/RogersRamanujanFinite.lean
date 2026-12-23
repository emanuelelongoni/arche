import Mathlib
import Arche.Lessons.QSeries.Series

/-! Steps 1 to 4 of nt.q-series.rogers-ramanujan.proof: the finite identities. -/

namespace Arche.Lessons.QSeries.RogersRamanujanFinite
open Finset PowerSeries
open Arche.Lessons.Partitions.Gaussian Arche.Lessons.Partitions.TripleProduct
open Arche.Lessons.QSeries.Series
noncomputable section

/-! ### Step 1. The largest rectangle with `k` rows of length `k+c` -/

/-- If the word of the boundary is cut into two words, the rows that belong to the second word
all contain the columns of the first word. -/
lemma rows_append (u v : List Bool) :
    rows (u ++ v) = rows u ++ (rows v).map (· + u.count false) := by
  induction u with
  | nil => simp [rows]
  | cons b u ih =>
    cases b
    · simp [rows, ih, Function.comp_def, Nat.add_assoc]
    · simp [rows, ih]

lemma area_append (u v : List Bool) :
    (rows (u ++ v)).sum = (rows u).sum + (rows v).sum + v.count true * u.count false := by
  rw [rows_append, List.sum_append, Nat.add_assoc]
  congr 1
  rw [← length_rows v]
  induction rows v with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

/-- The cut that leaves `k` rows to the right and `k+c` columns to the left gives the greatest
such rectangle: `k` rows have length at least `k+c`, and all others at most `k+c`. -/
lemma greatest (u v : List Bool) (c : ℕ) (h : u.count false = v.count true + c) :
    (∀ x ∈ (rows v).map (· + u.count false), v.count true + c ≤ x) ∧
    ((rows v).map (· + u.count false)).length = v.count true ∧
    ∀ x ∈ rows u, x ≤ v.count true + c := by
  refine ⟨fun x hx => ?_, by simp [length_rows], ?_⟩
  · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    omega
  · exact ((rectangle (rows u) (u.count true) (v.count true + c)).mp
      (mem_image_of_mem _ ((mem_words ..).mpr ⟨rfl, h⟩))).2.2

/-- Partitions with at most `L` rows and parts of size at most `n+c`, sorted by the greatest
rectangle with `k` rows of length `k+c`. To the right of it there is a partition with at most `k`
parts of size at most `n-k`, and below it one with parts of size at most `k+c`. -/
lemma durfee {R : Type} [CommRing R] (q : R) (L c n : ℕ) (hL : n ≤ L) :
    G q L (n+c) = ∑ k ∈ range (n+1), q^(k*(k+c)) * (G q k (n-k) * G q (L-k) (k+c)) := by
  have right (k : ℕ) : q^(k*(k+c)) * (G q k (n-k) * G q (L-k) (k+c)) =
      ∑ z ∈ words k (n-k) ×ˢ words (L-k) (k+c), q^(rows (z.2 ++ z.1)).sum := by
    rw [word_sum, word_sum, sum_mul_sum, sum_product, mul_sum]
    apply sum_congr rfl
    intro v hv
    rw [mul_sum]
    apply sum_congr rfl
    intro u hu
    rw [area_append, ((mem_words ..).mp hv).1, ((mem_words ..).mp hu).2, pow_add, pow_add]
    ring
  simp_rw [right]
  rw [word_sum, sum_sigma']
  symm
  apply sum_nbij' (i := fun z : Σ _ : ℕ, List Bool × List Bool => z.2.2 ++ z.2.1)
    (j := fun l => ⟨(l.drop (L+c)).count true, (l.drop (L+c), l.take (L+c))⟩)
  · rintro ⟨k, v, u⟩ h
    simp only [mem_sigma, mem_range, mem_product, mem_words] at h
    simp only [mem_words, List.count_append]
    omega
  · intro l hl
    rw [mem_words] at hl
    have len := counts l
    have a := counts (l.take (L+c))
    have b := counts (l.drop (L+c))
    have t := congrArg (List.count true) (List.take_append_drop (L+c) l)
    have f := congrArg (List.count false) (List.take_append_drop (L+c) l)
    rw [List.count_append] at t f
    rw [List.length_take, min_eq_left (by omega)] at a
    rw [List.length_drop] at b
    simp only [mem_sigma, mem_range, mem_product, mem_words]
    refine ⟨?_, ⟨trivial, ?_⟩, ?_, ?_⟩ <;> omega
  · rintro ⟨k, v, u⟩ h
    simp only [mem_sigma, mem_range, mem_product, mem_words] at h
    have len := counts u
    have e : L+c = u.length := by omega
    simp only
    rw [e, List.drop_left, List.take_left, h.2.1.1]
  · intro l _
    exact List.take_append_drop _ l
  · intro _ _
    rfl

variable {K : Type} [Field K]

/-- Without a bound for the number of rows, `1/(q)_{n+c}` takes the place of the left side. -/
lemma allRows (c n : ℕ) :
    (e (n+c) : K⟦X⟧) = ∑ k ∈ range (n+1), X^(k*(k+c)) * (G X k (n-k) * e (k+c)) := by
  apply cut_ext
  intro d
  have h := congrArg (cut (K := K) d) (durfee (X : K⟦X⟧) (n+d) c n (by omega))
  have weaker (m w : ℕ) (hm : d ≤ m) : cut d (G (X : K⟦X⟧) m w) = cut d (e w) := by
    rw [cut_iff]
    exact (pow_dvd_pow _ hm).trans ((cut_iff ..).mp (manyRows m w))
  rw [weaker _ _ (by omega), map_sum] at h
  rw [h, map_sum]
  apply sum_congr rfl
  intro k hk
  have := mem_range.mp hk
  simp only [map_mul]
  rw [weaker (n+d-k) (k+c) (by omega)]

/-- Step 1 for `m ≥ 0`, with `n = N-m`, `c = 2m` and `s = m+k`. -/
lemma step1Nat (c n : ℕ) :
    (e n * e (n+c) : K⟦X⟧) =
      ∑ k ∈ range (n+1), X^(k*(k+c)) * (e (n-k) * e k * e (k+c)) := by
  rw [allRows, mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [gauss_e, show k+(n-k) = n by have := mem_range.mp hk; omega]
  linear_combination X^(k*(k+c)) * (e k * e (n-k)) * e (k+c) * e_mul (K := K) n

/-! ### The sums `S_N` -/

variable (K) in
/-- A field that contains the power series, so that negative powers of `q` make sense. -/
abbrev F := FractionRing K⟦X⟧

variable (K) in
def q : F K := algebraMap K⟦X⟧ (F K) X

/-- `1/(q)_n` in this field. -/
def E (n : ℕ) : F K := algebraMap K⟦X⟧ (F K) (e n)

lemma inj : Function.Injective (algebraMap K⟦X⟧ (F K)) := IsFractionRing.injective _ _

lemma q_ne : q K ≠ 0 := (map_ne_zero_iff _ inj).mpr X_ne_zero

lemma euler_q (n : ℕ) : euler (q K) n = algebraMap K⟦X⟧ (F K) (euler X n) := by
  simp [euler, q, map_prod]

lemma E_mul (n : ℕ) : E n * euler (q K) n = 1 := by
  rw [euler_q, E, ← map_mul, e_mul, map_one]

lemma E_eq (n : ℕ) : E n = (euler (q K) n)⁻¹ := eq_inv_of_mul_eq_one_left (E_mul n)

/-- `S_N(a/2, -q^(j/2))` for odd `a` and `j`. The `m`-th term has the factor
`(-1)^m q^((a m² + j m)/2)`, and `|m| ≤ N`. -/
def S (a j : ℤ) (N : ℕ) : F K :=
  ∑ m ∈ Icc (-(N:ℤ)) N, (-1)^m.natAbs * q K^((a*m^2+j*m)/2) *
    (E (N-m).toNat * E (N+m).toNat)

/-- Step 1. Here both sides are multiplied by `q^(m²)`. -/
theorem step1 (N : ℕ) (m : ℤ) (hm : m.natAbs ≤ N) :
    q K^(m^2) * (E (N-m).toNat * E (N+m).toNat) =
      ∑ s ∈ Icc m.natAbs N, q K^(s^2) * E (N-s) * (E (s-m).toNat * E (s+m).toNat) := by
  let u := m.natAbs
  have base : q K^(u^2) * (E (N-u) * E (N+u)) =
      ∑ s ∈ Icc u N, q K^(s^2) * E (N-s) * (E (s-u) * E (s+u)) := by
    have h := congrArg (algebraMap K⟦X⟧ (F K)) (step1Nat (K := K) (2*u) (N-u))
    rw [map_sum, map_mul] at h
    change E _ * E _ = _ at h
    rw [show N-u+2*u = N+u by omega] at h
    rw [h, mul_sum, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range,
      show N+1-u = N-u+1 by omega]
    apply sum_congr rfl
    intro k hk
    have := mem_range.mp hk
    simp only [map_mul, map_pow]
    change _ * (q K^(k*(k+2*u)) * (E _ * E _ * E _)) = _
    rw [show N-(u+k) = N-u-k by omega, show u+k-u = k by omega, show u+k+u = k+2*u by omega,
      show (u+k)^2 = u^2+k*(k+2*u) by ring, pow_add]
    ring
  have pw : q K^(m^2) = q K^(u^2) := by
    rw [← zpow_natCast]
    congr 1
    push_cast
    exact (Int.natAbs_sq m).symm
  rw [pw]
  rcases le_total 0 m with g | g
  · rw [show (N-m).toNat = N-u by omega, show (N+m).toNat = N+u by omega, base]
    apply sum_congr rfl
    intro s hs
    rw [mem_Icc] at hs
    rw [show (s-m).toNat = s-u by omega, show (s+m).toNat = s+u by omega]
  · rw [show (N-m).toNat = N+u by omega, show (N+m).toNat = N-u by omega, mul_comm (E _), base]
    apply sum_congr rfl
    intro s hs
    rw [mem_Icc] at hs
    rw [show (s-m).toNat = s+u by omega, show (s+m).toNat = s-u by omega, mul_comm (E (s-u))]

/-- Step 2. -/
theorem step2 (a j : ℤ) (N : ℕ) :
    S (K := K) (a+2) j N = ∑ s ∈ range (N+1), q K^(s^2) * E (N-s) * S a j s := by
  have term (m : ℤ) (hm : m ∈ Icc (-(N:ℤ)) N) :
      (-1)^m.natAbs * q K^(((a+2)*m^2+j*m)/2) * (E (N-m).toNat * E (N+m).toNat) =
      ∑ s ∈ Icc m.natAbs N, (-1)^m.natAbs * q K^((a*m^2+j*m)/2) *
        (q K^(s^2) * E (N-s) * (E (s-m).toNat * E (s+m).toNat)) := by
    rw [mem_Icc] at hm
    rw [← mul_sum, ← step1 N m (by omega),
      show ((a+2)*m^2+j*m) = (a*m^2+j*m)+m^2*2 by ring,
      Int.add_mul_ediv_right _ _ (by norm_num), zpow_add₀ q_ne]
    ring
  rw [S, sum_congr rfl term]
  simp only [S, mul_sum]
  rw [sum_comm' (s := Icc (-(N:ℤ)) N) (t := fun m => Icc m.natAbs N)
    (t' := range (N+1)) (s' := fun s => Icc (-(s:ℤ)) s)]
  · apply sum_congr rfl
    intro s _
    apply sum_congr rfl
    intro m _
    ring
  · intro m s
    simp only [mem_Icc, mem_range]
    omega

/-! ### Step 3 -/

@[simp] lemma E_zero : E (K := K) 0 = 1 := by simp [E_eq, euler]

lemma S_zero (a j : ℤ) : S (K := K) a j 0 = 1 := by simp [S]

/-- The sum over `k = s+m` is, up to sign and a power of `q`, a sum as in part (d) of
comb.partitions.gaussian, and so it is a product. Here `j = 2h-1`. -/
lemma asProduct (h s : ℕ) :
    ∏ i ∈ range (s+s), (1 + q K^i*(-q K^((h:ℤ)-s))) =
      (-1)^s * q K^((s*(2*h-1)-s^2 : ℤ)/2) * euler (q K) (s+s) * S 1 (2*h-1) s := by
  rw [expansion, S, mul_sum]
  symm
  apply sum_nbij' (i := fun m : ℤ => (m+s).toNat) (j := fun k : ℕ => (k:ℤ)-s)
  · intro m hm; rw [mem_Icc] at hm; rw [mem_range]; omega
  · intro k hk; rw [mem_range] at hk; rw [mem_Icc]; omega
  · intro m hm; rw [mem_Icc] at hm; omega
  · intro k hk; omega
  · intro m hm
    rw [mem_Icc] at hm
    obtain ⟨k, hk⟩ : ∃ k : ℕ, m = (k:ℤ)-s := ⟨(m+s).toNat, by omega⟩
    subst hk
    have hk : k ≤ s+s := by omega
    have g := gauss (q K) k (s+s-k)
    rw [show k+(s+s-k) = s+s by omega] at g
    rw [show ((k:ℤ)-s+s).toNat = k by omega, show ((s:ℤ)-(k-s)).toNat = s+s-k by omega,
      show ((s:ℤ)+(k-s)).toNat = k by omega, term, ← g]
    have sign : (-1 : F K)^s * (-1)^((k:ℤ)-s).natAbs = (-1)^k := by
      rw [← pow_add]
      apply neg_one_pow_congr
      rw [Nat.even_iff, Nat.even_iff]
      omega
    have two : (k:ℤ)*(k-1) = 2*((k*(k-1)/2 : ℕ):ℤ) := by
      have ev : 2 ∣ k*(k-1) := (Nat.even_mul_pred_self k).two_dvd
      have h := congrArg (Nat.cast : ℕ → ℤ) (Nat.mul_div_cancel' ev)
      rw [Nat.cast_mul, Nat.cast_ofNat] at h
      rw [h]
      cases k <;> simp
    have expo : (s*(2*h-1)-s^2 : ℤ)/2 + (1*((k:ℤ)-s)^2+(2*h-1)*((k:ℤ)-s))/2 =
        ((k*(k-1)/2 : ℕ):ℤ) + ((h:ℤ)-s)*k := by
      have p₁ : (s:ℤ)*(2*h-1)-s^2 = 2*(s*h) - s*(s+1) := by ring
      obtain ⟨w, hw⟩ : (2:ℤ) ∣ s*(s+1) := (Int.even_mul_succ_self s).two_dvd
      have p₂ : 1*((k:ℤ)-s)^2+(2*h-1)*((k:ℤ)-s) =
          2*(((k*(k-1)/2 : ℕ):ℤ) + (h-s)*k - (s*h-w)) := by
        linear_combination two + hw
      rw [p₂, p₁, hw]
      omega
    have powers : q K^((s*(2*h-1)-s^2 : ℤ)/2) *
        q K^((1*((k:ℤ)-s)^2+(2*h-1)*((k:ℤ)-s))/2) =
        q K^(k*(k-1)/2) * (q K^((h:ℤ)-s))^k := by
      rw [← zpow_add₀ q_ne, expo, zpow_add₀ q_ne, zpow_natCast, zpow_mul, zpow_natCast]
    rw [neg_pow (q K^((h:ℤ)-s))]
    have a := E_mul (K := K) k
    have b := E_mul (K := K) (s+s-k)
    calc
      _ = ((-1)^s*(-1)^((k:ℤ)-s).natAbs) * (q K^((s*(2*h-1)-s^2 : ℤ)/2) *
          q K^((1*((k:ℤ)-s)^2+(2*h-1)*((k:ℤ)-s))/2)) * G (q K) k (s+s-k) *
          (E k * euler (q K) k) * (E (s+s-k) * euler (q K) (s+s-k)) := by ring
      _ = _ := by rw [sign, powers, a, b]; ring

/-- One factor of the product is zero. -/
lemma vanish (h s : ℕ) (h1 : 1 ≤ h) (hs : h ≤ s) : S (K := K) 1 (2*h-1) s = 0 := by
  have p := asProduct (K := K) h s
  rw [prod_eq_zero (i := s-h) (mem_range.mpr (by omega))] at p
  · have n₁ : euler (q K) (s+s) ≠ 0 := right_ne_zero_of_mul_eq_one (E_mul _)
    have n₂ : q K^((s*(2*h-1)-s^2 : ℤ)/2) ≠ 0 := zpow_ne_zero _ q_ne
    have n₃ : (-1 : F K)^s ≠ 0 := pow_ne_zero _ (by simp)
    exact (mul_eq_zero.mp p.symm).resolve_left (mul_ne_zero (mul_ne_zero n₃ n₂) n₁)
  · rw [mul_neg, ← zpow_natCast, ← zpow_add₀ q_ne,
      show ((s-h : ℕ):ℤ)+((h:ℤ)-s) = 0 by omega]
    simp

/-- Step 3 for `x = -q^(1/2)`. -/
theorem step3₁ (s : ℕ) : S (K := K) 1 1 s = if s = 0 then 1 else 0 := by
  split_ifs with h
  · rw [h, S_zero]
  · simpa using vanish (K := K) 1 s le_rfl (by omega)

/-- The three terms for `s = 1` and `x = -q^(3/2)`. -/
lemma three : S (K := K) 1 3 1 = -(q K)⁻¹ := by
  have I : Icc (-((1:ℕ):ℤ)) (1:ℕ) = {-1, 0, 1} := by decide
  have a := E_mul (K := K) 1
  have b := E_mul (K := K) 2
  have n₁ : euler (q K) 1 ≠ 0 := right_ne_zero_of_mul_eq_one a
  have n₂ : euler (q K) 2 ≠ 0 := right_ne_zero_of_mul_eq_one b
  have q0 := q_ne (K := K)
  rw [S, I, sum_insert (by decide), sum_insert (by decide), sum_singleton]
  norm_num
  rw [E_eq, E_eq]
  rw [show euler (q K) 1 = 1-q K by simp [euler]] at n₁ ⊢
  rw [show euler (q K) 2 = (1-q K)*(1-q K^2) by simp [euler, prod_range_succ]] at n₂ ⊢
  have n₃ := right_ne_zero_of_mul n₂
  field_simp
  ring

/-- Step 3 for `x = -q^(3/2)`. -/
theorem step3₃ (s : ℕ) :
    S (K := K) 1 3 s = if s = 0 then 1 else if s = 1 then -(q K)⁻¹ else 0 := by
  split_ifs with h g
  · rw [h, S_zero]
  · rw [g, three]
  · have := vanish (K := K) 2 s (by norm_num) (by omega)
    norm_num at this
    exact this

/-! ### Step 4 -/

lemma middle₁ (s : ℕ) : S (K := K) 3 1 s = E s := by
  rw [show (3:ℤ) = 1+2 by norm_num, step2, sum_eq_single 0]
  · simp [step3₁]
  · intro r _ hr
    rw [step3₁, ite_eq_right hr, mul_zero]
  · simp

lemma middle₃ (s : ℕ) : S (K := K) 3 3 s = q K^s * E s := by
  rcases s with _ | s
  · simp [S_zero]
  rw [show S (K := K) 3 3 (s+1) = S (1+2) 3 (s+1) by norm_num, step2, sum_range_succ',
    sum_range_succ']
  rw [sum_eq_zero (by intro r _; rw [step3₃]; simp)]
  have q0 := q_ne (K := K)
  have a := E_mul (K := K) (s+1)
  have b := E_mul (K := K) s
  have r : euler (q K) (s+1) = euler (q K) s * (1-q K^(s+1)) := prod_range_succ _ _
  have n := right_ne_zero_of_mul_eq_one a
  have E' : E (K := K) s = E (s+1)*(1-q K^(s+1)) := by
    apply mul_right_cancel₀ (left_ne_zero_of_mul (r ▸ n))
    linear_combination b - a + E (s+1) * r
  simp only [step3₃]
  norm_num
  rw [E']
  field_simp
  ring

/-- Step 4, the finite identity for `x = -q^(1/2)`. -/
theorem finite₁ (N : ℕ) :
    S (K := K) 5 1 N = ∑ s ∈ range (N+1), q K^(s^2) * (E (N-s) * E s) := by
  rw [show S (K := K) 5 1 N = S (3+2) 1 N by norm_num, step2]
  simp_rw [middle₁, mul_assoc]

/-- Step 4, the finite identity for `x = -q^(3/2)`. -/
theorem finite₃ (N : ℕ) :
    S (K := K) 5 3 N = ∑ s ∈ range (N+1), q K^(s^2+s) * (E (N-s) * E s) := by
  rw [show S (K := K) 5 3 N = S (3+2) 3 N by norm_num, step2]
  apply sum_congr rfl
  intro s _
  rw [middle₃, pow_add]
  ring

end
end Arche.Lessons.QSeries.RogersRamanujanFinite
