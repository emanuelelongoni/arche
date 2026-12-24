import Mathlib

namespace Arche.Lessons.SumsOfSquares.Descent

variable {R : Type*} [CommRing R]

private def M (n a b : R) : Matrix (Fin 2) (Fin 2) R :=
  !![a, -n*b; b, a]

private lemma determinant (n a b : R) : (M n a b).det = a^2+n*b^2 := by
  simp [M, Matrix.det_fin_two]
  ring

-- Step 1. Check all four entries.
private lemma product (n a b c d : R) :
    M n a b * M n c d = M n (a*c-n*b*d) (a*d+b*c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

-- Step 2. Take determinants, then change the sign of b.
/-- nt.squares.brahmagupta.proof-determinants, both signs. -/
private theorem brahmagupta (n a b c d : R) :
    (a^2+n*b^2)*(c^2+n*d^2) = (a*c-n*b*d)^2+n*(a*d+b*c)^2 ∧
    (a^2+n*b^2)*(c^2+n*d^2) = (a*c+n*b*d)^2+n*(a*d-b*c)^2 := by
  have first (t : R) :
      (a^2+n*t^2)*(c^2+n*d^2) = (a*c-n*t*d)^2+n*(a*d+t*c)^2 := by
    rw [← determinant, ← determinant, ← Matrix.det_mul, product, determinant]
  exact ⟨first b, by simpa [sub_eq_add_neg] using first (-b)⟩

private lemma squareFour (x : ℤ) : x^2 % 4 = 0 ∨ x^2 % 4 = 1 := by
  have h : x^2 % 4 = (x%4)^2 % 4 := Int.ModEq.pow 2 (show x ≡ x%4 [ZMOD 4] by simp [Int.ModEq])
  have : x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 := by omega
  rcases this with e|e|e|e <;> rw [e] at h <;> norm_num at h <;> omega

private lemma necessary {p : ℕ} (odd : p%2 = 1)
    (h : ∃ x y : ℤ, (p : ℤ) = x^2+y^2) : p%4 = 1 := by
  obtain ⟨x,y,e⟩ := h
  have := squareFour x
  have := squareFour y
  omega

private lemma centered (x m : ℤ) (hm : 0 < m) :
    ∃ u : ℤ, u ≡ x [ZMOD m] ∧ -m ≤ 2*u ∧ 2*u ≤ m := by
  have := Int.emod_nonneg x hm.ne'
  have := Int.emod_lt_of_pos x hm
  by_cases h : 2*(x%m) ≤ m
  · exact ⟨x%m, by simp [Int.ModEq], by omega, h⟩
  · exact ⟨x%m-m, by simp [Int.ModEq], by omega, by omega⟩

-- Step 2. Center the root before adjoining 1.
private lemma start {p : ℕ} (hp : p.Prime) (h : p%4 = 1) :
    ∃ m : ℤ, 1 ≤ m ∧ m < p ∧ ∃ x y : ℤ, m*p = x^2+y^2 := by
  let : Fact p.Prime := ⟨hp⟩
  have pp := hp.two_le
  obtain ⟨a,ha⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  obtain ⟨x,hx,l,u⟩ := centered a.val p (by omega)
  have hd : (p : ℤ) ∣ (a.val : ℤ)^2+1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [ZMod.natCast_zmod_val, sq, ← ha, neg_add_cancel]
  have dvd := Int.modEq_zero_iff_dvd.mp (((hx.pow 2).add_right 1).trans
    (Int.modEq_zero_iff_dvd.mpr hd))
  obtain ⟨m,e⟩ := dvd
  have bound : 4*x^2 < (p : ℤ)^2 := by
    nlinarith [mul_pos (show 0 < (p : ℤ)-2*x by omega) (show 0 < (p : ℤ)+2*x by omega)]
  refine ⟨m, ?_, ?_, x, 1, by rw [one_pow, e, mul_comm]⟩
  · by_contra! hh
    nlinarith [show m ≤ 0 by omega]
  · by_contra! hh
    nlinarith

-- Step 3. Use both centered residues, including the case of ties.
private lemma shrink {p : ℕ} (hp : p.Prime) {m x y : ℤ}
    (hm : 1 < m) (lt : m < p) (e : m*p = x^2+y^2) :
    ∃ r : ℤ, 1 ≤ r ∧ 2*r ≤ m ∧ ∃ a b : ℤ, r*p = a^2+b^2 := by
  obtain ⟨u,hu,lu,uu⟩ := centered x m (by omega)
  obtain ⟨v,hv,lv,uv⟩ := centered y m (by omega)
  have zero : x^2+y^2 ≡ 0 [ZMOD m] :=
    Int.modEq_zero_iff_dvd.mpr ⟨p,e.symm⟩
  obtain ⟨r,er⟩ := Int.modEq_zero_iff_dvd.mp (((hu.pow 2).add (hv.pow 2)).trans zero)
  have half : 2*r ≤ m := by
    have bu : 4*u^2 ≤ m^2 := by nlinarith
    have bv : 4*v^2 ≤ m^2 := by nlinarith
    by_contra! h
    nlinarith
  have pos : 1 ≤ r := by
    by_contra! h
    have hr : r ≤ 0 := by omega
    have zu : u = 0 := by nlinarith [sq_nonneg v]
    have zv : v = 0 := by nlinarith [sq_nonneg u]
    rw [zu] at hu
    rw [zv] at hv
    obtain ⟨a,ea⟩ := Int.modEq_zero_iff_dvd.mp hu.symm
    obtain ⟨b,eb⟩ := Int.modEq_zero_iff_dvd.mp hv.symm
    have div : m ∣ (p : ℤ) := by
      refine ⟨a^2+b^2, mul_left_cancel₀ (show m ≠ 0 by omega) ?_⟩
      rw [e,ea,eb]
      ring
    have d : m.toNat ∣ p := Int.natCast_dvd_natCast.mp (by simpa [Int.toNat_of_nonneg (show 0 ≤ m by omega)] using div)
    rcases (Nat.dvd_prime hp).mp d with h1|h1 <;> omega
  have prod : (x^2+y^2)*(u^2+v^2) = (x*u+y*v)^2+(x*v-y*u)^2 := by
    simpa using (brahmagupta 1 x y u v).2
  have dot := (hu.mul_left x).add (hv.mul_left y)
  have cross := (hv.mul_left x).sub (hu.mul_left y)
  rw [← sq, ← sq] at dot
  rw [mul_comm y x, sub_self] at cross
  obtain ⟨a,ea⟩ := Int.modEq_zero_iff_dvd.mp (dot.trans zero)
  obtain ⟨b,eb⟩ := Int.modEq_zero_iff_dvd.mp cross
  rw [← e, er, ea, eb] at prod
  refine ⟨r,pos,half,a,b,mul_left_cancel₀ (show m^2 ≠ 0 by positivity) ?_⟩
  linear_combination prod

/-- ring.gauss.fermat.proof-descent-on-the-multiple. -/
theorem fermat (p : ℕ) (hp : p.Prime) (odd : p%2 = 1) :
    (∃ x y : ℤ, (p : ℤ) = x^2+y^2) ↔ p%4 = 1 := by
  refine ⟨necessary odd, fun h => ?_⟩
  -- Step 4. Minimize among all positive multipliers.
  obtain ⟨k,hk,lt,rep⟩ := start hp h
  let P := fun m : ℤ => 1 ≤ m ∧ ∃ x y : ℤ, m*p = x^2+y^2
  obtain ⟨m,⟨hm,x,y,e⟩,least⟩ := Int.exists_least_of_bdd (P := P)
    ⟨1,fun _ hz => hz.1⟩ ⟨k,hk,rep⟩
  have ml := lt_of_le_of_lt (least k ⟨hk,rep⟩) lt
  by_cases one : m = 1
  · exact ⟨x,y,by simpa [one] using e⟩
  obtain ⟨r,hr,half,re⟩ := shrink hp (by omega) ml e
  have := least r ⟨hr,re⟩
  omega

private def roundOK (m x y u v a b r : ℤ) : Prop :=
  u%m = x%m ∧ v%m = y%m ∧ 2*|u| ≤ m ∧ 2*|v| ≤ m ∧
  |x*u+y*v| = m*a ∧ |x*v-y*u| = m*b ∧ a^2+b^2 = r*773 ∧ 2*r ≤ m

/-- nt.squares.eg-descent. Each exact quotient is checked by multiplication. -/
theorem example773 :
    Nat.Prime 773 ∧ 773%4 = 1 ∧ (317:ℤ)^2+1^2 = 130*773 ∧
    roundOK 130 317 1 57 1 139 2 25 ∧
    roundOK 25 139 2 (-11) 2 61 12 5 ∧
    roundOK 5 61 12 1 2 17 22 1 ∧ (17:ℤ)^2+22^2 = 773 := by
  norm_num [roundOK]

end Arche.Lessons.SumsOfSquares.Descent
