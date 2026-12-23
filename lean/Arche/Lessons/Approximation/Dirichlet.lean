import Mathlib
namespace Arche.Lessons.Approximation.Dirichlet

def Bound (x : ℝ) (N : ℕ) :=
  ∃ p q : ℤ, 1 ≤ q ∧ q ≤ N ∧ |q*x-p| ≤ 1/((N:ℝ)+1) ∧
    |x-p/(q:ℝ)| ≤ 1/(q*((N:ℝ)+1)) ∧ 1/(q*((N:ℝ)+1)) < 1/(q:ℝ)^2

private lemma finish {x : ℝ} {N : ℕ} (p q : ℤ) (hq : 1 ≤ q) (hn : q ≤ N)
    (e : |q*x-p| ≤ 1/((N:ℝ)+1)) : Bound x N := by
  have qp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  refine ⟨p,q,hq,hn,e,?_,one_div_lt_one_div_of_lt (by positivity) ?_⟩
  · rw [← mul_div_cancel_left₀ x qp.ne', ← sub_div, abs_div, abs_of_pos qp,
        mul_comm (q:ℝ) ((N:ℝ)+1), ← div_div]
    exact div_le_div_of_nonneg_right e qp.le
  · rw [sq]
    exact mul_lt_mul_of_pos_left (by linarith [show (q:ℝ) ≤ N by exact_mod_cast hn]) qp

private lemma gap {N : ℕ} (t : Fin (N+2) → ℝ) (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1) :
    ∃ i j, i ≠ j ∧ |t i - t j| ≤ 1/((N:ℝ)+1) := by
  let u := t ∘ Tuple.sort t
  have telescopes : ∑ i : Fin (N+1), (u i.succ - u i.castSucc) =
      u (Fin.last _) - u 0 := by
    rw [Finset.sum_sub_distrib]
    linarith [ (Fin.sum_univ_castSucc u).symm.trans (Fin.sum_univ_succ u)]
  by_contra! h
  have bad := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun (i : Fin (N+1)) (_ : i ∈ Finset.univ) => show 1/((N:ℝ)+1) < u i.succ - u i.castSucc by
      have e := h (Tuple.sort t i.succ) (Tuple.sort t i.castSucc)
        ((Tuple.sort t).injective.ne (by simp [Fin.ext_iff]))
      have mono : u i.castSucc ≤ u i.succ := Tuple.monotone_sort t Fin.castSucc_lt_succ.le
      rw [← abs_of_nonneg (sub_nonneg.mpr mono)]
      exact e)
  rw [telescopes, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at bad
  push_cast at bad
  rw [mul_one_div, div_self (by positivity)] at bad
  exact bad.not_ge (sub_le_self _ (ht _).1 |>.trans (ht _).2)

/-- nt.approx.dirichlet.proof-by-pigeonholes -/
theorem pigeonholes (x : ℝ) (N : ℕ) (hn : 1 ≤ N) : Bound x N := by
  let k (i : Fin (N+2)) : ℤ := if i.val ≤ N then i.val else 0
  let m (i : Fin (N+2)) : ℤ := if i.val ≤ N then ⌊(k i:ℝ)*x⌋ else -1
  let t (i) := (k i:ℝ)*x - m i
  have ht (i) : t i ∈ Set.Icc (0:ℝ) 1 := by
    dsimp [t,m]
    split
    · exact ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one ((k i:ℝ)*x)]⟩
    · rename_i h
      simp [k,h]
  obtain ⟨i,j,ne,e⟩ := gap t ht
  have diff : k i ≠ k j := by
    have small : 1/((N:ℝ)+1) < 1 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith [show (1:ℝ) ≤ N by exact_mod_cast hn]
    intro he
    have nij := mt Fin.ext ne
    dsimp [t,m] at e
    unfold k at he e
    split_ifs at he e
    · omega
    · rw [he] at e
      simp at e
      exact small.not_ge (by simpa using e)
    · rw [← he] at e
      simp at e
      exact small.not_ge (by simpa using e)
    · omega
  have pick (a b) (h : k b < k a) (d : |t a - t b| ≤ 1/((N:ℝ)+1)) : Bound x N := by
    refine finish (m a - m b) (k a - k b) (by omega) ?_ ?_
    · unfold k at *
      split_ifs at * <;> omega
    · push_cast
      dsimp [t] at d
      convert d using 2
      ring
  rcases lt_or_gt_of_ne diff with h|h
  · exact pick j i h (by rwa [abs_sub_comm])
  exact pick i j h e

private lemma bracket (x : ℝ) (N : ℕ) (fuel : ℕ) (a b c d : ℤ)
    (hb : 1 ≤ b) (hd : 1 ≤ d) (bn : b ≤ N) (dn : d ≤ N)
    (det : b*c-a*d = 1) (l : a ≤ (b:ℝ)*x) (r : (d:ℝ)*x ≤ c)
    (hf : (N:ℤ) < b+d+fuel) :
    ∃ A B C D : ℤ, 1 ≤ B ∧ 1 ≤ D ∧ B ≤ N ∧ D ≤ N ∧ (N:ℤ) < B+D ∧
      B*C-A*D = 1 ∧ A ≤ (B:ℝ)*x ∧ (D:ℝ)*x ≤ C := by
  induction fuel generalizing a b c d with
  | zero => exact ⟨a,b,c,d,hb,hd,bn,dn,by omega,det,l,r⟩
  | succ f ih =>
    by_cases h : (N:ℤ) < b+d
    · exact ⟨a,b,c,d,hb,hd,bn,dn,h,det,l,r⟩
    rcases le_total (((b+d:ℤ):ℝ)*x) ((a+c:ℤ):ℝ) with e|e
    · exact ih a b (a+c) (b+d) hb (by omega) bn (by omega) (by linarith) l e (by omega)
    exact ih (a+c) (b+d) c d (by omega) hd (by omega) dn (by linarith) e r (by omega)

/-- nt.approx.dirichlet.proof-by-mediants -/
theorem mediants (x : ℝ) (N : ℕ) (hn : 1 ≤ N) : Bound x N := by
  obtain ⟨a,b,c,d,hb,hd,bn,dn,h,det,l,r⟩ :=
    bracket x N N ⌊x⌋ 1 (⌊x⌋+1) 1 le_rfl le_rfl (by omega) (by omega)
      (by ring) (by simpa using Int.floor_le x)
      (by simpa using (Int.lt_floor_add_one x).le) (by omega)
  have e : (b:ℝ)*c-a*d = 1 := by exact_mod_cast det
  have sum : (N:ℝ)+1 ≤ b+d := by exact_mod_cast (show (N:ℤ)+1 ≤ b+d by omega)
  have bp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have dp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have bound := one_div_le_one_div_of_le (by positivity) sum
  rcases le_total (((b:ℝ)+d)*x) ((a:ℝ)+c) with u|u
  · apply finish a b hb bn
    rw [abs_of_nonneg (sub_nonneg.mpr l)]
    apply le_trans _ bound
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left u bp.le]
  apply finish c d hd dn
  rw [abs_of_nonpos (sub_nonpos.mpr r)]
  apply le_trans _ bound
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left u dp.le]


def pairs (x : ℝ) (k : ℕ) : Set (ℤ × ℤ) :=
  {z | 1 ≤ z.2 ∧ z.1.natAbs.Coprime z.2.natAbs ∧ |x-z.1/(z.2:ℝ)| < 1/(z.2:ℝ)^k}

private lemma finiteBox {x : ℝ} {k : ℕ} (B : ℤ)
    (bound : ∀ z ∈ pairs x k, z.2 ≤ B) : (pairs x k).Finite := by
  let C := ⌈(|x|+1)*B⌉
  apply ((Set.finite_Icc (-C) C).prod (Set.finite_Icc 1 B)).subset
  rintro ⟨p,q⟩ h
  have b : q ≤ B := bound _ h
  obtain ⟨hq,_,e⟩ := h
  change 1 ≤ q at hq
  change |x-p/(q:ℝ)| < 1/(q:ℝ)^k at e
  have u : (1:ℝ) ≤ q := by exact_mod_cast hq
  have qp : (0:ℝ) < q := by linarith
  have d := e.trans_le (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ u))
  have a : |(p:ℝ)/q| ≤ |x|+1 := by
    rw [div_one] at d
    exact (abs_le.mpr ⟨by linarith [(abs_lt.mp d).2,neg_le_abs x],
      by linarith [(abs_lt.mp d).1,le_abs_self x]⟩)
  rw [abs_div, abs_of_pos qp, div_le_iff₀ qp] at a
  have c : |p| ≤ C := by
    exact_mod_cast (a.trans ((mul_le_mul_of_nonneg_left (show (q:ℝ) ≤ B by exact_mod_cast b)
      (by positivity : 0 ≤ |x|+1)).trans (Int.le_ceil _)))
  exact ⟨abs_le.mp c,hq,b⟩

private lemma unitGap {a : ℤ} (h : a ≠ 0) : (1:ℝ) ≤ |(a:ℝ)| := by
  exact_mod_cast (show 1 ≤ |a| by have := abs_pos.mpr h; omega)

private lemma infinitePairs {x : ℝ} (ix : Irrational x) : (pairs x 2).Infinite := by
  classical
  intro fin
  let dist (z : ℤ × ℤ) := |x-z.1/(z.2:ℝ)|
  have uniform : ∃ N : ℕ, 1 ≤ N ∧ ∀ z ∈ pairs x 2, 1/((N:ℝ)+1) < dist z := by
    by_cases h : fin.toFinset.Nonempty
    · obtain ⟨z,_,hz⟩ := Finset.exists_min_image _ dist h
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (abs_pos.mpr (sub_ne_zero.mpr (ix.ne_rational z.1 z.2)))
      refine ⟨n+1,by omega,fun w hw => ?_⟩
      apply lt_of_le_of_lt _ (hn.trans_le (hz w (fin.mem_toFinset.mpr hw)))
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      linarith
    exact ⟨1,le_rfl,fun z hz => (h ⟨z,fin.mem_toFinset.mpr hz⟩).elim⟩
  obtain ⟨N,hn,hu⟩ := uniform
  obtain ⟨p,q,hq,_,_,e,s⟩ := pigeonholes x N hn
  let r := Rat.divInt p q
  have rd : (r.den:ℤ) ≤ q := Int.le_of_dvd (by omega) (Rat.den_dvd p q)
  have rp := r.den_pos
  have re : (r.num:ℝ)/(r.den:ℝ) = (p:ℝ)/q := by
    rw [← Rat.cast_def, show r = _ from Rat.divInt_eq_div p q]
    push_cast
    rfl
  have mem : (r.num,(r.den:ℤ)) ∈ pairs x 2 := by
    refine ⟨by simp; omega, by simpa using r.reduced, ?_⟩
    simp only [Int.cast_natCast,re]
    apply (e.trans_lt s).trans_le
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast rd) _)
  have bad := hu _ mem
  simp only [dist,Int.cast_natCast,re] at bad
  exact bad.not_ge (e.trans (one_div_le_one_div_of_le (by positivity)
    (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hq))))

private lemma rationalPairs (a b : ℤ) (hb : 1 ≤ b) : (pairs ((a:ℝ)/b) 2).Finite := by
  apply finiteBox b
  rintro ⟨p,q⟩ ⟨hq,c,e⟩
  change q ≤ b
  change 1 ≤ q at hq
  change Nat.Coprime p.natAbs q.natAbs at c
  change |(a:ℝ)/b-p/(q:ℝ)| < 1/(q:ℝ)^2 at e
  have qp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have bp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  by_cases eq : a*q-b*p = 0
  · have same : (p:ℚ)/q = Rat.divInt a b := by
      rw [Rat.divInt_eq_div, div_eq_div_iff (by exact_mod_cast qp.ne') (by exact_mod_cast bp.ne')]
      exact_mod_cast (show p*b = a*q by linarith)
    rw [← Rat.den_div_eq_of_coprime (by omega : 0 < q) c, same]
    exact Int.le_of_dvd (by omega) (Rat.den_dvd a b)
  have gap := unitGap eq
  push_cast at gap
  rw [div_sub_div _ _ bp.ne' qp.ne', abs_div, abs_of_pos (mul_pos bp qp)] at e
  have lt := lt_of_le_of_lt (div_le_div_of_nonneg_right gap (mul_pos bp qp).le) e
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at lt
  exact_mod_cast (show (q:ℝ) ≤ b by nlinarith)

/-- nt.approx.criterion.proof -/
theorem criterion (x : ℝ) : (pairs x 2).Infinite ↔ Irrational x := by
  refine ⟨fun h r => ?_, infinitePairs⟩
  obtain ⟨t,rfl⟩ := r
  rw [Rat.cast_def] at h
  exact h (by exact_mod_cast rationalPairs t.num t.den (by have := t.den_pos; omega))

/-- nt.approx.false-cube.witness -/
theorem falseCube : Irrational (Real.sqrt 2) ∧ (pairs (Real.sqrt 2) 3).Finite := by
  refine ⟨irrational_sqrt_two, finiteBox 3 ?_⟩
  rintro ⟨p,q⟩ ⟨hq,_,e⟩
  change q ≤ 3
  change 1 ≤ q at hq
  change |Real.sqrt 2-p/(q:ℝ)| < 1/(q:ℝ)^3 at e
  have u : (1:ℝ) ≤ q := by exact_mod_cast hq
  have qp : (0:ℝ) < q := by linarith
  let t := (p:ℝ)/q
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have pos := Real.sqrt_nonneg 2
  have iden : (p:ℝ)^2-2*q^2 = (t-Real.sqrt 2)*(t+Real.sqrt 2)*q^2 := by
    rw [mul_comm (t-Real.sqrt 2), ← sq_sub_sq, sq]
    unfold t
    field_simp
  have nz : p^2-2*q^2 ≠ 0 := by
    intro h
    have z : (p:ℝ)^2-2*q^2 = 0 := by exact_mod_cast h
    rw [iden, mul_eq_zero, mul_eq_zero] at z
    rcases z with (z|z)|z
    · exact irrational_sqrt_two.ne_rational p q (sub_eq_zero.mp z).symm
    · apply irrational_sqrt_two.ne_rational (-p) q
      rw [Int.cast_neg,neg_div]
      change Real.sqrt 2 = -t
      linarith
    exact (by positivity : (0:ℝ) < (q:ℝ)^2).ne' z
  have gap := unitGap nz
  push_cast at gap
  have near : |Real.sqrt 2-t| < 1 :=
    e.trans_le (by simpa using one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (n:=3) u))
  obtain ⟨lo,hi⟩ := abs_lt.mp near
  have tp : 0 < t := by nlinarith
  have lt : t+Real.sqrt 2 < 4 := by nlinarith
  rw [iden, abs_mul, abs_mul, abs_sub_comm, abs_of_pos (by positivity : 0 < t+Real.sqrt 2),
    abs_of_pos (by positivity : (0:ℝ) < (q:ℝ)^2)] at gap
  have lower : 1/(4*(q:ℝ)^2) < |Real.sqrt 2-t| := by
    rw [div_lt_iff₀ (by positivity)]
    have ap : 0 < |Real.sqrt 2-t| := abs_pos.mpr (sub_ne_zero.mpr (irrational_sqrt_two.ne_rational p q))
    linarith [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left lt ap) (pow_pos qp 2)]
  have l := lower.trans e
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at l
  have small : (q:ℝ) < 4 := lt_of_mul_lt_mul_right (by linarith : (q:ℝ)*q^2 < 4*q^2) (by positivity)
  have : q < 4 := by exact_mod_cast small
  omega

end Arche.Lessons.Approximation.Dirichlet
