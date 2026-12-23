import Mathlib
namespace Arche.Lessons.LatticePoints.Farey

-- Slopes are compared by cross multiplication. Testing all denominators
-- gives the same gap condition since reduction only decreases them.
structure Gap (a b c d N : ℤ) : Prop where
  left : IsCoprime a b
  right : IsCoprime c d
  bp : 0 < b
  dp : 0 < d
  bn : b ≤ N
  dn : d ≤ N
  lt : a*d < b*c
  endpoints : 0 ≤ a ∧ c ≤ d
  gap : ∀ x y : ℤ, IsCoprime x y → 0 < y → y ≤ N → a*y < b*x → d*x < c*y → False

variable {a b c d N : ℤ}

private lemma Gap.clear (h : Gap a b c d N) (x y : ℤ) (p : 0 < y)
    (q : y ≤ N) (l : a*y < b*x) (r : d*x < c*y) : False := by
  have pos : 0 < Int.gcd x y := by
    apply Nat.pos_of_ne_zero
    simp [p.ne']
  obtain ⟨u,v,cop,e,f⟩ := Int.exists_gcd_one pos
  have g : (0:ℤ) < Int.gcd x y := by exact_mod_cast pos
  have vp : 0 < v := pos_of_mul_pos_left (f ▸ p : 0 < v * (Int.gcd x y:ℤ)) g.le
  generalize Int.gcd x y = G at e f g
  apply h.gap u v (Int.isCoprime_iff_gcd_eq_one.mpr cop) vp
  · have one : (1:ℤ) ≤ G := by omega
    nlinarith
  · apply lt_of_mul_lt_mul_right _ g.le
    rw [e,f] at l
    linarith
  · apply lt_of_mul_lt_mul_right _ g.le
    rw [e,f] at r
    linarith

private lemma bez (h : IsCoprime a b) : ∃ x y : ℤ, b*x-a*y = 1 := by
  obtain ⟨u,v,e⟩ := h
  exact ⟨v,-u,by linarith⟩

private lemma primitive (h : IsCoprime a b) (_p : 0 < b)
    {x y : ℤ} (q : 0 < y) (e : b*x=a*y) : b ≤ y :=
  Int.le_of_dvd q (h.symm.dvd_of_dvd_mul_left ⟨x,e.symm⟩)

/-- geo.lattice.farey.proof-by-the-next-fraction -/
theorem nextFraction (h : Gap a b c d N) : b*c-a*d=1 ∧ N < b+d := by
  have candidate : ∃ x y : ℤ, b*x-a*y=1 ∧ N-b < y ∧ y ≤ N := by
    obtain ⟨u,v,e⟩ := bez h.left
    let k := (N-v)/b
    have := Int.emod_add_mul_ediv (N-v) b
    have := Int.emod_nonneg (N-v) h.bp.ne'
    have := Int.emod_lt_of_pos (N-v) h.bp
    refine ⟨u+a*k,v+b*k,by linarith,?_⟩
    unfold k
    omega
  obtain ⟨x,y,e,l,r⟩ := candidate
  have bn := h.bn
  have yp : 0 < y := by omega
  have eq : d*x=c*y := by
    rcases lt_trichotomy (d*x) (c*y) with t|t|t
    · exact (h.clear x y yp r (by omega) t).elim
    · exact t
    · have low := mul_le_mul_of_nonneg_left (show 1 ≤ d*x-c*y by omega) h.bp.le
      have high := mul_le_mul_of_nonneg_left (show 1 ≤ b*c-a*d by have := h.lt; omega) yp.le
      have dn := h.dn
      linarith [congrArg (d * ·) e]
  have xy : IsCoprime x y := ⟨b,-a,by linarith⟩
  have dy := le_antisymm (primitive h.right h.dp yp eq)
    (primitive xy yp h.dp (by linarith))
  subst y
  have := mul_left_cancel₀ h.dp.ne' (show d*x=d*c by linarith)
  subst x
  exact ⟨e,by omega⟩

-- Cramer numerators for the two barycentric coordinates.
def EmptyTriangle (a b c d : ℤ) : Prop :=
  ∀ x y : ℤ, 0 < y → 0 ≤ c*y-d*x → 0 ≤ b*x-a*y →
    c*y-d*x+(b*x-a*y) ≤ b*c-a*d → (x=a ∧ y=b) ∨ (x=c ∧ y=d)

private lemma empty (h : Gap a b c d N) : EmptyTriangle a b c d := by
  intro x y yp U V S
  have D := sub_pos.mpr h.lt
  have coord : (b*c-a*d)*y = b*(c*y-d*x)+d*(b*x-a*y) := by ring
  have yn : y ≤ N := by
    apply le_of_mul_le_mul_left _ D
    nlinarith [mul_le_mul_of_nonneg_right h.bn U, mul_le_mul_of_nonneg_right h.dn V,
      mul_le_mul_of_nonneg_left S (h.bp.le.trans h.bn)]
  by_cases t : b*x-a*y=0
  · have by' := primitive h.left h.bp yp (show b*x=a*y by omega)
    have yb : y ≤ b := by
      apply le_of_mul_le_mul_left _ D
      rw [t] at coord S
      nlinarith [mul_le_mul_of_nonneg_left S h.bp.le]
    have : y=b := by omega
    left; subst y; exact ⟨mul_left_cancel₀ h.bp.ne' (by linarith),rfl⟩
  have u : c*y-d*x=0 := by
    by_contra n
    exact h.clear x y yp yn (by omega) (by omega)
  have dy := primitive h.right h.dp yp (show d*x=c*y by omega)
  right
  rw [u] at coord S
  have yd : y ≤ d := by
    apply le_of_mul_le_mul_left _ D
    nlinarith [mul_le_mul_of_nonneg_left S h.dp.le]
  have : y=d := by omega
  subst y
  exact ⟨mul_left_cancel₀ h.dp.ne' (by linarith),rfl⟩

-- Empty case of Pick: a point one determinant unit off the first
-- primitive ray can be shifted along it into the closed triangle.
private lemma pick (h : Gap a b c d N) (E : EmptyTriangle a b c d) :
    (↑(b*c-a*d) : ℚ)/2 = 1/2 := by
  let D := b*c-a*d
  have pos : 0 < D := sub_pos.mpr h.lt
  obtain ⟨u,v,e⟩ := bez h.left
  let k := (c*v-d*u)/D
  let x := u-a*k
  let y := v-b*k
  have V : b*x-a*y=1 := by unfold x y; linarith
  have U : c*y-d*x=(c*v-d*u)%D := by
    have m := Int.emod_add_mul_ediv (c*v-d*u) D
    change _ + D*k = _ at m
    unfold x y
    unfold D at *
    linarith
  have U0 := Int.emod_nonneg (c*v-d*u) pos.ne'
  have U1 := Int.emod_lt_of_pos (c*v-d*u) pos
  have yp : 0 < y := by
    apply pos_of_mul_pos_right _ pos.le
    have := mul_nonneg h.bp.le (show 0 ≤ c*y-d*x by omega)
    unfold D
    nlinarith [h.dp,congrArg (d * ·) V]
  have t := E x y yp (by omega) (by omega) (by change _ ≤ D; omega)
  have one : b*c-a*d=1 := by
    rcases t with ⟨i,j⟩|⟨i,j⟩ <;> rw [i,j] at V <;> linarith
  rw [one]; norm_num

/-- geo.lattice.farey.proof-by-empty-triangles -/
theorem triangles (h : Gap a b c d N) : b*c-a*d=1 ∧ N < b+d := by
  have area := pick h (empty h)
  have det : b*c-a*d=1 := by
    exact_mod_cast (show (↑(b*c-a*d) : ℚ)=1 by linarith)
  refine ⟨det,lt_of_not_ge fun hn => ?_⟩
  exact h.clear (a+c) (b+d) (add_pos h.bp h.dp) hn (by linarith) (by linarith)

end Arche.Lessons.LatticePoints.Farey

