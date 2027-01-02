import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevNtWholeSplittingNoNumberToDivide1.Values



private theorem norm_multiple (p r : ℤ) (hr : p ∣ r^2+5)
    (a b : ℤ) (ha : p ∣ a+b*r) : p ∣ a^2+5*b^2 := by
  obtain ⟨u, hu⟩ := hr
  obtain ⟨v, hv⟩ := ha
  refine ⟨v*(a-b*r)+u*b^2, ?_⟩
  linear_combination (a-b*r)*hv + b^2*hu

/-- An orthogonal pair generating the congruence lattice has a member of norm p.
The determinant divides p, and both squared lengths are multiples of p. -/
theorem represented (p r : ℤ) (hp : 0 < p) (hr : p ∣ r^2+5)
    (a b c d : ℤ) (ho : a*c+5*b*d = 0)
    (hg : ∀ x y : ℤ, p ∣ x+y*r ↔ ∃ m n : ℤ, x = m*a+n*c ∧ y = m*b+n*d) :
    ∃ x y : ℤ, p = x^2+5*y^2 := by
  obtain ⟨m, n, hm, hn⟩ := (hg p 0).mp (by simp)
  obtain ⟨u, v, hu, hv⟩ := (hg (-r) 1).mp (by simp)
  let k := m*v - n*u
  have det : p = (a*d-b*c)*k := by
    calc
      p = p*1 - 0*(-r) := by ring
      _ = (m*a+n*c)*(u*b+v*d) - (m*b+n*d)*(u*a+v*c) := by
        exact congrArg₂ (· - ·) (congrArg₂ (· * ·) hm hv) (congrArg₂ (· * ·) hn hu)
      _ = _ := by unfold k; ring
  obtain ⟨s, hs⟩ := norm_multiple p r hr a b ((hg a b).mpr ⟨1, 0, by ring, by ring⟩)
  obtain ⟨t, ht⟩ := norm_multiple p r hr c d ((hg c d).mpr ⟨0, 1, by ring, by ring⟩)
  have heq : s*t*k^2 = 5 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne')
    calc
      p^2*(s*t*k^2) = (p*s)*(p*t)*k^2 := by ring
      _ = 5*(a*d-b*c)^2*k^2 := by
        rw [← hs, ← ht]
        linear_combination k^2*(a*c+5*b*d)*ho
      _ = p^2*5 := by rw [det]; ring
  have hsn : 0 ≤ s := by
    by_contra! h
    have := mul_neg_of_pos_of_neg hp h
    nlinarith [sq_nonneg a, sq_nonneg b]
  have htn : 0 ≤ t := by
    by_contra! h
    have := mul_neg_of_pos_of_neg hp h
    nlinarith [sq_nonneg c, sq_nonneg d]
  have hst : 0 < s*t := lt_of_le_of_ne (mul_nonneg hsn htn) (by
    intro h; rw [← h] at heq; norm_num at heq)
  have hk : 1 ≤ k^2 := by
    have hk0 : k^2 ≠ 0 := by intro h; rw [h] at heq; norm_num at heq
    have := sq_nonneg k
    omega
  have hst5 : s*t ≤ 5 := by nlinarith
  have hor : s = 1 ∨ t = 1 := by
    by_contra! h
    have hs2 : 2 ≤ s := by
      have : s ≠ 0 := by intro h; rw [h] at hst; norm_num at hst
      omega
    have ht2 : 2 ≤ t := by
      have : t ≠ 0 := by intro h; rw [h] at hst; norm_num at hst
      omega
    have hs3 : s < 3 := by nlinarith
    have ht3 : t < 3 := by nlinarith
    rw [show s = 2 by omega, show t = 2 by omega] at heq
    omega
  rcases hor with h | h
  · exact ⟨a, b, by simpa [h] using hs.symm⟩
  · exact ⟨c, d, by simpa [h] using ht.symm⟩



/-- A pair of determinant p minimizing the sum of its norms cannot be shortened
by adding or subtracting one member from the other. The resulting bounds on
their scalar product force at least one of the norms below 3p. -/
theorem small (p r : ℤ) (hp : 0 < p) :
    ∃ a b : ℤ, p ∣ a + b*r ∧ 0 < a^2 + 5*b^2 ∧ a^2 + 5*b^2 < 3*p := by
  let S : ℤ → Prop := fun n => ∃ a b c d : ℤ,
    p ∣ a + b*r ∧ p ∣ c + d*r ∧ a*d - b*c = p ∧
    n = (a^2 + 5*b^2) + (c^2 + 5*d^2)
  have ex : ∃ n, S n := by
    refine ⟨_, p, 0, -r, 1, by simp, by simp, by ring, rfl⟩
  have lower : ∃ l, ∀ n, S n → l ≤ n := by
    refine ⟨0, ?_⟩
    rintro n ⟨a, b, c, d, _,_,_,rfl⟩
    positivity
  obtain ⟨_, ⟨a, b, c, d, hab,hcd,hdet,rfl⟩, hmin⟩ := Int.exists_least_of_bdd lower ex
  have plus := hmin _ ⟨a, b, c+a, d+b, hab,
      by convert dvd_add hcd hab using 1; ring, by linear_combination hdet, rfl⟩
  have minus := hmin _ ⟨a, b, c-a, d-b, hab,
      by convert dvd_sub hcd hab using 1; ring, by linear_combination hdet, rfl⟩
  have plus' := hmin _ ⟨a+c, b+d, c, d,
      by convert dvd_add hab hcd using 1; ring, hcd, by linear_combination hdet, rfl⟩
  have minus' := hmin _ ⟨a-c, b-d, c, d,
      by convert dvd_sub hab hcd using 1; ring, hcd, by linear_combination hdet, rfl⟩
  let N := a^2 + 5*b^2
  let M := c^2 + 5*d^2
  let D := a*c + 5*b*d
  have hN : |2*D| ≤ N := by
    unfold D N
    exact abs_le.mpr ⟨by linarith only [plus], by linarith only [minus]⟩
  have hM : |2*D| ≤ M := by
    unfold D M
    exact abs_le.mpr ⟨by linarith only [plus'], by linarith only [minus']⟩
  have bound := mul_le_mul hN hM (abs_nonneg _) ((abs_nonneg _).trans hN)
  rw [← sq, sq_abs] at bound
  have area : N*M = 5*p^2 + D^2 := by
    unfold N M D
    rw [← hdet]
    ring
  have hpos : 0 < N*M := area.symm ▸ (by positivity : 0 < 5*p^2 + D^2)
  have hposN : 0 < N := lt_of_le_of_ne ((abs_nonneg _).trans hN) (by
    intro h
    rw [← h, zero_mul] at hpos
    exact lt_irrefl _ hpos)
  have hposM : 0 < M := pos_of_mul_pos_right hpos hposN.le
  by_cases hn : N < 3*p
  · exact ⟨a,b,hab,hposN,hn⟩
  by_cases hm : M < 3*p
  · exact ⟨c,d,hcd,hposM,hm⟩
  have big := mul_le_mul (le_of_not_gt hn) (le_of_not_gt hm) (by positivity) hposN.le
  nlinarith only [big, bound, area, sq_pos_of_pos hp]

/-- Coordinates (a,b) stand for a + b√(-5). The two equations expand
(m + n√(-5))(a + b√(-5)) in this order of coordinates. -/
def principal (p r : ℤ) : Prop :=
  ∃ a b : ℤ, ∀ x y : ℤ, p ∣ x + y*r ↔
    ∃ m n : ℤ, x = m*a - 5*n*b ∧ y = m*b + n*a

/-- The Euclidean dot product of (a,√5 b) and (c,√5 d) is ac + 5bd.
Integer linear combinations are the additive group they generate. -/
def rectangular (p r : ℤ) : Prop :=
  ∃ a b c d : ℤ, a*c + 5*b*d = 0 ∧
    ∀ x y : ℤ, p ∣ x+y*r ↔ ∃ m n : ℤ, x = m*a+n*c ∧ y = m*b+n*d

def norms (p r : ℤ) : Set ℤ :=
  {z | ∃ a b : ℤ, p ∣ a+b*r ∧ (a ≠ 0 ∨ b ≠ 0) ∧ z = a^2+5*b^2}

variable {p r : ℤ}

private theorem lower (hr : p ∣ r^2+5) {z : ℤ} (hz : z ∈ norms p r) :
    p ≤ z ∧ p ∣ z := by
  obtain ⟨a,b,ha,hn,rfl⟩ := hz
  have hd : p ∣ a^2+5*b^2 := by
    convert dvd_add (dvd_mul_of_dvd_left ha (a-b*r)) (dvd_mul_of_dvd_left hr (b^2)) using 1
    ring
  have pos : 0 < a^2+5*b^2 := by
    rcases hn with h | h
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg b]
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg a]
  exact ⟨Int.le_of_dvd pos hd, hd⟩

private theorem toPrincipal (hp : 0 < p) (hr : p ∣ r^2+5)
    (h : p ∈ norms p r) : principal p r := by
  obtain ⟨a,b,ha,_,he⟩ := h
  refine ⟨a,b, fun x y => ⟨fun hx => ?_, ?_⟩⟩
  · have hm : p ∣ x*a+5*y*b := by
      convert dvd_add (dvd_sub (dvd_mul_of_dvd_left hx a)
        (dvd_mul_of_dvd_left ha (y*r))) (dvd_mul_of_dvd_left hr (y*b)) using 1
      ring
    have hn : p ∣ y*a-x*b := by
      convert dvd_sub (dvd_mul_of_dvd_left ha y) (dvd_mul_of_dvd_left hx b) using 1
      ring
    obtain ⟨m, hm⟩ := hm
    obtain ⟨n, hn⟩ := hn
    refine ⟨m,n, mul_left_cancel₀ hp.ne' ?_, mul_left_cancel₀ hp.ne' ?_⟩
    · linear_combination x*he + a*hm - 5*b*hn
    · linear_combination y*he + b*hm + a*hn
  · rintro ⟨m,n,rfl,rfl⟩
    convert dvd_sub (dvd_mul_of_dvd_left ha (m+n*r)) (dvd_mul_of_dvd_left hr (n*b)) using 1
    ring

private theorem toRectangular (h : principal p r) : rectangular p r := by
  obtain ⟨a,b,h⟩ := h
  refine ⟨a,b,-5*b,a,by ring,fun x y => ?_⟩
  rw [h]
  simp only [sub_eq_add_neg, mul_neg, mul_comm, mul_left_comm]

private theorem ofForm (hp : 0 < p) (prime : Prime p) (hr : p ∣ r^2+5)
    (h : ∃ a b : ℤ, p = a^2+5*b^2) : p ∈ norms p r := by
  obtain ⟨a,b,he⟩ := h
  have hd : p ∣ (a+b*r)*(a-b*r) := by
    convert dvd_sub (dvd_refl p) (dvd_mul_of_dvd_left hr (b^2)) using 1
    linear_combination -he
  have hn : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    rw [h.1,h.2] at he
    norm_num at he
    omega
  rcases prime.dvd_or_dvd hd with h1 | h2
  · exact ⟨a,b,h1,hn,he⟩
  · exact ⟨a,-b,by simpa [sub_eq_add_neg] using h2, by simpa using hn, by simpa using he⟩

/-- The least positive norm and the four equivalent tests for the cell. -/
theorem certificate (p r : ℤ) (hp : 0 < p) (prime : Prime p) (hr : p ∣ r^2+5) :
    ∃ z : ℤ, IsLeast (norms p r) z ∧ (z = p ∨ z = 2*p) ∧
      (z = p ↔ principal p r) ∧ (z = p ↔ rectangular p r) ∧
      (z = p ↔ ∃ x y : ℤ, p = x^2+5*y^2) := by
  have least : ∃ z, IsLeast (norms p r) z ∧ (z = p ∨ z = 2*p) := by
    by_cases h : p ∈ norms p r
    · exact ⟨p, ⟨h, fun _ hx => (lower hr hx).1⟩, Or.inl rfl⟩
    have lb : ∀ {w}, w ∈ norms p r → 2*p ≤ w := by
      intro w hw
      obtain ⟨hle, m, hm⟩ := lower hr hw
      have hlt : p < w := lt_of_le_of_ne hle (by rintro rfl; contradiction)
      have hm' : 1 < m := (mul_lt_mul_iff_right₀ hp).mp (by simpa using hlt.trans_eq hm)
      rw [hm, mul_comm (2 : ℤ)]
      exact mul_le_mul_of_nonneg_left (by omega) hp.le
    obtain ⟨a,b,ha,hpos,hlt⟩ := small p r hp
    have hn : a^2+5*b^2 ∈ norms p r := by
      refine ⟨a,b,ha,?_,rfl⟩
      by_contra! hzero
      rw [hzero.1,hzero.2] at hpos
      norm_num at hpos
    obtain ⟨m, hm⟩ := (lower hr hn).2
    have hm' : m < 3 := (mul_lt_mul_iff_right₀ hp).mp (by rw [← hm, mul_comm p]; exact hlt)
    have hu := mul_le_mul_of_nonneg_left (show m ≤ 2 by omega) hp.le
    rw [← hm, mul_comm p] at hu
    have he := le_antisymm hu (lb hn)
    exact ⟨_, ⟨hn, fun _ hw => he.le.trans (lb hw)⟩, Or.inr he⟩
  obtain ⟨z,hz,hcase⟩ := least
  have h₁ : z = p → principal p r := fun e => toPrincipal hp hr (e ▸ hz.1)
  have h₂ : rectangular p r → ∃ x y : ℤ, p = x^2+5*y^2 := by
    rintro ⟨a,b,c,d,ho,hg⟩
    exact represented p r hp hr a b c d ho hg
  have h₃ : (∃ x y : ℤ, p = x^2+5*y^2) → z = p :=
    fun h => le_antisymm (hz.2 (ofForm hp prime hr h)) (lower hr hz.1).1
  exact ⟨z,hz,hcase,⟨h₁, fun h => h₃ (h₂ (toRectangular h))⟩,
    ⟨fun h => toRectangular (h₁ h), fun h => h₃ (h₂ h)⟩,
    ⟨fun h => h₂ (toRectangular (h₁ h)), h₃⟩⟩

end Arche.Lessons.Astra.ClaimsDevNtWholeSplittingNoNumberToDivide1.Values
