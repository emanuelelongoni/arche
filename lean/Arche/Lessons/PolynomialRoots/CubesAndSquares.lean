import Mathlib
open Polynomial
namespace Arche.Lessons.PolynomialRoots.CubesAndSquares
noncomputable section
open scoped Classical
variable {K : Type*} [Field K] [IsAlgClosed K]

def Apart (a b : K[X]) := ∀ x, a.eval x ≠ 0 ∨ b.eval x ≠ 0

def W (a b : K[X]) := a * derivative b - derivative a * b

lemma vanishing {a b : K[X]} (ha : a ≠ 0) (hb : b ≠ 0) (hab : Apart a b)
    (h : W a b = 0) : derivative a = 0 ∧ derivative b = 0 := by
  have cop : IsCoprime a b := by
    rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K]
    simpa [Apart] using hab
  have eq := sub_eq_zero.mp h
  have da : a ∣ derivative a := cop.dvd_of_dvd_mul_right (eq ▸ dvd_mul_right a _)
  have db : b ∣ derivative b := cop.symm.dvd_of_dvd_mul_left (eq.symm ▸ dvd_mul_left b _)
  exact ⟨Classical.byContradiction fun hn => (degree_derivative_lt ha).not_ge (degree_le_of_dvd da hn),
    Classical.byContradiction fun hn => (degree_derivative_lt hb).not_ge (degree_le_of_dvd db hn)⟩

omit [IsAlgClosed K] in
lemma upper {a b : K[X]} (h : W a b ≠ 0) :
    (W a b).natDegree < a.natDegree + b.natDegree := by
  have aux (p q : K[X]) (hn : p * derivative q ≠ 0) :
      (p * derivative q).natDegree < p.natDegree + q.natDegree := by
    have d := natDegree_derivative_lt (p := q) (fun e => hn (by rw [derivative_of_natDegree_zero e, mul_zero]))
    exact lt_of_le_of_lt (natDegree_mul_le) (Nat.add_lt_add_left d _)
  unfold W at *
  by_cases u : a * derivative b = 0
  · rw [u, zero_sub, natDegree_neg, mul_comm, add_comm]
    apply aux
    intro e
    exact h (by rw [u, mul_comm (derivative a), e, sub_zero])
  by_cases v : derivative a * b = 0
  · rw [v, sub_zero]
    exact aux _ _ u
  apply lt_of_le_of_lt (natDegree_sub_le _ _)
  rw [mul_comm (derivative a)] at v ⊢
  exact max_lt (aux _ _ u) ((aux _ _ v).trans_eq (add_comm _ _))

omit [IsAlgClosed K] in
lemma lowerAt {a b : K[X]} (x : K) (ha : a ≠ 0) (hw : W a b ≠ 0) :
    rootMultiplicity x a ≤ rootMultiplicity x (W a b) + 1 := by
  have d : (X - C x) ^ (rootMultiplicity x a - 1) ∣ a :=
    (le_rootMultiplicity_iff ha).mp (Nat.sub_le _ _)
  have d' : (X - C x) ^ (rootMultiplicity x a - 1) ∣ derivative a := by
    by_cases h : derivative a = 0
    · rw [h]; exact dvd_zero _
    exact (le_rootMultiplicity_iff h).mp
      (rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero a x h)
  have := (le_rootMultiplicity_iff hw).mpr
    (dvd_sub (d.mul_right (derivative b)) (d'.mul_right b))
  omega

lemma bound {a b c : K[X]} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (ab : Apart a b) (ac : Apart a c) (bc : Apart b c)
    (wac : W a b = W a c) (wcb : W a b = W c b) (hw : W a b ≠ 0) :
    max (max a.natDegree b.natDegree) c.natDegree < (a*b*c).roots.toFinset.card := by
  have hba : W b a = -W a b := by unfold W; ring
  have point (x : K) : (a*b*c).roots.count x ≤ (W a b).roots.count x + 1 := by
    rw [count_roots, count_roots, rootMultiplicity_mul (mul_ne_zero (mul_ne_zero ha hb) hc),
      rootMultiplicity_mul (mul_ne_zero ha hb)]
    by_cases ax : a.eval x = 0
    · rw [rootMultiplicity_eq_zero ((ab x).resolve_left (not_not.mpr ax)),
        rootMultiplicity_eq_zero ((ac x).resolve_left (not_not.mpr ax)), add_zero, add_zero]
      exact lowerAt x ha hw
    rw [rootMultiplicity_eq_zero ax, zero_add]
    rcases bc x with bx | cx
    · rw [rootMultiplicity_eq_zero bx, zero_add, wcb]
      exact lowerAt x hc (wcb ▸ hw)
    rw [rootMultiplicity_eq_zero cx, add_zero]
    have t := lowerAt (b := a) x hb (by rw [hba]; exact neg_ne_zero.mpr hw)
    rw [hba, ← count_roots, ← count_roots, roots_neg, count_roots, count_roots] at t
    exact t
  let S := (a*b*c).roots.toFinset ∪ (W a b).roots.toFinset
  have sum := Finset.sum_le_sum (s := (a*b*c).roots.toFinset) (fun x _ => point x)
  rw [Multiset.toFinset_sum_count_eq, Finset.sum_add_distrib, Finset.sum_const,
    smul_eq_mul, mul_one] at sum
  have sub := Finset.sum_le_sum_of_subset (f := fun x => (W a b).roots.count x)
    (show (a*b*c).roots.toFinset ⊆ S from Finset.subset_union_left)
  rw [Multiset.sum_count_eq_card (m := (W a b).roots) (s := S)
    (fun x hx => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hx)),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots] at sub
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots,
    natDegree_mul (mul_ne_zero ha hb) hc, natDegree_mul ha hb] at sum
  have h₁ := upper hw
  have h₂ := upper (a := a) (b := c) (wac ▸ hw)
  have h₃ := upper (a := c) (b := b) (wcb ▸ hw)
  rw [← wac] at h₂
  rw [← wcb] at h₃
  omega

/-- Local copy of the cited Mason bound for standalone compilation. -/
theorem mason [CharZero K] {a b c : K[X]} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (eq : a+b = c) (ab : Apart a b) (ac : Apart a c) (bc : Apart b c)
    (hn : ¬ (a.natDegree = 0 ∧ b.natDegree = 0 ∧ c.natDegree = 0)) :
    max (max a.natDegree b.natDegree) c.natDegree < (a*b*c).roots.toFinset.card := by
  have wac : W a b = W a c := by rw [← eq]; unfold W; rw [map_add]; ring
  have wcb : W a b = W c b := by rw [← eq]; unfold W; rw [map_add]; ring
  have hw : W a b ≠ 0 := by
    intro h
    obtain ⟨da, db⟩ := vanishing ha hb ab h
    apply hn
    simp only [← derivative_eq_zero, ← eq, map_add, da, db, add_zero, and_self]
  exact bound ha hb hc ab ac bc wac wcb hw

/-- x.ring.roots.cubes-and-squares.solution, degree estimate. -/
theorem estimate (f g : ℂ[X]) (fg : Apart f g) (hf : f.natDegree ≠ 0)
    (ne : f^3 ≠ g^2) : f.natDegree + 2 ≤ 2 * (f^3-g^2).natDegree := by
  have fn : f ≠ 0 := fun h => hf (by simp [h])
  by_cases eq : 3*f.natDegree = 2*g.natDegree
  case neg =>
    rcases lt_or_gt_of_ne eq with l | l
    · rw [natDegree_sub_eq_right_of_natDegree_lt (by simpa [natDegree_pow] using l),
        natDegree_pow]
      omega
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa [natDegree_pow] using l),
      natDegree_pow]
    omega
  let h := f^3-g^2
  have gn : g ≠ 0 := by intro e; simp [e] at eq; omega
  have hn : h ≠ 0 := sub_ne_zero.mpr ne
  have gf : Apart (g^2) (f^3) := by
    intro x
    rw [eval_pow, eval_pow]
    exact (fg x).symm.imp (fun e => pow_ne_zero _ e) (fun e => pow_ne_zero _ e)
  have gh : Apart (g^2) h := by
    intro x
    rcases gf x with u | v
    · exact Or.inl u
    by_cases e : eval x (g^2) = 0
    · exact Or.inr (by unfold h; rwa [eval_sub, e, sub_zero])
    exact Or.inl e
  have hh : Apart h (f^3) := by
    intro x
    by_cases e : eval x (f^3) = 0
    · left
      unfold h
      rw [eval_sub, e, zero_sub]
      exact neg_ne_zero.mpr ((gf x).resolve_right (not_not.mpr e))
    exact Or.inr e
  have m := mason (pow_ne_zero 2 gn) hn (pow_ne_zero 3 fn)
    (show g^2+h = f^3 by unfold h; ring) gh gf hh (by simp [natDegree_pow, hf])
  rw [roots_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 gn) hn) (pow_ne_zero 3 fn)),
    roots_mul (mul_ne_zero (pow_ne_zero 2 gn) hn), roots_pow, roots_pow,
    Multiset.toFinset_add, Multiset.toFinset_add, Multiset.toFinset_nsmul _ _ (by decide),
    Multiset.toFinset_nsmul _ _ (by decide), ← Multiset.toFinset_add, ← Multiset.toFinset_add,
    natDegree_pow, natDegree_pow] at m
  have t := (g.roots+h.roots+f.roots).toFinset_card_le
  simp only [Multiset.card_add, ← (IsAlgClosed.splits _).natDegree_eq_card_roots] at t
  change _ ≤ 2*h.natDegree
  omega

/-- x.ring.roots.cubes-and-squares.solution, equality case. -/
theorem sharp :
    let f := (X^2+2 : ℂ[X])
    let g := (X^3+3*X : ℂ[X])
    Apart f g ∧ f.natDegree = 2 ∧ f^3 ≠ g^2 ∧ (f^3-g^2).natDegree = 2 := by
  intro f g
  have cube : f^3 = X^6+6*X^4+12*X^2+8 := by unfold f; ring
  have square : g^2 = X^6+6*X^4+9*X^2 := by unfold g; ring
  have diff : f^3-g^2 = 3*X^2+8 := by rw [cube, square]; ring
  have d : (f^3-g^2).natDegree = 2 := by rw [diff]; compute_degree!
  have sep : Apart f g := by
    intro x
    by_cases e : eval x f = 0
    · right
      have u : g = X*f+X := by unfold f g; ring
      rw [u, eval_add, eval_mul, e, mul_zero, zero_add, eval_X]
      intro z
      norm_num [z, f] at e
    exact Or.inl e
  exact ⟨sep, by unfold f; compute_degree!, by intro e; simp [e] at d, d⟩

/-- x.ring.roots.cubes-and-squares.solution, both the bound and its attainment. -/
theorem solution :
    (∀ f g : ℂ[X], Apart f g → f.natDegree ≠ 0 → f^3 ≠ g^2 →
      f.natDegree + 2 ≤ 2 * (f^3-g^2).natDegree) ∧
    (let f := (X^2+2 : ℂ[X])
    let g := (X^3+3*X : ℂ[X])
    Apart f g ∧ f.natDegree = 2 ∧ f^3 ≠ g^2 ∧ (f^3-g^2).natDegree = 2) :=
  ⟨estimate, sharp⟩

