import Mathlib
open Polynomial
namespace Arche.Lessons.PolynomialRoots.MasonStothers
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

/-- ring.roots.mason-stothers.proof -/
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

omit [IsAlgClosed K] in
lemma powered {a b : K[X]} (ab : Apart a b) {n : ℕ} : Apart (a^n) (b^n) := by
  intro x
  rw [eval_pow, eval_pow]
  exact (ab x).imp (fun h => pow_ne_zero _ h) (fun h => pow_ne_zero _ h)

/-- ring.roots.fermat.proof -/
theorem fermat [CharZero K] {f g h : K[X]} {n : ℕ} (hn : 3 ≤ n)
    (hf : f ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0) (fg : Apart f g) (fh : Apart f h)
    (gh : Apart g h) (eq : f^n + g^n = h^n) :
    f.natDegree = 0 ∧ g.natDegree = 0 ∧ h.natDegree = 0 := by
  by_contra bad
  have nz : n ≠ 0 := by omega
  have m := mason (pow_ne_zero n hf) (pow_ne_zero n hg) (pow_ne_zero n hh) eq
    (powered fg) (powered fh) (powered gh) (by simpa [natDegree_pow, nz] using bad)
  rw [natDegree_pow, natDegree_pow, natDegree_pow, ← mul_pow, ← mul_pow, roots_pow,
    Multiset.toFinset_nsmul _ _ nz] at m
  have boundN := (f*g*h).roots.toFinset_card_le
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots,
    natDegree_mul (mul_ne_zero hf hg) hh, natDegree_mul hf hg] at boundN
  simp only [max_lt_iff] at m
  have total := Nat.mul_le_mul_right (f.natDegree + g.natDegree + h.natDegree) hn
  simp only [mul_add] at total
  omega

omit [IsAlgClosed K] in
/-- ring.roots.false-mason.witness -/
theorem counter (p : ℕ) [CharP K p] (hp : 0 < p) :
    let a := (X : K[X])^p
    let b := (1 : K[X])
    let c := (X+1 : K[X])^p
    a + b = c ∧ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ Apart a b ∧ Apart a c ∧ Apart b c ∧
    (a*b*c).roots.toFinset = {0,-1} ∧ (a*b*c).roots.toFinset.card = 2 ∧
    max (max a.natDegree b.natDegree) c.natDegree = p ∧ 2 ≤ p := by
  let : NeZero p := ⟨hp.ne'⟩
  let prime := CharP.char_is_prime_of_pos K p
  have e : (X : K[X]) + 1 ≠ 0 := by
    intro h
    simpa using congrArg (eval 0) h
  have a := pow_ne_zero p (X_ne_zero (R := K))
  have c := pow_ne_zero p e
  have roots : ((X : K[X])^p * 1 * (X+1)^p).roots.toFinset = {0,-1} := by
    ext x
    rw [Multiset.mem_toFinset, mem_roots (mul_ne_zero (mul_ne_zero a one_ne_zero) c)]
    simp [IsRoot, hp.ne',
      add_eq_zero_iff_eq_neg]
  refine ⟨by simp [add_pow_char], a, one_ne_zero, c, by simp [Apart], powered ?_,
    by simp [Apart], roots, by rw [roots]; simp, ?_, prime.out.two_le⟩
  · intro x
    simp
    by_cases h : x = 0 <;> simp [h]
  · simp [natDegree_pow]

/-- ring.roots.false-mason.witness, the corrected assertion in arbitrary characteristic. -/
theorem corrected {a b c : K[X]} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (eq : a+b = c) (ab : Apart a b) (ac : Apart a c) (bc : Apart b c)
    (hn : ¬ (derivative a = 0 ∧ derivative b = 0 ∧ derivative c = 0)) :
    W a b ≠ 0 ∧
    max (max a.natDegree b.natDegree) c.natDegree < (a*b*c).roots.toFinset.card := by
  have hw : W a b ≠ 0 := by
    intro h
    obtain ⟨da, db⟩ := vanishing ha hb ab h
    exact hn ⟨da, db, by rw [← eq, map_add, da, db, add_zero]⟩
  have acEq : W a b = W a c := by rw [← eq]; unfold W; rw [map_add]; ring
  have cbEq : W a b = W c b := by rw [← eq]; unfold W; rw [map_add]; ring
  exact ⟨hw, bound ha hb hc ab ac bc acEq cbEq hw⟩

