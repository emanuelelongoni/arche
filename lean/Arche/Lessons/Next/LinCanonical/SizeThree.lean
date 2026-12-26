import Arche.Lessons.ModulesPid.RationalForm

/-! Up to size three the characteristic and the minimal polynomial decide similarity. -/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.LinCanonical.SizeThree
open Polynomial Matrix Module
open Arche.Lessons.ModulesPid.RationalForm
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `l` is the list `f₁ ∣ ⋯ ∣ f_k` of the matrix `A` in the rational canonical form. -/
def HasList (A : Mat ι K) (l : List K[X]) : Prop :=
  ∃ s : Factors K, Similar A (normal s) ∧ List.ofFn s.f = l

lemma list_injective {s t : Factors K} (h : List.ofFn s.f = List.ofFn t.f) : s = t := by
  obtain ⟨k, d, f, hd, p, m, c⟩ := s
  obtain ⟨l, e, g, he, q, n, r⟩ := t
  have hk : k = l := by simpa using congrArg List.length h
  subst hk
  have hf : f = g := List.ofFn_injective h
  subst hf
  have : d = e := funext fun i => (hd i).symm.trans (he i)
  subst this
  rfl

/-- Every matrix has exactly one list. -/
lemma list_unique (A : Mat ι K) : ∃! l, HasList A l := by
  obtain ⟨s, hs, u⟩ := form A
  refine ⟨_, ⟨s, hs, rfl⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rw [u t ht]

/-- Matrices with the same list are similar. -/
lemma similar_of_list {A B : Mat ι K} {l : List K[X]} (a : HasList A l) (b : HasList B l) :
    Similar A B := by
  obtain ⟨s, hs, rfl⟩ := a
  obtain ⟨t, ht, h⟩ := b
  exact (classify hs ht).mpr (list_injective h).symm

lemma list_of_similar {A B : Mat ι K} (h : Similar A B) {l : List K[X]} (b : HasList B l) :
    HasList A l := by
  obtain ⟨s, hs, rfl⟩ := b
  exact ⟨s, h.trans hs, rfl⟩

lemma list_members {A : Mat ι K} {l : List K[X]} (h : HasList A l) :
    (∀ f ∈ l, f.Monic ∧ 0 < f.natDegree) ∧ l.Pairwise (· ∣ ·) := by
  obtain ⟨s, _, rfl⟩ := h
  constructor
  · intro f hf
    rw [List.mem_ofFn] at hf
    obtain ⟨i, rfl⟩ := hf
    exact ⟨s.monic i, by rw [s.deg]; exact s.pos i⟩
  · rw [List.pairwise_ofFn]
    exact fun i j hij => s.chain i j hij.le

/-- The last member of the list is the minimal polynomial, the product is the characteristic one. -/
lemma list_polys [Nonempty ι] {A : Mat ι K} {l : List K[X]} (h : HasList A l) :
    ∃ init, l = init ++ [minpoly K A] ∧ (init ++ [minpoly K A]).prod = A.charpoly := by
  obtain ⟨s, hs, rfl⟩ := h
  have mat : LinearMap.toMatrix (Pi.basisFun K ι) (Pi.basisFun K ι) A.mulVecLin = A := by
    rw [LinearMap.toMatrix_eq_toMatrix', Matrix.toMatrix'_mulVecLin]
  obtain ⟨d, hd⟩ := (inBasis A.mulVecLin (Pi.basisFun K ι) s).mpr (by rw [mat]; exact hs)
  obtain ⟨⟨j, last, hm⟩, hc⟩ := operatorPolys A.mulVecLin s d hd
  rw [Matrix.minpoly_mulVecLin] at hm
  rw [Matrix.charpoly_mulVecLin] at hc
  obtain ⟨k, d, f, _, _, _, _⟩ := s
  obtain _ | k := k
  · exact j.elim0
  · obtain rfl : j = Fin.last k := le_antisymm (Fin.le_last j) (last _)
    have split : List.ofFn f = List.ofFn (fun i : Fin k => f i.castSucc) ++ [minpoly K A] := by
      rw [List.ofFn_succ', List.concat_eq_append, hm]
    exact ⟨_, split, by rw [← split, List.prod_ofFn, hc]⟩

/-- Step 2, the count of degrees: what may stand before the last member `m` if the size is at most
three. -/
lemma before {n : ℕ} (hn : n ≤ 3) {m : K[X]} (hm : m.Monic) (pos : 0 < m.natDegree)
    {as : List K[X]} (ha : ∀ f ∈ as, f.Monic ∧ 0 < f.natDegree ∧ f ∣ m)
    (deg : (as ++ [m]).prod.natDegree = n) :
    (m.natDegree = n ∧ as = []) ∨ (m.natDegree = 1 ∧ as = List.replicate (n - 1) m) ∨
      (m.natDegree = 2 ∧ n = 3 ∧ as = [as.prod]) := by
  have mp : as.prod.Monic := by
    have := monic_multiset_prod_of_monic (as : Multiset K[X]) id fun f hf => (ha f hf).1
    simpa using this
  have sum : as.prod.natDegree = (as.map natDegree).sum := by
    have := natDegree_multiset_prod_of_monic (as : Multiset K[X]) fun f hf => (ha f hf).1
    simpa using this
  rw [List.prod_append, List.prod_singleton, mp.natDegree_mul hm, sum] at deg
  rcases as with _ | ⟨a, as⟩
  · left; exact ⟨by simpa using deg, rfl⟩
  have a1 := (ha a (by simp)).2.1
  simp only [List.map_cons, List.sum_cons] at deg
  by_cases h1 : m.natDegree = 1
  · right; left
    have all : ∀ f ∈ a :: as, f = m := fun f hf =>
      eq_of_monic_of_dvd_of_natDegree_le (ha f hf).1 hm (ha f hf).2.2 (by
        have := (ha f hf).2.1; omega) |>.symm
    have rep := List.eq_replicate_of_mem all
    refine ⟨h1, ?_⟩
    have s2 : (a.natDegree + (as.map natDegree).sum) = (a :: as).length := by
      rw [← List.sum_cons, ← List.map_cons, rep]
      simp [h1]
    rw [rep]
    congr 1
    omega
  · right; right
    rcases as with _ | ⟨b, as⟩
    · exact ⟨by simp at deg; omega, by simp at deg; omega, by simp⟩
    · have := (ha b (by simp)).2.1
      simp only [List.map_cons, List.sum_cons] at deg
      omega

/-- Step 2: for size at most three the two polynomials determine the list. -/
lemma determined [Nonempty ι] (hn : Fintype.card ι ≤ 3) {A B : Mat ι K} {l l' : List K[X]}
    (a : HasList A l) (b : HasList B l') (hc : A.charpoly = B.charpoly)
    (hm : minpoly K A = minpoly K B) : l = l' := by
  obtain ⟨as, rfl, ca⟩ := list_polys a
  obtain ⟨bs, rfl, cb⟩ := list_polys b
  obtain ⟨ma, da⟩ := list_members a
  obtain ⟨mb, db⟩ := list_members b
  rw [← hm] at cb mb db ⊢
  set m := minpoly K A
  obtain ⟨mon, pos⟩ := ma m (by simp)
  rw [List.pairwise_append] at da db
  have ha : ∀ f ∈ as, f.Monic ∧ 0 < f.natDegree ∧ f ∣ m := fun f hf =>
    ⟨(ma f (by simp [hf])).1, (ma f (by simp [hf])).2, da.2.2 f hf m (by simp)⟩
  have hb : ∀ f ∈ bs, f.Monic ∧ 0 < f.natDegree ∧ f ∣ m := fun f hf =>
    ⟨(mb f (by simp [hf])).1, (mb f (by simp [hf])).2, db.2.2 f hf m (by simp)⟩
  have prod : as.prod = bs.prod := by
    have := ca.trans (hc.trans cb.symm)
    rw [List.prod_append, List.prod_append, List.prod_singleton] at this
    exact mul_right_cancel₀ mon.ne_zero this
  have h1 := before hn mon pos ha (by rw [ca, charpoly_natDegree_eq_dim])
  have h2 := before hn mon pos hb (by rw [cb, ← hc, charpoly_natDegree_eq_dim])
  have eq : as = bs := by
    rcases h1 with ⟨d, e⟩ | ⟨d, e⟩ | ⟨d, n3, e⟩ <;> rcases h2 with ⟨d', e'⟩ | ⟨d', e'⟩ | ⟨d', n3', e'⟩
    · rw [e, e']
    · rw [e, e', ← d, d']; rfl
    · omega
    · rw [e, e', ← d', d]; rfl
    · rw [e, e']
    · omega
    · omega
    · omega
    · rw [e, e', prod]
  rw [eq]

/-- Step 1 for polynomials in the matrices: `h(B) = P⁻¹ h(A) P`. -/
lemma poly_conj (A : Mat ι K) (P : GL ι K) (h : K[X]) :
    aeval (P⁻¹.val * A * P.val) h = P⁻¹.val * aeval A h * P.val := by
  have pp : P.val * P⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have qq : P⁻¹.val * P.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  induction h using Polynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, ← Algebra.commutes, mul_assoc, qq, mul_one]
  | add p q hp hq => rw [map_add, map_add, hp, hq, mul_add, add_mul]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval A), ih, aeval_X, aeval_X]
    calc _ = P⁻¹.val * aeval A (C a * X ^ n) * (P.val * P⁻¹.val) * A * P.val := by
          simp only [mul_assoc]
      _ = _ := by rw [pp, mul_one]; simp only [mul_assoc]

/-- Step 1: similar matrices have the same two polynomials. -/
lemma same_polys (A : Mat ι K) (P : GL ι K) :
    A.charpoly = (P⁻¹.val * A * P.val).charpoly ∧
      minpoly K A = minpoly K (P⁻¹.val * A * P.val) := by
  refine ⟨by rw [coe_units_inv]; exact (charpoly_units_conj' P A).symm, ?_⟩
  have zero (h : K[X]) : aeval (P⁻¹.val * A * P.val) h = 0 ↔ aeval A h = 0 := by
    rw [poly_conj, Units.mul_left_eq_zero, Units.mul_right_eq_zero]
  exact eq_of_monic_of_associated (minpoly.monic A.isIntegral) (minpoly.monic (isIntegral _))
    (associated_of_dvd_dvd (minpoly.dvd K _ ((zero _).mp (minpoly.aeval K _)))
      (minpoly.dvd K _ ((zero _).mpr (minpoly.aeval K _))))

lemma similar_iff (A B : Mat ι K) :
    Similar A B ↔ ∃ P : GL ι K, B = P⁻¹.val * A * P.val := by
  constructor
  · rintro ⟨P, Q, l, r, e⟩
    exact ⟨⟨P, Q, l, r⟩, by
      change B = Q * A * P
      rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, r, Matrix.one_mul]⟩
  · rintro ⟨P, rfl⟩
    refine ⟨P.val, P⁻¹.val, by rw [← Units.val_mul, mul_inv_cancel, Units.val_one],
      by rw [← Units.val_mul, inv_mul_cancel, Units.val_one], ?_⟩
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mul]

/-- lin.canonical.size-three.proof: two matrices of size `n` with `1 ≤ n ≤ 3` over a field are
similar if and only if they have the same characteristic and the same minimal polynomial. -/
theorem sizeThree (n : ℕ) (h1 : 1 ≤ n) (h3 : n ≤ 3) (A B : Matrix (Fin n) (Fin n) K) :
    (∃ P : GL (Fin n) K, B = P⁻¹.val * A * P.val) ↔
      A.charpoly = B.charpoly ∧ minpoly K A = minpoly K B := by
  constructor
  · rintro ⟨P, rfl⟩
    exact same_polys A P
  · rintro ⟨hc, hm⟩
    have : Nonempty (Fin n) := ⟨⟨0, h1⟩⟩
    obtain ⟨l, a, _⟩ := list_unique A
    obtain ⟨l', b, _⟩ := list_unique B
    have eq := determined (by simpa using h3) a b hc hm
    exact (similar_iff A B).mp (similar_of_list a (eq ▸ b))

end Arche.Lessons.Next.LinCanonical.SizeThree
