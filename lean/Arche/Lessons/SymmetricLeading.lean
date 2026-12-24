import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Algebra.Field.ULift
import Mathlib.Order.Interval.Finset.Fin

open MvPolynomial
set_option autoImplicit false
namespace Arche.SymmetricLeading
universe u
variable {n : ℕ}

/-- fld.symm.lex-order -/
def Before (a b : Fin n →₀ ℕ) : Prop := ∃ i, (∀ j, j < i → a j = b j) ∧ a i < b i

/-- fld.symm.elementary -/
noncomputable def elementary (R : Type u) [CommRing R] (n k : ℕ) : MvPolynomial (Fin n) R :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ S, X i

/-- fld.symm.elementary, marked exponent. -/
noncomputable def tail (e : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => ∑ j ∈ Finset.Ici i, e j

/-- fld.symm.elementary, product of powers. -/
noncomputable def monomialIn (R : Type u) [CommRing R] (e : Fin n →₀ ℕ) : MvPolynomial (Fin n) R :=
  ∏ k : Fin n, elementary R n (k + 1) ^ e k

/-- fld.symm.cancel-one-term -/
noncomputable def steps (a : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => if h : i.1 + 1 < n then a i - a ⟨i + 1, h⟩ else a i

/-- fld.symm.largest-marked-term -/
noncomputable def substitute (R : Type u) [CommRing R] (p : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  aeval (fun k : Fin n => elementary R n (k + 1)) p

/-- fld.symm.elementary, invariance. -/
def Symmetric {R : Type u} [CommRing R] (p : MvPolynomial (Fin n) R) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), rename σ p = p

/-- fld.symm.elementary, the marked monomial. -/
theorem marked_monomial (R : Type u) [CommRing R] (e : Fin n →₀ ℕ) :
    ∏ k : Fin n, (∏ i ∈ Finset.Iic k, X i) ^ e k = monomial (tail e) (1 : R) := by
  rw [monic_monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
  have init (k : Fin n) : Finset.Iic k = Finset.univ.filter (· ≤ k) := by ext; simp
  simp_rw [← Finset.prod_pow, init, Finset.prod_filter]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  have finalSet : Finset.Ici i = Finset.univ.filter (i ≤ ·) := by ext; simp
  change _ = X i ^ (∑ k ∈ Finset.Ici i, e k)
  rw [finalSet, ← Finset.prod_filter, Finset.prod_pow_eq_pow_sum]

/-- fld.symm.lex-total and fld.symm.lex-total.proof -/
theorem lex_total :
    (∀ a : Fin n →₀ ℕ, ¬ Before a a) ∧
    (∀ a b c : Fin n →₀ ℕ, Before a b → Before b c → Before a c) ∧
    (∀ a b : Fin n →₀ ℕ, a = b ∨ Before a b ∨ Before b a) ∧
    (∀ S : Finset (Fin n →₀ ℕ), S.Nonempty → ∃! a, a ∈ S ∧ ∀ b ∈ S, b = a ∨ Before b a) := by
  classical
  -- fld.symm.lex-total.proof step 1
  have irreflexive (a : Fin n →₀ ℕ) : ¬ Before a a := by
    rintro ⟨i, _, h⟩
    exact lt_irrefl _ h
  -- fld.symm.lex-total.proof step 2
  have transitive (a b c : Fin n →₀ ℕ) (h : Before a b) (g : Before b c) : Before a c := by
    obtain ⟨i, hi, ai⟩ := h
    obtain ⟨k, hk, bk⟩ := g
    refine ⟨min i k, fun j hj => (hi j (lt_min_iff.mp hj).1).trans (hk j (lt_min_iff.mp hj).2), ?_⟩
    rcases lt_trichotomy i k with l | rfl | l
    · rwa [min_eq_left l.le, ← hk i l]
    · rw [min_self]
      exact ai.trans bk
    · rwa [min_eq_right l.le, hi k l]
  -- fld.symm.lex-total.proof step 3
  have compare (a b : Fin n →₀ ℕ) : a = b ∨ Before a b ∨ Before b a := by
    by_cases h : a = b
    · exact .inl h
    let D := Finset.univ.filter fun i => a i ≠ b i
    have d : D.Nonempty := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp (show (⇑a) ≠ (⇑b) from fun he => h (DFunLike.coe_injective he))
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let i := D.min' d
    have first (j) (hj : j < i) : a j = b j := by
      by_contra ne
      exact hj.not_ge (D.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne⟩))
    rcases lt_or_gt_of_ne (Finset.mem_filter.mp (D.min'_mem d)).2 with l | l
    · exact .inr (.inl ⟨i, first, l⟩)
    · exact .inr (.inr ⟨i, fun j hj => (first j hj).symm, l⟩)
  -- fld.symm.lex-total.proof step 4
  have largest (S : Finset (Fin n →₀ ℕ)) (hs : S.Nonempty) :
      ∃ a ∈ S, ∀ b ∈ S, b = a ∨ Before b a := by
    induction S using Finset.induction_on with
    | empty => simp at hs
    | @insert b S hb ih =>
      by_cases h : S.Nonempty
      · obtain ⟨a, ha, top⟩ := ih h
        rcases compare b a with eq | l | l
        · exact (hb (eq.symm ▸ ha)).elim
        · refine ⟨a, Finset.mem_insert_of_mem ha, fun x hx => ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact .inr l
          · exact top x hx
        · refine ⟨b, Finset.mem_insert_self .., fun x hx => ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact .inl rfl
          rcases top x hx with rfl | hx'
          · exact .inr l
          · exact .inr (transitive _ _ _ hx' l)
      · rw [Finset.not_nonempty_iff_eq_empty.mp h]
        simp
  refine ⟨irreflexive, transitive, compare, fun S hs => ?_⟩
  obtain ⟨a, ha, top⟩ := largest S hs
  refine ⟨a, ⟨ha, top⟩, fun b hb => ?_⟩
  exact (top b hb.1).resolve_right fun l => (hb.2 a ha).elim
    (fun eq => irreflexive b (eq ▸ l)) (fun g => irreflexive b (transitive _ _ _ l g))


-- fld.symm.leading-exponent.proof step 1, separate subsets containing zero.
private lemma elementary_succ (R : Type u) [CommRing R] (n k : ℕ) :
    elementary R (n+1) (k+1) = X 0 * rename Fin.succ (elementary R n k) +
      rename Fin.succ (elementary R n (k+1)) := by
  let f : Fin n ↪ Fin (n+1) := ⟨Fin.succ, Fin.succ_injective n⟩
  let U := Finset.univ.map f
  have hz : 0 ∉ U := by simp [U, f]
  have no (m : ℕ) (S) (h : S ∈ U.powersetCard m) : 0 ∉ S :=
    fun z => hz ((Finset.mem_powersetCard.mp h).1 z)
  have dis : Disjoint (U.powersetCard (k+1)) ((U.powersetCard k).image (insert 0)) := by
    refine Finset.disjoint_left.mpr fun S hs ht => ?_
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp ht
    exact no _ _ hs (Finset.mem_insert_self ..)
  have inj : Set.InjOn (insert 0) (↑(U.powersetCard k) : Set (Finset (Fin (n+1)))) := by
    intro S hs T ht eq
    simpa [Finset.erase_insert (no _ S hs), Finset.erase_insert (no _ T ht)] using
      congrArg (fun A : Finset (Fin (n+1)) => A.erase 0) eq
  have shift (m : ℕ) : (∑ S ∈ U.powersetCard m, ∏ i ∈ S, (X i : MvPolynomial _ R)) =
      rename Fin.succ (elementary R n m) := by
    rw [show U = Finset.univ.map f from rfl, Finset.powersetCard_map, Finset.sum_map,
      elementary, map_sum]
    apply Finset.sum_congr rfl
    intro S _
    change (∏ i ∈ S.map f, X i) = _
    rw [Finset.prod_map, map_prod]
    simp [f]
  unfold elementary at shift ⊢
  rw [Fin.univ_succ, Finset.cons_eq_insert, Finset.powersetCard_succ_insert hz,
    Finset.sum_union dis, Finset.sum_image inj, shift, add_comm (rename _ _), ← shift k, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun S h => Finset.prod_insert (no _ S h)

-- fld.symm.leading-exponent.proof step 1, the same recursion in the first variable.
private lemma elementary_image (R : Type u) [CommRing R] (n k : ℕ) :
    MvPolynomial.finSuccEquiv R n (elementary R (n+1) (k+1)) =
      Polynomial.X * Polynomial.C (elementary R n k) + Polynomial.C (elementary R n (k+1)) := by
  rw [elementary_succ, map_add, map_mul, finSuccEquiv_X_zero]
  simp only [elementary, map_sum, map_prod, rename_X, finSuccEquiv_X_succ]

-- fld.symm.leading-exponent.proof step 2
private lemma top_power (R : Type u) [CommRing R] (e : Fin (n+1) →₀ ℕ) :
    (MvPolynomial.finSuccEquiv R n (monomialIn R e)).natDegree ≤ ∑ k, e k ∧
    (MvPolynomial.finSuccEquiv R n (monomialIn R e)).coeff (∑ k, e k) =
      monomialIn R (Finsupp.tail e) := by
  let P (k : Fin (n+1)) := MvPolynomial.finSuccEquiv R n (elementary R (n+1) (k+1))
  have linear (k) : (P k).natDegree ≤ 1 ∧ (P k).coeff 1 = elementary R n k.val := by
    unfold P
    rw [elementary_image]
    constructor
    · apply Polynomial.natDegree_add_le_of_degree_le
      · exact Polynomial.natDegree_mul_le.trans (by simp [Polynomial.natDegree_X_le])
      · simp
    · simp
  have product (S : Finset (Fin (n+1))) :
      (∏ k ∈ S, P k ^ e k).natDegree ≤ ∑ k ∈ S, e k ∧
      (∏ k ∈ S, P k ^ e k).coeff (∑ k ∈ S, e k) =
        ∏ k ∈ S, elementary R n k.val ^ e k := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert k S hk ih =>
      have bound : (P k ^ e k).natDegree ≤ e k :=
        Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (e k) (linear k).1)
      rw [Finset.prod_insert hk, Finset.sum_insert hk, Finset.prod_insert hk]
      refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add bound ih.1), ?_⟩
      rw [Polynomial.coeff_mul_add_eq_of_natDegree_le bound ih.1, ih.2]
      have h := Polynomial.coeff_pow_of_natDegree_le (m := e k) (linear k).1
      rw [Nat.mul_one, (linear k).2] at h
      rw [h]
  rw [monomialIn, map_prod]
  simp only [map_pow]
  refine ⟨(product Finset.univ).1, (product Finset.univ).2.trans ?_⟩
  rw [Fin.prod_univ_succ]
  have unit : elementary R n 0 = 1 := by simp [elementary]
  simp [unit, monomialIn, Finsupp.tail_apply]

-- fld.symm.leading-exponent.proof step 3
private lemma tail_succ (e : Fin (n+1) →₀ ℕ) :
    tail e = Finsupp.cons (∑ k, e k) (tail (Finsupp.tail e)) := by
  ext i
  have filt (m : ℕ) (j : Fin m) : Finset.Ici j = Finset.univ.filter (j ≤ ·) := by ext; simp
  cases i using Fin.cases with
  | zero => simp [tail, filt, Finset.sum_filter]
  | succ i =>
    rw [Finsupp.cons_succ]
    change (∑ j ∈ Finset.Ici i.succ, e j) = ∑ j ∈ Finset.Ici i, e j.succ
    simp only [filt, Finset.sum_filter]
    rw [Fin.sum_univ_succ]
    simp

/-- fld.symm.leading-exponent.proof step 4, both conclusions of fld.symm.leading-exponent. -/
theorem leading_exponent (R : Type u) [CommRing R] (e : Fin n →₀ ℕ) :
    (monomialIn R e).coeff (tail e) = 1 ∧
    ∀ a, (monomialIn R e).coeff a ≠ 0 → a = tail e ∨ Before a (tail e) := by
  induction n with
  | zero =>
    have empty (x : Fin 0 →₀ ℕ) : x = 0 := by ext i; exact Fin.elim0 i
    exact ⟨by rw [empty (tail e)]; simp [monomialIn], fun a _ => .inl ((empty a).trans (empty _).symm)⟩
  | succ n ih =>
    let N := ∑ k, e k
    obtain ⟨bound, top⟩ := top_power R e
    obtain ⟨one, maximal⟩ := ih e.tail
    rw [tail_succ]
    constructor
    · rw [← finSuccEquiv_coeff_coeff, top, one]
    intro a ha
    have occ : ((MvPolynomial.finSuccEquiv R n (monomialIn R e)).coeff (a 0)).coeff a.tail ≠ 0 := by
      rwa [finSuccEquiv_coeff_coeff, Finsupp.cons_tail]
    have le : a 0 ≤ N := by
      by_contra! h
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (bound.trans_lt h)] at occ
      exact occ rfl
    rcases le.eq_or_lt with eq | lt
    · rw [eq, top] at occ
      rcases maximal _ occ with same | ⟨i, hi, l⟩
      · left
        rw [← same, show (∑ k, e k) = a 0 from eq.symm, Finsupp.cons_tail]
      · refine .inr ⟨i.succ, ?_, by rw [Finsupp.cons_succ]; exact l⟩
        intro j
        cases j using Fin.cases with
        | zero => intro _; rw [Finsupp.cons_zero]; exact eq
        | succ j =>
          intro hj
          rw [Finsupp.cons_succ]
          exact hi j (Fin.succ_lt_succ_iff.mp hj)
    · exact .inr ⟨0, fun j hj => (Fin.not_lt_zero j hj).elim, by rw [Finsupp.cons_zero]; exact lt⟩

/-- fld.symm.symmetric-leading-is-decreasing -/
theorem symmetric_decreasing {R : Type u} [CommRing R] (p : MvPolynomial (Fin n) R) (hp : Symmetric p)
    (a : Fin n →₀ ℕ) (ha : p.coeff a ≠ 0) (top : ∀ b, p.coeff b ≠ 0 → b = a ∨ Before b a) :
    ∀ i j, i < j → a j ≤ a i := by
  intro i j ij
  by_contra! h
  -- fld.symm.symmetric-leading-is-decreasing.proof step 1
  let σ := Equiv.swap i j
  let b := Finsupp.mapDomain σ a
  have swap : (rename σ p).coeff b = p.coeff a := coeff_rename_mapDomain σ σ.injective p a
  -- fld.symm.symmetric-leading-is-decreasing.proof step 2
  have occurs : p.coeff b ≠ 0 := by rw [hp σ] at swap; rwa [swap]
  -- fld.symm.symmetric-leading-is-decreasing.proof step 3
  have later : Before a b := by
    refine ⟨i, ?_, ?_⟩
    · intro k hk
      simp [b, Finsupp.mapDomain_equiv_apply, σ,
        Equiv.swap_apply_of_ne_of_ne hk.ne (hk.trans ij).ne]
    · simpa [b, Finsupp.mapDomain_equiv_apply, σ] using h
  rcases top b occurs with eq | l
  · exact lex_total.1 a (eq ▸ later)
  · exact lex_total.1 a (lex_total.2.1 _ _ _ later l)

-- fld.symm.cancel-one-term.proof step 1 and fld.symm.largest-marked-term.proof step 1.
private lemma tail_entry (e : Fin n →₀ ℕ) (i : Fin n) :
    tail e i = e i + if h : i.val + 1 < n then tail e ⟨i.val + 1, h⟩ else 0 := by
  change (∑ j ∈ Finset.Ici i, e j) = _
  split
  next h =>
    let j : Fin n := ⟨i.val + 1, h⟩
    have eq : Finset.Ici i = insert i (Finset.Ici j) := by
      ext k
      simp only [Finset.mem_Ici, Finset.mem_insert]
      change i.val ≤ k.val ↔ k = i ∨ i.val + 1 ≤ k.val
      omega
    rw [eq, Finset.sum_insert (by simp only [Finset.mem_Ici]; exact Nat.not_succ_le_self i.val)]
    rfl
  next h =>
    have eq : Finset.Ici i = {i} := by
      ext k
      simp only [Finset.mem_Ici, Finset.mem_singleton]
      omega
    rw [eq, Finset.sum_singleton, add_zero]

/-- fld.symm.cancel-one-term -/
theorem cancel_one_term {R : Type u} [CommRing R] (p : MvPolynomial (Fin n) R) (hp : Symmetric p)
    (a : Fin n →₀ ℕ) (ha : p.coeff a ≠ 0) (top : ∀ b, p.coeff b ≠ 0 → b = a ∨ Before b a) :
    (∀ (i : Fin n) (h : i.1 + 1 < n), a ⟨i + 1, h⟩ ≤ a i) ∧ tail (steps a) = a ∧
    Symmetric (p - C (p.coeff a) * monomialIn R (steps a)) ∧
    (p - C (p.coeff a) * monomialIn R (steps a)).coeff a = 0 ∧
    ∀ b, (p - C (p.coeff a) * monomialIn R (steps a)).coeff b ≠ 0 → Before b a := by
  -- fld.symm.cancel-one-term.proof step 1
  have dec (i : Fin n) (h : i.1 + 1 < n) : a ⟨i + 1, h⟩ ≤ a i :=
    symmetric_decreasing p hp a ha top i _ (Nat.lt_succ_self i.val)
  have fit : tail (steps a) = a := by
    ext i
    induction i using WellFounded.induction (measure (fun j : Fin n => n - j.val)).wf with
    | h i ih =>
      rw [tail_entry]
      change (if h : i.val + 1 < n then a i - a ⟨i.val + 1, h⟩ else a i) + _ = _
      by_cases h : i.val + 1 < n
      · rw [dite_eq_left h, dite_eq_left h, ih ⟨i.val + 1, h⟩ (by change n - (i.val + 1) < n - i.val; omega),
          Nat.sub_add_cancel (dec i h)]
      · rw [dite_eq_right h, dite_eq_right h, add_zero]
  let q := p - C (p.coeff a) * monomialIn R (steps a)
  -- fld.symm.cancel-one-term.proof step 2
  have symmetric : Symmetric q := by
    intro σ
    have perm (k : ℕ) : rename σ (elementary R n k) = elementary R n k := by
      have univ : Finset.univ.map σ.toEmbedding = Finset.univ := by ext; simp
      unfold elementary
      rw [map_sum]
      conv => rhs; rw [← univ, Finset.powersetCard_map, Finset.sum_map]
      apply Finset.sum_congr rfl
      intro S _
      change _ = ∏ i ∈ S.map σ.toEmbedding, X i
      simp [Finset.prod_map]
    simp only [q, map_sub, hp σ, map_mul, rename_C, monomialIn, map_prod, map_pow, perm]
  -- fld.symm.cancel-one-term.proof step 3
  obtain ⟨one, maximal⟩ := leading_exponent R (steps a)
  rw [fit] at one maximal
  have cancel : q.coeff a = 0 := by simp [q, coeff_C_mul, one]
  -- fld.symm.cancel-one-term.proof step 4
  have smaller (b) (hb : q.coeff b ≠ 0) : Before b a := by
    have occurs : p.coeff b ≠ 0 ∨ (monomialIn R (steps a)).coeff b ≠ 0 := by
      by_contra! h
      exact hb (by simp [q, coeff_C_mul, h.1, h.2])
    exact (occurs.elim (top b) (maximal b)).resolve_left fun eq => hb (eq.symm ▸ cancel)
  exact ⟨dec, fit, symmetric, cancel, smaller⟩

/-- fld.symm.lex-total.proof step 5, including the empty exponent. -/
theorem leading_exists (R : Type u) [CommRing R] :
    (∀ p : MvPolynomial (Fin n) R, p ≠ 0 →
      ∃! a, p.coeff a ≠ 0 ∧ ∀ b, p.coeff b ≠ 0 → b = a ∨ Before b a) ∧
    ∀ p : MvPolynomial (Fin 0) R, p = C (p.coeff 0) := by
  constructor
  · intro p hp
    simpa only [mem_support_iff] using lex_total.2.2.2 p.support (support_nonempty.mpr hp)
  · intro p
    ext a
    rw [show a = 0 by ext i; exact Fin.elim0 i]
    simp

/-- fld.symm.cancel-one-term.proof step 5, the remainder and the constant case. -/
theorem cancel_outcome {R : Type u} [CommRing R] (p : MvPolynomial (Fin n) R) (hp : Symmetric p)
    (a : Fin n →₀ ℕ) (ha : p.coeff a ≠ 0) (top : ∀ b, p.coeff b ≠ 0 → b = a ∨ Before b a) :
    let q := p - C (p.coeff a) * monomialIn R (steps a)
    (q = 0 ∨ q ≠ 0 ∧ Symmetric q ∧
      ∃! b, (q.coeff b ≠ 0 ∧ ∀ d, q.coeff d ≠ 0 → d = b ∨ Before d b) ∧ Before b a) ∧
    (∀ c : R, p = C c → c ≠ 0 → a = 0 ∧ steps a = 0 ∧ q = 0) := by
  intro q
  obtain ⟨_, _, symm, _, smaller⟩ := cancel_one_term p hp a ha top
  constructor
  · by_cases h : q = 0
    · exact .inl h
    obtain ⟨b, hb, uniq⟩ := (leading_exists R).1 q h
    exact .inr ⟨h, symm, b, ⟨hb, smaller b hb.1⟩, fun d hd => uniq d hd.1⟩
  · intro c hc _
    have az : a = 0 := by
      by_contra ne
      exact ha (by simp [hc, coeff_C, ne])
    have ez : steps a = 0 := by ext i; simp [steps, az]
    exact ⟨az, ez, by unfold q; rw [ez]; simp [az, hc, monomialIn]⟩

/-- fld.symm.leading-exponent.proof step 5, one subset for each labelled copy. -/
abbrev Selection (e : Fin n →₀ ℕ) :=
  (k : Fin n) → Fin (e k) → {S : Finset (Fin n) // S.card = k.val + 1}

/-- fld.symm.leading-exponent.proof step 5, count incidences across all copies. -/
noncomputable def Selection.exponent {e : Fin n →₀ ℕ} (f : Selection e) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => ∑ k, ∑ c, if i ∈ (f k c).val then 1 else 0

/-- fld.symm.leading-exponent.proof step 5, expansion over ℤ and its unique marked choice. -/
theorem selected_once (e : Fin n →₀ ℕ) :
    (∀ a, (monomialIn ℤ e).coeff a =
      ((Finset.univ.filter fun f : Selection e => f.exponent = a).card : ℤ)) ∧
    (∃! f : Selection e, f.exponent = tail e) ∧
    Selection.exponent (e := e) (fun k _ => ⟨Finset.Iic k, Fin.card_Iic k⟩) = tail e := by
  let term (S : Finset (Fin n)) : MvPolynomial (Fin n) ℤ := ∏ i ∈ S, X i
  have copies (k : Fin n) : elementary ℤ n (k.val + 1) ^ e k =
      ∑ g : Fin (e k) → {S : Finset (Fin n) // S.card = k.val + 1},
        ∏ c, term (g c).val := by
    rw [← Fintype.prod_sum (fun (_ : Fin (e k)) (S : {S : Finset (Fin n) // S.card = k.val + 1}) =>
      term S.val), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact congrArg (· ^ e k) (Finset.sum_subtype _ (by intro S; simp) term)
  have contribution (f : Selection e) :
      ∏ k, ∏ c, term (f k c).val = monomial f.exponent 1 := by
    have splitTerm (S : Finset (Fin n)) :
        term S = ∏ i : Fin n, if i ∈ S then X i else 1 := by
      rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [monic_monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
    have incidence (i : Fin n) : f.exponent i = ∑ k, ∑ c,
        if i ∈ (f k c).val then 1 else 0 := rfl
    have indicator (i : Fin n) (p : Prop) [Decidable p] :
        (X i : MvPolynomial _ ℤ) ^ (if p then 1 else 0 : ℕ) = if p then X i else 1 := by
      split <;> simp
    simp_rw [splitTerm, incidence, ← Finset.prod_pow_eq_pow_sum, indicator]
    conv => rhs; rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun _ _ => Finset.prod_comm
  have count (a) : (monomialIn ℤ e).coeff a =
      ((Finset.univ.filter fun f : Selection e => f.exponent = a).card : ℤ) := by
    unfold monomialIn
    simp_rw [copies]
    rw [Fintype.prod_sum, coeff_sum]
    simp_rw [contribution, coeff_monomial, eq_comm (a := a)]
    exact Finset.sum_boole _ _
  have one := (count (tail e)).symm.trans (leading_exponent ℤ e).1
  obtain ⟨f, hf⟩ := Finset.card_eq_one.mp (show
      (Finset.univ.filter fun f : Selection e => f.exponent = tail e).card = 1 by
    exact_mod_cast one)
  have unique (g : Selection e) : g.exponent = tail e ↔ g = f := by
    simpa using Finset.ext_iff.mp hf g
  refine ⟨count, ⟨f, (unique f).mpr rfl, fun g => (unique g).mp⟩, ?_⟩
  ext i
  have finalSet : Finset.Ici i = Finset.univ.filter (i ≤ ·) := by ext; simp
  simp [Selection.exponent, tail, finalSet, Finset.sum_filter]

/-- fld.symm.every-marked-term-survives -/
def EveryMarkedTermSurvives : Prop :=
  ∀ (F : Type u) [Field F] (n : ℕ) (p : MvPolynomial (Fin n) F) (e : Fin n →₀ ℕ),
    p.coeff e ≠ 0 → (substitute F p).coeff (tail e) ≠ 0

/-- fld.symm.every-marked-term-survives.witness -/
theorem marked_term_cancels :
    (∀ (F : Type u) [Field F], (2 : F) ≠ 0 →
      let p : MvPolynomial (Fin 2) F := X 0 ^ 2 - C 2 * X 1
      let e : Fin 2 →₀ ℕ := Finsupp.single 1 1
      p.coeff e = -2 ∧ p.coeff e ≠ 0 ∧ tail e = Finsupp.single 0 1 + Finsupp.single 1 1 ∧
      substitute F p = X 0 ^ 2 + X 1 ^ 2 ∧ (substitute F p).coeff (tail e) = 0) ∧
    ¬ EveryMarkedTermSurvives.{u} := by
  have exampleField : (∀ (F : Type u) [Field F], (2 : F) ≠ 0 →
      let p : MvPolynomial (Fin 2) F := X 0 ^ 2 - C 2 * X 1
      let e : Fin 2 →₀ ℕ := Finsupp.single 1 1
      p.coeff e = -2 ∧ p.coeff e ≠ 0 ∧ tail e = Finsupp.single 0 1 + Finsupp.single 1 1 ∧
      substitute F p = X 0 ^ 2 + X 1 ^ 2 ∧ (substitute F p).coeff (tail e) = 0) := by
    intro F _ two
    let p : MvPolynomial (Fin 2) F := X 0 ^ 2 - C 2 * X 1
    let e : Fin 2 →₀ ℕ := Finsupp.single 1 1
    let t : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    -- fld.symm.every-marked-term-survives.witness step 1
    have hypothesis : p.coeff e = -2 ∧ p.coeff e ≠ 0 ∧ tail e = t := by
      have ne : Finsupp.single (0 : Fin 2) 2 ≠ e := by
        intro h
        have h0 := DFunLike.congr_fun h 0
        simp [e] at h0
      have c : p.coeff e = -2 := by
        unfold p
        simp [coeff_C_mul, coeff_X_pow, ne.symm, coeff_X, show Finsupp.single (1 : Fin 2) 1 = e from rfl]
      refine ⟨c, by rw [c]; exact neg_ne_zero.mpr two, ?_⟩
      ext i
      have filt : Finset.Ici i = Finset.univ.filter (i ≤ ·) := by ext; simp
      change (∑ j ∈ Finset.Ici i, e j) = t i
      rw [filt, Finset.sum_filter, Fin.sum_univ_two]
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [e, t]
    -- fld.symm.every-marked-term-survives.witness step 2
    have substitution : substitute F p = X 0 ^ 2 + X 1 ^ 2 := by
      have s1 : elementary F 2 1 = X 0 + X 1 := by
        rw [elementary, Finset.powersetCard_one, Finset.sum_map]
        simp [Fin.sum_univ_two]
      have s2 : elementary F 2 2 = X 0 * X 1 := by
        have h := Finset.powersetCard_self (Finset.univ : Finset (Fin 2))
        simp at h
        simp [elementary, h, Fin.prod_univ_two]
      simp only [substitute, p, map_sub, map_pow, map_mul, aeval_X, aeval_C]
      change elementary F 2 1 ^ 2 - C 2 * elementary F 2 2 = _
      rw [s1, s2, map_ofNat]
      ring
    -- fld.symm.every-marked-term-survives.witness step 3
    have fails : (substitute F p).coeff (tail e) = 0 := by
      have ne (i : Fin 2) : Finsupp.single i 2 ≠ t := by
        intro h
        have h0 := DFunLike.congr_fun h 0
        simp [t, Finsupp.single_apply] at h0
        split at h0 <;> contradiction
      simp [substitution, hypothesis.2.2, coeff_X_pow, (ne 0).symm, (ne 1).symm]
    exact ⟨hypothesis.1, hypothesis.2.1, hypothesis.2.2, substitution, fails⟩
  -- fld.symm.every-marked-term-survives.witness step 3, lift ℚ to the requested universe.
  refine ⟨exampleField, ?_⟩
  intro h
  have two : (2 : ULift.{u} ℚ) ≠ 0 := by
    intro eq
    have bad : (2 : ℚ) = 0 := congrArg ULift.down eq
    exact two_ne_zero bad
  obtain ⟨_, occ, _, _, zero⟩ := exampleField (ULift.{u} ℚ) two
  exact h _ 2 _ _ occ zero

/-- fld.symm.largest-marked-term, including algebraic independence. -/
theorem largest_marked_term (R : Type u) [CommRing R] (n : ℕ) :
    (∀ p : MvPolynomial (Fin n) R, p ≠ 0 → ∃ m : Fin n →₀ ℕ, p.coeff m ≠ 0 ∧
      (∀ f, p.coeff f ≠ 0 → f = m ∨ Before (tail f) (tail m)) ∧
      (∀ e, p.coeff e ≠ 0 → (∀ f, p.coeff f ≠ 0 → f = e ∨ Before (tail f) (tail e)) → e = m) ∧
      (substitute R p).coeff (tail m) = p.coeff m ∧
      (∀ a, (substitute R p).coeff a ≠ 0 → a = tail m ∨ Before a (tail m)) ∧
      substitute R p ≠ 0) ∧
    AlgebraicIndependent R (fun k : Fin n => elementary R n (k + 1)) := by
  classical
  -- fld.symm.largest-marked-term.proof step 1
  have injective : Function.Injective (tail (n := n)) := by
    have recover (e : Fin n →₀ ℕ) : steps (tail e) = e := by
      ext i
      change (if h : i.val + 1 < n then tail e i - tail e ⟨i.val + 1, h⟩ else tail e i) = e i
      rw [tail_entry e i]
      split <;> simp
    exact Function.LeftInverse.injective recover
  have result (p : MvPolynomial (Fin n) R) (hp : p ≠ 0) :
      ∃ m : Fin n →₀ ℕ, p.coeff m ≠ 0 ∧
      (∀ f, p.coeff f ≠ 0 → f = m ∨ Before (tail f) (tail m)) ∧
      (∀ e, p.coeff e ≠ 0 → (∀ f, p.coeff f ≠ 0 → f = e ∨ Before (tail f) (tail e)) → e = m) ∧
      (substitute R p).coeff (tail m) = p.coeff m ∧
      (∀ a, (substitute R p).coeff a ≠ 0 → a = tail m ∨ Before a (tail m)) ∧
      substitute R p ≠ 0 := by
    -- fld.symm.largest-marked-term.proof step 2
    have choose : ∃! m, p.coeff m ≠ 0 ∧
        ∀ f, p.coeff f ≠ 0 → f = m ∨ Before (tail f) (tail m) := by
      have hs : p.support.Nonempty := Finset.ne_empty_iff_nonempty.mp (by simpa using hp)
      obtain ⟨t, ⟨ht, maxT⟩, unique⟩ := lex_total.2.2.2 (p.support.image tail) (hs.image tail)
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp ht
      refine ⟨m, ⟨mem_support_iff.mp hm, fun f hf =>
        (maxT _ (Finset.mem_image_of_mem tail (mem_support_iff.mpr hf))).imp_left
          (fun eq => injective eq)⟩, ?_⟩
      intro f hf
      apply injective
      apply unique
      refine ⟨Finset.mem_image_of_mem tail (mem_support_iff.mpr hf.1), ?_⟩
      intro t ht
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp ht
      exact (hf.2 g (mem_support_iff.mp hg)).imp_left (congrArg tail)
    obtain ⟨m, ⟨hm, top⟩, unique⟩ := choose
    -- fld.symm.largest-marked-term.proof step 3
    have below (e) (he : p.coeff e ≠ 0) (ne : e ≠ m) :
        (monomialIn R e).coeff (tail m) = 0 ∧
        ∀ a, (monomialIn R e).coeff a ≠ 0 → Before a (tail m) := by
      have l := (top e he).resolve_left ne
      have strict (a) (ha : (monomialIn R e).coeff a ≠ 0) : Before a (tail m) := by
        rcases (leading_exponent R e).2 a ha with rfl | lt
        · exact l
        · exact lex_total.2.1 _ _ _ lt l
      exact ⟨Classical.byContradiction fun h => lex_total.1 _ (strict _ h), strict⟩
    -- fld.symm.largest-marked-term.proof step 4
    have sum : substitute R p = ∑ e ∈ p.support, C (p.coeff e) * monomialIn R e := by
      unfold substitute
      conv => lhs; arg 2; rw [p.as_sum]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro e _
      rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
      rfl
    have atMark : (substitute R p).coeff (tail m) = p.coeff m := by
      rw [sum, coeff_sum, Finset.sum_eq_single_of_mem m (mem_support_iff.mpr hm)]
      · rw [coeff_C_mul, (leading_exponent R m).1, mul_one]
      · intro e he ne
        rw [coeff_C_mul, (below e (mem_support_iff.mp he) ne).1, mul_zero]
    have maximal (a) (ha : (substitute R p).coeff a ≠ 0) : a = tail m ∨ Before a (tail m) := by
      rw [sum, coeff_sum] at ha
      obtain ⟨e, he, occ⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
      rw [coeff_C_mul] at occ
      have h : (monomialIn R e).coeff a ≠ 0 := right_ne_zero_of_mul occ
      by_cases eq : e = m
      · subst e
        exact (leading_exponent R m).2 a h
      · exact .inr ((below e (mem_support_iff.mp he) eq).2 a h)
    -- fld.symm.largest-marked-term.proof step 5
    have conclude : substitute R p ≠ 0 := by
      intro eq
      rw [eq] at atMark
      exact hm atMark.symm
    exact ⟨m, hm, top, fun e he largest => unique e ⟨he, largest⟩, atMark, maximal, conclude⟩
  -- fld.symm.largest-marked-term.proof step 5, no nontrivial relation.
  refine ⟨result, algebraicIndependent_iff.mpr ?_⟩
  intro p h
  by_contra hp
  obtain ⟨_, _, _, _, _, _, ne⟩ := result p hp
  exact ne h

end Arche.SymmetricLeading
