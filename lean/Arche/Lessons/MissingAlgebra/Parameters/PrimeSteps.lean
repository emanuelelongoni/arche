import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Tactic

/-! # Chains of radicals as quotients of polynomial rings

Steps 1 and 2 of `fld.parameter.abel-ruffini.proof`. -/

namespace Arche.Lessons.MissingAlgebra.Parameters.PrimeSteps

open Polynomial Set Topology IntermediateField

universe u v

/-- The fields obtained from `K` by adjoining roots of elements in finitely many steps. -/
inductive Radical (K : Type u) {E : Type v} [Field K] [Field E] [Algebra K E] :
    IntermediateField K E → Prop
  | start : Radical K ⊥
  | step {M : IntermediateField K E} (h : Radical K M) (b : E) (q : ℕ) (hq : 1 ≤ q)
      (hb : b ^ q ∈ M) : Radical K (M ⊔ K⟮b⟯)

/-- The same with steps of prime degree: `q` is prime and `Xᵠ - bᵠ` is irreducible. -/
inductive Prime (K : Type u) {E : Type v} [Field K] [Field E] [Algebra K E] :
    IntermediateField K E → Prop
  | start : Prime K ⊥
  | step {M : IntermediateField K E} (h : Prime K M) (b : E) (q : ℕ) (hq : q.Prime)
      (hb : b ^ q ∈ M) (hirr : Irreducible (X ^ q - C (⟨b ^ q, hb⟩ : M))) : Prime K (M ⊔ K⟮b⟯)

section
variable {K : Type u} {E : Type v} [Field K] [Field E] [Algebra K E] [Algebra ℂ K]

/-! ### Step 1. Steps of prime degree -/

omit [Algebra ℂ K] in
theorem adjoin_mem {M : IntermediateField K E} {b : E} (h : b ∈ M) : M ⊔ K⟮b⟯ = M :=
  sup_eq_left.2 (adjoin_simple_le_iff.2 h)

/-- If `Xᵠ - bᵠ` is reducible for a prime `q`, then `b` lies in the smaller field. -/
theorem mem_of_reducible {M : IntermediateField K E} {b : E} {q : ℕ} (hq : q.Prime)
    (hb : b ^ q ∈ M) (h : ¬ Irreducible (X ^ q - C (⟨b ^ q, hb⟩ : M))) : b ∈ M := by
  let f : M[X] := X ^ q - C (⟨b ^ q, hb⟩ : M)
  have hf : f.Monic := monic_X_pow_sub_C _ hq.ne_zero
  have hdeg : f.natDegree = q := natDegree_X_pow_sub_C _
  have hunit : ¬ IsUnit f := fun h => by
    have := natDegree_eq_zero_of_isUnit h; rw [hdeg] at this; exact hq.ne_zero this
  -- a factor `u` of a degree `k` with `0 < k < q`
  obtain ⟨u, w, hu, hw, huw, hu0, hw0⟩ : ∃ u w : M[X], u.Monic ∧ w.Monic ∧ u * w = f ∧
      0 < u.natDegree ∧ 0 < w.natDegree := by
    by_contra! hcon
    refine h ((hf.irreducible_iff_natDegree').2 ⟨fun h1 => hunit (h1 ▸ isUnit_one), ?_⟩)
    intro u w hu hw huw hmem
    have hn : u.natDegree + w.natDegree = q := by rw [← hu.natDegree_mul hw, huw, hdeg]
    rw [Finset.mem_Ioc] at hmem
    have := hcon u w hu hw huw (by
      have : f.natDegree / 2 < q := by rw [hdeg]; exact Nat.div_lt_self hq.pos (by norm_num)
      omega)
    omega
  have hk : u.natDegree < q := by
    have : u.natDegree + w.natDegree = q := by rw [← hu.natDegree_mul hw, huw, hdeg]
    omega
  -- the roots of `Xᵠ - bᵠ` are `ω b` with a complex number `ω`
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I / q)
  have hz : IsPrimitiveRoot z q := Complex.isPrimitiveRoot_exp q hq.ne_zero
  let j : ℂ →+* E := (algebraMap K E).comp (algebraMap ℂ K)
  have hjM (c : ℂ) : j c ∈ M := M.algebraMap_mem _
  have hfac : f.map (algebraMap M E) = ∏ i ∈ Finset.range q, (X - C (j z ^ i * b)) := by
    rw [← X_pow_sub_C_eq_prod (hz.map_of_injective j.injective) hq.pos (a := b ^ q) rfl]
    simp [f]
  have hsplit : (f.map (algebraMap M E)).Splits := by
    rw [hfac]; exact Splits.prod fun i _ => Splits.X_sub_C _
  have hf0 : f.map (algebraMap M E) ≠ 0 := (hf.map _).ne_zero
  have hdvd : u.map (algebraMap M E) ∣ f.map (algebraMap M E) := by
    rw [← huw, Polynomial.map_mul]; exact dvd_mul_right _ _
  have hus : (u.map (algebraMap M E)).Splits := hsplit.of_dvd hf0 hdvd
  -- so the constant coefficient of `u` is `± ω b^k`
  have hroots : ∀ s : Multiset E, s ≤ (f.map (algebraMap M E)).roots →
      ∃ c : ℂ, c ≠ 0 ∧ s.prod = j c * b ^ s.card := by
    intro s
    induction s using Multiset.induction_on with
    | empty => exact fun _ => ⟨1, one_ne_zero, by simp⟩
    | cons r s ih =>
      intro hs
      obtain ⟨c, hc, h1⟩ := ih ((Multiset.le_cons_self s r).trans hs)
      have hr := Multiset.mem_of_le hs (Multiset.mem_cons_self r s)
      rw [mem_roots hf0, hfac, IsRoot.def, eval_prod, Finset.prod_eq_zero_iff] at hr
      obtain ⟨i, -, hi⟩ := hr
      rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
      refine ⟨z ^ i * c, mul_ne_zero (pow_ne_zero _ (hz.ne_zero hq.ne_zero)) hc, ?_⟩
      rw [Multiset.prod_cons, h1, hi, Multiset.card_cons, map_mul, map_pow]; ring
  obtain ⟨c, hc, h1⟩ := hroots _ (roots.le_of_dvd hf0 hdvd)
  have h2 := hus.coeff_zero_eq_prod_roots_of_monic (hu.map _)
  rw [h1, ← hus.natDegree_eq_card_roots, natDegree_map, coeff_map] at h2
  -- hence `b^k` lies in the smaller field
  have hjc : j c ≠ 0 := (map_ne_zero j).2 hc
  have hbk : b ^ u.natDegree ∈ M := by
    have : b ^ u.natDegree =
        (j c)⁻¹ * ((-1) ^ u.natDegree * algebraMap M E (u.coeff 0)) := by
      rw [h2, ← mul_assoc ((-1 : E) ^ _), ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul,
        inv_mul_cancel_left₀ hjc]
    rw [this]
    exact mul_mem (inv_mem (hjM c)) (mul_mem (pow_mem (neg_mem (one_mem M)) _) (u.coeff 0).2)
  -- `k` and `q` are coprime
  by_cases hb0 : b = 0
  · rw [hb0]; exact zero_mem M
  have hcop : Nat.Coprime u.natDegree q :=
    ((Nat.Prime.coprime_iff_not_dvd hq).2 (Nat.not_dvd_of_pos_of_lt hu0 hk)).symm
  have hbez := Nat.gcd_eq_gcd_ab u.natDegree q
  rw [hcop] at hbez
  have : b = (b ^ u.natDegree) ^ Nat.gcdA u.natDegree q * (b ^ q) ^ Nat.gcdB u.natDegree q := by
    rw [← zpow_natCast b, ← zpow_natCast b, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hb0, ← hbez]
    simp
  rw [this]
  exact mul_mem (zpow_mem hbk _) (zpow_mem hb _)

theorem prime_step {M : IntermediateField K E} (h : Prime K M) (n : ℕ) (hn : 1 ≤ n) :
    ∀ b : E, b ^ n ∈ M → Prime K (M ⊔ K⟮b⟯) := by
  induction n using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    intro b hb
    rcases hn.eq_or_lt with rfl | hn1
    · rw [pow_one] at hb; rw [adjoin_mem hb]; exact h
    -- a root of order `q r` is adjoined in two steps, first `b^r` and then `b`
    obtain ⟨q, hq, r, rfl⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    have hr : 1 ≤ r := Nat.pos_of_ne_zero fun h => by simp [h] at hn1
    have hb' : (b ^ r) ^ q ∈ M := by rw [← pow_mul, mul_comm]; exact hb
    have h1 : Prime K (M ⊔ K⟮b ^ r⟯) := by
      by_cases hirr : Irreducible (X ^ q - C (⟨(b ^ r) ^ q, hb'⟩ : M))
      · exact h.step _ q hq hb' hirr
      · rw [adjoin_mem (mem_of_reducible hq hb' hirr)]; exact h
    have h2 := ih r (by nlinarith [hq.two_le]) h1 hr b
      ((le_sup_right : K⟮b ^ r⟯ ≤ _) (mem_adjoin_simple_self K _))
    have h3 : M ⊔ K⟮b ^ r⟯ ⊔ K⟮b⟯ = M ⊔ K⟮b⟯ := by
      rw [sup_assoc, sup_eq_right.2 (adjoin_simple_le_iff.2
        (pow_mem (mem_adjoin_simple_self K b) r))]
    rwa [h3] at h2

/-- One may assume that every step has prime degree. -/
theorem prime_of_radical {M : IntermediateField K E} (h : Radical K M) : Prime K M := by
  induction h with
  | start => exact .start
  | step _ b q hq hb ih => exact prime_step ih q hq b hb

/-! ### Step 2. An identity of polynomials -/

open MvPolynomial (supported aeval)

/-- `H = ∑_{i<m} Sᵢ (Rᵢ^{qᵢ} - Cᵢ)` for some polynomials `Sᵢ`. -/
def Rel (m : ℕ) (q : ℕ → ℕ) (c : ℕ → MvPolynomial ℕ K) (H : MvPolynomial ℕ K) : Prop :=
  ∃ S : ℕ → MvPolynomial ℕ K, H = ∑ i ∈ Finset.range m, S i * (MvPolynomial.X i ^ q i - c i)

omit [Algebra ℂ K] in
theorem Rel.add {m : ℕ} {q : ℕ → ℕ} {c : ℕ → MvPolynomial ℕ K} {G H : MvPolynomial ℕ K}
    (hG : Rel m q c G) (hH : Rel m q c H) : Rel m q c (G + H) := by
  obtain ⟨S, rfl⟩ := hG
  obtain ⟨T, rfl⟩ := hH
  exact ⟨fun i => S i + T i, by simp [add_mul, Finset.sum_add_distrib]⟩

omit [Algebra ℂ K] in
theorem Rel.mul {m : ℕ} {q : ℕ → ℕ} {c : ℕ → MvPolynomial ℕ K} {H : MvPolynomial ℕ K}
    (G : MvPolynomial ℕ K) (hH : Rel m q c H) : Rel m q c (G * H) := by
  obtain ⟨T, rfl⟩ := hH
  exact ⟨fun i => G * T i, by simp [Finset.mul_sum, mul_assoc]⟩

omit [Algebra ℂ K] in
theorem Rel.zero (m : ℕ) (q : ℕ → ℕ) (c : ℕ → MvPolynomial ℕ K) : Rel m q c 0 :=
  ⟨0, by simp⟩

omit [Algebra ℂ K] in
theorem Rel.sum {m : ℕ} {q : ℕ → ℕ} {c : ℕ → MvPolynomial ℕ K} (s : Finset ℕ)
    (G : ℕ → MvPolynomial ℕ K) (h : ∀ k ∈ s, Rel m q c (G k)) : Rel m q c (∑ k ∈ s, G k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Rel.zero m q c
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun k hk => h k (by simp [hk]))

omit [Algebra ℂ K] in
/-- Modulo the relations the exponent of `R_m` can be lowered below `q_m`. -/
theorem lower {m : ℕ} {q : ℕ → ℕ} {c : ℕ → MvPolynomial ℕ K} (hq : 1 ≤ q m)
    (hc : c m ∈ supported K (Iio m)) {H : MvPolynomial ℕ K} (hH : H ∈ supported K (Iio (m + 1))) :
    ∃ h : ℕ → MvPolynomial ℕ K, (∀ k, h k ∈ supported K (Iio m)) ∧
      Rel (m + 1) q c (H - ∑ k ∈ Finset.range (q m), MvPolynomial.X m ^ k * h k) := by
  rw [MvPolynomial.supported_eq_range_rename] at hH
  obtain ⟨G, rfl⟩ := hH
  obtain ⟨r, hr⟩ : ∃ r, q m = r + 1 := ⟨q m - 1, by omega⟩
  rw [hr]
  change ∃ h : ℕ → MvPolynomial ℕ K, _ ∧ Rel (m + 1) q c (MvPolynomial.rename _ G - _)
  induction G using MvPolynomial.induction_on with
  | C a =>
    refine ⟨fun k => if k = 0 then MvPolynomial.C a else 0, fun k => ?_, ?_⟩
    · beta_reduce; split_ifs
      · exact (supported K (Iio m)).algebraMap_mem a
      · exact zero_mem _
    · simpa using Rel.zero _ _ _
  | add G G' ih ih' =>
    obtain ⟨h, h1, h2⟩ := ih
    obtain ⟨h', h1', h2'⟩ := ih'
    refine ⟨fun k => h k + h' k, fun k => add_mem (h1 k) (h1' k), ?_⟩
    convert h2.add h2' using 1
    simp only [map_add, mul_add, Finset.sum_add_distrib]; ring
  | mul_X G i ih =>
    obtain ⟨h, h1, h2⟩ := ih
    have h3 := h2.mul (MvPolynomial.X (i : ℕ))
    rcases (Nat.lt_succ_iff.1 i.2).lt_or_eq with hi | hi
    · refine ⟨fun k => MvPolynomial.X (i : ℕ) * h k, fun k =>
        mul_mem (MvPolynomial.X_mem_supported.2 hi) (h1 k), ?_⟩
      convert h3 using 1
      rw [map_mul, MvPolynomial.rename_X, mul_sub, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun k _ => by ring
    · -- the top term: `R_m^q h ≡ C_m h`
      refine ⟨fun k => if k = 0 then c m * h r else h (k - 1), fun k => ?_, ?_⟩
      · beta_reduce; split_ifs
        · exact mul_mem hc (h1 r)
        · exact h1 _
      have h4 : Rel (m + 1) q c (h r * (MvPolynomial.X m ^ q m - c m)) :=
        ⟨fun i => if i = m then h r else 0, by simp⟩
      convert h3.add h4 using 1
      rw [map_mul, MvPolynomial.rename_X, hi, mul_sub, Finset.mul_sum, Finset.sum_range_succ',
        Finset.sum_range_succ (fun k => _ * (_ * h k)), hr]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, ite_true,
        Nat.add_sub_cancel, pow_zero, one_mul]
      rw [show ∑ k ∈ Finset.range r, MvPolynomial.X m ^ (k + 1) * h k =
        ∑ k ∈ Finset.range r, MvPolynomial.X m * (MvPolynomial.X m ^ k * h k) from
        Finset.sum_congr rfl fun k _ => by ring]
      ring

omit [Algebra ℂ K] in
theorem aeval_agree {m : ℕ} {b b' : ℕ → E} (h : ∀ i < m, b i = b' i) {H : MvPolynomial ℕ K}
    (hH : H ∈ supported K (Iio m)) : aeval b H = aeval b' H :=
  MvPolynomial.eval₂Hom_congr' rfl
    (fun i hi _ => h i (MvPolynomial.mem_supported.1 hH hi)) rfl

omit [Algebra ℂ K] in
/-- The fields of a chain of prime steps are quotients of polynomial rings by the relations
`Rᵢ^{qᵢ} = Cᵢ(R₀, …, R_{i-1})`. -/
theorem presentation {M : IntermediateField K E} (h : Prime K M) :
    ∃ (m : ℕ) (q : ℕ → ℕ) (b : ℕ → E) (c : ℕ → MvPolynomial ℕ K), (∀ i < m, 1 ≤ q i) ∧
      (∀ i < m, c i ∈ supported K (Iio i)) ∧ (∀ i < m, aeval b (c i) = b i ^ q i) ∧
      (∀ y ∈ M, ∃ H ∈ supported K (Iio m), aeval b H = y) ∧
      (∀ H ∈ supported K (Iio m), aeval b H ∈ M) ∧
      ∀ H ∈ supported K (Iio m), aeval b H = 0 → Rel m q c H := by
  induction h with
  | start =>
    refine ⟨0, fun _ => 1, 0, 0, by simp, by simp, by simp, fun y hy => ?_, fun H hH => ?_,
      fun H hH h0 => ?_⟩
    · obtain ⟨z, rfl⟩ := mem_bot.1 hy
      exact ⟨MvPolynomial.C z, (supported K _).algebraMap_mem z, by simp⟩
    · rw [show Iio 0 = (∅ : Set ℕ) by ext; simp, MvPolynomial.supported_empty] at hH
      obtain ⟨z, rfl⟩ := Algebra.mem_bot.1 hH
      exact mem_bot.2 ⟨z, by simp⟩
    · rw [show Iio 0 = (∅ : Set ℕ) by ext; simp, MvPolynomial.supported_empty] at hH
      obtain ⟨z, rfl⟩ := Algebra.mem_bot.1 hH
      have : z = 0 := by simpa using h0
      rw [this, map_zero]; exact Rel.zero _ _ _
  | @step M _ x p hp hx hirr ih =>
    obtain ⟨m, q, b, c, hq, hc, hbc, hsurj, hmem, hker⟩ := ih
    obtain ⟨c₀, hc₀, hcx⟩ := hsurj _ hx
    let q' := Function.update q m p
    let b' := Function.update b m x
    let c' := Function.update c m c₀
    have qm : q' m = p := Function.update_self ..
    have cm : c' m = c₀ := Function.update_self ..
    have bm : b' m = x := Function.update_self ..
    have hagree {H} (hH : H ∈ supported K (Iio m)) : aeval b' H = aeval b H :=
      aeval_agree (fun i hi => Function.update_of_ne hi.ne _ _) hH
    have hrel {H} (hH : Rel m q c H) : Rel (m + 1) q' c' H := by
      obtain ⟨S, rfl⟩ := hH
      refine ⟨fun i => if i < m then S i else 0, ?_⟩
      rw [Finset.sum_range_succ]
      simp only [lt_irrefl, ite_false, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi := Finset.mem_range.1 hi
      simp [hi, q', c', Function.update_of_ne hi.ne]
    have hmono : supported K (Iio m) ≤ supported K (Iio (m + 1)) :=
      MvPolynomial.supported_mono (Iio_subset_Iio (Nat.le_succ m))
    have hXm : (MvPolynomial.X m : MvPolynomial ℕ K) ∈ supported K (Iio (m + 1)) :=
      MvPolynomial.X_mem_supported.2 (Nat.lt_succ_self m)
    have hle : M ≤ M ⊔ K⟮x⟯ := le_sup_left
    have hxM : x ∈ M ⊔ K⟮x⟯ := (le_sup_right : K⟮x⟯ ≤ _) (mem_adjoin_simple_self K x)
    have hmonic : (X ^ p - C (⟨x ^ p, hx⟩ : M)).Monic := monic_X_pow_sub_C _ hp.ne_zero
    have hroot : Polynomial.aeval x (X ^ p - C (⟨x ^ p, hx⟩ : M)) = 0 := by
      simp [IntermediateField.algebraMap_apply]
    have hbc' : ∀ i < m + 1, aeval b' (c' i) = b' i ^ q' i := fun i hi => by
      rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hi | rfl
      · have e1 : c' i = c i := Function.update_of_ne hi.ne _ _
        have e2 : q' i = q i := Function.update_of_ne hi.ne _ _
        have e3 : b' i = b i := Function.update_of_ne hi.ne _ _
        rw [e1, e2, e3, ← hbc i hi]
        exact hagree (MvPolynomial.supported_mono (Iio_subset_Iio hi.le) (hc i hi))
      · rw [cm, bm, qm, ← hcx]; exact hagree hc₀
    refine ⟨m + 1, q', b', c', fun i hi => ?_, fun i hi => ?_, hbc', fun y hy => ?_, fun H hH => ?_,
      fun H hH h0 => ?_⟩
    · rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hi | rfl
      · simpa [q', Function.update_of_ne hi.ne] using hq i hi
      · rw [qm]; exact hp.one_le
    · rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hi | rfl
      · simpa [c', Function.update_of_ne hi.ne] using hc i hi
      · rw [cm]; exact hc₀
    · -- each element is a polynomial in `x`
      have hint : IsIntegral M x := ⟨_, hmonic, by rw [← Polynomial.aeval_def]; exact hroot⟩
      have hy' : y ∈ (M⟮x⟯).toSubalgebra := by
        rw [← restrictScalars_adjoin_eq_sup] at hy; exact hy
      rw [adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
        Algebra.adjoin_singleton_eq_range_aeval] at hy'
      obtain ⟨g, rfl⟩ := hy'
      choose G hG hG' using fun k => hsurj _ (g.coeff k).2
      refine ⟨∑ k ∈ Finset.range (g.natDegree + 1), G k * MvPolynomial.X m ^ k,
        sum_mem fun k _ => mul_mem (hmono (hG k)) (pow_mem hXm k), ?_⟩
      change _ = Polynomial.aeval x g
      rw [map_sum, Polynomial.aeval_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_pow, MvPolynomial.aeval_X, bm, hagree (hG k), hG' k]; rfl
    · have : supported K (Iio (m + 1)) ≤ (M ⊔ K⟮x⟯).toSubalgebra.comap (MvPolynomial.aeval b') := by
        refine Algebra.adjoin_le ?_
        rintro _ ⟨i, hi, rfl⟩
        change MvPolynomial.aeval b' (MvPolynomial.X i) ∈ M ⊔ K⟮x⟯
        rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hi | rfl
        · have hX : (MvPolynomial.X i : MvPolynomial ℕ K) ∈ supported K (Iio m) :=
            MvPolynomial.X_mem_supported.2 hi
          rw [hagree hX]; exact hle (hmem _ hX)
        · rw [MvPolynomial.aeval_X, bm]; exact hxM
      exact this hH
    · obtain ⟨h, h1, h2⟩ := lower (q := q') (c := c') (by rw [qm]; exact hp.one_le)
        (by rw [cm]; exact hc₀) hH
      rw [qm] at h2
      -- the values of the `h k` are the coefficients of a relation of degree `< p` for `x`
      let g : M[X] := ∑ k ∈ Finset.range p, C (⟨_, hmem _ (h1 k)⟩ : M) * X ^ k
      have hg0 : Polynomial.aeval x g = 0 := by
        obtain ⟨S, hS⟩ := h2
        have h3 := congrArg (MvPolynomial.aeval b') hS
        rw [map_sub, h0, zero_sub, map_sum, map_sum,
          Finset.sum_eq_zero (s := Finset.range (m + 1)) fun i hi => by
            rw [map_mul, map_sub, map_pow, MvPolynomial.aeval_X,
              hbc' i (Finset.mem_range.1 hi), sub_self, mul_zero], neg_eq_zero] at h3
        rw [← h3, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, map_mul, map_pow, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
          MvPolynomial.aeval_X, bm, hagree (h1 k), mul_comm]; rfl
      have hmin : minpoly M x = X ^ p - C (⟨x ^ p, hx⟩ : M) :=
        (minpoly.eq_of_irreducible_of_monic hirr hroot hmonic).symm
      have hgdeg : g.degree < (minpoly M x).degree := by
        rw [hmin, degree_X_pow_sub_C hp.pos]
        exact (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe p)).2
          fun k hk => (degree_C_mul_X_pow_le _ _).trans_lt
            (WithBot.coe_lt_coe.2 (Finset.mem_range.1 hk)))
      have hg : g = 0 := by
        by_contra hne
        exact absurd (minpoly.degree_le_of_ne_zero M x hne hg0) (not_le.2 hgdeg)
      have hz : ∀ k ∈ Finset.range p, Rel (m + 1) q' c' (MvPolynomial.X m ^ k * h k) := by
        intro k hk
        refine (hrel (hker _ (h1 k) ?_)).mul _
        have := congrArg (fun r => r.coeff k) hg
        simp only [g, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, hk, ite_true, coeff_zero] at this
        exact congrArg Subtype.val this
      have := h2.add (Rel.sum _ _ hz)
      rwa [sub_add_cancel] at this

end

end Arche.Lessons.MissingAlgebra.Parameters.PrimeSteps
