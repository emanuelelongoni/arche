import Mathlib
namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Cyclic
noncomputable section
open Topology Set

def eta (n : ℕ) := Complex.exp (2 * Real.pi * Complex.I / n)

def invariants (n : ℕ) (p : ℂ × ℂ) : ℂ × ℂ × ℂ := (p.1^n,p.2^n,p.1*p.2)

abbrev Surface (n : ℕ) := {q : ℂ × ℂ × ℂ // q.1*q.2.1 = q.2.2^n}

def project (n : ℕ) : C(ℂ × ℂ, Surface n) where
  toFun p := ⟨invariants n p, (mul_pow _ _ _).symm⟩
  continuous_toFun := by unfold invariants; fun_prop

def related (n : ℕ) (p q : ℂ × ℂ) :=
  ∃ i < n, q = (eta n ^ i * p.1, (eta n ^ i)⁻¹ * p.2)

lemma roots (n : ℕ) (hn : 2 ≤ n) : IsPrimitiveRoot (eta n) n :=
  Complex.isPrimitiveRoot_exp n (by omega)

lemma fibres (n : ℕ) (hn : 2 ≤ n) (p q : ℂ × ℂ) :
    related n p q ↔ project n p = project n q := by
  have he := roots n hn
  have : NeZero n := ⟨by omega⟩
  obtain ⟨s,t⟩ := p
  obtain ⟨u,v⟩ := q
  change _ ↔ (⟨(s^n,t^n,s*t),_⟩ : Surface n) = ⟨(u^n,v^n,u*v),_⟩
  rw [Subtype.ext_iff,Prod.mk.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨i,_,h⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    have e : (eta n ^ i)^n = 1 := by rw [← pow_mul,mul_comm,pow_mul,he.pow_eq_one,one_pow]
    have ne : eta n ^ i ≠ 0 := by unfold eta; exact pow_ne_zero i (Complex.exp_ne_zero _)
    dsimp
    rw [mul_pow,e,one_mul,mul_pow,inv_pow,e,inv_one,one_mul]
    exact ⟨rfl,rfl,by field_simp⟩
  · rintro ⟨a,b,c⟩
    by_cases h : s = 0
    · subst s
      rw [zero_pow (by omega : n ≠ 0)] at a
      obtain rfl : u = 0 := eq_zero_of_pow_eq_zero a.symm
      by_cases ht : t = 0
      · subst t
        rw [zero_pow (by omega : n ≠ 0)] at b
        obtain rfl : v = 0 := eq_zero_of_pow_eq_zero b.symm
        exact ⟨0,by omega,by simp⟩
      have hv : v ≠ 0 := fun h => pow_ne_zero n ht (b.trans (by simp [h,show n ≠ 0 by omega]))
      obtain ⟨i,hi,e⟩ := he.eq_pow_of_pow_eq_one
        (show (t/v)^n = 1 by rw [div_pow,b,div_self (pow_ne_zero _ hv)])
      exact ⟨i,hi,by dsimp; rw [e]; field_simp; simp⟩
    have hu : u ≠ 0 := fun hh => pow_ne_zero n h (a.trans (by simp [hh,show n ≠ 0 by omega]))
    obtain ⟨i,hi,e⟩ := he.eq_pow_of_pow_eq_one
      (show (u/s)^n = 1 by rw [div_pow,a,div_self (pow_ne_zero _ hu)])
    refine ⟨i,hi,Prod.ext ?_ ?_⟩
    · dsimp; rw [e,div_mul_cancel₀ _ h]
    · dsimp; rw [e]; field_simp; linear_combination -c

def orbitRel (n : ℕ) (hn : 2 ≤ n) : Setoid (ℂ × ℂ) where
  r := related n
  iseqv := by
    refine ⟨?_,?_,?_⟩
    · intro p; rw [fibres n hn]
    · intro p q; rw [fibres n hn,fibres n hn]; exact Eq.symm
    · intro p q r; rw [fibres n hn,fibres n hn,fibres n hn]; exact Eq.trans

lemma onto (n : ℕ) (hn : 2 ≤ n) : Function.Surjective (project n) := by
  rintro ⟨⟨a,b,c⟩,h⟩
  change a*b = c^n at h
  obtain ⟨s,rfl⟩ := IsAlgClosed.exists_pow_nat_eq a (show 0 < n by omega)
  by_cases hs : s = 0
  · subst s
    rw [zero_pow (by omega : n ≠ 0),zero_mul] at h
    obtain rfl : c = 0 := eq_zero_of_pow_eq_zero h.symm
    obtain ⟨t,rfl⟩ := IsAlgClosed.exists_pow_nat_eq b (show 0 < n by omega)
    exact ⟨(0,t),Subtype.ext (by change ((0:ℂ)^n,t^n,0*t) = _; simp)⟩
  refine ⟨(s,c/s),Subtype.ext ?_⟩
  change (s^n,(c/s)^n,s*(c/s)) = (s^n,b,c)
  rw [div_pow,← h]
  field_simp

set_option maxHeartbeats 800000 in
lemma proper (n : ℕ) (hn : 2 ≤ n) : IsProperMap (project n) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨(project n).continuous, ?_⟩
  intro K hK
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (continuous_subtypeVal.continuousOn)
  refine Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨hK.isClosed.preimage (project n).continuous, isBounded_iff_forall_norm_le.mpr ?_⟩
  have bound (z : ℂ) (h : ‖z^n‖ ≤ C) : ‖z‖ ≤ max 1 C := by
    rw [norm_pow] at h
    rcases le_total ‖z‖ 1 with a|a
    · exact le_max_of_le_left a
    · exact le_max_of_le_right ((le_self_pow₀ a (by omega : n ≠ 0)).trans h)
  refine ⟨max 1 C,fun p hp => ?_⟩
  have b : ‖invariants n p‖ ≤ C := hC _ hp
  simp only [invariants,Prod.norm_def,max_le_iff] at b
  rw [Prod.norm_def]
  exact max_le (bound p.1 b.1) (bound p.2 b.2.1)

theorem orbitModel (n : ℕ) (hn : 2 ≤ n) :
    ∃ H : Quotient (orbitRel n hn) ≃ₜ Surface n,
      ∀ p : ℂ × ℂ, (H (Quotient.mk _ p)).val = invariants n p := by
  have hm := (proper n hn).isClosedMap.isQuotientMap (project n).continuous (onto n hn)
  let e : Quotient (orbitRel n hn) ≃ₜ Quotient (Setoid.ker (project n)) :=
    Homeomorph.Quotient.congr (Homeomorph.refl _) (fibres n hn)
  exact ⟨e.trans hm.homeomorph, fun _ => rfl⟩


def mono (a b : ℕ) (s t : ℂ) := s^a * t^b

lemma congruent (n : ℕ) (hn : 2 ≤ n) (a b : ℕ) :
    eta n ^ a = eta n ^ b ↔ (n : ℤ) ∣ (a:ℤ) - b := by
  have he := roots n hn
  rw [← Nat.modEq_iff_dvd, Nat.ModEq]
  have r (i : ℕ) : eta n ^ (i%n) = eta n ^ i := by
    conv_rhs => rw [← Nat.mod_add_div i n,pow_add,pow_mul,he.pow_eq_one,one_pow,mul_one]
  rw [← r a,← r b]
  exact ⟨fun h => he.pow_inj (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h.symm,
    fun h => congrArg (eta n ^ ·) h.symm⟩

lemma monomialInvariant (n : ℕ) (hn : 2 ≤ n) (a b : ℕ) :
    (∀ s t : ℂ, mono a b (eta n*s) ((eta n)⁻¹*t) = mono a b s t) ↔
      (n : ℤ) ∣ (a:ℤ) - b := by
  have nz : eta n ^ b ≠ 0 := pow_ne_zero b (Complex.exp_ne_zero _)
  rw [← congruent n hn a b]
  constructor
  · intro h
    simpa [mono,inv_pow,← div_eq_mul_inv,div_eq_iff nz] using h 1 1
  · intro h s t
    rw [mono,mono,mul_pow,mul_pow,inv_pow,h]
    field_simp

def order (n k a b : ℕ) := ((n-k)*a+k*b)/n

lemma scaledOrder {n a b : ℕ} (_hn : 2 ≤ n) (hab : (n : ℤ) ∣ (a:ℤ)-b)
    {k : ℕ} (hk : k ≤ n) : n * order n k a b = (n-k)*a+k*b := by
  apply Nat.mul_div_cancel'
  rw [← Int.natCast_dvd_natCast]
  push_cast [Nat.cast_sub hk]
  obtain ⟨t,ht⟩ := hab
  exact ⟨(a:ℤ)-k*t, by linear_combination -(k:ℤ)*ht⟩

lemma chart_eqs {n a b k : ℕ} (hn : 2 ≤ n) (hk : k < n) (hab : (n : ℤ) ∣ (a:ℤ)-b) :
    (k+1)*order n k a b = a + k*order n (k+1) a b ∧
    (n-k)*order n (k+1) a b = b + (n-k-1)*order n k a b := by
  have h := scaledOrder hn hab hk.le
  have h' := scaledOrder hn hab hk
  have hsub : n-k = n-k-1+1 := by omega
  have plus : n-k+k = n := by omega
  rw [show n-(k+1) = n-k-1 by omega] at h'
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < n)
    rw [mul_left_comm n, h,mul_add n,mul_left_comm n k,h']
    rw [hsub] at plus ⊢
    simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel]
    conv_rhs => lhs; lhs; rw [← plus]
    ring
  · apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < n)
    rw [mul_left_comm n,h',mul_add n,mul_left_comm n (n-k-1),h]
    rw [hsub] at plus ⊢
    simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel]
    conv_rhs => lhs; lhs; rw [← plus]
    ring



/-- The chart k here is U_(k+1), with boundary divisors E_k and E_(k+1). -/
def coordinates (n k : ℕ) (s t : ℂ) := (s^(k+1)/t^(n-k-1),t^(n-k)/s^k)

lemma substitute {n a b k : ℕ} (hn : 2 ≤ n) (hk : k < n) (hab : (n : ℤ) ∣ (a:ℤ)-b)
    (s t : ℂ) (hs : s ≠ 0) (ht : t ≠ 0) :
    mono (order n k a b) (order n (k+1) a b) (coordinates n k s t).1 (coordinates n k s t).2 =
      mono a b s t := by
  obtain ⟨e,f⟩ := chart_eqs hn hk hab
  simp only [mono,coordinates,div_pow, ← pow_mul,e,f]
  rw [pow_add,pow_add]
  field_simp

open MvPolynomial
abbrev Form := MvPolynomial (Fin 2) ℂ
abbrev Degree := Fin 2 →₀ ℕ
def invariant (n : ℕ) (F : Form) :=
  ∀ s t : ℂ, eval ![eta n*s,(eta n)⁻¹*t] F = eval ![s,t] F

lemma evalMono (x : Fin 2 → ℂ) (m : Degree) (z : ℂ) :
    eval x (monomial m z) = z * mono (m 0) (m 1) (x 0) (x 1) := by
  rw [eval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]
  rfl

lemma support_congruent {n : ℕ} (hn : 2 ≤ n) {F : Form} (hf : invariant n F)
    {m : Degree} (hm : m ∈ F.support) : (n : ℤ) ∣ (m 0 : ℤ) - m 1 := by
  let w := fun d : Degree => eta n ^ (d 0) * (eta n ^ (d 1))⁻¹
  have fixed : (∑ d ∈ F.support, monomial d (F.coeff d * w d)) = F := by
    apply MvPolynomial.funext
    intro x
    have e : ![x 0,x 1] = x := by funext i; fin_cases i <;> rfl
    conv_rhs => rw [← e,← hf, F.as_sum]
    rw [map_sum,map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [evalMono,evalMono]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,mono,mul_pow,inv_pow,w]
    ring
  have eq := congrArg (fun P : Form => P.coeff m) fixed
  rw [coeff_sum,Finset.sum_eq_single_of_mem m hm] at eq
  · rw [coeff_monomial,ite_eq_left rfl] at eq
    have hw : w m = 1 := mul_left_cancel₀ (mem_support_iff.mp hm) (eq.trans (mul_one _).symm)
    rw [← congruent n hn]
    exact (div_eq_one_iff_eq (pow_ne_zero _ (Complex.exp_ne_zero _))).mp
      (by rw [div_eq_mul_inv];exact hw)
  · intro j _ ne; rw [coeff_monomial,ite_eq_right ne.symm]

def exps (n k : ℕ) (m : Degree) : Degree :=
  Finsupp.equivFunOnFinite.symm ![order n k (m 0) (m 1),order n (k+1) (m 0) (m 1)]

def pull (n k : ℕ) (F : Form) : Form :=
  ∑ m ∈ F.support, monomial (exps n k m) (F.coeff m)

lemma pull_eval {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) {F : Form} (hf : invariant n F)
    (s t : ℂ) (hs : s ≠ 0) (ht : t ≠ 0) :
    eval ![(coordinates n k s t).1,(coordinates n k s t).2] (pull n k F) =
      eval ![s,t] F := by
  conv_rhs => rw [F.as_sum]
  rw [pull,map_sum,map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [evalMono,evalMono]
  exact congrArg (F.coeff d * ·) (substitute hn hk (support_congruent hn hf hd) s t hs ht)



lemma distinct {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) {F : Form} (hf : invariant n F) :
    Set.InjOn (exps n k) (F.support : Set Degree) := by
  intro u hu v hv e
  have a : order n k (u 0) (u 1) = order n k (v 0) (v 1) := congrArg (fun d : Degree => d 0) e
  have b : order n (k+1) (u 0) (u 1) = order n (k+1) (v 0) (v 1) := congrArg (fun d : Degree => d 1) e
  have h := chart_eqs hn hk (support_congruent hn hf hu)
  have g := chart_eqs hn hk (support_congruent hn hf hv)
  rw [a,b] at h
  ext i
  fin_cases i
  · exact Nat.add_right_cancel (h.1.symm.trans g.1)
  · exact Nat.add_right_cancel (h.2.symm.trans g.2)

lemma no_cancel {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) {F : Form} (hf : invariant n F)
    {m : Degree} (hm : m ∈ F.support) :
    (pull n k F).coeff (exps n k m) = F.coeff m := by
  rw [pull,coeff_sum,Finset.sum_eq_single_of_mem m hm,coeff_monomial,ite_eq_left rfl]
  intro j hj ne
  rw [coeff_monomial, ite_eq_right (fun e => ne (distinct hn hk hf hj hm e.symm))]

def HasOrder (P : Form) (i : Fin 2) (d : ℕ) :=
  X i ^ d ∣ P ∧ ¬ X i ^ (d+1) ∣ P

lemma multiplicity {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) {F : Form}
    (hf : invariant n F) (ne : F ≠ 0) (i : Fin 2) :
    ∃ m ∈ F.support, HasOrder (pull n k F) i ((exps n k m) i) ∧
      ∀ j ∈ F.support, (exps n k m) i ≤ (exps n k j) i := by
  obtain ⟨m,hm,least⟩ := Finset.exists_min_image F.support (fun d => exps n k d i)
    (Finset.ne_empty_iff_nonempty.mp (mt support_eq_empty.mp ne))
  refine ⟨m,hm,⟨?_,?_⟩,least⟩
  · unfold pull
    apply Finset.dvd_sum
    intro j hj
    have le : Finsupp.single i (exps n k m i) ≤ exps n k j := Finsupp.single_le_iff.mpr (least j hj)
    let w := Finsupp.single i (exps n k m i)
    refine ⟨monomial (exps n k j - w) (F.coeff j),?_⟩
    rw [X_pow_eq_monomial,monomial_mul_monomial,one_mul,add_tsub_cancel_of_le le]
  · rintro ⟨P,hP⟩
    have c := no_cancel hn hk hf hm
    rw [hP,X_pow_eq_monomial,coeff_monomial_mul',ite_eq_right (by rw [Finsupp.single_le_iff];omega)] at c
    exact mem_support_iff.mp hm c.symm

