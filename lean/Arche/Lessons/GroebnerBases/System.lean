import Mathlib

open MvPolynomial MonomialOrder
noncomputable section
namespace Arche.Lessons.GroebnerBases.System

variable {σ K ι : Type*} [Field K] [Fintype ι]
local notation "P" => MvPolynomial σ K
variable (m : MonomialOrder σ) (g : ι → MvPolynomial σ K)
local notation "D" => fun p : P => m.toSyn (m.degree p)

def BasisTest : Prop :=
  ∀ f ∈ Ideal.span (Set.range g), f ≠ 0 → ∃ i, m.degree (g i) ≤ m.degree f

def ZeroRem (f : P) : Prop :=
  ∃ q : ι → P, ∑ i, q i * g i = f ∧ ∀ i, (D) (q i * g i) ≤ (D) f

private def lower (d : m.syn) (hd : 0 < d) : Submodule K P where
  carrier := {f | ∃ q : ι → P, ∑ i, q i * g i = f ∧ ∀ i, (D) (q i * g i) < d}
  zero_mem' := ⟨0, by simp, by simpa using fun _ : ι => hd⟩
  add_mem' := by
    rintro a b ⟨q,rfl,hq⟩ ⟨r,rfl,hr⟩
    refine ⟨fun i => q i + r i, by simp [add_mul, Finset.sum_add_distrib], fun i => ?_⟩
    rw [add_mul]
    exact lt_of_le_of_lt m.degree_add_le (max_lt (hq i) (hr i))
  smul_mem' := by
    rintro c a ⟨q,rfl,hq⟩
    refine ⟨fun i => c • q i, by simp [Finset.smul_sum], fun i => ?_⟩
    rw [smul_mul_assoc]
    exact lt_of_le_of_lt m.degree_smul_le (hq i)

-- Separate the top summands from the tails of their multipliers.
private lemma shrink (d : m.syn) (hd : 0 < d)
    (pairs : ∀ i j, ZeroRem m g (m.sPolynomial (g i) (g j)))
    (q : ι → P) (hq : ∀ i, (D) (q i * g i) ≤ d)
    (hf : (D) (∑ i, q i * g i) < d) :
    ∑ i, q i * g i ∈ lower m g d hd := by
  classical
  let t (i : ι) := if (D) (q i * g i) = d then m.leadingTerm (q i) * g i else 0
  have ht (i) : (D) (t i) = d ∨ t i = 0 := by
    unfold t
    split
    · left
      simpa only [m.degree_leadingTerm_mul] using ‹(D) (q i * g i) = d›
    · exact Or.inr rfl
  let r (i : ι) := if (D) (q i * g i) = d then q i - m.leadingTerm (q i) else q i
  have hr (i) : (D) (r i * g i) < d := by
    by_cases hz : r i * g i = 0
    · simpa [hz] using hd
    have ⟨hn,hg⟩ := mul_ne_zero_iff.mp hz
    unfold r at hn ⊢
    by_cases h : (D) (q i * g i) = d
    · rw [ite_eq_left h] at hn ⊢
      dsimp only at h ⊢
      rw [← h, m.degree_mul_lt_iff_left_lt_of_ne_zero hn hg]
      exact m.degree_sub_leadingTerm_lt_degree (m.degree_ne_zero_of_sub_leadingTerm_ne_zero hn)
    · rw [ite_eq_right h]
      exact lt_of_le_of_ne (hq i) h
  have he : ∑ i, q i * g i = ∑ i, t i + ∑ i, r i * g i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold t r
    split <;> ring
  have hsmall : (D) (∑ i, t i) < d := by
    rw [show ∑ i, t i = ∑ i, q i * g i - ∑ i, r i * g i by rw [he, add_sub_cancel_right]]
    refine lt_of_le_of_lt m.degree_sub_le (max_lt hf (lt_of_le_of_lt m.degree_sum_le ?_))
    exact (Finset.sup_lt_iff hd).mpr fun i _ => hr i
  -- The decomposition fixes one nonzero pivot and cancels against it.
  obtain ⟨c,hc⟩ := m.sPolynomial_decomposition' t (fun i _ => ht i) hsmall
  rw [he, hc]
  refine add_mem (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ ?_) (show ∑ i, r i * g i ∈ lower m g d hd from ⟨r,rfl,hr⟩)
  unfold t
  split <;> split
  case isTrue.isTrue a b =>
    rw [m.sPolynomial_leadingTerm_mul']
    let e := m.degree (g i) ⊔ m.degree (g j)
    let u := m.degree (q i * g i)
    have hu : m.degree (q j * g j) = u := m.toSyn.injective (b.trans a.symm)
    rw [hu, show m.degree (q i * g i) = u from rfl, sup_idem]
    by_cases hs : m.sPolynomial (g i) (g j) = 0
    · simp [hs]
    have hle : e ≤ u := by
      have aux (k) (hk : (D) (q k * g k) = d) : m.degree (g k) ≤ m.degree (q k * g k) := by
        have hn : q k * g k ≠ 0 := fun h => by simp [h, hd.ne] at hk
        rw [m.degree_mul' hn]
        exact le_add_self
      exact sup_le (aux i a) ((aux j b).trans_eq hu)
    obtain ⟨p,hp,hb⟩ := pairs i j
    let l : P := monomial (u - e) (m.leadingCoeff (q i) * m.leadingCoeff (q j))
    refine ⟨fun k => l * p k, by simp_rw [mul_assoc, ← Finset.mul_sum, hp]; rfl, fun k => ?_⟩
    rw [mul_assoc]
    calc
      _ ≤ m.toSyn (m.degree l) + (D) (p k * g k) := m.toSyn_degree_mul_le
      _ < m.toSyn (u - e) + m.toSyn e :=
        add_lt_add_of_le_of_lt (m.degree_monomial_le _) ((hb k).trans_lt (m.degree_sPolynomial_lt_sup_degree hs))
      _ = d := by rw [← map_add, tsub_add_cancel_of_le hle]; exact a
  all_goals simp

private theorem criterion (pairs : ∀ i j, ZeroRem m g (m.sPolynomial (g i) (g j))) :
    BasisTest m g := by
  classical
  intro f hf hn
  let top (q : ι → P) := Finset.univ.sup fun i => (D) (q i * g i)
  -- Minimize the maximum among all representations of this f.
  let A := {d | ∃ q : ι → P, ∑ i, q i * g i = f ∧ top q = d}
  obtain ⟨p,hp⟩ := Ideal.mem_span_range_iff_exists_fun.mp hf
  have ha : A.Nonempty := ⟨_,p,hp,rfl⟩
  let wf : WellFounded ((· < ·) : m.syn → m.syn → Prop) := wellFounded_lt
  obtain ⟨q,hq,he⟩ := wf.min_mem A ha
  have hm : (D) f ≤ top q := by rw [← hq]; exact m.degree_sum_le
  have eq : (D) f = top q := by
    by_contra! h
    have hlt := lt_of_le_of_ne hm h
    have hd : 0 < top q := lt_of_le_of_lt bot_le hlt
    rw [← hq] at hlt
    obtain ⟨r,hr,hb⟩ := shrink m g _ hd pairs q
      (fun i => Finset.le_sup (f := fun i => (D) (q i * g i)) (Finset.mem_univ i)) hlt
    apply wf.not_lt_min A (show top r ∈ A from ⟨r,hr.trans hq,rfl⟩)
    rw [← he]
    exact (Finset.sup_lt_iff hd).mpr fun i _ => hb i
  by_cases hz : (D) f = 0
  · obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hq]; exact hn : ∑ i, q i * g i ≠ 0)
    have hi' : (D) (q i * g i) ≤ top q :=
      Finset.le_sup (f := fun i => (D) (q i * g i)) (Finset.mem_univ i)
    rw [← eq, hz] at hi'
    have hh := m.toSyn.injective ((le_antisymm hi' bot_le).trans hz.symm)
    exact ⟨i, by rw [← hh, m.degree_mul' hi]; exact le_add_self⟩
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra! h
    simp [h] at hq
    exact hn hq.symm
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup _ hne (fun i => (D) (q i * g i))
  have hh := m.toSyn.injective (eq.trans hi)
  have hn' : q i * g i ≠ 0 := fun h => hz (by simp [hh,h])
  exact ⟨i, by rw [hh, m.degree_mul' hn']; exact le_add_self⟩

private lemma ordered [LinearOrder ι]
    (h : ∀ i j, i < j → ZeroRem m g (m.sPolynomial (g i) (g j))) :
    BasisTest m g := by
  apply criterion
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact h i j hij
  · rw [m.sPolynomial_self]
    exact ⟨0, by simp, by simp⟩
  · obtain ⟨q,hq,hb⟩ := h j i hji
    rw [m.sPolynomial_antisymm]
    exact ⟨-q, by simp [← hq], fun k => by simpa using hb k⟩

local notation "A" => MvPolynomial (Fin 2) ℚ
local notation "x" => (X 0 : A)
local notation "y" => (X 1 : A)
local notation "L" => (MonomialOrder.lex : MonomialOrder (Fin 2))
local notation "a" => (C (1/2 : ℚ) : A)
def p : A := a * (y^3 - C 5*y)
def q : A := -(C 5*y^2 - C 4)
def G : Fin 2 → A := ![x+p,y^4+q]
def J : Ideal A := Ideal.span {x^2+y^2-5,x*y-2}

private lemma half : 2*a = 1 := by
  rw [show (2 : A) = C (2 : ℚ) from (map_ofNat _ _).symm,← map_mul]
  norm_num

/-- x.ring.groebner.system.solution, step 1. Both changes of generators. -/
theorem equalIdeals : Ideal.span (Set.range G) = J := by
  let f := x^2+y^2-5
  let b := x*y-2
  have hf : f ∈ J := Ideal.subset_span (by simp [f])
  have hb : b ∈ J := Ideal.subset_span (by simp [b])
  have h1 : x+p = a*(y*f-x*b) := by
    unfold p f b
    simp only [map_ofNat]
    linear_combination -x * half
  have h2 : y^4+q = 2*y*(x+p)-2*b := by
    rw [h1]
    unfold q b f
    simp only [map_ofNat]
    linear_combination -(y*(2*x+y^3-5*y)) * half
  have h3 : b = y*(x+p)-a*(y^4+q) := by
    rw [h2]
    linear_combination (y*(x+p)-b) * half
  have h4 : 4*f = 4*(x-p)*(x+p)+(y^2-5)*(y^4+q) := by
    unfold f p q
    simp only [map_ofNat]
    linear_combination ((2*a+1)*(y^3-5*y)^2) * half
  apply le_antisymm
  · have u : x+p ∈ J := h1.symm ▸ J.mul_mem_left a
        (sub_mem (J.mul_mem_left y hf) (J.mul_mem_left x hb))
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact u
    · change y^4+q ∈ J
      rw [h2]
      exact sub_mem (J.mul_mem_left _ u) (J.mul_mem_left _ hb)
  let B := Ideal.span (Set.range G)
  have u : x+p ∈ B := Ideal.subset_span (Set.mem_range_self (0 : Fin 2))
  have v : y^4+q ∈ B := Ideal.subset_span (Set.mem_range_self (1 : Fin 2))
  have ff : f = a^2*(4*f) := by linear_combination -(2*a+1)*f * half
  apply Ideal.span_le.mpr
  rw [Set.insert_subset_iff,Set.singleton_subset_iff]
  change f ∈ B ∧ b ∈ B
  rw [ff,h4,h3]
  exact ⟨B.mul_mem_left _ (add_mem (B.mul_mem_left _ u) (B.mul_mem_left _ v)),
    sub_mem (B.mul_mem_left _ u) (B.mul_mem_left _ v)⟩

private lemma yp : (L).toSyn ((L).degree p) ≤ (L).toSyn ((L).degree (y^3)) := by
  unfold p
  apply (L).toSyn_degree_mul_le.trans
  rw [(L).degree_C,map_zero,zero_add]
  apply (L).degree_sub_le.trans
  refine sup_le le_rfl ((L).toSyn_degree_mul_le.trans ?_)
  rw [(L).degree_C,map_zero,zero_add,(L).degree_pow,(L).degree_X]
  apply le_of_lt
  rw [lex_lt_iff,Finsupp.Lex.lt_iff]
  exact ⟨1,by intro j hj; fin_cases j <;> norm_num [Finsupp.single_apply] at *,by norm_num [Finsupp.single_apply]⟩

private lemma yq : (L).toSyn ((L).degree q) < (L).toSyn ((L).degree (y^4)) := by
  unfold q
  rw [(L).degree_neg]
  refine lt_of_le_of_lt (L).degree_sub_le (max_lt (lt_of_le_of_lt (L).toSyn_degree_mul_le ?_) ?_)
  · simp only [(L).degree_C,map_zero,zero_add,(L).degree_pow,(L).degree_X,
      lex_lt_iff,Finsupp.Lex.lt_iff]
    exact ⟨1,by intro j hj; fin_cases j <;> norm_num [Finsupp.single_apply] at *,by norm_num [Finsupp.single_apply]⟩
  · rw [(L).degree_C,(L).degree_pow,(L).degree_X,lex_lt_iff,Finsupp.Lex.lt_iff]
    exact ⟨1,by intro j hj; fin_cases j <;> norm_num [Finsupp.single_apply] at *,by norm_num [Finsupp.single_apply]⟩

/-- x.ring.groebner.system.solution, step 2. Lex leading terms and
the single bounded reduction S + q g₁ = p g₂. -/
theorem basis : ∀ f ∈ J, f ≠ 0 → ∃ i, (L).degree (G i) ≤ (L).degree f := by
  rw [← equalIdeals]
  apply ordered L G
  intro i j hij
  have ij : i = 0 ∧ j = 1 := by omega
  obtain ⟨rfl,rfl⟩ := ij
  have big : (L).toSyn ((L).degree (y^4))+(L).toSyn ((L).degree p) < (L).toSyn ((L).degree x) := by
    refine lt_of_le_of_lt (add_le_add le_rfl yp) ?_
    rw [← map_add,(L).degree_pow,(L).degree_pow,(L).degree_X,(L).degree_X,lex_lt_iff,Finsupp.Lex.lt_iff]
    exact ⟨0,by intro j hj; omega,by norm_num [Finsupp.single_apply]⟩
  have small : (L).toSyn ((L).degree p) < (L).toSyn ((L).degree x) :=
    lt_of_le_of_lt (le_add_of_nonneg_left bot_le) big
  change ZeroRem L G ((L).sPolynomial (x+p) (y^4+q))
  have h1 := (L).degree_add_of_lt small
  have h2 := (L).degree_add_of_lt yq
  have hs : (L).sPolynomial (x+p) (y^4+q) = y^4*(x+p)-x*(y^4+q) := by
    rw [(L).sPolynomial_def,h1,h2,(L).leadingCoeff_add_of_lt small,(L).leadingCoeff_add_of_lt yq,
      (L).leadingCoeff_pow,(L).leadingCoeff_X,(L).leadingCoeff_X,one_pow,(L).degree_pow,(L).degree_X,(L).degree_X]
    have e : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ⊔ 4 • Finsupp.single 1 1 =
        Finsupp.single 0 1 + Finsupp.single 1 4 := by
      ext k; fin_cases k <;> norm_num [Finsupp.single_apply]
    rw [e,add_tsub_cancel_left,show (4:ℕ) • (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) =
      Finsupp.single 1 4 by ext k; fin_cases k <;> norm_num [Finsupp.single_apply],
      add_tsub_cancel_right,← X_pow_eq_monomial]
    rfl
  rw [hs]
  have hq : q ≠ 0 := by
    intro h
    have := congrArg (MvPolynomial.eval fun _ : Fin 2 => (0 : ℚ)) h
    norm_num [q] at this
  have hred : (L).toSyn ((L).degree (p*(y^4+q))) < (L).toSyn ((L).degree (q*(x+p))) := by
    apply lt_of_le_of_lt (L).toSyn_degree_mul_le
    have hx : x+p ≠ 0 := by
      intro h
      rw [h,(L).degree_zero,(L).degree_X] at h1
      exact (Finsupp.single_ne_zero.mpr (show (1:ℕ) ≠ 0 by decide)) h1.symm
    rw [(L).degree_mul hq hx,h1,h2,map_add,add_comm]
    exact big.trans_le (le_add_of_nonneg_left bot_le)
  have eq : y^4*(x+p)-x*(y^4+q) = p*(y^4+q) + -(q*(x+p)) := by ring
  rw [eq,add_comm]
  have ht := (L).degree_add_of_lt (g := p*(y^4+q)) (f := -(q*(x+p))) (by rw [(L).degree_neg]; exact hred)
  refine ⟨![-q,p],by simp [Fin.sum_univ_two,G],fun k => ?_⟩
  dsimp only
  rw [ht,(L).degree_neg]
  fin_cases k
  · simp [G]
  · exact hred.le

/-- x.ring.groebner.system.solution, step 3. Factor the eliminant and
recover x for each root, over any characteristic-zero field. -/
theorem solutions {F : Type*} [Field F] [CharZero F] (u v : F) :
    (u^2+v^2 = 5 ∧ u*v = 2) ↔
    (u = 2 ∧ v = 1) ∨ (u = -2 ∧ v = -1) ∨ (u = 1 ∧ v = 2) ∨ (u = -1 ∧ v = -2) := by
  constructor
  · rintro ⟨h,k⟩
    have h1 : 2*u+v^3-5*v = 0 := by linear_combination v*h-u*k
    have h2 : v^4-5*v^2+4 = 0 := by linear_combination v*h1-2*k
    have fac : (v-1)*(v+1)*((v-2)*(v+2)) = 0 := by linear_combination h2
    simp only [mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg] at fac
    rcases fac with (rfl|rfl)|(rfl|rfl) <;> norm_num at h1 ⊢ <;> linear_combination h1/2
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num

/-- x.ring.groebner.system.solution. Change of generators, lex basis and zero set. -/
theorem system :
    Ideal.span (Set.range G) = J ∧
    (∀ f ∈ J, f ≠ 0 → ∃ i, (L).degree (G i) ≤ (L).degree f) ∧
    ∀ u v : ℚ, (u^2+v^2 = 5 ∧ u*v = 2) ↔
    (u = 2 ∧ v = 1) ∨ (u = -2 ∧ v = -1) ∨ (u = 1 ∧ v = 2) ∨ (u = -1 ∧ v = -2) :=
  ⟨equalIdeals,basis,solutions⟩
