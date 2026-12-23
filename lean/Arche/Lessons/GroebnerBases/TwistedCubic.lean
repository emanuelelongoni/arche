import Mathlib

open MvPolynomial MonomialOrder
noncomputable section
namespace Arche.Lessons.GroebnerBases.TwistedCubic
section Criterion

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

end Criterion

section Graded

attribute [local instance] MvPolynomial.gradedAlgebra
open scoped Classical
variable {σ K : Type*} [Field K] [Fintype σ]
local notation "E" => σ →₀ ℕ
local notation "P" => MvPolynomial σ K
variable (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ K))

def leads : Set (σ →₀ ℕ) := {a | ∃ f ∈ I, f ≠ 0 ∧ m.degree f = a}

def standard (t : ℕ) : Finset (σ →₀ ℕ) :=
  (Finset.univ.finsuppAntidiag t).filter fun a => a ∉ leads m I

lemma mem_std {a : E} {t : ℕ} : a ∈ standard m I t ↔ a.degree = t ∧ a ∉ leads m I := by
  rw [standard,Finset.mem_filter,Finset.mem_finsuppAntidiag']
  simp [Finsupp.degree_apply,Finsupp.sum]

def part (t : ℕ) :=
  (I.restrictScalars K).comap (homogeneousSubmodule σ K t).subtype

def H (t : ℕ) := Module.finrank K ((homogeneousSubmodule σ K t) ⧸ part I t)

omit [Fintype σ] in
private lemma lower_degree (f g : P) (h : m.degree g = m.degree f)
    (hc : f.coeff (m.degree f) = g.coeff (m.degree f)) (hn : f-g ≠ 0) :
    m.toSyn (m.degree (f-g)) < m.toSyn (m.degree f) := by
  refine lt_of_le_of_ne (m.degree_sub_le.trans (by simp [h])) ?_
  intro he
  have ha := m.degree_mem_support hn
  rw [m.toSyn.injective he,mem_support_iff,AddMonoidAlgebra.coeff_sub,sub_apply,hc,sub_self] at ha
  contradiction

/-- Auxiliary dimension formula for x.ring.groebner.twisted-cubic.solution. The standard monomials in
degree t are independent and span by descent on the leading exponent. -/
theorem count (hi : I.IsHomogeneous (homogeneousSubmodule σ K)) (t : ℕ) :
    H I t = (standard m I t).card := by
  let U := homogeneousSubmodule σ K t
  let Q := (part I t).mkQ
  let v (i : standard m I t) : U :=
    ⟨monomial i.val 1, isHomogeneous_monomial _ ((mem_std m I).mp i.property).1⟩
  have lift (a : E) (ha : a.degree = t) (h : a ∈ leads m I) :
      ∃ g : U, g.val ∈ I ∧ g.val ≠ 0 ∧ m.degree g.val = a := by
    obtain ⟨f,hf,hn,rfl⟩ := h
    let p := homogeneousComponent t f
    have mem : m.degree f ∈ p.support := by
      simpa [p,mem_support_iff,coeff_homogeneousComponent,ha] using m.degree_mem_support hn
    refine ⟨⟨p,homogeneousComponent_mem _ _⟩, homogeneousComponent_mem_of_mem hi hf t,
      fun h => by change p = 0 at h; simp [h] at mem, ?_⟩
    apply m.toSyn.injective
    refine le_antisymm (m.degree_le_iff.mpr fun b hb => m.le_degree ?_) (m.le_degree mem)
    change b ∈ p.support at hb
    rw [mem_support_iff] at hb
    unfold p at hb
    rw [coeff_homogeneousComponent] at hb
    split at hb
    · exact mem_support_iff.mpr hb
    · contradiction
  have lin : LinearIndependent K (fun i => Q (v i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let p := ∑ i, c i • v i
    have hp : p.val ∈ I := by
      change p ∈ part I t
      apply Submodule.Quotient.mk_eq_zero _ |>.mp
      change Q p = 0
      simpa [p,map_sum] using hc
    have cf (a : E) : p.val.coeff a =
        ∑ i : standard m I t, if i.val = a then c i else 0 := by
      simp [p,v,coeff_monomial,eq_comm]
    have hz : p.val = 0 := by
      by_contra hn
      have hl : m.degree p.val ∈ leads m I := ⟨_,hp,hn,rfl⟩
      have bad := mem_support_iff.mp (m.degree_mem_support hn)
      rw [cf] at bad
      exact bad (Finset.sum_eq_zero fun i _ => ite_eq_right (fun h : i.val = m.degree p.val =>
        ((mem_std m I).mp i.property).2 (h.symm ▸ hl)))
    intro i
    have h := cf i.val
    simp [hz] at h
    exact h.symm
  let W := Submodule.span K (Set.range fun i => Q (v i))
  have span (p : U) : Q p ∈ W := by
    induction p using WellFounded.induction
        (InvImage.wf (fun p : U => m.toSyn (m.degree p.val)) wellFounded_lt) with
    | h p ih =>
      by_cases hn : p.val = 0
      · rw [show p = 0 from Subtype.ext hn,map_zero]; exact W.zero_mem
      let a := m.degree p.val
      have ha : a.degree = t := by
        have h := (mem_homogeneousSubmodule _ _).mp p.property
        rw [Finsupp.degree_eq_weight_one]
        exact h (mem_support_iff.mp (m.degree_mem_support hn))
      have pivot : ∃ g : U, Q g ∈ W ∧ g.val ≠ 0 ∧ m.degree g.val = a := by
        by_cases h : a ∈ leads m I
        · obtain ⟨g,hg,hz,he⟩ := lift a ha h
          have hq : Q g = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hg
          exact ⟨g,hq.symm ▸ W.zero_mem,hz,he⟩
        let i : standard m I t := ⟨a,(mem_std m I).mpr ⟨ha,h⟩⟩
        exact ⟨v i,Submodule.subset_span (Set.mem_range_self i),by simp [v],
          by simp [v,m.degree_monomial,i]⟩
      obtain ⟨g,hg,hz,he⟩ := pivot
      have cg := mem_support_iff.mp (m.degree_mem_support hz)
      rw [he] at cg
      have cp := mem_support_iff.mp (m.degree_mem_support hn)
      let c := p.val.coeff a / g.val.coeff a
      have cn : c ≠ 0 := div_ne_zero cp cg
      have rem : Q (p-c • g) ∈ W := by
        by_cases z : (p-c • g).val = 0
        · rw [show p-c • g = 0 from Subtype.ext z,map_zero]; exact W.zero_mem
        apply ih
        apply lower_degree m p.val (c • g.val) _ _ z
        · rw [m.degree_smul_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero cn)]
          exact he
        · rw [AddMonoidAlgebra.coeff_smul,smul_apply,smul_eq_mul]
          exact (div_mul_cancel₀ _ cg).symm
      rw [map_sub,map_smul] at rem
      exact (sub_add_cancel (Q p) (c • Q g)) ▸ W.add_mem rem (W.smul_mem c hg)
  have gen : ⊤ ≤ W := by
    intro x _
    obtain ⟨p,rfl⟩ := Submodule.Quotient.mk_surjective (part I t) x
    exact span p
  exact (Module.finrank_eq_card_basis (Module.Basis.mk lin gen)).trans (Fintype.card_coe _)

omit [Fintype σ] in
lemma upward {a b : E} (ha : a ∈ leads m I) (h : a ≤ b) : b ∈ leads m I := by
  obtain ⟨f,hf,hn,rfl⟩ := ha
  have nz : monomial (b - m.degree f) (1 : K) ≠ 0 := by simp
  refine ⟨_,I.mul_mem_left _ hf,mul_ne_zero nz hn,?_⟩
  rw [m.degree_mul nz hn,m.degree_monomial]
  simp [tsub_add_cancel_of_le h]

end Graded

local notation "L" => (MonomialOrder.degLex : MonomialOrder (Fin 4))
local notation "e" => (fun i : Fin 4 => Finsupp.single i (1 : ℕ))

def family (K : Type*) [Field K] : Fin 3 → MvPolynomial (Fin 4) K :=
  ![X 0*X 2-X 1^2,X 0*X 3-X 1*X 2,X 1*X 3-X 2^2]

private lemma heads (K : Type*) [Field K] :
    let G := family K
    (L).degree (G 0) = e 0 + e 2 ∧ (L).degree (G 1) = e 0 + e 3 ∧
    (L).degree (G 2) = e 1 + e 3 ∧ ∀ i, (L).leadingCoeff (G i) = 1 := by
  intro G
  have ha : (L).toSyn ((L).degree ((X 1 : MvPolynomial (Fin 4) K)^2)) <
      (L).toSyn ((L).degree ((X 0 : MvPolynomial (Fin 4) K)*X 2)) := by
    rw [(L).degree_mul (X_ne_zero _) (X_ne_zero _),(L).degree_pow,
      (L).degree_X,(L).degree_X,(L).degree_X,degLex_lt_iff,Finsupp.DegLex.lt_iff]
    right
    constructor
    · simp [Finsupp.degree_eq_sum,Fin.sum_univ_succ,Finsupp.single_apply]; decide
    rw [Finsupp.Lex.lt_iff]
    exact ⟨0,by intro j hj; omega,by norm_num [Finsupp.single_apply]⟩
  have hb : (L).toSyn ((L).degree ((X 1 : MvPolynomial (Fin 4) K)*X 2)) <
      (L).toSyn ((L).degree ((X 0 : MvPolynomial (Fin 4) K)*X 3)) := by
    simp only [(L).degree_mul (X_ne_zero _) (X_ne_zero _),(L).degree_X,
      degLex_lt_iff,Finsupp.DegLex.lt_iff,ofDegLex_toDegLex]
    right
    constructor
    · simp
    rw [Finsupp.Lex.lt_iff]
    exact ⟨0,by intro j hj; omega,by norm_num [Finsupp.single_apply]⟩
  have hc : (L).toSyn ((L).degree ((X 2 : MvPolynomial (Fin 4) K)^2)) <
      (L).toSyn ((L).degree ((X 1 : MvPolynomial (Fin 4) K)*X 3)) := by
    rw [(L).degree_mul (X_ne_zero _) (X_ne_zero _),(L).degree_pow,
      (L).degree_X,(L).degree_X,(L).degree_X,degLex_lt_iff,Finsupp.DegLex.lt_iff]
    right
    constructor
    · simp [Finsupp.degree_eq_sum,Fin.sum_univ_succ,Finsupp.single_apply]
    rw [Finsupp.Lex.lt_iff]
    exact ⟨1,by intro j hj; fin_cases j <;> norm_num [Finsupp.single_apply] at *,by norm_num [Finsupp.single_apply]⟩
  refine ⟨?_,?_,?_,?_⟩
  · rw [show G 0 = X 0*X 2-X 1^2 from rfl,(L).degree_sub_of_lt ha,
      (L).degree_mul (X_ne_zero _) (X_ne_zero _),(L).degree_X,(L).degree_X]
  · rw [show G 1 = X 0*X 3-X 1*X 2 from rfl,(L).degree_sub_of_lt hb,
      (L).degree_mul (X_ne_zero _) (X_ne_zero _),(L).degree_X,(L).degree_X]
  · rw [show G 2 = X 1*X 3-X 2^2 from rfl,(L).degree_sub_of_lt hc,
      (L).degree_mul (X_ne_zero _) (X_ne_zero _),(L).degree_X,(L).degree_X]
  intro i
  fin_cases i <;> simp [G,family,(L).leadingCoeff_sub_of_lt ha,
    (L).leadingCoeff_sub_of_lt hb,(L).leadingCoeff_sub_of_lt hc]

set_option maxHeartbeats 800000 in
/-- x.ring.groebner.twisted-cubic.solution, step 1. Check all three
pairs, including the two successive reductions in the disjoint pair. -/
theorem basis (F : Type*) [Field F] : BasisTest L (family F) := by
  let G := family F
  obtain ⟨ha,hb,hc,lc⟩ := heads F
  apply ordered
  intro i j hij
  have cases : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 2) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hs : (L).sPolynomial (G 0) (G 1) = -X 1 * G 2 := by
      unfold G
      rw [(L).sPolynomial_def,ha,hb,lc,lc,
        show (e 0 + e 2) ⊔ (e 0 + e 3) - (e 0 + e 2) = e 3 by
          ext k; fin_cases k <;> norm_num [Finsupp.single_apply],
        show (e 0 + e 2) ⊔ (e 0 + e 3) - (e 0 + e 3) = e 2 by
          ext k; fin_cases k <;> norm_num [Finsupp.single_apply]]
      change X 3 * G 0 - X 2 * G 1 = _
      simp [G,family]; ring
    rw [hs]
    refine ⟨![0,0,-X 1],by simp [Fin.sum_univ_succ,G],fun k => ?_⟩
    fin_cases k <;> simp [G]
  · have hs : (L).sPolynomial (G 1) (G 2) = X 2 * G 0 := by
      unfold G
      rw [(L).sPolynomial_def,hb,hc,lc,lc,
        show (e 0 + e 3) ⊔ (e 1 + e 3) - (e 0 + e 3) = e 1 by
          ext k; fin_cases k <;> norm_num [Finsupp.single_apply],
        show (e 0 + e 3) ⊔ (e 1 + e 3) - (e 1 + e 3) = e 0 by
          ext k; fin_cases k <;> norm_num [Finsupp.single_apply]]
      change X 1 * G 1 - X 0 * G 2 = _
      simp [G,family]; ring
    rw [hs]
    refine ⟨![X 2,0,0],by simp [Fin.sum_univ_succ,G],fun k => ?_⟩
    fin_cases k <;> simp [G]
  · have hs : (L).sPolynomial (G 0) (G 2) = X 2^2 * G 0 - X 1^2 * G 2 := by
      unfold G
      rw [(L).sPolynomial_def,ha,hc,lc,lc,
        show (e 0 + e 2) ⊔ (e 1 + e 3) - (e 0 + e 2) = e 1 + e 3 by
          ext k; fin_cases k <;> norm_num [Finsupp.single_apply],
        show (e 0 + e 2) ⊔ (e 1 + e 3) - (e 1 + e 3) = e 0 + e 2 by
          ext k; fin_cases k <;> norm_num [Finsupp.single_apply],
        monomial_add_single,monomial_add_single,pow_one,pow_one]
      change X 1*X 3 * G 0 - X 0*X 2 * G 2 = _
      simp [G,family]; ring
    have nz (k) : G k ≠ 0 := (L).leadingCoeff_eq_zero_iff.not.mp (by rw [lc]; exact one_ne_zero)
    have hlt : (L).toSyn ((L).degree (X 1^2 * G 2)) < (L).toSyn ((L).degree (X 2^2 * G 0)) := by
      rw [(L).degree_mul (pow_ne_zero _ (X_ne_zero _)) (nz 2),
        (L).degree_mul (pow_ne_zero _ (X_ne_zero _)) (nz 0),ha,hc,
        (L).degree_pow,(L).degree_pow,(L).degree_X,(L).degree_X,degLex_lt_iff,Finsupp.DegLex.lt_iff]
      right
      constructor
      · simp
      rw [Finsupp.Lex.lt_iff]
      exact ⟨0,by intro j hj; omega,by norm_num [Finsupp.single_apply]⟩
    rw [hs]
    refine ⟨![X 2^2,0,-X 1^2],by simp [Fin.sum_univ_succ,G,sub_eq_add_neg],fun k => ?_⟩
    dsimp only
    rw [(L).degree_sub_of_lt hlt]
    fin_cases k
    · exact le_rfl
    · simp
    · simpa using hlt.le

local notation "Exp" => Fin 4 →₀ ℕ

private def legal (t : ℕ) (b : Fin 4 →₀ ℕ) :=
  b 0 + b 1 + b 2 + b 3 = t ∧ (b 0 = 0 ∨ b 2 = 0) ∧
  (b 0 = 0 ∨ b 3 = 0) ∧ (b 1 = 0 ∨ b 3 = 0)

private lemma shape (F : Type*) [Field F] (t : ℕ) (b : Exp) :
    b ∈ standard L (Ideal.span (Set.range (family F))) t ↔ legal t b := by
  let G := family F
  let J := Ideal.span (Set.range G)
  obtain ⟨ha,hb,hc,lc⟩ := heads F
  have div : b ∈ leads L J ↔ ∃ i, (L).degree (G i) ≤ b := by
    constructor
    · rintro ⟨f,hf,hn,rfl⟩
      exact basis F f hf hn
    · rintro ⟨i,h⟩
      refine upward L J ⟨G i,Ideal.subset_span (Set.mem_range_self i),?_,rfl⟩ h
      exact (L).leadingCoeff_eq_zero_iff.not.mp (by rw [lc]; exact one_ne_zero)
  rw [mem_std,div]
  unfold G
  simp only [Fin.exists_fin_succ]
  norm_num [ha,hb,hc]
  simp [legal,Finsupp.degree_eq_sum,Fin.sum_univ_succ,Finsupp.le_def,
    Fin.forall_fin_succ,Finsupp.single_apply]
  omega

-- Three consecutive intervals, of lengths t, t and t+1.
private def encode (t i : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm
    (if i < t then ![i+1,t-(i+1),0,0]
     else if i < 2*t then ![0,i+1-t,2*t-(i+1),0]
     else ![0,0,i-2*t,3*t-i])

private lemma valid (t i : ℕ) (h : i < 3*t+1) : legal t (encode t i) := by
  unfold encode
  split_ifs <;> simp [legal] <;> omega

private def indexOf (t : ℕ) (b : Fin 4 →₀ ℕ) :=
  if b 0 ≠ 0 then b 0-1 else if b 1 ≠ 0 then t+b 1-1 else 2*t+b 2

private lemma recover (t i : ℕ) (_h : i < 3*t+1) : indexOf t (encode t i) = i := by
  unfold encode
  split_ifs <;> simp [indexOf] <;> (try split_ifs) <;> omega

private lemma exhaustive (t : ℕ) (b : Exp) (h : legal t b) :
    indexOf t b < 3*t+1 ∧ encode t (indexOf t b) = b := by
  unfold legal at h
  constructor
  · unfold indexOf; split_ifs <;> omega
  ext j
  unfold encode indexOf
  split_ifs <;> try omega
  all_goals fin_cases j <;> simp <;> omega

attribute [local instance] MvPolynomial.gradedAlgebra

/-- x.ring.groebner.twisted-cubic.solution, step 2. The three families
of standard monomials enumerate a basis in every degree, including zero. -/
theorem dimension (F : Type*) [Field F] (t : ℕ) :
    H (Ideal.span (Set.range (family F))) t = 3*t+1 := by
  have homogeneous : (Ideal.span (Set.range (family F))).IsHomogeneous
      (homogeneousSubmodule (Fin 4) F) := by
    apply Ideal.homogeneous_span
    rintro _ ⟨i,rfl⟩
    refine ⟨2,?_⟩
    fin_cases i
    · exact ((isHomogeneous_X F 0).mul (isHomogeneous_X F 2)).sub (isHomogeneous_X_pow (R := F) 1 2)
    · exact ((isHomogeneous_X F 0).mul (isHomogeneous_X F 3)).sub
        ((isHomogeneous_X F 1).mul (isHomogeneous_X F 2))
    · exact ((isHomogeneous_X F 1).mul (isHomogeneous_X F 3)).sub (isHomogeneous_X_pow (R := F) 2 2)
  rw [count L _ homogeneous]
  symm
  trans (Finset.range (3*t+1)).card
  · exact Finset.card_range _ |>.symm
  apply Finset.card_bij (fun i _ => encode t i)
  · intro i hi
    exact (shape F t _).mpr (valid t i (Finset.mem_range.mp hi))
  · intro i hi j hj eq
    simpa [recover t i (Finset.mem_range.mp hi),recover t j (Finset.mem_range.mp hj)]
      using congrArg (indexOf t) eq
  · intro b hb
    obtain ⟨hi,he⟩ := exhaustive t b ((shape F t b).mp hb)
    exact ⟨_,Finset.mem_range.mpr hi,he⟩

/-- x.ring.groebner.twisted-cubic.solution. Graded lex basis and all dimensions. -/
theorem twistedCubic (F : Type*) [Field F] : BasisTest L (family F) ∧
    ∀ t, H (Ideal.span (Set.range (family F))) t = 3*t+1 :=
  ⟨basis F,dimension F⟩
