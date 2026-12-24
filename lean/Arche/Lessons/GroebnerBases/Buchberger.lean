import Mathlib

open MvPolynomial MonomialOrder
noncomputable section
namespace Arche.Lessons.GroebnerBases.Buchberger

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

theorem criterion (pairs : ∀ i j, ZeroRem m g (m.sPolynomial (g i) (g j))) :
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

lemma ordered [LinearOrder ι]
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

def normalized (f h : P) :=
  monomial (m.degree f ⊔ m.degree h - m.degree f) (m.leadingCoeff f)⁻¹ * f -
  monomial (m.degree f ⊔ m.degree h - m.degree h) (m.leadingCoeff h)⁻¹ * h

lemma clearDenominators (f h : P) (hr : ZeroRem m g (normalized m f h)) :
    ZeroRem m g (m.sPolynomial f h) := by
  by_cases hf : f = 0
  · rw [hf,m.sPolynomial_left_zero]; exact ⟨0,by simp,by simp⟩
  by_cases hh : h = 0
  · rw [hh,m.sPolynomial_right_zero]; exact ⟨0,by simp,by simp⟩
  let c := m.leadingCoeff f * m.leadingCoeff h
  have a := m.leadingCoeff_eq_zero_iff.not.mpr hf
  have b := m.leadingCoeff_eq_zero_iff.not.mpr hh
  have hc : c ≠ 0 := mul_ne_zero a b
  have eq : m.sPolynomial f h = c • normalized m f h := by
    rw [m.sPolynomial_def,normalized,smul_sub,← smul_mul_assoc,← smul_mul_assoc,
      smul_monomial,smul_monomial,smul_eq_mul,smul_eq_mul]
    unfold c
    rw [mul_inv_cancel_right₀ b,mul_comm (m.leadingCoeff f),mul_inv_cancel_right₀ a]
  obtain ⟨q,hq,hb⟩ := hr
  rw [eq]
  refine ⟨fun i => c • q i,by simp [← hq,Finset.smul_sum],fun i => ?_⟩
  dsimp only
  rw [smul_mul_assoc,m.degree_smul_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hc),
    m.degree_smul_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hc)]
  exact hb i

private lemma forward (nz : ∀ i, g i ≠ 0) (hb : BasisTest m g)
    (f : P) (hf : f ∈ Ideal.span (Set.range g)) : ZeroRem m g f := by
  classical
  obtain ⟨q,r,h,bd,red⟩ := m.div (b := g) (fun i => m.isUnit_leadingCoeff.mpr (nz i)) f
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)] at h
  simp only [smul_eq_mul] at h
  have hr : r ∈ Ideal.span (Set.range g) := by
    rw [eq_sub_of_add_eq' h.symm]
    exact sub_mem hf (Ideal.mem_span_range_iff_exists_fun.mpr ⟨q,rfl⟩)
  have hz : r = 0 := by
    by_contra hn
    obtain ⟨i,hi⟩ := hb r hr hn
    exact red _ (m.degree_mem_support hn) i hi
  rw [hz, add_zero] at h
  exact ⟨q,h.symm,fun i => by rw [mul_comm]; exact bd i⟩

/-- ring.groebner.buchberger.proof. Cross multiplication clears the two leading
coefficients in S, a nonzero scalar change of the normalized S-polynomial. -/
theorem buchberger [LinearOrder ι] (nz : ∀ i, g i ≠ 0) :
    BasisTest m g ↔ ∀ i j, i < j → ZeroRem m g (normalized m (g i) (g j)) := by
  constructor
  · intro hb i j _
    apply forward m g nz hb
    unfold normalized
    exact sub_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self j)))
  intro h
  apply criterion
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact clearDenominators m g _ _ (h i j hij)
  · rw [m.sPolynomial_self]
    exact ⟨0, by simp, by simp⟩
  · obtain ⟨q,hq,hb⟩ := clearDenominators m g _ _ (h j i hji)
    rw [m.sPolynomial_antisymm]
    exact ⟨-q, by simp [← hq], fun k => by simpa using hb k⟩
