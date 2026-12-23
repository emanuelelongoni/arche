import Mathlib

open MvPolynomial MonomialOrder
noncomputable section
namespace Arche.Lessons.GroebnerBases.HilbertFunction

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
  rw [m.toSyn.injective he,mem_support_iff,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,hc,sub_self] at ha
  contradiction

/-- ring.groebner.hilbert-function.proof (a). The standard monomials in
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
      simp [p,v,coeff_monomial]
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
        · rw [AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply,smul_eq_mul]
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

def initial := Ideal.span ((fun a => monomial a (1 : K)) '' leads m I)

/-- ring.groebner.hilbert-function.proof (a), invariance under initial ideals. -/
theorem same (hi : I.IsHomogeneous (homogeneousSubmodule σ K)) (t : ℕ) :
    H I t = H (initial m I) t := by
  have hj : (initial m I).IsHomogeneous (homogeneousSubmodule σ K) := by
    apply Ideal.homogeneous_span
    rintro _ ⟨a,_,rfl⟩
    exact ⟨a.degree,isHomogeneous_monomial _ rfl⟩
  have eq : leads m (initial m I) = leads m I := by
    ext a
    constructor
    · rintro ⟨f,hf,hn,rfl⟩
      obtain ⟨_,hb,h⟩ := mem_ideal_span_monomial_image.mp hf _ (m.degree_mem_support hn)
      exact upward m I hb h
    · intro ha
      exact ⟨monomial a 1,Ideal.subset_span ⟨a,ha,rfl⟩,by simp,by simp [m.degree_monomial]⟩
  rw [count m I hi,count m _ hj]
  simp [standard,eq]

private def layer (σ : Type*) [Fintype σ] (t : ℕ) :=
  (Finset.univ : Finset σ).finsuppAntidiag t

private lemma layer_mem (a : E) (t : ℕ) : a ∈ layer σ t ↔ a.degree = t := by
  rw [layer,Finset.mem_finsuppAntidiag']
  simp [Finsupp.degree_apply,Finsupp.sum]

private def term (k e : ℕ) : Polynomial ℚ :=
  Polynomial.C (k.factorial : ℚ)⁻¹ *
    (descPochhammer ℚ k).comp (Polynomial.X - Polynomial.C (e : ℚ) + Polynomial.C (k : ℚ))

private lemma eval_term (k e t : ℕ) (h : e ≤ t) :
    (term k e).eval (t : ℚ) = ((t-e+k).choose k : ℚ) := by
  simp only [term,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,
    Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_X,← Nat.cast_sub h,← Nat.cast_add]
  rw [descPochhammer_eval_eq_descFactorial,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul,inv_mul_cancel_left₀ (by positivity)]

private lemma deg_term (k e : ℕ) : (term k e).natDegree ≤ k := by
  unfold term
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C,zero_add,Polynomial.natDegree_comp,descPochhammer_natDegree]
  refine mul_le_of_le_one_right (Nat.zero_le _) ((Polynomial.natDegree_add_le _ _).trans ?_)
  exact max_le ((Polynomial.natDegree_sub_le _ _).trans (by simp)) (by simp)

private def multiple (t : ℕ) (a : E) : Finset (layer σ t) :=
  Finset.univ.filter fun b => a ≤ b.val

private lemma intersection (S : Finset (σ →₀ ℕ)) (t : ℕ)
    (ht : (S.sup id).degree ≤ t) [Nonempty σ] :
    ((S.inf (multiple t)).card : ℚ) =
      (term (Fintype.card σ - 1) (S.sup id).degree).eval (t : ℚ) := by
  let a := S.sup id
  have mem (b : layer σ t) : b ∈ S.inf (multiple t) ↔ a ≤ b.val := by
    simp [Finset.mem_inf,multiple,a,Finset.sup_le_iff]
  have eq : (S.inf (multiple t)).card = (layer σ (t-a.degree)).card := by
    apply Finset.card_bij (fun b _ => b.val - a)
    · intro b hb
      rw [layer_mem]
      have h := (layer_mem _ _).mp b.property
      rw [← tsub_add_cancel_of_le ((mem b).mp hb),map_add] at h
      omega
    · intro b hb c hc he
      apply Subtype.ext
      exact (tsub_add_cancel_of_le ((mem b).mp hb)).symm.trans
        ((congrArg (· + a) he).trans (tsub_add_cancel_of_le ((mem c).mp hc)))
    · intro b hb
      have h := (layer_mem _ _).mp hb
      have ha : a.degree ≤ t := ht
      have h' : b+a ∈ layer σ t := (layer_mem _ _).mpr (by rw [map_add,h,tsub_add_cancel_of_le ha])
      exact ⟨⟨b+a,h'⟩,(mem _).mpr le_add_self,add_tsub_cancel_right _ _⟩
  rw [eq,layer,Finset.card_finsuppAntidiag_nat_eq_choose,Finset.card_univ,eval_term _ _ _ ht]
  have pos := Fintype.card_pos (α := σ)
  have ha : a.degree ≤ t := ht
  change _ = (↑((t-a.degree+(Fintype.card σ-1)).choose (Fintype.card σ-1)) : ℚ)
  rw [Nat.choose_symm (show t-a.degree ≤ Fintype.card σ + (t-a.degree) - 1 by omega) |>.symm]
  congr 2 <;> omega

include m in
/-- ring.groebner.hilbert-function.proof (b). A finite set of minimal
exponents gives the eventual rational polynomial by inclusion and exclusion. -/
theorem polynomial [Nonempty σ] (hi : I.IsHomogeneous (homogeneousSubmodule σ K)) :
    ∃ p : Polynomial ℚ, p.natDegree ≤ Fintype.card σ - 1 ∧
      ∃ N : ℕ, ∀ t ≥ N, (H I t : ℚ) = p.eval (t : ℚ) := by
  let F := {a | Minimal (· ∈ leads m I) a}
  have ant : IsAntichain (· ≤ ·) F := by
    intro x hx y hy hne h
    exact hne (le_antisymm h (hy.2 hx.1 h))
  let s := (WellQuasiOrderedLE.finite_of_isAntichain ant).toFinset
  have cover (a) : a ∈ leads m I ↔ ∃ b ∈ s, b ≤ a := by
    constructor
    · intro h
      obtain ⟨b,hb,hmin⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ leads m I) a h
      exact ⟨b,by simpa [s,F] using hmin,hb⟩
    · rintro ⟨b,hb,h⟩
      exact upward m I (show b ∈ F from by simpa [s] using hb).1 h
  let e (S : Finset (σ →₀ ℕ)) := (S.sup id).degree
  let k := Fintype.card σ - 1
  refine ⟨∑ S ∈ s.powerset, Polynomial.C ((-1 : ℚ)^S.card) * term k (e S), ?_,
    s.powerset.sup e, ?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro S _
    exact Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C,zero_add]; exact deg_term _ _)
  intro t ht
  rw [count m I hi]
  have eq : (standard m I t).card = (s.inf fun i => (multiple t i)ᶜ).card := by
    symm
    apply Finset.card_bij (fun b _ => b.val)
    · intro b hb
      rw [mem_std,cover]
      exact ⟨(layer_mem _ _).mp b.property,by simpa [Finset.mem_inf,multiple] using hb⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro b hb
      rw [mem_std,cover] at hb
      exact ⟨⟨b,(layer_mem _ _).mpr hb.1⟩,by simpa [Finset.mem_inf,multiple] using hb.2,rfl⟩
  rw [eq,Polynomial.eval_finsetSum]
  have inc := Finset.inclusion_exclusion_sum_inf_compl s (multiple t) (fun _ => (1 : ℚ))
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,zsmul_eq_mul,Int.cast_pow,
    Int.cast_neg,Int.cast_one] at inc
  rw [inc]
  apply Finset.sum_congr rfl
  intro S hS
  rw [Polynomial.eval_mul,Polynomial.eval_C,intersection S t ((Finset.le_sup hS).trans ht)]

/-- ring.groebner.hilbert-function.proof. Apply the three conclusions
to an arbitrary set of homogeneous generators. -/
theorem hilbert [Nonempty σ] (s : Set P) (hs : ∀ f ∈ s, ∃ t, f.IsHomogeneous t) :
    let J := Ideal.span s
    (∀ t, H J t = (standard m J t).card) ∧
    (∀ t, H J t = H (initial m J) t) ∧
    ∃ p : Polynomial ℚ, p.natDegree ≤ Fintype.card σ - 1 ∧
      ∃ N : ℕ, ∀ t ≥ N, (H J t : ℚ) = p.eval (t : ℚ) := by
  intro J
  have h : J.IsHomogeneous (homogeneousSubmodule σ K) := by
    apply Ideal.homogeneous_span
    intro f hf
    obtain ⟨t,ht⟩ := hs f hf
    exact ⟨t,ht⟩
  exact ⟨count m J h,same m J h,polynomial m J h⟩
