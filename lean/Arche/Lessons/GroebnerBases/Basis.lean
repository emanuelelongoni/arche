import Mathlib

namespace Arche.Lessons.GroebnerBases.Basis

open MvPolynomial MonomialOrder
variable {n : ℕ} {K : Type*} [Field K]
abbrev P (n : ℕ) (K : Type*) [Field K] := MvPolynomial (Fin n) K
abbrev E (n : ℕ) := Fin n →₀ ℕ

variable (m : MonomialOrder (Fin n)) (I : Ideal (P n K))

def leads : Set (E n) := {a | ∃ f ∈ I, f ≠ 0 ∧ m.degree f = a}

def GB (G : Set (P n K)) :=
  G.Finite ∧ (∀ g ∈ G, g ∈ I ∧ g ≠ 0) ∧
  ∀ a ∈ leads m I, ∃ g ∈ G, m.degree g ≤ a

def normal (G : Set (P n K)) (r : P n K) :=
  ∀ a ∈ r.support, ∀ g ∈ G, ¬ m.degree g ≤ a

def standard (r : P n K) := ∀ a ∈ r.support, a ∉ leads m I

def remBy (G : Set (P n K)) (f r : P n K) :=
  ∃ q : G →₀ P n K, f = Finsupp.linearCombination (P n K) (↑) q + r ∧
    (∀ g : G, m.toSyn (m.degree (g.val * q g)) ≤ m.toSyn (m.degree f)) ∧ normal m G r

private lemma dickson {α : Type*} [PartialOrder α] [WellQuasiOrderedLE α]
    (M : Set α) :
    {a | Minimal (· ∈ M) a}.Finite ∧ ∀ b ∈ M, ∃ a ≤ b, Minimal (· ∈ M) a := by
  constructor
  · apply WellQuasiOrderedLE.finite_of_isAntichain
    intro a ha b hb hne hab
    exact hne (le_antisymm hab (hb.2 ha.1 hab))
  · exact exists_minimal_le_of_wellFoundedLT _

variable {m I} {G : Set (P n K)}

private lemma vanish (hG : GB m I G) {r : P n K} (hr : normal m G r)
    (hi : r ∈ I) : r = 0 := by
  by_contra hn
  obtain ⟨g,hg,h⟩ := hG.2.2 _ ⟨r,hi,hn,rfl⟩
  exact hr _ (degree_mem_support hn) g hg h

private lemma existsGB (m : MonomialOrder (Fin n)) (I : Ideal (P n K)) :
    ∃ G, GB m I G := by
  classical
  let F := {a | Minimal (· ∈ leads m I) a}
  obtain ⟨hf,cover⟩ := dickson (leads m I)
  have pick (a : F) : ∃ f ∈ I, f ≠ 0 ∧ m.degree f = a.val := a.property.1
  choose g hg hn hd using pick
  let _ : Finite F := hf
  refine ⟨Set.range g, Set.finite_range _, ?_, ?_⟩
  · rintro _ ⟨a,rfl⟩
    exact ⟨hg a, hn a⟩
  · intro b hb
    obtain ⟨a,ha,ham⟩ := cover b hb
    exact ⟨_,Set.mem_range_self (f := g) ⟨a,ham⟩,(hd _).trans_le ha⟩

private lemma divide (hG : GB m I G) (f : P n K) : ∃ r, remBy m G f r := by
  have units : ∀ g ∈ G, IsUnit (m.leadingCoeff g) :=
    fun g hg => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero_iff.mpr (hG.2.1 g hg).2)
  obtain ⟨q,r,he,hd,hr⟩ := m.div_set units f
  exact ⟨r,q,he,hd,hr⟩

private lemma inSpan {f r : P n K} (hr : remBy m G f r) : f-r ∈ Ideal.span G := by
  obtain ⟨q,he,_⟩ := hr
  exact (Finsupp.mem_span_iff_linearCombination (P n K) G _).mpr
    ⟨q,by rw [he,add_sub_cancel_right]⟩

private lemma generates (hG : GB m I G) : Ideal.span G = I := by
  have sub : Ideal.span G ≤ I := Ideal.span_le.mpr fun g hg => (hG.2.1 g hg).1
  refine le_antisymm sub fun f hf => ?_
  obtain ⟨r,hr⟩ := divide hG f
  have hs := inSpan hr
  have hi : r ∈ I := by simpa using I.sub_mem hf (sub hs)
  rw [vanish hG hr.choose_spec.2.2 hi, sub_zero] at hs
  exact hs

private lemma same (hG : GB m I G) {f r t : P n K}
    (hr : normal m G r) (ht : normal m G t) (hi : f-r ∈ I) (hj : f-t ∈ I) : r = t := by
  classical
  have h : r-t ∈ I := by simpa using I.sub_mem hj hi
  apply sub_eq_zero.mp
  apply vanish hG _ h
  intro a ha
  rcases Finset.mem_union.mp (support_sub _ _ _ ha) with h | h
  · exact hr a h
  · exact ht a h

private lemma standardIff (hG : GB m I G) (a : E n) :
    a ∉ leads m I ↔ ∀ g ∈ G, ¬ m.degree g ≤ a := by
  constructor
  · intro ha g hg hd
    obtain ⟨hi,hn⟩ := hG.2.1 g hg
    let u : P n K := monomial (a - m.degree g) 1
    have hu : u ≠ 0 := by simp [u]
    apply ha
    refine ⟨u*g,I.mul_mem_left _ hi,mul_ne_zero hu hn,?_⟩
    rw [degree_mul hu hn]
    classical
    unfold u
    rw [degree_monomial, ite_eq_right one_ne_zero, tsub_add_cancel_of_le hd]
  · intro h ha
    obtain ⟨g,hg,hd⟩ := hG.2.2 a ha
    exact h g hg hd

private lemma representative (m : MonomialOrder (Fin n)) (I : Ideal (P n K))
    (f : P n K) : ∃! r, standard m I r ∧ f-r ∈ I := by
  obtain ⟨G,hG⟩ := existsGB m I
  obtain ⟨r,hr⟩ := divide hG f
  have hi : f-r ∈ I := generates hG ▸ inSpan hr
  have hn := hr.choose_spec.2.2
  refine ⟨r,⟨fun a ha => (standardIff hG a).mpr (hn a ha),hi⟩,?_⟩
  exact fun t ht => same hG (fun a ha => (standardIff hG a).mp (ht.1 a ha)) hn ht.2 hi

noncomputable def classes (m : MonomialOrder (Fin n)) (I : Ideal (P n K))
    (a : {a // a ∉ leads m I}) : P n K ⧸ I :=
  Ideal.Quotient.mk I (monomial a.val 1)

private lemma quotientBasis (m : MonomialOrder (Fin n)) (I : Ideal (P n K)) :
    LinearIndependent K (classes m I) ∧ Submodule.span K (Set.range (classes m I)) = ⊤ := by
  classical
  let π := Ideal.Quotient.mkₐ K I
  have term (a : E n) (c : K) :
      π (monomial a c) = c • π (monomial a 1) := by
    rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]
  have span : Submodule.span K (Set.range (classes m I)) = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨r,⟨hs,hi⟩,_⟩ := representative m I f
    rw [Ideal.Quotient.eq.mpr hi]
    change π r ∈ _
    rw [r.as_sum,map_sum]
    apply Submodule.sum_mem
    intro a ha
    rw [term]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      (Set.mem_range_self (f := classes m I) ⟨a,hs a ha⟩))
  refine ⟨linearIndependent_iff'.mpr ?_,span⟩
  intro s c hc i hi
  let p : P n K := ∑ a ∈ s, monomial a.val (c a)
  have hp : p ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π p = 0
    unfold p
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun a _ => term a.val (c a)) hc
  have hs : standard m I p := by
    intro a ha hlead
    apply mem_support_iff.mp ha
    unfold p
    rw [coeff_sum]
    apply Finset.sum_eq_zero
    intro b _
    rw [coeff_monomial,ite_eq_right (show a ≠ b.val from fun h => b.property (h ▸ hlead))]
  obtain ⟨G,hG⟩ := existsGB m I
  have hz := vanish hG (r := p) (fun a ha => (standardIff hG a).mp (hs a ha)) hp
  have he : p.coeff i.val = c i := by
    unfold p
    rw [coeff_sum,Finset.sum_eq_single_of_mem i hi]
    · simp [coeff_monomial]
    · intro b _ hne
      rw [coeff_monomial,ite_eq_right (fun h => hne (Subtype.ext h.symm))]
  simpa [hz] using he.symm

/-- ring.groebner.basis.proof -/
theorem certify (m : MonomialOrder (Fin n)) (I : Ideal (P n K)) :
    (∃ G, GB m I G) ∧
    (∀ G, GB m I G → Ideal.span G = I) ∧
    (∀ G, GB m I G → ∀ f, (∃! r, remBy m G f r) ∧
      ∀ r, remBy m G f r → (r = 0 ↔ f ∈ I)) ∧
    (∀ G, GB m I G → ∀ a, a ∉ leads m I ↔ ∀ g ∈ G, ¬ m.degree g ≤ a) ∧
    (∀ f, ∃! r, standard m I r ∧ f-r ∈ I) ∧
    LinearIndependent K (classes m I) ∧ Submodule.span K (Set.range (classes m I)) = ⊤ := by
  refine ⟨existsGB m I,fun _ => generates,?_,fun _ => standardIff,representative m I,quotientBasis m I⟩
  intro G hG f
  have mem (r) (hr : remBy m G f r) : f-r ∈ I := generates hG ▸ inSpan hr
  obtain ⟨r,hr⟩ := divide hG f
  refine ⟨⟨r,hr,fun t ht => same hG ht.choose_spec.2.2 hr.choose_spec.2.2
    (mem t ht) (mem r hr)⟩,?_⟩
  intro t ht
  constructor
  · intro hz
    simpa [hz] using mem t ht
  · intro hf
    apply vanish hG ht.choose_spec.2.2
    simpa using I.sub_mem hf (mem t ht)

end Arche.Lessons.GroebnerBases.Basis
