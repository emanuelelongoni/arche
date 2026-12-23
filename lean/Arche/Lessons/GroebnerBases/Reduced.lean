import Mathlib

namespace Arche.Lessons.GroebnerBases.Reduced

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

def IsReducedBasis (m : MonomialOrder (Fin n)) (I : Ideal (P n K)) (G : Set (P n K)) :=
  GB m I G ∧ ∀ g ∈ G, m.leadingCoeff g = 1 ∧
    ∀ h ∈ G, h ≠ g → ∀ a ∈ g.support, ¬ m.degree h ≤ a

private lemma minimalLeads (hG : IsReducedBasis m I G) :
    ∀ a, Minimal (· ∈ leads m I) a ↔ ∃ g ∈ G, m.degree g = a := by
  intro a
  constructor
  · intro ha
    obtain ⟨g,hg,hd⟩ := hG.1.2.2 _ ha.1
    obtain ⟨hi,hn⟩ := hG.1.2.1 g hg
    exact ⟨g,hg,le_antisymm hd (ha.2 ⟨g,hi,hn,rfl⟩ hd)⟩
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨hi,hn⟩ := hG.1.2.1 g hg
    refine ⟨⟨g,hi,hn,rfl⟩,?_⟩
    intro b hb hd
    obtain ⟨h,hh,hle⟩ := hG.1.2.2 _ hb
    by_cases he : h = g
    · rwa [he] at hle
    exact ((hG.2 g hg).2 h hh he _ (degree_mem_support hn) (hle.trans hd)).elim

private lemma tailStandard (hG : IsReducedBasis m I G) {g : P n K} (hg : g ∈ G) :
    standard m I (monomial (m.degree g) 1 - g) := by
  classical
  intro a ha
  have ne : a ≠ m.degree g := by
    rintro rfl
    have hc := mem_support_iff.mp ha
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_monomial,
      ite_eq_left rfl, ← leadingCoeff, (hG.2 g hg).1, sub_self] at hc
    exact hc rfl
  have hga : a ∈ g.support := by
    rcases Finset.mem_union.mp (support_sub _ _ _ ha) with h | h
    · exact (ne (Finset.mem_singleton.mp (support_monomial_subset h))).elim
    exact h
  apply (standardIff hG.1 a).mpr
  intro h hh hd
  by_cases he : h = g
  · subst h
    exact ne (m.toSyn.injective (le_antisymm (le_degree hga) (m.toSyn_monotone hd)))
  exact (hG.2 g hg).2 h hh he a hga hd

/-- ring.groebner.reduced.proof -/
theorem certify (m : MonomialOrder (Fin n)) (I : Ideal (P n K)) :
    (∃! G, IsReducedBasis m I G) ∧
    ∀ (J : Ideal (P n K)) G H, IsReducedBasis m I G → IsReducedBasis m J H → (I = J ↔ G = H) := by
  classical
  let F := {a | Minimal (· ∈ leads m I) a}
  obtain ⟨hf,cover⟩ := dickson (leads m I)
  let Xp : E n → P n K := fun a => monomial a 1
  choose r hr using fun a => (representative m I (Xp a)).exists
  let p := fun a => Xp a - r a
  have mem (a) : p a ∈ I := (hr a).2
  have coeffOne (a) (ha : a ∈ F) : (p a).coeff a = 1 := by
    have hzero : (r a).coeff a = 0 := by
      by_contra hn
      exact (hr a).1 a (mem_support_iff.mpr hn) ha.1
    simp [p,Xp,AddMonoidAlgebra.coeff_sub,coeff_monomial,hzero]
  have nz (a) (ha : a ∈ F) : p a ≠ 0 := by
    intro he
    have hc := coeffOne a ha
    simp [he] at hc
  have terms (a b) (hb : b ∈ (p a).support) : b = a ∨ b ∉ leads m I := by
    rcases Finset.mem_union.mp (support_sub _ (Xp a) (r a) hb) with h | h
    · exact Or.inl (Finset.mem_singleton.mp (support_monomial_subset h))
    exact Or.inr ((hr a).1 b h)
  have deg (a) (ha : a ∈ F) : m.degree (p a) = a :=
    (terms a _ (degree_mem_support (nz a ha))).resolve_right
      (fun h => h ⟨_,mem a,nz a ha,rfl⟩)
  have basis : GB m I (p '' F) := by
    refine ⟨hf.image p,?_,?_⟩
    · rintro _ ⟨a,ha,rfl⟩
      exact ⟨mem a,nz a ha⟩
    · intro b hb
      obtain ⟨a,hle,ha⟩ := cover b hb
      exact ⟨_,Set.mem_image_of_mem p ha,(deg a ha).trans_le hle⟩
  have reduced : IsReducedBasis m I (p '' F) := by
    refine ⟨basis,?_⟩
    rintro _ ⟨a,ha,rfl⟩
    refine ⟨by unfold leadingCoeff; rw [deg a ha,coeffOne a ha],?_⟩
    rintro _ ⟨b,hb,rfl⟩ hne c hc hd
    rcases terms a c hc with rfl | h
    · rw [deg b hb] at hd
      exact hne (congrArg p (le_antisymm hd (ha.2 hb.1 hd)))
    exact (standardIff basis c).mp h _ (Set.mem_image_of_mem p hb) hd
  have unique : ∃! G, IsReducedBasis m I G := by
    refine ⟨_,reduced,?_⟩
    intro G hG
    have forced (g) (hg : g ∈ G) : g = p (m.degree g) := by
      have h := (representative m I (Xp (m.degree g))).unique
        (show standard m I (Xp (m.degree g) - g) ∧ Xp (m.degree g) - (Xp (m.degree g) - g) ∈ I
          from ⟨tailStandard hG hg,by simpa using (hG.1.2.1 g hg).1⟩) (hr _)
      unfold p
      rw [← h,sub_sub_cancel]
    ext g
    constructor
    · intro hg
      exact ⟨_,(minimalLeads hG _).mpr ⟨g,hg,rfl⟩,(forced g hg).symm⟩
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨g,hg,rfl⟩ := (minimalLeads hG a).mp ha
      rwa [← forced g hg]
  refine ⟨unique,?_⟩
  intro J G H hG hH
  constructor
  · rintro rfl
    exact unique.unique hG hH
  · rintro rfl
    exact (generates hG.1).symm.trans (generates hH.1)

end Arche.Lessons.GroebnerBases.Reduced
