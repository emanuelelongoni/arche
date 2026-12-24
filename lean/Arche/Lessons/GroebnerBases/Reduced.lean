import Mathlib
import Arche.Lessons.GroebnerBases.Basis

namespace Arche.Lessons.GroebnerBases.Reduced
open GroebnerBases.Basis (P E leads GB standard generates standardIff representative)
open GroebnerBases.WellOrder (dickson)

open MvPolynomial MonomialOrder
variable {n : ℕ} {K : Type*} [Field K]

variable (m : MonomialOrder (Fin n)) (I : Ideal (P n K))

variable {m I} {G : Set (P n K)}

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
