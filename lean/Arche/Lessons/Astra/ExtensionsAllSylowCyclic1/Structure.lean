import Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Converse
import Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Derived
import Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.InOut
open Filter Topology
namespace Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Structure
open Arche.Lessons.Astra.FreeWordsAndRelations1.Shared
open Subgroup
variable {G : Type*} [Group G] [Finite G]
open Shared

lemma hall (G : Type*) [Group G] [Finite G] [IsZGroup G] :
    Nat.Coprime (Nat.card (commutator G)) (commutator G).index := by
  by_contra h
  obtain ⟨p,hp,hm,hn⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have := Fact.mk hp
  let D := commutator G
  let Q : Sylow p D := default
  obtain ⟨P,le⟩ := (Q.isPGroup.map D.subtype).exists_le_sylow
  rcases (InOut.certificate P).1 with e|e
  · exact P.not_dvd_index (hn.trans (index_dvd_of_le e))
  · apply Q.ne_bot_of_dvd_card hm
    apply eq_bot_iff.mpr
    intro x hx
    have t : (x : G) ∈ P.toSubgroup ⊓ commutator G := ⟨le ⟨x,hx,rfl⟩,x.property⟩
    rw [e] at t
    exact Subtype.ext (mem_bot.mp t)

lemma split (hc : IsCyclic (commutator G)) (hq : IsCyclic (G ⧸ commutator G))
    (cp : Nat.Coprime (Nat.card (commutator G)) (commutator G).index) : Classified G := by
  let D := commutator G
  obtain ⟨B,c⟩ := exists_right_complement'_of_coprime cp
  have cb := isCyclic_of_surjective _ c.symm.QuotientMulEquiv.surjective
  obtain ⟨a,ha⟩ := D.isCyclic_iff_exists_zpowers_eq.mp hc
  obtain ⟨b,hb⟩ := B.isCyclic_iff_exists_zpowers_eq.mp cb
  have oa : orderOf a = Nat.card D := by rw [← Nat.card_zpowers,ha]
  have ob : orderOf b = Nat.card B := by rw [← Nat.card_zpowers,hb]
  have ax : a ∈ D := ha ▸ mem_zpowers a
  obtain ⟨r,hr⟩ := (show b*a*b⁻¹ ∈ zpowers a from ha.symm ▸ (inferInstance : D.Normal).conj_mem a ax b)

  have h : Fits (Nat.card D) (Nat.card B) r a b := by
    refine ⟨⟨oa ▸ pow_orderOf_eq_one a,ob ▸ pow_orderOf_eq_one b,hr.symm⟩,?_,c.card_mul_card.symm⟩
    apply eq_top_iff.mpr
    rw [← c.sup_eq_top,← hb]
    exact sup_le (ha.ge.trans (zpowers_le.mpr (subset_closure (Set.mem_insert a _))))
      (zpowers_le.mpr (subset_closure (Set.mem_insert_of_mem _ rfl)))
  have hg : Int.gcd (Nat.card D) (r - 1) = 1 := by
    have eq := congrArg (fun H : Subgroup G => Nat.card H) (Converse.derived h).symm
    change Nat.card (zpowers _) = Nat.card D at eq
    rw [Nat.card_zpowers,orderOf_zpow,oa] at eq
    simpa [Int.gcd] using (Nat.div_eq_self.mp eq).resolve_left Nat.card_pos.ne'
  exact ⟨_,_,inferInstance,inferInstance,r,a,b,
    ⟨necessary h,c.symm.index_eq_card ▸ cp,hg⟩,h,ha.symm,rfl,c.symm.index_eq_card⟩

theorem classify (G : Type*) [Group G] [Finite G] [IsZGroup G] : Classified G :=
  split (Derived.certificate G).2 (Derived.certificate G).1 (hall G)

end Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Structure
