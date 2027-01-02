import Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Auto

namespace Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.InOut
open Subgroup
open scoped IsMulCommutative
variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G) [IsCyclic P]

lemma outside (eq : normalizer P = centralizer (P : Set G)) :
    P.toSubgroup ⊓ commutator G = ⊥ := by
  let φ := MonoidHom.transferSylow P eq.le
  have h : φ.ker.IsComplement' P := MonoidHom.ker_transferSylow_isComplement' P eq.le
  have d := h.disjoint.symm.mono_right (Group.Abelianization.commutator_le_ker φ)
  exact d.eq_bot

lemma inside (ne : normalizer P ≠ centralizer (P : Set G)) :
    P.toSubgroup ≤ commutator G := by
  have hn : ¬ normalizer P ≤ centralizer (P : Set G) :=
    fun h => ne (le_antisymm h (centralizer_le_normalizer _))
  obtain ⟨y,hy,cy⟩ := Set.not_subset.mp hn
  let γ := P.toSubgroup.normalizerMonoidHom
  let Y : normalizer (P : Set G) := ⟨y,hy⟩
  have moved : γ Y ≠ 1 := by
    intro e
    have h : Y ∈ γ.ker := e
    rw [show γ.ker = _ from P.toSubgroup.normalizerMonoidHom_ker] at h
    exact cy h
  have dvd : orderOf (γ Y) ∣ P.toSubgroup.index := by
    have d : orderOf (γ Y) ∣ Nat.card γ.range := by
      rw [← Nat.card_zpowers]
      exact card_dvd_of_le (zpowers_le.mpr ⟨Y,rfl⟩)
    rw [← index_ker,show γ.ker = _ from P.toSubgroup.normalizerMonoidHom_ker] at d
    exact d.trans ((relIndex_dvd_of_le_left _ P.le_centralizer).trans
      (relIndex_dvd_index_of_le P.le_normalizer))
  have cop : (orderOf (γ Y)).Coprime p :=
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun d => P.not_dvd_index (d.trans dvd)).symm
  obtain ⟨e,he⟩ := P.isPGroup.exists_card_eq
  have pos : 1 ≤ e := by
    by_contra! h
    rw [show e = 0 by omega,pow_zero] at he
    have hbot : P.toSubgroup = ⊥ := Subgroup.card_eq_one.mp he
    apply cy
    change y ∈ centralizer (P.toSubgroup : Set G)
    rw [hbot]
    simp [mem_centralizer_iff]
  have surj := ((Auto.certificate pos he).2 (γ Y) cop moved).2.2.2.2
  intro g hg
  obtain ⟨x,hx⟩ := surj ⟨g,hg⟩
  rw [← Subtype.coe_mk g hg,←hx,_root_.commutator_def]
  exact Subgroup.commutator_mem_commutator (mem_top y) (mem_top (x : G))

theorem certificate :
    (P.toSubgroup ≤ commutator G ∨ P.toSubgroup ⊓ commutator G = ⊥) ∧
    (P.toSubgroup ≠ ⊥ →
      (¬ (P.toSubgroup ≤ commutator G ∧ P.toSubgroup ⊓ commutator G = ⊥)) ∧
      (P.toSubgroup ⊓ commutator G = ⊥ ↔ normalizer P = centralizer (P : Set G))) := by
  constructor
  · by_cases eq : normalizer P = centralizer (P : Set G)
    · exact Or.inr (outside P eq)
    · exact Or.inl (inside P eq)
  · intro nz
    have excl : ¬ (P.toSubgroup ≤ commutator G ∧ P.toSubgroup ⊓ commutator G = ⊥) :=
      fun h => nz ((inf_eq_left.mpr h.1).symm.trans h.2)
    exact ⟨excl,fun h => Classical.byContradiction fun n => excl ⟨inside P n,h⟩,outside P⟩

end Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.InOut
