import Mathlib

open Matrix.SpecialLinearGroup
open scoped MatrixGroups LinearAlgebra.Projectivization Pointwise commutatorElement

namespace Arche.Lessons.Astra.LinearPslSimple1.Shared
variable {F : Type*} [Field F] {n : ℕ}

set_option maxHeartbeats 800000

lemma elementary {i j : Fin n} (h : i ≠ j) (a : F) (ha : a ≠ 0) :
    diag2n h a ha = transvection h (a - 1) * transvection h.symm 1 *
      transvection h (a⁻¹ - 1) * transvection h.symm (-a) := by
  apply Subtype.ext
  simp only [diag2n_coe, coe_mul, transvection_coe]
  ext r s
  by_cases hr : i = r <;> by_cases hr' : j = r <;>
    by_cases hs : i = s <;> by_cases hs' : j = s <;>
    simp_all [Matrix.diagonal_apply, Matrix.mul_add, Matrix.add_mul,
      Matrix.one_apply, h.symm, eq_comm]
  all_goals grind

lemma generate [Nontrivial (Fin n)] (H : Subgroup SL(n,F))
    (h : ∀ (i j : Fin n) (hne : i ≠ j) (c : F), transvection hne c ∈ H) :
    H = ⊤ := by
  refine top_le_iff.mp fun x _ ↦ diagonal_transvection_induction' (· ∈ H) x ?_ h
    (fun _ _ ↦ H.mul_mem)
  intro i j hij c hc
  rw [elementary hij c hc]
  exact H.mul_mem (H.mul_mem (H.mul_mem (h ..) (h ..)) (h ..)) (h ..)

lemma elementary_comm {i j k : Fin n} (h : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j) (a : F) :
    ⁅transvection hik a, transvection hkj 1⁆ = transvection h a := by
  rw [commutatorElement_def, transvection_inv, transvection_inv]
  apply Subtype.ext
  simp [coe_mul, transvection_coe, Matrix.mul_add, Matrix.add_mul,
    h.symm, hik.symm, hkj.symm, ← Matrix.single_neg]
  abel

def Good (n : ℕ) (F : Type*) : Prop := n = 2 → Nat.card F ≠ 2 ∧ Nat.card F ≠ 3

theorem perfect (hn : 2 ≤ n) (hF : Good n F) : commutator SL(n,F) = ⊤ := by
  classical
  by_cases hn2 : n = 2
  · subst n
    obtain ⟨a, ha⟩ : ∃ a : F, a ∉ ({0,1,-1} : Finset F) := by
      cases finite_or_infinite F with
      | inr hi => exact Infinite.exists_notMem_finset _
      | inl hf =>
        let := Fintype.ofFinite F
        have h := hF rfl
        have h' := Fintype.one_lt_card (α := F)
        rw [Nat.card_eq_fintype_card] at h
        have ht : ({0,1,-1} : Finset F).card ≤ 3 := by
          exact le_trans (Finset.card_insert_le ..)
            (Nat.succ_le_succ (Finset.card_le_two ..))
        obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (show ({0,1,-1} : Finset F).card < Finset.univ.card by
            rw [Finset.card_univ]; omega)
        exact ⟨a, ha⟩
    simp at ha
    exact Matrix.SL2.commutator_eq_top ha.1
      (fun he ↦ (sq_eq_one_iff.mp he).elim ha.2.1 ha.2.2)
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  apply generate
  intro i j hij c
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({i,j} : Finset (Fin n)).card < Finset.univ.card by
      rw [Finset.card_univ, Fintype.card_fin]
      have : ({i,j} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      omega)
  simp at hk
  rw [← elementary_comm hij (Ne.symm hk.1) hk.2 c]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

abbrev Points (n : ℕ) (F : Type*) [Field F] := ℙ F (Fin n → F)

noncomputable def family [Nontrivial (Fin n)] :
    MulAction.IwasawaStructure SL(n,F) (Points n F) where
  T p := lineStab p.submodule
  is_comm p := by
    rw [← Projectivization.mk_rep p, Projectivization.submodule_mk]
    exact lineStab_isMulCommutative_of_span p.rep
  is_conj g p := by rw [PSL.smul_submodule, lineStab_smul]
  is_generator := by
    apply generate
    intro i j h c
    let p := Projectivization.mk F (Pi.single i 1 : Fin n → F) (Pi.single_ne_zero_iff.mpr one_ne_zero)
    apply (le_iSup (fun x : Points n F ↦ lineStab x.submodule) p : _ ≤ _)
    rw [show p.submodule = _ from Projectivization.submodule_mk ..]
    exact SL2Gen.transvection_mem_lineStab h c

theorem dichotomy (hn : 2 ≤ n) (N : Subgroup SL(n,F)) [N.Normal] :
    N ≤ Subgroup.center SL(n,F) ∨ commutator SL(n,F) ≤ N := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  by_cases h : MulAction.fixedPoints N (Points n F) = Set.univ
  · left
    rw [← Projectivization.SL_mulAction_ker]
    intro g hg
    apply MonoidHom.mem_ker.mpr
    ext p
    exact Set.eq_univ_iff_forall.mp h p ⟨g,hg⟩
  · exact .inr (family.commutator_le N h)

theorem simple (hn : 2 ≤ n) (hf : Good n F) : IsSimpleGroup PSL(n,F) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  refine IsSimpleGroup.mk ?_
  intro N hN
  let q := QuotientGroup.mk' (Subgroup.center SL(n,F))
  have hs := QuotientGroup.mk'_surjective (Subgroup.center SL(n,F))
  rcases dichotomy hn (N.comap q) with h | h
  · left
    apply N.eq_bot_iff_forall.mpr
    intro g hg
    obtain ⟨a,rfl⟩ := hs g
    exact QuotientGroup.eq_one_iff _ |>.mpr (h (show a ∈ N.comap q from hg))
  · right
    rw [perfect hn hf] at h
    apply top_le_iff.mp
    intro g _
    obtain ⟨a,rfl⟩ := hs g
    exact h (Subgroup.mem_top a)
end Arche.Lessons.Astra.LinearPslSimple1.Shared
