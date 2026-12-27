import Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields2.Presentation
import Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields2.Action
import Mathlib
namespace Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields2.Fano
open Relations Matrix
open Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Seven
abbrev GL3 := GeneralLinearGroup (Fin 3) (ZMod 2)
noncomputable section
def X : GL3 := GeneralLinearGroup.mkOfDetNeZero !![0,0,1;1,0,1;0,1,0]
  (by rw [det_fin_three]; decide)
def Y : GL3 := GeneralLinearGroup.mkOfDetNeZero !![1,0,0;0,0,1;0,1,1]
  (by rw [det_fin_three]; decide)
def Z : GL3 := GeneralLinearGroup.mkOfDetNeZero !![1,0,0;0,0,1;0,1,0]
  (by rw [det_fin_three]; decide)

set_option maxHeartbeats 1000000 in
lemma matrix_laws : laws X Y Z := by
  unfold laws
  rw [mul_inv_eq_iff_eq_mul]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply Units.ext <;> decide +kernel

lemma nonidentity : X ≠ 1 := by
  intro h
  have e := congrArg (fun u : GL3 => u.val 0 0) h
  exact (by decide : (0 : ZMod 2) ≠ 1) e

theorem certificate :
    Nat.card GL3 = 168 ∧ Nat.card {v : Fin 3 → ZMod 2 // v ≠ 0} = 7 ∧
    (∃ ρ : GL3 →* Equiv.Perm {v : Fin 3 → ZMod 2 // v ≠ 0},
      Function.Injective ρ ∧ ∀ A v, (ρ A v).val = A.val *ᵥ v.val) ∧
    (∃! e : L ≃* GL3, e a = X ∧ e b = Y ∧ e c = Z) ∧
    IsSimpleGroup GL3 ∧
    ∀ j : Fin 5, {x : GL3 | orderOf x = ![1,2,3,4,7] j}.ncard = ![1,21,56,42,48] j := by
  obtain ⟨card,vec,act⟩ := Action.action
  obtain ⟨p,pa,pb,pc⟩ := Presentation.certificate.1
  obtain ⟨f,fa,fb,fc⟩ := build matrix_laws
  let g := f.comp p.symm.toMonoidHom
  have ga : g a = X := by simp [g,← pa,fa]
  have gb : g b = Y := by simp [g,← pb,fb]
  have gc : g c = Z := by simp [g,← pc,fc]
  let : IsSimpleGroup L := seven.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have inj : Function.Injective g := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    rcases Subgroup.Normal.eq_bot_or_eq_top g.ker with h|h
    · exact h
    have mem : a ∈ g.ker := by rw [h]; trivial
    exact (nonidentity (ga.symm.trans (MonoidHom.mem_ker.mp mem))).elim
  let e := MulEquiv.ofBijective g (inj.bijective_of_nat_card_le (by rw [card,psl]))
  refine ⟨card,vec,act,⟨e,⟨ga,gb,gc⟩,?_⟩,e.symm.isSimpleGroup,?_⟩
  · rintro h ⟨ha,hb,hc⟩
    have eq : h.toMonoidHom.comp p.toMonoidHom = g.comp p.toMonoidHom := by
      apply PresentedGroup.ext
      intro i
      change h (p (gen i)) = g (p (gen i))
      fin_cases i <;> simp [pa,pb,pc,ha,hb,hc,ga,gb,gc]
    apply MulEquiv.ext
    intro x
    obtain ⟨y,rfl⟩ := p.surjective x
    exact DFunLike.congr_fun eq y
  · intro j
    rw [← seven.2.2.2.2.2.1 j, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    symm
    exact Nat.card_congr (e.toEquiv.subtypeEquiv fun x => (e.orderOf_eq x).symm.congr_left)

end
end Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields2.Fano
