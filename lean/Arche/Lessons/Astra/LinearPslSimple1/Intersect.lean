import Arche.Lessons.Astra.LinearPslSimple1.Shared
import Arche.Lessons.CertFour.LinBasics.Centre

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups commutatorElement
namespace Arche.Lessons.Astra.LinearPslSimple1.Intersect
variable {F : Type*} [Field F] {n : ℕ}

private lemma central (hn : 2 ≤ n) (hf : Shared.Good n F) (g : GL (Fin n) F)
    (hc : ∀ s : SL(n,F), ⁅g,toGL s⁆ ∈ Subgroup.center (GL (Fin n) F)) :
    g ∈ Subgroup.center (GL (Fin n) F) := by
  -- Scalar commutators make the commutator in the second slot a homomorphism.
  let f : SL(n,F) →* Subgroup.center (GL (Fin n) F) := {
    toFun := fun s => ⟨⁅g,toGL s⁆,hc s⟩
    map_one' := by apply Subtype.ext; simp [commutatorElement_def]
    map_mul' := by
      intro s t
      apply Subtype.ext
      change ⁅g,toGL (s*t)⁆ = ⁅g,toGL s⁆ * ⁅g,toGL t⁆
      rw [map_mul,commutatorElement_mul_right_eq_mul_conj,
        mul_assoc _ (toGL s), Subgroup.mem_center_iff.mp (hc t) (toGL s)]
      group }
  have hk := Group.Abelianization.commutator_le_ker f
  rw [Shared.perfect hn hf] at hk
  have hm (s : SL(n,F)) : g * toGL s = toGL s * g := by
    apply commutatorElement_eq_one_iff_mul_comm.mp
    exact congrArg Subtype.val (MonoidHom.mem_ker.mp (hk (Subgroup.mem_top s)))
  obtain ⟨a,ha⟩ := mem_range_scalar_of_commute_transvectionStruct (M := g.val)
    (fun t => congrArg Units.val (hm ⟨t.toMatrix,t.det⟩).symm)
  apply Subgroup.mem_center_iff.mpr
  intro y
  apply Units.ext
  change y.val * g.val = g.val * y.val
  rw [← ha]
  exact (scalar_commute (n := Fin n) a (Commute.all a) y.val).symm

theorem gl (hn : 2 ≤ n) (hf : Shared.Good n F)
    (hs : ∀ N : Subgroup SL(n,F), N.Normal ↔ N ≤ Subgroup.center SL(n,F) ∨ N = ⊤)
    (N : Subgroup (GL (Fin n) F)) (hN : N.Normal) :
    N ≤ Subgroup.center (GL (Fin n) F) ∨ (toGL : SL(n,F) →* GL (Fin n) F).range ≤ N := by
  rcases (hs (N.comap toGL)).mp (by infer_instance) with h | h
  · left
    intro g hg
    apply central hn hf
    intro s
    have hm : ⁅g,toGL s⁆ ∈ N := by
      rw [commutatorElement_def, mul_assoc, mul_assoc, ← mul_assoc (toGL s)]
      exact N.mul_mem hg (Subgroup.Normal.conj_mem _ (N.inv_mem hg) _)
    have ht : ⁅g,toGL s⁆ ∈ (toGL : SL(n,F) →* GL (Fin n) F).range := by
      rw [range_toGL_eq_ker_det,MonoidHom.mem_ker,map_commutatorElement,
        commutatorElement_eq_one_iff_commute]
      exact Commute.all _ _
    obtain ⟨a,ha⟩ := ht
    rw [← ha] at hm ⊢
    have z := CertFour.LinBasics.Centre.byTransvections F n (by omega)
    exact (z.2.1.2 a).mp (h hm)
  · right
    rw [MonoidHom.range_eq_map,Subgroup.map_le_iff_le_comap,h]

end Arche.Lessons.Astra.LinearPslSimple1.Intersect
