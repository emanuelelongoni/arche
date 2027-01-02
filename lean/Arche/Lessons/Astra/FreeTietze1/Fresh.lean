import Arche.Lessons.Astra.FreeTietze1.ElimWords
import Arche.Lessons.Astra.FreeTietze1.Preserve
import Arche.Lessons.Astra.FreeTietze1.Union
open Filter Topology
namespace Arche.Lessons.Astra.FreeTietze1.Fresh
open Shared Set
noncomputable section
open Classical
variable {A : Type*} {X Y Z : Set A} {R S T : Set (W A)} {w : W A} {z : A}
open Moves Preserve ElimWords
def CanRename (A : Type*) :=
  ∀ {X : Set A} {R : Set (W A)} {x y : A}, Ok X R → x ∈ X → y ∉ X →
    ∃ e : P X R ≃* P (insert y (X \ {x})) (sub x [(y,true)] '' R),
      R.Finite → ∃ n, Chain X R (insert y (X \ {x})) (sub x [(y,true)] '' R) n e

lemma fresh [Infinite A] (ren : CanRename A) (fy : Y.Finite) (U : Set A) (fu : U.Finite)
    (fx : X.Finite) (fr : R.Finite) (ok : Ok X R) (le : X ∩ Y ⊆ U) :
    ∃ Z T, Disjoint Z Y ∧ Z.Finite ∧ T.Finite ∧ Ok Z T ∧ Z.ncard ≤ X.ncard ∧
      T.ncard ≤ R.ncard ∧ ∃ n e, Chain X R Z T n e := by
  induction U,fu using Set.Finite.induction_on generalizing X R with
  | empty =>
    exact ⟨X,R,Set.disjoint_iff_inter_eq_empty.mpr (subset_empty_iff.mp le),fx,fr,ok,
      le_rfl,le_rfl,_,_,.refl _ _⟩
  | @insert x U hx hu ih =>
    by_cases h : x ∈ X
    · obtain ⟨y,hy⟩ := (fx.union fy).exists_notMem
      let Z := insert y (X \ {x})
      let f := sub x [(y,true)]
      have z : y ∉ X := fun h => hy (Or.inl h)
      have l : Z ∩ Y ⊆ U := by
        intro t ht
        rcases ht with ⟨rfl|⟨tx,ne⟩,ty⟩
        · exact (hy (Or.inr ty)).elim
        exact (le ⟨tx,ty⟩).resolve_left ne
      have o : Ok Z (f '' R) := by
        rintro _ ⟨w,hw,rfl⟩
        apply sub_uses (by simp [Uses,Z] : Uses Z [(y,true)])
        apply (ok w hw).mono
        intro t ht
        by_cases e : t = x
        · exact Or.inl e
        exact Or.inr (Or.inr ⟨ht,e⟩)
      obtain ⟨e,ce⟩ := ren ok h z
      obtain ⟨n,cn⟩ := ce fr
      obtain ⟨D,T,d,fd,ft,ot,k,j,m,a,ca⟩ := ih ((fx.sdiff).insert y) (fr.image f) o l
      have b : Z.ncard ≤ X.ncard := (ncard_insert_le _ _).trans (by
        rw [ncard_sdiff_singleton_add_one h fx])
      exact ⟨D,T,d,fd,ft,ot,k.trans b,j.trans (ncard_image_le fr),_,_,cn.trans ca⟩
    · exact ih fx fr ok (fun t ht => (le ht).resolve_left (by rintro rfl;exact h ht.1))

def bound (X Y : Set A) (R S : Set (W A)) := 6*X.ncard + 2*Y.ncard + 3*R.ncard + S.ncard

lemma connect [Infinite A] (ren : CanRename A) (ok : Ok X R) (os : Ok Y S)
    (fx : X.Finite) (fy : Y.Finite) (fr : R.Finite) (fs : S.Finite)
    (θ : P X R ≃* P Y S) : Chain X R Y S (bound X Y R S) θ := by
  obtain ⟨Z,T,d,fz,ft,ot,k,j,_,e,_⟩ :=
    fresh ren (fx.union fy) X fx fx fr ok inter_subset_left
  have h := Union.disjoint ok ot fx fz fr ft (disjoint_union_right.mp d).1.symm e
  have g := Union.disjoint ot os fz fy ft fs (disjoint_union_right.mp d).2 (e.symm.trans θ)
  have E : e.trans (e.symm.trans θ) = θ := by ext; simp
  rw [← E]
  exact (h.trans g).weaken (by unfold bound; omega)
end
end Arche.Lessons.Astra.FreeTietze1.Fresh
