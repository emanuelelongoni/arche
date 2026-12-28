import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevTopCohomologyUniversalADayAhead1.Orientation

noncomputable section

variable {V : Type*} (G : SimpleGraph V) (R : Type*) [Field R]

theorem exists_orientation : ∃ o : G.edgeSet → G.Dart, ∀ e, (o e).edge = e.val := by
  refine Classical.axiomOfChoice (β := fun _ : G.edgeSet => G.Dart) (r := fun e d => d.edge = e.val) ?_
  rintro ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ u v => exact ⟨⟨(u,v), he⟩, rfl⟩

def cochains : Submodule R (G.Dart → R) where
  carrier := {f | ∀ d : G.Dart, f d.symm = -f d}
  zero_mem' := fun d => (neg_zero : -(0:R) = 0).symm
  add_mem' := by
    intro f h hf hh d
    simp only [Pi.add_apply, hf d, hh d, neg_add]
  smul_mem' := by
    intro a f hf d
    simp only [Pi.smul_apply, hf d, smul_neg]

theorem mem_cochains (f : G.Dart → R) :
    f ∈ cochains G R ↔ ∀ d : G.Dart, f d.symm = -f d := Iff.rfl

def diff : (V → R) →ₗ[R] cochains G R where
  toFun g := ⟨fun d => g d.snd - g d.fst, fun d => (neg_sub _ _).symm⟩
  map_add' g h := by
    apply Subtype.ext
    funext d
    change (g d.snd + h d.snd) - (g d.fst + h d.fst) =
      (g d.snd - g d.fst) + (h d.snd - h d.fst)
    abel
  map_smul' a g := by
    apply Subtype.ext
    funext d
    exact (smul_sub a (g d.snd) (g d.fst)).symm

theorem diff_apply (g : V → R) (d : G.Dart) :
    (diff G R g).val d = g d.snd - g d.fst := rfl

variable (o : G.edgeSet → G.Dart) (ho : ∀ e, (o e).edge = e.val)

private def underlying (d : G.Dart) : G.edgeSet := ⟨d.edge, d.edge_mem⟩

/-- Extending by negation specifies both directions, including in characteristic two. -/
def pick : cochains G R ≃ₗ[R] (G.edgeSet → R) := by
  classical
  let extend (f : G.edgeSet → R) (d : G.Dart) :=
    if o (underlying G d) = d then f (underlying G d) else -f (underlying G d)
  have he (f : G.edgeSet → R) (e : G.edgeSet) : extend f (o e) = f e := by
    have hu : underlying G (o e) = e := Subtype.ext (ho e)
    simp [extend, hu]
  have hr (f : G.edgeSet → R) (e : G.edgeSet) : extend f (o e).symm = -f e := by
    have hu : underlying G (o e).symm = e := Subtype.ext ((o e).edge_symm.trans (ho e))
    simp [extend, hu, Ne.symm (o e).symm_ne]
  have cases' (d : G.Dart) : ∃ e, d = o e ∨ d = (o e).symm :=
    ⟨underlying G d, (SimpleGraph.dart_edge_eq_iff _ _).mp (ho (underlying G d)).symm⟩
  have good (f : G.edgeSet → R) : extend f ∈ cochains G R := by
    intro d
    obtain ⟨e, rfl | rfl⟩ := cases' d
    · rw [hr, he]
    · rw [SimpleGraph.Dart.symm_symm, he, hr, neg_neg]
  refine {
    toFun := fun f e => f.val (o e)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    invFun := fun f => ⟨extend f, good f⟩
    right_inv := fun f => funext (he f)
    left_inv := ?_ }
  intro f
  apply Subtype.ext
  funext d
  change extend (fun e => f.val (o e)) d = f.val d
  obtain ⟨e, rfl | rfl⟩ := cases' d
  · exact he (fun i => f.val (o i)) e
  · exact (hr (fun i => f.val (o i)) e).trans (f.property (o e)).symm

theorem pick_apply (f : cochains G R) (e : G.edgeSet) :
    pick G R o ho f e = f.val (o e) := rfl

theorem pick_diff (g : V → R) (e : G.edgeSet) :
    pick G R o ho (diff G R g) e = g (o e).snd - g (o e).fst := rfl

end

end Arche.Lessons.Astra.ClaimsDevTopCohomologyUniversalADayAhead1.Orientation
