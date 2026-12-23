import Mathlib
noncomputable section
namespace Arche.Lessons.Loops.TopologicalGroup
open scoped unitInterval
open Set.Icc
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
abbrev L (G : Type*) [Group G] [TopologicalSpace G] := Path (1:G) 1
def pt (a b : L G) : L G := (a.mul b).cast (one_mul _).symm (one_mul _).symm
@[simp] lemma app (a b : L G) (s : I) : pt a b s = a s * b s := rfl

lemma descend {a b c d : L G} (h : a.Homotopic c) (k : b.Homotopic d) :
    (pt a b).Homotopic (pt c d) := by
  obtain ⟨H⟩ := h
  obtain ⟨K⟩ := k
  exact ⟨{
    toFun := fun p => H p * K p
    continuous_toFun := by fun_prop
    map_zero_left := by simp
    map_one_left := by simp
    prop' := by intro t x hx; rcases hx with rfl | hx; · simp
                obtain rfl : x = 1 := hx
                simp }⟩

abbrev Q (G : Type*) [Group G] [TopologicalSpace G] := Path.Homotopic.Quotient (1:G) 1
open Path.Homotopic.Quotient
def times : Q G → Q G → Q G :=
  Quotient.lift₂ (fun a b => mk (pt a b)) (fun _ _ _ _ h k => Quotient.sound (descend h k))

lemma exchange (a b c d : L G) :
    pt (a.trans b) (c.trans d) = (pt a c).trans (pt b d) := by
  ext s
  simp only [app, Path.trans_apply]
  split <;> rfl

omit [IsTopologicalGroup G] in
lemma abelian (h : ∀ a b : L G, (a.trans b).Homotopic (b.trans a)) :
    ∀ x y : FundamentalGroup G 1, x*y = y*x := by
  intro x y
  suffices ∀ p q : Q G, p.trans q = q.trans p from by
    rw [FundamentalGroup.mul_def, FundamentalGroup.mul_def, this y.asHom x.asHom]
  intro p q
  induction p,q using Path.Homotopic.Quotient.ind₂ with
  | mk a b => exact Quotient.sound (h a b)

/-- top.loops.topological-group.proof-by-two-products -/
theorem products (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    (∀ x y : FundamentalGroup G 1, x*y = y*x) ∧
    ∀ a b : L G, (a.trans b).Homotopic (pt a b) := by
  let e := Path.refl (1:G)
  have right (a : L G) : pt a e = a := by ext; simp [e]
  have left (a : L G) : pt e a = a := by ext; simp [e]
  have eq (a b : L G) : (a.trans b).Homotopic (pt a b) := by
    have H := descend (Path.Homotopic.trans_refl a) (Path.Homotopic.refl_trans b)
    rw [exchange, right, left] at H
    exact H
  refine ⟨abelian ?_, eq⟩
  intro a b
  have H := descend (Path.Homotopic.refl_trans a) (Path.Homotopic.trans_refl b)
  rw [exchange, left, right] at H
  exact (eq a b).trans H.symm

def diag : Path (0:I) 1 := ⟨⟨id, continuous_id⟩, rfl, rfl⟩
lemma deform (a b : L G) (p q : Path (0:I) 1) (r : L G)
    (hr : ∀ s, a (p s) * b (q s) = r s) : r.Homotopic (pt a b) := by
  let F (z : I × I) := a z.1 * b z.2
  have cf : Continuous F := by unfold F; fun_prop
  exact ⟨{
    toFun := fun z => F (convexComb (p z.2) z.2 z.1, convexComb (q z.2) z.2 z.1)
    continuous_toFun := by apply cf.comp; unfold convexComb; fun_prop
    map_zero_left := by simp [F,hr]
    map_one_left := by simp [F]
    prop' := by intro t x hx; rcases hx with rfl | hx; · simp [F]
                obtain rfl : x = 1 := hx
                simp [F] }⟩

/-- top.loops.topological-group.proof-by-a-square -/
theorem square (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    (∀ x y : FundamentalGroup G 1, x*y = y*x) ∧
    ∀ a b : L G, (a.trans b).Homotopic (pt a b) := by
  have lower (a b : L G) := deform a b (diag.trans (.refl 1)) ((Path.refl 0).trans diag)
    (a.trans b) (by intro s; simp only [Path.trans_apply]; split <;> simp [diag])
  refine ⟨abelian ?_, lower⟩
  intro a b
  have upper := deform a b ((Path.refl 0).trans diag) (diag.trans (.refl 1))
    (b.trans a) (by intro s; simp only [Path.trans_apply]; split <;> simp [diag])
  exact (lower a b).trans upper.symm
end Arche.Lessons.Loops.TopologicalGroup
