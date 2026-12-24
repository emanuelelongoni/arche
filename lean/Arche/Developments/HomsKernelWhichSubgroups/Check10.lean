import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
namespace Arche.Developments.HomsKernelWhichSubgroups.Check10

def only {X : Type*} (value right wrong₁ wrong₂ : X) :=
  value = right ∧ value ≠ wrong₁ ∧ value ≠ wrong₂

/-- The letters numbered 0, 1, 2 have an actual, unique product. -/
def label (x : ZMod 6) : ZMod 3 := x.val

theorem uniqueProduct :
    ∃! m : ZMod 3 → ZMod 3 → ZMod 3, ∀ x y, label (x+y) = m (label x) (label y) := by
  have law : ∀ x y, label (x+y) = label x + label y := by decide
  refine ⟨(· + ·), law, ?_⟩
  intro m hm
  have onto : ∀ x : ZMod 3, ∃ a, label a = x := by decide
  funext x y
  obtain ⟨a,rfl⟩ := onto x
  obtain ⟨b,rfl⟩ := onto y
  exact (hm a b).symm.trans (law a b)

theorem certificate {X : Type*} [Group X] (p q r : X)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (f : ZMod 6 → X) (h : ∀ a b, f (a+b) = f a * f b)
    (hp : f 0 = p ∧ f 3 = p) (hq : f 1 = q ∧ f 4 = q) (hr : f 2 = r ∧ f 5 = r) :
    (∃! m : ZMod 3 → ZMod 3 → ZMod 3, ∀ x y, label (x+y) = m (label x) (label y)) ∧
    only (q*q) r p q ∧ only (q*r) p q r ∧ only 1 p q r ∧ only q⁻¹ r p q := by
  refine ⟨uniqueProduct, ?_⟩
  have qq : q*q = r := by rw [← hq.1, ← h, show (1+1 : ZMod 6) = 2 by decide, hr.1]
  have prod : q*r = p := by rw [← hq.1, ← hr.1, ← h, show (1+2 : ZMod 6) = 3 by decide, hp.2]
  have e : (1 : X) = p := by
    have hz := h 0 0
    rw [zero_add, hp.1] at hz
    exact mul_left_cancel ((mul_one p).trans hz)
  have inv : q⁻¹ = r := by rw [← inv_mul_cancel_left q r, prod, ← e, mul_one]
  rw [qq, prod, e, inv]
  exact ⟨⟨rfl, pr.symm, qr.symm⟩, ⟨rfl, pq, pr⟩, ⟨rfl, pq, pr⟩, ⟨rfl, pr.symm, qr.symm⟩⟩

#print axioms certificate
end Arche.Developments.HomsKernelWhichSubgroups.Check10
