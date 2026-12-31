import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids3.Atlas
open ComplexConjugate Set
noncomputable section

abbrev Four := (ℂ × ℂ) × (ℂ × ℂ)
abbrev Plane := ℂ × ℂ
abbrev Space := Four × Four

/-- Swap the two homogeneous coordinates. -/
def rev (b : Bool) (x : Four) : Four :=
  if b then ((x.2.2,x.2.1),(x.1.2,x.1.1)) else x

@[simp] lemma twice (b : Bool) (x : Four) : rev b (rev b x) = x := by cases b <;> rfl
@[simp] lemma other (b : Bool) (x : Four) : rev b (rev (!b) x) = rev true x := by cases b <;> rfl
@[fun_prop] lemma rev_cont (b : Bool) : Continuous (rev b) := by
  cases b <;> unfold rev <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

def den (t : ℂ) := 1 + t * conj t
lemma dn (t : ℂ) : den t ≠ 0 := by
  rw [den, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_one, ← Complex.ofReal_add]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

/-- Record a line by its orthogonal projection matrix in the slope chart. -/
def line (t : ℂ) : Four := ((1 / den t, conj t / den t),(t / den t, t*conj t / den t))
def cone (k : ℕ) (w t : ℂ) : Four := ((w,w*t),(w*t^(k-1),w*t^k))
def chart (k : ℕ) (b : Bool) (p : Plane) : Space :=
  (rev b (cone k p.1 p.2), rev b (line p.2))
def trans (k : ℕ) (p : Plane) : Plane := (p.1*p.2^k, p.2⁻¹)

def X (k : ℕ) : Set Space := {x | ∃ b p, chart k b p = x}
def dom (b : Bool) : Set Space := {x | (rev b x.2).1.1 ≠ 0}
def coord (b : Bool) (x : Space) : Plane :=
  ((rev b x.1).1.1, (rev b x.2).2.1 / (rev b x.2).1.1)

variable {k : ℕ}
@[fun_prop] lemma chart_cont (k : ℕ) (b : Bool) : Continuous (chart k b) := by
  unfold chart line cone
  have hd : Continuous den := by unfold den; fun_prop
  fun_prop (disch := intro p; exact dn _)

lemma domain (b : Bool) : IsOpen (dom b) :=
  isOpen_ne_fun (by fun_prop) continuous_const

lemma coord_cont (b : Bool) : ContinuousOn (coord b) (dom b) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  unfold coord
  fun_prop (disch := exact hx)

lemma inside (k : ℕ) (b : Bool) (p : Plane) : chart k b p ∈ dom b := by
  simp [dom, chart, cone, line, dn]

lemma recover (k : ℕ) (b : Bool) (p : Plane) : coord b (chart k b p) = p := by
  simp [coord, chart, cone, line, dn]

lemma overlap (k : ℕ) (b : Bool) (p : Plane) : chart k (!b) p ∈ dom b ↔ p.2 ≠ 0 := by
  simp [dom, chart, line, other]
  cases b <;> simp [rev, dn]

lemma switch (hk : 2 ≤ k) (b : Bool) (p : Plane) (ht : p.2 ≠ 0) :
    chart k (!b) p = chart k b (trans k p) := by
  have hc : conj p.2 ≠ 0 := by simpa
  have h1 : rev true (line p.2) = line p.2⁻¹ := by
    have e : den p.2⁻¹ = den p.2 / (p.2 * conj p.2) := by
      simp only [den, map_inv₀]; field_simp; ring
    have hd := dn p.2
    simp only [rev, line, ite_true, e, map_inv₀, Prod.mk.injEq]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> field_simp
  have h2 : rev true (cone k p.1 p.2) = cone k (p.1*p.2^k) p.2⁻¹ := by
    have e : p.2^k = p.2^(k-1)*p.2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    simp only [rev, cone, ite_true, inv_pow, Prod.mk.injEq]
    refine ⟨⟨trivial,?_⟩,⟨?_,?_⟩⟩ <;> rw [e] <;> field_simp
  have aux (x : Four) : rev (!b) x = rev b (rev true x) := by cases b <;> rfl
  simp only [chart, trans, aux, h1, h2]

lemma image (hk : 2 ≤ k) (b : Bool) : range (chart k b) = X k ∩ dom b := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨⟨b,p,rfl⟩,inside _ _ _⟩
  · rintro ⟨⟨c,p,rfl⟩,h⟩
    by_cases e : c = b
    · exact ⟨p, by rw [e]⟩
    have ec : c = !b := by cases b <;> cases c <;> simp_all
    subst c
    exact ⟨_,(switch hk b p ((overlap _ _ _).mp h)).symm⟩

lemma analytic_change (hk : 2 ≤ k) (b : Bool) (p : Plane) (ht : p.2 ≠ 0) :
    coord b (chart k (!b) p) = trans k p ∧ DifferentiableAt ℂ (trans k) p := by
  rw [switch hk b p ht, recover]
  exact ⟨rfl, by unfold trans; fun_prop (disch := exact ht)⟩

end
end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids3.Atlas
