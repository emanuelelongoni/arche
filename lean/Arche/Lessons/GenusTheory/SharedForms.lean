import Mathlib
import Arche.Lessons.GenusTheory.Composition

/-! The class of a form in the ideal class group, and the reduction of forms (the count of
`nt.ideals.forms`, cited by `nt.genus.eg-two-discriminants`). -/

namespace Arche.Lessons.GenusTheory.SharedForms
open QuadraticAlgebra Ideal nonZeroDivisors
open Arche.Lessons.QuadraticIdeals
open Arche.Lessons.QuadraticIdeals.Forms (Form eval equivalent)
open Shared
noncomputable section
variable {d k : ℤ} [hD : Disc d k]

/-- Two oriented bases of one ideal differ by a matrix of determinant `1`. -/
lemma basis_change {I : Ideal (R d k)} {α β α' β' : R d k} (h : IsBasis I α β)
    (h' : IsBasis I α' β') : ∃ m : Forms.Pair, Forms.det m = 1 ∧
      α = (m.x : R d k) * α' + (m.y : R d k) * β' ∧ β = (m.z : R d k) * α' + (m.w : R d k) * β' := by
  obtain ⟨x, y, e1⟩ := (h'.1 α).mp ((h.1 α).mpr ⟨1, 0, by simp⟩)
  obtain ⟨z, w, e2⟩ := (h'.1 β).mp ((h.1 β).mpr ⟨0, 1, by simp⟩)
  refine ⟨⟨x, y, z, w⟩, ?_, e1, e2⟩
  have d1 := h.det
  have d2 := h'.det
  have pos := h'.2
  rw [orient] at pos
  apply mul_right_cancel₀ pos.ne'
  rw [one_mul]
  conv_rhs => rw [d2, ← d1]
  rw [e1, e2]
  simp [Forms.det, pair]; ring

lemma IsBasis.smul {I : Ideal (R d k)} {α β x : R d k} (h : IsBasis I α β) (hx : x ≠ 0) :
    IsBasis (span {x} * I) (x * α) (x * β) := by
  refine ⟨fun z => ?_, ?_⟩
  · rw [mem_span_singleton_mul]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨a, b, rfl⟩ := (h.1 w).mp hw
      exact ⟨a, b, by ring⟩
    · rintro ⟨a, b, rfl⟩
      exact ⟨_, (h.1 _).mpr ⟨a, b, rfl⟩, by ring⟩
  · have := mul_pos (norm_pos hx) h.2
    convert this using 1
    simp [nm, norm_def]; ring

/-- Ideals are in one class if and only if their forms are equivalent. -/
theorem class_iff {I J : (Ideal (R d k))⁰} {f g : Form (d ^ 2 - 4 * k)}
    (hf : Belongs f (I : Ideal (R d k))) (hg : Belongs g (J : Ideal (R d k))) :
    ClassGroup.mk0 I = ClassGroup.mk0 J ↔ equivalent f g := by
  have pI : (absNorm (I : Ideal (R d k)) : ℤ) ≠ 0 := by exact_mod_cast (absNorm_pos hf.ne_bot).ne'
  have pJ : (absNorm (J : Ideal (R d k)) : ℤ) ≠ 0 := by exact_mod_cast (absNorm_pos hg.ne_bot).ne'
  obtain ⟨α, β, bI, eI⟩ := hf
  obtain ⟨α', β', bJ, eJ⟩ := hg
  constructor
  · intro h
    obtain ⟨x, y, hx, hy, e⟩ := ClassGroup.mk0_eq_mk0_iff.mp h
    have b1 := IsBasis.smul bI hx
    rw [e] at b1
    obtain ⟨m, dm, e1, e2⟩ := basis_change b1 (IsBasis.smul bJ hy)
    refine ⟨m, dm, fun u v => ?_⟩
    have n1 := congrArg (fun K => (absNorm K : ℤ)) e
    simp only [map_mul, Nat.cast_mul, absNorm_elem] at n1
    have prod : x * ((u : R d k) * α + (v : R d k) * β) =
        y * (((m.x * u + m.z * v : ℤ) : R d k) * α' + ((m.y * u + m.w * v : ℤ) : R d k) * β') := by
      push_cast
      linear_combination (u : R d k) * e1 + (v : R d k) * e2
    have n2 := congrArg nm prod
    have mu (a b : R d k) : nm (a * b) = nm a * nm b := map_mul _ _ _
    rw [mu, mu, eI, eJ, ← mul_assoc, ← mul_assoc] at n2
    rw [← n1] at n2
    exact mul_left_cancel₀ (mul_ne_zero (norm_pos hx).ne' pI) n2
  · rintro ⟨m, dm, e⟩
    -- the basis of `J` for which its form is `f`
    let γ := (m.x : R d k) * α' + (m.y : R d k) * β'
    let δ := (m.z : R d k) * α' + (m.w : R d k) * β'
    have eJ' (u v : ℤ) : nm ((u : R d k) * γ + (v : R d k) * δ) =
        absNorm (J : Ideal (R d k)) * eval f u v := by
      rw [e, ← eJ]; congr 1; simp only [γ, δ]; push_cast; ring
    have dd : Forms.det (pair γ δ) = absNorm (J : Ideal (R d k)) := by
      have : Forms.det (pair γ δ) = Forms.det m * Forms.det (pair α' β') := by
        simp [Forms.det, pair, γ, δ]; ring
      rw [this, dm, one_mul, bJ.det]
    have mem (z : R d k) : z ∈ (J : Ideal (R d k)) ↔ ∃ u v : ℤ, z = u * γ + v * δ := by
      rw [bJ.1]
      have dm' : m.x * m.w - m.y * m.z = 1 := dm
      have dR : (m.x : R d k) * m.w - m.y * m.z = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → R d k) dm'
      constructor
      · rintro ⟨a, b, rfl⟩
        refine ⟨a * m.w - b * m.z, b * m.x - a * m.y, ?_⟩
        simp only [γ, δ]; push_cast
        linear_combination (-(a : R d k) * α' - b * β') * dR
      · rintro ⟨u, v, rfl⟩
        exact ⟨u * m.x + v * m.z, u * m.y + v * m.w, by simp only [γ, δ]; push_cast; ring⟩
    have gives {I : Ideal (R d k)} {α β : R d k} (h : Forms.det (pair α β) = absNorm I)
        (e : ∀ u v : ℤ, nm ((u : R d k) * α + (v : R d k) * β) = absNorm I * eval f u v) :
        Forms.Gives d k (pair α β) f := by
      have a1 := e 1 0
      have a2 := e 0 1
      have a3 := e 1 1
      rw [norm_comb, ← h] at a1 a2 a3
      simp [eval] at a1 a2 a3
      refine ⟨a1, ?_, a2⟩
      unfold Forms.B
      unfold Forms.N at a1 a2 a3
      linear_combination a3 - a1 - a2
    have o1 : 0 < Forms.det (pair α β) := by rw [← orient]; exact bI.2
    have o2 : 0 < Forms.det (pair γ δ) := by rw [dd]; omega
    have ratio := Forms.recover o1 o2 (gives bI.det eI) (gives dd eJ')
    have cross : γ * β = α * δ := by
      obtain ⟨r1, r2⟩ := ratio
      simp only [pair] at r1 r2
      apply QuadraticAlgebra.ext
      · simp only [re_mul]; linear_combination -r1
      · simp only [im_mul]; linear_combination -r2
    have nz {p q : R d k} (h : 0 < Forms.det (pair p q)) : p ≠ 0 := by
      rintro rfl; simp [Forms.det, pair] at h
    refine ClassGroup.mk0_eq_mk0_iff.mpr ⟨γ, α, nz o2, nz o1, ?_⟩
    ext z
    rw [mem_span_singleton_mul, mem_span_singleton_mul]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨u, v, rfl⟩ := (bI.1 w).mp hw
      exact ⟨_, (mem _).mpr ⟨u, v, rfl⟩, by linear_combination -(v : R d k) * cross⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨u, v, rfl⟩ := (mem w).mp hw
      exact ⟨_, (bI.1 _).mpr ⟨u, v, rfl⟩, by linear_combination (v : R d k) * cross⟩

/-- Every form belongs to an ideal. -/
lemma realize (f : Form (d ^ 2 - 4 * k)) : ∃ I : (Ideal (R d k))⁰, Belongs f (I : Ideal (R d k)) := by
  obtain ⟨t, ht⟩ := parity f
  obtain ⟨b1, b2, -, b3⟩ := lattice (d := d) (k := k) f ⟨t, 1⟩ rfl ht
  have bel : Belongs f (span {(f.a : R d k), ⟨t, 1⟩}) := ⟨_, _, b1, fun x y => by rw [b2]; exact b3 x y⟩
  exact ⟨⟨_, mem_nonZeroDivisors_of_ne_zero bel.ne_bot⟩, bel⟩

/-- The ideal class of a form. -/
def cls (f : Form (d ^ 2 - 4 * k)) : ClassGroup (R d k) := ClassGroup.mk0 (realize f).choose

lemma cls_eq {f : Form (d ^ 2 - 4 * k)} {I : (Ideal (R d k))⁰} (h : Belongs f (I : Ideal (R d k))) :
    ClassGroup.mk0 I = cls f :=
  (class_iff h (realize f).choose_spec).mpr (Forms.reflexiveForm f)

lemma cls_iff {f g : Form (d ^ 2 - 4 * k)} : cls f = cls g ↔ equivalent f g :=
  class_iff (realize f).choose_spec (realize g).choose_spec

lemma cls_surj (c : ClassGroup (R d k)) : ∃ f, cls f = c := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  obtain ⟨f, hf⟩ := exists_form (I : Ideal (R d k)) (nonZeroDivisors.coe_ne_zero I)
  exact ⟨f, (cls_eq hf).symm⟩

/-- Forms of one class have the same values. -/
lemma values_cls {f g : Form (d ^ 2 - 4 * k)} (h : cls f = cls g) {n : ℤ}
    (hn : ∃ x y : ℤ, eval f x y = n) : ∃ x y : ℤ, eval g x y = n := by
  obtain ⟨m, -, e⟩ := cls_iff.mp h
  obtain ⟨x, y, rfl⟩ := hn
  exact ⟨_, _, (e x y).symm⟩

/-- A form with the value `1` belongs to the principal class. -/
lemma cls_one {f : Form (d ^ 2 - 4 * k)} (h : cls f = 1) : ∃ x y : ℤ, eval f x y = 1 := by
  obtain ⟨g, α, β, hb, e⟩ := exists_form (⊤ : Ideal (R d k)) top_ne_bot
  have c1 : cls g = 1 := by
    rw [← cls_eq (I := 1) (by simpa using ⟨α, β, hb, e⟩), map_one]
  refine values_cls (c1.trans h.symm) ?_
  obtain ⟨x, y, hxy⟩ := (hb.1 1).mp trivial
  refine ⟨x, y, ?_⟩
  have := e x y
  rw [← hxy] at this
  simpa [nm] using this.symm

omit hD in
/-- Every form is equivalent to a reduced one. -/
theorem reduction {D : ℤ} (neg : D < 0) (n : ℕ) : ∀ f : Form D, f.a.toNat = n →
    ∃ g : Form D, equivalent g f ∧ |g.b| ≤ g.a ∧ g.a ≤ g.c := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f hn
  have fa := f.pos
  obtain ⟨g, eg, ga, gb⟩ := Composition.shift f (-((f.b + f.a) / (2 * f.a)))
  have bd : |g.b| ≤ g.a := by
    have h1 := Int.emod_add_mul_ediv (f.b + f.a) (2 * f.a)
    have h2 := Int.emod_nonneg (f.b + f.a) (by omega : 2 * f.a ≠ 0)
    have h3 := Int.emod_lt_of_pos (f.b + f.a) (by omega : 0 < 2 * f.a)
    have : g.b = (f.b + f.a) % (2 * f.a) - f.a := by rw [gb]; linear_combination -h1
    rw [abs_le, ga, this]; constructor <;> linarith
  by_cases ac : g.a ≤ g.c
  · exact ⟨g, eg, bd, ac⟩
  push Not at ac
  by_cases c0 : 0 < g.c
  · -- exchange the variables
    let h : Form D := ⟨g.c, -g.b, g.a, c0, by linear_combination g.disc⟩
    have eh : equivalent h g := ⟨⟨0, 1, -1, 0⟩, by simp [Forms.det], fun x y => by
      simp only [h, eval]; ring⟩
    obtain ⟨r, er, h1, h2⟩ := ih h.a.toNat (by simp only [h]; omega) h rfl
    exact ⟨r, Composition.trans_equiv er (Composition.trans_equiv eh eg), h1, h2⟩
  · exfalso
    have := g.disc
    nlinarith [mul_nonneg g.pos.le (by omega : 0 ≤ -g.c), sq_nonneg g.b]

end
end Arche.Lessons.GenusTheory.SharedForms
