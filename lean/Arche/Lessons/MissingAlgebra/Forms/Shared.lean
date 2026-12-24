import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Tactic
import Arche.Lessons.Forms.Cancellation

/-! Quadratic spaces for the certificates on Witt's decomposition and the Witt ring. As in
`lin.forms.quadratic`, a quadratic form is given by its symmetric bilinear map `b`, with
`q(v) = b(v, v)`. -/

namespace Arche.Lessons.MissingAlgebra.Forms.Shared
open Module Arche.Lessons.Forms.Cancellation
open LinearMap (BilinForm)

noncomputable section
variable {K : Type*} [Field K]
variable {U V W X : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup X] [Module K X]
  {a : BilinForm K U} {b : BilinForm K V} {c : BilinForm K W} {d : BilinForm K X}

/-- There is an isometry: a bijective linear map that keeps `q`. -/
def Isom (b : BilinForm K V) (c : BilinForm K W) : Prop :=
  ∃ T : V ≃ₗ[K] W, ∀ v, c (T v) (T v) = b v v

/-- No vector except `0` has the value `0`. -/
def Aniso (b : BilinForm K V) : Prop := ∀ v, v ≠ 0 → b v v ≠ 0

@[simp] lemma orth_apply (x y : V × W) : orthSum b c x y = b x.1 y.1 + c x.2 y.2 := rfl

lemma Isom.refl (b : BilinForm K V) : Isom b b := ⟨LinearEquiv.refl K V, fun _ => rfl⟩

lemma Isom.symm (h : Isom b c) : Isom c b := by
  obtain ⟨T, h⟩ := h
  exact ⟨T.symm, fun v => by rw [← h, T.apply_symm_apply]⟩

lemma Isom.trans (h : Isom a b) (h' : Isom b c) : Isom a c := by
  obtain ⟨T, h⟩ := h
  obtain ⟨S, h'⟩ := h'
  exact ⟨T.trans S, fun v => by rw [LinearEquiv.trans_apply, h', h]⟩

lemma Isom.sum (h : Isom a b) (h' : Isom c d) : Isom (orthSum a c) (orthSum b d) := by
  obtain ⟨T, h⟩ := h
  obtain ⟨S, h'⟩ := h'
  exact ⟨T.prodCongr S, fun v => by simp [h, h']⟩

lemma sum_comm (b : BilinForm K V) (c : BilinForm K W) : Isom (orthSum b c) (orthSum c b) :=
  ⟨LinearEquiv.prodComm K V W, fun v => by simp [add_comm]⟩

lemma sum_assoc (a : BilinForm K U) (b : BilinForm K V) (c : BilinForm K W) :
    Isom (orthSum (orthSum a b) c) (orthSum a (orthSum b c)) :=
  ⟨LinearEquiv.prodAssoc K U V W, fun v => by simp [add_assoc]⟩

/-- The zero space may be left out. -/
lemma sum_zero [Subsingleton U] (a : BilinForm K U) (b : BilinForm K V) :
    Isom b (orthSum a b) :=
  ⟨emptySum, fun v => by simp [emptySum]⟩

lemma Isom.aniso (h : Isom b c) (hb : Aniso b) : Aniso c := by
  obtain ⟨T, h⟩ := h.symm
  exact fun v hv => h v ▸ hb _ (T.map_ne_zero_iff.mpr hv)

lemma Isom.polar (two : (2 : K) ≠ 0) (sb : b.IsSymm) (sc : c.IsSymm) (T : V ≃ₗ[K] W)
    (h : ∀ v, c (T v) (T v) = b v v) (x y : V) : c (T x) (T y) = b x y :=
  haveI := invertibleOfNonzero two
  Arche.Lessons.Forms.Reflections.polar sb sc T h x y

lemma nondegenerate_of {b : BilinForm K V} (s : b.IsSymm) (h : ∀ x, (∀ y, b x y = 0) → x = 0) :
    b.Nondegenerate := ⟨h, fun x hx => h x fun y => (s.eq x y).trans (hx y)⟩

lemma Isom.nondegenerate (two : (2 : K) ≠ 0) (sb : b.IsSymm) (sc : c.IsSymm) (h : Isom b c)
    (nd : b.Nondegenerate) : c.Nondegenerate := by
  obtain ⟨T, h⟩ := h
  refine nondegenerate_of sc fun x hx => ?_
  obtain ⟨x, rfl⟩ := T.surjective x
  rw [nd.1 x fun y => (Isom.polar two sb sc T h x y).symm.trans (hx _), map_zero]

lemma sum_nondegenerate (sb : b.IsSymm) (sc : c.IsSymm) (nb : b.Nondegenerate)
    (nc : c.Nondegenerate) : (orthSum b c).Nondegenerate := by
  refine nondegenerate_of (symSum sb sc) fun x hx => Prod.ext (nb.1 _ fun y => ?_) (nc.1 _ fun y => ?_)
  · simpa using hx (y, 0)
  · simpa using hx (0, y)

/-- A sum of copies of `b`, one for each index. -/
def copies (ι : Type*) [Fintype ι] (b : BilinForm K V) : BilinForm K (ι → V) :=
  ∑ i, b.compl₁₂ (LinearMap.proj i) (LinearMap.proj i)

@[simp] lemma copies_apply {ι : Type*} [Fintype ι] (b : BilinForm K V) (x y : ι → V) :
    copies ι b x y = ∑ i, b (x i) (y i) := by simp [copies]

lemma copies_symm {ι : Type*} [Fintype ι] (s : b.IsSymm) : (copies ι b).IsSymm :=
  ⟨fun x y => by simp only [copies_apply]; exact Finset.sum_congr rfl fun i _ => s.eq _ _⟩

lemma copies_nondegenerate {ι : Type*} [Fintype ι] (s : b.IsSymm) (nd : b.Nondegenerate) :
    (copies ι b).Nondegenerate := by
  classical
  refine nondegenerate_of (copies_symm s) fun x hx => funext fun i => nd.1 _ fun y => ?_
  have := hx (Pi.single i y)
  rw [copies_apply, Finset.sum_eq_single i (fun j _ ne => by simp [ne]) (by simp)] at this
  simpa using this

lemma copies_congr {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (h : Isom b c) :
    Isom (copies ι b) (copies κ c) := by
  obtain ⟨T, h⟩ := h
  refine ⟨(LinearEquiv.piCongrRight fun _ => T).trans (LinearEquiv.funCongrLeft K W e.symm), fun v => ?_⟩
  simp only [copies_apply]
  rw [← e.symm.sum_comp]
  exact Finset.sum_congr rfl fun i _ => h _

lemma copies_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (b : BilinForm K V) :
    Isom (copies (ι ⊕ κ) b) (orthSum (copies ι b) (copies κ b)) :=
  ⟨LinearEquiv.sumArrowLequivProdArrow ι κ K V, fun v => by
    simp only [orth_apply, copies_apply, Fintype.sum_sum_type]; rfl⟩

lemma copies_one (b : BilinForm K V) : Isom (copies Unit b) b :=
  ⟨LinearEquiv.funUnique Unit K V, fun v => by simp⟩

variable (K) in
/-- The bilinear map of the hyperbolic plane `H`, the space `K²` with `q(x, y) = x y`. -/
def plane : BilinForm K (K × K) := LinearMap.mk₂ K (fun v w => 2⁻¹ * (v.1 * w.2 + v.2 * w.1))
  (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring)

lemma plane_apply (v w : K × K) : plane K v w = 2⁻¹ * (v.1 * w.2 + v.2 * w.1) := rfl

lemma plane_self (two : (2 : K) ≠ 0) (v : K × K) : plane K v v = v.1 * v.2 := by
  rw [plane_apply]; field_simp; ring

lemma plane_symm : (plane K).IsSymm := ⟨fun v w => by
  change 2⁻¹ * (v.1 * w.2 + v.2 * w.1) = 2⁻¹ * (w.1 * v.2 + w.2 * v.1)
  ring⟩

lemma plane_nondegenerate (two : (2 : K) ≠ 0) : (plane K).Nondegenerate := by
  refine nondegenerate_of plane_symm fun x hx => ?_
  have h1 := hx (0, 1)
  have h2 := hx (1, 0)
  simp only [plane_apply, mul_zero, mul_one, add_zero, zero_add, mul_eq_zero, inv_eq_zero, two,
    false_or] at h1 h2
  exact Prod.ext h1 h2

variable (K) in
/-- `r` copies of `H`. -/
abbrev hyp (r : ℕ) : BilinForm K (Fin r → K × K) := copies (Fin r) (plane K)

lemma hyp_symm (r : ℕ) : (hyp K r).IsSymm := copies_symm plane_symm

lemma hyp_nondegenerate (two : (2 : K) ≠ 0) (r : ℕ) : (hyp K r).Nondegenerate :=
  copies_nondegenerate plane_symm (plane_nondegenerate two)

lemma hyp_add (r s : ℕ) : Isom (hyp K (r + s)) (orthSum (hyp K r) (hyp K s)) :=
  (copies_congr finSumFinEquiv.symm (Isom.refl _)).trans (copies_sum _)

lemma hyp_succ (r : ℕ) : Isom (hyp K (r + 1)) (orthSum (plane K) (hyp K r)) :=
  ((hyp_add r 1).trans (sum_comm _ _)).trans
    (Isom.sum ((copies_congr finOneEquiv (Isom.refl _)).trans (copies_one _)) (Isom.refl _))

variable (K) in
/-- The form `⟨a⟩` in one variable. -/
def line (a : K) : BilinForm K K := a • LinearMap.mul K K

@[simp] lemma line_apply (a x y : K) : line K a x y = a * (x * y) := rfl

lemma line_symm (a : K) : (line K a).IsSymm := ⟨fun x y => by simp [mul_comm]⟩

lemma line_nondegenerate {a : K} (ha : a ≠ 0) : (line K a).Nondegenerate :=
  nondegenerate_of (line_symm a) fun x hx => by simpa [ha] using hx 1

/-- `⟨a, -a⟩` is a hyperbolic plane, by the coordinates `u = a (x + y)` and `v = x - y`. -/
lemma line_neg (two : (2 : K) ≠ 0) {a : K} (ha : a ≠ 0) :
    Isom (orthSum (line K a) (line K (-a))) (plane K) := by
  let T : (K × K) ≃ₗ[K] K × K :=
    { toFun := fun v => (a * (v.1 + v.2), v.1 - v.2)
      invFun := fun w => (2⁻¹ * (a⁻¹ * w.1 + w.2), 2⁻¹ * (a⁻¹ * w.1 - w.2))
      map_add' := fun v w => by ext <;> simp <;> ring
      map_smul' := fun r v => by ext <;> simp <;> ring
      left_inv := fun v => by ext <;> simp <;> field_simp <;> ring
      right_inv := fun w => by ext <;> simp <;> field_simp <;> ring }
  refine ⟨T, fun v => ?_⟩
  rw [plane_self two]
  simp [T]
  ring

end
end Arche.Lessons.MissingAlgebra.Forms.Shared
