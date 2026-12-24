import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.Tactic
import Arche.Lessons.Forms.Diagonal
import Arche.Lessons.MissingAlgebra.Forms.Shared

/-! The product of quadratic spaces, for the certificate of the laws of the Witt ring. -/

namespace Arche.Lessons.MissingAlgebra.Forms.Tensor
open Module Shared Arche.Lessons.Forms.Cancellation TensorProduct
open LinearMap (BilinForm)

noncomputable section
variable {K : Type*} [Field K]
variable {U V W X : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup X] [Module K X]
  {a : BilinForm K U} {b : BilinForm K V} {c : BilinForm K W} {d : BilinForm K X}

/-- The form on `V ⊗ W` with `b(v ⊗ w, v' ⊗ w') = b(v, v') c(w, w')`. -/
def tens (b : BilinForm K V) (c : BilinForm K W) : BilinForm K (V ⊗[K] W) := b.tmul c

@[simp] lemma tens_tmul (v v' : V) (w w' : W) :
    tens b c (v ⊗ₜ w) (v' ⊗ₜ w') = b v v' * c w w' := by
  simp [tens, mul_comm]

lemma tens_symm (sb : b.IsSymm) (sc : c.IsSymm) : (tens b c).IsSymm := by
  refine ⟨fun x y => ?_⟩
  induction x with
  | add x x' hx hx' => simp [hx, hx']
  | tmul v w =>
    induction y with
    | add y y' hy hy' => simp [hy, hy']
    | tmul v' w' => rw [tens_tmul, tens_tmul, sb.eq, sc.eq]

/-- An isometry may be checked on elementary tensors. -/
lemma isom_of (T : V ⊗[K] W ≃ₗ[K] X)
    (h : ∀ v w v' w', d (T (v ⊗ₜ w)) (T (v' ⊗ₜ w')) = b v v' * c w w') : Isom (tens b c) d := by
  have all (x y) : d (T x) (T y) = tens b c x y := by
    induction x with
    | add x x' hx hx' => simp [hx, hx']
    | tmul v w =>
      induction y with
      | add y y' hy hy' => simp [hy, hy']
      | tmul v' w' => rw [h, tens_tmul]
  exact ⟨T, fun x => all x x⟩

lemma tens_comm (b : BilinForm K V) (c : BilinForm K W) : Isom (tens b c) (tens c b) :=
  isom_of (TensorProduct.comm K V W) fun v w v' w' => by simp [mul_comm]

lemma tens_congr (two : (2 : K) ≠ 0) (sa : a.IsSymm) (sb : b.IsSymm) (sc : c.IsSymm)
    (sd : d.IsSymm) (h : Isom a b) (h' : Isom c d) : Isom (tens a c) (tens b d) := by
  obtain ⟨T, h⟩ := h
  obtain ⟨S, h'⟩ := h'
  exact isom_of (TensorProduct.congr T S) fun v w v' w' => by
    simp [Isom.polar two sa sb T h, Isom.polar two sc sd S h']

lemma tens_assoc (a : BilinForm K U) (b : BilinForm K V) (c : BilinForm K W) :
    Isom (tens (tens a b) c) (tens a (tens b c)) :=
  isom_of (TensorProduct.assoc K U V W) fun x w x' w' => by
    induction x with
    | add x y hx hy => simp [add_tmul, hx, hy, add_mul]
    | tmul u v =>
      induction x' with
      | add x y hx hy =>
        simp only [add_tmul, map_add, hx, hy, add_mul]
      | tmul u' v' => simp [mul_assoc]

/-- `⟨1⟩ ⊗ V ≅ V`. -/
lemma one_tens (b : BilinForm K V) : Isom (tens (line K 1) b) b :=
  isom_of (TensorProduct.lid K V) fun x v x' v' => by simp; ring

/-- The product distributes over orthogonal sums. -/
lemma tens_sum (a : BilinForm K U) (b : BilinForm K V) (c : BilinForm K W) :
    Isom (tens a (orthSum b c)) (orthSum (tens a b) (tens a c)) :=
  isom_of (TensorProduct.prodRight K K U V W) fun u x u' x' => by simp [mul_add]

/-- In a basis with orthogonal vectors whose values are not `0` the form is nondegenerate. -/
lemma nondegenerate_of_basis {ι : Type*} [Fintype ι] (s : b.IsSymm) (e : Basis ι K V)
    (off : ∀ i j, i ≠ j → b (e i) (e j) = 0) (on : ∀ i, b (e i) (e i) ≠ 0) : b.Nondegenerate := by
  classical
  refine nondegenerate_of s fun x hx => e.repr.map_eq_zero_iff.mp (Finsupp.ext fun i => ?_)
  have h := hx (e i)
  rw [← e.sum_repr x, map_sum, LinearMap.sum_apply, Finset.sum_eq_single i] at h
  · simpa [on i] using h
  · intro j _ ne
    simp [off j i ne]
  · simp

/-- An orthogonal basis, with values that are not `0`. -/
lemma diagonal [FiniteDimensional K V] (two : (2 : K) ≠ 0) (s : b.IsSymm) (nd : b.Nondegenerate) :
    ∃ e : Basis (Fin (finrank K V)) K V, (∀ i j, i ≠ j → b (e i) (e j) = 0) ∧
      (∀ i, b (e i) (e i) ≠ 0) ∧ ∀ x, b x x = ∑ i, b (e i) (e i) * (e.repr x i) ^ 2 := by
  obtain ⟨e, off, val⟩ := Arche.Lessons.Forms.Diagonal.orthogonal two b s.eq
  refine ⟨e, off, fun i zero => e.ne_zero i (nd.1 _ fun y => ?_), val⟩
  rw [← e.sum_repr y, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_smul]
  by_cases h : i = j
  · rw [← h, zero, smul_zero]
  · rw [off i j h, smul_zero]

/-- The products of two orthogonal bases form an orthogonal basis, so a product of nondegenerate
forms is nondegenerate. -/
lemma tens_nondegenerate [FiniteDimensional K V] [FiniteDimensional K W] (two : (2 : K) ≠ 0)
    (sb : b.IsSymm) (sc : c.IsSymm) (nb : b.Nondegenerate) (nc : c.Nondegenerate) :
    (tens b c).Nondegenerate := by
  obtain ⟨e, off, on, _⟩ := diagonal two sb nb
  obtain ⟨f, off', on', _⟩ := diagonal two sc nc
  refine nondegenerate_of_basis (tens_symm sb sc) (e.tensorProduct f) ?_ ?_
  · rintro ⟨i, j⟩ ⟨i', j'⟩ ne
    rw [Basis.tensorProduct_apply, Basis.tensorProduct_apply, tens_tmul]
    by_cases h : i = i'
    · rw [off' j j' fun h' => ne (by rw [h, h']), mul_zero]
    · rw [off i i' h, zero_mul]
  · rintro ⟨i, j⟩
    rw [Basis.tensorProduct_apply, tens_tmul]
    exact mul_ne_zero (on i) (on' j)

/-- `(V, q) ⊥ (V, -q)` is a sum of `dim V` forms `⟨a_i, -a_i⟩`, so of `dim V` hyperbolic planes. -/
lemma sum_neg [FiniteDimensional K V] (two : (2 : K) ≠ 0) (s : b.IsSymm) (nd : b.Nondegenerate) :
    Isom (orthSum b (-b)) (hyp K (finrank K V)) := by
  obtain ⟨e, _, on, val⟩ := diagonal two s nd
  choose T hT using fun i => line_neg two (on i)
  let pair : ((Fin (finrank K V) → K) × (Fin (finrank K V) → K)) ≃ₗ[K]
      (Fin (finrank K V) → K × K) :=
    { toFun := fun x i => (x.1 i, x.2 i)
      invFun := fun y => (fun i => (y i).1, fun i => (y i).2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨((e.equivFun.prodCongr e.equivFun).trans pair).trans (LinearEquiv.piCongrRight T), ?_⟩
  rintro ⟨x, y⟩
  rw [copies_apply]
  change ∑ i, plane K (T i (e.repr x i, e.repr y i)) (T i (e.repr x i, e.repr y i)) = _
  have r : orthSum b (-b) (x, y) (x, y) = b x x + -b y y := rfl
  rw [r, val x, val y, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => (hT i _).trans ?_
  rw [orth_apply, line_apply, line_apply]
  ring

/-- `V ⊗ ⟨t⟩` is the form `t q`. -/
lemma tens_line (b : BilinForm K V) (t : K) : Isom (tens b (line K t)) (t • b) :=
  isom_of (TensorProduct.rid K V) fun v x v' x' => by simp; ring

/-- `V ⊗ H` consists of `dim V` hyperbolic planes. -/
lemma tens_plane [FiniteDimensional K V] (two : (2 : K) ≠ 0) (s : b.IsSymm)
    (nd : b.Nondegenerate) : Isom (tens b (plane K)) (hyp K (finrank K V)) := by
  have h : Isom (plane K) (orthSum (line K 1) (line K (-1))) := (line_neg two one_ne_zero).symm
  refine (tens_congr two s s plane_symm (symSum (line_symm _) (line_symm _)) (Isom.refl b) h).trans ?_
  refine (tens_sum _ _ _).trans (((tens_line b 1).sum (tens_line b (-1))).trans ?_)
  have e : (-1 : K) • b = -b := by ext; simp
  rw [one_smul, e]
  exact sum_neg two s nd

lemma isom_zero [Subsingleton V] [Subsingleton W] (b : BilinForm K V) (c : BilinForm K W) :
    Isom b c :=
  ⟨0, fun v => by rw [Subsingleton.elim v 0]; simp⟩

/-- A product with several hyperbolic planes consists of hyperbolic planes. -/
lemma tens_hyp [FiniteDimensional K V] (two : (2 : K) ≠ 0) (s : b.IsSymm) (nd : b.Nondegenerate)
    (r : ℕ) : ∃ m, Isom (tens b (hyp K r)) (hyp K m) := by
  induction r with
  | zero =>
    have zero (x : V ⊗[K] (Fin 0 → K × K)) : x = 0 := by
      induction x with
      | add x y hx hy => rw [hx, hy, add_zero]
      | tmul v w => rw [Subsingleton.elim w 0, tmul_zero]
    have : Subsingleton (V ⊗[K] (Fin 0 → K × K)) := ⟨fun x y => (zero x).trans (zero y).symm⟩
    exact ⟨0, isom_zero _ _⟩
  | succ r ih =>
    obtain ⟨m, h⟩ := ih
    refine ⟨finrank K V + m, ?_⟩
    refine (tens_congr two s s (hyp_symm _) (symSum plane_symm (hyp_symm _)) (Isom.refl b)
      (hyp_succ r)).trans ((tens_sum _ _ _).trans ?_)
    exact ((tens_plane two s nd).sum h).trans (hyp_add _ _).symm

end
end Arche.Lessons.MissingAlgebra.Forms.Tensor
