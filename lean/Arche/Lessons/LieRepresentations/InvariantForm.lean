import Arche.Lessons.LieRepresentations.Sl2Model

namespace Arche.Lessons.LieRepresentations.InvariantForm
open Sl2Model
noncomputable section
variable (m : ℕ)

/-- Bilinear forms on V_m. -/
abbrev Form := Lad m →ₗ[ℂ] Lad m →ₗ[ℂ] ℂ
def Invariant (β : Form m) : Prop := ∀ (x : L) (v w : Lad m), β ⁅x,v⁆ w + β v ⁅x,w⁆ = 0

variable {m} in
lemma form_ext {β γ : Form m} (h : ∀ i ≤ m, ∀ j ≤ m, β (vec m i) (vec m j) = γ (vec m i) (vec m j)) :
    β = γ := by
  apply (ladBasis m).ext
  intro i
  apply (ladBasis m).ext
  intro j
  rw [basis_vec,basis_vec]
  exact h _ (by omega) _ (by omega)

/-- The form of the answer: alternating signs on the antidiagonal. -/
def form : Form m := (ladBasis m).constr ℂ fun i => (ladBasis m).constr ℂ fun j =>
  if i.val+j.val = m then (-1)^i.val else 0

lemma form_vec (i j : ℕ) : form m (vec m i) (vec m j) = if i+j = m then (-1)^i else 0 := by
  by_cases hi : i ≤ m
  · by_cases hj : j ≤ m
    · have a := basis_vec m ⟨i,by omega⟩
      have b := basis_vec m ⟨j,by omega⟩
      rw [← a,← b,form,Module.Basis.constr_basis,Module.Basis.constr_basis]
    · rw [vec_gt m (k := j) (by omega),map_zero,ite_eq_right (by omega)]
  · rw [vec_gt m (k := i) (by omega),map_zero,LinearMap.zero_apply,ite_eq_right (by omega)]

variable {m}
/-- Step 1 for h: only the antidiagonal i+j = m is left. -/
lemma off {β : Form m} (h : Invariant m β) (i j : ℕ) (ne : i+j ≠ m) :
    β (vec m i) (vec m j) = 0 := by
  have t := h Sl2Model.h (vec m i) (vec m j)
  rw [h_vec,h_vec,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul] at t
  have p : (2:ℂ)*((m:ℂ)-((i+j:ℕ):ℂ)) * β (vec m i) (vec m j) = 0 := by
    push_cast
    linear_combination t
  refine (mul_eq_zero.mp p).resolve_left (mul_ne_zero two_ne_zero (sub_ne_zero.mpr ?_))
  exact_mod_cast ne.symm

/-- Step 1 for f: neighbours on the antidiagonal differ by the sign. -/
lemma diagonal {β : Form m} (h : Invariant m β) (i : ℕ) (hi : i ≤ m) :
    β (vec m i) (vec m (m-i)) = (-1)^i * β (vec m 0) (vec m m) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have t := h Sl2Model.f (vec m i) (vec m (m-1-i))
    rw [f_vec,f_vec,show m-1-i+1 = m-i by omega,ih (by omega),
      show m-1-i = m-(i+1) by omega] at t
    rw [pow_succ]
    linear_combination t

/-- Step 1: an invariant form is a multiple of the form in the answer. -/
lemma unique {β : Form m} (h : Invariant m β) : β = β (vec m 0) (vec m m) • form m := by
  apply form_ext
  intro i hi j _
  rw [LinearMap.smul_apply,LinearMap.smul_apply,form_vec,smul_eq_mul]
  split_ifs with q
  · obtain rfl : j = m-i := by omega
    rw [diagonal h i hi,mul_comm]
  · rw [off h i j q,mul_zero]

/-- The condition for one operator is checked on basis vectors. -/
lemma on_basis (β : Form m) (x : L)
    (t : ∀ i j : ℕ, β ⁅x,vec m i⁆ (vec m j) + β (vec m i) ⁅x,vec m j⁆ = 0) (v w : Lad m) :
    β ⁅x,v⁆ w + β v ⁅x,w⁆ = 0 := by
  let X := LieModule.toEnd ℂ L (Lad m) x
  suffices β.comp X + β.compl₂ X = 0 from
    LinearMap.congr_fun (LinearMap.congr_fun this v) w
  apply form_ext
  intro i _ j _
  exact t i j

variable (m)
/-- Step 2: the form is invariant. -/
lemma form_invariant : Invariant m (form m) := by
  have th := on_basis (form m) Sl2Model.h (by
    intro i j
    rw [h_vec,h_vec,map_smul,map_smul,LinearMap.smul_apply,form_vec,smul_eq_mul,smul_eq_mul]
    split_ifs with q
    · have : (m:ℂ) = i+j := by exact_mod_cast q.symm
      rw [this]; ring
    · simp)
  have tf := on_basis (form m) Sl2Model.f (by
    intro i j
    rw [f_vec,f_vec,form_vec,form_vec]
    by_cases q : i+1+j = m
    · rw [ite_eq_left q,ite_eq_left (by omega),pow_succ]; ring
    · rw [ite_eq_right q,ite_eq_right (by omega),add_zero])
  have te := on_basis (form m) Sl2Model.e (by
    intro i j
    cases i with
    | zero =>
      cases j with
      | zero => rw [e_vec_zero]; simp
      | succ j =>
        rw [e_vec_zero,e_vec,map_smul,form_vec]
        by_cases q : j = m
        · subst j; simp
        · rw [ite_eq_right (by omega)]; simp
    | succ i =>
      cases j with
      | zero =>
        rw [e_vec_zero,e_vec,map_smul,LinearMap.smul_apply,form_vec]
        by_cases q : i = m
        · subst i; simp
        · rw [ite_eq_right (by omega)]; simp
      | succ j =>
        rw [e_vec,e_vec,map_smul,map_smul,LinearMap.smul_apply,form_vec,form_vec]
        by_cases q : i+(j+1) = m
        · rw [ite_eq_left q,ite_eq_left (by omega),pow_succ]
          have : (m:ℂ) = i+(j+1) := by exact_mod_cast q.symm
          rw [this,smul_eq_mul,smul_eq_mul]; ring
        · rw [ite_eq_right q,ite_eq_right (by omega)]; simp)
  intro x v w
  rw [lie_expand x v,lie_expand x w]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  linear_combination x.val 0 0 * th v w + x.val 0 1 * te v w + x.val 1 0 * tf v w

lemma form_ne : form m ≠ 0 := by
  intro z
  have t := form_vec m 0 m
  rw [z] at t
  simp at t

/-- Step 3: exchanging the arguments gives the factor (-1)^m. -/
lemma swap (v w : Lad m) : form m w v = (-1)^m * form m v w := by
  suffices (form m).flip = (-1:ℂ)^m • form m from LinearMap.congr_fun (LinearMap.congr_fun this v) w
  apply form_ext
  intro i _ j _
  rw [LinearMap.flip_apply,LinearMap.smul_apply,LinearMap.smul_apply,form_vec,form_vec,smul_eq_mul]
  by_cases q : i+j = m
  · rw [ite_eq_left q,ite_eq_left (by omega),← q,pow_add,mul_comm ((-1:ℂ)^i),mul_assoc,← pow_add,
      Even.neg_one_pow ⟨i,rfl⟩,mul_one]
  · rw [ite_eq_right q,ite_eq_right (by omega),mul_zero]

/-- A form that is symmetric and alternating is 0. -/
lemma not_both {β : Form m} (s : ∀ v w, β v w = β w v) (a : ∀ v, β v v = 0) : β = 0 := by
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro w
  have t := a (v+w)
  simp only [map_add,LinearMap.add_apply,a,s w v] at t
  have d : (2:ℂ) * β v w = 0 := by linear_combination t
  exact (mul_eq_zero.mp d).resolve_left two_ne_zero

/-- x.ring.lie-representations.invariant-form.solution. The form with its values, its
uniqueness up to a factor, and its symmetry. -/
theorem invariant_form :
    ∃ β : Form m, Invariant m β ∧ β ≠ 0 ∧ (∀ γ, Invariant m γ → ∃ c : ℂ, γ = c • β) ∧
      (∀ i j : ℕ, β (vec m i) (vec m j) = if i+j = m then (-1)^i else 0) ∧
      ((∀ v w, β v w = β w v) ↔ Even m) ∧ ((∀ v, β v v = 0) ↔ Odd m) := by
  have sym (q : Even m) (v w) : form m v w = form m w v := by
    rw [swap m v w,q.neg_one_pow,one_mul]
  have alt (q : Odd m) (v) : form m v v = 0 := by
    have t := swap m v v
    rw [q.neg_one_pow] at t
    have d : (2:ℂ) * form m v v = 0 := by linear_combination t
    exact (mul_eq_zero.mp d).resolve_left two_ne_zero
  refine ⟨form m,form_invariant m,form_ne m,fun γ h => ⟨_,unique h⟩,form_vec m,
    ⟨fun s => ?_,sym⟩,⟨fun a => ?_,alt⟩⟩
  · by_contra q
    exact form_ne m (not_both m s (alt (Nat.not_even_iff_odd.mp q)))
  · by_contra q
    exact form_ne m (not_both m (sym (Nat.not_odd_iff_even.mp q)) a)
end
end Arche.Lessons.LieRepresentations.InvariantForm
