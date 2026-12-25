import Mathlib

/-! Definitions for the certificates on isometries of the plane: isometries are maps that preserve the
Euclidean distance, and nothing more (neither linear nor bijective). -/

namespace Arche.Lessons.CertFour.LinEuclidean.Shared
open Matrix

/-- The Euclidean plane, with its usual distance, length and dot product. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- `E₂`: all maps of the plane to itself that preserve distance. -/
def E2 : Set (Plane → Plane) := {f | ∀ x y, dist (f x) (f y) = dist x y}

/-- `O₂`: the isometries fixing `0`. -/
def O2 : Set (Plane → Plane) := {f | f ∈ E2 ∧ f 0 = 0}

/-- The translation by `a`. -/
def t (a : Plane) : Plane → Plane := fun x => x + a

def Trans2 : Set (Plane → Plane) := Set.range t

/-- The matrix of the rotation through `θ`. -/
noncomputable def Rot (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

/-- The matrix of the reflection in the line through `0` at angle `φ`. -/
noncomputable def Ref (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos (2 * φ), Real.sin (2 * φ); Real.sin (2 * φ), -Real.cos (2 * φ)]

/-- The map `x ↦ Ax` of the plane. -/
def act (A : Matrix (Fin 2) (Fin 2) ℝ) : Plane → Plane := fun x => WithLp.toLp 2 (A *ᵥ x.ofLp)

/-- `SO₂`: the rotations about `0`. -/
noncomputable def SO2 : Set (Plane → Plane) := Set.range fun θ => act (Rot θ)

def e₁ : Plane := !₂[1, 0]
def e₂ : Plane := !₂[0, 1]

/-- Column `j` of a matrix, as a vector of the plane. -/
def column (A : Matrix (Fin 2) (Fin 2) ℝ) (j : Fin 2) : Plane := WithLp.toLp 2 fun i => A i j

lemma act_zero_coord (A : Matrix (Fin 2) (Fin 2) ℝ) (x : Plane) :
    act A x 0 = A 0 0 * x 0 + A 0 1 * x 1 := by simp [act]

lemma act_one_coord (A : Matrix (Fin 2) (Fin 2) ℝ) (x : Plane) :
    act A x 1 = A 1 0 * x 0 + A 1 1 * x 1 := by simp [act]

lemma plane_ext {x y : Plane} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption

lemma act_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) : act (A * B) = act A ∘ act B := by
  funext x; simp only [act, Function.comp, mulVec_mulVec]

lemma act_one : act 1 = id := by funext x; simp [act]

lemma act_e₁ (A : Matrix (Fin 2) (Fin 2) ℝ) : act A e₁ = column A 0 := by
  apply plane_ext <;> simp [act_zero_coord, act_one_coord, e₁, column]

lemma act_e₂ (A : Matrix (Fin 2) (Fin 2) ℝ) : act A e₂ = column A 1 := by
  apply plane_ext <;> simp [act_zero_coord, act_one_coord, e₂, column]

lemma act_injective : Function.Injective act := by
  intro A B h
  have h1 : column A 0 = column B 0 := by rw [← act_e₁, ← act_e₁, h]
  have h2 : column A 1 = column B 1 := by rw [← act_e₂, ← act_e₂, h]
  ext i j
  fin_cases j
  · exact congrArg (fun v : Plane => v i) h1
  · exact congrArg (fun v : Plane => v i) h2

lemma act_linear (A : Matrix (Fin 2) (Fin 2) ℝ) : IsLinearMap ℝ (act A) where
  map_add x y := by simp only [act, WithLp.ofLp_add, mulVec_add, WithLp.toLp_add]
  map_smul c x := by simp only [act, WithLp.ofLp_smul, mulVec_smul, WithLp.toLp_smul]

lemma inner_coord (x y : Plane) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma norm_sq_coord (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_coord]; ring

lemma id_mem_E2 : id ∈ E2 := fun _ _ => rfl

lemma comp_mem_E2 {f g : Plane → Plane} (hf : f ∈ E2) (hg : g ∈ E2) : f ∘ g ∈ E2 :=
  fun x y => (hf _ _).trans (hg x y)

lemma t_mem_E2 (a : Plane) : t a ∈ E2 := fun x y => by simp [t]

lemma t_comp (a b : Plane) : t a ∘ t b = t (a + b) := by
  funext x; simp only [t, Function.comp]; abel

lemma t_zero : t 0 = id := by funext x; simp [t]

lemma comp_mem_O2 {f g : Plane → Plane} (hf : f ∈ O2) (hg : g ∈ O2) : f ∘ g ∈ O2 :=
  ⟨comp_mem_E2 hf.1 hg.1, by simp [hg.2, hf.2]⟩

lemma inv_mem_E2 {g : Equiv.Perm Plane} (h : ⇑g ∈ E2) : ⇑g⁻¹ ∈ E2 := fun x y => by
  simpa using (h (g⁻¹ x) (g⁻¹ y)).symm

lemma inv_mem_O2 {g : Equiv.Perm Plane} (h : ⇑g ∈ O2) : ⇑g⁻¹ ∈ O2 :=
  ⟨inv_mem_E2 h.1, by rw [Equiv.Perm.inv_eq_iff_eq]; exact h.2.symm⟩

/-- The group of bijective isometries under composition. That every isometry is bijective, so that this
is all of `E₂`, is `Decomposition.decomposition`. -/
def euclid : Subgroup (Equiv.Perm Plane) where
  carrier := {g | ⇑g ∈ E2}
  mul_mem' {f g} hf hg := comp_mem_E2 (f := f) (g := g) hf hg
  one_mem' := id_mem_E2
  inv_mem' h := inv_mem_E2 h

/-- The group of bijective isometries fixing `0`. -/
def orth : Subgroup (Equiv.Perm Plane) where
  carrier := {g | ⇑g ∈ O2}
  mul_mem' {f g} hf hg := comp_mem_O2 (f := f) (g := g) hf hg
  one_mem' := ⟨id_mem_E2, rfl⟩
  inv_mem' h := inv_mem_O2 h

/-- The translation by `a` as a permutation of the plane. -/
def tp (a : Plane) : Equiv.Perm Plane where
  toFun := t a
  invFun := t (-a)
  left_inv x := by simp [t]
  right_inv x := by simp [t]

lemma coe_tp (a : Plane) : ⇑(tp a) = t a := rfl

lemma tp_mul (a b : Plane) : tp a * tp b = tp (a + b) :=
  Equiv.ext fun x => congrFun (t_comp a b) x

lemma tp_zero : tp 0 = 1 := Equiv.ext fun x => congrFun t_zero x

lemma tp_inv (a : Plane) : (tp a)⁻¹ = tp (-a) := by
  rw [inv_eq_iff_mul_eq_one, tp_mul, add_neg_cancel, tp_zero]

/-- The group of translations. -/
def transl : Subgroup (Equiv.Perm Plane) where
  carrier := {g | ⇑g ∈ Trans2}
  mul_mem' := by
    rintro f g ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by rw [← t_comp, ha, hb]; rfl⟩
  one_mem' := ⟨0, t_zero⟩
  inv_mem' := by
    rintro f ⟨a, ha⟩
    refine ⟨-a, ?_⟩
    have : f = tp a := Equiv.ext fun x => (congrFun ha x).symm
    rw [this, tp_inv]; rfl

lemma tp_mem (a : Plane) : tp a ∈ transl := ⟨a, rfl⟩

lemma mem_transl {g : Equiv.Perm Plane} : g ∈ transl ↔ ∃ a, g = tp a :=
  ⟨fun ⟨a, ha⟩ => ⟨a, Equiv.ext fun x => (congrFun ha x).symm⟩, by rintro ⟨a, rfl⟩; exact tp_mem a⟩

lemma transl_le : transl ≤ euclid := by
  intro g hg
  obtain ⟨a, rfl⟩ := mem_transl.1 hg
  exact t_mem_E2 a

lemma orth_le : orth ≤ euclid := fun _ h => h.1

/-- The rules (R1), (R2), (R3) for composing rotations about `0` and reflections in lines through `0`. -/
def CompositionRules : Prop :=
  (∀ a b, act (Rot a) ∘ act (Rot b) = act (Rot (a + b))) ∧
  (∀ p q, act (Ref p) ∘ act (Ref q) = act (Rot (2 * (p - q)))) ∧
  (∀ p t, act (Ref p) ∘ act (Rot t) ∘ act (Ref p) = act (Rot (-t)))

end Arche.Lessons.CertFour.LinEuclidean.Shared
