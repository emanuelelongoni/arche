import Mathlib

namespace Arche.Lessons.Exterior.Permanent
noncomputable section
open Function
open scoped Classical

variable {n : ℕ} {E : Type*}

def per {R : Type*} [CommSemiring R] (A : Matrix (Fin n) (Fin n) R) : R :=
  ∑ σ : Equiv.Perm (Fin n), ∏ j, A (σ j) j

variable (r c : E → Fin n)

/-- Both endpoint projections on the selected set are bijective. -/
def Matching := {s : Set E // Bijective (fun e : s => c e) ∧ Bijective (fun e : s => r e)}

def Choices (σ : Equiv.Perm (Fin n)) :=
  ∀ j, {e : E // r e = σ j ∧ c e = j}

def col (m : Matching r c) : m.val ≃ Fin n :=
  Equiv.ofBijective _ m.property.1

def partner (m : Matching r c) : Equiv.Perm (Fin n) :=
  (col r c m).symm.trans (Equiv.ofBijective _ m.property.2)

lemma partner_spec (m : Matching r c) (e : m.val) :
    partner r c m (c e) = r e := by
  change r ((col r c m).symm (col r c m e)) = _
  rw [Equiv.symm_apply_apply]

lemma partner_unique (m : Matching r c) (σ : Equiv.Perm (Fin n))
    (h : ∀ e : m.val, σ (c e) = r e) : σ = partner r c m := by
  apply Equiv.ext
  intro j
  obtain ⟨e, rfl⟩ := m.property.1.2 j
  exact (h e).trans (partner_spec r c m e).symm

def encode (m : Matching r c) : Σ σ, Choices r c σ :=
  ⟨partner r c m, fun j => ⟨(col r c m).symm j, rfl, (col r c m).apply_symm_apply j⟩⟩

lemma selected (m : Matching r c) :
    Set.range (fun j => ((encode r c m).2 j).val) = m.val := by
  ext e
  constructor
  · rintro ⟨j, rfl⟩
    exact ((col r c m).symm j).property
  · intro h
    exact ⟨_, congrArg Subtype.val ((col r c m).symm_apply_apply ⟨e,h⟩)⟩

lemma encoding : Bijective (encode r c) := by
  constructor
  · intro m m' h
    apply Subtype.ext
    rw [← selected r c m, ← selected r c m', h]
  · rintro ⟨σ, a⟩
    let g := fun j => (a j).val
    have hc : LeftInverse c g := fun j => (a j).property.2
    let s := Set.range g
    have hb : Bijective (fun e : s => c e) := by
      constructor
      · rintro ⟨_,i,rfl⟩ ⟨_,j,rfl⟩ h
        change c (g i) = c (g j) at h
        rw [hc i, hc j] at h
        subst j
        rfl
      · exact fun j => ⟨⟨g j,j,rfl⟩,hc j⟩
    have hr : ∀ e : s, σ (c e) = r e := by
      rintro ⟨_,j,rfl⟩
      change σ (c (g j)) = _
      rw [hc j]
      exact (a j).property.1.symm
    let m : Matching r c := ⟨s,hb, by
      rw [show (fun e : s => r e) = σ ∘ (fun e : s => c e) from funext fun e => (hr e).symm]
      exact σ.bijective.comp hb⟩
    refine ⟨m, ?_⟩
    have hp := partner_unique r c m σ hr
    have he : ∀ (τ : Equiv.Perm (Fin n)) (b : Choices r c τ), σ = τ →
        (∀ j, (b j).val = (a j).val) → Sigma.mk τ b = (⟨σ,a⟩ : Σ ρ, Choices r c ρ) := by
      rintro _ b rfl h
      exact congrArg (Sigma.mk σ) (funext fun j => Subtype.ext (h j))
    apply he _ _ hp
    intro j
    exact congrArg Subtype.val (show (col r c m).symm j = (⟨g j,j,rfl⟩ : s) from
      (Equiv.symm_apply_eq _).mpr (hc j).symm)

/-- lin.exterior.permanent.proof -/
theorem count [Fintype E] :
    Nat.card (Matching r c) =
      per (Matrix.of fun i j => Nat.card {e : E // r e = i ∧ c e = j}) := by
  rw [Nat.card_congr (Equiv.ofBijective _ (encoding r c))]
  unfold Choices per
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_pi, Matrix.of_apply]

/-- lin.exterior.false-permanent-product.witness -/
theorem ones :
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun _ _ => 1
    per A = 2 ∧ A * A = Matrix.of (fun _ _ => 2) ∧ per (A * A) = 8 ∧
      per A * per A = 4 ∧ per (A * A) > per A * per A := by
  intro A
  have constant (x : ℤ) :
      per (Matrix.of (fun _ _ : Fin 2 => x)) = 2 * x ^ 2 := by
    simp [per, Fintype.card_perm]
  have h : per A = 2 := by unfold A; rw [constant]; norm_num
  have p : A * A = Matrix.of (fun _ _ => 2) := by
    ext
    norm_num [A, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h,p,constant]
  norm_num

end
end Arche.Lessons.Exterior.Permanent
