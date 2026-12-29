import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopCohomologySubdivisionFinerNet1.Rotate
noncomputable section

abbrev V := Fin 7
def face (s : Finset V) : Prop :=
  ∃ i : V, s ⊆ {i, i+1, i+3} ∨ s ⊆ {i, i+2, i+3}

lemma simplicial (s : Finset V) (hs : face s) : face (s.image (· + 1)) := by
  obtain ⟨i,h|h⟩ := hs
  · refine ⟨i+1, .inl ((Finset.image_subset_image h).trans ?_)⟩
    simp [Finset.image_insert, add_right_comm i 3 1]
  · refine ⟨i+1, .inr ((Finset.image_subset_image h).trans ?_)⟩
    simp [Finset.image_insert, add_right_comm i 3 1, add_right_comm i 2 1]

/-- Coordinates for oriented edges [i,i+j] for j = 1,2,3, and for the
    triangles Aᵢ=[i,i+1,i+3], Bᵢ=[i,i+2,i+3]. -/
abbrev C₀ := V → ℤ
abbrev C₁ := C₀ × C₀ × C₀
abbrev C₂ := C₀ × C₀
abbrev C₃ := Fin 0 → ℤ

-- Coefficient at i after translation is the old coefficient at i-1.
def R : C₀ →ₗ[ℤ] C₀ where
  toFun u i := u (i-1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma translated (i : V) : R (Pi.single i 1) = Pi.single (i+1) 1 := by
  ext j
  simp [R, Pi.single_apply, sub_eq_iff_eq_add]

def R₁ := R.prodMap (R.prodMap R)
def R₂ := R.prodMap R

def d₁ : C₁ →ₗ[ℤ] C₀ where
  toFun e := R e.1 - e.1 + (R (R e.2.1) - e.2.1) + (R (R (R e.2.2)) - e.2.2)
  map_add' u v := by simp; abel
  map_smul' c u := by ext; simp [R,mul_add,mul_sub]

def d₂ : C₂ →ₗ[ℤ] C₁ where
  toFun t := (t.1 + R (R t.2), R t.1 + t.2, -(t.1 + t.2))
  map_add' u v := by ext <;> simp <;> ring
  map_smul' c u := by ext <;> simp [R,smul_add]

def d₃ : C₃ →ₗ[ℤ] C₂ := 0

def h₀ : C₀ →ₗ[ℤ] C₁ := LinearMap.id.prod 0

-- The 2-step loop is filled by Aᵢ - Bᵢ, the 3-step loop by Aᵢ - Bᵢ₊₁.
def h₁ : C₁ →ₗ[ℤ] C₂ where
  toFun e := (e.2.1 + e.2.2, -(e.2.1 + R e.2.2))
  map_add' u v := by ext <;> simp <;> ring
  map_smul' c u := by ext <;> simp [R,smul_add]

def h₂ : C₂ →ₗ[ℤ] C₃ := 0

lemma boundary (t : C₂) : d₁ (d₂ t) = 0 := by
  simp [d₁,d₂]
  abel

lemma thread (u : C₀) : d₁ (h₀ u) = R u - u := by simp [d₁,h₀]

lemma loops (e : C₁) : d₂ (h₁ e) + h₀ (d₁ e) = R₁ e - e := by
  apply Prod.ext
  · simp [h₁,h₀,d₁,d₂,R₁]; abel
  · apply Prod.ext <;> simp [h₁,h₀,d₁,d₂,R₁] <;> abel

lemma triangles (t : C₂) : d₃ (h₂ t) + h₁ (d₂ t) = R₂ t - t := by
  apply Prod.ext <;> simp [d₃,h₁,d₂,R₂] <;> abel

lemma commute₁ (e : C₁) : d₁ (R₁ e) = R (d₁ e) := by simp [R₁,d₁]
lemma commute₂ (t : C₂) : d₂ (R₂ t) = R₁ (d₂ t) := by simp [R₂,d₂,R₁]

def borders := (LinearMap.range d₂).comap (LinearMap.ker d₁).subtype
abbrev H₁ := LinearMap.ker d₁ ⧸ borders
abbrev H₂ := LinearMap.ker d₂

def rotateCycle (z : LinearMap.ker d₁) : LinearMap.ker d₁ :=
  ⟨R₁ z, by rw [LinearMap.mem_ker,commute₁,LinearMap.mem_ker.mp z.property,map_zero]⟩

lemma identity₁ (z : LinearMap.ker d₁) :
    (Submodule.Quotient.mk (rotateCycle z) : H₁) = Submodule.Quotient.mk z := by
  apply (Submodule.Quotient.eq borders).mpr
  refine ⟨h₁ z, ?_⟩
  change d₂ (h₁ z) = R₁ z - z.val
  simpa [LinearMap.mem_ker.mp z.property] using loops z

lemma identity₂ (t : H₂) : R₂ t = t.val := by
  apply sub_eq_zero.mp
  rw [← triangles,LinearMap.mem_ker.mp t.property,map_zero,d₃,LinearMap.zero_apply,add_zero]

theorem certificate :
    (∀ s, face s → face (s.image (· + 1))) ∧
    (∀ i : V, h₀ (Pi.single i 1) = (Pi.single i 1,0,0)) ∧
    (∀ u, d₁ (h₀ u) = R u - u) ∧
    (∀ e, d₂ (h₁ e) + h₀ (d₁ e) = R₁ e - e) ∧
    h₂ = 0 ∧ (∀ t, d₃ (h₂ t) + h₁ (d₂ t) = R₂ t - t) ∧
    (∀ z : LinearMap.ker d₁, (Submodule.Quotient.mk (rotateCycle z) : H₁) = Submodule.Quotient.mk z) ∧
    ∀ t : H₂, R₂ t = t.val :=
  ⟨simplicial,fun _ => rfl,thread,loops,rfl,triangles,identity₁,identity₂⟩

end
end Arche.Lessons.Astra.ClaimsDevTopCohomologySubdivisionFinerNet1.Rotate
