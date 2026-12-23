import Mathlib

namespace Arche.Lessons.LieAlgebras.Weights

open Module
def mult (k : ℕ) := ([4,2,2,0,0,0,-2,-2,-4] : List ℤ).count (k:ℤ)

/-- x.ring.lie.weights.solution, step 1. Adjacent differences for all nonnegative indices. -/
theorem counts (k : ℕ) :
    mult k - mult (k+2) = if k = 0 ∨ k = 2 ∨ k = 4 then 1 else 0 := by
  by_cases h : k ≤ 4
  · interval_cases k <;> decide
  have vanish (i : ℕ) (hi : 4 < i) : mult i = 0 := by
    apply List.count_eq_zero_of_not_mem
    simp
    omega
  rw [vanish k (by omega),vanish (k+2) (by omega)]
  split <;> omega

variable {L X : Type*} [AddCommGroup X] [Module ℂ X]
def fixed (ρ : L → End ℂ X) : Submodule ℂ X := ⨅ x, LinearMap.ker (ρ x)

lemma mem (ρ : L → End ℂ X) (v : X) : v ∈ fixed ρ ↔ ∀ x, ρ x v = 0 := by
  simp [fixed,Submodule.mem_iInf]

def simple (ρ : L → End ℂ X) : Prop :=
  ∀ S : Submodule ℂ X, (∀ x, ∀ v ∈ S, ρ x v ∈ S) → S = ⊥ ∨ S = ⊤

lemma noFixed [FiniteDimensional ℂ X] (ρ : L → End ℂ X) (ir : simple ρ)
    (dim : 1 < finrank ℂ X) (v : X) (hv : ∀ x, ρ x v = 0) : v = 0 := by
  have inv : ∀ x, ∀ w ∈ Submodule.span ℂ {v}, ρ x w ∈ Submodule.span ℂ {v} := by
    intro x w hw
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_smul,hv,smul_zero]
    exact Submodule.zero_mem _
  rcases ir _ inv with h|h
  · exact Submodule.span_singleton_eq_bot.mp h
  · by_contra hn
    have bound : finrank ℂ (Submodule.span ℂ {v}) = 1 := finrank_span_singleton hn
    rw [h,finrank_top] at bound
    omega

variable {ι : Type*} [Fintype ι] {Y : ι → Type*}
  [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)] [∀ i, FiniteDimensional ℂ (Y i)]

/-- x.ring.lie.weights.solution. In the irreducible decomposition supplied by
complete reducibility, only the unique trivial coordinate is fixed. -/
theorem answer (ρ : L → End ℂ X) (σ : ∀ i, L → End ℂ (Y i))
    (l : ι → ℕ) (dim : ∀ i, finrank ℂ (Y i) = l i + 1)
    (ir : ∀ i, simple (σ i)) (triv : ∀ i, l i = 0 → ∀ x, σ i x = 0)
    (d : X ≃ₗ[ℂ] (∀ i, Y i)) (inter : ∀ x v i, d (ρ x v) i = σ i x (d v i))
    (diff : ∀ k, Fintype.card {i // l i = k} = mult k - mult (k+2)) :
    (∀ k, Fintype.card {i // l i = k} = if k = 0 ∨ k = 2 ∨ k = 4 then 1 else 0) ∧
    5+3+1 = (9:ℕ) ∧ finrank ℂ (fixed ρ) = 1 := by
  classical
  refine ⟨fun k => (diff k).trans (counts k),rfl,?_⟩
  have one : Fintype.card {i // l i = 0} = 1 := (diff 0).trans (by decide)
  obtain ⟨⟨j,hj⟩,unique⟩ := Fintype.card_eq_one_iff.mp one
  let p : fixed ρ →ₗ[ℂ] Y j :=
    (LinearMap.proj j).comp (d.toLinearMap.comp (fixed ρ).subtype)
  have inj : Function.Injective p := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    apply Subtype.ext
    apply d.injective
    change d v.val = d 0
    rw [map_zero]
    funext i
    by_cases h : l i = 0
    · have eq : i = j := congrArg Subtype.val (unique ⟨i,h⟩)
      subst i
      exact hv
    apply noFixed (σ i) (ir i) (by rw [dim]; omega)
    intro x
    rw [← inter, (mem ρ _).mp v.property x,map_zero]
    rfl
  have sur : Function.Surjective p := by
    intro y
    let v := d.symm (Pi.single j y)
    have hv : v ∈ fixed ρ := by
      apply (mem ρ v).mpr
      intro x
      apply d.injective
      funext i
      rw [inter,map_zero]
      by_cases h : i = j
      · subst i; rw [triv j hj]; rfl
      simp [v,h]
    refine ⟨⟨v,hv⟩,?_⟩
    change d v j = y
    simp [v]
  rw [(LinearEquiv.ofBijective p ⟨inj,sur⟩).finrank_eq,dim,hj]

end Arche.Lessons.LieAlgebras.Weights
