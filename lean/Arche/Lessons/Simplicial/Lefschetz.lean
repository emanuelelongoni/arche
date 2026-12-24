import Mathlib
import Arche.Lessons.Simplicial.Chains

import Arche.Lessons.Simplicial.Euler
noncomputable section
namespace Arche.Lessons.Simplicial.Lefschetz
open Arche.Lessons.Simplicial.Chains
variable {V W : Type} [LinearOrder V] [Fintype V]
open LinearMap Module Arche.Lessons.Simplicial.Boundary

open Arche.Lessons.Simplicial.Euler
variable {K : Chains.Complex V} {f : V → V} (hf : IsMap K K f)
local instance : Module.Finite ℚ (E ℚ V) := Module.Finite.of_basis (basis ℚ)

lemma diagonal (n : ℕ) (s : Face K (n+1)) (h : s.val.image f ≠ s.val) :
    (faceBasis ℚ K (n+1)).repr (onC ℚ hf (n+1) (faceBasis ℚ K (n+1) s)) s = 0 := by
  let l := (ordered s.val).map f
  have he : l.toFinset = s.val.image f := by
    ext x
    simp [l,← List.mem_toFinset (l := ordered s.val)]
  let b := faceBasis ℚ K (n+1)
  have im : (onC ℚ hf (n+1) (b s)).val = word ℚ l := by
    change push ℚ f (faceBasis ℚ K (n+1) s).val = _
    rw [faceBasis_val,canonical,onWord]
  by_cases hn : l.Nodup
  · have hc : l.toFinset.card = n+1 := by
      rw [List.toFinset_card_of_nodup hn]
      simpa [l,ordered] using s.property.2
    let t : Face K (n+1) := ⟨_,he.symm ▸ hf _ s.property.1,hc⟩
    have ne : t ≠ s := fun g => h (he.symm.trans (congrArg Subtype.val g))
    have ht : (b t).val = basis ℚ l.toFinset := faceBasis_val _ _ _ _
    have hz : b.repr (b t) s = 0 := by simp [Ne.symm ne]
    rcases oriented ℚ hn with g|g
    · have eq : onC ℚ hf (n+1) (b s) = b t := Subtype.ext (im.trans (g.trans ht.symm))
      change b.repr (onC ℚ hf (n+1) (b s)) s = 0
      rw [eq,hz]
    · have eq : onC ℚ hf (n+1) (b s) = -(b t) := by
        apply Subtype.ext
        rw [im,g,← ht]; rfl
      change b.repr (onC ℚ hf (n+1) (b s)) s = 0
      rw [eq,map_neg,Finsupp.neg_apply,hz,neg_zero]
  · have eq : onC ℚ hf (n+1) (b s) = 0 := Subtype.ext (im.trans (word_zero ℚ hn))
    change b.repr (onC ℚ hf (n+1) (b s)) s = 0
    rw [eq,map_zero]; rfl

def centre (s : Finset V) (x : V) : ℝ := if x ∈ s then (s.card : ℝ)⁻¹ else 0

def Point (K : Chains.Complex V) (x : V → ℝ) :=
  (∀ a, x a ∈ Set.Icc (0 : ℝ) 1) ∧ (∑ a, x a) = 1 ∧
  Finset.univ.filter (fun a => 0 < x a) ∈ K.faces

lemma barycentre {s : Finset V} (hs : s ∈ K.faces) (hn : s.Nonempty)
    (fix : s.image f = s) :
    Point K (centre s) ∧ ∀ w, (∑ a ∈ Finset.univ.filter (fun a => f a = w), centre s a) =
      centre s w := by
  have hc : (1 : ℝ) ≤ s.card := by exact_mod_cast hn.card_pos
  have hp : (0 : ℝ) < s.card := by linarith
  constructor
  · refine ⟨?_,?_,?_⟩
    · intro a
      unfold centre
      split
      · exact ⟨by positivity,inv_le_one_of_one_le₀ hc⟩
      · exact ⟨le_rfl,zero_le_one⟩
    · simp [centre,hp.ne']
    · have e : Finset.univ.filter (fun a => 0 < centre s a) = s := by
        ext a
        rw [Finset.mem_filter]
        by_cases ha : a ∈ s <;> simp [centre,ha,hp]
      rwa [e]
  · intro w
    have inj : Set.InjOn f s := Finset.card_image_iff.mp (by rw [fix])
    let g (x : V) : ℝ := if x = w then (s.card : ℝ)⁻¹ else 0
    calc
      _ = ∑ a ∈ s, g (f a) := by
        rw [Finset.sum_filter,← Finset.sum_filter_of_ne (s := Finset.univ)
          (p := fun a => a ∈ s) (by intro a _ h; by_contra hn'; simp [centre,hn'] at h)]
        simp [centre,g]
        exact Finset.sum_congr rfl fun x hx => by simp [hx]
      _ = ∑ x ∈ s.image f, g x := (Finset.sum_image inj).symm
      _ = centre s w := by rw [fix]; simp [g,centre]

/-- top.simplicial.lefschetz.proof. A preserved nonempty face and its fixed centre. -/
theorem fixedPoint (h : alt (Nat.card V)
    (fun n => trace ℚ _ (induced ℚ hf false (n+1))) ≠ 0) :
    ∃ s ∈ K.faces, s.Nonempty ∧ s.image f = s ∧ Point K (centre s) ∧
      ∀ w, (∑ a ∈ Finset.univ.filter (fun a => f a = w), centre s a) = centre s w := by
  have existsFace : ∃ s ∈ K.faces, s.Nonempty ∧ s.image f = s := by
    by_contra! no
    apply h
    rw [← traces ℚ hf]
    apply Finset.sum_eq_zero
    intro n _
    let := Fintype.ofFinite (Face K (n+1))
    dsimp only
    rw [trace_eq_matrix_trace ℚ (faceBasis ℚ K (n+1)),Matrix.trace]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro s _
    rw [Matrix.diag_apply,toMatrix_apply]
    exact diagonal hf n s (no _ s.property.1 (Finset.card_pos.mp (by rw [s.property.2]; omega)))
  obtain ⟨s,hs,hn,e⟩ := existsFace
  exact ⟨s,hs,hn,e,barycentre hs hn e⟩

end Arche.Lessons.Simplicial.Lefschetz
