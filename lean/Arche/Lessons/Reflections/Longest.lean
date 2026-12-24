import Mathlib
import Arche.Lessons.Reflections.SimpleRoots
import Arche.Lessons.Reflections.Length

noncomputable section
open scoped RealInnerProductSpace
open Arche.Lessons.Reflections.SimpleRoots
namespace Arche.Lessons.Reflections.Longest
open Length (n opposite step zero)
variable {G E I : Type} [Group G] [Fintype G] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [Fintype I] (R : Roots G E I)
open Classical

def reverses (g : G) := ∀ x ∈ R.P, -R.A g x ∈ R.P

lemma maximal (g : G) (h : ∀ w, n R w ≤ n R g) :
    reverses R g ∧ n R g = R.P.card := by
  have neg (i) : -R.A g (R.d i) ∈ R.P := by
    apply (R.signs g _ (R.mem i)).resolve_left
    intro hp
    have H := step R g i
    rw [ite_eq_left hp] at H
    exact (h (g * R.s i)).not_gt (by omega)
  have allNeg (x) (hx : x ∈ R.P) : R.A g x ∉ R.P := by
    intro hp
    obtain ⟨f,hf,ef⟩ := R.cone _ hx
    have H := R.pos _ hp
    rw [← ef,map_sum,inner_sum] at H
    apply H.not_ge
    apply Finset.sum_nonpos
    intro i _
    rw [map_smul,real_inner_smul_right]
    have hi := R.pos _ (neg i)
    rw [inner_neg_right] at hi
    exact mul_nonpos_of_nonneg_of_nonpos (hf i) (by linarith)
  exact ⟨fun x hx => (R.signs g x hx).resolve_left (allNeg x hx),
    congrArg Finset.card (Finset.filter_true_of_mem allNeg)⟩

lemma inverse (g : G) (hg : reverses R g) : reverses R g⁻¹ := by
  have maps : Set.MapsTo (fun x => -R.A g x) (↑R.P : Set E) ↑R.P := fun x hx => hg x hx
  have inj : Function.Injective (fun x => -R.A g x) :=
    fun _ _ e => (R.A g).injective (neg_injective e)
  let f : ↥R.P → ↥R.P := fun x => ⟨_,maps x.property⟩
  have sur : Function.Surjective f := Finite.surjective_of_injective (fun a b e =>
    Subtype.ext (inj (congrArg Subtype.val e)))
  intro x hx
  obtain ⟨y,e⟩ := sur ⟨x,hx⟩
  have he : -R.A g y.val = x := congrArg Subtype.val e
  rw [← he,map_neg,neg_neg,← R.act,inv_mul_cancel]
  simp

lemma sole (g w : G) (hg : reverses R g) (hw : reverses R w) : g = w := by
  have e : n R (w⁻¹ * g) = 0 := by
    unfold n
    rw [Finset.filter_false_of_mem]
    · rfl
    intro x hx
    exact not_not.mpr (by simpa using inverse R w hw _ (hg _ hx))
  exact (inv_mul_eq_one.mp (zero R _ e)).symm

lemma complement (g : G) (hg : reverses R g) (w : G) :
    n R (g*w) = R.P.card - n R w := by
  have eq : R.P.filter (fun x => R.A (g*w) x ∉ R.P) =
      R.P.filter (fun x => R.A w x ∈ R.P) := by
    apply Finset.filter_congr
    intro x hx
    rw [R.act]
    rcases R.signs w x hx with h|h
    · exact iff_of_true (by simpa using opposite R _ (hg _ h)) h
    · exact iff_of_false (not_not.mpr (by simpa using hg _ h))
        (by simpa using opposite R _ h)
  unfold n
  rw [eq]
  have H := Finset.card_filter_add_card_filter_not (s := R.P) (fun x => R.A w x ∈ R.P)
  omega

/-- grp.reflections.longest.proof — unique maximum, action, involution and complement. -/
theorem longest : ∃ g, (∀ w, n R w ≤ n R g) ∧
    (∀ w, (∀ u, n R u ≤ n R w) → w = g) ∧ reverses R g ∧
    n R g = R.P.card ∧ g*g = 1 ∧ ∀ w, n R (g*w) = n R g - n R w := by
  obtain ⟨g,_,h⟩ := Finset.univ.exists_max_image (n R) Finset.univ_nonempty
  have m (w) := h w (Finset.mem_univ _)
  obtain ⟨hg,e⟩ := maximal R g m
  have hi := sole R g⁻¹ g (inverse R g hg) hg
  exact ⟨g,m,fun w hw => sole R w g (maximal R w hw).1 hg,hg,e,
    by simpa only [hi] using inv_mul_cancel g,
    fun w => by rw [e]; exact complement R g hg w⟩
end Arche.Lessons.Reflections.Longest
