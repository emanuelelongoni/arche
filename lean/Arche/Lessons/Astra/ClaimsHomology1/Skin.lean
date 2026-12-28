import Arche.Lessons.Astra.ClaimsHomology1.Handles

namespace Arche.Lessons.Astra.ClaimsHomology1.Skin

open Ball Handles Set Filter Topology

def deep (a : ℝ) (x : X) :=
  (a < |x 0| ∧ a < |x 1|) ∨ (a < |x 0| ∧ a < |x 2|) ∨ (a < |x 1| ∧ a < |x 2|)

lemma closed (a : ℝ) : IsClosed (wood a) := by
  have h (i : Fin 3) : IsClosed {x : X | a ≤ |x i|} := isClosed_le continuous_const (by fun_prop)
  exact (isClosed_setOf_forall (fun _ => isClosed_le (by fun_prop) continuous_const)).inter
    (((h 0).inter (h 1)).union (((h 0).inter (h 2)).union ((h 1).inter (h 2))))

lemma strict {a : ℝ} (ha : 0 < a) {x : X} :
    x ∈ interior (wood a) ↔ (∀ i, |x i| < 1) ∧ deep a x := by
  constructor
  · intro hx
    have hc : Continuous (fun t : ℝ => t • x) := by fun_prop
    have h : ∀ᶠ t : ℝ in 𝓝 1, t • x ∈ wood a :=
      hc.continuousAt.eventually (mem_interior_iff_mem_nhds.mp (by simpa using hx))
    obtain ⟨t,ht,htx⟩ := h.exists_gt
    obtain ⟨r,hr,hrx,hr'⟩ := (h.and (lt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))).exists_lt
    constructor
    · intro i
      have hti := htx.1 i
      rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (by linarith : 0 < t)] at hti
      by_contra! hle
      nlinarith
    · have hri (i : Fin 3) (hi : a ≤ |(r • x) i|) : a < |x i| := by
        rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hr'] at hi
        nlinarith [abs_nonneg (x i)]
      rcases hrx.2 with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · exact Or.inl ⟨hri _ h₁,hri _ h₂⟩
      · exact Or.inr (Or.inl ⟨hri _ h₁,hri _ h₂⟩)
      · exact Or.inr (Or.inr ⟨hri _ h₁,hri _ h₂⟩)
  · intro hx
    have h (i : Fin 3) : IsOpen {x : X | a < |x i|} := isOpen_lt continuous_const (by fun_prop)
    have ho : IsOpen {y : X | (∀ i, |y i| < 1) ∧ deep a y} :=
      (isOpen_setOf_forall (fun _ => isOpen_lt (by fun_prop) continuous_const)).inter
        (((h 0).inter (h 1)).union (((h 0).inter (h 2)).union ((h 1).inter (h 2))))
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [ho.mem_nhds hx] with y hy
    refine ⟨fun i => (hy.1 i).le,?_⟩
    rcases hy.2 with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact Or.inl ⟨h₁.le,h₂.le⟩
    · exact Or.inr (Or.inl ⟨h₁.le,h₂.le⟩)
    · exact Or.inr (Or.inr ⟨h₁.le,h₂.le⟩)

lemma closedBlock (a : ℝ) (s : Sign) : IsClosed (block a s) := by
  have eq : block a s = wood a ∩ {x | ∀ i, 0 ≤ Ball.flip s x i} := Set.ext fun _ => mem_block
  rw [eq]
  exact (closed a).inter (isClosed_setOf_forall fun i =>
    isClosed_le continuous_const ((continuous_apply i).comp (cont_flip s)))
