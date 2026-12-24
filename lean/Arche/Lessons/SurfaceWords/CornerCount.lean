import Arche.Lessons.SurfaceWords.Homology

/-! top.surfaces.classification.proof, Step 3: the classes of corners and the characteristic of given words,
and the theorem. `turn` is the equation between corners that a pair of sides gives; `labels` shows that
corners with different labels are different. -/

open Set Topology unitInterval MulOpposite
open Arche.Lessons.SurfaceWords.VanKampen
open Arche.Lessons.SurfaceWords.Points Arche.Lessons.SurfaceWords.Discs Arche.Lessons.SurfaceWords.Words
open Arche.Lessons.SurfaceWords.Words.Gluing Arche.Lessons.SurfaceWords.WordGroup
open Arche.Lessons.SurfaceWords.Classification Arche.Lessons.SurfaceWords.Homology
namespace Arche.Lessons.SurfaceWords.CornerCount
noncomputable section

variable {α : Type*} {W : Word α}

/-! ### The classes of corners -/

/-- The point of `|W|` that the corner `i` gives, for `0 ≤ i ≤ n`; the corners `0` and `n` are equal. -/
def cor (W : Word α) (i : ℕ) : Surface W := (poly W).pt (circ W.length i)

lemma cor_len : cor W W.length = cor W 0 := by
  unfold cor
  rcases Nat.eq_zero_or_pos W.length with h | h
  · exact congrArg _ (congrArg _ (congrArg _ h))
  · rw [circ_zero _ h, Nat.cast_zero]

/-- Two sides with the same letter give equations between corners. -/
lemma turn {i j : ℕ} {a : α} {b c : Bool} (hi : W[i]? = some (a, b)) (hj : W[j]? = some (a, c)) :
    (b = c → cor W i = cor W j ∧ cor W (i + 1) = cor W (j + 1)) ∧
    (b ≠ c → cor W i = cor W (j + 1) ∧ cor W (i + 1) = cor W j) := by
  obtain ⟨li, hi⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨lj, hj⟩ := List.getElem?_eq_some_iff.mp hj
  have key (d : Bool) : cor W (corner W (⟨i, li⟩, d)) = cor W (corner W (⟨j, lj⟩, d)) := by
    unfold cor
    rw [← path_tip, ← path_tip]
    refine (poly W).pt_eq_of (s := ⟨i, li⟩) (s' := ⟨j, lj⟩) ?_ _
    change W[i].1 = W[j].1
    rw [hi, hj]
  have k0 := key false
  have k1 := key true
  simp only [corner, Fin.getElem_fin, hi, hj] at k0 k1
  cases b <;> cases c <;> simp_all

/-- Corners with different labels are different points, if the labels agree at the ends of each two sides
with the same letter. -/
lemma labels {T : Type*} (f : ℕ → T) (f0 : f W.length = f 0)
    (hf : ∀ (i j : Fin W.length) (b : Bool), W[i].1 = W[j].1 → f (corner W (i, b)) = f (corner W (j, b)))
    {i j : ℕ} (hi : i < W.length) (hj : j < W.length) (h : cor W i = cor W j) : f i = f j := by
  have h0 : 0 < W.length := by omega
  -- each corner is an end of a side
  have e (i) (hi : i < W.length) : ∃ e, corner W e = i :=
    ⟨(⟨i, hi⟩, !W[i].2), by simp [corner]⟩
  obtain ⟨a, rfl⟩ := e i hi
  obtain ⟨b, rfl⟩ := e j hj
  have h' : (poly W).pt ((poly W).path a.1 (tip a.2)) = (poly W).pt ((poly W).path b.1 (tip b.2)) := by
    rw [path_tip, path_tip]; exact h
  have := (ends_eq (regular_poly W) a b).mp h'
  clear h h' hi hj
  have le (e : Fin W.length × Bool) : ((corner W e : ℕ) : ℝ) ∈ Icc 0 (W.length : ℝ) := by
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have := e.1.2
    exact_mod_cast (show corner W e ≤ W.length by unfold corner; split <;> omega)
  induction this with
  | rel a b h =>
    rcases h with ⟨h, k⟩ | h
    · obtain ⟨a, c⟩ := a; obtain ⟨b, d⟩ := b
      obtain rfl : c = d := k
      exact hf a b c h
    · rw [path_tip, path_tip] at h
      rcases circ_eq h0 (le a) (le b) h with h | ⟨h, k⟩ | ⟨h, k⟩
      · rw [show corner W a = corner W b by exact_mod_cast h]
      · rw [show corner W a = 0 by exact_mod_cast h, show corner W b = W.length by exact_mod_cast k, f0]
      · rw [show corner W a = W.length by exact_mod_cast h, show corner W b = 0 by exact_mod_cast k, f0]
  | refl a => rfl
  | symm a b h ih => exact ih.symm
  | trans a b c h k ih ih' => exact ih.trans ih'

/-- If each corner is one of the points `cor W (r k)`, and these have different labels, their number is `V`. -/
lemma V_eq {k : ℕ} (r : Fin k → ℕ) (hr : ∀ a, r a < W.length)
    (all : ∀ i < W.length, ∃ a, cor W i = cor W (r a)) (inj : ∀ a b, cor W (r a) = cor W (r b) → a = b) :
    V W = k := by
  have : corners W = range fun a => cor W (r a) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨a, h⟩ := all i i.2
      exact ⟨a, h.symm⟩
    · rintro ⟨a, rfl⟩; exact ⟨⟨r a, hr a⟩, rfl⟩
  rw [V, this, ← image_univ, ncard_image_of_injective _ fun a b h => inj a b h, ncard_univ, Nat.card_fin]

/-- If all corners are equal, then `V = 1`. -/
lemma V_one (hW : W ≠ []) (h : ∀ i < W.length, cor W i = cor W 0) : V W = 1 :=
  V_eq (fun _ : Fin 1 => 0) (fun _ => pos hW) (fun i hi => ⟨0, h i hi⟩) fun _ _ _ => Subsingleton.elim _ _

/-- The word has two sides for each letter. -/
lemma length_eq [DecidableEq α] (hW : IsWord W) : W.length = 2 * E W := by
  have h1 := List.sum_toFinset_count_eq_length (names W)
  have h2 : ∑ a ∈ (names W).toFinset, (names W).count a = ∑ a ∈ (names W).toFinset, 2 :=
    Finset.sum_congr rfl fun a ha => hW.2 a (List.mem_toFinset.mp ha)
  have h3 : E W = (names W).toFinset.card := by
    rw [E, Letters, Nat.card_coe_set_eq, ← ncard_coe_finset]
    congr 1
    ext a
    simp only [mem_range, List.coe_toFinset, mem_ofPred_eq, List.mem_map]
    constructor
    · rintro ⟨i, h⟩; exact ⟨_, List.getElem_mem i.2, h⟩
    · rintro ⟨x, hx, h⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      exact ⟨⟨i, hi⟩, h⟩
  rw [h2, Finset.sum_const, List.length_map, smul_eq_mul] at h1
  omega

end
end Arche.Lessons.SurfaceWords.CornerCount
