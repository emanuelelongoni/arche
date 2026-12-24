import Mathlib.SetTheory.ZFC.Rank
import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.Tactic

/-! Mostowski's collapse of a set in which different elements differ by an element of the set. -/

namespace Arche.Lessons.ModelsOfSetTheory.Collapse

open ZFSet

universe u

/-- The map of step 1, `π(y) = {π(x) : x ∈ y ∩ N}`, by recursion on the relation `∈`. -/
noncomputable def pi (N y : ZFSet.{u}) : ZFSet.{u} :=
  range fun x : (y ∩ N : ZFSet.{u}) ↦ pi N x.1
termination_by y
decreasing_by exact (mem_inter.1 x.2).1

lemma mem_pi {N y w : ZFSet.{u}} : w ∈ pi N y ↔ ∃ x ∈ y, x ∈ N ∧ pi N x = w := by
  rw [pi, mem_range]
  constructor
  · rintro ⟨⟨x, hx⟩, rfl⟩
    exact ⟨x, (mem_inter.1 hx).1, (mem_inter.1 hx).2, rfl⟩
  · rintro ⟨x, hx, hN, rfl⟩
    exact ⟨⟨x, mem_inter.2 ⟨hx, hN⟩⟩, rfl⟩

/-- The equation of step 1 for a function on `N`. -/
def Equation (N : ZFSet.{u}) (f : N → ZFSet.{u}) : Prop :=
  ∀ y : N, ∀ w, w ∈ f y ↔ ∃ x : N, x.1 ∈ y.1 ∧ f x = w

/-- Step 1, existence and uniqueness of the map. The uniqueness is an induction on the rank. -/
lemma step1 (N : ZFSet.{u}) : ∃! f : N → ZFSet.{u}, Equation N f := by
  refine ⟨fun y ↦ pi N y.1, fun y w ↦ ?_, fun f hf ↦ ?_⟩
  · rw [mem_pi]
    exact ⟨fun ⟨x, h, k, e⟩ ↦ ⟨⟨x, k⟩, h, e⟩, fun ⟨x, h, e⟩ ↦ ⟨x.1, h, x.2, e⟩⟩
  · have key : ∀ o : Ordinal.{u}, ∀ y : N, rank y.1 = o → f y = pi N y.1 := by
      intro o
      induction o using WellFoundedLT.induction with
      | ind o ih =>
        intro y hy
        ext w
        rw [hf y w, mem_pi]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x.1, hx, x.2, (ih _ (hy ▸ rank_lt_of_mem hx) x rfl).symm⟩
        · rintro ⟨x, hx, hN, rfl⟩
          exact ⟨⟨x, hN⟩, hx, ih _ (hy ▸ rank_lt_of_mem hx) ⟨x, hN⟩ rfl⟩
    exact funext fun y ↦ key _ y rfl

/-- The image `M` of the map. -/
noncomputable def image (N : ZFSet.{u}) : ZFSet.{u} := range fun x : N ↦ pi N x.1

/-- Step 1, the image is transitive. -/
lemma step1_transitive (N : ZFSet.{u}) : (image N).IsTransitive := by
  intro w hw v hv
  obtain ⟨y, rfl⟩ := mem_range.1 hw
  obtain ⟨x, -, hN, rfl⟩ := mem_pi.1 hv
  exact mem_range.2 ⟨⟨x, hN⟩, rfl⟩

/-- Different elements of `N` differ by an element of `N`. -/
def Separated (N : ZFSet.{u}) : Prop :=
  ∀ x ∈ N, ∀ y ∈ N, x ≠ y → ∃ z ∈ N, ((z ∈ x ∧ z ∉ y) ∨ (z ∈ y ∧ z ∉ x))

/-- Step 2. The map is injective, by a pair for which the larger rank is as small as possible. -/
lemma step2 {N : ZFSet.{u}} (hN : Separated N) {x y : ZFSet.{u}} (hx : x ∈ N) (hy : y ∈ N)
    (h : pi N x = pi N y) : x = y := by
  by_contra hne
  let B : Set Ordinal.{u} := {o | ∃ x ∈ N, ∃ y ∈ N, x ≠ y ∧ pi N x = pi N y ∧
    o = max (rank x) (rank y)}
  have hB : B.Nonempty := ⟨_, x, hx, y, hy, hne, h, rfl⟩
  obtain ⟨x, hx, y, hy, hne, h, ho⟩ := WellFounded.min_mem (wellFounded_lt) B hB
  have hmin : ∀ z ∈ N, ∀ w ∈ N, z ≠ w → pi N z = pi N w →
      max (rank x) (rank y) ≤ max (rank z) (rank w) := fun z hz w hw hzw e ↦ by
    rw [← ho]
    exact not_lt.1 (WellFounded.not_lt_min wellFounded_lt B ⟨z, hz, w, hw, hzw, e, rfl⟩)
  -- the argument for `z ∈ x`, `z ∉ y`
  have main : ∀ x ∈ N, ∀ y ∈ N, pi N x = pi N y →
      (∀ z ∈ N, ∀ w ∈ N, z ≠ w → pi N z = pi N w →
        max (rank x) (rank y) ≤ max (rank z) (rank w)) →
      ∀ z ∈ N, z ∈ x → z ∉ y → False := by
    intro x _ y _ h hmin z hz hzx hzy
    have h1 : pi N z ∈ pi N y := h ▸ mem_pi.2 ⟨z, hzx, hz, rfl⟩
    obtain ⟨w, hwy, hw, e⟩ := mem_pi.1 h1
    have hzw : z ≠ w := fun e ↦ hzy (e ▸ hwy)
    exact absurd (hmin z hz w hw hzw e.symm)
      (not_le.2 (max_lt_max (rank_lt_of_mem hzx) (rank_lt_of_mem hwy)))
  obtain ⟨z, hz, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hN x hx y hy hne
  · exact main x hx y hy h hmin z hz h1 h2
  · exact main y hy x hx h.symm (by simpa only [max_comm (rank y)] using hmin) z hz h1 h2

/-- Step 3. The map preserves and reflects the relation. -/
lemma step3 {N : ZFSet.{u}} (hN : Separated N) {x y : ZFSet.{u}} (hx : x ∈ N) :
    x ∈ y ↔ pi N x ∈ pi N y := by
  refine ⟨fun h ↦ mem_pi.2 ⟨x, h, hx, rfl⟩, fun h ↦ ?_⟩
  obtain ⟨w, hwy, hw, e⟩ := mem_pi.1 h
  exact step2 hN hw hx e ▸ hwy

/-- `π` is a bijection of `N` onto the transitive set `M` that preserves and reflects `∈`. -/
structure IsCollapse (N M : ZFSet.{u}) (f : N → ZFSet.{u}) : Prop where
  transitive : M.IsTransitive
  injective : Function.Injective f
  image : ∀ w, w ∈ M ↔ ∃ x, f x = w
  mem_iff : ∀ x y : N, x.1 ∈ y.1 ↔ f x ∈ f y

/-- Step 4. A map as in the statement satisfies the equation of step 1. -/
lemma step4 {N M : ZFSet.{u}} {f : N → ZFSet.{u}} (h : IsCollapse N M f) : Equation N f := by
  intro y w
  constructor
  · intro hw
    obtain ⟨x, rfl⟩ := (h.image w).1 (h.transitive _ ((h.image _).2 ⟨y, rfl⟩) hw)
    exact ⟨x, (h.mem_iff x y).2 hw, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact (h.mem_iff x y).1 hx

/-- Step 5. A function with the equation of step 1 fixes the elements of a transitive part. -/
lemma step5 {N T : ZFSet.{u}} {f : N → ZFSet.{u}} (hf : Equation N f) (hT : T.IsTransitive)
    (hTN : T ⊆ N) (y : ZFSet.{u}) : ∀ hy : y ∈ T, f ⟨y, hTN hy⟩ = y := by
  induction y using ZFSet.inductionOn with
  | h y ih =>
    intro hy
    ext w
    rw [hf]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have := ih x.1 hx (hT y hy hx)
      exact this.symm ▸ hx
    · intro hw
      exact ⟨⟨w, hTN (hT y hy hw)⟩, hw, ih w hw (hT y hy hw)⟩

/-- `logic.sets.collapse.proof`. Mostowski's collapse: there are exactly one transitive set `M`
and exactly one bijection of `N` onto `M` that preserves and reflects `∈`, and it fixes the
elements of every transitive `T ⊆ N`. -/
theorem collapse (N : ZFSet.{u})
    (hN : ∀ x ∈ N, ∀ y ∈ N, x ≠ y → ∃ z ∈ N, ((z ∈ x ∧ z ∉ y) ∨ (z ∈ y ∧ z ∉ x))) :
    (∃! M : ZFSet.{u}, ∃ f, IsCollapse N M f) ∧
    (∀ M f g, IsCollapse N M f → IsCollapse N M g → f = g) ∧
    ∀ M f, IsCollapse N M f → ∀ T : ZFSet.{u}, T.IsTransitive → ∀ hT : T ⊆ N,
      ∀ x, ∀ hx : x ∈ T, f ⟨x, hT hx⟩ = x := by
  have uniq : ∀ M M' f g, IsCollapse N M f → IsCollapse N M' g → f = g :=
    fun M M' f g hf hg ↦ (step1 N).unique (step4 hf) (step4 hg)
  refine ⟨⟨image N, ⟨fun x ↦ pi N x.1, step1_transitive N,
      fun x y h ↦ Subtype.ext (step2 hN x.2 y.2 h), fun w ↦ mem_range,
      fun x y ↦ step3 hN x.2⟩, ?_⟩, fun M f g ↦ uniq M M f g, ?_⟩
  · rintro M ⟨g, hg⟩
    have hf : IsCollapse N (image N) (fun x ↦ pi N x.1) := ⟨step1_transitive N,
      fun x y h ↦ Subtype.ext (step2 hN x.2 y.2 h), fun w ↦ mem_range, fun x y ↦ step3 hN x.2⟩
    ext w
    rw [hg.image, hf.image, uniq _ _ _ _ hg hf]
  · intro M f hf T hT hTN x hx
    exact step5 (step4 hf) hT hTN x hx

end Arche.Lessons.ModelsOfSetTheory.Collapse
