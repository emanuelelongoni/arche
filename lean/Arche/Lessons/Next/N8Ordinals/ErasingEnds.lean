import Arche.Lessons.Next.N8Ordinals.Rounds
import Mathlib.SetTheory.Cardinal.Aleph
import Arche.Lessons.OrdinalSets.OmegaOne
open Ordinal Order Filter Topology
open scoped Ordinal Cardinal
noncomputable section
namespace Arche.Lessons.Next.N8Ordinals.ErasingEnds
open Rounds

variable {F : Set ℝ}

/-- Step 1. One round takes away the union of the chosen open intervals. -/
lemma closed_step {A : Set ℝ} (hA : IsClosed A) : IsClosed {x | x ∈ A ∧ ¬ Isolated A x} := by
  have ex : ∀ x : {x // Isolated A x}, ∃ p q, p < x.1 ∧ x.1 < q ∧
      ∀ y ∈ A, p < y → y < q → y = x.1 := fun x => x.2.2
  choose p q hp hq only using ex
  have eq : {x | x ∈ A ∧ ¬ Isolated A x} = A \ ⋃ x, Set.Ioo (p x) (q x) := by
    ext y
    constructor
    · rintro ⟨hy, hn⟩
      refine ⟨hy, fun h => ?_⟩
      obtain ⟨x, h1, h2⟩ := Set.mem_iUnion.mp h
      exact hn (only x y hy h1 h2 ▸ x.2)
    · rintro ⟨hy, hn⟩
      exact ⟨hy, fun h => hn (Set.mem_iUnion.mpr ⟨⟨y, h⟩, hp ⟨y, h⟩, hq ⟨y, h⟩⟩)⟩
  rw [eq]
  exact hA.sdiff (isOpen_iUnion fun _ => isOpen_Ioo)

/-- Part (a). -/
lemma closed_rounds (hF : IsClosed F) (a : Ordinal.{0}) : IsClosed (rounds F a) := by
  simp only [rounds]
  induction a using limitRecOn with
  | zero => rwa [erase_zero]
  | add_one a ih => rw [erase_add_one]; exact closed_step ih
  | limit l hl ih => rw [erase_limit hl]; exact isClosed_iInter fun b => isClosed_iInter (ih b)

/-- `x` is erased in the round after `a`. -/
def ErasedAfter (F : Set ℝ) (a : Ordinal.{0}) (x : ℝ) : Prop :=
  x ∈ rounds F a ∧ x ∉ rounds F (a + 1)

lemma ErasedAfter.isolated {a : Ordinal.{0}} {x : ℝ} (h : ErasedAfter F a x) :
    Isolated (rounds F a) x := by
  have := h.2
  simp only [rounds] at this
  rw [erase_add_one] at this
  by_contra hn
  exact this ⟨h.1, hn⟩

/-- A point is erased only once. -/
lemma ErasedAfter.once {a b : Ordinal.{0}} {x : ℝ} (h : ErasedAfter F a x)
    (h' : ErasedAfter F b x) : a = b := by
  rcases lt_trichotomy a b with l | l | l
  · exact (h.2 (erase_anti (add_one_le_iff.mpr l) h'.1)).elim
  · exact l
  · exact (h'.2 (erase_anti (add_one_le_iff.mpr l) h.1)).elim

/-- Step 2, part (b): an interval with rational ends is a receipt for each erased point. -/
lemma countable_erased (F : Set ℝ) : {x | ∃ a, ErasedAfter F a x}.Countable := by
  have receipt : ∀ x : {x | ∃ a, ErasedAfter F a x}, ∃ (a : Ordinal.{0}) (r : ℚ × ℚ),
      ErasedAfter F a x ∧ (r.1 : ℝ) < x ∧ (x : ℝ) < r.2 ∧
      ∀ y ∈ rounds F a, (r.1 : ℝ) < y → y < r.2 → y = x := by
    rintro ⟨x, a, ha⟩
    obtain ⟨_, p, q, hp, hq, only⟩ := ha.isolated
    obtain ⟨r, hr, hr'⟩ := exists_rat_btwn hp
    obtain ⟨s, hs, hs'⟩ := exists_rat_btwn hq
    exact ⟨a, (r, s), ha, hr', hs, fun y hy h1 h2 => only y hy (hr.trans h1) (h2.trans hs')⟩
  choose a I her lo hi only using receipt
  -- for `β ≥ α` the later point is not in the interval of the earlier one
  have key : ∀ x y, a x ≤ a y → I x = I y → y = x := fun x y h e =>
    Subtype.ext (only x y (erase_anti h (her y).1) (e ▸ lo y) (e ▸ hi y))
  have inj : Function.Injective I := fun x y e => by
    rcases le_total (a x) (a y) with h | h
    · exact (key x y h e).symm
    · exact key y x h e.symm
  exact Set.countable_coe_iff.mp inj.countable

/-- Step 3: some round before `ω₁` erases nothing. -/
lemma exists_end (F : Set ℝ) : ∃ a : Ordinal.{0}, a < ω₁ ∧ rounds F (a + 1) = rounds F a := by
  by_contra no
  push Not at no
  have ex : ∀ a : Set.Iio (ω₁ : Ordinal.{0}), ∃ x, ErasedAfter F a x := by
    intro a
    by_contra h
    refine no a a.2 (Set.Subset.antisymm (erase_anti (le_add_right le_rfl)) fun x hx => ?_)
    by_contra hn
    exact h ⟨x, hx, hn⟩
  choose x hx using ex
  have inj : Function.Injective fun a => (⟨x a, a, hx a⟩ : {x | ∃ a, ErasedAfter F a x}) :=
    fun a b e => Subtype.ext ((hx a).once (Subtype.mk.inj e ▸ hx b))
  have := (countable_erased F).to_subtype
  have c : (Set.Iio (ω₁ : Ordinal.{0})).Countable := Set.countable_coe_iff.mp inj.countable
  exact OrdinalSets.OmegaOne.large c.to_subtype

/-- If a round erases nothing, nothing is isolated, and nothing changes any more. -/
lemma after_end {a : Ordinal.{0}} (h : rounds F (a + 1) = rounds F a) :
    (∀ x, ¬ Isolated (rounds F a) x) ∧ ∀ b ≥ a, rounds F b = rounds F a := by
  have none : ∀ x, ¬ Isolated (rounds F a) x := by
    intro x hx
    have := h.superset hx.1
    simp only [rounds] at this
    rw [erase_add_one] at this
    exact this.2 hx
  refine ⟨none, fun b => ?_⟩
  simp only [rounds] at none ⊢
  induction b using limitRecOn with
  | zero => intro hb; rw [le_antisymm hb zero_le]
  | add_one b ih =>
    intro hb
    rcases (show a ≤ b + 1 from hb).lt_or_eq with hb | rfl
    · rw [erase_add_one, ih (lt_add_one_iff.mp hb)]
      ext x
      exact ⟨fun h => h.1, fun h => ⟨h, none x⟩⟩
    · rfl
  | limit l hl ih =>
    intro hb
    refine Set.Subset.antisymm (erase_anti hb) fun x hx => (mem_limit hl).mpr fun b hbl => ?_
    rcases le_total a b with h | h
    · exact (ih b hbl h).superset hx
    · exact erase_anti h hx

/-- A point of `F` that is missing after some rounds has been erased in one of them. -/
lemma erased_of_missing {a : Ordinal.{0}} {x : ℝ} (hx : x ∈ F) (h : x ∉ rounds F a) :
    ∃ b, ErasedAfter F b x := by
  by_contra no
  apply h
  clear h
  simp only [rounds]
  induction a using limitRecOn with
  | zero => rwa [erase_zero]
  | add_one a ih =>
    by_contra hn
    exact no ⟨a, ih, hn⟩
  | limit l hl ih => exact (mem_limit hl).mpr ih

/-- logic.ordinals.erasing-ends.proof, for every set `F` of real numbers. (a) If `F` is closed, all
`F_a` are closed; (b) countably many points are ever erased; (c) the work ends after countably many
rounds, with a set without isolated points; so `F` is a set without isolated points and countably
many further points, and the first one is closed if `F` is. -/
theorem erasing_ends (F : Set ℝ) :
    (IsClosed F → ∀ a : Ordinal.{0}, IsClosed (rounds F a)) ∧
    {x | ∃ a : Ordinal.{0}, x ∈ rounds F a ∧ x ∉ rounds F (a + 1)}.Countable ∧
    (∃ a : Ordinal.{0}, (Set.Iio a).Countable ∧ rounds F (a + 1) = rounds F a) ∧
    (∀ a : Ordinal.{0}, rounds F (a + 1) = rounds F a →
      (∀ b ≥ a, rounds F b = rounds F a) ∧ ∀ x, ¬ Isolated (rounds F a) x) ∧
    ∃ P C : Set ℝ, (∀ x, ¬ Isolated P x) ∧ C.Countable ∧ Disjoint P C ∧ F = P ∪ C ∧
      (IsClosed F → IsClosed P) := by
  obtain ⟨a, ha, h⟩ := exists_end F
  exact ⟨closed_rounds, countable_erased F, ⟨a, Cardinal.countable_Iio_of_lt_omega_one ha, h⟩,
    fun a h => ⟨(after_end h).2, (after_end h).1⟩, rounds F a, F \ rounds F a,
    (after_end h).1, (countable_erased F).mono fun x hx => erased_of_missing hx.1 hx.2,
    Set.disjoint_sdiff_right, (Set.union_sdiff_cancel (erase_sub a)).symm,
    fun hF => closed_rounds hF a⟩

end Arche.Lessons.Next.N8Ordinals.ErasingEnds
