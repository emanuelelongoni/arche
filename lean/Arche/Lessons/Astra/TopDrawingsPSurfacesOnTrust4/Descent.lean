import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust4.Critical
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust4.Descent
noncomputable section
open Critical Set Real
open scoped ContDiff

abbrev P := ℝ × ℝ
def tile := Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1

def exhibits {X : Type} (q : P → X) : Prop :=
  (∃ F : X → ℝ, F ∘ q = height ∧ ContDiff ℝ ∞ (F ∘ q)) ∧
  BijOn q tile univ ∧
  q '' {p ∈ tile | fderiv ℝ height p = 0} =
    {q (0,0), q (0,1/2), q (1/2,0), q (1/2,1/2)} ∧
  (q '' {p ∈ tile | fderiv ℝ height p = 0}).ncard = 4

lemma cosShift (x : ℝ) (k : ℤ) : cos (2*π*(x+k)) = cos (2*π*x) := by
  rw [show 2*π*(x+k) = 2*π*x + k*(2*π) by ring,cos_add_int_mul_two_pi]

lemma bound {x : ℝ} {k : ℤ} (h : x ∈ Ico (0:ℝ) 1) (h' : x+k ∈ Ico (0:ℝ) 1) : k = 0 := by
  have e := Int.floor_eq_zero_iff.mpr h'
  rwa [Int.floor_add_intCast,Int.floor_eq_zero_iff.mpr h,zero_add] at e

theorem descent {X : Type} (q : P → X) (sur : Function.Surjective q)
    (sg : ℤ → ℝ) (z : sg 0 = 1) (sign : ∀ k, sg k = 1 ∨ sg k = -1)
    (rel : ∀ p t, q p = q t ↔ ∃ k l : ℤ, (t.1+k,sg k*t.2+l) = p) :
    exhibits q := by
  have inj : InjOn q tile := by
    intro p hp t ht eq
    obtain ⟨k,l,rfl⟩ := (rel _ _).mp eq
    have hk := bound ht.1 hp.1
    subst k
    simp only [z,one_mul,Int.cast_zero,add_zero] at hp ⊢
    have hl := bound ht.2 hp.2
    simp [hl]
  have both : BijOn q tile univ := by
    refine ⟨mapsTo_univ _ _,inj,?_⟩
    intro x _
    obtain ⟨p,rfl⟩ := sur x
    let k := -⌊p.1⌋
    let y := sg k * p.2
    refine ⟨(Int.fract p.1, Int.fract y),⟨⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,
      Int.fract_nonneg _,Int.fract_lt_one _⟩,(rel _ _).mpr ⟨k,-⌊y⌋,?_⟩⟩
    simp [Int.fract,k,y,sub_eq_add_neg]
  have eq : {p ∈ tile | fderiv ℝ height p = 0} =
      ({(0,0), (0,1/2), (1/2,0), (1/2,1/2)} : Set P) := by
    ext p
    constructor
    · rintro ⟨hp,h⟩
      rcases (critical p hp).mp h with ⟨h1|h1,h2|h2⟩ <;> simp [Prod.ext_iff,h1,h2]
    · simp only [mem_insert_iff,mem_singleton_iff]
      rintro (rfl|rfl|rfl|rfl) <;> constructor
      all_goals first | solve | norm_num [tile] | exact (critical _ (by norm_num)).mpr (by simp)
  refine ⟨?_,both,by simp [eq],?_⟩
  · choose rep repQ using sur
    have h : (height ∘ rep) ∘ q = height := by
      ext x
      obtain ⟨k,l,h⟩ := (rel _ _).mp (repQ (q x))
      simp only [Function.comp_apply,← h,height,cosShift]
      rcases sign k with e|e <;> simp [e]
    exact ⟨height ∘ rep,h,by rw [h]; exact smooth⟩
  · rw [Set.InjOn.ncard_image (inj.mono (show {p ∈ tile | fderiv ℝ height p = 0} ⊆ tile from
      fun _ h => h.1)),eq]
    norm_num [ncard_insert_of_notMem]
end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust4.Descent
