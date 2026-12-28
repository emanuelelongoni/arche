import Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Seven
import Arche.Lessons.Astra.LinearTransvections1.Generate
import Mathlib
namespace Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields2.Relations
open Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Seven
open Matrix
open Arche.Lessons.Astra.LinearTransvections1.Generate

def laws {G : Type*} [Group G] (a b c : G) :=
  a^7 = 1 ∧ b^3 = 1 ∧ b*a*b⁻¹ = a^2 ∧ c^2 = 1 ∧ (c*b)^2 = 1 ∧ (a*c)^3 = 1

def words : Set (FreeGroup (Fin 3)) :=
  let a := FreeGroup.of (0 : Fin 3)
  let b := FreeGroup.of (1 : Fin 3)
  let c := FreeGroup.of (2 : Fin 3)
  {a^7,b^3,b*a*b⁻¹*(a^2)⁻¹,c^2,(c*b)^2,(a*c)^3}

abbrev Pres := PresentedGroup words
def gen : Fin 3 → Pres := PresentedGroup.of

lemma testLaws {G : Type*} [Group G] (f : FreeGroup (Fin 3) →* G) :
    (∀ r ∈ words, f r = 1) ↔ laws (f (.of 0)) (f (.of 1)) (f (.of 2)) := by
  simp [words,laws, mul_inv_eq_one]

lemma valid : laws (gen 0) (gen 1) (gen 2) :=
  (testLaws (PresentedGroup.mk words)).mp (fun _ => PresentedGroup.one_of_mem)

lemma build {G : Type*} [Group G] {a b c : G} (h : laws a b c) :
    ∃ f : Pres →* G, f (gen 0) = a ∧ f (gen 1) = b ∧ f (gen 2) = c := by
  have ok : ∀ r ∈ words, FreeGroup.lift ![a,b,c] r = 1 := by
    rw [testLaws]; simpa using h
  exact ⟨PresentedGroup.toGroup ok, PresentedGroup.toGroup.of ok, PresentedGroup.toGroup.of ok,
    PresentedGroup.toGroup.of ok⟩

def diag : S := ⟨!![3,0;0,5], by rw [det_fin_two]; decide⟩
def a := proj 7 (T 1)
def b := proj 7 diag
def c := proj 7 W

lemma check : laws a b c := by
  unfold laws a b c
  rw [mul_inv_eq_iff_eq_mul]
  simp only [← map_mul, ← map_pow, ← map_one (proj 7), peq]
  decide +kernel

lemma generates (H : Subgroup L) (ha : a ∈ H) (hc : c ∈ H) : H = ⊤ := by
  have up : ∀ x : F, T x ∈ H.comap (proj 7) := by
    intro x
    have e : ∀ y : F, T y = T 1 ^ y.val := by decide +kernel
    rw [e]
    exact (H.comap (proj 7)).pow_mem (show T 1 ∈ H.comap (proj 7) from ha) _
  have down (x : F) : W * T (-x) * W⁻¹ ∈ H.comap (proj 7) :=
    (H.comap (proj 7)).mul_mem ((H.comap (proj 7)).mul_mem hc (up _))
      ((H.comap (proj 7)).inv_mem hc)
  have all : ⊤ ≤ H.comap (proj 7) := by
    rw [← (byRows 1 F).1.1, Subgroup.closure_le]
    rintro _ ⟨⟨i,j,h,x⟩,rfl⟩
    have upper : ∀ y : F, (TransvectionStruct.mk (0 : Fin 2) 1 (by decide) y).toSpecialLinearGroup =
        T y := by decide +kernel
    have lower : ∀ y : F, (TransvectionStruct.mk (1 : Fin 2) 0 (by decide) y).toSpecialLinearGroup * W =
        W * T (-y) := by decide +kernel
    fin_cases i <;> fin_cases j
    · exact (h rfl).elim
    · erw [upper x]; exact up _
    · erw [eq_mul_inv_iff_mul_eq.mpr (lower x)]; exact down _
    · exact (h rfl).elim
  apply top_unique
  intro x _
  obtain ⟨y,rfl⟩ := onto 7 x
  exact all (Subgroup.mem_top y)

end Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields2.Relations
