import Mathlib
import Arche.Lessons.Next.N9Scalars.Change
namespace Arche.Lessons.Astra.ClaimsDevModScalarsChangeRoomForAQuarterTurn2.Presentation
open MeasureTheory Set Real Filter Topology
noncomputable section

open Arche.Lessons.Next.N9Scalars.Change
open Arche.Lessons.Modules.FreeCoordinates
open Arche.Lessons.First.W6Modules.Presented
open Finsupp

abbrev S := GaussianInt
def f : ℤ →+* S := Int.castRingHom _
def i : S := Zsqrtd.sqrtd
def K : Set (Bool →₀ ℤ) := {single false 2, single false 3 + single true (-5)}

lemma extra : single false (i-1) ∉ imposed f Bool K := by
  unfold imposed K
  rw [Set.image_insert_eq, Set.image_singleton,Submodule.mem_span_pair]
  rintro ⟨a,b,h⟩
  have x := DFunLike.congr_fun h false
  have y := DFunLike.congr_fun h true
  simp [mapped,f] at x y
  have z := congrArg Zsqrtd.im y
  have u := congrArg Zsqrtd.im x
  simp [i,Zsqrtd.im_mul] at u z
  omega

lemma missing : single (1 : Fin 4) (1:S) + single 0 (-i) ∉
    Submodule.span S ({single 0 2, single 0 3 + single 2 (-5)} : Set (Fin 4 →₀ S)) := by
  rw [Submodule.mem_span_pair]
  rintro ⟨a,b,h⟩
  have z := DFunLike.congr_fun h 1
  simp at z

theorem certificate {M : Type*} [AddCommGroup M] (x : Bool → M)
    (hx : Generates ℤ x) (hr : Submodule.span ℤ K = relations ℤ x) :
    Generates S (fun j => el f 1 (x j)) ∧
    imposed f Bool K = relations S (fun j => el f 1 (x j)) ∧
    (∃ E : ((Bool →₀ S) ⧸ imposed f Bool K) ≃ₗ[S] Extended f M,
      ∀ d, E (Submodule.Quotient.mk d) = combination (fun j => el f 1 (x j)) d) ∧
    single false (i-1) ∉ imposed f Bool K ∧
    single (1 : Fin 4) (1:S) + single 0 (-i) ∉
      Submodule.span S ({single 0 2, single 0 3 + single 2 (-5)} : Set (Fin 4 →₀ S)) :=
  ⟨generate f hx, relations_generated f hx K hr, presentation f hx K hr, extra, missing⟩

end
end Arche.Lessons.Astra.ClaimsDevModScalarsChangeRoomForAQuarterTurn2.Presentation
