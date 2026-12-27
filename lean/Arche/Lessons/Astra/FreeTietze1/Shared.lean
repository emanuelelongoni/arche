import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.FreeTietze1.Shared
open Set
noncomputable section
open Classical
abbrev W (A : Type*) := List (A × Bool)
variable {A : Type*} {X Y : Set A} {R S : Set (W A)} {w : W A} {z : A}
def Uses (X : Set A) (w : W A) := ∀ p ∈ w, p.1 ∈ X
def Ok (X : Set A) (R : Set (W A)) := ∀ r ∈ R, Uses X r
def eqn (z : A) (w : W A) : W A := (z,false)::w
def ev {G : Type*} [Group G] (f : A → G) (w : W A) : G :=
  (w.map fun p => cond p.2 (f p.1) (f p.1)⁻¹).prod
def letter (X : Set A) (x : A) : FreeGroup X := if h : x ∈ X then FreeGroup.of ⟨x,h⟩ else 1
def rels (X : Set A) (R : Set (W A)) := ev (letter X) '' R
abbrev P (X : Set A) (R : Set (W A)) := PresentedGroup (rels X R)
def gen (X : Set A) (R : Set (W A)) (x : A) : P X R :=
  PresentedGroup.mk _ (letter X x)
def val (X : Set A) (R : Set (W A)) := ev (gen X R)

variable {G H : Type*} [Group G] [Group H]
@[simp] lemma ev_nil (f : A → G) : ev f [] = 1 := by simp [ev]
@[simp] lemma ev_cons (f : A → G) (p : A × Bool) (w : W A) :
    ev f (p::w) = (cond p.2 (f p.1) (f p.1)⁻¹) * ev f w := by simp [ev]
@[simp] lemma ev_eqn (f : A → G) (z : A) (w : W A) :
    ev f (eqn z w) = (f z)⁻¹ * ev f w := by simp [eqn]
lemma ev_map (f : A → G) (g : G →* H) (w : W A) :
    g (ev f w) = ev (fun x => g (f x)) w := by
  induction w with
  | nil => simp
  | cons p w ih => cases p with | mk a b => cases b <;> simp [ih]

lemma ev_congr {f g : A → G} (hw : Uses X w) (h : ∀ x ∈ X, f x = g x) : ev f w = ev g w := by
  unfold ev
  congr 1
  exact List.map_congr_left (fun p hp => by rw [h _ (hw _ hp)])

lemma gen_of {x : A} (hx : x ∈ X) : gen X R x = PresentedGroup.of ⟨x,hx⟩ := by
  simp [gen,letter,hx,PresentedGroup.of]

lemma val_mk (X : Set A) (R : Set (W A)) (w : W A) :
    val X R w = PresentedGroup.mk _ (ev (letter X) w) := (ev_map _ _ _).symm
lemma kill (h : w ∈ R) : val X R w = 1 := by
  rw [val_mk]; exact PresentedGroup.one_of_mem (mem_image_of_mem _ h)

lemma lift (ok : Ok X R) (f : A → G) (hf : ∀ r ∈ R, ev f r = 1) :
    ∃ g : P X R →* G, ∀ x ∈ X, g (gen X R x) = f x := by
  have t : ∀ r ∈ rels X R, FreeGroup.lift (fun x : X => f x) r = 1 := by
    rintro _ ⟨w,hw,rfl⟩
    rw [ev_map,← hf w hw]
    exact ev_congr (ok w hw) (fun x hx => by simp [letter,hx])
  refine ⟨PresentedGroup.toGroup t,fun x hx => ?_⟩
  rw [gen_of hx,PresentedGroup.toGroup.of]

lemma agree {g h : P X R →* G} (e : ∀ x ∈ X, g (gen X R x) = h (gen X R x)) :
    g = h := by
  apply PresentedGroup.ext
  rintro ⟨x,hx⟩
  simpa only [gen_of hx] using e x hx

lemma Uses.mono (h : Uses X w) (le : X ⊆ Y) : Uses Y w := fun p hp => le (h p hp)

lemma Ok.mono (h : Ok X R) (le : X ⊆ Y) : Ok Y R := fun r hr => (h r hr).mono le
end
end Arche.Lessons.Astra.FreeTietze1.Shared
