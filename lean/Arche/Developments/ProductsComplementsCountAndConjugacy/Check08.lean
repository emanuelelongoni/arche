import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin

namespace Arche.Developments.ProductsComplementsCountAndConjugacy.Check08
set_option maxHeartbeats 4000000
-- Complement coordinates from the examples in §5. For cyclic quotient
-- of order two count values at its generator, modulo principal changes.
def cyclic (m : ℕ) [NeZero m] (inv : Bool) :=
  let φ := fun a : ZMod m => if inv then -a else a
  let Z := Finset.univ.filter fun a : ZMod m => a + φ a = 0
  let B := Finset.univ.image fun a : ZMod m => a - φ a
  (Z.card, (Z.image fun a => B.image (fun b => a+b)).card)

-- Elements of V₄ on the four points, numbered from zero.
def klein : Finset (Equiv.Perm (Fin 4)) :=
  open Equiv in
  {1,swap 0 1 * swap 2 3,swap 0 2 * swap 1 3,swap 0 3 * swap 1 2}


abbrev S := Equiv.Perm (Fin 4)
def A : S := Equiv.swap 0 1
def B : S := Equiv.swap 1 2
def words (x y : S) : Finset S := {1,x,y,x*y,y*x,x*y*x}
def move (v : S) (L : Finset S) := L.image fun x => v*x*v⁻¹
def family := klein.image fun v => move v (words A B)

-- The lifts of (01),(12) are determined up to a Klein factor.
-- Their squares and the cube of their product lie in the kernel.
def isComp (L : Finset S) : Prop :=
  1 ∈ L ∧ (∀ x ∈ L, ∀ y ∈ L, x*y ∈ L) ∧ (∀ x ∈ L, x⁻¹ ∈ L) ∧
  (∀ x ∈ klein, x ∈ L → x = 1) ∧ L.card = 6

lemma classify (L : Finset S) : isComp L ↔ L ∈ family := by
  constructor
  · rintro ⟨one,mul,inv,meet,card⟩
    have full : (klein ×ˢ L).image (fun p => p.1⁻¹*p.2) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injOn,Finset.card_product,card,Fintype.card_perm,Fintype.card_fin]
      · decide
      · rintro ⟨v,x⟩ h ⟨w,y⟩ k e
        obtain ⟨hv,hx⟩ := Finset.mem_product.mp h
        obtain ⟨hw,hy⟩ := Finset.mem_product.mp k
        change v⁻¹*x = w⁻¹*y at e
        have eq : w*v⁻¹ = y*x⁻¹ := by
          simpa [mul_assoc] using congrArg (fun z => w*z*x⁻¹) e
        have cl : ∀ i ∈ klein, ∀ j ∈ klein, i*j⁻¹ ∈ klein := by decide
        have vw := mul_inv_eq_one.mp (meet _ (cl _ hw _ hv) (eq.symm ▸ mul _ hy _ (inv _ hx)))
        change w = v at vw
        subst w
        rw [mul_left_cancel e]
    have lift (z : S) : ∃ v ∈ klein, v*z ∈ L := by
      obtain ⟨⟨v,x⟩,h,e⟩ := Finset.mem_image.mp (full.symm ▸ Finset.mem_univ z :
        z ∈ (klein ×ˢ L).image (fun p => p.1⁻¹*p.2))
      obtain ⟨hv,hx⟩ := Finset.mem_product.mp h
      exact ⟨v,hv,by rw [← e]; simpa using hx⟩
    obtain ⟨v,hv,hx⟩ := lift A
    obtain ⟨w,hw,hy⟩ := lift B
    have test : ∀ i ∈ klein, ∀ j ∈ klein,
        let x := i*A
        let y := j*B
        x*x ∈ klein ∧ y*y ∈ klein ∧ (x*y)^3 ∈ klein ∧
        (x*x = 1 → y*y = 1 → (x*y)^3 = 1 →
          (words x y).card = 6 ∧ words x y ∈ family) := by decide
    obtain ⟨p,q,r,t⟩ := test _ hv _ hw
    have hxy := mul _ hx _ hy
    obtain ⟨size,mem⟩ := t (meet _ p (mul _ hx _ hx)) (meet _ q (mul _ hy _ hy))
      (meet _ r (by rw [pow_succ,pow_two]; exact mul _ (mul _ hxy _ hxy) _ hxy))
    have sub : words (v*A) (w*B) ⊆ L := by
      intro z hz
      simp only [words,Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
      · exact one
      · exact hx
      · exact hy
      · exact hxy
      · exact mul _ hy _ hx
      · exact mul _ hxy _ hx
    rwa [← Finset.eq_of_subset_of_card_le sub (by omega)]
  · intro h
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
    simp only [klein,Finset.mem_insert,Finset.mem_singleton] at hv
    refine ⟨?_,?_,?_,?_,?_⟩
    all_goals rcases hv with rfl|rfl|rfl|rfl <;> decide

-- A stabiliser is labelled by its fixed point. Its conjugate by v
-- has label v i. Count distinct orbits as sets, not representatives.
def stabilisers :=
  let pts := Finset.univ (α := Fin 4)
  (pts.card,(pts.image fun i => klein.image fun v => v i).card)

theorem certificate :
    (∀ L, isComp L ↔ L ∈ family) ∧ family.card = 4 ∧
    cyclic 3 true = (3,1) ∧ cyclic 4 true = (4,2) ∧
    cyclic 2 false = (2,2) ∧ stabilisers = (4,1) ∧
    cyclic 3 false = (1,1) ∧
    (∀ v ∈ klein, ∀ w ∈ klein, v*w = w*v) := by
  exact ⟨classify, by decide⟩
#print axioms certificate
end Arche.Developments.ProductsComplementsCountAndConjugacy.Check08
