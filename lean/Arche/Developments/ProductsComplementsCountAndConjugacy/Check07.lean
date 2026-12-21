import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Cycle.Type

namespace Arche.Developments.ProductsComplementsCountAndConjugacy.Check07
set_option maxHeartbeats 4000000
/- Use the classifications in eg-complements-of-an-in-sn (odd number of
disjoint swaps), eg-complements-of-klein-in-s4 (point stabilisers),
eg-complements-in-d4 and eg-infinite-dihedral-complements (reflection
indices), and false-complements-conjugate.witness (two Klein lines). -/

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


open Equiv Equiv.Perm
def oddInv {n : ℕ} (g : Perm (Fin n)) := sign g = -1 ∧ g^2 = 1

lemma small {n : ℕ} (hn : n ≤ 5) (g : Perm (Fin n)) (hg : oddInv g) :
    g.cycleType = {2} := by
  have e := cycleType_of_pow_prime_eq_one hg.2
  have b := sum_cycleType_le g
  rw [e,Fintype.card_fin,Multiset.sum_replicate,smul_eq_mul] at b
  have k : g.cycleType.card = 0 ∨ g.cycleType.card = 1 ∨ g.cycleType.card = 2 := by omega
  have a := hg.1
  rw [sign_of_cycleType',e,Multiset.map_replicate,Multiset.prod_replicate] at a
  rcases k with k|k|k
  · rw [k] at a
    exact absurd a (by decide)
  · rw [e,k]; decide
  · rw [k] at a
    exact absurd a (by decide)

def oneType (n : ℕ) := ∀ g h : Perm (Fin n), oddInv g → oddInv h → IsConj g h
lemma uniqueType {n : ℕ} (hn : n ≤ 5) : oneType n :=
  fun g h hg hh => isConj_of_cycleType_eq ((small hn g hg).trans (small hn h hh).symm)

def triple : Perm (Fin 6) := swap 0 1 * swap 2 3 * swap 4 5
lemma twoTypes : ¬ oneType 6 := by
  intro u
  have ht : sign triple = -1 := by simp [triple,sign_swap',show (0:Fin 6) ≠ 1 by decide,
    show (2:Fin 6) ≠ 3 by decide,show (4:Fin 6) ≠ 5 by decide]
  have e := isConj_iff_cycleType_eq.mp (u (swap 0 1) triple
    ⟨sign_swap (by decide),by decide⟩ ⟨ht,by decide⟩)
  have a := sum_cycleType (swap (0:Fin 6) 1)
  rw [e,sum_cycleType] at a
  exact absurd a (by decide)

def affine (m : ℤ) (flip : Bool) (x : ℤ) := (if flip then -x else x) + m

theorem certificate :
    oneType 3 ∧
    (¬ ∀ i j : ZMod 2, ∃ g : ZMod 2 × ZMod 2, g + (i,1) - g = (j,1)) ∧
    (¬ ∀ i j : ZMod 4, ∃ m : ZMod 4, j = i+2*m ∨ j = 2*m-i) ∧
    (∀ L, isComp L ↔ ∃ v ∈ klein, move v (words A B) = L) ∧
    oneType 5 ∧ ¬ oneType 6 ∧
    ¬ ∃ m : ℤ, ∃ flip : Bool, ∀ x : ℤ,
      affine m flip (affine 0 true x) = affine 1 true (affine m flip x) := by
  refine ⟨uniqueType (by decide),?_,?_,fun L => (classify L).trans Finset.mem_image,uniqueType (by decide),twoTypes,?_⟩
  · intro h
    obtain ⟨g,e⟩ := h 0 1
    rw [add_sub_cancel_left] at e
    exact (by decide : ((0,1) : ZMod 2 × ZMod 2) ≠ (1,1)) e
  · intro h
    exact (by decide : ¬ ∃ m : ZMod 4, 1 = 0+2*m ∨ 1 = 2*m-0) (h 0 1)
  · rintro ⟨m,f,h⟩
    specialize h 0
    cases f <;> simp [affine] at h <;> omega
#print axioms certificate
end Arche.Developments.ProductsComplementsCountAndConjugacy.Check07
