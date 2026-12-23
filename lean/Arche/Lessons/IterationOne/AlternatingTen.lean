import Mathlib
import Arche.Lessons.IterationOne.StabilizerSlip
namespace Arche.Lessons.IterationOne.AlternatingTen
open StabilizerSlip MulAction
open scoped Pointwise
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
abbrev P := Fin 4
abbrev A := alternatingGroup P
def c : A := ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by
  simp [Equiv.Perm.sign_swap (show (0:P) ≠ 1 by decide),
    Equiv.Perm.sign_swap (show (1:P) ≠ 2 by decide)]⟩
def invs : Finset A := Finset.univ.filter fun g => g ≠ 1 ∧ g*g = 1
def thirds : Finset A := Finset.univ.filter fun g => g*g ≠ 1
lemma classes : Fintype.card A = 12 ∧ invs.card = 3 ∧ thirds.card = 8 ∧
    ∀ g ∈ thirds, ∃ h : A, g = h*c*h⁻¹ ∨ g = h*c⁻¹*h⁻¹ := by decide
abbrev B := {s : Finset P // s.card = 2}
instance pairs : MulAction A B where
  smul g s := ⟨s.val.map g.val.toEmbedding, by simp [s.property]⟩
  one_smul := by decide
  mul_smul := by decide
lemma conjugate (X : Type*) [MulAction A X] (g h : A) :
    f A X (h*g*h⁻¹) = f A X g := by
  symm
  apply Nat.card_congr
  exact {
    toFun := fun x => ⟨h • x.val, by
      have hx : g • x.val = x.val := x.property
      rw [mem_fixedBy,mul_smul,inv_smul_smul,mul_smul,hx]⟩
    invFun := fun x => ⟨h⁻¹ • x.val, by
      have hx : (h*g*h⁻¹) • x.val = x.val := x.property
      rw [mul_smul,mul_smul] at hx
      exact (eq_inv_smul_iff.mpr hx)⟩
    left_inv := by intro x; ext; simp
    right_inv := by intro x; ext; simp }

lemma total (X : Type*) [MulAction A X] [Finite X] (d m : ℕ)
    (i : ∀ g ∈ invs, f A X g = d) (t : ∀ g ∈ thirds, f A X g = m) :
    N A X * 12 = Nat.card X + 3*d + 8*m := by
  have E (g : A) : f A X g = (if g = 1 then Nat.card X else 0) +
      (if g ∈ invs then d else 0) + (if g ∈ thirds then m else 0) := by
    by_cases h : g = 1
    · subst g
      simp [invs,thirds,f,show fixedBy X (1 : A) = Set.univ by ext; simp]
    by_cases k : g*g = 1
    · rw [i g (by simp [invs,h,k])]
      simp [invs,thirds,h,k]
    rw [t g (by simp [thirds,k])]
    simp [invs,thirds,h,k]
  have s := average A X
  simp_rw [E,Finset.sum_add_distrib] at s
  rw [classes.1] at s
  simpa [ Finset.sum_ite_mem, classes.2.1, classes.2.2.1] using s.symm

/-- x.grp.actions.orbit-counting.02.solution, the unknown action. -/
theorem sizes (X : Type*) [MulAction A X] [Finite X] (ten : Nat.card X = 10)
    (two : N A X = 2) (i : ∀ g : A, orderOf g = 2 → f A X g = 2) :
    f A X c = 1 ∧ ∃ q r : Q A X, q ≠ r ∧ Nat.card (orbit A q.out) = 4 ∧
      Nat.card (orbit A r.out) = 6 := by
  have t (g : A) (hg : g ∈ thirds) : f A X g = f A X c := by
    obtain ⟨h,hg|hg⟩ := classes.2.2.2 g hg
    · rw [hg,conjugate]
    rw [hg,conjugate,f,f,fixedBy_inv]
  have s := total X 2 _ (fun g hg => i g (by
    simp [invs] at hg
    exact orderOf_eq_prime_iff.mpr ⟨by rw [sq,hg.2],hg.1⟩)) t
  rw [ten,two] at s
  refine ⟨by omega,?_⟩
  classical
  let _ := Fintype.ofFinite (Q A X)
  obtain ⟨q,r,ne,e⟩ := Finset.card_eq_two.mp (show (Finset.univ : Finset (Q A X)).card = 2 by
    simpa [N,Nat.card_eq_fintype_card] using two)
  have sum := partition A X
  rw [ten,e,Finset.sum_pair ne] at sum
  have dvd (x : X) : Nat.card (orbit A x) ∣ 12 := by
    refine ⟨Nat.card (stabilizer A x),?_⟩
    rw [← Nat.card_prod,Nat.card_congr (orbitProdStabilizerEquivGroup A x),
      Nat.card_eq_fintype_card, classes.1]
  have possible : ∀ a b : Fin 11, a.val ∣ 12 → b.val ∣ 12 → a.val+b.val = 10 →
      (a.val = 4 ∧ b.val = 6) ∨ (b.val = 4 ∧ a.val = 6) := by decide
  rcases possible ⟨Nat.card (orbit A q.out),by omega⟩ ⟨Nat.card (orbit A r.out),by omega⟩ (dvd q.out) (dvd r.out) sum.symm with h|h
  · exact ⟨q,r,ne,h⟩
  · exact ⟨r,q,ne.symm,h⟩

/-- x.grp.actions.orbit-counting.02.solution, points and unordered pairs. -/
theorem exampleAction : Nat.card (P ⊕ B) = 10 ∧ N A (P ⊕ B) = 2 ∧
    (∀ g : A, orderOf g = 2 → f A (P ⊕ B) g = 2) ∧ N A P = 1 ∧ N A B = 1 := by
  have point : (∀ g ∈ invs, f A P g = 0) ∧ (∀ g ∈ thirds, f A P g = 1) := by
    simp_rw [StabilizerSlip.count]
    decide
  have pair : (∀ g ∈ invs, f A B g = 2) ∧ (∀ g ∈ thirds, f A B g = 0) := by
    simp_rw [StabilizerSlip.count]
    decide
  have add (g : A) : f A (P ⊕ B) g = f A P g + f A B g := by
    unfold f
    rw [← Nat.card_sum]
    apply Nat.card_congr
    exact {
      toFun := fun x => match x with
        | ⟨.inl p,h⟩ => .inl ⟨p,Sum.inl.inj h⟩
        | ⟨.inr b,h⟩ => .inr ⟨b,Sum.inr.inj h⟩
      invFun := fun x => match x with
        | .inl p => ⟨.inl p.val,congrArg Sum.inl p.property⟩
        | .inr b => ⟨.inr b.val,congrArg Sum.inr b.property⟩
      left_inv := by rintro ⟨_|_,_⟩ <;> rfl
      right_inv := by rintro (_|_) <;> rfl }
  have both : (∀ g ∈ invs, f A (P ⊕ B) g = 2) ∧ (∀ g ∈ thirds, f A (P ⊕ B) g = 1) := by
    constructor <;> intro g hg
    · rw [add,point.1 g hg,pair.1 g hg]
    · rw [add,point.2 g hg,pair.2 g hg]
  have p := total P _ _ point.1 point.2
  have b := total B _ _ pair.1 pair.2
  have u := total (P ⊕ B) _ _ both.1 both.2
  have cp : Nat.card P = 4 := by rw [Nat.card_eq_fintype_card]; decide
  have cb : Nat.card B = 6 := by rw [Nat.card_eq_fintype_card]; decide
  have cu : Nat.card (P ⊕ B) = 10 := by rw [Nat.card_sum,cp,cb]
  refine ⟨cu,by omega,fun g h => both.1 g ?_,by omega,by omega⟩
  rw [orderOf_eq_prime_iff,sq] at h
  simp [invs,h.1,h.2]
end Arche.Lessons.IterationOne.AlternatingTen
