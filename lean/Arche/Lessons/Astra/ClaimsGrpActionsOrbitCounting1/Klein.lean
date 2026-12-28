import Mathlib
namespace Arche.Lessons.Astra.ClaimsGrpActionsOrbitCounting1.Klein
open MulAction Finset

abbrev K := Multiplicative (ZMod 2 × ZMod 2)
abbrev Points (n : ℕ) := Fin n × ZMod 2

/-- Each pair is a coset space for the kernel of one of three characters. -/
def shift (i : Fin 3) (g : K) : ZMod 2 :=
  ![g.toAdd.2,g.toAdd.1,g.toAdd.1+g.toAdd.2] i

@[instance_reducible] def action {n : ℕ} (p : Fin n → Fin 3) : MulAction K (Points n) where
  smul g x := (x.1,shift (p x.1) g + x.2)
  one_smul x := by
    have z : ∀ i, shift i 1 = 0 := by decide
    change (x.1,shift (p x.1) 1 + x.2) = x
    simp [z]
  mul_smul g h x := by
    have s : ∀ i a b, shift i (a*b) = shift i a + shift i b := by decide
    change (x.1,shift (p x.1) (g*h) + x.2) = (x.1,shift (p x.1) g + (shift (p x.1) h + x.2))
    simp [s,add_assoc]

noncomputable def enum : Fin 4 ≃ K := Equiv.ofBijective
  ![1,Multiplicative.ofAdd (1,0),Multiplicative.ofAdd (0,1),Multiplicative.ofAdd (1,1)]
  (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨by intro i j; fin_cases i <;> fin_cases j <;> decide,by decide⟩)

def count {G X : Type} [Group G] [Fintype X] [DecidableEq X] [MulAction G X] (g : G) :=
  (univ.filter fun x : X => g • x = x).card

def Possible (m : ℕ) : Prop :=
  ∃ (G X : Type) (_ : Group G) (_ : Fintype X) (_ : DecidableEq X) (_ : MulAction G X)
    (e : Fin 4 ≃ G), Fintype.card X = 10 ∧
      ∀ i, count (X := X) (e i) = ![10,2,4,m] i

lemma necessary (m : ℕ) (p : Possible m) : 4 ∣ 16 + m := by
  classical
  obtain ⟨G,X,grp,fx,dec,act,e,_,h⟩ := p
  let : Fintype G := Fintype.ofEquiv _ e
  have card : Fintype.card G = 4 := by rw [← Fintype.card_congr e,Fintype.card_fin]
  have eq (g : G) : Fintype.card (fixedBy X g) = count (X := X) g := by
    change Fintype.card {x : X // g • x = x} = _
    rw [Fintype.card_subtype]
    rfl
  have total := sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  rw [← Equiv.sum_comp e,card] at total
  simp_rw [eq,h] at total
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one] at total
  simp at total
  exact ⟨_,by rw [mul_comm]; exact (by omega : 16+m = Fintype.card (Quotient (orbitRel G X))*4)⟩

theorem missingNumber (m : ℕ) (option : m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 6) :
    Possible m ↔ m = 4 := by
  constructor
  · intro p
    have := necessary m p
    omega
  rintro rfl
  let a := action ![0,1,1,2,2]
  refine ⟨K,Points 5,inferInstance,inferInstance,inferInstance,a,enum,by decide,?_⟩
  decide +kernel

theorem eachHasOne :
    ∃ (G X : Type) (_ : Group G) (_ : Fintype G) (_ : Fintype X) (_ : MulAction G X),
      Fintype.card G = 4 ∧ Fintype.card X = 6 ∧ (∀ g : G, g ^ 2 = 1) ∧
      (∀ g : G, ∃ x : X, g • x = x) ∧ ¬ ∃ x : X, ∀ g : G, g • x = x := by
  let a := action ![0,1,2]
  refine ⟨K,Points 3,inferInstance,inferInstance,inferInstance,a,?_⟩
  decide +kernel

end Arche.Lessons.Astra.ClaimsGrpActionsOrbitCounting1.Klein
