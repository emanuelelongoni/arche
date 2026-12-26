import Mathlib

namespace Arche.Lessons.Astra.ZooSymmetricGroupS31.Automorphisms
open Equiv

abbrev S := Perm (Fin 3)
def a : S := swap 0 1 * swap 1 2
def b : S := swap 0 1
abbrev γ := (MulAut.conj : S →* MulAut S)

def Claim : Prop :=
  (∀ φ : MulAut S, ∃ g : S, ∀ x, φ x = g*x*g⁻¹) ∧
  (∃ e : S ≃* MulAut S, ∀ g, e g = γ g) ∧ Nat.card (MulAut S) = 6

lemma size : Nat.card S = 6 := by rw [Nat.card_perm,Nat.card_fin]; decide

lemma determined {φ ψ : MulAut S} (ha : φ a = ψ a) (hb : φ b = ψ b) : φ = ψ := by
  have normal : ∀ x : S, ∃ i : Fin 3, ∃ j : Fin 2, x = a^i.val * b^j.val := by decide
  apply MulEquiv.ext
  intro x
  obtain ⟨i,j,rfl⟩ := normal x
  rw [map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,ha,hb]

lemma trivial_center : Function.Injective γ := by
  have center : ∀ g : S, (∀ x : S, g*x = x*g) → g = 1 := by decide
  rw [injective_iff_map_eq_one]
  intro g hg
  apply center
  intro x
  have e : g*x*g⁻¹ = x := congrArg (fun φ : MulAut S => φ x) hg
  exact mul_inv_eq_iff_eq_mul.mp e

lemma finish (bij : Function.Bijective γ) : Claim := by
  refine ⟨fun φ => ?_,⟨MulEquiv.ofBijective _ bij,fun _ => rfl⟩,
    (Nat.card_congr (Equiv.ofBijective γ bij).symm).trans size⟩
  obtain ⟨g,rfl⟩ := bij.2 φ
  exact ⟨g,fun _ => rfl⟩

lemma count (p : ℕ) [Fact p.Prime] :
    Nat.card {x : S // orderOf x = p} = Nat.card {x : S // x^p = 1 ∧ x ≠ 1} :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ => orderOf_eq_prime_iff)

theorem by_generators : Claim := by
  have oa : orderOf a = 3 := by rw [orderOf_eq_prime_iff]; decide
  have ob : orderOf b = 2 := by rw [orderOf_eq_prime_iff]; decide
  let f (φ : MulAut S) : {x : S // orderOf x = 3} × {x : S // orderOf x = 2} :=
    (⟨φ a,(φ.orderOf_eq a).trans oa⟩,⟨φ b,(φ.orderOf_eq b).trans ob⟩)
  have inj : Function.Injective f := by
    intro φ ψ e
    exact determined (congrArg (fun z => z.1.val) e) (congrArg (fun z => z.2.val) e)
  have bound := Nat.card_le_card_of_injective f inj
  have two : Nat.card {x : S // orderOf x = 3} = 2 := by
    rw [count,Nat.card_eq_fintype_card]; decide
  have three : Nat.card {x : S // orderOf x = 2} = 3 := by
    rw [count,Nat.card_eq_fintype_card]; decide
  rw [Nat.card_prod,two,three] at bound
  exact finish (trivial_center.bijective_of_nat_card_le (bound.trans size.ge))

abbrev T := {x : S // orderOf x = 2}

noncomputable def act : MulAut S →* Perm T where
  toFun φ := φ.toEquiv.subtypeEquiv (fun x => by change orderOf x = 2 ↔ orderOf (φ x) = 2; rw [φ.orderOf_eq])
  map_one' := rfl
  map_mul' _ _ := rfl

lemma faithful : Function.Injective act := by
  rw [injective_iff_map_eq_one]
  intro φ e
  have fix (x : S) (hx : orderOf x = 2) : φ x = x :=
    congrArg Subtype.val (Equiv.congr_fun e ⟨x,hx⟩)
  have hb := fix b (by rw [orderOf_eq_prime_iff]; decide)
  have ht := fix (swap 1 2) (by rw [orderOf_eq_prime_iff]; decide)
  apply determined _ hb
  change φ (b * swap 1 2) = b * swap 1 2
  rw [map_mul,hb,ht]

/-- t k is the transposition fixing k. -/
def t : Fin 3 → S := ![swap 1 2,swap 0 2,swap 0 1]

lemma involutions (x : S) : orderOf x = 2 ↔ ∃ k, x = t k := by
  rw [orderOf_eq_prime_iff]
  revert x
  decide

noncomputable def label : Fin 3 ≃ T := Equiv.ofBijective
  (fun k => ⟨t k,(involutions _).mpr ⟨k,rfl⟩⟩) (by
    constructor
    · have inj : ∀ i j, t i = t j → i = j := by decide
      exact fun i j h => inj i j (congrArg Subtype.val h)
    · rintro ⟨x,hx⟩
      obtain ⟨k,rfl⟩ := (involutions _).mp hx
      exact ⟨k,rfl⟩)

lemma relabel (g : S) : act (γ g) = label.permCongrHom g := by
  have rule : ∀ (σ : S) (i : Fin 3), σ * t i * σ⁻¹ = t (σ i) := by decide
  apply Equiv.ext
  intro x
  obtain ⟨i,rfl⟩ := label.surjective x
  change act (γ g) (label i) = label (g (label.symm (label i)))
  rw [label.symm_apply_apply]
  exact Subtype.ext (rule g i)

theorem by_involutions : Claim ∧ Function.Bijective act ∧
    ∀ g : S, act (γ g) = label.permCongrHom g := by
  have sur : Function.Surjective γ := by
    intro φ
    obtain ⟨g,e⟩ := label.permCongrHom.surjective (act φ)
    exact ⟨g,faithful ((relabel g).trans e)⟩
  refine ⟨finish ⟨trivial_center,sur⟩,⟨faithful,?_⟩,relabel⟩
  intro τ
  obtain ⟨g,e⟩ := label.permCongrHom.surjective τ
  exact ⟨γ g,(relabel g).trans e⟩

end Arche.Lessons.Astra.ZooSymmetricGroupS31.Automorphisms
