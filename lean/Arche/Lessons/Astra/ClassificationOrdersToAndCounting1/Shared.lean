import Mathlib
namespace Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Shared
noncomputable section
universe u v
abbrev C (m : ℕ) := Multiplicative (ZMod m)
structure Model (n : ℕ) where
  carrier : Type
  law : Group carrier
  fin : Finite carrier
  size : Nat.card carrier = n
attribute [instance] Model.law Model.fin
variable {n m : ℕ}
def iso (n : ℕ) : Setoid (Model n) where
  r A B := Nonempty (A.carrier ≃* B.carrier)
  iseqv := ⟨fun _ => ⟨MulEquiv.refl _⟩,fun ⟨e⟩ => ⟨e.symm⟩,
    fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩
abbrev Classes (n : ℕ) := Quotient (iso n)
def gnu (n : ℕ) := Nat.card (Classes n)

def tables (A : Model n) : Set (Fin n → Fin n → Fin n) :=
  {t | ∃ e : A.carrier ≃ Fin n, ∀ x y, t (e x) (e y) = e (x*y)}

lemma mono {A B : Model n} (e : A.carrier ≃* B.carrier) : tables A ⊆ tables B := by
  rintro t ⟨u,hu⟩
  exact ⟨e.symm.toEquiv.trans u, fun x y => by simp [hu]⟩

def code : Classes n → Set (Fin n → Fin n → Fin n) :=
  Quotient.lift tables fun _ _ ⟨e⟩ => Set.Subset.antisymm (mono e) (mono e.symm)

theorem faithful : Function.Injective (code (n := n)) := by
  intro a b
  induction a,b using Quotient.inductionOn₂ with
  | _ A B =>
    intro h
    change tables A = tables B at h
    let u := Finite.equivFinOfCardEq A.size
    let t := fun i j => u (u.symm i * u.symm j)
    have mem : t ∈ tables B := h ▸ (show t ∈ tables A from ⟨u,fun x y => by simp [t]⟩)
    obtain ⟨v,hv⟩ := mem
    apply Quotient.sound
    refine ⟨{ u.trans v.symm with map_mul' := ?_ }⟩
    intro x y
    apply v.injective
    simp [← hv,t]

instance : Finite (Classes n) := Finite.of_injective _ faithful

def times (hm : 1 ≤ m) (A : Model n) : Model (n*m) := by
  have : NeZero m := ⟨by omega⟩
  exact ⟨A.carrier × C m, inferInstance, inferInstance, by
    rw [Nat.card_prod,A.size,show Nat.card (C m) = m by
      rw [Nat.card_congr (Multiplicative.toAdd : C m ≃ ZMod m), Nat.card_eq_fintype_card, ZMod.card]]⟩

def multiply (hm : 1 ≤ m) : Classes n → Classes (n*m) :=
  Quotient.map (times hm) fun _ _ ⟨e⟩ => ⟨MulEquiv.prodCongr e (MulEquiv.refl _)⟩

def Cancel := ∀ (G : Type u) (H : Type v) [Group G] [Group H] [Finite G] [Finite H]
  (m : ℕ), 1 ≤ m → (G × C m ≃* H × C m) → Nonempty (G ≃* H)

def Counts : Prop :=
  (∀ n m : ℕ, 1 ≤ n → ∀ hm : 1 ≤ m, Function.Injective (multiply (n := n) hm) ∧ gnu n ≤ gnu (n*m)) ∧
  (∀ n : ℕ, 1 ≤ n → gnu n ≤ gnu (2*n))

def Statement := Cancel.{u,v} ∧ Counts

theorem counts (h : Cancel.{0,0}) : Counts := by
  have step (n m : ℕ) (_ : 1 ≤ n) (hm : 1 ≤ m) :
      Function.Injective (multiply (n := n) hm) ∧ gnu n ≤ gnu (n*m) := by
    suffices inj : Function.Injective (multiply (n := n) hm) from
      ⟨inj,Nat.card_le_card_of_injective _ inj⟩
    intro a b
    induction a,b using Quotient.inductionOn₂ with
    | _ A B =>
      intro eq
      obtain ⟨e⟩ := Quotient.exact (show Quotient.mk (iso _) (times hm A) =
        Quotient.mk (iso _) (times hm B) from eq)
      exact Quotient.sound (h A.carrier B.carrier m hm e)
  exact ⟨step,fun n hn => by rw [Nat.mul_comm]; exact (step n 2 hn (by decide)).2⟩
end
end Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Shared
