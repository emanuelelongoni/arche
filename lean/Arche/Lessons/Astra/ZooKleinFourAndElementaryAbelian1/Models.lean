import Mathlib.Tactic
import Mathlib.GroupTheory.SpecificGroups.KleinFour

namespace Arche.Lessons.Astra.ZooKleinFourAndElementaryAbelian1.Models
open Equiv
abbrev V := Multiplicative (ZMod 2 × ZMod 2)
abbrev C := Multiplicative (ZMod 2)
abbrev P := Perm (Fin 4)
def h : P := swap 0 1 * swap 2 3
def v : P := swap 0 2 * swap 1 3
def t : P := swap 0 3 * swap 1 2

def label {α : Type} [One α] (a b c : α) (x : V) : α :=
  if x.toAdd.1 = 0 then (if x.toAdd.2 = 0 then 1 else b)
  else (if x.toAdd.2 = 0 then a else c)

def Realizes {G : Type} [Group G] (f : V → G) : Prop :=
  IsKleinFour G ∧ ∃ e : V ≃* G, ∀ x, e x = f x

lemma criterion {G : Type} [Group G] [Fintype G] (f : V → G)
    (card : Fintype.card G = 4) (one : f 1 = 1)
    (inj : ∀ x y, f x = f y → x = y) (sq : ∀ x, f x * f x = 1) : Realizes f := by
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨fun {x y} => inj x y, by simp [card]⟩
  let : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have k : IsKleinFour G := by
    refine ⟨by rwa [Nat.card_eq_fintype_card], ?_⟩
    apply (Monoid.exponent_eq_prime_iff Nat.prime_two).mpr
    intro g hg
    obtain ⟨x,rfl⟩ := bij.2 g
    exact orderOf_eq_prime (by rw [pow_two, sq]) hg
  exact ⟨k, IsKleinFour.mulEquiv (Equiv.ofBijective f bij) one, fun _ => rfl⟩

def K : Subgroup P where
  carrier := {p | p = 1 ∨ p = h ∨ p = v ∨ p = t}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro p q (rfl|rfl|rfl|rfl) (rfl|rfl|rfl|rfl) <;>
      simp only [Set.mem_ofPred_eq] <;> decide
  inv_mem' := by
    rintro p (rfl|rfl|rfl|rfl) <;> simp only [Set.mem_ofPred_eq] <;> decide

def double (x : V) : K :=
  ⟨label h v t x, by simp only [K,Subgroup.mem_mk,label];split_ifs <;> simp⟩

lemma doubles : Realizes double := by
  classical
  let : Fintype K := Fintype.ofFinite _
  have inj : ∀ x y, label h v t x = label h v t y → x = y := by decide
  have bij : Function.Bijective double := by
    refine ⟨fun {x y} e => inj x y (congrArg Subtype.val e), ?_⟩
    rintro ⟨p,hp⟩
    change p = 1 ∨ p = h ∨ p = v ∨ p = t at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact ⟨1, rfl⟩
    · exact ⟨Multiplicative.ofAdd (1,0),rfl⟩
    · exact ⟨Multiplicative.ofAdd (0,1),rfl⟩
    · exact ⟨Multiplicative.ofAdd (1,1),rfl⟩
  refine criterion _ (by rw [← Fintype.card_congr (Equiv.ofBijective double bij)];simp) rfl
    (fun _ _ e => bij.1 e) ?_
  have sq : ∀ x, label h v t x * label h v t x = 1 := by decide
  exact fun x => Subtype.ext (sq x)

def eight : V → (ZMod 8)ˣ := label ⟨3,3,by decide,by decide⟩
  ⟨5,5,by decide,by decide⟩ ⟨7,7,by decide,by decide⟩
def twelve : V → (ZMod 12)ˣ := label ⟨5,5,by decide,by decide⟩
  ⟨7,7,by decide,by decide⟩ ⟨11,11,by decide,by decide⟩

lemma u8 : Realizes eight :=
  criterion _ (by rw [ZMod.card_units_eq_totient];decide) rfl (by decide) (by decide)
lemma u12 : Realizes twelve :=
  criterion _ (by rw [ZMod.card_units_eq_totient];decide) rfl (by decide) (by decide)

/-- Corners in order top right, bottom right, top left, bottom left.
A and B are the squared lengths of the horizontal and vertical sides. -/
noncomputable def distSq (A B : ℝ) (i j : Fin 4) : ℝ :=
  (if i.val / 2 = j.val / 2 then 0 else A) +
  (if i.val % 2 = j.val % 2 then 0 else B)

def rectangle (A B : ℝ) : Subgroup P where
  carrier := {p | ∀ i j, distSq A B (p i) (p j) = distSq A B i j}
  one_mem' := by intro i j; rfl
  mul_mem' := by
    intro p q hp hq i j
    exact (hp (q i) (q j)).trans (hq i j)
  inv_mem' := by
    intro p hp i j
    simpa using (hp (p⁻¹ i) (p⁻¹ j)).symm

lemma rect_eq (A B : ℝ) (a : 0 < A) (b : 0 < B) (ne : A ≠ B) :
    rectangle A B = K := by
  have unique : Function.Injective (distSq A B 0) := by
    intro x y eq
    fin_cases x <;> fin_cases y <;> try rfl
    all_goals norm_num [distSq] at eq; grind
  have keeps : ∀ p ∈ K, p ∈ rectangle A B := by
    rintro p (rfl|rfl|rfl|rfl) i j
    all_goals fin_cases i <;> fin_cases j <;> rfl
  apply le_antisymm _ keeps
  intro p hp
  obtain ⟨q,hq,he⟩ : ∃ q ∈ K, p 0 = q 0 := by
    generalize p 0 = i
    fin_cases i
    · exact ⟨1,K.one_mem,rfl⟩
    · exact ⟨h,Or.inr (Or.inl rfl),rfl⟩
    · exact ⟨v,Or.inr (Or.inr (Or.inl rfl)),rfl⟩
    · exact ⟨t,Or.inr (Or.inr (Or.inr rfl)),rfl⟩
  have hq' : ∀ i j, distSq A B (q i) (q j) = distSq A B i j := keeps q hq
  have eq : p = q := by
    apply Equiv.ext
    intro i
    have e : distSq A B (p 0) (p i) = distSq A B 0 i := hp 0 i
    rw [he, ← q.apply_symm_apply (p i), hq'] at e
    exact (q.symm_apply_eq.mp (unique e))
  exact eq.symm ▸ hq

theorem certificate :
    Nonempty (V ≃* C × C) ∧ Nonempty (V ≃* Multiplicative (Fin 2 → ZMod 2)) ∧
    Realizes double ∧ Realizes eight ∧ Realizes twelve ∧
    ∀ A B : ℝ, 0 < A → 0 < B → A ≠ B →
      rectangle A B = K ∧ Nonempty (V ≃* rectangle A B) := by
  refine ⟨⟨MulEquiv.prodMultiplicative _ _⟩, ?_, doubles, u8, u12, ?_⟩
  · refine ⟨{ toFun := fun x => Multiplicative.ofAdd ![x.toAdd.1,x.toAdd.2]
              invFun := fun y => Multiplicative.ofAdd (y.toAdd 0, y.toAdd 1)
              left_inv := fun _ => rfl
              right_inv := ?_
              map_mul' := ?_ }⟩
    · intro y
      apply Multiplicative.toAdd.injective
      funext i
      fin_cases i <;> rfl
    · intro x y
      apply Multiplicative.toAdd.injective
      funext i
      fin_cases i <;> rfl
  · intro A B a b ne
    rw [rect_eq A B a b ne]
    exact ⟨rfl, ⟨doubles.2.choose⟩⟩

end Arche.Lessons.Astra.ZooKleinFourAndElementaryAbelian1.Models
