import Mathlib
import Arche.Lessons.Actions.RotationOfTuplesWithProductE
namespace Arche.Lessons.Astra.ClaimsGrpActionsCauchy2.Rectangle
open Set
noncomputable section
open Equiv.Perm VectorsProdEqOne
open Arche.Lessons.Actions.RotationOfTuplesWithProductE

/-- Each bit records which end of one coordinate interval a vertex occupies.
Translation flips the selected coordinates. -/
abbrev V := Multiplicative (ZMod 2 × ZMod 2)

def distSq (w h : ℝ) (p q : V) : ℝ :=
  (if p.toAdd.1 = q.toAdd.1 then 0 else w^2) +
  (if p.toAdd.2 = q.toAdd.2 then 0 else h^2)

def Model : Prop := ∀ w h : ℝ, 0 < w → 0 < h → w ≠ h → ∀ σ : Equiv.Perm V,
  (∀ p q, distSq w h (σ p) (σ q) = distSq w h p q) ↔ ∃! v : V, ∀ p, σ p = v * p

private lemma model : Model := by
  intro w h hw hh wh σ
  have sep : w^2 ≠ h^2 := by
    intro e
    rcases lt_or_gt_of_ne wh with l|l <;> nlinarith
  have reflbits : ∀ a b c : V, ((a.toAdd.1 = b.toAdd.1 ↔ c.toAdd.1 = 0) ∧
      (a.toAdd.2 = b.toAdd.2 ↔ c.toAdd.2 = 0)) → a = b * c := by decide
  constructor
  · intro d
    refine ⟨σ 1, fun p => ?_, fun v hv => by simpa using (hv 1).symm⟩
    apply reflbits
    have e := d p 1
    change distSq w h (σ p) (σ 1) =
      (if p.toAdd.1 = 0 then 0 else w^2) + (if p.toAdd.2 = 0 then 0 else h^2) at e
    unfold distSq at e
    split_ifs at e <;> simp_all <;> nlinarith
  · rintro ⟨v,hv,_⟩ p q
    have eq : ∀ a b c : V, ((a*b).toAdd.1 = (a*c).toAdd.1 ↔ b.toAdd.1 = c.toAdd.1) ∧
      ((a*b).toAdd.2 = (a*c).toAdd.2 ↔ b.toAdd.2 = c.toAdd.2) := by decide
    simp only [hv,distSq,(eq v p q).1,(eq v p q).2]

private lemma four : Nat.card V = 4 := by rw [Nat.card_eq_fintype_card]; decide
private lemma invol : ∀ x : V, x^2 = 1 := by decide

theorem counterexamples :
    (Nat.card (Equiv.Perm (Fin 3)) = 6 ∧ ∀ σ : Equiv.Perm (Fin 3), orderOf σ ≠ 6) ∧
    (∀ q : ℚˣ, IsOfFinOrder q ↔ q = 1 ∨ q = -1) ∧
    Model ∧ Nat.card V = 4 ∧ ∀ x : V, orderOf x ≠ 4 := by
  refine ⟨⟨by simp [Nat.card_eq_fintype_card,Fintype.card_perm]; decide,?_⟩,?_,model,four,?_⟩
  · have small : ∀ σ : Equiv.Perm (Fin 3), σ^2 = 1 ∨ σ^3 = 1 := by
      intro σ
      have h := σ.injective
      have range (i : Fin 3) : σ i = 0 ∨ σ i = 1 ∨ σ i = 2 := by omega
      have p := h.ne (by decide : (0:Fin 3) ≠ 1)
      have q := h.ne (by decide : (0:Fin 3) ≠ 2)
      have r := h.ne (by decide : (1:Fin 3) ≠ 2)
      rcases range 0 with a|a|a <;> rcases range 1 with b|b|b <;> rcases range 2 with c|c|c <;>
        first | solve | contradiction | grind | (left; ext i; fin_cases i <;> simp [sq,a,b,c])
              | (right; ext i; fin_cases i <;> simp [pow_succ,a,b,c])
    intro σ he
    rcases small σ with h|h <;> have d := orderOf_dvd_of_pow_eq_one h <;> rw [he] at d <;> contradiction
  · intro q
    rw [isOfFinOrder_iff_pow_eq_one]
    constructor
    · rintro ⟨n,hn,e⟩
      have H : (q.val)^n = 1 := by simpa using congrArg Units.val e
      rcases (pow_eq_one_iff_of_ne_zero hn.ne').mp H with h|⟨h,_⟩
      · exact Or.inl (Units.ext h)
      · exact Or.inr (Units.ext h)
    · rintro (rfl|rfl) <;> exact ⟨2,by decide,by simp⟩
  · intro x e
    have d := orderOf_dvd_of_pow_eq_one (invol x)
    rw [e] at d
    contradiction

theorem bench :
    Model ∧ Nat.card V = 4 ∧ (∀ x : V, x^4 = 1) ∧ Nat.card (X V 4) = 64 ∧
    (∀ t : X V 4, rotate (rotate (rotate (rotate t 1) 1) 1) 1 = t) ∧
    ∃ t : X V 4, (Set.range (rotate t)).ncard = 2 := by
  refine ⟨model, four, by decide, ?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card,VectorsProdEqOne.card]; decide
  · intro t
    rw [rotate_rotate,rotate_rotate,rotate_rotate]
    exact rotate_length t
  let b : V := Multiplicative.ofAdd (1,0)
  let t : X V 4 := ⟨⟨[1,b,1,b],rfl⟩,by change ([1,b,1,b] : List V).prod = 1; decide +revert⟩
  have h : rotate t 1 ≠ t := by
    intro e
    have H := congrArg (fun u : X V 4 => u.val.val.head?) e
    change some b = some 1 at H
    exact (by decide : Multiplicative.ofAdd ((1,0):ZMod 2 × ZMod 2) ≠ 1) (Option.some.inj H)
  have pair : Set.range (rotate t) = {t, rotate t 1} := by
    ext u
    constructor
    · rintro ⟨n,rfl⟩
      rw [← reduce t n]
      generalize hn : n % 4 = k
      have : k < 4 := by omega
      interval_cases k
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl|e)
      · exact ⟨0,rfl⟩
      · exact ⟨1,e.symm⟩
  exact ⟨t,by rw [pair,Set.ncard_pair h.symm]⟩
end
end Arche.Lessons.Astra.ClaimsGrpActionsCauchy2.Rectangle
