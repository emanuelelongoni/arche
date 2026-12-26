import Mathlib.Data.ZMod.Basic

/-! The two notions compared in the drill are expressed directly on the displayed tables.
A group isomorphism is a bijection preserving products. An extension equivalence also
fixes the first coordinate on the kernel and preserves the projection everywhere. -/

namespace Arche.Lessons.Astra.ClaimsDevGrpExtensionsGroupFromCocycleOneEquationIsEnough2.Cube

abbrev R := ZMod 3
abbrev Pair := R × R

def mul (k : R) (u v : Pair) : Pair :=
  (u.1 + v.1 + if 3 ≤ u.2.val + v.2.val then k else 0, u.2 + v.2)

def iso (i j : R) (f : Pair → Pair) : Prop :=
  Function.Bijective f ∧ ∀ u v, f (mul i u v) = mul j (f u) (f v)

def overEnds (f : Pair → Pair) : Prop :=
  (∀ a, f (a,0) = (a,0)) ∧ ∀ u, (f u).2 = u.2

def double (p : Pair) : Pair := (2*p.1, p.2)
def cube (k : R) (u : Pair) := mul k (mul k u u) u

theorem cubeRule : ∀ k : R, ∀ u : Pair, cube k u = (k*u.2,0) := by decide +kernel

theorem mapCube {i j : R} {f : Pair → Pair} (h : iso i j f) (p : Pair) :
    f (i*p.2,0) = (j*(f p).2,0) := by
  rw [← cubeRule, ← cubeRule, cube, cube, h.2, h.2]

def power (k : R) (u : Pair) : ℕ → Pair
  | 0 => (0,0)
  | i+1 => mul k (power k u i) u

def cyclic (k : R) : Prop := ∃ u : Pair, ∀ v : Pair, ∃ i : ℕ, power k u i = v

private theorem generated (k : R) (hk : k ≠ 0) : cyclic k := by
  have h : ∀ l : R, l ≠ 0 → ∀ v : Pair, ∃ i : Fin 9, power l (0,1) i.val = v := by
    decide +kernel
  refine ⟨(0,1), fun v => ?_⟩
  obtain ⟨i,hi⟩ := h k hk v
  exact ⟨i.val,hi⟩

private theorem notGenerated : ¬ cyclic 0 := by
  rintro ⟨u,h⟩
  have powers (i : ℕ) : power 0 u i = (0,0) ∨ power 0 u i = u ∨ power 0 u i = mul 0 u u := by
    induction i with
    | zero => exact Or.inl rfl
    | succ i ih =>
      rw [power]
      rcases ih with a | a | a <;> rw [a]
      · exact .inr (.inl ((by decide : ∀ p : Pair, mul 0 (0,0) p = p) u))
      · exact .inr (.inr rfl)
      · exact .inl (by change cube 0 u = _; rw [cubeRule,zero_mul])
  obtain ⟨v,hv⟩ := (by decide : ∀ p : Pair, ∃ q : Pair, ¬ (q = (0,0) ∨ q = p ∨ q = mul 0 p p)) u
  obtain ⟨i,rfl⟩ := h v
  exact hv (powers i)

theorem certificate :
    (∃ f, iso 1 2 f) ∧ (¬ ∃ f, iso 1 2 f ∧ overEnds f) ∧
    (¬ ∃ f, iso 0 1 f) ∧ iso 1 2 double ∧ ¬ overEnds double ∧
    cyclic 1 ∧ cyclic 2 ∧ ¬ cyclic 0 ∧ Nat.card Pair = 9 ∧
    ∀ k : R, ∀ p : Pair, cube k p = (k*p.2,0) := by
  have hd : iso 1 2 double :=
    ⟨Function.Involutive.bijective (show ∀ p, double (double p) = p by decide), by decide⟩
  refine ⟨⟨double,hd⟩, ?_, ?_, hd, ?_, generated 1 (by decide), generated 2 (by decide),
    notGenerated, by rw [Nat.card_prod, Nat.card_zmod], cubeRule⟩
  · rintro ⟨f,hf,hk,hq⟩
    have e := mapCube hf (0,1)
    rw [hk,hq] at e
    exact (by decide : ((1 : R)*1,(0 : R)) ≠ (2*1,0)) e
  · rintro ⟨f,hf⟩
    obtain ⟨u,hu⟩ := hf.1.2 (0,0)
    obtain ⟨v,hv⟩ := hf.1.2 (0,1)
    have a := mapCube hf u
    have b := mapCube hf v
    rw [hu,zero_mul] at a
    rw [hv,zero_mul] at b
    exact (by decide : ((1 : R)*0,(0 : R)) ≠ (1*1,0)) (a.symm.trans b)
  · intro h
    exact (by decide : double (1,0) ≠ (1,0)) (h.1 1)

end Arche.Lessons.Astra.ClaimsDevGrpExtensionsGroupFromCocycleOneEquationIsEnough2.Cube
