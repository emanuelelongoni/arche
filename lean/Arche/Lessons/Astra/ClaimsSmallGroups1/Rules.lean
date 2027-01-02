import Mathlib

namespace Arche.Lessons.Astra.ClaimsSmallGroups1.Rules

abbrev V (n : ℕ) := Fin n → ZMod 2
abbrev Pair (r : ℕ) := {p : Fin r × Fin r // p.1 < p.2}
abbrev Idx (r : ℕ) := Fin r ⊕ Pair r
abbrev Rule (r s : ℕ) := (Idx r → ZMod 2) →ₗ[ZMod 2] V s
abbrev Full (r s : ℕ) := {f : Rule r s // Function.Surjective f}

variable {r s : ℕ}

def input (v w : V r) : Idx r → ZMod 2
  | .inl i => v i * w i
  | .inr p => v p.val.2 * w p.val.1

lemma left (v w x : V r) : input (v+w) x = input v x + input w x := by
  funext i
  cases i <;> simp [input, add_mul]

lemma right (v w x : V r) : input v (w+x) = input v w + input v x := by
  funext i
  cases i <;> simp [input, mul_add]

@[simp] lemma zero_left (v : V r) : input 0 v = 0 := by
  funext i
  cases i <;> simp [input]

@[simp] lemma zero_right (v : V r) : input v 0 = 0 := by
  funext i
  cases i <;> simp [input]

lemma twice {α : Type} (v : α → ZMod 2) : v + v = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.zero_apply, ← two_mul]
  rw [show (2 : ZMod 2) = 0 by decide, zero_mul]

@[ext] structure G (f : Rule r s) where
  fst : V r
  snd : V s

instance (f : Rule r s) : Mul (G f) := ⟨fun x y =>
  ⟨x.fst+y.fst, x.snd+y.snd+f (input x.fst y.fst)⟩⟩
instance (f : Rule r s) : One (G f) := ⟨⟨0,0⟩⟩
instance (f : Rule r s) : Inv (G f) := ⟨fun x => ⟨x.fst, x.snd + f (input x.fst x.fst)⟩⟩

@[simp] lemma fst_mul {f : Rule r s} (x y : G f) : (x*y).fst = x.fst + y.fst := rfl
@[simp] lemma snd_mul {f : Rule r s} (x y : G f) :
    (x*y).snd = x.snd+y.snd+f (input x.fst y.fst) := rfl
@[simp] lemma fst_one {f : Rule r s} : (1 : G f).fst = 0 := rfl
@[simp] lemma snd_one {f : Rule r s} : (1 : G f).snd = 0 := rfl

instance (f : Rule r s) : Group (G f) where
  mul_assoc x y z := by
    apply G.ext
    · exact add_assoc ..
    · simp only [fst_mul, snd_mul]
      rw [left, right, map_add, map_add]
      abel
  one_mul x := by apply G.ext <;> simp
  mul_one x := by apply G.ext <;> simp
  inv_mul_cancel x := by
    apply G.ext
    · exact twice _
    · change x.snd + f (input x.fst x.fst) + x.snd + f (input x.fst x.fst) = 0
      rw [add_right_comm x.snd _ x.snd, twice, zero_add, twice]

theorem card (f : Rule r s) : Nat.card (G f) = 2^(r+s) := by
  let e : G f ≃ V r × V s := ⟨fun x => (x.fst,x.snd), fun y => ⟨y.1,y.2⟩,
    fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  simp [V, ZMod.card, pow_add]

noncomputable def ofVectors (q : Fin r → V s) (c : Pair r → V s) : Rule r s where
  toFun x := (∑ i, x (.inl i) • q i) + ∑ p, x (.inr p) • c p
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]; abel
  map_smul' t x := by simp [smul_add, Finset.smul_sum, mul_smul]

theorem certificate (q : Fin r → V s) (c : Pair r → V s) :
    Nat.card (G (ofVectors q c)) = 2^(r+s) ∧
    ∀ x y : G (ofVectors q c), (x*y).fst = x.fst+y.fst ∧
      (x*y).snd = x.snd + y.snd +
        ((∑ i, (x.fst i * y.fst i) • q i) +
        ∑ p : Pair r, (x.fst p.val.2 * y.fst p.val.1) • c p) :=
  ⟨card _, fun _ _ => ⟨rfl, rfl⟩⟩

end Arche.Lessons.Astra.ClaimsSmallGroups1.Rules
