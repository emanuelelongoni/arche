import Mathlib

open Finset
namespace Arche.Lessons.Modular.LucasColumns

variable {p : ℕ} [hp : Fact p.Prime]

private lemma uniqueDigits {a b r s : ℕ} (hr : r < p) (hs : s < p)
    (h : p*a+r = p*b+s) : a = b ∧ r = s := by
  have e := congrArg (· % p) h
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs] at e
  subst s
  exact ⟨Nat.eq_of_mul_eq_mul_left hp.out.pos (Nat.add_right_cancel h), rfl⟩

open scoped Pointwise
open MulAction

private abbrev Board (p a r : ℕ) := (Fin a × ZMod p) ⊕ Fin r
private abbrev Picks (α : Type) (n : ℕ) := {u : Finset α // u.card = n}
private abbrev G (p : ℕ) := Multiplicative (ZMod p)

variable {a r : ℕ}

private def turn (t : G p) : Board p a r → Board p a r
  | .inl (i,c) => .inl (i,t.toAdd+c)
  | .inr j => .inr j

local instance boardAct : MulAction (G p) (Board p a r) where
  smul := turn
  one_smul := by rintro (⟨i,c⟩|j) <;> first | rfl | exact congrArg (fun z => Sum.inl (i,z)) (zero_add c)
  mul_smul := by intros x y; rintro (⟨i,c⟩|j) <;> first | rfl | exact congrArg (fun z => Sum.inl (i,z)) (add_assoc x.toAdd y.toAdd c)

local instance pickAct {n : ℕ} : MulAction (G p) (Picks (Board p a r) n) where
  smul t u := ⟨t • u.val, (card_smul_finset _ _).trans u.property⟩
  one_smul u := Subtype.ext (one_smul (G p) u.val)
  mul_smul t v u := Subtype.ext (mul_smul t v u.val)

private def pack (c : Finset (Fin a)) (d : Finset (Fin r)) : Finset (Board p a r) :=
  (c ×ˢ (univ : Finset (ZMod p))).disjSum d

private lemma size (c : Finset (Fin a)) (d : Finset (Fin r)) :
    (pack (p := p) c d).card = p*c.card+d.card := by
  simp [pack, ZMod.card, mul_comm]

private lemma stable (c : Finset (Fin a)) (d : Finset (Fin r)) (t : G p) :
    t • pack c d = pack (p := p) c d := by
  apply eq_of_subset_of_card_le _ (card_smul_finset _ _).ge
  rw [smul_finset_def]
  apply image_subset_iff.mpr
  rintro (⟨i,x⟩|j) h
  · change Sum.inl (i,t.toAdd+x) ∈ _
    simpa [pack] using h
  · exact h

/-- nt.modular.lucas.proof-rotating-columns, part (a). -/
theorem oneDigit (a b : ℕ) {r s : ℕ} (hr : r < p) (hs : s < p) :
    (p*a+r).choose (p*b+s) ≡ a.choose b * r.choose s [MOD p] := by
  classical
  let U := Picks (Board p a r) (p*b+s)
  have group : IsPGroup p (G p) := IsPGroup.of_card (n := 1) (by
    simp [G, Nat.card_eq_fintype_card, ZMod.card])
  have count : Nat.card U = (p*a+r).choose (p*b+s) := by
    simp [U, Picks, Board, Nat.card_eq_fintype_card, Fintype.card_finset_len,
      ZMod.card, mul_comm]
  rw [← count]
  apply (group.card_modEq_card_fixedPoints U).trans
  let f : Picks (Fin a) b × Picks (Fin r) s → fixedPoints (G p) U :=
    fun z => ⟨⟨pack z.1.val z.2.val, by rw [size, z.1.property, z.2.property]⟩,
      fun t => Subtype.ext (stable _ _ t)⟩
  have bij : Function.Bijective f := by
    constructor
    · intro x y he
      have e : pack (p := p) x.1.val x.2.val = pack y.1.val y.2.val :=
        congrArg (fun z : fixedPoints (G p) U => z.val.val) he
      apply Prod.ext <;> apply Subtype.ext
      · ext i
        simpa [pack] using (show Sum.inl (i,(0 : ZMod p)) ∈ pack x.1.val x.2.val ↔
          Sum.inl (i,(0 : ZMod p)) ∈ pack y.1.val y.2.val from by rw [e])
      · exact by simpa [pack] using congrArg Finset.toRight e
    · intro z
      let u := z.val.val
      let c := univ.filter fun i : Fin a => Sum.inl (i,0) ∈ u
      have move (i : Fin a) (x y : ZMod p) (h : Sum.inl (i,x) ∈ u) :
          Sum.inl (i,y) ∈ u := by
        let t := Multiplicative.ofAdd (y-x)
        have eq : t • u = u := congrArg Subtype.val (z.property t)
        have h' := smul_mem_smul_finset (a := t) h
        rw [eq] at h'
        change Sum.inl (i,y-x+x) ∈ u at h'
        simpa using h'
      have e : pack c u.toRight = (u : Finset (Board p a r)) := by
        ext w
        rcases w with ⟨i,x⟩|j
        · simpa [pack,c] using (Iff.intro (move i 0 x) (move i x 0))
        · simp [pack]
      have h := size (p := p) c u.toRight
      rw [e, show u.card = p*b+s from z.val.property] at h
      obtain ⟨hc,hd⟩ := uniqueDigits (lt_of_le_of_lt
        (show u.toRight.card ≤ r by simpa using card_le_univ u.toRight) hr) hs h.symm
      exact ⟨(⟨c,hc⟩,⟨u.toRight,hd⟩), Subtype.ext (Subtype.ext e)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_prod]
  simp [Picks, Nat.card_eq_fintype_card, Fintype.card_finset_len, Nat.ModEq.refl]

def value {k : ℕ} (d : Fin k → Fin p) := ∑ i, (d i).val * p^i.val

omit hp in
lemma splitValue {k : ℕ} (d : Fin (k+1) → Fin p) :
    value d = p * value (fun i : Fin k => d i.succ) + (d 0).val := by
  simp only [value, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
    pow_succ, mul_sum]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intros
  ring

/-- nt.modular.lucas.proof-rotating-columns, part (b), allowing leading zeros. -/
theorem digits {k : ℕ} (m n : Fin k → Fin p) :
    (value m).choose (value n) ≡ ∏ i, (m i).val.choose (n i).val [MOD p] := by
  induction k with
  | zero => simp [value]; rfl
  | succ k ih =>
    rw [splitValue m, splitValue n, Fin.prod_univ_succ, mul_comm ((m 0).val.choose _)]
    exact (oneDigit _ _ (m 0).isLt (n 0).isLt).trans
      ((ih (fun i => m i.succ) (fun i => n i.succ)).mul (Nat.ModEq.refl _))

lemma small {a b : ℕ} (ha : a < p) : ¬p ∣ a.choose b ↔ b ≤ a := by
  constructor
  · intro h
    by_contra! h'
    exact h (by rw [Nat.choose_eq_zero_of_lt h']; exact dvd_zero _)
  · intro h hd
    apply ha.not_ge
    apply hp.out.dvd_factorial.mp
    rw [← Nat.choose_mul_factorial_mul_factorial h]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _

/-- nt.modular.lucas.proof-rotating-columns, part (c), by testing each factor. -/
theorem criterion {k : ℕ} (m n : Fin k → Fin p) :
    ¬p ∣ (value m).choose (value n) ↔ ∀ i, n i ≤ m i := by
  rw [(digits m n).dvd_iff (dvd_refl p), ← ZMod.natCast_eq_zero_iff, Nat.cast_prod,
    ← ne_eq, prod_ne_zero_iff]
  simp only [mem_univ, true_implies, ne_eq, ZMod.natCast_eq_zero_iff]
  exact forall_congr' fun i => small (m i).isLt

/-- nt.modular.lucas.proof-rotating-columns, all three conclusions for any prime and any digit length. -/
theorem lucas (p : ℕ) [Fact p.Prime] :
    (∀ a b r s : ℕ, r < p → s < p →
      (p*a+r).choose (p*b+s) ≡ a.choose b * r.choose s [MOD p]) ∧
    (∀ k : ℕ, ∀ m n : Fin k → Fin p,
      (value m).choose (value n) ≡ ∏ i, (m i).val.choose (n i).val [MOD p]) ∧
    (∀ k : ℕ, ∀ m n : Fin k → Fin p,
      ¬p ∣ (value m).choose (value n) ↔ ∀ i, n i ≤ m i) :=
  ⟨fun a b _ _ => oneDigit a b, fun _ => digits, fun _ => criterion⟩


end Arche.Lessons.Modular.LucasColumns
