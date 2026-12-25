import Arche.Lessons.UniversalAlgebra.Free
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.SetTheory.Cardinal.Finite

/-! # One symbol with one place on `ℤ/n`

The subalgebras, the congruences and the homomorphisms of `C_n = (ℤ/n, x ↦ x + 1)`.
Atom: `x.alg.structures.cycle.solution`. -/

namespace Arche.Lessons.First.W2Structures.Cycle
open Arche.Lessons.UniversalAlgebra.Free

/-- One symbol `f` with one place. -/
def sig : Signature := ⟨Unit, fun _ => 1⟩

/-- The algebra `C_n`: the set `ℤ/n` with `f(x) = x + 1`. -/
def C (n : ℕ) : Alg sig where
  carrier := ZMod n
  op _ a := (a (0 : Fin 1) + 1 : ZMod n)

variable {n m : ℕ}

/-! ## Step 1: subalgebras -/

/-- The empty set is closed: there is no symbol with `0` places. -/
def emptyAlg (n : ℕ) : Subalg (C n) := ⟨∅, fun _ _ h => (h (0 : Fin 1)).elim⟩

def fullAlg (n : ℕ) : Subalg (C n) := ⟨Set.univ, fun _ _ _ => trivial⟩

lemma step (S : Subalg (C n)) (x : ZMod n) (h : x ∈ S.set) : (x + 1 : ZMod n) ∈ S.set :=
  S.closed () (fun _ => x) fun _ => h

/-- A subalgebra that contains `x` contains `x + 1, x + 2, …`. -/
lemma steps (S : Subalg (C n)) (x : ZMod n) (h : x ∈ S.set) (k : ℕ) :
    (x + k : ZMod n) ∈ S.set := by
  induction k with
  | zero => rw [Nat.cast_zero, add_zero]; exact h
  | succ k ih => rw [Nat.cast_succ, ← add_assoc]; exact step S _ ih

/-- The elements `x, x + 1, x + 2, …` are all elements of `ℤ/n`. -/
lemma reach [NeZero n] (x y : ZMod n) : ∃ k : ℕ, x + k = y :=
  ⟨(y - x).val, by rw [ZMod.natCast_zmod_val]; ring⟩

/-- Step 1, part (a). -/
theorem subalgebras (hn : 1 ≤ n) :
    {s : Set (ZMod n) | ∃ S : Subalg (C n), S.set = s} = {∅, Set.univ} := by
  have : NeZero n := ⟨by omega⟩
  ext s
  constructor
  · rintro ⟨S, rfl⟩
    rcases Set.eq_empty_or_nonempty (α := ZMod n) S.set with h | ⟨x, hx⟩
    · exact Or.inl h
    · refine Or.inr (Set.eq_univ_of_forall fun y => ?_)
      obtain ⟨k, rfl⟩ := reach x y
      exact steps S x hx k
  · rintro (rfl | rfl)
    · exact ⟨emptyAlg n, rfl⟩
    · exact ⟨fullAlg n, rfl⟩

/-! ## Step 2: congruences -/

/-- For `d ∣ n` the relation `x ≡ y (mod d)` does not depend on the representatives. -/
lemma well_defined {d : ℕ} (hd : d ∣ n) {a b a' b' : ℤ} (ha : (a : ZMod n) = a')
    (hb : (b : ZMod n) = b') (h : a ≡ b [ZMOD d]) : a' ≡ b' [ZMOD d] := by
  have hd' : (d : ℤ) ∣ n := Int.natCast_dvd_natCast.mpr hd
  have ha' := ((ZMod.intCast_eq_intCast_iff _ _ _).mp ha).of_dvd hd'
  have hb' := ((ZMod.intCast_eq_intCast_iff _ _ _).mp hb).of_dvd hd'
  exact ha'.symm.trans (h.trans hb')

/-- The congruence `x ≡ y (mod d)` on `C_n`, for a divisor `d` of `n`. -/
def modCong {d : ℕ} (hd : d ∣ n) : Cong (C n) where
  rel x y := ∃ a b : ℤ, (a : ZMod n) = x ∧ (b : ZMod n) = y ∧ a ≡ b [ZMOD d]
  equiv := by
    refine ⟨fun x => ?_, ?_, ?_⟩
    · obtain ⟨a, ha⟩ := ZMod.intCast_surjective (n := n) x
      exact ⟨a, a, ha, ha, rfl⟩
    · rintro x y ⟨a, b, ha, hb, h⟩
      exact ⟨b, a, hb, ha, h.symm⟩
    · rintro x y z ⟨a, b, ha, hb, h⟩ ⟨b', c, hb', hc, h'⟩
      exact ⟨a, c, ha, hc, h.trans (well_defined hd (hb'.trans hb.symm) rfl h')⟩
  respects := by
    intro _ x y h
    obtain ⟨a, b, ha, hb, h⟩ := h (0 : Fin 1)
    refine ⟨a + 1, b + 1, ?_, ?_, h.add_right 1⟩
    · rw [Int.cast_add, Int.cast_one, ha]; rfl
    · rw [Int.cast_add, Int.cast_one, hb]; rfl

lemma modCong_iff {d : ℕ} (hd : d ∣ n) (a b : ℤ) :
    (modCong hd).rel (a : ZMod n) (b : ZMod n) ↔ a ≡ b [ZMOD d] :=
  ⟨fun ⟨_, _, ha, hb, h⟩ => well_defined hd ha hb h, fun h => ⟨a, b, rfl, rfl, h⟩⟩

/-- Applying `f` several times. -/
lemma shift_nat (α : Cong (C n)) {x y : ZMod n} (h : α.rel x y) (k : ℕ) :
    α.rel (x + k : ZMod n) (y + k : ZMod n) := by
  induction k with
  | zero => simpa only [Nat.cast_zero, add_zero] using h
  | succ k ih =>
    have := α.respects () (fun _ => (x + k : ZMod n)) (fun _ => (y + k : ZMod n)) fun _ => ih
    rw [Nat.cast_succ, ← add_assoc, ← add_assoc]
    exact this

/-- `k` counts only modulo `n`. -/
lemma shift [NeZero n] (α : Cong (C n)) {x y : ZMod n} (h : α.rel x y) (k : ZMod n) :
    α.rel (x + k : ZMod n) (y + k : ZMod n) := by
  have := shift_nat α h k.val
  rwa [ZMod.natCast_zmod_val] at this

lemma shift_iff [NeZero n] (α : Cong (C n)) (x y : ZMod n) :
    α.rel x y ↔ α.rel (x - y : ZMod n) (0 : ZMod n) := by
  constructor
  · intro h
    have := shift α h (-y)
    rwa [add_neg_cancel, ← sub_eq_add_neg] at this
  · intro h
    have := shift α h y
    rwa [sub_add_cancel, zero_add] at this

/-- The class of `0` is a subgroup `H` of `ℤ/n`. -/
def classZero [NeZero n] (α : Cong (C n)) : AddSubgroup (ZMod n) :=
  AddSubgroup.ofSub {x | α.rel x (0 : ZMod n)} ⟨0, α.equiv.refl _⟩ fun x hx y hy => by
    change α.rel (x + -y : ZMod n) (0 : ZMod n)
    rw [← sub_eq_add_neg]
    exact (shift_iff α x y).mp (α.equiv.trans hx (α.equiv.symm hy))

/-- The subgroups of `ℤ/n` are the sets `dℤ/nℤ` for the positive divisors `d` of `n`. -/
lemma subgroup_eq [NeZero n] (H : AddSubgroup (ZMod n)) :
    ∃ d : ℕ, 0 < d ∧ d ∣ n ∧ ∀ a : ℤ, (a : ZMod n) ∈ H ↔ (d : ℤ) ∣ a := by
  obtain ⟨g, hg⟩ :=
    (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq _).mp (AddSubgroup.isAddCyclic (H.comap (Int.castAddHom (ZMod n))))
  have key (a : ℤ) : (a : ZMod n) ∈ H ↔ (g.natAbs : ℤ) ∣ a := by
    rw [Int.natAbs_dvd, ← Int.mem_zmultiples_iff, hg]
    rfl
  have hdn : g.natAbs ∣ n := by
    have : ((n : ℤ) : ZMod n) ∈ H := by
      rw [Int.cast_natCast, ZMod.natCast_self]; exact H.zero_mem
    exact Int.natCast_dvd_natCast.mp ((key n).mp this)
  exact ⟨g.natAbs, Nat.pos_of_dvd_of_pos hdn (NeZero.pos n), hdn, key⟩

/-- Step 2, part (b): a relation on `ℤ/n` is a congruence of `C_n` exactly if it is
`x ≡ y (mod d)` for a positive divisor `d` of `n`; and each such `d` gives one. -/
theorem congruences (hn : 1 ≤ n) :
    (∀ r : ZMod n → ZMod n → Prop, (∃ α : Cong (C n), α.rel = r) ↔
      ∃ d : ℕ, 0 < d ∧ d ∣ n ∧ ∀ a b : ℤ, r a b ↔ a ≡ b [ZMOD d]) ∧
    ∀ d : ℕ, 0 < d → d ∣ n → ∃ α : Cong (C n),
      ∀ a b : ℤ, α.rel (a : ZMod n) (b : ZMod n) ↔ a ≡ b [ZMOD d] := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨fun r => ⟨?_, ?_⟩, fun d _ hd => ⟨modCong hd, modCong_iff hd⟩⟩
  · rintro ⟨α, rfl⟩
    obtain ⟨d, hd, hdn, h⟩ := subgroup_eq (classZero α)
    refine ⟨d, hd, hdn, fun a b => ?_⟩
    rw [Int.modEq_comm, Int.modEq_iff_dvd, ← h, Int.cast_sub]
    exact shift_iff α _ _
  · rintro ⟨d, _, hd, h⟩
    refine ⟨modCong hd, ?_⟩
    funext x y
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective (n := n) x
    obtain ⟨b, rfl⟩ := ZMod.intCast_surjective (n := n) y
    exact propext ((modCong_iff hd a b).trans (h a b).symm)

/-! ## Step 3: homomorphisms -/

/-- The value of a homomorphism at an element of `ℤ/n`, as an element of `ℤ/m`. -/
def val (g : Hom (C n) (C m)) (x : ZMod n) : ZMod m := g x

lemma val_succ (g : Hom (C n) (C m)) (x : ZMod n) : val g (x + 1) = val g x + 1 :=
  g.map_op () fun _ => x

/-- `g(k) = g(0) + k`. -/
lemma val_nat (g : Hom (C n) (C m)) (k : ℕ) : val g k = val g 0 + k := by
  induction k with
  | zero => simp only [Nat.cast_zero, add_zero]
  | succ k ih => rw [Nat.cast_succ, val_succ, ih, Nat.cast_succ, add_assoc]

/-- For `k = n` this says `g(0) = g(0) + n`, so `m` divides `n`. -/
lemma dvd_of_hom (g : Hom (C n) (C m)) : m ∣ n := by
  have h := val_nat g n
  rw [ZMod.natCast_self] at h
  exact (ZMod.natCast_eq_zero_iff n m).mp (left_eq_add.mp h)

/-- The homomorphism `x ↦ c + x`, well defined if `m ∣ n`. -/
def translate (h : m ∣ n) (c : ZMod m) : Hom (C n) (C m) where
  toFun x := (c + ZMod.castHom h (ZMod m) x : ZMod m)
  map_op _ a := by
    change c + ZMod.castHom h (ZMod m) ((show ZMod n from a (0 : Fin 1)) + 1) =
      c + ZMod.castHom h (ZMod m) (show ZMod n from a (0 : Fin 1)) + 1
    rw [map_add, map_one, ← add_assoc]

lemma translate_nat (h : m ∣ n) (c : ZMod m) (k : ℕ) :
    val (translate h c) k = c + k := by
  change c + ZMod.castHom h (ZMod m) (k : ZMod n) = _
  rw [map_natCast]

/-- If `m ∣ n`, a homomorphism is the same as its value at `0`. -/
lemma value_bijective [NeZero n] (h : m ∣ n) :
    Function.Bijective fun g : Hom (C n) (C m) => val g 0 := by
  constructor
  · intro g g' e
    refine Hom.ext (funext fun x => ?_)
    obtain ⟨k, hk⟩ := reach (0 : ZMod n) x
    rw [zero_add] at hk
    subst hk
    exact (val_nat g k).trans ((congrArg (· + (k : ZMod m)) e).trans (val_nat g' k).symm)
  · intro c
    refine ⟨translate h c, ?_⟩
    simpa only [Nat.cast_zero, add_zero] using translate_nat h c 0

/-- Step 3, part (c). -/
theorem homomorphisms (hn : 1 ≤ n) :
    (Nonempty (Hom (C n) (C m)) ↔ m ∣ n) ∧ (m ∣ n → Nat.card (Hom (C n) (C m)) = m) := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨⟨fun ⟨g⟩ => dvd_of_hom g, fun h => ⟨translate h 0⟩⟩, fun h => ?_⟩
  rw [Nat.card_eq_of_bijective _ (value_bijective h), Nat.card_zmod]

/-- `x.alg.structures.cycle.solution`. For `n ≥ 1`: (a) the subalgebras of `C_n` are `∅` and
`C_n`; (b) the congruences are the relations `x ≡ y (mod d)` for the positive divisors `d` of `n`;
(c) for `m ≥ 1` there is a homomorphism `C_n → C_m` exactly if `m ∣ n`, and then there are `m`. -/
theorem cycle (hn : 1 ≤ n) :
    ({s : Set (ZMod n) | ∃ S : Subalg (C n), S.set = s} = {∅, Set.univ}) ∧
    ((∀ r : ZMod n → ZMod n → Prop, (∃ α : Cong (C n), α.rel = r) ↔
        ∃ d : ℕ, 0 < d ∧ d ∣ n ∧ ∀ a b : ℤ, r a b ↔ a ≡ b [ZMOD d]) ∧
      ∀ d : ℕ, 0 < d → d ∣ n → ∃ α : Cong (C n),
        ∀ a b : ℤ, α.rel (a : ZMod n) (b : ZMod n) ↔ a ≡ b [ZMOD d]) ∧
    ∀ m : ℕ, 1 ≤ m → (Nonempty (Hom (C n) (C m)) ↔ m ∣ n) ∧
      (m ∣ n → Nat.card (Hom (C n) (C m)) = m) :=
  ⟨subalgebras hn, congruences hn, fun _ _ => homomorphisms hn⟩

end Arche.Lessons.First.W2Structures.Cycle
