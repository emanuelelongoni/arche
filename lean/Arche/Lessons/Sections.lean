import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-! Factor sets in one extension. All corrections stand to the left of the lift. -/

namespace Arche.Sections

open Multiplicative

noncomputable section

variable {A G Q : Type*} [AddCommGroup A] [Group G] [Group Q]
  {S : GroupExtension (Multiplicative A) G Q} (s t : S.Section)

def act (x : Q) : A ≃+ A := AddEquiv.toMultiplicative.symm (S.conjAct (s x))

/-- The extra right factor is in the abelian kernel. -/
theorem lift {x : Q} {g : G} (hg : S.rightHom g = x) (a : A) :
    S.inl (ofAdd (act s x a)) = g * S.inl (ofAdd a) * g⁻¹ := by
  have inside : g⁻¹ * s x ∈ S.inl.range := by
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, hg,
      s.rightHom_section, inv_mul_cancel]
  obtain ⟨b, hb⟩ := inside
  have hs : s x = g * S.inl b := by rw [hb, mul_inv_cancel_left]
  have commute : S.inl b * S.inl (ofAdd a) = S.inl (ofAdd a) * S.inl b := by
    rw [← map_mul, mul_comm b, map_mul]
  change S.inl (S.conjAct (s x) (ofAdd a)) = _
  rw [S.inl_conjAct_comm, hs, mul_inv_rev, mul_assoc g, commute]
  group

theorem laws (x y : Q) (a b : A) :
    act s 1 a = a ∧ act s (x * y) a = act s x (act s y a) ∧
    act s x (a + b) = act s x a + act s x b ∧ Function.Bijective (act s x) ∧
    act s y⁻¹ (act s x⁻¹ a) = act s (x * y)⁻¹ a := by
  have prod (u v : Q) : act s (u * v) a = act s u (act s v a) := by
    apply ofAdd.injective
    apply S.inl_injective
    rw [lift s (g := s u * s v) (by simp), lift s (s.rightHom_section u),
      lift s (s.rightHom_section v), mul_inv_rev]
    simp only [mul_assoc]
  refine ⟨?_, prod x y, map_add _ _ _, (act s x).bijective, ?_⟩
  · apply ofAdd.injective
    apply S.inl_injective
    rw [lift s (map_one S.rightHom), one_mul, inv_one, mul_one]
  · rw [mul_inv_rev, prod]

def inc (S : GroupExtension (Multiplicative A) G Q) (a : A) := S.inl (ofAdd a)
theorem inc_add (a b : A) : inc S (a + b) = inc S a * inc S b :=
  map_mul S.inl (ofAdd a) (ofAdd b)
theorem inc_zero : inc S 0 = 1 := map_one S.inl
theorem inj : Function.Injective (inc S) := S.inl_injective.comp ofAdd.injective

theorem move (x : Q) (a : A) : s x * inc S a = inc S (act s x a) * s x := by
  unfold inc
  rw [lift s (s.rightHom_section x), inv_mul_cancel_right]

/-- Exactness followed by injectivity. -/
theorem extract (x y : Q) : ∃! a : A, inc S a = s x * s y * (s (x * y))⁻¹ := by
  obtain ⟨a, ha⟩ := s.mul_mul_mul_inv_mem_range_inl x y
  exact ⟨a.toAdd, ha, fun _ h => inj (h.trans ha.symm)⟩

def factor (x y : Q) := (extract s x y).exists.choose

theorem entry (x y : Q) : inc S (factor s x y) = s x * s y * (s (x * y))⁻¹ :=
  (extract s x y).exists.choose_spec

theorem pair (x y : Q) : s x * s y = inc S (factor s x y) * s (x * y) := by
  rw [entry, inv_mul_cancel_right]

theorem margins (hs : s 1 = 1) (x y : Q) : factor s 1 y = 0 ∧ factor s x 1 = 0 := by
  constructor <;> apply (inj (S := S)) <;> simp [entry, hs, inc_zero]

theorem first (x y z : Q) :
    (s x * s y) * s z = inc S (factor s x y + factor s (x * y) z) * s (x * y * z) := by
  rw [pair s x y, mul_assoc, pair s (x * y) z, ← mul_assoc, inc_add]

theorem lastPair (x y z : Q) :
    s x * (s y * s z) = inc S (act s x (factor s y z) + factor s x (y * z)) * s (x * (y * z)) := by
  rw [pair s y z, ← mul_assoc, move, mul_assoc, pair s x (y * z), ← mul_assoc, inc_add]

theorem cocycle (hs : s 1 = 1) (x y z : Q) :
    (∃! a : A, inc S a = s x * s y * (s (x * y))⁻¹) ∧
    factor s 1 y = 0 ∧ factor s x 1 = 0 ∧
    act s x (factor s y z) + factor s x (y * z) = factor s x y + factor s (x * y) z := by
  obtain ⟨l, r⟩ := margins s hs x y
  have eq := mul_assoc (s x) (s y) (s z)
  rw [first, lastPair, mul_assoc x] at eq
  exact ⟨extract s x y, l, r, inj (mul_right_cancel eq.symm)⟩

theorem readChange (hs : s 1 = 1) (ht : t 1 = 1) :
    ∃! c : Q → A, c 1 = 0 ∧ ∀ x, t x = inc S (c x) * s x := by
  choose b hb using fun x => (show ∃ a : Multiplicative A, S.inl a = t x * (s x)⁻¹ from
    t.mul_inv_mem_range_inl s x)
  let c (x : Q) := (b x).toAdd
  have id (x : Q) : inc S (c x) = t x * (s x)⁻¹ := hb x
  have eq (x : Q) : t x = inc S (c x) * s x := by rw [id, inv_mul_cancel_right]
  refine ⟨c, ⟨?_, eq⟩, ?_⟩
  · apply (inj (S := S))
    rw [id, hs, ht, mul_inv_cancel, inc_zero]
  · intro d hd
    exact funext fun x => inj (mul_right_cancel ((hd.2 x).symm.trans (eq x)))

theorem make (hs : s 1 = 1) (c : Q → A) (hc : c 1 = 0) :
    ∃ t : S.Section, t 1 = 1 ∧ ∀ x, t x = inc S (c x) * s x := by
  let t : S.Section := ⟨fun x => inc S (c x) * s x, fun x => by simp [inc]⟩
  refine ⟨t, ?_, fun _ => rfl⟩
  change inc S (c 1) * s 1 = 1
  rw [hc, inc_zero, hs, one_mul]

theorem expand (c : Q → A) (h : ∀ x, t x = inc S (c x) * s x) (x y : Q) :
    factor t x y = factor s x y + (c x + act s x (c y) - c (x * y)) := by
  apply (inj (S := S))
  calc
    _ = inc S (c x) * s x * (inc S (c y) * s y) * ((s (x * y))⁻¹ * (inc S (c (x * y)))⁻¹) := by
      rw [entry, h, h y, h (x * y), mul_inv_rev]
    _ = inc S (c x + act s x (c y) + factor s x y - c (x * y)) := by
      have neg (a : A) : inc S (-a) = (inc S a)⁻¹ := map_inv S.inl (ofAdd a)
      rw [← mul_assoc _ (inc S (c y)), mul_assoc _ (s x), move, sub_eq_add_neg,
        inc_add, neg, inc_add, inc_add, entry]
      simp only [mul_assoc]
    _ = _ := by congr 1; abel

theorem change (hs : s 1 = 1) (ht : t 1 = 1) :
    ∃! c : Q → A, c 1 = 0 ∧ (∀ x, t x = inc S (c x) * s x) ∧
      ∀ x y, factor t x y = factor s x y + (c x + act s x (c y) - c (x * y)) := by
  obtain ⟨c, ⟨hc, h⟩, unique⟩ := readChange s t hs ht
  exact ⟨c, ⟨hc, h, expand s t c h⟩, fun d hd => unique d ⟨hd.1, hd.2.1⟩⟩

/-- Only commutativity and associativity of the kernel are needed to compare signs. -/
theorem reorder (ρ : Q → A → A) (c : Q → A) (x y : Q) :
    ρ x (c y) - c (x * y) + c x = c x + ρ x (c y) - c (x * y) := by
  simp only [sub_eq_add_neg]
  rw [add_comm _ (c x), add_assoc]

theorem sign (c : Q → A) (x y : Q) :
    act s x (c y) - c (x * y) + c x = c x + act s x (c y) - c (x * y) :=
  reorder (fun g => act s g) c x y

theorem aluffi (c : Q → A) (h : ∀ x, t x = inc S (c x) * s x) (x y : Q) :
    factor t x y = factor s x y + (act s x (c y) - c (x * y) + c x) := by
  rw [sign, expand s t c h]

end

namespace Room

def mult (x : ZMod 3) : ZMod 7 := if x = 0 then 1 else if x = 1 then 2 else 4

theorem mult_prod : ∀ x y, mult (x + y) = mult x * mult y := by decide

def scale (x : ZMod 3) : ZMod 7 ≃+ ZMod 7 where
  toFun a := mult x * a
  invFun a := mult (-x) * a
  left_inv a := by
    dsimp only
    rw [← mul_assoc, ← mult_prod, neg_add_cancel, show mult 0 = 1 by rfl, one_mul]
  right_inv a := by
    dsimp only
    rw [← mul_assoc, ← mult_prod, add_neg_cancel, show mult 0 = 1 by rfl, one_mul]
  map_add' _ _ := mul_add _ _ _

def turn : Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 7)) where
  toFun x := AddEquiv.toMultiplicative (scale x.toAdd)
  map_one' := by
    ext a
    exact one_mul a.toAdd
  map_mul' x y := by
    ext a
    change mult (x.toAdd + y.toAdd) * a.toAdd = mult x.toAdd * (mult y.toAdd * a.toAdd)
    rw [mult_prod, mul_assoc]

abbrev Rooms := Multiplicative (ZMod 7) ⋊[turn] Multiplicative (ZMod 3)
def extension := SemidirectProduct.toGroupExtension turn
def atRoom (a : ZMod 7) (x : ZMod 3) : Rooms := ⟨ofAdd a, ofAdd x⟩

theorem product (a b : ZMod 7) (x y : ZMod 3) :
    atRoom a x * atRoom b y = atRoom (a + mult x * b) (x + y) := rfl

theorem onLeft (b a : ZMod 7) (x : ZMod 3) :
    inc extension b * atRoom a x = atRoom (b + a) x := by
  change atRoom b 0 * _ = _
  rw [product, show mult 0 = 1 by rfl, one_mul, zero_add]

def chooseRoom (u : ZMod 3 → ZMod 7) : extension.Section :=
  ⟨fun x => atRoom (u x.toAdd) x.toAdd, fun _ => rfl⟩

theorem roomAction (u : ZMod 3 → ZMod 7) (x : ZMod 3) (a : ZMod 7) :
    act (chooseRoom u) (ofAdd x) a = mult x * a := by
  apply (inj (S := extension))
  apply mul_right_cancel (b := chooseRoom u (ofAdd x))
  rw [← move]
  change atRoom (u x) x * atRoom a 0 = inc extension (mult x * a) * atRoom (u x) x
  rw [product, onLeft, add_comm, add_zero]

theorem rooms (u : ZMod 3 → ZMod 7) (x y : ZMod 3) :
    factor (chooseRoom u) (ofAdd x) (ofAdd y) = u x + mult x * u y - u (x + y) := by
  have p := pair (chooseRoom u) (ofAdd x) (ofAdd y)
  change atRoom (u x) x * atRoom (u y) y = inc extension _ * atRoom (u (x + y)) (x + y) at p
  rw [product, onLeft] at p
  exact eq_sub_iff_add_eq.mpr (congrArg (fun g : Rooms => g.left.toAdd) p.symm)

def chosen (x : ZMod 3) : ZMod 7 := if x = 1 then 1 else 0
def givenLift := chooseRoom chosen
def straight := chooseRoom (fun _ => 0)
def correction (x : ZMod 3) := -chosen x

def square (a b c d : ZMod 7) (x y : ZMod 3) : ZMod 7 :=
  if x = 0 ∨ y = 0 then 0 else
    if x = 1 then (if y = 1 then a else b) else if y = 1 then c else d

def old := square 3 1 4 6
def delta := square 4 6 3 1

theorem table (x y : ZMod 3) : factor givenLift (ofAdd x) (ofAdd y) = old x y := by
  rw [givenLift, rooms]
  exact (by decide : ∀ i j, chosen i + mult i * chosen j - chosen (i + j) = old i j) x y

theorem respects (x y : Multiplicative (ZMod 3)) :
    straight x * straight y = straight (x * y) := by
  change atRoom 0 x.toAdd * atRoom 0 y.toAdd = atRoom 0 (x.toAdd + y.toAdd)
  rw [product, mul_zero, zero_add]

theorem lifts : givenLift 1 = 1 ∧ straight 1 = 1 ∧
    (∀ x y, straight x * straight y = straight (x * y)) ∧
    (∀ x, straight (ofAdd x) = inc extension (correction x) * givenLift (ofAdd x)) ∧
    (∀ x y, factor givenLift (ofAdd x) (ofAdd y) = old x y ∧
      factor straight (ofAdd x) (ofAdd y) = 0 ∧
      factor straight (ofAdd x) (ofAdd y) - factor givenLift (ofAdd x) (ofAdd y) = delta x y) ∧
    factor givenLift (ofAdd 1) (ofAdd 1) ≠ 0 ∧ Nonempty extension.Splitting := by
  refine ⟨rfl, rfl, respects, ?_, ?_, ?_, ?_⟩
  · intro x
    change atRoom 0 x = inc extension (-chosen x) * atRoom (chosen x) x
    rw [onLeft, neg_add_cancel]
  · intro x y
    have zero : factor straight (ofAdd x) (ofAdd y) = 0 := by
      rw [straight, rooms, mul_zero, zero_add, sub_zero]
    refine ⟨table x y, zero, ?_⟩
    rw [zero, table]
    exact (by decide : ∀ i j, 0 - old i j = delta i j) x y
  · rw [table]
    decide
  · exact ⟨{ toFun := straight
             rightInverse_rightHom := straight.rightInverse_rightHom
             map_one' := rfl
             map_mul' := fun x y => (respects x y).symm }⟩

theorem miss : givenLift (ofAdd 1) * givenLift (ofAdd 1) = atRoom 3 2 ∧
    givenLift (ofAdd 2) = atRoom 0 2 ∧
    ¬ (∀ x y, givenLift x * givenLift y = givenLift (x * y)) ∧
    Nonempty extension.Splitting := by
  have two : givenLift (ofAdd 1) * givenLift (ofAdd 1) = atRoom 3 2 := rfl
  refine ⟨two, rfl, ?_, lifts.2.2.2.2.2.2⟩
  intro h
  have wrong := (two.symm.trans (h (ofAdd 1) (ofAdd 1)))
  exact (by decide : (3 : ZMod 7) ≠ 0) (congrArg (fun g : Rooms => g.left.toAdd) wrong)

/-- Use the abstract change rule on the actual two sections, including the quotient convention. -/
theorem compareChange (x y : ZMod 3) :
    delta x y = mult x * correction y - correction (x + y) + correction x := by
  have h := aluffi givenLift straight (fun z => correction z.toAdd)
    (fun z => lifts.2.2.2.1 z.toAdd) (ofAdd x) (ofAdd y)
  change factor straight _ _ = factor givenLift _ _ +
    (act (chooseRoom chosen) (ofAdd x) (correction y) - correction (x + y) + correction x) at h
  rw [roomAction] at h
  rw [← (lifts.2.2.2.2.1 x y).2.2, h, add_comm, add_sub_cancel_right]

def rightData (x : ZMod 3) : ZMod 7 := if x = 2 then 1 else 0
def leftData (x : ZMod 3) := mult x * rightData x

def rightLift : extension.Section where
  toFun x := straight x * inc extension (rightData x.toAdd)
  rightInverse_rightHom x := by simp [inc]

theorem fromRight (x : ZMod 3) :
    rightLift (ofAdd x) = inc extension (leftData x) * straight (ofAdd x) := by
  change atRoom 0 x * atRoom (rightData x) 0 = inc extension (leftData x) * atRoom 0 x
  rw [product, onLeft, add_zero, add_zero, zero_add]
  rfl

def prediction (u : ZMod 3 → ZMod 7) := mult 1 * u 1 - u (1 + 1) + u 1

theorem side : rightLift 1 = 1 ∧
    (∀ x, rightLift (ofAdd x) = inc extension (leftData x) * straight (ofAdd x)) ∧
    leftData 2 = 4 ∧ rightData 2 = 1 ∧ leftData 2 ≠ rightData 2 ∧
    factor rightLift (ofAdd 1) (ofAdd 1) - factor straight (ofAdd 1) (ofAdd 1) = 3 ∧
    prediction leftData = 3 ∧ -prediction leftData = 4 ∧ prediction rightData = 6 := by
  have measured : factor rightLift (ofAdd 1) (ofAdd 1) = 3 := by
    have p := pair rightLift (ofAdd 1) (ofAdd 1)
    change atRoom 0 1 * atRoom 0 1 = inc extension _ * atRoom 4 2 at p
    rw [product, onLeft, mul_zero, zero_add] at p
    have eq := congrArg (fun g : Rooms => g.left.toAdd) p.symm
    change factor rightLift (ofAdd 1) (ofAdd 1) + 4 = 0 at eq
    rw [eq_sub_iff_add_eq.mpr eq]
    decide
  refine ⟨rfl, fromRight, rfl, rfl, by decide, ?_, by decide, by decide, by decide⟩
  rw [measured, straight, rooms, mul_zero, zero_add, sub_zero, sub_zero]

end Room
end Arche.Sections
