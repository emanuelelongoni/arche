import Arche.Lessons.Sections
import Mathlib.GroupTheory.Nilpotent

/-! The two presses of a switch. Use the same extension and left factor set as Sections.
The wrapper changes additive notation to multiplicative notation only. -/

namespace Arche.Carry

open Multiplicative

abbrev Bit := ZMod 2
abbrev Lamps := Bit × Bit
abbrev Ext (A E : Type*) [AddCommGroup A] [AddGroup E] :=
  GroupExtension (Multiplicative A) (Multiplicative E) (Multiplicative Bit)

variable {A E : Type*} [AddCommGroup A] [AddGroup E]

def machine (i : A → E) (p : E → Bit)
    (hi : ∀ a b, i (a+b) = i a + i b) (hp : ∀ g h, p (g+h) = p g + p h)
    (distinct : ∀ a b, i a = i b → a = b)
    (invisible : ∀ g, (∃ a, i a = g) ↔ p g = 0)
    (visible : ∀ x, ∃ g, p g = x) : Ext A E where
  inl := MonoidHom.mk' (fun a => ofAdd (i a.toAdd)) (fun a b => hi a.toAdd b.toAdd)
  rightHom := MonoidHom.mk' (fun g => ofAdd (p g.toAdd)) (fun g h => hp g.toAdd h.toAdd)
  inl_injective := fun a b => distinct a.toAdd b.toAdd
  range_inl_eq_ker_rightHom := by
    ext g
    exact invisible g.toAdd
  rightHom_surjective := fun x => visible x.toAdd

def inclusion (S : Ext A E) (a : A) := (S.inl (ofAdd a)).toAdd
def lamp (S : Ext A E) (g : E) := (S.rightHom (ofAdd g)).toAdd

-- Each decidable input is a finite arithmetic check of the displayed maps.
def dial : Ext Bit (ZMod 4) :=
  machine (fun a => 2 * a.val) (fun g => g.val)
    (by decide) (by decide) (by decide) (by decide) (by decide)

def pair : Ext Bit Lamps :=
  machine (fun a => (a,0)) Prod.snd
    (by decide) (by decide) (by decide) (by decide) (fun x => ⟨(0,x), rfl⟩)

def IsCentral (S : Ext A E) := ∀ a g, inclusion S a + g = g + inclusion S a

def kernel (S : Ext A E) := (AddMonoidHom.mk' (lamp S)
  (fun x y => map_mul S.rightHom (ofAdd x) (ofAdd y))).ker

/-- Two strict gaps, the swap condition at each gap, and the shortest length. -/
def CentralChain (S : Ext A E) :=
  IsCentral S ∧ ⊥ < kernel S ∧ kernel S < ⊤ ∧
  (∀ k ∈ kernel S, ∀ g, (k + g) - (g + k) = 0) ∧
  (∀ x y, (x + y) - (y + x) ∈ kernel S) ∧
  AddGroup.IsNilpotent E ∧ AddGroup.nilpotencyClass E = 1

section
variable {B : Type*} [AddCommGroup B]

theorem filtration (S : Ext A B) (k u : B) (hk : k ≠ 0) (hk' : lamp S k = 0)
    (hu : lamp S u ≠ 0) : CentralChain S := by
  have swap (x y : B) : (x+y) - (y+x) = 0 := sub_eq_zero.mpr (add_comm _ _)
  have short : AddGroup.nilpotencyClass B ≤ 1 :=
    AddSubgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mp
      ((AddSubgroup.upperCentralSeries_one B).trans AddCommGroup.center_eq_top)
  have positive : AddGroup.nilpotencyClass B ≠ 0 := by
    intro trivial
    have := AddGroup.nilpotencyClass_zero_iff_subsingleton.mp trivial
    exact hk (Subsingleton.elim _ _)
  refine ⟨fun _ _ => add_comm _ _, ⟨bot_le, fun h => hk (h hk')⟩,
    ⟨le_top, fun h => hu (h (show u ∈ (⊤ : AddSubgroup B) from trivial))⟩,
    fun k _ g => swap k g, ?_, inferInstance, by omega⟩
  intro x y
  rw [swap]
  exact (kernel S).zero_mem
end

theorem chains : CentralChain dial ∧ CentralChain pair :=
  ⟨filtration dial 2 1 (by decide) rfl (by decide),
   filtration pair (1,0) (0,1) (by decide) rfl (by decide)⟩

def press (u : E) (x : Bit) : E := if x = 0 then 0 else u
def Normal (S : Ext A E) (s : Bit → E) := (∀ x, lamp S (s x) = x) ∧ s 0 = 0
def Preserves (s : Bit → E) := ∀ x y, s x + s y = s (x+y)
def Splits (S : Ext A E) := ∃ s, (∀ x, lamp S (s x) = x) ∧ Preserves s

theorem bit (x : Bit) : x = 0 ∨ x = 1 := (by decide : ∀ y : Bit, y = 0 ∨ y = 1) x

theorem choosePress (S : Ext A E) (u : E) (hu : lamp S u = 1) : Normal S (press u) := by
  refine ⟨fun x => ?_, rfl⟩
  rcases bit x with rfl | rfl
  · exact map_one S.rightHom
  · exact hu

theorem both (S : Ext A E) (a b : E) (lifts : ∀ u, lamp S u = 1 ↔ u = a ∨ u = b)
    (s : Bit → E) : Normal S s ↔ s = press a ∨ s = press b := by
  constructor
  · intro hn
    have fixed : s = press (s 1) := by
      funext x
      rcases bit x with rfl | rfl
      · exact hn.2
      · rfl
    rcases (lifts (s 1)).mp (hn.1 1) with h | h
    · exact Or.inl (fixed.trans (congrArg press h))
    · exact Or.inr (fixed.trans (congrArg press h))
  · rintro (rfl | rfl)
    · exact choosePress S a ((lifts a).mpr (.inl rfl))
    · exact choosePress S b ((lifts b).mpr (.inr rfl))

theorem switches : (∀ s, Normal dial s ↔ s = press 1 ∨ s = press 3) ∧
    (∀ s, Normal pair s ↔ s = press (0,1) ∨ s = press (1,1)) :=
  ⟨both dial 1 3 (by decide), both pair (0,1) (1,1) (by decide)⟩

def corner (a : A) (x y : Bit) : A := if x = 1 ∧ y = 1 then a else 0
def Table (S : Ext A E) (u : E) (a : A) := Normal S (press u) ∧
  ∀ x y, press u x + press u y = inclusion S (corner a x y) + press u (x+y)

theorem table (S : Ext A E) (u : E) (a : A) (h : lamp S u = 1)
    (twice : u + u = inclusion S a) : Table S u a := by
  have zero : inclusion S 0 = 0 := map_one S.inl
  refine ⟨choosePress S u h, fun x y => ?_⟩
  rcases bit x with rfl | rfl <;> rcases bit y with rfl | rfl <;>
    simp [corner, press, zero, show (1 : Bit) + 1 = 0 by decide, twice]

theorem dialDoubles : (1 : ZMod 4) + 1 = 2 ∧ (3 : ZMod 4) + 3 = 2 ∧
    inclusion dial 1 = 2 ∧ (2 : ZMod 4) ≠ 0 := by decide

theorem tables : Table dial 1 1 ∧ Table dial 3 1 ∧ Table pair (0,1) 0 ∧ Table pair (1,1) 0 :=
  ⟨table dial 1 1 rfl (dialDoubles.1.trans dialDoubles.2.2.1.symm),
   table dial 3 1 rfl (dialDoubles.2.1.trans dialDoubles.2.2.1.symm),
   table pair (0,1) 0 rfl (by decide), table pair (1,1) 0 rfl (by decide)⟩

theorem allSums {S : Ext A E} {u : E} (h : Table S u 0) : Preserves (press u) := by
  have zero : inclusion S 0 = 0 := map_one S.inl
  intro x y
  simpa [corner, zero] using h.2 x y

theorem obstruction : IsCentral dial ∧ ¬ Splits dial := by
  refine ⟨chains.1.1, ?_⟩
  rintro ⟨s, right, sums⟩
  have atZero : s 0 = 0 := add_left_cancel ((sums 0 0).trans (by rw [zero_add, add_zero]))
  have bad : s 1 + s 1 = 0 := by
    rw [sums, show (1 : Bit) + 1 = 0 by decide, atZero]
  rcases (switches.1 s).mp ⟨right, atZero⟩ with rfl | rfl
  · exact dialDoubles.2.2.2 (dialDoubles.1.symm.trans bad)
  · exact dialDoubles.2.2.2 (dialDoubles.2.1.symm.trans bad)

theorem pairSums : Preserves (press ((0,1) : Lamps)) ∧ Preserves (press ((1,1) : Lamps)) :=
  ⟨allSums tables.2.2.1, allSums tables.2.2.2⟩

theorem contrast : ¬ Splits dial ∧ Splits pair :=
  ⟨obstruction.2, press (0,1), tables.2.2.1.1.1, pairSums.1⟩

theorem product : ∃ e : Lamps ≃+ Lamps,
    (∀ a x, e (a,x) = inclusion pair a + press (0,1) x) ∧
    (∀ a, e (a,0) = inclusion pair a) ∧ (∀ g, lamp pair (e g) = g.2) :=
  ⟨AddEquiv.refl _, by decide, fun _ => rfl, fun _ => rfl⟩

theorem noProduct : IsEmpty (ZMod 4 ≃+ Lamps) := by
  constructor
  intro e
  have kill : ∀ g : Lamps, g + g = 0 := by decide
  apply dialDoubles.2.2.2
  apply e.injective
  rw [← dialDoubles.1, map_add, kill, map_zero]

def AllTables :=
  (∀ s, Normal dial s ↔ s = press 1 ∨ s = press 3) ∧
  (∀ s, Normal pair s ↔ s = press (0,1) ∨ s = press (1,1)) ∧
  Table dial 1 1 ∧ Table dial 3 1 ∧ Table pair (0,1) 0 ∧ Table pair (1,1) 0

theorem allTables : AllTables := ⟨switches.1, switches.2, tables⟩

theorem splittings : ¬ Splits dial ∧ Splits pair ∧ ∀ s, Normal pair s → Preserves s := by
  refine ⟨contrast.1, contrast.2, fun s hs => ?_⟩
  rcases (switches.2 s).mp hs with rfl | rfl
  · exact pairSums.1
  · exact pairSums.2

def ProductVerdicts :=
  (∃ e : Lamps ≃+ Lamps, (∀ a x, e (a,x) = inclusion pair a + press (0,1) x) ∧
    (∀ a, e (a,0) = inclusion pair a) ∧ (∀ g, lamp pair (e g) = g.2)) ∧
  IsEmpty (ZMod 4 ≃+ Lamps)

theorem products : ProductVerdicts := ⟨product, noProduct⟩

theorem switchAnswer :
    (CentralChain dial ∧ CentralChain pair) ∧ AllTables ∧
    (¬ Splits dial ∧ Splits pair ∧ ∀ s, Normal pair s → Preserves s) ∧ ProductVerdicts :=
  ⟨chains, allTables, splittings, products⟩

def wheel : Ext (ZMod 5) (ZMod 10) :=
  machine (fun a => 2 * a.val) (fun g => g.val)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem initial : Table wheel 3 3 :=
  table wheel 3 3 (by decide) (show (3 : ZMod 10) + 3 = 6 by decide)

theorem twoPresses (b : ZMod 5) : Table wheel (3 + inclusion wheel b) (3 + 2*b) := by
  have above : ∀ a, lamp wheel (3 + inclusion wheel a) = 1 := by decide
  apply table _ _ _ (above b)
  have count : ∀ a, (3 + inclusion wheel a) + (3 + inclusion wheel a) =
      6 + 4 * (a.val : ZMod 10) := by decide
  have units : ∀ a : ZMod 5, 6 + 4 * (a.val : ZMod 10) = inclusion wheel (3+2*a) := by decide
  exact (count b).trans (units b)

theorem labels : let f := fun b : ZMod 5 => 3 + 2*b
    [f 0, f 1, f 2, f 3, f 4] = [3,0,2,4,1] ∧ (∀ b, f b = 0 ↔ b = 1) := by decide

theorem working (b : ZMod 5) : Preserves (press (3 + inclusion wheel b)) ↔ b = 1 := by
  have h := twoPresses b
  constructor
  · intro p
    have eq : inclusion wheel (3+2*b) = 0 := by
      have hh := h.2 1 1
      rw [p] at hh
      exact add_right_cancel (hh.symm.trans (zero_add _).symm)
    apply (labels.2 b).mp
    exact wheel.inl_injective (a₁ := ofAdd (3+2*b)) (a₂ := ofAdd 0) eq
  · intro hb
    rw [show 3 + 2*b = 0 from (labels.2 b).mpr hb] at h
    exact allSums h

theorem repair : IsCentral wheel ∧ Table wheel 3 3 ∧
    (∀ b, Table wheel (3 + inclusion wheel b) (3 + 2*b)) ∧
    (∀ b, Preserves (press (3 + inclusion wheel b)) ↔ b = 1) ∧
    3 + inclusion wheel 1 = 5 ∧ (5 : ZMod 10) + 5 = 0 ∧ Splits wheel :=
  ⟨fun _ _ => add_comm _ _, initial, twoPresses, working, by decide, by decide,
    press (3 + inclusion wheel 1), (twoPresses 1).1.1, (working 1).mpr rfl⟩

open Arche.Sections

/-- View the actual normalised switch as a section in the general argument. -/
def asSection {S : Ext A E} {s : Bit → E} (h : Normal S s) : S.Section :=
  ⟨fun x => ofAdd (s x.toAdd), fun x => h.1 x.toAdd⟩

theorem readTable {S : Ext A E} {u : E} {a : A} (h : Table S u a) (x y : Bit) :
    factor (asSection h.1) (ofAdd x) (ofAdd y) = corner a x y := by
  apply (inj (S := S))
  apply mul_right_cancel (b := asSection h.1 (ofAdd x * ofAdd y))
  rw [← Arche.Sections.pair]
  exact h.2 x y

theorem miss : asSection initial.1 1 = 1 ∧
    factor (asSection initial.1) (ofAdd 1) (ofAdd 1) ≠ 0 ∧ Splits wheel := by
  refine ⟨rfl, ?_, repair.2.2.2.2.2.2⟩
  rw [readTable initial]
  decide

/-- Only the image of the kernel needs to be central. -/
theorem slide {S : Ext A E} (central : IsCentral S) (s : S.Section)
    (x : Multiplicative Bit) (a : A) : act s x a = a := by
  apply (inj (S := S))
  apply mul_right_cancel (b := s x)
  rw [← move]
  exact (central a (s x).toAdd).symm

theorem adjust {S : Ext A E} (central : IsCentral S) (s : S.Section) (hs : s 1 = 1) (b : A) :
    ∃ t : S.Section, t 1 = 1 ∧
      (∀ x, t (ofAdd x) = inc S (press b x) * s (ofAdd x)) ∧
      (∀ x y, factor t (ofAdd x) (ofAdd y) = factor s (ofAdd x) (ofAdd y) +
        (press b x + press b y - press b (x+y))) ∧
      factor t (ofAdd 1) (ofAdd 1) = factor s (ofAdd 1) (ofAdd 1) + (b+b) := by
  let c (x : Multiplicative Bit) := press b x.toAdd
  obtain ⟨t, ht, h⟩ := make s hs c rfl
  have rule (x y : Bit) : factor t (ofAdd x) (ofAdd y) = factor s (ofAdd x) (ofAdd y) +
      (press b x + press b y - press b (x+y)) := by
    rw [expand s t c h, slide central]
    rfl
  exact ⟨t, ht, fun x => h (ofAdd x), rule, by
    rw [rule, show (1 : Bit) + 1 = 0 by decide]
    simp [press]⟩

theorem fixed {B : Type*} [AddGroup B] {S : Ext Bit B} (central : IsCentral S)
    (s : S.Section) (hs : s 1 = 1) (b : Bit) :
    ∃ t : S.Section, t 1 = 1 ∧ t (ofAdd 1) = inc S b * s (ofAdd 1) ∧
      factor t (ofAdd 1) (ofAdd 1) = factor s (ofAdd 1) (ofAdd 1) := by
  obtain ⟨t, ht, h, _, eq⟩ := adjust central s hs b
  rw [show b + b = 0 from (by decide : ∀ x : Bit, x+x = 0) b, add_zero] at eq
  exact ⟨t, ht, h 1, eq⟩

theorem returnToDials :
    (∀ s : dial.Section, s 1 = 1 → ∀ b, ∃ t : dial.Section,
      t 1 = 1 ∧ t (ofAdd 1) = inc dial b * s (ofAdd 1) ∧
      factor t (ofAdd 1) (ofAdd 1) = factor s (ofAdd 1) (ofAdd 1)) ∧
    (∀ s : pair.Section, s 1 = 1 → ∀ b, ∃ t : pair.Section,
      t 1 = 1 ∧ t (ofAdd 1) = inc pair b * s (ofAdd 1) ∧
      factor t (ofAdd 1) (ofAdd 1) = factor s (ofAdd 1) (ofAdd 1)) ∧
    ∃ t : wheel.Section, t 1 = 1 ∧ t (ofAdd 1) = ofAdd 5 ∧
      factor t (ofAdd 1) (ofAdd 1) = (3 : ZMod 5) + 2 ∧
      factor t (ofAdd 1) (ofAdd 1) = 0 := by
  refine ⟨fixed chains.1.1, fixed chains.2.1, ?_⟩
  obtain ⟨t, ht, h, _, eq⟩ := adjust repair.1 (asSection initial.1) rfl 1
  rw [readTable initial] at eq
  exact ⟨t, ht, h 1, eq, eq.trans (by decide)⟩

end Arche.Carry
