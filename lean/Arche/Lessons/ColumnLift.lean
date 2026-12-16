import Arche.Lessons.Carry
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! A two-degree double complex. We use its four actual additive groups and
compute the maps on representatives. Only the connecting class in F¹
needs lifting. No general convergence or derived functor theorem is used. -/
namespace Arche.ColumnLift

abbrev Bit := ZMod 2
abbrev Dial := ZMod 4
abbrev Needle := ZMod 8
abbrev T1 := Bit × Dial      -- (0,1), (1,0)
abbrev T2 := Needle × Dial   -- (1,1), (2,0)

def across : Bit →+ Needle := AddMonoidHom.mk' (fun a => 4 * a.val) (by decide)
def up : Dial →+ Needle := AddMonoidHom.mk' (fun b => -(2 * b.val)) (by decide)

-- The horizontal and signed vertical arrows, extended by zero on T².
def h (x : T1 × T2) : T1 × T2 := (0, across x.1.1, x.1.2)
def v (x : T1 × T2) : T1 × T2 := (0, up x.1.2, 0)
def total (x : T1 × T2) := h x + v x

def D : T1 →+ T2 :=
  AddMonoidHom.mk' (fun x => (total (x, 0)).2) (by
    intro x y
    simp [total, h, v, add_add_add_comm])

-- Left of cut p all coordinates vanish. Negative cuts keep everything.
def input (p : ℕ) (x : T1) := (0 < p → x.1 = 0) ∧ (1 < p → x.2 = 0)
def output (p : ℕ) (x : T2) := (1 < p → x.1 = 0) ∧ (2 < p → x.2 = 0)

def Wiring :=
  (∀ x, h (h x) = 0 ∧ v (v x) = 0 ∧ h (v x) + v (h x) = 0 ∧
    total (total x) = 0) ∧
  (∀ a b, D (a,b) = (4 * (a.val : Needle) - 2 * (b.val : Needle), b)) ∧
  (∀ p x, input p x → output p (D x)) ∧ (∀ b, D (0,b) = (up b, b))

theorem wire : Wiring := by
  have two : ∀ x, h (h x) = 0 ∧ v (v x) = 0 ∧ h (v x) + v (h x) = 0 ∧
      total (total x) = 0 := by
    intro x
    simp [h, v, total]
  have arrows : ∀ a b, D (a,b) = (4 * (a.val : Needle) - 2 * (b.val : Needle), b) := by decide
  refine ⟨two, arrows, ?_, by decide⟩
  rintro p ⟨a,b⟩ ⟨ha,hb⟩
  constructor
  · intro hp
    rw [show (a,b) = (0 : T1) from Prod.ext (ha (by omega)) (hb hp), map_zero]
    rfl
  · intro hp
    rw [arrows]
    exact hb (by omega)

-- Surjective labels with exactly the prescribed kernel give the actual quotient map.
theorem labels {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (B : AddSubgroup X)
    (f : X →+ Y) (kernel : B = f.ker) (onto : Function.Surjective f) :
    ∃ e : (X ⧸ B) ≃+ Y, ∀ x : X, e x = f x := by
  subst B
  exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective f onto, fun _ => rfl⟩

def topBit : Needle →+ Bit := AddMonoidHom.mk' (fun c => c.val) (by decide)
def lowBit : Dial →+ Bit := AddMonoidHom.mk' (fun d => d.val) (by decide)

-- The only possible d₁ between nonzero entries. The class of any lift
-- (a,b) gives the same answer in column one.
def d₁ := topBit.comp across

theorem readings : (up 0, up 1, up 2, up 3) = (0,6,4,2) := by decide

theorem vertical :
    (∀ b, up b = 0 ↔ b = 0) ∧
    (∃ e : (Needle ⧸ up.range) ≃+ Bit, ∀ c : Needle, e c = (c.val : Bit)) ∧
    (∀ a b, topBit (D (a,b)).1 = d₁ a) ∧ ∀ x, d₁ x = 0 := by
  have even : ∀ c, (∃ b, up b = c) ↔ topBit c = 0 := by decide
  have onto : ∀ x, ∃ c, topBit c = x := by decide
  exact ⟨by decide, labels _ topBit (AddSubgroup.ext even) onto, by decide, by decide⟩

-- H²(F¹) = T² / D(0,C₄). A class at (0,1) connects to [D(a,0)].
-- Lift it through H²(F²) → H²(F¹). Projection from F² is the identity.
def firstBound : Dial →+ T2 :=
  AddMonoidHom.mk' (fun b => D (0,b)) (by
    intro x y
    simpa using map_add D ((0,x) : T1) (0,y))

-- Nonzero E₁ positions after the middle-column calculation in vertical.
-- A later page has support contained here.
def Live (p q : ℤ) := (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 1) ∨ (p = 2 ∧ q = 0)

def Candidates :=
    (∀ a b, topBit (D (a,b)).1 = d₁ a) ∧
    (∀ a b, (QuotientAddGroup.mk (D (a,b)) : T2 ⧸ firstBound.range) =
      QuotientAddGroup.mk (D (a,0))) ∧
    (∀ p q i j r : ℤ, Live p q → Live i j → 1 ≤ r → i = p + r → j = q + 1 - r →
      p = 0 ∧ q = 1 ∧ ((r = 1 ∧ i = 1 ∧ j = 1) ∨ (r = 2 ∧ i = 2 ∧ j = 0)))

theorem candidates : Candidates := by
  refine ⟨vertical.2.2.1, ?_, ?_⟩
  · intro a b
    rw [QuotientAddGroup.eq_iff_sub_mem, ← map_sub]
    exact ⟨b, by simp [firstBound]⟩
  · unfold Live
    intro p q i j r
    omega

def Lift (a : Bit) (w : Dial) : Prop :=
  (QuotientAddGroup.mk ((0,w) : T2) : T2 ⧸ firstBound.range) =
    QuotientAddGroup.mk (D (a,0))

theorem correction (a : Bit) (w : Dial) :
    Lift a w ↔ ∃ b, D (a,b) = (0,w) := by
  unfold Lift
  rw [QuotientAddGroup.eq_iff_sub_mem]
  change (∃ b, D (0,b) = (0,w) - D (a,0)) ↔ _
  apply exists_congr
  intro b
  rw [eq_sub_iff_add_eq, ← map_add]
  simp

def d₂ : Bit →+ Dial := AddMonoidHom.mk' (fun a => 2 * a.val) (by decide)

theorem liftRule (a : Bit) (w : Dial) : Lift a w ↔ w = d₂ a := by
  have cancel : ∀ a b, (D (a,b)).1 = 0 ↔ b = d₂ a := by decide
  rw [correction]
  constructor
  · rintro ⟨b,hb⟩
    have snd := congrArg Prod.snd hb
    rw [wire.2.1] at snd
    exact snd.symm.trans ((cancel a b).mp (congrArg Prod.fst hb))
  · rintro rfl
    exact ⟨d₂ a, Prod.ext ((cancel a _).mpr rfl) (by rw [wire.2.1])⟩

def Pages :=
    (∀ b, up b = 0 ↔ b = 0) ∧
    (∃ e : (Needle ⧸ up.range) ≃+ Bit, ∀ c : Needle, e c = (c.val : Bit)) ∧
    (∀ x, d₁ x = 0) ∧
    (∀ a w, Lift a w ↔ w = d₂ a) ∧
    d₂ 1 = 2 ∧ d₂ 1 ≠ 0 ∧ Function.Injective d₂ ∧
    (∃ e : (Dial ⧸ d₂.range) ≃+ Bit, ∀ d : Dial, e d = (d.val : Bit)) ∧
    (∀ p r : ℕ, 3 ≤ r → 2 < p + r) ∧ Candidates

theorem pages : Pages := by
  obtain ⟨bottom, top, _, first⟩ := vertical
  have distinct : ∀ x y, d₂ x = d₂ y → x = y := by decide
  have even : ∀ d, (∃ a, d₂ a = d) ↔ lowBit d = 0 := by decide
  have onto : ∀ x, ∃ d, lowBit d = x := by decide
  exact ⟨bottom, top, first, liftRule, rfl, by decide, fun {_ _} => distinct _ _,
    labels _ lowBit (AddSubgroup.ext even) onto, by omega, candidates⟩

-- Independent check in degrees 1 and 2. At the final term all pairs are cycles.
def label : T2 →+ Dial := AddMonoidHom.mk' (fun x => (x.1.val : Dial) + 2*x.2) (by
  have reduce : ∀ a b : Needle, ((a+b).val : Dial) = (a.val : Dial) + (b.val : Dial) := by decide
  rintro ⟨c,d⟩ ⟨e,f⟩
  simp [reduce, mul_add, add_add_add_comm])

theorem erase (c : Needle) (d : Dial) :
    (c,d) ∈ D.range ↔ label (c,d) = 0 := by
  have undo : ∀ c d, ((c,d) : T2) - D (0,d) = (c + 2 * (d.val : Needle),0) := by decide
  have mark : ∀ c d, (∃ a, across a = c + 2 * (d.val : Needle)) ↔ label (c,d) = 0 :=
    by decide
  rw [← mark]
  constructor
  · rintro ⟨⟨a,b⟩, hx⟩
    have second : b = d := by
      rw [wire.2.1] at hx
      exact congrArg Prod.snd hx
    subst b
    have e := undo c d
    rw [← hx, ← map_sub] at e
    refine ⟨a, ?_⟩
    simpa [D, h, total, v] using congrArg Prod.fst e
  · rintro ⟨a,hx⟩
    refine ⟨(a,d), ?_⟩
    have e : D (a,0) = ((c,d) : T2) - D (0,d) := by
      rw [undo, ← hx]
      simp [D, total, h, v]
    rw [eq_sub_iff_add_eq, ← map_add] at e
    simpa using e

def Cohomology :=
  (∀ x, D x = 0 ↔ x = 0) ∧
  ∃ e : (T2 ⧸ D.range) ≃+ Dial, ∀ c d, e ((c,d) : T2) = (c.val : Dial) + 2 * d

theorem cohomology : Cohomology := by
  have zero : ∀ x, D x = 0 ↔ x = 0 := by
    rintro ⟨a,b⟩
    constructor
    · intro h
      rw [wire.2.1] at h
      have hb : b = 0 := congrArg Prod.snd h
      subst b
      have ha : ∀ a : Bit, (4 * (a.val : Needle), (0 : Dial)) = (0 : T2) → a = 0 := by decide
      exact Prod.ext (ha a (by simpa using h)) rfl
    · rintro h
      rw [h, map_zero]
  have hits : ∀ d : Dial, label (d.val,0) = d := by decide
  obtain ⟨e,he⟩ := labels D.range label (AddSubgroup.ext fun ⟨c,d⟩ => erase c d)
    (fun d => ⟨_, hits d⟩)
  exact ⟨zero, e, fun c d => he (c,d)⟩

-- The image filtration in the coordinates proved by cohomology.
def Filtered (p : ℕ) (y : Dial) := ∃ x, output p x ∧ label x = y

def Comparison :=
    (∀ y, Filtered 1 y) ∧ (∀ y, Filtered 2 y ↔ lowBit y = 0) ∧
    (∀ y, Filtered 3 y ↔ y = 0) ∧
    (∀ d, label (0,d) = d₂ (lowBit d)) ∧
    (∀ c d, lowBit (label (c,d)) = topBit c) ∧
    (∃ e : (Dial ⧸ lowBit.ker) ≃+ Bit, ∀ d : Dial, e d = lowBit d) ∧
    (∀ y, (∃ x, d₂ x = y) ↔ lowBit y = 0) ∧ Function.Injective d₂

theorem compareLayers : Comparison := by
  have full : ∀ y : Dial, label (y.val,0) = y := by decide
  have twice : ∀ d, label (0,d) = d₂ (lowBit d) := by decide
  have even : ∀ y, (∃ x, d₂ x = y) ↔ lowBit y = 0 := by decide
  have onto : ∀ x, ∃ d, lowBit d = x := by decide
  refine ⟨fun y => ⟨_, by simp [output], full y⟩, ?_, ?_, twice, by decide,
    labels _ lowBit rfl onto, even, pages.2.2.2.2.2.2.1⟩
  · intro y
    rw [← even]
    constructor
    · rintro ⟨⟨c,d⟩,hc,rfl⟩
      have zero : c = 0 := hc.1 (by decide)
      subst c
      exact ⟨_, (twice d).symm⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨d,rfl⟩ := onto x
      exact ⟨(0,d), by simp [output], twice d⟩
  · intro y
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [show x = 0 from Prod.ext (hx.1 (by decide)) (hx.2 (by decide)), map_zero]
    · rintro rfl
      exact ⟨0, by simp [output], map_zero _⟩

-- Compare with the existing exact extensions in the two-switch reading.
open Arche.Carry (Lamps inclusion lamp dial pair)

def visible : Lamps →+ Bit := AddMonoidHom.snd _ _

def Ambiguity :=
    (∀ x, inclusion dial x = d₂ x) ∧ (∀ y, lamp dial y = lowBit y) ∧
    (∀ x, inclusion pair x = (x,0)) ∧ (∀ z, lamp pair z = z.2) ∧
    (∃ e : (Dial ⧸ lowBit.ker) ≃+ Bit, ∀ d : Dial, e d = lowBit d) ∧
    (∃ e : (Lamps ⧸ visible.ker) ≃+ Bit, ∀ z : Lamps, e z = z.2) ∧
    (∀ x y, d₂ x = d₂ y → x = y) ∧
    (∀ y, lowBit y = 0 ↔ ∃ x, d₂ x = y) ∧
    (∀ x y : Bit, ((x,0) : Lamps) = (y,0) → x = y) ∧
    (∀ z, visible z = 0 ↔ ∃ x, ((x,0) : Lamps) = z) ∧
    IsEmpty (Dial ≃+ Lamps)

theorem ambiguity : Ambiguity := by
  have hits : ∀ x, ∃ d, lowBit d = x := by decide
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, labels _ lowBit rfl hits,
    labels _ visible rfl (fun x => ⟨(0,x),rfl⟩), by decide, by decide, by decide, by decide,
    Carry.noProduct⟩

theorem pulse : Wiring ∧ Pages ∧ Cohomology ∧ Comparison ∧
    (∀ b, (D (1,b)).1 = 0 ↔ b = 2) ∧ (∀ b, D (1,b) ≠ 0) := by
  refine ⟨wire, pages, cohomology, compareLayers, by decide, fun b h => ?_⟩
  have bad : (1 : Bit) = 0 := congrArg Prod.fst ((cohomology.1 _).mp h)
  exact one_ne_zero bad

theorem lamps : Ambiguity ∧ Comparison ∧ label (1,0) = 1 ∧
    label (1,0) + label (1,0) = label (0,1) ∧ label (0,1) ≠ 0 :=
  ⟨ambiguity, compareLayers, by decide, by decide, by decide⟩


/-! IX.9.9. At (2,0), all cycles survive as cycles. On E₃ the denominator
inside the original dial is the range of d₂. At stage r ≥ 3 no class
can arrive: the source column 2-r is negative. Pulling the zero
subgroup of the current quotient back adds precisely the old kernel. -/

def incomingColumn (n : ℕ) : ℤ := 2 - (3 + n : ℕ)

theorem absent (n : ℕ) : incomingColumn n < 0 := by
  unfold incomingColumn
  omega

-- The zero group, forced by the missing source column.
def arrival (n : ℕ) (B : AddSubgroup Dial) (_ : incomingColumn n < 0) :
    ZMod 1 →+ (Dial ⧸ B) := 0

def later : ℕ → AddSubgroup Dial
  | 0 => d₂.range
  | n+1 => (arrival n (later n) (absent n)).range.comap (QuotientAddGroup.mk' (later n))

theorem unchanged (n : ℕ) : later n = d₂.range := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [later, arrival, AddMonoidHom.range_zero, AddMonoidHom.comap_bot, QuotientAddGroup.ker_mk', ih]

theorem outgoing (i j r : ℤ) (hr : j + 1 < r) : (i + r, j + 1 - r).2 < 0 := by
  change j + 1 - r < 0
  omega

theorem noDial : IsEmpty (Dial ≃+ (Dial ⧸ d₂.range)) := by
  obtain ⟨toBit,_⟩ := pages.2.2.2.2.2.2.2.1
  constructor
  intro e
  have twice : ∀ b : Bit, b + b = 0 := by decide
  apply Carry.dialDoubles.2.2.2
  apply (e.trans toBit).injective
  rw [← Carry.dialDoubles.1, map_add, twice, map_zero]

def Failure :=
    (∀ i j r : ℤ, j + 1 < r → (i + r, j + 1 - r).2 < 0) ∧
    ((0 : ℤ) + 2, (1 : ℤ) + 1 - 2) = (2,0) ∧ (2 : ℤ) > 0 + 1 ∧
    d₂ 1 ≠ 0 ∧
    (∀ n : ℕ, (3 + n : ℕ) > 2 ∧
      ∃ e : (Dial ⧸ later n) ≃+ Bit, ∀ d : Dial, e d = lowBit d) ∧
    IsEmpty (Dial ≃+ (Dial ⧸ d₂.range))

theorem early : Failure := by
  refine ⟨outgoing, by decide, by decide, pages.2.2.2.2.2.1, fun n => ⟨by omega, ?_⟩, noDial⟩
  rw [unchanged]
  exact pages.2.2.2.2.2.2.2.1

theorem deadline : Wiring ∧ Pages ∧ Failure := ⟨wire, pages, early⟩

end Arche.ColumnLift
