import Arche.Drills.Perms

set_option autoImplicit false

/-!
The family `same`: is `aH = bH`? The rows, and the theorem that their keys are right.
-/

namespace Arche.Drills.Same

open Equiv

/-- What a row speaks of: a group, a subgroup of it as a list, and two elements. -/
structure Case where
  W : World
  H : List (Perm (Fin W.n))
  a : Perm (Fin W.n)
  b : Perm (Fin W.n)

/-- The subgroups other than `{e}` and the group. -/
def middle (W : World) : List (List (Perm (Fin W.n))) :=
  W.subs.filter fun l => decide (l.length ≠ 1 ∧ l.length ≠ W.elems.length)

/-- The elements `b` that are asked about beside `a`: in `A₄` those listed after `a`. -/
def partners (W : World) (a : Perm (Fin W.n)) : List (Perm (Fin W.n)) :=
  W.elems.filter fun b => decide
    (b ≠ a ∧ (W.key = "A4" → W.elems.idxOf a < W.elems.idxOf b))

def cases : List Case :=
  worlds.flatMap fun W => (middle W).flatMap fun H =>
    (W.elems.filter fun a => decide (a ≠ 1)).flatMap fun a =>
      (partners W a).map fun b => ⟨W, H, a, b⟩

/-- The key: is `a⁻¹b` in `H`? -/
def key (c : Case) : Bool := decide (c.a⁻¹ * c.b ∈ c.H)

/-- The test on the other side: is `ab⁻¹` in `H`? -/
def other (c : Case) : Bool := decide (c.a * c.b⁻¹ ∈ c.H)

def variant (c : Case) : String :=
  match key c, other c with
  | true, true => "yes"
  | false, false => "no"
  | true, false => "yes-other"
  | false, true => "no-other"

def row (c : Case) : Row where
  case := c.W.key ++ ":" ++ c.W.codes c.H ++ ":" ++ c.W.code c.a ++ ":" ++ c.W.code c.b
  world := c.W.key
  variant := variant c
  slots := [("G", c.W.tex), ("H", c.W.names c.H), ("a", c.W.name c.a), ("b", c.W.name c.b),
    ("p", c.W.name (c.a⁻¹ * c.b)), ("q", c.W.name (c.a * c.b⁻¹))]
  answer := .bool (key c)

def rows : List Row := cases.map row

def print : IO Unit := printRows rows

/-- `aH = bH` exactly when `a⁻¹b ∈ H`, in every group. -/
theorem left_iff {G : Type*} [Group G] (H : Subgroup G) (a b : G) :
    leftCoset a H = leftCoset b H ↔ a⁻¹ * b ∈ H := by
  constructor
  · intro e
    have hb : b ∈ leftCoset a H := e ▸ ⟨1, H.one_mem, (mul_one b).symm⟩
    obtain ⟨h, hh, rfl⟩ := hb
    simpa using hh
  · intro m
    ext x
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨(a⁻¹ * b)⁻¹ * h, H.mul_mem (H.inv_mem m) hh, by group⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨a⁻¹ * b * h, H.mul_mem m hh, by group⟩

/-- `Ha = Hb` exactly when `ab⁻¹ ∈ H`, in every group. -/
theorem right_iff {G : Type*} [Group G] (H : Subgroup G) (a b : G) :
    rightCoset H a = rightCoset H b ↔ a * b⁻¹ ∈ H := by
  constructor
  · intro e
    have ha : a ∈ rightCoset H b := e ▸ ⟨1, H.one_mem, (one_mul a).symm⟩
    obtain ⟨h, hh, rfl⟩ := ha
    simpa using hh
  · intro m
    ext x
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨h * (a * b⁻¹), H.mul_mem hh m, by group⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨h * (a * b⁻¹)⁻¹, H.mul_mem hh (H.inv_mem m), by group⟩

/-- What is true of a case: `H` is a subgroup of the group, neither `{e}` nor everything, `a` and
`b` are different elements of the group and `a ≠ e`, the key says whether `aH = bH`, and the other
test says whether `Ha = Hb`. -/
def Right (c : Case) : Prop :=
  c.W ∈ worlds ∧ c.a ∈ c.W.elems ∧ c.b ∈ c.W.elems ∧ c.a ≠ 1 ∧ c.b ≠ c.a ∧
  c.H.length ≠ 1 ∧ c.H.length ≠ c.W.elems.length ∧ c.H ⊆ c.W.elems ∧
  ∃ H : Subgroup (Perm (Fin c.W.n)), (∀ x, x ∈ H ↔ x ∈ c.H) ∧
    (key c = true ↔ leftCoset c.a H = leftCoset c.b H) ∧
    (other c = true ↔ rightCoset H c.a = rightCoset H c.b)

theorem right_of_mem : ∀ c ∈ cases, Right c := by
  intro c hc
  simp only [cases, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨W, hW, l, hl, a, ha, b, hb, rfl⟩ := hc
  obtain ⟨hl, hlen⟩ := List.mem_filter.1 hl
  obtain ⟨ha, ha1⟩ := List.mem_filter.1 ha
  obtain ⟨hb, hba⟩ := List.mem_filter.1 hb
  have hlen := of_decide_eq_true hlen
  obtain ⟨hcl, hsub⟩ := closed_subs W hW l hl
  refine ⟨hW, ha, hb, of_decide_eq_true ha1, (of_decide_eq_true hba).1, hlen.1, hlen.2, hsub,
    hcl.subgroup, hcl.mem, ?_, ?_⟩
  · rw [left_iff, hcl.mem]; exact decide_eq_true_iff
  · rw [right_iff, hcl.mem]; exact decide_eq_true_iff

/-- Certificate for the family `same`: the rule in every group, and every row is made from a case
to which the rule has been applied. -/
theorem certificate :
    (∀ {G : Type*} [Group G] (H : Subgroup G) (a b : G),
      (leftCoset a H = leftCoset b H ↔ a⁻¹ * b ∈ H) ∧
      (rightCoset H a = rightCoset H b ↔ a * b⁻¹ ∈ H)) ∧
    ∀ r ∈ rows, ∃ c ∈ cases, r = row c ∧ Right c ∧ r.answer = .bool (key c) ∧
      (r.variant = "yes" ↔ key c = true ∧ other c = true) ∧
      (r.variant = "no" ↔ key c = false ∧ other c = false) ∧
      (r.variant = "yes-other" ↔ key c = true ∧ other c = false) ∧
      (r.variant = "no-other" ↔ key c = false ∧ other c = true) := by
  refine ⟨fun H a b => ⟨left_iff H a b, right_iff H a b⟩, fun r hr => ?_⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hr
  refine ⟨c, hc, rfl, right_of_mem c hc, rfl, ?_⟩
  simp only [row, variant]
  cases key c <;> cases other c <;> decide

end Arche.Drills.Same
