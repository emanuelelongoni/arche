import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic.Group

/-!
# The steps of a section

The definitions of `grp.repairs.steps`. `N` is any normal subgroup of any group `G`, the index set `J`
is any type, `t : J → G ⧸ N` and `u : J → G` are functions. A word is a list of pairs `(j, ε)` as for
free groups in Mathlib: `(j, true)` is the letter `t_j` and `(j, false)` is the letter `t_j⁻¹`.
That the `t_j` generate the quotient and that `u_j` lies over `t_j` are hypotheses of the lemmas that
need them.
-/

namespace Arche.Lessons.Repairs.Basic

variable {G : Type*} [Group G] {N : Subgroup G} [N.Normal] {J : Type*}

/-- `s` is a normalised section of the projection `G → G ⧸ N`. -/
structure IsSection (s : G ⧸ N → G) : Prop where
  over : ∀ x, (s x : G ⧸ N) = x
  one : s 1 = 1

/-- The step `d_j(x) = s(x) u_j s(x t_j)⁻¹` of `s` at `x` along `t_j`. -/
def step (s : G ⧸ N → G) (t : J → G ⧸ N) (u : J → G) (j : J) (x : G ⧸ N) : G :=
  s x * u j * (s (x * t j))⁻¹

/-- The letter `(j, ε)` read with the elements `f_j`: `f_j` or its inverse. -/
def letter {H : Type*} [Group H] (f : J → H) : J × Bool → H
  | (j, true) => f j
  | (j, false) => (f j)⁻¹

/-- The product `f_{j₁}^{ε₁} ⋯ f_{jₖ}^{εₖ}` along a word: its value for `f = t`, and the product of
the lifts for `f = u`. -/
def value {H : Type*} [Group H] (f : J → H) (w : List (J × Bool)) : H := (w.map (letter f)).prod

/-- The place `x_i` that is reached from `1` after the first `i` letters. -/
def place (t : J → G ⧸ N) (w : List (J × Bool)) (i : ℕ) : G ⧸ N := value t (w.take i)

/-- The factor `δ` of one letter that is read at the place `x`: for `t_j` it is `d_j(x)`, and for
`t_j⁻¹` it is `d_j(y)⁻¹`, where `y = x t_j⁻¹` is the next place. -/
def factor (s : G ⧸ N → G) (t : J → G ⧸ N) (u : J → G) (x : G ⧸ N) : J × Bool → G
  | (j, true) => step s t u j x
  | (j, false) => (step s t u j (x * (t j)⁻¹))⁻¹

/-- The product of the factors along a word that is read from the place `x`. -/
def totalFrom (s : G ⧸ N → G) (t : J → G ⧸ N) (u : J → G) : G ⧸ N → List (J × Bool) → G
  | _, [] => 1
  | x, l :: w => factor s t u x l * totalFrom s t u (x * letter t l) w

/-- The total `δ₁ δ₂ ⋯ δₖ` of the steps along a word, read from the place `1`. -/
def total (s : G ⧸ N → G) (t : J → G ⧸ N) (u : J → G) (w : List (J × Bool)) : G :=
  totalFrom s t u 1 w

/-- A word is closed if its value in the quotient is `1`. -/
def Closed (t : J → G ⧸ N) (w : List (J × Bool)) : Prop := value t w = 1

section values
variable {H : Type*} [Group H] (f : J → H)

@[simp] theorem value_nil : value f [] = 1 := rfl

@[simp] theorem value_cons (l : J × Bool) (w : List (J × Bool)) :
    value f (l :: w) = letter f l * value f w := by simp [value]

@[simp] theorem value_append (v w : List (J × Bool)) :
    value f (v ++ w) = value f v * value f w := by simp [value]

/-- The value of a word is the image of the word under the homomorphism of the free group. -/
theorem value_eq_lift (w : List (J × Bool)) : value f w = FreeGroup.lift f (FreeGroup.mk w) := by
  rw [FreeGroup.lift_mk, value]
  congr 2
  funext ⟨j, b⟩
  cases b <;> rfl

/-- The inverse of a word has the inverse value. -/
theorem value_invRev (w : List (J × Bool)) :
    value f (FreeGroup.invRev w) = (value f w)⁻¹ := by
  rw [value_eq_lift, value_eq_lift, ← map_inv, FreeGroup.inv_mk]

/-- A homomorphism may be applied letter by letter. -/
theorem map_value {K : Type*} [Group K] (φ : H →* K) (w : List (J × Bool)) :
    φ (value f w) = value (fun j => φ (f j)) w := by
  induction w with
  | nil => simp
  | cons l w ih =>
    obtain ⟨j, b⟩ := l
    cases b <;> simp [ih, letter]

/-- If the `f_j` generate, every element is the value of a word. -/
theorem exists_word (hf : Subgroup.closure (Set.range f) = ⊤) (x : H) :
    ∃ w : List (J × Bool), value f w = x := by
  have hx : x ∈ (FreeGroup.lift f).range := by
    rw [FreeGroup.range_lift_eq_closure, hf]; trivial
  obtain ⟨g, hg⟩ := hx
  obtain ⟨w, rfl⟩ := Quot.exists_rep g
  exact ⟨w, (value_eq_lift f w).trans hg⟩

end values

variable {s : G ⧸ N → G} {t : J → G ⧸ N} {u : J → G}

/-- The step lies in `N`, because the projection sends it to `x t_j (x t_j)⁻¹ = 1`. -/
theorem step_mem (hs : IsSection s) (hu : ∀ j, (u j : G ⧸ N) = t j) (j : J) (x : G ⧸ N) :
    step s t u j x ∈ N := by
  rw [← QuotientGroup.eq_one_iff, step, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
    QuotientGroup.mk_inv, hs.over, hs.over, hu, mul_inv_cancel]

/-- A step is `1` if and only if `s(x t_j) = s(x) u_j`. -/
theorem step_eq_one_iff (j : J) (x : G ⧸ N) :
    step s t u j x = 1 ↔ s (x * t j) = s x * u j := by
  rw [step, mul_inv_eq_one, eq_comm]

/-- The definition of a step, solved for the product: `s(x) u_j = d_j(x) s(x t_j)`. -/
theorem mul_lift (j : J) (x : G ⧸ N) : s x * u j = step s t u j x * s (x * t j) := by
  simp [step]

/-- The places follow each other: `x₀ = 1` and `x_{i+1} = x_i t_j^ε` for the letter `(j, ε)`. -/
theorem place_succ (w : List (J × Bool)) (i : ℕ) (h : i < w.length) :
    place t w 0 = 1 ∧ place t w (i + 1) = place t w i * letter t w[i] := by
  refine ⟨by simp [place], ?_⟩
  rw [place, place, List.take_add_one, List.getElem?_eq_getElem h, value_append]
  simp

/-- One more letter gives one more factor on the right, taken at the place that was reached. -/
theorem totalFrom_append (x : G ⧸ N) (w : List (J × Bool)) (l : J × Bool) :
    totalFrom s t u x (w ++ [l]) = totalFrom s t u x w * factor s t u (x * value t w) l := by
  induction w generalizing x with
  | nil => simp [totalFrom]
  | cons a w ih => simp [totalFrom, ih, mul_assoc]

@[simp] theorem total_nil : total s t u [] = 1 := rfl

theorem total_append (w : List (J × Bool)) (l : J × Bool) :
    total s t u (w ++ [l]) = total s t u w * factor s t u (value t w) l := by
  rw [total, totalFrom_append, one_mul, total]

end Arche.Lessons.Repairs.Basic
