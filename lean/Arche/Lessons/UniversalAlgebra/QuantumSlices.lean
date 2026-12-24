import Mathlib.Algebra.Field.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Sliced diagrams: maps and closed curves

The part "Read as a picture" of `ring.hopf.eg-quantum-sl-two`. A diagram is cut by horizontal lines
into slices. Each slice contains one cup, one cap or one crossing, and `i` vertical strands to the
left of it. A slice with a cup is read as the map `1 ⊗ ω ⊗ 1`, one with a cap as `1 ⊗ θ ⊗ 1`, and a
crossing as `σ` or `σ⁻¹`. A vector of the tensor power `V^{⊗n}` is given by its coordinates, a
function on words with `n` letters; the letter `false` stands for `v₁`, `true` for `v₂`. -/

namespace Arche.Lessons.UniversalAlgebra.QuantumSlices

/-- The slices. For a crossing `true` stands for `σ` and `false` for `σ⁻¹`. -/
inductive Slice
  | cup (i : ℕ)
  | cap (i : ℕ)
  | cross (s : Bool) (i : ℕ)

/-- The slices fit together and lead from `n` strands to `m` strands. The last slice is the head of
the list. -/
inductive Fits : List Slice → ℕ → ℕ → Prop
  | nil (n) : Fits [] n n
  | cup {D n m} (i) (h : Fits D n m) (hi : i ≤ m) : Fits (.cup i :: D) n (m + 2)
  | cap {D n m} (i) (h : Fits D n (m + 2)) (hi : i ≤ m) : Fits (.cap i :: D) n m
  | cross {D n m} (s i) (h : Fits D n m) (hi : i + 2 ≤ m) : Fits (.cross s i :: D) n m

/-! ## The value -/
section Value
variable {k : Type*} [Field k] (A : k)

/-- The coordinates of `ω = v₁₂ - A² v₂₁`. -/
def om : Bool → Bool → k
  | false, true => 1
  | true, false => -A ^ 2
  | _, _ => 0

/-- The values `θ(v₁₂) = -A⁻²`, `θ(v₂₁) = 1`, `θ(v₁₁) = θ(v₂₂) = 0`. -/
def th : Bool → Bool → k
  | false, true => -(A ^ 2)⁻¹
  | true, false => 1
  | _, _ => 0

/-- The number that a closed curve counts. -/
def δ : k := -A ^ 2 - (A ^ 2)⁻¹

/-- `1 ⊗ ω ⊗ 1` with `i` factors on the left. -/
def cupOp (i : ℕ) (f : List Bool → k) (w : List Bool) : k :=
  match w.drop i with
  | x :: y :: b => om A x y * f (w.take i ++ b)
  | _ => 0

/-- `1 ⊗ θ ⊗ 1` with `i` factors on the left. -/
def capOp (i : ℕ) (f : List Bool → k) (w : List Bool) : k :=
  ∑ x : Bool, ∑ y : Bool, th A x y * f (w.take i ++ x :: y :: w.drop i)

/-- The map of a slice; `σ = A + A⁻¹ U` and `σ⁻¹ = A⁻¹ + A U` with `U = ω θ`. -/
def sliceOp : Slice → (List Bool → k) → (List Bool → k)
  | .cup i, f => cupOp A i f
  | .cap i, f => capOp A i f
  | .cross true i, f => fun w => A * f w + A⁻¹ * cupOp A i (capOp A i f) w
  | .cross false i, f => fun w => A⁻¹ * f w + A * cupOp A i (capOp A i f) w

/-- The composition of the maps of the slices, applied to `1 ∈ k`. -/
def vec : List Slice → List Bool → k
  | [] => fun w => if w = [] then 1 else 0
  | s :: D => sliceOp A s (vec D)

/-- The number of a diagram without ends: a linear map `k → k`. -/
def value (D : List Slice) : k := vec A D []

lemma cup_app (f : List Bool → k) (a b : List Bool) (x y : Bool) :
    cupOp A a.length f (a ++ x :: y :: b) = om A x y * f (a ++ b) := by
  simp [cupOp]

lemma cap_app (f : List Bool → k) (a b : List Bool) :
    capOp A a.length f (a ++ b) = ∑ x : Bool, ∑ y : Bool, th A x y * f (a ++ x :: y :: b) := by
  simp [capOp]
end Value

/-! ## Closed curves -/

/-- What one sees below a horizontal line: for each end the number of the end with which it is
joined, and the number of the curves that are already closed. -/
structure Sight where
  mate : ℕ → ℕ
  loops : ℕ

/-- The new number of an end when two ends are inserted at `i` and `i + 1`. -/
def shift (i j : ℕ) : ℕ := if j < i then j else j + 2
/-- The new number of an end when `i` and `i + 1` are removed. -/
def unshift (i j : ℕ) : ℕ := if j < i then j else j - 2

/-- A cup adds two ends, joined with each other. -/
def Sight.cup (i : ℕ) (P : Sight) : Sight where
  mate j := if j = i then i + 1 else if j = i + 1 then i else shift i (P.mate (unshift i j))
  loops := P.loops

/-- A cap joins the ends `i` and `i + 1`. If they belong to one curve, it is closed now; otherwise
the two ends with which they were joined are now joined with each other. -/
def Sight.cap (i : ℕ) (P : Sight) : Sight where
  mate j :=
    let m := P.mate (shift i j)
    unshift i (if m = i then P.mate (i + 1) else if m = i + 1 then P.mate i else m)
  loops := if P.mate i = i + 1 then P.loops + 1 else P.loops

/-- Diagrams without crossings. -/
inductive Arc
  | cup (i : ℕ)
  | cap (i : ℕ)

def Arc.slice : Arc → Slice
  | .cup i => .cup i
  | .cap i => .cap i

/-- Follow the curves from slice to slice. -/
def sight : List Arc → Sight
  | [] => ⟨id, 0⟩
  | .cup i :: D => (sight D).cup i
  | .cap i :: D => (sight D).cap i

/-- The number `|s|` of the closed curves of a diagram without crossings and without ends. -/
def curves (D : List Arc) : ℕ := (sight D).loops

/-! ## Diagrams without crossings -/

/-- The word contains only cups. -/
inductive Cups : List Arc → ℕ → Prop
  | nil : Cups [] 0
  | cup {D m} (i) (h : Cups D m) (hi : i ≤ m) : Cups (.cup i :: D) (m + 2)

/-- No end is joined with itself. -/
lemma Cups.mate_ne {D : List Arc} {m : ℕ} (h : Cups D m) : ∀ j < m, (sight D).mate j ≠ j := by
  induction h with
  | nil => intro j hj; omega
  | @cup D m i _ hi ih =>
    intro j hj
    simp only [sight, Sight.cup, shift, unshift]
    split_ifs with h1 h2 h3 h4 h4
    · omega
    · omega
    · have := ih j (by omega); omega
    · have := ih j (by omega); omega
    · omega
    · have := ih (j - 2) (by omega); omega

/-- A cap over its own cup is a circle. -/
lemma sight_circle (i : ℕ) (P : Sight) : (P.cup i).cap i = ⟨P.mate, P.loops + 1⟩ := by
  simp only [Sight.cup, Sight.cap, Sight.mk.injEq, ite_true, and_true]
  funext j
  simp only [shift, unshift]
  grind

/-- A strand with a bend can be pulled straight. -/
lemma sight_right (i : ℕ) (P : Sight) (h : P.mate i ≠ i) : (P.cup i).cap (i + 1) = P := by
  obtain ⟨m, l⟩ := P
  simp only [Sight.cup, Sight.cap, Sight.mk.injEq] at h ⊢
  constructor
  · funext j
    simp only [shift, unshift]
    grind
  · grind

lemma sight_left (i : ℕ) (P : Sight) (h : P.mate i ≠ i) : (P.cup (i + 1)).cap i = P := by
  obtain ⟨m, l⟩ := P
  simp only [Sight.cup, Sight.cap, Sight.mk.injEq] at h ⊢
  constructor
  · funext j
    simp only [shift, unshift]
    grind
  · simp only [shift, unshift]
    grind

/-- Joining is mutual. -/
lemma cup_mutual (i : ℕ) (P : Sight) (h : ∀ x, P.mate (P.mate x) = x) (x : ℕ) :
    (P.cup i).mate ((P.cup i).mate x) = x := by
  obtain ⟨m, l⟩ := P
  simp only at h
  simp only [Sight.cup, shift, unshift]
  have := h (if x < i then x else x - 2)
  grind

lemma Cups.mutual {D : List Arc} {m : ℕ} (h : Cups D m) :
    ∀ x, (sight D).mate ((sight D).mate x) = x := by
  induction h with
  | nil => exact fun _ => rfl
  | cup i _ _ ih => exact cup_mutual i _ ih

/-- A cap and a cup far from each other can be exchanged. -/
lemma sight_far (i j : ℕ) (hj : i ≤ j) (P : Sight) (h : ∀ x, P.mate (P.mate x) = x)
    (n1 : P.mate j ≠ j) (n2 : P.mate (j + 1) ≠ j + 1) :
    (P.cup i).cap (j + 2) = (P.cap j).cup i := by
  obtain ⟨m, l⟩ := P
  simp only [Sight.cup, Sight.cap, Sight.mk.injEq] at h n1 n2 ⊢
  constructor
  · funext x
    have h1 := h j
    have h2 := h (j + 1)
    have h3 := h (if x < i then (if x < j then x else x + 2) else if x - 2 < j then x - 2 else x)
    simp only [shift, unshift]
    grind
  · simp only [shift, unshift]
    grind

lemma sight_far' (i j : ℕ) (hj : j ≤ i) (P : Sight) (h : ∀ x, P.mate (P.mate x) = x)
    (n1 : P.mate j ≠ j) (n2 : P.mate (j + 1) ≠ j + 1) :
    (P.cup (i + 2)).cap j = (P.cap j).cup i := by
  obtain ⟨m, l⟩ := P
  simp only [Sight.cup, Sight.cap, Sight.mk.injEq] at h n1 n2 ⊢
  constructor
  · funext x
    have h1 := h j
    have h2 := h (j + 1)
    have h3 := h (if x < i then (if x < j then x else x + 2) else if x - 2 < j then x - 2 else x)
    simp only [shift, unshift]
    grind
  · simp only [shift, unshift]
    grind

section Reduce
variable {k : Type*} [Field k] {A : k}

/-- A circle counts `δ = θ(ω)`. -/
lemma op_circle (f : List Bool → k) (i : ℕ) (w : List Bool) (hi : i ≤ w.length) :
    capOp A i (cupOp A i f) w = δ A * f w := by
  obtain ⟨a, b, rfl, rfl⟩ : ∃ a b, w = a ++ b ∧ a.length = i :=
    ⟨w.take i, w.drop i, (List.take_append_drop i w).symm, by simpa using hi⟩
  simp only [cap_app, cup_app, Fintype.sum_bool, om, th, δ]
  ring

/-- The two equations for a bend. -/
lemma op_right (hA : A ≠ 0) (f : List Bool → k) (i : ℕ) (w : List Bool) (hi : i < w.length) :
    capOp A (i + 1) (cupOp A i f) w = f w := by
  obtain ⟨a, z, b, rfl, rfl⟩ : ∃ a z b, w = a ++ z :: b ∧ a.length = i :=
    ⟨w.take i, w[i], w.drop (i + 1), by simp, by simpa using hi.le⟩
  have e : ∀ g, capOp A (a.length + 1) g (a ++ z :: b) =
      ∑ x : Bool, ∑ y : Bool, th A x y * g (a ++ z :: x :: y :: b) := by
    intro g
    simpa using cap_app A g (a ++ [z]) b
  rw [e]
  simp only [cup_app, Fintype.sum_bool, om, th]
  cases z <;> simp [hA]

lemma op_left (hA : A ≠ 0) (f : List Bool → k) (i : ℕ) (w : List Bool) (hi : i < w.length) :
    capOp A i (cupOp A (i + 1) f) w = f w := by
  obtain ⟨a, z, b, rfl, rfl⟩ : ∃ a z b, w = a ++ z :: b ∧ a.length = i :=
    ⟨w.take i, w[i], w.drop (i + 1), by simp, by simpa using hi.le⟩
  have e : ∀ x y, cupOp A (a.length + 1) f (a ++ x :: y :: z :: b) = om A y z * f (a ++ x :: b) := by
    intro x y
    simpa using cup_app A f (a ++ [x]) b y z
  rw [cap_app]
  simp only [e, Fintype.sum_bool, om, th]
  cases z <;> simp [hA]

/-- Slices far from each other can be exchanged. -/
lemma op_far (f : List Bool → k) (i j : ℕ) (hj : i ≤ j) (w : List Bool) (hw : j + 2 ≤ w.length) :
    capOp A (j + 2) (cupOp A i f) w = cupOp A i (capOp A j f) w := by
  obtain ⟨a, x, y, c, b, rfl, rfl, rfl⟩ : ∃ a x y c b, w = a ++ x :: y :: (c ++ b) ∧ a.length = i ∧
      a.length + c.length = j := by
    refine ⟨w.take i, w[i], w[i + 1], (w.drop (i + 2)).take (j - i), (w.drop (i + 2)).drop (j - i),
      ?_, ?_, ?_⟩
    · rw [List.take_append_drop, List.getElem_cons_drop, List.getElem_cons_drop, List.take_append_drop]
    · simp; omega
    · simp; omega
  have e : ∀ g, capOp A (a.length + c.length + 2) g (a ++ x :: y :: (c ++ b)) =
      ∑ u : Bool, ∑ v : Bool, th A u v * g (a ++ x :: y :: (c ++ u :: v :: b)) := by
    intro g
    have := cap_app A g (a ++ x :: y :: c) b
    simpa [Nat.add_assoc] using this
  have e' : capOp A (a.length + c.length) f (a ++ (c ++ b)) =
      ∑ u : Bool, ∑ v : Bool, th A u v * f (a ++ (c ++ u :: v :: b)) := by
    simpa using cap_app A f (a ++ c) b
  rw [e, cup_app, e']
  simp only [cup_app, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

lemma op_far' (f : List Bool → k) (i j : ℕ) (hj : j ≤ i) (w : List Bool) (hw : i + 2 ≤ w.length) :
    capOp A j (cupOp A (i + 2) f) w = cupOp A i (capOp A j f) w := by
  obtain ⟨a, c, x, y, b, rfl, rfl, rfl⟩ : ∃ a c x y b, w = a ++ (c ++ x :: y :: b) ∧ a.length = j ∧
      a.length + c.length = i := by
    refine ⟨w.take j, (w.drop j).take (i - j), w[i], w[i + 1], w.drop (i + 2), ?_, ?_, ?_⟩
    · rw [List.getElem_cons_drop, List.getElem_cons_drop]
      conv_lhs => rw [← List.take_append_drop j w, ← List.take_append_drop (i - j) (w.drop j),
        List.drop_drop, show j + (i - j) = i by omega]
    · simp; omega
    · simp; omega
  have e : ∀ u v, cupOp A (a.length + c.length + 2) f (a ++ u :: v :: (c ++ x :: y :: b)) =
      om A x y * f (a ++ u :: v :: (c ++ b)) := by
    intro u v
    have := cup_app A f (a ++ u :: v :: c) b x y
    simpa [Nat.add_assoc] using this
  have e' : ∀ g, cupOp A (a.length + c.length) g (a ++ (c ++ x :: y :: b)) =
      om A x y * g (a ++ (c ++ b)) := by
    intro g
    simpa using cup_app A g (a ++ c) b x y
  rw [cap_app, e', cap_app]
  simp only [e, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
end Reduce

end Arche.Lessons.UniversalAlgebra.QuantumSlices
