import Arche.Lessons.HyperbolicGroups.Space

/-!
Definition `grp.hyperbolic.boundary`: sequences that converge to infinity, their equivalence, and
the boundary as a type of classes. The two remarks of the definition are proved: nothing depends
on the base point, and a subsequence belongs to the same class.
-/

namespace Arche.Lessons.HyperbolicGroups.Boundary

open Arche.Lessons.HyperbolicGroups

variable {X : Type*} [MetricSpace X]

/-- `(x i | x j)_w → ∞` for `i, j → ∞`. -/
def ToInfinity (w : X) (x : ℕ → X) : Prop :=
  ∀ r : ℝ, ∃ n, ∀ i ≥ n, ∀ j ≥ n, r ≤ gp (x i) (x j) w

/-- `(x i | y i)_w → ∞` for `i → ∞`. -/
def Same (w : X) (x y : ℕ → X) : Prop :=
  ∀ r : ℝ, ∃ n, ∀ i ≥ n, r ≤ gp (x i) (y i) w

lemma gp_base (x y w v : X) : |gp x y w - gp x y v| ≤ dist w v := by
  unfold gp
  have a := dist_triangle_right x w v
  have b := dist_triangle x v w
  have c := dist_triangle_right y w v
  have d := dist_triangle y v w
  have e := dist_triangle x w v
  have f := dist_triangle y w v
  rw [dist_comm v w] at b d
  rw [abs_le]
  constructor <;> linarith

/-- The first notion does not depend on the base point. -/
lemma toInfinity_base (w v : X) {x : ℕ → X} (h : ToInfinity w x) : ToInfinity v x := fun r => by
  obtain ⟨n, hn⟩ := h (r + dist w v)
  exact ⟨n, fun i hi j hj => by
    linarith [hn i hi j hj, (abs_le.mp (gp_base (x i) (x j) w v)).2]⟩

/-- The second notion does not depend on the base point. -/
lemma same_base (w v : X) {x y : ℕ → X} (h : Same w x y) : Same v x y := fun r => by
  obtain ⟨n, hn⟩ := h (r + dist w v)
  exact ⟨n, fun i hi => by linarith [hn i hi, (abs_le.mp (gp_base (x i) (y i) w v)).2]⟩

/-- Equivalence of sequences that converge to infinity. -/
def setoid {δ : ℝ} (h : Hyp X δ) (w : X) : Setoid {x : ℕ → X // ToInfinity w x} where
  r x y := Same w x.1 y.1
  iseqv :=
    { refl := fun x r => (x.2 r).imp fun _ hn i hi => hn i hi i hi
      symm := fun k r => (k r).imp fun _ hn i hi => by rw [gp_comm]; exact hn i hi
      trans := fun {x y z} k l r => by
        obtain ⟨m, hm⟩ := k (r + δ)
        obtain ⟨n, hn⟩ := l (r + δ)
        refine ⟨max m n, fun i hi => ?_⟩
        have a := hm i ((le_max_left _ _).trans hi)
        have b := hn i ((le_max_right _ _).trans hi)
        linarith [h.2 (x.1 i) (z.1 i) (y.1 i) w, le_min a b] }

/-- The boundary `∂X`. -/
def Bdry {δ : ℝ} (h : Hyp X δ) (w : X) : Type _ := Quotient (setoid h w)

/-- The point of the boundary that a sequence defines. -/
def point {δ : ℝ} (h : Hyp X δ) (w : X) (x : ℕ → X) (hx : ToInfinity w x) : Bdry h w :=
  Quotient.mk (setoid h w) ⟨x, hx⟩

lemma point_eq {δ : ℝ} (h : Hyp X δ) (w : X) {x y : ℕ → X} (hx : ToInfinity w x)
    (hy : ToInfinity w y) : point h w x hx = point h w y hy ↔ Same w x y :=
  Quotient.eq (r := setoid h w)

lemma point_surj {δ : ℝ} (h : Hyp X δ) (w : X) (p : Bdry h w) :
    ∃ x hx, point h w x hx = p := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := Quotient.exists_rep p
  exact ⟨x, hx, rfl⟩

/-- A subsequence belongs to the same class. -/
lemma same_subsequence (w : X) {x : ℕ → X} (h : ToInfinity w x) {f : ℕ → ℕ} (hf : StrictMono f) :
    ToInfinity w (x ∘ f) ∧ Same w (x ∘ f) x :=
  ⟨fun r => (h r).imp fun _ hn i hi j hj =>
      hn _ (le_trans hi (hf.id_le i)) _ (le_trans hj (hf.id_le j)),
    fun r => (h r).imp fun _ hn i hi => hn _ (le_trans hi (hf.id_le i)) _ hi⟩

end Arche.Lessons.HyperbolicGroups.Boundary
