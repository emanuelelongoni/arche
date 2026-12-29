import Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.Shared

namespace Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.Counts
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.Shared
open scoped Classical
variable {a b c d m M x y z u v t : ℝ} {D E H : Finset ℝ} {f g : ℝ → ℝ}

/-! Step 2. Count the higher and lower neighbours of a cut point. -/

def num {α : Type} [Fintype α] (p : α → Prop) : ℕ := Fintype.card {u // p u}

lemma num_sum {α : Type} [Fintype α] (p : α → Prop) :
    num p = ∑ u, if p u then 1 else 0 := by
  simp [num, Fintype.card_subtype, Finset.sum_boole]

lemma num_ext {α : Type} [Fintype α] {p q : α → Prop} (h : ∀ u, p u ↔ q u) :
    num p = num q := by rw [show p = q from funext fun u => propext (h u)]

lemma num_split {α : Type} [Fintype α] (p q : α → Prop) (h : ∀ u, p u → q u → False) :
    num (fun u => p u ∨ q u) = num p + num q := by
  rw [num_sum, num_sum, num_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases a : p u
  · simp [a, show ¬ q u from h u a]
  · simp [a]

lemma num_zero {α : Type} [Fintype α] {p : α → Prop} (h : ∀ u, ¬p u) : num p = 0 := by
  rw [num_sum]; simp [h]

lemma num_one {α : Type} [Fintype α] {p : α → Prop} (u : α)
    (hu : p u) (h : ∀ v, p v → v = u) : num p = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨⟨u,hu⟩,fun v => Subtype.ext (h _ v.2)⟩

lemma forward (P : Mesh a b D) (hx : x ∈ D) :
    num (fun y : D => Next D x y) = if x = b then 0 else 1 := by
  split
  · next e =>
      subst x
      exact num_zero fun y k => k.lt.not_ge (P.inside y y.2).2
  · next e =>
      have lt := (P.inside x hx).2.lt_of_ne e
      obtain ⟨u,hu,m⟩ := (D.filter (x < ·)).exists_min_image id
        ⟨b,Finset.mem_filter.mpr ⟨P.hi,lt⟩⟩
      obtain ⟨hu,xu⟩ := Finset.mem_filter.mp hu
      have n : Next D x u := ⟨hx,hu,xu,fun z hz xz zu =>
        zu.not_ge (m _ (Finset.mem_filter.mpr ⟨hz,xz⟩))⟩
      exact num_one ⟨u,hu⟩ n (fun v hv => Subtype.ext (Next.unique hv n))

lemma backward (P : Mesh a b D) (hx : x ∈ D) :
    num (fun y : D => Next D y x) = if x = a then 0 else 1 := by
  split
  · next e =>
      subst x
      exact num_zero fun y k => k.lt.not_ge (P.inside y y.2).1
  · next e =>
      have lt := (P.inside x hx).1.lt_of_ne (Ne.symm e)
      obtain ⟨u,hu,m⟩ := (D.filter (· < x)).exists_max_image id
        ⟨a,Finset.mem_filter.mpr ⟨P.lo,lt⟩⟩
      obtain ⟨hu,ux⟩ := Finset.mem_filter.mp hu
      have n : Next D u x := ⟨hu,hx,ux,fun z hz uz zx =>
        uz.not_ge (m _ (Finset.mem_filter.mpr ⟨hz,zx⟩))⟩
      exact num_one ⟨u,hu⟩ n (fun v hv => Subtype.ext (Next.unique' hv n))

def side (D : Finset ℝ) (f : ℝ → ℝ) (r : ℝ → ℝ → Prop) (x : ℝ) :=
  num (fun y : D => Adj D x y ∧ r (f x) (f y))

def up (D : Finset ℝ) (f : ℝ → ℝ) (x : ℝ) := side D f (· < ·) x
def down (D : Finset ℝ) (f : ℝ → ℝ) (x : ℝ) := side D f (· > ·) x

theorem total (s : Refined a b f D H) (hx : x ∈ D) :
    up D f x + down D f x = (if x = b then 0 else 1) + (if x = a then 0 else 1) := by
  rw [← forward s.mesh hx, ← backward s.mesh hx, up, down, side, side, ← num_split,
    ← num_split]
  · apply num_ext
    intro y
    change (Adj D x y ∧ f x < f y ∨ Adj D x y ∧ f y < f x) ↔ Adj D x y
    rw [← and_or_left]
    exact and_iff_left_of_imp fun h => (s.adj h).ne.lt_or_gt
  · exact fun y k l => k.lt.not_ge l.lt.le
  · exact fun y k l => k.2.not_ge l.2.le

lemma bottom (s : Refined a b f D H) (hf : MapsTo f (Icc a b) (Icc m M)) (e : f x = m) :
    down D f x = 0 := by
  apply num_zero
  exact fun y h => h.2.not_ge (e.trans_le (hf (s.mesh.inside y y.2)).1)

lemma top (s : Refined a b f D H) (hf : MapsTo f (Icc a b) (Icc m M)) (e : f x = M) :
    up D f x = 0 := by
  apply num_zero
  exact fun y h => h.2.not_ge ((hf (s.mesh.inside y y.2)).2.trans_eq e.symm)
lemma interior {i j k l : ℕ} (a : i+j = 2) (b : k+l = 2) : ¬Odd (i*k + j*l) := by
  rw [Nat.odd_iff]
  have hi : i ≤ 2 := by omega
  have hj : j ≤ 2 := by omega
  interval_cases i <;> interval_cases j <;> omega

/-- At a visit to an extreme height both slopes have only one kind of
direction there, but there can be two pieces of that kind. -/
theorem ends (s : Refined a b f D H) (r : Refined c d g E H) (lt : m < M)
    (hf : MapsTo f (Icc a b) (Icc m M)) (hg : MapsTo g (Icc c d) (Icc m M))
    (fa : f a = m) (fb : f b = M) (gc : g c = m) (gd : g d = M)
    (hx : x ∈ D) (hy : y ∈ E) (eq : f x = g y) :
    Odd (up D f x * up E g y + down D f x * down E g y) ↔
      (x = a ∧ y = c) ∨ (x = b ∧ y = d) := by
  have h := total s hx
  have k := total r hy
  by_cases lo : f x = m
  · have ne : x ≠ b := fun e => lt.ne (lo.symm.trans ((congrArg f e).trans fb))
    have ne' : y ≠ d := fun e =>
      lt.ne (lo.symm.trans (eq.trans ((congrArg g e).trans gd)))
    simp only [bottom s hf lo, bottom r hg (eq.symm.trans lo), ne, ne',
      ↓reduceIte, add_zero, zero_mul] at h k ⊢
    rw [h,k]
    by_cases ex : x = a <;> by_cases ey : y = c <;> simp [ex,ey]; decide
  by_cases hi : f x = M
  · have ne : x ≠ a := fun e => lt.ne (((congrArg f e).trans fa).symm.trans hi)
    have ne' : y ≠ c := fun e =>
      lt.ne ((eq.trans ((congrArg g e).trans gc)).symm.trans hi)
    simp only [top s hf hi, top r hg (eq.symm.trans hi), ne, ne',
      ↓reduceIte, zero_add, zero_mul] at h k ⊢
    rw [h,k]
    by_cases ex : x = b <;> by_cases ey : y = d <;> simp [ex,ey]; decide
  have na : x ≠ a := fun e => lo ((congrArg f e).trans fa)
  have nb : x ≠ b := fun e => hi ((congrArg f e).trans fb)
  have nc : y ≠ c := fun e => lo (eq.trans ((congrArg g e).trans gc))
  have nd : y ≠ d := fun e => hi (eq.trans ((congrArg g e).trans gd))
  simp [na,nb,nc,nd] at h k ⊢
  simpa using interior h k

end
end Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.Counts
