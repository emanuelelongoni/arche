import Arche.Lessons.First.L2Nearest.PseudoInverse
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.MissedPoints

/-!
Certificates for the drills of `library/drills/dev.lin.nearest.best.three-points.yaml`.

A column of length `n` is a function `Fin n → ℝ`, its usual length is `len`, `A *ᵥ x` is the product `Ax`,
and `v ⬝ᵥ w` is the usual product of two columns. The coordinate `x₁` is `x 0`.
-/

open Matrix

variable {m n : ℕ}

/-! ### The best and the shortest -/

/-- The usual length of a column, the norm of `EuclideanSpace`. -/
noncomputable def len (v : Fin n → ℝ) : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖

/-- `x` is best: `‖Ax - b‖` is least. -/
def Best (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ y, len (A *ᵥ x - b) ≤ len (A *ᵥ y - b)

/-- `x` is best, and every other best column is longer. -/
def ShortestBest (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) : Prop :=
  Best A b x ∧ ∀ y, Best A b y → y ≠ x → len x < len y

/-- `X` sends each `b` to the shortest of all best `x`. -/
def Sends (A : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∀ b, ShortestBest A b (X *ᵥ b)

/-- The square of the length is the sum of the squares. -/
theorem len_sq (v : Fin n → ℝ) : len v ^ 2 = ∑ i, v i ^ 2 := by
  simp [len, EuclideanSpace.norm_sq_eq]

theorem len_sq' (v : Fin n → ℝ) : len v ^ 2 = v ⬝ᵥ v := by
  rw [len_sq]; simp [dotProduct, sq]

theorem len_le (v : Fin n → ℝ) (w : Fin m → ℝ) : len v ≤ len w ↔ v ⬝ᵥ v ≤ w ⬝ᵥ w := by
  rw [← len_sq', ← len_sq']
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).symm

theorem dot_self_nonneg (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v := by rw [← len_sq']; positivity

/-- The product with `Ah` can be moved to the other side. -/
theorem dot_mul (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) (h : Fin n → ℝ) :
    r ⬝ᵥ A *ᵥ h = (Aᵀ *ᵥ r) ⬝ᵥ h := by
  rw [dotProduct_mulVec, mulVec_transpose]

/-- The error at `x + h`. -/
theorem error_add (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x h : Fin n → ℝ) :
    (A *ᵥ (x + h) - b) ⬝ᵥ (A *ᵥ (x + h) - b) = (A *ᵥ x - b) ⬝ᵥ (A *ᵥ x - b) +
      2 * ((Aᵀ *ᵥ (A *ᵥ x - b)) ⬝ᵥ h) + (A *ᵥ h) ⬝ᵥ (A *ᵥ h) := by
  have e : A *ᵥ (x + h) - b = (A *ᵥ x - b) + A *ᵥ h := by rw [mulVec_add]; abel
  rw [e, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (A *ᵥ h) (A *ᵥ x - b),
    dot_mul A (A *ᵥ x - b) h]
  ring

/-- `x` is best exactly if the errors are perpendicular to each column of `A`. -/
theorem best_iff (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) :
    Best A b x ↔ ∀ j, A.col j ⬝ᵥ (A *ᵥ x - b) = 0 := by
  have cols : (∀ j, A.col j ⬝ᵥ (A *ᵥ x - b) = 0) ↔ Aᵀ *ᵥ (A *ᵥ x - b) = 0 :=
    ⟨fun h => funext h, fun h j => congrFun h j⟩
  rw [cols]
  constructor
  · intro h
    set g := Aᵀ *ᵥ (A *ᵥ x - b) with hg
    rw [← dotProduct_self_eq_zero]
    set N := (A *ᵥ g) ⬝ᵥ (A *ᵥ g) with hN
    have N0 : 0 ≤ N := dot_self_nonneg _
    have key : ∀ t : ℝ, 0 ≤ 2 * (t * (g ⬝ᵥ g)) + t * (t * N) := fun t => by
      have := (len_le _ _).1 (h (x + t • g))
      rw [error_add, ← hg, mulVec_smul, dotProduct_smul, dotProduct_smul, smul_dotProduct, ← hN] at this
      simp only [smul_eq_mul] at this
      linarith
    have k := key (-(g ⬝ᵥ g) / (N + 1))
    have p : (0 : ℝ) < N + 1 := by linarith
    have e : 2 * (-(g ⬝ᵥ g) / (N + 1) * (g ⬝ᵥ g)) + -(g ⬝ᵥ g) / (N + 1) * (-(g ⬝ᵥ g) / (N + 1) * N) =
        -((g ⬝ᵥ g) ^ 2 * (N + 2)) / (N + 1) ^ 2 := by field_simp; ring
    rw [e, le_div_iff₀ (by positivity), zero_mul] at k
    have : (g ⬝ᵥ g) ^ 2 = 0 := by nlinarith [sq_nonneg (g ⬝ᵥ g)]
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  · intro h y
    rw [len_le]
    have := error_add A b x (y - x)
    rw [add_sub_cancel, h, zero_dotProduct] at this
    linarith [dot_self_nonneg (A *ᵥ (y - x))]

/-- `x` and `x + h` are equally good if `Ah = 0`. -/
theorem best_add {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x h : Fin n → ℝ} (hh : A *ᵥ h = 0) :
    Best A b (x + h) ↔ Best A b x := by
  simp only [Best, mulVec_add, hh, add_zero]

/-- Two best columns have the same value. -/
theorem best_same {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x y : Fin n → ℝ}
    (hx : Best A b x) (hy : Best A b y) : A *ᵥ (y - x) = 0 := by
  have h : Aᵀ *ᵥ (A *ᵥ x - b) = 0 := funext ((best_iff A b x).1 hx)
  have := error_add A b x (y - x)
  rw [add_sub_cancel, h, zero_dotProduct] at this
  rw [← dotProduct_self_eq_zero]
  linarith [(len_le _ _).1 (hy x), dot_self_nonneg (A *ᵥ (y - x))]

theorem shortest_unique {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x y : Fin n → ℝ}
    (hx : ShortestBest A b x) (hy : ShortestBest A b y) : x = y := by
  by_contra h
  exact lt_asymm (hx.2 y hy.1 (Ne.symm h)) (hy.2 x hx.1 h)

theorem sends_unique {A : Matrix (Fin m) (Fin n) ℝ} {X Y : Matrix (Fin n) (Fin m) ℝ}
    (hX : Sends A X) (hY : Sends A Y) : X = Y :=
  mulVec_injective (funext fun b => shortest_unique (hX b) (hY b))

/-- There is a matrix that sends each `b` to the shortest best `x`, and it has the four properties of the
pseudo-inverse. -/
theorem exists_sends (A : Matrix (Fin m) (Fin n) ℝ) : ∃ X, Sends A X ∧
    A * X * A = A ∧ X * A * X = X ∧ (A * X)ᵀ = A * X ∧ (X * A)ᵀ = X * A := by
  obtain ⟨X, ⟨⟨h1, h2, h3, h4⟩, -⟩, -, h⟩ :=
    Arche.Lessons.First.L2Nearest.PseudoInverse.pseudo_inverse A
  have e : ∀ {k : ℕ} (v : Fin k → ℝ), Arche.Lessons.First.L2Nearest.PseudoInverse.len v = len v :=
    fun v => Arche.Lessons.First.L2Nearest.PseudoInverse.len_eq (WithLp.toLp 2 v)
  simp only [e] at h
  rw [conjTranspose_eq_transpose_of_trivial] at h3 h4
  exact ⟨X, h, h1, h2, h3, h4⟩

/-- There is exactly one best column exactly if only `0` is sent to `0`. -/
theorem unique_iff (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    (∃! x, Best A b x) ↔ ∀ h, A *ᵥ h = 0 → h = 0 := by
  obtain ⟨X, hX, -⟩ := exists_sends A
  constructor
  · rintro ⟨x, hx, u⟩ h hh
    simpa using u _ ((best_add hh).2 hx)
  · exact fun h => ⟨_, (hX b).1, fun y hy => sub_eq_zero.1 (h _ (best_same (hX b).1 hy))⟩

/-- The matrix `A⁺` of the drill: it sends each `b` to the shortest of all `x` for which `‖Ax - b‖` is
least. -/
noncomputable def pinv (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  (exists_sends A).choose

theorem sends_iff (A : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin m) ℝ) :
    Sends A X ↔ X = pinv A :=
  ⟨fun h => sends_unique h (exists_sends A).choose_spec.1,
    fun h => h ▸ (exists_sends A).choose_spec.1⟩

/-! ### Find the best answer -/

/-- **One unknown.** The three equations have no common solution. The sum of the squares is least exactly
for `x = 3/2`, and then it is `7/2`. The errors are perpendicular to the column `(1, 1, 2)` exactly if
`6x = 9`, that is, for the same `x`. -/
theorem one_unknown :
    let f : ℝ → ℝ := fun x => (x - 2) ^ 2 + (x - 3) ^ 2 + (2 * x - 2) ^ 2
    (¬ ∃ x : ℝ, x = 2 ∧ x = 3 ∧ 2 * x = 2) ∧
    (∀ x, (∀ y, f x ≤ f y) ↔ x = 3 / 2) ∧ f (3 / 2) = 7 / 2 ∧
    (∀ x : ℝ, (![1, 1, 2] ⬝ᵥ ![x - 2, x - 3, 2 * x - 2] = 0 ↔ 6 * x = 2 + 3 + 4) ∧
      (6 * x = 2 + 3 + 4 ↔ x = 3 / 2)) ∧
    ((3 / 2 - 2 : ℝ) ^ 2 = 1 / 4 ∧ (3 / 2 - 3 : ℝ) ^ 2 = 9 / 4 ∧ (2 * (3 / 2) - 2 : ℝ) ^ 2 = 1) := by
  intro f
  refine ⟨?_, fun x => ⟨fun h => ?_, ?_⟩, by norm_num [f], fun x => ⟨?_, ?_⟩, by norm_num⟩
  · rintro ⟨x, h, h', -⟩; linarith
  · have := h (3 / 2)
    simp only [f] at this
    have : (x - 3 / 2) ^ 2 = 0 := by nlinarith [sq_nonneg (x - 3 / 2)]
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  · rintro rfl y
    simp only [f]
    nlinarith [sq_nonneg (y - 3 / 2)]
  · simp [dotProduct, Fin.sum_univ_three]
    constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

/-- **A line for three points.** The sum of the squares of the three differences in height is least
exactly for `c = 2` and `d = 2`. This sum is the square of `‖Ax - b‖`, where the columns of `A` are the
ones and the values of `x`. The columns are perpendicular, the errors are perpendicular to both exactly
if `3c = 6` and `2d = 4`, and for the best line the errors are `1, -2, 1`. -/
theorem a_line_for_three_points :
    let f : ℝ → ℝ → ℝ := fun c d =>
      (1 - (c + d * (-1))) ^ 2 + (0 - (c + d * 0)) ^ 2 + (5 - (c + d * 1)) ^ 2
    let A : Matrix (Fin 3) (Fin 2) ℝ := !![1, -1; 1, 0; 1, 1]
    let e : ℝ → ℝ → Fin 3 → ℝ := fun c d =>
      ![1 - (c + d * (-1)), 0 - (c + d * 0), 5 - (c + d * 1)]
    (∀ c d, (∀ c' d', f c d ≤ f c' d') ↔ c = 2 ∧ d = 2) ∧
    (∀ c d, f c d = len (A *ᵥ ![c, d] - ![1, 0, 5]) ^ 2) ∧
    (![1, 1, 1] ⬝ᵥ ![-1, 0, 1] = (0 : ℝ)) ∧
    (∀ c d, (![1, 1, 1] ⬝ᵥ e c d = 0 ↔ 3 * c = 1 + 0 + 5) ∧
      (![-1, 0, 1] ⬝ᵥ e c d = 0 ↔ 2 * d = -1 + 5)) ∧
    e 2 2 = ![1, -2, 1] ∧
    (![1, 1, 1] ⬝ᵥ ![1, -2, 1] = (0 : ℝ) ∧ ![-1, 0, 1] ⬝ᵥ ![1, -2, 1] = (0 : ℝ)) := by
  intro f A e
  refine ⟨fun c d => ⟨fun h => ?_, ?_⟩, fun c d => ?_, by simp [dotProduct, Fin.sum_univ_three],
    fun c d => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have := h 2 2
    simp only [f] at this
    have h1 : (c - 2) ^ 2 = 0 := by nlinarith [sq_nonneg (c - 2), sq_nonneg (d - 2)]
    have h2 : (d - 2) ^ 2 = 0 := by nlinarith [sq_nonneg (c - 2), sq_nonneg (d - 2)]
    exact ⟨sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1),
      sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)⟩
  · rintro ⟨rfl, rfl⟩ c d
    simp only [f]
    nlinarith [sq_nonneg (c - 2), sq_nonneg (d - 2)]
  · rw [len_sq]
    simp [f, A, Fin.sum_univ_three]
    ring
  · simp [e, dotProduct, Fin.sum_univ_three]
    constructor <;> intro h <;> linarith
  · simp [e, dotProduct, Fin.sum_univ_three]
    constructor <;> intro h <;> linarith
  · ext i; fin_cases i <;> norm_num [e]
  · norm_num [dotProduct, Fin.sum_univ_three]
  · norm_num [dotProduct, Fin.sum_univ_three]

/-! ### Only one, or the shortest? -/

/-- For every `b` there is exactly one best `x`. -/
def AlwaysOne (A : Matrix (Fin m) (Fin n) ℝ) : Prop := ∀ b, ∃! x, Best A b x

/-- **When is the best unique?** For the first, the fourth and the sixth matrix. For every real matrix
there is exactly one best `x` for every `b` exactly if the columns are independent; if they are dependent,
there is no `b` at all with only one. The reasons of the explanation and of the note are proved too: a best
`x` is one whose errors are perpendicular to each column, `x` and `x + h` are equally good if `Ah = 0`, and
for the zero matrix each `x` is best. -/
theorem when_is_the_best_unique :
    (AlwaysOne !![1, 0; 0, 1; 1, 1] ∧ ¬ AlwaysOne !![1, 2; 2, 4; 3, 6] ∧ ¬ AlwaysOne !![1, 1] ∧
      AlwaysOne !![3; 0; 1] ∧ ¬ AlwaysOne !![0, 0; 0, 0] ∧ AlwaysOne !![1, 1; 0, 1]) ∧
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ),
      (AlwaysOne A ↔ LinearIndependent ℝ A.col) ∧
      (¬ LinearIndependent ℝ A.col → ∀ b, ¬ ∃! x, Best A b x) ∧
      (∀ b x, Best A b x ↔ ∀ j, A.col j ⬝ᵥ (A *ᵥ x - b) = 0) ∧
      ∀ b x h, A *ᵥ h = 0 → (Best A b (x + h) ↔ Best A b x)) ∧
    (∀ i, (!![1, 2; 2, 4; 3, 6] : Matrix (Fin 3) (Fin 2) ℝ) i 1 =
      2 * (!![1, 2; 2, 4; 3, 6] : Matrix (Fin 3) (Fin 2) ℝ) i 0) ∧
    (!![1, 1] : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ ![1, -1] = 0 ∧
    ∀ b x, Best (!![0, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) b x := by
  have one : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ), AlwaysOne A ↔ ∀ h, A *ᵥ h = 0 → h = 0 :=
    fun A => ⟨fun h => (unique_iff A 0).1 (h 0), fun h b => (unique_iff A b).2 h⟩
  have ind : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ),
      LinearIndependent ℝ A.col ↔ ∀ h, A *ᵥ h = 0 → h = 0 := fun A => by
    rw [← mulVec_injective_iff]
    exact injective_iff_map_eq_zero A.mulVecLin
  have z : (!![1, 1] : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ ![1, -1] = 0 := by
    ext i; fin_cases i; simp [mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun m n A => ⟨(one A).trans (ind A).symm, fun h b u => ?_,
    best_iff A, fun b x h => best_add⟩, ?_, z, fun b x y => ?_⟩
  · rw [one]; intro h hh
    have h0 := congrFun hh 0
    have h1 := congrFun hh 1
    simp [mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    ext i; fin_cases i <;> simp [h0, h1]
  · rw [one]; intro h
    have := congrFun (h ![2, -1] (by
      ext i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two])) 1
    simp at this
  · rw [one]; intro h
    have := congrFun (h _ z) 0
    simp at this
  · rw [one]; intro h hh
    have h0 := congrFun hh 0
    simp [mulVec, dotProduct] at h0
    ext i; fin_cases i; simp [h0]
  · rw [one]; intro h
    have := congrFun (h ![1, 0] (by
      ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two])) 0
    simp at this
  · rw [one]; intro h hh
    have h0 := congrFun hh 0
    have h1 := congrFun hh 1
    simp [mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    rw [h1, add_zero] at h0
    ext i; fin_cases i <;> simp [h0, h1]
  · exact h ((ind A).2 ((unique_iff A b).1 u))
  · intro i; fin_cases i <;> norm_num
  · have : (!![0, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    simp [this]

/-- **The shortest solution.** Among the real solutions of `x + 2y + 2z = 18` the sum of the squares is
least exactly for `(2, 4, 4)`. A solution is the shortest exactly if it is perpendicular to all `h` with
`h₁ + 2h₂ + 2h₃ = 0`; the vectors that are perpendicular to all these `h` are the multiples of
`(1, 2, 2)`; and `t(1, 2, 2)` is a solution exactly if `9t = 18`, that is, `t = 2`. -/
theorem shortest_solution :
    let Sol : ℝ → ℝ → ℝ → Prop := fun x y z => x + 2 * y + 2 * z = 18
    let Least : ℝ → ℝ → ℝ → Prop := fun x y z => Sol x y z ∧
      ∀ x' y' z', Sol x' y' z' → x ^ 2 + y ^ 2 + z ^ 2 ≤ x' ^ 2 + y' ^ 2 + z' ^ 2
    let Perp : ℝ → ℝ → ℝ → Prop := fun x y z =>
      ∀ h₁ h₂ h₃ : ℝ, h₁ + 2 * h₂ + 2 * h₃ = 0 → x * h₁ + y * h₂ + z * h₃ = 0
    (∀ x y z, Least x y z ↔ x = 2 ∧ y = 4 ∧ z = 4) ∧
    (∀ x y z, Least x y z ↔ Sol x y z ∧ Perp x y z) ∧
    (∀ x y z, Perp x y z ↔ ∃ t, x = t * 1 ∧ y = t * 2 ∧ z = t * 2) ∧
    ∀ t, (Sol (t * 1) (t * 2) (t * 2) ↔ 9 * t = 18) ∧ (9 * t = 18 ↔ t = 2) := by
  intro Sol Least Perp
  have h1 : ∀ x y z, Least x y z ↔ x = 2 ∧ y = 4 ∧ z = 4 := by
    intro x y z
    constructor
    · rintro ⟨s, h⟩
      have := h 2 4 4 (by simp only [Sol]; norm_num)
      simp only [Sol] at s
      have e : (x - 2) ^ 2 + (y - 4) ^ 2 + (z - 4) ^ 2 ≤ 0 := by nlinarith
      refine ⟨?_, ?_, ?_⟩ <;> rw [← sub_eq_zero, ← pow_eq_zero_iff two_ne_zero] <;>
        nlinarith [sq_nonneg (x - 2), sq_nonneg (y - 4), sq_nonneg (z - 4)]
    · rintro ⟨rfl, rfl, rfl⟩
      refine ⟨by simp only [Sol]; norm_num, fun x y z s => ?_⟩
      simp only [Sol] at s
      nlinarith [sq_nonneg (x - 2), sq_nonneg (y - 4), sq_nonneg (z - 4)]
  have h3 : ∀ x y z, Perp x y z ↔ ∃ t, x = t * 1 ∧ y = t * 2 ∧ z = t * 2 := by
    intro x y z
    constructor
    · intro h
      have a := h (-2) 1 0 (by norm_num)
      have b := h (-2) 0 1 (by norm_num)
      exact ⟨x, by ring, by linarith, by linarith⟩
    · rintro ⟨t, rfl, rfl, rfl⟩ h₁ h₂ h₃ h
      linear_combination t * h
  have h4 : ∀ t, (Sol (t * 1) (t * 2) (t * 2) ↔ 9 * t = 18) ∧ (9 * t = 18 ↔ t = 2) := fun t => by
    simp only [Sol]
    constructor <;> constructor <;> intro h <;> linarith
  refine ⟨h1, fun x y z => ?_, h3, h4⟩
  rw [h1, h3]
  constructor
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨by simp only [Sol]; norm_num, 2, by norm_num⟩
  · rintro ⟨s, t, rfl, rfl, rfl⟩
    have := (h4 t).2.1 ((h4 t).1.1 s)
    subst this
    norm_num

/-- **Undo one arrow.** A matrix sends each `b` to the shortest best `x` exactly if it is the first one.
So the other two matrices do not, and there is such a matrix although `A` is not invertible. The steps of
the explanation are proved: `Ax = (2x₂, 0)`, the error is least exactly for `x₂ = b₁/2`, and the shortest
such `x` is `(0, b₁/2)`. -/
theorem undo_one_arrow :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 2; 0, 0]
    (∀ X, Sends A X ↔ X = !![0, 0; 1 / 2, 0]) ∧
    (Sends A !![0, 0; 1 / 2, 0] ∧ ¬ Sends A !![0, 1 / 2; 0, 0] ∧ ¬ Sends A !![0, 0; 2, 0] ∧
      ∃ X, Sends A X) ∧
    ¬ IsUnit A ∧
    (∀ x, A *ᵥ x = ![2 * x 1, 0]) ∧
    (∀ b x, Best A b x ↔ x 1 = 1 / 2 * b 0) ∧
    ∀ b x, ShortestBest A b x ↔ x = ![0, 1 / 2 * b 0] := by
  intro A
  have val : ∀ x, A *ᵥ x = ![2 * x 1, 0] := fun x => by
    ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  have best : ∀ b x, Best A b x ↔ x 1 = 1 / 2 * b 0 := fun b x => by
    rw [best_iff, val]
    simp [Fin.forall_fin_two, A, dotProduct, Fin.sum_univ_two]
    constructor <;> intro h <;> linarith
  have short : ∀ b, ShortestBest A b ![0, 1 / 2 * b 0] := fun b => by
    refine ⟨(best _ _).2 (by simp), fun y hy ne => ?_⟩
    rw [best] at hy
    rw [← not_le, len_le]
    simp only [dotProduct, Fin.sum_univ_two, hy, not_le]
    have : y 0 ≠ 0 := fun h => ne (by ext i; fin_cases i <;> simp [h, hy])
    simp
    positivity
  have s : Sends A !![0, 0; 1 / 2, 0] := fun b => by
    have : !![0, 0; 1 / 2, 0] *ᵥ b = ![0, 1 / 2 * b 0] := by
      ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
    rw [this]; exact short b
  have all : ∀ X, Sends A X ↔ X = !![0, 0; 1 / 2, 0] := fun X =>
    ⟨fun h => sends_unique h s, fun h => h ▸ s⟩
  refine ⟨all, ⟨s, fun h => ?_, fun h => ?_, _, s⟩, ?_, val, best, fun b x =>
    ⟨fun h => shortest_unique h (short b), fun h => h ▸ short b⟩⟩
  · have := congrFun (congrFun ((all _).1 h) 0) 1
    norm_num at this
  · have := congrFun (congrFun ((all _).1 h) 1) 0
    norm_num at this
  · rw [isUnit_iff_isUnit_det]
    simp [A, det_fin_two]

/-- **Rules of the pseudo-inverse.** `pinv A` is the only matrix that sends each `b` to the shortest of all
`x` for which `‖Ax - b‖` is least. For real matrices of every size `AA⁺A = A`, `A⁺` has the rank of `A`,
and each column of `A⁺` lies in the span of the rows of `A`; the other two statements are false for some
matrix. The claims of the explanation hold for every real matrix: `AA⁺b` lies in the image of `A` and the
difference from `b` is perpendicular to the image; `AA⁺` is the identity exactly if the image is
everything; `(2A)⁺ = ½A⁺`, so `(2A)⁺ = 2A⁺` only for `A = 0`; and the image of `A⁺`, the space
perpendicular to the kernel of `A`, and the span of the rows of `A` are the same. Moreover, `A⁺b = 0`
exactly if `b` is perpendicular to each column of `A`. -/
theorem rules_of_the_pseudo_inverse :
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin m) ℝ),
      Sends A X ↔ X = pinv A) ∧
    ((∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ), A * pinv A * A = A) ∧
      (¬ ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ), A * pinv A = 1) ∧
      (¬ ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ), pinv ((2 : ℝ) • A) = (2 : ℝ) • pinv A) ∧
      (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ), (pinv A).rank = A.rank) ∧
      ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin m),
        (pinv A).col j ∈ Submodule.span ℝ (Set.range A.row)) ∧
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ),
      (∀ b y, (b - (A * pinv A) *ᵥ b) ⬝ᵥ A *ᵥ y = 0 ∧ ∃ x, A *ᵥ x = (A * pinv A) *ᵥ b) ∧
      (A * pinv A = 1 ↔ ∀ b, ∃ x, A *ᵥ x = b) ∧
      pinv ((2 : ℝ) • A) = (1 / 2 : ℝ) • pinv A ∧
      (pinv ((2 : ℝ) • A) = (2 : ℝ) • pinv A ↔ A = 0) ∧
      (∀ x, (∃ b, pinv A *ᵥ b = x) ↔ ∀ h, A *ᵥ h = 0 → x ⬝ᵥ h = 0) ∧
      (∀ x, (∀ h, A *ᵥ h = 0 → x ⬝ᵥ h = 0) ↔ x ∈ Submodule.span ℝ (Set.range A.row)) ∧
      ∀ b, pinv A *ᵥ b = 0 ↔ ∀ j, A.col j ⬝ᵥ b = 0 := by
  have four : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ), A * pinv A * A = A ∧
      pinv A * A * pinv A = pinv A ∧ (A * pinv A)ᵀ = A * pinv A ∧ (pinv A * A)ᵀ = pinv A * A :=
    fun A => (exists_sends A).choose_spec.2
  have sends : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ), Sends A (pinv A) :=
    fun A => (sends_iff A _).2 rfl
  have rows : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ),
      x ∈ Submodule.span ℝ (Set.range A.row) ↔ ∃ c, Aᵀ *ᵥ c = x := fun A x => by
    have := range_mulVecLin Aᵀ
    rw [show Aᵀ.col = A.row from rfl] at this
    rw [← this]; rfl
  have half : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ),
      pinv ((2 : ℝ) • A) = (1 / 2 : ℝ) • pinv A := fun A => by
    have b2 : ∀ b x, Best ((2 : ℝ) • A) b x ↔ Best A b ((2 : ℝ) • x) := fun b x => by
      simp only [Best, smul_mulVec, mulVec_smul]
      refine ⟨fun h y => ?_, fun h y => ?_⟩
      · simpa [mulVec_smul, smul_smul] using h ((1 / 2 : ℝ) • y)
      · simpa [mulVec_smul] using h ((2 : ℝ) • y)
    have l2 : ∀ {k : ℕ} (v : Fin k → ℝ), len ((2 : ℝ) • v) = 2 * len v := fun v => by
      simp [len, norm_smul]
    refine ((sends_iff _ _).1 fun b => ?_).symm
    have e : (2 : ℝ) • ((1 / 2 : ℝ) • pinv A) *ᵥ b = pinv A *ᵥ b := by
      rw [smul_mulVec, smul_smul]; norm_num
    refine ⟨(b2 _ _).2 (e ▸ (sends A b).1), fun y hy ne => ?_⟩
    have := (sends A b).2 _ ((b2 _ _).1 hy) fun h => ne (by
      rw [← e] at h
      exact smul_right_injective _ (two_ne_zero (α := ℝ)) h)
    rw [← e, l2, l2] at this
    linarith
  have dbl : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ),
      pinv ((2 : ℝ) • A) = (2 : ℝ) • pinv A ↔ A = 0 := fun A => by
    rw [half]
    constructor
    · intro h
      have z : pinv A = 0 := by
        have : (2 - 1 / 2 : ℝ) • pinv A = 0 := by rw [sub_smul, ← h, sub_self]
        exact (smul_eq_zero.1 this).resolve_left (by norm_num)
      rw [← (four A).1, z]; simp
    · intro h
      have z : pinv A = 0 := by
        rw [← (four A).2.1, Matrix.mul_assoc]
        nth_rw 2 [h]
        rw [Matrix.zero_mul, Matrix.mul_zero]
      rw [z, smul_zero, smul_zero]
  -- The values of `A⁺` are combinations of the rows.
  have inrow : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ),
      ∃ c, Aᵀ *ᵥ c = pinv A *ᵥ b := fun A b => by
    refine ⟨((pinv A)ᵀ * pinv A) *ᵥ b, ?_⟩
    rw [mulVec_mulVec, ← Matrix.mul_assoc, ← transpose_mul, (four A).2.2.2, (four A).2.1]
  have rowperp : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ) (h : Fin n → ℝ),
      A *ᵥ h = 0 → (Aᵀ *ᵥ c) ⬝ᵥ h = 0 := fun A c h hh => by
    rw [← dot_mul, hh, dotProduct_zero]
  have back : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ),
      (∀ h, A *ᵥ h = 0 → x ⬝ᵥ h = 0) → pinv A *ᵥ (A *ᵥ x) = x := fun A x hx => by
    have k : A *ᵥ (x - pinv A *ᵥ (A *ᵥ x)) = 0 := by
      rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, (four A).1, sub_self]
    obtain ⟨c, hc⟩ := inrow A (A *ᵥ x)
    have h1 := hx _ k
    have h2 := rowperp A c _ k
    rw [hc] at h2
    refine (sub_eq_zero.1 (dotProduct_self_eq_zero.1 ?_)).symm
    rw [sub_dotProduct, h1, h2, sub_zero]
  refine ⟨fun m n => sends_iff, ⟨fun m n A => (four A).1, fun h => ?_, fun h => ?_,
    fun m n A => le_antisymm ?_ ?_, fun m n A j => ?_⟩, fun m n A => ⟨fun b y => ⟨?_, ?_⟩, ?_, half A,
    dbl A, fun x => ?_, fun x => ?_, fun b => ?_⟩⟩
  · have e := congrFun (congrFun (h 1 1 0) 0) 0
    simp at e
  · have e := congrFun (congrFun ((dbl _).1 (h 1 1 1)) 0) 0
    simp at e
  · calc (pinv A).rank = (pinv A * A * pinv A).rank := by rw [(four A).2.1]
      _ ≤ (pinv A * A).rank := rank_mul_le_left _ _
      _ ≤ A.rank := rank_mul_le_right _ _
  · calc A.rank = (A * pinv A * A).rank := by rw [(four A).1]
      _ ≤ (A * pinv A).rank := rank_mul_le_left _ _
      _ ≤ (pinv A).rank := rank_mul_le_right _ _
  · obtain ⟨c, hc⟩ := inrow A (Pi.single j 1)
    rw [rows]
    exact ⟨c, by rw [hc, mulVec_single_one]⟩
  · have h : Aᵀ *ᵥ (A *ᵥ (pinv A *ᵥ b) - b) = 0 := funext ((best_iff _ _ _).1 (sends A b).1)
    rw [dot_mul, ← mulVec_mulVec, ← neg_sub, mulVec_neg, h, neg_zero, zero_dotProduct]
  · exact ⟨pinv A *ᵥ b, by rw [mulVec_mulVec]⟩
  · constructor
    · exact fun h b => ⟨pinv A *ᵥ b, by rw [mulVec_mulVec, h, one_mulVec]⟩
    · intro h
      refine mulVec_injective (funext fun b => ?_)
      obtain ⟨x, rfl⟩ := h b
      rw [mulVec_mulVec, (four A).1, one_mulVec]
  · constructor
    · rintro ⟨b, rfl⟩ h hh
      obtain ⟨c, hc⟩ := inrow A b
      rw [← hc]; exact rowperp A c h hh
    · exact fun h => ⟨_, back A x h⟩
  · rw [rows]
    constructor
    · intro h
      obtain ⟨c, hc⟩ := inrow A (A *ᵥ x)
      exact ⟨c, hc.trans (back A x h)⟩
    · rintro ⟨c, rfl⟩
      exact rowperp A c
  · have h := (best_iff A b _).1 (sends A b).1
    constructor
    · intro e j
      have := h j
      rw [e, mulVec_zero, zero_sub, dotProduct_neg, neg_eq_zero] at this
      exact this
    · intro e
      by_contra ne
      have z : Best A b 0 := (best_iff A b 0).2 fun j => by
        rw [mulVec_zero, zero_sub, dotProduct_neg, e j, neg_zero]
      have := (sends A b).2 0 z (Ne.symm ne)
      have p : 0 ≤ len (pinv A *ᵥ b) := norm_nonneg _
      simp only [len, WithLp.toLp_zero, norm_zero] at this p
      linarith

end Arche.Drills.Items.MissedPoints
