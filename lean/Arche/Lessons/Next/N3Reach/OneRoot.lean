import Arche.Lessons.Straightedge

/-! Two different figures, each a line or a circle over a real field `F`: a common point costs at
most one square root. The equations `L` and `Cc` are those of `Arche.Straightedge`. -/

noncomputable section
namespace Arche.Lessons.Next.N3Reach.OneRoot

open Arche.Straightedge IntermediateField

variable {F : FieldR}

/-- `S` is a line with an equation over `F`. -/
def LineOver (F : FieldR) (S : Set (ℝ × ℝ)) : Prop :=
  ∃ a b c : ℝ, Coeff F a b c ∧ (a ≠ 0 ∨ b ≠ 0) ∧ S = {p | L a b c p.1 p.2}

/-- `S` is a circle of positive radius with an equation over `F`. By `circle_eq` the square of the
radius is `(a² + b² - 4c)/4`. -/
def CircleOver (F : FieldR) (S : Set (ℝ × ℝ)) : Prop :=
  ∃ a b c : ℝ, Coeff F a b c ∧ 0 < a^2 + b^2 - 4*c ∧ S = {p | Cc a b c p.1 p.2}

/-- The equation of a circle, with its centre and the square of its radius. -/
lemma circle_eq (a b c x y : ℝ) :
    Cc a b c x y ↔ (x - -a/2)^2 + (y - -b/2)^2 = (a^2 + b^2 - 4*c)/4 := by
  unfold Cc
  constructor <;> intro h <;> linear_combination h

/-- Both coordinates of `p` lie in `F(√d)` for one `d ≥ 0` in `F`. -/
def OneSqrt (F : FieldR) (p : ℝ × ℝ) : Prop :=
  ∃ d ∈ F, 0 ≤ d ∧ p.1 ∈ F⟮√d⟯ ∧ p.2 ∈ F⟮√d⟯

lemma lift {x : ℝ} (d : ℝ) (h : x ∈ F) : x ∈ F⟮√d⟯ := F⟮√d⟯.algebraMap_mem ⟨x, h⟩

/-- A real root of a quadratic equation over `F`: complete the square. -/
lemma quadratic_root {A B C t : ℝ} (hA : A ∈ F) (hB : B ∈ F) (hC : C ∈ F) (ne : A ≠ 0)
    (eq : A*t^2 + B*t + C = 0) :
    B^2 - 4*A*C ∈ F ∧ 0 ≤ B^2 - 4*A*C ∧ t ∈ F⟮√(B^2 - 4*A*C)⟯ := by
  have sq : (2*A*t + B)^2 = B^2 - 4*A*C := by linear_combination 4*A*eq
  have four : (4 : ℝ) ∈ F := by norm_num
  have two : (2 : ℝ) ∈ F := by norm_num
  refine ⟨F.sub_mem (F.pow_mem hB 2) (F.mul_mem (F.mul_mem four hA) hC),
    sq ▸ sq_nonneg _, ?_⟩
  have r : 2*A*t + B ∈ F⟮√(B^2 - 4*A*C)⟯ := by
    have m := mem_adjoin_simple_self F √(B^2 - 4*A*C)
    rw [← sq, Real.sqrt_sq_eq_abs] at m ⊢
    rcases abs_choice (2*A*t + B) with h | h
    · rw [h] at m ⊢
      exact m
    · rw [h] at m ⊢
      simpa using neg_mem m
  have q := div_mem (sub_mem r (lift _ hB)) (lift (B^2 - 4*A*C) (F.mul_mem two hA))
  rwa [show (2*A*t + B - B)/(2*A) = t by field_simp; ring] at q

/-- Step 1. Two different lines with a common point are not parallel. -/
lemma not_parallel {a b c e f g x y : ℝ} (h : a ≠ 0 ∨ b ≠ 0) (k : e ≠ 0 ∨ f ≠ 0)
    (ne : {p : ℝ × ℝ | L a b c p.1 p.2} ≠ {p | L e f g p.1 p.2})
    (hp : L a b c x y) (hq : L e f g x y) : a*f - b*e ≠ 0 := by
  intro z
  apply ne
  unfold L at *
  ext ⟨u, v⟩
  change a*u + b*v + c = 0 ↔ e*u + f*v + g = 0
  constructor <;> intro w
  · have w' : a*(u-x) + b*(v-y) = 0 := by linear_combination w - hp
    have : e*(u-x) + f*(v-y) = 0 := by
      rcases h with h | h <;> apply mul_left_cancel₀ h
      · linear_combination e*w' + (v-y)*z
      · linear_combination f*w' - (u-x)*z
    linear_combination this + hq
  · have w' : e*(u-x) + f*(v-y) = 0 := by linear_combination w - hq
    have : a*(u-x) + b*(v-y) = 0 := by
      rcases k with k | k <;> apply mul_left_cancel₀ k
      · linear_combination a*w' - (v-y)*z
      · linear_combination b*w' + (u-x)*z
    linear_combination this + hp

lemma two_lines {S T : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hS : LineOver F S) (hT : LineOver F T)
    (ne : S ≠ T) (pS : p ∈ S) (pT : p ∈ T) : p.1 ∈ F ∧ p.2 ∈ F := by
  obtain ⟨a, b, c, h, n, rfl⟩ := hS
  obtain ⟨e, f, g, k, m, rfl⟩ := hT
  exact (cross h k (not_parallel n m ne pS pT) pS pT).2.2

/-- Step 2. A line and a circle, given by their equations. -/
lemma line_circle {l m n a b c : ℝ} {p : ℝ × ℝ} (h : Coeff F l m n) (ne : l ≠ 0 ∨ m ≠ 0)
    (k : Coeff F a b c) (pL : L l m n p.1 p.2) (pC : Cc a b c p.1 p.2) : OneSqrt F p := by
  obtain ⟨x, y⟩ := p
  obtain ⟨hl, hm, hn⟩ := h
  obtain ⟨ha, hb, hc⟩ := k
  unfold L at pL
  unfold Cc at pC
  dsimp only at pL pC
  by_cases v : m = 0
  · -- the line is vertical
    have l0 : l ≠ 0 := ne.resolve_right (not_not.mpr v)
    have xF : x ∈ F := by
      rw [show x = -n/l by rw [eq_div_iff l0]; rw [v] at pL; linear_combination pL]
      exact F.div_mem (F.neg_mem hn) hl
    have CF : x^2 + a*x + c ∈ F := F.add_mem (F.add_mem (F.pow_mem xF 2) (F.mul_mem ha xF)) hc
    have quad : 1*y^2 + b*y + (x^2 + a*x + c) = 0 := by linear_combination pC
    obtain ⟨dF, d0, yd⟩ := quadratic_root F.one_mem hb CF one_ne_zero quad
    exact ⟨_, dF, d0, lift _ xF, yd⟩
  · -- the line is `y = Mx + r`
    obtain ⟨M, hM⟩ : ∃ M, M = -l/m := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, r = -n/m := ⟨_, rfl⟩
    have MF : M ∈ F := hM ▸ F.div_mem (F.neg_mem hl) hm
    have rF : r ∈ F := hr ▸ F.div_mem (F.neg_mem hn) hm
    have eq : y = M*x + r := by rw [hM, hr]; field_simp; linear_combination pL
    have two : (2 : ℝ) ∈ F := by norm_num
    have AF : 1 + M^2 ∈ F := F.add_mem F.one_mem (F.pow_mem MF 2)
    have BF : 2*M*r + a + b*M ∈ F :=
      F.add_mem (F.add_mem (F.mul_mem (F.mul_mem two MF) rF) ha) (F.mul_mem hb MF)
    have CF : r^2 + b*r + c ∈ F := F.add_mem (F.add_mem (F.pow_mem rF 2) (F.mul_mem hb rF)) hc
    have quad : (1 + M^2)*x^2 + (2*M*r + a + b*M)*x + (r^2 + b*r + c) = 0 := by
      rw [eq] at pC
      linear_combination pC
    obtain ⟨dF, d0, xd⟩ := quadratic_root AF BF CF (by positivity) quad
    refine ⟨_, dF, d0, xd, ?_⟩
    change y ∈ _
    rw [eq]
    exact add_mem (mul_mem (lift _ MF) xd) (lift _ rF)

/-- Step 3. Two circles: subtract the equations. -/
lemma two_circles {a b c a' b' c' : ℝ} {p : ℝ × ℝ} (h : Coeff F a b c) (k : Coeff F a' b' c')
    (ne : {p : ℝ × ℝ | Cc a b c p.1 p.2} ≠ {p | Cc a' b' c' p.1 p.2})
    (hp : Cc a b c p.1 p.2) (hq : Cc a' b' c' p.1 p.2) : OneSqrt F p := by
  have line : L (a-a') (b-b') (c-c') p.1 p.2 := by
    unfold Cc at hp hq
    unfold L
    linear_combination hp - hq
  have normal : a - a' ≠ 0 ∨ b - b' ≠ 0 := by
    by_contra! z
    have cc : c = c' := by
      unfold L at line
      rw [z.1, z.2] at line
      linarith
    exact ne (by rw [sub_eq_zero.mp z.1, sub_eq_zero.mp z.2, cc])
  exact line_circle ⟨F.sub_mem h.1 k.1, F.sub_mem h.2.1 k.2.1, F.sub_mem h.2.2 k.2.2⟩
    normal h line hp

/-- fld.reach.one-root.proof. A common point of two different figures over `F`, each of them a line
or a circle of positive radius, has both coordinates in `F(√d)` for some `d ≥ 0` in `F`; for two
lines they lie in `F`. -/
theorem one_root (F : FieldR) {S T : Set (ℝ × ℝ)} (hS : LineOver F S ∨ CircleOver F S)
    (hT : LineOver F T ∨ CircleOver F T) (ne : S ≠ T) {p : ℝ × ℝ} (pS : p ∈ S) (pT : p ∈ T) :
    (∃ d ∈ F, 0 ≤ d ∧ p.1 ∈ F⟮√d⟯ ∧ p.2 ∈ F⟮√d⟯) ∧
      (LineOver F S → LineOver F T → p.1 ∈ F ∧ p.2 ∈ F) := by
  refine ⟨?_, fun l m => two_lines l m ne pS pT⟩
  rcases hS with l | ⟨a, b, c, h, -, rfl⟩ <;> rcases hT with m | ⟨a', b', c', k, -, rfl⟩
  · have := two_lines l m ne pS pT
    exact ⟨0, F.zero_mem, le_rfl, lift _ this.1, lift _ this.2⟩
  · obtain ⟨_, _, _, h, n, rfl⟩ := l
    exact line_circle h n k pS pT
  · obtain ⟨_, _, _, k, n, rfl⟩ := m
    exact line_circle k n h pT pS
  · exact two_circles h k ne pS pT

end Arche.Lessons.Next.N3Reach.OneRoot
