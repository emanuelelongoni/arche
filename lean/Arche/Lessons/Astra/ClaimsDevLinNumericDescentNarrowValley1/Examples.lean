import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevLinNumericDescentNarrowValley1.Examples
noncomputable section

abbrev Point := ℝ × ℝ
def dot (x y : Point) := x.1*y.1 + x.2*y.2
def along (x p : Point) (t : ℝ) : Point := (x.1 + t*p.1, x.2 + t*p.2)

structure State where
  x : Point
  r : Point
  p : Point

def start (A : Point → Point) (b x : Point) : State :=
  let r := b - A x
  ⟨x,r,r⟩

def alpha (A : Point → Point) (s : State) := dot s.r s.r / dot s.p (A s.p)

def cg (A : Point → Point) (s : State) : State :=
  let t := alpha A s
  let r := along s.r (A s.p) (-t)
  let beta := dot r r / dot s.r s.r
  ⟨along s.x s.p t,r,along r s.p beta⟩

def system (z : Point) : Point := (2*z.1+z.2,z.1+2*z.2)

theorem byHand :
    let s := start system (3,0) (0,0)
    let u := cg system s
    let v := cg system u
    alpha system s = 1/2 ∧ u.x = (3/2,0) ∧ u.r = (0,-3/2) ∧ u.p = (3/4,-3/2) ∧
      alpha system u = 2/3 ∧ v.x = (2,-1) ∧ system v.x = (3,0) := by
  norm_num [cg,alpha,dot,start,system,along]

def A (z : Point) : Point := (z.1/100,199*z.2/100)
def f (z : Point) := dot z (A z) / 2
def size (z : Point) := Real.sqrt (dot z (A z))
def z₀ : Point := (100,100/199)
def ratio : ℝ := 99/100
def z (n : ℕ) : Point := (100 * ratio^n, 100/199 * (-ratio)^n)
def walk (x : Point) (t : ℝ) := along x (-A x) t

lemma next (n : ℕ) : walk (z n) 1 = z (n+1) := by
  ext <;> simp [walk,along,z,A,ratio,pow_succ] <;> ring

lemma square (n : ℕ) : ((-ratio)^n)^2 = (ratio^n)^2 := by
  rw [←pow_mul, mul_comm, pow_mul, neg_sq, ←pow_mul, mul_comm,pow_mul]

lemma optimal (n : ℕ) (t : ℝ) (ht : t ≠ 1) :
    f (z (n+1)) < f (walk (z n) t) := by
  have id : f (walk (z n) t) - f (walk (z n) 1) =
      (ratio^n)^2 * (t-1)^2 := by
    have e := square n
    simp only [f,dot,A,walk,along,z,Prod.fst_neg,Prod.snd_neg]
    linear_combination (199/200 * t^2 - t + 1/200) * e
  rw [next] at id
  have r : 0 < ratio := by norm_num [ratio]
  exact sub_pos.mp (id ▸ mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr ht)))

lemma sizes (n : ℕ) : size (z n) = ratio^n * size z₀ := by
  have r : 0 < ratio := by norm_num [ratio]
  have e : dot (z n) (A (z n)) = (ratio^n)^2 * dot z₀ (A z₀) := by
    simp only [dot,A,z,z₀]
    linear_combination (100/199) * square n
  unfold size
  rw [e,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]

set_option exponentiation.threshold 1000 in
lemma bounds : ratio^688 < 1/1000 ∧ 1/1000 < ratio^687 := by
  norm_num [ratio]

set_option maxRecDepth 8192 in
theorem valley :
    (∀ x, x ≠ (0,0) → f (0,0) < f x) ∧
    z 0 = z₀ ∧
    (∀ n, walk (z n) 1 = z (n+1) ∧
      ∀ t, t ≠ 1 → f (z (n+1)) < f (walk (z n) t)) ∧
    (∀ n, size (z n) = ratio^n * size z₀) ∧
    (∀ n < 688, size z₀ / 1000 < size (z n)) ∧
    size (z 688) < size z₀ / 1000 ∧
    (let s := start A (0,0) z₀
     (cg A s).x ≠ (0,0) ∧ (cg A (cg A s)).x = (0,0)) := by
  have pos : 0 < size z₀ := by unfold size z₀ dot A; norm_num
  have r : 0 < ratio := by norm_num [ratio]
  have d : size z₀ / 1000 = 1 / 1000 * size z₀ := by ring
  refine ⟨?_,by simp [z,z₀],fun n => ⟨next n,optimal n⟩,sizes,?_,?_,?_⟩
  · rintro ⟨x,y⟩ h
    simp [f,dot,A] at *
    by_cases hx : x = 0
    · have hy : y ≠ 0 := h hx
      nlinarith [sq_pos_of_ne_zero hy]
    · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg y]
  · intro n hn
    rw [sizes]
    have h := pow_le_pow_of_le_one r.le (show ratio ≤ 1 by norm_num [ratio])
      (show n ≤ 687 by omega)
    rw [d]
    exact mul_lt_mul_of_pos_right (bounds.2.trans_le h) pos
  · rw [sizes]
    rw [d]
    exact mul_lt_mul_of_pos_right bounds.1 pos
  · norm_num [start,cg,A,alpha,along,dot,z₀]

end
end Arche.Lessons.Astra.ClaimsDevLinNumericDescentNarrowValley1.Examples
