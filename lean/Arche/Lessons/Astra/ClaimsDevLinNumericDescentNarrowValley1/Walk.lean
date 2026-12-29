import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinNumericDescentNarrowValley1.Walk

open Matrix Set
noncomputable section

variable {n : ℕ}
abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Table (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def f (A : Table n) (b x : Vec n) : ℝ := x ⬝ᵥ (A *ᵥ x) / 2 - b ⬝ᵥ x

variable {A : Table n} {b : Vec n}

lemma sym (hA : A.IsHermitian) (x y : Vec n) :
    x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  simpa only [hA.isSymm.eq] using dotProduct_transpose_mulVec A x y

lemma positive (hA : A.IsHermitian) (hp : ∀ i, 0 < hA.eigenvalues i)
    (x : Vec n) (hx : x ≠ 0) : 0 < x ⬝ᵥ (A *ᵥ x) := by
  simpa using (hA.posDef_iff_eigenvalues_pos.mpr hp).dotProduct_mulVec_pos hx

theorem solution (hA : A.IsHermitian) (z : Vec n) (hz : A *ᵥ z = b) :
    (∀ x, f A b x = f A b z + (x-z) ⬝ᵥ (A *ᵥ (x-z)) / 2) ∧
    ((∀ i, 0 < hA.eigenvalues i) → ∀ x, x ≠ z → f A b z < f A b x) := by
  have eq (x) : f A b x = f A b z + (x-z) ⬝ᵥ (A *ᵥ (x-z)) / 2 := by
    rw [← hz, f, f, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      sym hA z x, dotProduct_comm (A *ᵥ z) x, dotProduct_comm (A *ᵥ z) z]
    ring
  refine ⟨eq,fun hp x hx => ?_⟩
  rw [eq x]
  exact lt_add_of_pos_right _ (half_pos (positive hA hp _ (sub_ne_zero.mpr hx)))

theorem conjugate (A : Table n) (b p q x : Vec n) (h : p ⬝ᵥ (b - A *ᵥ x) = 0) :
    (∀ t : ℝ, p ⬝ᵥ (b - A *ᵥ (x + t • q)) = 0) ↔ p ⬝ᵥ (A *ᵥ q) = 0 := by
  simp only [mulVec_add, mulVec_smul, ← sub_sub, dotProduct_sub p (b - A *ᵥ x),
    h, dotProduct_smul, smul_eq_mul]
  exact ⟨fun ht => by simpa using ht 1, fun he t => by simp [he]⟩

def axes (p : ℕ → Vec n) (k : ℕ) := Submodule.span ℝ (p '' Iio k)

lemma split (p : ℕ → Vec n) (k : ℕ) (u : Vec n) :
    u ∈ axes p (k+1) ↔ ∃ t : ℝ, ∃ v ∈ axes p k, u = t • p k + v := by
  unfold axes
  rw [show Iio (k+1) = insert k (Iio k) by ext; simp, image_insert_eq,
    Submodule.mem_span_insert]

lemma perpendicular {p : ℕ → Vec n} {k : ℕ} (h : ∀ i < k, p k ⬝ᵥ (A *ᵥ p i) = 0)
    {u : Vec n} (hu : u ∈ axes p k) : p k ⬝ᵥ (A *ᵥ u) = 0 := by
  refine Submodule.span_induction (p := fun v _ => p k ⬝ᵥ (A *ᵥ v) = 0) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨i,hi,rfl⟩
    exact h i hi
  · simp
  · intro x y _ _ hx hy
    rw [mulVec_add,dotProduct_add,hx,hy,add_zero]
  · intro t x _ hx
    rw [mulVec_smul,dotProduct_smul,hx,smul_zero]

def cost (A : Table n) (b z p : Vec n) (t : ℝ) :=
  t^2 * (p ⬝ᵥ (A *ᵥ p)) / 2 - t * (p ⬝ᵥ (b - A *ᵥ z))

lemma separate (hA : A.IsHermitian) (b z p u : Vec n) (t : ℝ)
    (hu : p ⬝ᵥ (A *ᵥ u) = 0) :
    f A b (z + u + t • p) = f A b (z + u) + cost A b z p t := by
  unfold f cost
  rw [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
    smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_add,
    dotProduct_smul, sym hA (z+u) p, mulVec_add, dotProduct_add p, hu, dotProduct_sub,
    dotProduct_comm b p]
  simp only [smul_eq_mul]
  ring

/-- The extra cost along the next axis is a strict quadratic, so its
minimizer beats every other choice, by testing their midpoint. -/
lemma strict_cost {z p : Vec n} {a : ℝ} (hp : 0 < p ⬝ᵥ (A *ᵥ p))
    (hm : ∀ t, cost A b z p a ≤ cost A b z p t) (t : ℝ) (hne : t ≠ a) :
    cost A b z p a < cost A b z p t := by
  have mid := hm ((t+a)/2)
  unfold cost at *
  linarith [mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hp]

/-- At each step the new point lies on the required line and minimizes f
there. The endpoint belongs to the translated span and strictly beats every
other point of it, including when there are no steps. -/
theorem walk (hA : A.IsHermitian) (hp : ∀ i, 0 < hA.eigenvalues i)
    (b : Vec n) (p x : ℕ → Vec n) (k : ℕ)
    (hn : ∀ i < k, p i ≠ 0)
    (hc : ∀ i < k, ∀ j < k, i ≠ j → p i ⬝ᵥ (A *ᵥ p j) = 0)
    (hs : ∀ i < k, ∃ a : ℝ, x (i+1) = x i + a • p i ∧
      ∀ t : ℝ, f A b (x (i+1)) ≤ f A b (x i + t • p i)) :
    x k - x 0 ∈ axes p k ∧
    ∀ y, y - x 0 ∈ axes p k → y ≠ x k → f A b (x k) < f A b y := by
  induction k with
  | zero =>
    simp [axes,sub_eq_zero]
  | succ k ih =>
    obtain ⟨hm,hstrict⟩ := ih (fun i hi => hn i (by omega))
      (fun i hi j hj => hc i (by omega) j (by omega)) (fun i hi => hs i (by omega))
    obtain ⟨a,ha,hbest⟩ := hs k (by omega)
    have sep (u : Vec n) (hu : u ∈ axes p k) (t : ℝ) :=
      separate hA b (x 0) (p k) u t
        (perpendicular (fun i hi => hc k (by omega) i (by omega) (by omega)) hu)
    have now (t : ℝ) : f A b (x k + t • p k) = f A b (x k) + cost A b (x 0) (p k) t := by
      simpa only [add_sub_cancel] using sep _ hm t
    have low (t : ℝ) : cost A b (x 0) (p k) a ≤ cost A b (x 0) (p k) t := by
      have h := hbest t
      rw [ha,now,now] at h
      exact le_of_add_le_add_left h
    constructor
    · exact (split p k _).mpr ⟨a,_,hm,by rw [ha]; abel⟩
    intro y hy ne
    obtain ⟨t,u,hu,e⟩ := (split p k _).mp hy
    have ey : y = x 0 + u + t • p k := by rw [sub_eq_iff_eq_add.mp e]; abel
    rw [ha,now,ey,sep _ hu]
    by_cases h : x 0 + u = x k
    · rw [h]
      have hne : t ≠ a := by
        rintro rfl
        exact ne (by rw [ey,h,ha])
      exact add_lt_add_right (strict_cost (positive hA hp _ (hn k (by omega))) low t hne) _
    · exact add_lt_add_of_lt_of_le (hstrict _ (by simpa using hu) h) (low t)

end
end Arche.Lessons.Astra.ClaimsDevLinNumericDescentNarrowValley1.Walk
