import Mathlib

noncomputable section
open Real
namespace Arche.Lessons.Surfaces.Clairaut

abbrev V := ℝ × ℝ × ℝ
def dot (a b : V) := a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2
def cross (a b : V) : V :=
  (a.2.1*b.2.2-a.2.2*b.2.1, a.2.2*b.1-a.1*b.2.2, a.1*b.2.1-a.2.1*b.1)
def du (f : ℝ → ℝ → V) (u v : ℝ) := deriv (fun s => f s v) u

lemma constant {I : Set ℝ} (hI : Set.OrdConnected I) {f : ℝ → ℝ}
    (h : ∀ t ∈ I, HasDerivAt f 0 t) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    f s = f t := by
  have aux {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) : f b = f a := by
    have d := fun x hx => h x (hI.out ha hb hx)
    exact constant_of_has_deriv_right_zero
      (fun x hx => (d x hx).continuousAt.continuousWithinAt)
      (fun x hx => (d x ⟨hx.1,hx.2.le⟩).hasDerivWithinAt) b ⟨hab,le_rfl⟩
  rcases le_total s t with e|e
  · exact (aux hs ht e).symm
  · exact aux ht hs e

def momentum (x y : ℝ → ℝ) (t : ℝ) := x t * deriv y t - y t * deriv x t

lemma conservation {I : Set ℝ} (hI : Set.OrdConnected I) (x y : ℝ → ℝ)
    (dx : ∀ t ∈ I, DifferentiableAt ℝ x t)
    (dy : ∀ t ∈ I, DifferentiableAt ℝ y t)
    (ddx : ∀ t ∈ I, DifferentiableAt ℝ (deriv x) t)
    (ddy : ∀ t ∈ I, DifferentiableAt ℝ (deriv y) t)
    (normal : ∀ t ∈ I, -y t * deriv (deriv x) t + x t * deriv (deriv y) t = 0)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    momentum x y s = momentum x y t := by
  apply constant hI _ hs ht
  intro a ha
  have d := ((dx a ha).hasDerivAt.mul (ddy a ha).hasDerivAt).sub
    ((dy a ha).hasDerivAt.mul (ddx a ha).hasDerivAt)
  unfold momentum
  convert d using 1
  linear_combination -(normal a ha)


def X (r z : ℝ → ℝ) (u v : ℝ) : V := (r v*cos u,r v*sin u,z v)

lemma angular (r z : ℝ → ℝ) (u v : ℝ) :
    du (X r z) u v = (-(r v*sin u),r v*cos u,0) := by
  unfold du X
  simpa using (((hasDerivAt_cos u).const_mul (r v)).prodMk
    (((hasDerivAt_sin u).const_mul (r v)).prodMk (hasDerivAt_const u (z v)))).deriv

/-- geo.surfaces.clairaut.proof. The angle is specified by its Euclidean cosine. -/
theorem clairaut {I : Set ℝ} (hI : Set.OrdConnected I)
    (r z u v α : ℝ → ℝ) (hr : ∀ a ∈ I, 0 < r (v a))
    (x y w : ℝ → ℝ)
    (path : ∀ a ∈ I, (x a,y a,w a) = X r z (u a) (v a))
    (dx : ∀ a ∈ I, DifferentiableAt ℝ x a)
    (dy : ∀ a ∈ I, DifferentiableAt ℝ y a)
    (ddx : ∀ a ∈ I, DifferentiableAt ℝ (deriv x) a)
    (ddy : ∀ a ∈ I, DifferentiableAt ℝ (deriv y) a)
    (geo : ∀ a ∈ I, ∃ (k : ℝ) (b : V),
      (deriv (deriv x) a,deriv (deriv y) a,deriv (deriv w) a) =
        k • cross (du (X r z) (u a) (v a)) b)
    (speed : ∀ a ∈ I, dot (deriv x a,deriv y a,deriv w a)
      (deriv x a,deriv y a,deriv w a) = 1)
    (angle : ∀ a ∈ I, let d := du (X r z) (u a) (v a)
                      let q := (deriv x a,deriv y a,deriv w a)
                      dot q d = √(dot q q) * √(dot d d) * cos (α a))
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    r (v s)*cos (α s) = r (v t)*cos (α t) := by
  have axis (a) (ha : a ∈ I) : du (X r z) (u a) (v a) = (-y a,x a,0) := by
    have p := path a ha
    simp [X] at p
    rw [angular,p.1,p.2.1]
  have eq (a) (ha : a ∈ I) : momentum x y a = r (v a)*cos (α a) := by
    have len : dot (du (X r z) (u a) (v a)) (du (X r z) (u a) (v a)) = r (v a)^2 := by
      rw [angular]
      simp only [dot]
      linear_combination r (v a)^2 * sin_sq_add_cos_sq (u a)
    have h := angle a ha
    dsimp only at h
    rw [speed a ha,len,sqrt_one,sqrt_sq (hr a ha).le,axis a ha] at h
    unfold momentum
    simp only [dot] at h
    linear_combination h
  rw [← eq s hs,← eq t ht]
  apply conservation hI x y dx dy ddx ddy _ hs ht
  intro a ha
  obtain ⟨k,b,h⟩ := geo a ha
  rw [axis a ha] at h
  simp [cross] at h
  rw [h.1,h.2.1]
  ring

end Arche.Lessons.Surfaces.Clairaut
