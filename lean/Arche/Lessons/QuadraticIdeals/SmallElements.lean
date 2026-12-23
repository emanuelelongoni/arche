import Mathlib
noncomputable section
namespace Arche.Lessons.QuadraticIdeals.SmallElements
open Real Ideal
abbrev Point := ℝ × ℝ
def det (u v : Point) := u.1*v.2-u.2*v.1
def lattice (u v : Point) (i j : ℤ) : Point :=
  (i*u.1+j*v.1,i*u.2+j*v.2)

-- The two planar instances of geo.lattice.minkowski-compact,
-- with the disc and diamond areas substituted.
structure Minkowski : Prop where
  disc : ∀ u v : Point, det u v ≠ 0 → ∀ r : ℝ, 0 ≤ r → π*r^2 = 4*|det u v| →
    ∃ i j, lattice u v i j ≠ 0 ∧ (lattice u v i j).1^2+(lattice u v i j).2^2 ≤ r^2
  diamond : ∀ u v : Point, det u v ≠ 0 → ∀ r : ℝ, 0 ≤ r → 2*r^2 = 4*|det u v| →
    ∃ i j, lattice u v i j ≠ 0 ∧ |(lattice u v i j).1|+|(lattice u v i j).2| ≤ r

def emb (D x y : ℝ) : Point :=
  if D < 0 then (x+y*D/2,y*√|D|/2)
  else (x+y*(D+√D)/2,x+y*(D-√D)/2)
def cost (D : ℝ) := if D < 0 then 2/π*√|D| else 1/2*√D
def size (D : ℝ) (z : Point) := if D < 0 then z.1^2+z.2^2 else |z.1*z.2|

lemma normFormula (D x y : ℝ) :
    size D (emb D x y) = |x^2+D*x*y+(D^2-D)/4*y^2| := by
  unfold size emb
  split
  · rename_i h
    dsimp
    have e : x^2+D*x*y+(D^2-D)/4*y^2 = (x+y*D/2)^2+(y*√|D|/2)^2 := by
      have sqr := Real.sq_sqrt (abs_nonneg D)
      rw [abs_of_neg h] at sqr ⊢
      linear_combination -(y^2/4)*sqr
    rw [e]; symm; apply abs_of_nonneg; positivity
  · rename_i h
    dsimp
    congr 1
    linear_combination -(y^2/4)*(Real.sq_sqrt (le_of_not_gt h))

lemma planar (M : Minkowski) (D a b c n : ℝ) (hd : D ≠ 0) (hn : 0 < n)
    (idx : c^2*a = n) :
    ∃ i j : ℤ, emb D (i*(c*a)+j*(c*b)) (j*c) ≠ 0 ∧
      size D (emb D (i*(c*a)+j*(c*b)) (j*c)) ≤ cost D*n := by
  let u := emb D (c*a) 0
  let v := emb D (c*b) c
  have E (i j : ℤ) : emb D (i*(c*a)+j*(c*b)) (j*c) = lattice u v i j := by
    unfold u v lattice emb
    split <;> apply Prod.ext <;> dsimp <;> ring
  have scale : det u v = n * det (emb D 1 0) (emb D 0 1) := by
    unfold u v det emb
    rw [← idx]
    split <;> dsimp <;> ring
  by_cases h : D < 0
  · have area : det u v = √|D| *n/2 := by rw [scale]; simp [det,emb,h]; ring
    have pos : 0 < √|D| := sqrt_pos.2 (abs_pos.mpr hd)
    let r := √(2/π*√|D| *n)
    have sqr : r^2 = 2/π*√|D| *n := Real.sq_sqrt (by positivity)
    have hp : 0 < det u v := by rw [area]; positivity
    obtain ⟨i,j,nz,bnd⟩ := M.disc u v hp.ne' r (sqrt_nonneg _) (by
      rw [sqr,abs_of_pos hp,area]; field_simp; ring)
    rw [sqr] at bnd
    exact ⟨i,j,by rw [E]; exact nz,by rw [E]; simpa [size,cost,h] using bnd⟩
  · have d : 0 < D := lt_of_le_of_ne (le_of_not_gt h) hd.symm
    have area : det u v = -(√D*n) := by rw [scale]; simp [det,emb,h]; ring
    let r := √(2*√D*n)
    have sqr : r^2 = 2*√D*n := Real.sq_sqrt (by positivity)
    have hp : det u v < 0 := by rw [area]; exact neg_neg_of_pos (by positivity)
    obtain ⟨i,j,nz,bnd⟩ := M.diamond u v hp.ne r (sqrt_nonneg _) (by
      rw [sqr,abs_of_neg hp,area]; ring)
    refine ⟨i,j,by rw [E]; exact nz,?_⟩
    rw [E]
    simp only [size,cost,ite_eq_right h,abs_mul]
    have sq := pow_le_pow_left₀ (by positivity) bnd 2
    nlinarith [sq_nonneg (|(lattice u v i j).1| - |(lattice u v i j).2|)]

variable {R C : Type} [CommRing R] [CommGroup C]
abbrev N (I : Ideal R) : ℝ := Nat.card (R ⧸ I)
structure Data (R C : Type) [CommRing R] [CommGroup C] (D : ℝ) where
  w : R
  pos : ∀ I : Ideal R, I ≠ ⊥ → 0 < N I
  basis : ∀ I : Ideal R, I ≠ ⊥ → ∃ a b c : ℤ, (c:ℝ)^2*a = N I ∧
    (↑(c*a) : R) ∈ I ∧ (↑(c*b) : R)+c*w ∈ I
  zero : ∀ x y : ℤ, (x:R)+y*w = 0 → emb D x y = 0
  norm : ∀ x y : ℤ, (x:R)+y*w ≠ 0 → N (span {(x:R)+y*w}) =
    |(x:ℝ)^2+D*x*y+(D^2-D)/4*y^2|
  div : ∀ I : Ideal R, I ≠ ⊥ → ∀ a ∈ I, a ≠ 0 → ∃ K, span {a} = I*K
  mul : ∀ I K : Ideal R, I ≠ ⊥ → K ≠ ⊥ → N (I*K) = N I*N K
  cl : Ideal R → C
  rep : ∀ c, ∃ I, I ≠ ⊥ ∧ cl I = c
  principal : ∀ I K : Ideal R, ∀ a : R, a ≠ 0 → span {a} = I*K → cl I * cl K = 1

/-- nt.ideals.small-elements.proof, both signs and the inverse-class construction. -/
theorem smallElements {D : ℝ} (hd : D ≠ 0) (M : Minkowski) (F : Data R C D) :
    (∀ I : Ideal R, I ≠ ⊥ → ∃ a ∈ I, a ≠ 0 ∧ N (span {a}) ≤ cost D*N I) ∧
    (∀ c, ∃ K, K ≠ ⊥ ∧ F.cl K = c ∧ N K ≤ cost D) := by
  have small (I : Ideal R) (h : I ≠ ⊥) : ∃ a ∈ I, a ≠ 0 ∧ N (span {a}) ≤ cost D*N I := by
    obtain ⟨a,b,c,idx,u,v⟩ := F.basis I h
    obtain ⟨i,j,z,bnd⟩ := planar M D a b c _ hd (F.pos I h) idx
    let x := i*(c*a)+j*(c*b)
    let y := j*c
    have ne : (x:R)+y*F.w ≠ 0 := by
      intro e
      apply z
      simpa [x,y] using F.zero x y e
    refine ⟨_,?_,ne,?_⟩
    · convert I.add_mem (I.mul_mem_left (i:R) u) (I.mul_mem_left (j:R) v) using 1
      unfold x y; push_cast; ring
    · rw [F.norm x y ne,← normFormula]
      simpa [x,y] using bnd
  refine ⟨small,fun c => ?_⟩
  obtain ⟨I,i,ci⟩ := F.rep c⁻¹
  obtain ⟨a,m,n,b⟩ := small I i
  obtain ⟨K,e⟩ := F.div I i a m n
  have k : K ≠ ⊥ := by intro z; simp [z,n] at e
  have cl := F.principal I K a n e
  rw [ci,inv_mul_eq_one] at cl
  rw [e,F.mul I K i k,mul_comm (cost D)] at b
  exact ⟨K,k,cl.symm,le_of_mul_le_mul_left b (F.pos I i)⟩
end Arche.Lessons.QuadraticIdeals.SmallElements
