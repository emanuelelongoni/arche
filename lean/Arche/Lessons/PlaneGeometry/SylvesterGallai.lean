import Mathlib

noncomputable section
namespace Arche.Lessons.PlaneGeometry.SylvesterGallai
open Complex
open scoped Classical

def coord (a b x : ℂ) := (x-a)/(b-a)
def line (a b : ℂ) := {x | (coord a b x).im = 0}
def height (a b x : ℂ) := normSq (b-a) * (coord a b x).im^2

lemma recover {a b : ℂ} (h : a ≠ b) (x : ℂ) :
    a + coord a b x * (b-a) = x := by
  rw [coord, div_mul_cancel₀ _ (sub_ne_zero.mpr h.symm)]; ring

lemma onLine {a b x : ℂ} (h : a ≠ b) (hx : x ∈ line a b) :
    a + ((coord a b x).re : ℂ)*(b-a) = x := by
  have e : ((coord a b x).re : ℂ) = coord a b x := by
    apply Complex.ext <;> simp [show (coord a b x).im = 0 from hx]
  rw [e,recover h]

lemma nearer {a b p : ℂ} (h : a ≠ b) (off : (coord a b p).im ≠ 0)
    (x y : ℝ) (ne : x ≠ y) (close : (x-y)^2 ≤ ((coord a b p).re-y)^2) :
    let X := a+(x:ℂ)*(b-a)
    let Y := a+(y:ℂ)*(b-a)
    0 < height Y p X ∧ height Y p X < height a b p := by
  let z := coord a b p
  let u := z-y
  have hi : u.im ≠ 0 := by simpa [u,z] using off
  have hu : u ≠ 0 := by intro e; apply hi; rw [e]; rfl
  have d := sub_ne_zero.mpr h.symm
  have dp : p-(a+(y:ℂ)*(b-a)) = u*(b-a) := by
    unfold u z; linear_combination -recover h p
  have dx : a+(x:ℂ)*(b-a)-(a+(y:ℂ)*(b-a)) = ((x:ℂ)-y)*(b-a) := by ring
  have strict : (x-y)^2 < normSq u := by
    rw [normSq_apply]
    have r : u.re = z.re-y := by simp [u]
    rw [r]; change _ ≤ (z.re-y)^2 at close
    nlinarith [sq_pos_of_ne_zero hi]
  have np := normSq_pos.mpr hu
  have nd := normSq_pos.mpr d
  have pos := mul_pos nd (sq_pos_of_ne_zero off)
  have f : height (a+(y:ℂ)*(b-a)) p (a+(x:ℂ)*(b-a)) =
      height a b p * (x-y)^2 / normSq u := by
    unfold height
    unfold coord at *
    rw [dp, dx, mul_div_mul_right _ _ d, normSq_mul, Complex.div_im]
    have i : u.im = ((p-a)/(b-a)).im := by simp [u,z,coord]
    rw [i]; simp only [sub_re, sub_im, ofReal_re, ofReal_im]
    field_simp; ring
  dsimp only
  rw [f]
  exact ⟨div_pos (mul_pos pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))) np,
    (div_lt_iff₀ np).2 (mul_lt_mul_of_pos_left strict pos)⟩

lemma choosePair (t q : ℝ) (h : t ≠ 0) (k : t ≠ 1) :
    ∃ x ∈ ({0,1,t} : Set ℝ), ∃ y ∈ ({0,1,t} : Set ℝ),
      x ≠ y ∧ (x-y)^2 ≤ (q-y)^2 := by
  have mid (x y z : ℝ) (a : x < y) (b : y < z)
      (hx : x ∈ ({0,1,t} : Set ℝ)) (hy : y ∈ ({0,1,t} : Set ℝ))
      (hz : z ∈ ({0,1,t} : Set ℝ)) :
      ∃ u ∈ ({0,1,t} : Set ℝ), ∃ v ∈ ({0,1,t} : Set ℝ),
        u ≠ v ∧ (u-v)^2 ≤ (q-v)^2 := by
    rcases le_total q y with e|e
    · exact ⟨y,hy,z,hz,b.ne,by nlinarith [mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr b.le)]⟩
    · exact ⟨y,hy,x,hx,a.ne',by nlinarith [mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr a.le)]⟩
  rcases h.lt_or_gt with a|a
  · exact mid t 0 1 a zero_lt_one (by simp) (by simp) (by simp)
  rcases k.lt_or_gt with b|b
  · exact mid 0 t 1 a b (by simp) (by simp) (by simp)
  exact mid 0 1 t zero_lt_one b (by simp) (by simp) (by simp)

/-- geo.plane.sylvester-gallai.proof. Noncollinearity is a nonincident triple. -/
theorem ordinary (M : Finset ℂ)
    (nc : ∃ a ∈ M, ∃ b ∈ M, ∃ p ∈ M, p ∉ line a b) :
    ∃ a ∈ M, ∃ b ∈ M, a ≠ b ∧ ∀ x ∈ M, x ∈ line a b → x=a ∨ x=b := by
  let H := fun t : ℂ × ℂ × ℂ => height t.1 t.2.1 t.2.2
  let T := (M ×ˢ M ×ˢ M).filter fun t => 0 < H t
  have nonempty : T.Nonempty := by
    obtain ⟨a,ma,b,mb,p,mp,h⟩ := nc
    have d : b ≠ a := by rintro rfl; simp [line,coord] at h
    have e : (coord a b p).im ≠ 0 := h
    exact ⟨(a,b,p), Finset.mem_filter.mpr ⟨by simp [ma,mb,mp],
      mul_pos (normSq_pos.mpr (sub_ne_zero.mpr d)) (sq_pos_of_ne_zero e)⟩⟩
  obtain ⟨⟨a,b,p⟩,ht,minimal⟩ := Finset.exists_min_image T H nonempty
  simp only [T,Finset.mem_filter,Finset.mem_product,H] at ht
  obtain ⟨⟨ma,mb,mp⟩,pos⟩ := ht
  have h : a ≠ b := by rintro rfl; simp [height] at pos
  have off : (coord a b p).im ≠ 0 := by intro e; simp [height,e] at pos
  refine ⟨a,ma,b,mb,h,?_⟩
  intro c mc hc
  by_contra bad
  let t := (coord a b c).re
  let F := fun x : ℝ => a+(x:ℂ)*(b-a)
  have e : F t = c := onLine h hc
  have f : F 0 = a := by simp [F]
  have g : F 1 = b := by simp [F]
  have mem : ∀ x ∈ ({0,1,t} : Set ℝ), F x ∈ M := by
    intro x hx; simp at hx
    rcases hx with rfl|rfl|rfl <;> simp [e,f,g,ma,mb,mc]
  obtain ⟨x,mx,y,my,ne,le⟩ := choosePair t (coord a b p).re
    (fun z => bad (.inl (e.symm.trans ((congrArg F z).trans f))))
    (fun z => bad (.inr (e.symm.trans ((congrArg F z).trans g))))
  have k := nearer h off x y ne le
  exact k.2.not_ge (minimal (F y,p,F x) (Finset.mem_filter.mpr
    ⟨by simp [mem x mx,mem y my,mp],k.1⟩))

end Arche.Lessons.PlaneGeometry.SylvesterGallai
