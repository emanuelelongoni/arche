import Mathlib
open Set ComplexConjugate
noncomputable section
namespace Arche.Lessons.LatticePoints.ReducedBasis

def det (v w : ℂ) := v.re*w.im-v.im*w.re
def dot (v w : ℂ) := v.re*w.re+v.im*w.im
def span (a b : ℂ) : Set ℂ := {x | ∃ k l : ℤ, x = k*a+l*b}
def Basis (a b v w : ℂ) := det v w ≠ 0 ∧ span v w = span a b
def Reduced (v w : ℂ) := ‖v‖ ≤ ‖w‖ ∧ |dot v w| ≤ ‖v‖^2/2

variable {a b v w : ℂ}

private lemma swap (x y : ℂ) : det x y = -det y x := by unfold det; ring

private lemma combine (x y z : ℂ) (k l : ℤ) :
    det x (k*y+l*z) = k*det x y+l*det x z := by simp [det]; ring

private lemma bound (x y : ℂ) : |det x y| ≤ ‖x‖*‖y‖ := by
  simpa [det, show (conj x*y).im = det x y by simp [det]; ring] using
    (Complex.abs_im_le_norm (conj x*y))

private lemma finiteRows (h : det a b ≠ 0) (R : ℝ) :
    {p : ℤ × ℤ | ‖p.1*a+p.2*b‖ ≤ R}.Finite := by
  let box (x : ℂ) := ⌈‖x‖*R/|det a b|⌉
  apply ((finite_Icc (-box b) (box b)).prod (finite_Icc (-box a) (box a))).subset
  rintro ⟨k,l⟩ (t : ‖(k:ℂ)*a+l*b‖ ≤ R)
  have aux (x : ℂ) (n : ℤ) (e : |det x (k*a+l*b)| = |(n:ℝ)| * |det a b|) :
      n ∈ Icc (-box x) (box x) := by
    have le : |(n:ℝ)| ≤ ↑(box x) := by
      apply le_trans _ (Int.le_ceil _)
      rw [le_div_iff₀ (abs_pos.mpr h),← e]
      exact (bound _ _).trans (mul_le_mul_of_nonneg_left t (norm_nonneg _))
    exact abs_le.mp (by exact_mod_cast le : |n| ≤ box x)
  have self (x : ℂ) : det x x = 0 := by unfold det; ring
  exact ⟨aux b k (by rw [combine,self,swap b a]; simp [abs_mul]),
    aux a l (by rw [combine,self]; simp [abs_mul])⟩

private lemma shortest (h : det a b ≠ 0) (P : ℂ → Prop) (u : ℂ) (hu : u ∈ span a b)
    (pu : P u) : ∃ v ∈ span a b, P v ∧ ∀ x ∈ span a b, P x → ‖v‖ ≤ ‖x‖ := by
  let S : Set ℂ := {x | x ∈ span a b ∧ P x ∧ ‖x‖ ≤ ‖u‖}
  have fin : S.Finite := by
    apply ((finiteRows h ‖u‖).image fun p => (p.1:ℂ)*a+p.2*b).subset
    rintro x ⟨⟨k,l,rfl⟩,_,t⟩
    exact ⟨(k,l),t,rfl⟩
  obtain ⟨x,⟨hx,px,tx⟩,m⟩ := Set.exists_min_image S (fun z => ‖z‖) fin ⟨u,hu,pu,le_rfl⟩
  exact ⟨x,hx,px,fun y hy py => (le_total ‖y‖ ‖u‖).elim
    (fun t => m y ⟨hy,py,t⟩) (tx.trans ·)⟩

private lemma subMem {x y : ℂ} (hx : x ∈ span a b) (hy : y ∈ span a b) (n : ℤ) :
    x-n*y ∈ span a b := by
  obtain ⟨i,j,rfl⟩ := hx
  obtain ⟨k,l,rfl⟩ := hy
  exact ⟨i-n*k,j-n*l,by push_cast; ring⟩

private lemma coords (h : det v w ≠ 0) (x : ℂ) :
    ∃ s t : ℝ, x = s • v + t • w := by
  refine ⟨det x w / det v w,det v x / det v w,?_⟩
  apply Complex.ext <;> simp <;> field_simp <;> unfold det <;> ring

private lemma strict (h : det v w ≠ 0) {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    ‖s • v + t • w‖ < ‖s • v‖ + ‖t • w‖ := by
  apply norm_add_lt_of_not_sameRay
  intro ray
  obtain ⟨u,i,j,_,_,_,e,f⟩ := ray.exists_eq_smul
  have zero : det (s • v) (t • w) = 0 := by rw [e,f]; simp [det]; ring
  apply mul_ne_zero (mul_ne_zero hs ht) h
  convert zero using 1
  simp [det]; ring

private lemma first (a b : ℂ) : a ∈ span a b := ⟨1,0,by simp⟩
private lemma second (a b : ℂ) : b ∈ span a b := ⟨0,1,by simp⟩

private lemma nz (h : det v w ≠ 0) : v ≠ 0 := by
  rintro rfl; simp [det] at h

private lemma makeBasis (h : det v w ≠ 0) (hv : v ∈ span a b) (hw : w ∈ span a b)
    (m : ∀ x ∈ span a b, x ≠ 0 → ‖v‖ ≤ ‖x‖)
    (n : ∀ x ∈ span a b, det v x ≠ 0 → ‖w‖ ≤ ‖x‖) : Basis a b v w := by
  have vp := norm_pos_iff.mpr (nz h)
  have vw := m w hw (by rintro rfl; simp [det] at h)
  refine ⟨h,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨i,j,rfl⟩
    have z : (0:ℂ) ∈ span a b := ⟨0,0,by simp⟩
    simpa using subMem (subMem z hv (-i)) hw (-j)
  intro x hx
  obtain ⟨s,t,e⟩ := coords h x
  let S := s - ↑(round s)
  let T := t - ↑(round t)
  have hs : |S| ≤ 1/2 := abs_sub_round _
  have ht : |T| ≤ 1/2 := abs_sub_round _
  let y := S • v + T • w
  have E : y = x-round s*v-round t*w := by
    rw [e]; unfold y S T; simp [Complex.real_smul]; ring
  have hy : y ∈ span a b := E.symm ▸ subMem (subMem hx hv (round s)) hw (round t)
  have V : ‖S • v‖ ≤ ‖v‖/2 := by
    rw [norm_smul,Real.norm_eq_abs]; nlinarith
  have W : ‖T • w‖ ≤ ‖w‖/2 := by
    rw [norm_smul,Real.norm_eq_abs]; nlinarith
  have zero : y=0 := by
    by_cases t0 : T = 0
    · by_contra yn
      have l := m y hy yn
      simp [y,t0] at l V
      linarith
    have non : det v y ≠ 0 := by
      rw [show det v y = T*det v w by simp [det,y]; ring]
      exact mul_ne_zero t0 h
    have l := n y hy non
    by_cases s0 : S=0
    · simp [y,s0] at l W
      linarith
    · unfold y at l
      linarith [strict h s0 t0]
  exact ⟨round s,round t,by linear_combination -E + zero⟩

private lemma reduce (h : det a b ≠ 0) : ∃ v w, Basis a b v w ∧ Reduced v w := by
  obtain ⟨v,hv,v0,m⟩ := shortest h (· ≠ 0) a (first _ _) (nz h)
  have other : ∃ u ∈ span a b, det v u ≠ 0 := by
    by_cases t : det v a ≠ 0
    · exact ⟨a,first _ _,t⟩
    push Not at t
    refine ⟨b,second _ _,fun f => v0 ?_⟩
    obtain ⟨s,r,e⟩ := coords h v
    have sr : s=0 ∧ r=0 := by
      constructor
      · apply (mul_eq_zero.mp (show s*det a b=0 by rw [e] at f; simp [det] at f t; unfold det; linarith)).resolve_right h
      · apply (mul_eq_zero.mp (show r*det a b=0 by rw [e] at t; simp [det] at f t; unfold det; linarith)).resolve_right h
    simpa [sr.1,sr.2] using e
  obtain ⟨u,hu,pu⟩ := other
  obtain ⟨w,hw,d,n⟩ := shortest h (fun x => det v x ≠ 0) u hu pu
  have basis := makeBasis d hv hw m n
  have test (k : ℤ) : ‖w‖^2 ≤ ‖w-k*v‖^2 := by
    have same : det v (w-k*v) = det v w := by simp [det]; ring
    exact pow_le_pow_left₀ (norm_nonneg _) (n _ (subMem hw hv k) (same.symm ▸ d)) _
  refine ⟨v,w,basis,m w hw (by rintro rfl; simp [det] at d),?_⟩
  have plus := test (-1)
  have minus := test 1
  simp [Complex.sq_norm,Complex.normSq_apply,dot] at plus minus ⊢
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private lemma changeDet (i j k l : ℤ) (x y : ℂ) :
    det (i*x+j*y) (k*x+l*y) = ↑(i*l-j*k)*det x y := by
  simp [det]; ring

private lemma unitChange (h : Basis a b v w) {i j k l : ℤ}
    (e : v=i*a+j*b) (f : w=k*a+l*b) : i*l-j*k=1 ∨ i*l-j*k= -1 := by
  obtain ⟨p,q,u⟩ := (show a ∈ span v w by rw [h.2]; exact first _ _)
  obtain ⟨r,s,t⟩ := (show b ∈ span v w by rw [h.2]; exact second _ _)
  have fwd : det v w = ↑(i*l-j*k)*det a b := by rw [e,f,changeDet]
  have rev : det a b = ↑(p*s-q*r)*det v w := by rw [u,t,changeDet]
  rw [rev,← mul_assoc] at fwd
  have one : (i*l-j*k)*(p*s-q*r)=1 := by
    exact_mod_cast (mul_right_cancel₀ h.1 (fwd.symm.trans (one_mul _).symm))
  exact Int.isUnit_iff.mp ⟨⟨_,_,one,(mul_comm _ _).trans one⟩,rfl⟩

private lemma covol (h : Basis a b v w) : |det v w| = |det a b| := by
  obtain ⟨i,j,e⟩ := (show v ∈ span a b by rw [← h.2]; exact first _ _)
  obtain ⟨k,l,f⟩ := (show w ∈ span a b by rw [← h.2]; exact second _ _)
  rcases unitChange h e f with t|t <;> rw [e,f,changeDet,t] <;> simp
private lemma quadratic (c d : ℤ) (h : c ≠ 0 ∨ d ≠ 0) :
    1 ≤ (c : ℝ)^2 - |(c : ℝ)*d| + (d : ℝ)^2 := by
  have t : 1 ≤ c^2 - |c*d| + d^2 := by
    have pos : 0 < c^2+d^2 := by
      rcases h with h|h
      · nlinarith [sq_pos_of_ne_zero h,sq_nonneg d]
      · nlinarith [sq_pos_of_ne_zero h,sq_nonneg c]
    have ge : 0 < c^2 - |c*d| + d^2 := by
      rcases le_total 0 (c*d) with p|p
      · rw [abs_of_nonneg p]; nlinarith [sq_nonneg (c-d)]
      · rw [abs_of_nonpos p]; nlinarith [sq_nonneg (c+d)]
    omega
  exact_mod_cast t
private lemma minimal (r : Reduced v w) (x : ℂ) (hx : x ∈ span v w) (x0 : x ≠ 0) :
    ‖v‖ ≤ ‖x‖ := by
  obtain ⟨k,l,rfl⟩ := hx
  have q := quadratic k l (by by_contra! h; simp [h.1,h.2] at x0)
  have expansion : ‖k*v+l*w‖^2 = (k:ℝ)^2*‖v‖^2+2*k*l*dot v w+(l:ℝ)^2*‖w‖^2 := by
    simp [Complex.sq_norm,Complex.normSq_apply,dot]; ring
  have cross := mul_le_mul_of_nonneg_left r.2 (abs_nonneg ((k:ℝ)*l))
  rw [← abs_mul] at cross
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [expansion]
  linarith [neg_le_abs ((k:ℝ)*l*dot v w),mul_le_mul_of_nonneg_right q (sq_nonneg ‖v‖),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) r.1 2) (sq_nonneg (l:ℝ))]

private lemma estimate (h : Basis a b v w) (r : Reduced v w) :
    ‖v‖^2 ≤ 2*|det a b|/Real.sqrt 3 ∧
    (‖v‖^2 = 2*|det a b|/Real.sqrt 3 ↔ ‖v‖=‖w‖ ∧ |dot v w|=‖v‖^2/2) := by
  rw [← covol h]
  have p := norm_pos_iff.mpr (nz h.1)
  have identity : |det v w|^2 = ‖v‖^2*‖w‖^2-|dot v w|^2 := by
    simp [sq_abs,Complex.sq_norm,Complex.normSq_apply,det,dot]; ring
  have A := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le r.1 2) (sq_nonneg ‖v‖)
  have B := pow_le_pow_left₀ (abs_nonneg _) r.2 2
  have root : 0 < Real.sqrt 3 := by positivity
  have formula : (‖v‖^2*Real.sqrt 3)^2 = ‖v‖^4*3 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]; ring
  rw [le_div_iff₀ root,eq_div_iff root.ne']
  refine ⟨le_of_sq_le_sq (by linarith) (by positivity),?_,?_⟩
  · intro eq
    rw [eq] at formula
    have e : ‖v‖^2=‖w‖^2 := mul_left_cancel₀ (pow_ne_zero 2 p.ne') (by linarith)
    exact ⟨by nlinarith [r.1],by nlinarith [abs_nonneg (dot v w)]⟩
  · rintro ⟨e,f⟩
    rw [← e,f] at identity
    nlinarith [abs_nonneg (det v w),show 0 ≤ ‖v‖^2*Real.sqrt 3 by positivity]


-- The two choices of sign give the two possible diagonals of the cell.
def Equilateral (v w : ℂ) :=
  ‖v‖ = ‖w‖ ∧ (‖w-v‖ = ‖v‖ ∨ ‖w+v‖ = ‖v‖)

private lemma equilateral (v w : ℂ) :
    (‖v‖=‖w‖ ∧ |dot v w|=‖v‖^2/2) ↔ Equilateral v w := by
  have sub : ‖w-v‖^2 = ‖w‖^2+‖v‖^2-2*dot v w := by
    simp [Complex.sq_norm,Complex.normSq_apply,dot]; ring
  have add : ‖w+v‖^2 = ‖w‖^2+‖v‖^2+2*dot v w := by
    simp [Complex.sq_norm,Complex.normSq_apply,dot]; ring
  unfold Equilateral
  constructor
  · rintro ⟨e,f⟩
    rw [← e] at sub add
    refine ⟨e,?_⟩
    rcases le_total 0 (dot v w) with t|t
    · rw [abs_of_nonneg t] at f
      left; nlinarith [norm_nonneg v,norm_nonneg (w-v)]
    · rw [abs_of_nonpos t] at f
      right; nlinarith [norm_nonneg v,norm_nonneg (w+v)]
  · rintro ⟨e,t|t⟩
    · rw [← e,t] at sub
      exact ⟨e,by rw [show dot v w = ‖v‖^2/2 by linarith,abs_of_nonneg (by positivity)]⟩
    · rw [← e,t] at add
      exact ⟨e,by rw [show dot v w = -(‖v‖^2/2) by linarith,abs_neg,abs_of_nonneg (by positivity)]⟩

/-- geo.lattice.reduced-basis.proof -/
theorem reducedBasis (h : det a b ≠ 0) :
    (∃ v w, Basis a b v w ∧ Reduced v w) ∧
    ∀ v w, Basis a b v w → Reduced v w →
      v ∈ span a b ∧ v ≠ 0 ∧ (∀ x ∈ span a b, x ≠ 0 → ‖v‖ ≤ ‖x‖) ∧
      ‖v‖^2 ≤ 2*|det a b|/Real.sqrt 3 ∧
      (‖v‖^2 = 2*|det a b|/Real.sqrt 3 ↔ ‖v‖=‖w‖ ∧ |dot v w|=‖v‖^2/2) ∧
      (‖v‖^2 = 2*|det a b|/Real.sqrt 3 ↔ Equilateral v w) := by
  refine ⟨reduce h,fun v w b' r => ⟨?_,nz b'.1,?_,(estimate b' r).1,(estimate b' r).2,
    (estimate b' r).2.trans (equilateral v w)⟩⟩
  · rw [← b'.2]; exact first _ _
  · rw [← b'.2]; exact minimal r

end Arche.Lessons.LatticePoints.ReducedBasis
