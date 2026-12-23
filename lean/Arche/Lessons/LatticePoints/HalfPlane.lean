import Mathlib
open Set ComplexConjugate
noncomputable section
namespace Arche.Lessons.LatticePoints.HalfPlane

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


open UpperHalfPlane
open scoped MatrixGroups

def Region (z : ℍ) := 1 ≤ ‖(z:ℂ)‖ ∧ |z.re| ≤ 1/2

private lemma formula (z : ℍ) (g : SL(2,ℤ)) :
    (↑(g • z) : ℂ) = (g 0 0*(z:ℂ)+g 0 1)/(g 1 0*(z:ℂ)+g 1 1) := by
  rw [coe_specialLinearGroup_apply]; simp

private lemma imag (z : ℍ) (i j k l : ℤ) :
    ((i*(z:ℂ)+j)/(k*(z:ℂ)+l)).im =
      ↑(i*l-j*k)*z.im / ‖k*(z:ℂ)+l‖^2 := by
  rw [Complex.div_im,Complex.sq_norm]
  simp
  ring

private lemma height (z : ℍ) (g : SL(2,ℤ)) :
    (g • z).im = z.im / ‖g 1 0*(z:ℂ)+g 1 1‖^2 := by
  have t := g.property
  rw [Matrix.det_fin_two] at t
  change (↑(g • z) : ℂ).im = _
  rw [formula,imag,t,Int.cast_one,one_mul]

private lemma independent (z : ℍ) : det (z:ℂ) 1 ≠ 0 := by
  simp [det,z.im_pos.ne']

private lemma highest (z : ℍ) : ∃ g : SL(2,ℤ), ∀ f : SL(2,ℤ), (f • z).im ≤ (g • z).im := by
  let row (g : SL(2,ℤ)) := (g 1 0,g 1 1)
  let len (p : ℤ × ℤ) := ‖p.1*(z:ℂ)+p.2‖
  let rows := range row ∩ {p | len p ≤ 1}
  have fin : rows.Finite := by
    apply Set.Finite.inter_of_right
    simpa [len] using finiteRows (independent z) 1
  have mem : row 1 ∈ rows := ⟨mem_range_self _,by simp [len,row]⟩
  obtain ⟨_,⟨⟨g,rfl⟩,hg⟩,best⟩ := Set.exists_min_image rows len fin ⟨_,mem⟩
  refine ⟨g,fun f => ?_⟩
  have le : len (row g) ≤ len (row f) := by
    rcases le_total (len (row f)) 1 with t|t
    · exact best _ ⟨mem_range_self _,t⟩
    · exact le_trans hg t
  have pos : 0 < len (row g) := by
    have t := (g • z).im_pos
    rw [height] at t
    exact lt_of_le_of_ne (norm_nonneg _) (fun e => by
      unfold len row at e; simp only at e; rw [← e] at t; simp at t)
  rw [height,height]
  exact div_le_div_of_nonneg_left z.im_pos.le (sq_pos_of_pos pos) (pow_le_pow_left₀ pos.le le 2)

def Conclusion (z : ℍ) :=
  (∀ g : SL(2,ℤ), (↑(g • z) : ℂ) = (g 0 0*(z:ℂ)+g 0 1)/(g 1 0*(z:ℂ)+g 1 1)) ∧
  ((1 : SL(2,ℤ)) • z = z) ∧ (∀ f g : SL(2,ℤ), (f*g) • z = f • (g • z)) ∧
  (∀ g : SL(2,ℤ), (g • z).im = z.im / ‖g 1 0*(z:ℂ)+g 1 1‖^2) ∧
  ∃ g : SL(2,ℤ), Region (g • z)

/-- geo.lattice.half-plane.proof-by-the-highest-point -/
theorem byHeight (z : ℍ) : Conclusion z := by
  obtain ⟨g,best⟩ := highest z
  let k := -round (g • z).re
  let f := ModularGroup.T ^ k * g
  have tr : f • z = (k:ℝ) +ᵥ (g • z) := by unfold f; rw [mul_smul,modular_T_zpow_smul]
  have strip : |(f • z).re| ≤ 1/2 := by
    rw [tr]; simpa [k,sub_eq_add_neg,add_comm] using abs_sub_round (g • z).re
  have same : (f • z).im = (g • z).im := by rw [tr]; simp
  have inv := best (ModularGroup.S*f)
  rw [mul_smul,← same,ModularGroup.im_smul_eq_div_normSq,ModularGroup.denom_S,
    ← Complex.sq_norm] at inv
  refine ⟨formula z,one_smul _ _,fun f g => mul_smul f g z,height z,f,?_,strip⟩
  have p := (f • z).im_pos
  have non : (↑(f • z):ℂ) ≠ 0 := by
    intro e; change 0 < (↑(f • z):ℂ).im at p; rw [e] at p; exact lt_irrefl _ p
  have := (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr non))).mp inv
  have q := le_of_mul_le_mul_left ((mul_one _).le.trans this) p
  nlinarith [norm_nonneg (↑(f • z):ℂ)]

private lemma orient (h : Basis a b v w) (r : Reduced v w) :
    ∃ u, Basis a b v u ∧ Reduced v u ∧ 0 < (u/v).im := by
  have t : (w/v).im ≠ 0 := by
    rw [Complex.div_im,← sub_div]
    apply div_ne_zero _ (Complex.normSq_pos.mpr (nz h.1)).ne'
    convert h.1 using 2; unfold det; ring
  rcases t.lt_or_gt with t|t
  · have eq : span v (-w) = span v w := by
      ext x
      constructor <;> rintro ⟨i,j,rfl⟩ <;> exact ⟨i,-j,by push_cast; ring⟩
    have d : det v (-w) = -det v w := by simp [det]; ring
    have e : dot v (-w) = -dot v w := by simp [dot]; ring
    refine ⟨-w,⟨by rw [d]; exact neg_ne_zero.mpr h.1,eq.trans h.2⟩,?_,?_⟩
    · simpa [Reduced,e] using r
    · rw [neg_div,Complex.neg_im]; exact neg_pos.mpr t
  exact ⟨w,h,r,t⟩

/-- geo.lattice.half-plane.proof-by-reduced-bases -/
theorem byBasis (z : ℍ) : Conclusion z := by
  obtain ⟨v,u,h,r⟩ := reduce (independent z)
  obtain ⟨w,H,R,P⟩ := orient h r
  have vp := norm_pos_iff.mpr (nz H.1)
  have size : 1 ≤ ‖w/v‖ := by rw [norm_div,le_div_iff₀ vp,one_mul]; exact R.1
  have strip : |(w/v).re| ≤ 1/2 := by
    rw [Complex.div_re,← add_div,← Complex.sq_norm,abs_div,abs_of_pos (sq_pos_of_pos vp),
      div_le_iff₀ (sq_pos_of_pos vp)]
    unfold Reduced dot at R
    linarith [show |w.re*v.re+w.im*v.im| = |v.re*w.re+v.im*w.im| by ring_nf]
  obtain ⟨a,b,e⟩ := (show w ∈ span (z:ℂ) 1 by rw [← H.2]; exact second _ _)
  obtain ⟨c,d,f⟩ := (show v ∈ span (z:ℂ) 1 by rw [← H.2]; exact first _ _)
  have unit := unitChange H f e
  have ad : a*d-b*c=1 := by
    rw [e,f,mul_one,mul_one,imag] at P
    rcases unit with t|t
    · rw [show a*d-b*c= -1 by linarith] at P
      norm_num at P
      exact False.elim ((div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr z.im_pos.le)
        (sq_nonneg _)).not_gt P)
    · linarith
  let g : SL(2,ℤ) := ⟨!![a,b;c,d],by simpa [Matrix.det_fin_two] using ad⟩
  have eq : (↑(g • z):ℂ) = w/v := by rw [formula,e,f,mul_one,mul_one]; rfl
  refine ⟨formula z,one_smul _ _,fun i j => mul_smul i j z,height z,g,?_,?_⟩
  · rwa [eq]
  · change |(↑(g • z):ℂ).re| ≤ _
    rwa [eq]
end Arche.Lessons.LatticePoints.HalfPlane
