import Mathlib
namespace Arche.Lessons.ProjectivePlanes.MobiusCircles
open Complex
open scoped ComplexConjugate
noncomputable section
abbrev V := ℂ × ℂ
structure Mat where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ
def det (M : Mat) := M.a*M.d-M.b*M.c
def act (M : Mat) (v : V) : V := (M.a*v.1+M.b*v.2,M.c*v.1+M.d*v.2)
def inv (M : Mat) : Mat :=
  ⟨M.d/det M,-M.b/det M,-M.c/det M,M.a/det M⟩
lemma inverse (M : Mat) (h : det M ≠ 0) :
    Function.LeftInverse (act (inv M)) (act M) ∧
    Function.RightInverse (act (inv M)) (act M) ∧ det (inv M) ≠ 0 := by
  have e : det (inv M) = (det M)⁻¹ := by
    unfold inv det at *
    dsimp; field_simp
  refine ⟨?_,?_,by rw [e]; exact inv_ne_zero h⟩
  all_goals
    intro v
    ext1 <;> simp only [act,inv] <;> field_simp <;> unfold det <;> ring

def N (z : ℂ) := z*conj z
lemma normPos (z : ℂ) (h : z ≠ 0) : ∃ r : ℝ, 0 < r ∧ N z = r := by
  exact ⟨normSq z,normSq_pos.mpr h,(mul_conj z)⟩

-- A line is 2 Re(Bz)+D=0 and includes infinity. A circle uses squared radius r.
def line (B D : ℂ) (v : V) :=
  B*v.1*conj v.2+conj B*conj v.1*v.2+D*N v.2 = 0
def sphere (m : ℂ) (r : ℝ) (v : V) := N (v.1-m*v.2) = r*N v.2
def Circle (S : Set V) :=
  (∃ B D, B ≠ 0 ∧ conj D = D ∧ S = {v | line B D v}) ∨
  (∃ m r, 0 < r ∧ S = {v | sphere m r v})

def form (A B D : ℂ) (v : V) :=
  A*N v.1+B*v.1*conj v.2+conj B*conj v.1*v.2+D*N v.2
def Good (A B D : ℂ) :=
  conj A = A ∧ conj D = D ∧ ∃ r : ℝ, 0 < r ∧ N B-A*D = r

lemma completeSquare (A B D : ℂ) (ha : conj A = A) (hn : A ≠ 0)
    (r : ℝ) (hr : N B-A*D = r) (v : V) :
    form A B D v = 0 ↔ N (v.1-(-conj B/A)*v.2) = (r:ℂ)/N A*N v.2 := by
  rw [← hr]
  simp only [form,N,map_sub,map_mul,map_div₀,map_neg,starRingEnd_self_apply,ha]
  field_simp
  constructor
  · intro h; linear_combination A*h
  · intro h
    apply (mul_eq_zero.mp (show A * _ = 0 from ?_)).resolve_left hn
    linear_combination h

lemma classify {A B D : ℂ} (h : Good A B D) : Circle {v | form A B D v = 0} := by
  obtain ⟨ha,hd,r,hr,e⟩ := h
  by_cases z : A = 0
  · subst A
    have nb : B ≠ 0 := by
      intro b
      simp [b,N] at e
      exact (ofReal_ne_zero.mpr hr.ne') e.symm
    exact .inl ⟨B,D,nb,hd,by ext v; simp [form,line]⟩
  obtain ⟨s,hs,es⟩ := normPos A z
  refine .inr ⟨-conj B/A,r/s,div_pos hr hs,?_⟩
  ext v
  simp only [Set.mem_ofPred_eq,sphere,completeSquare A B D ha z r e,es,ofReal_div]

lemma represent {S : Set V} (h : Circle S) :
    ∃ A B D, Good A B D ∧ S = {v | form A B D v = 0} := by
  rcases h with ⟨B,D,hb,hd,rfl⟩|⟨m,r,hr,rfl⟩
  · obtain ⟨s,hs,e⟩ := normPos B hb
    exact ⟨0,B,D,⟨map_zero _,hd,s,hs,by simpa using e⟩,by ext v; simp [form,line]⟩
  · refine ⟨1,-conj m,N m-r,⟨map_one _,by simp [N,mul_comm],r,hr,?_⟩,?_⟩
    · simp [N]; ring
    · ext v
      simp only [Set.mem_ofPred_eq,sphere,form,N,map_sub,map_mul,map_neg,starRingEnd_self_apply]
      constructor <;> intro h <;> linear_combination h

-- Entries of Mᵀ S conjugate(M).
def diag (A B D x y : ℂ) := form A B D (x,y)
def off (A B D : ℂ) (M : Mat) :=
  A*M.a*conj M.b+B*M.a*conj M.d+conj B*M.c*conj M.b+D*M.c*conj M.d

lemma changeForm (A B D : ℂ) (ha : conj A = A) (hd : conj D = D)
    (M : Mat) (v : V) :
    form A B D (act M v) =
    form (diag A B D M.a M.c) (off A B D M) (diag A B D M.b M.d) v := by
  simp only [diag,off,form,N,act,map_add,map_mul,starRingEnd_self_apply,ha,hd]
  ring

lemma changeGood {A B D : ℂ} (h : Good A B D) (M : Mat) (hm : det M ≠ 0) :
    Good (diag A B D M.a M.c) (off A B D M) (diag A B D M.b M.d) := by
  obtain ⟨ha,hd,r,hr,e⟩ := h
  obtain ⟨s,hs,f⟩ := normPos _ hm
  refine ⟨?_,?_,r*s,mul_pos hr hs,?_⟩
  · simp [diag,form,N,ha,hd]; ring
  · simp [diag,form,N,ha,hd]; ring
  · rw [ofReal_mul,← e,← f]
    simp only [diag,off,form,N,det,map_add,map_sub,map_mul,starRingEnd_self_apply,ha,hd]
    ring

-- The homogeneous equations include the origin. Restricting the cones to
-- nonzero vectors and identifying scalar multiples gives the projective sets.
def ProjectivePermutation (M : Mat) :=
  Function.Bijective (act M) ∧ (∀ v, act M v ≠ 0 ↔ v ≠ 0) ∧
  ∀ (u v : V) (k : ℂ), act M u = k • act M v ↔ u = k • v

lemma descends (M : Mat) (h : Function.Bijective (act M)) :
    ProjectivePermutation M := by
  refine ⟨h,?_,?_⟩
  · have z : act M 0 = 0 := by simp [act]
    intro v
    exact not_congr ((congrArg (act M v = ·) z.symm).to_iff.trans h.1.eq_iff)
  · intro u v k
    have e : act M (k • v) = k • act M v := by ext1 <;> simp [act] <;> ring
    rw [← e,h.1.eq_iff]

/-- geo.projective.mobius-circles.proof-by-one-equation via inverse congruence. -/
theorem byEquation (M : Mat) (h : det M ≠ 0) :
    ProjectivePermutation M ∧ ∀ S, Circle S → Circle (act M '' S) := by
  obtain ⟨l,r,n⟩ := inverse M h
  refine ⟨descends M ⟨l.injective,r.surjective⟩,?_⟩
  intro S hs
  obtain ⟨A,B,D,g,rfl⟩ := represent hs
  convert classify (changeGood g (inv M) n) using 1
  ext v
  simp only [Set.mem_image,Set.mem_ofPred_eq,← changeForm A B D g.1 g.2.1]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rwa [l x]
  · exact fun hx => ⟨_,hx,r v⟩

def realPoint (v : V) := v.1*conj v.2 = conj v.1*v.2

-- Inverse affine map for a line, inverse Cayley map for a circle.
lemma realModel {S : Set V} (hs : Circle S) :
    ∃ H, det H ≠ 0 ∧ ∀ v, v ∈ S ↔ realPoint (act H v) := by
  rcases hs with ⟨B,D,hb,hd,rfl⟩|⟨m,r,hr,rfl⟩
  · refine ⟨⟨I*B,I*D/2,0,1⟩,by simp [det,hb],fun v => ?_⟩
    simp [line,realPoint,act,N,hd,map_ofNat]
    constructor
    · intro h; linear_combination I*h
    · intro h
      apply mul_left_cancel₀ I_ne_zero
      linear_combination h
  · let s : ℂ := Real.sqrt r
    have ns : s ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne'
    have cs : conj s = s := conj_ofReal _
    have ss : s^2 = r := by simp [s,← ofReal_pow,Real.sq_sqrt hr.le]
    refine ⟨⟨I,I*(s-m),-1,s+m⟩,?_,fun v => ?_⟩
    · change I*(s+m)-I*(s-m)*(-1) ≠ 0
      convert mul_ne_zero (mul_ne_zero (two_ne_zero : (2:ℂ) ≠ 0) I_ne_zero) ns using 1
      ring
    simp only [Set.mem_ofPred_eq,sphere,realPoint,act,N,map_add,map_mul,map_sub,
      map_neg,map_one,conj_I,cs,← ss]
    constructor
    · intro h; linear_combination -2*I*h
    · intro h
      apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2:ℂ) ≠ 0) I_ne_zero)
      linear_combination -h

def br (u v : V) := u.1*v.2-u.2*v.1
def triple (a b c : V) := br a b ≠ 0 ∧ br c a ≠ 0 ∧ br c b ≠ 0
def ratio (a b c v : V) : V := (br v b*br c a,br v a*br c b)

lemma bracket (M : Mat) (u v : V) :
    br (act M u) (act M v) = det M*br u v := by
  unfold br act det; dsimp; ring

lemma invariant (M : Mat) (n : det M ≠ 0) (a b c v : V) :
    realPoint (ratio (act M a) (act M b) (act M c) (act M v)) ↔
    realPoint (ratio a b c v) := by
  have hn : N (det M^2) ≠ 0 := mul_ne_zero (pow_ne_zero _ n) (by simp [n])
  rw [realPoint,realPoint]
  conv_rhs => rw [← mul_right_inj' hn]
  simp only [ratio,bracket,N,map_mul,map_pow]
  constructor <;> intro h <;> linear_combination h

-- The real cross-ratio locus through any triple. Write its numerator
-- and denominator as linear forms and complete the resulting circle equation.
lemma through (a b c : V) (t : triple a b c) :
    Circle {v | realPoint (ratio a b c v)} := by
  let T : Mat := ⟨b.2*br c a,-b.1*br c a,a.2*br c b,-a.1*br c b⟩
  have nt : det T ≠ 0 := by
    have e : det T = -br a b*br c a*br c b := by simp only [T,det,br]; ring
    rw [e]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr t.1) t.2.1) t.2.2
  have eq (v : V) : ratio a b c v = act T v := by
    ext1 <;> simp only [ratio,act,T,br] <;> ring
  have base : Good 0 I 0 := by
    refine ⟨map_zero _,map_zero _,1,one_pos,?_⟩
    simp [N]
  convert classify (changeGood base T nt) using 1
  ext v
  simp only [Set.mem_ofPred_eq,eq,← changeForm 0 I 0 base.1 base.2.1]
  simp [form,realPoint]
  constructor
  · intro h; linear_combination I*h
  · intro h
    apply mul_left_cancel₀ I_ne_zero
    linear_combination h

def bar (v : V) : V := (conj v.1,conj v.2)

lemma scalar {v : V} (h : realPoint v) :
    ∃ k : ℂ, k ≠ 0 ∧ conj v.1 = k*v.1 ∧ conj v.2 = k*v.2 := by
  unfold realPoint at h
  by_cases z : v.1 = 0
  · by_cases w : v.2 = 0
    · exact ⟨1,one_ne_zero,by simp [z,w]⟩
    exact ⟨conj v.2/v.2,by simp [w],by simp [z,w]⟩
  refine ⟨conj v.1/v.1,by simp [z],by field_simp,?_⟩
  field_simp
  linear_combination h

lemma realTest {a b c : V} (t : triple a b c) (ha : realPoint a)
    (hb : realPoint b) (hc : realPoint c) (v : V) :
    realPoint (ratio a b c v) ↔ realPoint v := by
  obtain ⟨i,ni,ia,ja⟩ := scalar ha
  obtain ⟨j,nj,ib,jb⟩ := scalar hb
  obtain ⟨k,nk,ic,jc⟩ := scalar hc
  have ca : conj (br c a) = k*i*br c a := by simp [br,ia,ja,ic,jc]; ring
  have cb : conj (br c b) = k*j*br c b := by simp [br,ib,jb,ic,jc]; ring
  have va : conj (br v a) = i*br (bar v) a := by simp [br,bar,ia,ja]; ring
  have vb : conj (br v b) = j*br (bar v) b := by simp [br,bar,ib,jb]; ring
  have pl : br v b*br (bar v) a-br (bar v) b*br v a = -br a b*br v (bar v) := by
    unfold br; ring
  have nz := mul_ne_zero (mul_ne_zero (mul_ne_zero ni nj) nk)
    (mul_ne_zero t.2.1 t.2.2)
  simp only [realPoint,ratio,map_mul,ca,cb,va,vb]
  rw [← sub_eq_zero,show _ - _ = i*j*k*(br c a*br c b)*
    (br v b*br (bar v) a-br (bar v) b*br v a) from by ring,pl,
    mul_eq_zero,or_iff_right nz,mul_eq_zero,or_iff_right (neg_ne_zero.mpr t.1)]
  simp [br,bar,sub_eq_zero,mul_comm]

lemma criterion {S : Set V} (hs : Circle S) {a b c : V} (t : triple a b c)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (v : V) :
    v ∈ S ↔ realPoint (ratio a b c v) := by
  obtain ⟨H,n,h⟩ := realModel hs
  have tr : triple (act H a) (act H b) (act H c) := by
    simp [triple,bracket,n,t.1,t.2.1,t.2.2]
  rw [h,← invariant H n,realTest tr ((h a).mp ha) ((h b).mp hb) ((h c).mp hc)]

lemma chooseThree {S : Set V} (hs : Circle S) :
    ∃ a b c, triple a b c ∧ ∀ v, v ∈ S ↔ realPoint (ratio a b c v) := by
  obtain ⟨H,n,h⟩ := realModel hs
  obtain ⟨_,r,_⟩ := inverse H n
  obtain ⟨a,ha⟩ := r.surjective (1,0)
  obtain ⟨b,hb⟩ := r.surjective (0,1)
  obtain ⟨c,hc⟩ := r.surjective (1,1)
  have tr : triple a b c := by
    have x := bracket H a b
    have y := bracket H c a
    have z := bracket H c b
    rw [ha,hb] at x
    rw [hc,ha] at y
    rw [hc,hb] at z
    unfold triple
    exact ⟨fun e => by rw [e] at x; simp [br] at x,fun e => by rw [e] at y; simp [br] at y,
      fun e => by rw [e] at z; simp [br] at z⟩
  exact ⟨a,b,c,tr,criterion hs tr (by simp [h,ha,realPoint]) (by simp [h,hb,realPoint])
    (by simp [h,hc,realPoint])⟩

/-- geo.projective.mobius-circles.proof-by-the-cross-ratio via three marked points. -/
theorem byRatio (M : Mat) (n : det M ≠ 0) :
    ProjectivePermutation M ∧ ∀ S, Circle S → Circle (act M '' S) := by
  obtain ⟨l,r,_⟩ := inverse M n
  refine ⟨descends M ⟨l.injective,r.surjective⟩,?_⟩
  intro S hs
  obtain ⟨a,b,c,t,criterion⟩ := chooseThree hs
  have imageTriple : triple (act M a) (act M b) (act M c) := by
    simp [triple,bracket,n,t.1,t.2.1,t.2.2]
  convert through _ _ _ imageTriple using 1
  ext v
  obtain ⟨x,rfl⟩ := r.surjective v
  rw [show act M x ∈ act M '' S ↔ x ∈ S from ⟨by rintro ⟨y,hy,eq⟩; rwa [← l.injective eq],fun hx => ⟨x,hx,rfl⟩⟩,criterion]
  exact (invariant M n a b c x).symm
end
end Arche.Lessons.ProjectivePlanes.MobiusCircles
