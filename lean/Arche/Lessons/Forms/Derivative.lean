import Mathlib
noncomputable section
open ExteriorAlgebra
open scoped ContDiff
namespace Arche.Lessons.Forms.Derivative

abbrev X (n : ℕ) := Fin n → ℝ
abbrev Alg (n : ℕ) := ExteriorAlgebra ℝ (X n)
variable {n m k : ℕ}
def e (i : Fin n) : X n := Pi.basisFun ℝ _ i
def dx (i : Fin n) : Alg n := ι ℝ (e i)
def word (l : List (Fin n)) := (l.map dx).prod
def part (f : X n → ℝ) (i : Fin n) (x : X n) := fderiv ℝ f x (e i)
def df (f : X n → ℝ) (x : X n) := ∑ i, part f i x • dx i

/-- Coordinate expressions, evaluated in the exterior algebra to impose all wedge relations. -/
inductive Form (n : ℕ)
| term (f : X n → ℝ) (l : List (Fin n))
| sum {r : ℕ} (a : Fin r → Form n)
open Form

def val (x : X n) : Form n → Alg n
| term f l => f x • word l
| sum a => ∑ i, val x (a i)

def D : Form n → Form n
| term f l => sum fun i => term (part f i) (i::l)
| sum a => sum fun i => D (a i)

def left (f : X n → ℝ) (l : List (Fin n)) : Form n → Form n
| term g j => term (f*g) (l++j)
| sum a => sum fun i => left f l (a i)

def wedge : Form n → Form n → Form n
| term f l, b => left f l b
| sum a, b => sum fun i => wedge (a i) b

def smooth (x : X n) : Form n → Prop
| term f _ => ContDiffAt ℝ ∞ f x
| sum a => ∀ i, smooth x (a i)

def degree (k : ℕ) : Form n → Prop
| term _ l => l.length = k
| sum a => ∀ i, degree k (a i)

lemma valueD (x : X n) (f : X n → ℝ) (l : List (Fin n)) :
    val x (D (term f l)) = df f x * word l := by
  simp [D,val,df,word,Finset.sum_mul]

lemma valueW (x : X n) (a b : Form n) :
    val x (wedge a b) = val x a * val x b := by
  induction a with
  | sum a ih => simp [wedge,val,ih,Finset.sum_mul]
  | term f l =>
    simp only [wedge,val]
    induction b with
    | sum b ih => simp [left,val,ih,Finset.mul_sum]
    | term g j => simp [left,val,word,smul_smul,mul_comm (g x)]

lemma sign (l : List (Fin n)) (v : Alg n)
    (h : ∀ i, dx i * v = -(v * dx i)) :
    (-1:ℝ)^l.length • (word l * v) = v * word l := by
  induction l with
  | nil => simp [word]
  | cons i l ih =>
    rw [show word (i::l) = dx i * word l by simp [word],List.length_cons,pow_succ,
      mul_comm ((-1:ℝ)^_),mul_smul,mul_assoc,← mul_smul_comm,ih,← mul_assoc,h]
    simp [mul_assoc]

/-- ana.forms.derivative.proof (a). Distribute over the two finite sums and move dg past k factors. -/
theorem leibniz (x : X n) (a b : Form n) (ha : smooth x a) (hb : smooth x b)
    (hk : degree k a) :
    val x (D (wedge a b)) = val x (D a) * val x b + (-1:ℝ)^k • (val x a * val x (D b)) := by
  induction a with
  | sum a ih =>
    simp only [smooth,degree] at ha hk
    simp [D,wedge,val,fun i => ih i (ha i) (hk i),Finset.sum_mul,Finset.smul_sum,Finset.sum_add_distrib]
  | term f l =>
    simp only [degree] at hk
    subst k
    simp only [smooth] at ha
    induction b with
    | sum b ih =>
      simp only [smooth] at hb
      simp only [wedge] at *
      simp [left,D,val,fun i => ih i (hb i),Finset.mul_sum,Finset.smul_sum,Finset.sum_add_distrib]
    | term g j =>
      simp only [smooth] at hb
      have prod : df (f*g) x = f x • df g x + g x • df f x := by
        simp [df,part,fderiv_mul (ha.differentiableAt (by simp)) (hb.differentiableAt (by simp)),
          add_smul,Finset.sum_add_distrib,Finset.smul_sum,smul_smul]
      have move := sign l (df g x) (by
        intro i
        simp only [df,Finset.mul_sum,Finset.sum_mul,← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_smul_comm,smul_mul_assoc,← smul_neg]
        exact congrArg _ (eq_neg_of_add_eq_zero_left (ι_add_mul_swap (R := ℝ) (e i) (e j))))
      rw [wedge,left,valueD,valueD,valueD,val,val,prod,
        show word (l++j) = word l * word j by simp [word]]
      simp only [add_mul,smul_mul_assoc,mul_smul_comm,← mul_assoc]
      rw [smul_comm ((-1:ℝ)^_),← smul_mul_assoc ((-1:ℝ)^_),move]
      ac_rfl


lemma mixed (x : X n) (f : X n → ℝ) (hf : ContDiffAt ℝ ∞ f x) (i j : Fin n) :
    part (part f i) j x = part (part f j) i x := by
  have d := (hf.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  unfold part
  rw [fderiv_clm_apply d (differentiableAt_const _),fderiv_clm_apply d (differentiableAt_const _)]
  simpa using hf.isSymmSndFDerivAt (by simp) (e j) (e i)

/-- ana.forms.derivative.proof (b). Swap the two indices of the Hessian sum. -/
theorem squareZero (x : X n) (a : Form n) (ha : smooth x a) :
    val x (D (D a)) = 0 := by
  induction a with
  | sum a ih =>
    simp only [smooth] at ha
    simp [D,val,fun i => ih i (ha i)]
  | term f l =>
    simp only [smooth] at ha
    let B := fun i j => part (part f i) j x • (dx j * dx i * word l)
    have h (i j) : B i j + B j i = 0 := by
      unfold B
      rw [mixed x f ha i j,← smul_add,← add_mul]
      simp only [dx,ι_add_mul_swap,zero_mul,smul_zero]
    have zero : (∑ i, ∑ j, B i j) + (∑ i, ∑ j, B i j) = 0 := by
      conv_lhs => rhs; rw [Finset.sum_comm]
      simp only [← Finset.sum_add_distrib,h,Finset.sum_const_zero]
    have hz : (2:ℝ) • (∑ i, ∑ j, B i j) = 0 := by simpa [two_smul] using zero
    have hz' := (smul_eq_zero.mp hz).resolve_left (by norm_num)
    simpa [val,D,word,B,mul_assoc] using hz'

def grad (f : X n → ℝ) : Form n := D (term f [])
lemma gradVal (x : X n) (f : X n → ℝ) : val x (grad f) = df f x := by
  rw [grad,valueD]
  simp [word]

def coord (p : X m → X n) (i : Fin n) (x : X m) := p x i

def sub (p : X m → X n) (x : X m) : Alg n →ₐ[ℝ] Alg m :=
  let L : X n →ₗ[ℝ] X m := (Pi.basisFun ℝ _).constr ℝ (fun i j => part (coord p i) j x)
  lift ℝ ⟨(ι ℝ).comp L,fun u => ι_sq_zero (L u)⟩

lemma dfEq (f : X n → ℝ) (x : X n) : df f x = ι ℝ (fun i => part f i x) := by
  have h := (Pi.basisFun ℝ (Fin n)).sum_repr (fun i => part f i x)
  simp only [Pi.basisFun_repr] at h
  conv_rhs => rw [← h,map_sum]
  simp [df,dx,e]

lemma subDx (p : X m → X n) (x : X m) (i : Fin n) :
    sub p x (dx i) = df (coord p i) x := by
  rw [dfEq]
  simp [sub,dx,e,lift_ι_apply]


lemma chain (p : X m → X n) (x : X m) (hp : ContDiffAt ℝ ∞ p x)
    (f : X n → ℝ) (hf : ContDiffAt ℝ ∞ f (p x)) :
    df (f ∘ p) x = sub p x (df f (p x)) := by
  rw [dfEq,dfEq]
  unfold sub
  dsimp only
  rw [lift_ι_apply,LinearMap.comp_apply]
  congr 1
  funext j
  have eq (i : Fin n) : part (coord p i) j x = fderiv ℝ p x (e j) i := by
    have d := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt.comp x
      (hp.differentiableAt (by simp)).hasFDerivAt
    exact congrArg (fun L : X m →L[ℝ] ℝ => L (e j)) d.fderiv
  unfold part at eq
  simp only [part, fderiv_comp x (hf.differentiableAt (by simp)) (hp.differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply]
  have h := (Pi.basisFun ℝ _).sum_repr (fderiv ℝ p x (e j))
  rw [← h,map_sum]
  simp [e] at eq
  simp [Module.Basis.constr_apply_fintype,Pi.basisFun_repr,eq,e,mul_comm]

lemma smoothW (x : X n) (a b : Form n) (ha : smooth x a) (hb : smooth x b) :
    smooth x (wedge a b) := by
  induction a with
  | sum a ih => simp only [smooth] at ha; exact fun i => ih i (ha i)
  | term f l =>
    simp only [smooth] at ha
    induction b with
    | sum b ih => simp only [smooth] at hb; exact fun i => ih i (hb i)
    | term g j => simp only [smooth] at hb; exact ha.mul hb

def factors (p : X m → X n) : List (Fin n) → Form m
| [] => term (fun _ => 1) []
| i::l => wedge (grad (coord p i)) (factors p l)

lemma closedFactors (p : X m → X n) (x : X m) (hp : ContDiffAt ℝ ∞ p x) (l : List (Fin n)) :
    smooth x (factors p l) ∧ val x (factors p l) = sub p x (word l) ∧
    val x (D (factors p l)) = 0 := by
  induction l with
  | nil =>
    refine ⟨contDiffAt_const,by simp [factors,val,word],?_⟩
    simp [factors,valueD,df,part]
  | cons i l ih =>
    have h : ContDiffAt ℝ ∞ (coord p i) x := contDiffAt_pi.mp hp i
    have hg : smooth x (grad (coord p i)) := by
      intro j
      exact (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    rw [factors]
    refine ⟨smoothW _ _ _ hg ih.1,?_,?_⟩
    · rw [valueW,gradVal,ih.2.1,show word (i::l) = dx i * word l by simp [word],map_mul,subDx]
    · rw [leibniz x _ _ hg ih.1 (k := 1) (fun _ => rfl),ih.2.2,grad,
        squareZero x (term (coord p i) []) h]
      simp

def pull (p : X m → X n) : Form n → Form m
| term f l => wedge (term (f ∘ p) []) (factors p l)
| sum a => sum fun i => pull p (a i)

lemma valuePull (p : X m → X n) (x : X m) (hp : ContDiffAt ℝ ∞ p x) (a : Form n) :
    val x (pull p a) = sub p x (val (p x) a) := by
  induction a with
  | sum a ih => simp [pull,val,ih]
  | term f l =>
    rw [pull,valueW,(closedFactors p x hp l).2.1,val,val]
    simp [word,Algebra.smul_def]

/-- ana.forms.derivative.proof (c). Substitute the coordinate differentials and use (a) and (b). -/
theorem natural (p : X m → X n) (x : X m) (hp : ContDiffAt ℝ ∞ p x)
    (a : Form n) (ha : smooth (p x) a) :
    val x (D (pull p a)) = val x (pull p (D a)) := by
  rw [valuePull p x hp]
  induction a with
  | sum a ih =>
    simp only [smooth] at ha
    simp [pull,D,val,map_sum,fun i => ih i (ha i)]
  | term f l =>
    simp only [smooth] at ha
    obtain ⟨hs,hv,hz⟩ := closedFactors p x hp l
    rw [pull,leibniz x (term (f ∘ p) []) _ (ha.comp x hp) hs (k := 0) rfl,hz,valueD,valueD,hv,
      chain p x hp f ha,map_mul]
    simp [word]

/-- ana.forms.derivative.proof. Combined conclusions. -/
theorem certificate :
    (∀ (x : X n) (a b : Form n) (_ : smooth x a) (_ : smooth x b)
    (_ : degree k a),
      val x (D (wedge a b)) = val x (D a) * val x b + (-1:ℝ)^k • (val x a * val x (D b))) ∧
    (∀ (x : X n) (a : Form n) (_ : smooth x a),
      val x (D (D a)) = 0) ∧
    (∀ (p : X m → X n) (x : X m) (_ : ContDiffAt ℝ ∞ p x)
    (a : Form n) (_ : smooth (p x) a),
      val x (D (pull p a)) = val x (pull p (D a))) :=
  ⟨leibniz, squareZero, natural⟩

end Arche.Lessons.Forms.Derivative
