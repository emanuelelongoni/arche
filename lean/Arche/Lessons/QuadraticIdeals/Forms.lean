import Mathlib
namespace Arche.Lessons.QuadraticIdeals.Forms
-- Coordinates on 1,ω where ω² = dω-k. The discriminant is d²-4k.
structure Pair where
  x : ℤ
  y : ℤ
  z : ℤ
  w : ℤ

def det (p : Pair) := p.x*p.w-p.y*p.z
def N (d k x y : ℤ) := x^2+d*x*y+k*y^2
def B (d k : ℤ) (p : Pair) :=
  2*p.x*p.z+d*(p.x*p.w+p.y*p.z)+2*k*p.y*p.w

-- The lattice with columns α,β is an ideal precisely when multiplication
-- by ω sends both columns into it (Cramer's rule, index det).
def Stable (d k : ℤ) (p : Pair) :=
  ∀ x y, (x = p.x ∧ y = p.y) ∨ (x = p.z ∧ y = p.w) →
    det p ∣ (-k*y)*p.w-(x+d*y)*p.z ∧ det p ∣ p.x*(x+d*y)-p.y*(-k*y)

structure Form (D : ℤ) where
  a : ℤ
  b : ℤ
  c : ℤ
  pos : 0 < a
  disc : b^2-4*a*c = D

def Gives {D : ℤ} (d k : ℤ) (p : Pair) (f : Form D) :=
  N d k p.x p.y = det p*f.a ∧ B d k p = det p*f.b ∧
  N d k p.z p.w = det p*f.c

variable {d k D : ℤ}

lemma positive (h : d^2-4*k < 0) (p : Pair) (o : 0 < det p) :
    0 < N d k p.x p.y := by
  unfold det at o
  unfold N
  by_cases y : p.y = 0
  · rw [y] at o ⊢
    have : p.x ≠ 0 := by intro e; rw [e] at o; simp at o
    simpa using sq_pos_of_ne_zero this
  nlinarith [sq_nonneg (2*p.x+d*p.y), mul_pos (neg_pos.mpr h) (sq_pos_of_ne_zero y)]

/-- nt.ideals.forms.proof, step 1. The three integral coefficients and discriminant. -/
theorem integralForm (h : d^2-4*k < 0) (p : Pair) (o : 0 < det p)
    (s : Stable d k p) : ∃ f : Form (d^2-4*k), Gives d k p f := by
  obtain ⟨u,v⟩ := s _ _ (.inl ⟨rfl,rfl⟩)
  obtain ⟨w,t⟩ := s _ _ (.inr ⟨rfl,rfl⟩)
  have A : det p ∣ N d k p.x p.y := by convert v using 1; unfold N; ring
  have C : det p ∣ N d k p.z p.w := by convert dvd_neg.mpr w using 1; unfold N; ring
  have M : det p ∣ B d k p := by convert dvd_sub t u using 1; unfold B; ring
  obtain ⟨a,ha⟩ := A
  obtain ⟨b,hb⟩ := M
  obtain ⟨c,hc⟩ := C
  have pos := pos_of_mul_pos_right (ha ▸ positive h p o : 0 < det p*a) o.le
  have disc : b^2-4*a*c = d^2-4*k := by
    apply mul_left_cancel₀ (pow_ne_zero 2 o.ne')
    calc
      _ = (det p*b)^2-4*(det p*a)*(det p*c) := by ring
      _ = _ := by rw [← ha, ← hb, ← hc]; unfold B N det; ring
  exact ⟨⟨a,b,c,pos,disc⟩,ha,hb,hc⟩

def eval (f : Form D) (x y : ℤ) := f.a*x^2+f.b*x*y+f.c*y^2
def change (p m : Pair) : Pair :=
  ⟨p.x*m.x+p.z*m.y,p.y*m.x+p.w*m.y,p.x*m.z+p.z*m.w,p.y*m.z+p.w*m.w⟩

lemma value {p : Pair} {f : Form D} (g : Gives d k p f) (x y : ℤ) :
    N d k (p.x*x+p.z*y) (p.y*x+p.w*y) = det p * eval f x y := by
  obtain ⟨a,b,c⟩ := g
  unfold eval
  unfold N B at *
  linear_combination x^2*a + x*y*b + y^2*c

-- Equality after multiplying the two ordered bases by nonzero scalars
-- is equivalent to equality of ratios, αβ' = α'β.
def SameRatio (d k : ℤ) (p q : Pair) :=
  p.x*q.z-k*p.y*q.w = q.x*p.z-k*q.y*p.w ∧
  p.x*q.w+p.y*q.z+d*p.y*q.w = q.x*p.w+q.y*p.z+d*q.y*p.w

lemma orientation (p m : Pair) (o : 0 < det p) (o' : 0 < det (change p m))
    (u : det m = 1 ∨ det m = -1) : det m = 1 := by
  have e : det (change p m) = det p * det m := by simp [change,det]; ring
  rcases u with h|h
  · exact h
  · rw [e,h] at o'; omega

/-- nt.ideals.forms.proof, step 3. β = ω+(b-d)/2 gives the inverse lattice. -/
theorem realize (f : Form (d^2-4*k)) :
    ∃ p, 0 < det p ∧ Stable d k p ∧ Gives d k p f := by
  have e := f.disc
  have parity (n : ℤ) : n^2 % 2 = n % 2 := by
    rw [sq, Int.mul_emod]; have := Int.emod_nonneg n (by decide : (2:ℤ) ≠ 0)
    have := Int.emod_lt_of_pos n (by decide : (0:ℤ) < 2)
    interval_cases n % 2 <;> decide
  rw [show 4*f.a*f.c = 4*(f.a*f.c) by ring] at e
  have same : f.b^2 % 2 = d^2 % 2 := by omega
  rw [parity,parity] at same
  let t := (f.b-d)/2
  have b : f.b = 2*t+d := by unfold t; omega
  rw [b] at e
  have c : t^2+d*t+k = f.a*f.c := by nlinarith
  refine ⟨⟨f.a,0,t,1⟩,by simpa [det] using f.pos,?_,?_⟩
  · rintro x y (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [det]

    exact ⟨-f.c, by nlinarith⟩
  · refine ⟨?_,?_,?_⟩ <;> simp [N,B,det,b] <;> ring_nf; nlinarith

-- In coordinates τ = (b-d+2ω)/(2a), the unique upper root.
lemma root {p : Pair} {f : Form D} (o : 0 < det p) (g : Gives d k p f) :
    2*f.a*p.z = (f.b-d)*p.x-2*k*p.y ∧
    2*f.a*p.w = (f.b+d)*p.y+2*p.x := by
  obtain ⟨a,b,_⟩ := g
  constructor <;> apply mul_left_cancel₀ o.ne' <;> unfold N B det at *
  · linear_combination -2*p.z*a + p.x*b
  · linear_combination -2*p.w*a + p.y*b

lemma recover {p q : Pair} {f : Form D} (o : 0 < det p) (u : 0 < det q)
    (g : Gives d k p f) (h : Gives d k q f) : SameRatio d k p q := by
  obtain ⟨a,b⟩ := root o g
  obtain ⟨c,e⟩ := root u h
  have t := f.pos
  constructor <;> apply mul_left_cancel₀ (show 2*f.a ≠ 0 by omega)
  · linear_combination p.x*c - k*p.y*e - q.x*a + k*q.y*b
  · linear_combination (p.x+d*p.y)*e + p.y*c - (q.x+d*q.y)*b - q.y*a

def scale (d k r s : ℤ) (p : Pair) : Pair :=
  ⟨r*p.x-k*s*p.y,r*p.y+s*p.x+d*s*p.y,
   r*p.z-k*s*p.w,r*p.w+s*p.z+d*s*p.w⟩

def V (d k : ℤ) (p : Pair) (x y : ℤ) := N d k (p.x*x+p.z*y) (p.y*x+p.w*y)

lemma scaling (p : Pair) (r s x y : ℤ) :
    det (scale d k r s p) = N d k r s * det p ∧
    V d k (scale d k r s p) x y = N d k r s * V d k p x y := by
  constructor <;> simp only [scale,det,V,N] <;> ring

lemma substitution {q m : Pair} {f : Form D} (h : Gives d k q f) (u : det m = 1) :
    det (change q m) = det q ∧ ∀ x y, V d k (change q m) x y =
      det q * eval f (m.x*x+m.z*y) (m.y*x+m.w*y) := by
  constructor
  · calc
      _ = det q * det m := by simp [det,change]; ring
      _ = _ := by rw [u,mul_one]
  intro x y
  rw [← value h]
  simp only [V,change]
  congr 1 <;> ring

-- Based presentations of classes: multiply both lattices by nonzero
-- elements and identify the bases up to an oriented integral change.
def Related (d k : ℤ) (p q : Pair) :=
  ∃ m : Pair, det m = 1 ∧ ∃ r s t u, 0 < N d k r s ∧ 0 < N d k t u ∧
    scale d k r s p = scale d k t u (change q m)

/-- nt.ideals.forms.proof, steps 2 and 4. Equivalence in oriented basis coordinates. -/
theorem correspondence {p q : Pair} {f g : Form D} (neg : d^2-4*k < 0)
    (o : 0 < det p) (v : 0 < det q) (a : Gives d k p f) (b : Gives d k q g) :
    Related d k p q ↔ ∃ m : Pair, det m = 1 ∧ ∀ x y,
      eval f x y = eval g (m.x*x+m.z*y) (m.y*x+m.w*y) := by
  constructor
  · rintro ⟨m,u,r,s,t,l,i,_,e⟩
    refine ⟨m,u,fun x y => ?_⟩
    obtain ⟨h,j⟩ := substitution b u
    obtain ⟨d₁,n₁⟩ := scaling (d:=d) (k:=k) p r s x y
    obtain ⟨d₂,n₂⟩ := scaling (d:=d) (k:=k) (change q m) t l x y
    rw [e,d₂,h] at d₁
    rw [e,n₂,j,show V d k p x y = _ from value a x y,← mul_assoc,← mul_assoc,d₁] at n₁
    exact mul_left_cancel₀ (mul_pos i o).ne' n₁.symm
  rintro ⟨m,u,h⟩
  obtain ⟨j,l⟩ := substitution b u
  let z := change q m
  have zo : 0 < det z := j.symm ▸ v
  have eq (x y : ℤ) : V d k z x y = det z * eval f x y := by
    unfold z; rw [j,l,h]
  have A := eq 1 0
  have C := eq 0 1
  have M := eq 1 1
  simp [V,eval] at A C M
  have gz : Gives d k z f := by
    refine ⟨A,?_,C⟩
    unfold B
    unfold N at A C M
    linear_combination M - A - C
  obtain ⟨r,s⟩ := recover o zo a gz
  refine ⟨m,u,z.x,z.y,p.x,p.y,positive neg z zo,positive neg p o,?_⟩
  change scale d k z.x z.y p = scale d k p.x p.y z
  simp only [scale,Pair.mk.injEq]
  exact ⟨by ring,by ring,r.symm,s.symm⟩

abbrev Lattice (d k : ℤ) := {p : Pair // 0 < det p ∧ Stable d k p}
def similar (p q : Lattice d k) := Related d k p.val q.val
def equivalent (f g : Form D) := ∃ m : Pair, det m = 1 ∧ ∀ x y,
  eval f x y = eval g (m.x*x+m.z*y) (m.y*x+m.w*y)

lemma reflexiveForm (f : Form D) : equivalent f f :=
  ⟨⟨1,0,0,1⟩,by decide,by simp⟩

lemma reflexiveIdeal (p : Lattice d k) : similar p p := by
  refine ⟨⟨1,0,0,1⟩,by decide,1,0,1,0,by simp [N],by simp [N],?_⟩
  simp [scale,change]

/-- nt.ideals.forms.proof. The quotient bijection sends each oriented ideal basis
to its norm form, with inverse represented by (a,(b+√D)/2). -/
theorem bijection (neg : d^2-4*k < 0) :
    ∃ e : Quot (@similar d k) ≃ Quot (@equivalent (d^2-4*k)),
    ∀ p : Lattice d k, ∀ f : Form (d^2-4*k), Gives d k p.val f →
      e (Quot.mk _ p) = Quot.mk _ f := by
  classical
  have forms (p : Lattice d k) := integralForm neg p.val p.property.1 p.property.2
  choose F hF using forms
  have bases (f : Form (d^2-4*k)) : ∃ p : Lattice d k, Gives d k p.val f := by
    obtain ⟨p,o,s,g⟩ := realize f
    exact ⟨⟨p,o,s⟩,g⟩
  choose P hP using bases
  let toF : Quot (@similar d k) → Quot (@equivalent (d^2-4*k)) :=
    Quot.lift (fun p => Quot.mk _ (F p)) fun p q h => Quot.sound
      ((correspondence neg p.property.1 q.property.1 (hF p) (hF q)).mp h)
  let toP : Quot (@equivalent (d^2-4*k)) → Quot (@similar d k) :=
    Quot.lift (fun f => Quot.mk _ (P f)) fun f g h => Quot.sound
      ((correspondence neg (P f).property.1 (P g).property.1 (hP f) (hP g)).mpr h)
  have law (p : Lattice d k) (f : Form (d^2-4*k)) (g : Gives d k p.val f) :
      toF (Quot.mk _ p) = Quot.mk _ f :=
    Quot.sound ((correspondence neg p.property.1 p.property.1 (hF p) g).mp (reflexiveIdeal p))
  refine ⟨⟨toF,toP,?_,?_⟩,law⟩
  · intro x
    induction x using Quot.inductionOn with
    | _ p => exact Quot.sound ((correspondence neg (P (F p)).property.1 p.property.1
        (hP (F p)) (hF p)).mpr (reflexiveForm _))
  · intro x
    induction x using Quot.inductionOn with
    | _ f => exact law (P f) f (hP f)
-- On the boundary |b| = a or a = c take the representative with b ≥ 0.
/-- nt.ideals.forms.proof, example in the remarks. Exactly the two reduced
coefficient triples of discriminant −20. -/
theorem reducedTwenty (a b c : ℤ) :
    (0 < a ∧ b^2-4*a*c = -20 ∧ |b| ≤ a ∧ a ≤ c ∧
      (|b| = a ∨ a = c → 0 ≤ b)) ↔
    (a = 1 ∧ b = 0 ∧ c = 5) ∨ (a = 2 ∧ b = 2 ∧ c = 3) := by
  constructor
  · rintro ⟨p,h,u,v,t⟩
    obtain ⟨l,r⟩ := abs_le.mp u
    have m : a ≤ 2 := by
      by_contra! e
      nlinarith [mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr l)]
    have low : -2 ≤ b := by omega
    have high : b ≤ 2 := by omega
    interval_cases a <;> interval_cases b <;> norm_num at * <;> omega
  rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;> decide

end Arche.Lessons.QuadraticIdeals.Forms
