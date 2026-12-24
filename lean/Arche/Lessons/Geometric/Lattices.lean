import Mathlib

namespace Arche.Lessons.Geometric.Lattices

abbrev L (k : ℕ) := Fin k → ℤ
def len {k : ℕ} (x : L k) := ∑ i, (x i).natAbs
def cube (k n : ℕ) : Finset (L k) :=
  Fintype.piFinset fun _ => Finset.Icc (-(n:ℤ)) (n:ℤ)

lemma cubeSize (k n : ℕ) : (cube k n).card = (2*n+1)^k := by
  simp [cube,Fintype.card_piFinset,Int.card_Icc]
  congr 1
  omega

lemma cubeMem {k n : ℕ} {x : L k} : x ∈ cube k n ↔ ∀ i, (x i).natAbs ≤ n := by
  simp only [cube,Fintype.mem_piFinset,Finset.mem_Icc]
  exact forall_congr' fun i => by omega

lemma outer {k n : ℕ} {x : L k} (h : len x ≤ n) : x ∈ cube k n :=
  cubeMem.mpr fun i => (Finset.single_le_sum (f := fun j => (x j).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h

lemma bounds (k n : ℕ) (_hk : 1 ≤ k) :
    (2*(n/k)+1)^k ≤ {x : L k | len x ≤ n}.ncard ∧
    {x : L k | len x ≤ n}.ncard ≤ (2*n+1)^k := by
  have sub : {x : L k | len x ≤ n} ⊆ ↑(cube k n) := fun _ h => outer h
  have small : (cube k (n/k) : Set (L k)) ⊆ {x | len x ≤ n} := by
    intro x hx
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => cubeMem.mp hx i
    change len x ≤ n
    exact h.trans (by simpa using Nat.mul_div_le n k)
  rw [← cubeSize,← cubeSize,← Set.ncard_coe_finset,← Set.ncard_coe_finset]
  exact ⟨Set.ncard_le_ncard small ((Finset.finite_toSet _).subset sub),
    Set.ncard_le_ncard sub (Finset.finite_toSet _)⟩

variable {A B : Type} [AddGroup A] [AddGroup B]

structure Length (A : Type) [AddGroup A] where
  l : A → ℕ
  zero : l 0 = 0
  tri : ∀ x y, l (x+y) ≤ l x + l y
  neg : ∀ x, l (-x) = l x
  fin : ∀ n, {x | l x ≤ n}.Finite

def Length.d (P : Length A) (x y : A) := P.l (-x+y)
lemma triangle (P : Length A) (x y z : A) : P.d x z ≤ P.d x y + P.d y z := by
  simpa [Length.d,add_assoc] using P.tri (-x+y) (-y+z)
lemma sym (P : Length A) (x y : A) : P.d x y = P.d y x := by
  unfold Length.d
  rw [← P.neg,neg_add_rev,neg_neg]

def lattice (k : ℕ) : Length (L k) where
  l := len
  zero := by simp [len]
  tri x y := by
    unfold len
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => Int.natAbs_add_le _ _
  neg x := by simp [len]
  fin n := (cube k n).finite_toSet.subset fun _ h => outer h

def QI (P : Length A) (Q : Length B) (f : A → B) :=
  ∃ c : ℝ, 1 ≤ c ∧ (∀ x y, (P.d x y : ℝ) ≤ c*((Q.d (f x) (f y) : ℝ)+c) ∧
    (Q.d (f x) (f y) : ℝ) ≤ c*P.d x y+c) ∧
    ∀ y, ∃ x, (Q.d y (f x) : ℝ) ≤ c

lemma count (P : Length A) (Q : Length B) {f : A → B} (h : QI P Q f) :
    ∃ M D : ℕ, ∀ n : ℕ, {x | P.l x ≤ n}.ncard ≤
      M * {y | Q.l y ≤ D*n+D}.ncard := by
  classical
  obtain ⟨c,hc,dist,_⟩ := h
  let D := ⌈c⌉₊ + Q.l (f 0)
  let r := ⌈c*c⌉₊
  let pick (y : B) := if h : ∃ x, f x = y then h.choose else 0
  have sectionF (x : A) : f (pick (f x)) = f x := by
    have e : ∃ z, f z = f x := ⟨x,rfl⟩
    simp only [pick,dite_eq_left e,e.choose_spec]
  have fibre (x : A) : P.d (pick (f x)) x ≤ r := by
    have b := (dist (pick (f x)) x).1
    rw [sectionF,show Q.d (f x) (f x) = 0 by simp [Length.d,Q.zero],Nat.cast_zero,zero_add] at b
    exact Nat.cast_le (α := ℝ) |>.mp (b.trans (Nat.le_ceil _))
  refine ⟨{x | P.l x ≤ r}.ncard,D,fun n => ?_⟩
  have imageBound (x : A) (hx : P.l x ≤ n) : Q.l (f x) ≤ D*n+D := by
    have b := (dist 0 x).2
    rw [show P.d 0 x = P.l x by simp [Length.d]] at b
    have t : Q.l (f x) ≤ Q.l (f 0) + Q.d (f 0) (f x) := by
      simpa [Length.d] using triangle Q 0 (f 0) (f x)
    have a : c ≤ (D:ℝ) := by unfold D; push_cast; linarith [Nat.le_ceil c,Nat.cast_nonneg (α := ℝ) (Q.l (f 0))]
    have e := mul_le_mul a (Nat.cast_le (α := ℝ) |>.mpr hx) (by positivity) (by positivity)
    apply Nat.cast_le (α := ℝ) |>.mp
    have t' := Nat.cast_le (α := ℝ) |>.mpr t
    unfold D at *
    push_cast at *
    linarith [Nat.le_ceil c]
  rw [← Set.ncard_prod]
  apply Set.ncard_le_ncard_of_injOn (fun x => (-pick (f x)+x,f x)) _ _ ((P.fin r).prod (Q.fin _))
  · exact fun x hx => ⟨fibre x,imageBound x hx⟩
  · intro x _ y _ e
    obtain ⟨a,b⟩ := Prod.mk.inj e
    rw [b] at a
    exact add_left_cancel a

lemma reverseQI (P : Length A) (Q : Length B) {f : A → B} (h : QI P Q f) :
    ∃ g, QI Q P g := by
  obtain ⟨c,hc,d,cover⟩ := h
  choose g near using cover
  let C := 3*c*c
  have big : 3*c ≤ C := by unfold C; nlinarith
  refine ⟨g,C,by linarith,?_,?_⟩
  · intro x y
    have close (u v : B) : Q.d u v ≤ Q.d u (f (g u)) +
        Q.d (f (g u)) (f (g v)) + Q.d v (f (g v)) := by
      rw [sym Q v (f (g v))]
      exact (triangle Q u (f (g v)) v).trans
        (Nat.add_le_add_right (triangle Q _ _ _) _)
    have back : Q.d (f (g x)) (f (g y)) ≤ Q.d x (f (g x)) +
        Q.d x y + Q.d y (f (g y)) := by
      rw [sym Q x (f (g x))]
      exact (triangle Q _ y _).trans (Nat.add_le_add_right (triangle Q _ x _) _)
    have a := Nat.cast_le (α := ℝ) |>.mpr (close x y)
    have b := Nat.cast_le (α := ℝ) |>.mpr back
    push_cast at a b
    obtain ⟨lo,hi⟩ := d (g x) (g y)
    constructor
    · have t := mul_le_mul_of_nonneg_right (show c ≤ C by linarith)
        (Nat.cast_nonneg (α := ℝ) (P.d (g x) (g y)))
      nlinarith [near x,near y]
    · have t := mul_le_mul_of_nonneg_right (show c ≤ C by linarith)
        (Nat.cast_nonneg (α := ℝ) (Q.d x y))
      have u := mul_le_mul_of_nonneg_left (show
        (Q.d (f (g x)) (f (g y)) : ℝ) ≤ Q.d x y + 2*c by linarith [near x,near y])
        (show 0 ≤ c by linarith)
      unfold C at *
      linarith
  · intro x
    refine ⟨f x,?_⟩
    have u := mul_le_mul_of_nonneg_left (near (f x)) (show 0 ≤ c by linarith)
    unfold C
    nlinarith [(d x (g (f x))).1]

lemma dimension {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    {f : L k → L l} (hf : QI (lattice k) (lattice l) f) : k ≤ l := by
  obtain ⟨M,D,h⟩ := count _ _ hf
  let B := 2*D*k+2*D+1
  let t := M*B^l+1
  have ht : 1 ≤ t := Nat.le_add_left _ _
  have bound := (bounds k (k*t) hk).1.trans ((h (k*t)).trans
    (Nat.mul_le_mul_left M (bounds l _ hl).2))
  rw [Nat.mul_div_cancel_left _ hk] at bound
  have u : 2*(D*(k*t)+D)+1 ≤ B*t := by
    unfold B
    nlinarith [Nat.mul_le_mul_left (2*D) ht]
  have v := (Nat.pow_le_pow_left (show t ≤ 2*t+1 by omega) k).trans
    (bound.trans (Nat.mul_le_mul_left M (Nat.pow_le_pow_left u l)))
  rw [mul_pow,← mul_assoc] at v
  by_contra! hkl
  have j := (Nat.pow_le_pow_right ht hkl).trans v
  rw [pow_succ,mul_comm (t^l)] at j
  have p : 0 < t^l := pow_pos ht _
  exact (Nat.not_le_of_lt (show M*B^l < t from Nat.lt_succ_self _))
    (Nat.le_of_mul_le_mul_right j p)

/-- x.grp.geometric.lattices.solution -/
theorem classification (k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    (∃ f, QI (lattice k) (lattice l) f) ↔ k = l := by
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨g,hg⟩ := reverseQI _ _ h
    exact le_antisymm (dimension hk hl h) (dimension hl hk hg)
  · rintro rfl
    exact ⟨id,1,le_rfl,fun x y => by simp,fun x => ⟨x,by simp [Length.d,lattice,len]⟩⟩

end Arche.Lessons.Geometric.Lattices
