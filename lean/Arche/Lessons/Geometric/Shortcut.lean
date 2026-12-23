import Mathlib

namespace Arche.Lessons.Geometric.Shortcut

-- Coordinates (12,23,13) of an upper unitriangular integer matrix.
@[ext] structure U where
  a : ℤ
  b : ℤ
  c : ℤ

instance : One U := ⟨⟨0,0,0⟩⟩
instance : Mul U := ⟨fun p q => ⟨p.a+q.a,p.b+q.b,p.c+q.c+p.a*q.b⟩⟩
instance : Inv U := ⟨fun p => ⟨-p.a,-p.b,-p.c+p.a*p.b⟩⟩
lemma product (p q : U) : p*q = ⟨p.a+q.a,p.b+q.b,p.c+q.c+p.a*q.b⟩ := rfl
lemma inverse (p : U) : p⁻¹ = ⟨-p.a,-p.b,-p.c+p.a*p.b⟩ := rfl
lemma identityU : (1:U) = ⟨0,0,0⟩ := rfl
instance : Group U where
  mul_assoc := by intros; ext <;> simp only [product] <;> ring
  one_mul := by intros; ext <;> simp only [product,identityU] <;> ring
  mul_one := by intros; ext <;> simp only [product,identityU] <;> ring
  inv_mul_cancel := by intros; ext <;> simp only [product,inverse,identityU] <;> ring

def X (a : ℤ) : U := ⟨a,0,0⟩
def Y (b : ℤ) : U := ⟨0,b,0⟩
def Z (c : ℤ) : U := ⟨0,0,c⟩

lemma comm (a b : ℤ) : X a * Y b * (X a)⁻¹ * (Y b)⁻¹ = Z (a*b) := by
  ext <;> simp only [product,inverse,X,Y,Z] <;> ring

lemma decomp (p : U) : Y p.b * X p.a * Z p.c = p := by
  ext <;> simp only [product,X,Y,Z] <;> ring

lemma powers {G : Type} [Group G] (f : ℤ → G) (zero : f 0 = 1)
    (add : ∀ i j, f (i+j) = f i * f j) (i : ℤ) : f 1 ^ i = f i := by
  induction i using Int.induction_on with
  | zero => simp [zero]
  | succ i ih => rw [zpow_add,zpow_one,ih,add]
  | pred i ih =>
    rw [zpow_sub,zpow_one,ih,eq_comm,eq_mul_inv_iff_mul_eq,← add]
    congr 1
    omega

lemma powX (i : ℤ) : X 1 ^ i = X i :=
  powers X rfl (by intros; ext <;> simp only [product,X] <;> ring) i
lemma powY (i : ℤ) : Y 1 ^ i = Y i :=
  powers Y rfl (by intros; ext <;> simp only [product,Y] <;> ring) i
lemma powZ (i : ℤ) : Z 1 ^ i = Z i :=
  powers Z rfl (by intros; ext <;> simp only [product,Z] <;> ring) i
def S : Group.Generators U Bool where
  val b := if b then X 1 else Y 1
  closure_eq_top := by
    let H := Subgroup.closure (Set.range fun b : Bool => if b then X 1 else Y 1)
    have x : X 1 ∈ H := Subgroup.subset_closure ⟨true,rfl⟩
    have y : Y 1 ∈ H := Subgroup.subset_closure ⟨false,rfl⟩
    have z := H.mul_mem (H.mul_mem (H.mul_mem x y) (H.inv_mem x)) (H.inv_mem y)
    rw [comm,one_mul] at z
    apply top_unique
    intro p _
    change p ∈ H
    exact decomp p ▸ (by
      rw [← powY,← powX,← powZ]
      exact H.mul_mem (H.mul_mem (H.zpow_mem y _) (H.zpow_mem x _)) (H.zpow_mem z _) :
      Y p.b * X p.a * Z p.c ∈ H)

lemma unitPower {G I : Type} [Group G] (P : Group.Generators G I) (i : I) (a : ℤ) :
    P.wordLength (P.val i ^ a) ≤ a.natAbs := by
  have one : P.wordLength (P.val i) ≤ 1 := by
    simpa [Group.Generators.wordProd_singleton] using P.wordLength_wordProd_le [(i,true)]
  have pos (n : ℕ) : P.wordLength (P.val i ^ n) ≤ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      exact (P.wordLength_mul_le _ _).trans (Nat.add_le_add ih one)
  cases a with
  | ofNat n => simpa using pos n
  | negSucc n => change P.wordLength (P.val i ^ (-((n+1:ℕ):ℤ))) ≤ n+1
                 rw [zpow_neg,P.wordLength_inv,zpow_natCast]
                 exact pos _

lemma cost (a b : ℤ) : S.wordLength (Z (a*b)) ≤ 2*(a.natAbs+b.natAbs) := by
  have x : S.wordLength (X a) ≤ a.natAbs := by rw [← powX]; exact unitPower S true a
  have y : S.wordLength (Y b) ≤ b.natAbs := by rw [← powY]; exact unitPower S false b
  rw [← comm]
  have h := S.wordLength_mul_le (X a) (Y b)
  have j := S.wordLength_mul_le (X a * Y b) (X a)⁻¹
  have k := S.wordLength_mul_le (X a * Y b * (X a)⁻¹) (Y b)⁻¹
  rw [S.wordLength_inv] at j k
  omega

abbrev H := Subgroup.zpowers (Z 1)
def z : H := ⟨Z 1,Subgroup.mem_zpowers _⟩
def T : Group.Generators H Unit where
  val _ := z
  closure_eq_top := by
    apply top_unique
    intro p _
    obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp p.property
    have e : p = z ^ i := Subtype.ext (by rw [Subgroup.coe_zpow]; exact hi.symm)
    rw [e]
    apply Subgroup.zpow_mem
    exact Subgroup.subset_closure ⟨(),rfl⟩

lemma inside (i : ℤ) : T.wordLength (z ^ i) = i.natAbs := by
  refine le_antisymm (unitPower T () i) ?_
  change i.natAbs ≤ T.wordLength (z ^ i)
  obtain ⟨w,hw,he⟩ := T.exists_isGeodesic (z ^ i)
  have readWord (l : List (Unit × Bool)) : ∃ j : ℤ, j.natAbs ≤ l.length ∧
      T.wordProd l = z ^ j := by
    induction l with
    | nil => exact ⟨0,by simp,by simp⟩
    | cons a l ih =>
      obtain ⟨j,hj,e⟩ := ih
      obtain ⟨u,b⟩ := a
      rw [T.wordProd_cons,e,List.length_cons]
      cases b
      · exact ⟨-1+j,by omega,by rw [zpow_add,zpow_neg_one]; rfl⟩
      · exact ⟨1+j,by omega,by rw [zpow_add,zpow_one]; rfl⟩
  obtain ⟨j,hj,e⟩ := readWord w
  have eq := congrArg (fun h : H => (h:U).c) (e.symm.trans he)
  change ((z ^ j : H) : U).c = ((z ^ i : H) : U).c at eq
  rw [Subgroup.coe_zpow,Subgroup.coe_zpow,show (z:U) = Z 1 from rfl,powZ,powZ] at eq
  change j = i at eq
  rw [← he,hw.eq,← eq]
  exact hj

/-- grp.geometric.false-subgroup.witness -/
theorem shortcut : ¬ ∃ C : ℝ, ∀ h : H,
    (T.wordLength h : ℝ) ≤ C * S.wordLength (h:U) := by
  rintro ⟨C,h⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (max (4*C) 0)
  obtain ⟨large,pos⟩ := max_lt_iff.mp hn
  have hc : 0 ≤ C := by
    have a := h (z ^ (1:ℤ))
    rw [inside] at a
    norm_num at a
    by_contra! neg
    linarith [mul_nonpos_of_nonpos_of_nonneg neg.le
      (Nat.cast_nonneg (α := ℝ) (S.wordLength (z:U)))]
  have a := h (z ^ ((n:ℤ)*n))
  rw [inside,Subgroup.coe_zpow,show (z:U) = Z 1 from rfl,powZ] at a
  have b : (S.wordLength (Z ((n:ℤ)*n)) : ℝ) ≤ 2*((n:ℝ)+n) := by
    exact_mod_cast (by simpa using cost n n : S.wordLength (Z ((n:ℤ)*n)) ≤ 2*(n+n))
  simp only [Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul] at a
  nlinarith [a.trans (mul_le_mul_of_nonneg_left b hc)]

-- The automatic direction in the closing observation.
lemma ambient {G I J : Type} [Group G] (K : Subgroup G)
    (P : Group.Generators G I) (Q : Group.Generators K J) [Finite J] :
    ∃ C : ℕ, ∀ h : K, P.wordLength (h:G) ≤ C * Q.wordLength h := by
  obtain ⟨C,hC⟩ := (Set.finite_range fun j => P.wordLength (Q.val j : G)).bddAbove
  refine ⟨C, fun h => ?_⟩
  obtain ⟨w, hw, rfl⟩ := Q.exists_isGeodesic h
  rw [hw.eq]
  clear hw
  induction w with
  | nil => simp
  | cons a w ih =>
    obtain ⟨j,b⟩ := a
    have hj : P.wordLength (Q.val j : G) ≤ C := hC ⟨j,rfl⟩
    rw [Q.wordProd_cons, Subgroup.coe_mul, List.length_cons, Nat.mul_succ, Nat.add_comm]
    apply (P.wordLength_mul_le _ _).trans
    exact Nat.add_le_add (by cases b <;> simpa using hj) ih

end Arche.Lessons.Geometric.Shortcut
