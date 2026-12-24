import Mathlib

/-! The integer Heisenberg group in matrix coordinates, with its two standard generators:
the commutator shortcut and the box that contains a word ball. -/

namespace Arche.Lessons.Geometric.Heisenberg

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

def box (m : ℕ) : Finset U :=
  let t (r : ℕ) := Finset.Icc (-(r:ℤ)) (r:ℤ)
  ((t m) ×ˢ ((t m) ×ˢ (t (m^2)))).map
    ⟨fun p => ⟨p.1,p.2.1,p.2.2⟩,by rintro ⟨a,b,c⟩ ⟨d,e,f⟩; simp⟩

lemma size (m : ℕ) : (box m).card = (2*m+1)^2*(2*m^2+1) := by
  have t (r : ℕ) : (Finset.Icc (-(r:ℤ)) (r:ℤ)).card = 2*r+1 := by
    rw [Int.card_Icc]; omega
  simp only [box,Finset.card_map,Finset.card_product,t]
  ring

lemma inBox (m : ℕ) (p : U) : p ∈ box m ↔
    p.a.natAbs ≤ m ∧ p.b.natAbs ≤ m ∧ p.c.natAbs ≤ m^2 := by
  obtain ⟨a,b,c⟩ := p
  have coord (x : ℤ) (r : ℕ) : x ∈ Finset.Icc (-(r:ℤ)) (r:ℤ) ↔ x.natAbs ≤ r := by
    rw [Finset.mem_Icc]; omega
  simp only [box,Finset.mem_map,Finset.mem_product,coord]
  constructor
  · rintro ⟨⟨d,e,f⟩,h,eq⟩
    change U.mk d e f = U.mk a b c at eq
    cases eq
    exact h
  · exact fun h => ⟨(a,b,c),h,rfl⟩

def ball (n : ℕ) := {p | S.wordLength p ≤ n}

lemma outside (n : ℕ) : ball n ⊆ ↑(box n) := by
  intro p hp
  obtain ⟨w,hl,rfl⟩ := (S.wordLength_le_iff p).mp hp
  clear hp
  rw [Finset.mem_coe,inBox]
  induction w using List.reverseRecOn generalizing n with
  | nil => simp [identityU]
  | append_singleton w a ih =>
    simp only [List.length_append,List.length_singleton] at hl
    obtain ⟨ha,hb,hc⟩ := ih w.length le_rfl
    have sq : w.length^2 + w.length ≤ n^2 := by nlinarith
    obtain ⟨i,b⟩ := a
    rw [S.wordProd_append,S.wordProd_singleton]
    have x : S.val true = X 1 := rfl
    have y : S.val false = Y 1 := rfl
    cases i <;> cases b <;>
      simp [x,y,product,inverse,X,Y] <;> omega

end Arche.Lessons.Geometric.Heisenberg
