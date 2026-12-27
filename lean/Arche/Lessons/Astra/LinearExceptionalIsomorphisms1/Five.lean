import Arche.Lessons.CertFour.LinIwasawa.SmallFields
import Arche.Lessons.Astra.LinearPslSimple1.Orders
import Arche.Lessons.SmallSimple.OneSixtyEight

noncomputable section
namespace Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Five
open Arche.Lessons.CertFour.LinIwasawa Line SmallFields
open Arche.Lessons.Astra.LinearPslSimple1
open scoped MatrixGroups
open Matrix Equiv OnePoint Subgroup

abbrev F := ZMod 5
instance : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev L := OnePoint F
local instance : DecidableEq L := inferInstanceAs (DecidableEq (Option F))
local instance : Fintype L := inferInstanceAs (Fintype (Option F))
abbrev G := PGL(2,F)
abbrev J := H F

def two : Fˣ := Units.mk0 (2 : F) (by decide)
def X : G := aff (1 : Fˣ) 1
def D : G := aff two 0
def T : G := Line.flip F

def x : Perm L where
  toFun z := Option.elim z (none : L) fun a => ((a + 1 : F) : L)
  invFun z := Option.elim z (none : L) fun a => ((a - 1 : F) : L)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def d : Perm L where
  toFun z := Option.elim z (none : L) fun a => ((2 * a : F) : L)
  invFun z := Option.elim z (none : L) fun a => ((3 * a : F) : L)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def t : Perm L where
  toFun z := Option.elim z (Option.some 0) fun a => if a = 0 then none else Option.some (-a⁻¹)
  invFun z := Option.elim z (Option.some 0) fun a => if a = 0 then none else Option.some (-a⁻¹)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

lemma xAct : moeb F X = x := by
  ext1 z
  induction z using OnePoint.rec with
  | infty => exact aff_infty (1 : Fˣ) 1
  | coe a => rw [moeb_apply,X,aff_coe,Units.val_one,one_mul]; rfl

lemma dAct : moeb F D = d := by
  ext1 z
  induction z using OnePoint.rec with
  | infty => exact aff_infty two 0
  | coe a => rw [moeb_apply,D,aff_coe,add_zero]; rfl

lemma tAct : moeb F T = t := by
  ext1 z
  induction z using OnePoint.rec with
  | infty => exact flip_infty
  | coe a =>
    rw [moeb_apply,T,Line.flip,Line.mk_smul,smul_some_eq_ite]
    change (if (1 : F)*a + 0 = 0 then ∞ else (((0*a + -1)/(1*a + 0) : F) : L)) = _
    simp only [one_mul,add_zero,zero_mul,zero_add,neg_div,one_div]
    rfl

def r (k : F) : Perm L where
  toFun z := Option.elim z (none : L) fun a => ((2*k-a : F) : L)
  invFun z := Option.elim z (none : L) fun a => ((2*k-a : F) : L)
  left_inv := by revert k; decide +kernel
  right_inv := by revert k; decide +kernel

def u (k : F) (c : F) (z : L) : L :=
  Option.elim z (Option.some k) fun a => if a = k then none else Option.some (k+c/(a-k))

def s (k : F) : Perm L where
  toFun := u k 1
  invFun := u k 1
  left_inv := by revert k; decide +kernel
  right_inv := by revert k; decide +kernel

def V (k : F) : Finset (Perm L) := {1,r k,s k,r k * s k}

def X' : Perm F := Equiv.addRight 1
def D' : Perm F := Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 4 3
def T' : Perm F := Equiv.swap 1 2 * Equiv.swap 3 4

def move (g : Perm L) (k : F) : Finset (Perm L) :=
  (V k).map (MulAut.conj g).toEquiv.toEmbedding

set_option maxHeartbeats 2000000 in
lemma tables :
    (∀ k, (V k).card = 4 ∧ ∀ z, (r k * s k : Perm L) z = u k (-1) z) ∧
    (∀ k l, V k = V l → k = l) ∧
    (∀ k, move x k = V (X' k)) ∧
    (∀ k, move t k = V (T' k)) ∧
    (∀ k, move d k = V (D' k)) := by
  decide +kernel

def Acts (g : G) (p : Perm F) := ∀ k, move (moeb F g) k = V (p k)

lemma Acts.unique {g : G} {p q : Perm F} (a : Acts g p) (b : Acts g q) : p = q := by
  ext1 k
  exact tables.2.1 _ _ ((a k).symm.trans (b k))

lemma Acts.mul {g h : G} {p q : Perm F} (a : Acts g p) (b : Acts h q) :
    Acts (g*h) (p*q) := by
  intro k
  rw [map_mul,Perm.mul_apply,← a,move,move,← b,move,Finset.map_map]
  congr 1

lemma Acts.one : Acts 1 1 := by
  intro k
  rw [map_one,Perm.one_apply]
  ext f
  simp [move]; rfl

lemma Acts.pow {g : G} {p : Perm F} (a : Acts g p) (n : ℕ) : Acts (g^n) (p^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact Acts.one
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul a

lemma ax : Acts X X' := fun k => by rw [xAct]; exact tables.2.2.1 k
lemma at' : Acts T T' := fun k => by rw [tAct]; exact tables.2.2.2.1 k
lemma ad : Acts D D' := fun k => by rw [dAct]; exact tables.2.2.2.2 k

lemma affzero : aff (1 : Fˣ) 0 = 1 := by
  apply eq_one_of_fix (aff_infty _ _)
  all_goals rw [aff_coe]; simp

lemma translate (n : ℕ) : X^n = aff (1 : Fˣ) (n : F) := by
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero,affzero]
  | succ n ih => rw [pow_succ',ih,X,aff_mul]; simp

lemma scale (n : ℕ) : D^n = aff (two^n) 0 := by
  induction n with
  | zero => rw [pow_zero,pow_zero,affzero]
  | succ n ih => rw [pow_succ,ih,D,aff_mul,pow_succ]; simp

lemma affine (a : Fˣ) (b : F) : ∃ p, Acts (aff a b) p := by
  have au : ∀ y : Fˣ, ∃ i : Fin 4, two^i.val = y := by decide +kernel
  obtain ⟨i,rfl⟩ := au a
  have m := (ax.pow b.val).mul (ad.pow i.val)
  rw [translate,scale,aff_mul,ZMod.natCast_zmod_val,one_mul,mul_zero,zero_add] at m
  exact ⟨_,m⟩

lemma allActs (g : G) : ∃ p, Acts g p := by
  have base (z : L) : ∃ a p, Acts a p ∧ a • (∞ : L) = z := by
    induction z using OnePoint.rec with
    | infty => exact ⟨1,1,Acts.one,one_smul _ _⟩
    | coe b =>
      obtain ⟨p,hp⟩ := affine 1 b
      exact ⟨_,_,hp.mul at',by rw [mul_smul,T,flip_infty,aff_coe]; simp⟩
  obtain ⟨a,p,hp,e⟩ := base (g • (∞ : L))
  have fix : (a⁻¹*g) • (∞ : L) = ∞ := by rw [mul_smul,← e,inv_smul_smul]
  obtain ⟨A,hA⟩ := ProjGenLinGroup.mk_surjective (a⁻¹*g)
  rw [← hA] at fix
  obtain ⟨c,b,_,_,h⟩ := eq_aff ((fix_infty A).mp fix)
  obtain ⟨q,hq⟩ := affine c b
  rw [← h,hA] at hq
  exact ⟨_,by simpa using hp.mul hq⟩

def action : G →* Perm F where
  toFun g := (allActs g).choose
  map_one' := (allActs 1).choose_spec.unique Acts.one
  map_mul' g h := (allActs _).choose_spec.unique ((allActs g).choose_spec.mul (allActs h).choose_spec)

end Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Five
