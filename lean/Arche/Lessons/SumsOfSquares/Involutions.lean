import Mathlib

namespace Arche.Lessons.SumsOfSquares.Involutions
open Finset
abbrev Point := ℤ × ℤ × ℤ

def valid (p : ℕ) (v : Point) : Prop :=
  0 < v.1 ∧ 0 < v.2.1 ∧ 4*v.1*v.2.1 + v.2.2^2 = (p : ℤ)

noncomputable def S (p : ℕ) : Finset Point := by
  classical
  let I := Icc (-(p : ℤ)) (p : ℤ)
  exact (I ×ˢ I ×ˢ I).filter (valid p)

lemma memS {p : ℕ} {v : Point} : v ∈ S p ↔ valid p v := by
  classical
  simp only [S, mem_filter, mem_product, mem_Icc, and_iff_right_iff_imp]
  rintro ⟨hx,hy,e⟩
  have h₁ : v.1 ≤ v.1*v.2.1 := by nlinarith
  have h₂ : v.2.1 ≤ v.1*v.2.1 := by nlinarith
  have h₃ : v.2.2 ≤ v.2.2^2 := by
    rcases le_or_gt v.2.2 0 with h|h <;> nlinarith
  have h₄ : -v.2.2 ≤ v.2.2^2 := by
    rcases le_or_gt 0 v.2.2 with h|h <;> nlinarith
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> nlinarith

def f (v : Point) : Point := (v.2.1,v.1,-v.2.2)
def g (v : Point) : Point := (v.1-v.2.1+v.2.2,v.2.1,2*v.2.1-v.2.2)
def h (v : Point) : Point := (v.2.1,v.1,v.2.2)
def z (v : Point) := v.2.2
def u (v : Point) := v.1-v.2.1+v.2.2

-- Pair the positive and negative values. The zero fibre remains.
lemma pairs (A : Finset Point) (i : Point → Point) (r : Point → ℤ)
    (maps : ∀ v ∈ A, i v ∈ A) (inv : ∀ v, i (i v) = v)
    (flip : ∀ v, r (i v) = -r v) :
    A.card = 2*(A.filter (fun v => 0 < r v)).card + (A.filter (fun v => r v = 0)).card := by
  have eq : (A.filter (fun v => 0 < r v)).card = (A.filter (fun v => r v < 0)).card := by
    apply card_nbij' i i
    · intro v hv
      obtain ⟨ha,hb⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨maps v ha, by simp [flip,hb]⟩
    · intro v hv
      obtain ⟨ha,hb⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨maps v ha, by simp [flip,hb]⟩
    · exact fun v _ => inv v
    · exact fun v _ => inv v
  have a := card_filter_add_card_filter_not (s := A) (fun v => 0 < r v)
  have b := card_filter_add_card_filter_not (s := A.filter (fun v => ¬0 < r v)) (fun v => r v < 0)
  rw [filter_filter,filter_filter] at b
  have e₁ : (fun v => ¬0 < r v ∧ r v < 0) = (fun v => r v < 0) := by funext v; apply propext; omega
  have e₂ : (fun v => ¬0 < r v ∧ ¬r v < 0) = (fun v => r v = 0) := by funext v; apply propext; omega
  simp only [e₁,e₂] at b
  omega

/-- ring.gauss.fermat.proof-three-involutions -/
theorem fermat {p : ℕ} (hp : p.Prime) (ho : p % 2 = 1) :
    (∃ x y : ℤ, (p : ℤ) = x^2+y^2) ↔ p % 4 = 1 := by
  constructor
  · rintro ⟨x,y,e⟩
    have := Int.sq_emod_four x
    have := Int.sq_emod_four y
    omega
  intro hm
  have big := hp.one_lt
  have nz (v : Point) (hv : v ∈ S p) : z v ≠ 0 ∧ u v ≠ 0 := by
    obtain ⟨hx,hy,e⟩ := memS.mp hv
    constructor
    · unfold z
      intro he
      rw [he,zero_pow (by decide : 2 ≠ 0),add_zero,mul_assoc] at e
      omega
    · unfold u
      intro he
      have es : (v.1+v.2.1)^2 = (p : ℤ) := by
        rw [show v.2.2 = v.2.1-v.1 by omega] at e
        linear_combination e
      have en := congrArg Int.natAbs es
      rw [Int.natAbs_pow,Int.natAbs_natCast] at en
      have ef := hp.factorization_self
      rw [← en, Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at ef
      omega
  have half (r : Point → ℤ) (ne : ∀ v ∈ S p, r v ≠ 0) (flip : ∀ v, r (f v) = -r v) :
      (S p).card = 2*((S p).filter (fun v => 0 < r v)).card := by
    have empty : ((S p).filter (fun v => r v = 0)) = ∅ :=
      filter_eq_empty_iff.mpr ne
    rw [pairs (S p) f r _ _ flip,empty,card_empty,add_zero]
    · intro v hv
      obtain ⟨hx,hy,e⟩ := memS.mp hv
      exact memS.mpr ⟨hy,hx,by dsimp [f]; linear_combination e⟩
    · intro v; simp [f]
  let T := (S p).filter (fun v => 0 < z v)
  let U := (S p).filter (fun v => 0 < u v)
  have ht : (S p).card = 2*T.card := half z (fun v hv => (nz v hv).1) (fun _ => rfl)
  have hu : (S p).card = 2*U.card := half u (fun v hv => (nz v hv).2) (by intro v; dsimp [u,f]; ring)
  have gm : ∀ v ∈ U, g v ∈ U := by
    intro v hv
    obtain ⟨hs,hv⟩ := mem_filter.mp hv
    obtain ⟨hx,hy,e⟩ := memS.mp hs
    exact mem_filter.mpr ⟨memS.mpr ⟨hv,hy,by dsimp [g]; linear_combination e⟩,
      by dsimp [g,u]; omega⟩
  have gi : ∀ v, g (g v) = v := by rintro ⟨x,y,w⟩; simp [g]; ring
  let r := fun v : Point => v.2.2-v.2.1
  have pg := pairs U g r gm gi (by intro v; dsimp [r,g]; ring)
  have fixed : U.filter (fun v => r v = 0) = {(((p : ℤ)-1)/4,1,1)} := by
    ext ⟨x,y,w⟩
    rw [mem_filter, mem_singleton]
    unfold U
    rw [mem_filter,memS]
    simp only [valid,u,r,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hx,hy,e⟩,_⟩,he⟩
      have ew : w = y := by omega
      subst w
      have d : y ∣ (p : ℤ) := ⟨4*x+y,by linear_combination -e⟩
      have alt := (Nat.dvd_prime hp).mp (Int.natAbs_dvd_natAbs.mpr d)
      have lt : y < (p : ℤ) := by nlinarith
      have ey : y = 1 := by omega
      subst y
      norm_num at e
      omega
    · rintro ⟨rfl,rfl,rfl⟩
      norm_num
      omega
  rw [fixed,card_singleton] at pg
  have hm' : ∀ v ∈ T, h v ∈ T := by
    intro v hv
    obtain ⟨hs,hv⟩ := mem_filter.mp hv
    obtain ⟨hx,hy,e⟩ := memS.mp hs
    exact mem_filter.mpr ⟨memS.mpr ⟨hy,hx,by dsimp [h]; linear_combination e⟩,hv⟩
  have ph := pairs T h (fun v => v.1-v.2.1) hm' (by intro v; rfl) (by intro v; dsimp [h]; ring)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (T.filter (fun v => v.1-v.2.1 = 0)).card by omega)
  obtain ⟨hs,he⟩ := mem_filter.mp hv
  have e := (memS.mp (mem_filter.mp hs).1).2.2
  rw [sub_eq_zero.mp he] at e
  exact ⟨2*v.2.1,v.2.2,by linear_combination -e⟩

end Arche.Lessons.SumsOfSquares.Involutions
