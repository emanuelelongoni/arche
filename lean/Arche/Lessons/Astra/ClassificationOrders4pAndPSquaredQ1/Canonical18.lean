import Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ1.Split18
import Mathlib.Algebra.Module.ZMod

namespace Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ1.Canonical18

open Models Models.Label Split18 Arche.Drills.Items.TwoRunsPSquaredQ

variable {P : Type*} [CommGroup P]

lemma twist (A : MulAut (C 9)) (h : ∀ v, A (A v) = v) :
    (∀ v, A v = v) ∨ ∀ v, A v = v⁻¹ := by
  let f : ZMod 9 →+ ZMod 9 :=
    { toFun := fun x => (A (Multiplicative.ofAdd x)).toAdd
      map_zero' := map_one A
      map_add' := fun x y => map_mul A _ _ }
  let t := f 1
  have eq (x : ZMod 9) : f x = x*t := by
    have e := map_nsmul f x.val 1
    simpa [nsmul_eq_mul,t] using e
  have sqt : t^2 = 1 := (sq t).trans ((eq t).symm.trans (h (Multiplicative.ofAdd 1)))
  rcases (by decide : ∀ z : ZMod 9, z^2 = 1 → z = 1 ∨ z = -1) t sqt with a|a
  · exact .inl (fun v => show f v.toAdd = v.toAdd by rw [eq,a,mul_one])
  · exact .inr (fun v => show f v.toAdd = -v.toAdd by rw [eq,a,mul_neg_one])

abbrev R := ZMod 3
abbrev V := R × R

def linear (A : MulAut Plane) : V →ₗ[R] V :=
  AddMonoidHom.toZModLinearMap 3
    { toFun := fun v => ((A (Multiplicative.ofAdd v.1,Multiplicative.ofAdd v.2)).1.toAdd,
          (A (Multiplicative.ofAdd v.1,Multiplicative.ofAdd v.2)).2.toAdd)
      map_zero' := congrArg (fun x : Plane => (x.1.toAdd,x.2.toAdd)) (map_one A)
      map_add' := fun x y => congrArg (fun x : Plane => (x.1.toAdd,x.2.toAdd))
        (map_mul A (Multiplicative.ofAdd x.1,Multiplicative.ofAdd x.2)
          (Multiplicative.ofAdd y.1,Multiplicative.ofAdd y.2)) }

def pos (L : V →ₗ[R] V) (x : V) := (2 : R) • (x + L x)
def neg (L : V →ₗ[R] V) (x : V) := (2 : R) • (x - L x)

lemma projections (L : V →ₗ[R] V) (h : ∀ v, L (L v) = v) (x : V) :
    pos L x + neg L x = x ∧ L (pos L x) = pos L x ∧ L (neg L x) = -neg L x := by
  unfold pos neg
  refine ⟨?_,?_,?_⟩
  · rw [← smul_add,show x + L x + (x - L x) = (2 : R) • x by rw [two_smul]; abel,
      smul_smul,show (2 : R)*2 = 1 by decide,one_smul]
  · rw [map_smul,map_add,h,add_comm]
  · rw [map_smul,map_sub,h,← neg_sub x,smul_neg]

lemma bothZero {x y : V} (L : V →ₗ[R] V) (hx : L x = x) (hy : L y = -y)
    (e : x+y = 0) : x = 0 ∧ y = 0 := by
  have e' := congrArg L e
  rw [map_add,hx,hy,map_zero] at e'
  have z : y = 0 := by
    have yz : (2 : R) • y = 0 := by
      rw [two_smul]
      calc
        _ = (x+y) - (x + -y) := by abel
        _ = _ := by rw [e,e',sub_zero]
    exact (smul_eq_zero.mp yz).resolve_left (by decide)
  exact ⟨by simpa [z] using e,z⟩

/-- In the mixed case the two nonzero projected vectors form a basis.
Columns of opposite signs are independent, hence span this finite plane. -/
lemma diagonal (L : V →ₗ[R] V) (h : ∀ v, L (L v) = v)
    (hi : ¬ ∀ v, L v = v) (hn : ¬ ∀ v, L v = -v) :
    ∃ B : V ≃ₗ[R] V, ∀ v, B (L v) = ((B v).1,-(B v).2) := by
  obtain ⟨x,nx,hx⟩ : ∃ x, x ≠ 0 ∧ L x = x := by
    by_contra! h'
    apply hn
    intro v
    obtain ⟨e,a,b⟩ := projections L h v
    have z : pos L v = 0 := by by_contra ne; exact h' _ ne a
    rw [z,zero_add] at e
    rwa [e] at b
  obtain ⟨y,ny,hy⟩ : ∃ y, y ≠ 0 ∧ L y = -y := by
    by_contra! h'
    apply hi
    intro v
    obtain ⟨e,a,b⟩ := projections L h v
    have z : neg L v = 0 := by by_contra ne; exact h' _ ne b
    rw [z,add_zero] at e
    rwa [e] at a
  let F : V →ₗ[R] V :=
    { toFun := fun v => v.1 • x + v.2 • y
      map_add' := fun a b => by simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
      map_smul' := fun a b => by simp [mul_smul,smul_add] }
  have bij : Function.Bijective F := by
    apply Finite.injective_iff_bijective.mp
    apply (injective_iff_map_eq_zero F).mpr
    intro v hv
    have e := bothZero (x := v.1 • x) (y := v.2 • y) L
      (by rw [map_smul,hx]) (by rw [map_smul,hy,smul_neg]) hv
    exact Prod.ext ((smul_eq_zero.mp e.1).resolve_right nx)
      ((smul_eq_zero.mp e.2).resolve_right ny)
  let B := (LinearEquiv.ofBijective F bij).symm
  refine ⟨B,fun v => ?_⟩
  apply B.symm.injective
  rw [B.symm_apply_apply]
  have e : (B v).1 • x + (B v).2 • y = v := B.symm_apply_apply v
  change L v = (B v).1 • x + -(B v).2 • y
  exact (congrArg L e.symm).trans (by rw [map_add,map_smul,map_smul,hx,hy,smul_neg,neg_smul])

def toMul (B : V ≃ₗ[R] V) : Plane ≃* Plane :=
  let e := MulEquiv.prodMultiplicative R R
  e.symm.trans ((AddEquiv.toMultiplicative B.toAddEquiv).trans e)

lemma solve (size : Nat.card P = 9) (β : MulAut P) (h : ∀ v, β (β v) = v) : Fits β := by
  have sq {Q : Type} [Group Q] (e : P ≃* Q) (v : Q) :
      MulAut.congr e β (MulAut.congr e β v) = v := by
    simp [MulAut.congr_apply,h]
  have cv {Q : Type} [Group Q] (e : P ≃* Q) (v : P) :
      MulAut.congr e β (e v) = e (β v) := by simp [MulAut.congr_apply]
  rcases order_sq Nat.prime_three size with ⟨⟨e⟩⟩|⟨⟨e⟩⟩
  · rcases twist _ (sq e) with a|a
    · exact ⟨cyclic,e,fun v => (cv e v).symm.trans (a _)⟩
    · exact ⟨polygon,e,fun v => (cv e v).symm.trans (a _)⟩
  let L := linear (MulAut.congr e β)
  have hl (v : V) : L (L v) = v := sq e v
  by_cases a : ∀ v, L v = v
  · exact ⟨abelian,e,fun v => (cv e v).symm.trans (a (e v))⟩
  by_cases b : ∀ v, L v = -v
  · exact ⟨inverted,e,fun v => (cv e v).symm.trans (b (e v))⟩
  obtain ⟨B,diag⟩ := diagonal L hl a b
  refine ⟨mixed,e.trans (toMul B),fun v => ?_⟩
  exact (congrArg (toMul B) (cv e v).symm).trans (diag (e v))

theorem certificate {G : Type*} [Group G] (hG : Nat.card G = 18) : Result G :=
  classify solve hG

end Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ1.Canonical18
