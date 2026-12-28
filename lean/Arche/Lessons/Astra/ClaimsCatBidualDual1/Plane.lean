import Mathlib
namespace Arche.Lessons.Astra.ClaimsCatBidualDual1.Plane

theorem slope (a b : ℝ) :
    (a * 1 + b * 1 = 5 ∧ a * 1 + b * (-1) = 1) ↔
    a = 3 ∧ b = 2 ∧ a * 2 + b * (-3) = 0 := by
  constructor
  · rintro ⟨h,k⟩
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨rfl,rfl,_⟩
    norm_num

theorem printRow (a b : ℝ) :
    (∀ x y : ℝ, 6*x + 10*y = a*(2*x) + b*(5*y)) ↔ a = 3 ∧ b = 2 := by
  constructor
  · intro h
    exact ⟨by linarith [h 1 0],by linarith [h 0 1]⟩
  · rintro ⟨rfl,rfl⟩ x y
    ring

theorem newBasis {V : Type*} [AddCommGroup V] [Module ℝ V] (b : Module.Basis (Fin 2) ℝ V)
    (f : Module.Dual ℝ V) (h₁ : f (b 0) = 2) (h₂ : f (b 1) = 3) :
    let v := b 0 + b 1
    f v = 5 ∧ f (b 1) = 3 ∧ (∀ a c : ℝ, a • v + c • b 1 = v ↔ a = 1 ∧ c = 0) ∧
    (∀ w : V, ∃ a c : ℝ, a • v + c • b 1 = w) := by
  dsimp only
  refine ⟨by rw [map_add,h₁,h₂]; norm_num,h₂,fun a c => ?_,fun w => ?_⟩
  · constructor
    · intro h
      have h0 := congrArg (b.coord 0) h
      have h1 := congrArg (b.coord 1) h
      simp [Module.Basis.coord_apply,Module.Basis.repr_self] at h0 h1
      exact ⟨h0,by linarith⟩
    · rintro ⟨rfl,rfl⟩
      simp
  · refine ⟨b.repr w 0,b.repr w 1 - b.repr w 0,?_⟩
    have h := b.sum_repr w
    rw [Fin.sum_univ_two] at h
    rw [smul_add,sub_smul,← h]
    simp

/-- Applying the new-coordinate rule also to the arrow must produce the
same scalar for every pair of arrow and input. -/
def Keeps (M : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∀ a b x y : ℝ, (M (a,b)).1 * (M (x,y)).1 + (M (a,b)).2 * (M (x,y)).2 = a*x+b*y

theorem arrows :
    Keeps (fun p => (-p.2,p.1)) ∧ Keeps (fun p => (p.1,-p.2)) ∧
    ¬ Keeps (fun p => (2*p.1,2*p.2)) ∧ ¬ Keeps (fun p => (p.1+p.2,p.2)) ∧
    (∀ a b x y : ℝ, a*x+b*y = a/2*(2*x)+b/2*(2*y)) ∧
    (∀ x y : ℝ, x = 1*(x+y)+(-1)*y) := by
  refine ⟨fun a b x y => ?_,fun a b x y => ?_,fun h => ?_,fun h => ?_,
    fun a b x y => by ring,fun x y => by ring⟩
  · dsimp; ring
  · dsimp; ring
  · have := h 1 0 1 0
    norm_num at this
  · have := h 1 0 0 1
    norm_num at this

abbrev V := ℝ × ℝ
def Represents (B : V → V → ℝ) : Prop :=
  ∀ f : Module.Dual ℝ V, ∃! w : V, ∀ v, f v = B w v

lemma formula (f : Module.Dual ℝ V) (v : V) :
    f v = f (1,0)*v.1 + f (0,1)*v.2 := by
  have e : v = v.1 • ((1,0) : V) + v.2 • ((0,1) : V) := by ext <;> simp
  conv_lhs => rw [e,map_add,map_smul,map_smul]
  simp [mul_comm]

theorem products :
    Represents (fun w v => w.1*v.1 + w.2*v.2) ∧
    Represents (fun w v => w.1*v.1 - w.2*v.2) ∧
    Represents (fun w v => w.1*v.2 - w.2*v.1) ∧
    ¬ Represents (fun w v => (w.1+w.2)*(v.1+v.2)) := by
  refine ⟨fun f => ?_,fun f => ?_,fun f => ?_,fun bad => ?_⟩
  · refine ⟨(f (1,0),f (0,1)),formula f,fun w h => ?_⟩
    exact Prod.ext (by simpa using (h (1,0)).symm) (by simpa using (h (0,1)).symm)
  · refine ⟨(f (1,0),-f (0,1)),fun v => ?_,fun w h => ?_⟩
    · dsimp; rw [formula f v]; ring
    · exact Prod.ext (by simpa using (h (1,0)).symm) (by simpa using congrArg Neg.neg (h (0,1)).symm)
  · refine ⟨(f (0,1),-f (1,0)),fun v => ?_,fun w h => ?_⟩
    · dsimp; rw [formula f v]; ring
    · exact Prod.ext (by simpa using (h (0,1)).symm) (by simpa using congrArg Neg.neg (h (1,0)).symm)
  · have e : ((1,-1) : V) = 0 := (bad 0).unique (by simp) (by simp)
    norm_num at e

end Arche.Lessons.Astra.ClaimsCatBidualDual1.Plane
