import Mathlib.GroupTheory.Complement

namespace Arche.Lessons.Products.HomomorphicSectionsFormATorsor
set_option maxHeartbeats 4000000
variable {G Q : Type*} [Group G] [Group Q] (π : G →* Q)
def Sec (s : Q → G) := (∀ x, π (s x) = x) ∧ ∀ x y, s (x*y) = s x * s y
-- Quantifying over every lift makes the definition independent of a section.
def Coc (d : Q → π.ker) := ∀ x y : Q, ∀ g : G, π g = x →
  (d (x*y) : G) = (d x : G) * (g * d y * g⁻¹)
def act (d : Q → π.ker) (s : Q → G) (x : Q) := (d x : G)*s x

theorem certificate (abel : ∀ a b : π.ker, a*b = b*a) (s : Q → G) (hs : Sec π s) :
    (∀ g h : G, π g = π h → ∀ n : π.ker, g*n*g⁻¹ = h*n*h⁻¹) ∧
    Coc π 1 ∧ (∀ d e, Coc π d → Coc π e → Coc π (d*e)) ∧
    (∀ d, Coc π d → Coc π d⁻¹) ∧
    (∀ d, Coc π d → Sec π (act π d s)) ∧ act π 1 s = s ∧
    (∀ d e, act π (d*e) s = act π d (act π e s)) ∧
    (∀ t, Sec π t → ∃! d, Coc π d ∧ act π d s = t) := by
  have comm (a b : G) (ha : π a = 1) (hb : π b = 1) : a*b = b*a :=
    congrArg Subtype.val (abel ⟨a,ha⟩ ⟨b,hb⟩)
  have ind (g h : G) (e : π g = π h) (n : π.ker) : g*n*g⁻¹ = h*n*h⁻¹ := by
    have a := comm (h⁻¹*g) n (by simp [e]) n.property
    simpa [mul_assoc] using congrArg (fun z => h*z*g⁻¹) a
  refine ⟨ind,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x y g _
    simp
  · intro d e hd he x y g hg
    have a := comm (g*d y*g⁻¹) (e x) (by simp [show π (d y) = 1 from (d y).property]) (e x).property
    simp only [Pi.mul_apply,Subgroup.coe_mul,hd x y g hg,he x y g hg]
    rw [mul_assoc, ← mul_assoc (g*(d y:G)*g⁻¹), a]
    simp [mul_assoc]
  · intro d hd x y g hg
    have a := comm (g*d y*g⁻¹) (d x) (by simp [show π (d y) = 1 from (d y).property]) (d x).property
    simp only [Pi.inv_apply,Subgroup.coe_inv,hd x y g hg,← a]
    simp [mul_assoc]
  · intro d hd
    exact ⟨fun x => by simp [act,hs.1,show π (d x) = 1 from (d x).property],
      fun x y => by simp [act,hd x y (s x) (hs.1 x),hs.2,mul_assoc]⟩
  · funext x
    simp [act]
  · intro d e
    funext x
    simp [act,mul_assoc]
  · intro t ht
    let d : Q → π.ker := fun x => ⟨t x*(s x)⁻¹,by simp [MonoidHom.mem_ker,ht.1,hs.1]⟩
    refine ⟨d,⟨?_,by funext x; simp [act,d]⟩,?_⟩
    · intro x y g hg
      rw [ind g (s x) (hg.trans (hs.1 x).symm)]
      simp [d,ht.2,hs.2,mul_assoc]
    · rintro e ⟨_,he⟩
      funext x
      exact Subtype.ext (eq_mul_inv_iff_mul_eq.mpr (congrFun he x))
#print axioms certificate
end Arche.Lessons.Products.HomomorphicSectionsFormATorsor
