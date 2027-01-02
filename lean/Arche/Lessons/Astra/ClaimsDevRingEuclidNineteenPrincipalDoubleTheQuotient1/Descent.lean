import Arche.Lessons.Astra.ClaimsDevRingEuclidNineteenPrincipalDoubleTheQuotient1.Double
import Arche.Lessons.Astra.ClaimsDevRingEuclidNineteenPrincipalDoubleTheQuotient1.Norm
import Arche.Lessons.Astra.ClaimsDevRingEuclidNineteenPrincipalDoubleTheQuotient1.Size

namespace Arche.Lessons.Astra.ClaimsDevRingEuclidNineteenPrincipalDoubleTheQuotient1.Descent

open Arche.Minus19 Arche.Lessons.Next.N1Circle _root_.Arche.Lessons.Astra.ClaimsDevRingEuclidNineteenPrincipalDoubleTheQuotient1.Norm

lemma inverse (d : R) (hd : ¬ 2 ∣ d) : ∃ e g : R, e*d = 1+2*g := by
  let t : R := ⟨d.re/2,d.im/2⟩
  have cases : d = 2*t ∨ d = 1+2*t ∨ d = θ+2*t ∨ d = 1+θ+2*t := by
    have a : d.re = 2*(d.re/2) ∨ d.re = 1+2*(d.re/2) := by omega
    have b : d.im = 2*(d.im/2) ∨ d.im = 1+2*(d.im/2) := by omega
    rcases a with h|h <;> rcases b with k|k
    · left; ext <;> norm_num [two_mul,t] <;> omega
    · right; right; left; ext <;> norm_num [two_mul,t,θ] <;> omega
    · right; left; ext <;> norm_num [show (1 : R).re = 1 by rfl, show (1 : R).im = 0 by rfl,two_mul,t] <;> omega
    · right; right; right; ext <;> norm_num [show (1 : R).re = 1 by rfl, show (1 : R).im = 0 by rfl,two_mul,t,θ] <;> omega
  rcases cases with h|h|h|h
  · exact False.elim (hd ⟨t,h⟩)
  · exact ⟨1,t,by rw [one_mul,h]⟩
  · refine ⟨1+θ,θ-3+(1+θ)*t,?_⟩
    rw [h]; linear_combination coordinates.1
  · refine ⟨θ,θ-3+θ*t,?_⟩
    rw [h]; linear_combination coordinates.1

theorem smaller (a b : R) (ha : a ≠ 0) (nd : ¬ a ∣ b) :
    ∃ x y : R, a*x+b*y ≠ 0 ∧ N (a*x+b*y) < N a := by
  have na : emb a ≠ 0 := fun h => ha (emb_injective (h.trans (map_zero emb).symm))
  let z := emb b / emb a
  obtain ⟨u,v,h⟩ := Double.near z
  let d : R := ⟨u,v⟩
  have ed : emb d = u + v*Double.theta := emb_apply d
  rw [← ed] at h
  change ‖z - emb d‖ < 1 ∨ ‖2*z - emb d‖^2 < 0.48 at h
  have short (k : R) (hk : ‖emb k*z-emb d‖ < 1) : N (a*(-d)+b*k) < N a := by
    have eq : emb (a*(-d)+b*k) = (emb k*z-emb d)*emb a := by
      simp only [map_add,map_mul,map_neg,z]
      field_simp
      ring
    have lt : ‖emb (a*(-d)+b*k)‖ < ‖emb a‖ := by
      rw [eq,norm_mul]
      exact mul_lt_of_lt_one_left (norm_pos_iff.mpr na) hk
    have sq := pow_lt_pow_left₀ lt (norm_nonneg _) (by decide : 2 ≠ 0)
    rw [norm_sq,norm_sq] at sq
    exact_mod_cast sq
  rcases h with h|h
  · refine ⟨-d,1,fun e => nd ⟨d,?_⟩,short 1 (by simpa using h)⟩
    linear_combination e
  by_cases e : a*(-d)+b*2 = 0
  · have hd : ¬ 2 ∣ d := by
      rintro ⟨t,ht⟩
      rw [ht] at e
      apply nd
      refine ⟨t,mul_left_cancel₀ arithmetic.2.2.1.ne_zero ?_⟩
      linear_combination e
    obtain ⟨r,g,hr⟩ := inverse d hd
    have half : 2*(a*(-g)+b*r) = a := by linear_combination r*e + a*hr
    have hn := congrArg N half
    rw [mult,show N 2 = 4 by decide] at hn
    refine ⟨-g,r,?_,by linarith [pos ha]⟩
    intro hz
    exact ha (by rw [← half,hz,mul_zero])
  exact ⟨-d,2,e,short 2 (by rw [map_ofNat]; nlinarith)⟩

theorem certificate :
    (∀ a b : R, a ≠ 0 → ¬ a ∣ b → ∃ x y : R, a*x+b*y ≠ 0 ∧ N (a*x+b*y) < N a) ∧
    (∀ z : ℂ, ∃ a b : ℤ,
      ‖z - (a + b*root)‖ < 1 ∨ ‖2*z - (a + b*root)‖^2 < 0.48) ∧
    IsPrincipalIdealRing R ∧ (2 : FiveHalf.R) ∣ FiveHalf.el 1 1 ^ 2 := by
  refine ⟨smaller,Double.near,Size.generate (s := fun a => (N a.val).toNat) ?_,Double.contrast⟩
  intro a b nd
  obtain ⟨x,y,h,lt⟩ := smaller a.val b a.property nd
  exact ⟨x,y,h,by have := pos h; dsimp; omega⟩

end Arche.Lessons.Astra.ClaimsDevRingEuclidNineteenPrincipalDoubleTheQuotient1.Descent
