import Arche.Lessons.Astra.FreeTietze1.TrefoilMoves

namespace Arche.Lessons.Astra.FreeTietze1.TrefoilDirect
open Shared TrefoilMoves
noncomputable section

theorem direct :
  ∃ e : P X {β} ≃* P Y {τ},
    e (gen X {β} 0) = (gen Y {τ} 3)⁻¹ * gen Y {τ} 2 ∧
    e (gen X {β} 1) = (gen Y {τ} 2)⁻¹ * (gen Y {τ} 3)^2 ∧
    e.symm (gen Y {τ} 2) = gen X {β} 0 * gen X {β} 1 * gen X {β} 0 ∧
    e.symm (gen Y {τ} 3) = gen X {β} 0 * gen X {β} 1 := by
  let x := gen X {β} 0
  let y := gen X {β} 1
  let a := gen Y {τ} 2
  let b := gen Y {τ} 3
  have xy : x*y*x = y*x*y := (braid _).mp (kill (Set.mem_singleton _))
  have ab : a^2 = b^3 := (knot _).mp (kill (Set.mem_singleton _))
  let F := fun i : I => if i = 0 then b⁻¹ * a else a⁻¹ * b^2
  let G := fun i : I => if i = 2 then x*y*x else x*y
  have prod : b⁻¹ * a * (a⁻¹ * b^2) = b := by group
  have fw : ∀ r ∈ ({β} : Set (W I)), ev F r = 1 := by
    intro r hr
    obtain rfl := Set.mem_singleton_iff.mp hr
    apply (braid _).mpr
    change b⁻¹ * a * (a⁻¹ * b^2) * (b⁻¹ * a) = a⁻¹ * b^2 * (b⁻¹ * a) * (a⁻¹ * b^2)
    rw [prod,mul_assoc (a⁻¹*b^2),prod,mul_assoc,← pow_succ,← ab]
    group
  have bw : ∀ r ∈ ({τ} : Set (W I)), ev G r = 1 := by
    intro r hr
    obtain rfl := Set.mem_singleton_iff.mp hr
    apply (knot _).mpr
    change (x*y*x)^2 = (x*y)^3
    calc
      _ = (x*y*x)*(y*x*y) := by rw [← xy,sq]
      _ = _ := by simp [pow_succ,mul_assoc]
  obtain ⟨f,hf⟩ := Shared.lift (X := X) (by simp [Ok,Uses,β,X]; grind) F fw
  obtain ⟨g,hg⟩ := Shared.lift (X := Y) (by simp [Ok,Uses,τ,Y]; grind) G bw
  have fx : f x = b⁻¹ * a := hf 0 (by simp [X])
  have fy : f y = a⁻¹ * b^2 := hf 1 (by simp [X])
  have ga : g a = x*y*x := hg 2 (by simp [Y])
  have gb : g b = x*y := hg 3 (by simp [Y])
  have gf : g.comp f = MonoidHom.id _ := by
    apply agree
    simp only [X,Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro i (rfl|rfl)
    · change g (f x) = x
      rw [fx,map_mul,map_inv,ga,gb]
      group
    · change g (f y) = y
      rw [fy,map_mul,map_inv,map_pow,ga,gb,sq]
      group
  have fg : f.comp g = MonoidHom.id _ := by
    apply agree
    simp only [Y,Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro i (rfl|rfl)
    · change f (g a) = a
      rw [ga,map_mul,map_mul,fx,fy,prod]
      group
    · change f (g b) = b
      rw [gb,map_mul,fx,fy,prod]
  exact ⟨MonoidHom.toMulEquiv f g gf fg,fx,fy,ga,gb⟩

end
end Arche.Lessons.Astra.FreeTietze1.TrefoilDirect
