import Arche.Lessons.Astra.ClaimsDevNtWholeNormWhatOrdinaryIntegersKnow1.Denom
import Arche.Lessons.Astra.ClaimsDevNtWholeNormWhatOrdinaryIntegersKnow1.Index

namespace Arche.Lessons.Astra.ClaimsDevNtWholeNormWhatOrdinaryIntegersKnow1.Grid

noncomputable def point (r : ℂ) : ℤ × ℤ →+ ℂ where
  toFun p := p.1 + p.2 * r
  map_zero' := by simp
  map_add' := by intros; simp; ring

theorem certificate (a b d : ℤ) (hd : ¬ IsSquare d) (h : a ≠ 0 ∨ b ≠ 0)
    (r : ℂ) (hr : r^2 = d) :
    IsLeast {m : ℤ | 1 ≤ m ∧ ∃ x y : ℤ, m / (a+b*r) = x+y*r}
      (((a^2-d*b^2).natAbs : ℤ) / (a.gcd b : ℤ)) ∧
    ∃ G H : AddSubgroup ℂ,
      (∀ z, z ∈ G ↔ ∃ x y : ℤ, z = x+y*r) ∧
      (∀ z, z ∈ H ↔ ∃ x y : ℤ, z = (a+b*r)*(x+y*r)) ∧
      H ≤ G ∧ H.relIndex G = (a^2-d*b^2).natAbs := by
  have ne : a^2 - d*b^2 ≠ 0 := by
    intro e
    have z := (Zsqrtd.norm_eq_zero (fun t he => hd ⟨t,he⟩) (⟨a,b⟩ : Zsqrtd d)).mp
      (by simpa [Zsqrtd.norm, sq, mul_assoc] using e)
    have ab : a = 0 ∧ b = 0 := Zsqrtd.ext_iff.mp z
    exact h.elim (fun no => no ab.1) (fun no => no ab.2)
  have inj : Function.Injective (point r) := by
    rintro ⟨x,y⟩ ⟨z,w⟩ eq
    have hz : (⟨x,y⟩ : Zsqrtd d) = ⟨z,w⟩ :=
      Zsqrtd.lift_injective (d := d) (R := ℂ) ⟨r, by rw [← sq, hr]⟩
        (fun t he => hd ⟨t,he⟩) eq
    exact Prod.ext (congrArg Zsqrtd.re hz) (congrArg Zsqrtd.im hz)
  have nz : (a : ℂ)+b*r ≠ 0 := by
    intro e
    have p : (a,b) = (0,0) := inj (e.trans (map_zero (point r)).symm)
    exact h.elim (fun no => no (congrArg Prod.fst p)) (fun no => no (congrArg Prod.snd p))
  have mul (x y : ℤ) : point r (a*x+d*b*y, b*x+a*y) = (a+b*r)*(x+y*r) := by
    change ((↑(a*x+d*b*y : ℤ)) : ℂ) + ↑(b*x+a*y : ℤ)*r = _
    push_cast
    rw [← hr]
    ring
  constructor
  · convert Denom.denom a b d ne using 1
    ext m
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun _ => exists_congr fun x => exists_congr fun y => ?_
    rw [div_eq_iff nz, mul_comm (_ + _ * r : ℂ) (a+b*r), ← mul,
      show (m : ℂ) = point r (m,0) by simp [point], inj.eq_iff, Prod.mk.injEq]
    simp [eq_comm]
  · obtain ⟨H,mem,index⟩ := Index.index a b d ne
    refine ⟨AddSubgroup.map (point r) ⊤, H.map (point r), ?_, ?_,
      AddSubgroup.map_mono le_top, ?_⟩
    · intro z
      constructor
      · rintro ⟨⟨x,y⟩,_,rfl⟩
        exact ⟨x,y,rfl⟩
      · rintro ⟨x,y,rfl⟩
        exact ⟨(x,y),trivial,rfl⟩
    · intro z
      constructor
      · rintro ⟨p,hp,rfl⟩
        obtain ⟨x,y,rfl⟩ := (mem p).mp hp
        exact ⟨x,y,mul x y⟩
      · rintro ⟨x,y,rfl⟩
        exact ⟨_,(mem _).mpr ⟨x,y,rfl⟩,mul x y⟩
    · rw [AddSubgroup.relIndex_map_map_of_injective _ _ inj, AddSubgroup.relIndex_top_right, index]

end Arche.Lessons.Astra.ClaimsDevNtWholeNormWhatOrdinaryIntegersKnow1.Grid
