import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust4.Square
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust4.Charts

namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust4.Glued
noncomputable section
open Set Descent Models Square
open Arche.Lessons.SurfaceWords.Discs Arche.Lessons.SurfaceWords.Words
open Arche.Lessons.VectorFields

/-- False gives the ordinary torus. True reverses the gluing of the
vertical sides and gives the Klein bottle. -/
def word (b : Bool) : Word ℕ := [(0,true),(1,true),(0,b),(1,false)]

def twist (b : Bool) (x : ℝ) := if b then 1-x else x

lemma invol (b : Bool) (x : ℝ) : twist b (twist b x) = x := by cases b <;> simp [twist]

lemma within (b : Bool) {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) : twist b x ∈ Icc (0:ℝ) 1 := by
  cases b
  · exact h
  · exact ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩

abbrev side (b : Bool) (i : Fin 4) (t : unitInterval) := (poly (word b)).path i t
abbrev proj (b : Bool) := (poly (word b)).pt

structure Frame (b : Bool) (r : Disc → P) : Prop where
  cont : Continuous r
  inj : Function.Injective r
  ran : ∀ p, r p ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  onto : ∀ z ∈ tile, ∃ p, r p = z
  left : ∀ t : unitInterval, r (side b 0 t) = (0,t.val)
  top : ∀ t : unitInterval, r (side b 1 t) = (t.val,1)
  right : ∀ t : unitInterval, r (side b 2 t) = (1,twist b t)
  bottom : ∀ t : unitInterval, r (side b 3 t) = (t.val,0)

lemma frame (b : Bool) : ∃ r : Disc → P, Frame b r := by
  obtain ⟨e,he⟩ := parametrise
  let r (p : Disc) : P := ((e p).val.re,(e p).val.im)
  have link (x : ℝ) (hx : x ∈ Icc (0:ℝ) 4) :
      r (circ 4 x) = ((Square.path x).re,(Square.path x).im) := by
    simp only [r,he x hx]
  refine ⟨r,by unfold r; fun_prop,?_,fun p => (e p).property,?_,?_,?_,?_,?_⟩
  · intro p z eq
    exact e.injective (Subtype.ext (Complex.ext (congrArg Prod.fst eq) (congrArg Prod.snd eq)))
  · rintro ⟨x,y⟩ ⟨hx,hy⟩
    let u : box := ⟨⟨x,y⟩,⟨hx.1,hx.2.le⟩,⟨hy.1,hy.2.le⟩⟩
    exact ⟨e.symm u,by simp [r,u]⟩
  · intro t
    change r (circ 4 ((↑(0:ℕ):ℝ) + (t:ℝ))) = _
    rw [Nat.cast_zero,zero_add,link _ ⟨t.2.1,by linarith [t.2.2]⟩,Square.first t.2]
  · intro t
    change r (circ 4 ((↑(1:ℕ):ℝ) + (t:ℝ))) = _
    have a := t.2.1
    have d := t.2.2
    rw [Nat.cast_one,link _ ⟨by linarith,by linarith⟩,second ⟨by linarith,by linarith⟩]
    simp
  · intro t
    change r (circ 4 ((↑(2:ℕ):ℝ) + dir b t)) = _
    obtain ⟨a,d⟩ := dir_mem b t
    rw [Nat.cast_ofNat,link _ ⟨by linarith,by linarith⟩,third ⟨by linarith,by linarith⟩]
    cases b <;> simp [twist,dir] <;> ring
  · intro t
    change r (circ 4 ((↑(3:ℕ):ℝ) + (1 - (t:ℝ)))) = _
    have a := t.2.1
    have d := t.2.2
    rw [Nat.cast_ofNat,link _ ⟨by linarith,by linarith⟩,fourth ⟨by linarith,by linarith⟩]
    simp
    ring

variable {b : Bool} {r : Disc → P}

lemma reduce (hr : Frame b r) (p : Disc) : ∃ z, r z ∈ tile ∧ proj b z = proj b p := by
  have move (d : Disc) (hd : (r d).1 < 1) : ∃ z, r z ∈ tile ∧ proj b z = proj b d := by
    have h := hr.ran d
    rcases h.2.2.eq_or_lt with he|hl
    · let t : unitInterval := ⟨(r d).1,h.1⟩
      have eq : d = side b 1 t := hr.inj (by rw [hr.top]; exact Prod.ext rfl he)
      refine ⟨side b 3 t,?_,?_⟩
      · rw [hr.bottom]
        exact ⟨⟨t.2.1,hd⟩,le_rfl,zero_lt_one⟩
      · rw [eq]
        exact (poly (word b)).pt_eq_of (s := (3 : Fin 4)) (s' := (1 : Fin 4)) rfl t
    exact ⟨d,⟨⟨h.1.1,hd⟩,h.2.1,hl⟩,rfl⟩
  have h := hr.ran p
  rcases h.1.2.eq_or_lt with he|hl
  · let t : unitInterval := ⟨twist b (r p).2,within b h.2⟩
    have eq : p = side b 2 t := hr.inj (by rw [hr.right]; exact Prod.ext he (invol _ _).symm)
    obtain ⟨z,hz,ez⟩ := move (side b 0 t) (by rw [hr.left]; exact zero_lt_one)
    refine ⟨z,hz,ez.trans ?_⟩
    rw [eq]
    exact (poly (word b)).pt_eq_of (s := (0 : Fin 4)) (s' := (2 : Fin 4)) rfl t
  exact move p hl

/-- The quotient on the plane and the gluing on the disc coincide
because the open-at-the-top-and-right square represents each class once. -/
theorem model {X : Type} [TopologicalSpace X] [T2Space X] (q : P → X)
    (hq : Continuous q) (hb : BijOn q tile univ) (b : Bool)
    (hvert : ∀ t : ℝ, q (0,t) = q (1,twist b t))
    (hhor : ∀ t : ℝ, q (t,1) = q (t,0)) : Nonempty (X ≃ₜ Surface (word b)) := by
  obtain ⟨r,hr⟩ := frame b
  have respect : ∀ p p', (poly (word b)).Rel p p' → q (r p) = q (r p') := by
    rintro _ _ ⟨i,j,t,e,rfl,rfl⟩
    let u : ℕ → X := fun a => if a = 0 then q (0,t.val) else q (t.val,0)
    have agree (i : Fin 4) : q (r (side b i t)) = u ((poly (word b)).letter i) := by
      fin_cases i
      · exact congrArg q (hr.left t)
      · exact (congrArg q (hr.top t)).trans (hhor t)
      · exact (congrArg q (hr.right t)).trans (hvert t).symm
      · exact congrArg q (hr.bottom t)
    exact (agree i).trans ((congrArg u e).trans (agree j).symm)
  let F : Surface (word b) → X := Quot.lift (fun p => q (r p)) respect
  have hf : Continuous F := continuous_quot_lift _ (hq.comp hr.cont)
  have bij : Function.Bijective F := by
    constructor
    · intro u v
      induction u using Quot.inductionOn with
      | h p =>
        induction v using Quot.inductionOn with
        | h w =>
          intro eq
          obtain ⟨z,hz,ez⟩ := reduce hr p
          obtain ⟨y,hy,ey⟩ := reduce hr w
          have e : q (r z) = q (r y) := (congrArg F ez).trans (eq.trans (congrArg F ey).symm)
          exact ez.symm.trans ((congrArg (proj b) (hr.inj (hb.injOn hz hy e))).trans ey)
    · intro x
      obtain ⟨u,hu,rfl⟩ := hb.surjOn (mem_univ x)
      obtain ⟨p,rfl⟩ := hr.onto u hu
      exact ⟨proj b p,rfl⟩
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F bij) hf).symm⟩

theorem plain : Nonempty ((T × T) ≃ₜ Surface (word false)) := by
  apply model torus Charts.coverT.continuous both.1.2.1
  · intro t
    exact Prod.ext ((modOne 0 1).mpr ⟨-1,by norm_num⟩) rfl
  · intro t
    exact Prod.ext rfl ((modOne 1 0).mpr ⟨1,by norm_num⟩)

theorem twisted : Nonempty (FalseField.M ≃ₜ Surface (word true)) := by
  apply model FalseField.q FalseField.chart.continuous both.2.2.1
  · intro t
    symm
    exact (FalseField.q_eq _ _).mpr ⟨1,1,by simp [FalseField.motion_apply,twist]; ring⟩
  · intro t
    exact (FalseField.q_eq _ _).mpr ⟨0,1,by simp [FalseField.motion_apply]⟩

end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust4.Glued
