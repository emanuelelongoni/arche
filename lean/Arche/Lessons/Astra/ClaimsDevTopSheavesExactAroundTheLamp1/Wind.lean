import Arche.Lessons.Astra.ClaimsDevTopSheavesExactAroundTheLamp1.Lifting
import Arche.Lessons.Astra.ClaimsDevTopSheavesExactAroundTheLamp1.Examples
import Arche.Developments.AroundTheLamp.Claim1

namespace Arche.Lessons.Astra.ClaimsDevTopSheavesExactAroundTheLamp1.Wind
open Arche.Developments.AroundTheLamp.Claim1
open Arche.Developments.AroundTheLamp.Claim4 (Directions dir coe_eq_coe_iff)
open Examples
noncomputable section

def xy (p : ℝ × ℝ) : Plane :=
  ⟨polar (Real.exp p.1) p.2, polar_ne_zero (Real.exp_pos _) _⟩

lemma cont : Continuous xy := by
  unfold xy polar
  fun_prop

lemma step (r t : ℝ) : xy (r,t+360) = xy (r,t) :=
  Subtype.ext ((polar_eq_polar_iff (Real.exp_pos r)).mpr ⟨1, by norm_num⟩)

lemma offset {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (eq : ∀ x, (f x : Directions) = g x) :
    ∃ n : ℤ, ∀ x, f x - g x = 360 * n := by
  classical
  by_cases ne : Nonempty X
  · choose m hm using fun x => coe_eq_coe_iff.mp (eq x)
    have cm : IsLocallyConstant m := by
      refine (IsLocallyConstant.iff_continuous _).2
        (Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 ?_)
      refine ((hf.sub hg).div_const 360).congr fun x => ?_
      change (f x - g x) / 360 = (m x : ℝ)
      rw [hm x]; ring
    exact ⟨m ne.some, fun x => by rw [hm x, cm.apply_eq_of_preconnectedSpace x ne.some]⟩
  · exact ⟨0, fun x => (ne ⟨x⟩).elim⟩

def Lifts (h : Plane → Directions) (g : ∀ i, S i → ℝ) : Prop :=
  ∀ i, Continuous (g i) ∧ ∀ z, (g i z : Directions) = h z.1

def Result (h : Plane → Directions) (q : ℤ) : Prop :=
  (∃ g, Lifts h g) ∧ ∀ g, Lifts h g → ∃ a b c : ℤ,
    Turns (g 0) (g 1) a ∧ Turns (g 1) (g 2) b ∧ Turns (g 0) (g 2) c ∧ a + b - c = q

def coord (i : Fin 3) (e : S i → ℝ) (z : S i) : ℝ × ℝ :=
  (Real.log ‖z.1.1‖, e z)

theorem sectors (h : Plane → Directions) (F : ℝ × ℝ → ℝ) (hc : Continuous F)
    (hf : ∀ p, (F p : Directions) = h (xy p)) (w : ℤ)
    (hw : ∀ r t, F (r,t+360) - F (r,t) = 360 * w) : Result h (-w) := by
  choose e he heJ using exists_angles
  obtain ⟨d01,d12,d02⟩ := turns_of_mem he heJ
  let g : ∀ i, S i → ℝ := fun i z => F (coord i (e i) z)
  have hg : Lifts h g := by
    intro i
    refine ⟨hc.comp (Continuous.prodMk ?_ (he i).1), fun z => ?_⟩
    · exact (continuous_subtypeVal.comp continuous_subtypeVal).norm.log
        (fun z => norm_ne_zero_iff.mpr z.1.2)
    · refine (hf _).trans (congrArg h (Subtype.ext ?_))
      change polar (Real.exp (Real.log ‖z.1.1‖)) (e i z) = z.1.1
      rw [Real.exp_log (norm_pos_iff.mpr z.1.2)]
      exact ((he i).2 z).symm
  refine ⟨⟨g,hg⟩, fun u hu => ?_⟩
  have ex (i) : ∃ n : ℤ, ∀ z, u i z - g i z = 360 * n := by
    let : PreconnectedSpace (S i) := isPreconnected_iff_preconnectedSpace.mp (S_preconnected i)
    exact offset (hu i).1 (hg i).1 (fun z => ((hu i).2 z).trans ((hg i).2 z).symm)
  choose n hn using ex
  refine ⟨n 1 - n 0, n 2 - n 1, w + n 2 - n 0, ?_, ?_, ?_, by ring⟩
  · intro z a b
    have h0 := hn 0 ⟨z,a⟩
    have h1 := hn 1 ⟨z,b⟩
    have eq : e 1 ⟨z,b⟩ = e 0 ⟨z,a⟩ := by simpa [sub_eq_zero] using d01 z a b
    dsimp [g, coord] at h0 h1
    rw [eq] at h1
    push_cast; linarith
  · intro z a b
    have h1 := hn 1 ⟨z,a⟩
    have h2 := hn 2 ⟨z,b⟩
    have eq : e 2 ⟨z,b⟩ = e 1 ⟨z,a⟩ := by simpa [sub_eq_zero] using d12 z a b
    dsimp [g, coord] at h1 h2
    rw [eq] at h2
    push_cast; linarith
  · intro z a b
    have h0 := hn 0 ⟨z,a⟩
    have h2 := hn 2 ⟨z,b⟩
    have eq : e 2 ⟨z,b⟩ = e 0 ⟨z,a⟩ + 360 := by
      have := d02 z a b
      norm_num at this
      linarith
    dsimp [g, coord] at h0 h2
    rw [eq] at h2
    push_cast; linarith [hw (Real.log ‖z.1‖) (e 0 ⟨z,a⟩)]


open scoped unitInterval

/-- A walk specified by log radius and a continuous choice of angle.
It ends at its initial radius, one positive turn later. -/
def Winding (h : Plane → Directions) (w : ℤ) : Prop :=
  ∀ p : I → ℝ × ℝ, Continuous p → (p 1).1 = (p 0).1 → (p 1).2 = (p 0).2 + 360 →
    (∃ g : I → ℝ, Continuous g ∧ ∀ t, (g t : Directions) = h (xy (p t))) ∧
    ∀ g : I → ℝ, Continuous g → (∀ t, (g t : Directions) = h (xy (p t))) →
      g 1 - g 0 = 360 * w

theorem general (h : Plane → Directions) (hh : Continuous h) :
    ∃ w : ℤ, Winding h w ∧ Result h (-w) := by
  obtain ⟨F,hc,hf⟩ := Lifting.lift (h ∘ xy) (hh.comp cont)
  have eq (p : ℝ × ℝ) : (F (p.1,p.2+360) : Directions) = F p := by
    rw [hf, hf, Function.comp_apply, Function.comp_apply, step]
  obtain ⟨w,hw⟩ := offset (hc.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)))
    hc eq
  refine ⟨w, ?_, sectors h F hc hf w (fun r t => hw (r,t))⟩
  intro p hp hr ht
  have hh' (t) : ((F ∘ p) t : Directions) = h (xy (p t)) := hf _
  refine ⟨⟨F ∘ p, hc.comp hp, hh'⟩, fun g hg hg' => ?_⟩
  obtain ⟨n, hn⟩ := offset hg (hc.comp hp) (fun t => (hg' t).trans (hh' t).symm)
  have h1 : F (p 1) - F (p 0) = 360 * w := by
    rw [show p 1 = ((p 0).1, (p 0).2 + 360) from Prod.ext hr ht]
    exact hw (p 0)
  simp only [Function.comp_apply] at hn
  linarith [hn 0, hn 1]

lemma winding_unique {h : Plane → Directions} {v w : ℤ}
    (hv : Winding h v) (hw : Winding h w) : v = w := by
  let p : I → ℝ × ℝ := fun t => (0,360 * t.1)
  have hp : Continuous p := by unfold p; fun_prop
  have he : (p 1).2 = (p 0).2 + 360 := by norm_num [p]
  obtain ⟨g,hg,eq⟩ := (hv p hp rfl he).1
  have a := (hv p hp rfl he).2 g hg eq
  have b := (hw p hp rfl he).2 g hg eq
  have : (v : ℝ) = w := by linarith
  exact_mod_cast this

lemma by_circle (h : Plane → Directions) (hh : Continuous h)
    (f : ℝ → ℝ) (hf : Continuous f) (he : ∀ t, h (pt t) = (f t : Directions))
    (q : ℤ) (hq : f 360 - f 0 = -(360 * q)) : Result h q := by
  obtain ⟨w,hw,res⟩ := general h hh
  let p : I → ℝ × ℝ := fun t => (0,360 * t.1)
  have hp : Continuous p := by unfold p; fun_prop
  have t := (hw p hp rfl (by norm_num [p])).2 (fun t => f (p t).2)
    (hf.comp hp.snd) (fun t => by
      change (f (360 * t.1) : Directions) = h ⟨polar (Real.exp 0) (360 * t.1), _⟩
      simpa [pt] using (he (360*t.1)).symm)
  norm_num [p] at t
  have eq : (q : ℝ) = -(w : ℝ) := by linarith
  have eq' : q = -w := by exact_mod_cast eq
  rwa [eq']

theorem certificate :
    (∀ h : Plane → Directions, Continuous h → (∃ w : ℤ, Winding h w) ∧
      ∀ w, Winding h w → Result h (-w)) ∧
    Result (fun z => dir (z.1 ^ 2)) (-2) ∧
    Result (fun z => -dir z.1) 1 ∧
    (Continuous wave ∧ Result (fun z => (wave z : Directions)) 0) := by
  obtain ⟨hs,hn,hw,es,en⟩ := examples
  refine ⟨?_, by_circle _ hs (fun t => 2*t) (by fun_prop) es _ (by norm_num),
    by_circle _ hn (fun t => -t) (by fun_prop) en _ (by norm_num), hw, ?_⟩
  · intro h hh
    obtain ⟨w,hw,res⟩ := general h hh
    exact ⟨⟨w,hw⟩, fun v hv => winding_unique hw hv ▸ res⟩
  refine by_circle _ ((AddCircle.continuous_mk' 360).comp hw) (wave ∘ pt)
    (hw.comp (by unfold pt polar; fun_prop)) (fun t => rfl) 0 ?_
  have eq : pt 360 = pt 0 := Subtype.ext ((polar_eq_polar_iff one_pos).mpr ⟨1, by norm_num⟩)
  simp [eq]

end

end Arche.Lessons.Astra.ClaimsDevTopSheavesExactAroundTheLamp1.Wind
