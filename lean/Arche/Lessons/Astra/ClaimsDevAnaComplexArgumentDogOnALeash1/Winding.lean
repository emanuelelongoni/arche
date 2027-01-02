import Arche.Lessons.Next.N4Turns.ZeroInside

open scoped unitInterval Real
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexArgumentDogOnALeash1.Winding
open Arche.Lessons.Loops Lifting Degree AlgebraWinding
open Arche.Lessons.Next.N4Turns.ZeroInside

/-- Join the two endpoints using the usual counterclockwise parametrization. -/
def wrap (f : C(I,ℂ)) (h : f 1 = f 0) : C(Circle,ℂ) :=
  (descend lap clap onto f f.continuous (ends f h)).choose

lemma wrap_lap (f : C(I,ℂ)) (h : f 1 = f 0) (s : I) : wrap f h (lap s) = f s :=
  (descend lap clap onto f f.continuous (ends f h)).choose_spec s

lemma leash (f d : C(Circle,ℂ)) (h : ∀ z, ‖d z - f z‖ < ‖f z‖) :
    ∃ (hf : ∀ z, f z ≠ 0) (hd : ∀ z, d z ≠ 0), W d hd = W f hf := by
  have less : ∀ z, ‖(d - f) z‖ < ‖f z‖ := h
  have eq : f + (d - f) = d := by abel
  have hd : ∀ z, d z ≠ 0 := eq ▸ off_sum less
  exact ⟨off_left less, hd, (W_congr hd (off_sum less) (fun z => by rw [eq])).trans
    (partA f (d - f) less)⟩

/-- Both loops avoid zero. Their winding numbers (degrees after normalization) agree. -/
theorem dog (w d : C(I,ℂ)) (hw : w 1 = w 0) (hd : d 1 = d 0)
    (h : ∀ t, ‖d t - w t‖ < ‖w t‖) :
    (∀ t, w t ≠ 0 ∧ d t ≠ 0) ∧
    ∃ (u : ∀ z, wrap w hw z ≠ 0) (v : ∀ z, wrap d hd z ≠ 0),
      W (wrap w hw) u = W (wrap d hd) v := by
  obtain ⟨u,v,equal⟩ := leash (wrap w hw) (wrap d hd) (fun z => by
    obtain ⟨s,rfl⟩ := onto z
    simp only [wrap_lap]
    exact h s)
  refine ⟨fun t => ?_,u,v,equal.symm⟩
  simpa only [wrap_lap] using And.intro (u (lap t)) (v (lap t))

lemma product (f g : C(Circle,ℂ)) (h : ∀ z, (f*g) z ≠ 0)
    (hf : ∀ z, f z ≠ 0) (hg : ∀ z, g z ≠ 0) :
    W (f*g) h = W f hf + W g hg := by
  have H := compute (unit (f*g) h)
    (a := fun s => angle (unit f hf) s + angle (unit g hg) s) (by fun_prop)
    (fun s => by
      rw [eadd,angle_spec,angle_spec]
      apply Subtype.ext
      change f (lap s) / (‖f (lap s)‖ : ℂ) * (g (lap s) / (‖g (lap s)‖ : ℂ)) =
        f (lap s) * g (lap s) / (‖f (lap s) * g (lap s)‖ : ℂ)
      rw [div_mul_div_comm,norm_mul,Complex.ofReal_mul])
  have : (degree (unit (f*g) h) : ℝ) = degree (unit f hf) + degree (unit g hg) := by
    linarith [delta (unit f hf),delta (unit g hg)]
  unfold W
  exact_mod_cast this

def lin (c : ℂ) (r : ℝ) (a : ℂ) : C(Circle,ℂ) :=
  ⟨fun z => c + (r:ℂ)*z - a, by fun_prop⟩

lemma single (c a : ℂ) (r : ℝ) (hr : 0 < r) (h : ∀ z, lin c r a z ≠ 0) :
    W (lin c r a) h = if ‖a-c‖ < r then 1 else 0 := by
  have len (z : Circle) : ‖(r:ℂ)*z‖ = r := by simp [abs_of_pos hr]
  split
  · rename_i small
    let f : C(Circle,ℂ) := ⟨fun z => (r:ℂ)*z, by fun_prop⟩
    obtain ⟨hf,_,eq⟩ := leash f (lin c r a) (fun z => by
      change ‖c + (r:ℂ)*z - a - (r:ℂ)*z‖ < ‖(r:ℂ)*z‖
      rw [show c + (r:ℂ)*z - a - (r:ℂ)*z = c - a by ring,len,norm_sub_rev]
      exact small)
    rw [eq]
    simpa using power_turns (r:ℂ) (by exact_mod_cast hr.ne') 1 f (by simp [f]) hf
  · rename_i big
    have large : r < ‖a-c‖ := by
      refine lt_of_le_of_ne (le_of_not_gt big) (fun he => ?_)
      have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      have o : ‖(a-c)/(r:ℂ)‖ = 1 := by
        rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,← he,div_self hr.ne']
      apply h ⟨_,mem_sphere_zero_iff_norm.mpr o⟩
      change c + (r:ℂ)*((a-c)/(r:ℂ)) - a = 0
      rw [mul_div_cancel₀ _ hr']
      ring
    let f : C(Circle,ℂ) := ContinuousMap.const _ (c-a)
    obtain ⟨hf,_,eq⟩ := leash f (lin c r a) (fun z => by
      change ‖c + (r:ℂ)*z - a - (c-a)‖ < ‖c-a‖
      rw [show c + (r:ℂ)*z - a - (c-a) = (r:ℂ)*z by ring,len,norm_sub_rev]
      exact large)
    rw [eq]
    simpa using power_turns (c-a) (hf 1) 0 f (by simp [f]) hf

lemma factors (c : ℂ) (r : ℝ) (hr : 0 < r) (s : Multiset ℂ)
    (h : ∀ z, (s.map (lin c r)).prod z ≠ 0) :
    W (s.map (lin c r)).prod h = ((s.filter (fun a => ‖a-c‖ < r)).card : ℤ) := by
  induction s using Multiset.induction_on with
  | empty =>
    simpa using power_turns 1 one_ne_zero 0 _ (by simp) h
  | @cons a s ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons] at h ⊢
    have ha : ∀ z, lin c r a z ≠ 0 := fun z => left_ne_zero_of_mul (h z)
    have hs : ∀ z, (s.map (lin c r)).prod z ≠ 0 := fun z => right_ne_zero_of_mul (h z)
    rw [product _ _ h ha hs, single c a r hr ha, ih hs]
    by_cases b : ‖a-c‖ < r <;> simp [b,add_comm]

def values (p : Polynomial ℂ) (c : ℂ) (r : ℝ) : C(Circle,ℂ) :=
  ⟨fun z => p.eval (c + (r:ℂ)*z), p.continuous.comp (by fun_prop)⟩

lemma values_ne (p : Polynomial ℂ) (c : ℂ) (r : ℝ) (hr : 0 < r)
    (h : ∀ z : ℂ, ‖z-c‖ = r → p.eval z ≠ 0) (z : Circle) :
    values p c r z ≠ 0 := h _ (by simp [abs_of_pos hr])

/-- The unit-circle variable follows the positive lap. The multiset of roots
retains one entry per order of vanishing. -/
theorem polynomial (p : Polynomial ℂ) (c : ℂ) (r : ℝ) (hr : 0 < r)
    (h : ∀ z : ℂ, ‖z-c‖ = r → p.eval z ≠ 0) :
    W (values p c r) (values_ne p c r hr h) =
      ((p.roots.filter (fun a => ‖a-c‖ < r)).card : ℤ) := by
  let f : C(Circle,ℂ) := ContinuousMap.const _ p.leadingCoeff
  let g := (p.roots.map (lin c r)).prod
  have ev (s : Multiset ℂ) (z : Circle) : (s.map (lin c r)).prod z =
      (s.map (fun a => c + (r:ℂ)*z - a)).prod := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp only [Multiset.map_cons,Multiset.prod_cons,
        mul_apply,ih]; rfl
  have eq (z : Circle) : values p c r z = (f*g) z := by
    change p.eval (c + (r:ℂ)*z) = p.leadingCoeff * (p.roots.map (lin c r)).prod z
    rw [ev,(IsAlgClosed.splits p).eval_eq_prod_roots]
  have hn (z : Circle) : (f*g) z ≠ 0 := by rw [← eq]; exact values_ne p c r hr h z
  have hf : ∀ z, f z ≠ 0 := fun z => left_ne_zero_of_mul (hn z)
  have hg : ∀ z, g z ≠ 0 := fun z => right_ne_zero_of_mul (hn z)
  have hc : W f hf = 0 := by
    simpa using power_turns p.leadingCoeff (hf 1) 0 f (by simp [f]) hf
  rw [W_congr _ hn eq, product f g hn hf hg, hc, zero_add]
  exact factors c r hr p.roots hg

end Arche.Lessons.Astra.ClaimsDevAnaComplexArgumentDogOnALeash1.Winding
