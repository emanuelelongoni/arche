import Mathlib

namespace Arche.Lessons.Astra.ZooPlan1.Plane

open Complex
open scoped ComplexConjugate

noncomputable section

variable {f : ℂ → ℂ}

/-- In a frame based at p with unit direction d, reflection fixes the real
coordinate and negates the imaginary coordinate. -/
def mirror (p d z : ℂ) := p + d^2 * conj (z-p)

lemma unit_mul {d : ℂ} (hd : ‖d‖ = 1) : d * conj d = 1 := by
  rw [Complex.mul_conj',hd]; norm_num

lemma axis {d : ℂ} (hd : ‖d‖ = 1) : d^2 * conj d = d := by
  rw [sq,mul_assoc,unit_mul hd,mul_one]

lemma in_frame (p d : ℂ) (hd : ‖d‖ = 1) (w : ℂ) :
    mirror p d (p + d*w) = p + d*conj w := by
  rw [mirror,add_sub_cancel_left,map_mul,← mul_assoc,axis hd]

lemma half_angle (a : ℂ) (ha : ‖a‖ = 1) : ∃ d : ℂ, ‖d‖ = 1 ∧ d^2 = a := by
  obtain ⟨d,rfl⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 2)
  rw [norm_pow] at ha
  exact ⟨d,by nlinarith [norm_nonneg d],rfl⟩

/-- Distances from 0, 1, i force the orientation dichotomy in a normalised frame. -/
lemma frame {g : ℂ → ℂ} (hz : g 0 = 0) (ho : g 1 = 1)
    (hd : ∀ z w, ‖g z - g w‖ = ‖z-w‖) : (∀ z, g z = z) ∨ ∀ z, g z = conj z := by
  have sqd (z w : ℂ) := congrArg (· ^ 2) (hd z w)
  simp only [Complex.sq_norm,Complex.normSq_apply,sub_re,sub_im] at sqd
  have re (z : ℂ) : (g z).re = z.re := by
    have h := sqd z 1
    have k := sqd z 0
    simp [hz,ho] at h k
    linarith
  have im : (g I).im = 1 ∨ (g I).im = -1 := by
    have h := sqd I 0
    simp [hz,re] at h
    exact (mul_self_eq_mul_self_iff.mp (by simpa using h : (g I).im * (g I).im = 1 * 1))
  rcases im with hi|hi
  · left
    intro z
    apply Complex.ext (re z)
    have h := sqd z I
    have k := sqd z 0
    simp [hz,re,hi] at h k
    linarith
  · right
    intro z
    refine Complex.ext (by rw [conj_re,re]) ?_
    rw [conj_im]
    have h := sqd z I
    have k := sqd z 0
    simp [hz,re,hi] at h k
    linarith

lemma affine (hf : Isometry f) : ∃ a b : ℂ, ‖a‖ = 1 ∧
    ((∀ z, f z = a*z+b) ∨ ∀ z, f z = a*conj z+b) := by
  let a := f 1 - f 0
  have ha : ‖a‖ = 1 := by rw [← dist_eq_norm,hf.dist_eq,dist_eq_norm]; simp
  let g (z : ℂ) := conj a * (f z - f 0)
  have ho : g 1 = 1 := (mul_comm _ _).trans (unit_mul ha)
  have hd (z w : ℂ) : ‖g z - g w‖ = ‖z-w‖ := by
    rw [show g z - g w = conj a * (f z - f w) by unfold g; ring,
      norm_mul,norm_conj,ha,one_mul,← dist_eq_norm,hf.dist_eq,dist_eq_norm]
  have form (z : ℂ) : f z = a*g z+f 0 := by
    rw [show a * g z = f z - f 0 by rw [show g z = _ from rfl,← mul_assoc,unit_mul ha,one_mul],
      sub_add_cancel]
  refine ⟨a,f 0,ha,?_⟩
  rcases frame (by simp [g] : g 0 = 0) ho hd with h|h
  · exact .inl (fun z => by rw [form z,h])
  · exact .inr (fun z => by rw [form z,h])

inductive Kind where
  | translation | rotation | reflection | glide

open Kind

def Realizes : Kind → (ℂ → ℂ) → Prop
  | .translation, g => ∃ v : ℂ, v ≠ 0 ∧ ∀ z, g z = z + v
  | .rotation, g => ∃ p a : ℂ, ‖a‖ = 1 ∧ a ≠ 1 ∧ ∀ z, g z = p + a * (z-p)
  | .reflection, g => ∃ p d : ℂ, ‖d‖ = 1 ∧ ∀ z, g z = mirror p d z
  | .glide, g => ∃ (p d : ℂ) (c : ℝ), ‖d‖ = 1 ∧ c ≠ 0 ∧ ∀ z, g z = mirror p d z + d*c

lemma classify (hf : Isometry f) (hid : f ≠ id) : ∃ k, Realizes k f := by
  obtain ⟨a,b,ha,h|h⟩ := affine hf
  · by_cases he : a = 1
    · subst a
      refine ⟨.translation,b,?_,fun z => by simpa using h z⟩
      intro hb
      exact hid (funext fun z => by simpa [hb] using h z)
    · refine ⟨.rotation,b/(1-a),a,ha,he,fun z => ?_⟩
      have nz : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
      rw [h]; field_simp; ring
  · obtain ⟨d,hd,rfl⟩ := half_angle a ha
    let p := b/2
    let v := p + d^2 * conj p
    have form (z : ℂ) : f z = mirror p d z + v := by
      rw [h,mirror,map_sub]; unfold v p; ring
    have fix : conj (conj d * v) = conj d * v := by
      have eq : conj d * d^2 = d := by rw [mul_comm,axis hd]
      have eq' : d * conj d ^ 2 = conj d := by
        rw [sq,← mul_assoc,unit_mul hd,one_mul]
      unfold v
      rw [map_mul,starRingEnd_self_apply,map_add,map_mul,map_pow,starRingEnd_self_apply,
        mul_add,mul_add,← mul_assoc d,eq',← mul_assoc (conj d),eq,add_comm]
    obtain ⟨c,hc⟩ := conj_eq_iff_real.mp fix
    have vc : v = d*c := by rw [← hc,← mul_assoc,unit_mul hd,one_mul]
    by_cases hz : c = 0
    · exact ⟨.reflection,p,d,hd,fun z => by simpa [vc,hz] using form z⟩
    · exact ⟨.glide,p,d,c,hd,hz,fun z => by rw [form,vc]⟩

def Direct (g : ℂ → ℂ) := g I - g 0 = (g 1 - g 0) * I
def HasFix (g : ℂ → ℂ) := ∃ z, g z = z

open scoped Classical in
def detect (g : ℂ → ℂ) : Kind :=
  if Direct g then (if HasFix g then .rotation else .translation)
  else (if HasFix g then .reflection else .glide)

lemma reversed {p d v : ℂ} (hd : ‖d‖ = 1) (h : ∀ z, f z = mirror p d z + v) :
    ¬ Direct f := by
  intro eq
  have ne : d ≠ 0 := norm_ne_zero_iff.mp (by rw [hd]; exact one_ne_zero)
  have non : 2 * d^2 * I ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ne)) I_ne_zero
  apply non
  unfold Direct at eq
  simp only [h,mirror,map_sub,conj_I,map_one,map_zero] at eq
  linear_combination -eq

lemma recover {k : Kind} (h : Realizes k f) : detect f = k := by
  cases k with
  | translation =>
    obtain ⟨v,hv,h⟩ := h
    have dir : Direct f := by unfold Direct; simp [h]
    have no : ¬ HasFix f := by rintro ⟨z,hz⟩; rw [h] at hz; exact hv (by simpa using hz)
    simp [detect,dir,no]
  | rotation =>
    obtain ⟨p,a,_,_,h⟩ := h
    have dir : Direct f := by unfold Direct; simp only [h]; ring
    have yes : HasFix f := ⟨p,by simp [h]⟩
    simp [detect,dir,yes]
  | reflection =>
    obtain ⟨p,d,hd,h⟩ := h
    have rev := reversed (f := f) (p := p) (v := 0) hd (fun z => by rw [h,add_zero])
    have yes : HasFix f := ⟨p,by simp [h,mirror]⟩
    simp [detect,rev,yes]
  | glide =>
    obtain ⟨p,d,c,hd,hc,h⟩ := h
    have no : ¬ HasFix f := by
      rintro ⟨z,hz⟩
      let w := conj d * (z-p)
      have zw : p + d*w = z := by unfold w; rw [← mul_assoc,unit_mul hd,one_mul,add_sub_cancel]
      rw [← zw,h,in_frame p d hd,add_assoc,← mul_add,add_right_inj] at hz
      have ne : d ≠ 0 := norm_ne_zero_iff.mp (by rw [hd]; exact one_ne_zero)
      have eq := congrArg Complex.re (mul_left_cancel₀ ne hz)
      simp at eq
      exact hc eq
    simp [detect,reversed hd h,no]

def AtMostThree (g : ℂ → ℂ) : Prop :=
  Realizes .reflection g ∨
  (∃ h k, Realizes .reflection h ∧ Realizes .reflection k ∧ g = h ∘ k) ∨
  (∃ h k l, Realizes .reflection h ∧ Realizes .reflection k ∧
    Realizes .reflection l ∧ g = h ∘ k ∘ l)

lemma reflection (p d : ℂ) (hd : ‖d‖ = 1) : Realizes .reflection (mirror p d) :=
  ⟨p,d,hd,fun _ => rfl⟩

/-- Parallel mirror lines with common direction d, separated by the
normal displacement v/2. -/
lemma parallel {v : ℂ} (hv : v ≠ 0) : ∃ d : ℂ, ‖d‖ = 1 ∧ d^2 * conj v = -v ∧
    ∀ z, mirror (v/2) d (mirror 0 d z) = z + v := by
  have ha : ‖-v / conj v‖ = 1 := by
    rw [norm_div,norm_neg,norm_conj,div_self (norm_ne_zero_iff.mpr hv)]
  obtain ⟨d,hd,hs⟩ := half_angle _ ha
  have eq : d^2 * conj v = -v := by rw [hs,div_mul_cancel₀ _ (by simpa using hv)]
  have uu : d^2 * conj d ^ 2 = 1 := by rw [← mul_pow,unit_mul hd,one_pow]
  refine ⟨d,hd,eq,fun z => ?_⟩
  simp only [mirror,sub_zero,zero_add,map_sub,map_mul,map_pow,starRingEnd_self_apply,
    map_div₀,map_ofNat]
  rw [mul_sub,← mul_assoc,uu,← mul_div_assoc,eq]
  ring

lemma factor {k : Kind} (h : Realizes k f) : AtMostThree f := by
  cases k with
  | translation =>
    obtain ⟨v,hv,h⟩ := h
    obtain ⟨d,hd,_,eq⟩ := parallel hv
    exact .inr (.inl ⟨_,_,reflection (v/2) d hd,reflection 0 d hd,
      funext fun z => (h z).trans (eq z).symm⟩)
  | rotation =>
    obtain ⟨p,a,ha,_,h⟩ := h
    obtain ⟨d,hd,hd2⟩ := half_angle a ha
    refine .inr (.inl ⟨_,_,reflection p d hd,reflection p 1 (by simp),funext fun z => ?_⟩)
    simp [Function.comp,h,mirror,hd2]
  | reflection => exact .inl h
  | glide =>
    obtain ⟨p,d,c,hd,hc,h⟩ := h
    have ne : d ≠ 0 := norm_ne_zero_iff.mp (by rw [hd]; exact one_ne_zero)
    obtain ⟨u,hu,_,eq⟩ := parallel (mul_ne_zero ne (Complex.ofReal_ne_zero.mpr hc))
    exact .inr (.inr ⟨_,_,_,reflection (d*c/2) u hu,reflection 0 u hu,reflection p d hd,
      funext fun z => (h z).trans (eq _).symm⟩)

/-- The four exhaustive, mutually exclusive kinds of nonidentity plane
isometries, with a factorisation by one, two or three line reflections. -/
theorem certificate (hf : Isometry f) (hid : f ≠ id) :
    (∃! k, Realizes k f) ∧ AtMostThree f := by
  obtain ⟨k,h⟩ := classify hf hid
  exact ⟨⟨k,h,fun _ h' => (recover h').symm.trans (recover h)⟩,factor h⟩


end
end Arche.Lessons.Astra.ZooPlan1.Plane
