import Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Germs
import Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Quintic

/-! A genuinely two-layer example. The zero above 4i belongs to only one
of the two determinations of the inner square root. -/

namespace Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Nested

open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Shared
open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Germs
open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Quintic
open Arche.Lessons.Next.N3Radicals.Star
open Arche.Lessons.MissingAlgebra.Parameters.NoFormula (comm cyc three_cycle)
open Complex
open Real (pi)

local notation "J" => unitInterval
noncomputable section

def F (t : ℂ) := 1 - t/4
def G (c z : ℂ) := 1 - z/c

abbrev Carry (c : ℂ) (γ : Path (0 : ℂ) 0) := Travel F (G c) (· ^ 2) γ

variable {ω c v w : ℂ} {e : ℝ} {α β : Path (0 : ℂ) 0}

lemma circleNorm (s : J) : ‖exp (2*pi*s.val*I)‖ = 1 := by rw [norm_exp]; simp

lemma seg_eq (e : ℝ) (s : J) :
    seg 5 ω e s = ((s.val * (4-e) : ℝ) : ℂ) * ω := by
  simp [seg]
  ring

lemma circ_eq (e : ℝ) (s : J) :
    circ 5 ω e s = 4*ω - ω * e * exp (2*pi*s.val*I) := by
  simp [circ]
  ring

lemma stem_lt (he : 0 < e) (h1 : e < 1) (s : J) : s.val*(4-e) < 4 :=
  (mul_le_of_le_one_left (by linarith : 0 ≤ 4-e) s.2.2).trans_lt (by linarith)

lemma wind (hn : ω ≠ 0) (he : 0 < e) (h1 : e < 1) :
    Inc ((fun t : ℂ => t-4*ω) ∘ loop 5 ω e) (2*pi*I) := by
  refine Inc.stem (by fun_prop) (fun s => ?_) ?_
  · rw [seg_eq, sub_ne_zero]
    intro h
    have := mul_right_cancel₀ hn h
    exact (stem_lt he h1 s).ne (by exact_mod_cast this)
  · convert Inc.turn (c := -ω * e) (mul_ne_zero (neg_ne_zero.2 hn)
      (by exact_mod_cast he.ne')) using 1
    funext s
    rw [Function.comp_apply, circ_eq]
    ring

lemma innerTurn (he : 0 < e) (h1 : e < 1) : Inc (F ∘ loop 5 1 e) (2*pi*I) := by
  have H := (wind (ω := 1) one_ne_zero he h1).mul
    (Inc.const (by norm_num : (-1/4 : ℂ) ≠ 0))
  rw [add_zero] at H
  convert H using 1
  funext s
  simp only [Function.comp_apply, F]
  ring

lemma innerRight (hn : ‖ω‖ = 1) (hr : ω.re ≤ 0) (he : 0 < e) (h1 : e < 1)
    (s : J) : 0 < (F (loop 5 ω e s)).re := by
  have pos {z : ℂ} (hz : z.re < 4) : 0 < (F z).re := by
    rw [F, show z / 4 = z * ((1/4 : ℝ) : ℂ) by push_cast; ring]
    simp
    linarith
  have hseg (r : J) : 0 < (F (seg 5 ω e r)).re := by
    apply pos
    rw [seg_eq, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg r.2.1 (by linarith)) hr) (by norm_num)
  have hcirc (r : J) : 0 < (F (circ 5 ω e r)).re := by
    apply pos
    let d := ω*e*exp (2*pi*r.val*I)
    have h : ‖d‖ = e := by simp [d, hn, circleNorm, abs_of_pos he]
    have h' := (neg_le_abs d.re).trans (abs_re_le_norm d)
    rw [h] at h'
    rw [circ_eq, sub_re, show (4*ω).re = 4*ω.re by simp]
    change 4*ω.re - d.re < 4
    linarith
  simp only [loop, Path.trans_apply]
  split_ifs
  exacts [hseg _, hcirc _, hseg _]

lemma outer_ne (hc : c^2 = 1-I) (cp : 0 < c.re)
    {t a : ℂ} (hb : t ∈ B 5) (ha : a^2 = F t) : G c a ≠ 0 := by
  intro h
  have he := (div_eq_one_iff_eq (pos_ne cp)).mp (sub_eq_zero.mp h).symm
  rw [he, hc, F] at ha
  have ht : t = ((5:ℕ) - 1 : ℂ)*I := by push_cast; linear_combination 4*ha
  exact (compl_B (by decide : 2 ≤ 5)).mpr ⟨I, (fourth I).2 (by simp), ht⟩ hb

lemma complete (hc : c^2 = 1-I) (cp : 0 < c.re) (hv : v^2 = G c 1)
    (hb : ∀ s, α s ∈ B 5) {a : ℂ} {u : Path (1 : ℂ) a}
    (hu : Lift (· ^ 2) (F ∘ α) u) :
    ∃ b, Carry c α 1 v a b ∧ b^2 = G c a := by
  obtain ⟨d, h⟩ := Inc.any (f := G c ∘ u) (by unfold G; fun_prop)
    (fun s => outer_ne hc cp (hb s) (hu s).1)
  obtain ⟨l, hl⟩ := h.rootPath (v := v) (by simpa using hv) rfl
  exact ⟨_, ⟨u, l, hu, hl⟩, by simpa using hl.endpoints.2⟩

lemma alphaMove (hc : c^2 = 1-I) (cp : 0 < c.re) (hv : v^2 = G c 1)
    (he : 0 < e) (h1 : e < 1) (hb : ∀ s, loop 5 1 e s ∈ B 5) :
    ∃ b, Carry c (loop 5 1 e) 1 v (-1) b ∧ b^2 = G c (-1) := by
  obtain ⟨u, hu⟩ := (innerTurn he h1).rootPath (v := 1) (w := -1) (by norm_num [F])
    (by rw [show 2*(pi:ℂ)*I/2 = pi*I by ring, exp_pi_mul_I, one_mul])
  exact complete hc cp hv hb hu

lemma rightInner (hn : ‖ω‖ = 1) (hr : ω.re ≤ 0) (he : 0 < e) (h1 : e < 1) :
    ∃ u : Path (1 : ℂ) 1, Lift (· ^ 2) (F ∘ loop 5 ω e) u ∧ ∀ s, 0 < (u s).re :=
  rightRoot (by unfold F; fun_prop) (innerRight hn hr he h1) (by simp) (by simp [F]) (by simp [F])

/-- The factor c+u never winds. On the first sheet the remaining factor is t−4i,
on the opposite sheet it is constant. -/
lemma betaMove (hc : c^2 = 1-I) (cp : 0 < c.re) (he : 0 < e) (h1 : e < 1) :
    (∀ v, v^2 = G c 1 → Carry c (loop 5 I e) 1 v 1 (-v)) ∧
    ∀ w, w^2 = G c (-1) → Carry c (loop 5 I e) (-1) w (-1) w := by
  obtain ⟨u, hu, hp⟩ := rightInner norm_I (by simp) he h1
  have hn := pos_ne cp
  have sum : Inc (fun s => c + u s) 0 :=
    Inc.closed (by fun_prop) (fun s => by rw [add_re]; exact add_pos cp (hp s)) (by simp)
  have hc' := Inc.const hn
  constructor
  · have H := (wind I_ne_zero he h1).div
      ((Inc.const (mul_ne_zero (show (4 : ℂ) ≠ 0 by norm_num) hn)).mul sum)
    have E : (fun s => ((fun t : ℂ => t-4*I) ∘ loop 5 I e) s / (4*c * (c+u s))) =
        G c ∘ u := by
      funext s
      have h : u s ^ 2 = 1 - loop 5 I e s / 4 := (hu s).1
      change (loop 5 I e s - 4*I)/(4*c*(c+u s)) = 1 - u s / c
      rw [div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num) hn) (sum.nz s))]
      calc
        _ = 4 * (c^2 - u s ^ 2) := by rw [hc, h]; ring
        _ = _ := by field_simp; ring
    rw [zero_add, sub_zero, E] at H
    intro v hv
    obtain ⟨l, hl⟩ := H.rootPath (v := v) (w := -v) (by simpa using hv)
      (by rw [show 2*(pi:ℂ)*I/2 = pi*I by ring, exp_pi_mul_I, mul_neg_one])
    exact ⟨u, l, hu, hl⟩
  · let p : Path (-1 : ℂ) (-1) := ⟨⟨fun s => -u s, by fun_prop⟩, by simp, by simp⟩
    have H := sum.div hc'
    have E : (fun s => (c + u s) / c) = G c ∘ p := by
      funext s
      change (c + u s)/c = 1 - -u s / c
      rw [add_div, div_self hn]; ring
    rw [sub_zero, E] at H
    intro w hw
    obtain ⟨l, hl⟩ := H.rootPath (v := w) (w := w) (by simpa using hw) (by simp)
    refine ⟨p, l, fun s => ?_, hl⟩
    change (-u s)^2 = _ ∧ _
    rw [neg_sq]
    exact hu s

lemma signs {p q : ℂ} (ha : Carry c α 1 v 1 p) (hb : Carry c β 1 v 1 q)
    (hp : p^2 = v^2) (hq : q^2 = v^2) :
    Carry c (comm α β) 1 v 1 v := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hp with rfl | rfl
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hq with rfl | rfl
    · exact ((ha.trans hb).trans ha.symm).trans hb.symm
    · exact ((ha.trans hb).trans ha.neg.symm).trans hb.symm
  · have ha' : Carry c α 1 (-v) 1 v := by simpa using ha.neg
    have hb' := hb.neg
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hq with rfl | rfl
    · exact ((ha.trans hb').trans ha.symm).trans hb.symm
    · rw [neg_neg] at hb'
      exact ((ha.trans hb').trans ha'.symm).trans hb.symm

def kappa (a b : ℝ) := comm (loop 5 1 a) (loop 5 I b)
def lambda (d f : ℝ) := comm (loop 5 (-1) d) (loop 5 (-I) f)

lemma outerK (hc : c^2 = 1-I) (cp : 0 < c.re) (hv : v^2 = G c 1)
    {a b : ℝ} (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1)
    (h : ∀ s, loop 5 1 a s ∈ B 5) : Carry c (kappa a b) 1 v 1 (-v) := by
  obtain ⟨w, hw, hw'⟩ := alphaMove hc cp hv ha ha' h
  obtain ⟨p, q⟩ := betaMove hc cp hb hb'
  have r : Carry c (loop 5 I b) 1 (-v) 1 v := by simpa using (p v hv).neg
  exact ((hw.trans (q w hw')).trans hw.symm).trans r.symm

lemma outerL (hc : c^2 = 1-I) (cp : 0 < c.re) (hv : v^2 = G c 1)
    {d f : ℝ} (hd : 0 < d) (hd' : d < 1) (hf : 0 < f) (hf' : f < 1)
    (h : ∀ s, loop 5 (-1) d s ∈ B 5) (k : ∀ s, loop 5 (-I) f s ∈ B 5) :
    Carry c (lambda d f) 1 v 1 v := by
  obtain ⟨_, h₁, _⟩ := rightInner (ω := -1) (by simp) (by simp) hd hd'
  obtain ⟨_, h₂, _⟩ := rightInner (ω := -I) (by simp) (by simp) hf hf'
  obtain ⟨_, h₃, h₄⟩ := complete hc cp hv h h₁
  obtain ⟨_, h₅, h₆⟩ := complete hc cp hv k h₂
  exact signs h₃ h₅ (h₄.trans hv.symm) (h₆.trans hv.symm)

lemma distinctRoots :
    [(0:ℂ), -(rad 5 : ℂ), (rad 5 : ℂ), I * rad 5, (-I) * rad 5].Nodup := by
  have h : [(0:ℂ), -1, 1, I, -I].Nodup := by norm_num [Complex.ext_iff]
  have hinj : Function.Injective (fun z : ℂ => z * rad 5) := fun _ _ => mul_right_cancel₀ rad_ne
  simpa only [List.map_cons, List.map_nil, zero_mul, neg_one_mul, one_mul] using h.map hinj

/-- Identify the three moving roots, not just the parity of the permutation. -/
lemma support {p : Path (0 : ℂ) 0}
    (h : Acts p (cyc 0 (-(rad 5 : ℂ)) (rad 5 : ℂ))) :
    {z | (fam 5 0).IsRoot z ∧ ¬ Moves 5 p z z}.ncard = 3 := by
  have hn := rad_ne
  have hm := neg_ne_zero.2 hn
  have he : (rad 5 : ℂ) ≠ -(rad 5 : ℂ) := fun e => hn (self_eq_neg.1 e)
  have he' : (-(rad 5 : ℂ)) ≠ (rad 5 : ℂ) := he.symm
  have hx : (fam 5 0).IsRoot (rad 5 : ℂ) :=
    (roots_zero (by decide : 2 ≤ 5)).mpr (.inr ⟨1, by norm_num, (one_mul _).symm⟩)
  have hy : (fam 5 0).IsRoot (-(rad 5 : ℂ)) :=
    (roots_zero (by decide : 2 ≤ 5)).mpr (.inr ⟨-1, by norm_num, (neg_one_mul _).symm⟩)
  have hz : (fam 5 0).IsRoot 0 := (roots_zero (by decide : 2 ≤ 5)).mpr (.inl rfl)
  have eq : {z | (fam 5 0).IsRoot z ∧ ¬ Moves 5 p z z} =
      {(0 : ℂ), -(rad 5 : ℂ), (rad 5 : ℂ)} := by
    ext z
    by_cases h0 : z = 0
    · subst z
      simp only [Set.mem_ofPred_eq, hz, h.dest hz, cyc, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne hm.symm hn.symm, Equiv.swap_apply_left]
      simp [hm.symm]
    by_cases h1 : z = -(rad 5 : ℂ)
    · subst z
      simp only [Set.mem_ofPred_eq, hy, h.dest hy, cyc, Equiv.Perm.mul_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hn he]
      simp [he']
    by_cases h2 : z = (rad 5 : ℂ)
    · subst z
      simp only [Set.mem_ofPred_eq, hx, h.dest hx, cyc, Equiv.Perm.mul_apply,
        Equiv.swap_apply_right]
      simp [hn]
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, h0, h1, h2,
      or_false, iff_false, not_and, not_not]
    intro hr
    rw [h.dest hr, cyc, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2,
      Equiv.swap_apply_of_ne_of_ne h0 h1]
  rw [eq, Set.ncard_insert_of_notMem (by simp [hm.symm, hn.symm]) (by simp),
    Set.ncard_insert_of_notMem (by simp [he']) (by simp), Set.ncard_singleton]

lemma sixteen {a b d f : ℝ}
    (A : Acts (loop 5 1 a) (Equiv.swap 0 (rad 5 : ℂ)))
    (B' : Acts (loop 5 I b) (Equiv.swap 0 (I * rad 5)))
    (C : Acts (loop 5 (-1) d) (Equiv.swap 0 (-(rad 5 : ℂ))))
    (D : Acts (loop 5 (-I) f) (Equiv.swap 0 ((-I) * rad 5))) :
    Acts (comm (kappa a b) (lambda d f)) (cyc 0 (-(rad 5 : ℂ)) (rad 5 : ℂ)) := by
  have nd := distinctRoots
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  have H := swap_comm (neg_ne_zero.2 rad_ne)
    (mul_ne_zero (neg_ne_zero.2 I_ne_zero) rad_ne) nd.2.1.2.2 C D
  have K := (fourPieces _ _ A B').comm H
  rw [chronological distinctRoots] at K
  exact K

/-- Both layers as germs. Each of the four radii may be chosen independently. -/
theorem layers (hc : c^2 = 1-I) (cp : 0 < c.re) {A D : ℂ → ℂ}
    (hp : Pair F (G c) (· ^ 2) 0 1 v A D) :
    ∃ r > 0, ∀ a b d f : ℝ, a ∈ Set.Ioo 0 r → b ∈ Set.Ioo 0 r →
      d ∈ Set.Ioo 0 r → f ∈ Set.Ioo 0 r →
      (Follows (kappa a b) A A ∧ Follows (kappa a b) D (fun z => -D z)) ∧
      (Follows (comm (kappa a b) (lambda d f)) A A ∧
        Follows (comm (kappa a b) (lambda d f)) D D) ∧
      {z | (fam 5 0).IsRoot z ∧ ¬ Moves 5 (comm (kappa a b) (lambda d f)) z z}.ncard = 3 := by
  obtain ⟨r, hr, h⟩ := exchanges
  refine ⟨min r 1, lt_min hr zero_lt_one, fun a b d f ha hb hd hf => ?_⟩
  have a1 := h a ha.1 (lt_min_iff.mp ha.2).1 1 (by simp)
  have a2 := h b hb.1 (lt_min_iff.mp hb.2).1 I ((fourth I).2 (by simp))
  have a3 := h d hd.1 (lt_min_iff.mp hd.2).1 (-1) (by norm_num)
  have a4 := h f hf.1 (lt_min_iff.mp hf.2).1 (-I) ((fourth _).2 (by simp))
  rw [one_mul] at a1
  rw [neg_one_mul] at a3
  have hv : v^2 = G c 1 := by
    rw [← hp.2.2.1, ← hp.1.2.1]; exact hp.2.2.2.self_of_nhds
  have K := outerK hc cp hv ha.1 (lt_min_iff.mp ha.2).2 hb.1 (lt_min_iff.mp hb.2).2 a1.1
  have L := outerL hc cp hv hd.1 (lt_min_iff.mp hd.2).2 hf.1 (lt_min_iff.mp hf.2).2 a3.1 a4.1
  have M := signs K L (neg_sq v) rfl
  have hn : Pair F (G c) (· ^ 2) 0 1 (-v) A (fun z => -D z) := by
    refine ⟨hp.1, hp.2.1.neg, congrArg Neg.neg hp.2.2.1, ?_⟩
    filter_upwards [hp.2.2.2] with z hz
    change (-D z)^2 = _
    rw [neg_sq]; exact hz
  have hF (z) : AnalyticAt ℂ F z := analyticAt_const.sub analyticAt_id.div_const
  have hG (z) : AnalyticAt ℂ (G c) z := analyticAt_const.sub analyticAt_id.div_const
  exact ⟨travelTo hF hG square K hp hn, travelTo hF hG square M hp hp,
    support (sixteen a1 a2 a3 a4)⟩

end
end Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Nested
