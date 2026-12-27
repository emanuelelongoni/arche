import Mathlib
import Arche.Lessons.Astra.ClaimsDevAnaEndsBasisTurnedRound2.Sums

namespace Arche.Lessons.Astra.ClaimsDevAnaEndsBasisTurnedRound2.Spectrum
open Set
noncomputable section
set_option maxHeartbeats 800000

def Tone (p L : ℝ) (free : Bool) (z : ℂ) :=
  ∃ u v : ℝ → ℂ, u 0 = 0 ∧ (if free then v L else u L) = 0 ∧
    (∃ x ∈ Icc 0 L, u x ≠ 0) ∧
    ∀ x ∈ Icc 0 L, HasDerivWithinAt u (v x) (Icc 0 L) x ∧
      HasDerivWithinAt v (-(z/p)*u x) (Icc 0 L) x

lemma constant {L : ℝ} (hl : 0 < L) (f : ℝ → ℂ)
    (h : ∀ x ∈ Icc 0 L, HasDerivWithinAt f 0 (Icc 0 L) x) (y : ℝ) (hy : y ∈ Icc 0 L) :
    f y = f 0 := by
  have e := (convex_Icc (0:ℝ) L).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0:ℂ)) (C := 0) h (by simp) (left_mem_Icc.mpr hl.le) hy
  simpa [sub_eq_zero] using e

lemma coeD (x : ℝ) : HasDerivAt (fun s : ℝ => (s:ℂ)) 1 x := by
  simpa using (hasDerivAt_id' x).ofReal_comp

lemma characterize (p L : ℝ) (hp : 0 < p) (hl : 0 < L) (free : Bool) (z : ℂ) :
    Tone p L free z ↔ ∃ k : ℂ, k ≠ 0 ∧ z = p*k^2 ∧
      (if free then Complex.cos (k*L) else Complex.sin (k*L)) = 0 := by
  have h0 : (0:ℝ) ∈ Icc 0 L := left_mem_Icc.mpr hl.le
  have hL : L ∈ Icc 0 L := right_mem_Icc.mpr hl.le
  have pn : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have ln : (L:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  constructor
  · rintro ⟨u,v,hu,hb,⟨a,ha,ua⟩,d⟩
    obtain ⟨k,hk⟩ := IsAlgClosed.exists_pow_nat_eq (z/p) (by decide : 0 < 2)
    have kn : k ≠ 0 := by
      intro eq
      have zz : z/(p:ℂ) = 0 := by rw [← hk,eq]; norm_num
      have ev := constant hl v (fun x hx => by simpa [zz] using (d x hx).2)
      have eu (y) (hy : y ∈ Icc 0 L) : u y = y * v 0 := by
        have e := constant hl (fun s => u s - s * v 0) (by
          intro x hx
          convert! (d x hx).1.sub (((coeD x).mul_const (v 0)).hasDerivWithinAt) using 1
          simp [ev x hx]) y hy
        simpa [hu,sub_eq_zero] using e
      have v0 : v 0 = 0 := by
        cases free <;> simp [ev L hL,eu L hL,ln] at hb <;> exact hb
      exact ua (by rw [eu a ha,v0,mul_zero])
    refine ⟨k,kn,by rw [hk,mul_div_cancel₀ _ pn],?_⟩
    have arg (x y : ℝ) : HasDerivWithinAt (fun s : ℝ => k*(y-s)) (-k) (Icc 0 L) x := by
      simpa using! (((coeD x).const_sub (y:ℂ)).const_mul k).hasDerivWithinAt (s := Icc 0 L)
    have U (y : ℝ) (hy : y ∈ Icc 0 L) : k*u y = v 0 * Complex.sin (k*y) := by
      have e := constant hl (fun s => k*u s*Complex.cos (k*(y-s)) + v s*Complex.sin (k*(y-s))) (by
        intro x hx
        obtain ⟨du,dv⟩ := d x hx
        rw [← hk] at dv
        convert! (((du.const_mul k).mul ((Complex.hasDerivAt_cos _).comp_hasDerivWithinAt x (arg x y))).add (dv.mul ((Complex.hasDerivAt_sin _).comp_hasDerivWithinAt x (arg x y)))) using 1
        ring) y hy
      simpa [hu] using e
    have V : v L = v 0 * Complex.cos (k*L) := by
      have e := constant hl (fun s => v s*Complex.cos (k*(L-s)) - k*u s*Complex.sin (k*(L-s))) (by
        intro x hx
        obtain ⟨du,dv⟩ := d x hx
        rw [← hk] at dv
        convert! ((dv.mul ((Complex.hasDerivAt_cos _).comp_hasDerivWithinAt x (arg x L))).sub ((du.const_mul k).mul ((Complex.hasDerivAt_sin _).comp_hasDerivWithinAt x (arg x L)))) using 1
        ring) L hL
      simpa [hu] using e
    have vn : v 0 ≠ 0 := fun h => mul_ne_zero kn ua (by rw [U a ha,h,zero_mul])
    apply (mul_eq_zero.mp (show v 0 * _ = 0 from ?_)).resolve_left vn
    cases free
    · simpa [← U L hL, show u L = 0 from hb]
    · simpa [← V, show v L = 0 from hb]
  · rintro ⟨k,kn,rfl,hb⟩
    let u := fun x : ℝ => Complex.sin (k*x)
    let v := fun x : ℝ => k*Complex.cos (k*x)
    have D (x : ℝ) : HasDerivWithinAt u (v x) (Icc 0 L) x := by
      simpa [u,v,mul_comm] using! (((hasDerivAt_id' (x:ℂ)).const_mul k).csin.comp_ofReal (z := x)).hasDerivWithinAt (s := Icc 0 L)
    refine ⟨u,v,by simp [u],?_,?_,fun x _ => ⟨D x,?_⟩⟩
    · cases free <;> simp [u,v] at hb ⊢ <;> simp [hb]
    · by_contra! h
      have d0 := (hasDerivWithinAt_const (s := Icc 0 L) (0:ℝ) (0:ℂ)).congr h (h 0 h0)
      have e := (uniqueDiffOn_Icc hl 0 h0).eq_deriv _ (D 0) d0
      exact kn (by simpa [v] using e)
    · unfold v u
      convert! (((((hasDerivAt_id' (x:ℂ)).const_mul k).ccos.comp_ofReal (z := x))).const_mul k).hasDerivWithinAt using 1
      field_simp
      <;> ring

