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
        simp only [Function.comp_apply]
        ring) y hy
      simpa [hu] using e
    have V : v L = v 0 * Complex.cos (k*L) := by
      have e := constant hl (fun s => v s*Complex.cos (k*(L-s)) - k*u s*Complex.sin (k*(L-s))) (by
        intro x hx
        obtain ⟨du,dv⟩ := d x hx
        rw [← hk] at dv
        convert! ((dv.mul ((Complex.hasDerivAt_cos _).comp_hasDerivWithinAt x (arg x L))).sub ((du.const_mul k).mul ((Complex.hasDerivAt_sin _).comp_hasDerivWithinAt x (arg x L)))) using 1
        simp only [Function.comp_apply]
        ring) L hL
      simpa [hu] using e
    have vn : v 0 ≠ 0 := fun h => mul_ne_zero kn ua (by rw [U a ha,h,zero_mul])
    apply (mul_eq_zero.mp (show v 0 * _ = 0 from ?_)).resolve_left vn
    cases free
    · simp [← U L hL, show u L = 0 from hb]
    · simp [← V, show v L = 0 from hb]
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

def angle (free : Bool) (n : ℕ) : ℝ :=
  ((n:ℝ) + if free then 1/2 else 1) * Real.pi

lemma angles {w : ℂ} (hw : w ≠ 0) (free : Bool)
    (h : (if free then Complex.cos w else Complex.sin w) = 0) :
    ∃ n, w^2 = (angle free n : ℂ)^2 := by
  cases free
  · obtain ⟨j,rfl⟩ := Complex.sin_eq_zero_iff.mp h
    cases j with
    | ofNat j =>
      cases j with
      | zero => simp at hw
      | succ n => exact ⟨n,by simp [angle]⟩
    | negSucc n => exact ⟨n,by simp [angle,Int.cast_negSucc]; ring⟩
  · obtain ⟨j,rfl⟩ := Complex.cos_eq_zero_iff.mp h
    cases j with
    | ofNat n => exact ⟨n,by simp [angle]; ring⟩
    | negSucc n => exact ⟨n,by simp [angle,Int.cast_negSucc]; ring⟩

lemma allTones (p L : ℝ) (hp : 0 < p) (hl : 0 < L) (free : Bool) (z : ℂ) :
    Tone p L free z ↔ ∃ n : ℕ, z = ((p*(angle free n/L)^2:ℝ) : ℂ) := by
  rw [characterize p L hp hl free z]
  have ln : (L:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  constructor
  · rintro ⟨k,hk,rfl,h⟩
    obtain ⟨n,hn⟩ := angles (mul_ne_zero hk ln) free h
    refine ⟨n,?_⟩
    push_cast
    rw [div_pow,← hn,mul_pow,mul_div_cancel_right₀ _ (pow_ne_zero _ ln)]
  · rintro ⟨n,rfl⟩
    have an : 0 < angle free n := by unfold angle; split <;> positivity
    refine ⟨(angle free n : ℂ)/L,div_ne_zero (by exact_mod_cast an.ne') ln,by push_cast; rfl,?_⟩
    rw [div_mul_cancel₀ _ ln]
    cases free
    · apply Complex.sin_eq_zero_iff.mpr
      exact ⟨(n:ℤ)+1, by simp [angle]⟩
    · apply Complex.cos_eq_zero_iff.mpr
      exact ⟨n, by simp [angle]; ring⟩

theorem certificate :
    (∀ z, Tone 4 1 false z ↔ ∃ n : ℕ, z = ((4 * (((n:ℝ)+1)*Real.pi)^2 : ℝ) : ℂ)) ∧
    (∀ z, Tone 1 2 false z ↔ ∃ n : ℕ, z = (((((n:ℝ)+1)*Real.pi/2)^2 : ℝ) : ℂ)) ∧
    (∀ z, Tone 1 1 true z ↔ ∃ n : ℕ, z = (((((n:ℝ)+1/2)*Real.pi)^2 : ℝ) : ℂ)) ∧
    (∀ p L : ℝ, 0 < p → 0 < L → ∀ free, StrictMono (fun n => p*(angle free n/L)^2)) ∧
    (type_of% Sums.other_strings) := by
  refine ⟨fun z => ?_,fun z => ?_,fun z => ?_,?_,Sums.other_strings⟩
  · simpa [angle] using allTones 4 1 (by norm_num) (by norm_num) false z
  · simpa [angle] using allTones 1 2 (by norm_num) (by norm_num) false z
  · simpa [angle] using allTones 1 1 (by norm_num) (by norm_num) true z
  · intro p L hp hl free i j hij
    unfold angle
    cases free <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> gcongr
end
end Arche.Lessons.Astra.ClaimsDevAnaEndsBasisTurnedRound2.Spectrum

