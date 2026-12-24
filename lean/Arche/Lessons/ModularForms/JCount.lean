import Mathlib

open UpperHalfPlane ModularGroup
open scoped MatrixGroups Modular
noncomputable section
namespace Arche.Lessons.ModularForms.JCount

/-- The maps z ↦ γz with γ in SL₂(ℤ) that fix a given point. -/
def fixing (z : ℍ) : Set (ℍ → ℍ) := {g | (∃ γ : SL(2, ℤ), g = fun w => γ • w) ∧ g z = z}

open Classical in
/-- The number e_z: 2 on the orbit of i, 3 on the orbit of e^(2πi/3), 1 otherwise. -/
def e (z : ℍ) : ℕ :=
  if ∃ γ : SL(2, ℤ), z = γ • UpperHalfPlane.I then 2
  else if ∃ γ : SL(2, ℤ), z = γ • ρ then 3 else 1

/-- The point ρ is e^(2πi/3). -/
lemma rho_eq : (ρ : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 3) := by
  have h : (2 * Real.pi * Complex.I / 3 : ℂ) = ((Real.pi - Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_sub,
    Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  apply Complex.ext <;> simp [ρ]
  norm_num

lemma coe_smul (γ : SL(2, ℤ)) (z : ℍ) : ((γ • z : ℍ) : ℂ) =
    ((γ 0 0 : ℂ) * z + γ 0 1) / ((γ 1 0 : ℂ) * z + γ 1 1) := by
  simpa using coe_specialLinearGroup_apply γ z

lemma det_eq (γ : SL(2, ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 :=
  (Matrix.det_fin_two γ.1).symm.trans γ.2

/-- The equation of a fixed point. -/
lemma fixed_eq {γ : SL(2, ℤ)} {z : ℍ} (h : γ • z = z) :
    (γ 1 0 : ℂ) * z ^ 2 + (γ 1 1 - γ 0 0) * z - γ 0 1 = 0 := by
  have hn : (γ 1 0 : ℂ) * z + γ 1 1 ≠ 0 := denom_ne_zero γ z
  have := coe_smul γ z
  rw [h, eq_div_iff hn] at this
  linear_combination this

lemma trivial_of {γ : SL(2, ℤ)} {z : ℍ} (h : γ • z = z) (hc : γ 1 0 = 0) (w : ℍ) : γ • w = w := by
  have hd := det_eq γ
  rw [hc, mul_zero, sub_zero] at hd
  have had : γ 0 0 = γ 1 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hd with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
  have hb : (γ 0 1 : ℂ) = 0 := by
    have := fixed_eq h
    rw [hc, had] at this
    simpa using this
  have h1 : (γ 1 1 : ℂ) ≠ 0 := by
    intro h0
    rw [show γ 1 1 = 0 by exact_mod_cast h0] at hd
    simp at hd
  apply UpperHalfPlane.ext
  rw [coe_smul, hc, had, hb, Int.cast_zero, zero_mul, zero_add, add_zero, mul_div_cancel_left₀ _ h1]

/-- nt.modforms.j.proof, step 4. The equation of a fixed point has the roots z and its
conjugate, so a map with two fixed points in ℍ is the identity. -/
lemma two_fixed {γ : SL(2, ℤ)} {z y : ℍ} (hz : γ • z = z) (hy : γ • y = y) (hn : y ≠ z)
    (w : ℍ) : γ • w = w := by
  apply trivial_of hz
  have hne : (z : ℂ) - y ≠ 0 := sub_ne_zero.mpr fun h => hn (UpperHalfPlane.ext h.symm)
  have h : (γ 1 0 : ℂ) * (z + y) + (γ 1 1 - γ 0 0) = 0 := by
    apply (mul_eq_zero.mp (?_ : ((z : ℂ) - y) * _ = 0)).resolve_left hne
    linear_combination fixed_eq hz - fixed_eq hy
  have hi := congrArg Complex.im h
  simp at hi
  exact hi.resolve_right (by have := z.im_pos; have := y.im_pos; positivity)

/-- nt.modforms.j.proof, step 4, the case c = 1 in the fundamental domain. -/
lemma cOne {γ : SL(2, ℤ)} {z : ℍ} (hz : z ∈ 𝒟) (h : γ • z = z) (hc : γ 1 0 = 1) :
    (z = UpperHalfPlane.I ∧ γ 0 0 = 0 ∧ γ 0 1 = -1 ∧ γ 1 1 = 0) ∨
    (z = ρ ∧ γ 0 1 = -1 ∧ (γ 0 0 = 0 ∧ γ 1 1 = 1 ∨ γ 0 0 = -1 ∧ γ 1 1 = 0)) ∨
    z = T • ρ := by
  obtain ⟨h1, h2⟩ := hz
  have hf := fixed_eq h
  have hd := det_eq γ
  rw [hc] at hf hd
  generalize γ 0 0 = a at *
  generalize γ 0 1 = b at *
  generalize γ 1 1 = d at *
  have hy := z.im_pos
  have hr := congrArg Complex.re hf
  have hi := congrArg Complex.im hf
  simp [pow_two] at hr hi
  rw [Complex.normSq_apply] at h1
  simp only [coe_re, coe_im] at h1
  -- The sum of the roots is 2 Re z = a - d.
  have hre : 2 * z.re = a - d := by
    apply mul_right_cancel₀ hy.ne'
    linear_combination hi
  -- The product of the roots is |z|² = -b.
  have hsq : z.re * z.re + z.im * z.im = -b := by
    linear_combination -hr + z.re * hre
  have ht : a - d = 0 ∨ a - d = 1 ∨ a - d = -1 := by
    rw [abs_le] at h2
    have l1 : (-1 : ℝ) ≤ (a - d : ℤ) := by push_cast; linarith
    have l2 : ((a - d : ℤ) : ℝ) ≤ 1 := by push_cast; linarith
    have l1' : -1 ≤ a - d := by exact_mod_cast l1
    have l2' : a - d ≤ 1 := by exact_mod_cast l2
    omega
  have hb : 1 ≤ -b := by
    have : (1 : ℝ) ≤ (-b : ℤ) := by push_cast; linarith
    exact_mod_cast this
  have hs3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have root (hx : z.re * z.re = 1 / 4) (hb' : b = -1) : z.im = √3 / 2 := by
    rw [hb'] at hsq
    push_cast at hsq
    have : z.im ^ 2 = (√3 / 2) ^ 2 := by nlinarith
    exact (pow_left_inj₀ hy.le (by positivity) two_ne_zero).mp this
  rcases ht with ht | ht | ht
  · -- z = i
    have ha : a = d := by omega
    subst ha
    have ha : a * a = 0 := by nlinarith [mul_self_nonneg a]
    have ha0 : a = 0 := mul_self_eq_zero.mp ha
    have hb' : b = -1 := by rw [ha0] at hd; omega
    left
    refine ⟨?_, ha0, hb', ha0⟩
    have hx : z.re = 0 := by simpa using hre
    rw [hx, hb'] at hsq
    have hy1 : z.im = 1 := by push_cast at hsq; nlinarith
    apply UpperHalfPlane.ext
    apply Complex.ext <;> simp [UpperHalfPlane.I, hx, hy1]
  · -- z = ρ + 1
    right; right
    have ha : a = d + 1 := by omega
    subst ha
    have hb' : b = -1 := by nlinarith [Int.le_self_sq (-d)]
    have hx : z.re = 1 / 2 := by push_cast at hre; linarith
    have hyy := root (by rw [hx]; norm_num) hb'
    apply UpperHalfPlane.ext
    rw [coe_smul]
    apply Complex.ext <;> simp [T, ρ, hx, hyy]
    norm_num
  · -- z = ρ
    right; left
    have ha : a = d - 1 := by omega
    subst ha
    have hb' : b = -1 := by nlinarith [Int.le_self_sq d]
    have hx : z.re = -1 / 2 := by push_cast at hre; linarith
    have hyy := root (by rw [hx]; norm_num) hb'
    refine ⟨?_, hb', ?_⟩
    · apply UpperHalfPlane.ext
      apply Complex.ext <;> simp [ρ, hx, hyy]
    · have : d * (d - 1) = 0 := by rw [hb'] at hd; linear_combination hd
      rcases mul_eq_zero.mp this with h | h
      · right; omega
      · left; omega

/-- nt.modforms.j.proof, step 4. The bound |c| ≤ 1 for a map that fixes a point of the
fundamental domain, from |cz+d| = 1 and Im z ≥ √3/2. -/
lemma c_bound {γ : SL(2, ℤ)} {z : ℍ} (hz : z ∈ 𝒟) (h : γ • z = z) :
    γ 1 0 = 0 ∨ γ 1 0 = 1 ∨ γ 1 0 = -1 := by
  have hn := ModularGroup.im_smul_eq_div_normSq γ z
  rw [h, eq_div_iff (Complex.normSq_pos.mpr (denom_ne_zero γ z)).ne'] at hn
  have h1 : Complex.normSq ((γ 1 0 : ℂ) * z + γ 1 1) = 1 :=
    mul_left_cancel₀ z.im_pos.ne' (hn.trans (mul_one _).symm)
  rw [Complex.normSq_apply] at h1
  simp at h1
  have h3 := three_le_four_mul_im_sq_of_mem_fd hz
  have hl : ((γ 1 0 : ℤ) : ℝ) ^ 2 * (3 / 4) ≤ 1 := by nlinarith [mul_self_nonneg ((γ 1 0 : ℝ) * z.re + γ 1 1), sq_nonneg (γ 1 0 : ℝ)]
  have h4 : (γ 1 0) ^ 2 < 2 := by
    have : ((γ 1 0 : ℤ) : ℝ) ^ 2 < 2 := by linarith
    exact_mod_cast this
  have := abs_lt_of_sq_lt_sq (show (γ 1 0) ^ 2 < 2 ^ 2 by omega) (by norm_num)
  rw [abs_lt] at this
  omega

/-- The maps of order two and three. -/
def s (w : ℍ) : ℍ := S • w
def u : SL(2, ℤ) := ⟨!![0, -1; 1, 1], by simp [Matrix.det_fin_two_of]⟩
def v : SL(2, ℤ) := ⟨!![-1, -1; 1, 0], by simp [Matrix.det_fin_two_of]⟩

lemma u_apply (w : ℍ) : ((u • w : ℍ) : ℂ) = -1 / (w + 1) := by rw [coe_smul]; simp [u]
lemma v_apply (w : ℍ) : ((v • w : ℍ) : ℂ) = (-w - 1) / w := by
  rw [coe_smul]; simp [v, sub_eq_add_neg]
lemma s_apply (w : ℍ) : ((S • w : ℍ) : ℂ) = -1 / w := by rw [coe_smul]; simp [S]

lemma v_sq (w : ℍ) : v • w = u • u • w := by
  apply UpperHalfPlane.ext
  have h0 := w.ne_zero
  have h1 : (w : ℂ) + 1 ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; exact w.im_pos.ne' this
  rw [v_apply, u_apply, u_apply]
  have : -1 / ((w : ℂ) + 1) + 1 = w / (w + 1) := by field_simp; ring
  rw [this]
  field_simp
  ring

/-- nt.modforms.j.proof, step 4. All maps that fix a point of the fundamental domain. -/
lemma maps_fd {z : ℍ} (hz : z ∈ 𝒟) {g : ℍ → ℍ} (hg : g ∈ fixing z) :
    g = id ∨ (z = UpperHalfPlane.I ∧ g = (S • ·)) ∨
    (z = ρ ∧ (g = (u • ·) ∨ g = (v • ·))) ∨ z = T • ρ := by
  obtain ⟨⟨γ, rfl⟩, h⟩ := hg
  beta_reduce at h
  have one (γ : SL(2, ℤ)) (h : γ • z = z) (hc : γ 1 0 = 1) :
      (z = UpperHalfPlane.I ∧ (fun w : ℍ => γ • w) = (S • ·)) ∨
      (z = ρ ∧ ((fun w : ℍ => γ • w) = (u • ·) ∨ (fun w : ℍ => γ • w) = (v • ·))) ∨ z = T • ρ := by
    rcases cOne hz h hc with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ | h1
    · left
      refine ⟨h1, funext fun w => UpperHalfPlane.ext ?_⟩
      rw [coe_smul, s_apply, h2, h3, h4, hc]; simp
    · right; left
      refine ⟨h1, Or.inl (funext fun w => UpperHalfPlane.ext ?_)⟩
      rw [coe_smul, u_apply, h2, h3, h4, hc]; simp
    · right; left
      refine ⟨h1, Or.inr (funext fun w => UpperHalfPlane.ext ?_)⟩
      rw [coe_smul, v_apply, h2, h3, h4, hc]; simp [sub_eq_add_neg]
    · right; right; exact h1
  rcases c_bound hz h with hc | hc | hc
  · left
    exact funext fun w => trivial_of h hc w
  · right
    exact one γ h hc
  · right
    have hs (w : ℍ) : (-γ) • w = γ • w := SL_neg_smul γ w
    have := one (-γ) ((hs z).trans h) (by simp [hc])
    simpa only [hs] using this

/-- Conjugation carries the maps that fix z to those that fix γz. -/
lemma conj (γ : SL(2, ℤ)) (z : ℍ) : (fixing (γ • z)).encard = (fixing z).encard := by
  have le (γ : SL(2, ℤ)) (z : ℍ) : (fixing z).encard ≤ (fixing (γ • z)).encard := by
    apply Set.encard_le_encard_of_injOn (f := fun g w => γ • g (γ⁻¹ • w))
    · rintro _ ⟨⟨δ, rfl⟩, h⟩
      exact ⟨⟨γ * δ * γ⁻¹, by simp [mul_smul]⟩, by simpa using h⟩
    · intro g _ g' _ h
      funext w
      have := congrFun h (γ • w)
      simpa using this
  exact le_antisymm (by simpa using le γ⁻¹ (γ • z)) (le γ z)

private lemma at2i : ∃ w : ℍ, (w : ℂ) = 2 * Complex.I := ⟨⟨2 * Complex.I, by simp⟩, rfl⟩

lemma card_I : (fixing UpperHalfPlane.I).encard = 2 := by
  have h : fixing UpperHalfPlane.I = {id, (S • ·)} := by
    ext g
    constructor
    · intro hg
      rcases maps_fd I_mem_fd hg with h | ⟨-, h⟩ | ⟨h, -⟩ | h
      · exact Or.inl h
      · exact Or.inr h
      · have := congrArg (fun z : ℍ => z.re) h
        norm_num [UpperHalfPlane.I, ρ] at this
      · have := congrArg (fun z : ℍ => (z : ℂ).re) h
        simp only [coe_smul] at this
        norm_num [T, UpperHalfPlane.I, ρ] at this
    · rintro (rfl | rfl)
      · exact ⟨⟨1, by simp; rfl⟩, rfl⟩
      · exact ⟨⟨S, rfl⟩, UpperHalfPlane.ext (by rw [s_apply]; simp [UpperHalfPlane.I])⟩
  rw [h, Set.encard_pair]
  intro h
  obtain ⟨w, hw⟩ := at2i
  have := congrArg UpperHalfPlane.coe (congrFun h w)
  simp only [id, s_apply, hw] at this
  have h2 := congrArg Complex.im this
  norm_num [Complex.div_im, Complex.normSq_apply] at h2

lemma card_rho : (fixing ρ).encard = 3 := by
  have h : fixing ρ = {id, (u • ·), (v • ·)} := by
    ext g
    constructor
    · intro hg
      rcases maps_fd ρ_mem_fd hg with h | ⟨h, -⟩ | ⟨-, h⟩ | h
      · exact Or.inl h
      · have := congrArg (fun z : ℍ => z.re) h
        norm_num [UpperHalfPlane.I, ρ] at this
      · exact Or.inr h
      · have := congrArg (fun z : ℍ => (z : ℂ).re) h
        simp only [coe_smul] at this
        norm_num [T, ρ] at this
    · have hu : u • ρ = ρ := by
        apply UpperHalfPlane.ext
        have h1 : (ρ : ℂ) + 1 ≠ 0 := by
          intro h
          have := congrArg Complex.im h
          simp [ρ] at this
        rw [u_apply, div_eq_iff h1]
        linear_combination -ρ_sq
      rintro (rfl | rfl | rfl)
      · exact ⟨⟨1, by simp; rfl⟩, rfl⟩
      · exact ⟨⟨u, rfl⟩, hu⟩
      · exact ⟨⟨v, rfl⟩, by beta_reduce; rw [v_sq, hu, hu]⟩
  obtain ⟨w, hw⟩ := at2i
  have iu : (u • w : ℍ).im = 2 / 5 := by
    rw [← coe_im, u_apply, hw]; norm_num [Complex.div_im, Complex.normSq_apply]
  have iv : (v • w : ℍ).im = 1 / 2 := by
    rw [← coe_im, v_apply, hw]; norm_num [Complex.div_im, Complex.normSq_apply]
  have iw : w.im = 2 := by rw [← coe_im, hw]; norm_num
  rw [h, Set.encard_eq_three]
  refine ⟨_, _, _, fun h => ?_, fun h => ?_, fun h => ?_, rfl⟩ <;>
  · have := congrArg UpperHalfPlane.im (congrFun h w)
    simp only [id, iu, iv, iw] at this
    norm_num at this

/-- nt.modforms.j.proof, step 4. The number of the maps that fix z is e_z. -/
theorem card (z : ℍ) : (fixing z).encard = e z := by
  unfold e
  split_ifs with h1 h2
  · obtain ⟨γ, rfl⟩ := h1
    rw [conj, card_I]; rfl
  · obtain ⟨γ, rfl⟩ := h2
    rw [conj, card_rho]; rfl
  · obtain ⟨γ, hγ⟩ := exists_smul_mem_fd z
    have back {w : ℍ} (h : γ • z = w) : z = γ⁻¹ • w := by rw [← h, inv_smul_smul]
    rw [← conj γ, show fixing (γ • z) = {id} from ?_]
    · simp
    ext g
    constructor
    · intro hg
      rcases maps_fd hγ hg with h | ⟨h, -⟩ | ⟨h, -⟩ | h
      · exact h
      · exact absurd ⟨_, back h⟩ h1
      · exact absurd ⟨_, back h⟩ h2
      · exact absurd ⟨γ⁻¹ * T, by rw [mul_smul]; exact back h⟩ h2
    · rintro rfl
      exact ⟨⟨1, by simp; rfl⟩, rfl⟩

end Arche.Lessons.ModularForms.JCount
