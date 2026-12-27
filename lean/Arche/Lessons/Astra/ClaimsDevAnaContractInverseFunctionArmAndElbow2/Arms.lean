import Mathlib

open Set Complex
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaContractInverseFunctionArmAndElbow2.Arms

/-- The two absolute directions as unit vectors, so adding turns has no effect. -/
def positions (h : ℂ) : Set (ℂ × ℂ) :=
  {p | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ 3*p.1 + 2*p.2 = h}

def elbows (h : ℂ) := {z : ℂ | ‖z‖ = 3 ∧ ‖h-z‖ = 2}

private lemma count (h : ℂ) : (positions h).ncard = (elbows h).ncard := by
  let f := fun z : ℂ => (z/3,(h-z)/2)
  have e : positions h = f '' elbows h := by
    ext ⟨u,v⟩
    constructor
    · rintro ⟨hu,hv,hp⟩
      change 3*u+2*v = h at hp
      have q : h-3*u = 2*v := by rw [← hp]; ring
      refine ⟨3*u, ⟨?_,?_⟩, ?_⟩
      · norm_num [norm_mul,hu]
      · norm_num [q,norm_mul,hv]
      · unfold f
        rw [q]
        congr 1 <;> ring
    · rintro ⟨z,⟨a,b⟩,he⟩
      rw [← he]
      simp only [positions, mem_ofPred_eq,f]
      refine ⟨by norm_num [norm_div,a],by norm_num [norm_div,b],by ring⟩
  rw [e]
  apply ncard_image_of_injective
  intro z w he
  have eq : z / 3 = w / 3 := congrArg Prod.fst he
  exact (div_left_inj₀ (by norm_num : (3:ℂ) ≠ 0)).mp eq

private lemma align {h : ℂ} {d : ℝ} (e : ‖h‖ = d) (p : 0 < d) :
    (positions h).ncard = (elbows d).ncard := by
  let u := h / (d:ℂ)
  have m : ‖u‖ = 1 := by simp [u,e,abs_of_pos p,p.ne']
  have nz : u ≠ 0 := norm_ne_zero_iff.mp (by simp [m])
  have q : h = u*d := (div_mul_cancel₀ h (ofReal_ne_zero.mpr p.ne')).symm
  have eq : elbows h = (fun z => u*z) '' elbows d := by
    ext x
    obtain ⟨z,rfl⟩ : ∃ z, u*z = x := ⟨x/u,mul_div_cancel₀ _ nz⟩
    have iff : u*z ∈ elbows h ↔ z ∈ elbows d := by
      rw [q]
      simp [elbows, ← mul_sub,m]
    rw [iff]
    constructor
    · exact fun hz => ⟨z,hz,rfl⟩
    · rintro ⟨w,hw,e⟩
      exact (mul_left_cancel₀ nz e : w = z) ▸ hw
  rw [count,eq,ncard_image_of_injective _ (mul_right_injective₀ nz)]

private lemma circles {d x y : ℝ} (p : 0 < d)
    (a : x^2+y^2 = 9) (b : (d-x)^2+y^2 = 4) :
    elbows d = {⟨x,y⟩,⟨x,-y⟩} := by
  ext z
  have e : z ∈ elbows d ↔ z.re^2+z.im^2 = 9 ∧ (d-z.re)^2+z.im^2 = 4 := by
    change (‖z‖ = 3 ∧ ‖(d:ℂ)-z‖ = 2) ↔ _
    rw [← pow_left_inj₀ (norm_nonneg z) (by norm_num : (0:ℝ) ≤ 3) two_ne_zero,
        ← pow_left_inj₀ (norm_nonneg ((d:ℂ)-z)) (by norm_num : (0:ℝ) ≤ 2) two_ne_zero]
    rw [Complex.sq_norm, Complex.sq_norm]
    norm_num [normSq_apply, sq]
  rw [e]
  constructor
  · rintro ⟨h,k⟩
    have r : z.re = x := by
      apply mul_left_cancel₀ p.ne'
      linarith
    rw [r] at h
    have i : z.im^2 = y^2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp i with h|h
    · exact Or.inl (Complex.ext r h)
    · exact Or.inr (Complex.ext r h)
  · rintro (rfl|h)
    · exact ⟨a,b⟩
    rw [mem_singleton_iff.mp h]
    simpa using And.intro a b

theorem certificate :
    (∀ h : ℂ, ‖h‖ = 4 → (positions h).ncard = 2) ∧
    (∀ h : ℂ, ‖h‖ = 5 → (positions h).ncard = 1) ∧
    IsLeast {r : ℝ | ∃ h : ℂ, (positions h).Nonempty ∧ ‖h‖ = r} 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h e
    let y := Real.sqrt 135 / 8
    have y2 : y^2 = 135/64 := by
      unfold y
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [align e (by norm_num), circles (x := 21/8) (y := y) (by norm_num)
      (by rw [y2]; norm_num) (by rw [y2]; norm_num)]
    apply ncard_pair
    intro eq
    have : y = -y := congrArg Complex.im eq
    linarith [show 0 < y by unfold y; positivity]
  · intro h e
    rw [align e (by norm_num), circles (x := 3) (y := 0) (by norm_num)
      (by norm_num) (by norm_num)]
    simp
  · refine ⟨⟨1,⟨(1,-1),by norm_num [positions]⟩,norm_one⟩, ?_⟩
    rintro _ ⟨h,⟨⟨u,v⟩,hu,hv,e⟩,rfl⟩
    change ‖u‖ = 1 at hu
    change ‖v‖ = 1 at hv
    change 3*u+2*v = h at e
    have le := norm_sub_le h (2*v)
    rw [show h-2*v = 3*u by rw [← e]; ring] at le
    norm_num [norm_mul,hu,hv] at le
    linarith

end Arche.Lessons.Astra.ClaimsDevAnaContractInverseFunctionArmAndElbow2.Arms
