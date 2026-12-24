import Mathlib

namespace Arche.Lessons.MarkovChains.Reversible

open Finset Matrix
variable {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]

def innerW (p f g : S → ℝ) := ∑ x, p x * f x * g x

-- Coordinates for a real orthonormal eigenbasis with distinguished first vector.
structure Frame (p : S → ℝ) (P : Matrix S S ℝ) where
  first : S
  f : S → S → ℝ
  l : S → ℝ
  one : f first = 1
  unit : l first = 1
  orth : ∀ i j, innerW p (f i) (f j) = if i = j then 1 else 0
  expand : ∀ g x, g x = ∑ j, innerW p g (f j) * f j x
  eigen : ∀ j, P *ᵥ f j = l j • f j

variable {p : S → ℝ} {P : Matrix S S ℝ}

lemma bound (B : Frame p P) (nn : ∀ x y, 0 ≤ P x y) (row : ∀ x, ∑ y, P x y = 1)
    (j : S) : |B.l j| ≤ 1 := by
  obtain ⟨x,_,hx⟩ := exists_max_image univ (fun x => |B.f j x|) univ_nonempty
  have pos : 0 < |B.f j x| := by
    by_contra! h
    have z (y) := abs_nonpos_iff.mp ((hx y (mem_univ y)).trans h)
    have bad := B.orth j j
    simp [innerW,z] at bad
  apply le_of_mul_le_mul_right _ pos
  rw [one_mul,← abs_mul]
  have eq : B.l j * B.f j x = ∑ y, P x y * B.f j y := congrFun (B.eigen j).symm x
  rw [eq]
  calc
    _ ≤ ∑ y, |P x y * B.f j y| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, P x y * |B.f j x| := by
      apply sum_le_sum
      intro y hy
      rw [abs_mul,abs_of_nonneg (nn x y)]
      exact mul_le_mul_of_nonneg_left (hx y hy) (nn x y)
    _ = _ := by rw [← sum_mul,row,one_mul]

omit [Nonempty S] in
lemma kernel (B : Frame p P) (k : ℕ) (x y : S) :
    (P^k) x y = p y * ∑ j, B.l j ^ k * B.f j x * B.f j y := by
  let d := fun z : S => if z = y then (1:ℝ) else 0
  have coeff (j) : innerW p d (B.f j) = p y * B.f j y := by
    simp [innerW,d]
  have expansion : d = ∑ j, (p y * B.f j y) • B.f j := by
    funext z
    simpa only [coeff,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using B.expand d z
  have power (j) : (P^k) *ᵥ B.f j = (B.l j ^ k) • B.f j := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',← mulVec_mulVec,ih,mulVec_smul,B.eigen,smul_smul,pow_succ]
  have entry : (P^k) x y = ((P^k) *ᵥ d) x := by simp [mulVec,dotProduct,d]
  rw [entry,expansion,mulVec_sum,Finset.sum_apply,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mulVec_smul,power,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

omit [Nonempty S] in
lemma estimate (B : Frame p P) (hp : ∀ x, 0 < p x) (r : ℝ) (hr : 0 ≤ r)
    (major : ∀ j, j ≠ B.first → |B.l j| ≤ r) (k : ℕ) (x y : S) :
    |(P^k) x y - p y| ≤ r^k * Real.sqrt (p y / p x) := by
  let t := fun j => B.l j ^ k * B.f j x * B.f j y
  let u := fun j => |B.f j x|
  let v := fun j => |B.f j y|
  have fst : t B.first = 1 := by simp [t,B.one,B.unit]
  have rem : (P^k) x y - p y = p y * ∑ j ∈ univ.erase B.first, t j := by
    rw [kernel]
    change p y * (∑ j, t j) - p y = _
    rw [← add_sum_erase _ _ (mem_univ B.first),fst]
    ring
  have diag (z : S) : ∑ j, |B.f j z|^2 = 1 / p z := by
    have e := kernel B 0 z z
    simp only [pow_zero,Matrix.one_apply,↓reduceIte,one_mul] at e
    simp only [sq_abs]
    simp only [pow_two]
    exact (eq_div_iff (hp z).ne').mpr ((mul_comm _ _).trans e.symm)
  have cs := Real.sum_mul_le_sqrt_mul_sqrt univ u v
  unfold u v at cs
  rw [diag,diag] at cs
  rw [rem,abs_mul,abs_of_pos (hp y)]
  calc
    _ ≤ p y * ∑ j ∈ univ.erase B.first, |t j| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (hp y).le
    _ ≤ p y * ∑ j ∈ univ.erase B.first, r^k * (u j * v j) := by
      apply mul_le_mul_of_nonneg_left _ (hp y).le
      apply sum_le_sum
      intro j hj
      unfold t u v
      rw [abs_mul,abs_mul,abs_pow,mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (major j (ne_of_mem_erase hj)) k) (by positivity)
    _ ≤ p y * (r^k * ∑ j, u j * v j) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ => by unfold u v; positivity)
        (by positivity)) (hp y).le
    _ ≤ p y * (r^k * (Real.sqrt (1/p x) * Real.sqrt (1/p y))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cs (by positivity)) (hp y).le
    _ = _ := by
      rw [Real.sqrt_div (hp y).le,one_div,one_div,Real.sqrt_inv,Real.sqrt_inv]
      have h := Real.sq_sqrt (hp y).le
      have py := Real.sqrt_pos.mpr (hp y)
      have px := Real.sqrt_pos.mpr (hp x)
      field_simp
      nlinarith [congrArg (fun z => r^k * z) h]

omit [Nonempty S] [DecidableEq S] in
lemma swapW (p f g : S → ℝ) : innerW p f g = innerW p g f := by
  apply sum_congr rfl
  intro i _
  ring

set_option maxHeartbeats 800000 in
omit [Nonempty S] in
lemma spectral (w : S → ℝ) (A : Matrix S S ℝ) (hw : ∀ x, 0 < w x)
    (sym : ∀ f g, innerW w f (A *ᵥ g) = innerW w g (A *ᵥ f))
    (one : A *ᵥ 1 = 1) (unit : innerW w 1 1 = 1)
    (perp : ∀ f, innerW w 1 f = 0 → innerW w 1 (A *ᵥ f) = 0) :
    Nonempty (Frame w A) := by
  let L : (S → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := innerW w 1
      map_add' := by intros; simp [innerW,mul_add,sum_add_distrib]
      map_smul' := by
        intro c f
        change innerW w 1 (c • f) = c * innerW w 1 f
        simp [innerW,mul_sum,mul_left_comm] }
  let K := LinearMap.ker L
  let d := Module.finrank ℝ K
  have sur : Function.Surjective L := fun c =>
    ⟨c • (1 : S → ℝ),by rw [map_smul,show L 1 = 1 from unit,smul_eq_mul,mul_one]⟩
  have card : Fintype.card (Option (Fin d)) = Fintype.card S := by
    have e := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur] at e
    simpa [d,K,add_comm] using e
  let E := Fintype.equivOfCardEq card
  let C : InnerProductSpace.Core ℝ K :=
    { inner := fun f g => innerW w f.val g.val
      conj_inner_symm := by intro f g; simpa using swapW w g.val f.val
      re_inner_nonneg := by
        intro f
        change 0 ≤ innerW w f.val f.val
        exact sum_nonneg fun i _ => by rw [mul_assoc,← sq]; exact mul_nonneg (hw i).le (sq_nonneg _)
      add_left := by intros; simp [innerW,mul_add,add_mul,sum_add_distrib]
      smul_left := by
        intro f g c
        simp [innerW,mul_sum]
        apply sum_congr rfl
        intro i _
        ring
      definite := by
        intro f h
        have z := (sum_eq_zero_iff_of_nonneg (s:=univ)
          (f:=fun i => w i * f.val i * f.val i)
          (fun i _ => by rw [mul_assoc,← sq]; exact mul_nonneg (hw i).le (sq_nonneg _))).mp h
        apply Subtype.ext
        funext i
        simpa [(hw i).ne'] using z i (mem_univ i) }
  let : NormedAddCommGroup K := C.toNormedAddCommGroup
  let : SeminormedAddCommGroup K := C.toNormedAddCommGroup.toSeminormedAddCommGroup
  let : InnerProductSpace ℝ K := InnerProductSpace.ofCore C.toCore
  let T : K →ₗ[ℝ] K :=
    { toFun := fun f => ⟨A *ᵥ f.val,perp _ f.property⟩
      map_add' := by intro f g; exact Subtype.ext (mulVec_add _ _ _)
      map_smul' := by intro c f; exact Subtype.ext (mulVec_smul _ _ _) }
  have self : T.IsSymmetric := by
    intro f g
    exact (swapW w (A *ᵥ f.val) g.val).trans (sym g.val f.val)
  let B := self.eigenvectorBasis (show Module.finrank ℝ K = d from rfl)
  let l := self.eigenvalues (show Module.finrank ℝ K = d from rfl)
  let F : Option (Fin d) → S → ℝ := fun o => Option.elim o 1 (fun i => (B i).val)
  let r : Option (Fin d) → ℝ := fun o => Option.elim o 1 l
  have orth (i j) : innerW w (F i) (F j) = if i = j then 1 else 0 := by
    cases i <;> cases j
    · exact unit
    · exact (B _).property
    · rw [swapW]; exact (B _).property
    · rename_i i j
      simp only [Option.some.injEq]
      exact B.inner_eq_ite i j
  have eigen (i) : A *ᵥ F i = r i • F i := by
    cases i with
    | none => simpa [F,r] using one
    | some i =>
      have e : T (B i) = l i • B i := self.apply_eigenvectorBasis rfl i
      exact congrArg Subtype.val e
  refine ⟨⟨E none,F ∘ E.symm,r ∘ E.symm,by simp [F],by simp [r],
    fun i j => by simp [orth],?_,fun i => eigen _⟩⟩
  intro g x
  rw [← Equiv.sum_comp E]
  simp only [Function.comp_apply,Equiv.symm_apply_apply,Fintype.sum_option]
  let v : K := ⟨g - L g • 1,by
    change L (g - L g • 1) = 0
    rw [map_sub,map_smul,show L 1 = 1 from unit,smul_eq_mul,mul_one,sub_self]⟩
  have coeff (i) : innerW w g (B i).val = inner ℝ (B i) v := by
    change _ = innerW w (B i).val (g - L g • 1)
    rw [swapW w g]
    have z : innerW w (B i).val 1 = 0 := (swapW _ _ _).trans (B i).property
    simp only [innerW,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,sum_sub_distrib,
      mul_left_comm _ (L g),← mul_sum] at *
    rw [z,mul_zero,sub_zero]
  have exp := congrArg (fun f : K => f.val x) (B.sum_repr' v)
  simp only [Submodule.coe_sum,Finset.sum_apply,SetLike.val_smul,Pi.smul_apply,smul_eq_mul] at exp
  change g x = innerW w g 1 * (1 : S → ℝ) x + ∑ i, innerW w g (B i).val * (B i).val x
  simp_rw [coeff]
  rw [exp,swapW w g]
  change g x = L g * 1 + (g x - L g * 1)
  ring

/-- prob.chains.reversible.proof -/
theorem reversible (hp : ∀ x, 0 < p x) (norm : ∑ x, p x = 1)
    (nn : ∀ x y, 0 ≤ P x y) (row : ∀ x, ∑ y, P x y = 1)
    (bal : ∀ x y, p x * P x y = p y * P y x)
    :
    ∃ B : Frame p P, (∀ j, |B.l j| ≤ 1) ∧
      (∀ (k : ℕ) x y, (P^k) x y = p y * ∑ j, B.l j ^ k * B.f j x * B.f j y) ∧
      ∀ r : ℝ, 0 ≤ r → (∀ j, j ≠ B.first → |B.l j| ≤ r) →
      ∀ k : ℕ, ∀ x y, |(P^k) x y - p y| ≤ r^k * Real.sqrt (p y / p x) := by
  have sym (f g) : innerW p f (P *ᵥ g) = innerW p g (P *ᵥ f) := by
    simp only [innerW,mulVec,dotProduct,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro x _
    linear_combination f x * g y * bal x y
  have one : P *ᵥ 1 = 1 := by funext x; simp [mulVec,dotProduct,row]
  have unit : innerW p 1 1 = 1 := by simp [innerW,norm]
  have perp (f) (hf : innerW p 1 f = 0) : innerW p 1 (P *ᵥ f) = 0 := by
    rw [sym,one]
    simpa [innerW] using hf
  obtain ⟨B⟩ := spectral p P hp sym one unit perp
  exact ⟨B,bound B nn row,kernel B,estimate B hp⟩

end Arche.Lessons.MarkovChains.Reversible
