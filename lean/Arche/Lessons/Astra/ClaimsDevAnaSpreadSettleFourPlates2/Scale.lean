import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadSettleFourPlates2.Scale
open MeasureTheory Set
open scoped Pointwise
noncomputable section
abbrev Plane := ℝ × ℝ
abbrev Temp := Plane → ℝ → ℝ

def Second (f : ℝ → ℝ) (x b : ℝ) :=
  DifferentiableAt ℝ f x ∧ HasDerivAt (deriv f) b x

lemma second_mul {f : ℝ → ℝ} {x b : ℝ} (c : ℝ) (h : Second f (c*x) b) :
    Second (fun s => f (c*s)) x (c^2*b) := by
  have d : HasDerivAt (fun s => c*s) c x := by simpa using (hasDerivAt_id' x).const_mul c
  refine ⟨h.1.comp x d.differentiableAt, ?_⟩
  rw [show deriv (fun s => f (c*s)) = fun s => c * deriv f (c*s) from
    funext (deriv_comp_mul_left c f)]
  convert (h.2.comp x d).const_mul c using 1
  · rfl
  · ring

def Heat (U : Set Plane) (u : Temp) := ∀ z ∈ U, ∀ t : ℝ, 0 < t → ∃ a b : ℝ,
  Second (fun x => u (x,z.2) t) z.1 a ∧ Second (fun y => u (z.1,y) t) z.2 b ∧
  HasDerivAt (u z) (a+b) t

def scaled (r : ℝ) (u : Temp) : Temp := fun z t => u (r⁻¹ • z) ((r^2)⁻¹*t)
def enlarged (r : ℝ) (h : Plane → ℝ) := fun z => h (r⁻¹ • z)

variable {r : ℝ} {U : Set Plane} {u : Temp} {h : Plane → ℝ}

lemma heat_scale (hr : 0 < r) (hu : Heat U u) : Heat (r • U) (scaled r u) := by
  intro z hz t ht
  have mem : r⁻¹ • z ∈ U := by
    obtain ⟨v,hv,rfl⟩ := hz
    rwa [inv_smul_smul₀ hr.ne']
  obtain ⟨a,b,hx,hy,hd⟩ := hu _ mem ((r^2)⁻¹*t) (by positivity)
  refine ⟨(r⁻¹)^2*a,(r⁻¹)^2*b,?_,?_,?_⟩
  · exact second_mul (f := fun x => u (x,r⁻¹*z.2) ((r^2)⁻¹*t)) r⁻¹ hx
  · exact second_mul (f := fun y => u (r⁻¹*z.1,y) ((r^2)⁻¹*t)) r⁻¹ hy
  · have d : HasDerivAt (fun s => (r^2)⁻¹*s) ((r^2)⁻¹) t := by
      simpa using (hasDerivAt_id' t).const_mul ((r^2)⁻¹)
    convert hd.comp t d using 1
    · rfl
    rw [← inv_pow]; ring

def distance (U : Set Plane) (u : Temp) (h : Plane → ℝ) (t : ℝ) :=
  sSup ((fun z => |u z t - h z|) '' U)

def first (U : Set Plane) (u : Temp) (h : Plane → ℝ) (t : ℝ) :=
  IsLeast {s : ℝ | 0 ≤ s ∧ distance U u h s ≤ distance U u h 0 / 10} t

lemma dist_scale (hr : 0 < r) (U : Set Plane) (u : Temp) (h : Plane → ℝ) (t : ℝ) :
    distance (r • U) (scaled r u) (enlarged r h) t = distance U u h ((r^2)⁻¹*t) := by
  unfold distance
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨z,hz,by simp [scaled,enlarged,inv_smul_smul₀ hr.ne']⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨r • z,⟨z,hz,rfl⟩,by simp [scaled,enlarged,inv_smul_smul₀ hr.ne']⟩

lemma first_scale {t : ℝ} (hr : 0 < r) (ht : first U u h t) :
    first (r • U) (scaled r u) (enlarged r h) (r^2*t) := by
  have hp : 0 < r^2 := by positivity
  unfold first
  simp_rw [dist_scale hr, mul_zero]
  refine ⟨⟨mul_nonneg hp.le ht.1.1,by rw [inv_mul_cancel_left₀ hp.ne']; exact ht.1.2⟩,?_⟩
  intro s hs
  have e : t ≤ (r^2)⁻¹*s := ht.2 ⟨mul_nonneg (by positivity) hs.1, hs.2⟩
  exact (le_inv_mul_iff₀ hp).mp e

theorem larger_plate {t : ℝ} (hu : Heat U u)
    (hh : Heat U (fun z _ => h z))
    (border : ∀ z ∈ frontier U, ∀ s : ℝ, 0 ≤ s → u z s = h z)
    (ht : first U u h t) :
    (∀ r : ℝ, 0 < r →
      Heat (r • U) (scaled r u) ∧ Heat (r • U) (fun z _ => enlarged r h z) ∧
      (∀ z, scaled r u (r • z) 0 = u z 0) ∧
      (∀ z ∈ frontier (r • U), ∀ s : ℝ, 0 ≤ s → scaled r u z s = enlarged r h z) ∧
      first (r • U) (scaled r u) (enlarged r h) (r^2*t)) ∧
    first ((2:ℝ) • U) (scaled 2 u) (enlarged 2 h) (4*t) ∧
    first ((3:ℝ) • U) (scaled 3 u) (enlarged 3 h) (9*t) ∧
    (∀ r : ℝ, 0 < r → volume U ≠ 0 → volume U ≠ ⊤ →
      volume (r • U) = 2 * volume U →
      r^2 = 2 ∧ first (r • U) (scaled r u) (enlarged r h) (2*t)) := by
  refine ⟨?_,by simpa [show (2:ℝ)^2=4 by norm_num] using first_scale (by norm_num : (0:ℝ)<2) ht,
    by simpa [show (3:ℝ)^2=9 by norm_num] using first_scale (by norm_num : (0:ℝ)<3) ht,?_⟩
  · intro r hr
    refine ⟨heat_scale hr hu,heat_scale hr hh,?_,?_,first_scale hr ht⟩
    · intro z
      simp [scaled,inv_smul_smul₀ hr.ne']
    · have e : r • frontier U = frontier (r • U) :=
        (Homeomorph.smulOfNeZero r hr.ne').image_frontier U
      rw [← e]
      rintro _ ⟨z,hz,rfl⟩ s hs
      simp only [scaled,enlarged,inv_smul_smul₀ hr.ne']
      exact border z hz _ (by positivity)
  · intro r hr h0 hfin hvol
    rw [Measure.addHaar_smul_of_nonneg _ hr.le,ENNReal.mul_left_inj h0 hfin] at hvol
    have e : r^2 = 2 := by
      apply (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg r) (by norm_num : (0:ℝ) ≤ 2)).mp
      simpa [Plane,Module.finrank_prod] using hvol
    exact ⟨e,by rw [← e]; exact first_scale hr ht⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaSpreadSettleFourPlates2.Scale
