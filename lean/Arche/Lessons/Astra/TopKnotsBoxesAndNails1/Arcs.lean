import Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Borromean
noncomputable section
namespace Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Arcs
open Borromean Real
open scoped unitInterval
def Four (c a b : ℂ) (R : ℝ) :=
  ∃ f : Fin 4 → I → ℂ, (∀ i, Continuous (f i)) ∧ (∀ i t, ‖f i t - c‖ = R) ∧
    (∀ i, f i 1 = f (i+1) 0) ∧
    (∀ i, if i = 0 ∨ i = 2 then ‖f i 0 - a‖ = R else ‖f i 0 - b‖ = R) ∧
    (∀ i t, if i = 0 ∨ i = 1 then ‖f i t - a‖ ≤ R else R ≤ ‖f i t - a‖) ∧
    (∀ i t, if i = 1 ∨ i = 2 then ‖f i t - b‖ ≤ R else R ≤ ‖f i t - b‖)

lemma flip {c a b : ℂ} {R : ℝ} (h : Four c a b R) : Four c b a R := by
  obtain ⟨f,hf,hc,hl,hp,ha,hb⟩ := h
  refine ⟨fun i t => f (2-i) (unitInterval.symm t),fun i => (hf _).comp (by fun_prop),
    fun _ _ => hc _ _,?_,?_,?_,?_⟩
  · intro i
    simp only [unitInterval.symm_one,unitInterval.symm_zero,hl]
    rw [show 2-(i+1)+1=2-i by revert i; decide]
  · intro i
    simp only [unitInterval.symm_zero,hl]
    have e := hp (2-i+1)
    fin_cases i <;> norm_num at e ⊢ <;> exact e
  · intro i t
    have e := hb (2-i) (unitInterval.symm t)
    fin_cases i <;> norm_num at e ⊢ <;> exact e
  · intro i t
    have e := ha (2-i) (unitInterval.symm t)
    fin_cases i <;> norm_num at e ⊢ <;> exact e

lemma periodic (c e : ℂ) (R t : ℝ) :
    pt c e R (t + 2 * π) = pt c e R t := by
  simp [pt,ray_sum,show ray (2*π) = 1 by
    rw [ray,Complex.exp_ofReal_mul_I,cos_two_pi,sin_two_pi];simp]

def between (x y : ℝ) (t : I) := x + (y-x)*t.val
@[simp] lemma ends0 (x y : ℝ) : between x y 0 = x := by simp [between]
@[simp] lemma ends1 (x y : ℝ) : between x y 1 = y := by simp [between]
lemma along {x y : ℝ} (h : x ≤ y) (t : I) : x ≤ between x y t ∧ between x y t ≤ y := by
  unfold between
  constructor <;> nlinarith [t.2.1,t.2.2]

set_option maxHeartbeats 400000 in
lemma build {c a b : ℂ} {R : ℝ} (o : alternates c a b R) : Four c a b R := by
  obtain ⟨e,he,param,_,u,v,w,z,hu,uv,vw,wz,hz,h⟩ := o
  let p := pt c e R
  have cp : Continuous p := by unfold p pt ray; fun_prop
  have iu : u ∈ Set.Ioc (-π) π := ⟨hu,by linarith⟩
  have iv : v ∈ Set.Ioc (-π) π := ⟨by linarith,by linarith⟩
  have iw : w ∈ Set.Ioc (-π) π := ⟨by linarith,by linarith⟩
  have iz : z ∈ Set.Ioc (-π) π := ⟨by linarith,by linarith⟩
  have atU : ‖p u-a‖ = R := (h _ iu).1.mpr (.inl rfl)
  have atV : ‖p v-b‖ = R := (h _ iv).2.1.mpr (.inl rfl)
  have atW : ‖p w-a‖ = R := (h _ iw).1.mpr (.inr rfl)
  have atZ : ‖p z-b‖ = R := (h _ iz).2.1.mpr (.inr rfl)
  have pu := (param _).mpr ⟨_,iu,rfl⟩
  have hr : 0 ≤ R := pu ▸ norm_nonneg _
  have insideA (x : ℝ) (h₁ : u ≤ x) (h₂ : x ≤ w) : ‖p x-a‖ ≤ R := by
    rcases h₁.eq_or_lt with rfl|l
    · exact atU.le
    rcases h₂.eq_or_lt with rfl|r
    · exact atW.le
    exact ((h x ⟨by linarith,by linarith⟩).2.2.1.mpr ⟨l,r⟩).le
  have insideB (x : ℝ) (h₁ : v ≤ x) (h₂ : x ≤ z) : ‖p x-b‖ ≤ R := by
    rcases h₁.eq_or_lt with rfl|l
    · exact atV.le
    rcases h₂.eq_or_lt with rfl|r
    · exact atZ.le
    exact ((h x ⟨by linarith,by linarith⟩).2.2.2.mpr ⟨l,r⟩).le
  have outsideA (x : ℝ) (hx : x ∈ Set.Ioc (-π) π) (h₁ : x ≤ u ∨ w ≤ x) : R ≤ ‖p x-a‖ := by
    by_contra! g
    obtain ⟨l,r⟩ := (h x hx).2.2.1.mp g
    rcases h₁ with k|k <;> linarith
  have outsideB (x : ℝ) (hx : x ∈ Set.Ioc (-π) π) (h₁ : x ≤ v ∨ z ≤ x) : R ≤ ‖p x-b‖ := by
    by_contra! g
    obtain ⟨l,r⟩ := (h x hx).2.2.2.mp g
    rcases h₁ with k|k <;> linarith
  have wrap (t : I) : R ≤ ‖p (between z (u+2*π) t)-a‖ ∧
      R ≤ ‖p (between z (u+2*π) t)-b‖ := by
    obtain ⟨l,r⟩ := along (show z ≤ u+2*π by linarith) t
    set x := between z (u+2*π) t
    by_cases k : x ≤ π
    · exact ⟨outsideA x ⟨by linarith,k⟩ (.inr (by linarith)),
        outsideB x ⟨by linarith,k⟩ (.inr l)⟩
    · rw [show p x = p (x-2*π) by simpa [p] using periodic c e R (x-2*π)]
      have hx : x-2*π ∈ Set.Ioc (-π) π := ⟨by linarith,by linarith⟩
      exact ⟨outsideA _ hx (.inl (by linarith)),outsideB _ hx (.inl (by linarith))⟩
  let x : Fin 4 → ℝ := ![u,v,w,z]
  let y : Fin 4 → ℝ := ![v,w,z,u+2*π]
  refine ⟨fun i t => p (between (x i) (y i) t),fun i => cp.comp (show Continuous (between (x i) (y i)) by unfold between;fun_prop),?_,?_,?_,?_,?_⟩
  · intro i t
    simp [p,pt,he,abs_of_nonneg hr]
  · intro i
    fin_cases i <;> norm_num [x,y,p,periodic]
  · intro i
    simp only [ends0]
    fin_cases i <;> norm_num [x]
    · exact atU
    · exact atV
    · exact atW
    · exact atZ
  · intro i t
    fin_cases i <;> norm_num [x,y]
    · obtain ⟨l,r⟩ := along uv.le t
      exact insideA (between u v t) l (by linarith)
    · obtain ⟨l,r⟩ := along vw.le t
      exact insideA (between v w t) (by linarith) r
    · obtain ⟨l,r⟩ := along wz.le t
      exact outsideA (between w z t) ⟨by linarith,by linarith⟩ (.inr l)
    · exact (wrap t).1
  · intro i t
    fin_cases i <;> norm_num [x,y]
    · obtain ⟨l,r⟩ := along uv.le t
      exact outsideB (between u v t) ⟨by linarith,by linarith⟩ (.inl r)
    · obtain ⟨l,r⟩ := along vw.le t
      exact insideB (between v w t) l (by linarith)
    · obtain ⟨l,r⟩ := along wz.le t
      exact insideB (between w z t) (by linarith) r
    · exact (wrap t).2

theorem arcs (c a b : ℂ) (d R : ℝ) (hd : 0 < d) (hr : d < Real.sqrt 3 * R)
    (hca : ‖c-a‖ = d) (hcb : ‖c-b‖ = d) (hab : ‖a-b‖ = d) :
  ∃ f : Fin 4 → I → ℂ, (∀ i, Continuous (f i)) ∧ (∀ i t, ‖f i t - c‖ = R) ∧
    (∀ i, f i 1 = f (i+1) 0) ∧
    (∀ i, if i = 0 ∨ i = 2 then ‖f i 0 - a‖ = R else ‖f i 0 - b‖ = R) ∧
    (∀ i t, if i = 0 ∨ i = 1 then ‖f i t - a‖ ≤ R else R ≤ ‖f i t - a‖) ∧
    (∀ i t, if i = 1 ∨ i = 2 then ‖f i t - b‖ ≤ R else R ≤ ‖f i t - b‖) := by
  rcases order (A:=c) (B:=a) (C:=b) hd hr ((norm_sub_rev _ _).trans hca)
    ((norm_sub_rev _ _).trans hcb) ((norm_sub_rev _ _).trans hab) with h|h
  · exact build h
  · exact flip (build h)
end Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Arcs
