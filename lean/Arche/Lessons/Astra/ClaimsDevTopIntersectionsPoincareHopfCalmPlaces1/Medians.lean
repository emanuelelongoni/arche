import Arche.Lessons.VectorFields.PoincareHopf

namespace Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces1.Medians
open Complex Set Arche.Lessons.VectorFields.Rotation Arche.Lessons.VectorFields.SelfIntersection
open scoped ComplexConjugate Real
noncomputable section

def wind (P M C : ℂ) (p m c : ℝ) :=
  (p*m:ℝ) • (M-P) + (m*c:ℝ) • (C-M) + (p*c:ℝ) • (C-P)

-- The observed corner is at the origin. The remaining two vertices A and B
-- are in increasing label order. Choose the local orientation with A before B.
def relative (A B : ℂ) (s q r t : ℝ) : ℂ :=
  let u := r*(1-t)
  let v := r*t
  ((s*(1-r)*u) • A + (q*(1-r)*v) • B + (u*v) • (B-A)) * conj (u • A + v • B)

lemma inside {A B : ℂ} (h : 0 < cross A B) {s q r t : ℝ} (hs : s ≤ q)
    (hr : r ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    0 < (relative A B s q r t).im := by
  have e : (relative A B s q r t).im =
      (r*(1-t))*(r*t)*((q-s)*(1-r)+r)*cross A B := by
    simp [relative,Complex.mul_im, cross]
    ring
  rw [e]
  have h1 := sub_nonneg.mpr hs
  have h2 := sub_pos.mpr hr.2
  have h3 := sub_pos.mpr ht.2
  have h4 := hr.1
  have h5 := ht.1
  positivity

lemma ends (A B : ℂ) (s q r : ℝ) :
    relative A B s q r 0 = Complex.ofReal (s*((1-r)*r^2*‖A‖^2)) ∧
    relative A B s q r 1 = Complex.ofReal (q*((1-r)*r^2*‖B‖^2)) := by
  constructor <;> rw [Complex.sq_norm] <;> apply Complex.ext <;>
    simp [pow_two,relative,Complex.mul_re,Complex.mul_im,Complex.normSq_apply] <;> ring

lemma sector {A B : ℂ} (h : 0 < cross A B) {s q r : ℝ} (hs : s ≤ q)
    (ns : s ≠ 0) (nq : q ≠ 0) (hr : r ∈ Ioo (0:ℝ) 1) :
    rot (relative A B s q r) 0 1 = (arg (q:ℂ) - arg (s:ℂ))/(2*π) := by
  have na : A ≠ 0 := by rintro rfl; simp [cross] at h
  have nb : B ≠ 0 := by rintro rfl; simp [cross] at h
  have hr0 := hr.1
  have hr1 := sub_pos.mpr hr.2
  have pa : 0 < (1-r)*r^2*‖A‖^2 := by positivity
  have pb : 0 < (1-r)*r^2*‖B‖^2 := by positivity
  obtain ⟨u,v⟩ := ends A B s q r
  have both (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      relative A B s q r t ≠ 0 ∧ 0 ≤ (relative A B s q r t).im := by
    rcases ht.1.eq_or_lt with e|l
    · rw [← e,u]; exact ⟨ofReal_ne_zero.mpr (mul_ne_zero ns pa.ne'),le_of_eq (ofReal_im _).symm⟩
    rcases ht.2.eq_or_lt with e|k
    · rw [e,v]; exact ⟨ofReal_ne_zero.mpr (mul_ne_zero nq pb.ne'),le_of_eq (ofReal_im _).symm⟩
    have g := inside h hs hr (show t ∈ Ioo _ _ from ⟨l,k⟩)
    exact ⟨fun a => by rw [a] at g; simp at g,g.le⟩
  rw [rot_upper zero_le_one (by unfold relative; fun_prop)
    (fun t ht => (both t ht).1) (fun t ht => (both t ht).2),u,v]
  rw [Complex.ofReal_mul q,Complex.ofReal_mul s,Complex.arg_mul_ofReal _ pb,
    Complex.arg_mul_ofReal _ pa]


lemma zero {P M C : ℂ} (h : cross (M-P) (C-P) ≠ 0) {p m c : ℝ}
    (hp : 0 ≤ p) (hm : 0 ≤ m) (hs : p+m+c = 1) :
    wind P M C p m c = 0 ↔
      (p=1 ∧ m=0 ∧ c=0) ∨ (p=0 ∧ m=1 ∧ c=0) ∨ (p=0 ∧ m=0 ∧ c=1) := by
  constructor
  · intro e
    have v : cross (M-P) (wind P M C p m c) = c*(m+p)*cross (M-P) (C-P) := by
      simp [cross,wind]; ring
    rw [e,show cross (M-P) 0 = 0 by simp [cross]] at v
    have g := (mul_eq_zero.mp v.symm).resolve_right h
    rcases mul_eq_zero.mp g with g|g
    · have u : M-P ≠ 0 := by intro he; simp [he,cross] at h
      simp [wind,g,u] at e
      grind
    · right; right; refine ⟨by linarith,by linarith,by linarith⟩
  · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;> simp [wind]

def corner (A B : ℂ) (r t : ℝ) :=
  wind 0 A B (1-r) (r*(1-t)) (r*t) * conj ((r*(1-t)) • A + (r*t) • B)
def middle (A B : ℂ) (r t : ℝ) :=
  wind A 0 B (r*(1-t)) (1-r) (r*t) * conj ((r*(1-t)) • A + (r*t) • B)
def centre (A B : ℂ) (r t : ℝ) :=
  wind A B 0 (r*(1-t)) (r*t) (1-r) * conj ((r*(1-t)) • A + (r*t) • B)

lemma paths (A B : ℂ) (r : ℝ) :
    corner A B r = relative A B 1 1 r ∧ middle A B r = relative A B (-1) 1 r ∧
    centre A B r = relative A B (-1) (-1) r := by
  refine ⟨?_,?_,?_⟩ <;> funext t <;> unfold relative <;>
    simp only [corner,middle,centre,wind] <;> congr 1 <;> module



def linkIndex {n : ℕ} (f : ℂ → ℂ → ℝ → ℝ → ℂ) (A B : Fin n → ℂ) (r : ℝ) :=
  1 + ∑ i, rot (f (A i) (B i) r) 0 1

lemma turns {A B : ℂ} (h : 0 < cross A B) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    rot (corner A B r) 0 1 = 0 ∧ rot (middle A B r) 0 1 = -1/2 ∧
      rot (centre A B r) 0 1 = 0 := by
  obtain ⟨x,y,z⟩ := paths A B r
  rw [x,y,z,sector h le_rfl one_ne_zero one_ne_zero hr,
    sector h (by norm_num : (-1:ℝ) ≤ 1) (by norm_num) one_ne_zero hr,
    sector h le_rfl (by norm_num : (-1:ℝ) ≠ 0) (by norm_num) hr]
  simp [arg_neg_one]
  field_simp

def edge (X Y : ℂ) (t : ℝ) := ((1-t)*t) • (Y-X)

theorem certificate {P M C : ℂ} (h : cross (M-P) (C-P) ≠ 0) :
    Continuous (fun z : ℝ × ℝ × ℝ => wind P M C z.1 z.2.1 z.2.2) ∧
    (∀ p m c : ℝ, 0 ≤ p → 0 ≤ m → 0 ≤ c → p+m+c=1 →
      (wind P M C p m c = 0 ↔
        (p=1 ∧ m=0 ∧ c=0) ∨ (p=0 ∧ m=1 ∧ c=0) ∨ (p=0 ∧ m=0 ∧ c=1))) ∧
    (∀ t, wind P M C (1-t) t 0 = edge P M t ∧
      wind P M C (1-t) 0 t = edge P C t ∧ wind P M C 0 (1-t) t = edge M C t) ∧
    (∀ (φ : ℂ ≃ᵃⁱ[ℝ] ℂ) X Y t, φ.linearIsometryEquiv (edge X Y t) = edge (φ X) (φ Y) t) ∧
    (∀ (n : ℕ) (A B : Fin n → ℂ), (∀ i, 0 < cross (A i) (B i)) →
      ∀ r ∈ Ioo (0:ℝ) 1, linkIndex corner A B r = 1 ∧ linkIndex centre A B r = 1 ∧
        (n = 4 → linkIndex middle A B r = -1)) := by
  refine ⟨by unfold wind; fun_prop,fun _ _ _ hp hm _ hs => zero h hp hm hs,
    fun t => by simp [wind,edge],?_,?_⟩
  · intro φ X Y t
    unfold edge
    rw [map_smul,show φ.linearIsometryEquiv (Y-X) = φ Y - φ X from φ.map_vsub Y X]
  · intro n A B K r hr
    have u := fun i => turns (K i) hr
    unfold linkIndex
    refine ⟨?_,?_,?_⟩
    · simp [fun i => (u i).1]
    · simp [fun i => (u i).2.2]
    · intro hn
      simp [fun i => (u i).2.1,hn]
      norm_num

end
end Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces1.Medians
