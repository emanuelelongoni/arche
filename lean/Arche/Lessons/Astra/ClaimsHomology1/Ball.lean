import Mathlib

namespace Arche.Lessons.Astra.ClaimsHomology1.Ball

open Set Metric

noncomputable section

abbrev X := Fin 3 → ℝ
abbrev Sign := Fin 3 → Bool

/-- Two coordinates are outside the central band. -/
def enough (a : ℝ) (x : X) :=
  (a ≤ x 0 ∧ a ≤ x 1) ∨ (a ≤ x 0 ∧ a ≤ x 2) ∨ (a ≤ x 1 ∧ a ≤ x 2)

def wood (a : ℝ) : Set X :=
  {x | (∀ i, |x i| ≤ 1) ∧ enough a (fun i => |x i|)}

def flip (s : Sign) (x : X) : X := fun i => if s i then x i else -x i

def block (a : ℝ) (s : Sign) : Set X :=
  {x | (∀ i, flip s x i ∈ Icc (0:ℝ) 1) ∧ enough a (flip s x)}

lemma flip_flip (s : Sign) (x : X) : flip s (flip s x) = x := by
  ext i; simp [flip]; split <;> simp_all

lemma cont_flip (s : Sign) : Continuous (flip s) := by
  apply continuous_pi
  intro i
  unfold flip
  split <;> fun_prop

lemma mem_block {s : Sign} {a : ℝ} {x : X} :
    x ∈ block a s ↔ x ∈ wood a ∧ ∀ i, 0 ≤ flip s x i := by
  have eq (h : ∀ i, 0 ≤ flip s x i) : flip s x = (fun i => |x i|) := by
    funext i
    rw [← abs_of_nonneg (h i)]
    unfold flip
    split <;> simp
  constructor
  · rintro ⟨hb,he⟩
    have h i := (hb i).1
    rw [eq h] at hb he
    exact ⟨⟨fun i => (hb i).2,he⟩,h⟩
  · rintro ⟨⟨hb,he⟩,h⟩
    refine ⟨fun i => ⟨h i,?_⟩,?_⟩ <;> rw [eq h]
    · exact hb i
    · exact he

theorem cover (a : ℝ) : wood a = ⋃ s, block a s := by
  ext x
  simp only [mem_iUnion,mem_block]
  exact ⟨fun h => ⟨fun i => decide (0 ≤ x i),h,fun i => by
    simp [flip]; split <;> linarith⟩,fun ⟨_,h,_⟩ => h⟩

/-- Reparametrization along rays to a gauge ball. In the interior the
denominator includes the radial slack, so it stays positive at zero. -/
private theorem radial (g : X → ℝ) (hc : Continuous g) (hz : g 0 = 0)
    (hp : ∀ x, x ≠ 0 → 0 < g x)
    (hl : ∀ (t : ℝ), 0 ≤ t → ∀ x, g (t • x) = t * g x) :
    Nonempty (↥(closedBall (0:X) 1) ≃ₜ {x : X // g x ≤ 1}) := by
  let d (x : X) := g x + (1 - ‖x‖)
  let e (x : X) := ‖x‖ + (1 - g x)
  have pd (x : ↥(closedBall (0:X) 1)) : 0 < d x := by
    have h : ‖x.val‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using x.property
    unfold d
    by_cases z : x.val = 0
    · simp [z,hz]
    linarith [hp x z]
  have pe (x : {x : X // g x ≤ 1}) : 0 < e x := by
    unfold e
    by_cases z : x.val = 0
    · simp [z,hz]
    linarith [x.property,norm_pos_iff.mpr z]
  let f : ↥(closedBall (0:X) 1) → {x : X // g x ≤ 1} := fun x =>
    ⟨(d x)⁻¹ • x.val,by
      rw [hl _ (inv_pos.mpr (pd x)).le,inv_mul_le_iff₀ (pd x),mul_one]
      have h : ‖x.val‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using x.property
      unfold d
      linarith⟩
  let j : {x : X // g x ≤ 1} → ↥(closedBall (0:X) 1) := fun x =>
    ⟨(e x)⁻¹ • x.val,by
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (pe x)).le,
        inv_mul_le_iff₀ (pe x),mul_one]
      unfold e
      linarith [x.property]⟩
  refine ⟨⟨⟨f,j,?_,?_⟩,?_,?_⟩⟩
  · intro x
    have h : e (f x) = (d x)⁻¹ := by
      change ‖(d x)⁻¹ • x.val‖ + (1 - g ((d x)⁻¹ • x.val)) = _
      rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (pd x)).le,hl _ (inv_pos.mpr (pd x)).le]
      have h := inv_mul_cancel₀ (pd x).ne'
      unfold d at h ⊢
      linarith only [h]
    apply Subtype.ext
    change (e (f x))⁻¹ • ((d x)⁻¹ • x.val) = _
    rw [h,inv_inv,smul_inv_smul₀ (pd x).ne']
  · intro x
    have h : d (j x) = (e x)⁻¹ := by
      change g ((e x)⁻¹ • x.val) + (1 - ‖(e x)⁻¹ • x.val‖) = _
      rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (pe x)).le,hl _ (inv_pos.mpr (pe x)).le]
      have h := inv_mul_cancel₀ (pe x).ne'
      unfold e at h ⊢
      linarith only [h]
    apply Subtype.ext
    change (d (j x))⁻¹ • ((e x)⁻¹ • x.val) = _
    rw [h,inv_inv,smul_inv_smul₀ (pe x).ne']
  · change Continuous f
    exact Continuous.subtype_mk ((Continuous.inv₀ (by unfold d; fun_prop)
      (fun x => (pd x).ne')).smul continuous_subtypeVal) _
  · change Continuous j
    exact Continuous.subtype_mk ((Continuous.inv₀ (by unfold e; fun_prop)
      (fun x => (pe x).ne')).smul continuous_subtypeVal) _

private def gauge (r c : ℝ) (u : X) :=
  max (max (max (u 0) (u 1)) (u 2) / r)
    (max (max (max (-u 0) (-u 1)) (-u 2) / c)
      (min (max (-u 0) (-u 1))
        (min (max (-u 0) (-u 2)) (max (-u 1) (-u 2))) / r))

private lemma pos (r c : ℝ) (hr : 0 < r) (hc : 0 < c) (u : X) (hu : u ≠ 0) :
    0 < gauge r c u := by
  by_contra! h
  simp only [gauge,max_le_iff,div_le_iff₀ hr,div_le_iff₀ hc,zero_mul] at h
  apply hu
  ext i
  fin_cases i <;> simp <;> linarith

private lemma scale (r c t : ℝ) (ht : 0 ≤ t) (u : X) :
    gauge r c (t • u) = t * gauge r c u := by
  simp only [gauge,Pi.smul_apply,smul_eq_mul,mul_max_of_nonneg _ _ ht,
    mul_min_of_nonneg _ _ ht,← mul_div_assoc,mul_neg]

private lemma shift {a : ℝ} (ha : 0 < a) (ha' : a < 1) (s : Sign) (u : X) :
    flip s (fun i => (1+a)/2 + u i) ∈ block a s ↔ gauge ((1-a)/2) ((1+a)/2) u ≤ 1 := by
  have hr : 0 < (1-a)/2 := by linarith
  have hc : 0 < (1+a)/2 := by linarith
  have lo (x : ℝ) : 0 ≤ (1+a)/2 + x ↔ -x ≤ (1+a)/2 := by constructor <;> intro hx <;> linarith
  have hi (x : ℝ) : (1+a)/2 + x ≤ 1 ↔ x ≤ (1-a)/2 := by constructor <;> intro hx <;> linarith
  have ge (x : ℝ) : a ≤ (1+a)/2 + x ↔ -x ≤ (1-a)/2 := by constructor <;> intro hx <;> linarith
  simp only [block,mem_ofPred_eq,flip_flip,gauge,enough,mem_Icc,max_le_iff,
    div_le_iff₀ hr,div_le_iff₀ hc,one_mul,min_le_iff,lo,hi,ge,show ∀ p : Fin 3 → Prop, (∀ i, p i) ↔ p 0 ∧ p 1 ∧ p 2 from by
      intro p; exact ⟨fun h => ⟨h _,h _,h _⟩,fun h i => by fin_cases i; exact h.1; exact h.2.1; exact h.2.2⟩]
  tauto

theorem ball {a : ℝ} (ha : 0 < a) (ha' : a < 1) (s : Sign) :
    Nonempty (↥(closedBall (0:X) 1) ≃ₜ ↥(block a s)) := by
  let c := (1+a)/2
  let r := (1-a)/2
  obtain ⟨e⟩ := radial (gauge r c) (by unfold gauge; fun_prop) (by simp [gauge])
    (pos _ _ (by unfold r; linarith) (by unfold c; linarith)) (scale r c)
  let f : X ≃ₜ X := {
    toFun := fun u => flip s (fun i => c + u i)
    invFun := fun x i => flip s x i - c
    left_inv := by intro u; simp [flip_flip]
    right_inv := by intro x; simp [flip_flip]
    continuous_toFun := (cont_flip s).comp (by fun_prop)
    continuous_invFun := by have := cont_flip s; fun_prop }
  exact ⟨e.trans (f.subtype fun u => (shift ha ha' s u).symm)⟩


open Filter Topology

private theorem unit (g : X → ℝ) (hc : Continuous g) (hz : g 0 = 0)
    (hp : ∀ x, x ≠ 0 → 0 < g x)
    (hl : ∀ (t : ℝ), 0 ≤ t → ∀ x, g (t • x) = t * g x) :
    Nonempty (↥(sphere (0:X) 1) ≃ₜ ↥(frontier {x : X | g x ≤ 1})) := by
  have eq : frontier {x : X | g x ≤ 1} = {x : X | g x = 1} := by
    ext x
    rw [frontier,(isClosed_le hc (continuous_const (y := (1:ℝ)))).closure_eq]
    constructor
    · rintro ⟨h,h'⟩
      exact le_antisymm h (le_of_not_gt (fun hl' =>
        h' (interior_maximal (show {y | g y < 1} ⊆ {y | g y ≤ 1} from fun y hy => (show g y < 1 from hy).le)
          (isOpen_lt hc continuous_const) hl')))
    · intro he
      change g x = 1 at he
      refine ⟨he.le,fun h => ?_⟩
      have hsm : Continuous (fun t : ℝ => t • x) := by fun_prop
      have hev : ∀ᶠ t : ℝ in 𝓝 1, t • x ∈ {y | g y ≤ 1} :=
        hsm.continuousAt.eventually (mem_interior_iff_mem_nhds.mp (by simpa using h))
      obtain ⟨t,ht,htx⟩ := hev.exists_gt
      change g (t • x) ≤ 1 at htx
      rw [hl _ (by linarith),he,mul_one] at htx
      exact ht.not_ge htx
  rw [eq]
  have px (x : ↥(sphere (0:X) 1)) : ‖x.val‖ = 1 :=
    by simpa only [mem_sphere,dist_zero_right] using x.property
  have pg (x : ↥(sphere (0:X) 1)) : 0 < g x := hp x (by
    intro he; simpa [he] using px x)
  have py (y : {x : X // g x = 1}) : 0 < ‖y.val‖ := norm_pos_iff.mpr (by
    intro he; have hy : g y = 1 := y.property; simp [he,hz] at hy)
  refine ⟨{
    toFun := fun x => ⟨(g x)⁻¹ • x.val,by
      change g _ = 1
      rw [hl _ (inv_pos.mpr (pg x)).le,inv_mul_cancel₀ (pg x).ne']⟩
    invFun := fun y => ⟨‖y.val‖⁻¹ • y.val,by
      rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (py y)).le,
        inv_mul_cancel₀ (py y).ne']⟩
    left_inv := by
      intro x
      apply Subtype.ext
      change ‖(g x)⁻¹ • x.val‖⁻¹ • ((g x)⁻¹ • x.val) = x.val
      rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (pg x)).le,px x,mul_one,inv_inv,
        smul_inv_smul₀ (pg x).ne']
    right_inv := by
      intro y
      apply Subtype.ext
      change (g (‖y.val‖⁻¹ • y.val))⁻¹ • (‖y.val‖⁻¹ • y.val) = y.val
      rw [hl _ (inv_pos.mpr (py y)).le,show g y = 1 from y.property,mul_one,inv_inv,
        smul_inv_smul₀ (py y).ne']
    continuous_toFun := by
      apply Continuous.subtype_mk
      exact ((Continuous.inv₀ (hc.comp continuous_subtypeVal)
        (fun x => (pg x).ne')).smul continuous_subtypeVal)
    continuous_invFun := by
      apply Continuous.subtype_mk
      exact ((Continuous.inv₀ continuous_subtypeVal.norm
        (fun y => (py y).ne')).smul continuous_subtypeVal) }⟩

theorem sphereBoundary {a : ℝ} (ha : 0 < a) (ha' : a < 1) (s : Sign) :
    Nonempty (↥(sphere (0:X) 1) ≃ₜ ↥(frontier (block a s))) := by
  let c := (1+a)/2
  let r := (1-a)/2
  obtain ⟨e⟩ := unit (gauge r c) (by unfold gauge; fun_prop) (by simp [gauge])
    (pos _ _ (by unfold r; linarith) (by unfold c; linarith)) (scale r c)
  let f : X ≃ₜ X := {
    toFun := fun u => flip s (fun i => c + u i)
    invFun := fun x i => flip s x i - c
    left_inv := by intro u; simp [flip_flip]
    right_inv := by intro x; simp [flip_flip]
    continuous_toFun := (cont_flip s).comp (by fun_prop)
    continuous_invFun := by have := cont_flip s; fun_prop }
  have eq : f ⁻¹' block a s = {u | gauge r c u ≤ 1} := Set.ext fun u => shift ha ha' s u
  have eq' := f.preimage_frontier (block a s)
  rw [eq] at eq'
  exact ⟨e.trans (f.subtype fun u => (Set.ext_iff.mp eq' u).symm)⟩

end
end Arche.Lessons.Astra.ClaimsHomology1.Ball
