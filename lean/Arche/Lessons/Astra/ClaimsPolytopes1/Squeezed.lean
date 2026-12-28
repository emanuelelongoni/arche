import Arche.Lessons.Polytopes.Shared

/-! Coordinates are listed in reverse order, so adding the last coordinate of the
inquiry prepends one entry. The predecessor of the original first coordinate is zero. -/
namespace Arche.Lessons.Astra.ClaimsPolytopes1.Squeezed
open Arche.Lessons.Polytopes.Shared
open Set
noncomputable section

abbrev V (d : ℕ) := Fin d → ℝ
variable {d : ℕ} {q : ℝ}

def drop : V (d+1) →ₗ[ℝ] V d :=
  ⟨⟨fun x i => x i.succ, fun _ _ => rfl⟩, fun _ _ => rfl⟩

def height : {d : ℕ} → V d →ₗ[ℝ] ℝ
  | 0 => 0
  | _+1 => LinearMap.proj 0

def prev (i : Fin d) : V d →ₗ[ℝ] ℝ :=
  if h : i.val+1 < d then LinearMap.proj ⟨i.val+1,h⟩ else 0

def demand (q : ℝ) (j : Fin d × Bool) : V d →ₗ[ℝ] ℝ :=
  q • prev j.1 + if j.2 then LinearMap.proj j.1 else -LinearMap.proj j.1

def limit (j : Fin d × Bool) : ℝ := if j.2 then 1 else 0

def cube (q : ℝ) (d : ℕ) := poly (demand (d := d) q) limit

theorem mem_cube {x : V d} : x ∈ cube q d ↔
    ∀ i, q * prev i x ≤ x i ∧ x i ≤ 1 - q * prev i x := by
  constructor
  · intro h i
    have h₁ := h (i,false)
    have h₂ := h (i,true)
    simp [demand,limit] at h₁ h₂
    constructor <;> linarith
  · rintro h ⟨i,b⟩
    obtain ⟨hl,hu⟩ := h i
    cases b <;> simp [demand,limit] <;> linarith

@[simp] lemma height_succ (x : V (d+1)) : height x = x 0 := rfl

@[simp] lemma prev_succ (i : Fin d) (x : V (d+1)) :
    prev i.succ x = prev i (drop x) := by
  by_cases h : i.val+1 < d
  · have h' : i.succ.val+1 < d+1 := Nat.succ_lt_succ h
    rw [prev,prev,dite_eq_left h,dite_eq_left h']
    rfl
  · have h' : ¬ i.succ.val+1 < d+1 := by omega
    rw [prev,prev,dite_eq_right h,dite_eq_right h']
    rfl

@[simp] lemma prev_zero (x : V (d+1)) :
    prev 0 x = height (drop x) := by
  cases d with
  | zero => simp [prev,height]
  | succ d => rw [prev,dite_eq_left (by simp)]; rfl

theorem mem_succ {x : V (d+1)} : x ∈ cube q (d+1) ↔
    drop x ∈ cube q d ∧ q * height (drop x) ≤ x 0 ∧ x 0 ≤ 1 - q * height (drop x) := by
  simp only [mem_cube, Fin.forall_fin_succ, prev_zero, prev_succ]
  exact and_comm

theorem bounds (hq : 0 < q) {x : V d} (hx : x ∈ cube q d) :
    (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ 0 ≤ height x ∧ height x ≤ 1 := by
  induction d with
  | zero => exact ⟨fun i => i.elim0,by simp [height]⟩
  | succ d ih =>
    obtain ⟨ht,hl,hu⟩ := mem_succ.mp hx
    obtain ⟨ha,hb,_⟩ := ih ht
    have hh := mul_nonneg hq.le hb
    have hz : 0 ≤ x 0 ∧ x 0 ≤ 1 := ⟨hh.trans hl,hu.trans (sub_le_self _ hh)⟩
    exact ⟨Fin.forall_fin_succ.mpr ⟨hz,ha⟩,hz⟩

theorem gap (hq : 0 < q) (hq' : q < 1/2) {x : V d} (hx : x ∈ cube q d) :
    q * height x < 1 - q * height x := by
  linarith [mul_le_mul_of_nonneg_left (bounds hq hx).2.2 hq.le]

theorem bounded (hq : 0 < q) (d : ℕ) : Bornology.IsBounded (cube q d) := by
  refine (Metric.isBounded_Icc (0 : V d) 1).subset fun x hx => ?_
  exact ⟨fun i => ((bounds hq hx).1 i).1,fun i => ((bounds hq hx).1 i).2⟩

theorem ball (hq : 0 < q) (hq' : q < 1/2) (d : ℕ) :
    ∃ ε > 0, Metric.ball (fun _ : Fin d => (1:ℝ)/2) ε ⊆ cube q d := by
  let c : V d := fun _ => 1 / 2
  have strict (j : Fin d × Bool) : demand q j c < limit j := by
    obtain ⟨i,b⟩ := j
    have hp : q * prev i c < 1/2 := by
      unfold prev
      split <;> simp [c]; linarith
    cases b <;> simp [demand,limit] <;> unfold c at * <;> linarith
  apply Metric.mem_nhds_iff.mp
  have all : ∀ᶠ x in nhds c, ∀ j, demand q j x < limit j :=
    Filter.eventually_all.mpr fun j =>
      ((demand q j).continuous_of_finiteDimensional.continuousAt).eventually
        (gt_mem_nhds (strict j))
  exact all.mono fun _ h j => (h j).le

/-- Each of the two demands at every coordinate is necessary. -/
theorem indispensable (hq : 0 < q) (hq' : q < 1/2) (j : Fin d × Bool) :
    ∃ x : V d, limit j < demand q j x ∧ ∀ k ≠ j, demand q k x ≤ limit k := by
  obtain ⟨i,b⟩ := j
  let ε := 1/2 - q
  have he : 0 < ε := sub_pos.mpr hq'
  let x : V d := fun k => if k = i then (if b then 1+ε else -ε) else 1/2
  have hi : 0 ≤ q * prev i x := by
    apply mul_nonneg hq.le
    unfold prev
    split
    · rename_i h
      have hn : (⟨i.val+1,h⟩ : Fin d) ≠ i := by omega
      simp [x,hn]
    · simp
  have hu (k) : q * prev k x ≤ 1/2 := by
    have hh : prev k x ≤ 1+ε := by
      unfold prev
      split
      · simp only [LinearMap.proj_apply,x]
        split_ifs <;> linarith
      · simp only [LinearMap.zero_apply]; linarith
    have ht := mul_le_mul_of_nonneg_left hh hq.le
    have := mul_le_of_le_one_left he.le (show q ≤ 1 by linarith)
    unfold ε at *
    linarith
  refine ⟨x,?_,?_⟩
  · have ex : x i = if b then 1+ε else -ε := ite_eq_left rfl
    cases b <;> simp [limit,demand,ex] <;> linarith
  · rintro ⟨k,a⟩ hn
    have ht := hu k
    by_cases hk : k = i
    · subst k
      have ex : x i = if b then 1+ε else -ε := ite_eq_left rfl
      cases b <;> cases a <;> simp [limit,demand,ex] at hn ⊢ <;> linarith
    · have ex : x k = 1/2 := ite_eq_right hk
      cases a <;> simp [limit,demand,ex] <;> linarith

def side (q : ℝ) (b : Bool) (x : V d) : V (d+1) :=
  Fin.cons (if b then 1 - q * height x else q * height x) x

@[simp] theorem drop_side (b : Bool) (x : V d) : drop (side q b x) = x := by
  funext i
  change side q b x i.succ = x i
  simp [side]

@[simp] theorem side_zero (b : Bool) (x : V d) :
    side q b x 0 = if b then 1 - q * height x else q * height x := by simp [side]

theorem side_mem (hq : 0 < q) (hq' : q < 1/2) (b : Bool) {x : V d}
    (hx : x ∈ cube q d) : side q b x ∈ cube q (d+1) := by
  rw [mem_succ, drop_side, side_zero]
  cases b <;> simp [hx,(gap hq hq' hx).le]

theorem vector_ext {x y : V (d+1)} (h : x 0 = y 0) (e : drop x = drop y) : x = y :=
  funext (Fin.forall_fin_succ.mpr ⟨h,fun i => congrFun e i⟩)

theorem mix_side (b : Bool) (x y : V d) {s t : ℝ} (hst : s+t=1) :
    s • side q b x + t • side q b y = side q b (s • x + t • y) := by
  apply vector_ext
  · cases b <;> simp <;> linarith
  · simp

/-- A point lying over a fixed base point is on the complete vertical segment. -/
theorem vertical (hq : 0 < q) (hq' : q < 1/2) {x : V (d+1)}
    (hx : x ∈ cube q (d+1)) :
    x ∈ segment ℝ (side q false (drop x)) (side q true (drop x)) := by
  obtain ⟨h,h₁,h₂⟩ := mem_succ.mp hx
  have e := gap hq hq' h
  have hi : x 0 ∈ segment ℝ (q*height (drop x)) (1-q*height (drop x)) := by
    rw [segment_eq_Icc e.le]; exact ⟨h₁,h₂⟩
  obtain ⟨a,b,ha,hb,hab,eq⟩ := hi
  refine ⟨a,b,ha,hb,hab,vector_ext ?_ ?_⟩
  · simpa using eq
  · simp only [map_add,map_smul,drop_side,← add_smul,hab,one_smul]

/-- At an extreme point the new coordinate is at one of its bounds. -/
theorem endpoint {x : V (d+1)} (hx : x ∈ (cube q (d+1)).extremePoints ℝ)
    (hq : 0 < q) (hq' : q < 1/2) : ∃ b, x = side q b (drop x) := by
  obtain ⟨h,h₁,h₂⟩ := mem_succ.mp hx.1
  obtain ⟨a,b,ha,hb,hab,eq⟩ := vertical hq hq' hx.1
  rcases ha.eq_or_lt with he|ha
  · subst a
    simp at hab
    exact ⟨true, by simpa [hab] using eq.symm⟩
  rcases hb.eq_or_lt with he|hb
  · subst b
    simp at hab
    exact ⟨false, by simpa [hab] using eq.symm⟩
  exact ⟨false,(hx.2 (side_mem hq hq' false h) (side_mem hq hq' true h)
    ⟨a,b,ha,hb,hab,eq⟩).symm⟩
