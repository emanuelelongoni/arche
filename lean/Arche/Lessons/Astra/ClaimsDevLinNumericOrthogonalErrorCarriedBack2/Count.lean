import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinNumericOrthogonalErrorCarriedBack2.Count

abbrev Idx := Fin 6
abbrev Mat := Matrix Idx Idx ℝ
abbrev Place := Idx × Idx

/-- A target (i,j) below the diagonal is cleared by rotating rows j and i. -/
def Turn (A B : Mat) (p : Place) : Prop :=
  p.2 < p.1 ∧ ∃ c s : ℝ, c^2 + s^2 = 1 ∧
    (∀ k, B p.2 k = c * A p.2 k + s * A p.1 k) ∧
    (∀ k, B p.1 k = c * A p.1 k - s * A p.2 k) ∧
    (∀ i, i ≠ p.2 → i ≠ p.1 → ∀ k, B i k = A i k) ∧
    B p.1 p.2 = 0

lemma coefficients (a b : ℝ) : ∃ c s : ℝ, c^2+s^2 = 1 ∧ c*b-s*a = 0 := by
  by_cases hb : b = 0
  · exact ⟨1,0,by simp [hb]⟩
  let r := Real.sqrt (a^2+b^2)
  have pos : 0 < a^2+b^2 := by positivity
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr pos).ne'
  refine ⟨a/r,b/r,?_,?_⟩
  · rw [div_pow,div_pow,← add_div,show r^2 = a^2+b^2 from Real.sq_sqrt pos.le,
      div_self pos.ne']
  · field_simp
    ring

lemma turn (A : Mat) (p : Place) (h : p.2 < p.1) : ∃ B, Turn A B p := by
  obtain ⟨c,s,unit,zero⟩ := coefficients (A p.2 p.2) (A p.1 p.2)
  let B : Mat := Matrix.of fun i k =>
    if i = p.2 then c * A p.2 k + s * A p.1 k
    else if i = p.1 then c * A p.1 k - s * A p.2 k else A i k
  exact ⟨B,h,c,s,unit,by simp [B],by simp [B,h.ne'],by
    intro i hi hj k; simp [B,hi,hj],by simp [B,h.ne',zero]⟩

def Zeros (A : Mat) (done : List Place) := ∀ p ∈ done, A p.1 p.2 = 0

/-- When a marked zero is in either rotating row, require both rows
to have a marked zero in that column. -/
def safe : List Place → List Place → Bool
  | _, [] => true
  | done, p :: rest =>
    decide (p.2 < p.1) &&
    done.all (fun q => decide (q.1 = p.2 ∨ q.1 = p.1 →
      (p.2,q.2) ∈ done ∧ (p.1,q.2) ∈ done)) &&
    safe (p :: done) rest

/-- Each turn preserves the full list of established zeros and adds its own. -/
inductive Run : List Place → Mat → List Place → Mat → Prop
  | stop {done A} : Zeros A done → Run done A [] A
  | next {done A p rest B C} : Zeros A done → Turn A B p →
      Run (p :: done) B rest C → Run done A (p :: rest) C

lemma execute (plan done : List Place) (h : safe done plan = true)
    (A : Mat) (hz : Zeros A done) :
    ∃ B, Run done A plan B ∧ Zeros B (plan ++ done) := by
  induction plan generalizing done A with
  | nil => exact ⟨A,.stop hz,hz⟩
  | cons p rest ih =>
    simp only [safe,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    obtain ⟨B,hb⟩ := turn A p h.1.1
    have z : Zeros B (p :: done) := by
      obtain ⟨_,c,s,_,top,bot,other,zero⟩ := hb
      intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact zero
      by_cases he : q.1 = p.2 ∨ q.1 = p.1
      · obtain ⟨a,b⟩ := h.1.2 q hq he
        have ha : A p.2 q.2 = 0 := hz _ a
        have hc : A p.1 q.2 = 0 := hz _ b
        rcases he with e|e
        · rw [e,top,ha,hc]; ring
        · rw [e,bot,ha,hc]; ring
      · rw [other _ (fun e => he (.inl e)) (fun e => he (.inr e)),hz q hq]
    obtain ⟨C,run,final⟩ := ih (p::done) h.2 B z
    refine ⟨C,.next hz hb run,fun q hq => final q ?_⟩
    simp only [List.mem_append,List.mem_cons] at hq ⊢
    tauto

def full : List Place :=
  [(1,0),(2,0),(3,0),(4,0),(5,0),
   (2,1),(3,1),(4,1),(5,1),
   (3,2),(4,2),(5,2),
   (4,3),(5,3),
   (5,4)]

def band : List Place := [(1,0),(2,1),(3,2),(4,3),(5,4)]
def initial : List Place :=
  [(2,0),(3,0),(4,0),(5,0),(3,1),(4,1),(5,1),(4,2),(5,2),(5,3)]

def Enough (A : Mat) (done : List Place) (n : ℕ) :=
  ∃ (plan : List Place) (B : Mat), plan.length = n ∧ Run done A plan B ∧
    ∀ i j, j < i → B i j = 0

theorem how_many_rotations (A : Mat) :
    Enough A [] 15 ∧
    ((∀ i j : Idx, j.val + 1 < i.val → A i j = 0) → Enough A initial 5) := by
  constructor
  · obtain ⟨B,run,h⟩ := execute full [] (by decide) A (by simp [Zeros])
    have cover : ∀ i j : Idx, j < i → (i,j) ∈ full ++ [] := by decide
    exact ⟨full,B,rfl,run,fun i j hji => h (i,j) (cover i j hji)⟩
  · intro ha
    have hi : ∀ p ∈ initial, p.2.val + 1 < p.1.val := by decide
    obtain ⟨B,run,h⟩ := execute band initial (by decide) A (fun p hp => ha _ _ (hi p hp))
    have cover : ∀ i j : Idx, j < i → (i,j) ∈ band ++ initial := by decide
    exact ⟨band,B,rfl,run,fun i j hji => h (i,j) (cover i j hji)⟩

end Arche.Lessons.Astra.ClaimsDevLinNumericOrthogonalErrorCarriedBack2.Count
