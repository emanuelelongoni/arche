import Arche.Lessons.First.W1Sentences.Values

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevLogicSentencesValuesFourCards2.Courses
noncomputable section

open Arche.Lessons.First.W1Sentences.Values
open PForm
variable {n : ℕ}

abbrev Row (n : ℕ) := Fin n → Bool
abbrev Path (n : ℕ) := List (Fin n × Bool)
abbrev Order (n : ℕ) := Path n → Fin n

/-- Answers are stored most recent first. The next question may even
depend on the previous answers. -/
def trace (q : Order n) (x : Row n) : ℕ → Path n
| 0 => []
| k+1 => let h := trace q x k
         (q h,x (q h)) :: h

def fits (x : Row n) (p : Path n) := ∀ a ∈ p, x a.1 = a.2
def complete (q : Order n) := ∀ x i, (i,x i) ∈ trace q x n
def settled (F : Row n → Bool) (p : Path n) :=
  ∀ x y, fits x p → fits y p → F x = F y

variable (q : Order n) (F : Row n → Bool)

lemma own (x : Row n) (k : ℕ) : fits x (trace q x k) := by
  induction k with
  | zero => simp [fits,trace]
  | succ k ih => simpa [fits,trace] using ih

lemma replay {x y : Row n} {k : ℕ} (h : fits y (trace q x k)) :
    ∀ j ≤ k, trace q y j = trace q x j := by
  induction k with
  | zero => simp [trace]
  | succ k ih =>
    have h' : fits y (trace q x k) := fun a ha => h a (by simp [trace,ha])
    have b : y (q (trace q x k)) = x (q (trace q x k)) := h _ (List.mem_cons_self)
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with rfl|lt
    · simp only [trace,ih h' k le_rfl,b]
    exact ih h' j (by omega)

variable (all : complete q)
include all

lemma done (x : Row n) : ∃ k, settled F (trace q x k) := by
  refine ⟨n,fun y z hy hz => congrArg F (funext fun i => ?_)⟩
  exact (hy _ (all x i)).trans (hz _ (all x i)).symm

open scoped Classical
noncomputable def stop (all : complete q) (x : Row n) := Nat.find (done q F all x)
noncomputable def course (all : complete q) (x : Row n) := trace q x (stop q F all x)

lemma same {x y : Row n} (h : fits y (course q F all x)) :
    course q F all y = course q F all x ∧ F y = F x := by
  have hx : settled F (course q F all x) := Nat.find_spec (done q F all x)
  have hy : settled F (course q F all y) := Nat.find_spec (done q F all y)
  have r := replay q (x:=x) (k:=stop q F all x) h
  have le : stop q F all y ≤ stop q F all x :=
    Nat.find_min' (done q F all y) (by rw [r _ le_rfl]; exact hx)
  have ge : stop q F all x ≤ stop q F all y :=
    Nat.find_min' (done q F all x) (by rw [← r _ le]; exact hy)
  refine ⟨?_,hx y x h (own q x _)⟩
  unfold course
  rw [le.antisymm ge,r _ le_rfl]

theorem partition (x : Row n) :
    ∃! p, (∃ y, course q F all y = p) ∧ fits x p := by
  refine ⟨course q F all x,⟨⟨x,rfl⟩,own q x _⟩,?_⟩
  rintro _ ⟨⟨y,rfl⟩,h⟩
  exact (same q F all h).1.symm

omit all in
lemma length_trace (x : Row n) (k : ℕ) : (trace q x k).length = k := by
  induction k <;> simp_all [trace]

def literal (a : Fin n × Bool) : PForm :=
  if a.2 then var a.1 else (var a.1).not

def clause : Path n → PForm
| [] => bot
| [a] => literal a
| a :: b :: t => (literal a).and (clause (b::t))

omit all in
lemma clause_spec (p : Path n) (hp : p ≠ []) (v : ℕ → Bool) :
    Basic n (clause p) ∧ ((clause p).value v = true ↔ fits (fun i => v i) p) := by
  have l (a : Fin n × Bool) : Basic n (literal a) ∧
      ((literal a).value v = true ↔ v a.1 = a.2) := by
    rcases a with ⟨i,b⟩
    cases b
    · exact ⟨.not (.var i.isLt),value_not⟩
    · exact ⟨.var i.isLt,Iff.rfl⟩
  induction p with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil => simpa [clause,fits] using l a
    | cons b t =>
      obtain ⟨basic,hb⟩ := ih (by simp)
      rw [clause]
      refine ⟨.and (l a).1 basic,?_⟩
      rw [value_and,(l a).2,hb]
      simp [fits]

noncomputable def yes (all : complete q) : List (Path n) :=
  ((Finset.univ.filter (fun x => F x = true)).image (course q F all)).toList

lemma yes_iff (p : Path n) :
    p ∈ yes q F all ↔ ∃ x, F x = true ∧ course q F all x = p := by
  simp [yes]

theorem certificate :
    (∀ x, ∃! p, (∃ y, course q F all y = p) ∧ fits x p) ∧
    (∀ x, settled F (course q F all x) ∧
      ∀ j < stop q F all x, ¬ settled F (trace q x j)) ∧
    ∀ x y, F x = false → F y = true →
      ∃ a t, yes q F all = a :: t ∧
        (∀ p ∈ a :: t, p ≠ []) ∧
        Basic n (disj (clause a) (t.map clause)) ∧
        ∀ v : ℕ → Bool, (disj (clause a) (t.map clause)).value v = F (fun i => v i) := by
  refine ⟨partition q F all, fun x => ⟨Nat.find_spec (done q F all x),
    fun _ hj => Nat.find_min (done q F all x) hj⟩,?_⟩
  intro x y hx hy
  have ym := (yes_iff q F all _).mpr ⟨y,hy,rfl⟩
  cases h : yes q F all with
  | nil => simp [h] at ym
  | cons a t =>
    have ne (p) (hp : p ∈ a :: t) : p ≠ [] := by
      rw [← h,yes_iff] at hp
      obtain ⟨z,_,rfl⟩ := hp
      have s : settled F (course q F all z) := Nat.find_spec (done q F all z)
      intro e
      rw [e] at s
      have := s x y (by simp [fits]) (by simp [fits])
      simp [hx,hy] at this
    refine ⟨a,t,rfl,ne,basic_disj _ _ ?_,?_⟩
    · intro A hA
      rw [← List.map_cons,List.mem_map] at hA
      obtain ⟨p,hp,rfl⟩ := hA
      exact (clause_spec p (ne p hp) (fun _ => false)).1
    · intro v
      let z : Row n := fun i => v i
      rw [Bool.eq_iff_iff,value_disj,← List.map_cons]
      constructor
      · rintro ⟨A,hA,hv⟩
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hA
        have fit : fits z p := (clause_spec p (ne p hp) v).2.mp hv
        rw [← h,yes_iff] at hp
        obtain ⟨w,hw,rfl⟩ := hp
        exact (same q F all fit).2.trans hw
      · intro hz
        have hp : course q F all z ∈ a :: t := h ▸ (yes_iff q F all _).mpr ⟨z,hz,rfl⟩
        exact ⟨_,List.mem_map.mpr ⟨_,hp,rfl⟩,(clause_spec _ (ne _ hp) v).2.mpr (own q z _)⟩

/-- In particular, every ordinary ordering of the variables qualifies.
The fallback is never used in the first n questions. -/
def fixed (hn : 0 < n) (σ : Equiv.Perm (Fin n)) (p : Path n) :=
  if h : p.length < n then σ ⟨p.length,h⟩ else ⟨0,hn⟩

omit all in
theorem complete_fixed (hn : 0 < n) (σ : Equiv.Perm (Fin n)) : complete (fixed hn σ) := by
  intro x i
  obtain ⟨j,rfl⟩ := σ.surjective i
  suffices ∀ k : ℕ, j.val < k → (σ j,x (σ j)) ∈ trace (fixed hn σ) x k from this n j.isLt
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro jk
    rw [trace,List.mem_cons]
    by_cases h : j.val < k
    · exact Or.inr (ih h)
    left
    have e : k = j.val := by omega
    subst k
    simp [fixed,length_trace,j.isLt]

/-- A table depending only on the first input stops after one answer. -/
example (x : Row 2) :
    stop (fixed (by decide : 0 < 2) 1) (fun y => y 0)
      (complete_fixed (by decide) 1) x = 1 := by
  unfold stop
  rw [Nat.find_eq_iff]
  constructor
  · intro y z hy hz
    exact (hy _ List.mem_cons_self).trans (hz _ List.mem_cons_self).symm
  · intro k hk
    have : k = 0 := by omega
    subst k
    intro h
    exact Bool.false_ne_true (h (fun _ => false) (fun _ => true) (by simp [fits,trace]) (by simp [fits,trace]))

end
end Arche.Lessons.Astra.ClaimsDevLogicSentencesValuesFourCards2.Courses
