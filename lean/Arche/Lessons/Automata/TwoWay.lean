import Mathlib

namespace Arche.Lessons.Automata.TwoWay

variable {α Q : Type} (δ : Q → α → Bool × Q)

-- Positions are one-based. Zero is a failed left exit.
def move (i : ℕ) (q : Q) (a : α) : ℕ × Q :=
  (if (δ q a).1 then i+1 else i-1, (δ q a).2)

inductive Run (w : List α) : ℕ → ℕ → Q → Q → Prop where
  | done (q) : Run w 0 (w.length+1) q q
  | step {n i q r} (pos : 0 < i) (h : i ≤ w.length)
      (rest : Run w n (move δ i q w[i-1]).1 (move δ i q w[i-1]).2 r) :
      Run w (n+1) i q r

def exits (w : List α) (i : ℕ) (q r : Q) := ∃ n, Run δ w n i q r

lemma unique {w : List α} {i n q r s} (h : Run δ w n i q r)
    (k : exits δ w i q s) : r = s := by
  induction h with
  | done q =>
    obtain ⟨_,hk⟩ := k
    cases hk with
    | done => rfl
    | step _ le => omega
  | step pos le rest ih =>
    obtain ⟨_,hk⟩ := k
    cases hk with
    | done => omega
    | step _ _ tail => exact ih ⟨_,tail⟩

-- A complete excursion in the prefix can be followed by any successful continuation.
lemma join {w : List α} {i n q r s} (a : α) (h : Run δ w n i q r)
    (k : exits δ (w ++ [a]) (w.length+1) r s) : exits δ (w ++ [a]) i q s := by
  induction h with
  | done => exact k
  | @step n i q r pos le rest ih =>
    obtain ⟨m,hm⟩ := ih k
    refine ⟨m+1,.step pos (by simp; omega) ?_⟩
    rw [List.getElem_append_left (by omega)]
    exact hm

-- Cut at the first arrival at the appended letter, retaining a fuel bound.
lemma cut (w : List α) (a : α) {i n q r} (h : Run δ (w ++ [a]) n i q r)
    (le : i ≤ w.length+1) :
    ∃ t m, exits δ w i q t ∧ m ≤ n ∧ Run δ (w ++ [a]) m (w.length+1) t r := by
  induction h with
  | done => simp at le
  | @step n i q r pos hi rest ih =>
    by_cases e : i = w.length+1
    · subst i
      exact ⟨q,n+1,⟨0,.done q⟩,le_rfl,.step pos hi rest⟩
    have lt : i ≤ w.length := by omega
    obtain ⟨t,m,⟨k,hk⟩,hm,tail⟩ := ih (by simp only [move]; split <;> omega)
    rw [List.getElem_append_left (by omega)] at hk
    exact ⟨t,m,⟨k+1,.step pos lt hk⟩,by omega,tail⟩

def same (u v : List α) := ∀ q r, exits δ u u.length q r ↔ exits δ v v.length q r

lemma transfer {u v : List α} (e : same δ u v) (a : α) {n q r}
    (h : Run δ (u ++ [a]) n (u.length+1) q r) :
    exits δ (v ++ [a]) (v.length+1) q r := by
  induction n using Nat.strong_induction_on generalizing q with
  | ind n ih =>
    generalize hi : u.length+1 = i at h
    cases h with
    | done => simp at hi
    | @step k i q r pos le rest =>
      subst i
      simp only [Nat.add_sub_cancel, List.getElem_concat_length, move] at rest
      by_cases dir : (δ q a).1 = true
      · rw [ite_eq_left dir] at rest
        generalize hj : u.length+1+1 = j at rest
        cases rest with
        | done =>
          refine ⟨1,.step (by omega) (by simp) ?_⟩
          simp [move,dir]
          simpa using Run.done (δ := δ) (w := v ++ [a]) (δ q a).2
        | step _ bound => simp at bound; omega
      · rw [ite_eq_right dir] at rest
        obtain ⟨t,m,hu,hm,tail⟩ := cut δ u a rest (by omega)
        obtain ⟨l,hl⟩ := (e _ _).mp hu
        obtain ⟨b,hb⟩ := join δ a hl (ih m (by omega) tail)
        refine ⟨b+1,.step (by omega) (by simp) ?_⟩
        simpa [move,dir] using hb

variable (start : Q)

noncomputable def entry (w : List α) (i : ℕ) (q : Q) : Option Q := by
  classical
  exact if h : ∃ r, exits δ w i q r then some h.choose else none

lemma spec (w : List α) (i : ℕ) (q r : Q) :
    entry δ w i q = some r ↔ exits δ w i q r := by
  unfold entry
  split
  next h =>
    simp only [Option.some.injEq]
    obtain ⟨_,ht⟩ := h.choose_spec
    exact ⟨fun e => e ▸ (show exits δ w i q h.choose from ⟨_,ht⟩), unique δ ht⟩
  next h => simp [show ¬ exits δ w i q r from fun x => h ⟨r,x⟩]

noncomputable def table (w : List α) : (Q → Option Q) × Option Q :=
  (entry δ w w.length, entry δ w 1 start)

lemma extend {u v : List α} (e : table δ start u = table δ start v) (a : α) :
    table δ start (u ++ [a]) = table δ start (v ++ [a]) := by
  have eq : same δ u v := by
    intro q r
    rw [← spec, ← spec, show entry δ u u.length = entry δ v v.length from congrArg Prod.fst e]
  have last : same δ (u ++ [a]) (v ++ [a]) := by
    intro q r
    simp only [List.length_append,List.length_singleton]
    exact ⟨fun ⟨_,h⟩ => transfer δ eq a h,
      fun ⟨_,h⟩ => transfer δ (fun x y => (eq x y).symm) a h⟩
  have first (w : List α) (r : Q) : exits δ (w ++ [a]) 1 start r ↔
      ∃ t, (table δ start w).2 = some t ∧ exits δ (w ++ [a]) (w ++ [a]).length t r := by
    simp only [table,spec,List.length_append,List.length_singleton]
    constructor
    · rintro ⟨_,h⟩
      obtain ⟨t,m,x,_,y⟩ := cut δ w a h (by omega)
      exact ⟨t,x,m,y⟩
    · rintro ⟨_,⟨_,h⟩,k⟩
      exact join δ a h k
  apply Prod.ext
  · funext q
    apply Option.ext
    intro r
    simp only [table,spec]
    exact last q r
  · apply Option.ext
    intro r
    change entry δ _ 1 start = some r ↔ entry δ _ 1 start = some r
    rw [spec,spec,first,first,e]
    exact exists_congr fun t => and_congr_right fun _ => last t r

def lang (F : Set Q) : Language α :=
  {w | w ≠ [] ∧ ∃ r ∈ F, exits δ w 1 start r}

/-- logic.automata.two-way.proof -/
theorem regular [Finite Q] (F : Set Q) : (lang δ start F).IsRegular := by
  classical
  let code := fun w : List α => if w = [] then none else some (table δ start w)
  have future (u v : List α) (e : code u = code v) :
      (lang δ start F).leftQuotient u = (lang δ start F).leftQuotient v := by
    by_cases hu : u = []
    · by_cases hv : v = []
      · rw [hu,hv]
      simp [code,hu,hv] at e
    by_cases hv : v = []
    · simp [code,hu,hv] at e
    simp [code,hu,hv] at e
    ext w
    have sameTable : table δ start (u ++ w) = table δ start (v ++ w) := by
      induction w using List.reverseRecOn with
      | nil => simpa
      | append_singleton w a ih =>
        rw [← List.append_assoc,← List.append_assoc]
        exact extend δ start ih a
    change (u ++ w ≠ [] ∧ ∃ r ∈ F, exits δ (u ++ w) 1 start r) ↔
      (v ++ w ≠ [] ∧ ∃ r ∈ F, exits δ (v ++ w) 1 start r)
    have ef : entry δ (u ++ w) 1 start = entry δ (v ++ w) 1 start :=
      congrArg Prod.snd sameTable
    simp [hu,hv,← spec,ef]
  apply Language.IsRegular.of_finite_range_leftQuotient
  let R := Set.range (lang δ start F).leftQuotient
  have inj : Function.Injective (fun x : R => code x.property.choose) := by
    intro x y he
    apply Subtype.ext
    exact x.property.choose_spec.symm.trans
      ((future _ _ he).trans y.property.choose_spec)
  exact Set.finite_coe_iff.mp (Finite.of_injective _ inj)

end Arche.Lessons.Automata.TwoWay
