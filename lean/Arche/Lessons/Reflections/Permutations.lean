import Mathlib
noncomputable section
namespace Arche.Lessons.Reflections.Permutations
open Finset
variable {n : ℕ}
abbrev V (n : ℕ) := Fin n → ℝ
def e (i : Fin n) : V n := fun k => if k = i then 1 else 0
def v (i : Fin n) : ℝ := n - (i.val : ℝ)
def dot (w u : V n) := ∑ k, w k * u k
lemma evalE (w : V n) (i : Fin n) : dot w (e i) = w i := by simp [dot,e]
lemma plus (w x y : V n) : dot w (x+y) = dot w x + dot w y := by
  simp [dot,mul_add,sum_add_distrib]
lemma minus (w x y : V n) : dot w (x-y) = dot w x - dot w y := by
  simp [dot,mul_sub,sum_sub_distrib]
lemma scale (w x : V n) (a : ℝ) : dot w (a • x) = a * dot w x := by
  simp [dot,mul_sum, mul_left_comm]
def c := (Real.sqrt 2)⁻¹
lemma cp : 0 < c := by unfold c; positivity
lemma cs : 2*c*c = 1 := by
  unfold c
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
def root (i j : Fin n) := c • (e i - e j)
def reflect (u x : V n) := x - (2*dot x u) • u

/-- grp.reflections.eg-permutations. The normalized transposition mirror. -/
theorem swap (i j : Fin n) (ne : i ≠ j) (x : V n) :
    dot (root i j) (root i j) = 1 ∧ reflect (root i j) x = x ∘ Equiv.swap i j := by
  constructor
  · rw [root,scale,minus,evalE,evalE]
    simp [e,ne,Ne.symm ne]
    nlinarith [cs]
  rw [reflect,root,scale,minus,evalE,evalE,smul_smul,
    show 2*(c*(x i-x j))*c = x i-x j by linear_combination (x i-x j)*cs]
  funext k
  by_cases a : k = i
  · subst k; simp [e,ne]
  by_cases b : k = j
  · subst k; simp [e,ne.symm]
  simp [e,a,b,Equiv.swap_apply_of_ne_of_ne a b]

lemma positive (i j : Fin n) : 0 < dot v (root i j) ↔ i < j := by
  rw [root,scale,minus,evalE,evalE,mul_pos_iff_of_pos_left cp,sub_pos]
  simp [v]
def permute (w : Equiv.Perm (Fin n)) (x : V n) := x ∘ w.symm
lemma imageRoot (w : Equiv.Perm (Fin n)) (i j : Fin n) :
    permute w (root i j) = root (w i) (w j) := by
  funext k
  simp [permute,root,e,Equiv.symm_apply_eq]

/-- grp.reflections.eg-permutations. The inversion sets agree pointwise. -/
theorem inversions (w : Equiv.Perm (Fin n)) :
    #{p : Fin n × Fin n | p.1 < p.2 ∧ dot v (permute w (root p.1 p.2)) < 0} =
    #{p : Fin n × Fin n | p.1 < p.2 ∧ w p.2 < w p.1} := by
  have neg (i j : Fin n) : dot v (root i j) < 0 ↔ j < i := by
    rw [root,scale,minus,evalE,evalE,← mul_zero c, mul_lt_mul_iff_right₀ cp,sub_neg]
    simp [v]
  simp only [imageRoot,neg]

-- Positive rays can be rescaled without changing their cone.
inductive Cone (D : Set (V n)) : V n → Prop
  | gen {x} : x ∈ D → Cone D x
  | add {x y} : Cone D x → Cone D y → Cone D (x+y)
  | mul {x} (a : ℝ) : 0 ≤ a → Cone D x → Cone D (a • x)
def simple (signed : Bool) : Set (V n) := {x |
  (∃ i j : Fin n, j.val = i.val+1 ∧ x = root i j) ∨
  (signed = true ∧ ∃ i : Fin n, i.val+1 = n ∧ x = e i)}

lemma telescope (s : Bool) (i j : Fin n) (lt : i < j) : Cone (simple s) (root i j) := by
  by_cases a : j.val = i.val+1
  · exact .gen (Or.inl ⟨i,j,a,rfl⟩)
  let k : Fin n := ⟨i.val+1,by omega⟩
  have d : k < j := by change i.val+1 < j.val; omega
  rw [show root i j = root i k + root k j by unfold root; module]
  exact .add (.gen (Or.inl ⟨i,k,rfl,rfl⟩)) (telescope s k j d)
termination_by j.val-i.val
decreasing_by omega

lemma short (i : Fin n) : Cone (simple true) (e i) := by
  by_cases a : i.val+1 = n
  · exact .gen (Or.inr ⟨rfl,i,a,rfl⟩)
  let j : Fin n := ⟨i.val+1,by omega⟩
  have eq : e i = c⁻¹ • root i j + e j := by rw [root,inv_smul_smul₀ cp.ne',sub_add_cancel]
  rw [eq]
  exact .add (.mul _ (inv_pos.mpr cp).le (telescope true i j (by exact Nat.lt_succ_self _))) (short j)
termination_by n-i.val
decreasing_by omega

lemma needed (s : Bool) (x : V n) (hx : x ∈ simple s) :
    ¬ Cone (simple s \ {x}) x := by
  obtain ⟨w,wx,others⟩ : ∃ w : V n, dot w x ≠ 0 ∧ ∀ y ∈ simple s, y ≠ x → dot w y = 0 := by
    rcases hx with ⟨i,j,a,rfl⟩|⟨_,i,a,rfl⟩
    · let w : V n := fun k => if k ≤ i then 1 else 0
      refine ⟨w,?_,?_⟩
      · rw [root,scale,minus,evalE,evalE]
        simp [w,show ¬ j ≤ i by omega,cp.ne']
      rintro y (⟨k,l,b,rfl⟩|⟨_,k,b,rfl⟩) ne
      · have d : k ≠ i := by intro h; subst k; exact ne (by rw [show l = j by omega])
        rw [root,scale,minus,evalE,evalE]
        unfold w
        split_ifs <;> first | omega | simp
      rw [evalE]; simp [w,show ¬ k ≤ i by omega]
    · refine ⟨fun _ => 1,by rw [evalE]; norm_num,?_⟩
      rintro y (⟨k,l,b,rfl⟩|⟨_,k,b,rfl⟩) ne
      · rw [root,scale,minus,evalE,evalE]; norm_num
      exact (ne (by rw [show k = i by omega])).elim
  have vanish (y) (hy : Cone (simple s \ {x}) y) : dot w y = 0 := by
    induction hy with
    | gen h => exact others _ h.1 h.2
    | add _ _ a b => rw [plus,a,b,zero_add]
    | mul _ _ _ a => rw [scale,a,mul_zero]
  exact fun h => wx (vanish x h)

-- Index the short rays by the diagonal, the differences above it and sums below it.
def signedRoot (p : Fin n × Fin n) : V n :=
  if p.1 < p.2 then root p.1 p.2 else if p.1 = p.2 then e p.1 else c • (e p.1 + e p.2)

/-- grp.reflections.eg-permutations. Generation and irredundancy in both systems. -/
theorem systems (n : ℕ) :
    (∀ i j : Fin n, i < j → 0 < dot v (root i j) ∧ Cone (simple false) (root i j)) ∧
    (∀ p : Fin n × Fin n, 0 < dot v (signedRoot p) ∧ Cone (simple true) (signedRoot p)) ∧
    (∀ s (x : V n), x ∈ simple s → ¬ Cone (simple s \ {x}) x) ∧
    Fintype.card ((Fin n → Bool) × Equiv.Perm (Fin n)) = 2^n * n.factorial ∧
    Fintype.card (Fin n × Fin n) = n^2 := by
  refine ⟨fun i j h => ⟨(positive i j).mpr h,telescope false i j h⟩,?_,needed,?_,?_⟩
  · rintro ⟨i,j⟩
    have pos (k : Fin n) : 0 < v k := sub_pos.mpr (by exact_mod_cast k.isLt)
    simp only [signedRoot]
    split_ifs with h d
    · exact ⟨(positive i j).mpr h,telescope true i j h⟩
    · exact ⟨by rw [evalE]; exact pos i,short i⟩
    exact ⟨by rw [scale,plus,evalE,evalE]; exact mul_pos cp (add_pos (pos i) (pos j)),
      .mul _ cp.le (.add (short i) (short j))⟩
  · simp [Fintype.card_perm]
  simp [sq]
lemma distinct : Function.Injective (signedRoot (n := n)) := by
  have coord (i j k : Fin n) : signedRoot (i,j) k ≠ 0 ↔ k = i ∨ k = j := by
    simp only [signedRoot]
    split_ifs <;> simp [root,e,cp.ne'] <;> (try split_ifs) <;> norm_num <;> grind
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  have a := (coord k l i).mp (by rw [← h]; exact (coord i j i).mpr (.inl rfl))
  have b := (coord k l j).mp (by rw [← h]; exact (coord i j j).mpr (.inr rfl))
  have d := (coord i j k).mp (by rw [h]; exact (coord k l k).mpr (.inl rfl))
  have f := (coord i j l).mp (by rw [h]; exact (coord k l l).mpr (.inr rfl))
  have diff (x y : Fin n) (lt : x < y) : signedRoot (x,y) ≠ signedRoot (y,x) := by
    intro eq
    have := congrFun eq y
    simp [signedRoot,lt,lt.not_gt,lt.ne',root,e] at this
    linarith [cp]
  grind

def IsMirror (s : Bool) (u : V n) :=
  dot u u = 1 ∧ ∃ w : Equiv.Perm (Fin n), ∀ i,
    (∀ x : V n, reflect u x i = x (w i)) ∨ (s = true ∧ ∀ x : V n, reflect u x i = -x (w i))
lemma row (u : V n) (i k : Fin n) :
    reflect u (e k) i = e i k - 2*u i*u k := by
  have d : dot (e k) u = u k := by simp [dot,e]
  simp [reflect,d,e,eq_comm,mul_comm,mul_left_comm]

lemma classify (s : Bool) (u : V n) (h : IsMirror s u) (pos : 0 < dot v u) :
    ∃ i j : Fin n, u = signedRoot (i,j) ∧ (s = true ∨ i < j) := by
  obtain ⟨unit,w,hw⟩ := h
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! a
    simp [dot,a] at unit
  let j := w i
  have r (k) : e i k - 2*u i*u k = e j k ∨
      s = true ∧ e i k - 2*u i*u k = -e j k := by
    simpa only [row,show e k (w i) = e j k by simp [j,e,eq_comm]] using (show reflect u (e k) i = e k (w i) ∨ (s = true ∧ reflect u (e k) i = -e k (w i)) from
      (hw i).imp (fun a => a _) (fun a => ⟨a.1,a.2 _⟩))
  have z (k) (a : k ≠ i) (b : k ≠ j) : u k = 0 := by
    have := r k
    simp [e,a,b,hi] at this
    tauto
  have orient (x : V n) (p : 0 < dot v x) (eq : u = x ∨ u = (-1 : ℝ) • x) : u = x := by
    rcases eq with eq|eq
    · exact eq
    rw [eq,scale] at pos; linarith
  by_cases same : i = j
  · have t := r i
    rw [← same] at t
    simp [e] at t
    have st : s = true := by by_contra hn; simp [hn] at t; nlinarith [sq_pos_of_ne_zero hi]
    have a : u i = 1 ∨ u i = -1 := by rcases t with t|t <;> apply or_iff_not_imp_left.mpr <;> intro hy <;> nlinarith [sq_pos_of_ne_zero hi, sq_pos_of_ne_zero (sub_ne_zero.mpr hy)]
    refine ⟨i,i,orient _ ((systems n).2.1 (i,i)).1 ?_,.inl st⟩
    simp only [signedRoot,lt_self_iff_false,ite_false,ite_true]
    rcases a with a|a
    · left; funext k; by_cases b : k = i <;> simp_all [e]
    right; funext k; by_cases b : k = i <;> simp_all [e]
  have t := r i
  simp [e,same] at t
  have a : u i = c ∨ u i = -c := by
    have eq : (u i-c)*(u i+c) = 0 := by rcases t with t|t <;> nlinarith [cs]
    simpa [sub_eq_zero,add_eq_zero_iff_eq_neg] using eq
  have b := r j
  simp [e,Ne.symm same] at b
  have expr : u = u i • e i + u j • e j := by
    funext k
    by_cases ki : k = i
    · subst k; simp [e,same]
    by_cases kj : k = j
    · subst k; simp [e,Ne.symm same]
    simp [e,ki,kj,z k ki kj]
  rcases b with b|⟨st,b⟩
  · have d : u j = -u i := by
      apply mul_left_cancel₀ hi
      rcases t with t|t <;> nlinarith
    rw [d] at expr
    rcases lt_or_gt_of_ne same with lt|lt
    · refine ⟨i,j,orient _ ((systems n).2.1 (i,j)).1 ?_,.inr lt⟩
      simp only [signedRoot,lt,ite_true,root]
      rcases a with a|a <;> rw [a] at expr
      · left; rw [expr]; module
      right; rw [expr]; module
    refine ⟨j,i,orient _ ((systems n).2.1 (j,i)).1 ?_,.inr lt⟩
    simp only [signedRoot,lt,ite_true,root]
    rcases a with a|a <;> rw [a] at expr
    · right; rw [expr]; module
    left; rw [expr]; module
  have d : u j = u i := by
    apply mul_left_cancel₀ hi
    rcases t with t|t <;> nlinarith
  rw [d,← smul_add] at expr
  have pick : ∃ p : Fin n × Fin n, signedRoot p = c • (e i + e j) := by
    rcases lt_or_gt_of_ne same with lt|lt
    · exact ⟨(j,i),by simp [signedRoot,lt.not_gt,Ne.symm same,add_comm]⟩
    exact ⟨(i,j),by simp [signedRoot,lt.not_gt,same]⟩
  obtain ⟨⟨k,l⟩,eq⟩ := pick
  refine ⟨k,l,orient _ ((systems n).2.1 (k,l)).1 ?_,.inl st⟩
  rw [eq]
  rcases a with a|a <;> rw [a] at expr
  · exact .inl expr
  right; rw [expr]; module
lemma valid (s : Bool) (i j : Fin n) (ok : s = true ∨ i < j) : IsMirror s (signedRoot (i,j)) := by
  simp only [signedRoot]
  split_ifs with lt same
  · exact ⟨(swap i j lt.ne 0).1,Equiv.swap i j,fun k => Or.inl (fun x => congrFun (swap i j lt.ne x).2 k)⟩
  · refine ⟨by rw [evalE]; simp [e],Equiv.refl _,?_⟩
    intro k
    by_cases h : k = i
    · subst k; right; refine ⟨ok.resolve_right lt,?_⟩
      intro x; rw [reflect,evalE]; simp [e]; ring
    left; intro x; rw [reflect,evalE]; simp [e,h]
  constructor
  · rw [scale,plus,evalE,evalE]
    simp [e,same,Ne.symm same]
    nlinarith [cs]
  refine ⟨Equiv.swap i j,?_⟩
  intro k
  have act (x : V n) : reflect (c • (e i + e j)) x = x - (x i+x j) • (e i + e j) := by
    rw [reflect,scale,plus,evalE,evalE,smul_smul,
      show 2*(c*(x i+x j))*c = x i+x j by linear_combination (x i+x j)*cs]
  by_cases a : k = i
  · subst k; right; refine ⟨ok.resolve_right lt,?_⟩; intro x; rw [act]; simp [e,same]
  by_cases b : k = j
  · subst k; right; refine ⟨ok.resolve_right lt,?_⟩; intro x; rw [act]; simp [e,Ne.symm same]
  left; intro x; rw [act]; simp [e,a,b,Equiv.swap_apply_of_ne_of_ne a b]

/-- grp.reflections.eg-permutations. Exact positive mirror lists, with unique indices. -/
theorem catalogue (s : Bool) (u : V n) :
    IsMirror s u ∧ 0 < dot v u ↔ ∃! p : Fin n × Fin n,
      u = signedRoot p ∧ (s = true ∨ p.1 < p.2) := by
  constructor
  · rintro ⟨h,pos⟩
    obtain ⟨i,j,e,d⟩ := classify s u h pos
    exact ⟨(i,j),⟨e,d⟩,fun p hp => distinct (hp.1.symm.trans e)⟩
  rintro ⟨⟨i,j⟩,⟨rfl,d⟩,_⟩
  exact ⟨valid s i j d,((systems n).2.1 (i,j)).1⟩
def action (p : (Fin n → Bool) × Equiv.Perm (Fin n)) (x : V n) : V n :=
  fun i => if p.1 i then -x (p.2 i) else x (p.2 i)

/-- grp.reflections.eg-permutations. Both counts are counts of distinct objects. -/
theorem counts (n : ℕ) :
    Nat.card (Set.range (action (n := n))) = 2^n*n.factorial ∧
    Nat.card (Set.range (signedRoot (n := n))) = n^2 := by
  have inj : Function.Injective (action (n := n)) := by
    rintro ⟨s,w⟩ ⟨t,r⟩ eq
    have st : s = t := by
      funext i
      have h := congrFun (congrFun eq (fun _ => 1)) i
      cases a : s i <;> cases b : t i <;> first | rfl | norm_num [action,a,b] at h
    subst t
    have wr : w = r := by
      apply Equiv.ext; intro i
      have h := congrFun (congrFun eq (e (w i))) i
      cases a : s i <;> simp [action,a,e] at h <;> exact h.symm
    rw [wr]
  rw [← Nat.card_congr (Equiv.ofInjective _ inj),
    ← Nat.card_congr (Equiv.ofInjective _ (distinct (n := n)))]
  simp [Nat.card_eq_fintype_card,Fintype.card_perm,sq]
end Arche.Lessons.Reflections.Permutations
