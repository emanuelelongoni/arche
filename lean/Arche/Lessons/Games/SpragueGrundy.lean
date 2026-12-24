import Mathlib

namespace Arche.Lessons.Games.SpragueGrundy

variable {X : Type*} {M : X → X → Prop}

-- Normal play: a winning strategy chooses a successor defeating every reply.
noncomputable def win (w : WellFounded M) : X → Prop :=
  w.fix fun x rec => ∃ y, ∃ h : M y x, ¬ rec y h

lemma rule (w : WellFounded M) (x : X) :
    win w x ↔ ∃ y, M y x ∧ ¬ win w y := by
  unfold win
  rw [WellFounded.fix_eq]
  constructor <;> rintro ⟨y,h,n⟩ <;> exact ⟨y,h,n⟩

lemma classify (w : WellFounded M) (cold : X → Prop)
    (avoid : ∀ x, cold x → ∀ y, M y x → ¬ cold y)
    (reach : ∀ x, ¬ cold x → ∃ y, M y x ∧ cold y)
    (x : X) : win w x ↔ ¬ cold x := by
  induction x using w.induction with
  | h x ih =>
    rw [rule]
    constructor
    · rintro ⟨y,h,n⟩ c
      exact n ((ih y h).mpr (avoid x c y h))
    · intro n
      obtain ⟨y,h,c⟩ := reach x n
      exact ⟨y,h,fun u => (ih y h).mp u c⟩

noncomputable def g (w : WellFounded M) : X → ℕ :=
  w.fix fun x rec => sInf {n : ℕ | ¬ ∃ y, ∃ h : M y x, rec y h = n}

def finiteMoves (M : X → X → Prop) := ∀ x, {y | M y x}.Finite

lemma mex (w : WellFounded M) (f : finiteMoves M) (x : X) :
    (∀ y, M y x → g w y ≠ g w x) ∧
    ∀ n < g w x, ∃ y, M y x ∧ g w y = n := by
  classical
  let S := {n : ℕ | ¬ ∃ y, M y x ∧ g w y = n}
  have eq : g w x = sInf S := by
    conv => lhs; unfold g; rw [WellFounded.fix_eq]
    congr 1
    ext n
    change (¬ ∃ y, ∃ _ : M y x, g w y = n) ↔ _
    simp [S]
  obtain ⟨b,hb⟩ := ((f x).image (g w)).bddAbove
  have ne : S.Nonempty := by
    refine ⟨b+1,?_⟩
    rintro ⟨y,h,e⟩
    exact Nat.not_succ_le_self b (hb ⟨y,h,e⟩)
  rw [eq]
  constructor
  · exact fun y h e => (Nat.sInf_mem ne : sInf S ∈ S) ⟨y,h,e⟩
  · intro n lt
    by_contra hn
    exact lt.not_ge (Nat.sInf_le (show n ∈ S from hn))

lemma identify (w : WellFounded M) (f : finiteMoves M) (x : X) (k : ℕ)
    (miss : ∀ y, M y x → g w y ≠ k)
    (hit : ∀ n < k, ∃ y, M y x ∧ g w y = n) : g w x = k := by
  obtain ⟨a,b⟩ := mex w f x
  rcases lt_trichotomy (g w x) k with h|h|h
  · obtain ⟨y,m,e⟩ := hit _ h
    exact (a y m e).elim
  · exact h
  · obtain ⟨y,m,e⟩ := b _ h
    exact (miss y m e).elim

variable {Y : Type*} {N : Y → Y → Prop}

def sumMove (M : X → X → Prop) (N : Y → Y → Prop) (q p : X × Y) :=
  M q.1 p.1 ∧ q.2 = p.2 ∨ q.1 = p.1 ∧ N q.2 p.2

lemma ends (w : WellFounded M) (v : WellFounded N) : WellFounded (sumMove M N) := by
  apply Subrelation.wf _ (Prod.lex ⟨M,w⟩ ⟨N,v⟩).wf
  rintro ⟨a,b⟩ ⟨x,y⟩ (⟨h,rfl⟩|⟨rfl,h⟩)
  · exact Prod.Lex.left _ _ h
  · exact Prod.Lex.right _ h

lemma finiteSum (f : finiteMoves M) (d : finiteMoves N) : finiteMoves (sumMove M N) := by
  rintro ⟨x,y⟩
  exact ((f x).prod (Set.finite_singleton y)).union ((Set.finite_singleton x).prod (d y))

lemma outcome (w : WellFounded M) (f : finiteMoves M) (x : X) :
    win w x ↔ g w x ≠ 0 := by
  apply classify w (fun z => g w z = 0)
  · intro z e y h
    exact e ▸ (mex w f z).1 y h
  · intro z h
    exact (mex w f z).2 0 (Nat.pos_of_ne_zero h)

lemma heap (a : ℕ) : g Nat.lt_wfRel.wf a = a := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    apply identify _ (fun x => Set.finite_Iio x)
    · exact fun y h => by rw [ih y h]; exact Nat.ne_of_lt h
    · exact fun n h => ⟨n,h,ih n h⟩

lemma digit (a b c : ℕ) (lt : c < a ^^^ b) :
    c ^^^ b < a ∨ c ^^^ a < b := by
  let d := c ^^^ (a ^^^ b)
  obtain ⟨i,hi,top⟩ := Nat.exists_most_significant_bit
    (show d ≠ 0 from Nat.xor_ne_zero_iff.mpr lt.ne)
  have lower (x : ℕ) (h : x.testBit i = true) : x ^^^ d < x := by
    apply Nat.lt_of_testBit i _ h
    · intro j hj
      simp [Nat.testBit_xor,top j hj]
    · simp [Nat.testBit_xor,h,hi]
  have zero : c.testBit i = false := by
    by_contra! h
    have e := lower c (by simpa using h)
    simp [d] at e
    omega
  unfold d at hi
  rw [Nat.testBit_xor,zero,Nat.testBit_xor] at hi
  by_cases h : a.testBit i = true
  · left
    have e : a ^^^ d = c ^^^ b := by
      unfold d
      rw [← Nat.xor_assoc,Nat.xor_comm a c,Nat.xor_assoc,Nat.xor_xor_cancel_left]
    exact e ▸ lower a h
  · right
    have e : b ^^^ d = c ^^^ a := by
      unfold d
      rw [Nat.xor_comm a b,← Nat.xor_assoc,Nat.xor_comm b c,Nat.xor_assoc,Nat.xor_xor_cancel_left]
    exact e ▸ lower b (by simpa [h] using hi)

lemma addition (w : WellFounded M) (v : WellFounded N)
    (f : finiteMoves M) (d : finiteMoves N) (p : X × Y) :
    g (ends w v) p = g w p.1 ^^^ g v p.2 := by
  induction p using (ends w v).induction with
  | h p ih =>
    apply identify _ (finiteSum f d)
    · intro q h
      rw [ih q h]
      rcases h with ⟨m,e⟩|⟨e,m⟩
      · rw [e]
        intro eq
        exact (mex w f p.1).1 _ m (by simpa using congrArg (· ^^^ g v p.2) eq)
      · rw [e]
        intro eq
        exact (mex v d p.2).1 _ m (by simpa using congrArg (g w p.1 ^^^ ·) eq)
    · intro c lt
      rcases digit _ _ _ lt with l|r
      · obtain ⟨x,m,e⟩ := (mex w f p.1).2 _ l
        have h : sumMove M N (x,p.2) p := .inl ⟨m,rfl⟩
        exact ⟨_,h,by rw [ih _ h]; simp [e]⟩
      · obtain ⟨y,m,e⟩ := (mex v d p.2).2 _ r
        have h : sumMove M N (p.1,y) p := .inr ⟨rfl,m⟩
        exact ⟨_,h,by rw [ih _ h]; simp [e,Nat.xor_comm (g w p.1)]⟩

/-- comb.games.sprague-grundy.proof -/
theorem cert (w : WellFounded M) (v : WellFounded N)
    (f : finiteMoves M) (d : finiteMoves N) (x : X) (y : Y) (a : ℕ) :
    (win w x ↔ g w x ≠ 0) ∧ g Nat.lt_wfRel.wf a = a ∧
    g (ends w v) (x,y) = g w x ^^^ g v y :=
  ⟨outcome w f x,heap a,addition w v f d _⟩

end Arche.Lessons.Games.SpragueGrundy
