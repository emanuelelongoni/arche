import Mathlib
namespace Arche.Lessons.ProjectivePlanes.Completion
variable {P L : Type*} (I : P → L → Prop)
def Join := ∀ p q, p ≠ q → ∃! l, I p l ∧ I q l
def Dis (l m : L) := ∀ p, I p l → ¬ I p m
def Par (l m : L) := l = m ∨ Dis I l m
def Play := ∀ l p, ¬ I p l → ∃! m, I p m ∧ Dis I m l
def Tri (a b c : P) := ∀ l, I a l → I b l → ¬ I c l

lemma sym {l m : L} : Par I l m → Par I m l := by
  rintro (e|d)
  · exact Or.inl e.symm
  exact Or.inr fun p b a => d p a b

variable {I} (h : Play I)
include h in
lemma trans {l m k : L} (a : Par I l m) (b : Par I m k) : Par I l k := by
  rcases a with rfl|a
  · exact b
  rcases b with rfl|b
  · exact Or.inr a
  by_cases e : l = k
  · exact Or.inl e
  exact Or.inr fun p x y => e ((h m p (a p x)).unique ⟨x,a⟩ ⟨y,fun q z w => b q w z⟩)

def dirs (h : Play I) : Setoid L where
  r := Par I
  iseqv := ⟨fun _ => Or.inl rfl,sym I,trans h⟩

abbrev D (h : Play I) := Quotient (dirs h)
def dir (h : Play I) (l : L) : D h := Quotient.mk _ l
def inc (h : Play I) : P ⊕ D h → Option L → Prop
  | .inl p, some l => I p l
  | .inr d, some l => dir h l = d
  | .inl _, none => False
  | .inr _, none => True

lemma through (p : P) (d : D h) : ∃! l, I p l ∧ dir h l = d := by
  induction d using Quotient.inductionOn with
  | _ m =>
    by_cases pm : I p m
    · refine ⟨m,⟨pm,rfl⟩,fun l hl => ?_⟩
      exact (show Par I l m from Quotient.exact hl.2).resolve_right (fun u => u p hl.1 pm)
    obtain ⟨l,⟨pl,dl⟩,u⟩ := h m p pm
    refine ⟨l,⟨pl,Quotient.sound (show Par I l m from Or.inr dl)⟩,fun k hk =>
      u k ⟨hk.1,?_⟩⟩
    exact (show Par I k m from Quotient.exact hk.2).resolve_left (by rintro rfl; exact pm hk.1)

variable (j : Join I)
include j in
lemma joins : Join (inc h) := by
  intro p q ne
  cases p <;> cases q
  case inl.inl p q =>
    obtain ⟨l,w,u⟩ := j p q (by grind)
    refine ⟨some l,w,?_⟩
    rintro (_|k) hk
    · exact False.elim hk.1
    exact congrArg some (u k hk)
  case inl.inr p d =>
    obtain ⟨l,w,u⟩ := through h p d
    refine ⟨some l,w,?_⟩
    rintro (_|k) hk
    · exact False.elim hk.1
    exact congrArg some (u k hk)
  case inr.inl d p =>
    obtain ⟨l,w,u⟩ := through h p d
    refine ⟨some l,w.symm,?_⟩
    rintro (_|k) hk
    · exact False.elim hk.2
    exact congrArg some (u k hk.symm)
  case inr.inr d e =>
    refine ⟨none,⟨trivial,trivial⟩,?_⟩
    rintro (_|k) hk
    · rfl
    simp [inc] at hk
    grind

include j in
lemma meets : Join (fun l p => inc h p l) := by
  intro l m ne
  cases l <;> cases m
  case none.none => contradiction
  case none.some m =>
    refine ⟨.inr (dir h m),⟨trivial,rfl⟩,?_⟩
    rintro (p|d) w <;> simp [inc] at *; grind
  case some.none l =>
    refine ⟨.inr (dir h l),⟨rfl,trivial⟩,?_⟩
    rintro (p|d) w <;> simp [inc] at *; grind
  case some.some l m =>
    have lm : l ≠ m := by grind
    by_cases e : dir h l = dir h m
    · have dis := (show Par I l m from Quotient.exact e).resolve_left lm
      refine ⟨.inr (dir h m),⟨e,rfl⟩,?_⟩
      rintro (p|d) w
      · exact False.elim (dis p w.1 w.2)
      exact congrArg Sum.inr (Eq.symm w.2)
    have nd : ¬ Dis I l m := fun a => e (Quotient.sound (show Par I l m from Or.inr a))
    unfold Dis at nd
    push Not at nd
    obtain ⟨p,x,y⟩ := nd
    refine ⟨.inl p,⟨x,y⟩,?_⟩
    rintro (q|d) w
    · apply congrArg Sum.inl
      by_contra nq
      exact lm ((j q p nq).unique ⟨w.1,x⟩ ⟨w.2,y⟩)
    exact False.elim (e (Eq.trans w.1 (Eq.symm w.2)))

include j in
/-- geo.projective.completion.proof. The quotient indexes the points at infinity. -/
theorem certificate (a b c : P) (ab : a ≠ b) (bc : b ≠ c) (_ac : a ≠ c)
    (abc : Tri I a b c) :
    Equivalence (Par I) ∧ Join (inc h) ∧ Join (fun l p => inc h p l) ∧
    ∃ d : P, a ≠ d ∧ b ≠ d ∧ c ≠ d ∧
      Tri (inc h) (.inl a) (.inl b) (.inl c) ∧ Tri (inc h) (.inl a) (.inl b) (.inl d) ∧
      Tri (inc h) (.inl b) (.inl c) (.inl d) ∧ Tri (inc h) (.inl a) (.inl c) (.inl d) := by
  refine ⟨(dirs h).iseqv,joins h j,meets h j,?_⟩
  obtain ⟨l,⟨al,bl⟩,ul⟩ := j a b ab
  obtain ⟨m,⟨bm,cm⟩,um⟩ := j b c bc
  obtain ⟨r,⟨cr,rl⟩,_⟩ := h l c (abc l al bl)
  obtain ⟨s,⟨as',sm⟩,_⟩ := h m a (fun am => abc m am bm cm)
  have nd : ¬ Dis I r s := by
    intro ds
    have lm := trans h (sym I (Or.inr rl)) (trans h (Or.inr ds) (Or.inr sm))
    exact abc m ((lm.resolve_right (fun k => k b bl bm)) ▸ al) bm cm
  unfold Dis at nd
  push Not at nd
  obtain ⟨d,dr,ds⟩ := nd
  have dl := rl d dr
  have dm := sm d ds
  have cd : c ≠ d := by rintro rfl; contradiction
  refine ⟨d,fun e => dl (e ▸ al),fun e => dl (e ▸ bl),cd,?_,?_,?_,?_⟩
  · rintro (_|k) x y z
    · exact x
    exact abc k x y z
  · rintro (_|k) x y z
    · exact x
    exact dl (ul k ⟨x,y⟩ ▸ (show I d k from z))
  · rintro (_|k) x y z
    · exact x
    exact dm (um k ⟨x,y⟩ ▸ (show I d k from z))
  · rintro (_|k) x y z
    · exact x
    have kr := (j c d cd).unique (y₁ := k) (y₂ := r) ⟨y,z⟩ ⟨cr,dr⟩
    exact rl a (kr ▸ (show I a k from x)) al
end Arche.Lessons.ProjectivePlanes.Completion
