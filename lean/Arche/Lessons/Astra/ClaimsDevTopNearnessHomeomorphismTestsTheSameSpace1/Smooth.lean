import Arche.Lessons.Astra.ClaimsDevTopNearnessHomeomorphismTestsTheSameSpace1.Shared

namespace Arche.Lessons.Astra.ClaimsDevTopNearnessHomeomorphismTestsTheSameSpace1.Smooth

open Shared
open scoped unitInterval

variable {X : Type} [TopologicalSpace X] {G H : Graph}

private def pick (p : List (ℕ × Bool)) (i : ℕ) : ℕ × Bool := p[i]?.getD (0,false)

private def orig (G H : Graph) (p : List (ℕ × Bool)) (d : Dart H) : ℕ :=
  let a := pick p d.1.val
  let e := G[a.1]?.getD (0,0)
  if xor a.2 d.2 then e.2 else e.1

/-- Entry i of p gives the old index of new edge i and whether to reverse it.
Only the equality pattern of the endpoints matters, not their names. -/
def valid (G H : Graph) (p : List (ℕ × Bool)) : Bool :=
  decide (G.length = H.length ∧ p.length = H.length ∧
    (∀ i : Edge H, (pick p i.val).1 < G.length) ∧
    (∀ i j : Edge H, (pick p i.val).1 = (pick p j.val).1 → i = j) ∧
    (∀ d e : Dart H, orig G H p d = orig G H p e ↔ tag H d = tag H e))

def can (r v s : ℕ) (T : Graph) : Bool :=
  v != r && v != s && T.all (fun e => e.1 != v && e.2 != v)

noncomputable section

private def turn (b : Bool) (x : I) : I := if b then unitInterval.symm x else x

private lemma invol (b : Bool) (x : I) : turn b (turn b x) = x := by
  cases b <;> simp [turn]

private lemma end_turn (b c : Bool) : turn b (tip c) = tip (xor b c) := by
  cases b <;> cases c <;> simp [turn, tip]

def permute (a : Atlas X G) (p : List (ℕ × Bool)) (h : valid G H p = true) : Atlas X H :=
  let z := of_decide_eq_true h
  let f : Edge H → Edge G := fun i => ⟨(pick p i.val).1, z.2.2.1 i⟩
  let b := fun i : Edge H => (pick p i.val).2
  have inj : Function.Injective f := fun i j eq => z.2.2.2.1 i j (congrArg Fin.val eq)
  have label (i : Edge H) (c : Bool) : orig G H p (i,c) = tag G (f i, xor (b i) c) := by
    simp [orig, f, tag, b, List.getElem?_eq_getElem (z.2.2.1 i)]
  { arc := fun i t => a.arc (f i) (turn (b i) t)
    cont := fun i => (a.cont (f i)).comp (show Continuous (turn (b i)) by
      cases b i
      · exact continuous_id
      · exact unitInterval.continuous_symm)
    onto := by
      have onto := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, by simp [Edge,z.1]⟩).2
      intro x
      obtain ⟨j,t,rfl⟩ := a.onto x
      obtain ⟨i,rfl⟩ := onto j
      exact ⟨i, turn (b i) t, by rw [invol]⟩
    eq := by
      intro i t j u
      rw [a.eq]
      constructor
      · rintro (⟨e,h⟩ | ⟨c,d,ht,hu,e⟩)
        · obtain rfl := inj e
          exact .inl ⟨rfl, (show Function.Involutive (turn (b i)) from invol _).injective h⟩
        refine .inr ⟨xor (b i) c, xor (b j) d, ?_, ?_, ?_⟩
        · rw [← end_turn, ← ht, invol]
        · rw [← end_turn, ← hu, invol]
        apply (z.2.2.2.2 _ _).mp
        rw [label, label]
        simpa using e
      · rintro (⟨rfl,rfl⟩ | ⟨c,d,rfl,rfl,e⟩)
        · exact .inl ⟨rfl,rfl⟩
        exact .inr ⟨_, _, end_turn _ _, end_turn _ _,
          by rw [← label, ← label]; exact (z.2.2.2.2 _ _).mpr e⟩ }

variable {r v s : ℕ} {T : Graph}

private abbrev Old (r v s : ℕ) (T : Graph) : Graph := (r,v)::(v,s)::T
private abbrev New (r s : ℕ) (T : Graph) : Graph := (r,s)::T

private def left (t : I) : I := ⟨t.val / 2, by
  constructor <;> linarith [t.property.1, t.property.2]⟩
private def right (t : I) : I := ⟨(t.val + 1) / 2, by
  constructor <;> linarith [t.property.1, t.property.2]⟩

private lemma zero : left 0 = 0 := Subtype.ext (by norm_num [left])
private lemma one : right 1 = 1 := Subtype.ext (by norm_num [right])
private lemma mid : right 0 = left 1 := Subtype.ext (by norm_num [right,left])

private def firstPart (a : Atlas X (Old r v s T)) :
    Path (a.arc 0 0) (a.arc 0 1) :=
  ⟨⟨a.arc 0, a.cont 0⟩,rfl,rfl⟩

private def lastPart (a : Atlas X (Old r v s T)) :
    Path (a.arc 0 1) (a.arc (Fin.succ 0) 1) :=
  ⟨⟨a.arc (Fin.succ 0), a.cont _⟩,
    (a.eq _ _ _ _).mpr (.inr ⟨false,true,rfl,rfl,rfl⟩),rfl⟩

private def joined (a : Atlas X (Old r v s T)) :
    Edge (New r s T) → I → X :=
  Fin.cases ((firstPart a).trans (lastPart a)) (fun i => a.arc i.succ.succ)

private lemma joined_cont (a : Atlas X (Old r v s T)) (i : Edge (New r s T)) :
    Continuous (joined a i) := by
  cases i using Fin.cases with
  | zero => exact ((firstPart a).trans (lastPart a)).continuous
  | succ i => exact a.cont i.succ.succ

/-- The old first two edges map to the two closed halves of one new edge. -/
private def idx {n : ℕ} : Fin (n+2) → Fin (n+1) :=
  Fin.cases 0 (Fin.cases 0 Fin.succ)
private def param {n : ℕ} : Fin (n+2) → I → I :=
  Fin.cases left (Fin.cases right (fun _ => id))

private lemma agrees (a : Atlas X (Old r v s T)) (i : Edge (Old r v s T)) (t : I) :
    joined a (idx i) (param i t) = a.arc i t := by
  cases i using Fin.cases with
  | zero =>
    change ((firstPart a).trans (lastPart a)) (left t) = _
    have h := Path.extend_trans_of_le_half (firstPart a) (lastPart a)
      (t := (left t).val) (by simp [left]; linarith [t.property.2])
    rw [Path.extend_extends', show 2*(left t).val = t.val by simp [left]; ring,
      Path.extend_extends'] at h
    exact h
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      change ((firstPart a).trans (lastPart a)) (right t) = _
      have h := Path.extend_trans_of_half_le (firstPart a) (lastPart a)
        (t := (right t).val) (by simp [right]; linarith [t.property.1])
      rw [Path.extend_extends', show 2*(right t).val-1 = t.val by simp [right]; ring,
        Path.extend_extends'] at h
      exact h
    | succ i => rfl

private lemma covered {n : ℕ} (i : Fin (n+1)) (t : I) :
    ∃ (j : Fin (n+2)) (u : I), idx j = i ∧ param j u = t := by
  cases i using Fin.cases with
  | zero =>
    rcases le_total t.val (1/2) with h|h
    · have e : 2*t.val ∈ Set.Icc (0:ℝ) 1 := by constructor <;> linarith [t.property.1]
      refine ⟨0, ⟨_,e⟩, rfl, Subtype.ext ?_⟩
      change 2*t.val/2 = t.val
      ring
    · have e : 2*t.val-1 ∈ Set.Icc (0:ℝ) 1 := by constructor <;> linarith [t.property.2]
      refine ⟨Fin.succ 0, ⟨_,e⟩, rfl, Subtype.ext ?_⟩
      change (2*t.val-1+1)/2 = t.val
      ring
  | succ i => exact ⟨i.succ.succ,t,rfl,rfl⟩

private lemma ends (h : v ≠ r ∧ v ≠ s ∧ ∀ e ∈ T, e.1 ≠ v ∧ e.2 ≠ v)
    (i : Fin (T.length+2)) (b : Bool) :
    (tag (Old r v s T) (i,b) = v ∧ idx i = 0 ∧ param i (tip b) = left 1) ∨
    (tag (Old r v s T) (i,b) ≠ v ∧ param i (tip b) = tip b ∧
      tag (New r s T) (idx i,b) = tag (Old r v s T) (i,b)) := by
  cases i using Fin.cases with
  | zero =>
    cases b
    · exact .inr ⟨h.1.symm,zero,rfl⟩
    · exact .inl ⟨rfl,rfl,rfl⟩
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      cases b
      · exact .inl ⟨rfl,rfl,mid⟩
      · exact .inr ⟨h.2.1.symm,one,rfl⟩
    | succ i =>
      have q := h.2.2 (T.get i) (List.get_mem _ _)
      cases b
      · exact .inr ⟨q.1,rfl,rfl⟩
      · exact .inr ⟨q.2,rfl,rfl⟩

private lemma liftEnd (i : Fin (T.length+1)) (b : Bool) :
    ∃ j : Fin (T.length+2), idx j = i ∧ param j (tip b) = tip b ∧
      tag (Old r v s T) (j,b) = tag (New r s T) (i,b) := by
  cases i using Fin.cases with
  | zero =>
    cases b
    · exact ⟨0,rfl,zero,rfl⟩
    · exact ⟨Fin.succ 0,rfl,one,rfl⟩
  | succ i => exact ⟨i.succ.succ,rfl,rfl,rfl⟩

def smooth (a : Atlas X ((r,v)::(v,s)::T))
    (h : v ≠ r ∧ v ≠ s ∧ ∀ e ∈ T, e.1 ≠ v ∧ e.2 ≠ v) : Atlas X ((r,s)::T) where
  arc := joined a
  cont := joined_cont a
  onto := by
    intro x
    obtain ⟨i,t,rfl⟩ := a.onto x
    exact ⟨idx i,param i t,agrees a i t⟩
  eq := by
    intro i t j u
    constructor
    · obtain ⟨i',t',rfl,rfl⟩ := covered i t
      obtain ⟨j',u',rfl,rfl⟩ := covered j u
      rw [agrees,agrees,a.eq]
      rintro (⟨rfl,rfl⟩|⟨b,c,rfl,rfl,e⟩)
      · exact .inl ⟨rfl,rfl⟩
      rcases ends h i' b with ⟨e1,f1,g1⟩|⟨e1,f1,g1⟩ <;>
        rcases ends h j' c with ⟨e2,f2,g2⟩|⟨e2,f2,g2⟩
      · exact .inl ⟨f1.trans f2.symm,g1.trans g2.symm⟩
      · exact (e2 (e.symm.trans e1)).elim
      · exact (e1 (e.trans e2)).elim
      · exact .inr ⟨b,c,f1,f2,g1.trans (e.trans g2.symm)⟩
    · rintro (⟨rfl,rfl⟩|⟨b,c,rfl,rfl,e⟩)
      · rfl
      obtain ⟨k,rfl,hk,ek⟩ := liftEnd (r:=r) (v:=v) (s:=s) (T:=T) i b
      obtain ⟨l,rfl,hl,el⟩ := liftEnd (r:=r) (v:=v) (s:=s) (T:=T) j c
      have x : joined a (idx k) (tip b) = a.arc k (tip b) := by
        simpa only [hk] using agrees a k (tip b)
      have y : joined a (idx l) (tip c) = a.arc l (tip c) := by
        simpa only [hl] using agrees a l (tip c)
      rw [x,y,a.eq]
      exact .inr ⟨b,c,rfl,rfl,ek.trans (e.trans el.symm)⟩

def merge (a : Atlas X ((r,v)::(v,s)::T))
    (h : can r v s T = true) : Atlas X ((r,s)::T) :=
  smooth a (by simpa [can,and_assoc] using h)

end
end Arche.Lessons.Astra.ClaimsDevTopNearnessHomeomorphismTestsTheSameSpace1.Smooth
