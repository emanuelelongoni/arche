import Mathlib

namespace Arche.Lessons.InfiniteSets.CalkinWilf

/-- Paths are stored last move first. -/
def node : List Bool → ℕ × ℕ
  | [] => (1,1)
  | false :: p => ((node p).1,(node p).1 + (node p).2)
  | true :: p => ((node p).1 + (node p).2,(node p).2)

def reduced (a b : ℕ) := 0 < a ∧ 0 < b ∧ a.Coprime b

private lemma valid (p) : reduced (node p).1 (node p).2 := by
  induction p with
  | nil => simp [node,reduced]
  | cons i p ih =>
    obtain ⟨a,b,c⟩ := ih
    cases i <;> simp only [node,reduced]
    · exact ⟨a,by omega,Nat.coprime_self_add_right.mpr c⟩
    · exact ⟨by omega,b,Nat.coprime_add_self_left.mpr c⟩

private lemma occurs (a b : ℕ) (h : reduced a b) : ∃ p, node p = (a,b) := by
  obtain ⟨ha,hb,c⟩ := h
  rcases lt_trichotomy a b with l|rfl|l
  · obtain ⟨p,hp⟩ := occurs a (b-a) ⟨ha,by omega,(Nat.coprime_sub_self_right l.le).mpr c⟩
    exact ⟨false :: p,by simp [node,hp,Nat.add_sub_of_le l.le]⟩
  · have := (Nat.coprime_self a).mp c
    exact ⟨[],by simp [node,this]⟩
  · obtain ⟨p,hp⟩ := occurs (a-b) b ⟨by omega,hb,(Nat.coprime_sub_self_left l.le).mpr c⟩
    exact ⟨true :: p,by simp [node,hp,Nat.sub_add_cancel l.le]⟩
termination_by a+b

private lemma uniquePath (p q : List Bool) (e : node p = node q) : p = q := by
  match p,q with
  | [],[] => rfl
  | [], i :: u | i :: u, [] =>
    obtain ⟨a,b,_⟩ := valid u
    cases i <;> simp only [node,Prod.mk.injEq] at e <;> omega
  | i :: u,j :: v =>
    obtain ⟨a,b,_⟩ := valid u
    obtain ⟨c,d,_⟩ := valid v
    cases i <;> cases j <;> simp only [node,Prod.mk.injEq] at e
    · exact congrArg (List.cons false) (uniquePath u v (Prod.ext (by omega) (by omega)))
    · omega
    · omega
    · exact congrArg (List.cons true) (uniquePath u v (Prod.ext (by omega) (by omega)))
termination_by (node p).1 + (node p).2
decreasing_by all_goals cases i <;> simp only [node] <;> omega

/-- set.size.calkin-wilf.proof — positive rationals in reduced pair coordinates. -/
theorem tree : (∀ p, reduced (node p).1 (node p).2) ∧
    ∀ a b, reduced a b → ∃! p, node p = (a,b) := by
  refine ⟨valid,?_⟩
  intro a b h
  obtain ⟨p,hp⟩ := occurs a b h
  exact ⟨p,hp,fun q hq => uniquePath q p (hq.trans hp.symm)⟩


/-- The reduced representation makes the labels actual rational numbers. -/
def label (p : List Bool) : ℚ :=
  ⟨(node p).1,(node p).2,(valid p).2.1.ne',by simpa using (valid p).2.2⟩

/-- set.size.calkin-wilf.proof — pass from the reduced pairs to positive rationals. -/
theorem rationals : (∀ p, 0 < label p) ∧ ∀ q : ℚ, 0 < q → ∃! p, label p = q := by
  constructor
  · intro p
    apply Rat.num_pos.mp; change 0 < ((node p).1 : ℤ); exact_mod_cast (valid p).1
  intro q hq
  have pos := Rat.num_pos.mpr hq
  obtain ⟨p,hp,uniq⟩ := tree.2 q.num.natAbs q.den ⟨by omega,q.den_pos,q.reduced⟩
  refine ⟨p,?_,?_⟩
  · apply Rat.ext
    · change ((node p).1 : ℤ) = q.num
      rw [hp]; dsimp; omega
    · exact congrArg Prod.snd hp
  · intro r hr
    apply uniq
    rw [← hr]
    exact Prod.ext (Int.natAbs_natCast _).symm rfl

end Arche.Lessons.InfiniteSets.CalkinWilf
