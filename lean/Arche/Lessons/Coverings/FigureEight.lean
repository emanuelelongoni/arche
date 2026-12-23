import Mathlib

namespace Arche.Lessons.Coverings.FigureEight
open Set Filter Topology
open scoped unitInterval
noncomputable section

-- Labels 0,1,2. Permutations 0,1,2 are the rotations, 3,4,5 are reflections.
abbrev P := Fin 3
abbrev S := Fin 6
abbrev Pair := S × S

def act (s : S) (x : P) : P :=
  if s.val < 3 then ⟨(s.val + x.val) % 3, Nat.mod_lt _ (by decide)⟩
  else ⟨(s.val - x.val) % 3, Nat.mod_lt _ (by decide)⟩

def inv (s : S) : S := if s = 1 then 2 else if s = 2 then 1 else s

lemma inverse : ∀ s x, act (inv s) (act s x) = x ∧ act s (act (inv s) x) = x := by decide

def perm (s : S) : Equiv.Perm P :=
  ⟨act s,act (inv s),fun x => (inverse s x).1,fun x => (inverse s x).2⟩

def labels : S ≃ Equiv.Perm P := Equiv.ofBijective perm (by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp [P,S,Fintype.card_perm]; decide⟩
  have sep : ∀ s t, act s 0 = act t 0 → act s 1 = act t 1 → s = t := by decide
  exact fun s t h => sep s t (DFunLike.congr_fun h 0) (DFunLike.congr_fun h 1))

def generators : Pair ≃ (Bool → Equiv.Perm P) where
  toFun p b := if b then labels p.2 else labels p.1
  invFun f := (labels.symm (f false),labels.symm (f true))
  left_inv p := by simp
  right_inv f := by funext b; cases b <;> simp

/-- x.top.coverings.figure-eight.solution. Actions after the cited free group identification. -/
def actions : Pair ≃ (FreeGroup Bool →* Equiv.Perm P) := generators.trans FreeGroup.lift

def allS : List S := [0,1,2,3,4,5]
def allP : List P := [0,1,2]
def pairs := allS.flatMap fun i => allS.map fun j => (i,j)

def moves (p : Pair) : Bool :=
  allP.all fun x => act p.1 x != x || act p.2 x != x

-- Each reachable point is already reached by a word of length at most two.
def short (p : Pair) (x : P) : List P :=
  let a := act p.1
  let b := act p.2
  [x,a x,b x,a (a x),a (b x),b (a x),b (b x)]

set_option maxHeartbeats 800000 in
lemma reach : ∀ i j : S, moves (i,j) = true → ∀ x y, y ∈ short (i,j) x := by decide +kernel

def Transitive (p : Pair) := ∀ x y : P, ∃ w, actions p w x = y

lemma gen (p : Pair) (b : Bool) (x : P) :
    actions p (FreeGroup.of b) x = act (if b then p.2 else p.1) x := by
  change FreeGroup.lift (generators p) (FreeGroup.of b) x = _
  rw [FreeGroup.lift_apply_of]
  cases b <;> rfl

/-- x.top.coverings.figure-eight.solution. Transitivity is absence of a common fixed point. -/
theorem connected (p : Pair) : Transitive p ↔ moves p = true := by
  constructor
  · intro h
    rw [moves,List.all_eq_true]
    intro x _
    by_contra hn
    simp at hn
    have fixes (w : FreeGroup Bool) : actions p w x = x := by
      induction w using FreeGroup.induction_on with
      | one => simp
      | of b => rw [gen]; cases b <;> simp [hn]
      | inv_of b =>
        apply (actions p (FreeGroup.of b)).injective
        rw [← Equiv.Perm.mul_apply,← map_mul,mul_inv_cancel,map_one,gen]
        cases b <;> simp [hn]
      | mul a b ha hb => rw [map_mul,Equiv.Perm.mul_apply,hb,ha]
    obtain ⟨w,hw⟩ := h x (x+1)
    rw [fixes] at hw
    exact (by decide : ∀ x : P, x ≠ x + 1) x hw
  · intro h x y
    have hy := reach p.1 p.2 h x y
    let a := FreeGroup.of false
    let b := FreeGroup.of true
    simp only [short,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨1,by simp⟩
    · exact ⟨a,gen p false x⟩
    · exact ⟨b,gen p true x⟩
    · exact ⟨a*a,by simp [a,Equiv.Perm.mul_apply,gen]⟩
    · exact ⟨a*b,by simp [a,b,Equiv.Perm.mul_apply,gen]⟩
    · exact ⟨b*a,by simp [a,b,Equiv.Perm.mul_apply,gen]⟩
    · exact ⟨b*b,by simp [b,Equiv.Perm.mul_apply,gen]⟩

-- A change of labels intertwines both edge permutations.
def intertwines (r i j : S) : Bool :=
  allP.all fun x => act r (act i x) == act j (act r x)
def iso (r : S) (p q : Pair) : Bool :=
  intertwines r p.1 q.1 && intertwines r p.2 q.2
def deck (p : Pair) := allS.filter fun r => iso r p p
def normal (p : Pair) : Bool :=
  allP.all fun x => allP.all fun y => (deck p).any fun r => act r x == y
def cyclic (p : Pair) : Bool := p.1.val < 3 && p.2.val < 3
def rotations := (pairs.filter moves).filter cyclic
def full := (pairs.filter moves).filter fun p => !cyclic p

lemma allPoints : ∀ x : P, x ∈ allP := by decide
lemma allNames : ∀ r : S, r ∈ allS := by decide

lemma onLetters (r : S) (p q : Pair) : iso r p q = true ↔
    ∀ b x, labels r (actions p (FreeGroup.of b) x) =
      actions q (FreeGroup.of b) (labels r x) := by
  simp only [iso,intertwines,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,gen]
  constructor
  · intro h b x
    cases b
    · exact h.1 x (allPoints x)
    · exact h.2 x (allPoints x)
  · intro h
    exact ⟨fun x _ => h false x,fun x _ => h true x⟩

/-- x.top.coverings.figure-eight.solution. Renamings are exactly action isomorphisms. -/
theorem relabel (r : S) (p q : Pair) : iso r p q = true ↔
    ∀ w x, labels r (actions p w x) = actions q w (labels r x) := by
  rw [onLetters]
  refine ⟨fun h w => ?_,fun h b => h (FreeGroup.of b)⟩
  induction w using FreeGroup.induction_on with
  | one => simp
  | of b => exact h b
  | inv_of b ih =>
    intro x
    apply (actions q (FreeGroup.of b)).injective
    rw [← ih]
    simp
  | mul a b ha hb =>
    intro x
    rw [map_mul,map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,ha,hb]

/-- x.top.coverings.figure-eight.solution. Transitive centralizer test for normality. -/
theorem deckTest (p : Pair) : normal p = true ↔ ∀ x y : P, ∃ r : Equiv.Perm P,
    (∀ w z, r (actions p w z) = actions p w (r z)) ∧ r x = y := by
  simp only [normal,List.all_eq_true,List.any_eq_true,deck,List.mem_filter,beq_iff_eq]
  constructor
  · intro h x y
    obtain ⟨r,⟨_,hr⟩,e⟩ := h x (allPoints x) y (allPoints y)
    exact ⟨labels r,(relabel r p p).mp hr,e⟩
  · intro h x _ y _
    obtain ⟨r,hr,e⟩ := h x y
    obtain ⟨s,rfl⟩ := labels.surjective r
    exact ⟨s,⟨allNames s,(relabel s p p).mpr hr⟩,e⟩

abbrev F := FreeGroup Bool

abbrev actionOn (p : Pair) : MulAction F P := MulAction.compHom P (actions p)
def stab (p : Pair) (x : P) : Subgroup F :=
  let _ := actionOn p
  MulAction.stabilizer F x

/-- x.top.coverings.figure-eight.solution. A transitive pair gives an index-three subgroup. -/
theorem index (p : Pair) (hp : Transitive p) (x : P) : (stab p x).index = 3 := by
  let _ := actionOn p
  have e := MulAction.orbitEquivQuotientStabilizer F x
  have ho : MulAction.orbit F x = univ := eq_univ_iff_forall.mpr (hp x)
  rw [ho] at e
  exact Nat.card_eq_of_equiv_fin (e.symm.trans (Equiv.Set.univ _))

/-- x.top.coverings.figure-eight.solution. Label the cosets of any index-three subgroup. -/
theorem realize (H : Subgroup F) (h : H.index = 3) :
    ∃ p, Transitive p ∧ ∃ x, stab p x = H := by
  have hc : Nat.card (F ⧸ H) = 3 := h
  let e : (F ⧸ H) ≃ P := (Nat.equivFinOfCardPos (by omega : Nat.card (F ⧸ H) ≠ 0)).trans
    (finCongr hc)
  obtain ⟨p,hp⟩ := actions.surjective (e.permCongrHom.toMonoidHom.comp
    (MulAction.toPermHom F (F ⧸ H)))
  have actEq (w : F) (z : F ⧸ H) : actions p w (e z) = e (w • z) := by
    rw [hp]
    change e (w • e.symm (e z)) = _
    rw [e.symm_apply_apply]
  refine ⟨p,?_,e (↑(1 : F)),?_⟩
  · intro x y
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨b,rfl⟩ := e.surjective y
    obtain ⟨w,hw⟩ := MulAction.exists_smul_eq F a b
    exact ⟨w,(actEq w a).trans (congrArg e hw)⟩
  · refine Eq.trans ?_ (MulAction.stabilizer_quotient H)
    apply SetLike.ext
    intro w
    change actions p w (e ↑(1 : F)) = e ↑(1 : F) ↔ w • (↑(1 : F) : F ⧸ H) = _
    rw [actEq,e.injective.eq_iff]

/-- x.top.coverings.figure-eight.solution. A change of point conjugates the subgroup. -/
theorem changePoint (p : Pair) (w : F) (x : P) :
    stab p (actions p w x) = (stab p x).map (MulAut.conj w).toMonoidHom := by
  let _ := actionOn p
  exact MulAction.stabilizer_smul_eq_stabilizer_map_conj w x

/-- x.top.coverings.figure-eight.solution. Relabelling is equivalent to matching stabilizers
after a choice of point, hence to conjugacy by changePoint and transitivity. -/
theorem matching (p q : Pair) (hp : Transitive p) (hq : Transitive q) (x : P) :
    (∃ r, iso r p q = true) ↔ ∃ y, stab p x = stab q y := by
  constructor
  · rintro ⟨r,h⟩
    refine ⟨labels r x,SetLike.ext fun w => ?_⟩
    change actions p w x = x ↔ actions q w (labels r x) = labels r x
    rw [← (relabel r p q).mp h,(labels r).injective.eq_iff]
  rintro ⟨y,hy⟩
  have same (u v : F) : actions p u x = actions p v x ↔ actions q u y = actions q v y := by
    have hh : v⁻¹ * u ∈ stab p x ↔ v⁻¹ * u ∈ stab q y := by rw [hy]
    change actions p (v⁻¹ * u) x = x ↔ actions q (v⁻¹ * u) y = y at hh
    simpa only [map_mul,map_inv,Equiv.Perm.mul_apply,Equiv.Perm.inv_def,
      Equiv.symm_apply_eq] using hh
  choose w hw using hp x
  let f (z : P) := actions q (w z) y
  have key (u : F) : f (actions p u x) = actions q u y := (same _ _).mp (hw _)
  have bij : Function.Bijective f := by
    constructor
    · intro a b hab
      exact (hw a).symm.trans (((same _ _).mpr hab).trans (hw b))
    · intro z
      obtain ⟨u,hu⟩ := hq y z
      exact ⟨_,(key u).trans hu⟩
  obtain ⟨r,hr⟩ := labels.surjective (Equiv.ofBijective f bij)
  refine ⟨r,(relabel r p q).mpr fun u z => ?_⟩
  rw [hr]
  change f (actions p u z) = actions q u (f z)
  obtain ⟨v,rfl⟩ := hp x z
  rw [key,← Equiv.Perm.mul_apply,← map_mul,key,map_mul,Equiv.Perm.mul_apply]

-- Compare the image with the rotations or the whole symmetric group.
def words : List (List Bool) :=
  [[],[false],[true],[false,false],[false,true],[true,false],[true,true],
    [false,true,false],[true,false,true]]
def run (p : Pair) : List Bool → P → P
  | [] => id
  | b::w => act (if b then p.2 else p.1) ∘ run p w

lemma run_eq (p : Pair) (w : List Bool) (x : P) :
    run p w x = actions p (w.map FreeGroup.of).prod x := by
  induction w with
  | nil => simp [run]
  | cons b w ih => simp [run,ih,Equiv.Perm.mul_apply,gen]

set_option maxHeartbeats 800000 in
lemma generates : ∀ i j : S, moves (i,j) = true → ∀ r : S,
    (cyclic (i,j) = false ∨ r.val < 3) →
    ∃ w ∈ words, ∀ x : P, run (i,j) w x = act r x := by decide +kernel

/-- x.top.coverings.figure-eight.solution. The two kinds generate all claimed permutations. -/
theorem image (p : Pair) (h : Transitive p) (r : S)
    (hr : cyclic p = false ∨ r.val < 3) : labels r ∈ (actions p).range := by
  obtain ⟨w,_,hw⟩ := generates p.1 p.2 ((connected p).mp h) r hr
  refine ⟨(w.map FreeGroup.of).prod,Equiv.ext fun x => ?_⟩
  exact (run_eq p w x).symm.trans (hw x)

lemma commutes : ∀ i j : S, cyclic (i,j) = true → iso 1 (i,j) (i,j) = true := by decide
lemma central : ∀ r : S, (∀ x, act 1 (act r x) = act r (act 1 x)) → r.val < 3 := by decide

/-- x.top.coverings.figure-eight.solution. Rotation pairs generate only rotations. -/
theorem onlyRotations (p : Pair) (h : cyclic p = true) (r : S)
    (hr : labels r ∈ (actions p).range) : r.val < 3 := by
  obtain ⟨w,hw⟩ := hr
  have e := (relabel 1 p p).mp (commutes p.1 p.2 h) w
  rw [hw] at e
  exact central r e

/-- x.top.coverings.figure-eight.solution. Reflections invert both rotations. -/
theorem inversion : ∀ i r : S, i.val < 3 →
    intertwines r i (if r.val < 3 then i else inv i) = true := by decide

-- A nonzero rotation pair up to simultaneous inversion, then
-- rotation/reflection, reflection/rotation and distinct reflections.
def rotReps : List Pair := [(0,1),(1,0),(1,1),(1,2)]
def symReps : List Pair := [(1,3),(3,1),(3,4)]
def reps := rotReps ++ symReps
def hits (p : Pair) := reps.filter fun q => allS.any fun r => iso r p q

set_option maxHeartbeats 800000 in
/-- x.top.coverings.figure-eight.solution. Split the labelled pairs and count renamings. -/
theorem splitCount : pairs.Nodup ∧ pairs.length = 36 ∧
    (pairs.filter fun p => !moves p).length = 10 ∧ rotations.length = 8 ∧ full.length = 18 ∧
    (rotations.all fun p => deck p == [0,1,2] && normal p) = true ∧
    (full.all fun p => deck p == [0] && !normal p) = true := by decide +kernel

set_option maxHeartbeats 800000 in
/-- x.top.coverings.figure-eight.solution. Each transitive pair has one representative. -/
theorem count : (∀ i j : S, (i,j) ∈ pairs) ∧ reps.Nodup ∧ reps.all moves = true ∧
    ((pairs.filter moves).all fun p => (hits p).length == 1) = true ∧
    (rotReps.all fun q => (rotations.filter fun p => allS.any fun r => iso r p q).length == 2) = true ∧
    (symReps.all fun q => (full.filter fun p => allS.any fun r => iso r p q).length == 6) = true ∧
    rotReps.length = 4 ∧ symReps.length = 3 ∧ reps.length = 7 ∧
    (reps.filter normal).length = 4 := by decide +kernel

end
end Arche.Lessons.Coverings.FigureEight
