import Mathlib
import Arche.Lessons.Coverings.FigureEightSpace
import Arche.Lessons.Coverings.Classification
import Arche.Lessons.Coverings.FibreAction
import Arche.Lessons.Coverings.Deck
import Arche.Lessons.Coverings.Sheets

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

/-! ### From coverings to pairs -/

section Coverings
open FundamentalGroup
open Classification (Fiber induced)
open FigureEightSpace (X point loop)
universe u
variable {E : Type*} [TopologicalSpace E] {D : Type*} [TopologicalSpace D]

/-- A path connected covering of the figure eight with three sheets. -/
structure ThreeSheeted (p : E → X) : Prop where
  conn : PathConnectedSpace E
  cov : IsCoveringMap p
  three : ∀ x, Nat.card (p ⁻¹' {x}) = 3

/-- An isomorphism of coverings: a homeomorphism over X. -/
def Isomorphic (p : E → X) (r : D → X) := ∃ Φ : E ≃ₜ D, r ∘ Φ = p

/-- The deck transformations are transitive on every fibre. -/
def IsNormal (p : E → X) :=
  ∀ a b : E, p a = p b → ∃ Φ : E ≃ₜ E, p ∘ Φ = p ∧ Φ a = b

-- The cited freeness, with the two edges as basis.
def ψ : FundamentalGroup X point ≃* F := FigureEightSpace.free.choose
lemma ψloop (b : Bool) : ψ (fromPath (.mk (loop b))) = FreeGroup.of b :=
  FigureEightSpace.free.choose_spec b

/-- The names 0,1,2 of the sheets turn the action of the loops into the pair P. -/
def Named {p : E → X} (hp : IsCoveringMap p) (P : Pair) (n : Fiber p point ≃ Fin 3) : Prop :=
  ∀ w z, n (hp.monodromyPerm point w z) = actions P (ψ w) (n z)

lemma named_iff {p : E → X} (hp : IsCoveringMap p) (P : Pair) (n : Fiber p point ≃ Fin 3)
    (h : Named hp P n) (b : Bool) (z) :
    n (hp.monodromyPerm point (fromPath (.mk (loop b))) z) = act (if b then P.2 else P.1) (n z) := by
  rw [h,ψloop,gen]

/-- x.top.coverings.figure-eight.solution step 1. An action of the free group is a pair. -/
lemma exists_pair {p : E → X} (h : ThreeSheeted p) : ∃ P n, Named h.cov P n ∧ Transitive P := by
  have := h.conn
  let n : Fiber p point ≃ Fin 3 := Nat.equivFinOfCardPos (by rw [h.three]; decide) |>.trans
    (finCongr (h.three point))
  obtain ⟨P,hP⟩ := actions.surjective ((n.permCongrHom.toMonoidHom.comp
    (h.cov.monodromyPerm point)).comp ψ.symm.toMonoidHom)
  have named : Named h.cov P n := by
    intro w z
    rw [hP]
    change _ = n (h.cov.monodromyPerm point (ψ.symm (ψ w)) (n.symm (n z)))
    rw [ψ.symm_apply_apply,n.symm_apply_apply]
  refine ⟨P,n,named,fun x y => ?_⟩
  obtain ⟨g,hg⟩ := Classification.transit h.cov (n.symm x) (n.symm y)
  exact ⟨ψ g,by rw [← n.apply_symm_apply x,← named,hg,n.apply_symm_apply]⟩

lemma named_stab {p : E → X} (hp : IsCoveringMap p) {P : Pair} {n : Fiber p point ≃ Fin 3}
    (h : Named hp P n) (e : Fiber p point) (g) : g ∈ induced hp e ↔ ψ g ∈ stab P (n e) := by
  rw [Classification.fixed]
  change _ ↔ actions P (ψ g) (n e) = n e
  rw [← h,n.injective.eq_iff]

/-- x.top.coverings.figure-eight.solution step 1. Coverings are isomorphic exactly if
their pairs differ by a renaming, by the classification up to conjugacy. -/
theorem sameClass {p : E → X} {r : D → X} (hp : ThreeSheeted p) (hr : ThreeSheeted r)
    {P Q : Pair} {n : Fiber p point ≃ Fin 3} {m : Fiber r point ≃ Fin 3}
    (hn : Named hp.cov P n) (hm : Named hr.cov Q m) (tP : Transitive P) (tQ : Transitive Q) :
    Isomorphic p r ↔ ∃ s, iso s P Q = true := by
  have := hp.conn
  have := hr.conn
  let e := n.symm 0
  let d := m.symm 0
  have conj : (∃ Φ : E ≃ₜ D, r ∘ Φ = p) ↔ _ :=
    (Classification.classification FigureEightSpace.semi point).2 hp.cov hr.cov e d
  rw [Isomorphic,conj,matching P Q tP tQ (n e)]
  have moved (g : FundamentalGroup X point) (k) :
      g⁻¹ * k * g ∈ induced hr.cov d ↔ ψ k ∈ stab Q (actions Q (ψ g) (m d)) := by
    rw [← Classification.changePoint,named_stab hr.cov hm,hm]
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨actions Q (ψ g) (m d),SetLike.ext fun w => ?_⟩
    obtain ⟨k,rfl⟩ := ψ.surjective w
    rw [← named_stab hp.cov hn,hg,moved]
  · rintro ⟨y,hy⟩
    obtain ⟨w,rfl⟩ := tQ (m d) y
    obtain ⟨g,rfl⟩ := ψ.surjective w
    exact ⟨g,fun k => by rw [moved,← hy,named_stab hp.cov hn]⟩

lemma inducedIndex {Z : Type*} [TopologicalSpace Z] {x : Z} {p : E → Z} [PathConnectedSpace E]
    (hp : IsCoveringMap p) (e : Fiber p x) : (induced hp e).index = Nat.card (Fiber p x) := by
  obtain ⟨e,he⟩ := e
  change p e = x at he
  subst x
  rw [(FibreAction.cosets hp e).2]
  congr 1
  ext g
  simp only [MonoidHom.mem_range,mapOfEq_apply,Path.Homotopic.Quotient.cast_rfl_rfl]
  rfl

/-- x.top.coverings.figure-eight.solution step 1. Every transitive pair comes from a covering. -/
theorem build (P : Pair) (tP : Transitive P) :
    ∃ (E : Type) (_ : TopologicalSpace E) (p : E → X) (h : ThreeSheeted p) (n : _),
      Named h.cov P n := by
  let K := (stab P 0).comap ψ.toMonoidHom
  obtain ⟨E,_,pc,p,hp,e,he,_⟩ :=
    Classification.realize K FigureEightSpace.semi
  have three (x : X) : Nat.card (p ⁻¹' {x}) = 3 := by
    obtain ⟨t⟩ := Sheets.sheets hp x point
    rw [Nat.card_congr t]
    refine (inducedIndex hp e).symm.trans ?_
    rw [he,Subgroup.index_comap_of_surjective _ ψ.surjective,index P tP]
  have h : ThreeSheeted p := ⟨pc,hp,three⟩
  obtain ⟨Q,n,hn,tQ⟩ := exists_pair h
  have eq : stab Q (n e) = stab P 0 := by
    ext w
    obtain ⟨g,rfl⟩ := ψ.surjective w
    rw [← named_stab hp hn,he]
    rfl
  obtain ⟨s,hs⟩ := (matching Q P tQ tP (n e)).mpr ⟨0,eq⟩
  refine ⟨E,_,p,h,n.trans (labels s),fun w z => ?_⟩
  change labels s (n _) = _
  rw [hn]
  exact (relabel s Q P).mp hs _ _

/-- x.top.coverings.figure-eight.solution step 2. Deck transformations are the renamings
that commute with both permutations. -/
theorem normalTest {p : E → X} (h : ThreeSheeted p) {P : Pair} {n : Fiber p point ≃ Fin 3}
    (hn : Named h.cov P n) : IsNormal p ↔ normal P = true := by
  have := h.conn
  rw [deckTest]
  constructor
  · intro all x y
    obtain ⟨Φ,over_,hΦ⟩ := all (n.symm x).val (n.symm y).val
      ((n.symm x).property.trans (n.symm y).property.symm)
    let d : _root_.deck p := ⟨Φ,over_⟩
    have inv₁ (z : Fiber p point) : Deck.move d⁻¹ (Deck.move d z) = z :=
      Subtype.ext (inv_smul_smul d z.val)
    have inv₂ (z : Fiber p point) : Deck.move d (Deck.move d⁻¹ z) = z :=
      Subtype.ext (smul_inv_smul d z.val)
    let m : Equiv.Perm (Fiber p point) := ⟨Deck.move d,Deck.move d⁻¹,inv₁,inv₂⟩
    refine ⟨(n.symm.trans m).trans n,fun w z => ?_,?_⟩
    · obtain ⟨g,rfl⟩ := ψ.surjective w
      obtain ⟨z,rfl⟩ := n.surjective z
      change n (Deck.move d (n.symm _)) = actions P (ψ g) (n (Deck.move d (n.symm (n z))))
      rw [← hn,n.symm_apply_apply,n.symm_apply_apply,← hn]
      exact congrArg n (Deck.commute h.cov z (.op g) d).symm
    · change n (Deck.move d (n.symm x)) = y
      rw [← n.eq_symm_apply]
      exact Subtype.ext hΦ
  · intro all a b hab
    -- Carry both points along one path to the fibre over the vertex.
    let e : Fiber p point := n.symm 0
    let α := PathConnectedSpace.somePath a e.val
    let γ := α.map h.cov.continuous
    let β := h.cov.liftPath γ.toContinuousMap b (γ.source.trans hab)
    have hβ : p ∘ β = γ := h.cov.liftPath_lifts _ _ _
    let c : Fiber p point := ⟨β 1,(congrFun hβ 1).trans (γ.target.trans e.property)⟩
    obtain ⟨r,comm,hr⟩ := all (n e) (n c)
    obtain ⟨d,hd⟩ := Deck.realize h.cov e c fun g => by
      have fix (z : Fiber p point) : Deck.go h.cov z g = z ↔
          actions P (ψ g.unop) (n z) = n z := by
        rw [← hn,n.injective.eq_iff]
        rfl
      rw [fix,fix,← hr,← comm,r.injective.eq_iff]
    refine ⟨d.val,d.property,?_⟩
    have eq := h.cov.eq_of_comp_eq (d.val.continuous.comp α.continuous) β.continuous
      (by
        rw [← Function.comp_assoc,show p ∘ d.val = p from d.property,hβ]
        rfl) 1 ((congrArg d.val α.target).trans (congrArg Subtype.val hd))
    have z := congrFun eq 0
    change d.val (α 0) = β 0 at z
    rw [α.source] at z
    exact z.trans (h.cov.liftPath_zero ..)

/-! ### The seven coverings -/

def rep (k : Fin 7) : Pair := reps.get (k.cast count.2.2.2.2.2.2.2.2.1.symm)

lemma repTransitive (k : Fin 7) : Transitive (rep k) :=
  (connected _).mpr (List.all_eq_true.mp count.2.2.1 _ (List.get_mem ..))

lemma hit (P : Pair) (hP : Transitive P) : ∃ q, hits P = [q] := by
  have h := List.all_eq_true.mp count.2.2.2.1 P
    (List.mem_filter.mpr ⟨count.1 P.1 P.2,(connected P).mp hP⟩)
  exact List.length_eq_one_iff.mp (beq_iff_eq.mp h)

lemma mem_hits (P : Pair) (k : Fin 7) : rep k ∈ hits P ↔ ∃ s, iso s P (rep k) = true := by
  simp only [hits,List.mem_filter,List.any_eq_true]
  exact ⟨fun ⟨_,s,_,h⟩ => ⟨s,h⟩,fun ⟨s,h⟩ => ⟨List.get_mem ..,s,allNames s,h⟩⟩

lemma everyPair (P : Pair) (hP : Transitive P) : ∃ k, ∃ s, iso s P (rep k) = true := by
  obtain ⟨q,hq⟩ := hit P hP
  have m : q ∈ hits P := by simp [hq]
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp (List.mem_filter.mp m).1
  let k : Fin 7 := i.cast count.2.2.2.2.2.2.2.2.1
  have e : rep k = q := hi
  exact ⟨k,(mem_hits P k).mp (e ▸ m)⟩

lemma separate (i j : Fin 7) (h : ∃ s, iso s (rep i) (rep j) = true) : i = j := by
  obtain ⟨q,hq⟩ := hit (rep i) (repTransitive i)
  have self : ∃ s, iso s (rep i) (rep i) = true :=
    ⟨0,(onLetters ..).mpr fun b x => by
      have id_ : ∀ x, labels 0 x = x := by
        intro x
        change act 0 x = x
        revert x
        decide
      rw [id_,id_]⟩
  have a := (mem_hits _ i).mpr self
  have b := (mem_hits _ j).mpr h
  rw [hq,List.mem_singleton] at a b
  exact Fin.cast_injective _ (count.2.1.injective_get (a.trans b.symm))

lemma fourNormal : Nat.card {k : Fin 7 // normal (rep k) = true} = 4 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

/-- x.top.coverings.figure-eight.solution. The figure eight has exactly seven path connected
coverings with three sheets up to isomorphism, and exactly four of them are normal. The seven
total spaces lie in `Type`, and the covering to be recognised may lie in any universe. -/
theorem answer : ∃ (E : Fin 7 → Type) (_ : ∀ k, TopologicalSpace (E k)) (p : ∀ k, E k → X),
    (∀ k, ThreeSheeted (p k)) ∧
    (∀ i j, Isomorphic (p i) (p j) → i = j) ∧
    (∀ (D : Type u) [TopologicalSpace D] (r : D → X), ThreeSheeted r →
      ∃ k, Isomorphic r (p k)) ∧
    Nat.card {k // IsNormal (p k)} = 4 := by
  choose E top p h n hn using fun k => build (rep k) (repTransitive k)
  refine ⟨E,top,p,h,fun i j hij => ?_,fun D _ r hr => ?_,?_⟩
  · exact separate i j ((sameClass (h i) (h j) (hn i) (hn j)
      (repTransitive i) (repTransitive j)).mp hij)
  · obtain ⟨P,m,hm,tP⟩ := exists_pair hr
    obtain ⟨k,hk⟩ := everyPair P tP
    exact ⟨k,(sameClass hr (h k) hm (hn k) tP (repTransitive k)).mpr hk⟩
  · rw [← fourNormal]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun k => normalTest (h k) (hn k))

end Coverings

end
end Arche.Lessons.Coverings.FigureEight
