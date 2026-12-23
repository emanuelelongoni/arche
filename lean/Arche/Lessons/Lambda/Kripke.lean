import Mathlib

namespace Arche.Lessons.Lambda.Kripke
inductive F where
 | p : ℕ → F
 | bot
 | conj : F → F → F
 | disj : F → F → F
 | imp : F → F → F
 deriving DecidableEq
open F
def neg (a : F) := imp a bot

inductive D : Set F → F → Prop where
 | hyp {g a} : a ∈ g → D g a
 | pair {g a b} : D g a → D g b → D g (conj a b)
 | fst {g a b} : D g (conj a b) → D g a
 | snd {g a b} : D g (conj a b) → D g b
 | left {g a b} : D g a → D g (disj a b)
 | right {g a b} : D g b → D g (disj a b)
 | casesOnOr {g a b c} : D g (disj a b) → D (insert a g) c → D (insert b g) c → D g c
 | intro {g a b} : D (insert a g) b → D g (imp a b)
 | mp {g a b} : D g (imp a b) → D g a → D g b
 | absurd {g a} : D g bot → D g a

variable {g h : Set F} {a b : F}
lemma D.weaken (d : D g a) (s : g ⊆ h) : D h a := by
 induction d generalizing h with
 | hyp m => exact .hyp (s m)
 | pair _ _ i j => exact .pair (i s) (j s)
 | fst _ i => exact .fst (i s)
 | snd _ i => exact .snd (i s)
 | left _ i => exact .left (i s)
 | right _ i => exact .right (i s)
 | casesOnOr _ _ _ i j k => exact .casesOnOr (i s) (j (Set.insert_subset_insert s)) (k (Set.insert_subset_insert s))
 | intro _ i => exact .intro (i (Set.insert_subset_insert s))
 | mp _ _ i j => exact .mp (i s) (j s)
 | absurd _ i => exact .absurd (i s)

structure Val (W : Type) [PartialOrder W] where
 v : ℕ → W → Prop
 mono : ∀ i {w u}, w ≤ u → v i w → v i u
variable {W : Type} [PartialOrder W] (V : Val W)
def forces : F → W → Prop
 | p i, w => V.v i w
 | bot, _ => False
 | conj x y, w => forces x w ∧ forces y w
 | disj x y, w => forces x w ∨ forces y w
 | imp x y, w => ∀ u, w ≤ u → forces x u → forces y u

lemma persist {w u : W} (l : w ≤ u) (d : forces V a w) : forces V a u := by
 induction a <;> simp only [forces] at *
 · exact V.mono _ l d
 · exact ⟨by solve_by_elim [d.1], by solve_by_elim [d.2]⟩
 · exact d.imp (by assumption) (by assumption)
 · exact fun z e => d z (l.trans e)

lemma sound (d : D g a) (w : W) (s : ∀ x ∈ g, forces V x w) : forces V a w := by
 induction d generalizing w with
 | hyp m => exact s _ m
 | pair _ _ i j => exact ⟨i w s,j w s⟩
 | fst _ i => exact (i w s).1
 | snd _ i => exact (i w s).2
 | left _ i => exact Or.inl (i w s)
 | right _ i => exact Or.inr (i w s)
 | casesOnOr _ _ _ i j k =>
   rcases i w s with l|r
   · apply j w; simp [l]; exact s
   · apply k w; simp [r]; exact s
 | intro _ i =>
   intro u l t
   apply i u
   simp only [Set.forall_mem_insert]
   exact ⟨t, fun x m => persist V l (s x m)⟩
 | mp _ _ i j => exact i w s w le_rfl (j w s)
 | absurd _ i => exact False.elim (i w s)

def parts : F → Finset F
 | p n => {p n}
 | bot => {bot}
 | conj x y => insert (conj x y) (parts x ∪ parts y)
 | disj x y => insert (disj x y) (parts x ∪ parts y)
 | imp x y => insert (imp x y) (parts x ∪ parts y)

lemma selfPart (x) : x ∈ parts x := by cases x <;> simp [parts]
lemma closed {x y} (m : x ∈ parts y) : parts x ⊆ parts y := by
 induction y with
 | p | bot => simp [parts] at m; subst x; exact le_rfl
 | _ _ _ i j =>
   simp only [parts, Finset.mem_insert, Finset.mem_union] at m
   rcases m with rfl|l|r
   · exact le_rfl
   · simp only [parts]; exact (i l).trans (Finset.Subset.trans Finset.subset_union_left (Finset.subset_insert ..))
   · simp only [parts]; exact (j r).trans (Finset.Subset.trans Finset.subset_union_right (Finset.subset_insert ..))

def states (t : F) : Set (Set F) := {u | u ⊆ ↑(parts t) ∧ ¬ D u bot ∧
 (∀ x ∈ parts t, D u x → x ∈ u) ∧ ∀ x y, disj x y ∈ u → x ∈ u ∨ y ∈ u}

variable {t : F}
lemma extendState (s : g ⊆ ↑(parts t)) (n : ¬ D g a) :
 ∃ u : states t, g ⊆ u.val ∧ ¬ D u.val a := by
 let S : Set (Set F) := {u | g ⊆ u ∧ u ⊆ ↑(parts t) ∧ ¬ D u a}
 have fin : S.Finite := (parts t).finite_toSet.powerset.subset fun _ m => m.2.1
 obtain ⟨u,⟨gu,ut,nu⟩,maxu⟩ := fin.exists_maximal ⟨g,Set.Subset.rfl,s,n⟩
 have add (x) (m : x ∈ parts t) (e : x ∉ u) : D (insert x u) a := by
   by_contra q
   have sub := Set.subset_insert x u
   exact e (maxu (y := insert x u) ⟨gu.trans sub,Set.insert_subset m ut,q⟩ sub (Set.mem_insert ..))
 refine ⟨⟨u,ut,fun d => nu (.absurd d),?_,?_⟩,gu,nu⟩
 · intro x m d
   by_contra e
   exact nu (.mp (.intro (add x m e)) d)
 · intro x y m
   have z := closed (y := t) (x := disj x y) (ut m)
   by_contra! e
   exact nu (.casesOnOr (.hyp m) (add x (z (by simp [parts,selfPart])) e.1)
     (add y (z (by simp [parts,selfPart])) e.2))

def canonical (t) : Val (states t) := ⟨fun i u => p i ∈ u.val,fun _ _ _ l m => l m⟩

lemma truth (s : parts a ⊆ parts t) (u : states t) :
 forces (canonical t) a u ↔ a ∈ u.val := by
 have mem := s (selfPart a)
 induction a generalizing u with
 | p => rfl
 | bot => exact iff_of_false id fun m => u.property.2.1 (.hyp m)
 | conj x y i j | disj x y i j | imp x y i j =>
   have sx : parts x ⊆ parts t := fun z m => s (by simp [parts,m])
   have sy : parts y ⊆ parts t := fun z m => s (by simp [parts,m])
   have ix := fun v => i sx v (sx (selfPart x))
   have iy := fun v => j sy v (sy (selfPart y))
   have cl := u.property.2.2.1
   simp only [forces,ix,iy]
   first
   | exact ⟨fun h => cl _ mem (.pair (.hyp h.1) (.hyp h.2)),fun h =>
       ⟨cl _ (sx (selfPart x)) (.fst (.hyp h)),cl _ (sy (selfPart y)) (.snd (.hyp h))⟩⟩
   | exact ⟨fun h => h.elim (fun l => cl _ mem (.left (.hyp l))) (fun r => cl _ mem (.right (.hyp r))),
       u.property.2.2.2 _ _⟩
   | constructor
     · intro f
       by_contra e
       have n : ¬ D (insert x u.val) y := fun d => e (cl _ mem (.intro d))
       obtain ⟨v,l,q⟩ := extendState (t := t) (Set.insert_subset (sx (selfPart x)) u.property.1) n
       exact q (.hyp (f v ((Set.subset_insert ..).trans l) (l (Set.mem_insert ..))))
     · intro h v l m
       exact v.property.2.2.1 _ (sy (selfPart y)) (.mp (.hyp (l h)) (.hyp m))

lemma finiteStates (t) : (states t).Finite :=
 (parts t).finite_toSet.powerset.subset fun _ m => m.1

/-- logic.lambda.kripke.proof, soundness and finite completeness. -/
theorem kripke (x) : D ∅ x ↔ ∀ (U : Type) [PartialOrder U] [Finite U] (v : Val U) (w : U), forces v x w := by
 constructor
 · intro d U _ _ v w
   exact sound v d w (by simp)
 · intro h
   by_contra n
   obtain ⟨u,_,e⟩ := extendState (t := x) (by simp) n
   let _ := (finiteStates x).to_subtype
   exact e (.hyp ((truth (t := x) (a := x) le_rfl u).mp (h _ (canonical x) u)))

-- Search inclusion models with inherited atomic membership.
def test (S : Finset (Finset F)) : F → Finset F → Bool
 | p n, w => decide (p n ∈ w)
 | bot, _ => false
 | conj x y, w => test S x w && test S y w
 | disj x y, w => test S x w || test S y w
 | imp x y, w => decide (∀ u ∈ S, w ⊆ u → test S x u = true → test S y u = true)

lemma testModel (S : Finset (Finset F)) (f : W → Finset F)
 (atom : ∀ i w, V.v i w ↔ p i ∈ f w)
 (ord : ∀ u v, u ≤ v ↔ f u ⊆ f v)
 (onto : ∀ z, z ∈ S ↔ ∃ u, f u = z) (x : F) (w : W) :
 test S x (f w) = true ↔ forces V x w := by
 induction x generalizing w with
 | p => simp [test,forces,atom]
 | bot => simp [test,forces]
 | conj _ _ i j | disj _ _ i j => simp [test,forces,i,j]
 | imp x y i j =>
   simp only [test,decide_eq_true_eq,onto,forces]
   simp [← ord,i,j]

def check (x : F) := decide (∀ S ∈ (parts x).powerset.powerset, ∀ w ∈ S, test S x w = true)

/-- logic.lambda.kripke.proof, effective bounded finite model test. -/
theorem correct (x) : check x = true ↔ D ∅ x := by
 simp only [check,decide_eq_true_eq]
 constructor
 · intro h
   by_contra n
   obtain ⟨u,_,e⟩ := extendState (t := x) (by simp) n
   let f := fun v : states x => ((parts x).finite_toSet.subset v.property.1).toFinset
   have eq (v) : (↑(f v) : Set F) = v.val := Set.Finite.coe_toFinset _
   let S := (finiteStates x).toFinset.attach.image fun v => f ⟨v.val,(Set.Finite.mem_toFinset _).mp v.property⟩
   have onto (z) : z ∈ S ↔ ∃ v, f v = z := by
     simp only [S,Finset.mem_image,Finset.mem_attach,true_and]
     constructor
     · rintro ⟨v,rfl⟩; exact ⟨_,rfl⟩
     · rintro ⟨v,rfl⟩; exact ⟨⟨v.val,by simp⟩,rfl⟩
   have sub : S ∈ (parts x).powerset.powerset := by
     apply Finset.mem_powerset.mpr
     intro z m
     obtain ⟨v,rfl⟩ := (onto z).mp m
     apply Finset.mem_powerset.mpr
     exact Finset.coe_subset.mp (by rw [eq]; exact v.property.1)
   have k := testModel (canonical x) S f
     (fun i v => by change p i ∈ v.val ↔ p i ∈ (↑(f v) : Set F); rw [eq])
     (fun v w => by rw [← Finset.coe_subset,eq,eq]; rfl) onto x u
   exact e (.hyp ((truth (a := x) (t := x) le_rfl u).mp
     (k.mp (h S sub _ ((onto _).mpr ⟨u,rfl⟩)))))
 · intro d S _ w m
   let v : Val S := ⟨fun i u => p i ∈ u.val,fun _ _ _ l z => l z⟩
   exact (testModel v S Subtype.val (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
     (by simp) x ⟨w,m⟩).mpr (sound v d _ (by simp))
/-- logic.lambda.kripke.proof including the decision procedure. -/
theorem finiteDecision (x) :
 (D ∅ x ↔ ∀ (U : Type) [PartialOrder U] [Finite U] (v : Val U) (w : U), forces v x w) ∧
 (check x = true ↔ D ∅ x) := ⟨kripke x,correct x⟩
end Arche.Lessons.Lambda.Kripke
