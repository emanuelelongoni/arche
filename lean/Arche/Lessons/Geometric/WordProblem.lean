import Mathlib
import TauCeti.GroupTheory.FreeGroup.Computability
import Arche.Lessons.Undecidable.Listable
import Arche.Lessons.Geometric.ResiduallyFinite

/-!
# The word problem of a residually finite group with finitely many relations

The two searches of `grp.geometric.word-problem.proof`. `positive` and `negative` say what the two
searches look for, `products` and `permutations` that they find the right words. `Derives` and
`Moves` are the tests on finite data that the program carries out: a list of conjugates of
relations, and tables of permutations of `m` points with their inverses. Both tests are primitive
recursive, and part (c) of `logic.diagonal.listable` combines the two lists.
-/

namespace Arche.Lessons.Geometric.WordProblem

open PresentedGroup Equiv
open Arche.Lessons.Undecidable.Listable (Listed listProjection both)
open Arche.Lessons.Geometric.ResiduallyFinite (RF)
variable {k : ℕ}
/-- Words in the letters `x_i` and `x_i⁻¹`; `(i, true)` is `x_i`. -/
abbrev Word (k : ℕ) := List (Fin k × Bool)
abbrev F (k : ℕ) := FreeGroup (Fin k)
/-- A finite list of conjugates `u r^{±1} u⁻¹`, given by `u`, `r` and the sign. -/
abbrev ProofCode (k : ℕ) := List (Word k × Word k × Bool)

def factor (p : Word k × Word k × Bool) : F k :=
  let u := FreeGroup.mk p.1
  let r := FreeGroup.mk p.2.1
  let t := u*r*u⁻¹
  if p.2.2 then t else t⁻¹

variable (R : Finset (F k))
/-- The word is `e` in the group `G = ⟨x_1, …, x_k | R⟩`. -/
def trivialWord (w : Word k) := PresentedGroup.mk (R : Set (F k)) (FreeGroup.mk w) = 1

/-- In the free group the word is a product of conjugates of relations and their inverses. -/
def positive (w : Word k) := ∃ l : ProofCode k,
  (∀ p ∈ l, FreeGroup.mk p.2.1 ∈ R) ∧
  (l.map factor).prod.toWord = FreeGroup.reduce w

lemma products (w : Word k) : positive R w ↔ trivialWord R w := by
  unfold trivialWord positive
  simp only [← FreeGroup.toWord_mk,FreeGroup.toWord_inj]
  constructor
  · rintro ⟨l,h,e⟩
    rw [← e,map_list_prod]
    apply List.prod_eq_one
    intro g hg
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hg
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    have hr := PresentedGroup.one_of_mem (rels := (R : Set (F k))) (h p hp)
    unfold factor
    split <;> simp only [map_inv,map_mul,hr,mul_one,mul_inv_cancel,inv_one]
  · intro h
    have aux {x : F k} (hx : x ∈ Subgroup.normalClosure (R : Set (F k))) :
        ∃ l : ProofCode k, (∀ p ∈ l, FreeGroup.mk p.2.1 ∈ R) ∧ (l.map factor).prod = x := by
      unfold Subgroup.normalClosure at hx
      induction hx using Subgroup.closure_induction_left with
      | one => exact ⟨[],by simp⟩
      | mul_left a ha y _ ih =>
        obtain ⟨r,hr,hc⟩ := Group.mem_conjugatesOfSet_iff.mp ha
        obtain ⟨u,rfl⟩ := isConj_iff.mp hc
        obtain ⟨l,hl,rfl⟩ := ih
        refine ⟨(u.toWord,r.toWord,true)::l,?_,by
          simp only [List.map_cons,List.prod_cons,factor,FreeGroup.mk_toWord,↓reduceIte]⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl|hp
        · simpa only [FreeGroup.mk_toWord] using (show r ∈ R from hr)
        · exact hl p hp
      | inv_mul_cancel a ha y _ ih =>
        obtain ⟨r,hr,hc⟩ := Group.mem_conjugatesOfSet_iff.mp ha
        obtain ⟨u,rfl⟩ := isConj_iff.mp hc
        obtain ⟨l,hl,rfl⟩ := ih
        refine ⟨(u.toWord,r.toWord,false)::l,?_,by
          simp only [List.map_cons,List.prod_cons,factor,FreeGroup.mk_toWord,↓reduceIte,Bool.false_eq_true]⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl|hp
        · simpa only [FreeGroup.mk_toWord] using (show r ∈ R from hr)
        · exact hl p hp
    exact aux (PresentedGroup.mk_eq_one_iff.mp h)

/-- For some `m` that is at least the length of the word, permutations of `m` points satisfy the
relations and give an image of the word that is not the identity. -/
def negative (w : Word k) := ∃ m : ℕ, 1 ≤ m ∧ w.length ≤ m ∧
  ∃ σ : Fin k → Perm (Fin m), (∀ r ∈ R, FreeGroup.lift σ r = 1) ∧
    FreeGroup.lift σ (FreeGroup.mk w) ≠ 1

lemma permutations (h : RF (PresentedGroup (R : Set (F k)))) (w : Word k) :
    negative R w ↔ ¬ trivialWord R w := by
  constructor
  · rintro ⟨m,_,_,σ,hr,hne⟩ he
    let p := PresentedGroup.toGroup (rels := (R : Set (F k))) (f := σ) hr
    apply hne
    exact (congrArg p he).trans (map_one p)
  · intro hn
    obtain ⟨Q,gQ,hQ,p,hp⟩ := h _ hn
    let _ := Fintype.ofFinite Q
    let D := Fin (w.length+1)
    let m := Fintype.card (Q ⊕ D)
    let e := (Fintype.equivFin (Q ⊕ D)).permCongrHom
    let reg := MulAction.toPermHom Q Q
    let j := (Perm.sumCongrHom Q D).comp (reg.prod (1 : Q →* Perm D))
    have hj : Function.Injective j := by
      intro x y he
      have hh := Perm.sumCongrHom_injective he
      have hxy : reg x = reg y := congrArg Prod.fst hh
      have eq : x * (1 : Q) = y * 1 := DFunLike.congr_fun hxy 1
      simpa using eq
    let q := e.toMonoidHom.comp (j.comp p)
    let σ := fun i : Fin k => q (PresentedGroup.of i)
    have lift : FreeGroup.lift σ = q.comp (PresentedGroup.mk (R : Set (F k))) := by
      ext i
      simp [σ,PresentedGroup.of]
    have hm : w.length+1 ≤ m := by simp [m,D]
    refine ⟨m,by omega,by omega,σ,?_,?_⟩
    · intro r hr
      rw [lift,MonoidHom.comp_apply,PresentedGroup.one_of_mem hr,map_one]
    · rw [lift,MonoidHom.comp_apply]
      exact fun he => hp ((e.injective.comp hj) (he.trans (map_one (e.toMonoidHom.comp j)).symm))

/-! ### Step 1: the test for a product of conjugates -/

/-- The relations as words. -/
noncomputable def rels : List (Word k) := R.toList.map FreeGroup.toWord

/-- The word `u r^{±1} u⁻¹`. -/
def factorWord (p : Word k × Word k × Bool) : Word k :=
  p.1 ++ (cond p.2.2 p.2.1 (FreeGroup.invRev p.2.1) ++ FreeGroup.invRev p.1)

lemma mk_factorWord (p : Word k × Word k × Bool) : FreeGroup.mk (factorWord p) = factor p := by
  obtain ⟨u, r, b⟩ := p
  cases b <;> simp [factorWord, factor, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, mul_assoc]

lemma mk_flatMap (l : ProofCode k) :
    FreeGroup.mk (l.flatMap factorWord) = (l.map factor).prod := by
  induction l with
  | nil => rfl
  | cons p l ih => simp [← FreeGroup.mul_mk, mk_factorWord, ih]

/-- The test: all `r` are relations, and cancelling gives the same reduced word. -/
def Derives (w : Word k) (l : ProofCode k) : Prop :=
  (∀ p ∈ l, ∃ r ∈ rels R, p.2.1 = r) ∧ FreeGroup.mk (l.flatMap factorWord) = FreeGroup.mk w

lemma derives_iff (w : Word k) : positive R w ↔ ∃ l, Derives R w l := by
  constructor
  · rintro ⟨l, h, e⟩
    refine ⟨l.map fun p => (p.1, FreeGroup.reduce p.2.1, p.2.2), ?_, ?_⟩
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact ⟨_, List.mem_map.mpr ⟨_, Finset.mem_toList.mpr (h q hq), rfl⟩, by simp⟩
    · rw [mk_flatMap, List.map_map, ← FreeGroup.toWord_inj, FreeGroup.toWord_mk, ← e]
      congr 3
      funext p
      simp [factor, FreeGroup.reduce.self]
  · rintro ⟨l, h, e⟩
    refine ⟨l, fun p hp => ?_, by rw [← mk_flatMap, e, FreeGroup.toWord_mk]⟩
    obtain ⟨r, hr, e⟩ := h p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    rw [e, FreeGroup.mk_toWord]
    exact Finset.mem_toList.mp hx

lemma primrec_factorWord : Primrec (factorWord : Word k × Word k × Bool → Word k) := by
  have hr : Primrec fun p : Word k × Word k × Bool => p.2.1 := Primrec.fst.comp Primrec.snd
  exact Primrec.list_append.comp Primrec.fst (Primrec.list_append.comp
    (Primrec.cond (Primrec.snd.comp Primrec.snd) hr (FreeGroup.primrec_invRev.comp hr))
    (FreeGroup.primrec_invRev.comp Primrec.fst))

/-- The first test can be carried out by a program. -/
theorem primrec_derives : PrimrecRel (Derives R) := by
  have h1 : PrimrecPred fun p : Word k × Word k × Bool => ∃ r ∈ rels R, p.2.1 = r :=
    (((Primrec.eq (α := Word k)).swap.exists_mem_list.comp (Primrec.const (rels R))
      (Primrec.fst.comp Primrec.snd)).of_eq fun p => by simp [eq_comm])
  have h2 : PrimrecPred fun q : Word k × ProofCode k => ∀ p ∈ q.2, ∃ r ∈ rels R, p.2.1 = r :=
    h1.forall_mem_list.comp Primrec.snd
  have h3 : PrimrecPred fun q : Word k × ProofCode k =>
      FreeGroup.mk (q.2.flatMap factorWord) = FreeGroup.mk q.1 :=
    FreeGroup.primrecRel_mk_eq_mk.comp
      (Primrec.list_flatMap Primrec.snd (primrec_factorWord.comp Primrec.snd).to₂) Primrec.fst
  exact h2.and h3

/-! ### Step 2: the test for permutations -/

/-- `m`, the tables of `k` permutations of `0, …, m-1`, and the tables of their inverses. -/
abbrev Tables (k : ℕ) := ℕ × (Fin k → List ℕ) × (Fin k → List ℕ)

/-- The image of a point under a word. -/
def act (t : Tables k) (w : Word k) (x : ℕ) : ℕ :=
  w.foldr (fun a y => cond a.2 ((t.2.1 a.1).getD y 0) ((t.2.2 a.1).getD y 0)) x

/-- The tables belong to permutations of `m` points and to their inverses. -/
def Valid (t : Tables k) : Prop := ∀ i ∈ List.finRange k, ∀ x ∈ List.range t.1,
  ((t.2.1 i).getD x 0 < t.1 ∧ (t.2.2 i).getD x 0 < t.1) ∧
  (t.2.2 i).getD ((t.2.1 i).getD x 0) 0 = x ∧ (t.2.1 i).getD ((t.2.2 i).getD x 0) 0 = x

/-- The test: the word is not longer than `m`, the permutations satisfy the relations, and the word
moves a point. -/
def Moves (w : Word k) (t : Tables k) : Prop :=
  (1 ≤ t.1 ∧ w.length ≤ t.1) ∧ Valid t ∧
  (∀ r ∈ rels R, ∀ x ∈ List.range t.1, act t r x = x) ∧ ∃ x ∈ List.range t.1, act t w x ≠ x

lemma act_eq {m : ℕ} (σ : Fin k → Perm (Fin m)) (t : Tables k)
    (h : ∀ i (x : Fin m), (t.2.1 i).getD x 0 = σ i x ∧ (t.2.2 i).getD x 0 = (σ i)⁻¹ x)
    (w : Word k) (x : Fin m) : act t w x = FreeGroup.lift σ (FreeGroup.mk w) x := by
  induction w with
  | nil => simp [act]
  | cons a w ih =>
    obtain ⟨i, b⟩ := a
    rw [FreeGroup.lift_mk] at ih ⊢
    rw [act, List.foldr_cons, ← act, ih, List.map_cons, List.prod_cons, Perm.mul_apply]
    cases b
    · exact (h i _).2
    · exact (h i _).1

lemma moves_iff (w : Word k) : negative R w ↔ ∃ t, Moves R w t := by
  constructor
  · rintro ⟨m, h1, hw, σ, hr, hn⟩
    let table (f : Fin m → Fin m) : List ℕ := List.ofFn fun x => (f x : ℕ)
    have get (f : Fin m → Fin m) (x : Fin m) : (table f).getD x 0 = f x := by
      simp [table, List.getD_eq_getElem?_getD]
    let t : Tables k := (m, fun i => table (σ i), fun i => table ⇑(σ i)⁻¹)
    have h (i) (x : Fin m) : (t.2.1 i).getD x 0 = σ i x ∧ (t.2.2 i).getD x 0 = (σ i)⁻¹ x :=
      ⟨get _ x, get _ x⟩
    refine ⟨t, ⟨h1, hw⟩, fun i _ x hx => ?_, fun r hr' x hx => ?_, ?_⟩
    · lift x to Fin m using List.mem_range.mp hx
      rw [(h i x).1, (h i x).2, (h i _).2, (h i _).1]
      simp [t]
    · lift x to Fin m using List.mem_range.mp hx
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr'
      rw [act_eq σ t h, FreeGroup.mk_toWord, hr g (Finset.mem_toList.mp hg)]
      rfl
    · by_contra! hc
      refine hn (Equiv.ext fun x => Fin.ext ?_)
      rw [← act_eq σ t h]
      exact hc x (List.mem_range.mpr x.2)
  · rintro ⟨⟨m, s, s'⟩, ⟨h1, hw⟩, hv, hr, y, hy, hm⟩
    have v (i) (x : Fin m) := hv i (List.mem_finRange i) x (List.mem_range.mpr x.2)
    let σ (i : Fin k) : Perm (Fin m) :=
      { toFun := fun x => ⟨_, (v i x).1.1⟩
        invFun := fun x => ⟨_, (v i x).1.2⟩
        left_inv := fun x => Fin.ext (v i x).2.1
        right_inv := fun x => Fin.ext (v i x).2.2 }
    have h (i) (x : Fin m) : (s i).getD x 0 = σ i x ∧ (s' i).getD x 0 = (σ i)⁻¹ x := ⟨rfl, rfl⟩
    refine ⟨m, h1, hw, σ, fun r hr' => Equiv.ext fun x => Fin.ext ?_, fun hc => hm ?_⟩
    · have := act_eq σ (m, s, s') h r.toWord x
      rw [FreeGroup.mk_toWord] at this
      rw [← this]
      exact hr _ (List.mem_map.mpr ⟨r, Finset.mem_toList.mpr hr', rfl⟩) x
        (List.mem_range.mpr x.2)
    · lift y to Fin m using List.mem_range.mp hy
      rw [act_eq σ (m, s, s') h, hc]
      rfl

/-- The entry of a table, as a function of all data. -/
lemma primrec_entry {A : Type*} [Primcodable A] {s : A → Fin k → List ℕ} {i : A → Fin k}
    {x : A → ℕ} (hs : Primrec s) (hi : Primrec i) (hx : Primrec x) :
    Primrec fun a => (s a (i a)).getD (x a) 0 :=
  (Primrec.list_getD 0).comp (Primrec.fin_app.comp hs hi) hx

lemma primrec_act {A : Type*} [Primcodable A] {t : A → Tables k} {w : A → Word k} {x : A → ℕ}
    (ht : Primrec t) (hw : Primrec w) (hx : Primrec x) :
    Primrec fun a => act (t a) (w a) (x a) := by
  have ha : Primrec fun p : A × ((Fin k × Bool) × ℕ) => p.2.1 := Primrec.fst.comp Primrec.snd
  have hy : Primrec fun p : A × ((Fin k × Bool) × ℕ) => p.2.2 := Primrec.snd.comp Primrec.snd
  have ht' : Primrec fun p : A × ((Fin k × Bool) × ℕ) => t p.1 := ht.comp Primrec.fst
  exact Primrec.list_foldr hw hx (Primrec.cond (Primrec.snd.comp ha)
    (primrec_entry (Primrec.fst.comp (Primrec.snd.comp ht')) (Primrec.fst.comp ha) hy)
    (primrec_entry (Primrec.snd.comp (Primrec.snd.comp ht')) (Primrec.fst.comp ha) hy)).to₂

lemma primrec_valid : PrimrecPred (Valid : Tables k → Prop) := by
  let A := ℕ × Fin k × Tables k
  have hx : Primrec fun a : A => a.1 := Primrec.fst
  have hi : Primrec fun a : A => a.2.1 := Primrec.fst.comp Primrec.snd
  have ht : Primrec fun a : A => a.2.2 := Primrec.snd.comp Primrec.snd
  have hm : Primrec fun a : A => a.2.2.1 := Primrec.fst.comp ht
  have hs : Primrec fun a : A => a.2.2.2.1 := Primrec.fst.comp (Primrec.snd.comp ht)
  have hs' : Primrec fun a : A => a.2.2.2.2 := Primrec.snd.comp (Primrec.snd.comp ht)
  have e := primrec_entry hs hi hx
  have e' := primrec_entry hs' hi hx
  have inner : PrimrecRel fun (x : ℕ) (p : Fin k × Tables k) =>
      ((p.2.2.1 p.1).getD x 0 < p.2.1 ∧ (p.2.2.2 p.1).getD x 0 < p.2.1) ∧
      (p.2.2.2 p.1).getD ((p.2.2.1 p.1).getD x 0) 0 = x ∧
      (p.2.2.1 p.1).getD ((p.2.2.2 p.1).getD x 0) 0 = x :=
    ((Primrec.nat_lt.comp e hm).and (Primrec.nat_lt.comp e' hm)).and
      ((Primrec.eq.comp (primrec_entry hs' hi e) hx).and
        (Primrec.eq.comp (primrec_entry hs hi e') hx))
  have middle : PrimrecRel fun (i : Fin k) (t : Tables k) => ∀ x ∈ List.range t.1,
      ((t.2.1 i).getD x 0 < t.1 ∧ (t.2.2 i).getD x 0 < t.1) ∧
      (t.2.2 i).getD ((t.2.1 i).getD x 0) 0 = x ∧
      (t.2.1 i).getD ((t.2.2 i).getD x 0) 0 = x :=
    inner.forall_mem_list.comp (Primrec.list_range.comp (Primrec.fst.comp Primrec.snd)) Primrec.id
  exact middle.forall_mem_list.comp (Primrec.const _) Primrec.id

/-- The second test can be carried out by a program. -/
theorem primrec_moves : PrimrecRel (Moves R) := by
  have fixes : PrimrecRel fun (x : ℕ) (p : Word k × Tables k) => act p.2 p.1 x = x :=
    Primrec.eq.comp (primrec_act (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)
      Primrec.fst) Primrec.fst
  have all : PrimrecRel fun (r : Word k) (t : Tables k) => ∀ x ∈ List.range t.1, act t r x = x :=
    fixes.forall_mem_list.comp (Primrec.list_range.comp (Primrec.fst.comp Primrec.snd)) Primrec.id
  have some : PrimrecRel fun (w : Word k) (t : Tables k) => ∃ x ∈ List.range t.1, act t w x ≠ x :=
    PrimrecRel.exists_mem_list (R := fun (x : ℕ) (p : Word k × Tables k) => act p.2 p.1 x ≠ x)
      fixes.not |>.comp (Primrec.list_range.comp (Primrec.fst.comp Primrec.snd)) Primrec.id
  have hm : Primrec fun p : Word k × Tables k => p.2.1 := Primrec.fst.comp Primrec.snd
  exact ((Primrec.nat_le.comp (Primrec.const 1) hm).and
    (Primrec.nat_le.comp (Primrec.list_length.comp Primrec.fst) hm)).and
    ((primrec_valid.comp Primrec.snd).and
      ((all.forall_mem_list.comp (Primrec.const (rels R)) Primrec.snd).and some))

/-! ### Step 3: the decision -/

/-- The word with the number `n`. Every word has a number. -/
def word (n : ℕ) : Word k := (Encodable.decode n).getD []

lemma word_encode (w : Word k) : word (Encodable.encode w) = w := by simp [word]

/-- What a search with a primitive recursive test finds can be listed. -/
lemma listed_search {C : Type} [Primcodable C] {Q : Word k → C → Prop} (hQ : PrimrecRel Q) :
    Listed fun n => ∃ c, Q (word n) c := by
  classical
  apply listProjection
  refine ⟨fun p => ∃ c ∈ (Encodable.decode (α := C) p.2).toList, Q (word p.1) c, ?_, fun n => ?_⟩
  · have hw : Primrec fun p : ℕ × ℕ => (word p.1 : Word k) :=
      Primrec.option_getD.comp (Primrec.decode.comp Primrec.fst) (Primrec.const [])
    have hQ' : PrimrecRel fun (c : C) (w : Word k) => Q w c := hQ.swap
    have := hQ'.exists_mem_list.comp
      (Primrec.optionToList.comp (Primrec.decode.comp Primrec.snd)) hw
    exact this.computablePred
  · constructor
    · rintro ⟨c, hc⟩
      exact ⟨Encodable.encode c, c, by simp, hc⟩
    · rintro ⟨_, c, _, hc⟩
      exact ⟨c, hc⟩

/-- grp.geometric.word-problem.proof. For a residually finite group with finitely many generators
and relations a program decides which words are `e`. -/
theorem decision (h : RF (PresentedGroup (R : Set (F k)))) : ComputablePred (trivialWord R) := by
  -- Step 1: the words that are `e` can be listed.
  have yes : Listed fun n => trivialWord R (word n) := by
    have := listed_search (primrec_derives R)
    simpa only [← derives_iff, products] using this
  -- Step 2: the other words can be listed.
  have no : Listed fun n => ¬ trivialWord R (word n) := by
    have := listed_search (primrec_moves R)
    simpa only [← moves_iff, permutations R h] using this
  -- Step 3: part (c) of logic.diagonal.listable.
  obtain ⟨d, hd⟩ := both.mpr ⟨yes, no⟩
  have : ComputablePred fun w : Word k => trivialWord R (word (Encodable.encode w)) :=
    ⟨fun w => d _, hd.comp Computable.encode⟩
  simpa only [word_encode] using this

end Arche.Lessons.Geometric.WordProblem
