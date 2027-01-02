import Arche.Lessons.Astra.LogicComplexityHardQuestions1.Wheels
import Arche.Lessons.Complexity.CookLevin
import Mathlib.Data.Set.Card

namespace Arche.Lessons.Astra.LogicComplexityHardQuestions1.Writer
noncomputable section
open Function
open Arche.Lessons.Complexity
open TauCeti TauCeti.Computability TauCeti.BitString
open Loops (Word)
open Arche.Lessons.Astra.LogicComplexityHardQuestions1.Shared
open Arche.Lessons.Astra.LogicComplexityHardQuestions1.Wheels Arche.Lessons.Astra.LogicComplexityHardQuestions1.Matching
open Arche.Lessons.Astra.LogicComplexityHardQuestions1.Cover (Trio)
open _root_.Computability (encodeNat)
open TauCeti.Propositional

def vars (F : Formula) := nub (F.flatMap fun c => c.map Prod.fst)
def pairs (F : Formula) := (vars F).flatMap fun i => (range F).map fun j => (i,j)
def helpers (F : Formula) := range ((vars F).tail.flatMap fun _ => F)
def key (i : ℕ) (j : Word) := pair (encodeNat i) j
def x (i : ℕ) (j : Word) (b : Bool) := b :: key i j
def a (i : ℕ) (j : Word) := false :: key i j
def s (j : Word) := true :: false :: j
def g (j : Word) := true :: true :: j
def next (F : Formula) (j : Word) : Word := if true :: j = ones F.length then [] else true :: j
def tips (F : Formula) := (pairs F).flatMap fun p => [x p.1 p.2 false,x p.1 p.2 true]
def sites (F : Formula) := (pairs F).map (fun p => a p.1 p.2) ++
  (range F).map s ++ (helpers F).map g
def wheelRows (F : Formula) : List Trio := (pairs F).flatMap fun p =>
  [(x p.1 p.2 false, a p.1 p.2, a p.1 p.2),
   (x p.1 p.2 true, a p.1 (next F p.2), a p.1 p.2)]
def clauses (F : Formula) : List Trio := (places F).flatMap fun p =>
  p.2.map fun l => (x l.1 p.1 l.2,s p.1,s p.1)
def extras (F : Formula) : List Trio :=
  (tips F).flatMap fun t => (helpers F).map fun u => (t,g u,g u)
def make (F : Formula) : Input :=
  (tips F,sites F,sites F,wheelRows F ++ clauses F ++ extras F)

lemma poly_make : Poly make := by
  have v : Poly vars := Poly.nub (Poly.flatMap (Poly.id (α := Formula))
    (f := fun _ c => c.map Prod.fst) (Poly.map .snd (f := fun _ => Prod.fst) (by fun_prop)))
  have r : Poly (fun F : Formula => range F) := Poly.range .id
  have p : Poly pairs := Poly.flatMap v (f := fun F i => (range F).map fun j => (i,j))
    (Poly.map (r.comp .fst) (f := fun z j => (z.2,j)) (by fun_prop))
  have t : Poly (fun F => (vars F).tail) := by
    have h := v.listCases (.const ([] : List ℕ)) (s := fun _ _ z => z) (by fun_prop)
    convert h using 2 with F
    cases vars F <;> rfl
  have l : Poly helpers := Poly.range (Poly.flatMap t (f := fun F _ => F) .fst)
  have ht : Poly tips := Poly.flatMap p (f := fun _ z => [x z.1 z.2 false,x z.1 z.2 true])
    (by unfold x key; fun_prop)
  have hu : Poly sites := ((Poly.map p (f := fun _ z => a z.1 z.2)
    (by unfold a key; fun_prop)).listAppend (Poly.map r (f := fun _ => s)
      (by unfold s; fun_prop))).listAppend (Poly.map l (f := fun _ => g) (by unfold g; fun_prop))
  have hn : Poly fun z : Formula × (ℕ × Word) => next z.1 z.2.2 := by
    have q : Poly fun z : Formula × (ℕ × Word) => true :: z.2.2 := by fun_prop
    have r' : Poly fun z : Formula × (ℕ × Word) => ones z.1.length := Poly.ones (by fun_prop)
    simpa [next] using (q.eq r').ite (.const ([] : Word)) q
  have hw : Poly wheelRows := by
    refine Poly.flatMap p (f := fun F z => [(x z.1 z.2 false,a z.1 z.2,a z.1 z.2),
      (x z.1 z.2 true,a z.1 (next F z.2),a z.1 z.2)]) ?_
    unfold a x key
    fun_prop (disch := assumption)
  have hc : Poly clauses := Poly.flatMap (Poly.places (Poly.id (α := Formula)))
    (f := fun _ (z : Word × List Lit) => z.2.map fun (b : Lit) => (x b.1 z.1 b.2,s z.1,s z.1))
    (Poly.map (l := fun z : Formula × (Word × List Lit) => z.2.2) (by fun_prop) (f := fun z (b : Lit) => (x b.1 z.2.1 b.2,s z.2.1,s z.2.1))
      (by unfold x key s; fun_prop))
  have he : Poly extras := Poly.flatMap ht (f := fun F b => (helpers F).map fun u => (b,g u,g u))
    (Poly.map (l.comp .fst) (f := fun z u => (z.2,g u,g u)) (by unfold g; fun_prop))
  exact ht.prodMk (hu.prodMk (hu.prodMk ((hw.listAppend hc).listAppend he)))

variable (F : Formula)
abbrev V := ↥(vars F).toFinset
abbrev J := Fin F.length
def lit (i : V F) (j : J F) (b : Bool) := (i.val,b) ∈ F.get j
def tip (z : Tip (V F) F.length) := x z.1.val (ones z.2.1.val) z.2.2
def site : Site (V F) F.length → Word
  | .inl (.inl (i,j)) => a i.val (ones j.val)
  | .inl (.inr j) => s (ones j.val)
  | .inr h => g (ones h.val)
def row := rename (tip F) (site F) (site F)

lemma key_inj {i k : ℕ} {j l : Word} : key i j = key k l ↔ i = k ∧ j = l := by
  constructor
  · intro h
    have := congrArg (fun w => (value (cut w).1,(cut w).2)) h
    simpa [key,cut_pair,value_encodeNat] using this
  · rintro ⟨rfl,rfl⟩; rfl

lemma ones_inj {i j : ℕ} : ones i = ones j ↔ i = j :=
  ⟨fun h => by simpa using congrArg List.length h,congrArg _⟩

lemma tip_inj : Injective (tip F) := by
  rintro ⟨i,j,b⟩ ⟨k,l,c⟩
  simp [tip,x,key_inj,Fin.val_inj]
  tauto

lemma site_inj : Injective (site F) := by
  rintro ((⟨i,j⟩|j)|j) ((⟨k,l⟩|l)|l) <;>
    simp [site,a,s,g,key_inj,Fin.val_inj]

lemma next_ok (j : J F) : next F (ones j.val) = ones (finRotate F.length j).val := by
  suffices ∀ n : ℕ, ∀ k : Fin n,
      (if true :: ones k.val = ones n then [] else true :: ones k.val) =
        ones (finRotate n k).val from this _ _
  rintro (_|n) i
  · exact i.elim0
  rw [coe_finRotate, show true :: ones i.val = ones (i.val+1) by simp [ones,List.replicate_succ]]
  simp only [ones_inj]
  by_cases h : i = Fin.last n
  · subst i; simp [ones]
  · have hh : i.val + 1 ≠ n + 1 := fun e => h (Fin.ext (Nat.succ.inj e))
    rw [ite_eq_right hh,ite_eq_right h]
lemma mem_range' {α : Type} (l : List α) (w : Word) :
    w ∈ range l ↔ ∃ j : Fin l.length, w = ones j.val := by
  simp [range_eq,eq_comm]

lemma pair_spec (p : ℕ × Word) :
    p ∈ pairs F ↔ ∃ (i : V F) (j : J F), p = (i.val,ones j.val) := by
  simp only [pairs,List.mem_flatMap,List.mem_map,mem_range']
  constructor
  · rintro ⟨i,hi,_,⟨j,rfl⟩,rfl⟩
    exact ⟨⟨i,List.mem_toFinset.mpr hi⟩,j,rfl⟩
  · rintro ⟨i,j,rfl⟩
    exact ⟨i.val,List.mem_toFinset.mp i.property,_,⟨j,rfl⟩,rfl⟩

lemma helper_spec (w : Word) :
    w ∈ helpers F ↔ ∃ k : Helper (V F) F.length, w = ones k.val := by
  have hn : Fintype.card (V F) = (vars F).length := by
    unfold V
    rw [Fintype.card_coe,vars,List.toFinset_card_of_nodup (nub_spec _).1]
  have e : ((vars F).tail.flatMap fun _ => F).length = (Fintype.card (V F) - 1) * F.length := by
    simp [hn,List.length_flatMap, List.sum_replicate]
  rw [helpers,mem_range']
  exact iff_of_eq (congrArg (fun n => ∃ j : Fin n, w = ones j.val) e)

lemma tip_spec (w : Word) : w ∈ tips F ↔ ∃ z, tip F z = w := by
  simp only [tips,List.mem_flatMap,pair_spec,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨_,⟨i,j,rfl⟩,h⟩
    rcases h with rfl | rfl
    · exact ⟨(i,j,false),rfl⟩
    · exact ⟨(i,j,true),rfl⟩
  · rintro ⟨⟨i,j,b⟩,rfl⟩
    exact ⟨_,⟨i,j,rfl⟩,by cases b <;> simp [tip]⟩

lemma site_spec (w : Word) : w ∈ sites F ↔ ∃ z, site F z = w := by
  simp only [sites,List.mem_append,List.mem_map,pair_spec,mem_range',helper_spec]
  constructor
  · rintro ((⟨_,⟨i,j,rfl⟩,rfl⟩|⟨_,⟨j,rfl⟩,rfl⟩)|⟨_,⟨k,rfl⟩,rfl⟩)
    · exact ⟨axle i j,rfl⟩
    · exact ⟨clause j,rfl⟩
    · exact ⟨help k,rfl⟩
  · rintro ⟨((⟨i,j⟩|j)|k),rfl⟩
    · exact .inl (.inl ⟨_,⟨i,j,rfl⟩,rfl⟩)
    · exact .inl (.inr ⟨_,⟨j,rfl⟩,rfl⟩)
    · exact .inr ⟨_,⟨k,rfl⟩,rfl⟩

lemma used (j : J F) (i : ℕ) (b : Bool) (h : (i,b) ∈ F.get j) : i ∈ (vars F).toFinset :=
  List.mem_toFinset.mpr (((nub_spec _).2 i).mpr (List.mem_flatMap.mpr
    ⟨_,List.get_mem F j,List.mem_map.mpr ⟨(i,b),h,rfl⟩⟩))

lemma places_spec (p : Word × List Lit) : p ∈ places F ↔ ∃ j : J F, p = (ones j.val,F.get j) := by
  rcases p with ⟨u,l⟩
  rw [mem_places]
  constructor
  · rintro ⟨j,rfl,e⟩
    obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp e
    exact ⟨⟨j,hj⟩,rfl⟩
  · rintro ⟨j,h⟩
    cases Prod.mk.inj h with
    | intro h₁ h₂ => exact ⟨j.val,h₁,by rw [h₂]; simp⟩

lemma edge_spec (t : Trio) : t ∈ (make F).2.2.2 ↔ t ∈ row F '' edges (lit F) := by
  simp only [make, wheelRows, clauses, extras, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_cons,List.not_mem_nil,or_false,pair_spec,places_spec,tip_spec,helper_spec]
  constructor
  · rintro ((⟨_,⟨i,j,rfl⟩,he⟩|⟨_,⟨j,rfl⟩,⟨i,b⟩,h,rfl⟩)|⟨_,⟨z,rfl⟩,_,⟨l,rfl⟩,rfl⟩)
    · rcases he with rfl|rfl
      · exact ⟨_,.inl ⟨i,j,true,rfl⟩,rfl⟩
      · refine ⟨_,.inl ⟨i,j,false,rfl⟩,?_⟩
        simp [row,rename,spoke,axle,tip,site,next_ok]
    · exact ⟨_,.inr (.inl ⟨⟨i,used F j i b h⟩,j,b,h,rfl⟩),rfl⟩
    · exact ⟨_,.inr (.inr ⟨z,l,rfl⟩),rfl⟩
  · rintro ⟨_,(⟨i,j,b,rfl⟩|⟨i,j,b,h,rfl⟩|⟨z,l,rfl⟩),rfl⟩
    · refine .inl (.inl ⟨_,⟨i,j,rfl⟩,?_⟩)
      cases b <;> simp [row,rename,spoke,axle,tip,site,next_ok]
    · exact .inl (.inr ⟨_,⟨j,rfl⟩,(i.val,b),h,rfl⟩)
    · exact .inr ⟨_,⟨z,rfl⟩,_,⟨l,rfl⟩,rfl⟩

lemma count_names {α : Type} [Fintype α] (f : α → Word) (hf : Injective f) (l : List Word)
    (hl : ∀ w, w ∈ l ↔ ∃ z, f z = w) : (nub l).length = Fintype.card α := by
  have he : l.toFinset = Finset.univ.image f := by ext w; simp [hl]
  rw [length_nub,he,Finset.card_image_of_injective _ hf,Finset.card_univ]

lemma good [Nonempty (V F)] : valid (make F) := by
  have eq : (nub (tips F)).length = (nub (sites F)).length := by
    rw [count_names _ (tip_inj F) _ (tip_spec F),
      count_names _ (site_inj F) _ (site_spec F),balance]
  refine ⟨eq,eq,?_⟩
  intro t ht
  obtain ⟨e,_,rfl⟩ := (edge_spec F t).mp ht
  exact ⟨(tip_spec _ _).mpr ⟨e.1,rfl⟩,(site_spec _ _).mpr ⟨e.2.1,rfl⟩,
    (site_spec _ _).mpr ⟨e.2.2,rfl⟩⟩

lemma equivalence [Nonempty (V F)] : HasMatch (make F) ↔ ∃ τ, CookLevin.Sat τ F := by
  have hx : {w | w ∈ tips F} = tip F '' Set.univ := by ext; simp [tip_spec]
  have hy : {w | w ∈ sites F} = site F '' Set.univ := by ext; simp [site_spec]
  have he : {t | t ∈ (make F).2.2.2} = row F '' edges (lit F) := Set.ext (edge_spec F)
  change Perfect {w | w ∈ tips F} {w | w ∈ sites F} {w | w ∈ sites F}
    {t | t ∈ (make F).2.2.2} ↔ _
  rw [hx,hy,he,row,renamed (tip_inj F) (site_inj F) (site_inj F),iff_sat]
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨fun i => if h : i ∈ (vars F).toFinset then b ⟨i,h⟩ else false, ?_⟩
    intro c hc
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hc
    obtain ⟨i,h⟩ := hb j
    exact ⟨(i.val,b i),h,by simp [i.property]⟩
  · rintro ⟨τ,h⟩
    refine ⟨fun i => τ i.val,fun j => ?_⟩
    obtain ⟨⟨i,b⟩,hi,e⟩ := h _ (List.get_mem F j)
    change τ i = b at e
    subst b
    exact ⟨⟨i,used F j _ _ hi⟩,hi⟩

def yes : Input := ([],[],[],[])
def no : Input := ([[]],[[]],[[]],[])
lemma yes_mem : encode yes ∈ ThreeDM := by
  rw [encode_iff]
  refine ⟨by simp [valid,yes], ∅, ?_⟩
  simp [yes,Once]

lemma no_reject : encode no ∉ ThreeDM := by
  rw [encode_iff]
  rintro ⟨_,M,sub,h,_⟩
  obtain ⟨t,⟨ht,_⟩,_⟩ := h [] (by simp [no])
  have := sub ht
  simp [no] at this

def out (F : Formula) :=
  if decide (F = []) then yes else if decide ([] ∈ F) then no else make F

lemma out_ok : encode (out F) ∈ ThreeDM ↔ ∃ τ, CookLevin.Sat τ F := by
  by_cases e : F = []
  · subst F
    simp [out,yes_mem,CookLevin.sat_nil]
  by_cases h : [] ∈ F
  · rw [out, show decide (F = []) = false from decide_eq_false e,
      decide_eq_true h]
    simp only [Bool.false_eq_true, ↓reduceIte, no_reject, false_iff, not_exists]
    intro τ H
    simpa using H [] h
  have hn : Nonempty (V F) := by
    obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil _ e
    obtain ⟨⟨i,b⟩,hi⟩ := List.exists_mem_of_ne_nil c (by rintro rfl; exact h hc)
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hc
    exact ⟨⟨i,used F j i b hi⟩⟩
  simp [out,e,h,encode_iff,good,equivalence]

lemma poly_out : Poly out := by
  have h := Poly.any (Poly.id (α := Formula)) (f := fun _ c => decide (c = []))
    (Poly.eq .snd (.const _))
  have hh : Poly fun F : Formula => decide ([] ∈ F) := by
    convert h using 2 with G
    rw [Bool.eq_iff_iff]; simp
  exact ((Poly.id (α := Formula)).eq (.const [])).ite (.const _) (hh.ite (.const _) poly_make)

def solve (w : Word) : Word := (parse w).elim [] (fun G => encode (out G))

theorem reduction : PolyTimeReducible satLang ThreeDM := by
  refine reducible_iff_poly.mpr ⟨solve,?_,fun w => ?_⟩
  · exact Poly.optElim (Poly.parse .id) (.const _) (s := fun _ G => encode (out G))
      (poly_encode (poly_out.comp .snd))
  · unfold solve
    cases e : parse w with
    | none =>
      refine iff_of_false ?_ Matching.invalid
      intro hw
      obtain ⟨G,hG,_⟩ := mem_satLang_iff.mp hw
      rw [← hG,parse_encodeCNF] at e
      contradiction
    | some G =>
      have he := parse_eq_some_iff.mp e
      rw [he,encodeCNF_mem_satLang_iff,satisfiable_iff]
      simpa only [Option.elim_some,models_cnfOfLists_iff,CookLevin.Sat] using (out_ok G).symm

theorem certificate : NPComplete ThreeDM ∧ NPComplete Cover.X3C := by
  have h := NpFacts.complete_of_reducible CookLevin.sat_complete Matching.inNP reduction
  exact ⟨h,NpFacts.complete_of_reducible h Cover.inNP Matching.reduction⟩

end
end Arche.Lessons.Astra.LogicComplexityHardQuestions1.Writer
