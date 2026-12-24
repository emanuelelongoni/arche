import Arche.Lessons.Complexity.ThreeSat
import Arche.Lessons.SumCheck.Counting
import Arche.Lessons.SumCheck.Modular

/-!
# The clauses for the protocol, and their polynomial on a machine

Clauses with a variable and its negation are deleted, repeated literals too. Then no variable occurs
twice in a clause, and with numbers for the variables that occur one has clauses as in `Counting`. The
value of their polynomial modulo `p` at a point is computed in polynomial time.
-/

namespace Arche.Lessons.SumCheck.Clauses

open Arche.Lessons.Complexity Modular
open Arche.Lessons.Complexity.ThreeSat (True')

variable {α : Type} [Coded α]

/-! ### Cleaning -/

/-- The clause contains a variable and its negation. -/
def clash (C : List Lit) : Bool := C.any fun l => decide ((l.1, !l.2) ∈ C)

/-- Delete the clauses that contain a variable and its negation, and repeated literals. -/
def tidy (F : Formula) : Formula := (F.filter fun C => !clash C).map nub

lemma poly_tidy {F : α → Formula} (hF : Poly F) : Poly fun a => tidy (F a) := by
  refine Poly.map (Poly.filter hF (f := fun _ C => !clash C) (Poly.not ?_)) (f := fun _ C => nub C)
    (Poly.nub (by fun_prop))
  exact Poly.any (α := α × List Lit) (l := fun p => p.2) (by fun_prop)
    (f := fun p l => decide ((l.1, !l.2) ∈ p.2)) (Poly.mem (by fun_prop) (by fun_prop))

lemma tidy_true (σ : ℕ → Bool) (F : Formula) :
    (∀ C ∈ tidy F, True' σ C) ↔ ∀ C ∈ F, True' σ C := by
  have h (C : List Lit) : True' σ (nub C) ↔ True' σ C := by simp only [True', (nub_spec C).2]
  simp only [tidy, List.forall_mem_map, h, List.mem_filter, and_imp]
  refine forall₂_congr fun C _ => ⟨fun h => ?_, fun h _ => h⟩
  by_cases c : clash C
  · obtain ⟨l, hl, h'⟩ := List.any_eq_true.mp c
    have h' := of_decide_eq_true h'
    by_cases e : σ l.1 = l.2
    · exact ⟨l, hl, e⟩
    · refine ⟨_, h', ?_⟩
      revert e; cases σ l.1 <;> cases l.2 <;> simp
  · exact h (by simp [c])

/-- No variable occurs twice in a clause. -/
lemma tidy_nodup {F : Formula} {C : List Lit} (hC : C ∈ tidy F) : (C.map Prod.fst).Nodup := by
  obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hC
  have hD := (List.mem_filter.mp hD).2
  refine (nub_spec D).1.map_on fun l hl l' hl' h => ?_
  rw [(nub_spec D).2] at hl hl'
  by_contra hne
  have e : (l.1, !l.2) = l' := by
    refine Prod.ext h ?_
    have : l.2 ≠ l'.2 := fun e => hne (Prod.ext h e)
    revert this; cases l.2 <;> cases l'.2 <;> simp
  have : clash D = true := List.any_eq_true.mpr ⟨l, hl, decide_eq_true (e ▸ hl')⟩
  simp [this] at hD

/-! ### Numbers for the variables -/

/-- The variables that occur, without repetitions. -/
def vars (F : Formula) : List ℕ := nub (F.flatMap fun C => C.map Prod.fst)

lemma poly_vars {F : α → Formula} (hF : Poly F) : Poly fun a => vars (F a) :=
  Poly.nub (Poly.flatMap hF (f := fun _ C => C.map Prod.fst)
    (Poly.map (α := α × List Lit) (l := fun p => p.2) (by fun_prop) (f := fun _ l => l.1)
      (by fun_prop)))

lemma mem_vars {F : Formula} {C : List Lit} {l : Lit} (hC : C ∈ F) (hl : l ∈ C) : l.1 ∈ vars F :=
  ((nub_spec _).2 _).mpr (List.mem_flatMap.mpr ⟨C, hC, List.mem_map_of_mem hl⟩)

lemma vars_nodup (F : Formula) : (vars F).Nodup := (nub_spec _).1

lemma vars_pos {F : Formula} (h₁ : F ≠ []) (h₂ : [] ∉ F) : 1 ≤ (vars F).length := by
  obtain ⟨C, hC⟩ := List.exists_mem_of_ne_nil F h₁
  obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil C fun h => h₂ (h ▸ hC)
  exact List.length_pos_of_mem (mem_vars hC hl)

section
variable {V : List ℕ} (hV : 1 ≤ V.length)

/-- The place of a variable in the list. -/
def place (v : ℕ) : Fin V.length := ⟨V.idxOf v % V.length, Nat.mod_lt _ hV⟩

lemma place_eq {v : ℕ} (h : v ∈ V) : (place hV v).val = V.idxOf v :=
  Nat.mod_eq_of_lt (List.idxOf_lt_length_iff.mpr h)

lemma get_place {v : ℕ} (h : v ∈ V) : V[(place hV v).val] = v := by
  simp only [place_eq hV h]; exact List.getElem_idxOf _

/-- The clauses with the places of the variables instead of the variables. -/
def label (F : Formula) : List (List (Counting.Lit V.length)) :=
  F.map fun C => C.map fun l => (place hV l.1, l.2)
end

lemma label_nodup {F : Formula} (hF : ∀ C ∈ F, (C.map Prod.fst).Nodup)
    (hV : 1 ≤ (vars F).length) : ∀ c ∈ label hV F, (c.map Prod.fst).Nodup := by
  intro c hc
  obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hc
  have h : (C.map fun l => (place hV l.1, l.2)).map Prod.fst =
      (C.map Prod.fst).map (place hV) := by simp [Function.comp_def]
  rw [h]
  refine (hF C hC).map_on fun v hv w hw e => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv
  obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hw
  rw [← get_place hV (mem_vars hC hl), ← get_place hV (mem_vars hC hl')]
  simp only [e]

/-- The number of solutions is zero exactly if the clauses cannot be made true. -/
lemma number_label {F : Formula} (hV : 1 ≤ (vars F).length) :
    Counting.number (label hV F) = 0 ↔ ¬ ∃ σ : ℕ → Bool, ∀ C ∈ F, True' σ C := by
  rw [Counting.number, Finset.card_eq_zero, Finset.filter_eq_empty_iff, ← not_iff_not, not_not]
  push Not
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨fun v => τ (place hV v), fun C hC => ?_⟩
    obtain ⟨c, hc, h⟩ := hτ _ (List.mem_map_of_mem hC)
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hc
    exact ⟨l, hl, h⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨fun i => σ (vars F)[i.val], fun c hc => ?_⟩
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hc
    obtain ⟨l, hl, h⟩ := hσ C hC
    refine ⟨_, List.mem_map_of_mem hl, ?_⟩
    rw [← h]
    exact congrArg σ (get_place hV (mem_vars hC hl))

/-! ### Values modulo `p` -/

/-- `1 - y` modulo `p`. -/
def negm (p y : ℕ) : ℕ := mulm p 1 (1 + mulm p (p - 1) y)

@[fun_prop] lemma poly_negm {p y : α → ℕ} (hp : Poly p) (hy : Poly y) :
    Poly fun a => negm (p a) (y a) :=
  poly_mulm hp (.const 1) (Poly.add (.const 1) (poly_mulm hp (poly_sub hp (.const 1)) hy))

lemma cast_mulm {p : ℕ} (hp : 1 < p) (x y : ℕ) : (mulm p x y : ZMod p) = x * y := by
  rw [mulm_eq hp, ZMod.natCast_mod]; push_cast; rfl

lemma cast_powm {p : ℕ} (hp : 1 < p) (x e : ℕ) : (powm p x e : ZMod p) = x ^ e := by
  rw [powm_eq hp, ZMod.natCast_mod]; push_cast; rfl

lemma cast_prodm {p : ℕ} (hp : 1 < p) (l : List ℕ) :
    (prodm p l : ZMod p) = (l.map fun x : ℕ => (x : ZMod p)).prod := by
  rw [prodm_eq hp, ZMod.natCast_mod, Nat.cast_list_prod]

lemma cast_negm {p : ℕ} (hp : 1 < p) (y : ℕ) : (negm p y : ZMod p) = 1 - y := by
  have c : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self]; simp
  rw [negm, cast_mulm hp]
  push_cast
  rw [cast_mulm hp, c]; ring

/-- A sum over a range as a list. -/
lemma sum_list (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := rfl

/-- The value for the variable `v`. The values stand in the list `cs` from the place 2 on. -/
def look (V cs : List ℕ) (v : ℕ) : ℕ :=
  ((List.range V.length).map fun i => if decide (V[i]? = some v) then cs[i + 2]?.getD 0 else 0).sum

lemma look_eq {V : List ℕ} (hn : V.Nodup) (hV : 1 ≤ V.length) (cs : List ℕ) {v : ℕ} (hv : v ∈ V) :
    look V cs v = cs[(place hV v).val + 2]?.getD 0 := by
  rw [look, sum_list, Finset.sum_eq_single (place hV v).val]
  · have h := get_place hV hv
    simp [h]
  · intro i hi hne
    have hi := Finset.mem_range.mp hi
    have : V[i] ≠ v := fun e => hne (hn.getElem_inj_iff.mp (e.trans (get_place hV hv).symm))
    simp [List.getElem?_eq_getElem hi, this]
  · intro h; exact absurd (Finset.mem_range.mpr (place hV v).2) h

lemma poly_getD {l : α → List ℕ} {i : α → Word} (hl : Poly l) (hi : Poly i) :
    Poly fun a => (l a)[(i a).length]?.getD 0 := by
  have h := (Poly.get hl hi).optElim (n := fun _ => 0) (.const 0) (s := fun _ x => x) (by fun_prop)
  convert h using 2 with a
  cases (l a)[(i a).length]? <;> rfl

lemma poly_look {V cs : α → List ℕ} {v : α → ℕ} (hV : Poly V) (hc : Poly cs) (hv : Poly v) :
    Poly fun a => look (V a) (cs a) (v a) := by
  have h := Poly.sum (poly_rangeMap (Poly.ones hV)
    (f := fun a i => if decide ((V a)[i]? = some (v a)) then (cs a)[i + 2]?.getD 0 else 0) (by
      have h₁ : Poly fun q : α × Word => V q.1 := hV.comp (by fun_prop)
      have h₂ : Poly fun q : α × Word => cs q.1 := hc.comp (by fun_prop)
      have h₃ : Poly fun q : α × Word => v q.1 := hv.comp (by fun_prop)
      refine Poly.ite (Poly.eq (Poly.get h₁ (by fun_prop)) h₃.mkSome) ?_ (.const 0)
      exact poly_getD (i := fun q : α × Word => true :: true :: q.2) h₂ (by fun_prop)))
  simp only [List.length_replicate] at h
  exact h

/-- `1 - l̂` modulo `p`: this is `1 - r` for a variable and `r` for its negation. -/
def factor (p : ℕ) (V cs : List ℕ) (l : Lit) : ℕ :=
  if l.2 then negm p (look V cs l.1) else look V cs l.1

/-- The value of the polynomial of the clauses modulo `p`. -/
def value (p : ℕ) (V cs : List ℕ) (F : Formula) : ℕ :=
  prodm p (F.map fun C => negm p (prodm p (C.map (factor p V cs))))

lemma poly_value {p : α → ℕ} {V cs : α → List ℕ} {F : α → Formula} (hp : Poly p) (hV : Poly V)
    (hc : Poly cs) (hF : Poly F) : Poly fun a => value (p a) (V a) (cs a) (F a) := by
  refine poly_prodm hp (Poly.map hF
    (f := fun a C => negm (p a) (prodm (p a) (C.map (factor (p a) (V a) (cs a))))) ?_)
  have h₁ : Poly fun q : α × List Lit => p q.1 := hp.comp (by fun_prop)
  refine poly_negm h₁ (poly_prodm h₁ (Poly.map (α := α × List Lit) (l := fun q => q.2)
    (by fun_prop) (f := fun q l => factor (p q.1) (V q.1) (cs q.1) l) ?_))
  have h₂ : Poly fun q : (α × List Lit) × Lit => p q.1.1 := hp.comp (by fun_prop)
  have h₃ : Poly fun q : (α × List Lit) × Lit => V q.1.1 := hV.comp (by fun_prop)
  have h₄ : Poly fun q : (α × List Lit) × Lit => cs q.1.1 := hc.comp (by fun_prop)
  have h₅ := poly_look h₃ h₄ (v := fun q : (α × List Lit) × Lit => q.2.1) (by fun_prop)
  exact Poly.ite (by fun_prop) (poly_negm h₂ h₅) h₅

/-- The machine computes the value of the polynomial of `Counting`. -/
theorem value_eq {p : ℕ} [Fact p.Prime] {F : Formula} (hV : 1 ≤ (vars F).length) (cs : List ℕ)
    (r : Fin (vars F).length → ZMod p) (hr : ∀ i, ((cs[i.val + 2]?.getD 0 : ℕ) : ZMod p) = r i) :
    (value p (vars F) cs F : ZMod p) =
      MvPolynomial.eval r (Counting.poly (ZMod p) (label hV F)) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  rw [value, cast_prodm hp, Counting.poly, map_list_prod, label, List.map_map, List.map_map,
    List.map_map]
  congr 1
  refine List.map_congr_left fun C hC => ?_
  simp only [Function.comp_apply, map_sub, map_one, cast_negm hp, cast_prodm hp, Counting.inner,
    map_list_prod, List.map_map]
  congr 2
  refine List.map_congr_left fun l hl => ?_
  have h := look_eq (vars_nodup F) hV cs (mem_vars hC hl)
  simp only [Function.comp_apply, map_sub, map_one, factor, Counting.hat]
  cases l.2 <;> simp [cast_negm hp, h, hr]

end Arche.Lessons.SumCheck.Clauses
