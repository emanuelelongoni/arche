import Arche.Lessons.Complexity.GraphsCode
import Arche.Lessons.Complexity.ThreeSat

/-!
# CLIQUE is NP-complete

The reduction from 3-SAT of the prose, written by a machine in polynomial time, and what it has in
common with the reduction to 3-COL in `Graphs`. The problems
and their certificates are in `GraphsCode`.
-/

namespace Arche.Lessons.Complexity.GraphsClique

open Function TauCeti TauCeti.Computability TauCeti.Propositional TauCeti.BitString
open Loops (Word)
open Computability (encodeNat)
open GraphsCode

/-! ### Clauses with exactly three literals -/

/-- The clauses can be made true. -/
def Sat (F : Formula) : Prop := ∃ τ : ℕ → Bool, ∀ C ∈ F, ∃ l ∈ C, τ l.1 = l.2

/-- The literals of a clause in three places. A clause with one or two literals is filled up by
repeating a literal. -/
def triple (C : List Lit) : Lit × Lit × Lit :=
  let a := (nub C)[0]?.getD (0, true)
  (a, (nub C)[1]?.getD a, (nub C)[2]?.getD a)

lemma triple_iff {C : List Lit} (h₀ : C ≠ []) (h₃ : (nub C).length ≤ 3) (P : Lit → Prop) :
    (∃ l ∈ C, P l) ↔ P (triple C).1 ∨ P (triple C).2.1 ∨ P (triple C).2.2 := by
  have h (l : Lit) : l ∈ C ↔ l ∈ nub C := ((nub_spec C).2 l).symm
  have hne : nub C ≠ [] := by
    obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ h₀
    exact List.ne_nil_of_mem ((h l).mp hl)
  simp only [h, triple]
  generalize nub C = D at *
  match D, hne, h₃ with
  | [a], _, _ => simp
  | [a, b], _, _ => simp; tauto
  | [a, b, c], _, _ => simp

/-- There is no clause without literals, and no clause has more than three. -/
def good (F : Formula) : Bool := narrow 3 F && F.all fun C => !decide (C = [])

lemma good_iff {F : Formula} : good F = true ↔ ∀ C ∈ F, C ≠ [] ∧ (nub C).length ≤ 3 := by
  simp only [good, narrow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not]
  exact ⟨fun h C hC => ⟨h.2 C hC, h.1 C hC⟩, fun h => ⟨fun C hC => (h C hC).2, fun C hC => (h C hC).1⟩⟩

/-- Every reduction starts in the same way: a word that is not a formula with at most three
literals in each clause, or that has a clause without literals, goes to a fixed instance with
the answer no. -/
theorem reduce {L : Language Bool} {g : Formula → Word} (hg : Poly g) {no : Word} (hno : no ∉ L)
    (h : ∀ F, (∀ C ∈ F, C ≠ [] ∧ (nub C).length ≤ 3) → (Sat F ↔ g F ∈ L)) :
    PolyTimeReducible (kSatLang 3) L := by
  have hgood : Poly good := by
    have h : Poly fun F : Formula => F.all fun C => !decide (C = []) :=
      Poly.all .id (f := fun _ C => !decide (C = []))
        (Poly.not (Poly.eq (by fun_prop) (.const _)))
    exact (Poly.narrow 3 .id).and h
  refine reducible_iff_poly.mpr ⟨fun x => (parse x).elim no fun F => if good F then g F else no,
    Poly.optElim (by fun_prop) (.const _) (s := fun _ F => if good F then g F else no)
      ((hgood.comp (by fun_prop)).ite (hg.comp (by fun_prop)) (.const _)), fun x => ?_⟩
  rw [mem_kSatLang_iff]
  cases hx : parse x with
  | none =>
    refine iff_of_false ?_ (by simpa [hx] using hno)
    rintro ⟨F, rfl, -⟩
    simp at hx
  | some F =>
    obtain rfl := parse_eq_some_iff.mp hx
    have key : (∃ G : Formula, encodeCNF G = encodeCNF F ∧ (∀ C ∈ cnfOfLists G, C.card ≤ 3) ∧
        Satisfiable (cnfOfLists G : Set (Clause ℕ))) ↔ (∀ C ∈ F, (nub C).length ≤ 3) ∧ Sat F := by
      have e (G : Formula) : ((∀ C ∈ cnfOfLists G, C.card ≤ 3) ∧
          Satisfiable (cnfOfLists G : Set (Clause ℕ))) ↔ (∀ C ∈ G, (nub C).length ≤ 3) ∧ Sat G := by
        rw [← narrow_iff]
        simp only [satisfiable_iff, models_cnfOfLists_iff, narrow, List.all_eq_true,
          decide_eq_true_eq]
        rfl
      constructor
      · rintro ⟨G, hG, h⟩
        have := parse_encodeCNF G
        rw [hG, parse_encodeCNF] at this
        obtain rfl := Option.some.inj this
        exact (e _).mp h
      · exact fun h => ⟨F, rfl, (e F).mpr h⟩
    refine key.trans ?_
    simp only [hx, Option.elim_some]
    by_cases hF : good F = true
    · rw [ite_eq_left hF, ← h F (good_iff.mp hF)]
      exact and_iff_right fun C hC => (good_iff.mp hF C hC).2
    · rw [ite_eq_right hF]
      refine iff_of_false ?_ hno
      rintro ⟨h₁, τ, h₂⟩
      refine hF (good_iff.mpr fun C hC => ⟨?_, h₁ C hC⟩)
      rintro rfl
      obtain ⟨l, hl, -⟩ := h₂ _ hC
      simp at hl

section
variable {α : Type} [Coded α]
lemma Poly.triple {C : α → List Lit} (hC : Poly C) : Poly fun a => triple (C a) := by
  have get {d : α → Lit} (hd : Poly d) (i : ℕ) : Poly fun a => (nub (C a))[i]?.getD (d a) := by
    have := (Poly.get (Poly.nub hC) (.const (ones i))).optElim hd (s := fun _ l => l) (by fun_prop)
    convert this using 2 with a
    rw [length_ones]
    cases (nub (C a))[i]? <;> rfl
  have h₀ := get (.const (0, true)) 0
  exact h₀.prodMk ((get h₀ 1).prodMk (get h₀ 2))
end

/-! ### Step 1: cliques -/

/-- A vertex: the clause, the place in the clause, and the literal that stands there. -/
abbrev Place := Word × Fin 3 × Lit

/-- The `3m` vertices. -/
def places₃ (F : Formula) : List Place := (places F).flatMap fun p =>
  [(p.1, 0, (triple p.2).1), (p.1, 1, (triple p.2).2.1), (p.1, 2, (triple p.2).2.2)]

/-- Join two vertices if they belong to different clauses and their literals are not `v` and
`¬v`. -/
def compatible (x y : Place) : Bool :=
  !decide (x.1 = y.1) && !(decide (x.2.2.1 = y.2.2.1) && !(x.2.2.2 == y.2.2.2))

lemma compatible_iff {x y : Place} : compatible x y = true ↔
    x.1 ≠ y.1 ∧ (x.2.2.1 = y.2.2.1 → x.2.2.2 = y.2.2.2) := by
  simp [compatible, imp_iff_not_or]

lemma compatible_symm (x y : Place) : compatible x y = compatible y x := by
  rw [Bool.eq_iff_iff, compatible_iff, compatible_iff]
  exact and_congr ne_comm ⟨fun h e => (h e.symm).symm, fun h e => (h e.symm).symm⟩

lemma compatible_irrefl (x : Place) : compatible x x = false := by simp [compatible]

/-- The graph of part (a). -/
def cliqueGraph (F : Formula) : SimpleGraph (Fin (places₃ F).length) :=
  listGraph (places₃ F) compatible compatible_symm compatible_irrefl

lemma card_places₃ (F : Formula) : (places₃ F).length = 3 * F.length := by
  simp [places₃, places, List.length_flatMap, mul_comm]

lemma mem_places₃ {F : Formula} {x : Place} (h : x ∈ places₃ F) :
    ∃ i C, x.1 = ones i ∧ F[i]? = some C ∧
      (x.2.2 = (triple C).1 ∨ x.2.2 = (triple C).2.1 ∨ x.2.2 = (triple C).2.2) := by
  obtain ⟨⟨w, C⟩, hp, hx⟩ := List.mem_flatMap.mp h
  obtain ⟨i, rfl, hi⟩ := mem_places.mp hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  refine ⟨i, C, ?_, hi, ?_⟩ <;> obtain rfl | rfl | rfl := hx <;> simp

/-- Step 1. The clauses can be made true if and only if `m` vertices are joined to each other. -/
theorem clique_equivalence (F : Formula) (hF : ∀ C ∈ F, C ≠ [] ∧ (nub C).length ≤ 3) :
    Sat F ↔ ∃ s : Finset (Fin (places₃ F).length), s.card = F.length ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (cliqueGraph F).Adj i j := by
  classical
  rw [cliqueGraph, clique_iff]
  constructor
  · rintro ⟨τ, h⟩
    -- choose one true literal in each clause
    have choice (i : Fin F.length) : ∃ x ∈ places₃ F, x.1 = ones i ∧ τ x.2.2.1 = x.2.2.2 := by
      have hC : F[i] ∈ F := by simp
      have hp : (ones i, F[i]) ∈ places F := mem_places.mpr ⟨i, rfl, by simp⟩
      have mem (x) (hx) : x ∈ places₃ F := List.mem_flatMap.mpr ⟨_, hp, hx⟩
      obtain ⟨h₀, h₃⟩ := hF _ hC
      rcases (triple_iff h₀ h₃ fun l => τ l.1 = l.2).mp (h _ hC) with e | e | e
      · exact ⟨(ones i, 0, (triple F[i]).1), mem _ (by simp), rfl, e⟩
      · exact ⟨(ones i, 1, (triple F[i]).2.1), mem _ (by simp), rfl, e⟩
      · exact ⟨(ones i, 2, (triple F[i]).2.2), mem _ (by simp), rfl, e⟩
    choose x hx hi ht using choice
    refine ⟨Finset.univ.image x, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ fun i j e => Fin.ext (ones_inj (by rw [← hi, ← hi, e]))]
      simp
    · simpa using hx
    · simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
      refine compatible_iff.mpr ⟨fun e => hne ?_, fun e => ?_⟩
      · rw [hi, hi] at e; rw [Fin.ext (ones_inj e)]
      · rw [← ht, ← ht, e]
  · rintro ⟨t, ht, hV, h⟩
    -- the `m` vertices belong to the `m` different clauses
    have inj : Set.InjOn Prod.fst (t : Set Place) := fun x hx y hy e => by
      by_contra hne
      exact (compatible_iff.mp (h x hx y hy hne)).1 e
    have all : t.image Prod.fst = (Finset.range F.length).image ones := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro w hw
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨i, C, e, hi, -⟩ := mem_places₃ (hV x hx)
        exact Finset.mem_image.mpr
          ⟨i, Finset.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).1, e.symm⟩
      · rw [Finset.card_image_of_injOn inj, ht,
          Finset.card_image_of_injective _ fun _ _ => ones_inj, Finset.card_range]
    -- all their literals can be made true at the same time
    refine ⟨fun v => decide (∃ x ∈ t, x.2.2 = (v, true)), fun C hC => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hC
    have : ones i ∈ t.image Prod.fst := by
      rw [all]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)
    obtain ⟨x, hx, e⟩ := Finset.mem_image.mp this
    obtain ⟨j, C, e', hj, hl⟩ := mem_places₃ (hV x hx)
    obtain rfl := ones_inj (e.symm.trans e')
    obtain rfl : F[i] = C := by simpa [hi] using hj
    refine (triple_iff (hF _ hC).1 (hF _ hC).2 fun l => decide (∃ x ∈ t, x.2.2 = (l.1, true)) = l.2).mpr ?_
    have key : decide (∃ y ∈ t, y.2.2 = (x.2.2.1, true)) = x.2.2.2 := by
      obtain ⟨w, p, v, b⟩ := x
      cases b with
      | true => exact decide_eq_true ⟨_, hx, rfl⟩
      | false =>
        refine decide_eq_false ?_
        rintro ⟨y, hy, ey⟩
        have hne : (w, p, v, false) ≠ y := by rintro rfl; simp at ey
        have := (compatible_iff.mp (h _ hx _ hy hne)).2 (by rw [ey])
        rw [ey] at this
        simp at this
    rcases hl with e | e | e <;> rw [e] at key
    exacts [.inl key, .inr (.inl key), .inr (.inr key)]

/-- The instance of CLIQUE for a formula. -/
noncomputable def cliqueWord (F : Formula) : Word :=
  pair (encodeNat F.length) (listWord (table (places₃ F) compatible))

lemma poly_cliqueWord : Poly cliqueWord := by
  have hV : Poly places₃ := by
    have ht : Poly fun p : Formula × Word × List Lit => triple p.2.2 := Poly.triple (by fun_prop)
    exact Poly.flatMap (Poly.places .id) (f := fun _ p => [(p.1, 0, (triple p.2).1),
      (p.1, 1, (triple p.2).2.1), (p.1, 2, (triple p.2).2.2)]) (by fun_prop)
  have hr : Poly fun p : Formula × Place × Place => compatible p.2.1 p.2.2 := by
    unfold compatible; fun_prop
  exact Poly.pair (Poly.length .id).digits (Poly.listWord (Poly.table hV hr))

lemma pair_encodeNat_inj {k l : ℕ} {v w : Word} (h : pair (encodeNat k) v = pair (encodeNat l) w) :
    k = l ∧ v = w := by
  have := congrArg cut h
  rw [cut_pair, cut_pair] at this
  exact ⟨by rw [← value_encodeNat k, ← value_encodeNat l, (Prod.mk.inj this).1],
    (Prod.mk.inj this).2⟩

/-- The word of a graph determines the graph. -/
lemma graphWord_inj (p : ∀ N, SimpleGraph (Fin N) → Prop) {M N : ℕ} {G : SimpleGraph (Fin M)}
    {H : SimpleGraph (Fin N)} (h : graphWord G = graphWord H) (hH : p N H) : p M G := by
  have hm : matrix G = matrix H := by rw [← readList_graphWord, h, readList_graphWord]
  obtain rfl : M = N := by simpa [matrix] using congrArg List.length hm
  obtain rfl : G = H := by
    ext i j
    rw [← joined_matrix, hm, joined_matrix]
  exact hH

lemma mem_clique {N : ℕ} (G : SimpleGraph (Fin N)) (k : ℕ) :
    pair (encodeNat k) (graphWord G) ∈ clique ↔
      ∃ s : Finset (Fin N), s.card = k ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → G.Adj i j := by
  constructor
  · rintro ⟨M, H, l, e, h⟩
    obtain ⟨rfl, e'⟩ := pair_encodeNat_inj e
    exact graphWord_inj (fun N G => ∃ s : Finset (Fin N), s.card = k ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → G.Adj i j) e' h
  · exact fun h => ⟨N, G, k, rfl, h⟩

lemma mem_threeCol {N : ℕ} (G : SimpleGraph (Fin N)) :
    graphWord G ∈ threeCol ↔ ∃ c : Fin N → Fin 3, ∀ i j, G.Adj i j → c i ≠ c j := by
  constructor
  · rintro ⟨M, H, e, h⟩
    exact graphWord_inj (fun N G => ∃ c : Fin N → Fin 3, ∀ i j, G.Adj i j → c i ≠ c j) e h
  · exact fun h => ⟨N, G, rfl, h⟩

/-- Part (a): CLIQUE is NP-complete. -/
theorem clique_complete : NPComplete clique := by
  refine NpFacts.complete_of_reducible ThreeSat.threeSat_complete clique_inNP
    (reduce poly_cliqueWord (no := pair (encodeNat 2) (graphWord (⊥ : SimpleGraph (Fin 1)))) ?_
      fun F hF => ?_)
  · rw [mem_clique]
    rintro ⟨s, hs, -⟩
    have := s.card_le_univ
    simp at this; omega
  · rw [clique_equivalence F hF, ← mem_clique, cliqueGraph, graphWord_listGraph]; rfl

end Arche.Lessons.Complexity.GraphsClique
