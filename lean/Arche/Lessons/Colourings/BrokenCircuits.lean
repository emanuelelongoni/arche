import Mathlib

namespace Arche.Lessons.Colourings.BrokenCircuits

open Relation Finset
open scoped Classical
noncomputable section
variable {V E : Type} [Fintype V] [Fintype E] (a b : E → V)

def link (s : Finset E) (x y : V) := ∃ e ∈ s, a e = x ∧ b e = y
abbrev comp (s : Finset E) := EqvGen.setoid (link a b s)
def blocks (r : Setoid V) := Fintype.card (Quotient r)

abbrev joins (s : Finset E) := EqvGen (link a b s)
omit [Fintype V] [Fintype E] in
lemma replaceEdges {s : Finset E} {W : Type} (f : V → W)
    (h : ∀ i ∈ s, f (a i) = f (b i)) {x y} (p : joins a b s x y) : f x = f y := by
  induction p with
  | rel x y e =>
    obtain ⟨i,hi,rfl,rfl⟩ := e
    exact h i hi
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ih.trans ij

omit [Fintype V] [Fintype E] in
lemma edge {s : Finset E} {e} (he : e ∈ s) : joins a b s (a e) (b e) :=
  .rel _ _ ⟨e,he,rfl,rfl⟩

omit [Fintype V] [Fintype E] in
lemma reroute {s t : Finset E} (h : ∀ i ∈ s, joins a b t (a i) (b i)) {x y}
    (p : joins a b s x y) : joins a b t x y :=
  Quotient.exact (replaceEdges a b (Quotient.mk (comp a b t))
    (fun i hi => Quotient.sound (h i hi)) p)

variable [LinearOrder E]
-- A broken circuit is present precisely when an edge's ends are
-- connected using only smaller selected edges.
def lower (s : Finset E) (e : E) := s.filter (· < e)
def choices (s : Finset E) := univ.filter fun e => joins a b (lower s e) (a e) (b e)
def flip (s : Finset E) (e : E) := if e ∈ s then s.erase e else insert e s

omit [Fintype V] [Fintype E] in
lemma stable (s : Finset E) (e i : E) (hi : i ≠ e) :
    i ∈ flip s e ↔ i ∈ s := by unfold flip; split <;> simp [hi]

omit [Fintype V] [Fintype E] in
lemma twice (s : Finset E) (e : E) : flip (flip s e) e = s := by
  by_cases h : e ∈ s <;> simp [flip,h]

omit [Fintype V] in
lemma unchanged {s : Finset E} {e} (he : e ∈ choices a b s) :
    comp a b (flip s e) = comp a b s ∧ choices a b (flip s e) = choices a b s := by
  have K := (mem_filter.mp he).2
  have same (P : E → Prop) [DecidablePred P] (hp : ∀ i, i < e → P e → P i) :
      comp a b ((flip s e).filter P) = comp a b (s.filter P) := by
    apply Setoid.ext
    intro x y
    constructor
    · apply reroute
      intro i hi
      obtain ⟨hm,hp'⟩ := mem_filter.mp hi
      by_cases eq : i = e
      · subst i
        refine reroute a b ?_ K
        intro j hj
        obtain ⟨hj,hlt⟩ := mem_filter.mp hj
        exact edge a b (mem_filter.mpr ⟨hj,hp j hlt hp'⟩)
      exact edge a b (mem_filter.mpr ⟨(stable s e i eq).mp hm,hp'⟩)
    · apply reroute
      intro i hi
      obtain ⟨hm,hp'⟩ := mem_filter.mp hi
      by_cases eq : i = e
      · subst i
        refine reroute a b ?_ K
        intro j hj
        obtain ⟨hj,hlt⟩ := mem_filter.mp hj
        exact edge a b (mem_filter.mpr ⟨(stable s e j hlt.ne).mpr hj,hp j hlt hp'⟩)
      exact edge a b (mem_filter.mpr ⟨(stable s e i eq).mpr hm,hp'⟩)
  constructor
  · simpa using same (fun _ => True) (by simp)
  ext f
  simp only [choices,mem_filter,mem_univ,true_and]
  change (comp a b (lower (flip s e) f)).r _ _ ↔ (comp a b (lower s f)).r _ _
  unfold lower
  rw [same (· < f) (fun _ => lt_trans)]

def term (q : ℤ) (s : Finset E) := (-1 : ℤ)^s.card * q^blocks (comp a b s)

lemma cancel (q : ℤ) :
    ∑ s ∈ (univ : Finset E).powerset with (choices a b s).Nonempty, term a b q s = 0 := by
  let pick (s : Finset E) (h : (choices a b s).Nonempty) := (choices a b s).max' h
  have mem (s) (h : (choices a b s).Nonempty) : pick s h ∈ choices a b s := max'_mem _ _
  apply sum_involution (fun s hs => flip s (pick s (mem_filter.mp hs).2))
  · intro s hs
    let e := pick s (mem_filter.mp hs).2
    have hc := (unchanged a b (mem s (mem_filter.mp hs).2)).1
    unfold term
    rw [hc]
    change _ + (-1 : ℤ)^(flip s e).card * _ = _
    by_cases h : e ∈ s
    · have eq : s.card = (flip s e).card + 1 := by
        simpa only [flip,h,↓reduceIte] using (card_erase_add_one h).symm
      rw [eq,pow_succ]; ring
    · simp [flip,h,pow_succ]
  · intro s hs _ eq
    let e := pick s (mem_filter.mp hs).2
    have h : e ∈ flip s e ↔ e ∈ s := by rw [show flip s e = s from eq]
    by_cases he : e ∈ s <;> simp [flip,he] at h
  · intro s hs
    have eq := (unchanged a b (mem s (mem_filter.mp hs).2)).2
    unfold pick at *
    simp only [eq,twice]

  · intro s hs
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_⟩
    rw [(unchanged a b (mem s (mem_filter.mp hs).2)).2]
    exact (mem_filter.mp hs).2
-- Adding an edge between distinct components identifies exactly two classes.
omit [Fintype E] in
lemma merge (s : Finset E) (e : E) (h : ¬joins a b s (a e) (b e)) :
    blocks (comp a b s) = blocks (comp a b (insert e s)) + 1 := by
  let X := Quotient (comp a b s)
  let Y := Quotient (comp a b (insert e s))
  let p := Quotient.mk (comp a b s)
  let r := Quotient.mk (comp a b (insert e s))
  let T := {x : X // x ≠ p (b e)}
  have ne : p (a e) ≠ p (b e) := fun eq => h (Quotient.exact eq)
  let f : X → T := fun x => if hx : x = p (b e) then ⟨p (a e),ne⟩ else ⟨x,hx⟩
  have respects : ∀ i ∈ insert e s, f (p (a i)) = f (p (b i)) := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · simp [f,ne]
    exact congrArg f (Quotient.sound (edge a b hi))
  let g : Y → T := Quotient.lift (fun x => f (p x))
    (fun _ _ => replaceEdges a b (fun x => f (p x)) respects)
  let j : X → Y := Quotient.lift r (fun _ _ hxy => Quotient.sound
    (reroute a b (fun _ hi => edge a b (mem_insert_of_mem hi)) hxy))
  have bij : Function.Bijective g := by
    have left : ∀ y, j (g y).val = y := by
      intro y
      induction y using Quotient.inductionOn with
      | _ x =>
        change j (f (p x)).val = r x
        by_cases hx : p x = p (b e)
        · rw [hx]
          simp only [f,↓reduceDIte]
          exact (show r (a e) = r (b e) from Quotient.sound (edge a b (mem_insert_self _ _))).trans
            (congrArg j hx.symm)
        · simp only [f,hx,↓reduceDIte]; rfl
    refine ⟨Function.LeftInverse.injective (g := fun t : T => j t.val) left,?_⟩
    rintro ⟨x,hx⟩
    induction x using Quotient.inductionOn with
    | _ v =>
      refine ⟨r v,?_⟩
      change f (p v) = _
      exact dite_eq_right hx
  unfold blocks
  rw [Fintype.card_congr (Equiv.ofBijective g bij)]
  change Fintype.card X = Fintype.card {x : X // x ≠ p (b e)} + 1
  rw [Fintype.card_subtype_compl]
  have pos := Fintype.card_pos_iff.mpr (show Nonempty X from ⟨p (a e)⟩)
  simp
  omega

lemma forest (s : Finset E) (h : ¬(choices a b s).Nonempty) :
    blocks (comp a b s) + s.card = Fintype.card V := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · have bij : Function.Bijective (Quotient.mk (comp a b ∅)) := by
        exact ⟨fun x y eq => replaceEdges a b id (by simp) (Quotient.exact eq),Quotient.mk_surjective⟩
      exact (Fintype.card_congr (Equiv.ofBijective _ bij)).symm
    let e := s.max' hs
    have he : e ∈ s := max'_mem _ _
    have sub (i : E) : lower (s.erase e) i ⊆ lower s i :=
      filter_subset_filter _ (erase_subset _ _)
    have ht : ¬(choices a b (s.erase e)).Nonempty := by
      rintro ⟨i,hi⟩
      exact h ⟨i,mem_filter.mpr ⟨mem_univ _,reroute a b
        (fun _ hj => edge a b (sub i hj)) (mem_filter.mp hi).2⟩⟩
    have sep : ¬joins a b (s.erase e) (a e) (b e) := by
      intro p
      refine h ⟨e,mem_filter.mpr ⟨mem_univ _,reroute a b ?_ p⟩⟩
      intro j hj
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      exact edge a b (mem_filter.mpr ⟨hj,lt_of_le_of_ne (le_max' _ _ hj) hne⟩)
    have m := merge a b _ _ sep
    rw [insert_erase he] at m
    have i := ih _ (erase_ssubset he) ht
    have c := card_erase_add_one he
    omega

/-- comb.chromatic.broken-circuits.proof -/
theorem broken (q : ℤ) :
    ∑ s ∈ (univ : Finset E).powerset, term a b q s =
    ∑ i ∈ range (Fintype.card E + 1), (-1 : ℤ)^i *
      (((powersetCard i univ).filter fun s => ¬(choices a b s).Nonempty).card : ℤ) *
      q^(Fintype.card V - i) := by
  let ok (s : Finset E) := ¬(choices a b s).Nonempty
  rw [← sum_filter_add_sum_filter_not _ (fun s => (choices a b s).Nonempty),cancel,zero_add,
    sum_filter,sum_powerset,card_univ]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter]
  calc
    _ = ∑ _s ∈ (powersetCard i (univ : Finset E)).filter ok,
         (-1 : ℤ)^i * q^(Fintype.card V - i) := by
      apply sum_congr rfl
      intro s hs
      obtain ⟨hi,h⟩ := mem_filter.mp hs
      have eq := (mem_powersetCard.mp hi).2
      have m := forest a b s h
      unfold term
      rw [eq,show blocks (comp a b s) = Fintype.card V - i by omega]
    _ = _ := by rw [sum_const,nsmul_eq_mul]; unfold ok; ring
end

end Arche.Lessons.Colourings.BrokenCircuits
