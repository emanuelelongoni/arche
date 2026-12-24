import Arche.Lessons.Complexity.GraphsCode
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Tours and Hamilton cycles

A cyclic order of a finite set is given by a list that contains each element exactly once. Its
*steps* are the pairs of consecutive entries, and the last entry is followed by the first one.
A Hamilton cycle of a relation is such a list whose steps all satisfy the relation. It is often
easier to work with the function that maps each element to the next one: `hamCycle_iff`. In the
second half a machine tests in polynomial time whether a list is a tour.
-/

namespace Arche.Lessons.HardTours.Shared

open Function Polynomial Relation TauCeti.Computability
open Arche.Lessons.Complexity
open Arche.Lessons.Complexity.Loops (Word)

variable {V W : Type}

/-! ### Cyclic orders -/

/-- The pairs of consecutive entries; the last entry is followed by the first one. -/
def steps (l : List V) : List (V × V) := l.zip (l.rotate 1)

/-- A cyclic order of all elements of `V`: each one occurs exactly once in the list. -/
def IsTour (l : List V) : Prop := l.Nodup ∧ ∀ v, v ∈ l

/-- There is a cyclic order of all elements in which each one is related to the next one. -/
def HamCycle (r : V → V → Prop) : Prop := ∃ l, IsTour l ∧ ∀ p ∈ steps l, r p.1 p.2

lemma length_steps (l : List V) : (steps l).length = l.length := by simp [steps]

lemma getElem_steps {l : List V} {i : ℕ} (h : i < (steps l).length) :
    (steps l)[i] = (l[i]'(by simpa [steps] using h),
      l[(i + 1) % l.length]'(Nat.mod_lt _ (by rw [length_steps] at h; omega))) := by
  simp [steps, List.getElem_rotate]

lemma mem_steps {l : List V} {p : V × V} : p ∈ steps l ↔ ∃ (i : ℕ) (h : i < l.length),
    p = (l[i], l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega))) := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, h, rfl⟩
    exact ⟨i, by simpa [steps] using h, getElem_steps h⟩
  · rintro ⟨i, h, rfl⟩
    exact ⟨i, by simpa [steps] using h, getElem_steps _⟩

lemma steps_map (f : V → W) (l : List V) : steps (l.map f) = (steps l).map (Prod.map f f) := by
  simp only [steps, ← List.map_rotate, List.zip_map]

/-! ### The next element -/

/-- One comes from `x` to `y` by going to the next element some number of times. -/
def Reach (f : V → V) : V → V → Prop := ReflTransGen fun a b => f a = b

lemma Reach.one (f : V → V) (x : V) : Reach f x (f x) := .single rfl

lemma Reach.iterate (f : V → V) (x : V) (k : ℕ) : Reach f x (f^[k] x) := by
  induction k with
  | zero => exact .refl
  | succ k ih => rw [iterate_succ_apply']; exact ih.tail rfl

lemma reach_iff {f : V → V} {x y : V} : Reach f x y ↔ ∃ k, f^[k] x = y := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ h ih => obtain ⟨k, rfl⟩ := ih; exact ⟨k + 1, by rw [iterate_succ_apply', h]⟩
  · rintro ⟨k, rfl⟩; exact .iterate f x k

/-- Going to the next element again and again one comes from each element to each other one. -/
def Round (f : V → V) : Prop := ∀ x y, Reach f x y

/-- A Hamilton cycle is the same as a function `x ↦ next x`. -/
theorem hamCycle_iff [Nonempty V] {r : V → V → Prop} :
    HamCycle r ↔ ∃ f : V → V, Round f ∧ ∀ x, r x (f x) := by
  classical
  constructor
  · rintro ⟨l, ⟨hl, all⟩, h⟩
    have pos : 0 < l.length := List.length_pos_of_mem (all (Classical.arbitrary V))
    let f (x : V) : V := l[(l.idxOf x + 1) % l.length]'(Nat.mod_lt _ pos)
    have hf (i : ℕ) (hi : i < l.length) : f l[i] = l[(i + 1) % l.length]'(Nat.mod_lt _ pos) := by
      simp only [f, hl.idxOf_getElem i hi]
    have up (i d : ℕ) (hi : i + d < l.length) : Reach f (l[i]'(by omega)) l[i + d] := by
      induction d with
      | zero => exact .refl
      | succ d ih =>
        refine (ih (by omega)).tail ?_
        rw [hf]; simp only [Nat.mod_eq_of_lt (show i + d + 1 < l.length by omega)]; rfl
    refine ⟨f, fun x y => ?_, fun x => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (all x)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (all y)
      have h₁ := up i (l.length - 1 - i) (by omega)
      have h₂ := up 0 j (by omega)
      have h₃ : f (l[i + (l.length - 1 - i)]'(by omega)) = l[0] := by
        rw [hf]
        congr 1
        rw [show i + (l.length - 1 - i) + 1 = l.length by omega, Nat.mod_self]
      simp only [Nat.zero_add] at h₂
      exact (h₁.tail h₃).trans h₂
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (all x)
      rw [hf]
      exact h _ (mem_steps.mpr ⟨i, hi, rfl⟩)
  · rintro ⟨f, hf, h⟩
    let x := Classical.arbitrary V
    obtain ⟨k, hk⟩ := reach_iff.mp (hf (f x) x)
    have hx : x ∈ periodicPts f := ⟨k + 1, Nat.succ_pos _, hk⟩
    let l := (List.range (minimalPeriod f x)).map fun n => f^[n] x
    refine ⟨l, ⟨Cycle.nodup_coe_iff.mp (nodup_periodicOrbit (f := f) (x := x)), fun y => ?_⟩, ?_⟩
    · exact Cycle.mem_coe_iff.mp ((mem_periodicOrbit_iff hx).mpr (reach_iff.mp (hf x y)))
    · rintro p hp
      obtain ⟨i, hi, rfl⟩ := mem_steps.mp hp
      simp only [l, List.getElem_map, List.getElem_range, List.length_map, List.length_range,
        iterate_mod_minimalPeriod_eq, iterate_succ_apply']
      exact h _

lemma Round.surjective {f : V → V} (hf : Round f) : Surjective f := by
  intro y
  rcases ReflTransGen.cases_tail (hf (f y) y) with h | ⟨b, -, h⟩
  exacts [⟨y, h.symm⟩, ⟨b, h⟩]

lemma Round.injective [Finite V] {f : V → V} (hf : Round f) : Injective f :=
  Finite.injective_iff_surjective.mpr hf.surjective

/-- If a cyclic order goes from `x` to `y` and directly back to `x`, there are no other elements. -/
lemma Round.back {f : V → V} (hf : Round f) {x : V} (h : f (f x) = x) (y : V) :
    y = x ∨ y = f x := by
  have := hf x y
  induction this with
  | refl => exact .inl rfl
  | tail _ e ih =>
    subst e
    rcases ih with rfl | rfl
    exacts [.inr rfl, .inl h]

/-- A cyclic order can be run through backwards. -/
lemma Round.reverse [Finite V] {f : V → V} (hf : Round f) :
    ∃ g : V → V, Round g ∧ ∀ x, f (g x) = x := by
  let e := Equiv.ofBijective f ⟨hf.injective, hf.surjective⟩
  have he (x) : e.symm (f x) = x := e.symm_apply_apply x
  refine ⟨e.symm, fun x y => ?_, e.apply_symm_apply⟩
  induction hf y x with
  | refl => exact .refl
  | tail _ h ih => exact .head (by rw [← h]; exact he _) ih

/-! ### Tours on machines -/

section
variable {β : Type} [Coded β] [DecidableEq β]

/-- A list `L` contains each entry of `V` once and nothing else. -/
def tourCheck (V L : List β) : Bool := decide (L.length = V.length) && V.all fun u => decide (u ∈ L)

omit [Coded β] in
lemma tourCheck_iff {V L : List β} (hV : V.Nodup) :
    tourCheck V L = true ↔ L.Nodup ∧ ∀ u, u ∈ L ↔ u ∈ V := by
  simp only [tourCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨h, h'⟩
    have p : V.Perm L := (hV.subperm h').perm_of_length_le h.le
    exact ⟨p.nodup_iff.mp hV, fun u => p.mem_iff.symm⟩
  · rintro ⟨h, h'⟩
    exact ⟨((List.perm_ext_iff_of_nodup h hV).mpr h').length_eq, fun u hu => (h' u).mpr hu⟩

omit [Coded β] in
/-- The entries of `V` are the codes of the elements of `W`. Then the tours of `W` are the lists
that pass the test. -/
theorem tours_code {V : List β} (hV : V.Nodup) {code : W → β} (hc : Injective code)
    (mem : ∀ b, b ∈ V ↔ ∃ w, code w = b) (P : List β → Prop) :
    (∃ l : List W, IsTour l ∧ P (l.map code)) ↔ ∃ L, tourCheck V L = true ∧ P L := by
  constructor
  · rintro ⟨l, ⟨hl, all⟩, h⟩
    refine ⟨_, (tourCheck_iff hV).mpr ⟨hl.map hc, fun u => ?_⟩, h⟩
    rw [mem, List.mem_map]
    exact ⟨fun ⟨w, _, e⟩ => ⟨w, e⟩, fun ⟨w, e⟩ => ⟨w, all w, e⟩⟩
  · rintro ⟨L, h, hP⟩
    obtain ⟨hL, all⟩ := (tourCheck_iff hV).mp h
    have : L ∈ Set.range (List.map code) := by
      rw [Set.range_list_map]
      exact fun u hu => (mem u).mp ((all u).mp hu)
    obtain ⟨l, rfl⟩ := this
    refine ⟨l, ⟨hL.of_map, fun w => ?_⟩, hP⟩
    obtain ⟨w', hw, e⟩ := List.mem_map.mp ((all _).mpr ((mem _).mpr ⟨w, rfl⟩))
    exact hc e ▸ hw

omit [Coded β] in
theorem ham_code {V : List β} (hV : V.Nodup) {code : W → β} (hc : Injective code)
    (mem : ∀ b, b ∈ V ↔ ∃ w, code w = b) {R : W → W → Prop} {r : β → β → Bool}
    (hr : ∀ x y, R x y ↔ r (code x) (code y) = true) :
    HamCycle R ↔ ∃ L, tourCheck V L = true ∧ ((steps L).all fun p => r p.1 p.2) = true := by
  rw [← tours_code hV hc mem fun L => ((steps L).all fun p => r p.1 p.2) = true]
  refine exists_congr fun l => and_congr_right fun _ => ?_
  simp [steps_map, hr]

omit [Coded β] in
/-- The Hamilton cycles of a relation on the places of a list. -/
theorem ham_self {V : List β} (hV : V.Nodup) (r : β → β → Bool) :
    HamCycle (fun i j : Fin V.length => r V[i] V[j] = true) ↔
      ∃ L, tourCheck V L = true ∧ ((steps L).all fun p => r p.1 p.2) = true := by
  refine ham_code hV (code := fun i : Fin V.length => V[i])
    (fun i j h => Fin.ext (hV.getElem_inj_iff.mp h)) (fun b => ?_) fun _ _ => Iff.rfl
  rw [List.mem_iff_getElem]
  exact ⟨fun ⟨i, h, e⟩ => ⟨⟨i, h⟩, e⟩, fun ⟨i, e⟩ => ⟨i, i.2, e⟩⟩

omit [Coded β] in
/-- A relation on `W` can be replaced by the relation on the places of the list of codes. -/
theorem ham_places {V : List β} (hV : V.Nodup) {code : W → β} (hc : Injective code)
    (mem : ∀ b, b ∈ V ↔ ∃ w, code w = b) {R : W → W → Prop} {r : β → β → Bool}
    (hr : ∀ x y, R x y ↔ r (code x) (code y) = true) :
    HamCycle R ↔ HamCycle fun i j : Fin V.length => r V[i] V[j] = true := by
  rw [ham_code hV hc mem hr, ham_self hV]
end

section
variable {α β : Type} [Coded α] [Coded β]

omit [Coded β] in
lemma steps_eq (l : List β) : steps l = (places l).map fun p =>
    (p.2, (l[(true :: p.1).length]?).getD ((l[([] : Word).length]?).getD p.2)) := by
  refine List.ext_getElem (by simp [steps, places]) fun i h₁ h₂ => ?_
  have hi : i < l.length := by simpa [steps] using h₁
  rw [getElem_steps]
  simp only [places, List.getElem_map, List.getElem_mapIdx, List.length_cons, length_ones,
    List.length_nil, Prod.mk.injEq, true_and]
  by_cases h : i + 1 < l.length
  · simp [Nat.mod_eq_of_lt h, h]
  · have e : i + 1 = l.length := by omega
    have h₀ : 0 < l.length := by omega
    simp [e, h₀]

theorem Poly.steps {l : α → List β} (hl : Poly l) : Poly fun a => steps (l a) := by
  simp only [steps_eq]
  have get {γ : Type} [Coded γ] {m : γ → List β} {i : γ → Word} {d : γ → β} (hm : Poly m)
      (hi : Poly i) (hd : Poly d) : Poly fun a => (m a)[(i a).length]?.getD (d a) := by
    have := (Poly.get hm hi).optElim hd (s := fun _ l => l) (by fun_prop)
    convert this using 2 with a
    cases (m a)[(i a).length]? <;> rfl
  refine Poly.map (Poly.places hl) (f := fun a p => (p.2, ((l a)[(true :: p.1).length]?).getD
    (((l a)[([] : Word).length]?).getD p.2))) ?_
  have hm : Poly fun p : α × Word × β => l p.1 := hl.comp (by fun_prop)
  exact Poly.prodMk (by fun_prop) (get hm (i := fun p : α × Word × β => true :: p.2.1)
    (by fun_prop) (get hm (.const _) (by fun_prop)))

theorem Poly.tourCheck [DecidableEq β] {V L : α → List β} (hV : Poly V) (hL : Poly L) :
    Poly fun a => tourCheck (V a) (L a) :=
  (Poly.eq (Poly.length hL) (Poly.length hV)).and
    (Poly.all hV (f := fun a u => decide (u ∈ L a)) (Poly.mem (hL.comp (by fun_prop)) (by fun_prop)))

/-- A tour is a certificate that can be checked quickly. The input is tested by `ok`, it has the
cities `V x`, and `good` tests the tour. -/
theorem inNP_of_tour {L : Language Bool} {ok : Word → Bool} (hok : Poly ok)
    {V : Word → List Word} (hV : Poly V) (nodup : ∀ x, (V x).Nodup) {good : Word → List Word → Bool}
    (hg : Poly fun p : Word × List Word => good p.1 p.2)
    (h : ∀ x, x ∈ L ↔ ok x = true ∧ ∃ l, tourCheck (V x) l = true ∧ good x l = true) : InNP L := by
  obtain ⟨p, hp⟩ := hV.size
  obtain ⟨q, hq⟩ := (Poly.listWord (α := List Word) .id).size
  refine inNP_iff_poly.mpr ⟨fun s => ok s.1 && (tourCheck (V s.1) (readList s.2) &&
    good s.1 (readList s.2)), ?_, q.comp p, fun x => ?_⟩
  · exact (hok.comp (by fun_prop)).and ((Poly.tourCheck (hV.comp (by fun_prop)) (by fun_prop)).and
      (hg.comp (f := fun s : Word × Word => (s.1, readList s.2)) (by fun_prop)))
  · simp only [h, Bool.and_eq_true]
    constructor
    · rintro ⟨h₀, l, h₁, h₂⟩
      refine ⟨listWord l, ?_, by simpa using ⟨h₀, h₁, h₂⟩⟩
      obtain ⟨hl, all⟩ := (tourCheck_iff (nodup x)).mp h₁
      have e : sz l = sz (V x) := sz_perm ((List.perm_ext_iff_of_nodup hl (nodup x)).mpr all)
      have h₃ := hq l
      have h₄ := hp x
      rw [sz_word] at h₃ h₄
      rw [eval_comp]
      exact h₃.trans (eval_mono q (e ▸ h₄))
    · rintro ⟨w, -, h₀, h₁, h₂⟩
      exact ⟨h₀, _, h₁, h₂⟩

omit [Coded β] in
lemma range_nodup (l : List β) : (range l).Nodup := by
  rw [range_eq]
  exact (List.nodup_finRange _).map fun i j h => Fin.ext (ones_inj h)

omit [Coded β] in
lemma mem_range {l : List β} {u : Word} : u ∈ range l ↔ ∃ i : Fin l.length, ones i = u := by
  simp [range_eq]

end

end Arche.Lessons.HardTours.Shared
