import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.FinitelyPresentedGroup
import Mathlib.Computability.Halting
import Mathlib.Tactic

/-! Finite lists of generators and relations as data for programs. A word is a list of letters; the
letter `(i, true)` is the generator with the number `i`, and `(i, false)` is its inverse. -/
namespace Arche.Lessons.Undecidable.Shared

abbrev Word := List (ℕ × Bool)

section words
variable {H K : Type*} [Group H] [Group K]

/-- The value of a word if the generators have the values `e i`. -/
def ev (e : ℕ → H) (w : Word) : H := (w.map fun l => if l.2 then e l.1 else (e l.1)⁻¹).prod

def inv (w : Word) : Word := (w.map fun l => (l.1, !l.2)).reverse

def shift (k : ℕ) (w : Word) : Word := w.map fun l => (l.1 + k, l.2)

variable (e : ℕ → H)

@[simp] lemma ev_nil : ev e [] = 1 := rfl
@[simp] lemma ev_cons (l : ℕ × Bool) (w : Word) :
    ev e (l :: w) = (if l.2 then e l.1 else (e l.1)⁻¹) * ev e w := by simp [ev]
@[simp] lemma ev_append (u v : Word) : ev e (u ++ v) = ev e u * ev e v := by simp [ev]

@[simp] lemma ev_inv (w : Word) : ev e (inv w) = (ev e w)⁻¹ := by
  induction w with
  | nil => simp [inv]
  | cons l w ih =>
    have : inv (l :: w) = inv w ++ [(l.1, !l.2)] := by simp [inv]
    rw [this, ev_append, ih]
    rcases l with ⟨i, b⟩
    cases b <;> simp

@[simp] lemma ev_shift (k : ℕ) (w : Word) : ev e (shift k w) = ev (fun i => e (i + k)) w := by
  simp [ev, shift, Function.comp_def]

lemma map_ev (f : H →* K) (w : Word) : f (ev e w) = ev (fun i => f (e i)) w := by
  induction w with
  | nil => simp
  | cons l w ih => rcases l with ⟨i, b⟩; cases b <;> simp [ih]

lemma ev_congr {e e' : ℕ → H} (w : Word) (h : ∀ l ∈ w, e l.1 = e' l.1) : ev e w = ev e' w := by
  unfold ev
  congr 1
  apply List.map_congr_left
  intro l hl
  rw [h l hl]

lemma ev_mem (S : Subgroup H) (w : Word) (h : ∀ l ∈ w, e l.1 ∈ S) : ev e w ∈ S := by
  apply S.list_prod_mem
  intro x hx
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
  split
  · exact h l hl
  · exact S.inv_mem (h l hl)

@[simp] lemma ev_replicate (n i : ℕ) (b : Bool) :
    ev e (List.replicate n (i, b)) = (if b then e i else (e i)⁻¹) ^ n := by simp [ev]
/-- The word `x_i^k`. -/
def pos (i k : ℕ) : Word := List.replicate k (i, true)
/-- The word `x_i^(-k)`. -/
def neg (i k : ℕ) : Word := List.replicate k (i, false)

@[simp] lemma ev_pos (i k : ℕ) : ev e (pos i k) = e i ^ k := by simp [pos]
@[simp] lemma ev_neg (i k : ℕ) : ev e (neg i k) = (e i ^ k)⁻¹ := by simp [neg]
end words

lemma mem_inv {w : Word} {l : ℕ × Bool} (h : l ∈ inv w) : ∃ l' ∈ w, l'.1 = l.1 := by
  simp only [inv, List.mem_reverse, List.mem_map] at h
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨a, ha, rfl⟩

lemma computable_inv : Computable inv := by
  apply Primrec.to_comp
  exact Primrec.list_reverse.comp (Primrec.list_map Primrec.id
    ((Primrec.fst.comp Primrec.snd).pair (Primrec.not.comp (Primrec.snd.comp Primrec.snd))).to₂)


/-- A finite list of generators and relations: the number of generators and the words that are
to be trivial. -/
abbrev Code := ℕ × List Word

/-- Only the generators `0, …, n - 1` occur. -/
def WF (p : Code) : Prop := ∀ r ∈ p.2, ∀ l ∈ r, l.1 < p.1

/-- The generator with the number `i` in the free group with `n` generators. -/
def letter (n i : ℕ) : FreeGroup (Fin n) := if h : i < n then FreeGroup.of ⟨i, h⟩ else 1

/-- The group that is defined by a list of generators and relations. -/
abbrev Grp (p : Code) : Type :=
  PresentedGroup {g : FreeGroup (Fin p.1) | ∃ r ∈ p.2, ev (letter p.1) r = g}

def gen (p : Code) (i : ℕ) : Grp p := PresentedGroup.mk _ (letter p.1 i)

lemma ev_gen (p : Code) (w : Word) : ev (gen p) w = PresentedGroup.mk _ (ev (letter p.1) w) :=
  (map_ev _ _ _).symm

lemma relation (p : Code) {r : Word} (h : r ∈ p.2) : ev (gen p) r = 1 := by
  rw [ev_gen]
  exact PresentedGroup.one_of_mem ⟨r, h, rfl⟩

lemma gen_big (p : Code) {i : ℕ} (h : p.1 ≤ i) : gen p i = 1 := by
  simp [gen, letter, Nat.not_lt.mpr h]

section lift
variable {H : Type*} [Group H] (p : Code) (e : ℕ → H)

lemma lift_letter (h0 : ∀ i, p.1 ≤ i → e i = 1) (i : ℕ) :
    FreeGroup.lift (fun j : Fin p.1 => e j) (letter p.1 i) = e i := by
  by_cases h : i < p.1
  · simp [letter, h]
  · simp [letter, h, h0 i (not_lt.mp h)]

/-- Values in a group that satisfy the relations define a homomorphism. -/
def lift (h0 : ∀ i, p.1 ≤ i → e i = 1) (h : ∀ r ∈ p.2, ev e r = 1) : Grp p →* H :=
  PresentedGroup.toGroup (f := fun j : Fin p.1 => e j) (by
    rintro _ ⟨r, hr, rfl⟩
    rw [map_ev]
    simpa only [lift_letter p e h0] using h r hr)

@[simp] lemma lift_gen (h0 : ∀ i, p.1 ≤ i → e i = 1) (h : ∀ r ∈ p.2, ev e r = 1) (i : ℕ) :
    lift p e h0 h (gen p i) = e i := lift_letter p e h0 i

lemma lift_ev (h0 : ∀ i, p.1 ≤ i → e i = 1) (h : ∀ r ∈ p.2, ev e r = 1) (w : Word) :
    lift p e h0 h (ev (gen p) w) = ev e w := by
  rw [map_ev]; simp

end lift

lemma hom_ext {p : Code} {H : Type*} [Group H] {f g : Grp p →* H}
    (h : ∀ i < p.1, f (gen p i) = g (gen p i)) : f = g := by
  apply PresentedGroup.ext
  intro j
  have := h j j.2
  simp only [gen, letter, j.2, dite_true] at this
  exact this

lemma generated (p : Code) : Subgroup.closure {g | ∃ i < p.1, gen p i = g} = ⊤ := by
  rw [← PresentedGroup.closure_range_of]
  congr 1
  ext g
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, by simp [gen, letter, hi]; rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j, j.2, by simp [gen, letter]; rfl⟩

/-- Each finitely presented group is given by a list of generators and relations. -/
lemma exists_code (G : Type*) [Group G] [Group.IsFinitelyPresented G] :
    ∃ p, WF p ∧ Nonempty (G ≃* Grp p) := by
  obtain ⟨n, s, hs, ⟨f⟩⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (G := G)
  have key (g : FreeGroup (Fin n)) : ∃ w : Word, (∀ l ∈ w, l.1 < n) ∧ ev (letter n) w = g := by
    obtain ⟨L, rfl⟩ := Quot.exists_rep g
    refine ⟨L.map fun l => ((l.1 : ℕ), l.2), ?_, ?_⟩
    · intro l hl
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hl
      exact a.1.2
    · change _ = FreeGroup.mk L
      induction L with
      | nil => rfl
      | cons l L ih =>
        rcases l with ⟨i, b⟩
        have : FreeGroup.mk ((i, b) :: L) = FreeGroup.mk [(i, b)] * FreeGroup.mk L := rfl
        rw [List.map_cons, ev_cons, ih, this]
        cases b <;> simp [letter, FreeGroup.of, FreeGroup.invRev]
  choose c hw hc using key
  refine ⟨(n, hs.toFinset.toList.map c), ?_, ⟨f.trans (QuotientGroup.quotientMulEquivOfEq ?_)⟩⟩
  · intro r hr l hl
    obtain ⟨g, -, rfl⟩ := List.mem_map.mp hr
    exact hw g l hl
  · congr 1
    ext g
    simp [hc]

instance (p : Code) : Group.IsFinitelyPresented (Grp p) := by
  have : Finite {g : FreeGroup (Fin p.1) | ∃ r ∈ p.2, ev (letter p.1) r = g} :=
    (((List.finite_toSet p.2).image (ev (letter p.1))).subset (by
      rintro g ⟨r, hr, h⟩; exact ⟨r, hr, h⟩)).to_subtype
  infer_instance

/-- A program decides for each word in the generators whether it is `1` in the group. -/
def WordProblemDecidable (p : Code) : Prop :=
  ∃ f : Word → Bool, Computable f ∧
    ∀ w, (∀ l ∈ w, l.1 < p.1) → (f w = true ↔ ev (gen p) w = 1)

end Arche.Lessons.Undecidable.Shared
