import Arche.Lessons.First.W1Numbers.Recursion

set_option autoImplicit false

namespace Arche.Developments.Postman.Claim3

/-!
Certificate for the claim `m3` of `dev.set.numbers.recursion.postman`, the proof from below in the
section "Why does the order succeed?". The recursion theorem is not used: the map is glued together
from the correct lists.
-/

open Arche.Lessons.First.W1Numbers.Recursion

section
variable {N Y : Type*}

/-- A correct list: a map on a set `D` of numbers that contains `0`, and with `s n` also `n`, which
satisfies the two equations as far as it goes. -/
def Correct (zero : N) (s : N → N) (c : Y) (g : N × Y → Y) (D : Set N) (r : D → Y) : Prop :=
  (∃ h0 : zero ∈ D, r ⟨zero, h0⟩ = c) ∧
    ∀ (n : N) (hs : s n ∈ D), ∃ hn : n ∈ D, r ⟨s n, hs⟩ = g (n, r ⟨n, hn⟩)

variable {zero : N} {s : N → N} {c : Y} {g : N × Y → Y}

/-- Two correct lists agree wherever both are defined. Only induction is used. -/
theorem agree (ind : SubsetInduction zero s) {D D' : Set N} {r : D → Y} {r' : D' → Y}
    (h : Correct zero s c g D r) (h' : Correct zero s c g D' r') (n : N) :
    ∀ (hn : n ∈ D) (hn' : n ∈ D'), r ⟨n, hn⟩ = r' ⟨n, hn'⟩ := by
  refine ind.prop (P := fun n => ∀ (hn : n ∈ D) (hn' : n ∈ D'), r ⟨n, hn⟩ = r' ⟨n, hn'⟩)
    (fun _ _ => ?_) (fun n ih hs hs' => ?_) n
  · obtain ⟨_, e⟩ := h.1
    obtain ⟨_, e'⟩ := h'.1
    exact e.trans e'.symm
  · obtain ⟨hn, e⟩ := h.2 n hs
    obtain ⟨hn', e'⟩ := h'.2 n hs'
    rw [e, e', ih hn hn']

/-- A correct list that reaches `n` can be made longer, so that it reaches `s n`. -/
theorem extend (h : Postulates zero s) {D : Set N} {r : D → Y} (hr : Correct zero s c g D r) {n : N}
    (hn : n ∈ D) : ∃ (D' : Set N) (r' : D' → Y), Correct zero s c g D' r' ∧ s n ∈ D' := by
  classical
  by_cases hs : s n ∈ D
  · exact ⟨D, r, hr, hs⟩
  let r' : (insert (s n) D : Set N) → Y :=
    fun x => if hx : x.1 ∈ D then r ⟨x.1, hx⟩ else g (n, r ⟨n, hn⟩)
  have old : ∀ x (hx : x ∈ D), r' ⟨x, Or.inr hx⟩ = r ⟨x, hx⟩ := fun x hx => dite_eq_left hx
  refine ⟨insert (s n) D, r', ⟨?_, fun m hm => ?_⟩, Or.inl rfl⟩
  · obtain ⟨h0, e⟩ := hr.1
    exact ⟨Or.inr h0, (old _ h0).trans e⟩
  · by_cases hmD : s m ∈ D
    · obtain ⟨hm', e⟩ := hr.2 m hmD
      exact ⟨Or.inr hm', by rw [old _ hmD, old _ hm', e]⟩
    · -- the new place: `s m = s n`, and so `m = n`
      obtain rfl := h.succ_cancel m n (hm.resolve_right hmD)
      exact ⟨Or.inr hn, by rw [old _ hn]; exact dite_eq_right hmD⟩

/-- Every number lies in the domain of some correct list. -/
theorem reaches (h : Postulates zero s) (c : Y) (g : N × Y → Y) (n : N) :
    ∃ (D : Set N) (r : D → Y), Correct zero s c g D r ∧ n ∈ D := by
  refine h.subset_induction.prop
    (P := fun n => ∃ (D : Set N) (r : D → Y), Correct zero s c g D r ∧ n ∈ D)
    ⟨{zero}, fun _ => c, ⟨⟨rfl, rfl⟩, fun n hn => absurd hn (h.succ_ne_zero n)⟩, rfl⟩ ?_ n
  rintro n ⟨D, r, hr, hn⟩
  exact extend h hr hn

end

/-- The claim `m3`. -/
theorem certificate (N Y : Type*) (zero : N) (s : N → N) (h : Postulates zero s) (c : Y)
    (g : N × Y → Y) :
    -- every `n` lies in the domain of some correct list
    (∀ n, ∃ (D : Set N) (r : D → Y), Correct zero s c g D r ∧ n ∈ D) ∧
    -- two correct lists agree wherever both are defined
    (∀ (D D' : Set N) (r : D → Y) (r' : D' → Y), Correct zero s c g D r → Correct zero s c g D' r' →
      ∀ (n : N) (hn : n ∈ D) (hn' : n ∈ D'), r ⟨n, hn⟩ = r' ⟨n, hn'⟩) ∧
    -- their union is a map `f` on all of `N`, and `f` is the only map with the two equations
    ∃ f : N → Y,
      (∀ n y, f n = y ↔ ∃ (D : Set N) (r : D → Y) (hn : n ∈ D), Correct zero s c g D r ∧
        r ⟨n, hn⟩ = y) ∧
      (f zero = c ∧ ∀ n, f (s n) = g (n, f n)) ∧
      ∀ f' : N → Y, (f' zero = c ∧ ∀ n, f' (s n) = g (n, f' n)) → f' = f := by
  have ind := h.subset_induction
  refine ⟨reaches h c g, fun D D' r r' hr hr' n => agree ind hr hr' n, ?_⟩
  choose D r hr mem using reaches h c g
  -- the union of all correct lists
  have glue : ∀ {D' : Set N} {r' : D' → Y}, Correct zero s c g D' r' → ∀ (n : N) (hn : n ∈ D'),
      r n ⟨n, mem n⟩ = r' ⟨n, hn⟩ := fun hr' n hn => agree ind (hr n) hr' n (mem n) hn
  have eqs : r zero ⟨zero, mem zero⟩ = c ∧
      ∀ n, r (s n) ⟨s n, mem (s n)⟩ = g (n, r n ⟨n, mem n⟩) := by
    refine ⟨(hr zero).1.2, fun n => ?_⟩
    obtain ⟨hn, e⟩ := (hr (s n)).2 n (mem (s n))
    rw [e, glue (hr (s n)) n hn]
  refine ⟨fun n => r n ⟨n, mem n⟩, fun n y => ⟨fun e => ⟨D n, r n, mem n, hr n, e⟩, ?_⟩, eqs,
    fun f' hf' => recursion_unique ind eqs hf'⟩
  rintro ⟨D', r', hn, hr', rfl⟩
  exact glue hr' n hn

end Arche.Developments.Postman.Claim3
