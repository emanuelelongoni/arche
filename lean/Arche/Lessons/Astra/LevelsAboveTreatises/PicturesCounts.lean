import Arche.Lessons.Astra.LevelsAboveTreatises.PicturesLabels

namespace Arche.Lessons.Astra.LevelsAboveTreatises.PicturesCounts
open Arche.Lessons.Astra.LevelsAboveTreatises.PicturesLines
open Arche.Lessons.Astra.LevelsAboveTreatises.PicturesLabels
open Arche.Lessons.Quivers.FourLines
open Finset
noncomputable section

variable {K : Type*} [Field K] {n : ℕ}

/-- An incoming map from K is given by the image of 1. This relation allows
one change of basis at the centre and one nonzero scalar for each source. -/
theorem bases (p q : Fin n → Plane K) : Same p q ↔
    ∃ g : Change K, ∀ i, ∃ u : Kˣ, (u : K) • g (p i) = q i := by
  simp only [Same, scalar]

def relation (K : Type*) [Field K] (n : ℕ) : Setoid (Fin n → Plane K) where
  r := Same
  iseqv := ⟨fun _ => ⟨LinearEquiv.refl K _, fun _ => rfl⟩,
    fun h => PicturesLines.symm h, fun h k => PicturesLines.trans h k⟩

abbrev Classes (K : Type*) [Field K] (n : ℕ) := Quotient (relation K n)
def cl (p : Fin n → Plane K) : Classes K n := Quotient.mk _ p

theorem eqCl {p q : Fin n → Plane K} : cl p = cl q ↔ Same p q := Quotient.eq

def small (K : Type*) [Field K] : Patterns n → Classes K n :=
  Quotient.lift (fun p : Labels n => cl (draw K ∘ p)) (by
    rintro p q ⟨g, rfl⟩
    exact eqCl.mpr (PicturesLines.symm (rename q g)))

theorem injective (K : Type*) [Field K] : Function.Injective (small (n := n) K) := by
  intro x y
  induction x using Quotient.inductionOn with
  | _ p =>
    induction y using Quotient.inductionOn with
    | _ q =>
      intro e
      exact Quotient.sound (relabel q p (PicturesLines.symm (eqCl.mp e)))

/-- Extend the lines that occur to a set of three lines and straighten those. -/
theorem cover (p : Fin n → Plane K) (hp : n ≤ 3 ∨ n = 4 ∧ ¬Different p) :
    ∃ u : Patterns n, small K u = cl p := by
  classical
  let s := univ.image (fun i => line (p i))
  let t := univ.image (fun i => line (triple K i))
  have hs : s.card ≤ n := card_image_le.trans (by simp)
  have ht : t.card = 3 := by
    unfold t
    rw [card_image_of_injective _ (firstThree K).2]
    simp
  have hb : (s.erase ⊥).card ≤ 3 := by
    rcases hp with h|⟨h,hn⟩
    · exact (card_le_card (erase_subset _ _)).trans (hs.trans h)
    by_cases hz : ⊥ ∈ s
    · rw [card_erase_of_mem hz]
      omega
    rw [erase_eq_of_notMem hz]
    by_contra! hbig
    apply hn
    refine ⟨fun i e => hz (mem_image.mpr ⟨i, mem_univ _, lineZero.mpr e⟩), ?_⟩
    have hc : s.card = (univ : Finset (Fin n)).card := by simp; omega
    exact fun i j he => (card_image_iff.mp hc) (mem_univ i) (mem_univ j) he
  obtain ⟨u, hsu, hut, hu⟩ := exists_subsuperset_card_eq
    (subset_union_left (s₂ := t)) hb (ht.ge.trans (card_le_card subset_union_right))
  have rep (L : u) : ∃ v : Plane K, v ≠ 0 ∧ line v = L.val := by
    rcases mem_union.mp (hut L.property) with h|h
    · obtain ⟨hne,hl⟩ := mem_erase.mp h
      obtain ⟨i,_,e⟩ := mem_image.mp hl
      exact ⟨p i, fun hv => hne (e.symm.trans (lineZero.mpr hv)), e⟩
    · obtain ⟨i,_,e⟩ := mem_image.mp h
      exact ⟨_,(firstThree K).1 i,e⟩
  choose v hv he using rep
  let e := (equivFinOfCardEq hu).symm
  have hd : Different (v ∘ e) := by
    refine ⟨fun i => hv _, ?_⟩
    intro i j h
    change line (v (e i)) = line (v (e j)) at h
    rw [he, he] at h
    exact e.injective (Subtype.ext h)
  obtain ⟨g,hg⟩ := normalized hd
  have label (i : Fin n) : ∃ a : Label, line (g (p i)) = line (draw K a) := by
    by_cases hi : p i = 0
    · exact ⟨none, by simp [hi,draw]⟩
    have hl : line (p i) ∈ u := hsu (mem_erase.mpr
      ⟨mt lineZero.mp hi, mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩)
    obtain ⟨k,hk⟩ := e.surjective ⟨_,hl⟩
    have heq : line (p i) = line (v (e k)) := by rw [he,hk]
    exact ⟨some k, ((transport g).mpr heq).trans (hg k)⟩
  choose a ha using label
  exact ⟨Quotient.mk _ (show Labels n from a), eqCl.mpr (PicturesLines.symm ⟨g,ha⟩)⟩

/-- Four distinct nonzero lines cannot be encoded with three labels. -/
theorem limited (p : Labels 4) : ¬Different (draw K ∘ p) := by
  intro h
  have hex (i : Fin 4) : ∃ a, p i = some a := Option.ne_none_iff_exists'.mp
    (fun e => h.1 i ((zero (K := K) _).mpr e))
  choose a ha using hex
  have hi : Function.Injective a := by
    intro i j e
    apply h.2
    change line (draw K (p i)) = line (draw K (p j))
    rw [ha,ha,e]
  have hc := Fintype.card_le_of_injective _ hi
  simp at hc

theorem countThree (K : Type*) [Field K] : Nat.card (Classes K 3) = 15 := by
  have hs : Function.Surjective (small (n := 3) K) := by
    intro x
    induction x using Quotient.inductionOn with
    | _ p => exact cover p (Or.inl le_rfl)
  exact (Nat.card_congr (Equiv.ofBijective _ ⟨injective K, hs⟩).symm).trans counts.1

abbrev Parameter (K : Type*) [Field K] := {l : K // l ≠ 0 ∧ l ≠ 1}

def classify (K : Type*) [Field K] : Patterns 4 ⊕ Parameter K → Classes K 4 :=
  Sum.elim (small K) (fun l => cl (gen l.val))

theorem bijection (K : Type*) [Field K] : Function.Bijective (classify K) := by
  have dis (u : Patterns 4) (l : Parameter K) : small K u ≠ cl (gen l.val) := by
    induction u using Quotient.inductionOn with
    | _ p =>
      intro e
      exact limited (K := K) p (preserves (PicturesLines.symm (eqCl.mp e))
        (allowed l.val l.property.1 l.property.2))
  constructor
  · rintro (a|a) (b|b) e
    · exact congrArg Sum.inl (injective K e)
    · exact (dis a b e).elim
    · exact (dis b a e.symm).elim
    · exact congrArg Sum.inr (Subtype.ext (uniqueSlope (eqCl.mp e)))
  · intro x
    induction x using Quotient.inductionOn with
    | _ p =>
      by_cases hp : Different p
      · obtain ⟨l,⟨h0,h1,he⟩,_⟩ := four p hp
        exact ⟨Sum.inr ⟨l,h0,h1⟩, (eqCl.mpr he).symm⟩
      obtain ⟨u,hu⟩ := cover p (Or.inr ⟨rfl,hp⟩)
      exact ⟨Sum.inl u,hu⟩

theorem countFour (K : Type*) [Field K] [Finite K] :
    Nat.card (Classes K 4) = Nat.card K + 49 := by
  classical
  let := Fintype.ofFinite K
  have hp : Nat.card (Parameter K) = Nat.card K - 2 := by
    have ht : Parameter K = {x : K // x ∉ ({0,1} : Finset K)} := by
      unfold Parameter
      simp
    rw [ht, Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Nat.card_eq_fintype_card]
    rw [Fintype.card_coe, Finset.card_pair zero_ne_one]
  rw [Nat.card_congr (Equiv.ofBijective _ (bijection K)).symm, Nat.card_sum, counts.2, hp]
  have := Finite.one_lt_card (α := K)
  omega

end
end Arche.Lessons.Astra.LevelsAboveTreatises.PicturesCounts
