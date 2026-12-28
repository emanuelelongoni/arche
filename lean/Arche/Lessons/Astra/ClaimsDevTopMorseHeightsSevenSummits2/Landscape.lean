import Arche.Lessons.Morse.HeightsSurface

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevTopMorseHeightsSevenSummits2.Landscape
open Arche.Lessons.Morse.Paths Arche.Lessons.Morse.HeightsSurface
open Arche.Lessons.Simplicial.Chains (Complex)
open Arche.Lessons.Simplicial.Components (Vertex)

section
variable {V : Type} [Finite V] [DecidableEq V] (K : Complex V) (h : V → ℝ)

def distinct : Prop := ∀ v w, {v} ∈ K.faces → {w} ∈ K.faces → h v = h w → v = w

def pits : ℤ := {v : Vertex K | Pit K h v.val}.ncard
def peaks : ℤ := {v : Vertex K | Peak K h v.val}.ncard
def saddles : ℤ := ∑ᶠ v : Vertex K, (passes K h v.val : ℤ)

lemma balance (s : IsSurface K) (i : distinct K h) :
    pits K h - saddles K h + peaks K h = chi K := ((heights K h i).2 s).2.2

theorem missing_passes (s : IsSurface K) (i : distinct K h) :
    (chi K = 2 → pits K h = 2 + 1 → peaks K h = 5 → saddles K h = 6) ∧
    (chi K = 2 → pits K h = 1 → peaks K h = 4 → saddles K h = 3) ∧
    (chi K = 0 → pits K h = 2 → peaks K h = 3 → saddles K h = 5) := by
  have := balance K h s i
  omega

lemma pit_exists (i : distinct K h) (e : chi K = 2) : 0 < pits K h := by
  have ne : (Set.univ : Set (Vertex K)).Nonempty := by
    by_contra empty
    have z := Arche.Lessons.Morse.Heights.chiEmpty (K := K) (by
      intro s hs
      by_contra bad
      obtain ⟨v,hv⟩ := Finset.ne_empty_iff_nonempty.mp bad
      exact empty ⟨⟨v,K.down hs (Finset.singleton_subset_iff.mpr hv)⟩,Set.mem_univ _⟩)
    omega
  obtain ⟨v,_,low⟩ := Set.exists_min_image _ (fun x : Vertex K => h x.val) Set.finite_univ ne
  unfold pits
  apply Int.natCast_pos.mpr
  apply (Set.ncard_pos (Set.toFinite _)).mpr
  refine ⟨v, ?_⟩
  intro w a
  have hw : {w} ∈ K.faces := K.down a.2 (by simp)
  exact (low ⟨w,hw⟩ (Set.mem_univ _)).lt_of_ne fun t => a.1 (i _ _ v.prop hw t)

omit [DecidableEq V] in
lemma count_all (all : ∀ v, {v} ∈ K.faces) (p : V → Prop) :
    {v : Vertex K | p v.val}.ncard = {v | p v}.ncard := by
  rw [← Set.ncard_image_of_injective _ (show Function.Injective (fun v : Vertex K => v.val) from Subtype.coe_injective)]
  congr 1
  ext v
  exact ⟨by rintro ⟨w,hw,rfl⟩; exact hw,fun hw => ⟨⟨v,all v⟩,hw,rfl⟩⟩


end

namespace Octahedron
open Finset Arche.Lessons.Morse Arche.Lessons.Morse.HeightsSurface Arche.Lessons.Morse.Paths
open Arche.Lessons.Simplicial.Chains (Complex Face)

/-- A face contains at most one vertex from each opposite pair. -/
abbrev good (s : Finset (Fin 6)) : Prop :=
  (0 ∉ s ∨ 1 ∉ s) ∧ (2 ∉ s ∨ 3 ∉ s) ∧ (4 ∉ s ∨ 5 ∉ s)

def K : Complex (Fin 6) where
  faces := {s | good s}
  empty := by change good ∅; decide
  down := by
    intro s t hs ht
    change good s at hs
    change good t
    have h (i : Fin 6) : i ∈ t → i ∈ s := fun h => ht h
    unfold good at *
    grind

lemma mem (s : Finset (Fin 6)) : s ∈ K.faces ↔ good s := Iff.rfl

theorem vertices : ∀ v : Fin 6, {v} ∈ K.faces := by
  simp only [mem]
  decide

def ringAt (v : Fin 6) (i : ZMod 4) : Fin 6 :=
  if v.val < 2 then ![2,4,3,5] i else
  if v.val < 4 then ![0,4,1,5] i else ![0,2,1,3] i

set_option maxHeartbeats 3000000 in
theorem surface : IsSurface K := by
  intro v hv
  clear hv
  refine ⟨4, ringAt v, by decide, ?_, ?_⟩
  · intro i j
    revert v i j
    decide +kernel
  · simp only [mem]
    revert v
    decide +kernel

lemma count (k : ℕ) : Nat.card (Face K k) =
    (univ.filter fun s : Finset (Fin 6) => good s ∧ s.card = k).card := by
  change Nat.card {s : Finset (Fin 6) // good s ∧ s.card = k} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

set_option maxHeartbeats 3000000 in
theorem euler : chi K = 2 := by
  unfold chi
  simp only [Nat.card_fin, count]
  decide +kernel

noncomputable def h₁ (v : Fin 6) : ℝ := (![0,2,1,4,3,5] v : ℕ)
noncomputable def h₂ (v : Fin 6) : ℝ := (![0,1,2,4,3,5] v : ℕ)

theorem first : Function.Injective h₁ ∧ {v | Pit K h₁ v}.ncard = 1 ∧
    {v | Peak K h₁ v}.ncard = 1 := by
  have p : {v | Pit K h₁ v} = {0} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Pit, Adj, mem, h₁, Nat.cast_lt]
    revert v
    decide +kernel
  have q : {v | Peak K h₁ v} = {5} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Peak, Adj, mem, h₁, Nat.cast_lt]
    revert v
    decide +kernel
  refine ⟨?_, by simp [p], by simp [q]⟩
  intro i j
  simp only [h₁, Nat.cast_inj]
  revert i j
  decide +kernel

theorem second : Function.Injective h₂ ∧ {v | Pit K h₂ v}.ncard = 2 ∧
    {v | Peak K h₂ v}.ncard = 1 := by
  have p : {v | Pit K h₂ v} = {0,1} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Pit, Adj, mem, h₂, Nat.cast_lt]
    revert v
    decide +kernel
  have q : {v | Peak K h₂ v} = {5} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Peak, Adj, mem, h₂, Nat.cast_lt]
    revert v
    decide +kernel
  refine ⟨?_, by rw [p]; exact Set.ncard_pair (by decide), by simp [q]⟩
  intro i j
  simp only [h₂, Nat.cast_inj]
  revert i j
  decide +kernel

end Octahedron



section
open Octahedron
local notation "B" => Octahedron.K

lemma examples :
    IsSurface B ∧ chi B = 2 ∧ distinct B h₁ ∧ distinct B h₂ ∧
    pits B h₁ = 1 ∧ saddles B h₁ = 0 ∧ peaks B h₁ = 1 ∧
    pits B h₂ = 2 ∧ saddles B h₂ = 1 ∧ peaks B h₂ = 1 := by
  have i : distinct B h₁ := fun _ _ _ _ t => first.1 t
  have j : distinct B h₂ := fun _ _ _ _ t => second.1 t
  have a := balance B h₁ surface i
  have b := balance B h₂ surface j
  refine ⟨surface,euler,i,j,?_⟩
  unfold pits peaks at *
  rw [count_all B vertices, count_all B vertices,first.2.1,first.2.2,euler] at a
  rw [count_all B vertices, count_all B vertices,second.2.1,second.2.2,euler] at b
  simp only [count_all B vertices,first.2.1,first.2.2,second.2.1,second.2.2]
  omega

theorem what_is_independent :
    (∀ (T : Type) [Finite T] [DecidableEq T] (L : Complex T) (x y : T → ℝ),
      IsSurface L → distinct L x → distinct L y →
      pits L x - saddles L x + peaks L x = pits L y - saddles L y + peaks L y ∧
      (pits L x + saddles L x + peaks L x) % 2 = (pits L y + saddles L y + peaks L y) % 2) ∧
    (IsSurface B ∧ distinct B h₁ ∧ distinct B h₂ ∧ saddles B h₁ ≠ saddles B h₂ ∧
      pits B h₁ + peaks B h₁ ≠ pits B h₂ + peaks B h₂) := by
  constructor
  · intro T _ _ L x y s i j
    have := balance L x s i
    have := balance L y s j
    omega
  · obtain ⟨s,_,i,j,a,b,c,d,e,f⟩ := examples
    exact ⟨s,i,j,by omega,by omega⟩

theorem impossible_on_a_ball :
    (∀ (T : Type) [Finite T] [DecidableEq T] (L : Complex T) (x : T → ℝ),
      IsSurface L → chi L = 2 → distinct L x →
      ¬ (pits L x = 1 ∧ saddles L x = 2 ∧ peaks L x = 1) ∧
      ¬ (pits L x = 0 ∧ saddles L x = 1 ∧ peaks L x = 3)) ∧
    (IsSurface B ∧ chi B = 2 ∧ distinct B h₁ ∧ distinct B h₂ ∧
      pits B h₁ = 1 ∧ saddles B h₁ = 0 ∧ peaks B h₁ = 1 ∧
      pits B h₂ = 2 ∧ saddles B h₂ = 1 ∧ peaks B h₂ = 1) := by
  refine ⟨?_,examples⟩
  intro T _ _ L x s e i
  have := pit_exists L x i e
  have := balance L x s i
  omega
end
end Arche.Lessons.Astra.ClaimsDevTopMorseHeightsSevenSummits2.Landscape
