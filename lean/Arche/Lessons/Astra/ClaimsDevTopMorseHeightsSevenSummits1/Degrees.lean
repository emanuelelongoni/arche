import Arche.Lessons.Morse.TorusHeights

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevTopMorseHeightsSevenSummits1.Degrees
open Finset Arche.Lessons.Morse HeightsSurface TorusHeights Paths
open Arche.Lessons.Simplicial.Chains (Complex Face)
open Arche.Lessons.Simplicial.Components (Vertex)
open scoped Classical
variable {V : Type} [Finite V] {K : Complex V}

def fs (K : Complex V) (n : ℕ) : Finset (Finset V) :=
  (Set.toFinite {s | s ∈ K.faces ∧ s.card = n}).toFinset

@[simp] lemma mem_fs (s : Finset V) (n : ℕ) : s ∈ fs K n ↔ s ∈ K.faces ∧ s.card = n := by
  simp [fs]

lemma card_fs (K : Complex V) (n : ℕ) : (fs K n).card = Nat.card (Face K n) := by
  rw [← Set.ncard_coe_finset,fs,Set.Finite.coe_toFinset]
  rfl

def pts (K : Complex V) : Finset V := (Set.toFinite {v | {v} ∈ K.faces}).toFinset

@[simp] lemma mem_pts (v : V) : v ∈ pts K ↔ {v} ∈ K.faces := by simp [pts]

lemma vertices (K : Complex V) : Nat.card (Vertex K) = Nat.card (Face K 1) := by
  apply Nat.card_congr
  refine Equiv.ofBijective (fun v : Vertex K => (⟨{v.val},v.prop,card_singleton _⟩ : Face K 1)) ⟨?_,?_⟩
  · exact fun _ _ he => Subtype.ext (singleton_injective (congrArg Subtype.val he))
  · rintro ⟨s,hs,h⟩
    obtain ⟨v,rfl⟩ := card_eq_one.mp h
    exact ⟨⟨v,hs⟩,rfl⟩

lemma incidences {α β : Type} (A : Finset α) (B : Finset β) (r : α → β → Prop)
    [DecidableRel r] :
    ∑ a ∈ A, (B.filter (r a)).card = ∑ b ∈ B, (A.filter fun a => r a b).card := by
  simp only [card_filter]
  rw [sum_comm]

variable [LinearOrder V]
lemma counts (hK : IsSurface K) :
    2 * Nat.card (Face K 2) = 3 * Nat.card (Face K 3) ∧
    ∑ᶠ v : Vertex K, {w | Adj K v.val w}.ncard = 2 * Nat.card (Face K 2) := by
  classical
  have around (e : Finset V) (he : e ∈ fs K 2) :
      ((fs K 3).filter fun t => e ⊆ t).card = 2 := by
    obtain ⟨he,h⟩ := (mem_fs _ _).mp he
    rw [← two hK e he h,← Set.ncard_coe_finset]
    congr 1
    ext t
    simp [SurfaceBounds.around,and_assoc]
  have edges (t : Finset V) (ht : t ∈ fs K 3) :
      ((fs K 2).filter fun e => e ⊆ t).card = 3 := by
    obtain ⟨ht,h⟩ := (mem_fs _ _).mp ht
    rw [show (fs K 2).filter (fun e => e ⊆ t) = powersetCard 2 t by
      ext e
      simp only [mem_filter,mem_fs,mem_powersetCard]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨K.down ht h.1,h.2⟩,h.1⟩⟩,
      card_powersetCard,h]
    decide
  constructor
  · have eq := incidences (fs K 2) (fs K 3) (fun e t => e ⊆ t)
    rw [sum_congr rfl around,sum_congr rfl edges] at eq
    simpa [card_fs,mul_comm] using eq
  let := Fintype.ofFinite (Vertex K)
  have ends (e : Finset V) (he : e ∈ fs K 2) : ((pts K).filter (· ∈ e)).card = 2 := by
    obtain ⟨he,h⟩ := (mem_fs _ _).mp he
    rw [show (pts K).filter (· ∈ e) = e by
      ext v
      simp only [mem_filter,mem_pts]
      exact and_iff_right_of_imp (pointOf he),h]
  have deg (v : V) : {w | Adj K v w}.ncard = ((fs K 2).filter (v ∈ ·)).card := by
    rw [← Set.ncard_coe_finset]
    have eq : (↑((fs K 2).filter (v ∈ ·)) : Set (Finset V)) =
        (fun w => ({v,w} : Finset V)) '' {w | Adj K v w} := by
      ext e
      simp only [mem_coe,mem_filter,mem_fs,Set.mem_image,Set.mem_ofPred_eq,Adj]
      constructor
      · rintro ⟨⟨h,k⟩,m⟩
        obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp k
        simp only [mem_insert,mem_singleton] at m
        rcases m with rfl|rfl
        · exact ⟨j,⟨ne,h⟩,rfl⟩
        · rw [pair_comm] at h ⊢
          exact ⟨i,⟨ne.symm,h⟩,rfl⟩
      · rintro ⟨w,⟨ne,h⟩,rfl⟩
        exact ⟨⟨h,card_pair ne⟩,by simp⟩
    rw [eq, Set.InjOn.ncard_image]
    intro i hi j hj h
    change ({v,i} : Finset V) = {v,j} at h
    have m : i ∈ ({v,j} : Finset V) := h ▸ by simp
    simpa [hi.1.symm] using m
  rw [finsum_eq_sum_of_fintype,← sum_subtype (pts K) (fun v => mem_pts v)
    (fun v => {w | Adj K v w}.ncard)]
  simp_rw [deg]
  rw [incidences (pts K) (fs K 2) (fun v e => v ∈ e),sum_congr rfl ends]
  simp [card_fs,mul_comm]

theorem certificate (hK : IsSurface K) :
    2 * Nat.card (Face K 2) = 3 * Nat.card (Face K 3) ∧
    chi K = Nat.card (Face K 1) - Nat.card (Face K 2) + Nat.card (Face K 3) ∧
    ∑ᶠ v : Vertex K, (6 - ({w | Adj K v.val w}.ncard : ℤ)) = 6 * chi K ∧
    (chi K = 2 → ∃ v : Vertex K, {w | Adj K v.val w}.ncard ≤ 5) := by
  classical
  let := Fintype.ofFinite (Vertex K)
  obtain ⟨a,b⟩ := counts hK
  have e := SurfaceMatching.chiThree (dim hK)
  have s : ∑ᶠ v : Vertex K, (6 - ({w | Adj K v.val w}.ncard : ℤ)) = 6 * chi K := by
    rw [finsum_eq_sum_of_fintype,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
      ← Nat.card_eq_fintype_card,vertices,← Nat.cast_sum,e]
    rw [finsum_eq_sum_of_fintype] at b
    omega
  refine ⟨a,e,s,fun h => ?_⟩
  by_contra! bad
  rw [h,finsum_eq_sum_of_fintype] at s
  have neg : ∑ v : Vertex K, (6 - ({w | Adj K v.val w}.ncard : ℤ)) ≤ 0 :=
    sum_nonpos fun v _ => by have := bad v; omega
  omega

end Arche.Lessons.Astra.ClaimsDevTopMorseHeightsSevenSummits1.Degrees
