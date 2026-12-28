import Arche.Lessons.Astra.ClaimsDevTopMorseHeightsSevenSummits1.Degrees

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevTopMorseHeightsSevenSummits1.Middle
open Finset Arche.Lessons.Morse HeightsSurface TorusHeights Paths Degrees
open Arche.Lessons.Simplicial.Chains (Complex Face)
open Arche.Lessons.Simplicial.Components (Vertex)
open scoped Classical
variable {V : Type} [Finite V] {K : Complex V}

def mid (h : V → ℝ) (v : V) (t : Finset V) :=
  v ∈ t ∧ (∃ w ∈ t, h w < h v) ∧ (∃ w ∈ t, h v < h w)

def count (K : Complex V) (h : V → ℝ) (v : V) :=
  ((fs K 3).filter (mid h v)).card

lemma changes {m : ℕ} [NeZero m] (A : Set (ZMod m)) :
    ((univ.filter fun i => ¬ (i ∈ A ↔ i+1 ∈ A)).card : ℤ) =
      2 * (((univ.filter (· ∈ A)).card : ℤ) -
        (univ.filter fun i => i ∈ A ∧ i+1 ∈ A).card) := by
  have shift : (univ.filter fun i => i+1 ∈ A).card = (univ.filter (· ∈ A)).card := by
    rw [card_filter,card_filter]
    exact Equiv.sum_comp (Equiv.addRight (1 : ZMod m)) (fun i => if i ∈ A then (1:ℕ) else 0)
  have e : (univ.filter fun i => ¬ (i ∈ A ↔ i+1 ∈ A)).card +
      2 * (univ.filter fun i => i ∈ A ∧ i+1 ∈ A).card =
      (univ.filter (· ∈ A)).card + (univ.filter fun i => i+1 ∈ A).card := by
    simp only [card_filter, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases x : i ∈ A <;> by_cases y : i+1 ∈ A <;> simp [x,y]
  omega

variable [LinearOrder V] {h : V → ℝ}
  (inj : ∀ v w, {v} ∈ K.faces → {w} ∈ K.faces → h v = h w → v = w)
include inj

lemma around {v : V} {m : ℕ} {c : ZMod m → V} (hc : IsCycle K v m c) :
    (count K h v : ℤ) = 2 * chi (Heights.lower K h v) := by
  have := NeZero.mk (show m ≠ 0 by have := hc.1; omega)
  rw [chiLower hc,← changes]
  let t := fun i => ({v,c i,c (i+1)} : Finset V)
  have adj (i) := (adjIff hc (c i)).mpr ⟨i,rfl⟩
  have out (i) : v ≠ c i := (adj i).1
  have neq (i) : h (c i) ≠ h v := fun he => (out i).symm
    (inj _ _ (pointOf (adj i).2 (by simp)) (pointOf (adj i).2 (by simp)) he)
  have erase (i) : (t i).erase v = {c i,c (i+1)} := by
    simp [t,out]
  have iff (i) : mid h v (t i) ↔ ¬ (i ∈ low h v c ↔ i+1 ∈ low h v c) := by
    simp [mid,t,low]
    have := neq i
    have := neq (i+1)
    grind
  symm
  apply congrArg (Nat.cast : ℕ → ℤ)
  refine card_bij (fun i _ => t i) ?_ ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨(mem_fs _ _).mpr ⟨((hc.2.2 _).mpr (.inr (.inr ⟨i,rfl⟩))).2,
      card_eq_three.mpr ⟨_,_,_,out i,out (i+1),hc.2.1.ne (neOne hc.1 i),rfl⟩⟩,
      (iff i).mpr (mem_filter.mp hi).2⟩
  · intro i _ j _ eq
    exact pairInj hc (by rw [← erase,← erase,eq])
  · intro s hs
    obtain ⟨a,b⟩ := mem_filter.mp hs
    obtain ⟨hs,n⟩ := (mem_fs _ _).mp a
    have e := card_erase_add_one b.1
    rcases (hc.2.2 (s.erase v)).mp ⟨notMem_erase _ _,by rwa [insert_erase b.1]⟩ with
      r | ⟨i,r⟩ | ⟨i,r⟩
    · rw [r,card_empty] at e; omega
    · rw [r,card_singleton] at e; omega
    · have eq : t i = s := by unfold t; rw [← r,insert_erase b.1]
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,(iff i).mp (eq.symm ▸ b)⟩,eq⟩

omit [LinearOrder V] in
lemma total : ∑ᶠ v : Vertex K, count K h v.val = Nat.card (Face K 3) := by
  let := Fintype.ofFinite (Vertex K)
  have one (t : Finset V) (ht : t ∈ fs K 3) :
      ((pts K).filter fun v => mid h v t).card = 1 := by
    obtain ⟨ht,n⟩ := (mem_fs _ _).mp ht
    have mem (v : V) : v ∈ t → v ∈ pts K := fun hv => (mem_pts _).mpr (pointOf ht hv)
    have eq : (pts K).filter (fun v => mid h v t) = t.filter (fun v => mid h v t) := by
      ext v
      simp only [mem_filter]
      exact ⟨fun a => ⟨a.2.1,a.2⟩,fun a => ⟨mem v a.1,a.2⟩⟩
    rw [eq]
    obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp n
    have nx : {x} ∈ K.faces := pointOf ht (by simp)
    have ny : {y} ∈ K.faces := pointOf ht (by simp)
    have nz : {z} ∈ K.faces := pointOf ht (by simp)
    have a := mt (inj _ _ nx ny) xy
    have b := mt (inj _ _ nx nz) xz
    have c := mt (inj _ _ ny nz) yz
    have uniq : ∃! v, mid h v {x,y,z} := by
      simp only [mid,mem_insert,mem_singleton,exists_eq_or_imp,exists_eq_left]
      unfold ExistsUnique
      have order : (h x < h y ∧ h y < h z) ∨ (h z < h y ∧ h y < h x) ∨
          (h y < h x ∧ h x < h z) ∨ (h z < h x ∧ h x < h y) ∨
          (h x < h z ∧ h z < h y) ∨ (h y < h z ∧ h z < h x) := by grind
      rcases order with h|h|h|h|h|h
      · use y; grind
      · use y; grind
      · use x; grind
      · use x; grind
      · use z; grind
      · use z; grind
    obtain ⟨v,hv,uniq⟩ := uniq
    refine card_eq_one.mpr ⟨v,?_⟩
    ext w
    rw [mem_filter,mem_singleton]
    exact ⟨fun h => uniq w h.2,by rintro rfl; exact ⟨hv.1,hv⟩⟩
  rw [finsum_eq_sum_of_fintype,← sum_subtype (pts K) (fun v => mem_pts v) (count K h)]
  unfold count
  rw [incidences (pts K) (fs K 3) (mid h),sum_congr rfl one]
  simp [card_fs]

theorem certificate (hK : IsSurface K) :
    (∀ v, {v} ∈ K.faces →
      ((Pit K h v ∨ Peak K h v) → 1 - (count K h v : ℚ) / 2 = 1) ∧
      (¬ Pit K h v → ¬ Peak K h v → 1 ≤ parts K h v ∧
        1 - (count K h v : ℚ) / 2 = 1 - parts K h v)) ∧
    (∑ᶠ v : Vertex K, count K h v.val) = Nat.card (Face K 3) ∧
    (∑ᶠ v : Vertex K, (1 - (count K h v.val : ℚ)/2)) =
      (Nat.card (Face K 1) : ℚ) - Nat.card (Face K 2) + Nat.card (Face K 3) := by
  refine ⟨fun v hv => ?_,total inj,?_⟩
  · obtain ⟨m,c,hc⟩ := hK v hv
    have eq : (count K h v : ℚ) = 2 * (chi (Heights.lower K h v) : ℚ) := by
      exact_mod_cast around inj hc
    obtain ⟨p,q,_,r⟩ := local_contribution hc inj
    constructor
    · rintro (hp|hp)
      · rw [eq,p hp]; norm_num
      · rw [eq,q hp]; norm_num
    · intro hp hq
      obtain ⟨a,b⟩ := r hp hq
      refine ⟨a,?_⟩
      rw [eq,b]
      push_cast
      ring
  · let := Fintype.ofFinite (Vertex K)
    have a := total inj
    rw [finsum_eq_sum_of_fintype] at a
    rw [finsum_eq_sum_of_fintype,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
      ← Nat.card_eq_fintype_card,vertices,← sum_div,← Nat.cast_sum,a]
    have b : 2 * (Nat.card (Face K 2) : ℚ) = 3 * Nat.card (Face K 3) := by
      exact_mod_cast (counts hK).1
    linarith

end Arche.Lessons.Astra.ClaimsDevTopMorseHeightsSevenSummits1.Middle
