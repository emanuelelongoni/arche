import Arche.Lessons.Morse.TorusHeights
import Arche.Lessons.Astra.ClaimsDevTopMorseHeightsSevenSummits1.Degrees

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevTopMorseHeightsSevenSummits1.Torus
open Arche.Lessons.Morse HeightsSurface Paths TorusHeights
open Arche.Lessons.Simplicial.Chains (Complex Face)
open Arche.Lessons.Simplicial.Components (Vertex)
open Finset

abbrev V (m n : ℕ) := ZMod m × ZMod n
variable {m n : ℕ} [NeZero m] [NeZero n]

def e : V m n := (1,0)
def f : V m n := (0,1)
def grid (m n : ℕ) [NeZero m] [NeZero n] : Complex (V m n) where
  faces := {s | ∃ v, s ⊆ {v,v+e,v+e+f} ∨ s ⊆ {v,v+f,v+e+f}}
  empty := ⟨0, .inl (empty_subset _)⟩
  down := fun ⟨i,h⟩ sub => ⟨i,h.imp sub.trans sub.trans⟩

def delta : Fin 6 → V m n := ![e,e+f,f,-e,-e-f,-f]
def nb (v : V m n) (i : ZMod 6) := v + delta i

lemma diff {k : ℕ} (hk : 3 ≤ k) :
    (0 : ZMod k) ≠ 1 ∧ (1 : ZMod k) ≠ -1 := by
  refine ⟨by simpa using neOne hk 0, fun h => neTwo hk 0 ?_⟩
  calc
    (0 : ZMod k) = -1 + 1 := by simp
    _ = 0 + 1 + 1 := by rw [← h, zero_add]

omit [NeZero m] [NeZero n] in
lemma separate (hm : 3 ≤ m) (hn : 3 ≤ n) :
    Function.Injective (delta (m := m) (n := n)) ∧ ∀ i : Fin 6, delta (m := m) (n := n) i ≠ 0 := by
  obtain ⟨a,b⟩ := diff hm
  obtain ⟨c,d⟩ := diff hn
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [delta, e, f, Prod.ext_iff, sub_eq_add_neg, a, a.symm, b, b.symm, c, c.symm, d, d.symm]
  · intro i
    fin_cases i <;> simp [delta, e, f, Prod.ext_iff, sub_eq_add_neg, a.symm, c.symm]

def tri (v : V m n) (i : ZMod 6) : Finset (V m n) := {v, nb v i, nb v (i+1)}

section
omit [NeZero m] [NeZero n]
lemma t0 (v : V m n) : tri v 0 = {v, v+e, v+e+f} := by
  change ({v, v+e, v+(e+f)} : Finset _) = _
  rw [add_assoc]
lemma t1 (v : V m n) : tri v 1 = {v, v+f, v+e+f} := by
  change ({v, v+(e+f), v+f} : Finset _) = _
  rw [add_assoc, pair_comm]

lemma t2 (v : V m n) : tri (v+e) 2 = tri v 0 := by
  rw [t0]
  change ({v+e, v+e+f, v+e+ -e} : Finset _) = _
  rw [add_neg_cancel_right, pair_comm, insert_comm]
lemma t3 (v : V m n) : tri (v+e+f) 3 = tri v 1 := by
  rw [t1]
  change ({v+e+f, v+e+f+ -e, v+e+f+(-e-f)} : Finset _) = _
  rw [show v+e+f+ -e = v+f by abel, show v+e+f+(-e-f) = v by abel,
      pair_comm, insert_comm, pair_comm]
lemma t4 (v : V m n) : tri (v+e+f) 4 = tri v 0 := by
  rw [t0]
  change ({v+e+f, v+e+f+(-e-f), v+e+f+ -f} : Finset _) = _
  rw [add_neg_cancel_right, show v+e+f+(-e-f) = v by abel, insert_comm, pair_comm]
lemma t5 (v : V m n) : tri (v+f) 5 = tri v 1 := by
  rw [t1]
  change ({v+f, v+f+ -f, v+f+e} : Finset _) = _
  rw [add_neg_cancel_right, show v+f+e = v+e+f by abel, insert_comm]

end
lemma triangle (v : V m n) (i : ZMod 6) : tri v i ∈ (grid m n).faces := by
  have a (u : V m n) : tri u 0 ∈ (grid m n).faces := ⟨u, .inl (t0 u).subset⟩
  have b (u : V m n) : tri u 1 ∈ (grid m n).faces := ⟨u, .inr (t1 u).subset⟩
  change Fin 6 at i
  fin_cases i
  · exact a v
  · exact b v
  · have eq := t2 (v-e)
    simp only [sub_add_cancel] at eq
    exact eq.symm ▸ a (v-e)
  · have eq := t3 (v-f-e)
    simp only [sub_add_cancel] at eq
    exact eq.symm ▸ b (v-f-e)
  · have eq := t4 (v-f-e)
    simp only [sub_add_cancel] at eq
    exact eq.symm ▸ a (v-f-e)
  · have eq := t5 (v-f)
    simp only [sub_add_cancel] at eq
    exact eq.symm ▸ b (v-f)

lemma incident {v : V m n} {s : Finset (V m n)} (h : insert v s ∈ (grid m n).faces) :
    ∃ i, insert v s ⊆ tri v i := by
  obtain ⟨u, a|b⟩ := h
  · have hv := a (mem_insert_self _ _)
    simp only [mem_insert, mem_singleton] at hv
    rw [← t0] at a
    rcases hv with rfl | rfl | rfl
    · exact ⟨0,a⟩
    · exact ⟨2, by rwa [t2]⟩
    · exact ⟨4, by rwa [t4]⟩
  · have hv := b (mem_insert_self _ _)
    simp only [mem_insert, mem_singleton] at hv
    rw [← t1] at b
    rcases hv with rfl | rfl | rfl
    · exact ⟨1,b⟩
    · exact ⟨5, by rwa [t5]⟩
    · exact ⟨3, by rwa [t3]⟩

lemma pairCases {A : Type} [DecidableEq A] {s : Finset A} {a b : A} (h : s ⊆ {a,b}) :
    s = ∅ ∨ s = {a} ∨ s = {b} ∨ s = {a,b} := by
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ s
  · right; right; right; exact Subset.antisymm h (by simp [insert_subset_iff,ha,hb])
  · right; left; ext x; specialize @h x; simp at *; grind
  · right; right; left; ext x; specialize @h x; simp at *; grind
  · left; ext x; specialize @h x; simp at *; grind

lemma cycle (hm : 3 ≤ m) (hn : 3 ≤ n) (v : V m n) : IsCycle (grid m n) v 6 (nb v) := by
  obtain ⟨hi, hz⟩ := separate hm hn
  have out (i : ZMod 6) : v ≠ nb v i := fun h =>
    hz i (add_left_cancel (show v + delta i = v + 0 from h.symm.trans (add_zero v).symm))
  refine ⟨by decide, fun i j h => hi (add_left_cancel h), fun s => ⟨?_, ?_⟩⟩
  · rintro ⟨hv,h⟩
    obtain ⟨i, hs⟩ := incident h
    have sub : s ⊆ {nb v i, nb v (i+1)} := (insert_subset_insert_iff hv).mp hs
    rcases pairCases sub with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl ⟨i,rfl⟩)
    · exact .inr (.inl ⟨i+1,rfl⟩)
    · exact .inr (.inr ⟨i,rfl⟩)
  · rintro (rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact ⟨notMem_empty _, ⟨v,.inl (by simp)⟩⟩
    · exact ⟨by simp [out], (grid m n).down (triangle v i) (by simp [tri, insert_subset_iff])⟩
    · exact ⟨by simp [out], triangle v i⟩

lemma six {W : Type} [Finite W] [d : DecidableEq W] (K : Complex W)
    (h : IsSurface K) (deg : ∀ v, {w | Adj K v w}.ncard = 6) :
    Nat.card (Face K 2) = 3 * Nat.card (Face K 1) ∧
    Nat.card (Face K 3) = 2 * Nat.card (Face K 1) ∧ chi K = 0 ∧
    ∀ s ∈ K.faces, s.card = 2 → (SurfaceBounds.around K s).ncard = 2 := by
  let o := LinearOrder.lift' (Finite.equivFin W) (Finite.equivFin W).injective
  have he : d = o.toDecidableEq := Subsingleton.elim _ _
  subst d
  let := Fintype.ofFinite (Vertex K)
  obtain ⟨a,b⟩ := Degrees.counts h
  simp_rw [deg] at b
  rw [finsum_eq_sum_of_fintype,sum_const,card_univ,nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, Degrees.vertices] at b
  rw [Nat.cast_id] at b
  have euler := SurfaceMatching.chiThree (dim h)
  exact ⟨by omega, by omega, by omega, two h⟩

theorem certificate (hm : 3 ≤ m) (hn : 3 ≤ n) :
    IsSurface (grid m n) ∧
    (∀ s ∈ (grid m n).faces, s.card = 2 → (SurfaceBounds.around (grid m n) s).ncard = 2) ∧
    Nat.card (Face (grid m n) 1) = m*n ∧ Nat.card (Face (grid m n) 2) = 3*m*n ∧
    Nat.card (Face (grid m n) 3) = 2*m*n ∧
    (∀ v, {w | Adj (grid m n) v w}.ncard = 6) ∧ chi (grid m n) = 0 ∧
    ∀ h : V m n → ℝ, Function.Injective h →
      2 ≤ ∑ᶠ v : Vertex (grid m n), (passes (grid m n) h v.val : ℤ) := by
  have hK : IsSurface (grid m n) := fun v _ => ⟨6, _, cycle hm hn v⟩
  have pts (v : V m n) : {v} ∈ (grid m n).faces := ⟨v, .inl (by simp)⟩
  have deg (v : V m n) : {w | Adj (grid m n) v w}.ncard = 6 := by
    have eq : {w | Adj (grid m n) v w} = Set.range (nb v) := by
      ext w
      simp only [Set.mem_ofPred_eq, adjIff (cycle hm hn v), Set.mem_range, eq_comm]
    rw [eq, Set.ncard_range_of_injective (cycle hm hn v).2.1, Nat.card_eq_fintype_card, ZMod.card]
  have count : Nat.card (Face (grid m n) 1) = m*n := by
    rw [← Degrees.vertices]
    have e : Vertex (grid m n) ≃ V m n := Equiv.subtypeUnivEquiv pts
    rw [Nat.card_congr e]
    simp [V,Nat.card_eq_fintype_card,ZMod.card]
  obtain ⟨a,b,c,d⟩ := six _ hK deg
  refine ⟨hK,d,count,by rw [a,count,mul_assoc],by rw [b,count,mul_assoc],deg,c,?_⟩
  intro h inj
  obtain ⟨x,-,hx⟩ := exists_min_image univ h univ_nonempty
  obtain ⟨y,-,hy⟩ := exists_max_image univ h univ_nonempty
  have p : 0 < {v : Vertex (grid m n) | Pit (grid m n) h v.val}.ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨⟨x,pts x⟩, fun w hw => (hx w (mem_univ _)).lt_of_ne (inj.ne hw.1)⟩
  have q : 0 < {v : Vertex (grid m n) | Peak (grid m n) h v.val}.ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨⟨y,pts y⟩, fun w hw => (hy w (mem_univ _)).lt_of_ne (inj.ne hw.1.symm)⟩
  have eq := ((heights _ h (fun _ _ _ _ he => inj he)).2 hK).2.2
  omega

end Arche.Lessons.Astra.ClaimsDevTopMorseHeightsSevenSummits1.Torus
