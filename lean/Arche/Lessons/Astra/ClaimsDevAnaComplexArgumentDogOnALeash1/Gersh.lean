import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaComplexArgumentDogOnALeash1.Gersh

open Matrix Polynomial Set
open scoped Classical ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev M (ι : Type*) := Matrix ι ι ℂ

lemma enumerate (A : M ι) : ∃ w : ι → ℂ, A.charpoly = ∏ j, (X - C (w j)) := by
  let l := A.charpoly.roots.toList
  have hs := IsAlgClosed.splits A.charpoly
  have hn : Fintype.card ι = Fintype.card (Fin l.length) := by
    simp [l, ← hs.natDegree_eq_card_roots]
  let e := Fintype.equivOfCardEq hn
  refine ⟨fun i => l[(e i).val], ?_⟩
  rw [e.prod_comp (fun i => X - C l[i.val]), Fin.prod_univ_fun_getElem l (fun z => X - C z)]
  have h := hs.eq_prod_roots_of_monic A.charpoly_monic
  simpa [l] using h

lemma listed (A : M ι) (w : ι → ℂ) (h : A.charpoly = ∏ j, (X - C (w j))) :
    A.charpoly.roots = Finset.univ.val.map w := by
  rw [h, ← roots_multiset_prod_X_sub_C (Finset.univ.val.map w), Multiset.map_map]
  rfl

noncomputable def count (A : M ι) (K : Set ℂ) :=
  (A.charpoly.roots.filter (· ∈ K)).card

lemma listed_count (A : M ι) (w : ι → ℂ) (h : A.charpoly = ∏ j, (X - C (w j)))
    (K : Set ℂ) :
    count A K = (Finset.univ.filter (fun j => w j ∈ K)).card := by
  rw [count, listed A w h, Multiset.filter_map, Multiset.card_map]
  rfl

/-- A tuple listing all roots with multiplicities is specified by a closed condition. -/
lemma graph (B : ℝ → M ι) (hc : Continuous B) :
    IsClosed {p : ℝ × (ι → ℂ) | (B p.1).charpoly = ∏ j, (X - C (p.2 j))} := by
  have e : {p : ℝ × (ι → ℂ) | (B p.1).charpoly = ∏ j, (X - C (p.2 j))} =
      ⋂ z : ℂ, {p : ℝ × (ι → ℂ) |
        (Matrix.scalar ι z - B p.1).det = ∏ j, (z - p.2 j)} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro h z
      rw [← eval_charpoly, h, eval_prod]
      simp
    · intro h
      apply Polynomial.funext
      intro z
      rw [eval_charpoly, h, eval_prod]
      simp
  rw [e]
  apply isClosed_iInter
  intro z
  apply isClosed_eq
  · exact (continuous_const.sub (hc.comp continuous_fst)).matrix_det
  · fun_prop

/-- Prescribe which coordinates lie in the isolated piece. Projecting these
compact sets of tuples onto the parameter keeps them closed. -/
lemma closed_counts (B : ℝ → M ι) (hc : Continuous B)
    {K L : Set ℂ} (hk : IsCompact K) (hl : IsCompact L) (hd : Disjoint K L)
    (cover : ∀ t ∈ Icc (0:ℝ) 1, ∀ z ∈ (B t).charpoly.roots, z ∈ K ∪ L)
    (P : ℕ → Prop) :
    IsClosed {t : ℝ | t ∈ Icc (0:ℝ) 1 ∧ P (count (B t) K)} := by
  let box := fun (S : Finset ι) => Set.univ.pi (fun j => if j ∈ S then K else L)
  let tuples := fun S => (Icc (0:ℝ) 1 ×ˢ box S) ∩
    {p : ℝ × (ι → ℂ) | (B p.1).charpoly = ∏ j, (X - C (p.2 j))}
  have eq : {t : ℝ | t ∈ Icc (0:ℝ) 1 ∧ P (count (B t) K)} =
      ⋃ S : {S : Finset ι // P S.card}, Prod.fst '' tuples S.val := by
    ext t
    constructor
    · rintro ⟨ht,hp⟩
      obtain ⟨w,hw⟩ := enumerate (B t)
      rw [listed_count _ w hw] at hp
      refine mem_iUnion.mpr ⟨⟨_,hp⟩, (t,w), ⟨⟨ht,?_⟩,hw⟩, rfl⟩
      intro j _
      have hj := cover t ht (w j) (by rw [listed _ w hw]; exact Multiset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split
      · assumption
      · exact hj.resolve_left (by assumption)
    · intro ht
      obtain ⟨S,⟨t',w⟩,⟨⟨ht',hw⟩,eh⟩,rfl⟩ := mem_iUnion.mp ht
      refine ⟨ht', ?_⟩
      change P (count (B t') K)
      rw [listed_count _ w eh]
      have he : (Finset.univ.filter (fun j => w j ∈ K)) = S.val := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h := hw j (Set.mem_univ _)
        change w j ∈ (if j ∈ S.val then K else L) at h
        split at h
        · exact iff_of_true h (by assumption)
        · exact iff_of_false (fun he => Set.disjoint_left.mp hd he h) (by assumption)
      rw [he]
      exact S.property
  rw [eq]
  apply IsCompact.isClosed
  apply isCompact_iUnion
  intro S
  have hbox : IsCompact (box S.val) := isCompact_univ_pi (by
    intro j
    split <;> assumption)
  exact ((isCompact_Icc.prod hbox).inter_right (graph B hc)).image continuous_fst

lemma stable (B : ℝ → M ι) (hc : Continuous B)
    {K L : Set ℂ} (hk : IsCompact K) (hl : IsCompact L) (hd : Disjoint K L)
    (cover : ∀ t ∈ Icc (0:ℝ) 1, ∀ z ∈ (B t).charpoly.roots, z ∈ K ∪ L) :
    count (B 1) K = count (B 0) K := by
  by_contra h
  have c := closed_counts B hc hk hl hd cover
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  obtain ⟨t,_,⟨_,he⟩,_,hne⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc _ _
    (c (· = count (B 0) K)) (c (· ≠ count (B 0) K))
    (fun t ht => by
      by_cases e : count (B t) K = count (B 0) K
      · exact Or.inl ⟨ht,e⟩
      · exact Or.inr ⟨ht,e⟩)
    ⟨0,h0,h0,rfl⟩ ⟨1,h1,h1,h⟩
  exact hne he

noncomputable def disc (A : M ι) (i : ι) :=
  Metric.closedBall (A i i) (∑ j ∈ Finset.univ.erase i, ‖A i j‖)

noncomputable def path (A : M ι) (t : ℝ) : M ι :=
  Matrix.of fun i j => if i = j then A i i else t * A i j

lemma path_cover (A : M ι) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (z : ℂ) (hz : z ∈ (path A t).charpoly.roots) : ∃ i, z ∈ disc A i := by
  have he : Module.End.HasEigenvalue (path A t).mulVecLin z := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_mulVecLin]
    exact isRoot_of_mem_roots hz
  obtain ⟨i,hi⟩ := eigenvalue_mem_ball he
  refine ⟨i,?_⟩
  rw [Metric.mem_closedBall, show path A t i i = A i i by simp [path]] at hi
  apply hi.trans
  apply Finset.sum_le_sum
  intro j hj
  have hji := (Finset.mem_erase.mp hj).1
  simp only [path, of_apply, Ne.symm hji, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

lemma center (A : M ι) (i : ι) : A i i ∈ disc A i := by
  apply Metric.mem_closedBall_self
  exact Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma single (A : M ι) (i : ι) (h : ∀ j, j ≠ i → Disjoint (disc A i) (disc A j)) :
    count A (disc A i) = 1 := by
  let L := ⋃ j : {j : ι // j ≠ i}, disc A j.val
  have hd : Disjoint (disc A i) L := by
    apply Set.disjoint_left.mpr
    intro z hz hL
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hL
    exact Set.disjoint_left.mp (h j j.property) hz hj
  have hk : IsCompact (disc A i) := isCompact_closedBall _ _
  have hl : IsCompact L := isCompact_iUnion fun j => isCompact_closedBall _ _
  have hc : Continuous (path A) := by
    apply continuous_matrix
    intro j k
    by_cases h : j = k <;> simp [path,h] <;> fun_prop
  have he := stable (path A) hc hk hl hd (by
    intro t ht z hz
    obtain ⟨j,hj⟩ := path_cover A t ht z hz
    by_cases e : j = i
    · exact Or.inl (e ▸ hj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j,e⟩,hj⟩))
  have h0 : path A 0 = Matrix.diagonal (fun j => A j j) := by
    ext j k
    simp [path, Matrix.diagonal_apply]
  have h1 : path A 1 = A := by
    ext j k
    by_cases e : j = k <;> simp [path,e]
  rw [h0,h1] at he
  rw [he, listed_count _ _ (Matrix.charpoly_diagonal (fun j => A j j))]
  have eq : Finset.univ.filter (fun j => A j j ∈ disc A i) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hj
      by_contra hn
      exact Set.disjoint_left.mp (h j hn) hj (center A j)
    · rintro rfl
      exact center A _
  rw [eq,Finset.card_singleton]

theorem certificate (A : M ι) :
    (∀ z : ℂ, Module.End.HasEigenvalue A.mulVecLin z → ∃ i, z ∈ disc A i) ∧
    (∀ i, (∀ j, j ≠ i → Disjoint (disc A i) (disc A j)) →
      ∃ z ∈ disc A i, A.charpoly.IsRoot z ∧ A.charpoly.rootMultiplicity z = 1 ∧
        (∀ w ∈ disc A i, A.charpoly.IsRoot w → w = z) ∧
        ((∀ j k, (A j k).im = 0) → z.im = 0)) := by
  refine ⟨fun _ hz => eigenvalue_mem_ball hz, ?_⟩
  intro i hi
  obtain ⟨z,hz⟩ := Multiset.card_eq_one.mp (single A i hi)
  have hmem : z ∈ A.charpoly.roots ∧ z ∈ disc A i := Multiset.mem_filter.mp
    (by rw [hz]; simp)
  have root := isRoot_of_mem_roots hmem.1
  have uniq : ∀ w ∈ disc A i, A.charpoly.IsRoot w → w = z := by
    intro w hw he
    have h' := Multiset.mem_filter.mpr
      ⟨(Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr he, hw⟩
    rwa [hz,Multiset.mem_singleton] at h'
  refine ⟨z,hmem.2,root,?_,uniq,?_⟩
  · have eq := congrArg (Multiset.count z) hz
    simpa [Multiset.count_filter, hmem.2, Polynomial.count_roots] using eq
  · intro hreal
    have r (j k : ι) := Complex.conj_eq_iff_im.mpr (hreal j k)
    apply Complex.conj_eq_iff_im.mp
    apply uniq
    · rw [disc, Metric.mem_closedBall, dist_eq_norm, ← r i i, ← map_sub, Complex.norm_conj]
      exact (mem_closedBall_iff_norm.mp hmem.2)
    · have he := root.map (starRingEnd ℂ)
      have ha : A.map (starRingEnd ℂ) = A := by ext j k; exact r j k
      rw [← Matrix.charpoly_map,ha] at he
      exact he

end Arche.Lessons.Astra.ClaimsDevAnaComplexArgumentDogOnALeash1.Gersh
