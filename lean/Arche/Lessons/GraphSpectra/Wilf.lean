import Mathlib

open Finset Matrix SimpleGraph
noncomputable section
namespace Arche.Lessons.GraphSpectra.Wilf

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def nbr (s : Finset V) (x : V) := s.filter (G.Adj x)

def form (s : Finset V) (f : V → ℝ) :=
  ∑ x ∈ s, f x * ∑ y ∈ nbr G s x, f y

def mass (s : Finset V) (f : V → ℝ) := ∑ x ∈ s, f x * f x

-- Courant–Fischer characterization, with the eigenvector equation.
structure TopRoot (s : Finset V) (r : ℝ) : Prop where
  bound : ∀ f, form G s f ≤ r * mass s f
  vec : ∃ f : V → ℝ, (∃ x ∈ s, f x ≠ 0) ∧
    ∀ x ∈ s, ∑ y ∈ nbr G s x, f y = r * f x

omit [Fintype V] [DecidableEq V] in
lemma average {s : Finset V} {r : ℝ} (h : TopRoot G s r) :
    (∑ x ∈ s, ((nbr G s x).card : ℝ)) ≤ r * s.card := by
  simpa [form, mass] using h.bound (fun _ => 1)

lemma extend_bound {r : ℝ} (h : TopRoot G univ r) (s : Finset V) (f : V → ℝ) :
    form G s f ≤ r * mass s f := by
  let g := fun x => if x ∈ s then f x else 0
  have a : mass univ g = mass s f := by
    simp [mass, g, ite_mul]
  have b : form G univ g = form G s f := by
    unfold form
    rw [← sum_subset (subset_univ s) (by intro x _ hx; simp [g,hx])]
    refine sum_congr rfl fun x hx => ?_
    simp only [g, ite_eq_left hx, nbr, ← sum_filter, filter_filter]
    simp [and_comm, ← filter_filter]
  rw [← a, ← b]
  exact h.bound g

def induced (s : Finset V) : Matrix s s ℝ := (G.adjMatrix ℝ).submatrix Subtype.val Subtype.val

omit [Fintype V] [DecidableEq V] in
lemma herm (s : Finset V) : (induced G s).IsHermitian :=
  (G.isHermitian_adjMatrix ℝ).submatrix _

def LargestOn (s : Finset V) (r : ℝ) :=
  IsGreatest (Set.range (herm G s).eigenvalues) r

omit [Fintype V] [DecidableEq V] in
lemma action (s : Finset V) (f : V → ℝ) (i : s) :
    (induced G s *ᵥ fun j => f j.val) i = ∑ j ∈ nbr G s i, f j := by
  simp only [induced,mulVec,dotProduct,submatrix_apply,adjMatrix_apply,
    ite_mul,one_mul,zero_mul,nbr,sum_filter]
  exact sum_attach s (fun j => if G.Adj i.val j then f j else 0)

open scoped RealInnerProductSpace
omit [Fintype V] in
lemma variational {s : Finset V} {r : ℝ} (hr : LargestOn G s r) : TopRoot G s r := by
  let h := herm G s
  let b := h.eigenvectorBasis
  let T := (induced G s).toEuclideanLin
  have sym : T.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr h
  have eig (i : s) : T (b i) = h.eigenvalues i • b i := by
    apply WithLp.ofLp_injective 2
    simpa [b] using! h.mulVec_eigenvectorBasis i
  constructor
  · intro f
    let x : EuclideanSpace ℝ s := WithLp.toLp 2 (fun j : s => f j.val)
    have aux : ⟪T x,x⟫ ≤ r * ⟪x,x⟫ := by
      rw [← b.sum_inner_mul_inner x x,← b.sum_inner_mul_inner (T x) x,mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [sym x (b i),eig,real_inner_smul_right,real_inner_comm (b i) x,mul_assoc]
      exact mul_le_mul_of_nonneg_right (hr.2 ⟨i,rfl⟩) (mul_self_nonneg _)
    rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial,star_trivial] at aux
    change (∑ i : s, f i * (induced G s *ᵥ fun j => f j.val) i) ≤
      r * ∑ i : s, f i * f i at aux
    simp_rw [action G s f] at aux
    unfold form mass
    rw [← sum_attach s,← sum_attach s (fun i => f i * f i)]
    exact aux
  · obtain ⟨i,hi⟩ := hr.1
    let f := fun j => if h' : j ∈ s then b i ⟨j,h'⟩ else 0
    have eq : (fun j : s => f j.val) = (b i).ofLp := by ext j; simp [f]
    refine ⟨f,?_,?_⟩
    · by_contra! hz
      apply b.orthonormal.ne_zero i
      apply WithLp.ofLp_injective 2
      rw [← eq]
      exact funext fun j => hz j j.property
    · intro j hj
      have e := h.mulVec_eigenvectorBasis i
      change induced G s *ᵥ (b i).ofLp = (herm G s).eigenvalues i • (b i).ofLp at e
      rw [← eq,hi] at e
      exact (action G s f ⟨j,hj⟩).symm.trans (congrFun e ⟨j,hj⟩)
/-- comb.spectra.wilf.proof. Recursion removes the last vertex and colours it on return. -/
theorem wilf {r : ℝ} (root : LargestOn G univ r) :
    ∃ q : ℕ, (q : ℝ) ≤ 1 + r ∧ ∃ c : V → Fin q, ∀ x y, G.Adj x y → c x ≠ c y := by
  have h := variational G root
  let m := ⌊r⌋₊
  obtain ⟨_, ⟨z,_,_⟩,_⟩ := h.vec
  let : Nonempty V := ⟨z⟩
  have hr : 0 ≤ r := nonneg_of_mul_nonneg_left
    (le_trans (sum_nonneg fun _ _ => by positivity) (average G h)) (by simp; positivity)
  refine ⟨m+1, by push_cast; linarith [show (m : ℝ) ≤ r from Nat.floor_le hr], ?_⟩
  suffices ∀ s : Finset V, ∃ c : V → Fin (m+1),
      ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → c x ≠ c y by simpa using this univ
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · have avg : (∑ x ∈ s, ((nbr G s x).card : ℝ)) ≤ r * s.card := by
        simpa [form,mass] using extend_bound G h s (fun _ => 1)
      obtain ⟨x,hx,small⟩ : ∃ x ∈ s, ((nbr G s x).card : ℝ) ≤ r := by
        by_contra! big
        have lt := sum_lt_sum_of_nonempty hs big
        simp [mul_comm] at lt
        linarith
      obtain ⟨c,hc⟩ := ih (s.erase x) (erase_ssubset hx)
      have few : ((nbr G s x).image c).card < (univ : Finset (Fin (m+1))).card := by
        simp only [card_univ, Fintype.card_fin]
        exact Nat.lt_succ_of_le (card_image_le.trans (Nat.le_floor small))
      obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card few
      have free : ∀ y ∈ s, G.Adj x y → a ≠ c y := by
        intro y hy adj eq
        exact ha (eq.symm ▸ mem_image_of_mem c (show y ∈ nbr G s x from mem_filter.mpr ⟨hy,adj⟩))
      refine ⟨fun i => if i = x then a else c i, ?_⟩
      intro i hi j hj adj
      by_cases ei : i = x
      · subst i
        simpa [adj.ne.symm] using free j hj adj
      by_cases ej : j = x
      · subst j
        simpa [ei] using (free i hi adj.symm).symm
      simpa [ei,ej] using hc i (mem_erase.mpr ⟨ei,hi⟩) j (mem_erase.mpr ⟨ej,hj⟩) adj
    · exact ⟨fun _ => 0, fun x hx => (hs ⟨x,hx⟩).elim⟩


end Arche.Lessons.GraphSpectra.Wilf
