import Mathlib
open MeasureTheory Finset
namespace Arche.Lessons.GraphSpectra.Cheeger
variable {V E : Type} [Fintype V] [Fintype E]

/-- comb.spectra.cheeger.proof, step 1 after computing the two quadratic forms. -/
theorem lower (s n d μ B : ℝ) (hs : 0 < s) (hn : 2*s ≤ n) (hd : 0 < d)
    (hb : 0 ≤ B) (h : μ ≤ B / (s*(1-s/n))) :
    μ/d/2 ≤ B/(d*s) := by
  have np : 0 < n := by linarith
  have half : s/2 ≤ s*(1-s/n) := by
    have := (div_le_iff₀ np).mpr (show s ≤ 1/2*n by linarith)
    nlinarith
  have le := h.trans (div_le_div_of_nonneg_left hb (by positivity) half)
  field_simp at le ⊢
  linarith

omit [Fintype V] in
/-- comb.spectra.cheeger.proof, step 2 on each vertex, including zero values. -/
theorem truncate (N : Finset V) (f : V → ℝ) (x : V) (d μ : ℝ)
    (eq : d*f x - ∑ y ∈ N, f y = μ*f x) :
    max (f x) 0 * (d*max (f x) 0 - ∑ y ∈ N, max (f y) 0) ≤ μ*(max (f x) 0)^2 := by
  by_cases h : f x ≤ 0
  · simp [max_eq_right h]
  rw [max_eq_left (le_of_not_ge h)]
  have le : ∑ y ∈ N, f y ≤ ∑ y ∈ N, max (f y) 0 := sum_le_sum fun _ _ => le_max_left _ _
  calc
    _ ≤ f x * (d*f x - ∑ y ∈ N, f y) := by gcongr; exact le_of_not_ge h
    _ = _ := by rw [eq]; ring

noncomputable def strip (a b : ℝ) := (Set.Ico a b).indicator (fun _ => (1:ℝ))

lemma finiteStrip (a b : ℝ) : Integrable (strip a b) := by
  rw [strip, integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)

lemma lengthStrip (a b : ℝ) (h : a ≤ b) : ∫ t, strip a b t = b-a := by
  rw [strip, integral_indicator measurableSet_Ico, setIntegral_const]
  simp [Real.volume_real_Ico_of_le h]

/-- comb.spectra.cheeger.proof, step 3. Integrate the cut inequality expressed
using the half-open intervals on which each edge and vertex contributes. -/
theorem coarea (a b : E → ℝ) (g : V → ℝ) (h d : ℝ)
    (cuts : ∀ t : ℝ, h*d*(∑ i, strip 0 (g i ^ 2) t) ≤
      ∑ e, strip (min (a e ^ 2) (b e ^ 2)) (max (a e ^ 2) (b e ^ 2)) t) :
    h*d*(∑ i, g i ^ 2) ≤ ∑ e, |a e ^ 2 - b e ^ 2| := by
  have z := integral_mono
    ((integrable_finsetSum _ (fun i _ => finiteStrip 0 (g i ^ 2))).const_mul (h*d))
    (integrable_finsetSum _ (fun e _ =>
      finiteStrip (min (a e ^ 2) (b e ^ 2)) (max (a e ^ 2) (b e ^ 2)))) cuts
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => finiteStrip 0 (g i ^ 2)),
    integral_finsetSum _ (fun e _ =>
      finiteStrip (min (a e ^ 2) (b e ^ 2)) (max (a e ^ 2) (b e ^ 2)))] at z
  simpa only [lengthStrip _ _ (sq_nonneg _), sub_zero,
    lengthStrip _ _ min_le_max, max_sub_min_eq_abs, abs_sub_comm (b _ ^ 2) (a _ ^ 2)] using z

/-- comb.spectra.cheeger.proof, step 4 with endpoint values a and b,
squared norm M and the regular incidence count. -/
theorem upper (a b : E → ℝ) (h d ν M : ℝ) (hd : 0 < d) (hm : 0 < M)
    (hh : 0 ≤ h) (cut : h*d*M ≤ ∑ i, |a i ^ 2 - b i ^ 2|)
    (energy : ∑ i, (a i - b i)^2 ≤ d*ν*M)
    (inc : ∑ i, (a i ^ 2 + b i ^ 2) = d*M) : h ≤ Real.sqrt (2*ν) := by
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun i => |a i-b i|) (fun i => |a i+b i|)
  simp only [← abs_mul, show ∀ x y : ℝ, (x-y)*(x+y) = x^2-y^2 by intros; ring, sq_abs] at cs
  have plus : ∑ i, (a i+b i)^2 ≤ 2*(d*M) := by
    rw [← inc, mul_sum]
    exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (a i-b i)]
  have key : h^2 * (d*M)^2 ≤ 2*ν*(d*M)^2 := by
    calc
      _ = (h*d*M)^2 := by ring
      _ ≤ _ := (pow_le_pow_left₀ (by positivity) cut 2).trans cs
      _ ≤ (d*ν*M)*(2*(d*M)) := mul_le_mul energy plus (by positivity)
        ((show 0 ≤ ∑ i, (a i-b i)^2 by positivity).trans energy)
      _ = _ := by ring
  exact Real.le_sqrt_of_sq_le (le_of_mul_le_mul_right key (by positivity))

open SimpleGraph Matrix
open scoped Classical
noncomputable section
variable [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev rootVal := (G.isHermitian_lapMatrix ℝ).eigenvalues
def vec (i : V) : V → ℝ := ⇑((G.isHermitian_lapMatrix ℝ).eigenvectorBasis i)

lemma parseval (x y : V → ℝ) :
    ∑ i, (x ⬝ᵥ vec G i) * (y ⬝ᵥ vec G i) = x ⬝ᵥ y := by
  have e := (G.isHermitian_lapMatrix ℝ).eigenvectorBasis.sum_inner_mul_inner
    (WithLp.toLp 2 y) (WithLp.toLp 2 x)
  simpa [EuclideanSpace.inner_eq_star_dotProduct,vec,dotProduct_comm y,mul_comm] using e

lemma ortho (i j : V) : vec G i ⬝ᵥ vec G j = if i = j then 1 else 0 := by
  have e := (orthonormal_iff_ite.mp (G.isHermitian_lapMatrix ℝ).eigenvectorBasis.orthonormal) j i
  simpa [EuclideanSpace.inner_eq_star_dotProduct,vec,eq_comm] using e

lemma eig (i : V) : G.lapMatrix ℝ *ᵥ vec G i = rootVal G i • vec G i :=
  (G.isHermitian_lapMatrix ℝ).mulVec_eigenvectorBasis i

lemma sumZero (i : V) (ne : rootVal G i ≠ 0) : ∑ x, vec G i x = 0 := by
  have z : G.lapMatrix ℝ *ᵥ (1 : V → ℝ) = 0 := by
    ext x; simp [lapMatrix_mulVec_apply']
  have e : vec G i ⬝ᵥ (G.lapMatrix ℝ *ᵥ (1 : V → ℝ)) = (1 : V → ℝ) ⬝ᵥ (G.lapMatrix ℝ *ᵥ vec G i) := (G.isSymm_lapMatrix ℝ).dotProduct_mulVec_comm
  rw [z,eig] at e
  rw [dotProduct_zero,dotProduct_smul,smul_eq_mul] at e
  simpa [dotProduct] using (mul_eq_zero.mp e.symm).resolve_left ne

-- Courant–Fischer on the orthogonal complement of the constants.
lemma second {i j : V} (hi : rootVal G i = 0) (ne : j ≠ i)
    (lo : ∀ k, k ≠ i → rootVal G j ≤ rootVal G k) :
    (∀ x : V → ℝ, ∑ v, x v = 0 →
      rootVal G j * (x ⬝ᵥ x) ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) ∧
    ∃ f : V → ℝ, f ≠ 0 ∧ ∑ v, f v = 0 ∧ G.lapMatrix ℝ *ᵥ f = rootVal G j • f := by
  have nz (k) : vec G k ≠ 0 := by
    intro e; have a := ortho G k k; simp [e] at a
  constructor
  · intro x hx
    by_cases h : rootVal G j ≤ 0
    · have p := G.posSemidef_lapMatrix ℝ
      have m : 0 ≤ x ⬝ᵥ x := sum_nonneg fun _ _ => mul_self_nonneg _
      exact (mul_nonpos_of_nonpos_of_nonneg h m).trans (by simpa using p.dotProduct_mulVec_nonneg x)
    have z (k) (hk : k ≠ i) : (1 : V → ℝ) ⬝ᵥ vec G k = 0 := by
      simpa [dotProduct] using sumZero G k (ne_of_gt ((lt_of_not_ge h).trans_le (lo k hk)))
    have a : (1 : V → ℝ) ⬝ᵥ vec G i ≠ 0 := by
      intro b
      have e := parseval G 1 1
      rw [sum_eq_zero (fun k _ => by by_cases u : k = i <;> simp [*])] at e
      have : Nonempty V := ⟨i⟩
      simp [dotProduct] at e
      exact (show 0 < (Fintype.card V:ℝ) by positivity).ne e
    have xi := parseval G x 1
    rw [sum_eq_single i (fun k _ u => by rw [z k u,mul_zero]) (by simp)] at xi
    have b : x ⬝ᵥ vec G i = 0 := (mul_eq_zero.mp (xi.trans (by simpa [dotProduct] using hx))).resolve_right a
    rw [← parseval G x x,← parseval G x (G.lapMatrix ℝ *ᵥ x),mul_sum]
    apply sum_le_sum
    intro k _
    rw [dotProduct_comm (G.lapMatrix ℝ *ᵥ x), (G.isSymm_lapMatrix ℝ).dotProduct_mulVec_comm,
      eig,dotProduct_smul,smul_eq_mul]
    by_cases u : k = i
    · subst k; simp [b]
    nlinarith [mul_le_mul_of_nonneg_right (lo k u) (sq_nonneg (x ⬝ᵥ vec G k))]
  · by_cases s : ∑ v, vec G j v = 0
    · exact ⟨_,nz j,s,eig G j⟩
    have hj : rootVal G j = 0 := by by_contra b; exact s (sumZero G j b)
    let c := (∑ v, vec G i v) / ∑ v, vec G j v
    refine ⟨vec G i - c • vec G j,?_,?_,?_⟩
    · intro e
      have a := congrArg (fun x => vec G i ⬝ᵥ x) e
      simp [dotProduct_sub,dotProduct_smul,ortho,Ne.symm ne] at a
    · simp [sum_sub_distrib,← mul_sum,c,div_mul_cancel₀ _ s]
    · rw [mulVec_sub,mulVec_smul,eig,eig,hi,hj]; simp

-- Both orientations of each edge are counted, so divide by two.
def boundary (s : Finset V) : ℝ :=
  (∑ x, ∑ y, if G.Adj x y ∧ ¬ (x ∈ s ↔ y ∈ s) then (1:ℝ) else 0) / 2

def ratios (d : ℝ) : Set ℝ :=
  {r | ∃ s : Finset V, 0 < s.card ∧ 2*s.card ≤ Fintype.card V ∧
    r = boundary G s / (d*s.card)}

lemma test (s : Finset V) (hs : 0 < s.card) (hn : 2*s.card ≤ Fintype.card V)
    (μ d : ℝ) (hd : 0 < d)
    (bound : ∀ x : V → ℝ, ∑ v, x v = 0 → μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) :
    μ/d/2 ≤ boundary G s / (d*s.card) := by
  let c := (s.card:ℝ)/Fintype.card V
  let f := fun x => (if x ∈ s then (1:ℝ) else 0) - c
  have np : 0 < (Fintype.card V:ℝ) := by exact_mod_cast (show 0 < Fintype.card V by omega)
  have hc : Fintype.card V * c = (s.card:ℝ) := by unfold c; field_simp
  have z : ∑ x, f x = 0 := by simp [f,sum_sub_distrib,hc]
  have mass : f ⬝ᵥ f = s.card*(1-c) := by
    have e (x) : f x * f x = (if x ∈ s then 1-2*c else 0) + c^2 := by
      unfold f; split <;> ring
    simp only [dotProduct,e,sum_add_distrib]
    simp
    nlinarith [congrArg (fun t => t*c) hc]
  have energy : f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f) = boundary G s := by
    rw [← Matrix.toLinearMap₂'_apply',lapMatrix_toLinearMap₂',boundary]
    congr 1
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases a : x ∈ s <;> by_cases b : y ∈ s <;> simp [f,a,b]; ring_nf
  have half : 2*(s.card:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  apply lower _ _ _ _ _ (by exact_mod_cast hs) half hd (by unfold boundary; positivity)
  have h := bound f z
  rw [mass,energy] at h
  have cp : c ≤ 1/2 := by unfold c; rw [div_le_iff₀ np]; linarith
  exact (le_div_iff₀ (mul_pos (by exact_mod_cast hs) (show 0 < 1-c by linarith))).mpr h

def posSet (f : V → ℝ) := univ.filter fun x => 0 < f x

lemma positivePart (μ : ℝ) (f : V → ℝ) (ne : f ≠ 0) (z : ∑ v, f v = 0)
    (eigf : G.lapMatrix ℝ *ᵥ f = μ • f) :
    ∃ g : V → ℝ, (∀ x, 0 ≤ g x) ∧ 0 < ∑ x, g x ^ 2 ∧
      2*(posSet g).card ≤ Fintype.card V ∧
      g ⬝ᵥ (G.lapMatrix ℝ *ᵥ g) ≤ μ * ∑ x, g x ^ 2 := by
  obtain ⟨u,nu,zu,eu,small⟩ : ∃ u : V → ℝ, u ≠ 0 ∧ ∑ v, u v = 0 ∧
      G.lapMatrix ℝ *ᵥ u = μ • u ∧ 2*(posSet u).card ≤ Fintype.card V := by
    by_cases h : 2*(posSet f).card ≤ Fintype.card V
    · exact ⟨_,ne,z,eigf,h⟩
    have dis : Disjoint (posSet f) (posSet (-f)) := by
      simp [Finset.disjoint_left,posSet]; intros; linarith
    have a := card_le_univ (posSet f ∪ posSet (-f))
    rw [card_union_of_disjoint dis] at a
    exact ⟨-f,by simpa using ne,by simp [z],by simp [mulVec_neg,eigf],by omega⟩
  let g := fun x => max (u x) 0
  have ex : ∃ x, 0 < u x := by
    by_contra! h
    exact nu (funext fun x => (sum_eq_zero_iff_of_nonpos (fun i _ => h i)).mp zu x (mem_univ _))
  obtain ⟨x,hx⟩ := ex
  refine ⟨g,fun _ => le_max_right _ _,sum_pos' (fun _ _ => sq_nonneg _)
    ⟨x,mem_univ _,by simp [g,max_eq_left hx.le]; positivity⟩,by simpa [posSet,g] using small,?_⟩
  rw [dotProduct,mul_sum]
  apply sum_le_sum
  intro v _
  have e := congrFun eu v
  rw [lapMatrix_mulVec_apply,Pi.smul_apply,smul_eq_mul] at e
  rw [lapMatrix_mulVec_apply]
  exact truncate _ _ _ _ _ e

def endpoint (g : V → ℝ) (e : V × V) := if G.Adj e.1 e.2 then g e.1 else 0

lemma levels (g : V → ℝ) (ng : ∀ x, 0 ≤ g x)
    (small : 2*(posSet g).card ≤ Fintype.card V)
    (d h : ℝ) (hd : 0 < d) (least : IsLeast (ratios G d) h) (t : ℝ) :
    h*(2*d)*(∑ i, strip 0 (g i ^ 2) t) ≤
      ∑ e : V × V, strip (min (endpoint G g e ^ 2) (endpoint G g e.swap ^ 2))
        (max (endpoint G g e ^ 2) (endpoint G g e.swap ^ 2)) t := by
  let s := univ.filter fun x => 0 ≤ t ∧ t < g x ^ 2
  have sub : s ⊆ posSet g := by
    intro x hx
    obtain ⟨_,a,b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (ng x) (by intro e; rw [← e] at b; nlinarith)⟩
  have v : ∑ i, strip 0 (g i ^ 2) t = (s.card:ℝ) := by
    simp [strip,Set.indicator,s]
  have edge (x y : V) :
      strip (min (endpoint G g (x,y) ^ 2) (endpoint G g (y,x) ^ 2))
        (max (endpoint G g (x,y) ^ 2) (endpoint G g (y,x) ^ 2)) t =
      if G.Adj x y ∧ ¬ (x ∈ s ↔ y ∈ s) then (1:ℝ) else 0 := by
    by_cases a : G.Adj x y
    · simp [endpoint,a,a.symm,strip,Set.indicator,s,min_le_iff,lt_max_iff]
      split_ifs <;> grind [sq_nonneg]
    · simp [endpoint,a,mt Adj.symm a,strip]
  rw [v,Fintype.sum_prod_type]
  simp only [Prod.swap_prod_mk,edge]
  have b : h * (d*s.card) ≤ boundary G s := by
    by_cases p : 0 < s.card
    · exact (le_div_iff₀ (by positivity)).mp (least.2
        ⟨s,p,le_trans (Nat.mul_le_mul_left 2 (card_le_card sub)) small,rfl⟩)
    · rw [show s.card = 0 by omega]; simp only [Nat.cast_zero,mul_zero]
      unfold boundary; positivity
  unfold boundary at b
  linarith

omit [DecidableEq V] in
lemma incidence (g : V → ℝ) (d : ℕ) (reg : G.IsRegularOfDegree d) :
    ∑ e : V × V, (endpoint G g e ^ 2 + endpoint G g e.swap ^ 2) =
      2*(d:ℝ)*∑ x, g x ^ 2 := by
  have swap : (∑ e : V × V, endpoint G g e.swap ^ 2) = ∑ e, endpoint G g e ^ 2 :=
    Equiv.sum_comp (Equiv.prodComm V V) (fun e => endpoint G g e ^ 2)
  rw [sum_add_distrib,swap]
  rw [← two_mul,mul_assoc,Fintype.sum_prod_type]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  simp [endpoint,ite_pow,← sum_filter,show univ.filter (G.Adj x) = G.neighborFinset x by ext; simp,
    reg.degree_eq]

/-- comb.spectra.cheeger.proof. Index i removes one zero and j indexes the
least remaining Laplacian eigenvalue, with multiplicity. -/
theorem cheeger {i j : V} (hi : rootVal G i = 0) (ne : j ≠ i)
    (lo : ∀ k, k ≠ i → rootVal G j ≤ rootVal G k)
    {d : ℕ} (reg : G.IsRegularOfDegree d) (hd : 0 < d)
    {h : ℝ} (least : IsLeast (ratios G d) h) :
    rootVal G j / d / 2 ≤ h ∧ h ≤ Real.sqrt (2*(rootVal G j / d)) := by
  obtain ⟨bound,f,nf,z,ef⟩ := second G hi ne lo
  obtain ⟨s,p,q,rfl⟩ := least.1
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  refine ⟨test G s p q _ _ dp bound,?_⟩
  obtain ⟨g,ng,m,small,en⟩ := positivePart G _ f nf z ef
  have cut := coarea (endpoint G g) (fun e => endpoint G g e.swap) g _ _
    (levels G g ng small _ _ dp least)
  refine upper _ _ _ _ _ _ (by positivity) m (by unfold boundary; positivity) cut ?_ (incidence G g d reg)
  rw [← Matrix.toLinearMap₂'_apply',lapMatrix_toLinearMap₂'] at en
  rw [Fintype.sum_prod_type,show 2*(d:ℝ)*(rootVal G j / d) = 2*rootVal G j by field_simp]
  have e (x y : V) : (endpoint G g (x,y) - endpoint G g (y,x))^2 =
      if G.Adj x y then (g x-g y)^2 else 0 := by
    simp [endpoint,G.adj_comm y x]; split <;> simp
  simp only [Prod.swap_prod_mk,e]
  linarith

end
end Arche.Lessons.GraphSpectra.Cheeger
