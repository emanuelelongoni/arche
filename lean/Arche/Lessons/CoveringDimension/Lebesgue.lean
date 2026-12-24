import Arche.Lessons.CoveringDimension.Closed
import Arche.Lessons.CoveringDimension.Shrinking
import Arche.Lessons.CoveringDimension.CommonPoint
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.UnitInterval

/-!
# The dimension of a cube

The proof of `top.dimension.lebesgue.proof`: neighbourhoods of the open faces of a grid for the
upper bound, and labels on a simplex for the lower bound. Distances are those of the maximum of
the coordinates.
-/

namespace Arche.Lessons.CoveringDimension.Lebesgue
open Set Metric Basic
open Arche.Lessons.Simplicial.Brouwer (Δ)

/-- The cube `[0,1]^n`. -/
abbrev Cube (n : ℕ) := Fin n → unitInterval

/-- The distance of a real number from the nearest integer. -/
noncomputable def d (t : ℝ) : ℝ := |t - round t|

lemma continuous_d : Continuous d := by
  have : d = fun t : ℝ => ‖(t : UnitAddCircle)‖ := funext fun t => (UnitAddCircle.norm_eq).symm
  rw [this]
  exact continuous_norm.comp (AddCircle.continuous_mk' 1)

lemma d_int (k : ℤ) : d k = 0 := by simp [d]

lemma d_pos {t : ℝ} (h : ¬ ∃ k : ℤ, t = k) : 0 < d t :=
  abs_pos.mpr fun e => h ⟨round t, by linarith⟩

/-- The set `U_σ` for `σ = (E, m)`. -/
def U {n : ℕ} (σ : Finset (Fin n) × (Fin n → ℤ)) : Set (Fin n → ℝ) :=
  {x | (∀ i ∈ σ.1, |x i - σ.2 i| < 1 / 2) ∧ (∀ i ∉ σ.1, (σ.2 i : ℝ) < x i ∧ x i < σ.2 i + 1) ∧
    ∀ i ∈ σ.1, ∀ j ∉ σ.1, d (x i) < d (x j)}

variable {n : ℕ}

lemma isOpen_U (σ : Finset (Fin n) × (Fin n → ℤ)) : IsOpen (U σ) := by
  have := continuous_d
  simp only [U, ofPred_and, ofPred_forall]
  refine .inter ?_ (.inter ?_ ?_)
  · exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (by fun_prop) continuous_const
  · exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
      (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const)
  · exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (by fun_prop) (by fun_prop)

lemma U_small {σ : Finset (Fin n) × (Fin n → ℤ)} {x y : Fin n → ℝ} (hx : x ∈ U σ) (hy : y ∈ U σ)
    (i : Fin n) : |x i - y i| ≤ 1 := by
  by_cases h : i ∈ σ.1
  · have h1 := abs_lt.mp (hx.1 i h)
    have h2 := abs_lt.mp (hy.1 i h)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have h1 := hx.2.1 i h
    have h2 := hy.2.1 i h
    exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma U_cover (x : Fin n → ℝ) : ∃ σ, x ∈ U σ := by
  classical
  refine ⟨(Finset.univ.filter fun i => ∃ k : ℤ, x i = k, fun i => ⌊x i⌋), fun i hi => ?_,
    fun i hi => ?_, fun i hi j hj => ?_⟩
  · obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hi).2
    simp [hk]
  · have hi : ¬ ∃ k : ℤ, x i = k := by simpa using hi
    exact ⟨lt_of_le_of_ne (Int.floor_le _) fun h => hi ⟨_, h.symm⟩, Int.lt_floor_add_one _⟩
  · obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hi).2
    rw [hk, d_int]
    exact d_pos (by simpa using hj)

/-- For each number `e` a point is in at most one `U (E, m)` where `E` has `e` elements. -/
lemma U_unique {σ τ : Finset (Fin n) × (Fin n → ℤ)} {x : Fin n → ℝ} (hx : x ∈ U σ) (hy : x ∈ U τ)
    (hc : σ.1.card = τ.1.card) : σ = τ := by
  have hE : σ.1 = τ.1 := by
    by_contra hne
    obtain ⟨i, hi, hi'⟩ := Finset.not_subset.mp fun h => hne (Finset.eq_of_subset_of_card_le h hc.ge)
    obtain ⟨j, hj, hj'⟩ := Finset.not_subset.mp fun h =>
      hne (Finset.eq_of_subset_of_card_le h hc.le).symm
    exact lt_asymm (hx.2.2 i hi j hj') (hy.2.2 j hj i hi')
  refine Prod.ext hE (funext fun i => ?_)
  by_cases h : i ∈ σ.1
  · have h1 := abs_lt.mp (hx.1 i h)
    have h2 := abs_lt.mp (hy.1 i (hE ▸ h))
    have h3 : σ.2 i < τ.2 i + 1 := by exact_mod_cast (show (σ.2 i : ℝ) < τ.2 i + 1 by linarith)
    have h4 : τ.2 i < σ.2 i + 1 := by exact_mod_cast (show (τ.2 i : ℝ) < σ.2 i + 1 by linarith)
    omega
  · have h1 := hx.2.1 i h
    have h2 := hy.2.1 i (hE ▸ h)
    rw [← (Int.floor_eq_iff.mpr ⟨h1.1.le, h1.2⟩), Int.floor_eq_iff.mpr ⟨h2.1.le, h2.2⟩]

lemma U_order : OrdLE (n + 1) (U (n := n)) := fun x => by
  have inj : InjOn (fun σ : Finset (Fin n) × (Fin n → ℤ) => σ.1.card) {σ | x ∈ U σ} :=
    fun σ hσ τ hτ h => U_unique hσ hτ h
  rw [← inj.encard_image]
  refine (encard_le_encard (t := (Finset.range (n + 1) : Set ℕ)) ?_).trans ?_
  · rintro _ ⟨σ, _, rfl⟩
    have := σ.1.card_le_univ
    simp only [Fintype.card_fin] at this
    simpa [Nat.lt_succ_iff] using this
  · rw [encard_coe_eq_coe_finsetCard, Finset.card_range]

/-- Step 1. -/
theorem grid (n : ℕ) : ∃ W : Finset (Fin n) × (Fin n → ℤ) → Set (Fin n → ℝ),
    (∀ σ, IsOpen (W σ)) ∧ (∀ x, ∃ σ, x ∈ W σ) ∧ OrdLE (n + 1) W ∧
    ∀ σ, ∀ x ∈ W σ, ∀ y ∈ W σ, ∀ i, |x i - y i| ≤ 1 :=
  ⟨U, isOpen_U, U_cover, U_order, fun _ _ hx _ hy i => U_small hx hy i⟩

/-- Step 2: the upper bound. -/
theorem upper (n : ℕ) : CovLE (Cube n) (n + 1) := by
  refine Closed.of_small fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have N0 : (0 : ℝ) < N := (by positivity : 0 < 1 / ε).trans hN
  have hNε : 1 / (N : ℝ) < ε := (one_div_lt hε N0).mp hN
  let s : Cube n → (Fin n → ℝ) := fun x i => N * (x i : ℝ)
  have sc : Continuous s := by
    unfold s
    fun_prop
  have fin : {σ | (s ⁻¹' U σ).Nonempty}.Finite := by
    refine ((toFinite (univ : Set (Finset (Fin n)))).prod
      (finite_Icc (fun _ : Fin n => (-1 : ℤ)) fun _ => N)).subset ?_
    rintro ⟨E, m⟩ ⟨x, hx⟩
    have b (i : Fin n) : (0 : ℝ) ≤ s x i ∧ s x i ≤ N :=
      ⟨mul_nonneg N0.le (x i).2.1, mul_le_of_le_one_right N0.le (x i).2.2⟩
    have key (i : Fin n) : -1 ≤ m i ∧ m i ≤ N := by
      have hb := b i
      by_cases h : i ∈ E
      · have h1 := abs_lt.mp (hx.1 i h)
        have h2 : (-1 : ℝ) < m i := by simp only at h1; linarith
        have h3 : (m i : ℝ) < N + 1 := by simp only at h1; linarith
        have h2 : -1 < m i := by exact_mod_cast h2
        have h3 : m i < N + 1 := by exact_mod_cast h3
        omega
      · have h1 := hx.2.1 i h
        have h2 : (-1 : ℝ) < m i := by simp only at h1; linarith
        have h3 : (m i : ℝ) < N + 1 := by simp only at h1; linarith
        have h2 : -1 < m i := by exact_mod_cast h2
        have h3 : m i < N + 1 := by exact_mod_cast h3
        omega
    exact ⟨mem_univ _, fun i => (key i).1, fun i => (key i).2⟩
  have := fin.to_subtype
  obtain ⟨l, ⟨e⟩⟩ := Finite.exists_equiv_fin {σ | (s ⁻¹' U σ).Nonempty}
  refine ⟨l, fun j => s ⁻¹' U (e.symm j).1, fun j => (isOpen_U _).preimage sc, fun x => ?_,
    Closed.ordLE_comp (U_order.preimage s) (Subtype.val_injective.comp e.symm.injective),
    fun j => ?_⟩
  · obtain ⟨σ, hσ⟩ := U_cover (s x)
    exact ⟨e ⟨σ, x, hσ⟩, by simpa using hσ⟩
  · refine (diam_le_of_forall_dist_le (by positivity) fun x hx y hy => ?_).trans_lt hNε
    refine (dist_pi_le_iff (by positivity)).mpr fun i => ?_
    have := U_small hx hy i
    simp only [s] at this
    rw [← mul_sub, abs_mul, abs_of_pos N0] at this
    rw [Subtype.dist_eq, Real.dist_eq, le_div_iff₀ N0, mul_comm]
    exact this

/-- Step 3: a small subset of the simplex misses one of the faces `x i = 0`. -/
lemma misses_face (W : Set (Δ (Fin (n + 1)))) (h : diam W < 1 / (n + 1)) :
    ∃ i, ∀ x ∈ W, 0 < x.val i := by
  rcases W.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · exact ⟨0, fun x hx => hx.elim⟩
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, 1 / ((n : ℝ) + 1) ≤ y.val i := by
    refine Finset.exists_le_of_sum_le Finset.univ_nonempty ?_
    rw [y.2.2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    rfl
  refine ⟨i, fun x hx => ?_⟩
  have h1 : dist x y < 1 / (n + 1) := (dist_le_diam_of_mem isBounded_of_compactSpace hx hy).trans_lt h
  have h2 : |x.val i - y.val i| ≤ dist x y := dist_le_pi_dist x.val y.val i
  have h3 := (abs_le.mp h2).1
  linarith

/-- The simplex is homeomorphic to a closed subset of the cube. -/
lemma simplex_dim {m : ℕ} (h : CovLE (Cube n) m) : CovLE (Δ (Fin (n + 1))) m := by
  let g : Δ (Fin (n + 1)) → Cube n := fun x i => ⟨x.val i.succ, x.2.1 _, x.2.2 ▸
    Finset.single_le_sum (f := x.val) (fun j _ => x.2.1 j) (Finset.mem_univ _)⟩
  have gc : Continuous g := continuous_pi fun i =>
    ((continuous_apply i.succ).comp continuous_subtypeVal).subtype_mk _
  have inj : Function.Injective g := fun x y hxy => by
    have h1 (i : Fin n) : x.val i.succ = y.val i.succ := congrArg Subtype.val (congrFun hxy i)
    refine Subtype.ext (funext fun i => ?_)
    refine Fin.cases ?_ h1 i
    have hx := x.2.2
    have hy := y.2.2
    rw [Fin.sum_univ_succ] at hx hy
    rw [Finset.sum_congr rfl fun i _ => h1 i] at hx
    linarith
  have emb := gc.isClosedEmbedding inj
  exact (Closed.closed_subset emb.isClosed_range h).homeomorph emb.isEmbedding.toHomeomorph.symm

/-- Step 4: the lower bound. -/
theorem lower (n : ℕ) : ¬ CovLE (Cube n) n := by
  intro h
  obtain ⟨l, W, hW, hWc, ho, hd⟩ := Closed.exists_small (simplex_dim h)
    (show (0 : ℝ) < 1 / (n + 1) by positivity)
  choose r hr using fun j => misses_face (W j) (hd j)
  let V : Fin (n + 1) → Set (Δ (Fin (n + 1))) := fun i => ⋃ (j) (_ : r j = i), W j
  have memV {i x} : x ∈ V i ↔ ∃ j, r j = i ∧ x ∈ W j := by simp [V]
  have hV : OrdLE n V := ho.of_choice r fun i x hx => memV.mp hx
  obtain ⟨V', hV', hcl⟩ := Shrinking.smaller (U := V)
    (fun i => isOpen_iUnion fun j => isOpen_iUnion fun _ => hW j) fun x => by
      obtain ⟨j, hj⟩ := hWc x
      exact ⟨r j, memV.mpr ⟨j, rfl, hj⟩⟩
  obtain ⟨z, hz⟩ := CommonPoint.common_point (fun i => closure (V' i)) (fun _ => isClosed_closure)
    (eq_univ_of_forall fun x => mem_iUnion.mpr ((hV'.cover x).imp fun i hi => subset_closure hi))
    fun i x hx => by
      obtain ⟨j, rfl, hj⟩ := memV.mp (hcl i hx)
      exact hr j x hj
  have all : {i | z ∈ V i} = univ := eq_univ_of_forall fun i => hcl i (mem_iInter.mp hz i)
  have := hV z
  rw [all, encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at this
  have : n + 1 ≤ n := by exact_mod_cast this
  omega

/-- top.dimension.lebesgue.proof -/
theorem lebesgue (n : ℕ) : CovLE (Cube n) (n + 1) ∧ ¬ CovLE (Cube n) n := ⟨upper n, lower n⟩

/-- The cube with sides `[a i, b i]` in the space of `n` coordinates is homeomorphic to
`[0,1]^n`. -/
theorem exists_homeomorph {a b : Fin n → ℝ} (h : ∀ i, a i < b i) :
    Nonempty (Cube n ≃ₜ Icc a b) := by
  have p (i) : 0 < b i - a i := sub_pos.mpr (h i)
  refine ⟨⟨⟨fun x => ⟨fun i => a i + (b i - a i) * x i, fun i => ?_, fun i => ?_⟩,
    fun y i => ⟨(y.1 i - a i) / (b i - a i), div_nonneg (sub_nonneg.mpr (y.2.1 i)) (p i).le,
      (div_le_one (p i)).mpr (sub_le_sub_right (y.2.2 i) _)⟩, fun x => ?_, fun y => ?_⟩, ?_, ?_⟩⟩
  · exact le_add_of_nonneg_right (mul_nonneg (p i).le (x i).2.1)
  · have := mul_le_of_le_one_right (p i).le (x i).2.2
    show a i + _ ≤ b i
    linarith
  · funext i
    apply Subtype.ext
    have := (p i).ne'
    simp only
    field_simp
    ring
  · apply Subtype.ext
    funext i
    have := (p i).ne'
    simp only
    field_simp
    ring
  · refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fun_prop
  · refine continuous_pi fun i => Continuous.subtype_mk ?_ _
    exact (((continuous_apply i).comp continuous_subtypeVal).sub continuous_const).div_const _

/-- The dimension of a cube as a subset of the space of `n` coordinates. -/
theorem box {a b : Fin n → ℝ} (h : ∀ i, a i < b i) :
    CovLE (Icc a b) (n + 1) ∧ ¬ CovLE (Icc a b) n := by
  obtain ⟨e⟩ := exists_homeomorph h
  exact ⟨(upper n).homeomorph e, fun h' => lower n (h'.homeomorph e.symm)⟩

end Arche.Lessons.CoveringDimension.Lebesgue
