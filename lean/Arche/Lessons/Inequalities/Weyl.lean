import Mathlib

noncomputable section
namespace Arche.Lessons.Inequalities.Weyl
open scoped ComplexOrder
open Module Submodule RCLike
variable {K E : Type*} [RCLike K] [NormedAddCommGroup E] [InnerProductSpace K E]
  [FiniteDimensional K E] {n : ℕ}

def q (T : E →ₗ[K] E) (x : E) := re (inner K (T x) x)

variable (T : E →ₗ[K] E) (e : OrthonormalBasis (Fin n) K E) (lam : Fin n → ℝ)
  (ord : Antitone lam) (eig : ∀ i, T (e i) = (lam i : K) • e i)

include eig in
omit [FiniteDimensional K E] in
lemma average (x : E) :
    inner K (T x) x = ((∑ i, lam i * ‖inner K (e i) x‖ ^ 2 : ℝ) : K) := by
  have expand : T x = ∑ i, T ((e.repr x i) • e i) := by rw [← map_sum,e.sum_repr]
  rw [expand]
  rw [sum_inner, ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, eig, inner_smul_left, inner_smul_left, e.repr_apply_apply,
    conj_ofReal, mul_left_comm, RCLike.conj_mul, ofReal_mul, ofReal_pow]

lemma spherePoint (U : Submodule K E) (h : 0 < finrank K U) :
    (Metric.sphere (0 : U) 1).Nonempty := by
  let := InnerProductSpace.rclikeToReal K U
  have := finrank_pos_iff.mp h
  exact NormedSpace.sphere_nonempty.mpr zero_le_one

def block (s : Finset (Fin n)) := span K (Set.range fun i : ↥s => e i)

omit [FiniteDimensional K E] in
lemma size (s : Finset (Fin n)) : finrank K (block e s) = s.card := by
  unfold block
  rw [finrank_span_eq_card, Fintype.card_coe]
  exact e.orthonormal.linearIndependent.comp _ Subtype.val_injective

omit [FiniteDimensional K E] in
lemma outside (s : Finset (Fin n)) (x : E) (hx : x ∈ block e s)
    (i : Fin n) (hi : i ∉ s) : inner K (e i) x = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j,rfl⟩ := hy
    exact e.orthonormal.2 (show i ≠ j.val from fun h => hi (h.symm ▸ j.property))
  | zero => simp
  | add _ _ _ _ a b => rw [inner_add_right,a,b,add_zero]
  | smul _ _ _ a => rw [inner_smul_right,a,mul_zero]

omit [FiniteDimensional K E] in
include ord eig in
lemma tailBound (i : Fin n) (x : E) (hx : x ∈ block e (Finset.Ici i)) (nx : ‖x‖ = 1) :
    q T x ≤ lam i := by
  rw [q,average T e lam eig,ofReal_re]
  calc
    _ ≤ ∑ j, lam i * ‖inner K (e j) x‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      by_cases h : i ≤ j
      · exact mul_le_mul_of_nonneg_right (ord h) (sq_nonneg _)
      · simp [outside e _ x hx j (by simpa using h)]
    _ = _ := by rw [← Finset.mul_sum,e.sum_sq_norm_inner_right,nx,one_pow,mul_one]

structure Spec (S : E →ₗ[K] E) (m : ℕ) where
  b : OrthonormalBasis (Fin m) K E
  l : Fin m → ℝ
  sorted : Antitone l
  acts : ∀ i, S (b i) = (l i : K) • b i

variable {S R : E →ₗ[K] E}
def flipSpec (a : Spec S n) : Spec (-S) n where
  b := a.b.reindex Fin.revPerm
  l i := -a.l i.rev
  sorted := fun _ _ h => neg_le_neg (a.sorted (Fin.rev_le_rev.mpr h))
  acts := by intro i; simp [a.acts]

lemma upper (a : Spec S n) (b : Spec R n) (c : Spec (S+R) n)
    (i j k : Fin n) (hk : k.val = i.val + j.val) :
    c.l k ≤ a.l i + b.l j := by
  let U := block a.b (Finset.Ici i)
  let V := block b.b (Finset.Ici j)
  let W := block c.b (Finset.Iic k)
  have hu : finrank K U = n - i.val := by rw [size,Fin.card_Ici]
  have hv : finrank K V = n - j.val := by rw [size,Fin.card_Ici]
  have hw : finrank K W = k.val + 1 := by rw [size,Fin.card_Iic]
  have hn : finrank K E = n := by simpa using finrank_eq_card_basis a.b.toBasis
  have hp : 0 < finrank K (U ⊓ V ⊓ W : Submodule K E) := by
    have := finrank_sup_add_finrank_inf_eq U V
    have := (U ⊔ V : Submodule K E).finrank_le
    have := finrank_sup_add_finrank_inf_eq (U ⊓ V) W
    have := ((U ⊓ V) ⊔ W : Submodule K E).finrank_le
    omega
  obtain ⟨x,hx⟩ := spherePoint _ hp
  have nx : ‖(x : E)‖ = 1 := by simpa using hx
  have low : c.l k ≤ q (S+R) (x : E) := by
    rw [q,average _ _ _ c.acts,ofReal_re]
    calc
      _ = ∑ j, c.l k * ‖inner K (c.b j) (x : E)‖ ^ 2 := by
        rw [← Finset.mul_sum,c.b.sum_sq_norm_inner_right,nx,one_pow,mul_one]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        by_cases h : j ≤ k
        · exact mul_le_mul_of_nonneg_right (c.sorted h) (sq_nonneg _)
        · simp [outside c.b (Finset.Iic k) _ x.property.2 j (by simpa using h)]
  refine low.trans ?_
  simpa [q,inner_add_left] using add_le_add
    (tailBound _ _ _ a.sorted a.acts i x x.property.1.1 nx)
    (tailBound _ _ _ b.sorted b.acts j x x.property.1.2 nx)

lemma lower (a : Spec S n) (b : Spec R n) (c : Spec (S+R) n)
    (i j k : Fin n) (hk : k.val + n = i.val + j.val + 1) :
    a.l i + b.l j ≤ c.l k := by
  have aux (L : E →ₗ[K] E) (d : Spec L n) (hl : L = -S + -R) :
      d.l k.rev ≤ (flipSpec a).l i.rev + (flipSpec b).l j.rev := by
    subst L
    exact upper _ _ d _ _ _ (by simp; omega)
  have h := aux _ (flipSpec c) (by abel)
  simp [flipSpec] at h
  linarith

open Matrix
abbrev M (m : ℕ) := Matrix (Fin m) (Fin m) ℂ
variable {A B : M n}
def idx (m : ℕ) : Equiv.Perm (Fin m) :=
  (finCongr (Fintype.card_fin m).symm).trans (Fintype.equivOfCardEq (Fintype.card_fin _))

def data (h : A.IsHermitian) : Spec A.toEuclideanLin n where
  b := h.eigenvectorBasis.reindex (idx n).symm
  l i := h.eigenvalues (idx n i)
  sorted := by
    intro i j hij
    simp only [IsHermitian.eigenvalues,idx,Equiv.trans_apply,Equiv.symm_apply_apply]
    exact h.eigenvalues₀_antitone hij
  acts := by
    intro i
    simp only [OrthonormalBasis.reindex_apply,Equiv.symm_symm]
    simpa only [toLpLin_apply, RCLike.real_smul_eq_coe_smul (K := ℂ)] using!
      congrArg (WithLp.toLp 2) (h.mulVec_eigenvectorBasis (idx n i))

def added (ha : A.IsHermitian) (hb : B.IsHermitian) :
    Spec (A.toEuclideanLin + B.toEuclideanLin) n where
  b := (data (ha.add hb)).b
  l := (data (ha.add hb)).l
  sorted := (data (ha.add hb)).sorted
  acts := by simpa using (data (ha.add hb)).acts

/-- lin.inequalities.weyl.proof. Zero-based indices, including the two perturbation bounds. -/
theorem weyl (ha : A.IsHermitian) (hb : B.IsHermitian) :
    (∀ i j k : Fin n, k.val = i.val + j.val →
      (data (ha.add hb)).l k ≤ (data ha).l i + (data hb).l j) ∧
    (∀ i j k : Fin n, k.val + n = i.val + j.val + 1 →
      (data ha).l i + (data hb).l j ≤ (data (ha.add hb)).l k) ∧
    ∀ k : Fin n, letI : Nonempty (Fin n) := ⟨k⟩
      (data ha).l k + (data hb).l ⟨n-1,by have := k.isLt; omega⟩ ≤ (data (ha.add hb)).l k ∧
      (data (ha.add hb)).l k ≤ (data ha).l k + (data hb).l ⟨0,by have := k.isLt; omega⟩ ∧
      (B.PosSemidef → (data ha).l k ≤ (data (ha.add hb)).l k) ∧
      |(data (ha.add hb)).l k - (data ha).l k| ≤
        Finset.univ.sup' Finset.univ_nonempty (fun i => |(data hb).l i|) := by
  have up := upper (data ha) (data hb) (added ha hb)
  have lo := lower (data ha) (data hb) (added ha hb)
  refine ⟨up,lo,?_⟩
  intro k
  let : Nonempty (Fin n) := ⟨k⟩
  let z : Fin n := ⟨0,by have := k.isLt; omega⟩
  let w : Fin n := ⟨n-1,by have := k.isLt; omega⟩
  have u := up k z k (by simp [z])
  have d := lo k w k (by simp [w]; omega)
  refine ⟨d,u,fun h => le_trans (le_add_of_nonneg_right (h.eigenvalues_nonneg (idx n w))) d,?_⟩
  have mx (i : Fin n) := abs_le.mp (Finset.le_sup'
    (fun j => |(data hb).l j|) (Finset.mem_univ i))
  change |(added ha hb).l k - (data ha).l k| ≤ _
  exact abs_le.mpr ⟨by linarith [(mx w).1], by linarith [(mx z).2]⟩

end Arche.Lessons.Inequalities.Weyl
