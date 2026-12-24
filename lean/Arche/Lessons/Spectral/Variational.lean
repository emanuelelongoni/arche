import Mathlib

noncomputable section
namespace Arche.Lessons.Spectral.Variational
open Module Submodule RCLike
variable {K E : Type*} [RCLike K] [NormedAddCommGroup E] [InnerProductSpace K E]
  [FiniteDimensional K E] {n : ℕ}

def q (T : E →ₗ[K] E) (x : E) := re (inner K (T x) x)

def minimum (T : E →ₗ[K] E) (U : Submodule K E) (r : ℝ) :=
  (∃ x ∈ U, ‖x‖ = 1 ∧ q T x = r) ∧ ∀ x ∈ U, ‖x‖ = 1 → r ≤ q T x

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

lemma attained (U : Submodule K E) (h : 0 < finrank K U) : ∃ r, minimum T U r := by
  let := InnerProductSpace.rclikeToReal K U
  have : ProperSpace U := FiniteDimensional.proper K U
  have hc : Continuous (fun x : U => q T x) :=
    continuous_re.comp ((T.continuous_of_finiteDimensional.comp continuous_subtypeVal).inner
      continuous_subtypeVal)
  obtain ⟨x,hx,hm⟩ := (isCompact_sphere (0 : U) 1).exists_isMinOn
    (spherePoint U h) hc.continuousOn
  refine ⟨_, ⟨x,x.property,by simpa using hx,rfl⟩, fun y hy ny => ?_⟩
  exact hm (a := (⟨y,hy⟩ : U)) (by simpa using ny)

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

include ord eig in
/-- lin.spectral.courant-fischer.proof. The maximum and each minimum are attained. -/
theorem courantFischer (k : Fin n) :
    (∀ U : Submodule K E, finrank K U = k.val + 1 → ∃ r, minimum T U r) ∧
    IsGreatest {r | ∃ U : Submodule K E, finrank K U = k.val + 1 ∧ minimum T U r} (lam k) := by
  have weights (x : E) (hx : ‖x‖ = 1) :
      lam k = ∑ i, lam k * ‖inner K (e i) x‖ ^ 2 := by
    rw [← Finset.mul_sum,e.sum_sq_norm_inner_right,hx,one_pow,mul_one]
  refine ⟨fun U h => attained T U (by omega), ?_, ?_⟩
  · refine ⟨block e (Finset.Iic k), by rw [size,Fin.card_Iic], ⟨e k,?_,e.orthonormal.1 k,?_⟩,?_⟩
    · exact subset_span ⟨⟨k,Finset.mem_Iic.mpr le_rfl⟩,rfl⟩
    · simp [q,eig,inner_smul_left,inner_self_eq_norm_sq_to_K,e.orthonormal.1]
    intro x hx nx
    rw [q,average T e lam eig,ofReal_re,weights x nx]
    apply Finset.sum_le_sum
    intro i _
    by_cases h : i ≤ k
    · exact mul_le_mul_of_nonneg_right (ord h) (sq_nonneg _)
    · simp [outside e _ x hx i (by simpa using h)]
  · rintro r ⟨U,hu,hr⟩
    let W := block e (Finset.Ici k)
    have hw : finrank K W = n - k.val := by rw [size,Fin.card_Ici]
    have hn : finrank K E = n := by simpa using finrank_eq_card_basis e.toBasis
    have hp : 0 < finrank K (U ⊓ W : Submodule K E) := by
      have := finrank_sup_add_finrank_inf_eq U W
      have := (U ⊔ W : Submodule K E).finrank_le
      omega
    obtain ⟨x,hx⟩ := spherePoint _ hp
    have nx : ‖(x : E)‖ = 1 := by simpa using hx
    apply (hr.2 x x.property.1 nx).trans
    rw [q,average T e lam eig,ofReal_re,weights x nx]
    apply Finset.sum_le_sum
    intro i _
    by_cases h : k ≤ i
    · exact mul_le_mul_of_nonneg_right (ord h) (sq_nonneg _)
    · simp [outside e (Finset.Ici k) x x.property.2 i (by simpa using h)]
include ord eig in
/-- lin.spectral.courant-fischer.proof. Independence of the ordered list. -/
theorem uniqueList (f : OrthonormalBasis (Fin n) K E) (mu : Fin n → ℝ)
    (hm : Antitone mu) (hf : ∀ i, T (f i) = (mu i : K) • f i) : lam = mu := by
  funext k
  exact (courantFischer T e lam ord eig k).2.unique (courantFischer T f mu hm hf k).2

abbrev X (K : Type*) [RCLike K] (n : ℕ) := EuclideanSpace K (Fin n)
def ins (d : Fin (n+1)) (x : X K n) : X K (n+1) :=
  WithLp.toLp 2 (d.insertNth (α := fun _ => K) 0 x.ofLp)

@[simp] lemma atD (d : Fin (n+1)) (x : X K n) : ins d x d = 0 :=
  Fin.insertNth_apply_same (α := fun _ => K) d 0 x.ofLp
@[simp] lemma offD (d : Fin (n+1)) (x : X K n) (i : Fin n) :
    ins d x (d.succAbove i) = x i := Fin.insertNth_apply_succAbove (α := fun _ => K) d 0 x.ofLp i

def embed (d : Fin (n+1)) : X K n →ₗᵢ[K] X K (n+1) where
  toFun := ins d
  map_add' x y := by
    ext i
    cases i using Fin.succAboveCases d <;> simp
  map_smul' c x := by
    ext i
    cases i using Fin.succAboveCases d <;> simp
  norm_map' x := by
    have h : inner K (ins d x) (ins d x) = inner K x x := by
      rw [PiLp.inner_apply,Fin.sum_univ_succAbove _ d,PiLp.inner_apply]
      simp
    apply_fun re at h
    simp only [inner_self_eq_norm_sq_to_K,← ofReal_pow,ofReal_re] at h
    change ‖ins d x‖ = ‖x‖
    nlinarith [norm_nonneg (ins d x), norm_nonneg x]

variable (A : Matrix (Fin (n+1)) (Fin (n+1)) K) (d : Fin (n+1))
abbrev minor := A.submatrix d.succAbove d.succAbove

lemma restrictQ (x : X K n) :
    q A.toEuclideanLin (embed d x) = q (minor A d).toEuclideanLin x := by
  have row (i : Fin n) : A.toEuclideanLin (ins d x) (d.succAbove i) =
      (minor A d).toEuclideanLin x i := by
    change (A.mulVec (ins d x).ofLp) _ = ((minor A d).mulVec x.ofLp) i
    rw [Matrix.mulVec,dotProduct,Fin.sum_univ_succAbove _ d]
    simp [minor,Matrix.mulVec,dotProduct]
  change q _ (ins d x) = _
  rw [q,q,PiLp.inner_apply,Fin.sum_univ_succAbove _ d,PiLp.inner_apply]
  simp [row]

lemma upper (S : X K (n+1) →ₗ[K] X K (n+1)) (R : X K n →ₗ[K] X K n)
    (j : X K n →ₗᵢ[K] X K (n+1)) (hj : ∀ x, q S (j x) = q R x)
    (a : OrthonormalBasis (Fin (n+1)) K (X K (n+1))) (b : OrthonormalBasis (Fin n) K (X K n))
    (l : Fin (n+1) → ℝ) (m : Fin n → ℝ) (hl : Antitone l) (hm : Antitone m)
    (ha : ∀ i, S (a i) = (l i : K) • a i) (hb : ∀ i, R (b i) = (m i : K) • b i)
    (k : Fin n) : m k ≤ l k.castSucc := by
  obtain ⟨U,hu,⟨x,hx,nx,eq⟩,lo⟩ := (courantFischer R b m hm hb k).2.1
  apply (courantFischer S a l hl ha k.castSucc).2.2
  refine ⟨U.map j.toLinearMap, (U.equivMapOfInjective j.toLinearMap j.injective).finrank_eq.symm.trans hu,
    ⟨j x,⟨x,hx,rfl⟩,by rw [j.norm_map,nx],by rw [hj,eq]⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩ ny
  change m k ≤ q S (j y)
  rw [hj]
  exact lo y hy ((j.norm_map y).symm.trans ny)

/-- lin.spectral.interlacing.proof. Delete coordinate d and reverse both lists after negation. -/
theorem interlacing
    (a : OrthonormalBasis (Fin (n+1)) K (X K (n+1))) (b : OrthonormalBasis (Fin n) K (X K n))
    (l : Fin (n+1) → ℝ) (m : Fin n → ℝ) (hl : Antitone l) (hm : Antitone m)
    (ha : ∀ i, A.toEuclideanLin (a i) = (l i : K) • a i)
    (hb : ∀ i, (minor A d).toEuclideanLin (b i) = (m i : K) • b i)
    (k : Fin n) : m k ≤ l k.castSucc ∧ l k.succ ≤ m k := by
  refine ⟨upper _ _ _ (restrictQ A d) a b l m hl hm ha hb k, ?_⟩
  have h := upper (-A.toEuclideanLin) (-(minor A d).toEuclideanLin) (embed d)
    (by intro x; simpa [q,inner_neg_left] using congrArg Neg.neg (restrictQ A d x))
    (a.reindex Fin.revPerm) (b.reindex Fin.revPerm) (fun i => -l i.rev) (fun i => -m i.rev)
    (fun _ _ h => neg_le_neg (hl (Fin.rev_le_rev.mpr h)))
    (fun _ _ h => neg_le_neg (hm (Fin.rev_le_rev.mpr h)))
    (by intro i; simp [ha]) (by intro i; simp [hb]) k.rev
  have he : k.rev.castSucc.rev = k.succ := by ext; simp; omega
  simpa [he] using h

end Arche.Lessons.Spectral.Variational
