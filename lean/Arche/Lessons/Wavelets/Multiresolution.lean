import Arche.Lessons.Wavelets.Scaling
import Arche.Lessons.Wavelets.Filter

/-! From a scaling function to a wavelet: `ana.wavelets.multiresolution`. -/

noncomputable section
open MeasureTheory Filter Topology Submodule
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace Arche.Lessons.Wavelets.Multiresolution
open Scaling Wavelets.Filter

/-- `φ(x) = √2 ∑ hₙ φ(2x-n)` with a square summable sequence; the series converges in `L²(ℝ)`. -/
def Refines (φ : ℝ → ℂ) (h : ℤ → ℂ) : Prop :=
  (Summable fun n => ‖h n‖^2) ∧
    HasSum (fun n : ℤ => h n • cls volume (fun x => (√2 : ℂ) * φ (2*x - n))) (cls volume φ)

/-- `ψ(x) = √2 ∑ (-1)^n \bar h_{1-n} φ(2x-n)` in `L²(ℝ)`. -/
def Partner (φ : ℝ → ℂ) (h : ℤ → ℂ) (ψ : ℝ → ℂ) : Prop :=
  MemLp ψ 2 volume ∧
    HasSum (fun n : ℤ => ((-1)^n * conj (h (1-n))) • cls volume (fun x => (√2 : ℂ) * φ (2*x - n)))
      (cls volume ψ)

variable {V : ℤ → Submodule ℂ H} {φ : ℝ → ℂ}

lemma scaled_one (n : ℤ) (φ : ℝ → ℂ) : scaled 1 n φ = fun x => (√2 : ℂ) * φ (2*x - n) := by
  funext x
  simp only [scaled, Real.sqrt_eq_rpow]
  norm_num

/-- The map `f ↦ √2 f(2x)`. -/
lemma D_one {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    D 1 (cls volume f) = (√2 : ℂ) • cls volume (fun t => f (2*t)) := by
  have m2 : MemLp (fun t => f (2*t)) 2 volume := by simpa using memLp_affine 1 0 hf
  rw [← cls_smul _ m2, D_apply, S_cls 1 0 hf, scaled_one]
  simp

/-- The second property for classes. -/
lemma step (M : Multiresolution V φ) (j : ℤ) (x : H) : x ∈ V j ↔ D 1 x ∈ V (j+1) := by
  have mx := Lp.memLp x
  have m2 : MemLp (fun t => x (2*t)) 2 volume := by simpa using memLp_affine 1 0 mx
  have e := D_one mx
  rw [cls_self] at e
  have s := M.scale j x
  simp only [Lies, mx, m2, true_and, cls_self] at s
  rw [s, e]
  exact (Submodule.smul_mem_iff _ (by simp)).symm

/-- `f ↦ 2^{j/2} f(2^j x)` maps `V_i` onto `V_{i+j}`. -/
lemma level (M : Multiresolution V φ) (i j : ℤ) (x : H) : x ∈ V i ↔ D j x ∈ V (i+j) := by
  have c (k : ℤ) (y : H) : D 1 (D k y) = D (k+1) y := by
    simp only [D_apply, S_dilate]
  induction j using Int.induction_on with
  | zero => simp [D_apply, S_id]
  | succ k ih => exact ih.trans (by rw [step M, c, add_assoc])
  | pred k ih =>
    refine ih.trans ?_
    rw [step M (i + (-(k:ℤ) - 1)), c, sub_add_cancel, add_assoc, sub_add_cancel]

lemma level_map (M : Multiresolution V φ) (i j : ℤ) :
    (V i).map (D j).toLinearIsometry.toLinearMap = V (i+j) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (level M i j x).mp hx
  · intro hy
    exact ⟨(D j).symm y, (level M i j _).mpr (by simpa using hy), by simp⟩

/-- A basis of one level is carried to a basis of another. -/
lemma carry (M : Multiresolution V φ) {ι : Type*} {v : ι → H} {i : ℤ} (j : ℤ) (o : Orthonormal ℂ v)
    (s : (span ℂ (Set.range v)).topologicalClosure = V i) :
    Orthonormal ℂ (fun a => D j (v a)) ∧
      (span ℂ (Set.range fun a => D j (v a))).topologicalClosure = V (i+j) := by
  refine ⟨o.comp_linearIsometry (D j).toLinearIsometry, ?_⟩
  have := span_map (D j).toLinearIsometry v
  rw [s, level_map M] at this
  exact this

/-- The `φ_{j,k}` are an orthonormal basis of `V_j`. -/
lemma level_basis (M : Multiresolution V φ) (j : ℤ) :
    Orthonormal ℂ (fun k : ℤ => cls volume (scaled j k φ)) ∧
      (span ℂ (Set.range fun k : ℤ => cls volume (scaled j k φ))).topologicalClosure = V j := by
  have b : Basis volume (V 0) (fun k : ℤ => scaled 0 k φ) := by
    simpa only [scaled_zero] using M.basis
  have c := carry M j b.2.1 b.2.2
  simpa only [D_scaled 0 j _ M.mem.1, zero_add] using c

/-- The coordinates with respect to `φ_{1,n}`. -/
def coord (M : Multiresolution V φ) : Seq →ₗᵢ[ℂ] H :=
  (level_basis M 1).1.orthogonalFamily.linearIsometry

lemma coord_sum (M : Multiresolution V φ) (a : Seq) :
    HasSum (fun n => a n • cls volume (scaled 1 n φ)) (coord M a) :=
  (level_basis M 1).1.orthogonalFamily.hasSum_linearIsometry a

lemma coord_range (M : Multiresolution V φ) : (⊤ : Submodule ℂ Seq).map (coord M).toLinearMap = V 1 := by
  rw [Submodule.map_top, ← (level_basis M 1).2]
  refine (level_basis M 1).1.orthogonalFamily.range_linearIsometry.trans ?_
  congr 1
  simp [← LinearMap.span_singleton_eq_range, ← span_iUnion]

/-- Translation of a function by `k` is translation of its coordinates by `2k`. -/
lemma coord_shift (M : Multiresolution V φ) {a : ℤ → ℂ} (ha : Summable fun n => ‖a n‖^2) (k : ℤ) :
    coord M (seq (shift k a)) = S 0 k (coord M (seq a)) := by
  have h1 := coord_sum M (seq (shift k a))
  have h2 : HasSum (fun n => S 0 k (seq a n • cls volume (scaled 1 n φ))) (S 0 k (coord M (seq a))) :=
    (coord_sum M (seq a)).map (S 0 k).toLinearMap.toAddMonoidHom (S 0 k).continuous
  rw [← (Equiv.addRight (2*k)).hasSum_iff] at h1
  have e : ∀ n, S 0 k (seq a n • cls volume (scaled 1 n φ)) =
      seq (shift k a) (n + 2*k) • cls volume (scaled 1 (n + 2*k) φ) := fun n => by
    rw [map_smul, S_cls 0 k (memLp_scaled 1 n M.mem.1), scaled_translate,
      seq_apply (sq_shift ha k), seq_apply ha, shift, add_sub_cancel_right]
  simp only [e] at h2
  exact h1.unique h2

/-- The numbers `hₙ` exist and are unique. -/
lemma refines (M : Multiresolution V φ) : ∃! h, Refines φ h := by
  have r : cls volume φ ∈ (⊤ : Submodule ℂ Seq).map (coord M).toLinearMap := by
    rw [coord_range]; simpa using M.increasing 0 M.mem.2
  obtain ⟨a, _, ha⟩ := r
  have s := coord_sum M a
  simp only [scaled_one] at s
  refine ⟨a, ⟨summable_sq a, by rw [← ha]; exact s⟩, fun h ⟨h1, h2⟩ => ?_⟩
  have t := coord_sum M (seq h)
  simp only [scaled_one, seq_apply h1] at t
  have e : seq h = a := (coord M).injective ((t.unique h2).trans ha.symm)
  funext n
  rw [← e, seq_apply h1]

section Main
variable {h : ℤ → ℂ} {ψ : ℝ → ℂ}

lemma coord_h (M : Multiresolution V φ) (r : Refines φ h) : coord M (seq h) = cls volume φ := by
  have t := coord_sum M (seq h)
  simp only [scaled_one, seq_apply r.1] at t
  exact t.unique r.2

lemma coord_g (M : Multiresolution V φ) (r : Refines φ h) (p : Partner φ h ψ) :
    coord M (seq (partner h)) = cls volume ψ := by
  have t := coord_sum M (seq (partner h))
  simp only [scaled_one, seq_apply (sq_partner r.1)] at t
  exact t.unique p.2

/-- The coordinates of the `φ(x-k)` are orthonormal, which is the assumption of the filter theorem. -/
lemma filter_condition (M : Multiresolution V φ) (r : Refines φ h) (k : ℤ) :
    ∑' n, h n * conj (h (n - 2*k)) = if k = 0 then 1 else 0 := by
  have b := M.basis.2.1
  simp only [← scaled_zero] at b
  have i := orthonormal_iff_ite.mp b k 0
  rw [← S_cls 0 k M.mem.1, ← S_cls 0 0 M.mem.1, ← coord_h M r, ← coord_shift M r.1,
    ← coord_shift M r.1, (coord M).inner_map_map, seq_inner (sq_shift r.1 k) (sq_shift r.1 0),
    translate, sub_zero] at i
  exact i

/-- Step 1: the `φ_{j,k}` and `ψ_{j,k}` together are an orthonormal basis of `V_{j+1}`. -/
lemma one_level (M : Multiresolution V φ) (r : Refines φ h) (p : Partner φ h ψ) (j : ℤ) :
    Orthonormal ℂ (Sum.elim (fun k : ℤ => cls volume (scaled j k φ))
      (fun k : ℤ => cls volume (scaled j k ψ))) ∧
    (span ℂ (Set.range (Sum.elim (fun k : ℤ => cls volume (scaled j k φ))
      (fun k : ℤ => cls volume (scaled j k ψ))))).topologicalClosure = V (j+1) := by
  obtain ⟨_, o, s⟩ := Filter.certificate r.1 (filter_condition M r)
  have o1 := o.comp_linearIsometry (coord M)
  have s1 := span_map (coord M) (family h)
  rw [s, coord_range] at s1
  have c := carry M j o1 s1
  have e : (fun a => D j ((coord M ∘ family h) a)) =
      Sum.elim (fun k : ℤ => cls volume (scaled j k φ)) (fun k : ℤ => cls volume (scaled j k ψ)) := by
    funext a
    rcases a with k | k
    · simp only [Function.comp_apply, family, Sum.elim_inl]
      rw [coord_shift M r.1, coord_h M r, S_cls 0 k M.mem.1, D_scaled 0 j k M.mem.1, zero_add]
    · simp only [Function.comp_apply, family, Sum.elim_inr]
      rw [coord_shift M (sq_partner r.1), coord_g M r p, S_cls 0 k p.1, D_scaled 0 j k p.1, zero_add]
  rw [e, add_comm 1 j] at c
  exact c

lemma monotone (M : Multiresolution V φ) : Monotone V := monotone_int_of_le_succ M.increasing

lemma psi_mem (M : Multiresolution V φ) (r : Refines φ h) (p : Partner φ h ψ) (j k : ℤ) :
    cls volume (scaled j k ψ) ∈ V (j+1) := by
  rw [← (one_level M r p j).2]
  exact le_topologicalClosure _ (subset_span ⟨.inr k, rfl⟩)

lemma psi_perp (M : Multiresolution V φ) (r : Refines φ h) (p : Partner φ h ψ) (j k : ℤ)
    {x : H} (hx : x ∈ V j) : ⟪x, cls volume (scaled j k ψ)⟫_ℂ = 0 := by
  have o := (one_level M r p j).1
  have a : ∀ l : ℤ, ⟪cls volume (scaled j l φ), cls volume (scaled j k ψ)⟫_ℂ = 0 := by
    intro l
    have t := o.2 (Sum.inl_ne_inr (a := l) (b := k))
    simp only [Sum.elim_inl, Sum.elim_inr] at t
    exact t
  rw [← (level_basis M j).2] at hx
  exact perp_span a hx

/-- Step 2, all levels: the `ψ_{j,k}` are orthonormal. -/
lemma psi_orthonormal (M : Multiresolution V φ) (r : Refines φ h) (p : Partner φ h ψ) :
    Orthonormal ℂ (fun q : ℤ × ℤ => cls volume (scaled q.1 q.2 ψ)) := by
  have same (j : ℤ) : Orthonormal ℂ (fun k : ℤ => cls volume (scaled j k ψ)) := by
    simpa using! (one_level M r p j).1.comp Sum.inr Sum.inr_injective
  have lt {i j : ℤ} (hij : i < j) (l k : ℤ) :
      ⟪cls volume (scaled i l ψ), cls volume (scaled j k ψ)⟫_ℂ = 0 :=
    psi_perp M r p j k (monotone M (Int.add_one_le_iff.mpr hij) (psi_mem M r p i l))
  refine ⟨fun q => (same q.1).1 q.2, fun a b hab => ?_⟩
  obtain ⟨i, l⟩ := a
  obtain ⟨j, k⟩ := b
  rcases lt_trichotomy i j with q | rfl | q
  · exact lt q l k
  · exact (same i).2 fun e => hab (congrArg (Prod.mk i) e)
  · exact inner_eq_zero_symm.mp (lt q k l)

/-- Step 2: a function perpendicular to all `ψ_{j,k}` is zero. -/
lemma psi_complete (M : Multiresolution V φ) (r : Refines φ h) (p : Partner φ h ψ) (f : H)
    (hf : ∀ q : ℤ × ℤ, ⟪cls volume (scaled q.1 q.2 ψ), f⟫_ℂ = 0) : f = 0 := by
  have (j : ℤ) : CompleteSpace (V j) := (M.closed j).completeSpace_coe
  have next (j : ℤ) : (V (j+1)).starProjection f = (V j).starProjection f :=
    drop (one_level M r p j).1 (one_level M r p j).2 (level_basis M j).2 f fun k => hf (j, k)
  set u := (V 0).starProjection f with hu
  have all (j : ℤ) : (V j).starProjection f = u := by
    induction j using Int.induction_on with
    | zero => rfl
    | succ k ih => rw [next, ih]
    | pred k ih => rw [← ih, ← next, sub_add_cancel]
  have u0 : u = 0 := by
    have : u ∈ ⋂ j, (V j : Set H) := Set.mem_iInter.mpr fun j => by
      rw [← all j]; exact starProjection_apply_mem _ _
    rw [M.inter] at this; exact this
  rw [← u0]
  refine ladder (fun n : ℕ => V n) (fun a b hab => monotone M (by exact_mod_cast hab)) ?_ f u
    fun n => all n
  refine M.dense.mono (Set.iUnion_subset fun j => ?_)
  exact Set.Subset.trans (monotone M (Int.self_le_toNat j)) (Set.subset_iUnion (fun n : ℕ => (V n : Set H)) j.toNat)

end Main

/-- `ana.wavelets.multiresolution.proof`. The numbers `hₙ` exist and are unique, the function `ψ`
exists, and every such `ψ` satisfies (a) and (b). -/
theorem certificate (M : Multiresolution V φ) :
    (∃! h, Refines φ h) ∧ ∀ h, Refines φ h → (∃ ψ, Partner φ h ψ) ∧ ∀ ψ, Partner φ h ψ →
      (∀ j : ℤ, Basis volume (V (j+1))
        (Sum.elim (fun k : ℤ => scaled j k φ) (fun k : ℤ => scaled j k ψ))) ∧
      Wavelet ψ := by
  refine ⟨refines M, fun h r => ⟨?_, fun ψ p => ⟨fun j => ?_, ?_, psi_orthonormal M r p, ?_⟩⟩⟩
  · refine ⟨coord M (seq (partner h)), Lp.memLp _, ?_⟩
    have t := coord_sum M (seq (partner h))
    simp only [scaled_one, seq_apply (sq_partner r.1)] at t
    rw [cls_self]; exact t
  · have e : (fun i => cls volume ((Sum.elim (fun k : ℤ => scaled j k φ)
        (fun k : ℤ => scaled j k ψ) : ℤ ⊕ ℤ → ℝ → ℂ) i)) =
        Sum.elim (fun k : ℤ => cls volume (scaled j k φ)) (fun k : ℤ => cls volume (scaled j k ψ)) := by
      funext i; rcases i <;> rfl
    refine ⟨?_, ?_, ?_⟩
    · rintro (k | k)
      · exact memLp_scaled j k M.mem.1
      · exact memLp_scaled j k p.1
    · rw [e]; exact (one_level M r p j).1
    · rw [e]; exact (one_level M r p j).2
  · exact fun q => memLp_scaled q.1 q.2 p.1
  · exact (HilbertSpaces.Orthonormal.bases (psi_orthonormal M r p)).1.mpr (psi_complete M r p)

end Arche.Lessons.Wavelets.Multiresolution
