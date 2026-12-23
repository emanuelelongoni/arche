import Mathlib

namespace Arche.Lessons.LieAlgebras.Sl2Reducible

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable (H E F : Module.End ℂ V)

noncomputable def C : Module.End ℂ V :=
  E * F + F * E + (1/2:ℂ) • (H * H)

lemma evalC (x : V) : C H E F x = E (F x) + F (E x) + (1/2:ℂ) • H (H x) := rfl

variable (he : ∀ x, H (E x) = E (H x) + (2:ℂ) • E x)
  (hf : ∀ x, H (F x) = F (H x) - (2:ℂ) • F x)
  (ef : ∀ x, E (F x) = F (E x) + H x)

include he hf ef in
/-- ring.lie.sl2-reducible.proof, step 1. -/
theorem central (x : V) :
    H (C H E F x) = C H E F (H x) ∧ E (C H E F x) = C H E F (E x) ∧
    F (C H E F x) = C H E F (F x) := by
  refine ⟨?_,?_,?_⟩ <;> simp only [evalC,map_add,map_smul,he,hf,ef,map_sub] <;> module

include he hf ef in
/-- ring.lie.sl2-reducible.proof, step 1. Compute at the top and commute past f. -/
theorem scalar (m : ℕ) (v : V) (hv : H v = (m:ℂ) • v) (ev : E v = 0) (k : ℕ) :
    C H E F ((F^k) v) = ((m:ℂ)*(m+2)/2) • ((F^k) v) := by
  induction k with
  | zero =>
    simp only [pow_zero,one_apply_eq_self,evalC,ef,hv,ev,map_zero,map_smul]
    module
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,← (central H E F he hf ef _).2.2,ih,map_smul]

/-- ring.lie.sl2-reducible.proof, step 2. Distinct indices have distinct Casimir values. -/
theorem separate (m n : ℕ) (h : (m:ℂ)*(m+2)/2 = (n:ℂ)*(n+2)/2) : m = n := by
  have eq : m*(m+2) = n*(n+2) := by exact_mod_cast (div_left_inj₀ (by norm_num : (2:ℂ) ≠ 0)).mp h
  nlinarith

include hf ef in
lemma raisePower (w : V) (ew : E w = 0) (k : ℕ) :
    E ((F^(k+1)) w) = (k+1:ℂ) • ((F^k) (H w - (k:ℂ) • w)) := by
  have shift (i : ℕ) : H ((F^i) w) = (F^i) (H w) - (2*i:ℂ) • ((F^i) w) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,hf,ih,map_sub,map_smul,Nat.cast_succ]
      module
  induction k with
  | zero => simp [ef,ew]
  | succ k ih =>
    rw [pow_succ' F (k+1),mul_apply_eq_comp,ef,ih,shift,pow_succ' F k]
    simp only [mul_apply_eq_comp,map_sub,map_smul,Nat.cast_succ]
    module

include hf ef in
/-- ring.lie.sl2-reducible.proof, step 3. Cancel the successive factors
of the falling factorial on the generalized top space. -/
theorem genuine (m : ℕ) (W : Submodule ℂ V)
    (stable : ∀ x ∈ W, H x ∈ W) (kill : ∀ x ∈ W, E x = 0)
    (bottom : ∀ x ∈ W, (F^(m+1)) x = 0)
    (invert : ∀ k : ℕ, k < m → ∀ x ∈ W, H x - (k:ℂ) • x = 0 → x = 0)
    (w : V) (hw : w ∈ W) : H w = (m:ℂ) • w := by
  have cancel (k : ℕ) (x : V) (hx : x ∈ W) (z : (F^(k+1)) x = 0) :
      (F^k) (H x - (k:ℂ) • x) = 0 := by
    have h := raisePower H E F hf ef x (kill x hx) k
    rw [z,map_zero,eq_comm,smul_eq_zero] at h
    exact h.resolve_left (by exact_mod_cast Nat.succ_ne_zero k)
  have first := cancel m w hw (bottom w hw)
  have inj (k : ℕ) (hk : k ≤ m) : ∀ x ∈ W, (F^k) x = 0 → x = 0 := by
    induction k with
    | zero => simp
    | succ i ih =>
      intro x hx z
      exact invert i hk x hx (ih (by omega) _ (W.sub_mem (stable x hx) (W.smul_mem _ hx))
        (cancel i x hx z))
  exact sub_eq_zero.mp (inj m le_rfl _ (W.sub_mem (stable w hw) (W.smul_mem _ hw)) first)

def occ (l m : ℕ) : ℕ := if m ≤ l ∧ (l-m)%2 = 0 then 1 else 0

/-- ring.lie.sl2-reducible.proof, step 5. Count contributions from a finite sum. -/
theorem difference {ι : Type*} [Fintype ι] (l : ι → ℕ) (m : ℕ) :
    (∑ i, occ (l i) m) - (∑ i, occ (l i) (m+2)) =
      ∑ i, if l i = m then 1 else 0 := by
  have each (i : ι) : occ (l i) m = occ (l i) (m+2) + if l i = m then 1 else 0 := by
    unfold occ
    split_ifs <;> omega
  simp_rw [each,Finset.sum_add_distrib,Nat.add_sub_cancel_left]

open Module Module.End

lemma move (A : End ℂ V) (d a : ℂ)
    (comm : ∀ x, H (A x) = A (H x) + d • A x)
    {x : V} (hx : x ∈ H.maxGenEigenspace a) :
    A x ∈ H.maxGenEigenspace (a+d) := by
  obtain ⟨k,hk⟩ := (mem_maxGenEigenspace _ _ _).mp hx
  apply (mem_maxGenEigenspace _ _ _).mpr
  refine ⟨k,?_⟩
  have pow (i : ℕ) : ((H - (a+d) • (1 : End ℂ V))^i) (A x) =
      A (((H - a • (1 : End ℂ V))^i) x) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',pow_succ' (H - a • (1 : End ℂ V)),mul_apply_eq_comp,mul_apply_eq_comp,ih]
      simp only [LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,comm,map_sub,map_smul]
      module
  rw [pow,hk,map_zero]

include he hf ef in
/-- ring.lie.sl2-reducible.proof, step 2. Invariant primary summands for C. -/
theorem primary [FiniteDimensional ℂ V] :
    iSupIndep (C H E F).maxGenEigenspace ∧
    (⨆ a, (C H E F).maxGenEigenspace a) = ⊤ ∧
    ∀ a x, x ∈ (C H E F).maxGenEigenspace a →
      H x ∈ (C H E F).maxGenEigenspace a ∧ E x ∈ (C H E F).maxGenEigenspace a ∧
      F x ∈ (C H E F).maxGenEigenspace a := by
  refine ⟨independent_maxGenEigenspace _,iSup_maxGenEigenspace_eq_top _,?_⟩
  intro a x hx
  have keep (A : End ℂ V) (h : ∀ v, A (C H E F v) = C H E F (A v)) :
      A x ∈ (C H E F).maxGenEigenspace a := by
    simpa using move (C H E F) A 0 a (by intro v; rw [h,zero_smul,add_zero]) hx
  exact ⟨keep H (fun v => (central H E F he hf ef v).1),
    keep E (fun v => (central H E F he hf ef v).2.1),
    keep F (fun v => (central H E F he hf ef v).2.2)⟩

include he hf ef in
/-- ring.lie.sl2-reducible.proof, step 3. Exclude the two outside weights
and deduce the ordinary highest-weight equations on the entire primary space. -/
theorem topSpace (m : ℕ) (upper : H.maxGenEigenspace ((m:ℂ)+2) = ⊥)
    (lower : H.maxGenEigenspace (-(m:ℂ)-2) = ⊥)
    (x : V) (hx : x ∈ H.maxGenEigenspace (m:ℂ)) :
    E x = 0 ∧ (F^(m+1)) x = 0 ∧ H x = (m:ℂ) • x := by
  let W := H.maxGenEigenspace (m:ℂ)
  have stab (v : V) (hv : v ∈ W) : H v ∈ W := by
    simpa [W] using move H H 0 m (by simp) hv
  have kill (v : V) (hv : v ∈ W) : E v = 0 := by
    simpa [upper] using move H E 2 m he hv
  have low (v : V) (hv : v ∈ W) : (F^(m+1)) v = 0 := by
    have step (i : ℕ) : (F^i) v ∈ H.maxGenEigenspace ((m:ℂ)-2*i) := by
      induction i with
      | zero => simpa [W] using hv
      | succ i ih =>
        rw [pow_succ',mul_apply_eq_comp,Nat.cast_succ,
          show (m:ℂ)-2*(i+1) = m-2*i + (-2) by ring]
        exact move H F (-2) _ (by intro y; rw [hf,neg_smul,sub_eq_add_neg]) ih
    have endpt := step (m+1)
    rw [Nat.cast_succ,show (m:ℂ)-2*(m+1) = -m-2 by ring,lower,Submodule.mem_bot] at endpt
    exact endpt
  refine ⟨kill x hx,low x hx,genuine H E F hf ef m W stab kill low ?_ x hx⟩
  intro k hk v hv eq
  have vk : v ∈ H.maxGenEigenspace (k:ℂ) := by
    apply (mem_maxGenEigenspace _ _ _).mpr
    exact ⟨1,by simpa using eq⟩
  have ne : (m:ℂ) ≠ k := by exact_mod_cast hk.ne'
  exact (Submodule.disjoint_def.mp (H.disjoint_genEigenspace ne ⊤ ⊤)) v hv vk

include hf ef in
lemma kernel (m : ℕ) (W : Submodule ℂ V)
    (kill : ∀ x ∈ W, E x = 0) (weight : ∀ x ∈ W, H x = (m:ℂ) • x)
    (k : ℕ) (hk : k ≤ m+1) (u : ℕ → W)
    (z : ∑ i ∈ Finset.range k, (F^i) (u i : V) = 0) :
    ∀ i < k, u i = 0 := by
  induction k generalizing u with
  | zero => intro i hi; omega
  | succ k ih =>
    let c := fun i : ℕ => ((i:ℂ)+1)*(m-i)
    let y := fun i : ℕ => c i • u (i+1)
    have zy : ∑ i ∈ Finset.range k, (F^i) (y i : V) = 0 := by
      have ez := congrArg E z
      rw [map_sum,Finset.sum_range_succ',pow_zero,one_apply_eq_self,
        kill _ (u 0).property,add_zero,map_zero] at ez
      refine Eq.trans (Finset.sum_congr rfl ?_) ez
      intro i _
      rw [raisePower H E F hf ef _ (kill _ (u (i+1)).property),weight _ (u (i+1)).property]
      simp only [y,c,Submodule.coe_smul_of_tower,map_smul,map_sub]
      module
    have tail (i : ℕ) (hi : i < k) : u (i+1) = 0 := by
      have hy : c i • u (i+1) = 0 := ih (by omega) y zy i hi
      have ne : c i ≠ 0 := mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero i)
        (sub_ne_zero.mpr (by exact_mod_cast (show m ≠ i by omega)))
      exact (smul_eq_zero.mp hy).resolve_left ne
    intro i hi
    cases i with
    | succ i => exact tail i (by omega)
    | zero =>
      rw [Finset.sum_range_succ',Finset.sum_eq_zero (fun i h => by
        rw [tail i (Finset.mem_range.mp h),Submodule.coe_zero,map_zero]),zero_add,
        pow_zero,one_apply_eq_self] at z
      exact Subtype.ext z

include hf ef in
/-- ring.lie.sl2-reducible.proof, step 4. Group the coefficients of a basis
of W by level. Raising a kernel vector leaves a shorter relation, ultimately
a relation at the top. Equality of dimensions gives surjectivity. -/
theorem direct [FiniteDimensional ℂ V] (m : ℕ) (W : Submodule ℂ V)
    (kill : ∀ x ∈ W, E x = 0) (weight : ∀ x ∈ W, H x = (m:ℂ) • x)
    (dim : finrank ℂ V = (m+1)*finrank ℂ W) :
    ∃ d : (Fin (m+1) → W) ≃ₗ[ℂ] V, ∀ u, d u = ∑ i : Fin (m+1), (F^i.val) (u i : V) := by
  let T : (Fin (m+1) → W) →ₗ[ℂ] V :=
    { toFun := fun u => ∑ i : Fin (m+1), (F^i.val) (u i : V)
      map_add' := by intros; simp [Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum] }
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    let x := fun i : ℕ => if h : i < m+1 then u ⟨i,h⟩ else 0
    have z : ∑ i ∈ Finset.range (m+1), (F^i) (x i : V) = 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      simp only [x,dite_eq_left (Fin.isLt _),Fin.eta]
      exact hu
    funext i
    simpa only [x,dite_eq_left i.isLt,Fin.eta,Pi.zero_apply] using kernel H E F hf ef m W kill weight _ le_rfl x z i.val i.isLt
  have eq : finrank ℂ (Fin (m+1) → W) = finrank ℂ V := by simp [dim,Module.finrank_pi_fintype]
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp inj
  exact ⟨LinearEquiv.ofBijective T ⟨inj,sur⟩,fun _ => rfl⟩

end Arche.Lessons.LieAlgebras.Sl2Reducible
