import Mathlib

namespace Arche.Lessons.Symmetric.SchurWeyl
open MvPolynomial Matrix Finset
noncomputable section

variable {K I W V : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I]
  [Fintype W] [AddCommGroup V] [Module K V]

-- In tensor coordinates W indexes words in matrix units. Each word
-- has a multiplicity vector d and gives one basis vector b. The
-- argument works for arbitrary vectors b, even if they are dependent.
abbrev Degree (I : Type) := (I × I) →₀ ℕ
variable (d : W → Degree I) (b : W → V)

def power (x : I × I → K) : V :=
  ∑ w, eval x (monomial (d w) (1 : K)) • b w

def powers : Submodule K V :=
  Submodule.span K {v | ∃ x : I × I → K,
    (Matrix.of fun i j => x (i,j)).det ≠ 0 ∧ power d b x = v}

def test (f : Module.Dual K V) : MvPolynomial (I × I) K :=
  ∑ w, monomial (d w) (f (b w))

omit [CharZero K] [DecidableEq I] in
lemma evaluate (f : Module.Dual K V) (x : I × I → K) :
    eval x (test d b f) = f (power d b x) := by
  simp [test, power, map_sum, eval_monomial, mul_comm]

lemma dense (P : MvPolynomial (I × I) K)
    (h : ∀ x : I × I → K, (Matrix.of fun i j => x (i,j)).det ≠ 0 →
      eval x P = 0) : P = 0 := by
  have prod : P * (mvPolynomialX I I K).det = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul, map_zero, eval_det_mvPolynomialX]
    by_cases hx : (Matrix.of fun i j => x (i,j)).det = 0
    · rw [hx, mul_zero]
    · rw [h x hx, zero_mul]
  exact (mul_eq_zero.mp prod).resolve_right (det_mvPolynomialX_ne_zero I K)

def orbitSum (a : Degree I) : V := ∑ w with d w = a, b w

omit [CharZero K] [Fintype I] in
lemma coefficient (f : Module.Dual K V) (a : Degree I) :
    (test d b f).coeff a = f (orbitSum d b a) := by
  simp [test, apply_ite f, coeff_monomial, orbitSum, map_sum, sum_filter]

/-- grp.symmetric.schur-weyl.proof, step 2. Every sum of vectors
of a fixed multiplicity is in the span of evaluations at invertible
matrices, by testing linear forms and extracting a coefficient. -/
theorem orbit_mem (a : Degree I) : orbitSum d b a ∈ powers (K := K) d b := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro f hf
  have zero : test d b f = 0 := by
    apply dense
    intro x hx
    rw [evaluate]
    exact ((Submodule.mem_dualAnnihilator f).mp hf) _ (Submodule.subset_span ⟨x,hx,rfl⟩)
  rw [← coefficient, zero]
  simp

/-- grp.symmetric.schur-weyl.proof, step 2. All combinations with
coefficients constant on multiplicity classes belong to that span. -/
theorem symmetric_mem (c : Degree I → K) :
    (∑ w, c (d w) • b w) ∈ powers (K := K) d b := by
  have regroup : ∑ a ∈ univ.image d, c a • orbitSum d b a =
      ∑ w, c (d w) • b w := by
    simp only [orbitSum, Finset.smul_sum, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro w hw
    simp
  rw [← regroup]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (orbit_mem d b a)

open Equiv
variable {n : ℕ}
abbrev Word (n : ℕ) (I : Type) := Fin n → I
abbrev Mat (n : ℕ) (I K : Type) := Matrix (Word n I) (Word n I) K

def place (s : Perm (Fin n)) : Perm (Word n I) where
  toFun u := u ∘ s
  invFun u := u ∘ s.symm
  left_inv u := by ext; simp
  right_inv u := by ext; simp

def rho : Perm (Fin n) →* Mat n I K where
  toFun s := (place s).permMatrix K
  map_one' := permMatrix_one
  map_mul' s t := permMatrix_mul (place t) (place s)

def deg (p : Word n I × Word n I) : Degree I :=
  ∑ i, Finsupp.single (p.1 i,p.2 i) 1

omit [CharZero K] [Fintype I] [DecidableEq I] in
lemma sameDegree (p q : Word n I × Word n I) (h : deg p = deg q) :
    ∃ s : Perm (Fin n), p.1 ∘ s = q.1 ∧ p.2 ∘ s = q.2 := by
  classical
  let f (z : Word n I × Word n I) (i : Fin n) := (z.1 i,z.2 i)
  have count (z : Word n I × Word n I) (a : I × I) :
      Fintype.card {i // f z i = a} = deg z a := by
    simp [Fintype.card_subtype, deg, Finsupp.finsetSum_apply,
      Finsupp.single_apply, f, Finset.sum_boole]
  let e (a) := Fintype.equivOfCardEq ((count q a).trans (h ▸ (count p a).symm))
  let s := (Equiv.sigmaFiberEquiv (f q)).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv (f p)))
  have eq (i) : f p (s i) = f q i := (e (f q i) ⟨i,rfl⟩).property
  exact ⟨s,funext fun i => congrArg Prod.fst (eq i),funext fun i => congrArg Prod.snd (eq i)⟩

omit [CharZero K] in
lemma invariant (M : Mat n I K) (s : Perm (Fin n)) :
    Commute M (rho s) ↔ ∀ u v, M (u ∘ s) (v ∘ s) = M u v := by
  change M * (place s).toPEquiv.toMatrix = (place s).toPEquiv.toMatrix * M ↔ _
  rw [PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul]
  constructor
  · intro h u v
    simpa [place, Function.comp_def] using (congrArg (fun A : Mat n I K => A u (v ∘ s)) h).symm
  · intro h
    ext u v
    simpa [place, Function.comp_def] using (h u (v ∘ s.symm)).symm

def unitVec (p : Word n I × Word n I) : Mat n I K := Matrix.single p.1 p.2 1

omit [CharZero K] in
lemma expand (c : Word n I × Word n I → K) (u v : Word n I) :
    (∑ p, c p • unitVec p) u v = c (u,v) := by
  simp [Matrix.sum_apply, unitVec, Matrix.single, Fintype.sum_prod_type, ite_and]

def tensor (n : ℕ) (x : I × I → K) : Mat n I K :=
  Matrix.of fun u v => ∏ i, x (u i,v i)

omit [CharZero K] in
lemma tensor_eq (x : I × I → K) :
    tensor n x = power deg unitVec x := by
  ext u v
  rw [power, expand]
  simp [deg, monomial_sum_one, ← X_pow_eq_monomial, tensor]

def A (n : ℕ) (I K : Type) [Field K] [DecidableEq I] [Fintype I] :=
  Submodule.span K (Set.range (rho (n := n) (I := I) (K := K)))

def B (n : ℕ) (I K : Type) [Field K] [DecidableEq I] [Fintype I] :=
  Submodule.span K {M : Mat n I K | ∃ x : I × I → K,
    (Matrix.of fun i j => x (i,j)).det ≠ 0 ∧ tensor n x = M}

omit [CharZero K] in
lemma commuteSpan {J : Type} [Fintype J] [DecidableEq J] (S : Set (Matrix J J K))
    (M : Matrix J J K) :
    (∀ T ∈ Submodule.span K S, Commute M T) ↔ ∀ T ∈ S, Commute M T := by
  constructor
  · exact fun h T ht => h T (Submodule.subset_span ht)
  · intro h T ht
    induction ht using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => exact Commute.zero_right _
    | add x y _ _ hx hy => exact hx.add_right hy
    | smul a x _ hx => exact hx.smul_right a

/-- grp.symmetric.schur-weyl.proof, steps 1 and 2, in the tensor
basis. Commuting matrices are constant on simultaneous place orbits. -/
theorem first (M : Mat n I K) :
    (∀ T ∈ A n I K, Commute M T) ↔ M ∈ B n I K := by
  classical
  rw [A, commuteSpan]
  constructor
  · intro h
    have eq (p q : Word n I × Word n I) (he : deg p = deg q) :
        M p.1 p.2 = M q.1 q.2 := by
      obtain ⟨s,hs,ht⟩ := sameDegree p q he
      rw [← hs, ← ht]
      exact ((invariant M s).mp (h _ ⟨s,rfl⟩) _ _).symm
    let c (a : Degree I) := if ha : ∃ p : Word n I × Word n I, deg p = a then
      M ha.choose.1 ha.choose.2 else 0
    have rep : M = ∑ p : Word n I × Word n I, c (deg p) • unitVec p := by
      ext u v
      rw [expand]
      dsimp [c]
      have ex : ∃ p : Word n I × Word n I, deg p = deg (u,v) := ⟨_,rfl⟩
      rw [dite_eq_left ex]
      exact eq (u,v) _ ex.choose_spec.symm
    rw [rep, B]
    simp_rw [tensor_eq]
    exact symmetric_mem deg unitVec c
  · rintro h _ ⟨s,rfl⟩
    apply Commute.symm
    apply (commuteSpan _ _).mpr _ M h
    rintro _ ⟨x,_,rfl⟩
    apply Commute.symm
    apply (invariant _ s).mpr
    intro u v
    exact Equiv.prod_comp s (fun i => x (u i,v i))

-- Maschke's averaging on the direct sum of copies indexed by
-- columns. Keep the denominator until the final membership test.
local notation "R" => (rho (I := I) (K := K) (n := n))
local notation "D" => Mat n I K

omit [CharZero K] in
lemma projection :
    ∃ P : D →ₗ[K] D, (∀ X, P X ∈ A n I K) ∧
      P 1 = (Fintype.card (Perm (Fin n)) : K) • (1 : D) ∧
      ∀ s X, P (R s * X) = R s * P X := by
  obtain ⟨C,hC⟩ := Submodule.exists_isCompl (A n I K)
  let L := (A n I K).projection C hC
  let P : D →ₗ[K] D :=
    { toFun := fun X => ∑ g, R g⁻¹ * L (R g * X)
      map_add' := by intros; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum] }
  refine ⟨P,?_,?_,?_⟩
  · intro X
    apply Submodule.sum_mem
    intro g _
    have mem : L (R g * X) ∈ A n I K := Submodule.projection_apply_mem hC _
    generalize L (R g * X) = Y at *
    induction mem using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨t,rfl⟩ := hy
      exact Submodule.subset_span ⟨g⁻¹*t,map_mul R _ _⟩
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
  · have fix (g) : L (R g) = R g :=
      Submodule.projection_apply_left hC ⟨_,Submodule.subset_span ⟨g,rfl⟩⟩
    change (∑ g, R g⁻¹ * L (R g * 1)) = _
    simp [fix, ← map_mul, Nat.cast_smul_eq_nsmul]
  · intro s X
    change (∑ g, R g⁻¹ * L (R g * (R s * X))) =
      R s * ∑ g, R g⁻¹ * L (R g * X)
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight s) _ _ fun g => ?_
    simp only [Equiv.coe_mulRight, _root_.mul_inv_rev, ← mul_assoc, ← map_mul,
      mul_inv_cancel, one_mul]

omit [CharZero K] in
lemma blocks (P : D →ₗ[K] D) (X : D) (u k : Word n I) :
    P X u k = ∑ j, ((Matrix.of fun a b => P (Matrix.single b j 1) a k) * X) u j := by
  conv => lhs; rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum, Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  have e : Matrix.single i j (X i j) = X i j • (Matrix.single i j 1 : D) := by
    simp [Matrix.smul_single]
  rw [e,map_smul,Matrix.smul_apply,smul_eq_mul,mul_comm]

/-- grp.symmetric.schur-weyl.proof, step 3. The double centralizer
argument applied to the averaged projection onto the image algebra. -/
theorem second (T : D) : (∀ X ∈ B n I K, Commute T X) ↔ T ∈ A n I K := by
  constructor
  · intro ht
    obtain ⟨P,hP,h1,he⟩ := projection (n := n) (I := I) (K := K)
    let Q (j k : Word n I) : D := Matrix.of fun a b => P (Matrix.single b j 1) a k
    have central (j k) : Commute T (Q j k) := by
      apply ht
      rw [← first, A, commuteSpan]
      rintro _ ⟨s,rfl⟩
      apply (invariant _ s).mpr
      intro u v
      have e : R s * Matrix.single (v ∘ s) j 1 = (Matrix.single v j 1 : D) := by
        change (place s).toPEquiv.toMatrix * _ = _
        rw [PEquiv.toMatrix_toPEquiv_mul]
        ext a b
        change (if (v ∘ s) = (place s) a ∧ j = b then (1 : K) else 0) = _
        simp [show v ∘ s = place s v from rfl, Matrix.single]
      have h := he s (Matrix.single (v ∘ s) j 1)
      rw [e] at h
      change _ = (place s).toPEquiv.toMatrix * _ at h
      rw [PEquiv.toMatrix_toPEquiv_mul] at h
      exact congrArg (fun M : D => M u k) h.symm
    have key : P T = T * P 1 := by
      ext u k
      rw [blocks, Matrix.mul_apply]
      simp_rw [blocks P 1, Matrix.mul_one, Finset.mul_sum]
      rw [Finset.sum_comm (f := fun i j => T u i * Q j k i j)]
      exact sum_congr rfl fun j _ => congrArg (fun M : D => M u j) (central j k).eq.symm
    have mem := hP T
    rw [key,h1,mul_smul_comm,mul_one] at mem
    exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card (Perm (Fin n)) : K) ≠ 0)).mp mem
  · intro ht X hx
    exact ((first X).mpr hx T ht).symm

/-- grp.symmetric.schur-weyl.proof. In a basis indexed by I the
tensor basis is indexed by words. A is the image of the group algebra
and B the span of tensor powers of nonsingular matrices. -/
theorem duality (K I : Type) [Field K] [CharZero K] [Fintype I] [DecidableEq I]
    (n : ℕ) (_hn : 1 ≤ n) :
    (∀ M : Mat n I K, (∀ T ∈ A n I K, Commute M T) ↔ M ∈ B n I K) ∧
    (∀ T : Mat n I K, (∀ M ∈ B n I K, Commute T M) ↔ T ∈ A n I K) :=
  ⟨first, second⟩

end
end Arche.Lessons.Symmetric.SchurWeyl
