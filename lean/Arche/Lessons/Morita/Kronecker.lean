import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic

/-! Representations of the Kronecker quiver: pairs of linear maps between the same two spaces. -/

namespace Arche.Lessons.Morita.Kronecker

open Module Polynomial

/-! ### The quiver -/

/-- The form `∑ d_v² - ∑ d_{s(a)} d_{t(a)}` of the quiver with the vertices `0, 1` and two arrows
from `0` to `1`. -/
def form (d : Fin 2 → ℤ) : ℤ := ∑ v, d v ^ 2 - ∑ _a : Fin 2, d 0 * d 1

lemma form_eq (x y : ℤ) : form ![x, y] = x ^ 2 + y ^ 2 - 2 * x * y ∧ form ![x, y] = (x - y) ^ 2 := by
  constructor <;> simp [form] <;> ring

section Pairs
variable {K V W V' W' : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
  [Module K W] [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']

/-- Two pairs are isomorphic if `A' = P A Q⁻¹` and `B' = P B Q⁻¹` with the same `P` and `Q`. -/
def Iso (A B : V →ₗ[K] W) (A' B' : V' →ₗ[K] W') : Prop :=
  ∃ (P : W ≃ₗ[K] W') (Q : V ≃ₗ[K] V'), A' = P ∘ₗ A ∘ₗ Q.symm ∧ B' = P ∘ₗ B ∘ₗ Q.symm

/-- Subspaces `U ⊆ V₁` and `U' ⊆ V₂` form a subrepresentation. -/
def Sub (A B : V →ₗ[K] W) (U : Submodule K V) (U' : Submodule K W) : Prop :=
  (∀ x ∈ U, A x ∈ U') ∧ ∀ x ∈ U, B x ∈ U'

/-- A representation is indecomposable if it is not `0`, and in every decomposition into a direct
sum of two subrepresentations one of them is `0`. -/
def Indecomposable (A B : V →ₗ[K] W) : Prop :=
  (Nontrivial V ∨ Nontrivial W) ∧ ∀ (U₁ U₂ : Submodule K V) (U₁' U₂' : Submodule K W),
    IsCompl U₁ U₂ → IsCompl U₁' U₂' → Sub A B U₁ U₁' → Sub A B U₂ U₂' →
    (U₁ = ⊥ ∧ U₁' = ⊥) ∨ (U₂ = ⊥ ∧ U₂' = ⊥)

lemma Indecomposable.swap {A B : V →ₗ[K] W} (h : Indecomposable A B) : Indecomposable B A :=
  ⟨h.1, fun U₁ U₂ U₁' U₂' h1 h2 h3 h4 => h.2 U₁ U₂ U₁' U₂' h1 h2 h3.symm h4.symm⟩

/-- The projection onto `S` along `T`. -/
noncomputable abbrev proj {X : Type*} [AddCommGroup X] [Module K X] {S T : Submodule K X}
    (h : IsCompl S T) : X →ₗ[K] X := S.projection T h

lemma proj_left {X : Type*} [AddCommGroup X] [Module K X] {S T : Submodule K X}
    (h : IsCompl S T) {x : X} (hx : x ∈ S) : proj h x = x :=
  Submodule.projection_apply_of_mem_left h hx

lemma proj_right {X : Type*} [AddCommGroup X] [Module K X] {S T : Submodule K X}
    (h : IsCompl S T) {x : X} (hx : x ∈ T) : proj h x = 0 :=
  (Submodule.projection_apply_eq_zero_iff h).2 hx

lemma proj_idem {X : Type*} [AddCommGroup X] [Module K X] {S T : Submodule K X}
    (h : IsCompl S T) : proj h ∘ₗ proj h = proj h := Submodule.isIdempotentElem_projection h

lemma proj_zero {X : Type*} [AddCommGroup X] [Module K X] {S T : Submodule K X}
    (h : IsCompl S T) (h0 : proj h = 0) : S = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx => by
  rw [← proj_left h hx, h0, LinearMap.zero_apply]

lemma proj_one {X : Type*} [AddCommGroup X] [Module K X] {S T : Submodule K X}
    (h : IsCompl S T) (h1 : proj h = LinearMap.id) : T = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun x hx => by
    have := proj_right h hx
    rwa [h1] at this

/-- A decomposition gives a projection `(Q, P)` that is an endomorphism. -/
lemma indecomposable_of_projections {A B : V →ₗ[K] W} (hV : Nontrivial V ∨ Nontrivial W)
    (h : ∀ (Q : V →ₗ[K] V) (P : W →ₗ[K] W), Q ∘ₗ Q = Q → P ∘ₗ P = P → P ∘ₗ A = A ∘ₗ Q →
      P ∘ₗ B = B ∘ₗ Q → (Q = 0 ∧ P = 0) ∨ (Q = LinearMap.id ∧ P = LinearMap.id)) :
    Indecomposable A B := by
  refine ⟨hV, fun U₁ U₂ U₁' U₂' hU hU' h₁ h₂ => ?_⟩
  have comm (C : V →ₗ[K] W) (c₁ : ∀ x ∈ U₁, C x ∈ U₁') (c₂ : ∀ x ∈ U₂, C x ∈ U₂') :
      proj hU' ∘ₗ C = C ∘ₗ proj hU := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hU.sup_eq_top ▸ Submodule.mem_top (x := x))
    simp only [LinearMap.comp_apply, map_add]
    rw [proj_left hU hy, proj_right hU hz, proj_left hU' (c₁ y hy), proj_right hU' (c₂ z hz),
      map_zero]
  rcases h _ _ (proj_idem hU) (proj_idem hU') (comm A h₁.1 h₂.1) (comm B h₁.2 h₂.2) with ⟨a, b⟩ | ⟨a, b⟩
  · exact .inl ⟨proj_zero hU a, proj_zero hU' b⟩
  · exact .inr ⟨proj_one hU a, proj_one hU' b⟩

end Pairs

/-! ### Dimension vector `(1, 1)` -/

section One
variable (K : Type*) [Field K]

/-- The number `a` as a linear map `K → K`. -/
abbrev num (a : K) : K →ₗ[K] K := a • LinearMap.id

variable {K}

/-- If both numbers are `0`, the representation is a sum of two smaller ones. -/
lemma zero_decomposable : ¬ Indecomposable (num K 0) (num K 0) := fun h => by
  have hs (U U' : Submodule K K) : Sub (num K 0) (num K 0) U U' :=
    ⟨fun x _ => by simp, fun x _ => by simp⟩
  rcases h.2 ⊤ ⊥ ⊥ ⊤ isCompl_top_bot isCompl_bot_top (hs _ _) (hs _ _) with h | h
  · exact top_ne_bot h.1
  · exact top_ne_bot h.2

/-- Otherwise it is indecomposable: a decomposition would have a summand of dimension vector
`(1, 0)` and one of `(0, 1)`, and then both maps would be `0`. -/
lemma one_indecomposable {a b : K} (h : (a, b) ≠ 0) : Indecomposable (num K a) (num K b) := by
  refine ⟨.inl inferInstance, fun U₁ U₂ U₁' U₂' hU hU' h₁ h₂ => ?_⟩
  have key (S : Sub (num K a) (num K b) ⊤ ⊥) : False := h (by
    have h1 : a * 1 = 0 := (Submodule.mem_bot K).1 (S.1 1 Submodule.mem_top)
    have h2 : b * 1 = 0 := (Submodule.mem_bot K).1 (S.2 1 Submodule.mem_top)
    rw [mul_one] at h1 h2
    rw [h1, h2]; rfl)
  have other {S T : Submodule K K} (hS : IsCompl S T) : (S = ⊥ ∧ T = ⊤) ∨ (S = ⊤ ∧ T = ⊥) := by
    rcases eq_bot_or_eq_top S with rfl | rfl
    · exact .inl ⟨rfl, by simpa using hS.sup_eq_top⟩
    · exact .inr ⟨rfl, by simpa using hS.inf_eq_bot⟩
  rcases other hU with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases other hU' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact (key h₂).elim
  · exact (key h₁).elim
  · exact .inr ⟨rfl, rfl⟩

/-- Two pairs are isomorphic exactly if one is a multiple of the other by a nonzero number. -/
lemma one_iso (a b a' b' : K) : Iso (num K a) (num K b) (num K a') (num K b') ↔
    ∃ c : K, c ≠ 0 ∧ a' = c * a ∧ b' = c * b := by
  constructor
  · rintro ⟨P, Q, h1, h2⟩
    have hP (x : K) : P x = x * P 1 := by simpa using P.map_smul x 1
    refine ⟨Q.symm 1 * P 1, mul_ne_zero (by simp) (by simp), ?_, ?_⟩
    · have := LinearMap.congr_fun h1 1
      simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one,
        LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at this
      rw [this, hP]; ring
    · have := LinearMap.congr_fun h2 1
      simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one,
        LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at this
      rw [this, hP]; ring
  · rintro ⟨c, hc, rfl, rfl⟩
    refine ⟨LinearEquiv.smulOfNeZero K K c hc, LinearEquiv.refl K K, ?_, ?_⟩ <;>
    · ext; simp

/-- Every representation with the dimension vector `(1, 1)` is given by two numbers. -/
lemma one_all {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (hV : finrank K V = 1) (hW : finrank K W = 1) (A B : V →ₗ[K] W) :
    ∃ a b : K, Iso A B (num K a) (num K b) := by
  have := FiniteDimensional.of_finrank_pos (K := K) (V := V) (by omega)
  have := FiniteDimensional.of_finrank_pos (K := K) (V := W) (by omega)
  let Q : V ≃ₗ[K] K := LinearEquiv.ofFinrankEq V K (hV.trans (finrank_self K).symm)
  let P : W ≃ₗ[K] K := LinearEquiv.ofFinrankEq W K (hW.trans (finrank_self K).symm)
  exact ⟨P (A (Q.symm 1)), P (B (Q.symm 1)), P, Q, by ext; simp, by ext; simp⟩

variable (K)

/-- The pairs of numbers that are indecomposable, up to isomorphism. -/
def Classes : Type _ := Quot fun v w : {v : K × K // Indecomposable (num K v.1) (num K v.2)} =>
  Iso (num K v.1.1) (num K v.1.2) (num K w.1.1) (num K w.1.2)

variable {K}

lemma ne_zero_of {v : K × K} (h : Indecomposable (num K v.1) (num K v.2)) : v ≠ 0 := by
  rintro rfl; exact zero_decomposable h

lemma iso_iff_point {v w : K × K} (hv : v ≠ 0) (hw : w ≠ 0) :
    Iso (num K v.1) (num K v.2) (num K w.1) (num K w.2) ↔
      Projectivization.mk K v hv = Projectivization.mk K w hw := by
  rw [one_iso, eq_comm, Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨c, -, h1, h2⟩; exact ⟨c, Prod.ext h1.symm h2.symm⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, fun h => hw (by rw [h, zero_smul]), rfl, rfl⟩

variable (K) in
/-- The indecomposable representations with the dimension vector `(1, 1)` correspond to the points
`(A : B)` of the projective line. -/
noncomputable def points : Classes K ≃ Projectivization K (K × K) :=
  Equiv.ofBijective
    (Quot.lift (fun v => Projectivization.mk K v.1 (ne_zero_of v.2))
      fun _ _ h => (iso_iff_point _ _).1 h)
    ⟨by
      rintro ⟨v⟩ ⟨w⟩ h
      exact Quot.sound ((iso_iff_point (ne_zero_of v.2) (ne_zero_of w.2)).2 h),
     fun p => by
      induction p using Projectivization.ind with | h v hv => ?_
      exact ⟨Quot.mk _ ⟨v, one_indecomposable hv⟩, rfl⟩⟩

variable (K) in
lemma infinite_classes [Infinite K] : Infinite (Classes K) := by
  have h0 (x : K) : ((1, x) : K × K) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  have : Infinite (Projectivization K (K × K)) :=
    Infinite.of_injective (fun x : K => Projectivization.mk K (1, x) (h0 x)) fun x y h => by
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ (h0 x) (h0 y)).1 h
      have h1 : c * 1 = 1 := congrArg Prod.fst hc
      have h2 : c * y = x := congrArg Prod.snd hc
      rw [mul_one] at h1; rw [← h2, h1, one_mul]
  exact (points K).infinite_iff.2 this

variable (K) in
lemma card_classes [Finite K] : Nat.card (Classes K) = Nat.card K + 1 := by
  rw [Nat.card_congr (points K), Projectivization.card_of_finrank_two K (K × K) (by simp)]

end One

/-! ### Dimension vector `(n, n)` -/

section Jordan
variable (K : Type*) [Field K] (n : ℕ)

/-- `N = J_n(0)`, which takes the basis vector `e_{i+1}` to `e_i`. -/
def N : End K (Fin n → K) where
  toFun v i := if h : i.1 + 1 < n then v ⟨i.1 + 1, h⟩ else 0
  map_add' v w := funext fun i => by dsimp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c v := funext fun i => by
    dsimp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

/-- `J_n(λ) = λ + N`. -/
def J (l : K) : End K (Fin n → K) := algebraMap K _ l + N K n

variable {K n}

lemma N_apply (v : Fin n → K) (i : Fin n) :
    N K n v i = if h : i.1 + 1 < n then v ⟨i.1 + 1, h⟩ else 0 := rfl

lemma J_apply (l : K) (v : Fin n → K) (i : Fin n) :
    J K n l v i = l * v i + if h : i.1 + 1 < n then v ⟨i.1 + 1, h⟩ else 0 := rfl

/-- `J_n(λ)` is the Jordan block with `λ` on the diagonal and `1` next to it. -/
lemma J_matrix (l : K) (i j : Fin n) : LinearMap.toMatrix' (J K n l) i j =
    if i = j then l else if j.1 = i.1 + 1 then 1 else 0 := by
  have h : LinearMap.toMatrix' (J K n l) i j = J K n l (Pi.single j 1) i := by
    simp [LinearMap.toMatrix'_apply]
  rw [h, J_apply]
  by_cases hij : i = j
  · subst hij
    simp [Fin.ext_iff]
  · by_cases hi : i.1 + 1 < n
    · simp [Pi.single_apply, Fin.ext_iff, hij, hi, eq_comm]
    · have : j.1 ≠ i.1 + 1 := fun h => hi (h ▸ j.2)
      simp [hij, hi, this]

lemma N_pow (k : ℕ) (v : Fin n → K) (i : Fin n) :
    (N K n ^ k) v i = if h : i.1 + k < n then v ⟨i.1 + k, h⟩ else 0 := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, N_apply]
    by_cases h : i.1 + 1 < n
    · rw [dite_eq_left h, ih]
      simp only [show i.1 + 1 + k = i.1 + (k + 1) by ring]
    · rw [dite_eq_right h, dite_eq_right (by omega)]

/-- `N^n = 0`. -/
lemma N_nilpotent : N K n ^ n = 0 := by
  refine LinearMap.ext fun v => funext fun i => ?_
  rw [N_pow, dite_eq_right (by omega)]; rfl

/-- An endomorphism that commutes with `N` is a polynomial in `N`. -/
lemma polynomial_in_N [NeZero n] {P : End K (Fin n → K)} (h : P * N K n = N K n * P) :
    ∃ p : K[X], P = aeval (N K n) p := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  let e : Fin n → K := Pi.single ⟨n - 1, by omega⟩ 1
  -- the last basis vector generates everything
  have gen (v : Fin n → K) : ∃ g : K[X], v = aeval (N K n) g e := by
    refine ⟨∑ i : Fin n, C (v i) * X ^ (n - 1 - i.1), funext fun j => ?_⟩
    have hN (i : Fin n) : (N K n ^ (n - 1 - i.1)) e j = if i = j then 1 else 0 := by
      rw [N_pow]
      by_cases hij : i = j
      · subst hij
        have h1 : i.1 + (n - 1 - i.1) = n - 1 := by omega
        rw [dite_eq_left (by omega), ite_eq_left rfl]
        simp only [h1]; exact Pi.single_eq_same _ _
      · rw [ite_eq_right hij]
        split_ifs with h1
        · refine Pi.single_eq_of_ne (fun h2 => hij (Fin.ext ?_)) _
          have := congrArg Fin.val h2
          dsimp only at this; omega
        · rfl
    simp [LinearMap.sum_apply, Finset.sum_apply, hN]
  obtain ⟨p, hp⟩ := gen (P e)
  refine ⟨p, LinearMap.ext fun v => ?_⟩
  obtain ⟨g, rfl⟩ := gen v
  have hc : Commute P (aeval (N K n) g) := by
    induction g using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add]; exact hf.add_right hg
    | monomial k a =>
      rw [aeval_monomial]
      exact (Algebra.commute_algebraMap_right a P).mul_right ((show Commute P (N K n) from h).pow_right k)
  rw [← mul_apply_eq_comp, hc.eq, mul_apply_eq_comp, hp, ← mul_apply_eq_comp,
    ← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_comm]

lemma scalar_nilpotent [NeZero n] {a : K} (h : IsNilpotent (algebraMap K (End K (Fin n → K)) a)) :
    a = 0 := by
  obtain ⟨k, hk⟩ := h
  rw [← map_pow] at hk
  have h1 := congrFun (LinearMap.congr_fun hk (fun _ => 1)) (0 : Fin n)
  have h2 : a ^ k * 1 = 0 := h1
  exact eq_zero_of_pow_eq_zero ((mul_one _).symm.trans h2)

/-- A polynomial in `N` with the constant coefficient `0` is nilpotent. -/
lemma no_constant {p : K[X]} (h : p.coeff 0 = 0) : aeval (N K n) p ^ n = 0 := by
  obtain ⟨q, rfl⟩ := X_dvd_iff.2 h
  rw [← map_pow, mul_pow, map_mul, map_pow, aeval_X, N_nilpotent, zero_mul]

/-- A projection that is a polynomial in `N` is `0` or `1`. -/
lemma projection_trivial [NeZero n] {P : End K (Fin n → K)} (h : P * N K n = N K n * P)
    (hP : P * P = P) : P = 0 ∨ P = 1 := by
  obtain ⟨p, rfl⟩ := polynomial_in_N h
  -- a power of an idempotent is the idempotent
  have small {q : K[X]} (hq : aeval (N K n) q * aeval (N K n) q = aeval (N K n) q)
      (h0 : q.coeff 0 = 0) : aeval (N K n) q = 0 := by
    rw [← IsIdempotentElem.pow_eq hq (NeZero.ne n), no_constant h0]
  -- the constant coefficient satisfies `c² = c`
  have hc : p.coeff 0 * p.coeff 0 - p.coeff 0 = 0 := by
    refine scalar_nilpotent (n := n) ⟨n, ?_⟩
    have h1 := no_constant (n := n) (p := C (p.coeff 0 * p.coeff 0 - p.coeff 0) - (p * p - p))
      (by simp [mul_coeff_zero])
    rwa [map_sub, map_sub (aeval (N K n)) (p * p), map_mul, hP, sub_self, sub_zero, aeval_C] at h1
  have hc' : p.coeff 0 * (p.coeff 0 - 1) = 0 := by linear_combination hc
  rcases mul_eq_zero.1 hc' with h0 | h1
  · exact .inl (small hP h0)
  · refine .inr (sub_eq_zero.1 ?_).symm
    have h2 := small (q := 1 - p) (by
      rw [map_sub, map_one, mul_sub, sub_mul, sub_mul, hP]; simp) (by
      rw [coeff_sub, coeff_one, ite_eq_left rfl]; linear_combination -h1)
    rwa [map_sub, map_one] at h2

lemma commutes_N {P : End K (Fin n → K)} (l : K) (h : P * J K n l = J K n l * P) :
    P * N K n = N K n * P := by
  rw [J, mul_add, add_mul, (Algebra.commutes l P)] at h
  exact add_left_cancel h

/-- `R_n(λ)`, with `A = 1` and `B = J_n(λ)`, is indecomposable. -/
theorem R_indecomposable [NeZero n] (l : K) :
    Indecomposable (LinearMap.id : (Fin n → K) →ₗ[K] _) (J K n l) := by
  refine indecomposable_of_projections (.inl inferInstance) fun Q P _ hP hA hB => ?_
  have hPQ : P = Q := hA
  subst hPQ
  exact (projection_trivial (commutes_N l hB) hP).imp (fun h => ⟨h, h⟩) fun h => ⟨h, h⟩

/-- An isomorphism `R_n(λ) ≅ R_n(μ)` gives `P J_n(λ) P⁻¹ = J_n(μ)`, so `λ = μ`. -/
theorem R_iso [NeZero n] {l m : K} (h : Iso (LinearMap.id : (Fin n → K) →ₗ[K] _) (J K n l)
    (LinearMap.id : (Fin n → K) →ₗ[K] _) (J K n m)) : l = m := by
  obtain ⟨P, Q, h1, h2⟩ := h
  have hPQ (x : Fin n → K) : P x = Q x := by simpa using (LinearMap.congr_fun h1 (Q x)).symm
  -- `P J_n(λ) = J_n(μ) P`
  have h3 : P.toLinearMap * J K n l = J K n m * P.toLinearMap := LinearMap.ext fun x => by
    have := LinearMap.congr_fun h2 (Q x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] at this
    simp only [mul_apply_eq_comp, LinearEquiv.coe_toLinearMap, hPQ x, this]
  -- so `J_n(λ) - μ` is similar to `N`
  have h4 : P.toLinearMap * (J K n l - algebraMap K _ m) = N K n * P.toLinearMap := by
    rw [mul_sub, h3, J, add_mul, Algebra.commutes m P.toLinearMap, add_sub_cancel_left]
  have h5 (k : ℕ) : P.toLinearMap * (J K n l - algebraMap K _ m) ^ k =
      N K n ^ k * P.toLinearMap := (show SemiconjBy _ _ _ from h4).pow_right k
  have h6 : (algebraMap K (End K (Fin n → K)) (l - m) + N K n) ^ n = 0 := by
    have : algebraMap K (End K (Fin n → K)) (l - m) + N K n = J K n l - algebraMap K _ m := by
      rw [map_sub, J]; abel
    rw [this]
    refine LinearMap.ext fun x => P.injective ?_
    have := LinearMap.congr_fun (h5 n) x
    rw [N_nilpotent, zero_mul] at this
    simpa using this
  have hc : Commute (algebraMap K (End K (Fin n → K)) (l - m) + N K n) (N K n) :=
    (show Commute _ _ from Algebra.commutes (l - m) (N K n)).add_left (Commute.refl _)
  have h7 := hc.isNilpotent_sub ⟨n, h6⟩ ⟨n, N_nilpotent⟩
  rw [add_sub_cancel_right] at h7
  exact sub_eq_zero.1 (scalar_nilpotent h7)

/-- The missing point: `R_n(∞)`, with `A = J_n(0)` and `B = 1`, is indecomposable and not isomorphic
to any `R_n(λ)`. -/
theorem R_infinity [NeZero n] : Indecomposable (J K n 0) (LinearMap.id : (Fin n → K) →ₗ[K] _) ∧
    ∀ l, ¬ Iso (LinearMap.id : (Fin n → K) →ₗ[K] _) (J K n l) (J K n 0) LinearMap.id := by
  refine ⟨(R_indecomposable 0).swap, fun l ⟨P, Q, h1, _⟩ => ?_⟩
  have hJ : J K n 0 = N K n := by rw [J, map_zero, zero_add]
  have hinj : Function.Injective (N K n) := by
    rw [← hJ, h1]
    exact P.injective.comp Q.symm.injective
  have h2 : Function.Injective (N K n ^ n) := by
    rw [FunLike.coe_pow_eq_iterate]; exact hinj.iterate n
  rw [N_nilpotent] at h2
  obtain ⟨x, hx⟩ := exists_ne (0 : Fin n → K)
  exact hx (h2 (by simp))

end Jordan

/-! ### The other ones -/

section Others
variable (K : Type*) [Field K] (n : ℕ)

/-- The matrix of `x ↦ (x, 0)`. -/
def first : Matrix (Fin (n + 1)) (Fin n) K := Matrix.of fun i j => if i = j.castSucc then 1 else 0

/-- The matrix of `x ↦ (0, x)`. -/
def second : Matrix (Fin (n + 1)) (Fin n) K := Matrix.of fun i j => if i = j.succ then 1 else 0

/-- The maps of `P_n`. -/
lemma P_maps (x : Fin n → K) :
    (first K n).mulVec x = Fin.snoc (α := fun _ => K) x 0 ∧
    (second K n).mulVec x = Fin.cons (α := fun _ => K) 0 x := by
  constructor <;> funext i
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [first, Matrix.mulVec, dotProduct, (Fin.castSucc_lt_last _).ne']
    · simp [first, Matrix.mulVec, dotProduct]
  · refine Fin.cases ?_ (fun i => ?_) i
    · simp [second, Matrix.mulVec, dotProduct, (Fin.succ_ne_zero _).symm]
    · simp [second, Matrix.mulVec, dotProduct]

/-- The maps of `I_n`, with the transposed matrices: they drop the last or the first entry. -/
lemma I_maps (x : Fin (n + 1) → K) :
    (first K n).transpose.mulVec x = (fun i => x i.castSucc) ∧
    (second K n).transpose.mulVec x = fun i => x i.succ := by
  constructor <;> funext i <;> simp [first, second, Matrix.mulVec, dotProduct]

end Others

/-- The dimension vectors `d ≥ 0` with `q(d) = 1` are those of the `P_n` and the `I_n`, and those with
`q(d) = 0` are the `(n, n)`. -/
lemma form_values (x y : ℕ) :
    (form ![(x : ℤ), y] = 1 ↔ ∃ n, (x = n ∧ y = n + 1) ∨ (x = n + 1 ∧ y = n)) ∧
    (form ![(x : ℤ), y] = 0 ↔ x = y) := by
  have h1 (a : ℤ) : a ^ 2 = 1 ↔ a = 1 ∨ a = -1 := by
    simp
  rw [(form_eq _ _).2, h1, sq_eq_zero_iff]
  refine ⟨⟨fun h => ⟨min x y, by omega⟩, fun ⟨n, h⟩ => by omega⟩, by omega⟩

/-- `ring.quivers.eg-kronecker`. The classification at the end of the atom is quoted there and is
not part of the certificate. -/
theorem kronecker (K : Type*) [Field K] :
    -- the quiver
    ((∀ x y : ℤ, form ![x, y] = x ^ 2 + y ^ 2 - 2 * x * y ∧ form ![x, y] = (x - y) ^ 2) ∧
      form ![1, 1] = 0) ∧
    -- dimension vector `(1, 1)`
    (∀ a b : K, Indecomposable (num K a) (num K b) ↔ (a, b) ≠ 0) ∧
    (∀ a b a' b' : K, Iso (num K a) (num K b) (num K a') (num K b') ↔
      ∃ c : K, c ≠ 0 ∧ a' = c * a ∧ b' = c * b) ∧
    (∀ (V W : Type*) [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W],
      finrank K V = 1 → finrank K W = 1 → ∀ A B : V →ₗ[K] W,
        ∃ a b : K, Iso A B (num K a) (num K b)) ∧
    (∃ e : Classes K ≃ Projectivization K (K × K), ∀ v, e (Quot.mk _ v) =
      Projectivization.mk K v.1 (ne_zero_of v.2)) ∧
    (Infinite K → Infinite (Classes K)) ∧
    (Finite K → Nat.card (Classes K) = Nat.card K + 1) ∧
    -- dimension vector `(n, n)`
    (∀ (n : ℕ) [NeZero n],
      (∀ (l : K) (i j : Fin n), LinearMap.toMatrix' (J K n l) i j =
        if i = j then l else if j.1 = i.1 + 1 then 1 else 0) ∧
      (∀ l : K, Indecomposable (LinearMap.id : (Fin n → K) →ₗ[K] _) (J K n l)) ∧
      (∀ l m : K, Iso (LinearMap.id : (Fin n → K) →ₗ[K] _) (J K n l)
        (LinearMap.id : (Fin n → K) →ₗ[K] _) (J K n m) → l = m) ∧
      Indecomposable (J K n 0) (LinearMap.id : (Fin n → K) →ₗ[K] _) ∧
      ∀ l, ¬ Iso (LinearMap.id : (Fin n → K) →ₗ[K] _) (J K n l) (J K n 0) LinearMap.id) ∧
    -- the maps of `P_n` and `I_n` and the dimension vectors
    (∀ (n : ℕ) (x : Fin n → K),
      (first K n).mulVec x = Fin.snoc (α := fun _ => K) x 0 ∧
      (second K n).mulVec x = Fin.cons (α := fun _ => K) 0 x) ∧
    (∀ (n : ℕ) (x : Fin (n + 1) → K),
      (first K n).transpose.mulVec x = (fun i => x i.castSucc) ∧
      (second K n).transpose.mulVec x = fun i => x i.succ) ∧
    ∀ x y : ℕ,
      (form ![(x : ℤ), y] = 1 ↔ ∃ n, (x = n ∧ y = n + 1) ∨ (x = n + 1 ∧ y = n)) ∧
      (form ![(x : ℤ), y] = 0 ↔ x = y) :=
  ⟨⟨form_eq, by rw [(form_eq 1 1).2]; rfl⟩,
    fun _ _ => ⟨fun h => ne_zero_of (v := (_, _)) h, one_indecomposable⟩, one_iso,
    fun _ _ _ _ _ _ hV hW => one_all hV hW, ⟨points K, fun _ => rfl⟩,
    fun _ => infinite_classes K, fun _ => card_classes K,
    fun _ _ => ⟨J_matrix, R_indecomposable, fun _ _ => R_iso, R_infinity.1, R_infinity.2⟩,
    P_maps K, I_maps K, form_values⟩

end Arche.Lessons.Morita.Kronecker
