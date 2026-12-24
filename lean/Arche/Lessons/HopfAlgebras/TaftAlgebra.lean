import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.FreeAlgebra
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-! # The algebra of Taft: the basis, and the power of a sum

Steps 1 and 2 of ring.hopf.taft.proof. -/

namespace Arche.Lessons.HopfAlgebras.TaftAlgebra

variable {k : Type*} [Field k]

/-- The relations `g^n = 1`, `x^n = 0`, `xg = q gx` between the generators `g` (`false`) and
`x` (`true`). -/
inductive Rel (q : k) (n : ℕ) : FreeAlgebra k Bool → FreeAlgebra k Bool → Prop
  | g_pow : Rel q n (FreeAlgebra.ι k false ^ n) 1
  | x_pow : Rel q n (FreeAlgebra.ι k true ^ n) 0
  | swap : Rel q n (FreeAlgebra.ι k true * FreeAlgebra.ι k false)
      (q • (FreeAlgebra.ι k false * FreeAlgebra.ι k true))

/-- The algebra `T` with the generators `g`, `x` and these relations. -/
def Taft (q : k) (n : ℕ) : Type _ := RingQuot (Rel q n)

variable (q : k) (n : ℕ)

instance : Ring (Taft q n) := inferInstanceAs (Ring (RingQuot (Rel q n)))
instance instAlgebraTaft : Algebra k (Taft q n) := inferInstanceAs (Algebra k (RingQuot (Rel q n)))

/-- The quotient map from the free algebra. -/
def proj : FreeAlgebra k Bool →ₐ[k] Taft q n := RingQuot.mkAlgHom k (Rel q n)

lemma proj_rel {a b : FreeAlgebra k Bool} (h : Rel q n a b) : proj q n a = proj q n b :=
  RingQuot.mkAlgHom_rel k h

/-- The generator `g`. -/
def g : Taft q n := proj q n (FreeAlgebra.ι k false)
/-- The generator `x`. -/
def x : Taft q n := proj q n (FreeAlgebra.ι k true)

lemma g_pow : g q n ^ n = 1 := by
  simpa [g] using proj_rel q n Rel.g_pow

lemma x_pow : x q n ^ n = 0 := by
  simpa [x] using proj_rel q n Rel.x_pow

lemma x_mul_g : x q n * g q n = q • (g q n * x q n) := by
  simpa [g, x] using proj_rel q n Rel.swap

section Universal
variable {q n} {A : Type*} [Ring A] [Algebra k A]

/-- Elements `G`, `X` of an algebra that satisfy the relations define a homomorphism on `T`. -/
def lift (G X : A) (hG : G ^ n = 1) (hX : X ^ n = 0) (hs : X * G = q • (G * X)) :
    Taft q n →ₐ[k] A :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (fun b => cond b X G), by
    rintro _ _ (_ | _ | _) <;> simp [hG, hX, hs]⟩

lemma lift_proj (G X : A) (hG : G ^ n = 1) (hX : X ^ n = 0) (hs : X * G = q • (G * X)) (b : Bool) :
    lift G X hG hX hs (proj q n (FreeAlgebra.ι k b)) = cond b X G := by
  refine (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans ?_
  simp

variable (G X : A) (hG : G ^ n = 1) (hX : X ^ n = 0) (hs : X * G = q • (G * X))

@[simp] lemma lift_g : lift G X hG hX hs (g q n) = G := lift_proj G X hG hX hs false
@[simp] lemma lift_x : lift G X hG hX hs (x q n) = X := lift_proj G X hG hX hs true

/-- Two homomorphisms that agree at `g` and at `x` are equal. -/
lemma hom_ext {φ ψ : Taft q n →ₐ[k] A} (hg : φ (g q n) = ψ (g q n))
    (hx : φ (x q n) = ψ (x q n)) : φ = ψ := by
  refine RingQuot.ringQuot_ext' k _ _ (FreeAlgebra.hom_ext (funext fun b => ?_))
  cases b
  · exact hg
  · exact hx
end Universal

/-- Induction over products and sums of generators. -/
lemma induction {P : Taft q n → Prop} (scalar : ∀ r : k, P (algebraMap k _ r))
    (hg : P (g q n)) (hx : P (x q n)) (add : ∀ a b, P a → P b → P (a + b))
    (mul : ∀ a b, P a → P b → P (a * b)) (a : Taft q n) : P a := by
  obtain ⟨a, rfl⟩ : ∃ b, proj q n b = a := RingQuot.mkAlgHom_surjective k (Rel q n) a
  induction a using FreeAlgebra.induction with
  | grade0 r => simpa using scalar r
  | grade1 b => cases b; exacts [hg, hx]
  | mul a b ha hb => simpa using mul _ _ ha hb
  | add a b ha hb => simpa using add _ _ ha hb

/-! ## Step 1: the basis -/

/-- `x g^i = q^i g^i x`. -/
lemma x_mul_g_pow (i : ℕ) : x q n * g q n ^ i = q ^ i • (g q n ^ i * x q n) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, x_mul_g, mul_smul_comm, smul_smul,
      ← mul_assoc, ← pow_succ, ← pow_succ]

variable {n}

/-- The elements `g^i x^j` with `0 ≤ i, j < n` span `T`. -/
lemma span (hn : 2 ≤ n) :
    Submodule.span k (Set.range fun p : Fin n × Fin n => g q n ^ (p.1 : ℕ) * x q n ^ (p.2 : ℕ))
      = ⊤ := by
  set M := Submodule.span k
    (Set.range fun p : Fin n × Fin n => g q n ^ (p.1 : ℕ) * x q n ^ (p.2 : ℕ)) with hM
  -- `g^n = 1` and `x^n = 0` reduce the exponents
  have mem : ∀ i j : ℕ, g q n ^ i * x q n ^ j ∈ M := by
    intro i j
    by_cases hj : j < n
    · rw [pow_eq_pow_mod i (g_pow q n)]
      exact Submodule.subset_span ⟨(⟨i % n, Nat.mod_lt _ (by omega)⟩, ⟨j, hj⟩), rfl⟩
    · rw [← Nat.add_sub_of_le (not_lt.1 hj), pow_add, x_pow]
      simp
  -- `M` is closed under multiplication by the generators on the left
  have key : ∀ a : Taft q n, ∀ m ∈ M, a * m ∈ M := by
    intro a
    induction a using induction with
    | scalar r => intro m hm; rw [← Algebra.smul_def]; exact M.smul_mem r hm
    | hg =>
      intro m hm
      induction hm using Submodule.span_induction with
      | mem m hm =>
        obtain ⟨p, rfl⟩ := hm
        simpa only [← mul_assoc, ← pow_succ'] using mem (p.1 + 1) p.2
      | zero => simp
      | add a b _ _ ha hb => rw [mul_add]; exact M.add_mem ha hb
      | smul r a _ ha => rw [mul_smul_comm]; exact M.smul_mem r ha
    | hx =>
      intro m hm
      induction hm using Submodule.span_induction with
      | mem m hm =>
        obtain ⟨p, rfl⟩ := hm
        simp only [← mul_assoc]
        rw [x_mul_g_pow, smul_mul_assoc, mul_assoc, ← pow_succ']
        exact M.smul_mem _ (mem _ _)
      | zero => simp
      | add a b _ _ ha hb => rw [mul_add]; exact M.add_mem ha hb
      | smul r a _ ha => rw [mul_smul_comm]; exact M.smul_mem r ha
    | add a b ha hb => intro m hm; rw [add_mul]; exact M.add_mem (ha m hm) (hb m hm)
    | mul a b ha hb => intro m hm; rw [mul_assoc]; exact ha _ (hb m hm)
  refine (Submodule.eq_top_iff').2 fun a => ?_
  simpa using key a 1 (by simpa using mem 0 0)

/-- The space `V` with the basis `e_{ij}`, `i` modulo `n` and `0 ≤ j < n`. -/
abbrev V (k : Type*) [Field k] (n : ℕ) : Type _ := ZMod n × Fin n →₀ k

/-- `e_{ij}`, read as `0` for `j ≥ n`. -/
noncomputable def e (k : Type*) [Field k] (n : ℕ) (i : ZMod n) (j : ℕ) : V k n :=
  if h : j < n then Finsupp.single (i, ⟨j, h⟩) 1 else 0

/-- `g e_{ij} = e_{i+1,j}`. -/
noncomputable def actG (k : Type*) [Field k] (n : ℕ) : V k n →ₗ[k] V k n :=
  Finsupp.lift (V k n) k (ZMod n × Fin n) fun p => e k n (p.1 + 1) p.2

/-- `x e_{ij} = q^i e_{i,j+1}`, and `0` for `j = n - 1`. -/
noncomputable def actX (q : k) (n : ℕ) : V k n →ₗ[k] V k n :=
  Finsupp.lift (V k n) k (ZMod n × Fin n) fun p => q ^ p.1.val • e k n p.1 (p.2 + 1)

lemma actG_e (i : ZMod n) (j : ℕ) : actG k n (e k n i j) = e k n (i + 1) j := by
  by_cases h : j < n
  · simp [actG, e, h]
  · simp [e, h]

lemma actX_e (i : ZMod n) (j : ℕ) : actX q n (e k n i j) = q ^ i.val • e k n i (j + 1) := by
  by_cases h : j < n
  · simp [actX, e, h]
  · simp [e, h, show ¬ j + 1 < n by omega]

/-- Linear maps on `V` are equal if they agree at the `e_{ij}`. -/
lemma V_ext {φ ψ : Module.End k (V k n)} (h : ∀ i (j : Fin n), φ (e k n i j) = ψ (e k n i j)) :
    φ = ψ := by
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
  simpa [e] using h p.1 p.2

lemma actG_pow (m : ℕ) (i : ZMod n) (j : ℕ) :
    (actG k n ^ m) (e k n i j) = e k n (i + m) j := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', mul_apply_eq_comp, ih, actG_e]; push_cast; rw [add_assoc]

lemma actX_pow (m : ℕ) (i : ZMod n) (j : ℕ) :
    (actX q n ^ m) (e k n i j) = (q ^ i.val) ^ m • e k n i (j + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, actX_e, smul_smul, ← pow_succ, add_assoc]

/-- `V` as a module over `T`. -/
noncomputable def rep (hn : 2 ≤ n) (hq : q ^ n = 1) : Taft q n →ₐ[k] Module.End k (V k n) :=
  lift (actG k n) (actX q n)
    (V_ext fun i j => by rw [actG_pow]; simp)
    (V_ext fun i j => by rw [actX_pow]; simp [e])
    (V_ext fun i j => by
      have : NeZero n := ⟨by omega⟩
      have : Fact (1 < n) := ⟨hn⟩
      -- both take `e_{ij}` to `q^{i+1} e_{i+1,j+1}`
      have hv : q ^ (i + 1).val = q * q ^ i.val := by
        rw [ZMod.val_add, ZMod.val_one, ← pow_eq_pow_mod _ hq, pow_succ']
      rw [LinearMap.smul_apply, mul_apply_eq_comp, mul_apply_eq_comp, actG_e, actX_e, actX_e,
        map_smul, actG_e, hv, smul_smul])

/-- `g^i x^j e₀₀ = e_{ij}`. -/
lemma rep_monomial (hn : 2 ≤ n) (hq : q ^ n = 1) (i j : ℕ) :
    rep q hn hq (g q n ^ i * x q n ^ j) (e k n 0 0) = e k n i j := by
  rw [map_mul, map_pow, map_pow, rep, lift_g, lift_x, mul_apply_eq_comp, actX_pow]
  simp [actG_pow]

/-- The elements `g^i x^j` are independent. -/
lemma independent (hn : 2 ≤ n) (hq : q ^ n = 1) :
    LinearIndependent k (fun p : Fin n × Fin n => g q n ^ (p.1 : ℕ) * x q n ^ (p.2 : ℕ)) := by
  have : NeZero n := ⟨by omega⟩
  refine LinearIndependent.of_comp ((LinearMap.applyₗ (e k n 0 0)) ∘ₗ (rep q hn hq).toLinearMap) ?_
  have h1 : LinearIndependent k (fun p : ZMod n × Fin n => (Finsupp.single p 1 : V k n)) := by
    simpa using (Finsupp.basisSingleOne (R := k) (ι := ZMod n × Fin n)).linearIndependent
  have inj : Function.Injective (fun p : Fin n × Fin n => (((p.1 : ℕ) : ZMod n), p.2)) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    have := congrArg ZMod.val h1
    rw [ZMod.val_cast_of_lt a.2, ZMod.val_cast_of_lt c.2] at this
    rw [Fin.ext this]
  convert h1.comp _ inj using 1
  funext p
  change rep q hn hq (g q n ^ (p.1 : ℕ) * x q n ^ (p.2 : ℕ)) (e k n 0 0) = _
  rw [rep_monomial]
  simp [e]

/-- Part (a): the basis. -/
noncomputable def basis (hn : 2 ≤ n) (hq : q ^ n = 1) :
    Module.Basis (Fin n × Fin n) k (Taft q n) :=
  Module.Basis.mk (independent q hn hq) (span q hn).ge

lemma basis_apply (hn : 2 ≤ n) (hq : q ^ n = 1) (p : Fin n × Fin n) :
    basis q hn hq p = g q n ^ (p.1 : ℕ) * x q n ^ (p.2 : ℕ) := by simp [basis]

/-! ## Step 2: a power of a sum -/

/-- The numbers `c_{m,j}`, defined by their recursion. -/
def c (q : k) : ℕ → ℕ → k
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | m + 1, j + 1 => c q m (j + 1) + q ^ (m - j) * c q m j

lemma c_zero (m : ℕ) : c q m 0 = 1 := by cases m <;> rfl

lemma c_big (m j : ℕ) (h : m < j) : c q m j = 0 := by
  induction m generalizing j with
  | zero => obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt h; simp [c]
  | succ m ih =>
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    simp [c, ih (j + 1) (by omega), ih j (by omega)]

lemma c_diag (m : ℕ) : c q m m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [c, ih, c_big q m (m + 1) (by omega)]

/-- `c_{m,j} ∏ (1 - q^i) = ∏ (1 - q^{m+1-i})`, both products over `1 ≤ i ≤ j`. -/
lemma c_product (m j : ℕ) (hj : j ≤ m) :
    c q m j * ∏ i ∈ Finset.range j, (1 - q ^ (i + 1)) = ∏ i ∈ Finset.range j, (1 - q ^ (m - i)) := by
  induction m generalizing j with
  | zero => obtain rfl : j = 0 := by omega
            simp [c]
  | succ m ih =>
    cases j with
    | zero => simp [c]
    | succ j =>
      have hj' : j ≤ m := by omega
      -- `p_{m+1,j+1} = (1 - q^{m+1}) p_{m,j}` and `p_{m,j+1} = p_{m,j} (1 - q^{m-j})`
      have hp : ∏ i ∈ Finset.range (j + 1), (1 - q ^ (m + 1 - i))
          = (1 - q ^ (m + 1)) * ∏ i ∈ Finset.range j, (1 - q ^ (m - i)) := by
        rw [Finset.prod_range_succ', mul_comm]
        simp
      have h1 : c q m (j + 1) * ∏ i ∈ Finset.range (j + 1), (1 - q ^ (i + 1))
          = (∏ i ∈ Finset.range j, (1 - q ^ (m - i))) * (1 - q ^ (m - j)) := by
        rcases Nat.lt_or_ge m (j + 1) with h | h
        · rw [c_big q m _ h, show m - j = 0 by omega]; simp
        · rw [ih _ h, Finset.prod_range_succ]
      have h2 := ih j hj'
      have hpow : q ^ (m + 1) = q ^ (m - j) * q ^ (j + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hp, c, add_mul, h1, Finset.prod_range_succ, ← h2, hpow]
      ring

/-- For `q` of the order `n` the coefficients with `1 ≤ j < n` are `0`. -/
lemma c_middle (hq : orderOf q = n) (j : ℕ) (h1 : 1 ≤ j) (h2 : j < n) : c q n j = 0 := by
  have h := c_product q n j h2.le
  have h0 : ∏ i ∈ Finset.range j, (1 - q ^ (n - i)) = 0 :=
    Finset.prod_eq_zero (i := 0) (Finset.mem_range.2 h1)
      (by rw [Nat.sub_zero, ← hq, pow_orderOf_eq_one, sub_self])
  rw [h0] at h
  refine (mul_eq_zero.1 h).resolve_right (Finset.prod_ne_zero_iff.2 fun i hi h0 => ?_)
  have hi := Finset.mem_range.1 hi
  exact pow_ne_one_of_lt_orderOf (by omega) (by omega) (sub_eq_zero.1 h0).symm

section Power
variable {A : Type*} [Ring A] [Algebra k A] {a b : A}

/-- `a^m b = q^m b a^m`. -/
lemma pow_mul_swap (hab : a * b = q • (b * a)) (m : ℕ) : a ^ m * b = q ^ m • (b * a ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_assoc, hab, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul,
      mul_assoc, ← pow_succ']

/-- `(a + b)^m = ∑ c_{m,j} b^j a^{m-j}`. -/
lemma add_pow_expand (hab : a * b = q • (b * a)) (m : ℕ) :
    (a + b) ^ m = ∑ j ∈ Finset.range (m + 1), c q m j • (b ^ j * a ^ (m - j)) := by
  induction m with
  | zero => simp [c]
  | succ m ih =>
    -- multiply by `a + b` on the right
    have ha : (∑ j ∈ Finset.range (m + 1), c q m j • (b ^ j * a ^ (m - j))) * a
        = ∑ j ∈ Finset.range (m + 2), c q m j • (b ^ j * a ^ (m + 1 - j)) := by
      rw [Finset.sum_range_succ _ (m + 1), c_big q m (m + 1) (by omega), zero_smul, add_zero,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.1 hj
      rw [smul_mul_assoc, mul_assoc, ← pow_succ, show m - j + 1 = m + 1 - j by omega]
    have hb : (∑ j ∈ Finset.range (m + 1), c q m j • (b ^ j * a ^ (m - j))) * b
        = ∑ j ∈ Finset.range (m + 1),
          (q ^ (m - j) * c q m j) • (b ^ (j + 1) * a ^ (m + 1 - (j + 1))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [smul_mul_assoc, mul_assoc, pow_mul_swap q hab, mul_smul_comm, smul_smul, ← mul_assoc,
        ← pow_succ, mul_comm (c q m j), Nat.add_sub_add_right]
    rw [pow_succ, ih, mul_add, ha, hb, Finset.sum_range_succ' _ (m + 1),
      Finset.sum_range_succ' _ (m + 1)]
    simp only [c, add_smul, Finset.sum_add_distrib, c_zero]
    abel

/-- `(a + b)^n = a^n + b^n`. -/
lemma add_pow_order (hn : 2 ≤ n) (hq : orderOf q = n) (hab : a * b = q • (b * a)) :
    (a + b) ^ n = a ^ n + b ^ n := by
  rw [add_pow_expand q hab, Finset.sum_range_succ, c_diag, Finset.sum_eq_single_of_mem 0
    (Finset.mem_range.2 (by omega))]
  · simp [c_zero]
  · intro j hj h0
    rw [c_middle q hq j (by omega) (Finset.mem_range.1 hj), zero_smul]
end Power

end Arche.Lessons.HopfAlgebras.TaftAlgebra
