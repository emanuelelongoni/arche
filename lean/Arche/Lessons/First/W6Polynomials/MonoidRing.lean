import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.Tactic

/-!
# The ring of a monoid

The ring `R[M]` is built here on the functions `M → R` of finite support, with the product of the
text. Neither `R` nor `M` is assumed to be commutative. Mathlib's `MonoidAlgebra` is only compared with it.
-/

namespace Arche.Lessons.First.W6Polynomials.MonoidRing

/-- The functions `M → R` that are nonzero at only finitely many places. -/
def MonRing (R M : Type*) [Ring R] : Type _ := M →₀ R

namespace MonRing

variable {R M S : Type*} [Ring R] [Monoid M] [Ring S]

/-- Functions are added value by value. -/
noncomputable instance : AddCommGroup (MonRing R M) := inferInstanceAs (AddCommGroup (M →₀ R))

instance : FunLike (MonRing R M) M R := inferInstanceAs (FunLike (M →₀ R) M R)

/-- The single term `r m`. -/
noncomputable def term (m : M) (r : R) : MonRing R M := Finsupp.single m r

/-- The finite sum `∑ₘ f m aₘ` over the places at which `a` is not zero. -/
noncomputable def total {N : Type*} [AddCommMonoid N] (a : MonRing R M) (f : M → R → N) : N :=
  Finsupp.sum a f

/-- The product `∑ₘ ∑ₙ aₘ bₙ mn`. -/
noncomputable instance : Mul (MonRing R M) :=
  ⟨fun a b => a.total fun m r => b.total fun n s => term (m * n) (r * s)⟩

noncomputable instance : One (MonRing R M) := ⟨term 1 1⟩

theorem mul_eq (a b : MonRing R M) :
    a * b = a.total fun m r => b.total fun n s => term (m * n) (r * s) := rfl

theorem one_eq : (1 : MonRing R M) = term 1 1 := rfl

omit [Monoid M] in
theorem term_zero (m : M) : term m (0 : R) = 0 := Finsupp.single_zero m

omit [Monoid M] in
theorem term_add (m : M) (r s : R) : term m (r + s) = term m r + term m s :=
  Finsupp.single_add m r s

omit [Monoid M] in
theorem term_self (m : M) (r : R) : term m r m = r := Finsupp.single_eq_same

omit [Monoid M] in
theorem term_ne {m n : M} (h : n ≠ m) (r : R) : term m r n = 0 := Finsupp.single_eq_of_ne h

omit [Monoid M] in
/-- Every element is the finite sum of its terms. -/
theorem total_term (a : MonRing R M) : a.total term = a := Finsupp.sum_single a

omit [Monoid M] in
theorem total_zero {N : Type*} [AddCommMonoid N] (f : M → R → N) :
    (0 : MonRing R M).total f = 0 := Finsupp.sum_zero_index

omit [Monoid M] in
theorem total_single {N : Type*} [AddCommMonoid N] (m : M) (r : R) (f : M → R → N)
    (h : f m 0 = 0) : (term m r).total f = f m r := Finsupp.sum_single_index h

omit [Monoid M] in
theorem total_add {N : Type*} [AddCommMonoid N] (a b : MonRing R M) (f : M → R → N)
    (h0 : ∀ m, f m 0 = 0) (h : ∀ m r s, f m (r + s) = f m r + f m s) :
    (a + b).total f = a.total f + b.total f := by
  classical exact Finsupp.sum_add_index' h0 h

omit [Monoid M] in
/-- What holds for single terms and passes to sums holds everywhere. -/
@[elab_as_elim]
theorem induct {P : MonRing R M → Prop} (a : MonRing R M) (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b)) (h : ∀ m r, P (term m r)) : P a :=
  Finsupp.induction_linear a h0 hadd h

/-! ### Step 1: the laws of a ring -/

theorem zero_mul' (a : MonRing R M) : 0 * a = 0 := total_zero _

theorem mul_zero' (a : MonRing R M) : a * 0 = 0 := Finset.sum_eq_zero fun _ _ => total_zero _

/-- The first distributive law, from `(r + r') s = r s + r' s`. -/
theorem add_mul' (a b c : MonRing R M) : (a + b) * c = a * c + b * c := by
  refine total_add a b _ (fun m => Finset.sum_eq_zero fun n _ => ?_) fun m r s => ?_
  · exact (congrArg _ (zero_mul _)).trans (term_zero _)
  · refine Eq.trans ?_ Finset.sum_add_distrib
    exact Finset.sum_congr rfl fun n _ => (congrArg _ (add_mul _ _ _)).trans (term_add _ _ _)

/-- The second distributive law, from `r (s + s') = r s + r s'`. -/
theorem mul_add' (a b c : MonRing R M) : a * (b + c) = a * b + a * c := by
  refine Eq.trans ?_ Finset.sum_add_distrib
  refine Finset.sum_congr rfl fun m _ => total_add b c _ (fun n => ?_) fun n r s => ?_
  · exact (congrArg _ (mul_zero _)).trans (term_zero _)
  · exact (congrArg _ (mul_add _ _ _)).trans (term_add _ _ _)

/-- The product of two single terms. -/
theorem term_mul (m n : M) (r s : R) : term m r * term n s = term (m * n) (r * s) := by
  rw [mul_eq, total_single, total_single]
  · rw [mul_zero, term_zero]
  · rw [total_single] <;> simp only [zero_mul, term_zero]

theorem mul_assoc' (a b c : MonRing R M) : a * b * c = a * (b * c) := by
  refine induct a (by simp only [zero_mul']) (fun x y hx hy => by simp only [add_mul', hx, hy])
    fun m r => ?_
  refine induct b (by simp only [zero_mul', mul_zero'])
    (fun x y hx hy => by simp only [add_mul', mul_add', hx, hy]) fun n s => ?_
  refine induct c (by simp only [mul_zero']) (fun x y hx hy => by simp only [mul_add', hx, hy])
    fun p t => ?_
  -- single terms: the associative laws of `R` and of `M`
  rw [term_mul, term_mul, term_mul, term_mul, mul_assoc r, mul_assoc m]

theorem one_mul' (a : MonRing R M) : 1 * a = a := by
  refine induct a (mul_zero' _) (fun x y hx hy => by rw [mul_add', hx, hy]) fun m r => ?_
  rw [one_eq, term_mul, one_mul, one_mul]

theorem mul_one' (a : MonRing R M) : a * 1 = a := by
  refine induct a (zero_mul' _) (fun x y hx hy => by rw [add_mul', hx, hy]) fun m r => ?_
  rw [one_eq, term_mul, mul_one, mul_one]

noncomputable instance : Ring (MonRing R M) :=
  { (inferInstance : AddCommGroup (MonRing R M)) with
    mul := (· * ·)
    one := 1
    zero_mul := zero_mul'
    mul_zero := mul_zero'
    left_distrib := mul_add'
    right_distrib := add_mul'
    mul_assoc := mul_assoc'
    one_mul := one_mul'
    mul_one := mul_one' }

/-! ### Step 2: the maps from `R` and from `M` -/

/-- `r ↦ r · 1`. -/
noncomputable def coeffs : R →+* MonRing R M where
  toFun r := term 1 r
  map_one' := rfl
  map_mul' r s := by rw [term_mul, one_mul]
  map_zero' := term_zero 1
  map_add' := term_add 1

/-- `m ↦ 1 · m`. -/
noncomputable def powers : M →* MonRing R M where
  toFun m := term m 1
  map_one' := rfl
  map_mul' m n := by rw [term_mul, one_mul]

theorem coeffs_mul_powers (r : R) (m : M) : coeffs r * powers m = term m r :=
  (term_mul 1 m r 1).trans (by rw [one_mul, mul_one])

theorem powers_mul_coeffs (r : R) (m : M) : powers m * coeffs r = term m r :=
  (term_mul m 1 1 r).trans (by rw [one_mul, mul_one])

theorem coeffs_injective : Function.Injective (coeffs : R → MonRing R M) := fun r s h => by
  have := DFunLike.congr_fun h (1 : M)
  rwa [show coeffs r (1 : M) = r from term_self _ _,
    show coeffs s (1 : M) = s from term_self _ _] at this

theorem powers_injective (h1 : (1 : R) ≠ 0) :
    Function.Injective (powers : M → MonRing R M) := fun m n h => by
  by_contra hmn
  have := DFunLike.congr_fun h m
  rw [show powers m m = (1 : R) from term_self _ _,
    show powers n m = (0 : R) from term_ne hmn _] at this
  exact h1 this

/-! ### Step 3: maps out -/

/-- The formula `∑ aₘ m ↦ ∑ φ(aₘ) μ(m)`. -/
noncomputable def ext (φ : R →+* S) (μ : M →* S) (a : MonRing R M) : S :=
  a.total fun m r => φ r * μ m

theorem ext_term (φ : R →+* S) (μ : M →* S) (m : M) (r : R) : ext φ μ (term m r) = φ r * μ m :=
  total_single _ _ _ (by rw [map_zero, zero_mul])

theorem ext_add (φ : R →+* S) (μ : M →* S) (a b : MonRing R M) :
    ext φ μ (a + b) = ext φ μ a + ext φ μ b :=
  total_add _ _ _ (fun m => by rw [map_zero, zero_mul]) fun m r s => by rw [map_add, add_mul]

theorem ext_mul (φ : R →+* S) (μ : M →* S) (h : ∀ r m, φ r * μ m = μ m * φ r)
    (a b : MonRing R M) : ext φ μ (a * b) = ext φ μ a * ext φ μ b := by
  have h0 : ext φ μ (0 : MonRing R M) = 0 := total_zero _
  refine induct a (by rw [zero_mul, h0, zero_mul])
    (fun x y hx hy => by rw [add_mul, ext_add, ext_add, hx, hy, add_mul]) fun m r => ?_
  refine induct b (by rw [mul_zero, h0, mul_zero])
    (fun x y hx hy => by rw [mul_add, ext_add, ext_add, hx, hy, mul_add]) fun n s => ?_
  calc ext φ μ (term m r * term n s) = φ (r * s) * μ (m * n) := by rw [term_mul, ext_term]
    _ = φ r * (φ s * μ m) * μ n := by rw [map_mul, map_mul]; simp only [mul_assoc]
    _ = φ r * μ m * (φ s * μ n) := by rw [h]; simp only [mul_assoc]
    _ = _ := by rw [ext_term, ext_term]

noncomputable def extHom (φ : R →+* S) (μ : M →* S) (h : ∀ r m, φ r * μ m = μ m * φ r) :
    MonRing R M →+* S where
  toFun := ext φ μ
  map_zero' := total_zero _
  map_one' := by rw [one_eq, ext_term, map_one, map_one, one_mul]
  map_add' := ext_add φ μ
  map_mul' := ext_mul φ μ h

/-- The formula is forced: `a` is the sum of the products of `aₘ` and `m`. -/
theorem forced (φ : R →+* S) (μ : M → S) (Φ : MonRing R M →+* S) (hr : ∀ r, Φ (coeffs r) = φ r)
    (hm : ∀ m, Φ (powers m) = μ m) (a : MonRing R M) : Φ a = a.total fun m r => φ r * μ m := by
  conv_lhs => rw [← total_term a]
  refine (map_sum Φ _ _).trans (Finset.sum_congr rfl fun m _ => ?_)
  rw [← coeffs_mul_powers, map_mul, hr, hm]

/-- **ring.free.monoid.proof.** The first conjunct is the definition of the operations; then come
the laws of a ring, the maps from `R` and from `M` (the second injective if `1 ≠ 0`), and the maps out with their formula. -/
theorem monoidRing (R M : Type*) [Ring R] [Monoid M] :
    -- the operations
    ((∀ (a b : MonRing R M) (m : M), (a + b) m = a m + b m) ∧
      (∀ a b : MonRing R M, a * b = a.total fun m r => b.total fun n s => term (m * n) (r * s)) ∧
      (∀ a : MonRing R M, a = a.total term)) ∧
    -- (a) a ring with the identity `1 · 1`
    ((∀ a b c : MonRing R M, a + b + c = a + (b + c)) ∧ (∀ a b : MonRing R M, a + b = b + a) ∧
      (∀ a : MonRing R M, a + 0 = a ∧ a + -a = 0) ∧
      (∀ a b c : MonRing R M, a * b * c = a * (b * c)) ∧
      (∀ a b c : MonRing R M, a * (b + c) = a * b + a * c ∧ (a + b) * c = a * c + b * c) ∧
      (∀ a : MonRing R M, term 1 1 * a = a ∧ a * term 1 1 = a)) ∧
    -- the maps from `R` and from `M`
    (∃ (i : R →+* MonRing R M) (j : M →* MonRing R M),
      (∀ r, i r = term 1 r) ∧ (∀ m, j m = term m 1) ∧ Function.Injective i ∧
      ((1 : R) ≠ 0 → Function.Injective j) ∧
      (∀ r m, i r * j m = term m r ∧ j m * i r = term m r)) ∧
    -- (b) maps out
    ∀ (S : Type*) [Ring S] (φ : R →+* S) (μ : M → S), (∀ m n, μ (m * n) = μ m * μ n) → μ 1 = 1 →
      (∀ r m, φ r * μ m = μ m * φ r) →
      (∃! Φ : MonRing R M →+* S, (∀ r, Φ (term 1 r) = φ r) ∧ ∀ m, Φ (term m 1) = μ m) ∧
      ∀ Φ : MonRing R M →+* S, (∀ r, Φ (term 1 r) = φ r) → (∀ m, Φ (term m 1) = μ m) →
        ∀ a, Φ a = a.total fun m r => φ r * μ m := by
  refine ⟨⟨fun a b m => rfl, mul_eq, fun a => (total_term a).symm⟩,
    ⟨add_assoc, add_comm, fun a => ⟨add_zero a, add_neg_cancel a⟩, mul_assoc',
      fun a b c => ⟨mul_add' a b c, add_mul' a b c⟩, fun a => ⟨one_mul' a, mul_one' a⟩⟩,
    ⟨coeffs, powers, fun _ => rfl, fun _ => rfl, coeffs_injective, powers_injective,
      fun r m => ⟨coeffs_mul_powers r m, powers_mul_coeffs r m⟩⟩, ?_⟩
  intro S _ φ μ hmul hone hc
  refine ⟨⟨extHom φ ⟨⟨μ, hone⟩, hmul⟩ hc, ⟨fun r => ?_, fun m => ?_⟩, ?_⟩, forced φ μ⟩
  · exact (ext_term _ _ _ _).trans (by simp [hone])
  · exact (ext_term _ _ _ _).trans (by simp)
  · rintro Ψ ⟨h1, h2⟩
    exact RingHom.ext fun a => forced φ μ Ψ h1 h2 a

/-! ### Comparison with Mathlib -/

/-- If `e` is a bijection that turns products into sums, `R[M]` is Mathlib's ring for the additive monoid `A`: the
coefficients stay the same. -/
noncomputable def toAdditive {A : Type*} [AddMonoid A] (e : M ≃ A)
    (he : ∀ m n, e (m * n) = e m + e n) : MonRing R M ≃+* AddMonoidAlgebra R A :=
  have h1 : e 1 = 0 := by
    have h := he 1 (e.symm 0)
    rw [one_mul, e.apply_symm_apply, add_zero] at h
    exact h.symm
  have hs (m : M) (r : R) : (AddMonoidAlgebra.ofCoeff (Finsupp.equivMapDomain e (term m r)) :
      AddMonoidAlgebra R A) = AddMonoidAlgebra.single (e m) r :=
    congrArg _ (Finsupp.equivMapDomain_single e m r)
  have ha (a b : MonRing R M) : (AddMonoidAlgebra.ofCoeff (Finsupp.equivMapDomain e (a + b)) :
      AddMonoidAlgebra R A) = .ofCoeff (Finsupp.equivMapDomain e a) +
        .ofCoeff (Finsupp.equivMapDomain e b) :=
    AddMonoidAlgebra.ext (Finsupp.ext fun _ => rfl)
  have h0 : (AddMonoidAlgebra.ofCoeff (Finsupp.equivMapDomain e (0 : MonRing R M)) :
      AddMonoidAlgebra R A) = 0 := AddMonoidAlgebra.ext (Finsupp.ext fun _ => rfl)
  { toFun := fun a => .ofCoeff (Finsupp.equivMapDomain e a)
    invFun := fun a => Finsupp.equivMapDomain e.symm a.coeff
    left_inv := fun a => Finsupp.ext fun m => congrArg a (e.symm_apply_apply m)
    right_inv := fun a => AddMonoidAlgebra.ext
      (Finsupp.ext fun m => congrArg a.coeff (e.apply_symm_apply m))
    map_add' := ha
    map_mul' := fun a b => by
      refine induct a (by rw [zero_mul, h0, zero_mul])
        (fun x y hx hy => by rw [add_mul, ha, ha, hx, hy, add_mul]) fun m r => ?_
      refine induct b (by rw [mul_zero, h0, mul_zero])
        (fun x y hx hy => by rw [mul_add, ha, ha, hx, hy, mul_add]) fun n s => ?_
      rw [term_mul, hs, hs, hs, he, AddMonoidAlgebra.single_mul_single] }

theorem toAdditive_term {A : Type*} [AddMonoid A] (e : M ≃ A)
    (he : ∀ m n, e (m * n) = e m + e n) (m : M) (r : R) :
    toAdditive e he (term m r) = AddMonoidAlgebra.single (e m) r :=
  congrArg _ (Finsupp.equivMapDomain_single e m r)

/-! ### Five kinds of exponents -/

/-- The homomorphisms from `M` to `S` under multiplication are the choices of a family `s` with the
property `P`, as the values at the elements `X i`. The ring homomorphisms `R[M] → S` that extend
`φ` are the choices of such a family that commutes with all `φ r`. -/
def Choices {ι : Type*} (φ : R →+* S) (X : ι → M) (P : (ι → S) → Prop) : Prop :=
  (∀ μ : M →* S, P fun i => μ (X i)) ∧
  (∀ s, P s → ∃! μ : M →* S, ∀ i, μ (X i) = s i) ∧
  (∀ Φ : MonRing R M →+* S, (∀ r, Φ (term 1 r) = φ r) →
    P (fun i => Φ (term (X i) 1)) ∧ ∀ r i, φ r * Φ (term (X i) 1) = Φ (term (X i) 1) * φ r) ∧
  (∀ s, P s → (∀ r i, φ r * s i = s i * φ r) →
    ∃! Φ : MonRing R M →+* S, (∀ r, Φ (term 1 r) = φ r) ∧ ∀ i, Φ (term (X i) 1) = s i)

/-- The part on rings follows from the part on monoids by `ring.free.monoid`, if whatever commutes
with the values at the `X i` commutes with all values. -/
theorem choices {ι : Type*} (φ : R →+* S) (X : ι → M) (P : (ι → S) → Prop)
    (h1 : ∀ μ : M →* S, P fun i => μ (X i))
    (h2 : ∀ s, P s → ∃! μ : M →* S, ∀ i, μ (X i) = s i)
    (h3 : ∀ (μ : M →* S) (a : S), (∀ i, Commute a (μ (X i))) → ∀ m, Commute a (μ m)) :
    Choices φ X P := by
  refine ⟨h1, h2, fun Φ hΦ => ⟨h1 (Φ.toMonoidHom.comp powers), fun r i => ?_⟩, fun s hs hc => ?_⟩
  · rw [← hΦ, ← map_mul, ← map_mul]
    exact congrArg Φ ((coeffs_mul_powers r (X i)).trans (powers_mul_coeffs r (X i)).symm)
  · obtain ⟨μ, hμ, hu⟩ := h2 s hs
    have hc' : ∀ r m, φ r * μ m = μ m * φ r := fun r =>
      h3 μ (φ r) fun i => by rw [hμ i]; exact hc r i
    obtain ⟨⟨Φ, ⟨ha, hb⟩, hΦ⟩, -⟩ :=
      (monoidRing R M).2.2.2 S φ μ (map_mul μ) (map_one μ) hc'
    refine ⟨Φ, ⟨ha, fun i => (hb _).trans (hμ i)⟩, fun Ψ hΨ => hΦ Ψ ⟨hΨ.1, fun m => ?_⟩⟩
    exact DFunLike.congr_fun (hu (Ψ.toMonoidHom.comp powers) hΨ.2) m

/-- An action of `G` on `V` by linear maps. -/
@[ext] structure LinearAction (K G V : Type*) [Field K] [Group G] [AddCommGroup V] [Module K V] where
  act : G → V → V
  one : ∀ v, act 1 v = v
  mul : ∀ g h v, act (g * h) v = act g (act h v)
  linear : ∀ g, IsLinearMap K (act g)

/-- The action `g v = Φ(g)(v)`. -/
noncomputable def action {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
    (Φ : MonRing K G →+* Module.End K V) : LinearAction K G V where
  act g v := Φ (term g 1) v
  one v := by rw [← one_eq, map_one]; rfl
  mul g h v := by
    rw [show (term (g * h) 1 : MonRing K G) = term g 1 * term h 1 from map_mul powers g h, map_mul]
    rfl
  linear g := (Φ (term g 1)).isLinear

theorem action_bijective {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V] :
    Function.Bijective fun Φ : {Φ : MonRing K G →+* Module.End K V //
      ∀ c, Φ (term 1 c) = algebraMap K (Module.End K V) c} => action Φ.1 := by
  constructor
  · rintro ⟨Φ, hΦ⟩ ⟨Ψ, hΨ⟩ h
    refine Subtype.ext (RingHom.ext fun a => ?_)
    rw [forced _ (fun g => Ψ (term g 1)) Φ hΦ (fun g => LinearMap.ext fun v =>
      congrFun (congrFun (congrArg LinearAction.act h) g) v)]
    exact (forced _ _ Ψ hΨ (fun _ => rfl) a).symm
  · intro A
    obtain ⟨⟨Φ, ⟨ha, hb⟩, -⟩, -⟩ := (monoidRing K G).2.2.2 (Module.End K V)
      (algebraMap K (Module.End K V)) (fun g => (A.linear g).mk')
      (fun g h => LinearMap.ext (A.mul g h)) (LinearMap.ext A.one)
      (fun c g => LinearMap.ext fun v => ((A.linear g).map_smul c v).symm)
    exact ⟨⟨Φ, ha⟩, LinearAction.ext (funext fun g => funext fun v =>
      DFunLike.congr_fun (hb g) v)⟩

/-- **ring.free.eg-monoids.** The five monoids, in the order of the text. -/
theorem egMonoids (R S : Type*) [Ring R] [Ring S] (φ : R →+* S) :
    -- one variable: `X ^ i` is `Multiplicative.ofAdd i`
    ((∃ e : MonRing R (Multiplicative ℕ) ≃+* Polynomial R,
        ∀ i r, e (term (.ofAdd i) r) = Polynomial.monomial i r) ∧
      Choices φ (fun _ : Unit => (Multiplicative.ofAdd 1 : Multiplicative ℕ)) fun _ => True) ∧
    -- several variables: the exponents of `X₁, …, Xₙ` form a family
    (∀ n : ℕ,
      (∃ e : MonRing R (Fin n → Multiplicative ℕ) ≃+* AddMonoidAlgebra R (Fin n →₀ ℕ),
        ∀ (d : Fin n →₀ ℕ) r, e (term (fun i => .ofAdd (d i)) r) = AddMonoidAlgebra.single d r) ∧
      (∀ (R' : Type*) [CommRing R'],
        ∃ e : MonRing R' (Fin n → Multiplicative ℕ) ≃+* MvPolynomial (Fin n) R',
        ∀ (d : Fin n →₀ ℕ) r, e (term (fun i => .ofAdd (d i)) r) = MvPolynomial.monomial d r) ∧
      Choices φ (fun i : Fin n => (Pi.mulSingle i (.ofAdd 1) : Fin n → Multiplicative ℕ))
        fun s => ∀ i j, s i * s j = s j * s i) ∧
    -- positive and negative powers
    ((∃ e : MonRing R (Multiplicative ℤ) ≃+* LaurentPolynomial R,
        ∀ i r, e (term (.ofAdd i) r) = AddMonoidAlgebra.single i r) ∧
      Choices φ (fun _ : Unit => (Multiplicative.ofAdd 1 : Multiplicative ℤ))
        (fun s => IsUnit (s ())) ∧
      ∀ μ : Multiplicative ℤ →* S, μ (.ofAdd 1) * μ (.ofAdd (-1)) = 1 ∧
        μ (.ofAdd (-1)) * μ (.ofAdd 1) = 1) ∧
    -- words in two letters, multiplied by writing one behind the other
    ((∀ v w : FreeMonoid (Fin 2), (v * w).toList = v.toList ++ w.toList) ∧
      ((1 : R) ≠ 0 → (term (.of 0) 1 * term (.of 1) 1 : MonRing R (FreeMonoid (Fin 2))) ≠
        term (.of 1) 1 * term (.of 0) 1) ∧
      Choices φ (fun i : Fin 2 => FreeMonoid.of i) fun _ => True) ∧
    -- groups
    ((∀ (G : Type*) [Group G] (μ : G →* S), ∃! ν : G →* Sˣ, ∀ g, (ν g : S) = μ g) ∧
      ∀ (K G V : Type*) [Field K] [Group G] [AddCommGroup V] [Module K V],
        Function.Bijective fun Φ : {Φ : MonRing K G →+* Module.End K V //
          ∀ c, Φ (term 1 c) = algebraMap K (Module.End K V) c} => action Φ.1) := by
  refine ⟨⟨⟨toAdditive Multiplicative.toAdd fun _ _ => rfl, fun i r => toAdditive_term _ _ _ _⟩,
    ?_⟩, fun n => ⟨⟨toAdditive (Finsupp.equivFunOnFinite : (Fin n →₀ ℕ) ≃ (Fin n → ℕ)).symm fun _ _ => ?_,
      fun d r => ?_⟩, fun R' _ => ⟨toAdditive
      (Finsupp.equivFunOnFinite : (Fin n →₀ ℕ) ≃ (Fin n → ℕ)).symm fun _ _ => ?_, fun d r => ?_⟩, ?_⟩,
    ⟨⟨toAdditive Multiplicative.toAdd fun _ _ => rfl, fun i r => toAdditive_term _ _ _ _⟩,
      ?_, fun μ => ?_⟩, ⟨fun _ _ => rfl, fun h1 h => ?_, ?_⟩, fun G _ μ => ?_,
    fun K G V _ _ _ _ => action_bijective⟩
  · refine choices _ _ _ (fun _ => trivial) (fun s _ => ⟨powersHom S (s ()), fun _ => ?_, ?_⟩) ?_
    · simp
    · intro ν hν
      exact MonoidHom.ext_mnat (by simpa using hν ())
    · intro μ a h m
      have : m = Multiplicative.ofAdd 1 ^ m.toAdd := by
        rw [← ofAdd_nsmul]; simp
      rw [this, map_pow]
      exact (h ()).pow_right _
  · exact Finsupp.ext fun _ => rfl
  · exact (toAdditive_term _ _ _ _).trans (congrArg (AddMonoidAlgebra.single · r)
      (Finsupp.ext fun _ => rfl))
  · exact Finsupp.ext fun _ => rfl
  · exact (toAdditive_term _ _ _ _).trans (congrArg (AddMonoidAlgebra.single · r)
      (Finsupp.ext fun _ => rfl))
  · have key (i : Fin n) (x : Multiplicative ℕ) :
        (Pi.mulSingle i x : Fin n → Multiplicative ℕ) =
          Pi.mulSingle i (Multiplicative.ofAdd 1) ^ x.toAdd := by
      rw [← Pi.mulSingle_pow, ← ofAdd_nsmul]; simp
    refine choices _ _ _ (fun μ i j => ?_) (fun s hs => ?_) fun μ a h m => ?_
    · rw [← map_mul, ← map_mul, mul_comm]
    · have hc : Pairwise fun i j => ∀ x y, Commute (powersHom S (s i) x) (powersHom S (s j) y) :=
        fun i j _ x y => Commute.pow_pow (show Commute (s i) (s j) from hs i j) _ _
      refine ⟨MonoidHom.noncommPiCoprod (fun i => powersHom S (s i)) hc,
        fun i => ?_, fun ν hν => MonoidHom.pi_ext fun i x => ?_⟩
      · rw [MonoidHom.noncommPiCoprod_mulSingle]; simp
      · rw [MonoidHom.noncommPiCoprod_mulSingle, key, map_pow, hν]; rfl
    · have hm : m ∈ (Submonoid.centralizer {a}).comap μ := by
        rw [← Finset.univ_prod_mulSingle m]
        refine Submonoid.prod_mem _ fun i _ => ?_
        rw [Submonoid.mem_comap, key, map_pow, Submonoid.mem_centralizer_iff]
        rintro _ rfl
        exact (h i).pow_right _
      exact Submonoid.mem_centralizer_iff.1 hm a rfl
  · have key (m : Multiplicative ℤ) : m = Multiplicative.ofAdd 1 ^ m.toAdd := by
      rw [← ofAdd_zsmul]; simp
    refine choices _ _ _ (fun μ => (Group.isUnit _).map μ) (fun s hs => ?_) fun μ a h m => ?_
    · obtain ⟨u, hu⟩ := hs
      refine ⟨(Units.coeHom S).comp (zpowersHom Sˣ u), fun _ => by simp [hu], fun ν hν => ?_⟩
      exact MonoidHom.ext_mint (by simpa [hu] using hν ())
    · have h' : Commute a (μ.toHomUnits (Multiplicative.ofAdd 1) : Sˣ) := h ()
      have := h'.units_zpow_right m.toAdd
      rwa [← map_zpow, ← key] at this
  · constructor <;> rw [← map_mul, ← ofAdd_add] <;> simp
  · rw [term_mul, term_mul] at h
    have := powers_injective h1 (by simpa [powers] using h)
    simpa using congrArg FreeMonoid.toList this
  · refine choices _ _ _ (fun _ => trivial) (fun s _ => ⟨FreeMonoid.lift s, fun i => by simp,
      fun ν hν => FreeMonoid.hom_eq fun i => by simpa using hν i⟩) fun μ a h m => ?_
    induction m using FreeMonoid.inductionOn' with
    | one => rw [map_one]; exact Commute.one_right a
    | of_mul x xs ih => rw [map_mul]; exact (h x).mul_right ih
  · exact ⟨μ.toHomUnits, fun _ => rfl, fun ν hν =>
      MonoidHom.ext fun g => Units.ext (hν g)⟩

end MonRing
end Arche.Lessons.First.W6Polynomials.MonoidRing
