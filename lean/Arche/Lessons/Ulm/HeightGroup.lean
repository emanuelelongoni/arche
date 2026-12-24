import Arche.Lessons.Ulm.Shared
import Mathlib.Data.DFinsupp.BigOperators
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# The group with generators `c, a₁, a₂, …` and relations `pc = 0`, `pⁿaₙ = c`

The quotient by `⟨c⟩`, a character that is not trivial on `c`, and the normal form.
-/

namespace Arche.Lessons.Ulm.HeightGroup

set_option linter.unusedSectionVars false

open Shared
open Ordinal (omega0 isSuccLimit_omega0 natCast_lt_omega0 lt_omega0)
open scoped Ordinal

section General

universe u
variable {p : ℕ} [hp : Fact p.Prime] {A : Type u} [AddCommGroup A]

omit hp in
/-- `A_n = pⁿA` for a finite `n`. -/
theorem mem_D_nat (n : ℕ) (x : A) : x ∈ D p A n ↔ ∃ y, p ^ n • y = x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, mem_D_succ]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨z, rfl⟩ := (ih y).1 hy
      exact ⟨z, by rw [pow_succ', mul_smul]⟩
    · rintro ⟨z, rfl⟩
      exact ⟨p ^ n • z, (ih _).2 ⟨z, rfl⟩, by rw [pow_succ', mul_smul]⟩

omit hp in
/-- `A_ω` is the intersection of the `pⁿA`. -/
theorem mem_D_omega (x : A) : x ∈ D p A ω ↔ ∀ n : ℕ, ∃ y, p ^ n • y = x := by
  rw [mem_D_limit isSuccLimit_omega0]
  constructor
  · exact fun h n => (mem_D_nat n x).1 (h n (natCast_lt_omega0 n))
  · intro h ρ hρ
    obtain ⟨n, rfl⟩ := lt_omega0.1 hρ
    exact (mem_D_nat n x).2 (h n)

/-- A divisible subgroup is contained in all `A_σ`, so `A` is reduced if some `A_σ` is `0`. -/
theorem reduced_of_eq_bot {σ : Ordinal.{u}} (h : D p A σ = ⊥) : Reduced A := by
  intro H hH
  rw [eq_bot_iff, ← h]
  clear h
  induction σ using Ordinal.limitRecOn with
  | zero => simp
  | add_one σ ih =>
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hH p hp.out.ne_zero x hx
    exact nsmul_mem_succ (ih hy)
  | limit σ hσ ih => exact fun x hx => (mem_D_limit hσ).2 fun ρ hρ => ih ρ hρ hx

/-- If `A_σ[p] / A_{σ+1}[p]` consists of the multiples of the class of `u`, which is not `0`, then
`f_σ(A) = 1`. -/
theorem ulm_eq_one {σ : Ordinal.{u}} {u : A} (hu : u ∈ D p A σ) (hpu : p • u = 0)
    (hu' : u ∉ D p A (σ + 1))
    (h : ∀ x ∈ D p A σ, p • x = 0 → ∃ j : ℤ, x - j • u ∈ D p A (σ + 1)) : ulm p A σ = 1 := by
  refine rank_eq_one_iff.2 ?_
  refine ⟨((⟨u, hu, hpu⟩ : T p A σ) : F p A σ), fun h0 => ?_, fun w => ?_⟩
  · exact hu' ((QuotientAddGroup.eq_zero_iff _).1 h0).1
  · induction w using QuotientAddGroup.induction_on with | H x => ?_
    obtain ⟨j, hj⟩ := h x x.2.1 x.2.2
    refine ⟨(j : ZMod p), ?_⟩
    rw [Int.cast_smul_eq_zsmul, ← QuotientAddGroup.mk_zsmul, eq_comm, ← sub_eq_zero,
      ← QuotientAddGroup.mk_sub]
    refine (QuotientAddGroup.eq_zero_iff _).2 ⟨hj, ?_⟩
    have h1 : p • ((x : A) - j • u) = 0 := by
      rw [smul_sub, show p • (x : A) = 0 from x.2.2, smul_comm, hpu, smul_zero, sub_zero]
    exact h1

end General

variable (p : ℕ)

/-- The relations `pc = 0` and `pⁿaₙ = c` for `n ≥ 1`. The generator `c` has the index `none`, and
`aₙ₊₁` has the index `some n`. -/
noncomputable def relations : Set (Option ℕ →₀ ℤ) :=
  {Finsupp.single none (p : ℤ)} ∪
    Set.range fun n : ℕ => Finsupp.single (some n) ((p : ℤ) ^ (n + 1)) - Finsupp.single none 1

/-- The group `A`. -/
def A := (Option ℕ →₀ ℤ) ⧸ AddSubgroup.closure (relations p)

noncomputable instance : AddCommGroup (A p) :=
  inferInstanceAs (AddCommGroup ((Option ℕ →₀ ℤ) ⧸ AddSubgroup.closure (relations p)))

/-- The projection of the free abelian group onto `A`. -/
noncomputable def free : (Option ℕ →₀ ℤ) →+ A p :=
  QuotientAddGroup.mk' (AddSubgroup.closure (relations p))

variable {p} in
theorem free_eq_zero {x : Option ℕ →₀ ℤ} (h : x ∈ relations p) : free p x = 0 :=
  (QuotientAddGroup.eq_zero_iff x).2 (AddSubgroup.subset_closure h)

theorem free_surjective : Function.Surjective (free p) := QuotientAddGroup.mk'_surjective _

/-- The generator `c`. -/
noncomputable def c : A p := free p (Finsupp.single none 1)

/-- The generator `aₙ₊₁`. -/
noncomputable def a (n : ℕ) : A p := free p (Finsupp.single (some n) 1)

/-- The direct sum of the cyclic groups of order `pⁿ` for `n ≥ 1`. -/
abbrev S := Π₀ n : ℕ, ZMod (p ^ (n + 1))

theorem p_c : p • c p = 0 := by
  rw [c, ← map_nsmul]
  exact free_eq_zero (Or.inl (by simp))

theorem p_a (n : ℕ) : p ^ (n + 1) • a p n = c p := by
  rw [c, a, ← map_nsmul, ← sub_eq_zero, ← map_sub]
  exact free_eq_zero (Or.inr ⟨n, by simp⟩)

variable {p}

/-- The group `A` is defined by the generators and relations: images of the generators that satisfy
the relations give a homomorphism. -/
theorem exists_lift {B : Type*} [AddCommGroup B] (c' : B) (a' : ℕ → B) (hc : p • c' = 0)
    (ha : ∀ n, p ^ (n + 1) • a' n = c') : ∃ f : A p →+ B, f (c p) = c' ∧ ∀ n, f (a p n) = a' n := by
  let g : (Option ℕ →₀ ℤ) →+ B :=
    Finsupp.liftAddHom fun i => (zmultiplesHom B) (i.elim c' a')
  have hg (i : Option ℕ) (k : ℤ) : g (Finsupp.single i k) = k • i.elim c' a' := by simp [g]
  refine ⟨QuotientAddGroup.lift (AddSubgroup.closure (relations p)) g fun x hx => ?_, ?_,
    fun n => ?_⟩
  · refine ((AddSubgroup.closure_le g.ker).2 ?_) hx
    rintro _ (rfl | ⟨n, rfl⟩)
    · change g _ = 0
      rw [hg, natCast_zsmul]; exact hc
    · change g (_ - _) = 0
      rw [map_sub, hg, hg, ← Nat.cast_pow, natCast_zsmul, one_smul]
      exact sub_eq_zero.2 (ha n)
  · exact (hg none 1).trans (one_smul ℤ _)
  · exact (hg (some n) 1).trans (one_smul ℤ _)

/-- Homomorphisms on `A` that agree on the generators are equal. -/
theorem hom_ext {B : Type*} [AddCommGroup B] {f g : A p →+ B} (hc : f (c p) = g (c p))
    (ha : ∀ n, f (a p n) = g (a p n)) : f = g := by
  refine (AddMonoidHom.cancel_right (f := free p) (free_surjective p)).1
    (Finsupp.addHom_ext' fun i => ?_)
  refine AddMonoidHom.ext_int ?_
  rcases i with - | n
  · exact hc
  · exact ha n

section Prime
variable [hp : Fact p.Prime]

/-- There is a homomorphism to `ℚ/ℤ` with `c ↦ 1/p` and `aₙ ↦ 1/pⁿ⁺¹`. -/
theorem character : ∃ χ : A p →+ AddCircle (1 : ℚ),
    χ (c p) = ((1 / p : ℚ) : AddCircle (1 : ℚ)) ∧
      ∀ n, χ (a p n) = ((1 / p ^ (n + 2) : ℚ) : AddCircle (1 : ℚ)) := by
  have h0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  refine exists_lift _ _ ?_ fun n => ?_
  · rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_one_div_cancel h0]
    exact AddCircle.coe_period 1
  · rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    congr 1
    push_cast
    field_simp
    ring

/-- The element `c` is not `0`. -/
theorem c_ne : c p ≠ 0 := by
  obtain ⟨χ, hχ, -⟩ := character (p := p)
  intro h
  rw [h, map_zero, eq_comm, AddCircle.coe_eq_zero_iff] at hχ
  obtain ⟨n, hn⟩ := hχ
  have h0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have h1 : n * (p : ℤ) = 1 := by
    have : (n : ℚ) * p = 1 := by
      rw [zsmul_eq_mul, mul_one] at hn
      rw [hn, one_div_mul_cancel h0]
    exact_mod_cast this
  exact (Nat.prime_iff_prime_int.1 hp.out).not_isUnit (IsUnit.of_mul_eq_one_right n h1)

theorem order_c : addOrderOf (c p) = p := addOrderOf_eq_prime (p_c p) c_ne

/-- Modulo `c` the group is the direct sum of the cyclic groups of order `pⁿ`. -/
theorem quotient : ∃ e : A p ⧸ AddSubgroup.zmultiples (c p) ≃+ S p,
    ∀ n, e (a p n) = DFinsupp.single n 1 := by
  obtain ⟨f, hfc, hfa⟩ := exists_lift (p := p) (0 : S p) (fun n => DFinsupp.single n 1)
    (smul_zero _) fun n => by
      rw [← DFinsupp.single_smul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, DFinsupp.single_zero]
  let F : A p ⧸ AddSubgroup.zmultiples (c p) →+ S p := QuotientAddGroup.lift _ f fun x hx => by
    obtain ⟨k, rfl⟩ := hx
    exact (map_zsmul f k _).trans (by rw [hfc, smul_zero])
  let G : S p →+ A p ⧸ AddSubgroup.zmultiples (c p) :=
    DFinsupp.liftAddHom (β := fun n : ℕ => ZMod (p ^ (n + 1)))
      (γ := A p ⧸ AddSubgroup.zmultiples (c p)) fun n => ZMod.lift (p ^ (n + 1))
      ⟨zmultiplesHom _ ((a p n : A p) : A p ⧸ AddSubgroup.zmultiples (c p)), by
        rw [zmultiplesHom_apply, natCast_zsmul, ← QuotientAddGroup.mk_nsmul, p_a,
          QuotientAddGroup.eq_zero_iff]
        exact AddSubgroup.mem_zmultiples _⟩
  have hG (n : ℕ) : G (DFinsupp.single n 1) = (a p n : A p) := by
    have h1 : (1 : ZMod (p ^ (n + 1))) = ((1 : ℤ) : ZMod (p ^ (n + 1))) := by simp
    rw [DFinsupp.liftAddHom_apply_single, h1, ZMod.lift_coe]
    simp
  refine ⟨AddMonoidHom.toAddEquiv F G ?_ ?_, fun n => hfa n⟩
  · refine QuotientAddGroup.addMonoidHom_ext _ (hom_ext ?_ fun n => ?_)
    · change G (f (c p)) = _
      rw [hfc, map_zero]
      exact ((QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples _)).symm
    · change G (f (a p n)) = _
      rw [hfa, hG]; rfl
  · refine DFinsupp.addHom_ext' fun n => ?_
    refine (AddMonoidHom.cancel_right (f := Int.castAddHom (ZMod (p ^ (n + 1))))
      ZMod.intCast_surjective).1 (AddMonoidHom.ext_int ?_)
    change F (G (DFinsupp.single n ((1 : ℤ) : ZMod (p ^ (n + 1))))) =
      DFinsupp.single n ((1 : ℤ) : ZMod (p ^ (n + 1)))
    rw [Int.cast_one, hG]
    exact hfa n

/-- The projection of `A` onto the direct sum, with the kernel `⟨c⟩`. -/
theorem projection : ∃ π : A p →+ S p, Function.Surjective π ∧
    (∀ x, π x = 0 ↔ x ∈ AddSubgroup.zmultiples (c p)) ∧ ∀ n, π (a p n) = DFinsupp.single n 1 := by
  obtain ⟨e, he⟩ := quotient (p := p)
  refine ⟨e.toAddMonoidHom.comp (QuotientAddGroup.mk' (AddSubgroup.zmultiples (c p))),
    e.surjective.comp (QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (c p))), fun x => ?_, he⟩
  exact (EmbeddingLike.map_eq_zero_iff (f := e)).trans (QuotientAddGroup.eq_zero_iff x)

/-- Every element is `kc + ∑ kₙaₙ` in exactly one way, with `0 ≤ k < p` and `0 ≤ kₙ < pⁿ`. -/
theorem normal_form (x : A p) : ∃! q : ℕ × (ℕ →₀ ℕ), q.1 < p ∧ (∀ n, q.2 n < p ^ (n + 1)) ∧
    x = q.1 • c p + q.2.sum fun n k => k • a p n := by
  classical
  obtain ⟨π, -, hker, ha⟩ := projection (p := p)
  have hπ (q : ℕ →₀ ℕ) (m : ℕ) : π (q.sum fun n k => k • a p n) m = (q m : ZMod (p ^ (m + 1))) := by
    rw [Finsupp.sum, map_sum, DFinsupp.finsetSum_apply]
    simp_rw [map_nsmul, ha, DFinsupp.smul_apply]
    rw [Finset.sum_eq_single m]
    · simp
    · intro n _ hn; rw [DFinsupp.single_eq_of_ne hn.symm, smul_zero]
    · intro h; rw [Finsupp.notMem_support_iff.1 h, zero_smul]
  have hπc (k : ℕ) : π (k • c p) = 0 := (hker _).2 (nsmul_mem (AddSubgroup.mem_zmultiples _) k)
  have hne (n : ℕ) : NeZero (p ^ (n + 1)) := ⟨(pow_pos hp.out.pos _).ne'⟩
  -- existence
  let q : ℕ →₀ ℕ := Finsupp.onFinset (π x).support (fun n => (π x n).val) fun n hn => by
    rw [DFinsupp.mem_support_iff]
    exact fun h => hn (by rw [h, ZMod.val_zero])
  have hq (n : ℕ) : q n = (π x n).val := rfl
  have h1 : x - q.sum (fun n k => k • a p n) ∈ AddSubgroup.zmultiples (c p) := by
    rw [← hker, map_sub, sub_eq_zero]
    ext1 m
    rw [hπ, hq, ZMod.natCast_zmod_val]
  obtain ⟨k, hk⟩ : ∃ k < p, k • c p = x - q.sum (fun n k => k • a p n) := by
    have h0 : IsOfFinAddOrder (c p) := addOrderOf_pos_iff.1 (by rw [order_c]; exact hp.out.pos)
    have h2 := h0.mem_zmultiples_iff_mem_range_addOrderOf.1 h1
    simpa [order_c] using h2
  refine ⟨(k, q), ⟨hk.1, fun n => ZMod.val_lt _, by rw [hk.2, sub_add_cancel]⟩, ?_⟩
  -- uniqueness
  rintro ⟨k', q'⟩ ⟨hk', hq', hx'⟩
  have h3 : q' = q := by
    ext n
    rw [hq, hx', map_add, hπc, zero_add, hπ, ZMod.val_natCast_of_lt (hq' n)]
  subst h3
  have h4 : k' • c p = k • c p := by rw [hk.2, hx']; simp
  rw [nsmul_eq_nsmul_iff_modEq, order_c] at h4
  exact Prod.ext (h4.eq_of_lt_of_lt hk' hk.1) rfl

end Prime

end Arche.Lessons.Ulm.HeightGroup
