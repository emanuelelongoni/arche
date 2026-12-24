import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.RingTheory.Artinian.Module
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic

/-! Traces in a group algebra and block idempotents: definitions and the facts that the atoms on
blocks take as known. Every subgroup acts on `K[G]` by conjugation. `cosets Q H` is the set of the
cosets `hQ` with `h ∈ H`, as a subset of `G / Q`. -/

namespace Arche.Lessons.Blocks.Shared

open MonoidAlgebra
open scoped Pointwise
noncomputable section
attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] {G : Type*} [Group G]

/-- `g a g⁻¹`. -/
def cj (g : G) : K[G] →ₐ[K] K[G] where
  toFun a := single g 1 * a * single g⁻¹ 1
  map_one' := by simp [single_mul_single, one_def]
  map_mul' a b := by
    have e : (single g⁻¹ 1 * single g 1 : K[G]) = 1 := by simp [single_mul_single, one_def]
    calc _ = single g 1 * a * 1 * b * single g⁻¹ 1 := by simp only [mul_one, mul_assoc]
      _ = _ := by rw [← e]; simp only [mul_assoc]
  map_zero' := by simp
  map_add' a b := by simp [mul_add, add_mul]
  commutes' c := by simp [single_mul_single]

theorem cj_apply (g : G) (a : K[G]) : cj g a = single g 1 * a * single g⁻¹ 1 := rfl

theorem coeff_cj (g : G) (a : K[G]) (x : G) : (cj g a).coeff x = a.coeff (g⁻¹ * x * g) := by
  rw [cj_apply, coeff_mul_single_apply, coeff_single_mul_apply]; simp [mul_assoc]

theorem cj_cj (g h : G) (a : K[G]) : cj g (cj h a) = cj (g * h) a := by
  ext x; simp [coeff_cj, mul_assoc]

theorem cj_one (a : K[G]) : cj 1 a = a := by ext x; simp [coeff_cj]

theorem cj_single (g x : G) (c : K) : cj g (single x c) = single (g * x * g⁻¹) c := by
  simp [cj_apply, single_mul_single]

/-- `a ∈ A^H`. -/
def Fixed (H : Subgroup G) (a : K[G]) : Prop := ∀ h ∈ H, cj h a = a

theorem Fixed.mono {Q H : Subgroup G} {a : K[G]} (h : Fixed H a) (l : Q ≤ H) : Fixed Q a :=
  fun x hx => h x (l hx)
theorem Fixed.mul {H : Subgroup G} {a b : K[G]} (ha : Fixed H a) (hb : Fixed H b) :
    Fixed H (a * b) := fun h hh => by rw [map_mul, ha h hh, hb h hh]

theorem Fixed.conj {Q : Subgroup G} {a : K[G]} (ha : Fixed Q a) (g : G) :
    Fixed (MulAut.conj g • Q) (cj g a) := by
  intro h hh
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hh
  have e : h * g = g * ((MulAut.conj g)⁻¹ • h) := by simp [mul_assoc]
  rw [cj_cj, e, ← cj_cj, ha _ hh]

/-- `A^G = Z(A)`. -/
theorem fixed_top {a : K[G]} : Fixed ⊤ a ↔ a ∈ Subalgebra.center K K[G] := by
  have key (g : G) : cj g a = a ↔ single g 1 * a = a * single g 1 := by
    have e : (single g⁻¹ 1 * single g 1 : K[G]) = 1 := by simp [single_mul_single, one_def]
    have e' : (single g 1 * single g⁻¹ 1 : K[G]) = 1 := by simp [single_mul_single, one_def]
    rw [cj_apply]
    constructor
    · intro h; conv_rhs => rw [← h]
      rw [mul_assoc _ _ (single g 1), e, mul_one]
    · intro h; rw [h, mul_assoc, e', mul_one]
  rw [Subalgebra.mem_center_iff]
  constructor
  · intro h b
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [add_mul, mul_add, hx, hy]
    | single g c =>
      have e : (single g c : K[G]) = c • single g 1 := by simp
      rw [e, smul_mul_assoc, mul_smul_comm, (key g).1 (h g trivial)]
  · exact fun h g _ => (key g).2 (h _)

variable [Finite G]
instance (Q : Subgroup G) : Fintype (G ⧸ Q) := Fintype.ofFinite _

/-- The cosets `hQ` with `h ∈ H`. -/
def cosets (Q H : Subgroup G) : Finset (G ⧸ Q) := Finset.univ.filter fun x => ∃ h ∈ H, (h : G ⧸ Q) = x

/-- `Tr_Q^H(a) = ∑ h a h⁻¹`, where `h` represents the cosets `hQ` in `H`. -/
def tr (Q H : Subgroup G) (a : K[G]) : K[G] := ∑ x ∈ cosets Q H, cj x.out a

theorem mem_cosets {Q H : Subgroup G} {x : G ⧸ Q} : x ∈ cosets Q H ↔ ∃ h ∈ H, (h : G ⧸ Q) = x := by
  simp [cosets]

theorem cosets_top (Q : Subgroup G) : cosets Q ⊤ = Finset.univ := by
  ext x; simp [mem_cosets, QuotientGroup.mk_surjective x]

omit [Finite G] in
theorem cj_congr {Q : Subgroup G} {a : K[G]} (ha : Fixed Q a) {g h : G}
    (e : (g : G ⧸ Q) = h) : cj g a = cj h a := by
  conv_lhs => rw [← ha _ (QuotientGroup.eq.1 e), cj_cj, mul_inv_cancel_left]

omit [Finite G] in
theorem cj_out {Q : Subgroup G} {a : K[G]} (ha : Fixed Q a) (g : G) :
    cj (g : G ⧸ Q).out a = cj g a := cj_congr ha (by simp)

/-- The trace does not depend on the representatives. -/
theorem tr_eq {Q H : Subgroup G} {a : K[G]} (ha : Fixed Q a) (r : G ⧸ Q → G)
    (hr : ∀ x ∈ cosets Q H, (r x : G ⧸ Q) = x) : tr Q H a = ∑ x ∈ cosets Q H, cj (r x) a :=
  Finset.sum_congr rfl fun x hx => cj_congr ha (by rw [hr x hx]; simp)

/-- `Tr_Q^H(a)` is fixed by `H`. -/
theorem tr_fixed {Q H : Subgroup G} {a : K[G]} (ha : Fixed Q a) : Fixed H (tr Q H a) := by
  intro h hh
  rw [tr, map_sum]
  refine Finset.sum_bij' (fun x _ => h • x) (fun x _ => h⁻¹ • x) ?_ ?_ (by simp) (by simp) ?_
  · intro x hx; obtain ⟨k, hk, rfl⟩ := mem_cosets.1 hx
    exact mem_cosets.2 ⟨h * k, H.mul_mem hh hk, rfl⟩
  · intro x hx; obtain ⟨k, hk, rfl⟩ := mem_cosets.1 hx
    exact mem_cosets.2 ⟨h⁻¹ * k, H.mul_mem (H.inv_mem hh) hk, rfl⟩
  · intro x _
    induction x using QuotientGroup.induction_on with | H g =>
    rw [cj_out ha, cj_cj]
    exact (cj_out ha (h * g)).symm

theorem tr_add (Q H : Subgroup G) (a b : K[G]) : tr Q H (a + b) = tr Q H a + tr Q H b := by
  simp [tr, Finset.sum_add_distrib]

/-- An element fixed by `H` can be moved into the trace. -/
theorem mul_tr {Q H : Subgroup G} (l : Q ≤ H) {a b : K[G]} (ha : Fixed H a) (hb : Fixed Q b) :
    a * tr Q H b = tr Q H (a * b) := by
  have r (x) (hx : x ∈ cosets Q H) := mem_cosets.1 hx
  rw [tr, tr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨h, hh, rfl⟩ := r x hx
  rw [cj_out hb, cj_out ((ha.mono l).mul hb), map_mul, ha h hh]

theorem tr_mul {Q H : Subgroup G} (l : Q ≤ H) {a b : K[G]} (ha : Fixed H a) (hb : Fixed Q b) :
    tr Q H b * a = tr Q H (b * a) := by
  rw [tr, tr, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨h, hh, rfl⟩ := mem_cosets.1 hx
  rw [cj_out hb, cj_out (hb.mul (ha.mono l)), map_mul, ha h hh]

/-- The trace of an element that is already fixed. -/
theorem tr_of_fixed {Q H : Subgroup G} {a : K[G]} (ha : Fixed H a) (l : Q ≤ H) :
    tr Q H a = ((cosets Q H).card : K) • a := by
  rw [tr, Finset.sum_congr rfl (g := fun _ => a), Finset.sum_const, Nat.cast_smul_eq_nsmul]
  intro x hx
  obtain ⟨h, hh, rfl⟩ := mem_cosets.1 hx
  rw [cj_out (ha.mono l), ha h hh]

theorem card_cosets {Q H : Subgroup G} : (cosets Q H).card = Q.relIndex H := by
  rw [Subgroup.relIndex, Subgroup.index, ← Nat.card_eq_finsetCard]
  let f : H ⧸ Q.subgroupOf H → cosets Q H := Quotient.lift
    (fun h => ⟨((h : G) : G ⧸ Q), mem_cosets.2 ⟨h, h.2, rfl⟩⟩) (by
      intro a b hab
      have := QuotientGroup.leftRel_apply.1 hab
      exact Subtype.ext (QuotientGroup.eq.2 this))
  symm
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro x y
    induction x using QuotientGroup.induction_on with | H a =>
    induction y using QuotientGroup.induction_on with | H b =>
    intro e
    have e' : ((a : G) : G ⧸ Q) = (b : G) := congrArg Subtype.val e
    exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (QuotientGroup.eq.1 e'))
  · rintro ⟨x, hx⟩
    obtain ⟨h, hh, rfl⟩ := mem_cosets.1 hx
    exact ⟨((⟨h, hh⟩ : H) : H ⧸ Q.subgroupOf H), rfl⟩

/-- Transitivity of traces. -/
theorem tr_tr {R Q H : Subgroup G} (l : R ≤ Q) (l' : Q ≤ H) {a : K[G]} (ha : Fixed R a) :
    tr Q H (tr R Q a) = tr R H a := by
  let π : G ⧸ R → G ⧸ Q := Quotient.map' id fun a b h =>
    QuotientGroup.leftRel_apply.2 (l (QuotientGroup.leftRel_apply.1 h))
  have hπ (g : G) : π g = g := rfl
  have m : ∀ x ∈ cosets R H, π x ∈ cosets Q H := by
    intro x hx; obtain ⟨h, hh, rfl⟩ := mem_cosets.1 hx
    exact mem_cosets.2 ⟨h, hh, rfl⟩
  rw [tr, tr.eq_def R H, ← Finset.sum_fiberwise_of_maps_to m]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨h, hh, rfl⟩ := mem_cosets.1 hy
  rw [cj_out (tr_fixed ha), tr, map_sum]
  refine Finset.sum_bij' (fun x _ => h • x) (fun x _ => h⁻¹ • x) ?_ ?_ (by simp) (by simp) ?_
  · intro x hx; obtain ⟨k, hk, rfl⟩ := mem_cosets.1 hx
    refine Finset.mem_filter.2 ⟨mem_cosets.2 ⟨h * k, H.mul_mem hh (l' hk), rfl⟩, ?_⟩
    change ((h * k : G) : G ⧸ Q) = h
    exact (QuotientGroup.eq.2 (by simpa using hk)).symm
  · intro x hx
    obtain ⟨-, e⟩ := Finset.mem_filter.1 hx
    induction x using QuotientGroup.induction_on with | H g =>
    exact mem_cosets.2 ⟨h⁻¹ * g, QuotientGroup.eq.1 e.symm, rfl⟩
  · intro x _
    induction x using QuotientGroup.induction_on with | H g =>
    rw [cj_out ha, cj_cj]
    exact (cj_out ha (h * g)).symm

omit [Finite G] in
theorem mem_conj {Q : Subgroup G} {g h : G} : h ∈ MulAut.conj g • Q ↔ g⁻¹ * h * g ∈ Q := by
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]; simp

omit [Finite G] in
theorem smul_coset_eq {Q : Subgroup G} {g h : G} :
    h • (g : G ⧸ Q) = g ↔ h ∈ MulAut.conj g • Q := by
  rw [mem_conj, eq_comm]
  change (g : G ⧸ Q) = ((h * g : G) : G ⧸ Q) ↔ _
  rw [QuotientGroup.eq, mul_assoc]

/-- The part of `Tr_Q^G(a)` that belongs to the orbit of `gQ` under `H` is a trace from the
stabiliser `H ∩ gQg⁻¹`. -/
theorem tr_orbit {H Q : Subgroup G} {a : K[G]} (ha : Fixed Q a) (g : G) :
    ∑ x ∈ Finset.univ.filter (fun x : G ⧸ Q => ∃ h ∈ H, h • (g : G ⧸ Q) = x), cj x.out a =
      tr (H ⊓ MulAut.conj g • Q) H (cj g a) := by
  have hf : Fixed (H ⊓ MulAut.conj g • Q) (cj g a) := (ha.conj g).mono inf_le_right
  let f : G ⧸ (H ⊓ MulAut.conj g • Q) → G ⧸ Q := Quotient.lift (fun h => h • (g : G ⧸ Q)) (by
    intro x y hxy
    have := (QuotientGroup.leftRel_apply.1 hxy).2
    have := smul_coset_eq.2 this
    change x • _ = y • _
    rw [mul_smul, inv_smul_eq_iff] at this
    exact this.symm)
  have hh (h : G) : f h = h • (g : G ⧸ Q) := rfl
  symm
  refine Finset.sum_bij (fun x _ => f x) ?_ ?_ ?_ ?_
  · intro x hx; obtain ⟨h, hh, rfl⟩ := mem_cosets.1 hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h, hh, rfl⟩
  · intro x hx y hy e
    obtain ⟨h, hh, rfl⟩ := mem_cosets.1 hx
    obtain ⟨k, hk, rfl⟩ := mem_cosets.1 hy
    refine QuotientGroup.eq.2 ⟨H.mul_mem (H.inv_mem hh) hk, smul_coset_eq.1 ?_⟩
    rw [mul_smul, inv_smul_eq_iff]; exact e.symm
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨h, hh, rfl⟩ := hy
    exact ⟨h, mem_cosets.2 ⟨h, hh, rfl⟩, rfl⟩
  · intro x hx; obtain ⟨h, hh, rfl⟩ := mem_cosets.1 hx
    rw [cj_out hf, cj_cj]
    exact (cj_out ha (h * g)).symm

/-- `Tr_Q^G(a)` is a sum over orbits of `H` of traces `Tr_{H ∩ gQg⁻¹}^H(g a g⁻¹)`: whatever holds for
these traces and is closed under sums holds for `Tr_Q^G(a)`. -/
theorem tr_mackey (H Q : Subgroup G) {a : K[G]} (ha : Fixed Q a) :
    ∃ s : Finset G, tr Q ⊤ a = ∑ g ∈ s, tr (H ⊓ MulAut.conj g • Q) H (cj g a) := by
  let o : G ⧸ Q → Quotient (MulAction.orbitRel H (G ⧸ Q)) := Quotient.mk _
  let _ : Fintype (Quotient (MulAction.orbitRel H (G ⧸ Q))) := Fintype.ofFinite _
  let r : Quotient (MulAction.orbitRel H (G ⧸ Q)) → G := fun ω => ω.out.out
  have hr (ω) : o (r ω : G ⧸ Q) = ω := by simp [o, r]
  have inj : Function.Injective r := fun x y e => by rw [← hr x, ← hr y, e]
  refine ⟨Finset.univ.image r, ?_⟩
  rw [Finset.sum_image fun _ _ _ _ e => inj e, tr, cosets_top, ← Finset.sum_fiberwise _ o]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← tr_orbit ha]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  conv_lhs => rw [← hr ω]
  rw [Quotient.eq]
  change x ∈ MulAction.orbit H (r ω : G ⧸ Q) ↔ _
  constructor
  · rintro ⟨h, rfl⟩; exact ⟨h, h.2, rfl⟩
  · rintro ⟨h, hh, rfl⟩; exact ⟨⟨h, hh⟩, rfl⟩

instance : Module.Finite K K[G] :=
  Module.Finite.equiv (MonoidAlgebra.coeffLinearEquiv K (S := K) (M := G)).symm

instance : IsArtinianRing (Subalgebra.center K K[G]) := .of_finite K _

/-- `A_Q^G` as an ideal of the centre. -/
def I (K : Type*) [Field K] (Q : Subgroup G) : Ideal (Subalgebra.center K K[G]) where
  carrier := {z | ∃ a : K[G], Fixed Q a ∧ tr Q ⊤ a = z}
  zero_mem' := ⟨0, fun _ _ => map_zero _, by simp [tr]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, ea⟩ ⟨b, hb, eb⟩
    exact ⟨a + b, fun h hh => by rw [map_add, ha h hh, hb h hh], by rw [tr_add, ea, eb]; rfl⟩
  smul_mem' := by
    rintro z _ ⟨a, ha, ea⟩
    have hz := fixed_top.2 z.2
    exact ⟨z * a, (hz.mono le_top).mul ha, by rw [← mul_tr le_top hz ha, ea]; rfl⟩

theorem mem_I {Q : Subgroup G} {z : Subalgebra.center K K[G]} :
    z ∈ I K Q ↔ ∃ a : K[G], Fixed Q a ∧ tr Q ⊤ a = z := Iff.rfl

/-! ### Primitive idempotents -/

omit [Finite G] in
/-- `e` is a primitive idempotent of the commutative ring `R`. -/
def Primitive {R : Type*} [CommRing R] (e : R) : Prop :=
  e ≠ 0 ∧ e * e = e ∧ ∀ x y, x * x = x → y * y = y → x * y = 0 → e = x + y → x = 0 ∨ y = 0

section Idempotents
variable {R : Type*} [CommRing R]

/-- `eR` has only the idempotents `0` and `e`. -/
theorem Primitive.only {e : R} (h : Primitive e) {f : R} (hf : f * f = f) : e * f = 0 ∨ e * f = e := by
  have he := h.2.1
  rcases h.2.2 (e * f) (e - e * f) (by linear_combination f * f * he + e * hf)
    (by linear_combination (1 - 2 * f + f * f) * he + e * hf)
    (by linear_combination (f - f * f) * he - e * hf) (by ring) with h | h
  · exact .inl h
  · exact .inr (sub_eq_zero.1 h).symm

theorem primitive_of_only {e : R} (h0 : e ≠ 0) (he : e * e = e)
    (h : ∀ f : R, f * f = f → e * f = 0 ∨ e * f = e) : Primitive e := by
  refine ⟨h0, he, fun x y hx hy hxy e' => ?_⟩
  have ex : e * x = x := by rw [e']; linear_combination hx + hxy
  rcases h x hx with h | h
  · exact .inl (ex.symm.trans h)
  · right; rw [ex, e'] at h; linear_combination -h

theorem Primitive.mul_eq_zero {b c : R} (hb : Primitive b) (hc : Primitive c) (n : b ≠ c) :
    b * c = 0 := by
  rcases hb.only hc.2.1 with h | h
  · exact h
  rcases hc.only hb.2.1 with h' | h'
  · rw [mul_comm]; exact h'
  · exact absurd (h.symm.trans ((mul_comm b c).trans h')) n

/-- For a primitive idempotent `b` of an artinian commutative ring each element of `bR` is nilpotent
or invertible in `bR`. -/
theorem Primitive.nilpotent_or_unit [IsArtinianRing R] {b : R} (h : Primitive b) (z : R) :
    IsNilpotent (b * z) ∨ ∃ y, y * (b * z) = b := by
  obtain ⟨n, y, hy⟩ := IsArtinian.exists_pow_succ_smul_dvd (M := R) z 1
  simp only [smul_eq_mul, mul_one, Nat.succ_eq_add_one] at hy
  have it (k : ℕ) : z ^ (n + k) * y ^ k = z ^ n := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc z ^ (n + (k + 1)) * y ^ (k + 1) = (z ^ (n + 1) * y) * (z ^ k * y ^ k) := by ring
        _ = z ^ (n + k) * y ^ k := by rw [hy]; ring
        _ = _ := ih
  have key := it n
  have hb : b ^ (n + 1) = b := (show IsIdempotentElem b from h.2.1).pow_succ_eq n
  rcases h.only (f := z ^ n * y ^ n) (by
    calc _ = (z ^ (n + n) * y ^ n) * y ^ n := by ring
      _ = _ := by rw [key]) with h0 | h1
  · left
    refine ⟨n + 1, ?_⟩
    calc (b * z) ^ (n + 1) = b ^ (n + 1) * (z ^ (n + n) * y ^ n) * z := by rw [key]; ring
      _ = (b * (z ^ n * y ^ n)) * z ^ (n + 1) := by rw [hb]; ring
      _ = 0 := by rw [h0, zero_mul]
  · right
    refine ⟨z ^ n * y ^ (n + 1), ?_⟩
    calc _ = b * ((z ^ (n + 1) * y) * y ^ n) := by ring
      _ = b * (z ^ n * y ^ n) := by rw [hy]
      _ = b := h1

theorem Primitive.not_nilpotent {b : R} (h : Primitive b) : ¬ IsNilpotent b :=
  fun hn => h.1 ((show IsIdempotentElem b from h.2.1).eq_zero_of_isNilpotent hn)

/-- A primitive idempotent in a sum of ideals lies in one of them: some `b x_j` is not nilpotent, so
it is invertible in `bR`. -/
theorem Primitive.mem_of_mem_sum [IsArtinianRing R] {b : R} (hb : Primitive b)
    {ι : Type*} (s : Finset ι) (J : ι → Ideal R) (h : b ∈ ⨆ i ∈ s, J i) : ∃ i ∈ s, b ∈ J i := by
  obtain ⟨x, e⟩ := (Submodule.mem_iSup_finset_iff_exists_sum J b).1 h
  by_contra hc
  push Not at hc
  have nil (i) (hi : i ∈ s) : IsNilpotent (b * (x i : R)) := by
    rcases hb.nilpotent_or_unit (x i : R) with h | ⟨y, hy⟩
    · exact h
    · exact absurd (hy ▸ (J i).mul_mem_left y ((J i).mul_mem_left b (x i).2)) (hc i hi)
  refine hb.not_nilpotent ?_
  have : b = ∑ i ∈ s, b * (x i : R) := by rw [← Finset.mul_sum, e, hb.2.1]
  rw [this]
  exact isNilpotent_sum nil

/-- `1` is a sum of primitive idempotents, for a finite dimensional commutative algebra. -/
theorem sum_primitive (K : Type*) [Field K] [Algebra K R] [FiniteDimensional K R] :
    ∃ s : Multiset R, (∀ e ∈ s, Primitive e) ∧ s.sum = 1 := by
  suffices H : ∀ (n : ℕ) (e : R), e * e = e →
      Module.finrank K (LinearMap.range (LinearMap.mulLeft K e)) = n →
      ∃ s : Multiset R, (∀ e ∈ s, Primitive e) ∧ s.sum = e from H _ 1 (by simp) rfl
  intro n
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro e he hn
  by_cases h0 : e = 0
  · exact ⟨0, by simp, by simp [h0]⟩
  by_cases hp : Primitive e
  · exact ⟨{e}, by simpa using hp, by simp⟩
  have : ∃ x y : R, x * x = x ∧ y * y = y ∧ x * y = 0 ∧ e = x + y ∧ x ≠ 0 ∧ y ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hp ⟨h0, he, fun x y hx hy hxy e' => or_iff_not_imp_left.2 (hc x y hx hy hxy e')⟩
  obtain ⟨x, y, hx, hy, hxy, rfl, x0, y0⟩ := this
  have small (x y : R) (hx : x * x = x) (hy : y * y = y) (hxy : x * y = 0) (y0 : y ≠ 0)
      (hn : Module.finrank K (LinearMap.range (LinearMap.mulLeft K (x + y))) = n) :
      Module.finrank K (LinearMap.range (LinearMap.mulLeft K x)) < n := by
    rw [← hn]
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne ?_ fun e => ?_)
    · rintro _ ⟨r, rfl⟩
      exact ⟨x * r, by simp only [LinearMap.mulLeft_apply]; linear_combination r * hx + r * hxy⟩
    · have : y ∈ LinearMap.range (LinearMap.mulLeft K x) := by
        rw [e]; exact ⟨y, by simp only [LinearMap.mulLeft_apply]; linear_combination hy + hxy⟩
      obtain ⟨r, hr⟩ := this
      simp only [LinearMap.mulLeft_apply] at hr
      apply y0
      linear_combination -hy + r * hxy - y * hr
  obtain ⟨s, hs, es⟩ := ih _ (small x y hx hy hxy y0 hn) x hx rfl
  obtain ⟨t, ht, et⟩ := ih _ (small y x hy hx (by rw [mul_comm, hxy]) x0
    (by rw [add_comm y x]; exact hn)) y hy rfl
  refine ⟨s + t, fun e he => ?_, by rw [Multiset.sum_add, es, et]⟩
  rcases Multiset.mem_add.1 he with h | h
  exacts [hs _ h, ht _ h]

end Idempotents
end
end Arche.Lessons.Blocks.Shared
