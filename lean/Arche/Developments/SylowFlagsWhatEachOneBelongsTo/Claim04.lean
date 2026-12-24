import Arche.Lessons.FiniteLinear.Unipotent
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.GroupAction.Quotient

namespace Arche.Developments.SylowFlagsWhatEachOneBelongsTo.Claim04

open Subgroup Pointwise Matrix

/-- `Unitriangular x`: the entries of `x` are `1` on the diagonal and `0` below it. -/
def Unitriangular {n p : ℕ} (x : Matrix (Fin n) (Fin n) (ZMod p)) : Prop :=
  (∀ i, x i i = 1) ∧ ∀ i j, j < i → x i j = 0

lemma Unitriangular.mul {n p : ℕ} {x y : Matrix (Fin n) (Fin n) (ZMod p)}
    (hx : Unitriangular x) (hy : Unitriangular y) : Unitriangular (x * y) := by
  constructor
  · intro i
    rw [Matrix.mul_apply, Finset.sum_eq_single i, hx.1, hy.1, one_mul]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [hx.2 _ _ h, zero_mul]
      · rw [hy.2 _ _ h, mul_zero]
    · simp
  · intro i j hij
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases lt_or_ge k i with h | h
    · rw [hx.2 _ _ h, zero_mul]
    · rw [hy.2 _ _ (hij.trans_le h), mul_zero]

/-- A set of elements of a finite group that contains `1` and is closed under products is a
subgroup, since the inverse of an element is one of its powers. -/
def ofFinite {G : Type*} [Group G] [Finite G] (S : Submonoid G) : Subgroup G :=
  { S with
    inv_mem' := fun {g} hg => by
      have : g⁻¹ = g ^ (orderOf g - 1) := inv_eq_of_mul_eq_one_right (by
        rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one])
      rw [this]
      exact S.pow_mem hg _ }

variable {p : ℕ} [Fact p.Prime]

/-- The group `U` of the upper unitriangular matrices. -/
def U (n p : ℕ) [Fact p.Prime] : Subgroup (GL (Fin n) (ZMod p)) :=
  ofFinite
    { carrier := {g | Unitriangular g.1}
      one_mem' := ⟨fun i => by simp, fun i j h => by simp [h.ne']⟩
      mul_mem' := fun hx hy => by
        change Unitriangular _
        rw [Units.val_mul]
        exact hx.mul hy }

lemma mem_U {n : ℕ} {g : GL (Fin n) (ZMod p)} : g ∈ U n p ↔ Unitriangular g.1 := Iff.rfl

/-- `U` has `p ^ (n (n - 1) / 2)` elements, one for each choice of the entries above the
diagonal. -/
lemma card_U (n : ℕ) : Nat.card (U n p) = p ^ (n * (n - 1) / 2) := by
  have h := Arche.Lessons.FiniteLinear.Unipotent.count_upper (ZMod p) n
  rw [Nat.card_zmod] at h
  rw [← h]
  refine Nat.card_congr (Equiv.ofBijective (fun g => ⟨g.1.1, g.2⟩)
    ⟨fun g h e => Subtype.ext (Units.ext (congrArg Subtype.val e)), fun x => ?_⟩)
  have hd : (x.1).det = 1 := by
    rw [det_of_isUpperTriangular (fun i j h => x.2.2 i j h)]
    simp [x.2.1]
  exact ⟨⟨GeneralLinearGroup.mkOfDetNeZero x.1 (by rw [hd]; exact one_ne_zero), x.2⟩, rfl⟩

/-- That is the full power of `p` in the order of `GL_n(𝔽_p)`, by the count of the columns. -/
lemma index_U (n : ℕ) : ¬ p ∣ (U n p).index := by
  have hp : p.Prime := Fact.out
  have h := (U n p).card_mul_index
  have hc := Matrix.card_GL_field (𝔽 := ZMod p) n
  rw [ZMod.card] at hc
  have h1 : ∏ i : Fin n, (p ^ n - p ^ (i : ℕ)) =
      p ^ (n * (n - 1) / 2) * ∏ i : Fin n, (p ^ (n - i) - 1) := by
    have : p ^ (n * (n - 1) / 2) = ∏ i : Fin n, p ^ (i : ℕ) := by
      rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun i => i) n,
        Finset.sum_range_id]
    rw [this, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Nat.mul_sub, ← pow_add, mul_one, Nat.add_sub_cancel' i.2.le]
  rw [card_U, hc, h1] at h
  rw [Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) h, Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hp)]
  rintro ⟨i, -, hi⟩
  have h3 : p ∣ p ^ (n - i) := dvd_pow_self _ (by have := i.2; omega)
  have h4 := (Nat.dvd_sub_iff_right (Nat.one_le_pow _ _ hp.pos) h3).mp hi
  exact hp.one_lt.ne' (Nat.dvd_one.mp h4)

omit [Fact p.Prime] in
/-- Passing a Sylow subgroup down. Let `H` act on the cosets `g P`. Their number is not a multiple
of `p`, so some orbit has a number `m` of elements that is not a multiple of `p`, and
`|H| = m * |H ∩ g P g⁻¹|`. -/
lemma descend {G : Type*} [Group G] [Finite G] (P H : Subgroup G) (hP : ¬ p ∣ P.index) :
    ∃ (g : G) (m : ℕ), ¬ p ∣ m ∧
      Nat.card H = m * Nat.card (H ⊓ MulAut.conj g • P : Subgroup G) := by
  classical
  obtain ⟨x, hx⟩ : ∃ x : G ⧸ P, ¬ p ∣ Nat.card (MulAction.orbit H x) := by
    by_contra h
    push Not at h
    apply hP
    have := Fintype.ofFinite (Quotient (MulAction.orbitRel H (G ⧸ P)))
    rw [index_eq_card, Nat.card_congr (MulAction.selfEquivSigmaOrbits H (G ⧸ P)), Nat.card_sigma]
    exact Finset.dvd_sum fun ω _ => h _
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  refine ⟨g, _, hx, ?_⟩
  have hs : MulAction.stabilizer H (g : G ⧸ P) = (MulAut.conj g • P).subgroupOf H := by
    ext h
    rw [MulAction.mem_stabilizer_iff, mem_subgroupOf, mem_pointwise_smul_iff_inv_smul_mem,
      ← map_inv, MulAut.smul_def, MulAut.conj_apply, inv_inv, eq_comm]
    change ((g : G) : G ⧸ P) = ((h.1 * g : G) : G ⧸ P) ↔ _
    rw [QuotientGroup.eq, mul_assoc]
  have hc : Nat.card (MulAction.stabilizer H (g : G ⧸ P)) =
      Nat.card (H ⊓ MulAut.conj g • P : Subgroup G) := by
    rw [hs, inf_comm, ← subgroupOf_map_subtype, card_map_of_injective H.subtype_injective]
  have := Fintype.ofFinite H
  have := Fintype.ofFinite (MulAction.orbit H (g : G ⧸ P))
  have := Fintype.ofFinite (MulAction.stabilizer H (g : G ⧸ P))
  rw [← hc, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    MulAction.card_orbit_mul_card_stabilizer_eq_card_group]

omit [Fact p.Prime] in
/-- The matrix that sends the basis vector `e_j` to `e_{σ j}`. -/
def permMat (n p : ℕ) : Equiv.Perm (Fin n) →* Matrix (Fin n) (Fin n) (ZMod p) where
  toFun σ := Matrix.of fun i j => if i = σ j then 1 else 0
  map_one' := by ext i j; simp [Matrix.one_apply]; rfl
  map_mul' σ τ := by ext i j; simp [Matrix.mul_apply]; rfl

/-- A group of order `n` is a group of matrices in `GL_n(𝔽_p)`: it permutes its own elements by
multiplication, and so the vectors of a basis. Only the identity fixes them all. -/
lemma embed (H : Type*) [Group H] [Finite H] :
    ∃ f : H →* GL (Fin (Nat.card H)) (ZMod p), Function.Injective f := by
  let e := Finite.equivFin H
  let σ : H →* Equiv.Perm (Fin (Nat.card H)) :=
    { toFun := fun h => (e.symm.trans (Equiv.mulLeft h)).trans e
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp }
  let f : H →* GL (Fin (Nat.card H)) (ZMod p) := MonoidHom.mk'
    (fun h => ⟨permMat _ p (σ h), permMat _ p (σ h⁻¹),
      by rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one],
      by rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]⟩)
    (fun a b => Units.ext (by rw [Units.val_mul]; simp only [map_mul]))
  refine ⟨f, fun a b h => ?_⟩
  have h0 : (f a).1 = (f b).1 := by rw [h]
  have h1 := congrFun (congrFun h0 (e a)) (e 1)
  by_contra hne
  have h2 : (if e a = σ a (e 1) then (1 : ZMod p) else 0) = if e a = σ b (e 1) then 1 else 0 := h1
  have ha : σ a (e 1) = e a := by simp [σ]
  have hb : σ b (e 1) = e b := by simp [σ]
  rw [ha, hb, ite_eq_left rfl, ite_eq_right (fun h => hne (e.injective h))] at h2
  exact one_ne_zero h2

/-- A finite group whose order is a power of `p` is isomorphic to a group of upper unitriangular
matrices over the field with `p` elements. -/
theorem certificate {p : ℕ} [Fact p.Prime] (H : Type*) [Group H] {k : ℕ}
    (hH : Nat.card H = p ^ k) :
    ∃ (n : ℕ) (K : Subgroup (GL (Fin n) (ZMod p))),
      (∀ g ∈ K, (∀ i, g.1 i i = 1) ∧ ∀ i j, j < i → g.1 i j = 0) ∧ Nonempty (H ≃* K) := by
  have hp : p.Prime := Fact.out
  have : Finite H := Nat.finite_of_card_ne_zero (by rw [hH]; exact (pow_pos hp.pos k).ne')
  obtain ⟨f, hf⟩ := embed (p := p) H
  obtain ⟨g, m, hm, hc⟩ := descend (p := p) (U (Nat.card H) p) f.range (index_U _)
  have hr : Nat.card f.range = p ^ k := by
    rw [← hH]; exact (Nat.card_congr (MonoidHom.ofInjective hf).toEquiv).symm
  -- the full power of `p` in `|H|` is `|H|`, so the intersection is all of `H`
  have hm1 : m = 1 := by
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).mp (hr ▸ Dvd.intro _ hc.symm : m ∣ p ^ k)
    rcases i with - | i
    · simpa using hi
    · exact absurd (hi ▸ dvd_pow_self p i.succ_ne_zero) hm
  rw [hm1, one_mul] at hc
  have hle : f.range ≤ MulAut.conj g • U (Nat.card H) p :=
    inf_eq_left.mp (eq_of_le_of_card_ge inf_le_left hc.le)
  refine ⟨Nat.card H, MulAut.conj g⁻¹ • f.range, fun x hx => ?_,
    ⟨(MonoidHom.ofInjective hf).trans (equivSMul (MulAut.conj g⁻¹) f.range)⟩⟩
  rw [mem_pointwise_smul_iff_inv_smul_mem, map_inv, inv_inv] at hx
  have h2 := hle hx
  rw [smul_mem_pointwise_smul_iff] at h2
  exact h2

end Arche.Developments.SylowFlagsWhatEachOneBelongsTo.Claim04
