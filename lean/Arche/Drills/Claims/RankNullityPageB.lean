import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-! Certificates for claims on the page of `grp.linear.rank-nullity`. -/

set_option autoImplicit false

namespace Arche.Drills.Claims.RankNullityPageB

open Module

/-- The map `(u, w) ↦ u + w` from `U × W` to `V`, for two subspaces `U` and `W` of `V`. -/
def addMap {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (U W : Submodule K V) :
    (U × W) →ₗ[K] V :=
  U.subtype.coprod W.subtype

/-- The map `(x, y) ↦ (y, 0)` of the plane to itself. -/
def shiftMap (K : Type*) [Field K] : (K × K) →ₗ[K] (K × K) :=
  (LinearMap.snd K K K).prod 0

/-- The kernel of `(u, w) ↦ u + w` is a copy of `U ∩ W`, by `u ↦ (u, -u)`. -/
def kerAddMap {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (U W : Submodule K V) :
    (U ⊓ W : Submodule K V) ≃ₗ[K] LinearMap.ker (addMap U W) where
  toFun u := ⟨(⟨u, u.2.1⟩, ⟨-u, W.neg_mem u.2.2⟩), by simp [addMap]⟩
  map_add' u v := Subtype.ext <| Prod.ext (Subtype.ext rfl) (Subtype.ext (neg_add u.1 v.1))
  map_smul' a u := Subtype.ext <| Prod.ext (Subtype.ext rfl) (Subtype.ext (smul_neg a u.1).symm)
  invFun p := ⟨p.1.1, p.1.1.2, by
    have h : (p.1.1 : V) + p.1.2 = 0 := p.2
    rw [eq_neg_of_add_eq_zero_left h]
    exact W.neg_mem p.1.2.2⟩
  left_inv u := rfl
  right_inv p := by
    have h : (p.1.1 : V) + p.1.2 = 0 := p.2
    exact Subtype.ext <| Prod.ext (Subtype.ext rfl)
      (Subtype.ext (neg_eq_of_add_eq_zero_right h))

/-- `grp.linear.rank-nullity#neighbours`: the sum map of two subspaces, with its image and its
kernel; a map of the plane whose kernel and image are the same line; the count for a homomorphism
from a finite group; doubling on `ℤ/4`, whose kernel has no partner; and the solutions of
`A v = b₀`, a translate of a subspace of dimension `n - r`. -/
theorem neighbours :
    (∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (U W : Submodule K V),
      (∀ p : U × W, addMap U W p = p.1 + p.2) ∧
      LinearMap.range (addMap U W) = U ⊔ W ∧
      (∀ p : U × W, p ∈ LinearMap.ker (addMap U W) ↔
        ∃ u ∈ U ⊓ W, (p.1 : V) = u ∧ (p.2 : V) = -u) ∧
      Nonempty (LinearMap.ker (addMap U W) ≃ₗ[K] (U ⊓ W : Submodule K V))) ∧
    (∀ (K : Type*) [Field K], (∀ x y : K, shiftMap K (x, y) = (y, 0)) ∧
      LinearMap.ker (shiftMap K) = LinearMap.range (shiftMap K) ∧
      finrank K (LinearMap.ker (shiftMap K)) = 1) ∧
    (∀ {G H : Type*} [Group G] [Finite G] [Group H] (f : G →* H),
      Nat.card G = Nat.card f.ker * Nat.card f.range) ∧
    (¬ ∃ C : AddSubgroup (ZMod 4), ∀ g : ZMod 4,
      ∃! p : ZMod 4 × ZMod 4, 2 * p.1 = 0 ∧ p.2 ∈ C ∧ g = p.1 + p.2) ∧
    (∀ {K m : Type*} [Field K] {n : ℕ} (A : Matrix m (Fin n) K) (b : Fin n → K)
      (b₀ : m → K), A.mulVec b = b₀ →
      ∃ N : Submodule K (Fin n → K), finrank K N = n - A.rank ∧
        {v | A.mulVec v = b₀} = (fun u => b + u) '' (N : Set (Fin n → K))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K V _ _ _ U W
    refine ⟨fun _ => rfl, ?_, fun p => ⟨fun h => ?_, ?_⟩, ⟨(kerAddMap U W).symm⟩⟩
    · rw [addMap, LinearMap.range_coprod, Submodule.range_subtype, Submodule.range_subtype]
    · have h : (p.1 : V) + p.2 = 0 := h
      refine ⟨p.1, ⟨p.1.2, ?_⟩, rfl, (neg_eq_of_add_eq_zero_right h).symm⟩
      rw [eq_neg_of_add_eq_zero_left h]
      exact W.neg_mem p.2.2
    · rintro ⟨u, -, h₁, h₂⟩
      change (p.1 : V) + p.2 = 0
      rw [h₁, h₂, add_neg_cancel]
  · intro K _
    have hk : LinearMap.ker (shiftMap K) = LinearMap.range (LinearMap.inl K K K) := by
      ext ⟨x, y⟩
      simp [shiftMap, eq_comm]
    refine ⟨fun _ _ => rfl, ?_, ?_⟩
    · ext ⟨x, y⟩
      simp [shiftMap, eq_comm]
    · rw [hk, LinearMap.finrank_range_of_inj LinearMap.inl_injective, finrank_self]
  · intro G H _ _ _ f
    rw [← f.ker.card_mul_index, Subgroup.index_ker]
  · rintro ⟨C, hC⟩
    by_cases h2 : (2 : ZMod 4) ∈ C
    · obtain ⟨p, -, hp⟩ := hC 2
      have h₁ := hp (2, 0) ⟨by decide, C.zero_mem, by decide⟩
      have h₂ := hp (0, 2) ⟨by decide, h2, by decide⟩
      exact absurd (h₁.trans h₂.symm) (by decide)
    · obtain ⟨⟨a, c⟩, ⟨ha, hc, e⟩, -⟩ := hC 1
      have key : ∀ a c : ZMod 4, 2 * a = 0 → 1 = a + c → c + c = 2 := by decide
      exact h2 (key a c ha e ▸ C.add_mem hc hc)
  · intro K m _ n A b b₀ hb
    refine ⟨LinearMap.ker A.mulVecLin, ?_, ?_⟩
    · have := A.mulVecLin.finrank_range_add_finrank_ker
      rw [finrank_fin_fun] at this
      rw [Matrix.finrank_range_mulVecLin] at this
      omega
    · ext v
      simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, LinearMap.mem_ker,
        Matrix.mulVecLin_apply]
      constructor
      · intro hv
        exact ⟨v - b, by rw [Matrix.mulVec_sub, hv, hb, sub_self], by abel⟩
      · rintro ⟨u, hu, rfl⟩
        rw [Matrix.mulVec_add, hu, hb, add_zero]

/-- The map `(x, y, z) ↦ x + y + z` over the field with two elements. -/
def sumMap : (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  ∑ i, LinearMap.proj i

/-- A subspace is a partner of the kernel of the sum exactly if it is the line of a vector with the
sum `1`. -/
theorem partner_iff (C : Submodule (ZMod 2) (Fin 3 → ZMod 2)) :
    (∀ v, ∃! p : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2),
      p.1 ∈ LinearMap.ker sumMap ∧ p.2 ∈ C ∧ v = p.1 + p.2) ↔
    ∃ c : Fin 3 → ZMod 2, sumMap c = 1 ∧ C = Submodule.span (ZMod 2) {c} := by
  have two : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  constructor
  · intro h
    have inj : ∀ d ∈ C, sumMap d = 0 → d = 0 := by
      intro d hd h0
      obtain ⟨p, -, hp⟩ := h d
      have h₁ := hp (d, 0) ⟨h0, C.zero_mem, by simp⟩
      have h₂ := hp (0, d) ⟨by simp, hd, by simp⟩
      exact congrArg Prod.fst (h₁.trans h₂.symm)
    obtain ⟨⟨a, c⟩, ⟨ha, hc, e⟩, -⟩ := h (Pi.single 0 1)
    have hc1 : sumMap c = 1 := by
      have := congrArg sumMap e
      rw [map_add, LinearMap.mem_ker.1 ha, zero_add] at this
      rw [← this]
      decide
    refine ⟨c, hc1, le_antisymm (fun d hd => ?_) ?_⟩
    · rw [Submodule.mem_span_singleton]
      refine ⟨sumMap d, ?_⟩
      have := inj (d - sumMap d • c) (C.sub_mem hd (C.smul_mem _ hc)) (by simp [hc1])
      exact (sub_eq_zero.1 this).symm
    · rwa [Submodule.span_singleton_le_iff_mem]
  · rintro ⟨c, hc, rfl⟩ v
    refine ⟨(v - sumMap v • c, sumMap v • c), ⟨by simp [hc],
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self c), by simp⟩, ?_⟩
    rintro ⟨a, d⟩ ⟨ha, hd, rfl⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hd
    have ha : sumMap a = 0 := ha
    simp [ha, hc]

/-- `grp.linear.rank-nullity#four-partners`: over the field with two elements the kernel of
`(x, y, z) ↦ x + y + z` has exactly four partners. -/
theorem four_partners :
    (∀ x y z : ZMod 2, sumMap ![x, y, z] = x + y + z) ∧
    Nat.card {C : Submodule (ZMod 2) (Fin 3 → ZMod 2) //
      ∀ v, ∃! p : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2),
        p.1 ∈ LinearMap.ker sumMap ∧ p.2 ∈ C ∧ v = p.1 + p.2} = 4 := by
  refine ⟨fun x y z => by simp [sumMap, Fin.sum_univ_three], ?_⟩
  have e : {c : Fin 3 → ZMod 2 // sumMap c = 1} ≃ {C : Submodule (ZMod 2) (Fin 3 → ZMod 2) //
      ∀ v, ∃! p : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2),
        p.1 ∈ LinearMap.ker sumMap ∧ p.2 ∈ C ∧ v = p.1 + p.2} := by
    refine Equiv.ofBijective
      (fun c => ⟨Submodule.span (ZMod 2) {c.1}, (partner_iff _).2 ⟨c.1, c.2, rfl⟩⟩) ⟨?_, ?_⟩
    · rintro ⟨c, hc⟩ ⟨d, hd⟩ h
      have h : Submodule.span (ZMod 2) {c} = Submodule.span (ZMod 2) {d} := congrArg Subtype.val h
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1
        (h ▸ Submodule.mem_span_singleton_self c : c ∈ Submodule.span (ZMod 2) {d})
      have : t = 1 := by
        have := congrArg sumMap ht
        rwa [map_smul, hc, hd, smul_eq_mul, mul_one] at this
      rw [this, one_smul] at ht
      exact Subtype.ext ht.symm
    · rintro ⟨C, hC⟩
      obtain ⟨c, hc, rfl⟩ := (partner_iff C).1 hC
      exact ⟨⟨c, hc⟩, rfl⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

open Polynomial

/-- The map `p ↦ p(x + 1) - p(x)` on polynomials with rational coefficients. -/
noncomputable def diff : ℚ[X] →ₗ[ℚ] ℚ[X] :=
  Polynomial.taylor 1 - LinearMap.id

/-- The difference of `p` is `p(x + 1) - p(x)`. -/
theorem diff_apply (p : ℚ[X]) : diff p = p.comp (X + 1) - p := by
  simp [diff, Polynomial.taylor_apply]

/-- Only the constants have the difference `0`. -/
theorem diff_eq_zero_iff (p : ℚ[X]) : diff p = 0 ↔ ∃ c : ℚ, p = C c := by
  constructor
  · intro h
    refine ⟨p.eval 0, Polynomial.eq_of_infinite_eval_eq _ _ ?_⟩
    have step : ∀ x : ℚ, p.eval (x + 1) = p.eval x := fun x => by
      have := congrArg (Polynomial.eval x) h
      rw [diff_apply] at this
      simpa [sub_eq_zero] using this
    have all : ∀ k : ℕ, p.eval (k : ℚ) = p.eval 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.cast_succ, step, ih]
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono ?_
    rintro _ ⟨k, rfl⟩
    simp [all k]
  · rintro ⟨c, rfl⟩
    simp [diff_apply]

/-- The difference lowers the degree. -/
theorem diff_mem {n : ℕ} {p : ℚ[X]} (hp : p ∈ degreeLT ℚ (n + 1)) : diff p ∈ degreeLT ℚ n := by
  rw [mem_degreeLT] at hp ⊢
  rw [degree_lt_iff_coeff_zero] at hp ⊢
  intro k hk
  rcases hk.eq_or_lt with rfl | hk
  · have hd : p.natDegree ≤ n := natDegree_le_iff_coeff_eq_zero.2 fun N hN => hp N hN
    have h1 : (X + 1 : ℚ[X]).natDegree = 1 := natDegree_X_add_C 1
    rw [diff_apply, coeff_sub, sub_eq_zero]
    rcases hd.eq_or_lt with hd | hd
    · have := coeff_comp_degree_mul_degree (p := p) (q := X + 1) (by rw [h1]; exact one_ne_zero)
      have hl : (X + 1 : ℚ[X]).leadingCoeff = 1 := leadingCoeff_X_add_C 1
      rw [h1, mul_one, hd, hl, one_pow, mul_one, ← hd] at this
      rw [← hd, this]; rfl
    · rw [coeff_eq_zero_of_natDegree_lt hd, coeff_eq_zero_of_natDegree_lt]
      rwa [natDegree_comp, h1, mul_one]
  · have h1 : (X + 1 : ℚ[X]).natDegree = 1 := natDegree_X_add_C 1
    have hd : p.natDegree ≤ n := natDegree_le_iff_coeff_eq_zero.2 fun N hN => hp N hN
    rw [diff_apply, coeff_sub, hp k hk, coeff_eq_zero_of_natDegree_lt, sub_zero]
    rw [natDegree_comp, h1, mul_one]
    omega

/-- Every polynomial of degree less than `n` is a difference of one of degree less than `n + 1`:
the kernel has dimension `1`, so the image has dimension `n`. -/
theorem diff_surj {n : ℕ} {q : ℚ[X]} (hq : q ∈ degreeLT ℚ n) :
    ∃ p ∈ degreeLT ℚ (n + 1), diff p = q := by
  let D : degreeLT ℚ (n + 1) →ₗ[ℚ] degreeLT ℚ n := diff.restrict fun _ => diff_mem
  have fr : ∀ k : ℕ, finrank ℚ (degreeLT ℚ k) = k := fun k => by
    rw [(degreeLTEquiv ℚ k).finrank_eq, finrank_fin_fun]
  have : ∀ k : ℕ, FiniteDimensional ℚ (degreeLT ℚ k) := fun k =>
    (degreeLTEquiv ℚ k).symm.finiteDimensional
  let one : degreeLT ℚ (n + 1) := ⟨1, by
    rw [mem_degreeLT, degree_one]; exact_mod_cast Nat.succ_pos n⟩
  have hone : one ≠ 0 := fun h => one_ne_zero (congrArg Subtype.val h)
  have hker : finrank ℚ (LinearMap.ker D) ≤ 1 := by
    have hle : LinearMap.ker D ≤ Submodule.span ℚ {one} := by
      intro p hp
      obtain ⟨c, hc⟩ := (diff_eq_zero_iff p.1).1 (congrArg Subtype.val hp)
      rw [Submodule.mem_span_singleton]
      refine ⟨c, Subtype.ext ?_⟩
      change c • (1 : ℚ[X]) = p.1
      rw [hc, smul_eq_C_mul, mul_one]
    exact (Submodule.finrank_mono hle).trans (finrank_span_singleton hone).le
  have hsum := D.finrank_range_add_finrank_ker
  have hrange := Submodule.finrank_le (LinearMap.range D)
  rw [fr] at hsum hrange
  have htop : LinearMap.range D = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [fr]; omega)
  obtain ⟨p, hp⟩ := LinearMap.range_eq_top.1 htop ⟨q, hq⟩
  exact ⟨p.1, p.2, congrArg Subtype.val hp⟩

/-- `grp.linear.rank-nullity#difference`: every rational polynomial `q` is `p(x + 1) - p(x)` for a
rational polynomial `p`, of degree at most `n + 1` if `q` has degree at most `n`; the solutions are
exactly the polynomials that differ from one of them by a constant; and only the constants have the
difference `0`. -/
theorem difference :
    (∀ q : ℚ[X], ∃ p : ℚ[X], p.comp (X + 1) - p = q) ∧
    (∀ (n : ℕ) (q : ℚ[X]), q.degree ≤ n → ∃ p : ℚ[X], p.comp (X + 1) - p = q ∧
      p.degree ≤ (n + 1 : ℕ)) ∧
    (∀ q p p' : ℚ[X], p.comp (X + 1) - p = q →
      (p'.comp (X + 1) - p' = q ↔ ∃ c : ℚ, p' = p + C c)) ∧
    (∀ q p : ℚ[X], p.comp (X + 1) - p = q → ∀ n : ℕ, q.degree ≤ n → p.degree ≤ (n + 1 : ℕ)) ∧
    (∀ p : ℚ[X], p.comp (X + 1) - p = 0 ↔ ∃ c : ℚ, p = C c) := by
  have lt : ∀ (n : ℕ) (q : ℚ[X]), q ∈ degreeLT ℚ (n + 1) ↔ q.degree ≤ n := fun n q => by
    rw [mem_degreeLT, degree_lt_iff_coeff_zero, degree_le_iff_coeff_zero]
    exact forall_congr' fun m => by rw [Nat.cast_lt, Nat.succ_le_iff]
  have ex : ∀ (n : ℕ) (q : ℚ[X]), q.degree ≤ n → ∃ p : ℚ[X], p.comp (X + 1) - p = q ∧
      p.degree ≤ (n + 1 : ℕ) := by
    intro n q hq
    obtain ⟨p, hp, e⟩ := diff_surj ((lt n q).2 hq)
    exact ⟨p, by rw [← diff_apply, e], (lt _ p).1 hp⟩
  have uniq : ∀ q p p' : ℚ[X], p.comp (X + 1) - p = q →
      (p'.comp (X + 1) - p' = q ↔ ∃ c : ℚ, p' = p + C c) := by
    rintro q p p' rfl
    rw [← diff_apply, ← diff_apply, ← sub_eq_zero, ← map_sub, diff_eq_zero_iff]
    simp only [sub_eq_iff_eq_add']
  refine ⟨fun q => ?_, ex, uniq, ?_, fun p => by rw [← diff_apply, diff_eq_zero_iff]⟩
  · obtain ⟨p, hp, -⟩ := ex q.natDegree q degree_le_natDegree
    exact ⟨p, hp⟩
  · intro q p hp n hq
    obtain ⟨p₀, h₀, hd⟩ := ex n q hq
    obtain ⟨c, rfl⟩ := (uniq q p₀ p h₀).1 hp
    refine (degree_add_le _ _).trans (max_le hd (degree_C_le.trans ?_))
    exact_mod_cast Nat.zero_le _

/-- `grp.linear.rank-nullity#two-steps`: what `T` makes of the kernel of `S ∘ T`, the dimension of
that kernel, the bound by the sum of the two kernels, and when the bound is reached. -/
theorem two_steps {K U V W : Type*} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K U] [FiniteDimensional K V]
    (T : U →ₗ[K] V) (S : V →ₗ[K] W) :
    (LinearMap.ker (S ∘ₗ T)).map T = LinearMap.ker S ⊓ LinearMap.range T ∧
    finrank K (LinearMap.ker (S ∘ₗ T)) = finrank K (LinearMap.ker T) +
      finrank K (LinearMap.ker S ⊓ LinearMap.range T : Submodule K V) ∧
    finrank K (LinearMap.ker (S ∘ₗ T)) ≤
      finrank K (LinearMap.ker T) + finrank K (LinearMap.ker S) ∧
    (finrank K (LinearMap.ker (S ∘ₗ T)) =
      finrank K (LinearMap.ker T) + finrank K (LinearMap.ker S) ↔
      LinearMap.ker S ≤ LinearMap.range T) := by
  have hmap : (LinearMap.ker (S ∘ₗ T)).map T = LinearMap.ker S ⊓ LinearMap.range T := by
    rw [LinearMap.ker_comp, Submodule.map_comap_eq, inf_comm]
  have hdim : finrank K (LinearMap.ker (S ∘ₗ T)) = finrank K (LinearMap.ker T) +
      finrank K (LinearMap.ker S ⊓ LinearMap.range T : Submodule K V) := by
    have h := (T.domRestrict (LinearMap.ker (S ∘ₗ T))).finrank_range_add_finrank_ker
    have hle : LinearMap.ker T ≤ LinearMap.ker (S ∘ₗ T) := LinearMap.ker_le_ker_comp T S
    rw [LinearMap.range_domRestrict, hmap, LinearMap.ker_domRestrict,
      (Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at h
    omega
  have hle := Submodule.finrank_mono
    (inf_le_left : LinearMap.ker S ⊓ LinearMap.range T ≤ LinearMap.ker S)
  refine ⟨hmap, hdim, by omega, fun h => ?_, fun h => by rw [hdim, inf_eq_left.2 h]⟩
  exact inf_eq_left.1 (Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega))

end Arche.Drills.Claims.RankNullityPageB
