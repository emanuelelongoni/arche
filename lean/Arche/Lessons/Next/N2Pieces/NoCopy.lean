import Arche.Lessons.Next.N2Pieces.Factors
import Arche.Lessons.Next.N2Pieces.Cut
import Arche.Lessons.Next.N2Renaming.NormalInSym
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.IsSubnormal

/-! # A group with last pieces is no copy of a part of itself

Certificate for `grp.pieces.no-copy.proof`. A composition series is a `GroupCompositionSeries` of
TauCeti, for groups that may be infinite, and its length is the number of factors `l`. That two
series of one group have the same length is Jordan–Hölder. The additivity of `l` is proved in
`Arche.Lessons.Next.N2Pieces.Cut`. -/

namespace Arche.Lessons.Next.N2Pieces.NoCopy

open TauCeti Subgroup Cut

universe u v
variable {G : Type u} [Group G]

/-! ### Step 1 -/

/-- Part (a). -/
theorem partA (s : GroupCompositionSeries G) (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) :
    ¬ Nonempty (G ⧸ N ≃* G) := by
  rintro ⟨e⟩
  obtain ⟨t, w, len⟩ := cut s N
  obtain ⟨w', hw⟩ := transport e s
  rw [w'.length_eq w] at hw
  have := trivial_of_length t (by omega)
  exact hN (eq_bot_of_subsingleton N)

/-- A subnormal subgroup has a composition series, and a shorter one if it is not the whole group. -/
theorem subnormal_shorter (s : GroupCompositionSeries G) {H : Subgroup G} (hH : H.IsSubnormal) :
    ∃ t : GroupCompositionSeries H, t.length ≤ s.length ∧ (H ≠ ⊤ → t.length < s.length) := by
  induction hH with
  | top =>
    obtain ⟨t, ht⟩ := transport (topEquiv : (⊤ : Subgroup G) ≃* G) s
    exact ⟨t, ht.le, fun h => (h rfl).elim⟩
  | step H K le _ nor ih =>
    obtain ⟨r, hr, hr'⟩ := ih
    obtain ⟨t, w, len⟩ := cut r (H.subgroupOf K)
    obtain ⟨t', ht'⟩ := transport (subgroupOfEquivOfLe le).symm t
    refine ⟨t', by omega, fun ne => ?_⟩
    by_cases e : H = K
    · have := hr' (e ▸ ne)
      omega
    · -- `K / H` is not trivial
      have : w.length ≠ 0 := fun zero => by
        have := trivial_of_length w zero
        exact e (le_antisymm le (subgroupOf_eq_top.1 (QuotientGroup.subsingleton_iff.1 this)))
      omega

/-- Part (b). -/
theorem partB (s : GroupCompositionSeries G) {H : Subgroup G} (hH : H.IsSubnormal) (ne : H ≠ ⊤) :
    ¬ Nonempty (H ≃* G) := by
  rintro ⟨e⟩
  obtain ⟨t, -, lt⟩ := subnormal_shorter s hH
  obtain ⟨t', ht'⟩ := transport e s
  have := t.length_eq t'
  have := lt ne
  omega

/-! ### Step 2: the even finitary permutations of `{1, 2, 3, …}` -/

section Even
open Equiv Equiv.Perm Permutations.FinitaryInSymmetric

/-- The even permutations of `{1, 2, 3, …}` that move only finitely many points. -/
noncomputable abbrev E : Subgroup (Perm ℕ+) := evenFinitary ℕ+

theorem E_simple : IsSimpleGroup E := by
  classical
  obtain ⟨v, hv⟩ := Infinite.exists_subset_card_eq ℕ+ 5
  rw [E, evenFinitary_eq_finitaryAlt]
  exact Permutations.FinitaryAlternating.simple_of_five v hv.ge

/-- The subgroup of the permutations that fix the point `1`. -/
noncomputable def fixOne : Subgroup E where
  carrier := {σ | (σ : Perm ℕ+) 1 = 1}
  one_mem' := rfl
  mul_mem' {σ τ} hσ hτ := by
    change (σ : Perm ℕ+) ((τ : Perm ℕ+) 1) = 1
    rw [show (τ : Perm ℕ+) 1 = 1 from hτ]; exact hσ
  inv_mem' {σ} hσ := by
    change (σ : Perm ℕ+)⁻¹ 1 = 1
    rw [Perm.inv_eq_iff_eq]; exact (show (σ : Perm ℕ+) 1 = 1 from hσ).symm

/-- The bijection `k ↦ k + 1` from `{1, 2, 3, …}` to `{2, 3, 4, …}`. -/
noncomputable def next : ℕ+ ≃ {k : ℕ+ // k ≠ 1} :=
  Equiv.ofBijective (fun k => ⟨k + 1, (PNat.lt_add_left 1 k).ne'⟩)
    ⟨fun a b h => add_right_cancel (congrArg Subtype.val h), fun k => by
      obtain ⟨m, hm⟩ := PNat.exists_eq_succ_of_ne_one k.2
      exact ⟨m, Subtype.ext hm.symm⟩⟩

theorem next_apply (k : ℕ+) : (next k : ℕ+) = k + 1 := rfl

/-- The permutation of `{2, 3, 4, …}` that belongs to `σ`, with `1` fixed. -/
noncomputable def shift : Perm ℕ+ →* Perm ℕ+ := extendDomainHom next

theorem shift_next (σ : Perm ℕ+) (k : ℕ+) : shift σ (next k) = next (σ k) :=
  extendDomain_apply_image σ next k

theorem shift_one (σ : Perm ℕ+) : shift σ 1 = 1 :=
  extendDomain_apply_not_subtype σ next (by simp)

theorem ext_next {σ τ : Perm ℕ+} (one : σ 1 = τ 1) (h : ∀ k, σ (next k) = τ (next k)) : σ = τ := by
  ext1 k
  by_cases hk : k = 1
  · rw [hk, one]
  · have := h (next.symm ⟨k, hk⟩)
    rwa [next.apply_symm_apply] at this

theorem shift_swap (x y : ℕ+) : shift (swap x y) = swap (next x : ℕ+) (next y) := by
  refine ext_next ?_ fun k => ?_
  · rw [shift_one, swap_apply_of_ne_of_ne (next x).2.symm (next y).2.symm]
  · rw [shift_next]
    exact (Function.Injective.swap_apply (f := fun k => (next k : ℕ+))
      (Subtype.val_injective.comp next.injective) x y k).symm

theorem shift_isSwap {τ : Perm ℕ+} (h : τ.IsSwap) : (shift τ).IsSwap := by
  obtain ⟨x, y, xy, rfl⟩ := h
  exact ⟨next x, next y, fun e => xy (next.injective (Subtype.ext e)), shift_swap x y⟩

theorem shift_even (σ : Perm ℕ+) (hσ : σ ∈ finitary ℕ+) : shift σ ∈ E ↔ σ ∈ E := by
  obtain ⟨l, swaps, rfl⟩ := exists_swaps hσ
  have parity (l : List (Perm ℕ+)) (h : ∀ τ ∈ l, τ.IsSwap) : l.prod ∈ E ↔ Even l.length := by
    refine ⟨fun hE => ?_, fun even => mem_evenFinitary.2 ⟨l, h, even, rfl⟩⟩
    obtain ⟨l', h', even', e⟩ := mem_evenFinitary.1 hE
    obtain ⟨m, a⟩ := finSign_list l h
    obtain ⟨m', b⟩ := finSign_list l' h'
    have : finSign ⟨l.prod, m⟩ = finSign ⟨l'.prod, m'⟩ := congrArg finSign (Subtype.ext e.symm)
    rw [a, b, even'.neg_one_pow] at this
    by_contra odd
    rw [(Nat.not_even_iff_odd.1 odd).neg_one_pow] at this
    exact absurd this (by decide)
  rw [map_list_prod, parity _ (by
    intro τ hτ
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 hτ
    exact shift_isSwap (swaps ρ hρ)), parity l swaps, List.length_map]

/-- The bijection carries the group to the subgroup that fixes `1`. -/
theorem copy : Nonempty (fixOne ≃* E) := by
  let f : E →* fixOne :=
    { toFun := fun σ => ⟨⟨shift σ, (shift_even σ (evenFinitary_le _ σ.2)).2 σ.2⟩, shift_one σ⟩
      map_one' := Subtype.ext (Subtype.ext (map_one shift))
      map_mul' := fun σ τ => Subtype.ext (Subtype.ext (map_mul shift _ _)) }
  refine ⟨(MulEquiv.ofBijective f ⟨fun σ τ h => ?_, ?_⟩).symm⟩
  · exact Subtype.ext (extendDomainHom_injective next
      (congrArg (fun x : fixOne => (x.1.1 : Perm ℕ+)) h))
  · rintro ⟨⟨τ, hE⟩, h1⟩
    have h1 : τ 1 = 1 := h1
    have ne (k : ℕ+) : τ k ≠ 1 ↔ k ≠ 1 := by
      rw [not_iff_not]
      exact ⟨fun h => τ.injective (h.trans h1.symm), fun h => by rw [h, h1]⟩
    let σ : Perm ℕ+ := next.trans ((τ.subtypePerm (p := fun k => k ≠ 1) ne).trans next.symm)
    have e : shift σ = τ := ext_next (by rw [shift_one, h1]) fun k => by
      rw [shift_next]
      simp [σ]
    have fin : σ ∈ finitary ℕ+ := by
      have : (moved τ).Finite := evenFinitary_le _ hE
      refine Set.Finite.of_injOn (f := fun k => (next k : ℕ+)) (fun k hk => ?_)
        ((Subtype.val_injective.comp next.injective).injOn) this
      intro h
      refine hk (next.injective (Subtype.ext ?_))
      rw [← shift_next, e]; exact h
    exact ⟨⟨σ, (shift_even σ fin).1 (e ▸ hE)⟩, Subtype.ext (Subtype.ext e)⟩

/-- The subgroup is not the whole group, since a cycle of the points `1, 2, 3` is even. -/
theorem fixOne_ne : fixOne ≠ ⊤ := by
  intro top
  have cycle : swap (1 : ℕ+) 2 * swap 2 3 ∈ E := mem_evenFinitary.2
    ⟨[swap 1 2, swap 2 3], by simp [swap_isSwap_iff], by decide, by simp⟩
  have : (⟨_, cycle⟩ : E) ∈ fixOne := top ▸ mem_top _
  have : (swap (1 : ℕ+) 2 * swap 2 3 : Perm ℕ+) 1 = 1 := this
  exact absurd this (by decide)

end Even

/-- Part (c). -/
theorem partC : IsSimpleGroup E ∧ (∃ s : GroupCompositionSeries E, s.length = 1) ∧
    fixOne ≠ ⊤ ∧ Nonempty (fixOne ≃* E) ∧ ¬ fixOne.IsSubnormal := by
  have simple := E_simple
  let s : GroupCompositionSeries E :=
    ⟨(RelSeries.singleton _ ⊥).snoc ⊤ (isCompositionStep_bot_top (G := E)),
      RelSeries.head_snoc .., RelSeries.last_snoc ..⟩
  exact ⟨simple, ⟨s, rfl⟩, fixOne_ne, copy, fun h => partB s h fixOne_ne copy⟩

/-! ### Step 3: the rational numbers -/

/-- `grp.series.abelian-composition-series`: an abelian group with a composition series is finite. -/
theorem finite_of_abelian (comm : ∀ a b : G, a * b = b * a) (s : GroupCompositionSeries G) :
    Finite G := by
  refine Factors.finite_of_series s fun i => ?_
  have simple := s.isSimpleGroup_quotient i
  let : CommGroup (s i.succ ⧸ (s i.castSucc).subgroupOf (s i.succ)) :=
    { (inferInstance : Group (s i.succ ⧸ (s i.castSucc).subgroupOf (s i.succ))) with
      mul_comm := fun a b => by
        obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ a
        obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective _ b
        rw [← map_mul, ← map_mul]
        exact congrArg _ (Subtype.ext (comm a b)) }
  exact Nat.finite_of_card_ne_zero (CommGroup.is_simple_iff_prime_card.1 simple).ne_zero

/-- Part (d). -/
theorem partD : IsEmpty (GroupCompositionSeries (Multiplicative ℚ)) ∧
    (∀ N : AddSubgroup ℚ, N ≠ ⊥ → ¬ Nonempty (ℚ ⧸ N ≃+ ℚ)) ∧
    ∀ H : AddSubgroup ℚ, H ≠ ⊤ → ¬ Nonempty (H ≃+ ℚ) := by
  refine ⟨⟨fun s => ?_⟩, ?_, ?_⟩
  · have := finite_of_abelian (fun a b => mul_comm a b) s
    exact not_finite (α := Multiplicative ℚ)
  · rintro N hN ⟨e⟩
    obtain ⟨m, hm, m0⟩ := (AddSubgroup.bot_or_exists_ne_zero N).resolve_left hN
    -- every element of `ℚ / N` has finite order
    have torsion (x : ℚ) : ∃ k : ℕ, 0 < k ∧ k • x ∈ N := by
      refine ⟨(x / m).den, (x / m).den_pos, ?_⟩
      have : (x / m).den • x = (x / m).num • m := by
        have := Rat.den_mul_eq_num (x / m)
        rw [nsmul_eq_mul, zsmul_eq_mul, ← this]
        field_simp
      exact this ▸ N.zsmul_mem hm _
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective N (e.symm 1)
    obtain ⟨k, pos, hk⟩ := torsion x
    have zero : k • e.symm 1 = 0 := by
      rw [← hx, ← map_nsmul]
      exact (QuotientAddGroup.eq_zero_iff _).2 hk
    have := congrArg e zero
    rw [map_nsmul, e.apply_symm_apply, map_zero, nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at this
    omega
  · rintro H hH ⟨e⟩
    -- the elements of `H` can be divided in `H`
    have divide (h : ℚ) (hh : h ∈ H) (b : ℕ) (hb : 0 < b) : h / b ∈ H := by
      let h' := e.symm (e ⟨h, hh⟩ / b)
      have mult : b • h' = ⟨h, hh⟩ := by
        apply e.injective
        rw [map_nsmul, e.apply_symm_apply, nsmul_eq_mul]
        field_simp
      have : (b : ℚ) * h' = h := by
        rw [← nsmul_eq_mul]; exact congrArg Subtype.val mult
      rw [← this, mul_div_cancel_left₀ _ (by positivity)]
      exact h'.2
    refine hH ((AddSubgroup.eq_top_iff' H).2 fun q => ?_)
    let h : H := e.symm 1
    have h0 : (h : ℚ) ≠ 0 := fun zero => by
      have : h = 0 := Subtype.ext zero
      have := congrArg e this
      rw [e.apply_symm_apply, map_zero] at this
      exact one_ne_zero this
    have : q = (q / h).num • ((h : ℚ) / (q / h).den) := by
      rw [zsmul_eq_mul, ← mul_div_assoc, mul_comm, mul_div_assoc, Rat.num_div_den]
      field_simp
    rw [this]
    exact H.zsmul_mem (divide h h.2 _ (q / h).den_pos) _

/-! ### The two examples -/

/-- `ℤ` has no composition series by (b), because `2ℤ ≅ ℤ`. -/
theorem integers : IsEmpty (GroupCompositionSeries (Multiplicative ℤ)) := by
  refine ⟨fun s => ?_⟩
  let d : Multiplicative ℤ →* Multiplicative ℤ := powMonoidHom 2
  have inj : Function.Injective d := fun a b h => by
    have : 2 • Multiplicative.toAdd a = 2 • Multiplicative.toAdd b := h
    exact Multiplicative.toAdd.injective (by simpa using this)
  refine partB s (H := d.range) (Normal.isSubnormal inferInstance) (fun top => ?_)
    ⟨(MonoidHom.ofInjective inj).symm⟩
  obtain ⟨a, ha⟩ := (top ▸ mem_top (Multiplicative.ofAdd (1 : ℤ)) :
    Multiplicative.ofAdd (1 : ℤ) ∈ d.range)
  have : 2 • Multiplicative.toAdd a = (1 : ℤ) := ha
  rw [nsmul_eq_mul] at this
  push_cast at this
  omega

/-- The group of the complex numbers `z` with `z ^ (2 ^ n) = 1` for some `n`. -/
def roots : Subgroup ℂˣ where
  carrier := {z | ∃ n : ℕ, z ^ 2 ^ n = 1}
  one_mem' := ⟨0, one_pow _⟩
  mul_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m + n, by rw [mul_pow, pow_add, pow_mul, hm, one_pow, mul_comm (2 ^ m), pow_mul, hn,
      one_pow, one_mul]⟩
  inv_mem' := by
    rintro a ⟨n, hn⟩
    exact ⟨n, by rw [inv_pow, hn, inv_one]⟩

/-- Squaring maps this group onto itself with the kernel `{1, -1}`, so it has no composition series
by (a). -/
theorem roots_none : Function.Surjective (powMonoidHom 2 : roots →* roots) ∧
    (∀ z : roots, z ∈ (powMonoidHom 2 : roots →* roots).ker ↔
      ((z : ℂˣ) : ℂ) = 1 ∨ ((z : ℂˣ) : ℂ) = -1) ∧
    IsEmpty (GroupCompositionSeries roots) := by
  have surj : Function.Surjective (powMonoidHom 2 : roots →* roots) := by
    rintro ⟨z, n, hn⟩
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z : ℂ) (n := 2) (by norm_num)
    have w0 : w ≠ 0 := by
      rintro rfl
      exact z.ne_zero (by rw [← hw]; norm_num)
    have sq : (Units.mk0 w w0) ^ 2 = z := Units.ext (by simpa using hw)
    exact ⟨⟨Units.mk0 w w0, n + 1, by rw [pow_succ', pow_mul, sq, hn]⟩, Subtype.ext sq⟩
  have ker (z : roots) : z ∈ (powMonoidHom 2 : roots →* roots).ker ↔
      ((z : ℂˣ) : ℂ) = 1 ∨ ((z : ℂˣ) : ℂ) = -1 := by
    rw [MonoidHom.mem_ker, ← sq_eq_one_iff]
    exact ⟨fun h => by simpa using congrArg (fun z : roots => ((z : ℂˣ) : ℂ)) h,
      fun h => Subtype.ext (Units.ext (by simpa using h))⟩
  refine ⟨surj, ker, ⟨fun s => ?_⟩⟩
  refine partA s (powMonoidHom 2 : roots →* roots).ker (fun bot => ?_)
    ⟨QuotientGroup.quotientKerEquivOfSurjective _ surj⟩
  let m : roots := ⟨-1, 1, by norm_num⟩
  have : m ∈ (powMonoidHom 2 : roots →* roots).ker := (ker m).2 (.inr (by simp [m]))
  rw [bot, mem_bot] at this
  have : (-1 : ℂ) = 1 := by simpa [m] using congrArg (fun z : roots => ((z : ℂˣ) : ℂ)) this
  norm_num at this

/-- **`grp.pieces.no-copy.proof`.** (a) If `G` has a composition series and `N ≠ 1` is normal, then
`G / N` is not isomorphic to `G`. (b) A subnormal `H ≠ G` is not isomorphic to `G`. (c) The even
finitary permutations of `{1, 2, 3, …}` form a simple group, isomorphic to its proper subgroup of the
permutations that fix `1`. (d) `ℚ` has no composition series, but is isomorphic neither to `ℚ / N`
with `N ≠ 0` nor to a subgroup `H ≠ ℚ`. At the end the two examples. -/
theorem no_copy :
    (∀ (G : Type u) [Group G], Nonempty (GroupCompositionSeries G) →
      (∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ → ¬ Nonempty (G ⧸ N ≃* G)) ∧
      ∀ H : Subgroup G, H.IsSubnormal → H ≠ ⊤ → ¬ Nonempty (H ≃* G)) ∧
    (IsSimpleGroup E ∧ (∃ s : GroupCompositionSeries E, s.length = 1) ∧
      fixOne ≠ ⊤ ∧ Nonempty (fixOne ≃* E) ∧ ¬ fixOne.IsSubnormal) ∧
    (IsEmpty (GroupCompositionSeries (Multiplicative ℚ)) ∧
      (∀ N : AddSubgroup ℚ, N ≠ ⊥ → ¬ Nonempty (ℚ ⧸ N ≃+ ℚ)) ∧
      ∀ H : AddSubgroup ℚ, H ≠ ⊤ → ¬ Nonempty (H ≃+ ℚ)) ∧
    IsEmpty (GroupCompositionSeries (Multiplicative ℤ)) ∧
    (Function.Surjective (powMonoidHom 2 : roots →* roots) ∧
      (∀ z : roots, z ∈ (powMonoidHom 2 : roots →* roots).ker ↔
        ((z : ℂˣ) : ℂ) = 1 ∨ ((z : ℂˣ) : ℂ) = -1) ∧
      IsEmpty (GroupCompositionSeries roots)) :=
  ⟨fun _ _ ⟨s⟩ => ⟨fun N _ hN => partA s N hN, fun _ hH ne => partB s hH ne⟩,
    partC, partD, integers, roots_none⟩

end Arche.Lessons.Next.N2Pieces.NoCopy
