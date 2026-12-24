import Arche.Lessons.Ulm.HeightGroup

/-!
# An element of infinite height
-/

namespace Arche.Lessons.Ulm.InfiniteHeight

set_option linter.unusedSectionVars false

open Shared HeightGroup
open Ordinal (omega0 isSuccLimit_omega0 natCast_lt_omega0 lt_omega0)
open scoped Ordinal

section Prime
variable {p : ℕ} [hp : Fact p.Prime]

/-- An element of `ℤ/pⁿ⁺¹` that is killed by `p` is a multiple of `pⁿ`. -/
theorem killed {n : ℕ} {z : ZMod (p ^ (n + 1))} (h : p • z = 0) : ∃ j : ℤ, z = j • ((p : ZMod (p ^ (n + 1))) ^ n) := by
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective z
  have h1 : ((p * m : ℤ) : ZMod (p ^ (n + 1))) = 0 := by
    rw [nsmul_eq_mul] at h; push_cast; exact h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
  push_cast at h1
  rw [pow_succ', mul_dvd_mul_iff_left (Int.natCast_ne_zero.2 hp.out.ne_zero)] at h1
  obtain ⟨j, rfl⟩ := h1
  exact ⟨j, by push_cast; rw [zsmul_eq_mul, mul_comm]⟩

/-- An element of the direct sum that is killed by `p` is divisible by `pᵐ` if and only if its first
`m` components are `0`. -/
theorem divisible_iff {b : S p} (hb : p • b = 0) (m : ℕ) :
    (∃ b', p ^ m • b' = b) ↔ ∀ i < m, b i = 0 := by
  classical
  constructor
  · rintro ⟨b', rfl⟩ i hi
    rw [DFinsupp.smul_apply, nsmul_eq_mul, show ((p ^ m : ℕ) : ZMod (p ^ (i + 1))) = 0 from
      (ZMod.natCast_eq_zero_iff _ _).2 (pow_dvd_pow p hi), zero_mul]
  · intro h
    have h1 (n : ℕ) : ∃ g : ZMod (p ^ (n + 1)), p ^ m • g = b n ∧ (b n = 0 → g = 0) := by
      by_cases h0 : b n = 0
      · exact ⟨0, by rw [h0, smul_zero], fun _ => rfl⟩
      have hn : m ≤ n := not_lt.1 fun h' => h0 (h n h')
      obtain ⟨j, hj⟩ := killed (z := b n) (by rw [← DFinsupp.smul_apply, hb]; rfl)
      refine ⟨j • (p ^ (n - m) : ZMod _), ?_, fun h => absurd h h0⟩
      rw [hj, smul_comm, nsmul_eq_mul]
      push_cast
      rw [← pow_add, Nat.add_sub_cancel' hn]
    choose g hg hg0 using h1
    refine ⟨DFinsupp.mk b.support fun n => g n, ?_⟩
    ext1 n
    rw [DFinsupp.smul_apply, DFinsupp.mk_apply]
    split_ifs with hn
    · exact hg n
    · rw [smul_zero, DFinsupp.notMem_support_iff.1 hn]

theorem single_ne (k : ℕ) : (p : ZMod (p ^ (k + 1))) ^ k ≠ 0 := by
  rw [← Nat.cast_pow, Ne, ZMod.natCast_eq_zero_iff]
  exact (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).not.2 (by omega)

/-- `c` has infinite height, so `x ∈ pᵐA` if and only if the image of `x` is divisible by `pᵐ`. -/
theorem mem_iff {π : A p →+ S p} (hs : Function.Surjective π)
    (hker : ∀ x, π x = 0 ↔ x ∈ AddSubgroup.zmultiples (c p)) (m : ℕ) (x : A p) :
    (∃ y, p ^ m • y = x) ↔ ∃ b, p ^ m • b = π x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨π y, (map_nsmul π _ y).symm⟩
  · rintro ⟨b, hb⟩
    obtain ⟨y, rfl⟩ := hs b
    obtain ⟨k, hk⟩ := (hker (x - p ^ m • y)).1 (by rw [map_sub, map_nsmul, hb, sub_self])
    refine ⟨y + k • p • a p m, ?_⟩
    have hk' : k • c p = x - p ^ m • y := hk
    rw [smul_add, smul_comm (p ^ m) k, ← mul_smul, ← pow_succ, p_a, hk']; abel

theorem c_mem_omega : c p ∈ D p (A p) ω := by
  rw [mem_D_omega]
  exact fun n => ⟨p • a p n, by rw [← mul_smul, ← pow_succ, p_a]⟩

/-- In the direct sum only `0` is divisible by all powers of `p`. -/
theorem S_omega : D p (S p) ω = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun b hb => ?_
  ext1 n
  obtain ⟨b', rfl⟩ := (mem_D_omega b).1 hb (n + 1)
  rw [DFinsupp.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]; rfl

/-- `A_ω = ⟨c⟩`. -/
theorem A_omega : D p (A p) ω = AddSubgroup.zmultiples (c p) := by
  obtain ⟨π, hs, hker, -⟩ := projection (p := p)
  refine le_antisymm (fun x hx => (hker x).1 ?_) (AddSubgroup.zmultiples_le_of_mem c_mem_omega)
  have : π x ∈ D p (S p) ω := (mem_D_omega _).2 fun n =>
    (mem_iff hs hker n x).1 ((mem_D_omega x).1 hx n)
  rwa [S_omega, AddSubgroup.mem_bot] at this

theorem A_omega_succ : D p (A p) (ω + 1) = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := mem_D_succ.1 hx
  rw [A_omega] at hy
  obtain ⟨k, rfl⟩ := hy
  change p • k • c p = 0
  rw [smul_comm, p_c, smul_zero]

/-- For an element killed by `p` that is written with the numbers `jₙ`, the sum of the `jₙ` with
`n ≥ 1` is divisible by `p`, and conversely. -/
theorem killed_iff (j₀ : ℤ) (j : ℕ →₀ ℤ) :
    p • (j₀ • c p + j.sum fun n k => k • p ^ n • a p n) = 0 ↔ (p : ℤ) ∣ j.sum fun _ k => k := by
  have h : p • (j₀ • c p + j.sum fun n k => k • p ^ n • a p n) = (j.sum fun _ k => k) • c p := by
    rw [smul_add, smul_comm, p_c, smul_zero, zero_add, Finsupp.sum, Finset.smul_sum, Finsupp.sum,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [smul_comm p, ← mul_smul p, ← pow_succ', p_a]
  rw [h, ← addOrderOf_dvd_iff_zsmul_eq_zero, order_c]

/-- An element of `A[p]` has this form. -/
theorem killed_form (x : A p) (hx : p • x = 0) :
    ∃ (j₀ : ℤ) (j : ℕ →₀ ℤ), x = j₀ • c p + j.sum fun n k => k • p ^ n • a p n := by
  classical
  obtain ⟨π, hs, hker, ha⟩ := projection (p := p)
  have h1 (n : ℕ) : ∃ j : ℤ, π x n = j • ((p : ZMod (p ^ (n + 1))) ^ n) ∧ (π x n = 0 → j = 0) := by
    by_cases h0 : π x n = 0
    · exact ⟨0, by rw [h0, zero_smul], fun _ => rfl⟩
    · obtain ⟨j, hj⟩ := killed (z := π x n) (by
        rw [← DFinsupp.smul_apply, ← map_nsmul, hx, map_zero]; rfl)
      exact ⟨j, hj, fun h => absurd h h0⟩
  choose j hj hj0 using h1
  let J : ℕ →₀ ℤ := Finsupp.onFinset (π x).support j fun n hn => by
    rw [DFinsupp.mem_support_iff]; exact fun h => hn (hj0 n h)
  obtain ⟨k, hk⟩ := (hker (x - J.sum fun n k => k • p ^ n • a p n)).1 (by
    rw [map_sub, sub_eq_zero]
    ext1 m
    rw [Finsupp.sum, map_sum, DFinsupp.finsetSum_apply]
    simp_rw [map_zsmul, map_nsmul, ha, DFinsupp.smul_apply]
    rw [Finset.sum_eq_single m]
    · rw [hj, DFinsupp.single_eq_same, nsmul_eq_mul, mul_one]; push_cast; rfl
    · intro n _ hn; rw [DFinsupp.single_eq_of_ne hn.symm, smul_zero, smul_zero]
    · intro h; rw [Finsupp.notMem_support_iff.1 h, zero_smul])
  have hk' : k • c p = x - J.sum fun n k => k • p ^ n • a p n := hk
  exact ⟨k, J, by rw [hk', sub_add_cancel]⟩

/-- The elements of `A[p]` are the `j₀c + ∑ jₙpⁿ⁻¹aₙ` for which `p` divides `∑ jₙ`. -/
theorem killed_eq (x : A p) : p • x = 0 ↔ ∃ (j₀ : ℤ) (j : ℕ →₀ ℤ),
    (x = j₀ • c p + j.sum fun n k => k • p ^ n • a p n) ∧ (p : ℤ) ∣ j.sum fun _ k => k := by
  constructor
  · intro hx
    obtain ⟨j₀, j, rfl⟩ := killed_form x hx
    exact ⟨j₀, j, rfl, (killed_iff j₀ j).1 hx⟩
  · rintro ⟨j₀, j, rfl, h⟩
    exact (killed_iff j₀ j).2 h

/-- `f_k = 1` for the group `A`: the number `j` that belongs to `aₖ₊₁` can have every value, because
the condition on the sum is satisfied with the next one. -/
theorem A_finite (k : ℕ) : ulm p (A p) k = 1 := by
  classical
  obtain ⟨π, hs, hker, ha⟩ := projection (p := p)
  have hu (i : ℕ) : π (p ^ k • a p k - p ^ (k + 1) • a p (k + 1)) i =
      p ^ k • (DFinsupp.single k 1 : S p) i - p ^ (k + 1) • (DFinsupp.single (k + 1) 1 : S p) i := by
    rw [map_sub, map_nsmul, map_nsmul, ha, ha]; rfl
  have hpu : p • (p ^ k • a p k - p ^ (k + 1) • a p (k + 1)) = 0 := by
    rw [smul_sub, ← mul_smul, ← mul_smul, ← pow_succ', ← pow_succ', p_a, p_a, sub_self]
  have hkk : π (p ^ k • a p k - p ^ (k + 1) • a p (k + 1)) k = p ^ k := by
    rw [hu, DFinsupp.single_eq_same, DFinsupp.single_eq_of_ne (by omega), smul_zero, sub_zero,
      nsmul_eq_mul, mul_one]
    push_cast; rfl
  have hmem (m : ℕ) (x : A p) (hx : p • x = 0) : x ∈ D p (A p) m ↔ ∀ i < m, π x i = 0 := by
    rw [mem_D_nat, mem_iff hs hker, divisible_iff (by rw [← map_nsmul, hx, map_zero])]
  have hc : (k : Ordinal.{0}) + 1 = ((k + 1 : ℕ) : Ordinal.{0}) := by push_cast; rfl
  refine ulm_eq_one (u := p ^ k • a p k - p ^ (k + 1) • a p (k + 1)) ?_ hpu ?_ fun x hx hpx => ?_
  · rw [hmem k _ hpu]
    intro i hi
    rw [hu, DFinsupp.single_eq_of_ne (by omega), DFinsupp.single_eq_of_ne (by omega), smul_zero,
      smul_zero, sub_zero]
  · rw [hc, hmem _ _ hpu]
    exact fun h => single_ne k (hkk ▸ h k k.lt_succ_self)
  · rw [hmem k x hpx] at hx
    obtain ⟨j, hj⟩ := killed (z := π x k) (by
      rw [← DFinsupp.smul_apply, ← map_nsmul, hpx, map_zero]; rfl)
    refine ⟨j, ?_⟩
    rw [hc, hmem _ _ (by rw [smul_sub, hpx, smul_comm, hpu, smul_zero, sub_zero])]
    intro i hi
    rw [map_sub, map_zsmul, DFinsupp.sub_apply, DFinsupp.smul_apply]
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with h | rfl
    · rw [hx i h, hu, DFinsupp.single_eq_of_ne (by omega), DFinsupp.single_eq_of_ne (by omega),
        smul_zero, smul_zero, sub_zero, smul_zero, sub_zero]
    · rw [hkk, hj, sub_self]

theorem A_infinite : ulm p (A p) ω = 1 := by
  refine ulm_eq_one c_mem_omega (p_c p) ?_ fun x hx _ => ?_
  · rw [A_omega_succ, AddSubgroup.mem_bot]; exact c_ne
  · rw [A_omega] at hx
    obtain ⟨k, rfl⟩ := hx
    exact ⟨k, by change k • c p - k • c p ∈ _; rw [sub_self]; exact zero_mem _⟩

/-- The direct sum has the same invariants at the finite levels. -/
theorem S_finite (k : ℕ) : ulm p (S p) k = 1 := by
  classical
  have hmem (m : ℕ) (x : S p) (hx : p • x = 0) : x ∈ D p (S p) m ↔ ∀ i < m, x i = 0 := by
    rw [mem_D_nat, divisible_iff hx]
  have hc : (k : Ordinal.{0}) + 1 = ((k + 1 : ℕ) : Ordinal.{0}) := by push_cast; rfl
  have hpu : p • (DFinsupp.single k (p ^ k) : S p) = 0 := by
    rw [← DFinsupp.single_smul, nsmul_eq_mul, ← pow_succ', ← Nat.cast_pow, ZMod.natCast_self,
      DFinsupp.single_zero]
  refine ulm_eq_one (u := DFinsupp.single k (p ^ k)) ?_ hpu ?_ fun x hx hpx => ?_
  · rw [hmem k _ hpu]
    exact fun i hi => DFinsupp.single_eq_of_ne (by omega)
  · rw [hc, hmem _ _ hpu]
    exact fun h => single_ne k (by simpa using h k k.lt_succ_self)
  · rw [hmem k x hpx] at hx
    obtain ⟨j, hj⟩ := killed (z := x k) (by rw [← DFinsupp.smul_apply, hpx]; rfl)
    refine ⟨j, ?_⟩
    rw [hc, hmem _ _ (by rw [smul_sub, hpx, smul_comm, hpu, smul_zero, sub_zero])]
    intro i hi
    rw [DFinsupp.sub_apply, DFinsupp.smul_apply]
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with h | rfl
    · rw [hx i h, DFinsupp.single_eq_of_ne (by omega), smul_zero, sub_zero]
    · rw [DFinsupp.single_eq_same, hj, sub_self]

theorem S_infinite : ulm p (S p) ω = 0 := by
  have : Subsingleton (T p (S p) ω) := ⟨fun x y => Subtype.ext (by
    have hx := x.2.1
    have hy := y.2.1
    rw [S_omega] at hx hy
    exact hx.trans hy.symm)⟩
  have : Subsingleton (F p (S p) ω) := (QuotientAddGroup.mk_surjective).subsingleton
  exact rank_subsingleton' _ _

/-- `A` is a `p`-group. -/
theorem A_pgroup (x : A p) : ∃ n, p ^ n • x = 0 := by
  obtain ⟨⟨k, q⟩, ⟨-, -, hx⟩, -⟩ := normal_form x
  have ht : x ∈ {x : A p | ∃ n, p ^ n • x = 0} := by
    have hadd {x y : A p} (hx : ∃ n, p ^ n • x = 0) (hy : ∃ n, p ^ n • y = 0) :
        ∃ n, p ^ n • (x + y) = 0 := by
      obtain ⟨n, hn⟩ := hx
      obtain ⟨m, hm⟩ := hy
      exact ⟨n + m, by rw [smul_add, pow_add, mul_smul (p ^ n), smul_comm (p ^ n), hn, smul_zero,
        mul_smul, hm, smul_zero, add_zero]⟩
    rw [hx]
    refine hadd ⟨1, by rw [pow_one, smul_comm, p_c, smul_zero]⟩ ?_
    refine Finset.sum_induction _ (fun x : A p => ∃ n, p ^ n • x = 0) (fun _ _ => hadd)
      ⟨0, smul_zero _⟩ fun n _ => ⟨n + 2, ?_⟩
    rw [smul_comm, pow_succ', mul_smul, p_a, p_c, smul_zero]
  exact ht

/-- Certificate for `grp.abelian.eg-infinite-height`. The group `A` with the generators
`c, a₁, a₂, …` and the relations `pc = 0`, `pⁿaₙ = c`; in Lean `a p n` is `aₙ₊₁`, and `S p` is the
direct sum of the cyclic groups of order `pⁿ` for `n ≥ 1`. -/
theorem infiniteHeight :
    -- the group: a countable `p`-group, its quotient by `⟨c⟩`, the character, the normal form
    (Countable (A p) ∧ ∀ x : A p, ∃ n, p ^ n • x = 0) ∧
    (∃ e : A p ⧸ AddSubgroup.zmultiples (c p) ≃+ S p, ∀ n, e (a p n) = DFinsupp.single n 1) ∧
    (∃ χ : A p →+ AddCircle (1 : ℚ), χ (c p) = ((1 / p : ℚ) : AddCircle (1 : ℚ)) ∧
      ∀ n, χ (a p n) = ((1 / p ^ (n + 2) : ℚ) : AddCircle (1 : ℚ))) ∧
    c p ≠ 0 ∧
    (∀ x : A p, ∃! q : ℕ × (ℕ →₀ ℕ), q.1 < p ∧ (∀ n, q.2 n < p ^ (n + 1)) ∧
      x = q.1 • c p + q.2.sum fun n k => k • a p n) ∧
    -- heights
    (D p (A p) ω = AddSubgroup.zmultiples (c p) ∧ Nat.card (D p (A p) ω) = p ∧
      D p (A p) (ω + 1) = ⊥ ∧ Reduced (A p) ∧ c p ∈ D p (A p) ω ∧ c p ∉ D p (A p) (ω + 1)) ∧
    (∀ x : A p, p • x = 0 ↔ ∃ (j₀ : ℤ) (j : ℕ →₀ ℤ),
      (x = j₀ • c p + j.sum fun n k => k • p ^ n • a p n) ∧ (p : ℤ) ∣ j.sum fun _ k => k) ∧
    -- the invariants of `A` and of the direct sum
    (ulm p (A p) ω = 1 ∧ ∀ k : ℕ, ulm p (A p) k = 1) ∧
    (ulm p (S p) ω = 0 ∧ ∀ k : ℕ, ulm p (S p) k = 1) :=
  ⟨⟨(free_surjective p).countable, A_pgroup⟩, quotient, character, c_ne, normal_form,
    ⟨A_omega, by rw [A_omega, Nat.card_zmultiples, order_c], A_omega_succ,
      reduced_of_eq_bot A_omega_succ, c_mem_omega, by
        rw [A_omega_succ, AddSubgroup.mem_bot]; exact c_ne⟩, killed_eq,
    ⟨A_infinite, A_finite⟩, S_infinite, S_finite⟩

end Prime

end Arche.Lessons.Ulm.InfiniteHeight
