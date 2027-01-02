import Arche.Lessons.Next.N3Equation.Places
import Arche.Lessons.Next.N3Finite.OrbitPolynomial
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! A prime number shows an element of the group of an equation (Dedekind). The lengths of its
cycles are the degrees of the irreducible factors modulo `p`.

For a concrete polynomial use `exists_auto_of_factors` (any field `L = ℚ(α₁, …, αₙ)`), or
`exists_auto_of_factors_complex` with a numbering of the complex roots, which
`exists_complex_roots` provides. -/

noncomputable section
namespace Arche.Lessons.Next.N3Equation.PrimeShows

open Polynomial Places
open Arche.Lessons.Next.N3Finite.OrbitPolynomial (IsPeriod exists_period orbitPoly orbitPoly_roots
  minpoly_eq orbit root_orbit)

variable {ι : Type*} [Fintype ι] {L : Type*} [Field L] [Algebra ℚ L] {f : ℤ[X]} {α : ι → L}
variable {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω]

/-! ### Step 1 -/

/-- `a ↦ φ(a)^p` is another homomorphism, so it is `φ ∘ σ` for exactly one `σ`. -/
lemma exists_unique_auto [IsAlgClosed Ω] [CharP Ω p] (h : IsRootList f α)
    (hn : (f.map (Int.castRingHom Ω)).roots.Nodup) (φ : R α →+* Ω) :
    ∃! σ : L ≃ₐ[ℚ] L, ∀ a, φ (h.res σ a) = φ a ^ p := by
  obtain ⟨σ, h1, h2⟩ := (places p h hn).2.2.2 φ ((frobenius Ω p).comp φ)
  exact ⟨σ, fun a => (DFunLike.congr_fun h1 a).symm, fun τ hτ => h2 τ (RingHom.ext fun a =>
    (hτ a).symm)⟩

/-! ### Step 2 -/

section Orbits
variable [Algebra (ZMod p) Ω]

/-- An algebraic element lies in a finite field, so it returns under the `p`-th power. -/
lemma exists_period_of_root {q : (ZMod p)[X]} (hq : q ≠ 0) {x : Ω} (hx : aeval x q = 0) :
    ∃ d, IsPeriod p x d := by
  have int : IsIntegral (ZMod p) x := IsAlgebraic.isIntegral ⟨q, hq, hx⟩
  let K := IntermediateField.adjoin (ZMod p) {x}
  have : FiniteDimensional (ZMod p) K := IntermediateField.adjoin.finiteDimensional int
  have : Finite K := Module.finite_of_finite (ZMod p)
  have card : Nat.card K = p ^ Module.finrank (ZMod p) K := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  let y : K := ⟨x, IntermediateField.mem_adjoin_simple_self _ x⟩
  obtain ⟨d, ⟨h1, h2⟩, h3⟩ := exists_period card y
  exact ⟨d, ⟨h1, congrArg Subtype.val h2⟩, fun m hm => h3 ⟨hm.1, Subtype.ext hm.2⟩⟩

/-- The roots of an irreducible polynomial form one orbit of `x ↦ x^p`. -/
lemma one_orbit {q : (ZMod p)[X]} (hq : Irreducible q) {x y : Ω} (hx : aeval x q = 0)
    (hy : aeval y q = 0) : ∃ k : ℕ, x ^ p ^ k = y := by
  obtain ⟨d, hd⟩ := exists_period_of_root hq.ne_zero hx
  have int : IsIntegral (ZMod p) x := IsAlgebraic.isIntegral ⟨q, hq.ne_zero, hx⟩
  have ass := (minpoly.irreducible int).associated_of_dvd hq (minpoly.dvd _ x hx)
  have hy' : aeval y (minpoly (ZMod p) x) = 0 := by
    obtain ⟨c, hc⟩ := ass.symm.dvd
    rw [hc, map_mul, hy, zero_mul]
  have : y ∈ {a : Ω | (orbitPoly p x d).eval a = 0} := by
    change (orbitPoly p x d).eval y = 0
    rw [← minpoly_eq (F := ZMod p) (Nat.card_zmod p) hd, eval_map_algebraMap, hy']
  rw [orbitPoly_roots hd] at this
  exact this

/-- If `π` acts on the roots of `∏ q` as the `p`-th power, then the lengths of its cycles are the
degrees of the factors `q`. -/
lemma cycle_lengths [IsAlgClosed Ω] [DecidableEq ι] {β : ι → Ω} (hβ : Function.Injective β)
    {π : Equiv.Perm ι} (hπ : ∀ i, β (π i) = β i ^ p) {s : Multiset (ZMod p)[X]}
    (irr : ∀ q ∈ s, Irreducible q)
    (roots : (s.prod.map (algebraMap (ZMod p) Ω)).roots = Finset.univ.val.map β) :
    π.partition.parts = s.map natDegree := by
  classical
  -- the roots fall into the sets that belong to the factors
  let ρ : (ZMod p)[X] → Multiset Ω := fun q => (q.map (algebraMap (ZMod p) Ω)).roots
  have hbind : ∀ t ≤ s, ((t.prod).map (algebraMap (ZMod p) Ω)).roots = t.bind ρ := by
    intro t ht
    rw [Polynomial.map_multiset_prod, roots_multiset_prod, Multiset.bind_map]
    intro h0
    obtain ⟨q, hq, e⟩ := Multiset.mem_map.mp h0
    exact (irr q (Multiset.mem_of_le ht hq)).ne_zero
      ((Polynomial.map_eq_zero _).mp e)
  have hall : s.bind ρ = Finset.univ.val.map β := (hbind s le_rfl).symm.trans roots
  have nd : (s.bind ρ).Nodup := by
    rw [hall]; exact Finset.univ.nodup.map hβ
  let A : (ZMod p)[X] → Finset ι := fun q => Finset.univ.filter fun i => aeval (β i) q = 0
  have memA : ∀ q i, i ∈ A q ↔ aeval (β i) q = 0 := fun q i => by simp [A]
  have memρ : ∀ q ∈ s, ∀ x, x ∈ ρ q ↔ aeval x q = 0 := fun q hq x => by
    rw [mem_roots ((Polynomial.map_ne_zero_iff (algebraMap (ZMod p) Ω).injective).mpr
      (irr q hq).ne_zero), IsRoot.def, eval_map_algebraMap]
  have cardρ : ∀ q, Multiset.card (ρ q) = q.natDegree := fun q => by
    rw [← (IsAlgClosed.splits (q.map (algebraMap (ZMod p) Ω))).natDegree_eq_card_roots, natDegree_map]
  -- a root belongs to one factor only
  have single : ∀ q ∈ s, ∀ i ∈ A q, ∀ q' ∈ s.erase q, i ∉ A q' := by
    intro q hq i hi q' hq' hi'
    rw [← Multiset.cons_erase hq, Multiset.cons_bind, Multiset.nodup_add] at nd
    exact Multiset.disjoint_left.mp nd.2.2 ((memρ q hq _).mpr ((memA _ _).mp hi))
      (Multiset.mem_bind.mpr ⟨q', hq', (memρ q' (Multiset.mem_of_mem_erase hq') _).mpr
        ((memA _ _).mp hi')⟩)
  -- the number of roots of a factor is its degree
  have cardA : ∀ q ∈ s, (A q).card = q.natDegree := by
    intro q hq
    have e : (A q).val.map β = ρ q := by
      have n1 : (ρ q).Nodup := by
        rw [← Multiset.cons_erase hq, Multiset.cons_bind, Multiset.nodup_add] at nd
        exact nd.1
      refine (Multiset.Nodup.ext ((A q).nodup.map hβ) n1).mpr fun x => ?_
      rw [memρ q hq, Multiset.mem_map]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact (memA q i).mp hi
      · intro hx
        have : x ∈ Finset.univ.val.map β := by
          rw [← hall]; exact Multiset.mem_bind.mpr ⟨q, hq, (memρ q hq x).mpr hx⟩
        obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp this
        exact ⟨i, (memA q i).mpr hx, rfl⟩
    rw [← cardρ q, ← e, Multiset.card_map]; rfl
  have neA : ∀ q ∈ s, (A q).Nonempty := fun q hq => by
    rw [← Finset.card_pos, cardA q hq]; exact (irr q hq).natDegree_pos
  have nodup : s.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro q
    by_contra hc
    have h2 : q ∈ s.erase q := by
      rw [← Multiset.one_le_count_iff_mem, Multiset.count_erase_self]; omega
    have hq := Multiset.mem_of_mem_erase h2
    obtain ⟨i, hi⟩ := neA q hq
    exact single q hq i hi q h2 hi
  -- each of these sets is one orbit of `π`
  have hpow : ∀ (k : ℕ) i, β ((π ^ k) i) = β i ^ p ^ k := by
    intro k i
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hπ, ih, ← pow_mul, ← pow_succ]
  have same : ∀ q ∈ s, ∀ i ∈ A q, ∀ j, π.SameCycle i j ↔ j ∈ A q := by
    intro q hq i hi j
    rw [memA] at hi ⊢
    constructor
    · intro hs
      obtain ⟨k, -, -, rfl⟩ := hs.exists_pow_eq''
      rw [hpow]
      exact root_orbit (Nat.card_zmod p) hi k
    · intro hj
      obtain ⟨k, hk⟩ := one_orbit (irr q hq) hi hj
      exact ⟨k, hβ (by rw [zpow_natCast, hpow, hk])⟩
  have supp : ∀ q ∈ s, 2 ≤ q.natDegree → ∀ i ∈ A q,
      i ∈ π.supportFinset ∧ (π.cycleOf i).supportFinset = A q := by
    intro q hq h2 i hi
    have hi' : i ∈ π.supportFinset := by
      rw [Equiv.Perm.mem_supportFinset_iff]
      intro fix
      obtain ⟨j, hj, ne⟩ := Finset.exists_mem_ne (by rw [cardA q hq]; omega) i
      obtain ⟨k, -, -, hk⟩ := ((same q hq i hi j).mpr hj).exists_pow_eq''
      exact ne (by rw [← hk, Equiv.Perm.pow_apply_eq_self_of_apply_eq_self fix])
    refine ⟨hi', Finset.ext fun j => ?_⟩
    rw [Equiv.Perm.mem_supportFinset_cycleOf_iff, same q hq i hi j]
    exact and_iff_left hi'
  -- the cycles of length at least two belong to the factors of degree at least two
  have ex : ∀ q, ∃ c : Equiv.Perm ι, q ∈ s → ∃ i ∈ A q, c = π.cycleOf i := fun q => by
    by_cases hq : q ∈ s
    · obtain ⟨i, hi⟩ := neA q hq; exact ⟨_, fun _ => ⟨i, hi, rfl⟩⟩
    · exact ⟨1, fun h => absurd h hq⟩
  choose c hc using ex
  have hS : ∀ q, q ∈ s.filter (fun q => 2 ≤ q.natDegree) ↔ q ∈ s ∧ 2 ≤ q.natDegree :=
    fun q => Multiset.mem_filter
  have csupp : ∀ q ∈ s, 2 ≤ q.natDegree → (c q).supportFinset = A q := by
    intro q hq h2
    obtain ⟨i, hi, e⟩ := hc q hq
    rw [e]; exact (supp q hq h2 i hi).2
  have cycles : π.cycleFactorsFinset.val = (s.filter fun q => 2 ≤ q.natDegree).map c := by
    refine (Multiset.Nodup.ext π.cycleFactorsFinset.nodup
      (Multiset.Nodup.map_on ?_ (nodup.filter _))).mpr fun g => ?_
    · intro q hq q' hq' e
      obtain ⟨hq, h2⟩ := (hS q).mp hq
      obtain ⟨hq', h2'⟩ := (hS q').mp hq'
      by_contra hne
      obtain ⟨i, hi⟩ := neA q hq
      refine single q hq i hi q' ((Multiset.mem_erase_of_ne (Ne.symm hne)).mpr hq') ?_
      rwa [← csupp q' hq' h2', ← e, csupp q hq h2]
    · rw [Finset.mem_val, Multiset.mem_map]
      constructor
      · intro hg
        obtain ⟨i, hi⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hg).1.nonempty_supportFinset
        have e := Equiv.Perm.cycle_is_cycleOf hi hg
        have hiπ : i ∈ π.supportFinset := Equiv.Perm.mem_cycleFactorsFinset_supportFinset_le hg hi
        have : β i ∈ s.bind ρ := by
          rw [hall]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)
        obtain ⟨q, hq, hx⟩ := Multiset.mem_bind.mp this
        have hiq : i ∈ A q := (memA _ _).mpr ((memρ q hq _).mp hx)
        have h2 : 2 ≤ q.natDegree := by
          rw [← cardA q hq]
          refine Finset.one_lt_card.mpr ⟨i, hiq, π i, ?_, ?_⟩
          · exact (same q hq i hiq _).mp ⟨1, by simp⟩
          · exact (Equiv.Perm.mem_supportFinset_iff.mp hiπ).symm
        refine ⟨q, (hS q).mpr ⟨hq, h2⟩, ?_⟩
        obtain ⟨j, hj, e'⟩ := hc q hq
        rw [e, e']
        exact (((same q hq i hiq j).mpr hj).cycleOf_eq).symm
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨hq, h2⟩ := (hS q).mp hq
        obtain ⟨i, hi, e⟩ := hc q hq
        rw [e]
        exact Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (supp q hq h2 i hi).1
  have ct : π.cycleType = (s.map natDegree).filter (2 ≤ ·) := by
    rw [Equiv.Perm.cycleType_def, cycles, Multiset.map_map, Multiset.filter_map]
    refine Multiset.map_congr rfl fun q hq => ?_
    obtain ⟨hq, h2⟩ := (hS q).mp hq
    rw [Function.comp_apply, Function.comp_apply, csupp q hq h2, cardA q hq]
  -- the fixed roots belong to the factors of degree one
  have ones : (s.map natDegree).filter (fun k => ¬ 2 ≤ k) =
      Multiset.replicate (Multiset.card ((s.map natDegree).filter (fun k => ¬ 2 ≤ k))) 1 := by
    refine Multiset.eq_replicate_card.mpr fun k hk => ?_
    obtain ⟨hk, h2⟩ := Multiset.mem_filter.mp hk
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hk
    have := (irr q hq).natDegree_pos
    omega
  have total : (s.map natDegree).sum = Fintype.card ι := by
    have := congrArg Multiset.card hall
    rw [Multiset.card_bind, Multiset.card_map] at this
    rw [← Finset.card_univ, ← Finset.card_val, ← this]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun q _ => (cardρ q).symm)
  have split := Multiset.filter_add_not (fun k => 2 ≤ k) (s.map natDegree)
  rw [ones, ← ct] at split
  have num := congrArg Multiset.sum split
  rw [Multiset.sum_add, total, Equiv.Perm.sum_cycleType, Multiset.sum_replicate, smul_eq_mul,
    mul_one] at num
  rw [Equiv.Perm.parts_partition, ← split]
  congr 2
  omega

end Orbits

/-! ### Step 3 -/

omit [Fact p.Prime] in
/-- For `φ ∘ τ` the element is `τ⁻¹στ`. -/
lemma conj_spec [CharP Ω p] (h : IsRootList f α) {φ : R α →+* Ω} {σ : L ≃ₐ[ℚ] L}
    (hσ : ∀ a, φ (h.res σ a) = φ a ^ p) (τ : L ≃ₐ[ℚ] L) (a : R α) :
    (φ.comp (h.res τ)) (h.res (τ⁻¹ * σ * τ) a) = (φ.comp (h.res τ)) a ^ p := by
  have e : h.res τ (h.res (τ⁻¹ * σ * τ) a) = h.res σ (h.res τ a) :=
    Subtype.ext (τ.apply_symm_apply (σ (τ a)))
  rw [RingHom.comp_apply, RingHom.comp_apply, e, hσ]

/-- Only `τ⁻¹στ` has the property for `φ ∘ τ`. -/
lemma conj_iff [IsAlgClosed Ω] [CharP Ω p] (h : IsRootList f α)
    (hn : (f.map (Int.castRingHom Ω)).roots.Nodup) {φ : R α →+* Ω} {σ : L ≃ₐ[ℚ] L}
    (hσ : ∀ a, φ (h.res σ a) = φ a ^ p) (τ ρ : L ≃ₐ[ℚ] L) :
    (∀ a, (φ.comp (h.res τ)) (h.res ρ a) = (φ.comp (h.res τ)) a ^ p) ↔ ρ = τ⁻¹ * σ * τ :=
  ⟨fun hρ => (exists_unique_auto h hn _).unique hρ (conj_spec h hσ τ),
    fun e => e ▸ conj_spec h hσ τ⟩

/-- Two homomorphisms into one field `Ω` give conjugate elements. -/
lemma conj_same [IsAlgClosed Ω] [CharP Ω p] (h : IsRootList f α)
    (hn : (f.map (Int.castRingHom Ω)).roots.Nodup) {φ ψ : R α →+* Ω} {σ ρ : L ≃ₐ[ℚ] L}
    (hσ : ∀ a, φ (h.res σ a) = φ a ^ p) (hρ : ∀ a, ψ (h.res ρ a) = ψ a ^ p) :
    ∃ τ : L ≃ₐ[ℚ] L, ψ = φ.comp (h.res τ) ∧ ρ = τ⁻¹ * σ * τ := by
  obtain ⟨τ, e, -⟩ := (places p h hn).2.2.2 φ ψ
  subst e
  exact ⟨τ, rfl, (conj_iff h hn hσ τ ρ).mp hρ⟩

/-- The element that belongs to a homomorphism into `Ω` is conjugate to an element that belongs to a
homomorphism into the algebraic closure of `𝔽_p`. -/
lemma conj_closure [IsAlgClosed Ω] [CharP Ω p] (h : IsRootList f α)
    (hn : (f.map (Int.castRingHom Ω)).roots.Nodup) {φ : R α →+* Ω} {σ : L ≃ₐ[ℚ] L}
    (hσ : ∀ a, φ (h.res σ a) = φ a ^ p) {θ : R α →+* AlgebraicClosure (ZMod p)}
    {σ₀ : L ≃ₐ[ℚ] L} (hθ : ∀ a, θ (h.res σ₀ a) = θ a ^ p) :
    ∃ τ : L ≃ₐ[ℚ] L, σ₀ = τ⁻¹ * σ * τ := by
  let _ : Algebra (ZMod p) Ω := ZMod.algebra Ω p
  let i : AlgebraicClosure (ZMod p) →+* Ω :=
    ((IsAlgClosed.lift : AlgebraicClosure (ZMod p) →ₐ[ZMod p] Ω) : _ →+* Ω)
  obtain ⟨τ, -, e⟩ := conj_same h hn hσ (ψ := i.comp θ) (ρ := σ₀) fun a => by
    rw [RingHom.comp_apply, RingHom.comp_apply, hθ, map_pow]
  exact ⟨τ, e⟩

/-- `f` and `p` determine `σ` up to conjugation, also if the field `Ω` is replaced by another. -/
lemma conj_all [IsAlgClosed Ω] [CharP Ω p] {Ω' : Type*} [Field Ω'] [IsAlgClosed Ω'] [CharP Ω' p]
    (h : IsRootList f α) (hn : (f.map (Int.castRingHom Ω)).roots.Nodup)
    (hn' : (f.map (Int.castRingHom Ω')).roots.Nodup) {φ : R α →+* Ω} {ψ : R α →+* Ω'}
    {σ ρ : L ≃ₐ[ℚ] L} (hσ : ∀ a, φ (h.res σ a) = φ a ^ p) (hρ : ∀ a, ψ (h.res ρ a) = ψ a ^ p) :
    ∃ τ : L ≃ₐ[ℚ] L, ρ = τ⁻¹ * σ * τ := by
  let _ : Algebra (ZMod p) Ω := ZMod.algebra Ω p
  let i : AlgebraicClosure (ZMod p) →+* Ω :=
    ((IsAlgClosed.lift : AlgebraicClosure (ZMod p) →ₐ[ZMod p] Ω) : _ →+* Ω)
  have hn₀ : (f.map (Int.castRingHom (AlgebraicClosure (ZMod p)))).roots.Nodup := by
    refine Multiset.Nodup.of_map i ?_
    rw [← (IsAlgClosed.splits _).roots_map i, Polynomial.map_map,
      Subsingleton.elim (i.comp (Int.castRingHom _)) (Int.castRingHom Ω)]
    exact hn
  obtain ⟨θ⟩ := h.exists_hom p (AlgebraicClosure (ZMod p))
  obtain ⟨σ₀, hθ, -⟩ := exists_unique_auto h hn₀ θ
  obtain ⟨τ, e⟩ := conj_closure h hn hσ hθ
  obtain ⟨τ', e'⟩ := conj_closure h hn' hρ hθ
  refine ⟨τ * τ'⁻¹, ?_⟩
  have : ρ = τ' * σ₀ * τ'⁻¹ := by rw [e']; group
  rw [this, e]; group

/-- `fld.equation.prime-shows-element.proof`. The multiset `s` holds the irreducible factors of `f`
modulo `p`, and `π.partition.parts` holds the lengths of all cycles of `π`, a fixed root being a
cycle of length `1`. For `φ ∘ τ` the element is `τ⁻¹στ`, and the elements that belong to any two
homomorphisms, also into different fields `Ω` and `Ω'`, are conjugate. -/
theorem prime_shows [DecidableEq ι] (p : ℕ) [Fact p.Prime] {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    [CharP Ω p] (h : IsRootList f α) (hn : (f.map (Int.castRingHom Ω)).roots.Nodup)
    (φ : R α →+* Ω) :
    (∃! σ : L ≃ₐ[ℚ] L, ∀ a, φ (h.res σ a) = φ a ^ p) ∧
    (∀ σ : L ≃ₐ[ℚ] L, (∀ a, φ (h.res σ a) = φ a ^ p) →
      ∀ s : Multiset (ZMod p)[X], (∀ q ∈ s, Irreducible q) →
        s.prod = f.map (Int.castRingHom (ZMod p)) →
        ∀ π : Equiv.Perm ι, (∀ i, σ (α i) = α (π i)) → π.partition.parts = s.map natDegree) ∧
    (∀ σ : L ≃ₐ[ℚ] L, (∀ a, φ (h.res σ a) = φ a ^ p) → ∀ τ ρ : L ≃ₐ[ℚ] L,
      (∀ a, (φ.comp (h.res τ)) (h.res ρ a) = (φ.comp (h.res τ)) a ^ p) ↔ ρ = τ⁻¹ * σ * τ) ∧
    (∀ (Ω' : Type*) [Field Ω'] [IsAlgClosed Ω'] [CharP Ω' p],
      (f.map (Int.castRingHom Ω')).roots.Nodup → ∀ (ψ : R α →+* Ω') (σ ρ : L ≃ₐ[ℚ] L),
        (∀ a, φ (h.res σ a) = φ a ^ p) → (∀ a, ψ (h.res ρ a) = ψ a ^ p) →
          ∃ τ : L ≃ₐ[ℚ] L, ρ = τ⁻¹ * σ * τ) := by
  refine ⟨exists_unique_auto h hn φ, fun σ hσ s irr hs π hπ => ?_,
    fun σ hσ τ ρ => conj_iff h hn hσ τ ρ,
    fun Ω' _ _ _ hn' ψ σ ρ hσ hρ => conj_all h hn hn' hσ hρ⟩
  let _ : Algebra (ZMod p) Ω := ZMod.algebra Ω p
  refine cycle_lengths (Ω := Ω) (h.hom_injective φ hn) (fun i => ?_) irr ?_
  · rw [← hσ]
    exact congrArg φ (Subtype.ext (hπ i).symm)
  · rw [hs, Polynomial.map_map, ← h.roots_eq φ]
    congr 2
    exact Subsingleton.elim _ _

/-! ### For concrete polynomials -/

/-- A product of different monic irreducible polynomials has no multiple root. -/
lemma nodup_of_factors {s : Multiset (ZMod p)[X]} (hs : ∀ q ∈ s, q.Monic ∧ Irreducible q)
    (hd : s.Nodup) (hf : s.prod = f.map (Int.castRingHom (ZMod p))) (Ω : Type*) [Field Ω]
    [CharP Ω p] : (f.map (Int.castRingHom Ω)).roots.Nodup := by
  classical
  let _ : Algebra (ZMod p) Ω := ZMod.algebra Ω p
  have sep : s.prod.Separable := by
    have e : s.prod = ∏ q ∈ s.toFinset, q := by
      rw [Finset.prod, Multiset.toFinset_val, hd.dedup, Multiset.map_id']
    rw [e]
    refine separable_prod' (fun q hq q' hq' ne => ?_) fun q hq =>
      PerfectField.separable_of_irreducible (hs q (Multiset.mem_toFinset.mp hq)).2
    obtain ⟨m, i⟩ := hs q (Multiset.mem_toFinset.mp hq)
    obtain ⟨m', i'⟩ := hs q' (Multiset.mem_toFinset.mp hq')
    exact i.coprime_iff_not_dvd.mpr fun dv =>
      ne (eq_of_monic_of_associated m m' (i.associated_of_dvd i' dv))
  have := nodup_roots (sep.map (f := algebraMap (ZMod p) Ω))
  rw [hf, Polynomial.map_map] at this
  convert this using 3
  exact Subsingleton.elim _ _

/-- If `f` modulo `p` is the product of the different monic irreducible polynomials in `s`, then the
group of `f` has an element whose cycles on the roots have the degrees as lengths. -/
theorem exists_auto_of_factors [DecidableEq ι] (h : IsRootList f α) (p : ℕ) [Fact p.Prime]
    (s : Multiset (ZMod p)[X]) (hs : ∀ q ∈ s, q.Monic ∧ Irreducible q) (hd : s.Nodup)
    (hf : s.prod = f.map (Int.castRingHom (ZMod p))) :
    ∃ (σ : L ≃ₐ[ℚ] L) (π : Equiv.Perm ι), (∀ i, σ (α i) = α (π i)) ∧
      π.partition.parts = s.map natDegree ∧
      π.cycleType = (s.map natDegree).filter (2 ≤ ·) := by
  have hn := nodup_of_factors hs hd hf (AlgebraicClosure (ZMod p))
  obtain ⟨φ⟩ := h.exists_hom p (AlgebraicClosure (ZMod p))
  obtain ⟨⟨σ, hσ, -⟩, h2, -⟩ := prime_shows.{_, _, _, 0} p h hn φ
  have parts := h2 σ hσ s (fun q hq => (hs q hq).2) hf (h.perm σ) (h.perm_spec σ)
  exact ⟨σ, h.perm σ, h.perm_spec σ, parts, by
    rw [← parts, Equiv.Perm.filter_parts_partition_eq_cycleType]⟩

/-- The complex roots as elements of the field `ℚ(α₁, …, αₙ)`. -/
def inField (α : ι → ℂ) (i : ι) : IntermediateField.adjoin ℚ (Set.range α) :=
  ⟨α i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩

/-- Numbered different complex roots give the setting of this file, with `L = ℚ(α₁, …, αₙ)`. -/
lemma isRootList_complex {α : ι → ℂ} (inj : Function.Injective α)
    (hα : f.map (Int.castRingHom ℂ) = ∏ i, (X - C (α i))) : IsRootList f (inField α) where
  injective i j e := inj (congrArg Subtype.val e)
  prod := by
    apply Polynomial.map_injective (algebraMap (IntermediateField.adjoin ℚ (Set.range α)) ℂ)
      (algebraMap (IntermediateField.adjoin ℚ (Set.range α)) ℂ).injective
    rw [Polynomial.map_map, Polynomial.map_prod]
    refine Eq.trans ?_ (hα.trans (Finset.prod_congr rfl fun i _ => ?_))
    · congr 1
    · simp only [Polynomial.map_sub, map_X, map_C]; rfl
  gen := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl

/-- A monic polynomial without multiple factors over `ℚ` has `n` different complex roots. -/
lemma exists_complex_roots (mon : f.Monic) (sep : (f.map (Int.castRingHom ℚ)).Separable) {n : ℕ}
    (hn : f.natDegree = n) : ∃ α : Fin n → ℂ, Function.Injective α ∧
      f.map (Int.castRingHom ℂ) = ∏ i, (X - C (α i)) := by
  classical
  have e : (f.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) = f.map (Int.castRingHom ℂ) := by
    rw [Polynomial.map_map]; congr 1
  have nd : (f.map (Int.castRingHom ℂ)).roots.Nodup := by
    rw [← e]; exact nodup_roots sep.map
  have sp := IsAlgClosed.splits (f.map (Int.castRingHom ℂ))
  have card : (f.map (Int.castRingHom ℂ)).roots.toFinset.card = n := by
    rw [Multiset.toFinset_card_of_nodup nd, ← sp.natDegree_eq_card_roots, mon.natDegree_map, hn]
  let e' := (Finset.equivFinOfCardEq card).symm
  refine ⟨fun i => (e' i : ℂ), fun i j h => e'.injective (Subtype.ext h), ?_⟩
  rw [e'.prod_comp (fun x => (X - C (x : ℂ))), Finset.prod_coe_sort _ fun x => X - C x]
  conv_lhs => rw [sp.eq_prod_roots_of_monic (mon.map _)]
  rw [Finset.prod, Multiset.toFinset_val, nd.dedup]

/-- The same for numbered complex roots: some automorphism of `ℚ(α₁, …, αₙ)` has the cycle lengths
that the factorisation modulo `p` shows. -/
theorem exists_auto_of_factors_complex [DecidableEq ι] {α : ι → ℂ} (inj : Function.Injective α)
    (hα : f.map (Int.castRingHom ℂ) = ∏ i, (X - C (α i))) (p : ℕ) [Fact p.Prime]
    (s : Multiset (ZMod p)[X]) (hs : ∀ q ∈ s, q.Monic ∧ Irreducible q) (hd : s.Nodup)
    (hf : s.prod = f.map (Int.castRingHom (ZMod p))) :
    ∃ (σ : IntermediateField.adjoin ℚ (Set.range α) ≃ₐ[ℚ] IntermediateField.adjoin ℚ (Set.range α))
      (π : Equiv.Perm ι), (∀ i, (σ (inField α i) : ℂ) = α (π i)) ∧
      π.partition.parts = s.map natDegree ∧
      π.cycleType = (s.map natDegree).filter (2 ≤ ·) := by
  obtain ⟨σ, π, h1, h2⟩ := exists_auto_of_factors (isRootList_complex inj hα) p s hs hd hf
  exact ⟨σ, π, fun i => congrArg Subtype.val (h1 i), h2⟩

end Arche.Lessons.Next.N3Equation.PrimeShows
