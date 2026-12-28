import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Spectrum.Prime.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! Commutative Artinian rings: a product of maximal ideals is zero (ring.artinian.zero-product.proof),
and what the descending condition is equivalent to (ring.artinian.when.proof). -/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Climb.ArtinianRings

variable {R : Type*} [CommRing R]

/-! ### The zero ideal is a product of maximal ideals -/

/-- The products of finitely many maximal ideals. The empty product is `R`. -/
def products (R : Type*) [CommRing R] : Set (Ideal R) :=
  {I | ∃ l : List (Ideal R), (∀ M ∈ l, M.IsMaximal) ∧ l.prod = I}

/-- Step 1. A product `I` inside which no other product lies satisfies `MI = I` and `I ⊆ M` for all
maximal ideals `M`, and `I² = I`. -/
theorem smallest_product [IsArtinianRing R] : ∃ I ∈ products R,
    (∀ M : Ideal R, M.IsMaximal → M * I = I) ∧ (∀ M : Ideal R, M.IsMaximal → I ≤ M) ∧
      I * I = I := by
  obtain ⟨I, ⟨l, hl, rfl⟩, hmin⟩ := set_has_minimal_iff_artinian.mpr
    (inferInstance : IsArtinian R R) (products R) ⟨⊤, [], by simp, by simp⟩
  have below : ∀ J ∈ products R, J ≤ l.prod → J = l.prod := fun J hJ hle =>
    hle.eq_of_not_lt (hmin J hJ)
  have hM : ∀ M : Ideal R, M.IsMaximal → M * l.prod = l.prod := fun M h =>
    below _ ⟨M :: l, by simpa using ⟨h, hl⟩, by simp⟩ Ideal.mul_le_right
  refine ⟨_, ⟨l, hl, rfl⟩, hM, fun M h => (hM M h).ge.trans Ideal.mul_le_left, ?_⟩
  exact below _ ⟨l ++ l, fun M h => (List.mem_append.mp h).elim (hl M) (hl M), by simp⟩
    Ideal.mul_le_right

/-- Step 2. If `I² = I ≠ 0`, there are `a ≠ 0` and `b ∈ I` with `a = ab`. -/
theorem fixed_element [IsArtinianRing R] {I : Ideal R} (hI : I * I = I) (h0 : I ≠ ⊥) :
    ∃ a : R, a ≠ 0 ∧ ∃ b ∈ I, a = a * b := by
  obtain ⟨J, hJ, hmin⟩ := set_has_minimal_iff_artinian.mpr
    (inferInstance : IsArtinian R R) {J : Ideal R | J * I ≠ ⊥} ⟨⊤, by
      change ⊤ * I ≠ ⊥
      rwa [Ideal.top_mul]⟩
  have below : ∀ J' : Ideal R, J' * I ≠ ⊥ → J' ≤ J → J' = J := fun J' h hle =>
    hle.eq_of_not_lt (hmin J' h)
  obtain ⟨a, ha, haI⟩ : ∃ a ∈ J, Ideal.span {a} * I ≠ ⊥ := by
    by_contra! h
    refine hJ (eq_bot_iff.mpr (Ideal.mul_le.mpr fun a ha b hb => ?_))
    rw [← h a ha]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self a) hb
  have eJ : Ideal.span {a} = J := below _ haI ((Ideal.span_singleton_le_iff_mem _).mpr ha)
  have eI : Ideal.span {a} * I = Ideal.span {a} := by
    refine (below _ ?_ (Ideal.mul_le_left.trans eJ.le)).trans eJ.symm
    rwa [mul_assoc, hI]
  obtain ⟨b, hb, e⟩ := Ideal.mem_span_singleton_mul.mp (eI.ge (Ideal.mem_span_singleton_self a))
  refine ⟨a, ?_, b, hb, e.symm⟩
  rintro rfl
  exact haI (by simp)

/-- Steps 1 to 3, for lists. -/
theorem zero_mem_products [IsArtinianRing R] : (⊥ : Ideal R) ∈ products R := by
  obtain ⟨I, hI, -, hle, hsq⟩ := smallest_product (R := R)
  by_cases h0 : I = ⊥
  · exact h0 ▸ hI
  obtain ⟨a, ha, b, hb, e⟩ := fixed_element hsq h0
  -- `1 - b` lies in no maximal ideal
  have hu : IsUnit (1 - b) := by
    by_contra hu
    obtain ⟨M, hM, hbM⟩ := exists_max_ideal_of_mem_nonunits hu
    refine hM.ne_top ((Ideal.eq_top_iff_one M).mpr ?_)
    have := M.add_mem hbM (hle M hM hb)
    rwa [sub_add_cancel] at this
  exact absurd ((hu.mul_left_eq_zero).mp (by linear_combination e)) ha

/-- ring.artinian.zero-product.proof. In a commutative Artinian ring there are `n ≥ 0` and maximal
ideals `M₁, …, Mₙ` with `M₁ ⋯ Mₙ = 0`. The empty product is `R`, and if it is `0`, then `R = 0`. -/
theorem zero_product (R : Type*) [CommRing R] [IsArtinianRing R] :
    (∃ (n : ℕ) (M : Fin n → Ideal R), (∀ i, (M i).IsMaximal) ∧ ∏ i, M i = ⊥) ∧
    ∀ M : Fin 0 → Ideal R, ∏ i, M i = ⊤ ∧ (∏ i, M i = ⊥ → Subsingleton R) := by
  constructor
  · obtain ⟨l, hl, e⟩ := zero_mem_products (R := R)
    refine ⟨l.length, l.get, fun i => hl _ (l.get_mem i), ?_⟩
    rw [← List.prod_ofFn, List.ofFn_get, e]
  · intro M
    have h : ∏ i, M i = ⊤ := by simp
    exact ⟨h, fun h' => ((Submodule.subsingleton_iff R).mp
      (subsingleton_of_bot_eq_top (h'.symm.trans h)))⟩

/-! ### Cutting the ring into vector spaces -/

section Layer

variable (M L : Ideal R)

/-- The layer `L/ML`, a vector space over `R/M`. -/
abbrev Layer := L ⧸ (M • ⊤ : Submodule R L)

/-- The subspace `((J ∩ L) + ML)/ML` of `L/ML`: the classes of the elements of `J ∩ L`. -/
def sub (J : Ideal R) : Submodule (R ⧸ M) (Layer M L) where
  carrier := {t | ∃ y : L, (y : R) ∈ J ∧ Submodule.Quotient.mk y = t}
  zero_mem' := ⟨0, J.zero_mem, rfl⟩
  add_mem' := by
    rintro _ _ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
    exact ⟨y + z, J.add_mem hy hz, rfl⟩
  smul_mem' := by
    rintro c _ ⟨y, hy, rfl⟩
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨r • y, J.mul_mem_left r hy, rfl⟩

/-- The dimension of `((J ∩ L) + ML)/ML` over `R/M`. -/
noncomputable def dim (J : Ideal R) : ℕ := Module.finrank (R ⧸ M) (sub M L J)

variable {M L}

theorem sub_mono {J J' : Ideal R} (h : J ≤ J') : sub M L J ≤ sub M L J' := by
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y, h hy, rfl⟩

/-- If `J` and `J'` have the same subspace, each element of `J' ∩ L` is `y + z` with `y ∈ J ∩ L`
and `z ∈ ML`. -/
theorem split {J J' : Ideal R} (h : sub M L J = sub M L J') {x : R} (hx : x ∈ J') (hL : x ∈ L) :
    ∃ y ∈ J, y ∈ L ∧ x - y ∈ M * L := by
  obtain ⟨y, hy, e⟩ : (Submodule.Quotient.mk ⟨x, hL⟩ : Layer M L) ∈ sub M L J :=
    h ▸ ⟨⟨x, hL⟩, hx, rfl⟩
  refine ⟨y, hy, y.2, ?_⟩
  have h1 := Submodule.mem_map_of_mem (f := L.subtype) ((Submodule.Quotient.eq _).mp e.symm)
  rwa [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, smul_eq_mul] at h1

/-- Step 2. In an Artinian or Noetherian ring the vector space `L/ML` has finite dimension. The
quotients `J/ML` are its subspaces, so the chain condition passes from `R` to `L/ML`. -/
theorem layer_finite (hM : M.IsMaximal) (h : IsArtinianRing R ∨ IsNoetherianRing R) :
    Module.Finite (R ⧸ M) (Layer M L) := by
  let _ := Ideal.Quotient.field M
  have tower : IsScalarTower R (R ⧸ M) (Layer M L) := ⟨fun r c t => by
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ t
    exact congrArg Submodule.Quotient.mk (mul_smul r c t)⟩
  rcases h with h | h
  · have : IsArtinian (R ⧸ M) (Layer M L) := isArtinian_of_tower R inferInstance
    exact (IsSemisimpleModule.finite_tfae.out 1 3).mpr this
  · have : IsNoetherian (R ⧸ M) (Layer M L) := isNoetherian_of_tower R inferInstance
    exact (IsSemisimpleModule.finite_tfae.out 1 2).mpr this

theorem dim_mono (hM : M.IsMaximal) (hf : Module.Finite (R ⧸ M) (Layer M L)) {J J' : Ideal R}
    (h : J ≤ J') : dim M L J ≤ dim M L J' := by
  let _ := Ideal.Quotient.field M
  exact Submodule.finrank_mono (sub_mono h)

theorem dim_le (hM : M.IsMaximal) (hf : Module.Finite (R ⧸ M) (Layer M L)) (J : Ideal R) :
    dim M L J ≤ Module.finrank (R ⧸ M) (Layer M L) := by
  let _ := Ideal.Quotient.field M
  exact Submodule.finrank_le _

theorem sub_eq (hM : M.IsMaximal) (hf : Module.Finite (R ⧸ M) (Layer M L)) {J J' : Ideal R}
    (h : J ≤ J') (e : dim M L J = dim M L J') : sub M L J = sub M L J' := by
  let _ := Ideal.Quotient.field M
  exact Submodule.eq_of_le_of_finrank_eq (sub_mono h) e

end Layer

/-- Step 1. If `R` is Artinian, or if it is Noetherian with all prime ideals maximal, then a
product of maximal ideals `M₀ ⋯ Mₙ₋₁` is `0`. -/
theorem maximal_product (h : IsArtinianRing R ∨
      (IsNoetherianRing R ∧ ∀ P : Ideal R, P.IsPrime → P.IsMaximal)) :
    ∃ (n : ℕ) (M : ℕ → Ideal R), (∀ k < n, (M k).IsMaximal) ∧ ∏ k ∈ Finset.range n, M k = ⊥ := by
  obtain ⟨l, hl, e⟩ : (⊥ : Ideal R) ∈ products R := by
    rcases h with h | ⟨h, hP⟩
    · obtain ⟨n, M, hM, e⟩ := (zero_product R).1
      refine ⟨List.ofFn M, fun J hJ => ?_, by rw [List.prod_ofFn, e]⟩
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' M J).mp hJ
      exact hM i
    · obtain ⟨Z, hZ⟩ := PrimeSpectrum.exists_primeSpectrum_prod_le R ⊥
      refine ⟨(Z.map PrimeSpectrum.asIdeal).toList, fun M hM => ?_, ?_⟩
      · obtain ⟨p, -, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toList.mp hM)
        exact hP _ p.2
      · rw [Multiset.prod_toList]
        exact le_bot_iff.mp hZ
  refine ⟨l.length, fun k => if h : k < l.length then l[k] else ⊤, fun k hk => ?_, ?_⟩
  · dsimp only
    rw [dite_eq_left hk]
    exact hl _ (List.getElem_mem hk)
  · rw [← e, ← Fin.prod_univ_eq_prod_range (fun k => if h : k < l.length then l[k] else ⊤)]
    conv_rhs => rw [← List.ofFn_get l, List.prod_ofFn]
    exact Finset.prod_congr rfl fun i _ => dite_eq_left i.2

section Count

variable (M : ℕ → Ideal R)

/-- The product `Lₖ` of the first `k` ideals; `L₀ = R`. -/
def first (k : ℕ) : Ideal R := ∏ i ∈ Finset.range k, M i

theorem first_succ (k : ℕ) : M k * first M k = first M (k + 1) := by
  rw [first, first, Finset.prod_range_succ, mul_comm]

/-- The sum `f₁(J) + ⋯ + fₙ(J)`. -/
noncomputable def total (n : ℕ) (J : Ideal R) : ℕ :=
  ∑ k ∈ Finset.range n, dim (M k) (first M k) J

variable {M} {n : ℕ}

/-- Step 3. If `J ⊂ J'`, at least one of the dimensions grows. -/
theorem total_lt (hM : ∀ k < n, (M k).IsMaximal) (h0 : first M n = ⊥)
    (hf : ∀ k < n, Module.Finite (R ⧸ M k) (Layer (M k) (first M k))) {J J' : Ideal R}
    (h : J < J') : total M n J < total M n J' := by
  have le : ∀ k ∈ Finset.range n, dim (M k) (first M k) J ≤ dim (M k) (first M k) J' :=
    fun k hk => dim_mono (hM k (Finset.mem_range.mp hk)) (hf k (Finset.mem_range.mp hk)) h.le
  refine Finset.sum_lt_sum le ?_
  by_contra! no
  have eq : ∀ k < n, sub (M k) (first M k) J = sub (M k) (first M k) J' := fun k hk =>
    sub_eq (hM k hk) (hf k hk) h.le
      ((le k (Finset.mem_range.mpr hk)).antisymm (no k (Finset.mem_range.mpr hk)))
  -- `J' ∩ Lₖ ⊆ J` for `k = n, n - 1, …, 0`
  have key : ∀ j ≤ n, ∀ x ∈ J', x ∈ first M (n - j) → x ∈ J := by
    intro j
    induction j with
    | zero =>
      intro _ x _ hx
      rw [Nat.sub_zero, h0] at hx
      exact (Submodule.mem_bot R).mp hx ▸ J.zero_mem
    | succ j ih =>
      intro hj x hx hL
      obtain ⟨y, hy, -, hz⟩ := split (eq (n - (j + 1)) (by omega)) hx hL
      rw [first_succ, show n - (j + 1) + 1 = n - j by omega] at hz
      have := ih (by omega) (x - y) (J'.sub_mem hx (h.le hy)) hz
      simpa using J.add_mem this hy
  refine h.not_ge fun x hx => key n le_rfl x hx ?_
  rw [Nat.sub_self, first, Finset.prod_range_zero, Ideal.one_eq_top]
  exact Submodule.mem_top

end Count

/-- A number `N` with `k ≤ N` for every chain `I₀ ⊂ I₁ ⊂ ⋯ ⊂ Iₖ` of ideals. -/
def Bounds (R : Type*) [CommRing R] (N : ℕ) : Prop :=
  ∀ (k : ℕ) (I : Fin (k + 1) → Ideal R), StrictMono I → k ≤ N

/-- Step 3. A bound for all chains, the sum of the dimensions of the layers. -/
theorem bounded (h : IsArtinianRing R ∨
      (IsNoetherianRing R ∧ ∀ P : Ideal R, P.IsPrime → P.IsMaximal)) : ∃ N, Bounds R N := by
  obtain ⟨n, M, hM, h0⟩ := maximal_product h
  have hf : ∀ k < n, Module.Finite (R ⧸ M k) (Layer (M k) (first M k)) := fun k hk =>
    layer_finite (hM k hk) (h.imp id And.left)
  set N := ∑ k ∈ Finset.range n, Module.finrank (R ⧸ M k) (Layer (M k) (first M k))
  refine ⟨N, fun k I hI => ?_⟩
  have le : ∀ J, total M n J ≤ N := fun J => Finset.sum_le_sum fun k hk =>
    dim_le (hM k (Finset.mem_range.mp hk)) (hf k (Finset.mem_range.mp hk)) J
  have mono : StrictMono fun i => total M n (I i) := fun i j hij => total_lt hM h0 hf (hI hij)
  have := Fintype.card_le_of_injective
    (fun i => (⟨total M n (I i), Nat.lt_succ_of_le (le _)⟩ : Fin (N + 1)))
    fun i j hij => mono.injective (Fin.val_eq_of_eq hij)
  simpa using this

/-- Step 4. If all chains have a common bound, no sequence of ideals descends or climbs for ever. -/
theorem of_bounded {N : ℕ} (h : Bounds R N) : IsArtinianRing R ∧ IsNoetherianRing R := by
  constructor
  · refine ⟨(RelEmbedding.wellFounded_iff_isEmpty.mpr ⟨fun f => ?_⟩).apply⟩
    have := h (N + 1) (fun i => f (N + 1 - i)) fun i j hij => f.map_rel_iff.mpr (by
      have : (i : ℕ) < j := hij
      omega)
    omega
  · refine isNoetherian_iff.mpr ⟨(RelEmbedding.wellFounded_iff_isEmpty.mpr ⟨fun f => ?_⟩).apply⟩
    have := h (N + 1) (fun i => f i) fun i j hij => f.map_rel_iff.mpr hij
    omega

/-- ring.artinian.when.proof. For a commutative ring `R` are equivalent: (a) `R` is Artinian;
(b) `R` is Noetherian and every prime ideal is maximal; (c) the chains of different ideals have a
common bound. If they hold, `R` has only finitely many prime ideals. -/
theorem when (R : Type*) [CommRing R] :
    (IsArtinianRing R ↔ IsNoetherianRing R ∧ ∀ P : Ideal R, P.IsPrime → P.IsMaximal) ∧
    (IsArtinianRing R ↔ ∃ N : ℕ, ∀ (k : ℕ) (I : Fin (k + 1) → Ideal R), StrictMono I → k ≤ N) ∧
    (IsArtinianRing R → {P : Ideal R | P.IsPrime}.Finite) := by
  -- every prime ideal is one of the `Mᵢ`
  have primes : IsArtinianRing R → ∃ (n : ℕ) (M : ℕ → Ideal R), (∀ k < n, (M k).IsMaximal) ∧
      ∀ P : Ideal R, P.IsPrime → ∃ k < n, P = M k := fun ha => by
    obtain ⟨n, M, hM, h0⟩ := maximal_product (Or.inl ha)
    refine ⟨n, M, hM, fun P hP => ?_⟩
    obtain ⟨k, hk, hle⟩ := (Ideal.IsPrime.prod_le hP).mp (h0.le.trans (bot_le : ⊥ ≤ P))
    have hk := Finset.mem_range.mp hk
    exact ⟨k, hk, ((hM k hk).eq_of_le hP.ne_top hle).symm⟩
  have ac : IsArtinianRing R → ∃ N, Bounds R N := fun ha => bounded (Or.inl ha)
  have ca : (∃ N, Bounds R N) → IsArtinianRing R := fun ⟨_, h⟩ => (of_bounded h).1
  refine ⟨⟨fun ha => ⟨?_, fun P hP => ?_⟩, fun hb => ca (bounded (Or.inr hb))⟩, ⟨ac, ca⟩,
    fun ha => ?_⟩
  · obtain ⟨N, h⟩ := ac ha
    exact (of_bounded h).2
  · obtain ⟨n, M, hM, h⟩ := primes ha
    obtain ⟨k, hk, rfl⟩ := h P hP
    exact hM k hk
  · obtain ⟨n, M, -, h⟩ := primes ha
    refine ((Finset.range n).finite_toSet.image M).subset fun P hP => ?_
    obtain ⟨k, hk, rfl⟩ := h P hP
    exact ⟨k, by simpa using hk, rfl⟩

end Arche.Lessons.Next.N9Climb.ArtinianRings
