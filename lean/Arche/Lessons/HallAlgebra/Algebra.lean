import Arche.Lessons.HallAlgebra.Duality

/-!
# The Hall algebra
-/

namespace Arche.Lessons.HallAlgebra.Algebra

open Shared TauCeti TauCeti.FinAbPGroupClass
open scoped Classical

attribute [local instance 2000] Fintype.ofFinite

variable {p : ℕ} [hp : Fact p.Prime]

/-- The type of `K₂ / K₁` for subgroups `K₁ ≤ K₂`. -/
noncomputable def rel (p : ℕ) {M : Type*} [AddCommGroup M] (K₁ K₂ : AddSubgroup M) : Par :=
  ty p (K₂ ⧸ K₁.addSubgroupOf K₂)

section Subgroups
variable {M : Type*} [AddCommGroup M]

omit hp in
/-- For subgroups `K₁, K₂` of a subgroup `N`, the quotient does not change if they are regarded as
subgroups of `M`. -/
theorem rel_map (N : AddSubgroup M) (K₁ K₂ : AddSubgroup N) :
    rel p (K₁.map N.subtype) (K₂.map N.subtype) = rel p K₁ K₂ := by
  refine (ty_congr (QuotientAddGroup.congr _ _
    (K₂.equivMapOfInjective N.subtype N.subtype_injective) ?_)).symm
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.1, hy, rfl⟩
  · rintro ⟨y, hy, h⟩
    obtain ⟨x, hx⟩ := x
    obtain ⟨z, hz, rfl⟩ := hx
    obtain rfl : y = z := N.subtype_injective h
    exact ⟨⟨y, hz⟩, hy, rfl⟩

omit hp in
theorem rel_top (K : AddSubgroup M) : rel p K ⊤ = ty p (M ⧸ K) := by
  refine ty_congr (QuotientAddGroup.congr _ _ AddSubgroup.topEquiv ?_)
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hx; exact ⟨⟨x, trivial⟩, hx, rfl⟩

omit hp in
theorem rel_self_quot (N : AddSubgroup M) (K : AddSubgroup N) :
    rel p (K.map N.subtype) N = ty p (N ⧸ K) := by
  have h := rel_map (p := p) N K ⊤
  rw [rel_top, ← AddMonoidHom.range_eq_map, AddSubgroup.range_subtype] at h
  exact h

omit hp in
/-- `N₂ / N₁` is a subgroup of `M / N₁`. -/
theorem rel_quot (N₁ N₂ : AddSubgroup M) :
    ty p (N₂.map (QuotientAddGroup.mk' N₁)) = rel p N₁ N₂ := by
  let f : N₂ →+ N₂.map (QuotientAddGroup.mk' N₁) := (QuotientAddGroup.mk' N₁).addSubgroupMap N₂
  have hf : Function.Surjective f := AddMonoidHom.addSubgroupMap_surjective _ _
  have hk : f.ker = N₁.addSubgroupOf N₂ := by
    ext x
    exact Subtype.ext_iff.trans (QuotientAddGroup.eq_zero_iff (x : M))
  exact ty_congr ((QuotientAddGroup.quotientKerEquivOfSurjective f hf).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq hk))

omit hp in
/-- `(M / N₁) / (N₂ / N₁) ≅ M / N₂`. -/
theorem quot_quot {N₁ N₂ : AddSubgroup M} (h : N₁ ≤ N₂) :
    ty p ((M ⧸ N₁) ⧸ N₂.map (QuotientAddGroup.mk' N₁)) = ty p (M ⧸ N₂) :=
  ty_congr (QuotientAddGroup.quotientQuotientEquivQuotient N₁ N₂ h)

/-- The subgroups of a subgroup `N` are the subgroups of `M` that are contained in `N`. -/
theorem sum_sub [Finite M] (N : AddSubgroup M) (f : AddSubgroup M → ℤ) :
    ∑ K : AddSubgroup N, f (K.map N.subtype) = ∑ K : AddSubgroup M, if K ≤ N then f K else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun K _ => K.map N.subtype) (fun K _ => ?_)
    (fun K _ L _ h => AddSubgroup.map_injective N.subtype_injective h) (fun K hK => ?_)
    fun _ _ => rfl
  · rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, AddSubgroup.map_subtype_le K⟩
  · exact ⟨K.addSubgroupOf N, Finset.mem_univ _,
      AddSubgroup.map_addSubgroupOf_eq_of_le (Finset.mem_filter.1 hK).2⟩

/-- The subgroups of `M / N` are the `K / N` for exactly one `K` with `N ≤ K ≤ M`. -/
theorem sum_quot [Finite M] (N : AddSubgroup M) (f : AddSubgroup (M ⧸ N) → ℤ) :
    ∑ L : AddSubgroup (M ⧸ N), f L =
      ∑ K : AddSubgroup M, if N ≤ K then f (K.map (QuotientAddGroup.mk' N)) else 0 := by
  rw [← Finset.sum_filter]
  refine (Finset.sum_bij (fun K _ => K.map (QuotientAddGroup.mk' N)) (fun K _ => Finset.mem_univ _)
    (fun K hK L hL h => ?_) (fun L _ => ⟨L.comap (QuotientAddGroup.mk' N), ?_, ?_⟩)
    fun _ _ => rfl).symm
  · have h2 := congrArg (AddSubgroup.comap (QuotientAddGroup.mk' N)) h
    rwa [AddSubgroup.comap_map_eq_self (by simpa using (Finset.mem_filter.1 hK).2),
      AddSubgroup.comap_map_eq_self (by simpa using (Finset.mem_filter.1 hL).2)] at h2
  · rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun a ha => ?_⟩
    change (a : M ⧸ N) ∈ L
    rw [(QuotientAddGroup.eq_zero_iff a).2 ha]; exact L.zero_mem
  · exact AddSubgroup.map_comap_eq_self_of_surjective (QuotientAddGroup.mk'_surjective N) L

end Subgroups

omit hp in
theorem ty_map {M : Type*} [AddCommGroup M] (N : AddSubgroup M) (K : AddSubgroup N) :
    ty p (K.map N.subtype) = ty p K :=
  (ty_congr (K.equivMapOfInjective N.subtype N.subtype_injective)).symm

/-- Step 1. Both ways to put brackets count the chains `N₁ ≤ N₂ ≤ M` with quotients of the types
`μ, ν, ϱ` from the bottom to the top. -/
theorem assoc_coeff {M : Type} [AddCommGroup M] [Finite M] (hM : IsAddPGroup p M) (μ ν ρ : Par) :
    coeff p (ty p M) (hallMul p (hallMul p (u p μ) (u p ν)) (u p ρ)) =
        ∑ N₂ : AddSubgroup M, ∑ N₁ : AddSubgroup M,
          (if N₁ ≤ N₂ ∧ ty p N₁ = μ ∧ rel p N₁ N₂ = ν ∧ ty p (M ⧸ N₂) = ρ then 1 else 0) ∧
      coeff p (ty p M) (hallMul p (u p μ) (hallMul p (u p ν) (u p ρ))) =
        ∑ N₁ : AddSubgroup M, ∑ N₂ : AddSubgroup M,
          (if N₁ ≤ N₂ ∧ ty p N₁ = μ ∧ rel p N₁ N₂ = ν ∧ ty p (M ⧸ N₂) = ρ then 1 else 0) := by
  constructor
  · rw [coeff_mul_u hM]
    refine Finset.sum_congr rfl fun N₂ _ => ?_
    rw [hallMul_u, coeff_basisProduct, hallNumber_eq (psub hM N₂)]
    have h := sum_sub N₂ fun K => if ty p K = μ ∧ rel p K N₂ = ν then 1 else 0
    simp only [ty_map, rel_self_quot] at h
    push_cast
    rw [h]
    split_ifs with h1
    · exact Finset.sum_congr rfl fun N₁ _ => by split_ifs <;> simp_all
    · exact (Finset.sum_eq_zero fun N₁ _ => ite_eq_right fun h => h1 h.2.2.2).symm
  · rw [coeff_u_mul hM]
    refine Finset.sum_congr rfl fun N₁ _ => ?_
    rw [hallMul_u, coeff_basisProduct, hallNumber_eq (pquot hM N₁)]
    push_cast
    rw [sum_quot N₁ fun L => if ty p L = ν ∧ ty p ((M ⧸ N₁) ⧸ L) = ρ then 1 else 0]
    split_ifs with h1
    · refine Finset.sum_congr rfl fun N₂ _ => ?_
      by_cases h2 : N₁ ≤ N₂
      · rw [ite_eq_left h2, rel_quot, quot_quot h2]
        simp [h1, h2]
      · simp [h2]
    · exact (Finset.sum_eq_zero fun N₂ _ => ite_eq_right fun h => h1 h.2.1).symm

theorem assoc_u (μ ν ρ : Par) :
    hallMul p (hallMul p (u p μ) (u p ν)) (u p ρ) =
      hallMul p (u p μ) (hallMul p (u p ν) (u p ρ)) := by
  refine H_ext fun κ => ?_
  rw [← ty_toGroup (p := p) κ]
  obtain ⟨h1, h2⟩ := assoc_coeff (pgroup_toGroup (p := p) κ) μ ν ρ
  rw [h1, h2, Finset.sum_comm]

theorem hall_assoc (x y z : H p) :
    hallMul p (hallMul p x y) z = hallMul p x (hallMul p y z) := by
  have hz (x y : H p) : ∀ ρ, hallMul p (hallMul p x y) (u p ρ) =
      hallMul p x (hallMul p y (u p ρ)) := by
    intro ρ
    have hy (x : H p) : ∀ ν, hallMul p (hallMul p x (u p ν)) (u p ρ) =
        hallMul p x (hallMul p (u p ν) (u p ρ)) := by
      intro ν
      exact DFunLike.congr_fun (hom_ext
        (f := ((hallMul p).flip (u p ρ)).comp ((hallMul p).flip (u p ν)))
        (g := (hallMul p).flip (hallMul p (u p ν) (u p ρ))) fun μ => assoc_u μ ν ρ) x
    exact DFunLike.congr_fun (hom_ext
      (f := ((hallMul p).flip (u p ρ)).comp (hallMul p x))
      (g := (hallMul p x).comp ((hallMul p).flip (u p ρ))) (hy x)) y
  exact DFunLike.congr_fun (hom_ext (f := hallMul p (hallMul p x y))
    (g := (hallMul p x).comp (hallMul p y)) (hz x y)) z

/-- Step 2. The only subgroup of type `∅` is `0`. -/
theorem u_zero_mul (x : H p) : hallMul p (u p 0) x = x := by
  refine H_ext fun κ => ?_
  have hM := pgroup_toGroup (p := p) κ
  conv_lhs => rw [← ty_toGroup (p := p) κ]
  rw [coeff_u_mul hM, Finset.sum_eq_single ⊥]
  · rw [ite_eq_left ((ty_eq_zero_iff (psub hM _)).2 inferInstance),
      ty_congr (QuotientAddGroup.quotientBot), ty_toGroup]
  · intro N _ hN
    refine ite_eq_right fun h => hN ?_
    have := (ty_eq_zero_iff (psub hM _)).1 h
    exact N.eq_bot_of_subsingleton
  · simp

/-- Step 2. The only subgroup with a quotient of type `∅` is the whole group. -/
theorem mul_u_zero (x : H p) : hallMul p x (u p 0) = x := by
  refine H_ext fun κ => ?_
  have hM := pgroup_toGroup (p := p) κ
  conv_lhs => rw [← ty_toGroup (p := p) κ]
  rw [coeff_mul_u hM, Finset.sum_eq_single ⊤]
  · rw [ite_eq_left ((ty_eq_zero_iff (pquot hM _)).2 QuotientAddGroup.subsingleton_quotient_top),
      ty_congr AddSubgroup.topEquiv, ty_toGroup]
  · intro N _ hN
    refine ite_eq_right fun h => hN ?_
    have := (ty_eq_zero_iff (pquot hM _)).1 h
    exact QuotientAddGroup.subsingleton_iff.1 this
  · simp

/-- Step 3. -/
theorem hall_comm (x y : H p) : hallMul p x y = hallMul p y x := by
  have hu (μ ν : Par) : hallMul p (u p μ) (u p ν) = hallMul p (u p ν) (u p μ) := by
    refine H_ext fun κ => ?_
    rw [hallMul_u, hallMul_u, coeff_basisProduct, coeff_basisProduct, Duality.hallNumber_comm]
  have h1 (y : H p) (μ : Par) : hallMul p (u p μ) y = hallMul p y (u p μ) :=
    DFunLike.congr_fun (hom_ext (f := hallMul p (u p μ)) (g := (hallMul p).flip (u p μ)) (hu μ)) y
  exact DFunLike.congr_fun (hom_ext (f := (hallMul p).flip y) (g := hallMul p y) (h1 y)) x

/-- The Hall algebra. -/
noncomputable instance : CommRing (H p) :=
  { (inferInstance : AddCommGroup (H p)) with
    mul := fun x y => hallMul p x y
    one := u p 0
    left_distrib := fun x y z => map_add (hallMul p x) y z
    right_distrib := fun x y z => by
      change hallMul p (x + y) z = hallMul p x z + hallMul p y z
      rw [map_add]; rfl
    zero_mul := fun x => by change hallMul p 0 x = 0; rw [map_zero]; rfl
    mul_zero := fun x => map_zero (hallMul p x)
    mul_assoc := hall_assoc
    one_mul := u_zero_mul
    mul_one := mul_u_zero
    mul_comm := hall_comm }

theorem mul_eq (x y : H p) : x * y = hallMul p x y := rfl

theorem one_eq : (1 : H p) = u p 0 := rfl

/-- A chain `0 = N₀ ≤ N₁ ≤ ⋯ ≤ N_s = M` of subgroups such that `N_i / N_{i-1}` has the type
`τ_i`. -/
structure IsChain (p : ℕ) {M : Type*} [AddCommGroup M] {s : ℕ} (τ : Fin s → Par)
    (N : Fin (s + 1) → AddSubgroup M) : Prop where
  zero : N 0 = ⊥
  last : N (Fin.last s) = ⊤
  le : ∀ i : Fin s, N i.castSucc ≤ N i.succ
  type : ∀ i : Fin s, rel p (N i.castSucc) (N i.succ) = τ i

omit hp in
/-- The chains with `N_{s} = K` are the chains in `K`. -/
theorem card_fibre {M : Type} [AddCommGroup M] [Finite M] {s : ℕ} (τ : Fin (s + 1) → Par)
    (K : AddSubgroup M) : Nat.card {N : Fin (s + 2) → AddSubgroup M //
      IsChain p τ N ∧ N (Fin.last s).castSucc = K} =
    if ty p (M ⧸ K) = τ (Fin.last s) then
      Nat.card {N : Fin (s + 1) → AddSubgroup K // IsChain p (fun i => τ i.castSucc) N} else 0 := by
  split_ifs with hK
  · symm
    let F (c : Fin (s + 1) → AddSubgroup K) : Fin (s + 2) → AddSubgroup M :=
      Fin.snoc (fun i => (c i).map K.subtype) ⊤
    have F1 (c : Fin (s + 1) → AddSubgroup K) (i : Fin (s + 1)) :
        F c i.castSucc = (c i).map K.subtype := Fin.snoc_castSucc (α := fun _ => AddSubgroup M) _ _ _
    have F2 (c : Fin (s + 1) → AddSubgroup K) : F c (Fin.last (s + 1)) = ⊤ :=
      Fin.snoc_last (α := fun _ => AddSubgroup M) _ _
    have hl {c : Fin (s + 1) → AddSubgroup K} (hc : IsChain p (fun i => τ i.castSucc) c) :
        F c (Fin.last s).castSucc = K := by
      rw [F1, hc.last, ← AddMonoidHom.range_eq_map, AddSubgroup.range_subtype]
    refine Nat.card_congr (Equiv.ofBijective (fun c => ⟨F c.1, ⟨?_, F2 _, ?_, ?_⟩, hl c.2⟩)
      ⟨fun c c' h => ?_, ?_⟩)
    · rw [← Fin.castSucc_zero, F1, c.2.zero, AddSubgroup.map_bot]
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.succ_last, F2]; exact le_top
      · rw [Fin.succ_castSucc, F1, F1]
        exact AddSubgroup.map_mono (c.2.le j)
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.succ_last, F2, hl c.2, rel_top, hK]
      · rw [Fin.succ_castSucc, F1, F1, rel_map]
        exact c.2.type j
    · refine Subtype.ext (funext fun i => ?_)
      have := congrFun (congrArg Subtype.val h) i.castSucc
      change F c.1 _ = F c'.1 _ at this
      rw [F1, F1] at this
      exact AddSubgroup.map_injective K.subtype_injective this
    · rintro ⟨N, hN, hNK⟩
      have hle (i : Fin (s + 1)) : N i.castSucc ≤ K := by
        rw [← hNK]
        exact (Fin.monotone_iff_le_succ.2 hN.le) (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i))
      have hm (i : Fin (s + 1)) : ((N i.castSucc).addSubgroupOf K).map K.subtype = N i.castSucc :=
        AddSubgroup.map_addSubgroupOf_eq_of_le (hle i)
      refine ⟨⟨fun i => (N i.castSucc).addSubgroupOf K, ?_, ?_, fun i => ?_, fun i => ?_⟩, ?_⟩
      · change (N 0).addSubgroupOf K = ⊥
        rw [hN.zero, AddSubgroup.bot_addSubgroupOf]
      · change (N (Fin.last s).castSucc).addSubgroupOf K = ⊤
        rw [hNK, AddSubgroup.addSubgroupOf_self]
      · exact fun x hx => hN.le i.castSucc hx
      · rw [← rel_map, hm, hm, ← Fin.succ_castSucc]
        exact hN.type i.castSucc
      · refine Subtype.ext (funext fun i => ?_)
        change F _ i = N i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [F2, hN.last]
        · rw [F1, hm]
  · refine @Nat.card_of_isEmpty _ ⟨fun N => hK ?_⟩
    have := N.2.1.type (Fin.last s)
    rwa [Fin.succ_last, N.2.1.last, rel_top, N.2.2] at this

/-- Step 1 for longer products, by induction on `s`. -/
theorem coeff_prod {s : ℕ} (τ : Fin s → Par) {M : Type} [AddCommGroup M] [Finite M]
    (hM : IsAddPGroup p M) : coeff p (ty p M) (List.ofFn fun i => u p (τ i)).prod =
      Nat.card {N : Fin (s + 1) → AddSubgroup M // IsChain p τ N} := by
  induction s generalizing M with
  | zero =>
    rw [List.ofFn_zero, List.prod_nil, one_eq, coeff_u]
    split_ifs with h <;> rw [ty_eq_zero_iff hM] at h
    · have : Unique {N : Fin 1 → AddSubgroup M // IsChain p τ N} :=
        { default := ⟨fun _ => ⊥, rfl, Subsingleton.elim _ _, fun i => i.elim0, fun i => i.elim0⟩
          uniq := fun N => Subtype.ext (funext fun i => Subsingleton.elim _ _) }
      rw [Nat.card_unique]; rfl
    · have : IsEmpty {N : Fin 1 → AddSubgroup M // IsChain p τ N} := ⟨fun N => h (by
        have := N.2.zero.symm.trans N.2.last
        exact (AddSubgroup.subsingleton_iff (G := M)).1 (subsingleton_of_bot_eq_top this))⟩
      rw [Nat.card_of_isEmpty]; rfl
  | succ s ih =>
    rw [List.ofFn_succ', List.prod_concat, mul_eq, coeff_mul_u hM]
    have h : Nat.card {N : Fin (s + 1 + 1) → AddSubgroup M // IsChain p τ N} =
        ∑ K : AddSubgroup M, Nat.card {N : Fin (s + 2) → AddSubgroup M //
          IsChain p τ N ∧ N (Fin.last s).castSucc = K} := by
      rw [Nat.card_congr (Equiv.sigmaFiberEquiv fun N : {N : Fin (s + 1 + 1) → AddSubgroup M //
        IsChain p τ N} => N.1 (Fin.last s).castSucc).symm, Nat.card_sigma]
      exact Finset.sum_congr rfl fun K _ =>
        Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun N => IsChain p τ N)
          fun N => N (Fin.last s).castSucc = K)
    rw [h]
    push_cast
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [card_fibre]
    split_ifs with hK
    · exact ih _ (psub hM K)
    · rfl

/-- Certificate for `grp.hall.algebra.proof`. The product `u_μ u_ν = ∑ G^κ_{μν}(p) u_κ` on the free
abelian group `H(p)` with the basis `u_μ` is that of a commutative ring with the identity `u_∅`
(the instance `CommRing (H p)`), and the coefficient of `u_κ` in `u_{τ₁} ⋯ u_{τ_s}` is the number of
the chains `0 = N₀ ≤ ⋯ ≤ N_s = M_κ` such that `N_i / N_{i-1}` has the type `τ_i`. -/
theorem hallAlgebra (p : ℕ) [Fact p.Prime] :
    (∀ μ ν : Par, u p μ * u p ν = basisProduct p μ ν ∧
      ∀ κ, coeff p κ (u p μ * u p ν) = hallNumber p κ μ ν) ∧
    (∀ x y z : H p, x * y * z = x * (y * z)) ∧ (∀ x y : H p, x * y = y * x) ∧
    (∀ x : H p, u p 0 * x = x ∧ x * u p 0 = x) ∧
    (∀ x y z : H p, x * (y + z) = x * y + x * z) ∧
    ∀ (s : ℕ) (τ : Fin s → Par) (κ : Par), coeff p κ (List.ofFn fun i => u p (τ i)).prod =
      Nat.card {N : Fin (s + 1) → AddSubgroup (toGroup p κ) //
        N 0 = ⊥ ∧ N (Fin.last s) = ⊤ ∧ ∀ i : Fin s, N i.castSucc ≤ N i.succ ∧
          Nonempty ((N i.succ ⧸ (N i.castSucc).addSubgroupOf (N i.succ)) ≃+ toGroup p (τ i))} := by
  refine ⟨fun μ ν => ⟨hallMul_u μ ν, fun κ => ?_⟩, mul_assoc, mul_comm,
    fun x => ⟨one_mul x, mul_one x⟩, mul_add, fun s τ κ => ?_⟩
  · rw [mul_eq, hallMul_u, coeff_basisProduct]
  · have hM := pgroup_toGroup (p := p) κ
    have h := coeff_prod τ hM
    rw [ty_toGroup] at h
    rw [h]
    congr 1
    refine Nat.card_congr (Equiv.subtypeEquivRight fun N => ?_)
    have e (i : Fin s) : rel p (N i.castSucc) (N i.succ) = τ i ↔
        Nonempty ((N i.succ ⧸ (N i.castSucc).addSubgroupOf (N i.succ)) ≃+ toGroup p (τ i)) :=
      ty_eq_iff (pquot (psub hM _) _) _
    exact ⟨fun h => ⟨h.zero, h.last, fun i => ⟨h.le i, (e i).1 (h.type i)⟩⟩,
      fun h => ⟨h.1, h.2.1, fun i => (h.2.2 i).1, fun i => (e i).2 (h.2.2 i).2⟩⟩

end Arche.Lessons.HallAlgebra.Algebra
