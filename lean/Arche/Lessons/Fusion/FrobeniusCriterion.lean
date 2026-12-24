import Arche.Lessons.Fusion.Alperin
import Mathlib.GroupTheory.Focal

namespace Arche.Lessons.Fusion.FrobeniusCriterion

open Shared
open scoped Pointwise commutatorElement

/-- `K` is a normal `p`-complement of `G`. -/
def IsComplement (p : ℕ) {G : Type*} [Group G] (K : Subgroup G) : Prop :=
  K.Normal ∧ ¬ p ∣ Nat.card K ∧ ∀ g : G, ∃ k : ℕ, g ^ p ^ k ∈ K

/-- `G` has a normal `p`-complement. -/
def HasComplement (p : ℕ) (G : Type*) [Group G] : Prop := ∃ K : Subgroup G, IsComplement p K

section
variable {p : ℕ} {G : Type*} [Group G]

/-- The last condition of `IsComplement` says that `G/K` is a `p`-group. -/
theorem quotient_pgroup (K : Subgroup G) [K.Normal] :
    IsPGroup p (G ⧸ K) ↔ ∀ g : G, ∃ k : ℕ, g ^ p ^ k ∈ K := by
  constructor
  · intro h g
    obtain ⟨k, hk⟩ := h (g : G ⧸ K)
    exact ⟨k, (QuotientGroup.eq_one_iff _).1 (by rw [QuotientGroup.mk_pow]; exact hk)⟩
  · intro h x
    induction x using QuotientGroup.induction_on with | H g =>
    obtain ⟨k, hk⟩ := h g
    exact ⟨k, by rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).2 hk⟩

theorem hasComplement_iff : (∃ K : Subgroup G, ∃ _ : K.Normal, ¬ p ∣ Nat.card K ∧
    IsPGroup p (G ⧸ K)) ↔ HasComplement p G := by
  constructor
  · rintro ⟨K, h, hp, hq⟩; exact ⟨K, h, hp, (quotient_pgroup K).1 hq⟩
  · rintro ⟨K, h, hp, hq⟩; exact ⟨K, h, hp, (quotient_pgroup K).2 hq⟩

/-- (c) for one subgroup `H`: `N_G(H)/C_G(H)` is a `p`-group. -/
def Local (p : ℕ) (H : Subgroup G) : Prop :=
  IsPGroup p (Subgroup.normalizer (H : Set G) ⧸
    (Subgroup.centralizer (H : Set G)).subgroupOf (Subgroup.normalizer (H : Set G)))

theorem local_iff (H : Subgroup G) : Local p H ↔
    ∀ g ∈ Subgroup.normalizer (H : Set G), ∃ k : ℕ, g ^ p ^ k ∈ Subgroup.centralizer (H : Set G) := by
  rw [Local, quotient_pgroup]
  exact ⟨fun h g hg => h ⟨g, hg⟩, fun h g => h g g.2⟩

/-- Step 1. If `K` is a normal `p`-complement of `G`, then `U ∩ K` is one of `U`. -/
theorem complement_sub [Finite G] (h : HasComplement p G) (U : Subgroup G) : HasComplement p U := by
  obtain ⟨K, hK, hp, hq⟩ := h
  refine ⟨K.subgroupOf U, hK.subgroupOf U, fun hd => hp (hd.trans ?_), fun u => hq u⟩
  let f : K.subgroupOf U →* K :=
    { toFun := fun x => ⟨x, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  exact Subgroup.card_dvd_of_injective f fun a b h =>
    Subtype.ext (Subtype.ext (congrArg (fun x : K => (x : G)) h))

/-- An element of order prime to `p` lies in a normal subgroup `K` with a `p`-group as quotient. -/
theorem mem_of_coprime [Fact p.Prime] {K : Subgroup G} (hq : ∀ g : G, ∃ k : ℕ, g ^ p ^ k ∈ K) {g : G}
    (hg : ¬ p ∣ orderOf g) : g ∈ K := by
  obtain ⟨k, hk⟩ := hq g
  have c : (orderOf g).Coprime (p ^ k) := (((Fact.out : p.Prime).coprime_iff_not_dvd.2 hg).symm).pow_right k
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime c.symm
  rw [← hm]; exact K.pow_mem hk m

theorem pgroup_inf_coprime [Finite G] [Fact p.Prime] {H K : Subgroup G} (hH : IsPGroup p H)
    (hK : ¬ p ∣ Nat.card K) : H ⊓ K = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨h1, h2⟩
  obtain ⟨k, hk⟩ := hH ⟨x, h1⟩
  have hk : x ^ p ^ k = 1 := congrArg Subtype.val hk
  have d1 := orderOf_dvd_of_pow_eq_one hk
  have d2 : orderOf x ∣ Nat.card K := by
    have := orderOf_dvd_natCard (⟨x, h2⟩ : K); rwa [Subgroup.orderOf_mk] at this
  have c : (p ^ k).Coprime (Nat.card K) := ((Fact.out : p.Prime).coprime_iff_not_dvd.2 hK).pow_left k
  exact orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes c d1 d2)

/-- Step 2. (b) implies (c). -/
theorem b_c [Finite G] [Fact p.Prime] (hb : ∀ H : Subgroup G, IsPGroup p H → H ≠ ⊥ →
    HasComplement p (Subgroup.normalizer (H : Set G))) (H : Subgroup G) (hH : IsPGroup p H) :
    Local p H := by
  rw [local_iff]
  by_cases h : H = ⊥
  · subst h
    exact fun g _ => ⟨0, Subgroup.mem_centralizer_iff.2 (by simp)⟩
  obtain ⟨K, hK, hp, hq⟩ := hb H hH h
  let N := Subgroup.normalizer (H : Set G)
  have hn : (H.subgroupOf N).Normal := Subgroup.normal_in_normalizer
  have triv : H.subgroupOf N ⊓ K = ⊥ := pgroup_inf_coprime hH.comap_subtype hp
  -- the commutators `[h, k]` lie in `H ∩ K = 1`
  intro g hg
  obtain ⟨k, hk⟩ := hq ⟨g, hg⟩
  refine ⟨k, Subgroup.mem_centralizer_iff.2 fun x hx => ?_⟩
  have := Subgroup.commute_of_normal_of_disjoint (H.subgroupOf N) K hn hK (disjoint_iff.2 triv)
    ⟨x, Subgroup.le_normalizer hx⟩ (⟨g, hg⟩ ^ p ^ k) hx hk
  exact congrArg Subtype.val this.eq

/-- The quotient of `N_G(Q)` by `C_G(Q)` is the image of a Sylow subgroup: `N_G(Q) = N_P(Q) C_G(Q)`. -/
theorem factor [Finite G] [Fact p.Prime] {P Q : Subgroup G} (hc : Local p Q) (full : Full p P Q) {g : G}
    (hg : g ∈ Subgroup.normalizer (Q : Set G)) :
    ∃ u ∈ P, ∃ c ∈ Subgroup.centralizer (Q : Set G), g = u * c := by
  obtain ⟨S, hS⟩ := full
  let N := Subgroup.normalizer (Q : Set G)
  let C := (Subgroup.centralizer (Q : Set G)).subgroupOf N
  let T : Sylow p (N ⧸ C) := S.mapSurjective (QuotientGroup.mk'_surjective C)
  have hT : (T : Subgroup (N ⧸ C)) = ⊤ := by
    have : IsPGroup p (⊤ : Subgroup (N ⧸ C)) := IsPGroup.to_subgroup hc ⊤
    exact (T.maximal_isPGroup.eq_of_le this le_top)
  have : ((⟨g, hg⟩ : N) : N ⧸ C) ∈ (T : Subgroup (N ⧸ C)) := by rw [hT]; trivial
  rw [Sylow.coe_mapSurjective] at this
  obtain ⟨u, hu, e⟩ := this
  have hu : (u : G) ∈ P := by have : u ∈ (S : Subgroup N) := hu; rw [hS] at this; exact this
  exact ⟨u, hu, (u : G)⁻¹ * g, Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 e), by group⟩

/-- Step 3. If (c) holds, elements of `P` that are conjugate in `G` are conjugate in `P`. -/
theorem fusion [Finite G] [Fact p.Prime] (hc : ∀ H : Subgroup G, IsPGroup p H → Local p H)
    (P : Sylow p G) {x g : G} (hx : x ∈ P) (hy : g * x * g⁻¹ ∈ P) :
    ∃ u ∈ P, u * x * u⁻¹ = g * x * g⁻¹ := by
  obtain ⟨n, Q, y, -, hQ, rfl, ⟨h0, hs⟩, hS⟩ := (Alperin.alperin G p P).1 (Subgroup.zpowers x) g
    (Subgroup.zpowers_le.2 hx) (conj_le.2 (by
      rintro _ ⟨k, rfl⟩
      have := (P : Subgroup G).zpow_mem hy k
      rwa [conj_zpow] at this))
  -- `x_i = (y_{i-1} ⋯ y_0) x (y_{i-1} ⋯ y_0)⁻¹` is conjugate to `x` in `P`, step by step
  have step : ∀ i ≤ n, ∃ u ∈ P, u * x * u⁻¹ =
      Alperin.partialProduct y i * x * (Alperin.partialProduct y i)⁻¹ := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨1, one_mem _, rfl⟩
    | succ i ih =>
      intro hi
      obtain ⟨u, hu, e⟩ := ih (by omega)
      have mem : Alperin.partialProduct y i * x * (Alperin.partialProduct y i)⁻¹ ∈ Q i := by
        rcases i with _ | i
        · simpa [Alperin.partialProduct] using h0 (Subgroup.mem_zpowers x)
        · exact conj_le.1 (hs i (by omega)) x (Subgroup.mem_zpowers x)
      obtain ⟨v, hv, c, hc', e'⟩ := factor (hc (Q i) (P.isPGroup.to_le (hQ i (by omega)).1))
        (hS i (by omega)) (hQ i (by omega)).2
      refine ⟨v * u, mul_mem hv hu, ?_⟩
      have comm := Subgroup.mem_centralizer_iff.1 hc' _ mem
      set z := Alperin.partialProduct y i * x * (Alperin.partialProduct y i)⁻¹ with hz
      calc v * u * x * (v * u)⁻¹ = v * (u * x * u⁻¹) * v⁻¹ := by group
        _ = v * (z * c) * c⁻¹ * v⁻¹ := by rw [e]; group
        _ = y i * z * (y i)⁻¹ := by rw [comm, e']; group
        _ = _ := by rw [Alperin.partialProduct, hz]; group
  exact step n le_rfl

/-- Step 4. The focal subgroup is `P'`. -/
theorem focal_eq [Finite G] [Fact p.Prime] (hc : ∀ H : Subgroup G, IsPGroup p H → Local p H)
    (P : Sylow p G) : (P : Subgroup G).focalSubgroupOf ≤ commutator P := by
  rw [Subgroup.focalSubgroupOf_eq_closure, Subgroup.closure_le]
  rintro ⟨_, hP⟩ ⟨x, hx, g, rfl⟩
  -- `[x, g] = x · g x⁻¹ g⁻¹`, and `g x⁻¹ g⁻¹` is conjugate to `x⁻¹` in `P`
  have h2 : g * x⁻¹ * g⁻¹ ∈ P := by
    have := mul_mem (inv_mem hx) hP
    have e : x⁻¹ * ⁅x, g⁆ = g * x⁻¹ * g⁻¹ := by rw [commutatorElement_def]; group
    rwa [e] at this
  obtain ⟨u, hu, e⟩ := fusion hc P (inv_mem hx) h2
  have : (⟨⁅x, g⁆, hP⟩ : P) = ⁅(⟨x, hx⟩ : P), ⟨u, hu⟩⁆ := Subtype.ext (by
    change x * g * x⁻¹ * g⁻¹ = x * u * x⁻¹ * u⁻¹
    calc _ = x * (g * x⁻¹ * g⁻¹) := by group
      _ = _ := by rw [← e]; group)
  change (⟨⁅x, g⁆, hP⟩ : P) ∈ commutator P
  rw [this]
  exact Subgroup.commutator_mem_commutator trivial trivial

end

/-- Step 4. (c) implies (a), by induction on the order. -/
theorem c_a (p : ℕ) [Fact p.Prime] : ∀ (n : ℕ) (G : Type u) [Group G] [Finite G], Nat.card G = n →
    (∀ H : Subgroup G, IsPGroup p H → Local p H) → HasComplement p G := by
  intro n
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro G _ _ hn hc
  by_cases hp : p ∣ Nat.card G
  swap
  · exact ⟨⊤, inferInstance, by rwa [Subgroup.card_top], fun g => ⟨0, trivial⟩⟩
  let P : Sylow p G := default
  have nt : Nontrivial P := by
    rw [← Finite.one_lt_card_iff_nontrivial]
    have := P.dvd_card_of_dvd_card hp
    exact lt_of_lt_of_le (Fact.out : p.Prime).one_lt (Nat.le_of_dvd Nat.card_pos this)
  -- the transfer is a homomorphism onto `P/P'`, which is not trivial
  let V := (P : Subgroup G).transferFocal
  let L := V.ker
  have hL : L ≠ ⊤ := by
    intro h
    have hs := Subgroup.transferFocal_surjective P
    have triv : (P : Subgroup G).focalSubgroupOf = ⊤ := by
      rw [eq_top_iff]
      intro x _
      obtain ⟨g, hg⟩ := hs x
      have : V g = 1 := by have : g ∈ L := by rw [h]; trivial
                           exact this
      exact (QuotientGroup.eq_one_iff x).1 (hg ▸ this)
    have hcomm : commutator P = ⊤ := top_unique (triv ▸ focal_eq hc P)
    have : Group.IsNilpotent P := P.isPGroup.isNilpotent
    exact absurd hcomm (ne_of_lt (Group.IsSolvable.commutator_lt_top_of_nontrivial P))
  have hV : ∀ g : G, ∃ k : ℕ, g ^ p ^ k ∈ L := fun g => by
    obtain ⟨k, hk⟩ := (P.isPGroup.to_quotient (P : Subgroup G).focalSubgroupOf) (V g)
    exact ⟨k, by rw [MonoidHom.mem_ker, map_pow]; exact hk⟩
  -- (c) holds for `L`
  have hcL : ∀ H : Subgroup L, IsPGroup p H → Local p H := by
    intro H hH
    rw [local_iff]
    intro g hg
    have := (local_iff _).1 (hc _ (hH.map L.subtype)) g (Subgroup.mem_normalizer_iff.2 fun y => by
      have hg := Subgroup.mem_normalizer_iff.1 hg
      constructor
      · rintro ⟨h, hh, rfl⟩; exact ⟨_, (hg h).1 hh, rfl⟩
      · rintro ⟨h, hh, e⟩
        refine ⟨g⁻¹ * h * g, (hg _).2 (by simpa [mul_assoc] using hh), ?_⟩
        have e : (h : G) = g * y * (g : G)⁻¹ := e
        change (g : G)⁻¹ * h * g = y
        rw [e]; group)
    obtain ⟨k, hk⟩ := this
    refine ⟨k, Subgroup.mem_centralizer_iff.2 fun h hh => Subtype.ext ?_⟩
    exact Subgroup.mem_centralizer_iff.1 hk h ⟨h, hh, rfl⟩
  obtain ⟨K, hK, hKp, hKq⟩ := ih (Nat.card L) (by
    rw [← hn]
    exact lt_of_le_of_ne (Subgroup.card_le_card_group L) fun e => hL (Subgroup.eq_top_of_card_eq L e))
    L rfl hcL
  -- `K` consists of the elements of `L` of order prime to `p`, so it is normal in `G`
  refine ⟨K.map L.subtype, ⟨?_⟩, ?_, fun g => ?_⟩
  · rintro _ ⟨k, hk, rfl⟩ g
    have hL' : g * k * g⁻¹ ∈ L := (inferInstance : L.Normal).conj_mem _ k.2 g
    refine ⟨⟨_, hL'⟩, mem_of_coprime hKq fun hd => hKp (hd.trans ?_), rfl⟩
    have e : orderOf (⟨_, hL'⟩ : L) = orderOf k := by
      rw [Subgroup.orderOf_mk, ← Subgroup.orderOf_coe k]
      exact orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective (k : G)
    rw [e]
    have := orderOf_dvd_natCard (⟨k, hk⟩ : K)
    rwa [Subgroup.orderOf_mk] at this
  · rw [Subgroup.card_map_of_injective L.subtype_injective]; exact hKp
  · obtain ⟨k, hk⟩ := hV g
    obtain ⟨m, hm⟩ := hKq ⟨_, hk⟩
    exact ⟨k + m, ⟨_, hm, by rw [pow_add, pow_mul]; rfl⟩⟩

/-- **`grp.fusion.frobenius-criterion.proof`.** -/
theorem frobeniusCriterion (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] :
    List.TFAE [
      -- (a)
      ∃ K : Subgroup G, ∃ _ : K.Normal, ¬ p ∣ Nat.card K ∧ IsPGroup p (G ⧸ K),
      -- (b)
      ∀ H : Subgroup G, IsPGroup p H → H ≠ ⊥ → ∃ K : Subgroup (Subgroup.normalizer (H : Set G)),
        ∃ _ : K.Normal, ¬ p ∣ Nat.card K ∧ IsPGroup p (Subgroup.normalizer (H : Set G) ⧸ K),
      -- (c)
      ∀ H : Subgroup G, IsPGroup p H → IsPGroup p (Subgroup.normalizer (H : Set G) ⧸
        (Subgroup.centralizer (H : Set G)).subgroupOf (Subgroup.normalizer (H : Set G)))] := by
  simp only [hasComplement_iff]
  tfae_have 1 → 2 := fun h H _ _ => complement_sub h _
  tfae_have 2 → 3 := b_c
  tfae_have 3 → 1 := c_a p _ G rfl
  tfae_finish

end Arche.Lessons.Fusion.FrobeniusCriterion
