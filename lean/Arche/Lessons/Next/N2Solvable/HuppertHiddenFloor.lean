import Arche.Lessons.Fusion.HuppertConverse
import Arche.Lessons.Solvable.ClimbAChiefSeries
import Arche.Lessons.PGroups.PCentre

/-!
# Huppert's theorem by an action over a hidden floor

`grp.solvable.huppert-converse.proof-coprime-action-over-a-hidden-floor`. Exercises 14 and 15 of
the lesson, which the proof cites, are taken from `Arche.Lessons.Fusion.HuppertConverse`: they are
`sylow_normal` and the lemmas on `Least`. The final theorem of that file is not used.
-/

namespace Arche.Lessons.Next.N2Solvable.HuppertHiddenFloor

open Subgroup
open Arche.Lessons.Fusion.Supersolvable Arche.Lessons.Fusion.HuppertConverse
open Arche.Lessons.Solvable.ClimbAChiefSeries (IsHall climbAChiefSeries)
open scoped commutatorElement

variable {G : Type*} [Group G]

section Cited

/-- Quotients of supersolvable groups are supersolvable. -/
theorem supersolvable_of_surjective {H : Type*} [Group H] (h : IsSupersolvable G) (f : G →* H)
    (hf : Function.Surjective f) : IsSupersolvable H := by
  obtain ⟨n, N, h0, hn, hN⟩ := h
  refine ⟨n, fun i => (N i).map f, by simp [h0], ?_, fun i hi => ?_⟩
  · change (N n).map f = ⊤
    rw [hn, map_top_of_surjective f hf]
  · obtain ⟨a2, a3, a1, a5⟩ := hN i hi
    have h1 : ((N i).map f).Normal := a1.map f hf
    refine ⟨a2.map f hf, map_mono a3, h1, isCyclic_factor.2 ?_⟩
    obtain ⟨g, hg, hg'⟩ := isCyclic_factor.1 a5
    refine ⟨f g, mem_map_of_mem f hg, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨m, hm⟩ := hg' b hb
    exact ⟨m, by simpa using mem_map_of_mem f hm⟩

/-- `grp.solvable.supersolvable-maximal-subgroups-prime-index`: a maximal subgroup of a finite
supersolvable group has prime index. Modulo its core it is a complement of a normal subgroup of
prime order. -/
theorem prime_index [Finite G] (h : IsSupersolvable G) (M : Subgroup G) (hM : IsCoatom M) :
    M.index.Prime := by
  let π := QuotientGroup.mk' M.normalCore
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  have hcm : (M.map π).comap π = M := by
    rw [comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.2 M.normalCore_le]
  have hT : (⊤ : Subgroup (G ⧸ M.normalCore)) ≠ ⊥ := fun e => hM.1 (by
    rw [← hcm, eq_top_iff]
    intro x _
    have h1 : π x ∈ (⊤ : Subgroup (G ⧸ M.normalCore)) := mem_top _
    rw [e] at h1
    rw [mem_comap, mem_bot.1 h1]
    exact one_mem _)
  obtain ⟨A, hA, -, hAp⟩ := exists_prime_normal (supersolvable_of_surjective h π hπ) hT
  have hAM : ¬ A ≤ M.map π := fun hle => by
    have h1 : A.comap π ≤ M := (comap_mono hle).trans hcm.le
    have hn : (A.comap π).Normal := hA.comap π
    have h2 : A.comap π ≤ M.normalCore := normal_le_normalCore.2 h1
    refine hAp.one_lt.ne' (card_eq_one.2 ((eq_bot_iff_forall A).2 fun a ha => ?_))
    obtain ⟨x, rfl⟩ := hπ a
    exact (QuotientGroup.eq_one_iff x).2 (h2 ha)
  have hbot : A ⊓ M.map π = ⊥ := by
    rcases (Nat.dvd_prime hAp).1 (card_dvd_of_le (inf_le_left : A ⊓ M.map π ≤ A)) with h1 | h1
    · exact card_eq_one.1 h1
    · exact absurd (inf_eq_left.1 (eq_of_le_of_card_ge inf_le_left h1.ge)) hAM
  have htop : A ⊔ M.map π = ⊤ := by
    have h1 : M ≤ (A ⊔ M.map π).comap π := by
      conv_lhs => rw [← hcm]
      exact comap_mono le_sup_right
    have h2 : (A ⊔ M.map π).comap π = ⊤ := (hM.le_iff.1 h1).resolve_right fun e => hAM (by
      have e' := congrArg (Subgroup.map π) e
      rw [map_comap_eq_self_of_surjective hπ] at e'
      exact le_sup_left.trans e'.le)
    rw [← map_comap_eq_self_of_surjective hπ (A ⊔ M.map π), h2, map_top_of_surjective π hπ]
  have hcomp : IsComplement' A (M.map π) := isComplement'_of_disjoint_and_mul_eq_univ
    (disjoint_iff.2 hbot) (by rw [← normal_mul, htop]; rfl)
  rw [← hcm, index_comap_of_surjective _ hπ, hcomp.index_eq_card]
  exact hAp

/-- `grp.solvable.hall-frattini-argument`: if `H` is a Hall subgroup of the solvable normal
subgroup `K`, then `G = K N_G(H)`. -/
theorem hall_frattini [Finite G] (K : Subgroup G) [K.Normal] [Group.IsSolvable K] {π : Set ℕ}
    (H : Subgroup K) (hH : IsHall π H) :
    K ⊔ normalizer ((H.map K.subtype : Subgroup G) : Set G) = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  let φ : MulAut K := MulAut.conjNormal g
  have hH' : IsHall π (H.map φ.toMonoidHom) :=
    hH.of_card_eq (Nat.card_congr (H.equivMapOfInjective _ φ.injective).toEquiv).symm
  obtain ⟨k, hk⟩ := (climbAChiefSeries (G := K) π).2 H _ hH hH'
  -- `k` and `g` carry `H` to the same subgroup
  have hkg : (k : G)⁻¹ * g ∈ normalizer ((H.map K.subtype : Subgroup G) : Set G) := by
    have e : (H.map K.subtype).map (MulAut.conj (k : G)).toMonoidHom =
        (H.map K.subtype).map (MulAut.conj g).toMonoidHom := by
      have h1 := congrArg (Subgroup.map K.subtype) hk
      rw [map_map, map_map] at h1
      rw [map_map, map_map]
      exact h1
    rw [mem_normalizer_iff_map_conj_eq, map_mul]
    have h2 : (H.map K.subtype).map (MulAut.conj (k : G)⁻¹ * MulAut.conj g).toMonoidHom =
        ((H.map K.subtype).map (MulAut.conj g).toMonoidHom).map
          (MulAut.conj (k : G)⁻¹).toMonoidHom := by
      ext y
      simp only [mem_map]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨z, hz, rfl⟩
    refine Eq.trans h2 ?_
    rw [← e, map_map]
    ext x
    simp [mul_assoc]
  have := mul_mem_sup k.2 hkg
  rwa [mul_inv_cancel_left] at this

/-- `grp.solvable.supersolvable-chief-factors`: if `G/N` is supersolvable and `P/N` is a `p`-group,
there are normal subgroups `N = P₀ ≤ P₁ ≤ ... ≤ P_k = P` of `G` with factors of order `p`. -/
theorem exists_chain [Finite G] {p : ℕ} [hp : Fact p.Prime] {P : Subgroup G} [hPn : P.Normal]
    (hP : IsPGroup p P) (N : Subgroup G) : ∀ [N.Normal], N ≤ P → IsSupersolvable (G ⧸ N) →
    ∃ (k : ℕ) (c : ℕ → Subgroup G) (_ : ∀ i, (c i).Normal), c 0 = N ∧ c k = P ∧
      ∀ i < k, c i ≤ c (i + 1) ∧ (c i).relIndex (c (i + 1)) = p := by
  induction N using WellFoundedGT.induction with
  | _ N ih =>
  intro hN hNP hs
  by_cases hne : P ≤ N
  · exact ⟨0, fun _ => N, fun _ => hN, rfl, le_antisymm hNP hne, fun i hi => absurd hi (by omega)⟩
  let π := QuotientGroup.mk' N
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective N
  have hPn' : (P.map π).Normal := hPn.map π hπ
  have hP0 : P.map π ≠ ⊥ := fun h => hne (by
    have := (Subgroup.map_eq_bot_iff _).1 h
    rwa [QuotientGroup.ker_mk'] at this)
  obtain ⟨B', hB', hB'P, hB'p⟩ := exists_prime_normal hs hP0
  let B := B'.comap π
  have hB : B.Normal := hB'.comap π
  have hNB : N ≤ B := fun a ha => by
    change π a ∈ B'
    rw [show π a = 1 from (QuotientGroup.eq_one_iff a).2 ha]; exact one_mem _
  have hBP : B ≤ P := by
    have := comap_mono (f := π) hB'P
    rwa [comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.2 hNP] at this
  have hidx : N.relIndex B = Nat.card B' := by
    rw [← map_comap_eq_self_of_surjective hπ B', ← relIndex_ker, QuotientGroup.ker_mk']
  have hidxp : N.relIndex B = p := by
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hP
    have h1 : N.relIndex B ∣ p ^ n := by
      rw [← hn]
      exact (relIndex_dvd_card N B).trans (card_dvd_of_le hBP)
    rw [hidx] at h1 ⊢
    exact (Nat.prime_dvd_prime_iff_eq hB'p hp.out).1 (hB'p.dvd_of_dvd_pow h1)
  have hlt : N < B := lt_of_le_of_ne hNB fun e => by
    rw [← e, relIndex_self] at hidxp
    exact hp.out.one_lt.ne hidxp
  let f : G ⧸ N →* G ⧸ B := QuotientGroup.map N B (MonoidHom.id G) hNB
  have hf : Function.Surjective f := by
    rintro ⟨x⟩
    exact ⟨QuotientGroup.mk x, rfl⟩
  obtain ⟨k, c, hc, h0, hk, hstep⟩ := ih B hlt hBP (supersolvable_of_surjective hs f hf)
  refine ⟨k + 1, fun i => Nat.casesOn i N c, fun i => ?_, rfl, hk, fun i hi => ?_⟩
  · cases i with
    | zero => exact hN
    | succ i => exact hc i
  · cases i with
    | zero =>
      change N ≤ c 0 ∧ N.relIndex (c 0) = p
      rw [h0]
      exact ⟨hNB, hidxp⟩
    | succ i => exact hstep i (by omega)

/-- `grp.nilpotent.stability-group-coprime`, for conjugation by an element `x` whose order is prime
to `p` and a normal chain with factors of order `p`: if `x` acts trivially on each factor, it acts
trivially on the whole. -/
theorem stability {p : ℕ} {x : G} (hx : (orderOf x).Coprime p) (k : ℕ) :
    ∀ (c : ℕ → Subgroup G) (_ : ∀ i, (c i).Normal), (∀ i < k, c i ≤ c (i + 1) ∧
      (c i).relIndex (c (i + 1)) = p ∧ x ∈ act (c i) (c (i + 1))) → x ∈ act (c 0) (c k) := by
  induction k with
  | zero =>
    intro c hc _
    exact mem_act.2 fun b hb => mul_mem ((hc 0).conj_mem b hb x) (inv_mem hb)
  | succ k ih =>
    intro c hc h
    have h1 : x ∈ act (c 1) (c (k + 1)) :=
      ih (fun i => c (i + 1)) (fun i => hc (i + 1)) fun i hi => h (i + 1) (by omega)
    obtain ⟨-, h2, h3⟩ := h 0 (by omega)
    -- `x ^ p` acts trivially, and `x` is a power of `x ^ p`
    have h4 : x ^ p ∈ act (c 0) (c (k + 1)) := by
      refine pow_mem_act (B := c 1) (fun b hb => ?_) h1 h3
      have h5 : (QuotientGroup.mk (⟨b, hb⟩ : c 1) : c 1 ⧸ (c 0).subgroupOf (c 1)) ^
          Nat.card (c 1 ⧸ (c 0).subgroupOf (c 1)) = 1 := pow_card_eq_one'
      rw [show Nat.card (c 1 ⧸ (c 0).subgroupOf (c 1)) = p from h2, ← QuotientGroup.mk_pow] at h5
      exact mem_subgroupOf.1 ((QuotientGroup.eq_one_iff _).1 h5)
    obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hx.symm
    rw [← hm]
    exact pow_mem h4 m

end Cited

section Linear

/-- Commuting linear maps `α` with `α^(p-1) = 1` over the field with `p` elements have a common
eigenvector: take an eigenspace of the first one, in it an eigenspace of the second one, and so
on. The space `W` that is reached is carried into itself by all the maps. -/
theorem common_eigenspace {p : ℕ} [Fact p.Prime] {V ι : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [Finite V] [Nontrivial V] (α : ι → Module.End (ZMod p) V)
    (hα : ∀ i v, (α i)^[p - 1] v = v) (hcomm : ∀ i j v, α i (α j v) = α j (α i v))
    (s : Finset ι) :
    ∃ W : Submodule (ZMod p) V, W ≠ ⊥ ∧ (∀ i, ∀ w ∈ W, α i w ∈ W) ∧
      ∀ i ∈ s, ∃ c : ZMod p, ∀ w ∈ W, α i w = c • w := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊤, top_ne_bot, fun _ _ _ => trivial, fun i hi => absurd hi (by simp)⟩
  | insert j s _ ih =>
    obtain ⟨W, hW, hinv, hs⟩ := ih
    have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hW
    -- an eigenvector of `α j` in `W`
    obtain ⟨c, v, hv, hc⟩ := exists_eigenvector ((α j).restrict (hinv j)) (by
      rw [Module.End.pow_restrict]
      refine LinearMap.ext fun w => Subtype.ext ?_
      change (α j ^ (p - 1)) (w : V) = w
      rw [pow_apply_eq_iterate, hα])
    have hc' : α j v = c • (v : V) := congrArg Subtype.val hc
    -- its eigenspace in `W` is carried into itself by all the other maps
    refine ⟨W ⊓ (α j).eigenspace c, ?_, fun i w hw => ⟨hinv i w hw.1, ?_⟩, fun i hi => ?_⟩
    · refine (Submodule.ne_bot_iff _).2 ⟨v, ⟨v.2, Module.End.mem_eigenspace_iff.2 hc'⟩, ?_⟩
      exact fun h => hv (Subtype.ext h)
    · have h1 := Module.End.mem_eigenspace_iff.1 hw.2
      refine Module.End.mem_eigenspace_iff.2 ?_
      rw [hcomm j i, h1, map_smul]
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · exact ⟨c, fun w hw => Module.End.mem_eigenspace_iff.1 hw.2⟩
      · obtain ⟨d, hd⟩ := hs i hi
        exact ⟨d, fun w hw => hd w hw.1⟩

/-- The same for a finite commutative group `Q` with `a^(p-1) = 1` that acts on an elementary
abelian `p`-group `N ≠ 1`, written multiplicatively: some `v ≠ 1` is sent to a power of itself by
every element of `Q`. -/
theorem exists_line {p : ℕ} [Fact p.Prime] {N Q : Type*} [CommGroup N] [Finite N] [Nontrivial N]
    [Group Q] [Finite Q] (hN : ∀ x : N, x ^ p = 1) (θ : Q →* MulAut N)
    (hQ : ∀ a b : Q, a * b = b * a) (hQ' : ∀ a : Q, a ^ (p - 1) = 1) :
    ∃ v : N, v ≠ 1 ∧ ∀ a : Q, ∃ c : ℕ, θ a v = v ^ c := by
  classical
  have := Fintype.ofFinite Q
  have hN' : ∀ x : Additive N, p • x = 0 := fun x =>
    congrArg Additive.ofMul (hN (Additive.toMul x))
  let _ : Module (ZMod p) (Additive N) := AddCommGroup.zmodModule hN'
  let α (a : Q) : Module.End (ZMod p) (Additive N) :=
    (MonoidHom.toAdditive (θ a).toMonoidHom).toZModLinearMap p
  have hiter (a : Q) (n : ℕ) (x : N) : (θ a)^[n] x = θ (a ^ n) x := by
    induction n with
    | zero => rw [pow_zero, map_one]; rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ', map_mul]; rfl
  obtain ⟨W, hW, -, hs⟩ := common_eigenspace α (fun a x => by
      refine (hiter a (p - 1) (Additive.toMul x)).trans ?_
      rw [hQ', map_one]; rfl)
    (fun a b x => by
      have h1 : θ (a * b) (Additive.toMul x) = θ (b * a) (Additive.toMul x) := by rw [hQ]
      rw [map_mul, map_mul] at h1
      exact h1) Finset.univ
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).1 hW
  refine ⟨Additive.toMul v, hv0, fun a => ?_⟩
  obtain ⟨c, hc⟩ := hs a (Finset.mem_univ a)
  refine ⟨c.val, ?_⟩
  have h1 := hc v hv
  rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul] at h1
  exact h1

end Linear

section Steps

variable [Finite G] {p : ℕ} [hp : Fact p.Prime] {N P Q : Subgroup G} [hN : N.Normal]
  [hPn : P.Normal]

/-- Step 2. The elements `X` of `Q` that act trivially on `P/N`. -/
def X (N P Q : Subgroup G) [N.Normal] : Subgroup G := act N P ⊓ Q

omit [Finite G] hPn in
theorem mem_X {x : G} : x ∈ X N P Q ↔ x ∈ Q ∧ ∀ g ∈ P, x * g * x⁻¹ * g⁻¹ ∈ N := by
  rw [X, mem_inf, mem_act, and_comm]

omit [Finite G] in
/-- Step 2. `X` is normalised by `Q`, and the subgroup `XN` is normal in `G = PQ`. -/
theorem step2 (htop : P ⊔ Q = ⊤) :
    Q ≤ normalizer ((X N P Q : Subgroup G) : Set G) ∧ (X N P Q ⊔ N).Normal := by
  have hconj (q : G) (hq : q ∈ Q) (x : G) (hx : x ∈ X N P Q) : q * x * q⁻¹ ∈ X N P Q :=
    ⟨(inferInstance : (act N P).Normal).conj_mem x hx.1 q, mul_mem (mul_mem hq hx.2) (Q.inv_mem hq)⟩
  -- a set of conjugators closed under inverses normalises
  have hnorm (S K : Subgroup G) (h : ∀ g ∈ S, ∀ x ∈ K, g * x * g⁻¹ ∈ K) :
      S ≤ normalizer (K : Set G) := fun g hg => mem_normalizer_iff.2 fun x =>
    ⟨h g hg x, fun hx => by simpa [mul_assoc] using h g⁻¹ (inv_mem hg) _ hx⟩
  refine ⟨hnorm _ _ hconj, normalizer_eq_top_iff.1 (top_le_iff.1 ?_)⟩
  rw [← htop]
  refine sup_le (hnorm _ _ fun g hg y hy => ?_) (hnorm _ _ fun g hg y hy => ?_)
  · obtain ⟨x, hx, n, hn, rfl⟩ := mem_sup_of_normal_right.1 hy
    -- `g x g⁻¹ = (g x g⁻¹ x⁻¹) x` lies in `N x`
    have h1 : g * x * g⁻¹ * x⁻¹ ∈ N := by
      have := inv_mem ((mem_X.1 hx).2 g hg)
      simpa [mul_assoc] using this
    have h3 : g * (x * n) * g⁻¹ = (g * x * g⁻¹ * x⁻¹) * x * (g * n * g⁻¹) := by group
    rw [h3]
    exact mul_mem (mul_mem (Subgroup.mem_sup_right h1) (Subgroup.mem_sup_left hx))
      (Subgroup.mem_sup_right (hN.conj_mem n hn g))
  · obtain ⟨x, hx, n, hn, rfl⟩ := mem_sup_of_normal_right.1 hy
    have h3 : g * (x * n) * g⁻¹ = (g * x * g⁻¹) * (g * n * g⁻¹) := by group
    rw [h3]
    exact mul_mem_sup (hconj g hg x hx) (hN.conj_mem n hn g)

/-- Step 3. `X = 1`: by the Frattini argument for Hall subgroups `X` is normal in `G`. -/
theorem step3 [Group.IsSolvable G] (hNp : IsPGroup p N) (hN0 : N ≠ ⊥)
    (hmin : ∀ K : Subgroup G, K.Normal → K ≠ ⊥ → N ≤ K)
    (hNM : ∀ M : Subgroup G, IsCoatom M → N ≤ M)
    (htop : P ⊔ Q = ⊤) (hQ : ¬ p ∣ Nat.card Q) : X N P Q = ⊥ := by
  obtain ⟨-, hXN⟩ := step2 (N := N) htop
  have hXp : ¬ p ∣ Nat.card (X N P Q) := fun h => hQ (h.trans (card_dvd_of_le inf_le_right))
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hNp
  -- `X` is a Hall subgroup of `XN` for the primes other than `p`
  have hHall : IsHall {q | q ≠ p} ((X N P Q).subgroupOf (X N P Q ⊔ N)) := by
    constructor
    · rintro q - hd rfl
      rw [Nat.card_congr (subgroupOfEquivOfLe le_sup_left).toEquiv] at hd
      exact hXp hd
    · intro q hq hd hne
      -- the index of `X` in `XN` divides the order of `N`
      have h1 : (X N P Q).relIndex (X N P Q ⊔ N) ∣ Nat.card N := by
        have h2 := relIndex_mul_relIndex ⊥ _ _ bot_le (le_sup_left : X N P Q ≤ X N P Q ⊔ N)
        have h3 := relIndex_mul_relIndex ⊥ _ _ bot_le (le_sup_right : N ≤ X N P Q ⊔ N)
        rw [relIndex_bot_left, relIndex_bot_left] at h2 h3
        rw [relIndex_sup_right] at h3
        have h4 : N.relIndex (X N P Q) ∣ Nat.card (X N P Q) := relIndex_dvd_card _ _
        obtain ⟨m, hm⟩ := h4
        refine ⟨m, Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := X N P Q)) ?_⟩
        rw [← mul_assoc, h2, ← h3, mul_assoc, ← hm, mul_comm]
      have h5 := (hd.trans h1)
      rw [hn] at h5
      exact hne ((Nat.prime_dvd_prime_iff_eq hq hp.out).1 (hq.dvd_of_dvd_pow h5))
  have hF := hall_frattini _ _ hHall
  rw [map_subgroupOf_eq_of_le le_sup_left] at hF
  -- so `G = N N_G(X)`, and `X` is normal
  have hXn : (X N P Q).Normal := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := (IsCoatomic.eq_top_or_exists_le_coatom _).resolve_left
      fun e => hne (normalizer_eq_top_iff.1 e)
    refine hM.1 (top_le_iff.1 ?_)
    rw [← hF]
    exact sup_le (sup_le (le_normalizer.trans hle) (hNM M hM)) hle
  by_contra hX0
  -- `N` would lie in `X`, whose order is prime to `p`
  refine hXp (Dvd.dvd.trans ?_ (card_dvd_of_le (hmin _ hXn hX0)))
  rw [hn]
  refine dvd_pow_self p fun h0 => hN0 (card_eq_one.1 ?_)
  rw [hn, h0, pow_zero]

omit [Finite G] hPn in
theorem eq_one_of_X (hX : X N P Q = ⊥) {x : G} (h1 : x ∈ act N P) (h2 : x ∈ Q) : x = 1 := by
  have : x ∈ X N P Q := ⟨h1, h2⟩
  rw [hX] at this
  exact mem_bot.1 this

/-- Step 4. `Q` is commutative and `a^(p-1) = 1` for all `a ∈ Q`. -/
theorem step4 (hP : IsPGroup p P) (hNP : N ≤ P) (hs : IsSupersolvable (G ⧸ N))
    (hQ : ¬ p ∣ Nat.card Q) (hX : X N P Q = ⊥) :
    (∀ a ∈ Q, ∀ b ∈ Q, a * b = b * a) ∧ ∀ a ∈ Q, a ^ (p - 1) = 1 := by
  obtain ⟨k, c, hc, h0, hk, hstep⟩ := exists_chain hP N hNP hs
  -- an element of `Q` that acts trivially on each factor lies in `X`
  have key (x : G) (hx : x ∈ Q) (h : ∀ i < k, x ∈ act (c i) (c (i + 1))) : x = 1 := by
    have hcop : (orderOf x).Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp.out).2
      fun hd => hQ (hd.trans (Q.orderOf_dvd_natCard hx))).symm
    have h1 := stability hcop k c hc fun i hi => ⟨(hstep i hi).1, (hstep i hi).2, h i hi⟩
    refine eq_one_of_X hX (mem_act.2 fun b hb => ?_) hx
    rw [← h0]
    exact mem_act.1 h1 b (by rwa [hk])
  constructor
  · intro a ha b hb
    refine commutatorElement_eq_one_iff_mul_comm.1 (key ⁅a, b⁆ ?_ fun i hi =>
      (act_of_prime hp.out (c i) (c (i + 1)) (hstep i hi).2).1 a b)
    rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)
  · exact fun a ha => key _ (pow_mem ha _) fun i hi =>
      (act_of_prime hp.out (c i) (c (i + 1)) (hstep i hi).2).2 a

/-- Step 5. `N` has prime order: a common eigenvector of `Q` spans a normal subgroup of `G`. -/
theorem step5 (hP : IsPGroup p P) (hNP : N ≤ P) (hN0 : N ≠ ⊥)
    (hmin : ∀ K : Subgroup G, K.Normal → K ≠ ⊥ → N ≤ K)
    (hab : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x) (hNp : ∀ x ∈ N, x ^ p = 1) (htop : P ⊔ Q = ⊤)
    (hQ : ∀ a ∈ Q, ∀ b ∈ Q, a * b = b * a) (hQ' : ∀ a ∈ Q, a ^ (p - 1) = 1) :
    Nat.card N = p := by
  -- `N` meets the centre of `P`, so it is central in `P`
  have hNZ : N ≤ centralizer (P : Set G) := by
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hP
    have h1 : N.subgroupOf P ≠ ⊥ := fun h => hN0 (by
      have := subgroupOf_eq_bot.1 h
      rwa [disjoint_iff, inf_eq_left.2 hNP] at this)
    have h2 := (PGroups.PCentre.normalFixed hn (N.subgroupOf P) h1).2.2
    have h4 : N ⊓ centralizer (P : Set G) ≠ ⊥ := fun h => h2 (by
      refine (eq_bot_iff_forall _).2 fun x hx => Subtype.ext ?_
      have h5 : (x : G) ∈ N ⊓ centralizer (P : Set G) :=
        ⟨mem_subgroupOf.1 hx.1, mem_centralizer_iff.2 fun y hy =>
          congrArg Subtype.val (mem_center_iff.1 hx.2 ⟨y, hy⟩)⟩
      rw [h] at h5
      exact mem_bot.1 h5)
    exact (hmin _ inferInstance h4).trans inf_le_right
  let _ : CommGroup N := { mul_comm := fun x y => Subtype.ext (hab x x.2 y y.2) }
  have hnt : Nontrivial N := (nontrivial_iff_ne_bot N).2 hN0
  obtain ⟨v, hv1, hv⟩ := exists_line (p := p) (N := N) (Q := Q)
    (fun x => Subtype.ext (hNp x x.2)) (MulAut.conjNormal.comp Q.subtype)
    (fun a b => Subtype.ext (hQ a a.2 b b.2)) fun a => Subtype.ext (hQ' a a.2)
  have hv1' : (v : G) ≠ 1 := fun h => hv1 (Subtype.ext h)
  -- the subgroup generated by `v` is normalised by `P` and by `Q`
  have hscal (g : G) (c : ℕ) (h : g * (v : G) * g⁻¹ = (v : G) ^ c) :
      ∀ x ∈ zpowers (v : G), g * x * g⁻¹ ∈ zpowers (v : G) := by
    rintro _ ⟨k, rfl⟩
    change g * (v : G) ^ k * g⁻¹ ∈ _
    rw [← conj_zpow, h]
    exact zpow_mem (pow_mem (mem_zpowers _) c) k
  have hnorm (S : Subgroup G) (h : ∀ g ∈ S, ∃ c : ℕ, g * (v : G) * g⁻¹ = (v : G) ^ c) :
      S ≤ normalizer (zpowers (v : G) : Set G) := fun g hg => mem_normalizer_iff.2 fun x => by
    obtain ⟨c, hc⟩ := h g hg
    obtain ⟨d, hd⟩ := h g⁻¹ (inv_mem hg)
    exact ⟨hscal g c hc x, fun hx => by simpa [mul_assoc] using hscal g⁻¹ d hd _ hx⟩
  have hline : (zpowers (v : G)).Normal := by
    refine normalizer_eq_top_iff.1 (top_le_iff.1 ?_)
    rw [← htop]
    refine sup_le (hnorm P fun g hg => ⟨1, ?_⟩) (hnorm Q fun a ha => ?_)
    · rw [pow_one]
      exact mul_inv_eq_iff_eq_mul.2 (mem_centralizer_iff.1 (hNZ v.2) g hg)
    · obtain ⟨c, hc⟩ := hv ⟨a, ha⟩
      exact ⟨c, congrArg Subtype.val hc⟩
  have hNv : N = zpowers (v : G) := le_antisymm
    (hmin _ hline fun h => hv1' (zpowers_eq_bot.1 h)) (zpowers_le.2 v.2)
  rw [hNv, Nat.card_zpowers, orderOf_eq_prime (hNp v v.2) hv1']

end Steps

/-- Steps 1 to 5 together: a counterexample of least order does not exist. -/
theorem no_least [Finite G] (hG : Least G) : False := by
  -- Step 1
  have := hG.nontrivial
  have hsol := hG.solvable
  obtain ⟨N, hN, hN0, hmin⟩ := hG.exists_minimal
  have hc : 1 < Nat.card G := Finite.one_lt_card
  have hne : (Nat.card G).primeFactors.Nonempty := Nat.nonempty_primeFactors.2 hc
  obtain ⟨p, hpG, hpmax⟩ : ∃ p ∈ (Nat.card G).primeFactors,
      ∀ q ∈ (Nat.card G).primeFactors, q ≤ p :=
    ⟨_, Finset.max'_mem _ hne, fun q hq => Finset.le_max' _ q hq⟩
  have hp : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hpG⟩
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have hPn : (P : Subgroup G).Normal := sylow_normal hG.maximal (p := p) (fun q hq hd =>
    hpmax q (Nat.mem_primeFactors.2 ⟨hq, hd, by omega⟩)) P
  have hNP : N ≤ P := hmin _ hPn (P.ne_bot_of_dvd_card (Nat.dvd_of_mem_primeFactors hpG))
  have hNpg : IsPGroup p N := P.isPGroup.to_le hNP
  have hNp : ∀ x ∈ N, x ^ p = 1 := by
    obtain ⟨q, hq, hNq⟩ := hG.exponent hN0 hmin
    obtain ⟨x, hx, hx1⟩ : ∃ x ∈ N, x ≠ 1 := by
      by_contra h
      push Not at h
      exact hN0 ((eq_bot_iff_forall N).2 h)
    have := Fact.mk hq
    obtain ⟨k, hk⟩ := hNpg ⟨x, hx⟩
    have h1 : orderOf x ∣ p ^ k := orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hk)
    rw [orderOf_eq_prime (hNq x hx) hx1] at h1
    rwa [← (Nat.prime_dvd_prime_iff_eq hq hp.out).1 (hq.dvd_of_dvd_pow h1)]
  have hNM : ∀ M : Subgroup G, IsCoatom M → N ≤ M := fun M hM =>
    (hG.le_frattini hN0 hmin).trans (frattini_le_coatom hM)
  -- a Hall subgroup `Q` for the primes other than `p`
  obtain ⟨Q, hQ1, hQ2⟩ := (climbAChiefSeries (G := G) {q | q ≠ p}).1
  have hQ : ¬ p ∣ Nat.card Q := fun hd => hQ1 p hp.out hd rfl
  have htop : (P : Subgroup G) ⊔ Q = ⊤ := by
    rw [← index_eq_one]
    by_contra h
    obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd h
    have h1 := hQ2 q hq (hd.trans (index_dvd_of_le le_sup_right))
    have h2 : q = p := by simpa using h1
    rw [h2] at hd
    exact P.not_dvd_index (hd.trans (index_dvd_of_le le_sup_left))
  -- Steps 3, 4 and 5
  have hX := step3 (P := (P : Subgroup G)) hNpg hN0 hmin hNM htop hQ
  obtain ⟨h4, h4'⟩ := step4 (P := (P : Subgroup G)) P.isPGroup hNP (hG.quotient N hN0) hQ hX
  have h5 := step5 (P := (P : Subgroup G)) P.isPGroup hNP hN0 hmin (hG.abelian hN0 hmin) hNp htop h4 h4'
  exact hG.not_prime N (by rw [h5]; exact hp.out)

/-- Induction on the order: the reduction to a counterexample with the fewest elements. -/
theorem supersolvable_of_prime_index (n : ℕ) : ∀ (G : Type*) [Group G] [Finite G], Nat.card G = n →
    (∀ M : Subgroup G, IsCoatom M → M.index.Prime) → IsSupersolvable G := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ _ hn h
  by_contra hnot
  refine no_least (G := G) ⟨h, fun K hK hK0 => ih _ ?_ (G ⧸ K) rfl fun M hM => ?_, hnot⟩
  · rw [← hn, K.card_eq_card_quotient_mul_card_subgroup]
    have := (nontrivial_iff_ne_bot K).2 hK0
    exact lt_mul_of_one_lt_right Nat.card_pos Finite.one_lt_card
  · have h1 := h _ (isCoatom_comap_of_surjective (QuotientGroup.mk'_surjective K) hM)
    rwa [index_comap_of_surjective _ (QuotientGroup.mk'_surjective K)] at h1

/-- Certificate for `grp.solvable.huppert-converse.proof-coprime-action-over-a-hidden-floor`
(Huppert). A finite group all of whose maximal subgroups have prime index is supersolvable, that
is, it has a normal series with cyclic factors. With the cited theorem on the other direction: a
finite group is supersolvable if and only if every maximal subgroup has prime index. -/
theorem huppertHiddenFloor (G : Type*) [Group G] [Finite G] :
    ((∀ M : Subgroup G, IsCoatom M → M.index.Prime) → IsSupersolvable G) ∧
      (IsSupersolvable G ↔ ∀ M : Subgroup G, IsCoatom M → M.index.Prime) :=
  have h := supersolvable_of_prime_index _ G rfl
  ⟨h, prime_index, h⟩

end Arche.Lessons.Next.N2Solvable.HuppertHiddenFloor
