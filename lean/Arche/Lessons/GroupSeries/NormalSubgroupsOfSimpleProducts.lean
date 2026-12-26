import Mathlib.GroupTheory.NoncommPiCoprod
import Arche.Lessons.GroupSeries.SimplePowers

/-!
The normal subgroups of an internal direct product of finitely many non-abelian simple groups, by
commutators with a factor and by centralisers of the factors that are missed.
-/

namespace Arche.Lessons.GroupSeries.NormalSubgroupsOfSimpleProducts

open Arche.Lessons.GroupSeries.Defs
open Arche.Lessons.GroupSeries.SimplePowers (IsInternalProduct)

variable {G : Type*} [Group G] {k : ℕ} {S : Fin k → Subgroup G}

/-- Each `Sᵢ` is a non-abelian simple group. -/
def NonabelianSimple (S : Fin k → Subgroup G) : Prop :=
  ∀ i, IsSimpleGroup (S i) ∧ ∃ x ∈ S i, ∃ y ∈ S i, x * y ≠ y * x

/-- `S_I`, the product of the factors `Sᵢ` with `i ∈ I`; see `mem_part_iff_prod`. -/
def part (S : Fin k → Subgroup G) (I : Set (Fin k)) : Subgroup G := ⨆ i ∈ I, S i

/-! ### Coordinates (grp.series.direct-factors-and-normality) -/

section Coordinates

theorem inf_eq_bot (h : IsInternalProduct S) {i j : Fin k} (hij : i ≠ j) : S i ⊓ S j = ⊥ :=
  disjoint_iff.1 (h.indep.pairwiseDisjoint hij)

/-- Two normal subgroups that meet trivially commute: the commutator lies in both. -/
theorem commute_of_inf {M L : Subgroup G} (hM : M.Normal) (hL : L.Normal) (h : M ⊓ L = ⊥) {m l : G}
    (hm : m ∈ M) (hl : l ∈ L) : m * l = l * m := by
  have h1 : m * l * m⁻¹ * l⁻¹ ∈ M ⊓ L := by
    refine ⟨?_, L.mul_mem (hL.conj_mem l hl m) (L.inv_mem hl)⟩
    rw [show m * l * m⁻¹ * l⁻¹ = m * (l * m⁻¹ * l⁻¹) by group]
    exact M.mul_mem hm (hM.conj_mem _ (M.inv_mem hm) l)
  rwa [h, Subgroup.mem_bot, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1

theorem pairwise_commute (h : IsInternalProduct S) :
    Pairwise fun i j => ∀ x y : G, x ∈ S i → y ∈ S j → Commute x y :=
  fun i j hij _ _ hx hy => commute_of_inf (h.normal i) (h.normal j) (inf_eq_bot h hij) hx hy

/-- The isomorphism `(x₁, …, x_k) ↦ x₁ ⋯ x_k`. -/
noncomputable def multiply (h : IsInternalProduct S) : (∀ i, S i) ≃* G :=
  MulEquiv.ofBijective (Subgroup.noncommPiCoprod (pairwise_commute h))
    ⟨Subgroup.injective_noncommPiCoprod_of_iSupIndep h.indep, MonoidHom.range_eq_top.1
      (Subgroup.noncommPiCoprod_range.trans h.generate)⟩

theorem multiply_apply (h : IsInternalProduct S) (u : ∀ i, S i) :
    multiply h u = Finset.univ.noncommProd (fun i => (u i : G))
      (fun i _ j _ hij => pairwise_commute h hij _ _ (u i).2 (u j).2) :=
  Subgroup.noncommPiCoprod_apply (pairwise_commute h) u

/-- The coordinate `xᵢ` of `x`. -/
noncomputable def coord (h : IsInternalProduct S) (i : Fin k) : G →* S i :=
  (Pi.evalMonoidHom (fun i => S i) i).comp (multiply h).symm.toMonoidHom

theorem multiply_coord (h : IsInternalProduct S) (x : G) :
    multiply h (fun i => coord h i x) = x := (multiply h).apply_symm_apply x

theorem symm_of_mem (h : IsInternalProduct S) {i : Fin k} {s : G} (hs : s ∈ S i) :
    (multiply h).symm s = Pi.mulSingle i ⟨s, hs⟩ :=
  (multiply h).symm_apply_eq.2 (Subgroup.noncommPiCoprod_mulSingle
    (hcomm := pairwise_commute h) i ⟨s, hs⟩).symm

theorem coord_self (h : IsInternalProduct S) {i : Fin k} {s : G} (hs : s ∈ S i) :
    coord h i s = ⟨s, hs⟩ := by
  change (multiply h).symm s i = _
  rw [symm_of_mem h hs, Pi.mulSingle_eq_same]

theorem coord_other (h : IsInternalProduct S) {i j : Fin k} (hij : j ≠ i) {s : G} (hs : s ∈ S i) :
    coord h j s = 1 := by
  change (multiply h).symm s j = _
  rw [symm_of_mem h hs, Pi.mulSingle_eq_of_ne hij]

theorem ext_coord (h : IsInternalProduct S) {x y : G} (hxy : ∀ i, coord h i x = coord h i y) :
    x = y := (multiply h).symm.injective (funext hxy)

/-- `x s x⁻¹ = xᵢ s xᵢ⁻¹` for `s ∈ Sᵢ`. -/
theorem conj_eq (h : IsInternalProduct S) (x : G) {i : Fin k} {s : G} (hs : s ∈ S i) :
    x * s * x⁻¹ = coord h i x * s * (coord h i x : G)⁻¹ := by
  refine ext_coord h fun j => ?_
  by_cases hj : j = i
  · subst hj
    simp only [map_mul, map_inv, coord_self h (coord h j x).2]
  · simp only [map_mul, map_inv, coord_other h hj hs, coord_other h hj (coord h i x).2]
    simp

/-- `S_I` is the set of the elements whose coordinates outside `I` are trivial. -/
theorem mem_part_iff (h : IsInternalProduct S) {I : Set (Fin k)} {x : G} :
    x ∈ part S I ↔ ∀ j ∉ I, coord h j x = 1 := by
  constructor
  · intro hx j hj
    have hle : part S I ≤ (coord h j).ker := iSup₂_le fun i hi s hs =>
      coord_other h (fun e : j = i => hj (e.symm ▸ hi)) hs
    exact hle hx
  · intro hx
    rw [← multiply_coord h x, multiply_apply]
    refine Subgroup.noncommProd_mem _ _ fun i _ => ?_
    by_cases hi : i ∈ I
    · exact (le_iSup₂_of_le i hi le_rfl : S i ≤ part S I) (coord h i x).2
    · rw [hx i hi]; exact one_mem _

/-- `S_I` consists of the ordered products of elements of the `Sᵢ` with `i ∈ I`. -/
theorem mem_part_iff_prod (h : IsInternalProduct S) {I : Set (Fin k)} {x : G} :
    x ∈ part S I ↔ ∃ u : ∀ i, S i, (∀ i ∉ I, u i = 1) ∧ (List.ofFn fun i => (u i : G)).prod = x := by
  have e : ∀ u : ∀ i, S i, multiply h u = (List.ofFn fun i => (u i : G)).prod := fun u => by
    rw [multiply_apply, List.ofFn_eq_map, ← Finset.noncommProd_toFinset
      (List.finRange k) (fun i => (u i : G))
      (fun i _ j _ hij => pairwise_commute h hij _ _ (u i).2 (u j).2) (List.nodup_finRange k)]
    congr 1
    simp
  constructor
  · exact fun hx => ⟨fun i => coord h i x, (mem_part_iff h).1 hx, by rw [← e, multiply_coord]⟩
  · rintro ⟨u, hu, rfl⟩
    rw [← e, mem_part_iff h]
    intro j hj
    change (multiply h).symm (multiply h u) j = 1
    rw [MulEquiv.symm_apply_apply, hu j hj]

theorem part_normal (h : IsInternalProduct S) (I : Set (Fin k)) : (part S I).Normal := by
  have := h.normal
  unfold part; infer_instance

theorem le_part {I : Set (Fin k)} {i : Fin k} (hi : i ∈ I) : S i ≤ part S I :=
  le_iSup₂_of_le i hi le_rfl

theorem part_singleton (i : Fin k) : part S {i} = S i := by simp [part]

theorem part_empty : part S ∅ = ⊥ := by simp [part]

theorem part_univ (h : IsInternalProduct S) : part S Set.univ = ⊤ := by
  simpa [part] using h.generate

end Coordinates

section Simple

variable (h : IsInternalProduct S) (hS : NonabelianSimple S)
include hS

theorem ne_bot (i : Fin k) : S i ≠ ⊥ := fun e => by
  obtain ⟨x, hx, y, hy, hne⟩ := (hS i).2
  rw [e, Subgroup.mem_bot] at hx hy
  exact hne (by rw [hx, hy])

/-- `Z(Sᵢ) = 1`: the centre is normal, and it is not `Sᵢ`. -/
theorem center_factor (i : Fin k) : Subgroup.center (S i) = ⊥ := by
  have := (hS i).1
  refine (Subgroup.Normal.eq_bot_or_eq_top (Subgroup.center (S i))).resolve_right
    fun e => ?_
  obtain ⟨x, hx, y, hy, hne⟩ := (hS i).2
  have : (⟨y, hy⟩ : S i) ∈ Subgroup.center (S i) := e ▸ Subgroup.mem_top _
  exact hne (congrArg Subtype.val (Subgroup.mem_center_iff.1 this ⟨x, hx⟩))

/-- A normal subgroup of `G` contains the simple group `Sᵢ` or meets it only in `1`. -/
theorem le_or_inf_eq_bot {K : Subgroup G} (hK : K.Normal) (i : Fin k) : S i ≤ K ∨ K ⊓ S i = ⊥ := by
  have := (hS i).1
  rcases (hK.subgroupOf (S i)).eq_bot_or_eq_top with e | e
  · exact .inr (inf_comm K (S i) ▸ (Subgroup.subgroupOf_eq_bot.1 e).symm.eq_bot)
  · exact .inl (Subgroup.subgroupOf_eq_top.1 e)

include h

theorem part_le_iff {I J : Set (Fin k)} : part S I ≤ part S J ↔ I ⊆ J := by
  refine ⟨fun hle i hi => by_contra fun hj => ?_, fun hs => biSup_mono hs⟩
  refine ne_bot hS i ((Subgroup.eq_bot_iff_forall _).2 fun s hs => ?_)
  have := (mem_part_iff h).1 (hle (le_part hi hs)) i hj
  rw [coord_self h hs] at this
  exact congrArg Subtype.val this

theorem part_injective : Function.Injective (part S) := fun _ _ e =>
  Set.Subset.antisymm ((part_le_iff h hS).1 e.le) ((part_le_iff h hS).1 e.ge)

/-- Part 1 by commutators: an element of `K` with a non-trivial `i`-th coordinate has a non-trivial
commutator with some `s ∈ Sᵢ`, which lies in `K ∩ Sᵢ`. -/
theorem factor_le_of_coord {K : Subgroup G} (hK : K.Normal) {i : Fin k} {x : G} (hx : x ∈ K)
    (hi : coord h i x ≠ 1) : S i ≤ K := by
  refine (le_or_inf_eq_bot hS hK i).resolve_right fun hb => ?_
  have hc : coord h i x ∉ Subgroup.center (S i) := by
    rwa [center_factor hS i, Subgroup.mem_bot]
  obtain ⟨⟨s, hs⟩, hne⟩ : ∃ s : S i, s * coord h i x ≠ coord h i x * s := by
    simpa [Subgroup.mem_center_iff] using hc
  have e : s * x * s⁻¹ * x⁻¹ = s * (coord h i x * s⁻¹ * (coord h i x : G)⁻¹) := by
    rw [← conj_eq h x ((S i).inv_mem hs)]; group
  have hy : s * x * s⁻¹ * x⁻¹ ∈ K ⊓ S i :=
    ⟨K.mul_mem (hK.conj_mem x hx s) (K.inv_mem hx), e ▸ (S i).mul_mem hs ((S i).mul_mem
      ((S i).mul_mem (coord h i x).2 ((S i).inv_mem hs)) ((S i).inv_mem (coord h i x).2))⟩
  rw [hb, Subgroup.mem_bot, e, ← mul_assoc, ← mul_assoc, mul_inv_eq_one,
    mul_inv_eq_iff_eq_mul] at hy
  exact hne (Subtype.ext hy)

theorem eq_part_by_commutators {K : Subgroup G} (hK : K.Normal) :
    K = part S {i | ∃ x ∈ K, coord h i x ≠ 1} := by
  refine le_antisymm (fun x hx => (mem_part_iff h).2 fun j hj => ?_) (iSup₂_le ?_)
  · by_contra hne; exact hj ⟨x, hx, hne⟩
  · rintro i ⟨x, hx, hi⟩
    exact factor_le_of_coord h hS hK hx hi

/-- Part 2: the minimal normal subgroups are the factors. -/
theorem minimalNormal_iff (K : Subgroup G) : MinimalNormal K ↔ ∃ i, K = S i := by
  constructor
  · rintro ⟨hK, hb, hm⟩
    have e := eq_part_by_commutators h hS hK
    set I := {i | ∃ x ∈ K, coord h i x ≠ 1}
    obtain ⟨i, hi⟩ : I.Nonempty := Set.ne_empty_iff_nonempty.1 fun he =>
      hb (by rw [e, he, part_empty])
    exact ⟨i, ((hm (S i) (h.normal i) (e ▸ le_part hi)).resolve_left (ne_bot hS i)).symm⟩
  · rintro ⟨i, rfl⟩
    refine ⟨h.normal i, ne_bot hS i, fun M hM hle => ?_⟩
    have e := eq_part_by_commutators h hS hM
    set I := {i | ∃ x ∈ M, coord h i x ≠ 1}
    rw [e, ← part_singleton (S := S) i, part_le_iff h hS] at hle
    rcases Set.subset_singleton_iff_eq.1 hle with hI | hI
    · exact .inl (by rw [e, hI, part_empty])
    · exact .inr (by rw [e, hI, part_singleton])

theorem center_eq_bot : Subgroup.center G = ⊥ := by
  have e := eq_part_by_commutators h hS (K := Subgroup.center G) inferInstance
  set I := {i | ∃ x ∈ Subgroup.center G, coord h i x ≠ 1}
  rw [e, show I = ∅ from Set.eq_empty_iff_forall_notMem.2 fun i hi => ?_, part_empty]
  obtain ⟨x, _, y, hy, hne⟩ := (hS i).2
  exact hne (Subgroup.mem_center_iff.1 (e.ge (le_part hi hy)) x)

/-- Part 3: the factors of another decomposition are the `Sᵢ` in some order. -/
theorem factors_unique {m : ℕ} {T : Fin m → Subgroup G} (hT : IsInternalProduct T)
    (hT' : NonabelianSimple T) : m = k ∧ ∃ σ : Fin m ≃ Fin k, ∀ j, T j = S (σ j) := by
  have hex : ∀ j, ∃ i, T j = S i := fun j => by
    have e := eq_part_by_commutators h hS (hT.normal j)
    set I := {i | ∃ x ∈ T j, coord h i x ≠ 1}
    obtain ⟨i, hi⟩ : I.Nonempty := Set.ne_empty_iff_nonempty.1 fun he =>
      ne_bot hT' j (by rw [e, he, part_empty])
    have hle : S i ≤ T j := e ▸ le_part hi
    refine ⟨i, le_antisymm ?_ hle⟩
    refine (le_or_inf_eq_bot hT' (h.normal i) j).resolve_right fun hb => ne_bot hS i ?_
    rwa [inf_eq_left.2 hle] at hb
  choose σ hσ using hex
  have hinj : Function.Injective σ := fun j j' e => by_contra fun hne => ne_bot hT' j (by
    have := inf_eq_bot hT hne
    rwa [hσ j', ← e, ← hσ j, inf_idem] at this)
  have hsurj : Function.Surjective σ := fun i => by
    have hle : part S Set.univ ≤ part S (Set.range σ) := by
      rw [part_univ h, ← hT.generate]
      exact iSup_le fun j => hσ j ▸ le_part ⟨j, rfl⟩
    exact (part_le_iff h hS).1 hle (Set.mem_univ i)
  let τ := Equiv.ofBijective σ ⟨hinj, hsurj⟩
  exact ⟨by simpa using Fintype.card_congr τ, τ, hσ⟩

omit hS h in
theorem minimalNormal_map (φ : G ≃* G) {M : Subgroup G} (hM : MinimalNormal M) :
    MinimalNormal (M.map φ.toMonoidHom) := by
  have hs : Function.Surjective φ.toMonoidHom := φ.surjective
  have hi : Function.Injective φ.toMonoidHom := φ.injective
  refine ⟨hM.1.map _ hs, fun e => hM.2.1 ((Subgroup.map_eq_bot_iff_of_injective _ hi).1 e),
    fun N hN hle => ?_⟩
  have e : (N.comap φ.toMonoidHom).map φ.toMonoidHom = N :=
    Subgroup.map_comap_eq_self_of_surjective hs N
  have hle' : N.comap φ.toMonoidHom ≤ M := by
    rwa [← e, Subgroup.map_le_map_iff_of_injective hi] at hle
  rcases hM.2.2 _ (hN.comap _) hle' with h | h
  · exact .inl (by rw [← e, h, Subgroup.map_bot])
  · exact .inr (by rw [← e, h])

theorem automorphism_permutes (φ : G ≃* G) :
    ∃ π : Equiv.Perm (Fin k), ∀ i, (S i).map φ.toMonoidHom = S (π i) := by
  choose π hπ using fun i => (minimalNormal_iff h hS _).1
    (minimalNormal_map φ ((minimalNormal_iff h hS (S i)).2 ⟨i, rfl⟩))
  have hinj : Function.Injective π := fun i j e => by
    have h1 := Subgroup.map_injective (f := φ.toMonoidHom) φ.injective
      ((hπ i).trans (e ▸ (hπ j).symm))
    have h2 : part S {i} = part S {j} := by rw [part_singleton, part_singleton, h1]
    exact Set.singleton_injective (part_injective h hS h2)
  exact ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.1 hinj), hπ⟩

/-- grp.series.normal-subgroups-of-products-of-simple-groups.proof-commutator-with-a-factor -/
theorem normal_subgroups_by_commutators :
    ((∀ K : Subgroup G, K.Normal ↔ ∃ I : Set (Fin k), K = part S I) ∧
      Nat.card {K : Subgroup G // K.Normal} = 2 ^ k ∧
      ∀ I J : Set (Fin k), part S I ≤ part S J ↔ I ⊆ J) ∧
    ((∀ K : Subgroup G, MinimalNormal K ↔ ∃ i, K = S i) ∧ Subgroup.center G = ⊥) ∧
    (∀ (m : ℕ) (T : Fin m → Subgroup G), IsInternalProduct T → NonabelianSimple T →
      m = k ∧ ∃ σ : Fin m ≃ Fin k, ∀ j, T j = S (σ j)) ∧
    ∀ φ : G ≃* G, ∃ π : Equiv.Perm (Fin k), ∀ i, (S i).map φ.toMonoidHom = S (π i) := by
  refine ⟨⟨fun K => ⟨fun hK => ⟨_, eq_part_by_commutators h hS hK⟩, ?_⟩, ?_,
    fun I J => part_le_iff h hS⟩, ⟨minimalNormal_iff h hS, center_eq_bot h hS⟩,
    fun m T => factors_unique h hS, automorphism_permutes h hS⟩
  · rintro ⟨I, rfl⟩; exact part_normal h I
  · let f : Set (Fin k) → {K : Subgroup G // K.Normal} := fun I => ⟨part S I, part_normal h I⟩
    have hf : Function.Bijective f :=
      ⟨fun I J e => part_injective h hS (congrArg Subtype.val e),
        fun K => ⟨_, Subtype.ext (eq_part_by_commutators h hS K.2).symm⟩⟩
    rw [← Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_set,
      Fintype.card_fin]

omit hS in
/-- `C_G(Sᵢ)` is the set of `x` with `xᵢ ∈ Z(Sᵢ)`. -/
theorem mem_centralizer_iff_coord {i : Fin k} {x : G} :
    x ∈ Subgroup.centralizer (S i : Set G) ↔ coord h i x ∈ Subgroup.center (S i) := by
  rw [Subgroup.mem_centralizer_iff, Subgroup.mem_center_iff]
  have key : ∀ s ∈ S i, (s * x = x * s ↔ s * coord h i x = coord h i x * s) := fun s hs => by
    have := conj_eq h x hs
    rw [eq_comm, ← mul_inv_eq_iff_eq_mul, this, mul_inv_eq_iff_eq_mul, eq_comm]
  exact ⟨fun hx s => Subtype.ext ((key s s.2).1 (hx s s.2)),
    fun hx s hs => (key s hs).2 (congrArg Subtype.val (hx ⟨s, hs⟩))⟩

/-- grp.series.normal-subgroups-of-products-of-simple-groups.proof-centralisers-of-the-missing-factors -/
theorem normal_subgroups_by_centralisers (K : Subgroup G) (hK : K.Normal) :
    ∃ I : Set (Fin k), K = part S I := by
  refine ⟨{i | S i ≤ K}, le_antisymm (fun x hx => (mem_part_iff h).2 fun i hi => ?_)
    (iSup₂_le fun i hi => hi)⟩
  have hb := (le_or_inf_eq_bot hS hK i).resolve_left hi
  have hc : x ∈ Subgroup.centralizer (S i : Set G) := Subgroup.mem_centralizer_iff.2 fun s hs =>
    (commute_of_inf hK (h.normal i) hb hx hs).symm
  rwa [mem_centralizer_iff_coord h, center_factor hS i, Subgroup.mem_bot] at hc

end Simple

end Arche.Lessons.GroupSeries.NormalSubgroupsOfSimpleProducts
