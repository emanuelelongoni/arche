import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Tactic
import Arche.Lessons.Cosets.Statements.JoinOfPermutingFamily

/-!
# Intersections, products and joins of normal subgroups

Certificates for three proofs of the cosets cluster: intersections, products and joins of normal
subgroups are normal, element by element; the same for the intersection and the join as wholes; and
the modular law in the lattice of normal subgroups, from Dedekind's law.

The theorem on joins of subgroups that permute in pairs, which the prose cites, is imported.
-/

namespace Arche.Lessons.GroupProofs.Cosets.NormalIntersectionsAndJoins

open Subgroup
open scoped Pointwise
open Arche.Lessons.Cosets.SubgroupProducts (familySetProduct)
open Arche.Lessons.Cosets.Statements.JoinOfPermutingFamily (joinOfPermutingFamily)

variable {G : Type*} [Group G]

/-- The normal subgroups of `G`, ordered by inclusion. -/
abbrev NormalSubgroups (G : Type*) [Group G] := {N : Subgroup G // N.Normal}

/-- Part 1: the intersection, one element and one member at a time. -/
theorem iInf_normal {ι : Type*} (N : ι → Subgroup G) (hN : ∀ i, (N i).Normal) :
    (⨅ i, N i).Normal :=
  ⟨fun x hx g => mem_iInf.mpr fun i => (hN i).conj_mem x (mem_iInf.mp hx i) g⟩

/-- `NM` is the union of the cosets `nM = Mn`, so `NM = MN`. -/
theorem normal_permute (N M : Subgroup G) (hM : M.Normal) :
    (N : Set G) * M = (M : Set G) * N := by
  have coset : ∀ n ∈ N, n • (M : Set G) = MulOpposite.op n • (M : Set G) := by
    intro n _
    ext x
    constructor
    · rintro ⟨m, hm, rfl⟩
      exact ⟨n * m * n⁻¹, hM.conj_mem m hm n, by simp⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨n⁻¹ * m * n, by simpa only [inv_inv, SetLike.mem_coe] using hM.conj_mem m hm n⁻¹, by simp [mul_assoc]⟩
  rw [← smul_eq_mul (N : Set G), ← Set.iUnion_smul_set, ← Set.iUnion_op_smul_set]
  exact Set.iUnion₂_congr coset

/-- Part 2: the product of two normal subgroups is their join, and conjugation acts factor by
factor. -/
theorem product_normal (N M : Subgroup G) (hN : N.Normal) (hM : M.Normal) :
    (N : Set G) * M = (M : Set G) * N ∧ ((N ⊔ M : Subgroup G) : Set G) = (N : Set G) * M ∧
      (N ⊔ M).Normal := by
  have swap := normal_permute N M hM
  have join : ((N ⊔ M : Subgroup G) : Set G) = (N : Set G) * M := by
    have h := (joinOfPermutingFamily (fun b : Bool => cond b N M) (by
      rintro (_ | _) (_ | _)
      exacts [rfl, swap.symm, swap, rfl])).2.2.2 [true, false] (by rintro (_ | _) <;> simp)
    simpa only [iSup_bool_eq, Bool.cond_true, Bool.cond_false, familySetProduct, mul_one] using h
  refine ⟨swap, join, ⟨fun x hx g => ?_⟩⟩
  rw [← SetLike.mem_coe, join] at hx
  obtain ⟨n, hn, m, hm, rfl⟩ := hx
  change g * (n * m) * g⁻¹ ∈ _
  have e : g * (n * m) * g⁻¹ = (g * n * g⁻¹) * (g * m * g⁻¹) := by group
  rw [e, ← SetLike.mem_coe, join]
  exact Set.mul_mem_mul (hN.conj_mem n hn g) (hM.conj_mem m hm g)

/-- For distinct indices, an element of `N_{i₁} ⋯ N_{iₖ}` is a product `n_{i₁} ⋯ n_{iₖ}` of one chosen
element from each listed member. -/
theorem mem_familySetProduct {ι : Type*} (N : ι → Subgroup G) (l : List ι) (nodup : l.Nodup) (x : G) :
    x ∈ familySetProduct N l ↔ ∃ n : ι → G, (∀ i ∈ l, n i ∈ N i) ∧ x = (l.map n).prod := by
  classical
  induction l generalizing x with
  | nil => simp [familySetProduct]
  | cons i l ih =>
    obtain ⟨notin, nodup'⟩ := List.nodup_cons.mp nodup
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨n, hn, rfl⟩ := (ih nodup' b).mp hb
      have off : ∀ j ∈ l, Function.update n i a j = n j := fun j hj =>
        Function.update_of_ne (by rintro rfl; exact notin hj) _ _
      refine ⟨Function.update n i a, ?_, ?_⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · simpa using ha
        · rw [off j hj]
          exact hn j hj
      · rw [List.map_cons, List.prod_cons, Function.update_self, List.map_congr_left off]
    · rintro ⟨n, hn, rfl⟩
      rw [List.map_cons, List.prod_cons]
      exact Set.mul_mem_mul (hn i List.mem_cons_self)
        ((ih nodup' _).mpr ⟨n, fun j hj => hn j (List.mem_cons_of_mem _ hj), rfl⟩)

/-- Part 3: the join of a non-empty family, and its normality by conjugating each factor. -/
theorem join_normal {ι : Type*} [Nonempty ι] (N : ι → Subgroup G) (hN : ∀ i, (N i).Normal) :
    ((⨆ i, N i : Subgroup G) : Set G) =
      {x | ∃ (l : List ι) (n : ι → G), l ≠ [] ∧ l.Nodup ∧ (∀ i ∈ l, n i ∈ N i) ∧ x = (l.map n).prod} ∧
    (⨆ i, N i).Normal := by
  have describe : ((⨆ i, N i : Subgroup G) : Set G) =
      {x | ∃ (l : List ι) (n : ι → G),
        l ≠ [] ∧ l.Nodup ∧ (∀ i ∈ l, n i ∈ N i) ∧ x = (l.map n).prod} := by
    rw [(joinOfPermutingFamily N fun i j => normal_permute (N i) (N j) (hN j)).2.2.1]
    ext x
    constructor
    · rintro ⟨l, ne, nodup, h⟩
      obtain ⟨n, hn, e⟩ := (mem_familySetProduct N l nodup x).mp h
      exact ⟨l, n, ne, nodup, hn, e⟩
    · rintro ⟨l, n, ne, nodup, hn, e⟩
      exact ⟨l, ne, nodup, (mem_familySetProduct N l nodup x).mpr ⟨n, hn, e⟩⟩
  refine ⟨describe, ⟨fun x hx g => ?_⟩⟩
  rw [← SetLike.mem_coe, describe] at hx ⊢
  obtain ⟨l, n, ne, nodup, hn, rfl⟩ := hx
  refine ⟨l, fun i => g * n i * g⁻¹, ne, nodup, fun i hi => (hN i).conj_mem _ (hn i hi) g, ?_⟩
  have := map_list_prod (MulAut.conj g) (l.map n)
  rw [List.map_map] at this
  exact this

theorem familySetProduct_eq_prod {ι : Type*} (N : ι → Subgroup G) (l : List ι) :
    familySetProduct N l = (l.map fun i => (N i : Set G)).prod := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [familySetProduct, ih, List.map_cons, List.prod_cons]

/-- `grp.cosets.normal-intersection-and-product.proof-conjugate-each-factor`.
All four parts: the intersection element by element, `NM = MN` as a union of cosets `nM = Mn`, the
join of a family by the theorem on permuting families and by conjugating each factor of a product,
and the bounds of every set of normal subgroups. -/
theorem normal_intersection_and_product :
    (∀ {ι : Type*} [Nonempty ι] (N : ι → Subgroup G), (∀ i, (N i).Normal) → (⨅ i, N i).Normal) ∧
    (∀ N M : Subgroup G, N.Normal → M.Normal →
      (N : Set G) * M = (M : Set G) * N ∧ ((N ⊔ M : Subgroup G) : Set G) = (N : Set G) * M ∧
        (N ⊔ M).Normal) ∧
    (∀ {ι : Type*} [Nonempty ι] (N : ι → Subgroup G), (∀ i, (N i).Normal) →
      (∀ i j, (N i : Set G) * N j = (N j : Set G) * N i) ∧
      ((⨆ i, N i : Subgroup G) : Set G) =
        {x | ∃ (l : List ι) (n : ι → G),
          l ≠ [] ∧ l.Nodup ∧ (∀ i ∈ l, n i ∈ N i) ∧ x = (l.map n).prod} ∧
      (⨆ i, N i).Normal) ∧
    (∀ (m : ℕ) (N : Fin (m + 1) → Subgroup G), (∀ i, (N i).Normal) →
      ((⨆ i, N i : Subgroup G) : Set G) = (List.ofFn fun i => (N i : Set G)).prod) ∧
    (∀ S : Set (NormalSubgroups G),
      (S.Nonempty → ∃ D J : NormalSubgroups G,
        D.1 = sInf (Subtype.val '' S) ∧ J.1 = sSup (Subtype.val '' S) ∧
        IsGLB S D ∧ IsLUB S J ∧ IsGLB (Subtype.val '' S) D.1 ∧ IsLUB (Subtype.val '' S) J.1) ∧
      (S = ∅ → IsGLB S ⟨⊤, inferInstance⟩ ∧ IsLUB S ⟨⊥, inferInstance⟩)) := by
  refine ⟨fun N hN => iInf_normal N hN, product_normal, fun N hN =>
    ⟨fun i j => normal_permute (N i) (N j) (hN j), join_normal N hN⟩, ?_, fun S => ⟨?_, ?_⟩⟩
  · intro m N hN
    rw [(joinOfPermutingFamily N fun i j => normal_permute (N i) (N j) (hN j)).2.2.2
      (List.finRange (m + 1)) List.mem_finRange, familySetProduct_eq_prod, List.ofFn_eq_map]
  · intro ne
    have : Nonempty S := ne.to_subtype
    have hD : (sInf (Subtype.val '' S) : Subgroup G).Normal := by
      rw [sInf_image']
      exact iInf_normal _ fun N => N.1.2
    have hJ : (sSup (Subtype.val '' S) : Subgroup G).Normal := by
      rw [sSup_image']
      exact (join_normal _ fun N => N.1.2).2
    refine ⟨⟨_, hD⟩, ⟨_, hJ⟩, rfl, rfl, ⟨?_, ?_⟩, ⟨?_, ?_⟩, isGLB_sInf _, isLUB_sSup _⟩
    · exact fun N hN => Subtype.coe_le_coe.mp (sInf_le (Set.mem_image_of_mem _ hN))
    · rintro K hK
      refine Subtype.coe_le_coe.mp (le_sInf ?_)
      rintro _ ⟨N, hN, rfl⟩
      exact hK hN
    · exact fun N hN => Subtype.coe_le_coe.mp (le_sSup (Set.mem_image_of_mem _ hN))
    · rintro K hK
      refine Subtype.coe_le_coe.mp (sSup_le ?_)
      rintro _ ⟨N, hN, rfl⟩
      exact hK hN
  · rintro rfl
    exact ⟨⟨by simp [lowerBounds], fun K _ => le_top (a := K.1)⟩,
      ⟨by simp [upperBounds], fun K _ => bot_le (a := K.1)⟩⟩

/-- `grp.cosets.normal-intersection-and-product.proof-conjugate-the-join`.
Conjugation by `g` carries intersections to intersections and joins to joins; it fixes every member,
so it fixes both. -/
theorem intersection_and_join_as_wholes {ι : Type*} [Nonempty ι] (N : ι → Subgroup G)
    (hN : ∀ i, (N i).Normal) : (⨅ i, N i).Normal ∧ (⨆ i, N i).Normal := by
  have fixed : ∀ (g : G) (i : ι), MulAut.conj g • N i = N i := fun g i =>
    have := hN i
    Normal.conj_smul_eq_self g (N i)
  constructor
  · apply Normal.of_conjugate_fixed
    intro g
    calc MulAut.conj g • ⨅ i, N i = ⨅ i, MulAut.conj g • N i :=
          map_iInf (MulDistribMulAction.toMonoidEnd _ G (MulAut.conj g)) (MulAut.conj g).injective N
      _ = ⨅ i, N i := iInf_congr (fixed g)
  · apply Normal.of_conjugate_fixed
    intro g
    calc MulAut.conj g • ⨆ i, N i = ⨆ i, MulAut.conj g • N i :=
          map_iSup (MulDistribMulAction.toMonoidEnd _ G (MulAut.conj g)) N
      _ = ⨆ i, N i := iSup_congr (fixed g)

/-- Dedekind's law for subgroups `N ≤ L` and any subgroup `M`, by chasing one element. -/
theorem dedekind (N M L : Subgroup G) (hNL : N ≤ L) :
    (N : Set G) * ((M ⊓ L : Subgroup G) : Set G) = ((N : Set G) * M) ∩ L := by
  ext x
  constructor
  · rintro ⟨n, hn, m, hm, rfl⟩
    exact ⟨Set.mul_mem_mul hn hm.1, L.mul_mem (hNL hn) hm.2⟩
  · rintro ⟨⟨n, hn, m, hm, rfl⟩, hL⟩
    exact Set.mul_mem_mul hn ⟨hm, (L.mul_mem_cancel_left (hNL hn)).mp hL⟩

/-- The three subgroups of `D₄` for which the distributive law fails: the rotations, and the two
subgroups `{1, r², s, sr²}` and `{1, r², sr, sr³}`. -/
theorem not_distributive : ∃ N M K : Subgroup (DihedralGroup 4), N.Normal ∧ M.Normal ∧ K.Normal ∧
    (N : Set (DihedralGroup 4)) ∩ ((M : Set (DihedralGroup 4)) * K) ≠
      ((N ⊓ M : Subgroup (DihedralGroup 4)) : Set (DihedralGroup 4)) *
        ((N ⊓ K : Subgroup (DihedralGroup 4)) : Set (DihedralGroup 4)) := by
  let mk (F : Finset (DihedralGroup 4)) (h1 : 1 ∈ F) (hm : ∀ a ∈ F, ∀ b ∈ F, a * b ∈ F)
      (hi : ∀ a ∈ F, a⁻¹ ∈ F) : Subgroup (DihedralGroup 4) :=
    { carrier := F
      one_mem' := h1
      mul_mem' := fun {a b} ha hb => hm a ha b hb
      inv_mem' := fun {a} ha => hi a ha }
  let N₀ : Finset (DihedralGroup 4) := {.r 0, .r 1, .r 2, .r 3}
  let M₀ : Finset (DihedralGroup 4) := {.r 0, .r 2, .sr 0, .sr 2}
  let K₀ : Finset (DihedralGroup 4) := {.r 0, .r 2, .sr 1, .sr 3}
  refine ⟨mk N₀ (by decide) (by decide) (by decide), mk M₀ (by decide) (by decide) (by decide),
    mk K₀ (by decide) (by decide) (by decide),
    ⟨(by decide : ∀ a ∈ N₀, ∀ g, g * a * g⁻¹ ∈ N₀)⟩,
    ⟨(by decide : ∀ a ∈ M₀, ∀ g, g * a * g⁻¹ ∈ M₀)⟩,
    ⟨(by decide : ∀ a ∈ K₀, ∀ g, g * a * g⁻¹ ∈ K₀)⟩, fun e => ?_⟩
  have left : DihedralGroup.r 1 ∈ (N₀ : Set (DihedralGroup 4)) ∩ ((M₀ : Set _) * (K₀ : Set _)) :=
    ⟨by decide, .sr 0, by decide, .sr 1, by decide, by decide⟩
  obtain ⟨a, ha, b, hb, h⟩ := (e ▸ left :)
  exact (by decide : ∀ a, a ∈ N₀ ∧ a ∈ M₀ → ∀ b, b ∈ N₀ ∧ b ∈ K₀ → a * b ≠ .r 1) a ha b hb h

/-- `grp.cosets.normal-lattice-modular.proof-apply-dedekind-law`.
Dedekind's law, with the products and intersections of normal subgroups read as joins and meets in
the lattice of normal subgroups. The remarks of the statement on permuting triples and on the failure
of distributivity in `D₄` are included. -/
theorem normal_lattice_modular :
    -- the identity of sets, for any subgroups with `N ≤ L`, in particular for normal ones
    (∀ N M L : Subgroup G, N ≤ L →
      (N : Set G) * ((M ⊓ L : Subgroup G) : Set G) = ((N : Set G) * M) ∩ L) ∧
    -- meets and joins of normal subgroups are intersections and products
    (∀ N M : NormalSubgroups G, ∃ D J : NormalSubgroups G,
      (D.1 : Set G) = (N.1 : Set G) ∩ M.1 ∧ (J.1 : Set G) = (N.1 : Set G) * M.1 ∧
      IsGLB {N, M} D ∧ IsLUB {N, M} J) ∧
    -- the modular law for the meets and joins in the lattice of normal subgroups
    (∀ N M L ML NML NM R : NormalSubgroups G, N ≤ L →
      IsGLB {M, L} ML → IsLUB {N, ML} NML → IsLUB {N, M} NM → IsGLB {NM, L} R → NML = R) ∧
    -- the modular law in the lattice of all subgroups, when `M` permutes with `N ≤ L`
    (∀ N M L : Subgroup G, N ≤ L → (N : Set G) * M = (M : Set G) * N →
      ((N ⊔ M : Subgroup G) : Set G) = (N : Set G) * M ∧
      ((N ⊔ (M ⊓ L) : Subgroup G) : Set G) = (N : Set G) * ((M ⊓ L : Subgroup G) : Set G) ∧
      N ⊔ (M ⊓ L) = (N ⊔ M) ⊓ L) ∧
    (∃ N M K : Subgroup (DihedralGroup 4), N.Normal ∧ M.Normal ∧ K.Normal ∧
      (N : Set (DihedralGroup 4)) ∩ ((M : Set (DihedralGroup 4)) * K) ≠
        ((N ⊓ M : Subgroup (DihedralGroup 4)) : Set (DihedralGroup 4)) *
          ((N ⊓ K : Subgroup (DihedralGroup 4)) : Set (DihedralGroup 4))) := by
  have bounds : ∀ N M : NormalSubgroups G, ∃ D J : NormalSubgroups G,
      (D.1 : Set G) = (N.1 : Set G) ∩ M.1 ∧ (J.1 : Set G) = (N.1 : Set G) * M.1 ∧
      IsGLB {N, M} D ∧ IsLUB {N, M} J := by
    intro N M
    have hD : (N.1 ⊓ M.1).Normal :=
      ⟨fun x hx g => ⟨N.2.conj_mem x hx.1 g, M.2.conj_mem x hx.2 g⟩⟩
    obtain ⟨-, coe, hJ⟩ := product_normal N.1 M.1 N.2 M.2
    refine ⟨⟨_, hD⟩, ⟨_, hJ⟩, rfl, coe, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro K (rfl | rfl)
      exacts [inf_le_left (a := K.1), inf_le_right (b := K.1)]
    · exact fun K hK => Subtype.coe_le_coe.mp
        (le_inf (Subtype.coe_le_coe.mpr (hK (Or.inl rfl))) (Subtype.coe_le_coe.mpr (hK (Or.inr rfl))))
    · rintro K (rfl | rfl)
      exacts [le_sup_left (a := K.1), le_sup_right (b := K.1)]
    · exact fun K hK => sup_le (c := K.1) (hK (Or.inl rfl)) (hK (Or.inr rfl))
  refine ⟨dedekind, bounds, ?_, ?_, not_distributive⟩
  · intro N M L ML NML NM R hNL h1 h2 h3 h4
    obtain ⟨D₁, _, c1, -, g1, -⟩ := bounds M L
    obtain rfl := h1.unique g1
    obtain ⟨_, J₂, -, c2, -, g2⟩ := bounds N ML
    obtain rfl := h2.unique g2
    obtain ⟨_, J₃, -, c3, -, g3⟩ := bounds N M
    obtain rfl := h3.unique g3
    obtain ⟨D₄, _, c4, -, g4, -⟩ := bounds NM L
    obtain rfl := h4.unique g4
    apply Subtype.ext
    apply SetLike.coe_injective
    have law := dedekind N.1 M.1 L.1 hNL
    rw [coe_inf, ← c1] at law
    rw [c2, law, c4, c3]
  · intro N M L hNL permute
    have join : ∀ A B : Subgroup G, (A : Set G) * B = (B : Set G) * A →
        ((A ⊔ B : Subgroup G) : Set G) = (A : Set G) * B := by
      intro A B swap
      have h := (joinOfPermutingFamily (fun b : Bool => cond b A B) (by
        rintro (_ | _) (_ | _)
        exacts [rfl, swap.symm, swap, rfl])).2.2.2 [true, false] (by rintro (_ | _) <;> simp)
      simpa only [iSup_bool_eq, Bool.cond_true, Bool.cond_false, familySetProduct, mul_one] using h
    have law := dedekind N M L hNL
    have big := join N M permute
    -- `N(M ∩ L) = NM ∩ L` is a subgroup, so it is its own set of inverses `(M ∩ L)N`
    have small : (N : Set G) * ((M ⊓ L : Subgroup G) : Set G) =
        ((M ⊓ L : Subgroup G) : Set G) * N := by
      have sub : (N : Set G) * ((M ⊓ L : Subgroup G) : Set G) =
          (((N ⊔ M) ⊓ L : Subgroup G) : Set G) := by rw [law, coe_inf, big]
      have := congrArg (·⁻¹) sub
      simp only [mul_inv_rev, inv_coe_set] at this
      rw [sub, this]
    have join' := join N (M ⊓ L) small
    refine ⟨big, join', SetLike.coe_injective ?_⟩
    rw [join', law, coe_inf, big]

end Arche.Lessons.GroupProofs.Cosets.NormalIntersectionsAndJoins
