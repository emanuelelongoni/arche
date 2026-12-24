import Arche.Lessons.IntegerMatrices.Ends
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Groups with two ends (`grp.geometric.two-ends`). -/

namespace Arche.Lessons.IntegerMatrices.TwoEnds

open Components Ends Pointwise
open scoped Classical

variable {G : Type*} [Group G]

/-- `A ∼ B`: the sets differ in finitely many elements. -/
def Sim (A B : Set G) : Prop := {x | ¬ (x ∈ A ↔ x ∈ B)}.Finite

omit [Group G] in
lemma Sim.symm {A B : Set G} (h : Sim A B) : Sim B A := h.subset fun _ hx e => hx e.symm

omit [Group G] in
lemma Sim.trans {A B C : Set G} (h : Sim A B) (h' : Sim B C) : Sim A C :=
  (Set.Finite.union h h').subset fun x hx => by
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
    exact hx (hn.1.trans hn.2)

lemma Sim.smul {A B : Set G} (g : G) (h : Sim A B) : Sim (g • A) (g • B) := by
  refine (h.preimage (mul_right_injective g⁻¹).injOn).subset fun x hx e => hx ?_
  rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_smul_set_iff_inv_smul_mem]
  exact e

omit [Group G] in
/-- If `B ∼ A`, an infinite part of `A` is not disjoint from `B`. -/
lemma Sim.meets {A B C : Set G} (h : Sim B A) (hC : C.Infinite) (hCA : C ⊆ A) :
    ∃ x ∈ C, x ∈ B := by
  by_contra! hn
  exact hC (h.subset fun x hx e => hn x hx (e.mpr (hCA hx)))

lemma zmod_two (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

/-- The situation after **Step 1**: a finite connected set `K ≠ ∅` such that the graph without `K` has
exactly two components `A` and `A'`, and both are infinite. -/
structure Halves (S : Finset G) (K A A' : Set G) : Prop where
  finite : K.Finite
  nonempty : K.Nonempty
  conn : Conn (cayley S) K
  left : IsComp (cayley S) K A
  right : IsComp (cayley S) K A'
  left_inf : A.Infinite
  right_inf : A'.Infinite
  disj : ∀ x ∈ A, x ∉ A'
  only : ∀ C, IsComp (cayley S) K C → C = A ∨ C = A'

lemma step1 {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤) (h2 : ends G = 2) :
    ∃ K A A', Halves S K A A' := by
  obtain ⟨K, hK, hne, hc, hi, hcard⟩ := good_set hS (k := 2) (by exact_mod_cast h2)
  obtain ⟨A, A', hAA, hs⟩ := Set.encard_eq_two.mp (by exact_mod_cast hcard)
  have hA : A ∈ Inf (cayley S) K := hs ▸ Or.inl rfl
  have hA' : A' ∈ Inf (cayley S) K := hs ▸ Or.inr rfl
  refine ⟨K, A, A', hK, hne, hc, hA.1, hA'.1, hA.2, hA'.2,
    fun x h h' => hAA (hA.1.eq hA'.1 ⟨x, h, h'⟩), fun C hC => ?_⟩
  have : C ∈ Inf (cayley S) K := ⟨hC, hi C hC⟩
  rw [hs] at this; exact this

namespace Halves
variable {S : Finset G} {K A A' : Set G} (h : Halves S K A A')
include h

lemma cases (x : G) : x ∈ K ∨ x ∈ A ∨ x ∈ A' := by
  by_cases hx : x ∈ K
  · exact Or.inl hx
  · obtain ⟨C, hC, hxC⟩ := cover (X := cayley S) hx
    rcases h.only C hC with rfl | rfl
    · exact Or.inr (Or.inl hxC)
    · exact Or.inr (Or.inr hxC)

lemma symm : Halves S K A' A :=
  ⟨h.finite, h.nonempty, h.conn, h.right, h.left, h.right_inf, h.left_inf,
    fun x h1 h2 => h.disj x h2 h1, fun C hC => (h.only C hC).symm⟩

/-- **Step 2**, first part. Up to finite sets the almost invariant sets are `∅`, `A`, `A'` and `G`. So
an almost invariant set `B` that is infinite with an infinite complement is `∼ A` or `∼ A'`. -/
lemma classify (hS : Subgroup.closure (S : Set G) = ⊤) (h2 : ends G = 2) {B : Set G}
    (hB : ind B ∈ almostInvariant G) (hi : B.Infinite) (hic : Bᶜ.Infinite) :
    Sim B A ∨ Sim B A' := by
  have hrank : Module.rank (ZMod 2) (EndSpace G) = 2 := by
    have : Cardinal.toENat (Module.rank (ZMod 2) (EndSpace G)) = ((2 : ℕ) : ℕ∞) := h2
    exact Cardinal.toENat_eq_natCast.mp this
  have hfr : Module.finrank (ZMod 2) (EndSpace G) = 2 := Module.finrank_eq_of_rank_eq hrank
  have : FiniteDimensional (ZMod 2) (EndSpace G) := Module.finite_of_finrank_pos (by omega)
  have hset : Inf (cayley S) K = {A, A'} := by
    ext C
    constructor
    · exact fun hC => h.only C hC.1
    · rintro (rfl | rfl)
      · exact ⟨h.left, h.left_inf⟩
      · exact ⟨h.right, h.right_inf⟩
  have hAA : A ≠ A' := fun e => by
    obtain ⟨x, hx⟩ := h.left.nonempty; exact h.disj x hx (e ▸ hx)
  have hcard : (Inf (cayley S) K).ncard = 2 := by rw [hset, Set.ncard_pair hAA]
  have : Finite (Inf (cayley S) K) := by rw [hset]; exact Set.toFinite _
  let _ := Fintype.ofFinite (Inf (cayley S) K)
  have hsp := (independent hS h.finite).span_eq_top_of_card_eq_finrank' (by
    rw [hfr, ← Nat.card_eq_fintype_card]; exact hcard)
  have hm : cls ⟨ind B, hB⟩ ∈ Submodule.span (ZMod 2) (Set.range (compClass hS h.finite)) := by
    rw [hsp]; trivial
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hm
  have h0 : cls ((⟨ind B, hB⟩ : almostInvariant G) - ∑ C, a C •
      (⟨ind C.1, comp_invariant hS h.finite C.2.1⟩ : almostInvariant G)) = 0 := by
    change ((finiteSets G).submoduleOf (almostInvariant G)).mkQ _ = 0
    rw [map_sub, map_sum, sub_eq_zero]
    exact ha.symm
  have hF := cls_zero.mp h0
  -- `B` is constant on `A` and on `A'`, up to finitely many elements
  have val : ∀ C : Inf (cayley S) K, {x | x ∈ C.1 ∧ ind B x ≠ a C}.Finite := by
    intro C
    refine hF.subset fun x hx e => hx.2 ?_
    rw [Submodule.coe_sub, Pi.sub_apply, sub_eq_zero] at e
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply] at e
    rw [e, Finset.sum_eq_single C]
    · simp [ind, hx.1]
    · intro D _ hD
      have : x ∉ D.1 := fun hxD => hD (Subtype.ext (D.2.1.eq C.2.1 ⟨x, hxD, hx.1⟩))
      simp [ind, this]
    · simp
  have h1 := val ⟨A, h.left, h.left_inf⟩
  have h1' := val ⟨A', h.right, h.right_inf⟩
  have hfin := (h.finite.union h1).union h1'
  have ind1 : ∀ x, ind B x = 1 ↔ x ∈ B := fun x => by by_cases hx : x ∈ B <;> simp [ind, hx]
  have ind0 : ∀ x, ind B x = 0 ↔ x ∉ B := fun x => by by_cases hx : x ∈ B <;> simp [ind, hx]
  rcases zmod_two (a ⟨A, h.left, h.left_inf⟩) with e | e <;>
    rcases zmod_two (a ⟨A', h.right, h.right_inf⟩) with e' | e' <;>
    simp only [e, e', ne_eq, ind1, ind0, not_not] at hfin
  · refine absurd (hfin.subset fun x hx => ?_) hi
    rcases h.cases x with hx' | hx' | hx'
    · exact Or.inl (Or.inl hx')
    · exact Or.inl (Or.inr ⟨hx', hx⟩)
    · exact Or.inr ⟨hx', hx⟩
  · refine Or.inr (hfin.subset fun x hx => ?_)
    rcases h.cases x with hx' | hx' | hx'
    · exact Or.inl (Or.inl hx')
    · refine Or.inl (Or.inr ⟨hx', ?_⟩)
      by_contra hB'; exact hx ⟨fun q => absurd q hB', fun q => absurd q (h.disj x hx')⟩
    · exact Or.inr ⟨hx', fun hB' => hx ⟨fun _ => hx', fun _ => hB'⟩⟩
  · refine Or.inl (hfin.subset fun x hx => ?_)
    rcases h.cases x with hx' | hx' | hx'
    · exact Or.inl (Or.inl hx')
    · exact Or.inl (Or.inr ⟨hx', fun hB' => hx ⟨fun _ => hx', fun _ => hB'⟩⟩)
    · refine Or.inr ⟨hx', ?_⟩
      by_contra hB'
      exact hx ⟨fun q => absurd q hB', fun q => absurd hx' (h.disj x q)⟩
  · refine absurd (hfin.subset fun x hx => ?_) hic
    rcases h.cases x with hx' | hx' | hx'
    · exact Or.inl (Or.inl hx')
    · exact Or.inl (Or.inr ⟨hx', hx⟩)
    · exact Or.inr ⟨hx', hx⟩

/-- For `h ∈ G` we have `hA ∼ A` or `hA ∼ A'`. -/
lemma translate (hS : Subgroup.closure (S : Set G) = ⊤) (h2 : ends G = 2) (g : G) :
    Sim (g • A) A ∨ Sim (g • A) A' := by
  refine h.classify hS h2 (comp_invariant hS h.finite.smul_set (comp_smul g h.left))
    (infinite_smul g h.left_inf) ((infinite_smul g h.right_inf).mono ?_)
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
  exact h.disj y hy (mul_left_cancel e ▸ hx)

/-- The components of the graph without `gK` are `gA` and `gA'`. -/
lemma only_smul (g : G) {C : Set G} (hC : IsComp (cayley S) (g • K) C) :
    C = g • A ∨ C = g • A' := by
  have := h.only (g⁻¹ • C) (by simpa using comp_smul g⁻¹ hC)
  rwa [inv_smul_eq_iff, inv_smul_eq_iff] at this

/-- `K ∪ A` is connected, because `A` has a vertex with a neighbour in `K`. -/
lemma conn_union (hS : Subgroup.closure (S : Set G) = ⊤) : Conn (cayley S) (K ∪ A) := by
  obtain ⟨a, ha, b, hb, hab⟩ := h.left.neighbour (connected hS) h.nonempty
  intro Q hQ hcl
  have hKQ : ∀ x ∈ K, x ∈ Q → K ⊆ Q := fun x hx hxQ => h.conn Q ⟨x, hx, hxQ⟩
    fun a ha b hb => hcl a (Or.inl ha) b (Or.inl hb)
  have hAQ : ∀ x ∈ A, x ∈ Q → A ⊆ Q := fun x hx hxQ => h.left.conn Q ⟨x, hx, hxQ⟩
    fun a ha b hb => hcl a (Or.inr ha) b (Or.inr hb)
  have hK : K ⊆ Q := by
    obtain ⟨x, hx | hx, hxQ⟩ := hQ
    · exact hKQ x hx hxQ
    · exact hKQ b hb (hcl a (Or.inr ha) b (Or.inl hb) hab (hAQ x hx hxQ ha))
  exact Set.union_subset hK (hAQ a ha (hcl b (Or.inl hb) a (Or.inr ha) hab.symm (hK hb)))

/-- If `gA ∼ A` and `gK` lies in `A'`, then `K ∪ A ⊆ gA`. -/
lemma swallow (hS : Subgroup.closure (S : Set G) = ⊤) {g : G} (hg : Sim (g • A) A)
    (hK : g • K ⊆ A') : K ∪ A ⊆ g • A := by
  obtain ⟨C, hC, hsub⟩ := inside (h.conn_union hS) (h.nonempty.mono Set.subset_union_left)
    (K := g • K) (by
      rintro x (hx | hx) hxg
      · exact h.right.disj x (hK hxg) hx
      · exact h.disj x hx (hK hxg))
  rcases h.only_smul g hC with rfl | rfl
  · exact hsub
  · obtain ⟨_, hx, ⟨y, hy, rfl⟩⟩ := hg.meets h.left_inf subset_rfl
    obtain ⟨z, hz, e⟩ := hsub (Or.inr hx)
    exact absurd (mul_left_cancel e ▸ hz) (h.disj y hy)

/-- **Step 2.** There is `g ∈ G` with `gK ∪ gA ⊆ A` and `gA ∼ A`. -/
lemma step2 (hS : Subgroup.closure (S : Set G) = ⊤) (h2 : ends G = 2) :
    ∃ g : G, g • K ⊆ A ∧ g • A ⊆ A ∧ Sim (g • A) A := by
  -- the subgroup of all `h` with `hA ∼ A`
  let H : Subgroup G :=
    { carrier := {g | Sim (g • A) A}
      one_mem' := by simp [Sim]
      mul_mem' := fun {a b} ha hb => by
        have := (Sim.smul a hb).trans ha
        rwa [smul_smul] at this
      inv_mem' := fun {a} ha => by simpa using (Sim.smul a⁻¹ ha).symm }
  have hH : (H : Set G).Infinite := by
    intro hf
    have hG : (Set.univ : Set G).Infinite := h.left_inf.mono (Set.subset_univ _)
    obtain ⟨a, -, ha⟩ := hG.exists_notMem_finite hf
    have ha' : Sim (a • A) A' := (h.translate hS h2 a).resolve_left ha
    refine hG ((hf.union (hf.image (a * ·))).subset fun b _ => ?_)
    by_cases hb : b ∈ H
    · exact Or.inl hb
    · have hb' : Sim (b • A) A' := (h.translate hS h2 b).resolve_left hb
      refine Or.inr ⟨a⁻¹ * b, ?_, mul_inv_cancel_left a b⟩
      change Sim ((a⁻¹ * b) • A) A
      have := Sim.smul a⁻¹ (hb'.trans ha'.symm)
      rwa [smul_smul, inv_smul_smul] at this
  obtain ⟨g, hg, hgK⟩ := move h.finite hH
  have hg : Sim (g • A) A := hg
  obtain ⟨C, hC, hsub⟩ := inside (K := K) (conn_smul g h.conn) h.nonempty.smul_set (by
    rintro _ ⟨x, hx, rfl⟩; exact hgK x hx)
  rcases h.only C hC with rfl | rfl
  · -- `gK ⊆ A`: then `K ∪ A' ⊆ gA'`, and we take complements
    have hg' : Sim (g • A') A' := by
      rcases h.symm.translate hS h2 g with h1 | h1
      · exact h1
      · obtain ⟨_, ⟨y, hy, rfl⟩, ⟨z, hz, e⟩⟩ :=
          (hg.trans h1.symm).symm.symm.meets (infinite_smul g h.right_inf) subset_rfl
        exact absurd (mul_left_cancel e ▸ hz) (fun q => h.disj y q hy)
    have hs := h.symm.swallow hS hg' hsub
    refine ⟨g, hsub, ?_, hg⟩
    rintro _ ⟨y, hy, rfl⟩
    rcases h.cases (g * y) with hx | hx | hx
    · obtain ⟨z, hz, e⟩ := hs (Or.inl hx)
      exact absurd (mul_left_cancel e ▸ hz) (h.disj y hy)
    · exact hx
    · obtain ⟨z, hz, e⟩ := hs (Or.inr hx)
      exact absurd (mul_left_cancel e ▸ hz) (h.disj y hy)
  · -- `gK ⊆ A'`: then `K ∪ A ⊆ gA`, and we take `g⁻¹`
    have hs := h.swallow hS hg hsub
    refine ⟨g⁻¹, ?_, ?_, H.inv_mem hg⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact Set.mem_smul_set_iff_inv_smul_mem.mp (hs (Or.inl hy))
    · rintro _ ⟨y, hy, rfl⟩
      exact Set.mem_smul_set_iff_inv_smul_mem.mp (hs (Or.inr hy))

end Halves

omit [Group G] in
/-- A path that begins in `C` and ends outside meets `L`, if all edges that leave `C` end in `L`. A
finite path cannot do this for infinitely many disjoint sets `L`. -/
lemma no_path {X : SimpleGraph G} (hX : X.Preconnected) (C L : ℕ → Set G)
    (he : ∀ n, ∀ x ∈ C n, ∀ y, X.Adj x y → y ∉ C n → y ∈ L n)
    (hd : ∀ m n, ∀ x ∈ L m, x ∈ L n → m = n) (x y : G) (hx : ∀ n, x ∈ C n) (hy : ∀ n, y ∉ C n) :
    False := by
  obtain ⟨w⟩ := hX x y
  have hm : ∀ n, ∃ v ∈ w.support, v ∈ L n := fun n => by
    obtain ⟨d, hdw, h1, h2⟩ := w.exists_boundary_dart (C n) (hx n) (hy n)
    exact ⟨d.snd, w.dart_snd_mem_support_of_mem_darts hdw, he n _ h1 _ d.adj h2⟩
  choose v hv hvL using hm
  have hinj : Function.Injective v := fun m n e => hd m n (v m) (hvL m) (e ▸ hvL n)
  exact Set.infinite_range_of_injective hinj
    ((List.finite_toSet w.support).subset (by rintro _ ⟨n, rfl⟩; exact hv n))

/-- **Step 3.** `g` has infinite order, and `⟨g⟩` has finite index. -/
lemma step3 {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤) {K A A' : Set G}
    (h : Halves S K A A') {g : G} (hgK : g • K ⊆ A) (hgA : g • A ⊆ A) (hs : Sim (g • A) A) :
    (∀ n : ℕ, 0 < n → g ^ n ≠ 1) ∧ (Subgroup.zpowers g).FiniteIndex := by
  have mem : ∀ (n : ℤ) (B : Set G) (x : G), x ∈ g ^ n • B ↔ g ^ (-n) * x ∈ B := fun n B x => by
    rw [Set.mem_smul_set_iff_inv_smul_mem, zpow_neg]; rfl
  have down : ∀ (n : ℕ) (x : G), x ∈ A → g ^ n * x ∈ A := by
    intro n
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih => intro x hx; rw [pow_succ, mul_assoc]; exact ih _ (hgA ⟨x, hx, rfl⟩)
  -- the sets `g ^ n A` decrease
  have anti : ∀ m n : ℤ, m ≤ n → g ^ n • A ⊆ g ^ m • A := by
    intro m n hmn x hx
    rw [mem] at hx ⊢
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hmn)
    have := down k _ hx
    rwa [← zpow_natCast, ← hk, ← mul_assoc, ← zpow_add, show n - m + -n = -m by ring] at this
  -- `D = A \ gA` is finite and contains `gK ≠ ∅`
  have hD : (A \ g • A).Finite := hs.subset fun x hx e => hx.2 (e.mpr hx.1)
  obtain ⟨k₀, hk₀⟩ := h.nonempty
  have hD0 : g * k₀ ∈ A \ g • A := by
    refine ⟨hgK ⟨k₀, hk₀, rfl⟩, ?_⟩
    rintro ⟨y, hy, e⟩
    exact h.left.disj y hy (mul_left_cancel e ▸ hk₀)
  refine ⟨fun n hn hgn => ?_, ?_⟩
  · refine hD0.2 ?_
    have h1 := anti 1 n (by exact_mod_cast hn)
    rw [zpow_natCast, hgn, one_smul, zpow_one] at h1
    exact h1 hD0.1
  -- the sets `g ^ n K` are pairwise disjoint
  have lt : ∀ m n : ℤ, m < n → ∀ x ∈ g ^ m • K, x ∉ g ^ n • K := by
    intro m n hmn x hx hx'
    have h1 : x ∈ g ^ (n - 1) • A := by
      rw [mem] at hx' ⊢
      have := hgK ⟨_, hx', rfl⟩
      change g * _ ∈ A at this
      rwa [← mul_assoc, ← zpow_one_add, show 1 + -n = -(n - 1) by ring] at this
    have h2 := anti m (n - 1) (by omega) h1
    rw [mem] at hx h2
    exact h.left.disj _ h2 hx
  have disj : ∀ m n : ℤ, ∀ x ∈ g ^ m • K, x ∈ g ^ n • K → m = n := by
    intro m n x hx hx'
    rcases lt_trichotomy m n with q | q | q
    · exact absurd hx' (lt m n q x hx)
    · exact q
    · exact absurd hx (lt n m q x hx')
  have edge : ∀ n : ℤ, ∀ x ∈ g ^ n • A, ∀ y, (cayley S).Adj x y → y ∉ g ^ n • A → y ∈ g ^ n • K :=
    fun n => (comp_smul (g ^ n) h.left).edge
  have hX := connected hS
  have ex1 : ∀ x, ∃ n : ℕ, x ∉ g ^ (n : ℤ) • A := by
    intro x
    by_contra! hx
    refine no_path hX (fun n : ℕ => g ^ (n : ℤ) • A) (fun n => g ^ (n : ℤ) • K) (fun n => edge n)
      (fun m n x h1 h2 => by exact_mod_cast disj m n x h1 h2) x k₀ hx fun n hn => ?_
    have := anti 0 n (by positivity) hn
    rw [zpow_zero, one_smul] at this
    exact h.left.disj _ this hk₀
  obtain ⟨a₀, ha₀⟩ := h.left.nonempty
  have ex2 : ∀ x, ∃ n : ℕ, x ∈ g ^ (-(n : ℤ)) • A := by
    intro x
    by_contra! hx
    refine no_path hX (fun n : ℕ => g ^ (-(n : ℤ)) • A) (fun n => g ^ (-(n : ℤ)) • K)
      (fun n => edge _) (fun m n x h1 h2 => by have := disj _ _ x h1 h2; omega) a₀ x
      (fun n => ?_) hx
    exact anti _ 0 (by omega) (by simpa using ha₀)
  -- hence `G = ⟨g⟩ D`
  have cov : ∀ x, ∃ n : ℤ, ∃ d ∈ A \ g • A, x = g ^ n * d := by
    intro x
    obtain ⟨m, hm⟩ := ex1 x
    obtain ⟨l, hl⟩ := ex2 x
    obtain ⟨n, hn, hmax⟩ := Int.exists_greatest_of_bdd (P := fun n => x ∈ g ^ n • A)
      ⟨m, fun z hz => by by_contra hc; exact hm (anti _ _ (by omega) hz)⟩ ⟨_, hl⟩
    refine ⟨n, g ^ (-n) * x, ⟨(mem _ _ _).mp hn, fun hc => ?_⟩, by simp⟩
    have : x ∈ g ^ (n + 1) • A := by
      rw [mem]
      rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, ← mul_assoc, ← zpow_neg_one,
        ← zpow_add] at hc
      rwa [show -(n + 1) = -1 + -n by ring]
    have := hmax _ this
    omega
  have : Finite (G ⧸ Subgroup.zpowers g) := by
    refine Set.finite_univ_iff.mp ((hD.image fun d => ((d⁻¹ : G) : G ⧸ Subgroup.zpowers g)).subset ?_)
    intro q _
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨n, d, hd, e⟩ := cov x⁻¹
    refine ⟨d, hd, QuotientGroup.eq.mpr ⟨-n, ?_⟩⟩
    have : x = (g ^ n * d)⁻¹ := by rw [← e, inv_inv]
    rw [this]; simp
  exact Subgroup.finiteIndex_of_finite_quotient

/-- **Step 4.** If the powers of `z` are different and `⟨z⟩` has finite index, then `e(G) = 2`. -/
theorem step4 (z : G) (hz : Function.Injective fun n : ℤ => z ^ n)
    [Finite (G ⧸ Subgroup.zpowers z)] : ends G = 2 := by
  -- `G` is the disjoint union of the cosets `⟨z⟩ y i`
  let y : G ⧸ Subgroup.zpowers z → G := fun q => q.out⁻¹
  have cov : ∀ x, ∃ (n : ℤ) (i : _), x = z ^ n * y i := by
    intro x
    have h1 : (Quotient.out ((x⁻¹ : G) : G ⧸ Subgroup.zpowers z))⁻¹ * x⁻¹ ∈ Subgroup.zpowers z :=
      QuotientGroup.eq.mp (Quotient.out_eq _)
    obtain ⟨n, hn⟩ := h1
    refine ⟨-n, (x⁻¹ : G), ?_⟩
    have hn : z ^ n = y (x⁻¹ : G) * x⁻¹ := hn
    rw [zpow_neg, hn]; simp
  have uniq : ∀ (m n : ℤ) i j, z ^ m * y i = z ^ n * y j → m = n ∧ i = j := by
    intro m n i j e
    have hij : i = j := by
      rw [← Quotient.out_eq i, ← Quotient.out_eq j]
      refine QuotientGroup.eq.mpr ⟨n - m, ?_⟩
      have : y i = z ^ (-m) * (z ^ n * y j) := by rw [← e]; simp
      change _ = y i * (Quotient.out j)
      rw [this, ← mul_assoc, ← zpow_add, mul_assoc, inv_mul_cancel, mul_one]
      congr 1; ring
    subst hij
    exact ⟨hz (mul_right_cancel e), rfl⟩
  have fin : ∀ T : Set G, (∀ i, {n : ℤ | z ^ n * y i ∈ T}.Finite) → T.Finite := by
    intro T hT
    refine (Set.finite_iUnion fun i => (hT i).image fun n => z ^ n * y i).subset fun x hx => ?_
    obtain ⟨n, i, rfl⟩ := cov x
    exact Set.mem_iUnion.mpr ⟨i, n, hx, rfl⟩
  -- the set `P`, the union of the `Z₊ y i`
  let P : Set G := {x | ∃ n : ℤ, 0 ≤ n ∧ ∃ i, x = z ^ n * y i}
  have memP : ∀ (n : ℤ) i, z ^ n * y i ∈ P ↔ 0 ≤ n := fun n i =>
    ⟨fun ⟨m, hm, j, e⟩ => (uniq _ _ _ _ e).1 ▸ hm, fun h => ⟨n, h, i, rfl⟩⟩
  have hP : ind P ∈ almostInvariant G := by
    intro g
    refine fin _ fun i => ?_
    obtain ⟨m, j, hm⟩ := cov (y i * g⁻¹)
    refine (Set.finite_Icc (-|m|) |m|).subset fun n hn => ?_
    have hn : ind P (z ^ n * y i) ≠ ind P (z ^ n * y i * g⁻¹) := hn
    rw [mul_assoc, hm, ← mul_assoc, ← zpow_add] at hn
    have := ind_ne hn
    rw [memP, memP] at this
    have h1 := neg_abs_le m
    have h2 := le_abs_self m
    rw [Set.mem_Icc]; omega
  have hU : ind (Set.univ : Set G) ∈ almostInvariant G := fun g => by simp [ind]
  obtain ⟨i₀⟩ : Nonempty (G ⧸ Subgroup.zpowers z) := inferInstance
  have inj : ∀ i, Function.Injective fun n : ℤ => z ^ n * y i := fun i m n e => (uniq _ _ _ _ e).1
  let v : Fin 2 → EndSpace G := ![cls ⟨ind P, hP⟩, cls ⟨ind Set.univ, hU⟩]
  -- `P` and `G` are independent modulo finite sets
  have li : LinearIndependent (ZMod 2) v := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h0 : cls (a • (⟨ind P, hP⟩ : almostInvariant G) + b • ⟨ind Set.univ, hU⟩) = 0 := hab
    have hF := (cls_zero.mp h0).preimage (inj i₀).injOn
    have val : ∀ n : ℤ, z ^ n * y i₀ ∈ {x | (a • (⟨ind P, hP⟩ : almostInvariant G) +
        b • ⟨ind Set.univ, hU⟩ : almostInvariant G).1 x ≠ 0} ↔ (if 0 ≤ n then a + b else b) ≠ 0 := by
      intro n
      have : (a • (⟨ind P, hP⟩ : almostInvariant G) + b • ⟨ind Set.univ, hU⟩ :
          almostInvariant G).1 (z ^ n * y i₀) =
          a * ind P (z ^ n * y i₀) + b * ind Set.univ (z ^ n * y i₀) := rfl
      rw [Set.mem_ofPred_eq, this]
      by_cases hn : 0 ≤ n <;> simp [ind, memP, hn]
    have hb : b = 0 := by
      by_contra hb
      refine Set.Iio_infinite (0 : ℤ) (hF.subset fun n hn => (val n).mpr ?_)
      rw [ite_eq_right (not_le.mpr hn)]; exact hb
    have hab' : a + b = 0 := by
      by_contra hb
      refine Set.Ici_infinite (0 : ℤ) (hF.subset fun n hn => (val n).mpr ?_)
      rw [ite_eq_left (Set.mem_Ici.mp hn)]; exact hb
    exact ⟨by simpa [hb] using hab', hb⟩
  -- each almost invariant set is a combination of `P` and `G`, up to a finite set
  have sp : ⊤ ≤ Submodule.span (ZMod 2) (Set.range v) := by
    rintro q -
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have shift : {n : ℤ | f.1 (z ^ n) ≠ f.1 (z ^ (n + 1))}.Finite := by
      refine ((f.2 z⁻¹).preimage hz.injOn).subset fun n hn => ?_
      change f.1 (z ^ n) ≠ f.1 (z ^ n * z⁻¹⁻¹)
      rwa [inv_inv, ← zpow_add_one]
    obtain ⟨N, hN⟩ : ∃ N : ℤ, ∀ n, f.1 (z ^ n) ≠ f.1 (z ^ (n + 1)) → -N < n ∧ n < N := by
      obtain ⟨u, hu⟩ := shift.bddAbove
      obtain ⟨l, hl⟩ := shift.bddBelow
      refine ⟨|u| + |l| + 1, fun n hn => ?_⟩
      have h1 := hu hn
      have h2 := hl hn
      have := le_abs_self u
      have := neg_abs_le l
      have := abs_nonneg u
      have := abs_nonneg l
      omega
    have up : ∀ n, N ≤ n → f.1 (z ^ n) = f.1 (z ^ N) := by
      intro n hn
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hn)
      obtain rfl : n = N + k := by omega
      clear hn hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← ih]; by_contra hc
        have := (hN (N + k) (fun e => hc (by rw [e]; push_cast; rw [add_assoc]))).2; omega
    have dn : ∀ n, n ≤ -N → f.1 (z ^ n) = f.1 (z ^ (-N)) := by
      intro n hn
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hn)
      obtain rfl : n = -N - k := by omega
      clear hn hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← ih]; by_contra hc
        have := (hN (-N - (k + 1 : ℕ)) (fun e => hc (by
          rw [e, show -N - ((k + 1 : ℕ) : ℤ) + 1 = -N - k by push_cast; ring]))).1; omega
    set a := f.1 (z ^ N)
    set b := f.1 (z ^ (-N))
    have h0 : cls (f - ((a - b) • (⟨ind P, hP⟩ : almostInvariant G) + b • ⟨ind Set.univ, hU⟩)) = 0 := by
      rw [cls_zero]
      refine fin _ fun i => ?_
      -- the part of `A` in `⟨z⟩ y i` is `B y i`, up to a finite set
      have hi : {n : ℤ | f.1 (z ^ n) ≠ f.1 (z ^ n * y i)}.Finite := by
        simpa using (f.2 (y i)⁻¹).preimage (f := fun n : ℤ => z ^ n) hz.injOn
      refine (hi.union (Set.finite_Icc (-|N|) |N|)).subset fun n hn => ?_
      by_contra hc
      rw [Set.mem_union, not_or, Set.mem_Icc] at hc
      obtain ⟨h1, h2⟩ := hc
      have h1 : f.1 (z ^ n) = f.1 (z ^ n * y i) := not_not.mp h1
      refine hn ?_
      have : (f - ((a - b) • (⟨ind P, hP⟩ : almostInvariant G) + b • ⟨ind Set.univ, hU⟩) :
          almostInvariant G).1 (z ^ n * y i) = f.1 (z ^ n * y i) -
          ((a - b) * ind P (z ^ n * y i) + b * ind Set.univ (z ^ n * y i)) := rfl
      rw [this, ← h1]
      have h3 := le_abs_self N
      have h4 := neg_abs_le N
      have h5 := abs_nonneg N
      by_cases hn0 : 0 ≤ n
      · rw [up n (by omega)]; simp [ind, memP, hn0, a]
      · rw [dn n (by omega)]; simp [ind, memP, hn0, b]
    have h1 : cls f = (a - b) • v 0 + b • v 1 := by
      have h2 : cls f - ((a - b) • v 0 + b • v 1) = 0 := h0
      exact sub_eq_zero.mp h2
    change cls f ∈ _
    rw [h1]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  rw [ends, rank_eq_card_basis (Module.Basis.mk li sp)]
  simp

/-- **`grp.geometric.two-ends.proof`.** A finitely generated group has exactly two ends if and only if
it has an infinite cyclic subgroup of finite index. -/
theorem twoEnds (hG : Group.FG G) :
    ends G = 2 ↔ ∃ Z : Subgroup G, IsCyclic Z ∧ Infinite Z ∧ Z.FiniteIndex := by
  constructor
  · intro h2
    obtain ⟨S₀, hS₀, hf⟩ := Group.fg_iff.mp hG
    obtain ⟨S, rfl⟩ : ∃ S : Finset G, (S : Set G) = S₀ := ⟨hf.toFinset, hf.coe_toFinset⟩
    have hS := hS₀
    obtain ⟨K, A, A', h⟩ := step1 hS h2
    obtain ⟨g, h1, h2, h3⟩ := h.step2 hS h2
    obtain ⟨h4, h5⟩ := step3 hS h h1 h2 h3
    refine ⟨Subgroup.zpowers g, inferInstance, ?_, h5⟩
    exact (infinite_zpowers.mpr (by
      rw [isOfFinOrder_iff_pow_eq_one]; push Not; exact fun n hn => h4 n hn))
  · rintro ⟨Z, hc, hi, hf⟩
    obtain ⟨z, rfl⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq Z).mp hc
    have : Finite (G ⧸ Subgroup.zpowers z) := Subgroup.finite_quotient_of_finiteIndex
    exact step4 z (injective_zpow_iff_not_isOfFinOrder.mpr
      (infinite_zpowers.mp hi))

/-- The infinite dihedral group has two ends. -/
theorem dihedral : ends (DihedralGroup 0) = 2 := by
  have hp : ∀ n : ℤ, (DihedralGroup.r 1 : DihedralGroup 0) ^ n = DihedralGroup.r n := by
    intro n; rw [DihedralGroup.r_zpow, one_mul]; rfl
  have hs : ∀ n : ZMod 0, DihedralGroup.r (-n) = (DihedralGroup.sr n)⁻¹ * DihedralGroup.sr 0 := by
    intro n; simp
  have : Finite (DihedralGroup 0 ⧸ Subgroup.zpowers (DihedralGroup.r 1 : DihedralGroup 0)) := by
    refine Set.finite_univ_iff.mp ((Set.toFinite {((1 : DihedralGroup 0) : DihedralGroup 0 ⧸ _),
      ((DihedralGroup.sr 0 : DihedralGroup 0) : _ ⧸ _)}).subset fun q _ => ?_)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rcases x with n | n <;> change ℤ at n
    · exact Or.inl (QuotientGroup.eq.mpr ⟨-n, by
        change (DihedralGroup.r 1 : DihedralGroup 0) ^ (-n : ℤ) = _
        rw [hp]; simp; rfl⟩)
    · exact Or.inr (QuotientGroup.eq.mpr ⟨-n, by
        change (DihedralGroup.r 1 : DihedralGroup 0) ^ (-n : ℤ) = _
        exact (hp _).trans (hs n)⟩)
  exact step4 (DihedralGroup.r 1 : DihedralGroup 0) fun m n e => by
    simp only [hp] at e; exact DihedralGroup.r.inj e

/-- The group `ℤ × F` with a finite group `F` has two ends. -/
theorem integers_times (F : Type*) [Group F] [Finite F] : ends (Multiplicative ℤ × F) = 2 := by
  let z : Multiplicative ℤ × F := (Multiplicative.ofAdd 1, 1)
  have hp : ∀ n : ℤ, z ^ n = (Multiplicative.ofAdd n, 1) := by
    intro n
    refine Prod.ext ?_ (one_zpow n)
    change (Multiplicative.ofAdd (1 : ℤ)) ^ n = _
    rw [← ofAdd_zsmul]; simp
  have : Finite ((Multiplicative ℤ × F) ⧸ Subgroup.zpowers z) := by
    refine Finite.of_surjective (fun f : F => ((((1 : Multiplicative ℤ), f) :
      Multiplicative ℤ × F) : _ ⧸ Subgroup.zpowers z)) fun q => ?_
    obtain ⟨⟨n, f⟩, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨f, QuotientGroup.eq.mpr ⟨n.toAdd, by
      change z ^ (n.toAdd) = _
      rw [hp]; simp⟩⟩
  exact step4 z fun m n e => by
    simp only [hp, Prod.mk.injEq, and_true] at e; exact Multiplicative.ofAdd.injective e

end Arche.Lessons.IntegerMatrices.TwoEnds
