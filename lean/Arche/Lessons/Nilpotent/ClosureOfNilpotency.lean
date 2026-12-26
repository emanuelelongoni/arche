import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic

/-!
# Subgroups, quotients and finite products of nilpotent groups

Two routes: through the lower central series, and by carrying any central series across.
-/

namespace Arche.Lessons.Nilpotent.ClosureOfNilpotency

open Subgroup
open scoped commutatorElement

/-- The closure theorem for a group `G`: subgroups, quotients and homomorphic images are nilpotent
of class at most that of `G`, and a product of finitely many nilpotent groups is nilpotent, its
class being the maximum of the classes (`0` for the empty product). -/
def ClosureTheorem.{u, v, w} : Prop :=
  (∀ (G : Type u) [Group G] [Group.IsNilpotent G],
    (∀ H : Subgroup G, Group.IsNilpotent H ∧ Group.nilpotencyClass H ≤ Group.nilpotencyClass G) ∧
    (∀ (N : Subgroup G) [N.Normal],
      Group.IsNilpotent (G ⧸ N) ∧ Group.nilpotencyClass (G ⧸ N) ≤ Group.nilpotencyClass G) ∧
    ∀ (Q : Type v) [Group Q] (f : G →* Q),
      Group.IsNilpotent f.range ∧ Group.nilpotencyClass f.range ≤ Group.nilpotencyClass G) ∧
  ∀ (k : ℕ) (K : Fin k → Type w) [∀ j, Group (K j)] [∀ j, Group.IsNilpotent (K j)],
    Group.IsNilpotent (∀ j, K j) ∧
      Group.nilpotencyClass (∀ j, K j) = Finset.univ.sup fun j => Group.nilpotencyClass (K j)

/-! ### The lower central series -/

section Lower

variable {G : Type*} [Group G]

/-- `γ_{n+1}(G) = 1` gives nilpotency of class at most `n`. -/
theorem of_lower_eq_bot {n : ℕ} (h : (⊤ : Subgroup G).lowerCentralSeries n = ⊥) :
    Group.IsNilpotent G ∧ Group.nilpotencyClass G ≤ n := by
  have hn : Group.IsNilpotent G := nilpotent_iff_lowerCentralSeries.2 ⟨n, h⟩
  exact ⟨hn, lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.1 h⟩

/-- `γ_{n+1}(H) ≤ γ_{n+1}(G)`, by induction on the generators. -/
theorem lower_subgroup_le (H : Subgroup G) (n : ℕ) :
    ((⊤ : Subgroup H).lowerCentralSeries n).map H.subtype ≤
      (⊤ : Subgroup G).lowerCentralSeries n := by
  induction n with
  | zero => exact le_top
  | succ n ih =>
    rw [map_le_iff_le_comap, lowerCentralSeries_succ, commutator_le]
    intro a ha b _
    exact commutator_mem_commutator (ih ⟨a, ha, rfl⟩) (mem_top (b : G))

/-- The lower series of the image of a surjection is the image of the lower series. -/
theorem lower_of_surjective {Q : Type*} [Group Q] (f : G →* Q) (hf : Function.Surjective f)
    (n : ℕ) : ((⊤ : Subgroup G).lowerCentralSeries n).map f =
      (⊤ : Subgroup Q).lowerCentralSeries n := by
  rw [map_lowerCentralSeries, map_top_of_surjective f hf]

theorem lower_image [Group.IsNilpotent G] {Q : Type*} [Group Q] (f : G →* Q)
    (hf : Function.Surjective f) :
    Group.IsNilpotent Q ∧ Group.nilpotencyClass Q ≤ Group.nilpotencyClass G :=
  of_lower_eq_bot (by
    rw [← lower_of_surjective f hf, lowerCentralSeries_nilpotencyClass, Subgroup.map_bot])

end Lower

/-- `γ_{n+1}(K₁ × ⋯ × K_k)` consists of the elements with every coordinate in `γ_{n+1}(K_j)`: by
induction on the number of factors from the case of two factors. -/
theorem lower_product (n : ℕ) : ∀ (k : ℕ) (K : Fin k → Type*) [∀ j, Group (K j)] (x : ∀ j, K j),
    x ∈ (⊤ : Subgroup (∀ j, K j)).lowerCentralSeries n ↔
      ∀ j, x j ∈ (⊤ : Subgroup (K j)).lowerCentralSeries n := by
  intro k
  induction k with
  | zero =>
    intro K _ x
    exact ⟨fun _ j => j.elim0, fun _ => by rw [Subsingleton.elim x 1]; exact one_mem _⟩
  | succ k ih =>
    intro K _ x
    -- the last factor split off
    let e : (∀ j, K j) ≃* (∀ j : Fin k, K j.castSucc) × K (Fin.last k) :=
      { toFun := fun x => (fun j => x j.castSucc, x (Fin.last k))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun x => Fin.snoc_init_self x
        right_inv := fun p => by simp
        map_mul' := fun _ _ => rfl }
    rw [← mem_map_iff_mem e.injective (f := e.toMonoidHom),
      lower_of_surjective e.toMonoidHom e.surjective, ← top_prod_top, lowerCentralSeries_prod,
      mem_prod, Fin.forall_fin_succ']
    exact and_congr (ih (fun j => K j.castSucc) fun j => x j.castSucc) Iff.rfl

/-- Certifies `grp.nilpotent.closure-properties.proof-lower-series-is-functorial`. -/
theorem lower_series_is_functorial : ClosureTheorem := by
  refine ⟨fun G _ _ => ⟨fun H => ?_, fun N _ => ?_, fun Q _ f => ?_⟩, fun k K _ _ => ?_⟩
  · refine of_lower_eq_bot ?_
    have h := lower_subgroup_le H (Group.nilpotencyClass G)
    rwa [lowerCentralSeries_nilpotencyClass, le_bot_iff,
      map_eq_bot_iff_of_injective _ H.subtype_injective] at h
  · exact lower_image (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
  · exact lower_image f.rangeRestrict f.rangeRestrict_surjective
  · -- a term is trivial exactly when it is trivial in every factor
    have key (n : ℕ) : (⊤ : Subgroup (∀ j, K j)).lowerCentralSeries n = ⊥ ↔
        ∀ j, Group.nilpotencyClass (K j) ≤ n := by
      simp only [← lowerCentralSeries_eq_bot_iff_nilpotencyClass_le, eq_bot_iff_forall]
      simp only [lower_product]
      constructor
      · intro h j y hy
        have := congrFun (h (Pi.mulSingle j y) fun i => ?_) j
        · simpa using this
        · rcases eq_or_ne i j with rfl | hij
          · simpa using hy
          · rw [Pi.mulSingle_eq_of_ne hij]; exact one_mem _
      · exact fun h x hx => funext fun j => h j _ (hx j)
    have top := of_lower_eq_bot ((key _).2 fun j =>
      Finset.le_sup (f := fun j => Group.nilpotencyClass (K j)) (Finset.mem_univ j))
    refine ⟨top.1, le_antisymm top.2 (Finset.sup_le fun j _ => ?_)⟩
    have := top.1
    exact (key _).1 lowerCentralSeries_nilpotencyClass j

/-! ### Carrying a central series across -/

section Series

variable {G : Type*} [Group G]

/-- A central series of length `n`: a chain `1 = G_0 ≤ ⋯ ≤ G_n = G` with `[G_{i+1}, G] ≤ G_i`. The
terms with index above `n` play no part. -/
structure CentralSeries (G : Type*) [Group G] (n : ℕ) (S : ℕ → Subgroup G) : Prop where
  bottom : S 0 = ⊥
  top : S n = ⊤
  mono : ∀ i < n, S i ≤ S (i + 1)
  central : ∀ i < n, ⁅S (i + 1), (⊤ : Subgroup G)⁆ ≤ S i

/-- A nilpotent group has a central series whose length is its class. -/
theorem exists_centralSeries (G : Type*) [Group G] [Group.IsNilpotent G] :
    ∃ S, CentralSeries G (Group.nilpotencyClass G) S :=
  ⟨upperCentralSeries G, rfl, upperCentralSeries_nilpotencyClass,
    fun i _ => upperCentralSeries_mono G i.le_succ,
    fun i _ => commutator_upperCentralSeries_top_le G i⟩

/-- The class is at most the length of any central series. -/
theorem CentralSeries.bound {n : ℕ} {S : ℕ → Subgroup G} (h : CentralSeries G n S) :
    Group.IsNilpotent G ∧ Group.nilpotencyClass G ≤ n := by
  have below (i : ℕ) (hi : i ≤ n) : S i ≤ upperCentralSeries G i := by
    induction i with
    | zero => rw [h.bottom]; exact bot_le
    | succ i ih =>
      intro x hx
      rw [mem_upperCentralSeries_succ_iff]
      exact fun y => ih (by omega) (h.central i hi (commutator_mem_commutator hx (mem_top y)))
  have htop : upperCentralSeries G n = ⊤ := top_le_iff.1 (h.top ▸ below n le_rfl)
  have hn : Group.IsNilpotent G := ⟨⟨n, htop⟩⟩
  exact ⟨hn, upperCentralSeries_eq_top_iff_nilpotencyClass_le.1 htop⟩

/-- Part 1: intersect with a subgroup. -/
theorem CentralSeries.inter {n : ℕ} {S : ℕ → Subgroup G} (h : CentralSeries G n S)
    (H : Subgroup G) : CentralSeries H n fun i => (S i).subgroupOf H where
  bottom := by rw [h.bottom, bot_subgroupOf]
  top := by rw [h.top, top_subgroupOf]
  mono i hi := subgroupOf_mono H (h.mono i hi)
  central i hi := by
    rw [commutator_le]
    intro x hx g _
    exact h.central i hi (commutator_mem_commutator hx (mem_top (g : G)))

/-- Part 2: take images. -/
theorem CentralSeries.image {n : ℕ} {S : ℕ → Subgroup G} (h : CentralSeries G n S)
    {Q : Type*} [Group Q] (f : G →* Q) (hf : Function.Surjective f) :
    CentralSeries Q n fun i => (S i).map f where
  bottom := by rw [h.bottom, Subgroup.map_bot]
  top := by rw [h.top, map_top_of_surjective f hf]
  mono i hi := map_mono (h.mono i hi)
  central i hi := by
    rw [commutator_le]
    rintro _ ⟨x, hx, rfl⟩ q _
    obtain ⟨g, rfl⟩ := hf q
    exact ⟨⁅x, g⁆, h.central i hi (commutator_mem_commutator hx (mem_top g)),
      map_commutatorElement f x g⟩

/-- Lengthen a series by repeating the whole group at the top. -/
theorem CentralSeries.lengthen {n m : ℕ} {S : ℕ → Subgroup G} (h : CentralSeries G n S)
    (hm : n ≤ m) : CentralSeries G m fun i => if i ≤ n then S i else ⊤ where
  bottom := by rw [ite_eq_left (Nat.zero_le n), h.bottom]
  top := by
    split_ifs with hmn
    · rw [le_antisymm hmn hm, h.top]
    · rfl
  mono i _ := by
    by_cases h1 : i + 1 ≤ n
    · rw [ite_eq_left h1, ite_eq_left (by omega)]; exact h.mono i h1
    · rw [ite_eq_right h1]; exact le_top
  central i _ := by
    by_cases h1 : i + 1 ≤ n
    · rw [ite_eq_left h1, ite_eq_left (by omega)]; exact h.central i h1
    · by_cases h2 : i ≤ n
      · obtain rfl : i = n := by omega
        rw [ite_eq_left h2, h.top]; exact le_top
      · rw [ite_eq_right h2]; exact le_top

/-- Part 3: multiply central series of one length together, for any number of factors. -/
theorem CentralSeries.product {ι : Type*} {K : ι → Type*} [∀ j, Group (K j)] {m : ℕ}
    {S : ∀ j, ℕ → Subgroup (K j)} (h : ∀ j, CentralSeries (K j) m (S j)) :
    CentralSeries (∀ j, K j) m fun i => Subgroup.pi Set.univ fun j => S j i where
  bottom := by simp only [(h _).bottom, pi_bot]
  top := by simp only [(h _).top, pi_top]
  mono i hi x hx j hj := (h j).mono i hi (hx j hj)
  central i hi := by
    rw [commutator_le]
    intro x hx g _ j hj
    exact (h j).central i hi (commutator_mem_commutator (hx j hj) (mem_top (g j)))

end Series

/-- Certifies `grp.nilpotent.closure-properties.proof-intersect-and-push-a-central-series`. -/
theorem intersect_and_push_a_central_series : ClosureTheorem := by
  refine ⟨fun G _ _ => ?_, fun k K _ _ => ?_⟩
  · obtain ⟨S, hS⟩ := exists_centralSeries G
    exact ⟨fun H => (hS.inter H).bound,
      fun N _ => (hS.image (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)).bound,
      fun Q _ f => (hS.image f.rangeRestrict f.rangeRestrict_surjective).bound⟩
  · choose S hS using fun j => exists_centralSeries (K j)
    have bound := (CentralSeries.product fun j => (hS j).lengthen
      (Finset.le_sup (f := fun j => Group.nilpotencyClass (K j)) (Finset.mem_univ j))).bound
    refine ⟨bound.1, le_antisymm bound.2 (Finset.sup_le fun j _ => ?_)⟩
    -- the `j`-th factor is isomorphic to a subgroup of the product
    have := bound.1
    obtain ⟨T, hT⟩ := exists_centralSeries (∀ j, K j)
    let e := MonoidHom.ofInjective (f := MonoidHom.mulSingle K j) (Pi.mulSingle_injective j)
    exact ((hT.inter (MonoidHom.mulSingle K j).range).image e.symm.toMonoidHom
      e.symm.surjective).bound.2

end Arche.Lessons.Nilpotent.ClosureOfNilpotency
