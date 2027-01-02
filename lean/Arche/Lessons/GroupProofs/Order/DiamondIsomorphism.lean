import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Order.Cover
import Mathlib.Order.ModularLattice
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Tactic

/-!
# The diamond isomorphism: by the modular law twice, and by the second isomorphism theorem
-/

namespace Arche.Lessons.GroupProofs.Order.DiamondIsomorphism

open scoped Pointwise Cardinal

universe u

/-- The modular law (M). -/
def Modular (L : Type u) [Lattice L] : Prop :=
  ∀ x y z : L, x ≤ z → x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ z

/-- `f` and `g` are mutually inverse lattice isomorphisms between the sublattices `S` and `T`. -/
structure LatticeIsos {L : Type u} [Lattice L] (S T : Set L) (f g : L → L) : Prop where
  sublattice_left : ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S ∧ x ⊓ y ∈ S
  sublattice_right : ∀ x ∈ T, ∀ y ∈ T, x ⊔ y ∈ T ∧ x ⊓ y ∈ T
  maps : ∀ x ∈ S, f x ∈ T
  maps_back : ∀ y ∈ T, g y ∈ S
  left_inv : ∀ x ∈ S, g (f x) = x
  right_inv : ∀ y ∈ T, f (g y) = y
  le_iff : ∀ x ∈ S, ∀ y ∈ S, f x ≤ f y ↔ x ≤ y
  map_sup : ∀ x ∈ S, ∀ y ∈ S, f (x ⊔ y) = f x ⊔ f y
  map_inf : ∀ x ∈ S, ∀ y ∈ S, f (x ⊓ y) = f x ⊓ f y
  map_sup_back : ∀ x ∈ T, ∀ y ∈ T, g (x ⊔ y) = g x ⊔ g y
  map_inf_back : ∀ x ∈ T, ∀ y ∈ T, g (x ⊓ y) = g x ⊓ g y

section Lattices

variable {L : Type u} [Lattice L]

theorem icc_sublattice (a b : L) :
    ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ⊔ y ∈ Set.Icc a b ∧ x ⊓ y ∈ Set.Icc a b :=
  fun _ hx _ hy => ⟨⟨hx.1.trans le_sup_left, sup_le hx.2 hy.2⟩,
    ⟨le_inf hx.1 hy.1, inf_le_left.trans hx.2⟩⟩

/-- Mutually inverse order-preserving maps between sublattices preserve joins and meets. -/
theorem sup_inf_of_mono {S T : Set L} {f g : L → L}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S ∧ x ⊓ y ∈ S) (hT : ∀ x ∈ T, ∀ y ∈ T, x ⊔ y ∈ T ∧ x ⊓ y ∈ T)
    (hf : ∀ x ∈ S, f x ∈ T) (hg : ∀ y ∈ T, g y ∈ S) (gf : ∀ x ∈ S, g (f x) = x)
    (fg : ∀ y ∈ T, f (g y) = y) (mf : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → f x ≤ f y)
    (mg : ∀ x ∈ T, ∀ y ∈ T, x ≤ y → g x ≤ g y) {x y : L} (hx : x ∈ S) (hy : y ∈ S) :
    f (x ⊔ y) = f x ⊔ f y ∧ f (x ⊓ y) = f x ⊓ f y := by
  have s := hS x hx y hy
  have t := hT _ (hf x hx) _ (hf y hy)
  constructor
  · refine le_antisymm ?_ (sup_le (mf _ hx _ s.1 le_sup_left) (mf _ hy _ s.1 le_sup_right))
    have : x ⊔ y ≤ g (f x ⊔ f y) := sup_le
      ((gf x hx).ge.trans (mg _ (hf x hx) _ t.1 le_sup_left))
      ((gf y hy).ge.trans (mg _ (hf y hy) _ t.1 le_sup_right))
    exact (mf _ s.1 _ (hg _ t.1) this).trans (fg _ t.1).le
  · refine le_antisymm (le_inf (mf _ s.2 _ hx inf_le_left) (mf _ s.2 _ hy inf_le_right)) ?_
    have : g (f x ⊓ f y) ≤ x ⊓ y := le_inf
      ((mg _ t.2 _ (hf x hx) inf_le_left).trans (gf x hx).le)
      ((mg _ t.2 _ (hf y hy) inf_le_right).trans (gf y hy).le)
    exact (fg _ t.2).ge.trans (mf _ (hg _ t.2) _ s.2 this)

/-- An order isomorphism of intervals is a lattice isomorphism. -/
theorem isos_of_mono {a b c d : L} {f g : L → L}
    (hf : ∀ x ∈ Set.Icc a b, f x ∈ Set.Icc c d) (hg : ∀ y ∈ Set.Icc c d, g y ∈ Set.Icc a b)
    (gf : ∀ x ∈ Set.Icc a b, g (f x) = x) (fg : ∀ y ∈ Set.Icc c d, f (g y) = y)
    (mf : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y → f x ≤ f y)
    (mg : ∀ x ∈ Set.Icc c d, ∀ y ∈ Set.Icc c d, x ≤ y → g x ≤ g y) :
    LatticeIsos (Set.Icc a b) (Set.Icc c d) f g := by
  have S := icc_sublattice a b
  have T := icc_sublattice c d
  have one := fun x (hx : x ∈ Set.Icc a b) y (hy : y ∈ Set.Icc a b) =>
    sup_inf_of_mono S T hf hg gf fg mf mg hx hy
  have two := fun x (hx : x ∈ Set.Icc c d) y (hy : y ∈ Set.Icc c d) =>
    sup_inf_of_mono T S hg hf fg gf mg mf hx hy
  refine ⟨S, T, hf, hg, gf, fg, fun x hx y hy => ⟨fun h => ?_, mf x hx y hy⟩,
    fun x hx y hy => (one x hx y hy).1, fun x hx y hy => (one x hx y hy).2,
    fun x hx y hy => (two x hx y hy).1, fun x hx y hy => (two x hx y hy).2⟩
  have := mg _ (hf x hx) _ (hf y hy) h
  rwa [gf x hx, gf y hy] at this

/-- `y` covers `x ≤ y` exactly when `[x, y]` has exactly two elements. -/
theorem covBy_iff_two {x y : L} (h : x ≤ y) : x ⋖ y ↔ (Set.Icc x y).ncard = 2 := by
  constructor
  · intro c
    rw [c.Icc_eq, Set.ncard_pair c.lt.ne]
  · intro two
    have fin : (Set.Icc x y).Finite := Set.finite_of_ncard_ne_zero (by omega)
    have ne : x ≠ y := by
      rintro rfl
      rw [Set.Icc_self, Set.ncard_singleton] at two
      omega
    have eq : ({x, y} : Set L) = Set.Icc x y :=
      Set.eq_of_subset_of_ncard_le (by rintro _ (rfl | rfl) <;> simp [h])
        (by rw [two, Set.ncard_pair ne]) fin
    refine ⟨lt_of_le_of_ne h ne, fun z xz zy => ?_⟩
    have : z ∈ ({x, y} : Set L) := eq ▸ ⟨xz.le, zy.le⟩
    rcases this with rfl | rfl
    exacts [lt_irrefl _ xz, lt_irrefl _ zy]

/-- Statement 1: each composite is one instance of the modular law. -/
theorem modular_diamond (M : Modular L) (a b : L) :
    LatticeIsos (Set.Icc (a ⊓ b) a) (Set.Icc b (a ⊔ b)) (· ⊔ b) (· ⊓ a) :=
  isos_of_mono (fun _ hx => ⟨le_sup_right, sup_le_sup_right hx.2 b⟩)
    (fun _ hy => ⟨le_inf (inf_le_right.trans hy.1) inf_le_left, inf_le_right⟩)
    (fun x hx => by
      rw [← M x b a hx.2, inf_comm b a, sup_eq_left.mpr hx.1])
    (fun y hy => by
      rw [sup_comm, inf_comm, M b a y hy.1, sup_comm b a, inf_eq_right.mpr hy.2])
    (fun _ _ _ _ h => sup_le_sup_right h b) (fun _ _ _ _ h => inf_le_inf_right a h)

theorem modular_covers (M : Modular L) (a b : L) : a ⊓ b ⋖ a ↔ b ⋖ a ⊔ b := by
  have i := modular_diamond M a b
  rw [covBy_iff_two inf_le_left, covBy_iff_two le_sup_right]
  have : (Set.Icc (a ⊓ b) a).ncard = (Set.Icc b (a ⊔ b)).ncard :=
    Set.ncard_congr (fun x _ => x ⊔ b) i.maps
      (fun x y hx hy e => (i.left_inv x hx).symm.trans
        ((congrArg (· ⊓ a) e).trans (i.left_inv y hy)))
      fun y hy => ⟨y ⊓ a, i.maps_back y hy, i.right_inv y hy⟩
  rw [this]

end Lattices

/-- The pentagon `0 < a < c < 1`, `0 < b < 1`. -/
inductive N5 | zero | a | b | c | one
  deriving DecidableEq, Fintype

namespace N5

/-- The order of the pentagon. -/
def le' (x y : N5) : Bool := x = zero || y = one || x = y || (x = a && y = c)

def sup' (x y : N5) : N5 := if le' x y then y else if le' y x then x else one

def inf' (x y : N5) : N5 := if le' x y then x else if le' y x then y else zero

instance : Lattice N5 where
  le x y := le' x y = true
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
  sup := sup'
  inf := inf'
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide

instance : DecidableLE N5 := fun x y => inferInstanceAs (Decidable (le' x y = true))

/-- In the pentagon the two intervals have three elements and two elements. -/
theorem intervals : ¬ Modular N5 ∧ Set.Icc (c ⊓ b) c = {zero, a, c} ∧
    Set.Icc b (c ⊔ b) = {b, one} ∧ (Set.Icc (c ⊓ b) c).ncard ≠ (Set.Icc b (c ⊔ b)).ncard := by
  have h1 : Set.Icc (c ⊓ b) c = {zero, a, c} := by
    ext x
    simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x; decide
  have h2 : Set.Icc b (c ⊔ b) = {b, one} := by
    ext x
    simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x; decide
  refine ⟨fun M => absurd (M a b c (by decide)) (by decide), h1, h2, ?_⟩
  have e1 : ({zero, a, c} : Set N5) = (({zero, a, c} : Finset N5) : Set N5) := by simp
  have e2 : ({b, one} : Set N5) = (({b, one} : Finset N5) : Set N5) := by simp
  rw [h1, h2, e1, e2, Set.ncard_coe_finset, Set.ncard_coe_finset]
  decide

end N5

/-- Statement 2: `K ↦ KN` and `M ↦ M ∩ H` are mutually inverse lattice isomorphisms between
`[H ∩ N, H]` and `[N, HN]`, and they keep the index, as a cardinal. -/
def SubgroupDiamond : Prop :=
  ∀ (G : Type u) [Group G] (H N : Subgroup G), N.Normal →
    (∀ K : Subgroup G, ((K ⊔ N : Subgroup G) : Set G) = K * N) ∧
    LatticeIsos (Set.Icc (H ⊓ N) H) (Set.Icc N (H ⊔ N)) (· ⊔ N) (· ⊓ H) ∧
    ∀ K K' : Subgroup G, H ⊓ N ≤ K → K ≤ K' → K' ≤ H →
      #(K' ⧸ K.subgroupOf K') = #((K' ⊔ N : Subgroup G) ⧸ (K ⊔ N).subgroupOf (K' ⊔ N))

section ProofA

variable {G : Type u} [Group G] {H N : Subgroup G}

/-- `KN ∩ H = K(N ∩ H) = K` by Dedekind's law. -/
theorem up_down (hN : N.Normal) {K : Subgroup G} (h1 : H ⊓ N ≤ K) (h2 : K ≤ H) :
    (K ⊔ N) ⊓ H = K := by
  apply SetLike.coe_injective
  rw [Subgroup.coe_inf, Subgroup.mul_normal, ← Subgroup.mul_inf_assoc K N H h2, inf_comm N H]
  ext x
  constructor
  · rintro ⟨k, hk, n, hn, rfl⟩
    exact K.mul_mem hk (h1 hn)
  · intro hx
    exact ⟨x, hx, 1, one_mem _, mul_one x⟩

/-- `(M ∩ H)N = NH ∩ M = M` by Dedekind's law. -/
theorem down_up (hN : N.Normal) {M : Subgroup G} (h1 : N ≤ M) (h2 : M ≤ H ⊔ N) :
    (M ⊓ H) ⊔ N = M := by
  apply SetLike.coe_injective
  rw [sup_comm, Subgroup.normal_mul, inf_comm M H, Subgroup.mul_inf_assoc N H M h1,
    ← Subgroup.normal_mul, ← Subgroup.coe_inf, sup_comm N H, inf_eq_right.mpr h2]

/-- The map of left cosets `xK ↦ xKN` is a bijection. -/
theorem coset_bijection (hN : N.Normal) {K K' : Subgroup G} (h1 : H ⊓ N ≤ K) (h2 : K ≤ K')
    (h3 : K' ≤ H) :
    Nonempty (K' ⧸ K.subgroupOf K' ≃ (K' ⊔ N : Subgroup G) ⧸ (K ⊔ N).subgroupOf (K' ⊔ N)) := by
  let i : K' → (K' ⊔ N : Subgroup G) := fun x => ⟨x, le_sup_left (a := K') x.2⟩
  have key : ∀ x y : K', (x : K' ⧸ K.subgroupOf K') = y ↔
      (i x : (K' ⊔ N : Subgroup G) ⧸ (K ⊔ N).subgroupOf (K' ⊔ N)) = i y := by
    intro x y
    rw [QuotientGroup.eq, QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
    constructor
    · exact fun h => le_sup_left (a := K) h
    · intro h
      -- `x⁻¹y ∈ KN ∩ H = K`
      have : ((x⁻¹ * y : K') : G) ∈ (K ⊔ N) ⊓ H := ⟨h, h3 (x⁻¹ * y).2⟩
      rwa [up_down hN h1 (h2.trans h3)] at this
  refine ⟨Equiv.ofBijective (Quotient.lift (fun x : K' =>
    (i x : (K' ⊔ N : Subgroup G) ⧸ (K ⊔ N).subgroupOf (K' ⊔ N)))
      fun x y h => (key x y).mp (Quotient.sound h)) ⟨?_, ?_⟩⟩
  · intro a b
    induction a using QuotientGroup.induction_on
    induction b using QuotientGroup.induction_on
    exact (key _ _).mpr
  · intro b
    induction b using QuotientGroup.induction_on with
    | H y =>
      obtain ⟨y, hy⟩ := y
      have hy' : y ∈ (K' : Set G) * N := by rw [← Subgroup.mul_normal]; exact hy
      obtain ⟨x, hx, n, hn, rfl⟩ := hy'
      refine ⟨((⟨x, hx⟩ : K') : K' ⧸ K.subgroupOf K'), ?_⟩
      refine QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr ?_)
      have : x⁻¹ * (x * n) ∈ K ⊔ N := by
        rw [inv_mul_cancel_left]; exact le_sup_right (a := K) hn
      exact this

end ProofA

theorem subgroup_diamond_by_dedekind : SubgroupDiamond.{u} := by
  intro G _ H N hN
  refine ⟨fun K => Subgroup.mul_normal K N, isos_of_mono
    (fun K hK => ⟨le_sup_right, sup_le_sup_right hK.2 N⟩)
    (fun M hM => ⟨le_inf (inf_le_right.trans hM.1) inf_le_left, inf_le_right⟩)
    (fun K hK => up_down hN hK.1 hK.2) (fun M hM => down_up hN hM.1 hM.2)
    (fun _ _ _ _ h => sup_le_sup_right h N) (fun _ _ _ _ h => inf_le_inf_right H h), ?_⟩
  intro K K' h1 h2 h3
  obtain ⟨e⟩ := coset_bijection hN h1 h2 h3
  exact Cardinal.mk_congr e

/-- `grp.order.diamond-isomorphism.proof-modular-law-twice`. In statement 1 each composite is one
instance of the modular law; in statement 2 each is one instance of Dedekind's law, and the cosets
are matched by `xK ↦ xKN`. The last part is the pentagon, where statement 1 fails. -/
theorem diamond_isomorphism :
    (∀ (L : Type u) [Lattice L], Modular L → ∀ a b : L,
      LatticeIsos (Set.Icc (a ⊓ b) a) (Set.Icc b (a ⊔ b)) (· ⊔ b) (· ⊓ a) ∧
      (a ⊓ b ⋖ a ↔ b ⋖ a ⊔ b)) ∧
    SubgroupDiamond.{u} ∧
    (¬ Modular N5 ∧ Set.Icc (N5.c ⊓ N5.b) N5.c = {N5.zero, N5.a, N5.c} ∧
      Set.Icc N5.b (N5.c ⊔ N5.b) = {N5.b, N5.one} ∧
      (Set.Icc (N5.c ⊓ N5.b) N5.c).ncard ≠ (Set.Icc N5.b (N5.c ⊔ N5.b)).ncard) :=
  ⟨fun _ _ M a b => ⟨modular_diamond M a b, modular_covers M a b⟩,
    subgroup_diamond_by_dedekind, N5.intervals⟩

section ProofB

variable {G : Type u} [Group G]

/-- The correspondence theorem for `A` and its normal subgroup `A ∩ B`: the interval `[A ∩ B, A]` is
isomorphic to the lattice of subgroups of `A/(A ∩ B)`, by `K ↦ K/(A ∩ B)`. -/
def correspondence (A B : Subgroup G) [(B.subgroupOf A).Normal] :
    Set.Icc (A ⊓ B) A ≃o Subgroup (A ⧸ B.subgroupOf A) where
  toFun K := (K.1.subgroupOf A).map (QuotientGroup.mk' (B.subgroupOf A))
  invFun X := ⟨(X.comap (QuotientGroup.mk' (B.subgroupOf A))).map A.subtype, by
    constructor
    · intro x hx
      refine ⟨⟨x, hx.1⟩, ?_, rfl⟩
      change ((⟨x, hx.1⟩ : A) : A ⧸ B.subgroupOf A) ∈ X
      rw [(QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_subgroupOf.mpr hx.2)]
      exact X.one_mem
    · exact Subgroup.map_subtype_le _⟩
  left_inv K := by
    refine Subtype.ext ?_
    change ((((K.1.subgroupOf A).map (QuotientGroup.mk' (B.subgroupOf A))).comap
      (QuotientGroup.mk' (B.subgroupOf A))).map A.subtype) = K.1
    have ker : (QuotientGroup.mk' (B.subgroupOf A)).ker ≤ K.1.subgroupOf A := by
      rw [QuotientGroup.ker_mk']
      exact fun x hx => K.2.1 ⟨x.2, hx⟩
    rw [Subgroup.comap_map_eq_self ker, Subgroup.map_subgroupOf_eq_of_le K.2.2]
  right_inv X := by
    change (((X.comap (QuotientGroup.mk' (B.subgroupOf A))).map A.subtype).comap A.subtype).map
      (QuotientGroup.mk' (B.subgroupOf A)) = X
    rw [Subgroup.comap_map_eq_self_of_injective A.subtype_injective,
      Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _)]
  map_rel_iff' := by
    intro K K'
    have ker : (QuotientGroup.mk' (B.subgroupOf A)).ker ≤ K'.1.subgroupOf A := by
      rw [QuotientGroup.ker_mk']
      exact fun x hx => K'.2.1 ⟨x.2, hx⟩
    change (K.1.subgroupOf A).map _ ≤ (K'.1.subgroupOf A).map _ ↔ K.1 ≤ K'.1
    rw [Subgroup.map_le_iff_le_comap, Subgroup.comap_map_eq_self ker]
    exact ⟨fun h x hx => h (x := ⟨x, K.2.2 hx⟩) hx, fun h x hx => h hx⟩

theorem mem_correspondence {A B : Subgroup G} [(B.subgroupOf A).Normal] (K : Set.Icc (A ⊓ B) A)
    (x : A) : (x : A ⧸ B.subgroupOf A) ∈ correspondence A B K ↔ (x : G) ∈ K.1 := by
  constructor
  · rintro ⟨y, hy, e⟩
    have : ((y⁻¹ * x : A) : G) ∈ B := Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp e)
    have := K.1.mul_mem (show (y : G) ∈ K.1 from hy) (K.2.1 ⟨(y⁻¹ * x : A).2, this⟩)
    simpa using this
  · intro h
    exact ⟨x, h, rfl⟩

/-- The interval `[N, HN]` as the interval `[HN ∩ N, HN]`. -/
def rebase (H N : Subgroup G) :
    Set.Icc ((H ⊔ N) ⊓ N) (H ⊔ N) ≃o Set.Icc N (H ⊔ N) :=
  Set.orderIsoOfEq _ _ (by rw [inf_eq_right.mpr le_sup_right])

/-- The composite `β⁻¹ θ_* α`. -/
noncomputable def composite (H N : Subgroup G) [N.Normal] :
    Set.Icc (H ⊓ N) H ≃o Set.Icc N (H ⊔ N) :=
  (correspondence H N).trans
    ((QuotientGroup.quotientInfEquivProdNormalQuotient H N).mapSubgroup.trans
      ((correspondence (H ⊔ N) N).symm.trans (rebase H N)))

/-- `θ(h(H ∩ N)) = hN`. -/
theorem theta_mk (H N : Subgroup G) [N.Normal] (h : H) :
    QuotientGroup.quotientInfEquivProdNormalQuotient H N (h : H ⧸ N.subgroupOf H) =
      ((⟨h, le_sup_left (a := H) h.2⟩ : (H ⊔ N : Subgroup G)) :
        (H ⊔ N : Subgroup G) ⧸ N.subgroupOf (H ⊔ N)) := rfl

/-- `θ_*(α(K)) = KN/N = β(KN)`: the composite is `K ↦ KN`. -/
theorem composite_apply (H N : Subgroup G) [N.Normal] (K : Set.Icc (H ⊓ N) H) :
    (composite H N K : Subgroup G) = K.1 ⊔ N := by
  have mem : K.1 ⊔ N ∈ Set.Icc ((H ⊔ N) ⊓ N) (H ⊔ N) :=
    ⟨inf_le_right.trans le_sup_right, sup_le_sup_right K.2.2 N⟩
  have image : (QuotientGroup.quotientInfEquivProdNormalQuotient H N).mapSubgroup
      (correspondence H N K) = correspondence (H ⊔ N) N ⟨_, mem⟩ := by
    ext q
    induction q using QuotientGroup.induction_on with
    | H y =>
      rw [mem_correspondence]
      constructor
      · rintro ⟨_, ⟨k, hk, rfl⟩, e⟩
        have e' := (theta_mk H N k).symm.trans e
        have : ((k : G)⁻¹ * y) ∈ N := Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp e')
        have := (K.1 ⊔ N).mul_mem (le_sup_left (a := K.1) hk) (le_sup_right (a := K.1) this)
        change (k : G) * ((k : G)⁻¹ * y) ∈ K.1 ⊔ N at this
        rwa [mul_inv_cancel_left] at this
      · intro hy
        have hy' : (y : G) ∈ (K.1 : Set G) * N := by rw [← Subgroup.mul_normal]; exact hy
        obtain ⟨k, hk, n, hn, e⟩ := hy'
        refine ⟨((⟨k, K.2.2 hk⟩ : H) : H ⧸ N.subgroupOf H), ⟨⟨k, K.2.2 hk⟩, hk, rfl⟩, ?_⟩
        refine (theta_mk H N ⟨k, K.2.2 hk⟩).trans
          (QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr ?_))
        change k⁻¹ * (y : G) ∈ N
        rw [← e]
        change k⁻¹ * (k * n) ∈ N
        rwa [inv_mul_cancel_left]
  change ((correspondence (H ⊔ N) N).symm
    ((QuotientGroup.quotientInfEquivProdNormalQuotient H N).mapSubgroup
      (correspondence H N K))).1 = _
  rw [image, OrderIso.symm_apply_apply]

/-- If `h ∈ KN ∩ H`, then `θ(h(H ∩ N)) = θ(k(H ∩ N))` for some `k ∈ K`, and `θ` is injective. -/
theorem meet_by_injectivity (H N : Subgroup G) [N.Normal] {K : Subgroup G} (h1 : H ⊓ N ≤ K)
    (h2 : K ≤ H) : (K ⊔ N) ⊓ H = K := by
  refine le_antisymm ?_ (le_inf le_sup_left h2)
  rintro h ⟨hKN, hH⟩
  have hKN' : h ∈ (K : Set G) * N := by rw [← Subgroup.mul_normal]; exact hKN
  obtain ⟨k, hk, n, hn, e⟩ := hKN'
  have same : QuotientGroup.quotientInfEquivProdNormalQuotient H N
      ((⟨k, h2 hk⟩ : H) : H ⧸ N.subgroupOf H) =
      QuotientGroup.quotientInfEquivProdNormalQuotient H N
        ((⟨h, hH⟩ : H) : H ⧸ N.subgroupOf H) := by
    rw [theta_mk, theta_mk]
    refine QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr ?_)
    change k⁻¹ * h ∈ N
    rw [← e]
    change k⁻¹ * (k * n) ∈ N
    rwa [inv_mul_cancel_left]
  have inN : k⁻¹ * h ∈ N := Subgroup.mem_subgroupOf.mp
    (QuotientGroup.eq.mp ((QuotientGroup.quotientInfEquivProdNormalQuotient H N).injective same))
  have := K.mul_mem hk (h1 ⟨H.mul_mem (H.inv_mem (h2 hk)) hH, inN⟩)
  rwa [mul_inv_cancel_left] at this

/-- A surjective homomorphism whose kernel lies in `B` matches the left cosets of `B` with those of
its image. This is used for the two quotient maps and for `θ`. -/
theorem cosets_of_image {A A' : Type u} [Group A] [Group A'] (f : A →* A')
    (onto : Function.Surjective f) {B : Subgroup A} (ker : f.ker ≤ B) :
    #(A ⧸ B) = #(A' ⧸ B.map f) := by
  have key : ∀ x y : A, (x : A ⧸ B) = y ↔ (f x : A' ⧸ B.map f) = f y := by
    intro x y
    rw [QuotientGroup.eq, QuotientGroup.eq, ← map_inv, ← map_mul, ← Subgroup.mem_comap,
      Subgroup.comap_map_eq_self ker]
  refine Cardinal.mk_congr (Equiv.ofBijective (Quotient.lift
    (fun x : A => (f x : A' ⧸ B.map f)) fun x y h => (key x y).mp (Quotient.sound h)) ⟨?_, ?_⟩)
  · intro a b
    induction a using QuotientGroup.induction_on
    induction b using QuotientGroup.induction_on
    exact (key _ _).mpr
  · intro b
    induction b using QuotientGroup.induction_on with
    | H y =>
      obtain ⟨x, rfl⟩ := onto y
      exact ⟨(x : A ⧸ B), rfl⟩

/-- The indices: `[K' : K] = [K'/(H ∩ N) : K/(H ∩ N)] = [K'N/N : KN/N] = [K'N : KN]`. -/
theorem index_kept (H N : Subgroup G) [N.Normal] {K K' : Subgroup G} (h1 : H ⊓ N ≤ K)
    (h2 : K ≤ K') (h3 : K' ≤ H) :
    #(K' ⧸ K.subgroupOf K') = #((K' ⊔ N : Subgroup G) ⧸ (K ⊔ N).subgroupOf (K' ⊔ N)) := by
  let θ := QuotientGroup.quotientInfEquivProdNormalQuotient K' N
  have first := cosets_of_image (QuotientGroup.mk' (N.subgroupOf K'))
    (QuotientGroup.mk'_surjective _) (B := K.subgroupOf K') (by
      rw [QuotientGroup.ker_mk']
      exact fun x hx => h1 ⟨h3 x.2, hx⟩)
  have second := cosets_of_image θ.toMonoidHom θ.surjective
    (B := (K.subgroupOf K').map (QuotientGroup.mk' (N.subgroupOf K')))
    (by rw [(MonoidHom.ker_eq_bot_iff θ.toMonoidHom).mpr θ.injective]; exact bot_le)
  have third := cosets_of_image (QuotientGroup.mk' (N.subgroupOf (K' ⊔ N)))
    (QuotientGroup.mk'_surjective _) (B := (K ⊔ N).subgroupOf (K' ⊔ N)) (by
      rw [QuotientGroup.ker_mk']
      exact fun x hx => le_sup_right (a := K) hx)
  -- `θ` carries `K/(H ∩ N)` onto `KN/N`
  have image : ((K.subgroupOf K').map (QuotientGroup.mk' (N.subgroupOf K'))).map θ.toMonoidHom =
      ((K ⊔ N).subgroupOf (K' ⊔ N)).map (QuotientGroup.mk' (N.subgroupOf (K' ⊔ N))) := by
    have h1' : K' ⊓ N ≤ K := (inf_le_inf_right N h3).trans h1
    have mem : K ⊔ N ∈ Set.Icc ((K' ⊔ N) ⊓ N) (K' ⊔ N) :=
      ⟨inf_le_right.trans le_sup_right, sup_le_sup_right h2 N⟩
    have c := composite_apply K' N ⟨K, h1', h2⟩
    have c' : (correspondence (K' ⊔ N) N).symm (θ.mapSubgroup (correspondence K' N ⟨K, h1', h2⟩)) =
        ⟨_, mem⟩ := Subtype.ext c
    exact (OrderIso.symm_apply_eq _).mp c'
  rw [first, second, image, ← third]

end ProofB

/-- `grp.order.diamond-isomorphism.proof-second-isomorphism-and-correspondence`. The map `K ↦ KN` is
the composite of the correspondence for `H/(H ∩ N)`, the second isomorphism theorem and the
correspondence for `HN/N`; its inverse and the indices are read off from the same three maps. -/
theorem subgroup_diamond_by_quotients : SubgroupDiamond.{u} := by
  intro G _ H N hN
  let e := composite H N
  have back : ∀ M (hM : M ∈ Set.Icc N (H ⊔ N)), ((e.symm ⟨M, hM⟩ : Subgroup G)) = M ⊓ H := by
    intro M hM
    have h := meet_by_injectivity H N (e.symm ⟨M, hM⟩).2.1 (e.symm ⟨M, hM⟩).2.2
    rw [← composite_apply H N (e.symm ⟨M, hM⟩)] at h
    change (e (e.symm ⟨M, hM⟩)).1 ⊓ H = _ at h
    rw [OrderIso.apply_symm_apply] at h
    exact h.symm
  have there : ∀ K (hK : K ∈ Set.Icc (H ⊓ N) H), (e ⟨K, hK⟩ : Subgroup G) = K ⊔ N :=
    fun K hK => composite_apply H N ⟨K, hK⟩
  refine ⟨fun K => Subgroup.mul_normal K N, isos_of_mono (fun K hK => ?_) (fun M hM => ?_)
    (fun K hK => meet_by_injectivity H N hK.1 hK.2) (fun M hM => ?_) (fun K hK K' hK' h => ?_)
    (fun M hM M' hM' h => ?_), fun K K' h1 h2 h3 => index_kept H N h1 h2 h3⟩
  · rw [← there K hK]; exact (e ⟨K, hK⟩).2
  · rw [← back M hM]; exact (e.symm ⟨M, hM⟩).2
  · have := composite_apply H N (e.symm ⟨M, hM⟩)
    rw [back M hM] at this
    rw [← this]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨M, hM⟩)
  · change K ⊔ N ≤ K' ⊔ N
    rw [← there K hK, ← there K' hK']
    exact e.monotone (show (⟨K, hK⟩ : Set.Icc (H ⊓ N) H) ≤ ⟨K', hK'⟩ from h)
  · change M ⊓ H ≤ M' ⊓ H
    rw [← back M hM, ← back M' hM']
    exact e.symm.monotone (show (⟨M, hM⟩ : Set.Icc N (H ⊔ N)) ≤ ⟨M', hM'⟩ from h)

end Arche.Lessons.GroupProofs.Order.DiamondIsomorphism
