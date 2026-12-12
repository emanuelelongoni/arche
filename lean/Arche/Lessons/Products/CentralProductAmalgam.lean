import Mathlib

namespace Arche.Lessons.Products.CentralProductAmalgam

local notation "C" => ZMod 4
local notation "P" => C × C
local notation "T" => C × ZMod 2

/-- Source: grp.products.central-product-depends-on-amalgam. Coordinates are exponents of a and b. -/
structure Datum where
  A : AddSubgroup C
  B : AddSubgroup C
  θ : A ≃+ B

/-- Source: grp.products.central-product-depends-on-amalgam. The inverse graph as an additive subgroup. -/
def D (d : Datum) : AddSubgroup P :=
  (d.A.subtype.prod (-(d.B.subtype.comp d.θ.toAddMonoidHom))).range

/-- Source: grp.products.central-product-depends-on-amalgam.proof-map-onto-the-expected-group. Reduction of an exponent modulo two. -/
def parity : C →+ ZMod 2 :=
  (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

local notation "E" => parity.ker

/-- Source: grp.products.central-product-depends-on-amalgam. The identity identification on a common subgroup. -/
def same (H : AddSubgroup C) : Datum := ⟨H, H, AddEquiv.refl H⟩

/-- Source: grp.products.central-product-depends-on-amalgam. Identification on both full groups. -/
def whole (e : C ≃+ C) : Datum :=
  ⟨⊤, ⊤, AddSubgroup.topEquiv.trans (e.trans AddSubgroup.topEquiv.symm)⟩

local notation "posId" => AddEquiv.refl C
local notation "negId" => AddEquiv.neg C

/-- Source: grp.products.central-product-depends-on-amalgam.proof-map-onto-the-expected-group. The two even exponents modulo four. -/
theorem even_iff (x : C) : x ∈ E ↔ x = 0 ∨ x = 2 := by
  change ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) x = 0 ↔ _
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ← (ZMod.val_injective 2).eq_iff,
    ZMod.val_natCast, ZMod.val_zero, ← (ZMod.val_injective 4).eq_iff, ← (ZMod.val_injective 4).eq_iff]
  have := x.val_lt
  change x.val % 2 = 0 ↔ x.val = 0 ∨ x.val = 2
  omega

/-- Source: grp.products.central-product-depends-on-amalgam.proof-map-onto-the-expected-group. A homomorphism sends m copies of 1 to m copies of its image. -/
theorem generator (f : C →+ C) (m : C) : f m = f 1 * m := by
  calc
    f m = f (m.val • (1 : C)) := by rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    _ = _ := by rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]

/-- Source: grp.products.central-product-depends-on-amalgam.proof-map-onto-the-expected-group.
Every j gives exactly one homomorphism, multiplication by j. -/
theorem homFromCyclic (j : C) (f : C →+ C) :
    f 1 = j ↔ f = AddMonoidHom.mulLeft j := by
  constructor
  · intro h
    apply AddMonoidHom.ext
    intro m
    exact (generator f m).trans (congrArg (· * m) h)
  · rintro rfl
    exact mul_one j

/-- Source: grp.products.central-product-depends-on-amalgam.proof-map-onto-the-expected-group. The image of 1 must have order four. -/
theorem signs (e : C ≃+ C) : e = posId ∨ e = negId := by
  have formula : ∀ m, e m = e 1 * m := by
    intro m
    exact DFunLike.congr_fun ((homFromCyclic (e 1) e.toAddMonoidHom).mp rfl) m
  have odd : e 1 ∉ E := by
    intro h
    have bad : e 2 = e 0 := by
      rw [formula, map_zero]
      rcases (even_iff _).mp h with h0 | h2
      · rw [h0, zero_mul]
      · rw [h2]; rfl
    exact (by decide : (2 : C) ≠ 0) (e.injective bad)
  have gen : e 1 = 1 ∨ e 1 = -1 := by
    have h := (e 1).val_lt
    have hn : (e 1).val % 2 ≠ 0 := by
      intro he
      apply odd
      change ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) (e 1) = 0
      rw [ZMod.castHom_apply, ZMod.cast_eq_val, ← (ZMod.val_injective 2).eq_iff,
        ZMod.val_natCast, ZMod.val_zero, he]
    have hv : (e 1).val = 1 ∨ (e 1).val = 3 := by omega
    exact hv.imp (fun h1 => ZMod.val_injective 4 h1) (fun h3 => ZMod.val_injective 4 h3)
  rcases gen with hp | hn
  · left; ext m; rw [formula, hp, one_mul]; rfl
  · right; ext m; rw [formula, hn, neg_one_mul]; rfl

/-- Source: grp.products.central-product-depends-on-amalgam.proof-map-onto-the-expected-group. The four choices, with equality of the entire data. -/
def Listed : Prop := ∀ d : Datum, d = same ⊥ ∨ d = same E ∨
    d = whole posId ∨ d = whole negId

/-- Source: grp.products.central-product-depends-on-amalgam.proof-map-onto-the-expected-group.
The four listed triples are distinct, including their identifications. -/
theorem fourDistinct : [same ⊥, same E, whole posId, whole negId].Nodup := by
  have b : (⊥ : AddSubgroup C) ≠ E := by
    intro h
    have hm : (2 : C) ∈ (⊥ : AddSubgroup C) := h.symm ▸ (even_iff 2).mpr (Or.inr rfl)
    exact (by decide : (2 : C) ≠ 0) (AddSubgroup.mem_bot.mp hm)
  have t : E ≠ (⊤ : AddSubgroup C) := by
    intro h
    have hm : (1 : C) ∈ E := h.symm ▸ AddSubgroup.mem_top 1
    change parity 1 = 0 at hm
    exact (one_ne_zero : (1 : ZMod 2) ≠ 0) hm
  have bt : (⊥ : AddSubgroup C) ≠ ⊤ := by
    intro h
    exact b (le_antisymm bot_le (le_top.trans_eq h.symm))
  have s : whole posId ≠ whole negId := by
    intro h
    unfold whole at h
    injection h with _ _ he
    have heq := congrArg (fun u : (⊤ : AddSubgroup C) ≃+ (⊤ : AddSubgroup C) =>
      (u ⟨1, AddSubgroup.mem_top 1⟩ : C)) he
    exact (by decide : (1 : C) ≠ -1) heq
  rw [List.nodup_cons, List.nodup_cons, List.nodup_cons, List.mem_cons, List.mem_cons,
    List.mem_singleton, List.mem_cons, List.mem_singleton, List.mem_singleton]
  refine ⟨?_, ?_, s, List.nodup_singleton _⟩
  · rintro (h | h | h)
    · exact b (congrArg Datum.A h)
    · exact bt (congrArg Datum.A h)
    · exact bt (congrArg Datum.A h)
  · rintro (h | h) <;> exact t (congrArg Datum.A h)

-- list-the-data
/-- Source: grp.products.central-product-depends-on-amalgam.proof-map-onto-the-expected-group. Use uniqueness of subgroups by order, then the image of a generator. -/
theorem listTheData : Listed := by
  rintro ⟨A, B, θ⟩
  have sameOrder := Nat.card_congr θ.toEquiv
  have eq : A = B := IsAddCyclic.addSubgroup_eq_iff_card_eq.mpr sameOrder
  subst B
  have four : Nat.card C = 4 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have two : Nat.card E = 2 := by
    change Nat.card ↥(E : Set C) = 2
    have pair : (E : Set C) = {0, 2} := Set.ext even_iff
    rw [pair, Nat.card_coe_set_eq, Set.ncard_pair (by decide : (0 : C) ≠ 2)]
  have dv := A.card_addSubgroup_dvd_card
  rw [four] at dv
  obtain ⟨k, hk, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 2)).mp dv
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · have hb := A.eq_bot_iff_card.mpr ha
    subst A
    have ht : θ = AddEquiv.refl _ := by apply AddEquiv.ext; intro x; exact Subsingleton.elim _ _
    rw [ht]; exact Or.inl rfl
  · have he : A = E := IsAddCyclic.addSubgroup_eq_iff_card_eq.mpr (ha.trans two.symm)
    subst A
    have ht : θ = AddEquiv.refl _ := by
      apply AddEquiv.ext
      intro x
      by_cases hx : x = 0
      · rw [hx, map_zero, map_zero]
      have nz : θ x ≠ 0 := fun h => hx (θ.injective (h.trans θ.map_zero.symm))
      have val : ∀ y : E, y ≠ 0 → (y : C) = 2 :=
        fun y h => ((even_iff y).mp y.property).resolve_left (fun hy => h (Subtype.ext hy))
      exact Subtype.ext ((val _ nz).trans (val _ hx).symm)
    rw [ht]; exact Or.inr (Or.inl rfl)
  · have ht := A.card_eq_iff_eq_top.mp (ha.trans four.symm)
    subst A
    let u : (⊤ : AddSubgroup C) ≃+ C := AddSubgroup.topEquiv
    let e := u.symm.trans (θ.trans u)
    have h : (⟨⊤, ⊤, θ⟩ : Datum) = whole e := rfl
    rw [h]
    exact Or.inr (Or.inr ((signs e).imp (congrArg whole) (congrArg whole)))

/-- Source: grp.products.central-product-depends-on-amalgam.proof-map-onto-the-expected-group. Membership in the inverse graph. -/
theorem memD (d : Datum) (m n : C) :
    (m, n) ∈ D d ↔ ∃ x : d.A, (x : C) = m ∧ -(d.θ x : C) = n := by
  change (∃ x : d.A, ((x : C), -(d.θ x : C)) = (m, n)) ↔ _
  exact exists_congr fun _ => Prod.mk.injEq _ _ _ _ |>.to_iff

/-- Source: grp.products.central-product-depends-on-amalgam.proof-map-onto-the-expected-group. Specialize the graph to an identity identification. -/
theorem sameD (H : AddSubgroup C) (m n : C) :
    (m, n) ∈ D (same H) ↔ m ∈ H ∧ -m = n := by
  rw [memD]
  constructor
  · rintro ⟨x, rfl, hx⟩
    exact ⟨x.property, hx⟩
  · exact fun h => ⟨⟨m, h.1⟩, rfl, h.2⟩

/-- Source: grp.products.central-product-depends-on-amalgam. Both the isomorphism and the order of the quotient. -/
def Result (d : Datum) (G : Type) [AddCommGroup G] (k : ℕ) : Prop :=
  Nonempty ((P ⧸ D d) ≃+ G) ∧ Nat.card (P ⧸ D d) = k

/-- Source: grp.products.central-product-depends-on-amalgam.proof-map-onto-the-expected-group. Apply the first isomorphism theorem after matching the kernel. -/
theorem conclude {G : Type} [AddCommGroup G] {k : ℕ} (d : Datum) (f : P →+ G)
    (onto : Function.Surjective f) (ker : f.ker = D d) (size : Nat.card G = k) :
    Result d G k := by
  have iso : Nonempty ((P ⧸ D d) ≃+ G) := by
    rw [← ker]
    exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective f onto⟩
  exact ⟨iso, (Nat.card_congr iso.some.toEquiv).trans size⟩

/-- Source: grp.products.central-product-depends-on-amalgam.proof-map-onto-the-expected-group. Order of a cyclic factor. -/
theorem sizeC (n : ℕ) [NeZero n] : Nat.card (ZMod n) = n := by
  rw [Nat.card_eq_fintype_card, ZMod.card]

-- trivial-amalgam
/-- Source: grp.products.central-product-depends-on-amalgam.proof-map-onto-the-expected-group. The identity map has precisely the trivial inverse graph as kernel. -/
theorem trivialAmalgam : D (same ⊥) = ⊥ ∧ Result (same ⊥) P 16 := by
  have graph : D (same ⊥) = ⊥ := by
    apply AddSubgroup.ext
    rintro ⟨m, n⟩
    rw [sameD, AddSubgroup.mem_bot, AddSubgroup.mem_bot]
    constructor
    · rintro ⟨rfl, rfl⟩
      rw [neg_zero]; rfl
    · intro h
      exact ⟨congrArg Prod.fst h, by
        rw [show m = 0 from congrArg Prod.fst h, neg_zero]
        exact (congrArg Prod.snd h).symm⟩
  refine ⟨graph, conclude _ (AddMonoidHom.id P) Function.surjective_id ?_ ?_⟩
  · rw [graph]; exact AddMonoidHom.ker_id
  · rw [Nat.card_prod, sizeC]

/-- Source: grp.products.central-product-depends-on-amalgam.proof-map-onto-the-expected-group.
The sum alone has four kernel elements, parametrized by the second exponent. -/
theorem sumKernel :
    Nat.card ((AddMonoidHom.fst C C + AddMonoidHom.snd C C).ker) = 4 := by
  let k := (AddMonoidHom.fst C C + AddMonoidHom.snd C C).ker
  let u : k ≃ C :=
    { toFun := fun p => p.val.2
      invFun := fun n => ⟨(-n, n), neg_add_cancel n⟩
      left_inv := by
        rintro ⟨⟨m, n⟩, h⟩
        change m + n = 0 at h
        exact Subtype.ext (Prod.ext (add_eq_zero_iff_eq_neg.mp h).symm rfl)
      right_inv := fun _ => rfl }
  exact (Nat.card_congr u).trans (sizeC 4)

/-- Source: grp.products.central-product-depends-on-amalgam.proof-map-onto-the-expected-group. The extra coordinate retains the parity of the second exponent. -/
def f : P →+ T :=
  ((AddMonoidHom.fst C C) + (AddMonoidHom.snd C C)).prod
    (parity.comp (AddMonoidHom.snd C C))

-- amalgam-of-order-two
/-- Source: grp.products.central-product-depends-on-amalgam.proof-map-onto-the-expected-group. Lift both generators, then solve the two kernel equations. -/
theorem amalgamOfOrderTwo :
    (D (same E) : Set P) = {(0, 0), (2, 2)} ∧ Result (same E) T 8 := by
  have graph : ∀ m n : C, (m, n) ∈ D (same E) ↔
      (m = 0 ∧ n = 0) ∨ (m = 2 ∧ n = 2) := by
    intro m n
    rw [sameD, even_iff]
    constructor
    · rintro ⟨h, rfl⟩
      rcases h with rfl | rfl
      · exact Or.inl ⟨rfl, neg_zero⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨Or.inl rfl, neg_zero⟩
      · exact ⟨Or.inr rfl, rfl⟩
  -- The motivation for the parity coordinate is recorded in sumKernel.
  have onto : Function.Surjective f := by
    have x : f (1, 0) = (1, 0) := rfl
    have y : f (-1, 1) = (0, 1) := rfl
    rintro ⟨a, b⟩
    refine ⟨a.val • ((1, 0) : P) + b.val • ((-1, 1) : P), ?_⟩
    rw [map_add, map_nsmul, map_nsmul, x, y]
    apply Prod.ext
    · change a.val • (1 : C) + b.val • (0 : C) = a
      rw [smul_zero, add_zero, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    · change a.val • (0 : ZMod 2) + b.val • (1 : ZMod 2) = b
      rw [smul_zero, zero_add, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  have ker : f.ker = D (same E) := by
    apply AddSubgroup.ext
    rintro ⟨m, n⟩
    rw [graph]
    change (m + n, parity n) = (0, 0) ↔ _
    rw [Prod.mk.injEq, ← AddMonoidHom.mem_ker, even_iff, add_eq_zero_iff_eq_neg]
    constructor
    · rintro ⟨rfl, h⟩
      rcases h with rfl | rfl
      · exact Or.inl ⟨neg_zero, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨neg_zero.symm, Or.inl rfl⟩
      · exact ⟨rfl, Or.inr rfl⟩
  refine ⟨?_, conclude _ f onto ker (by rw [Nat.card_prod, sizeC, sizeC])⟩
  apply Set.ext
  rintro ⟨m, n⟩
  change (m, n) ∈ D (same E) ↔ (m, n) = (0, 0) ∨ (m, n) = (2, 2)
  rw [graph, Prod.mk.injEq, Prod.mk.injEq]

-- whole-groups
/-- Source: grp.products.central-product-depends-on-amalgam.proof-map-onto-the-expected-group. Here e is multiplication by the chosen sign. -/
theorem wholeGroups (e : C ≃+ C) :
    (∀ m n, (m, n) ∈ D (whole e) ↔ n = -e m) ∧ Result (whole e) C 4 := by
  have graph : ∀ m n, (m, n) ∈ D (whole e) ↔ n = -e m := by
    intro m n
    rw [memD]
    constructor
    · rintro ⟨x, rfl, h⟩
      exact h.symm
    · exact fun h => ⟨⟨m, AddSubgroup.mem_top m⟩, rfl, h.symm⟩
  let g := e.toAddMonoidHom.comp (AddMonoidHom.fst C C) + AddMonoidHom.snd C C
  have onto : Function.Surjective g := by
    have unit : g (0, 1) = 1 := by
      change e 0 + 1 = 1
      rw [map_zero, zero_add]
    intro a
    refine ⟨a.val • ((0, 1) : P), ?_⟩
    rw [map_nsmul, unit, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  have ker : g.ker = D (whole e) := by
    apply AddSubgroup.ext
    rintro ⟨m, n⟩
    rw [graph]
    change e m + n = 0 ↔ _
    rw [add_comm, add_eq_zero_iff_eq_neg]
  exact ⟨graph, conclude _ g onto ker (sizeC 4)⟩

-- distinct-orders
/-- Source: grp.products.central-product-depends-on-amalgam.proof-map-onto-the-expected-group. An isomorphism would give equal cardinalities. -/
theorem distinctOrders :
    IsEmpty (P ≃+ T) ∧ IsEmpty (P ≃+ C) ∧ IsEmpty (T ≃+ C) := by
  have hp : Nat.card P = 16 := by rw [Nat.card_prod, sizeC]
  have ht : Nat.card T = 8 := by rw [Nat.card_prod, sizeC, sizeC]
  have hc := sizeC 4
  refine ⟨⟨fun e => ?_⟩, ⟨fun e => ?_⟩, ⟨fun e => ?_⟩⟩ <;>
    have h := Nat.card_congr e.toEquiv <;> omega

/-- Source: grp.products.central-product-depends-on-amalgam. The entire classification in exponent coordinates. -/
def Classification : Prop :=
  Listed ∧ [same ⊥, same E, whole posId, whole negId].Nodup ∧
  (∀ x, x ∈ E ↔ x = 0 ∨ x = 2) ∧
  (D (same ⊥) = ⊥ ∧ Result (same ⊥) P 16) ∧
  ((D (same E) : Set P) = {(0, 0), (2, 2)} ∧ Result (same E) T 8) ∧
  ((∀ m n, (m, n) ∈ D (whole posId) ↔ n = -m) ∧ Result (whole posId) C 4) ∧
  ((∀ m n, (m, n) ∈ D (whole negId) ↔ n = m) ∧ Result (whole negId) C 4) ∧
  IsEmpty (P ≃+ T) ∧ IsEmpty (P ≃+ C) ∧ IsEmpty (T ≃+ C)

/-- Source: grp.products.central-product-depends-on-amalgam.proof-map-onto-the-expected-group. Each case uses the indicated map and the first isomorphism theorem. -/
theorem mapOntoTheExpectedGroup : Classification := by
  -- list-the-data
  have data := listTheData
  have distinct := fourDistinct
  -- trivial-amalgam
  have trivialCase := trivialAmalgam
  -- amalgam-of-order-two
  have middle := amalgamOfOrderTwo
  -- whole-groups
  have plus := wholeGroups posId
  have minus := wholeGroups negId
  have diagonal : ∀ m n, (m, n) ∈ D (whole negId) ↔ n = m := by
    intro m n
    rw [minus.1]
    change n = - -m ↔ _
    rw [neg_neg]
  -- distinct-orders
  have different := distinctOrders
  exact ⟨data, distinct, even_iff, trivialCase, middle, plus, ⟨diagonal, minus.2⟩, different⟩

/-- Source: grp.products.central-product-depends-on-amalgam. All choices of amalgam for two cyclic groups of order four. -/
theorem centralProductDependsOnAmalgam : Classification := mapOntoTheExpectedGroup

end Arche.Lessons.Products.CentralProductAmalgam
