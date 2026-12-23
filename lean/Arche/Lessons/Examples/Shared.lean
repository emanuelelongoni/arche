import Arche.Lessons.Partitions.ExpLog

/-!
# Species: definitions, operations and their series

Shared by the certificates of `comb.species.eg-equations` and `comb.species.eg-unlabelled-trees`.
The definitions follow `comb.species.species`, `comb.species.operations` and
`comb.species.cycle-series`; the theorems on series are proved here as lemmas.
-/
namespace Arche.Lessons.Examples.Shared
open scoped Classical Nat
noncomputable section

/-- A species: a functor from finite sets with bijections to finite sets. -/
structure Species where
  S : (U : Type) → [Finite U] → Type
  fin : ∀ (U : Type) [Finite U], Finite (S U)
  map : ∀ {U V : Type} [Finite U] [Finite V], (U ≃ V) → S U → S V
  map_id : ∀ {U : Type} [Finite U] (a : S U), map (Equiv.refl U) a = a
  map_comp : ∀ {U V W : Type} [Finite U] [Finite V] [Finite W] (σ : U ≃ V) (τ : V ≃ W) (a : S U),
    map (σ.trans τ) a = map τ (map σ a)

attribute [instance] Species.fin

namespace Species
variable (F G : Species) {U V W : Type} [Finite U] [Finite V] [Finite W]

/-- An isomorphism of species: bijections that respect the transport. -/
structure Iso (F G : Species) where
  e : ∀ (U : Type) [Finite U], F.S U ≃ G.S U
  nat : ∀ {U V : Type} [Finite U] [Finite V] (σ : U ≃ V) (a : F.S U),
    e V (F.map σ a) = G.map σ (e U a)

def Iso.symm {F G : Species} (i : Iso F G) : Iso G F where
  e U _ := (i.e U).symm
  nat σ a := by rw [Equiv.symm_apply_eq, i.nat, Equiv.apply_symm_apply]

def Iso.trans {F G H : Species} (i : Iso F G) (j : Iso G H) : Iso F H where
  e U _ := (i.e U).trans (j.e U)
  nat σ a := by simp [i.nat, j.nat]

variable {F} in
lemma map_eq_id {σ : U ≃ U} (h : ∀ u, σ u = u) (a : F.S U) : F.map σ a = a := by
  rw [show σ = Equiv.refl U from Equiv.ext h, F.map_id]

/-- The transport is a bijection. -/
def tr (σ : U ≃ V) : F.S U ≃ F.S V where
  toFun := F.map σ
  invFun := F.map σ.symm
  left_inv a := by rw [← F.map_comp]; exact map_eq_id (by simp) a
  right_inv a := by rw [← F.map_comp]; exact map_eq_id (by simp) a

/-- `f_n`, the number of structures on a set with `n` elements. -/
def num (n : ℕ) : ℕ := Nat.card (F.S (Fin n))

lemma card_S {n : ℕ} (h : Nat.card U = n) : Nat.card (F.S U) = F.num n :=
  Nat.card_congr (F.tr (Finite.equivFinOfCardEq h))

/-- The exponential series `F(x) = ∑ f_n xⁿ / n!`. -/
def egs : PowerSeries ℚ := PowerSeries.mk fun n => (F.num n : ℚ) / n !

variable {F G} in
lemma Iso.egs_eq (i : Iso F G) : F.egs = G.egs := by
  ext n; simp only [egs, PowerSeries.coeff_mk, num, Nat.card_congr (i.e (Fin n))]

/-! ### Sum, product, derivative -/

/-- `(F + G)[U]` is the disjoint union. -/
def sum : Species where
  S U _ := F.S U ⊕ G.S U
  fin U _ := inferInstance
  map σ := Sum.map (F.map σ) (G.map σ)
  map_id := by rintro U _ (a | a) <;> simp [map_id]
  map_comp := by rintro U V W _ _ _ σ τ (a | a) <;> simp [map_comp]

/-- A product structure: `U = U₁ ⊔ U₂` with an `F`-structure on `U₁` and a `G`-structure on `U₂`. -/
@[ext] structure ProdS (U : Type) [Finite U] where
  s : Set U
  a : F.S {u // u ∈ s}
  b : G.S {u // u ∉ s}

variable {F G}
/-- The transport of product structures. -/
def ProdS.map (σ : U ≃ V) (x : ProdS F G U) : ProdS F G V where
  s := {v | σ.symm v ∈ x.s}
  a := F.map (σ.subtypeEquiv fun u => by simp) x.a
  b := G.map (σ.subtypeEquiv fun u => by simp) x.b

/-- When a product structure is carried to another one. -/
lemma ProdS.map_eq (σ : U ≃ V) (x : ProdS F G U) (y : ProdS F G V) :
    x.map σ = y ↔ ∃ h : ∀ u, u ∈ x.s ↔ σ u ∈ y.s,
      F.map (σ.subtypeEquiv h) x.a = y.a ∧
      G.map (σ.subtypeEquiv fun u => not_congr (h u)) x.b = y.b := by
  constructor
  · rintro rfl
    exact ⟨fun u => by simp [ProdS.map], rfl, rfl⟩
  · rintro ⟨h, ha, hb⟩
    obtain ⟨s, a, b⟩ := y
    obtain rfl : {v | σ.symm v ∈ x.s} = s := by ext v; simp [h]
    change F.map _ x.a = a at ha
    change G.map _ x.b = b at hb
    rw [← ha, ← hb]
    rfl

variable (F G) in
/-- The product of two species. -/
def prod : Species where
  S U _ := ProdS F G U
  fin U _ := .of_equiv (Σ s : Set U, F.S {u // u ∈ s} × G.S {u // u ∉ s})
    ⟨fun x => ⟨x.1, x.2.1, x.2.2⟩, fun x => ⟨x.s, x.a, x.b⟩, fun _ => rfl, fun _ => rfl⟩
  map := ProdS.map
  map_id x := (ProdS.map_eq _ _ _).mpr ⟨fun _ => Iff.rfl, map_eq_id (fun _ => rfl) _,
    map_eq_id (fun _ => rfl) _⟩
  map_comp σ τ x := (ProdS.map_eq _ _ _).mpr ⟨fun u => by simp [ProdS.map],
    by simp only [ProdS.map, ← F.map_comp]; rfl, by simp only [ProdS.map, ← G.map_comp]; rfl⟩

variable (F) in
/-- The derivative `F'[U] = F[U ⊔ {*}]`. -/
def deriv : Species where
  S U _ := F.S (Option U)
  fin U _ := inferInstance
  map σ := F.map σ.optionCongr
  map_id a := map_eq_id (by simp) a
  map_comp σ τ a := by rw [← F.map_comp, Equiv.optionCongr_trans]

lemma egs_sum : (sum F G).egs = F.egs + G.egs := by
  ext n
  simp only [egs, PowerSeries.coeff_mk, map_add, num]
  rw [show Nat.card ((sum F G).S (Fin n)) = _ from Nat.card_sum]
  push_cast; ring

/-- `|(FG)[U]| = ∑ₖ C(n,k) fₖ gₙ₋ₖ`: choose the set `U₁`. -/
lemma num_prod (n : ℕ) : (prod F G).num n =
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, n.choose p.1 * (F.num p.1 * G.num p.2) := by
  have h1 : (prod F G).num n = Nat.card (Σ s : Set (Fin n), F.S {u // u ∈ s} × G.S {u // u ∉ s}) :=
    Nat.card_congr ⟨fun x => ⟨x.s, x.a, x.b⟩, fun x => ⟨x.1, x.2.1, x.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [h1, Nat.card_sigma, ← Equiv.sum_comp Fintype.finsetEquivSet]
  have h2 (s : Finset (Fin n)) : Nat.card (F.S {u // u ∈ Fintype.finsetEquivSet s} ×
      G.S {u // u ∉ Fintype.finsetEquivSet s}) = F.num s.card * G.num (n - s.card) := by
    rw [Nat.card_prod, F.card_S (n := s.card) (by simp), G.card_S (n := n - s.card)
      (by rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]; simp)]
  simp_rw [h2]
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card (fun k => F.num k * G.num (n - k)),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp

lemma egs_prod : (prod F G).egs = F.egs * G.egs := by
  ext n
  rw [PowerSeries.coeff_mul]
  simp only [egs, PowerSeries.coeff_mk]
  rw [num_prod, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨i, j⟩ := p
  obtain rfl : i + j = n := by simpa using hp
  have h' : (((i + j).choose i : ℕ) : ℚ) * i ! * j ! = (i + j)! := by
    rw [Nat.choose_symm_add]; exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i j
  have a4 : (((i + j).choose i : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right i j)).ne'
  push_cast
  rw [← h']
  field_simp

lemma egs_deriv : (deriv F).egs = PowerSeries.derivative F.egs := by
  ext n
  rw [PowerSeries.coeff_derivative]
  simp only [egs, PowerSeries.coeff_mk]
  rw [show (deriv F).num n = F.num (n + 1) from F.card_S (by simp), Nat.factorial_succ]
  push_cast
  field_simp

/-! ### Substitution -/

variable (F G) in
/-- A structure of structures: a partition of `U`, given by its equivalence relation, an
`F`-structure on the set of blocks and a `G`-structure on each block. The blocks are not empty. -/
structure CompS (U : Type) [Finite U] where
  r : Setoid U
  a : F.S (Quotient r)
  b : ∀ c : Quotient r, G.S {u // Quotient.mk r u = c}

lemma block_congr {r : Setoid U} (b : ∀ c : Quotient r, G.S {u // Quotient.mk r u = c})
    {c d : Quotient r} (h : c = d) :
    G.map (Equiv.subtypeEquivRight fun u => by rw [h]) (b c) = b d := by
  subst h; exact map_eq_id (fun _ => rfl) _

/-- The induced bijection of the blocks. -/
def blocks {r : Setoid U} {t : Setoid V} (σ : U ≃ V) (h : ∀ u v, r u v ↔ t (σ u) (σ v)) :
    Quotient r ≃ Quotient t := Quotient.congr σ h

/-- The bijection of one block. -/
def onBlock {r : Setoid U} {t : Setoid V} (σ : U ≃ V) (h : ∀ u v, r u v ↔ t (σ u) (σ v))
    (c : Quotient r) : {u // Quotient.mk r u = c} ≃ {v // Quotient.mk t v = blocks σ h c} :=
  σ.subtypeEquiv fun u => by
    rw [← (blocks σ h).apply_eq_iff_eq]; rfl

omit [Finite U] [Finite V] in
lemma comap_iff (σ : U ≃ V) (r : Setoid U) (u v : U) : r u v ↔ r.comap σ.symm (σ u) (σ v) := by
  simp [Setoid.comap_rel]

def CompS.map (σ : U ≃ V) (x : CompS F G U) : CompS F G V where
  r := x.r.comap σ.symm
  a := F.map (blocks σ (comap_iff σ x.r)) x.a
  b c := G.map (σ.subtypeEquiv fun u => by
    rw [← (blocks σ (comap_iff σ x.r)).apply_eq_iff_eq, Equiv.apply_symm_apply]; rfl)
    (x.b ((blocks σ (comap_iff σ x.r)).symm c))

lemma CompS.map_b (σ : U ≃ V) (x : CompS F G U) (c : Quotient x.r) :
    G.map (onBlock σ (comap_iff σ x.r) c) (x.b c) =
      (x.map σ).b (blocks σ (comap_iff σ x.r) c) := by
  simp only [CompS.map]
  rw [← block_congr x.b ((Equiv.symm_apply_apply (blocks σ (comap_iff σ x.r)) c).symm),
    ← G.map_comp]
  rfl

/-- When a structure of structures is carried to another one. -/
lemma CompS.map_eq (σ : U ≃ V) (x : CompS F G U) (y : CompS F G V) :
    x.map σ = y ↔ ∃ h : ∀ u v, x.r u v ↔ y.r (σ u) (σ v),
      F.map (blocks σ h) x.a = y.a ∧
      ∀ c, G.map (onBlock σ h c) (x.b c) = y.b (blocks σ h c) := by
  constructor
  · rintro rfl
    exact ⟨comap_iff σ x.r, rfl, x.map_b σ⟩
  · rintro ⟨h, ha, hb⟩
    obtain ⟨t, a, b⟩ := y
    obtain rfl : x.r.comap σ.symm = t := by
      ext u v; rw [Setoid.comap_rel, h]; simp
    change F.map _ x.a = a at ha
    have hb' : (x.map σ).b = b := by
      funext c
      obtain ⟨c, rfl⟩ := (blocks σ h).surjective c
      exact (x.map_b σ c).symm.trans (hb c)
    rw [← ha, ← hb']
    rfl

instance : Finite (Setoid U) := .of_injective (fun r => r.r) fun _ _ h => Setoid.ext fun a b =>
  iff_of_eq (congrFun (congrFun h a) b)

variable (F G) in
def CompS.equiv (U : Type) [Finite U] : CompS F G U ≃
    (Σ r : Setoid U, F.S (Quotient r) × ∀ c : Quotient r, G.S {u // Quotient.mk r u = c}) :=
  ⟨fun x => ⟨x.r, x.a, x.b⟩, fun x => ⟨x.1, x.2.1, x.2.2⟩, fun _ => rfl, fun _ => rfl⟩

variable (F G) in
/-- The substitution `F ∘ G`. -/
def comp : Species where
  S U _ := CompS F G U
  fin U _ := .of_equiv _ (CompS.equiv F G U).symm
  map := CompS.map
  map_id x := (CompS.map_eq _ _ _).mpr ⟨fun _ _ => Iff.rfl,
    map_eq_id (fun c => Quotient.inductionOn c fun _ => rfl) _, fun c => by
      have e : c = blocks (r := x.r) (t := x.r) (Equiv.refl _) (fun _ _ => Iff.rfl) c :=
        Quotient.inductionOn c fun _ => rfl
      exact Eq.trans rfl (block_congr x.b e)⟩
  map_comp σ τ x := by
    obtain ⟨h, ha, hb⟩ := (CompS.map_eq σ x _).mp rfl
    obtain ⟨h', ha', hb'⟩ := (CompS.map_eq τ (x.map σ) _).mp rfl
    have h2 : ∀ u v, x.r u v ↔ ((x.map σ).map τ).r (σ.trans τ u) (σ.trans τ v) :=
      fun u v => (h u v).trans (h' _ _)
    refine (CompS.map_eq _ _ _).mpr ⟨h2, ?_, fun c => ?_⟩
    · rw [← ha', ← ha, ← F.map_comp]
      congr 1
      ext c; exact Quotient.inductionOn c fun _ => rfl
    · have e : blocks τ h' (blocks σ h c) = blocks (σ.trans τ) h2 c :=
        Quotient.inductionOn c fun _ => rfl
      refine Eq.trans ?_ (block_congr ((x.map σ).map τ).b e)
      rw [← hb', ← hb, ← G.map_comp, ← G.map_comp]
      rfl

/-! The series of `F ∘ G`. Lists of `k` blocks are maps `U → Fin k`. -/

section Count
variable (g : ℕ → ℕ)

/-- The number of ways to choose `k` disjoint blocks with union `U`, some of them perhaps empty,
and one of `g(m)` structures on each block with `m` elements. -/
def lists (k : ℕ) (U : Type) [Finite U] : ℕ :=
  letI := Fintype.ofFinite U
  ∑ f : U → Fin k, ∏ i, g (Nat.card {u // f u = i})

lemma lists_eq (k : ℕ) [Fintype (U → Fin k)] :
    lists g k U = ∑ f : U → Fin k, ∏ i, g (Nat.card {u // f u = i}) := by
  unfold lists; exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

/-- The last step of a list: the points outside one block, and a shorter list on them. -/
def cons {k : ℕ} (x : Σ s : Set U, ({u // u ∈ s} → Fin k)) (u : U) : Fin (k + 1) :=
  if m : u ∈ x.1 then (x.2 ⟨u, m⟩).succ else 0

omit [Finite U] in
lemma cons_bij {k : ℕ} : Function.Bijective (cons (U := U) (k := k)) := by
  have mem (x : Σ s : Set U, ({u // u ∈ s} → Fin k)) (u : U) : u ∈ x.1 ↔ cons x u ≠ 0 := by
    unfold cons; split_ifs with m <;> simp [m]
  constructor
  · rintro ⟨s, f⟩ ⟨t, g⟩ h
    obtain rfl : s = t := by
      ext u; rw [mem ⟨s, f⟩, mem ⟨t, g⟩, h]
    congr 1
    funext ⟨u, m⟩
    have := congrFun h u
    simp only [cons, dite_eq_left m] at this
    exact Fin.succ_injective _ this
  · intro f
    refine ⟨⟨{u | f u ≠ 0}, fun u => (f u.1).pred u.2⟩, ?_⟩
    funext u
    unfold cons
    split_ifs with m
    · exact Fin.succ_pred _ m
    · exact (not_not.mp m).symm

lemma lists_succ (k n : ℕ) (hU : Nat.card U = n) (l : ℕ → ℕ)
    (hl : ∀ (W : Type) [Finite W], lists g k W = l (Nat.card W)) :
    lists g (k + 1) U = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, n.choose p.1 * (l p.1 * g p.2) := by
  let := Fintype.ofFinite U
  have h (s : Set U) : ∑ f : {u // u ∈ s} → Fin k, ∏ i, g (Nat.card {u // cons ⟨s, f⟩ u = i}) =
      l (Nat.card {u // u ∈ s}) * g (Nat.card {u // u ∉ s}) := by
    rw [← hl, lists_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Fin.prod_univ_succ, mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => congrArg g (Nat.card_congr ?_)
      refine ⟨fun u => ⟨⟨u.1, ?_⟩, ?_⟩, fun u => ⟨u.1.1, ?_⟩, fun _ => rfl, fun _ => rfl⟩
      · by_contra m
        have := u.2; simp only [cons, dite_eq_right m] at this
        exact (Fin.succ_ne_zero i) this.symm
      · by_cases m : u.1 ∈ s
        · have := u.2; simp only [cons, dite_eq_left m] at this
          exact Fin.succ_injective _ this
        · have := u.2; simp only [cons, dite_eq_right m] at this
          exact absurd this.symm (Fin.succ_ne_zero i)
      · simp only [cons, dite_eq_left u.1.2]; rw [u.2]
    · refine congrArg g (Nat.card_congr (Equiv.subtypeEquivRight fun u => ?_))
      unfold cons; split_ifs with m <;> simp [m]
  rw [lists_eq, ← (Equiv.ofBijective _ (cons_bij (U := U) (k := k))).sum_comp, Fintype.sum_sigma]
  simp only [Equiv.ofBijective_apply]
  simp_rw [h]
  rw [← Equiv.sum_comp Fintype.finsetEquivSet]
  have h2 (s : Finset U) : l (Nat.card {u // u ∈ Fintype.finsetEquivSet s}) *
      g (Nat.card {u // u ∉ Fintype.finsetEquivSet s}) = l s.card * g (n - s.card) := by
    congr 2
    · simp
    · rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, ← hU]; simp
  simp_rw [h2]
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card (fun k => l k * g (n - k)),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [← hU]

/-- The number of lists of `k` blocks with structures is `n!` times the coefficient of `xⁿ` in the
`k`-th power of the series. -/
lemma lists_coeff (k : ℕ) : ∀ (U : Type) [Finite U], (lists g k U : ℚ) =
    (Nat.card U)! * PowerSeries.coeff (Nat.card U)
      ((PowerSeries.mk fun n => (g n : ℚ) / n !) ^ k) := by
  induction k with
  | zero =>
    intro U _
    let := Fintype.ofFinite U
    rw [pow_zero, PowerSeries.coeff_one, lists_eq]
    split_ifs with h
    · have : IsEmpty U := Finite.card_eq_zero_iff.mp h
      simp
    · have : Nonempty U := by
        by_contra e; rw [not_nonempty_iff] at e; exact h Nat.card_of_isEmpty
      simp
  | succ k ih =>
    intro U _
    set A := PowerSeries.mk fun n => (g n : ℚ) / n ! with hA
    have hl (W : Type) [Finite W] : lists g k W = lists g k (Fin (Nat.card W)) := by
      have := ih W
      have h2 := ih (Fin (Nat.card W))
      rw [Nat.card_fin, ← this] at h2
      exact_mod_cast h2.symm
    rw [lists_succ g k _ rfl (fun n => lists g k (Fin n)) hl, pow_succ, PowerSeries.coeff_mul,
      Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨i, j⟩ := p
    obtain h : i + j = Nat.card U := by simpa using hp
    have h2 := ih (Fin i)
    rw [Nat.card_fin] at h2
    push_cast
    rw [h2, ← h, hA, PowerSeries.coeff_mk, ← hA]
    have h' : (((i + j).choose i : ℕ) : ℚ) * i ! * j ! = (i + j)! := by
      rw [Nat.choose_symm_add]; exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i j
    rw [← h']
    field_simp

/-- The structures on the blocks of a partition. -/
def onBlocks (r : Setoid U) : ℕ :=
  letI := Fintype.ofFinite (Quotient r)
  ∏ c : Quotient r, g (Nat.card {u // Quotient.mk r u = c})

/-- Each partition with `k` blocks belongs to `k!` lists. -/
lemma lists_partitions (g0 : g 0 = 0) (k : ℕ) [Fintype (Setoid U)] : lists g k U =
    ∑ r : Setoid U, if Nat.card (Quotient r) = k then k ! * onBlocks g r else 0 := by
  let := Fintype.ofFinite U
  rw [lists_eq, ← Finset.sum_fiberwise Finset.univ (fun f : U → Fin k => Setoid.ker f)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun f : U → Fin k => Function.Surjective f)]
  have zero : ∑ f ∈ (Finset.univ.filter fun f : U → Fin k => Setoid.ker f = r).filter
      (fun f => ¬ Function.Surjective f), ∏ i, g (Nat.card {u // f u = i}) = 0 := by
    refine Finset.sum_eq_zero fun f hf => ?_
    have hf := (Finset.mem_filter.mp hf).2
    simp only [Function.Surjective, not_forall] at hf
    obtain ⟨i, hi⟩ := hf
    have : IsEmpty {u // f u = i} := ⟨fun u => hi ⟨u.1, u.2⟩⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Nat.card_of_isEmpty, g0])
  rw [zero, add_zero]
  have val (f : U → Fin k) (hf : f ∈ (Finset.univ.filter fun f : U → Fin k => Setoid.ker f = r).filter
      (fun f => Function.Surjective f)) : ∏ i, g (Nat.card {u // f u = i}) = onBlocks g r := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    obtain ⟨rfl, hs⟩ := hf
    unfold onBlocks
    let := Fintype.ofFinite (Quotient (Setoid.ker f))
    rw [← (Setoid.quotientKerEquivOfSurjective f hs).prod_comp]
    refine Finset.prod_congr rfl fun c _ => congrArg g (Nat.card_congr
      (Equiv.subtypeEquivRight fun u => ?_))
    rw [← (Setoid.quotientKerEquivOfSurjective f hs).apply_eq_iff_eq]
    rfl
  rw [Finset.sum_congr rfl val, Finset.sum_const, smul_eq_mul]
  have cnt : ((Finset.univ.filter fun f : U → Fin k => Setoid.ker f = r).filter
      (fun f => Function.Surjective f)).card = Nat.card (Quotient r ≃ Fin k) := by
    let := Fintype.ofFinite (Quotient r ≃ Fin k)
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    symm
    refine Finset.card_bij (fun e _ u => e (Quotient.mk r u)) (fun e _ => ?_) (fun e _ e' _ h => ?_)
      (fun f hf => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Setoid.ext fun u v => e.injective.eq_iff.trans Quotient.eq,
        e.surjective.comp Quotient.mk_surjective⟩
    · ext c; exact Quotient.inductionOn c fun u => congrArg Fin.val (congrFun h u)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      obtain ⟨rfl, hs⟩ := hf
      exact ⟨Setoid.quotientKerEquivOfSurjective f hs, Finset.mem_univ _, rfl⟩
  rw [cnt]
  split_ifs with h
  · congr 1
    let e : Quotient r ≃ Fin k := Finite.equivFinOfCardEq h
    let := Fintype.ofFinite (Quotient r)
    rw [Nat.card_eq_fintype_card, Fintype.card_equiv e, ← Nat.card_eq_fintype_card, h]
  · have : IsEmpty (Quotient r ≃ Fin k) := ⟨fun e => h (by rw [Nat.card_congr e, Nat.card_fin])⟩
    rw [Nat.card_of_isEmpty, zero_mul]

end Count

lemma num_comp (n : ℕ) [Fintype (Setoid (Fin n))] : (comp F G).num n =
    ∑ r : Setoid (Fin n), F.num (Nat.card (Quotient r)) * onBlocks G.num r := by
  rw [num, show Nat.card ((comp F G).S (Fin n)) = _ from Nat.card_congr (CompS.equiv F G (Fin n)),
    Nat.card_sigma]
  refine Finset.sum_congr (by ext; simp) fun r _ => ?_
  let := Fintype.ofFinite (Quotient r)
  rw [Nat.card_prod, F.card_S rfl, Nat.card_pi]
  congr 1
  exact Finset.prod_congr rfl fun c _ => G.card_S rfl

/-- The exponential series of `F ∘ G` is `F(G(x))`, if there is no `G`-structure on `∅`. -/
lemma egs_comp (g0 : G.num 0 = 0) : (comp F G).egs = F.egs.subst G.egs := by
  have c0 : PowerSeries.constantCoeff G.egs = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [egs, g0]
  ext n
  let := Fintype.ofFinite (Setoid (Fin n))
  rw [PowerSeries.coeff_subst' (.of_constantCoeff_zero' c0),
    finsum_eq_sum_of_support_subset (s := Finset.range (n + 1))]
  · have term (k : ℕ) : PowerSeries.coeff k F.egs • PowerSeries.coeff n (G.egs ^ k) =
        ∑ r : Setoid (Fin n), if Nat.card (Quotient r) = k then
          (F.num k * onBlocks G.num r : ℚ) / n ! else 0 := by
      have h := lists_coeff G.num k (Fin n)
      rw [lists_partitions G.num g0, Nat.card_fin] at h
      change _ = (n ! : ℚ) * PowerSeries.coeff n (G.egs ^ k) at h
      have : PowerSeries.coeff n (G.egs ^ k) = (∑ r : Setoid (Fin n),
          if Nat.card (Quotient r) = k then (k ! * onBlocks G.num r : ℚ) else 0) / n ! := by
        rw [eq_div_iff (by positivity), mul_comm, ← h]
        push_cast; rfl
      rw [this, egs, PowerSeries.coeff_mk, smul_eq_mul, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs
      · field_simp
      · simp
    simp_rw [term]
    rw [Finset.sum_comm, egs, PowerSeries.coeff_mk, num_comp, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    have : Nat.card (Quotient r) < n + 1 := by
      have := Nat.card_le_card_of_surjective _ (Quotient.mk_surjective (s := r))
      rw [Nat.card_fin] at this; omega
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr this)]
    push_cast; rfl
  · intro k hk
    by_contra h
    apply hk
    have d : (PowerSeries.X : PowerSeries ℚ) ^ k ∣ G.egs ^ k :=
      pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr c0) k
    have h : n < k := by simpa using h
    change PowerSeries.coeff k F.egs • PowerSeries.coeff n (G.egs ^ k) = 0
    rw [PowerSeries.X_pow_dvd_iff.mp d n h, smul_zero]


/-! ### Isomorphisms and the basic species -/

/-- A natural family of bijective maps is an isomorphism. -/
def Iso.ofBijective (f : ∀ (U : Type) [Finite U], F.S U → G.S U)
    (nat : ∀ {U V : Type} [Finite U] [Finite V] (σ : U ≃ V) (a : F.S U),
      f V (F.map σ a) = G.map σ (f U a))
    (inj : ∀ (U : Type) [Finite U], Function.Injective (f U))
    (sur : ∀ (U : Type) [Finite U], Function.Surjective (f U)) : Iso F G where
  e U _ := Equiv.ofBijective (f U) ⟨inj U, sur U⟩
  nat σ a := nat σ a

/-- Isomorphic second factors give isomorphic products. -/
def Iso.prodRight {H : Species} (i : Iso G H) : Iso (prod F G) (prod F H) := Iso.ofBijective
  (fun U _ (x : ProdS F G U) => (⟨x.s, x.a, i.e _ x.b⟩ : ProdS F H U))
  (fun σ x => Eq.symm <| (ProdS.map_eq (F := F) (G := H) σ _ _).mpr
    ⟨fun u => by simp [prod, ProdS.map], rfl, (i.nat _ _).symm⟩)
  (fun U _ (x : ProdS F G U) (y : ProdS F G U) h => by
    obtain ⟨s, a, b⟩ := x
    obtain ⟨s', a', b'⟩ := y
    have h : (⟨s, a, i.e _ b⟩ : ProdS F H U) = ⟨s', a', i.e _ b'⟩ := h
    rw [ProdS.mk.injEq] at h
    obtain ⟨rfl, h1, h2⟩ := h
    rw [eq_of_heq h1, (i.e _).injective (eq_of_heq h2)])
  (fun U _ (x : ProdS F H U) => ⟨⟨x.s, x.a, (i.e _).symm x.b⟩, by simp; rfl⟩)

/-- Isomorphic species of blocks give isomorphic substitutions. -/
def Iso.compRight {H : Species} (i : Iso G H) : Iso (comp F G) (comp F H) := Iso.ofBijective
  (fun U _ (x : CompS F G U) => (⟨x.r, x.a, fun c => i.e _ (x.b c)⟩ : CompS F H U))
  (fun σ x => Eq.symm <| (CompS.map_eq (F := F) (G := H) σ _ _).mpr
    ⟨comap_iff σ x.r, rfl, fun c => by
      refine (i.nat _ _).symm.trans (congrArg _ (x.map_b σ c))⟩)
  (fun U _ (x : CompS F G U) (y : CompS F G U) h => by
    obtain ⟨r, a, b⟩ := x
    obtain ⟨r', a', b'⟩ := y
    have h : (⟨r, a, fun c => i.e _ (b c)⟩ : CompS F H U) = ⟨r', a', fun c => i.e _ (b' c)⟩ := h
    rw [CompS.mk.injEq] at h
    obtain ⟨rfl, h1, h2⟩ := h
    rw [eq_of_heq h1]
    congr 1
    funext c
    exact (i.e _).injective (congrFun (eq_of_heq h2) c))
  (fun U _ (x : CompS F H U) => ⟨⟨x.r, x.a, fun c => (i.e _).symm (x.b c)⟩, by simp; rfl⟩)

/-- A species with at most one structure on each set, namely on the sets with the property `P`. -/
def one (P : ℕ → Prop) : Species where
  S U _ := {_x : Unit // P (Nat.card U)}
  fin U _ := inferInstance
  map σ a := ⟨(), by rw [← Nat.card_congr σ]; exact a.2⟩
  map_id _ := rfl
  map_comp _ _ _ := rfl

instance (P : ℕ → Prop) (U : Type) [Finite U] : Subsingleton ((one P).S U) :=
  inferInstanceAs (Subsingleton {_x : Unit // P (Nat.card U)})

/-- `E` has one structure on each set. -/
abbrev E : Species := one fun _ => True
/-- `X` has one structure on each set with one element and none on others. -/
abbrev X : Species := one fun n => n = 1
/-- `1` has one structure on `∅` only. -/
abbrev I : Species := one fun n => n = 0
/-- `E₊` has one structure on each nonempty set. -/
abbrev Ep : Species := one fun n => n ≠ 0

lemma num_one (P : ℕ → Prop) (n : ℕ) : (one P).num n = if P n then 1 else 0 := by
  change Nat.card {_x : Unit // P (Nat.card (Fin n))} = _
  rw [Nat.card_fin]
  split_ifs with h <;> simp [h]

lemma egs_E : E.egs = PowerSeries.exp ℚ := by
  ext n; simp [egs, num_one, PowerSeries.coeff_exp]

lemma egs_X : X.egs = PowerSeries.X := by
  ext n
  rw [egs, PowerSeries.coeff_mk, num_one, PowerSeries.coeff_X]
  split_ifs with h <;> simp [h]

lemma egs_I : I.egs = 1 := by
  ext n
  rw [egs, PowerSeries.coeff_mk, num_one, PowerSeries.coeff_one]
  split_ifs with h <;> simp [h]

lemma egs_Ep : Ep.egs = PowerSeries.exp ℚ - 1 := by
  ext n
  rw [egs, PowerSeries.coeff_mk, num_one, map_sub, PowerSeries.coeff_exp, PowerSeries.coeff_one]
  by_cases h : n = 0 <;> simp [h]

end Species
end
end Arche.Lessons.Examples.Shared
