import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Order.FixedPoints
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-!
# Generation from below, by stages

Certificates for two proofs of the order cluster on closure under finitary rules. A rule is a pair
`(F, x)` of a finite set of premises and a conclusion. The closure of `A` is defined from above, as the
intersection of the closed sets containing `A`; both proofs show that it is the union of the stages.
-/

namespace Arche.Lessons.GroupProofs.Order.GenerationByStages

variable {X : Type*}

/-- `ℛ(B)`: the conclusions of the rules whose premises lie in `B`. -/
def round (R : Set (Finset X × X)) (B : Set X) : Set X :=
  {x | ∃ F : Finset X, (F, x) ∈ R ∧ (F : Set X) ⊆ B}

/-- `B` contains the conclusion of every rule whose premises it contains. -/
def Closed (R : Set (Finset X × X)) (B : Set X) : Prop :=
  ∀ (F : Finset X) (x : X), (F, x) ∈ R → (F : Set X) ⊆ B → x ∈ B

/-- The closure operator of the family of closed sets. -/
def cl (R : Set (Finset X × X)) (A : Set X) : Set X := ⋂₀ {C | Closed R C ∧ A ⊆ C}

/-- The stages `A₀ = A` and `A_{n+1} = A_n ∪ ℛ(A_n)`. -/
def stage (R : Set (Finset X × X)) (A : Set X) : ℕ → Set X
  | 0 => A
  | n + 1 => stage R A n ∪ round R (stage R A n)

theorem closed_iff (R : Set (Finset X × X)) (B : Set X) : Closed R B ↔ round R B ⊆ B :=
  ⟨fun h x ⟨F, hF, hFB⟩ => h F x hF hFB, fun h F _ hF hFB => h ⟨F, hF, hFB⟩⟩

theorem round_mono (R : Set (Finset X × X)) {B B' : Set X} (h : B ⊆ B') :
    round R B ⊆ round R B' := fun _ ⟨F, hF, hFB⟩ => ⟨F, hF, hFB.trans h⟩

/-- Statement 1: an intersection of closed sets is closed. -/
theorem closed_sInter (R : Set (Finset X × X)) (𝒢 : Set (Set X)) (h : ∀ C ∈ 𝒢, Closed R C) :
    Closed R (⋂₀ 𝒢) := fun F x hF hsub C hC =>
  h C hC F x hF fun _ hy => hsub hy C hC

theorem cl_closed (R : Set (Finset X × X)) (A : Set X) : Closed R (cl R A) :=
  closed_sInter R _ fun _ hC => hC.1

theorem subset_cl (R : Set (Finset X × X)) (A : Set X) : A ⊆ cl R A :=
  fun _ hx _ hC => hC.2 hx

theorem cl_subset {R : Set (Finset X × X)} {A C : Set X} (hC : Closed R C) (hA : A ⊆ C) :
    cl R A ⊆ C := fun _ hx => hx C ⟨hC, hA⟩

/-- The closure is recognised as the least closed set containing `A`. -/
theorem cl_eq {R : Set (Finset X × X)} {A U : Set X} (hU : Closed R U) (hA : A ⊆ U)
    (hleast : ∀ C, Closed R C → A ⊆ C → U ⊆ C) : cl R A = U :=
  Set.Subset.antisymm (cl_subset hU hA) (hleast _ (cl_closed R A) (subset_cl R A))

theorem stage_succ_subset (R : Set (Finset X × X)) (A : Set X) (n : ℕ) :
    stage R A n ⊆ stage R A (n + 1) := fun _ hx => Or.inl hx

theorem stage_mono (R : Set (Finset X × X)) (A : Set X) {m n : ℕ} (h : m ≤ n) :
    stage R A m ⊆ stage R A n := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans (stage_succ_subset R A _)

/-- A finite set in the union of an increasing sequence lies in one of its members. -/
theorem finite_in_one {B : ℕ → Set X} (hB : ∀ m n, m ≤ n → B m ⊆ B n) (F : Finset X)
    (hF : (F : Set X) ⊆ ⋃ n, B n) : ∃ N, (F : Set X) ⊆ B N := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a F _ ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hF
    obtain ⟨N, hN⟩ := ih hF.2
    obtain ⟨M, hM⟩ := Set.mem_iUnion.mp hF.1
    refine ⟨max M N, ?_⟩
    rw [Finset.coe_insert, Set.insert_subset_iff]
    exact ⟨hB _ _ (le_max_left M N) hM, hN.trans (hB _ _ (le_max_right M N))⟩

/-- Statement 2, Proof A: the union of the stages is closed, and lies in each closed set containing
`A`. -/
theorem cl_eq_stages (R : Set (Finset X × X)) (A : Set X) : cl R A = ⋃ n, stage R A n := by
  apply cl_eq
  · intro F x hF hsub
    obtain ⟨N, hN⟩ := finite_in_one (fun _ _ h => stage_mono R A h) F hsub
    exact Set.mem_iUnion.mpr ⟨N + 1, Or.inr ⟨F, hF, hN⟩⟩
  · exact Set.subset_iUnion (stage R A) 0
  · intro C hC hA
    refine Set.iUnion_subset fun n => ?_
    induction n with
    | zero => exact hA
    | succ n ih =>
      exact Set.union_subset ih ((round_mono R ih).trans ((closed_iff R C).mp hC))

theorem stage_mono_start (R : Set (Finset X × X)) {A A' : Set X} (h : A ⊆ A') (n : ℕ) :
    stage R A n ⊆ stage R A' n := by
  induction n with
  | zero => exact h
  | succ n ih => exact Set.union_subset_union ih (round_mono R ih)

/-- Statement 3 at one stage: an element of the `n`-th stage of `A` lies in the `n`-th stage of a finite
part of `A`. -/
theorem stage_finite (R : Set (Finset X × X)) (A : Set X) (n : ℕ) :
    ∀ x ∈ stage R A n, ∃ F : Finset X, (F : Set X) ⊆ A ∧ x ∈ stage R (F : Set X) n := by
  classical
  induction n with
  | zero =>
    intro x hx
    exact ⟨{x}, by simpa using (show x ∈ A from hx), by simp [stage]⟩
  | succ n ih =>
    rintro x (hx | ⟨F', hF', hsub⟩)
    · obtain ⟨F, hF, hxF⟩ := ih x hx
      exact ⟨F, hF, Or.inl hxF⟩
    · choose! f hf hmem using ih
      refine ⟨F'.biUnion f, ?_, Or.inr ⟨F', hF', fun y hy => ?_⟩⟩
      · intro z hz
        obtain ⟨y, hy, hzy⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hz)
        exact hf y (hsub hy) hzy
      · refine stage_mono_start R ?_ n (hmem y (hsub hy))
        exact fun z hz => Finset.mem_biUnion.mpr ⟨y, hy, hz⟩

open Classical in
/-- The rules of an operation with `n` arguments; a constant is the case `n = 0`. -/
noncomputable def opRules {n : ℕ} (op : (Fin n → X) → X) : Set (Finset X × X) :=
  {p | ∃ a : Fin n → X, p = (Finset.univ.image a, op a)}

/-- Closed under the rules of an operation means closed under the operation. -/
theorem closed_opRules {n : ℕ} (op : (Fin n → X) → X) (B : Set X) :
    Closed (opRules op) B ↔ ∀ a : Fin n → X, (∀ i, a i ∈ B) → op a ∈ B := by
  classical
  constructor
  · intro h a ha
    refine h _ _ ⟨a, rfl⟩ ?_
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact ha i
  · rintro h F x ⟨a, he⟩ hsub
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp he
    exact h a fun i => hsub (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))

theorem closed_union (R R' : Set (Finset X × X)) (B : Set X) :
    Closed (R ∪ R') B ↔ Closed R B ∧ Closed R' B :=
  ⟨fun h => ⟨fun F x hF => h F x (Or.inl hF), fun F x hF => h F x (Or.inr hF)⟩,
    fun h F x hF => hF.elim (h.1 F x) (h.2 F x)⟩

variable {G : Type*} [Group G]

/-- The rules of the product, the inverse and the identity. -/
noncomputable def groupRules (G : Type*) [Group G] : Set (Finset G × G) :=
  opRules (n := 2) (fun a => a 0 * a 1) ∪ opRules (n := 1) (fun a => (a 0)⁻¹) ∪
    opRules (n := 0) (fun _ => 1)

/-- The rules of a group together with the conjugations. -/
noncomputable def normalRules (G : Type*) [Group G] : Set (Finset G × G) :=
  groupRules G ∪ ⋃ g : G, opRules (n := 1) (fun a => g * a 0 * g⁻¹)

theorem closed_groupRules (B : Set G) :
    Closed (groupRules G) B ↔ ∃ H : Subgroup G, (H : Set G) = B := by
  unfold groupRules
  rw [closed_union, closed_union, closed_opRules, closed_opRules, closed_opRules]
  constructor
  · rintro ⟨⟨hmul, hinv⟩, hone⟩
    refine ⟨{ carrier := B, mul_mem' := fun {a b} ha hb => ?_, one_mem' := ?_,
              inv_mem' := fun {a} ha => ?_ }, rfl⟩
    · exact hmul ![a, b] (by intro i; fin_cases i <;> assumption)
    · exact hone ![] (fun i => i.elim0)
    · exact hinv ![a] (by intro i; fin_cases i; assumption)
  · rintro ⟨H, rfl⟩
    exact ⟨⟨fun a ha => H.mul_mem (ha 0) (ha 1), fun a ha => H.inv_mem (ha 0)⟩,
      fun _ _ => H.one_mem⟩

theorem closed_normalRules (B : Set G) :
    Closed (normalRules G) B ↔ ∃ N : Subgroup G, N.Normal ∧ (N : Set G) = B := by
  unfold normalRules
  rw [closed_union, closed_groupRules]
  constructor
  · rintro ⟨⟨H, rfl⟩, hconj⟩
    refine ⟨H, ⟨fun x hx g => ?_⟩, rfl⟩
    have hg : Closed (opRules (n := 1) (fun a : Fin 1 → G => g * a 0 * g⁻¹)) (H : Set G) :=
      fun F y hF => hconj F y (Set.mem_iUnion.mpr ⟨g, hF⟩)
    exact (closed_opRules _ _).mp hg ![x] (by intro i; fin_cases i; exact hx)
  · rintro ⟨N, hN, rfl⟩
    refine ⟨⟨N, rfl⟩, fun F y hF => ?_⟩
    obtain ⟨g, hg⟩ := Set.mem_iUnion.mp hF
    exact (closed_opRules _ _).mpr (fun a ha => hN.conj_mem _ (ha 0) g) F y hg

/-- The products of finitely many elements of `T`, the empty product included. -/
def products (T : Set G) : Set G := {x | ∃ l : List G, (∀ y ∈ l, y ∈ T) ∧ l.prod = x}

/-- The products of elements of `T` form a subgroup when `T` contains the inverses of its elements. -/
def productsSubgroup (T : Set G) (hT : ∀ y ∈ T, y⁻¹ ∈ T) : Subgroup G where
  carrier := products T
  one_mem' := ⟨[], by simp, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨l, hl, rfl⟩ ⟨l', hl', rfl⟩
    refine ⟨l ++ l', fun y hy => ?_, List.prod_append⟩
    exact (List.mem_append.mp hy).elim (hl y) (hl' y)
  inv_mem' := by
    rintro _ ⟨l, hl, rfl⟩
    refine ⟨(l.map fun x => x⁻¹).reverse, fun y hy => ?_, (List.prod_inv_reverse l).symm⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hy)
    exact hT x (hl x hx)

theorem products_subset {T : Set G} (H : Subgroup G) (hT : T ⊆ H) : products T ⊆ H := by
  rintro _ ⟨l, hl, rfl⟩
  exact H.list_prod_mem fun y hy => hT (hl y hy)

/-- The elements of `S` and their inverses. -/
def letters (S : Set G) : Set G := {x | x ∈ S ∨ x⁻¹ ∈ S}

/-- The conjugates of the elements of `S` and of their inverses. -/
def conjLetters (S : Set G) : Set G := {y | ∃ g : G, ∃ x ∈ letters S, y = g * x * g⁻¹}

theorem letters_inv {S : Set G} {x : G} (hx : x ∈ letters S) : x⁻¹ ∈ letters S :=
  hx.elim (fun h => Or.inr (by rwa [inv_inv])) Or.inl

theorem letters_subset {S : Set G} (H : Subgroup G) (hS : S ⊆ H) : letters S ⊆ H := by
  rintro x (hx | hx)
  · exact hS hx
  · exact (H.inv_mem_iff).mp (hS hx)

theorem closure_eq_products (S : Set G) :
    ((Subgroup.closure S : Subgroup G) : Set G) = products (letters S) := by
  apply Set.Subset.antisymm
  · exact (Subgroup.closure_le (K := productsSubgroup (letters S) fun _ h => letters_inv h)).mpr
      fun x hx => ⟨[x], by simpa using (show x ∈ letters S from Or.inl hx), by simp⟩
  · exact products_subset _ (letters_subset _ Subgroup.subset_closure)

theorem conjLetters_inv {S : Set G} : ∀ y ∈ conjLetters S, y⁻¹ ∈ conjLetters S := by
  rintro _ ⟨g, x, hx, rfl⟩
  exact ⟨g, x⁻¹, letters_inv hx, by group⟩

theorem products_conj {S : Set G} {x : G} (hx : x ∈ products (conjLetters S)) (h : G) :
    h * x * h⁻¹ ∈ products (conjLetters S) := by
  obtain ⟨l, hl, rfl⟩ := hx
  refine ⟨l.map (MulAut.conj h), fun y hy => ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨g, x, hx, rfl⟩ := hl z hz
    exact ⟨h * g, x, hx, by simp [mul_assoc]⟩
  · rw [← map_list_prod, MulAut.conj_apply]

theorem normalClosure_eq_products (S : Set G) :
    ((Subgroup.normalClosure S : Subgroup G) : Set G) = products (conjLetters S) := by
  apply Set.Subset.antisymm
  · let W := productsSubgroup (conjLetters S) conjLetters_inv
    have hW : W.Normal := ⟨fun _ hx h => products_conj hx h⟩
    refine Subgroup.normalClosure_le_normal (N := W) fun x hx => ?_
    exact ⟨[x], by
      simpa using (show x ∈ conjLetters S from ⟨1, x, Or.inl hx, by simp⟩), by simp⟩
  · refine products_subset _ ?_
    rintro _ ⟨g, x, hx, rfl⟩
    exact Subgroup.normalClosure_normal.conj_mem _
      (letters_subset _ Subgroup.subset_normalClosure hx) g

theorem cl_groupRules (S : Set G) : cl (groupRules G) S = (Subgroup.closure S : Subgroup G) := by
  apply cl_eq
  · exact (closed_groupRules _).mpr ⟨_, rfl⟩
  · exact Subgroup.subset_closure
  · intro C hC hS
    obtain ⟨H, rfl⟩ := (closed_groupRules C).mp hC
    exact (Subgroup.closure_le (K := H)).mpr hS

theorem cl_normalRules (S : Set G) :
    cl (normalRules G) S = (Subgroup.normalClosure S : Subgroup G) := by
  apply cl_eq
  · exact (closed_normalRules _).mpr ⟨_, Subgroup.normalClosure_normal, rfl⟩
  · exact Subgroup.subset_normalClosure
  · intro C hC hS
    obtain ⟨N, hN, rfl⟩ := (closed_normalRules C).mp hC
    exact Subgroup.normalClosure_le_normal hS

open Classical in
/-- The rules of reflexivity, symmetry and transitivity on the pairs of elements of `Y`. -/
noncomputable def equivRules (Y : Type*) : Set (Finset (Y × Y) × (Y × Y)) :=
  {p | (∃ y, p = (∅, (y, y))) ∨ (∃ y z, p = ({(y, z)}, (z, y))) ∨
    ∃ x y z, p = ({(x, y), (y, z)}, (x, z))}

theorem closed_equivRules {Y : Type*} (B : Set (Y × Y)) :
    Closed (equivRules Y) B ↔ Equivalence fun y z => (y, z) ∈ B := by
  classical
  constructor
  · intro h
    refine ⟨fun y => ?_, fun {y z} hy => ?_, fun {x y z} hx hy => ?_⟩
    · exact h _ _ (Or.inl ⟨y, rfl⟩) (by simp)
    · exact h _ _ (Or.inr (Or.inl ⟨y, z, rfl⟩)) (by simpa using hy)
    · exact h _ _ (Or.inr (Or.inr ⟨x, y, z, rfl⟩)) (by
        rw [Finset.coe_insert, Finset.coe_singleton]
        exact Set.insert_subset hx (Set.singleton_subset_iff.mpr hy))
  · rintro h F p (⟨y, he⟩ | ⟨y, z, he⟩ | ⟨x, y, z, he⟩) hsub
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp he
      exact h.refl y
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp he
      exact h.symm (hsub (by simp))
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp he
      exact h.trans (hsub (by simp) : (x, y) ∈ B) (hsub (by simp) : (y, z) ∈ B)

/-- The pairs joined by a finite zigzag of steps of `A` forwards and backwards. -/
def zigzag {Y : Type*} (A : Set (Y × Y)) : Set (Y × Y) :=
  {p | Relation.ReflTransGen (fun y z => (y, z) ∈ A ∨ (z, y) ∈ A) p.1 p.2}

theorem cl_equivRules {Y : Type*} (A : Set (Y × Y)) : cl (equivRules Y) A = zigzag A := by
  apply cl_eq
  · rw [closed_equivRules]
    refine ⟨fun y => Relation.ReflTransGen.refl, fun {y z} h => ?_, fun h h' => h.trans h'⟩
    change Relation.ReflTransGen _ y z at h
    change Relation.ReflTransGen _ z y
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.head hstep.symm ih
  · rintro ⟨y, z⟩ h
    exact Relation.ReflTransGen.single (Or.inl h)
  · rintro C hC hA ⟨y, z⟩ h
    have hE := (closed_equivRules C).mp hC
    change Relation.ReflTransGen _ y z at h
    induction h with
    | refl => exact hE.refl y
    | tail _ hstep ih =>
      exact hE.trans ih (hstep.elim (fun h => hA h) fun h => hE.symm (hA h))

/-- `grp.order.generated-from-below.proof-the-union-of-the-stages-is-closed`.
Finitely many premises in the union of the stages lie in one stage, so the union is closed; every closed
set containing `A` contains each stage by induction. An element of a stage comes from a finite part of
`A`, by induction on the stage. The products of letters, and of conjugates of letters, are checked to be
the least subgroup and the least normal subgroup containing `S`. -/
theorem generated_from_below :
    (∀ (X : Type*) (R : Set (Finset X × X)),
      (∀ B, Closed R B ↔ round R B ⊆ B) ∧
      (∀ 𝒢 : Set (Set X), (∀ C ∈ 𝒢, Closed R C) → Closed R (⋂₀ 𝒢)) ∧
      (∀ A : Set X, (∀ n, stage R A n ⊆ stage R A (n + 1)) ∧ cl R A = ⋃ n, stage R A n) ∧
      (∀ A : Set X, ∀ x ∈ cl R A, ∃ F : Finset X, (F : Set X) ⊆ A ∧ x ∈ cl R (F : Set X)) ∧
      ∀ (n : ℕ) (op : (Fin n → X) → X) (B : Set X),
        Closed (opRules op) B ↔ ∀ a : Fin n → X, (∀ i, a i ∈ B) → op a ∈ B) ∧
    (∀ (G : Type*) [Group G],
      (∀ B : Set G, Closed (groupRules G) B ↔ ∃ H : Subgroup G, (H : Set G) = B) ∧
      (∀ S : Set G, ((Subgroup.closure S : Subgroup G) : Set G) = ⋃ n, stage (groupRules G) S n ∧
        ((Subgroup.closure S : Subgroup G) : Set G) = products (letters S)) ∧
      (∀ B : Set G, Closed (normalRules G) B ↔ ∃ N : Subgroup G, N.Normal ∧ (N : Set G) = B) ∧
      ∀ S : Set G,
        ((Subgroup.normalClosure S : Subgroup G) : Set G) = ⋃ n, stage (normalRules G) S n ∧
        ((Subgroup.normalClosure S : Subgroup G) : Set G) = products (conjLetters S)) ∧
    (∀ (Y : Type*), (∀ B : Set (Y × Y),
        Closed (equivRules Y) B ↔ Equivalence fun y z => (y, z) ∈ B) ∧
      ∀ A : Set (Y × Y), cl (equivRules Y) A = zigzag A ∧
        ⋃ n, stage (equivRules Y) A n = zigzag A) := by
  refine ⟨fun X R => ⟨closed_iff R, closed_sInter R,
      fun A => ⟨stage_succ_subset R A, cl_eq_stages R A⟩, fun A x hx => ?_,
      fun n op B => closed_opRules op B⟩,
    fun G _ => ⟨closed_groupRules,
      fun S => ⟨by rw [← cl_groupRules, cl_eq_stages], closure_eq_products S⟩,
      closed_normalRules,
      fun S => ⟨by rw [← cl_normalRules, cl_eq_stages], normalClosure_eq_products S⟩⟩,
    fun Y => ⟨closed_equivRules,
      fun A => ⟨cl_equivRules A, by rw [← cl_eq_stages, cl_equivRules]⟩⟩⟩
  rw [cl_eq_stages] at hx
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  obtain ⟨F, hF, hxF⟩ := stage_finite R A n x hn
  refine ⟨F, hF, ?_⟩
  rw [cl_eq_stages]
  exact Set.mem_iUnion.mpr ⟨n, hxF⟩

/-- One round of the rules with `A` added, as an order-preserving map of the subsets of `X`. -/
def Phi (R : Set (Finset X × X)) (A : Set X) : Set X →o Set X :=
  ⟨fun B => A ∪ round R B, fun _ _ h => Set.union_subset_union_right A (round_mono R h)⟩

/-- The pre-fixed points of `Phi` are the closed sets containing `A`. -/
theorem Phi_le_iff (R : Set (Finset X × X)) (A B : Set X) :
    Phi R A B ⊆ B ↔ Closed R B ∧ A ⊆ B := by
  change A ∪ round R B ⊆ B ↔ _
  rw [Set.union_subset_iff, closed_iff, and_comm]

/-- The least fixed point, the meet of the pre-fixed points, is the closure. -/
theorem lfp_Phi (R : Set (Finset X × X)) (A : Set X) : (Phi R A).lfp = cl R A := by
  apply Set.Subset.antisymm
  · exact (Phi R A).lfp_le ((Phi_le_iff R A _).mpr ⟨cl_closed R A, subset_cl R A⟩)
  · have h := (Phi_le_iff R A (Phi R A).lfp).mp (Phi R A).map_lfp.le
    exact cl_subset h.1 h.2

theorem iterates_increase (R : Set (Finset X × X)) (A : Set X) (n : ℕ) :
    (Phi R A)^[n] ∅ ⊆ (Phi R A)^[n + 1] ∅ := by
  induction n with
  | zero => exact Set.empty_subset _
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (Phi R A).monotone ih

/-- `Phi` preserves unions of increasing sequences, because a rule has finitely many premises. -/
theorem Phi_iUnion (R : Set (Finset X × X)) (A : Set X) (B : ℕ → Set X)
    (hB : ∀ m n, m ≤ n → B m ⊆ B n) : Phi R A (⋃ n, B n) = ⋃ n, Phi R A (B n) := by
  apply Set.Subset.antisymm
  · rintro x (hx | ⟨F, hF, hsub⟩)
    · exact Set.mem_iUnion.mpr ⟨0, Or.inl hx⟩
    · obtain ⟨N, hN⟩ := finite_in_one hB F hsub
      exact Set.mem_iUnion.mpr ⟨N, Or.inr ⟨F, hF, hN⟩⟩
  · exact Set.iUnion_subset fun n => (Phi R A).monotone (Set.subset_iUnion B n)

/-- The least fixed point is reached by iterating from the empty set. -/
theorem lfp_eq_iterates (R : Set (Finset X × X)) (A : Set X) :
    (Phi R A).lfp = ⋃ n, (Phi R A)^[n] ∅ := by
  have hmono : ∀ m n, m ≤ n → (Phi R A)^[m] ∅ ⊆ (Phi R A)^[n] ∅ := fun m n h =>
    monotone_nat_of_le_succ (f := fun n => (Phi R A)^[n] ∅) (iterates_increase R A) h
  apply Set.Subset.antisymm
  · refine (Phi R A).lfp_le ?_
    rw [Phi_iUnion R A _ hmono]
    refine Set.iUnion_subset fun n => ?_
    have h := Set.subset_iUnion (fun n => (Phi R A)^[n] ∅) (n + 1)
    simp only [Function.iterate_succ_apply'] at h
    exact h
  · refine Set.iUnion_subset fun n => ?_
    induction n with
    | zero => exact Set.empty_subset _
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← (Phi R A).map_lfp]
      exact (Phi R A).monotone ih

/-- The comparison `A_n ⊆ Φ^{n+1}(∅) ⊆ A_{n+1}`. -/
theorem compare (R : Set (Finset X × X)) (A : Set X) (n : ℕ) :
    stage R A n ⊆ (Phi R A)^[n + 1] ∅ ∧ (Phi R A)^[n + 1] ∅ ⊆ stage R A (n + 1) := by
  induction n with
  | zero =>
    exact ⟨fun x hx => Or.inl hx,
      Set.union_subset_union_right A (round_mono R (Set.empty_subset A))⟩
  | succ n ih =>
    have hinc := iterates_increase R A (n + 1)
    rw [Function.iterate_succ_apply' _ (n + 1)] at hinc ⊢
    refine ⟨Set.union_subset (ih.1.trans hinc) ?_, ?_⟩
    · exact (round_mono R ih.1).trans Set.subset_union_right
    · refine Set.union_subset_union ?_ (round_mono R ih.2)
      exact stage_mono R A (Nat.zero_le (n + 1))

/-- `grp.order.generated-from-below.proof-least-fixed-point-of-one-round`.
The pre-fixed points of `Φ(B) = A ∪ ℛ(B)` are the closed sets containing `A`, so its least fixed point is
the closure. `Φ` preserves unions of increasing sequences, so the least fixed point is the union of the
iterates from the empty set, and `A_n ⊆ Φ^{n+1}(∅) ⊆ A_{n+1}`. -/
theorem closure_by_stages (R : Set (Finset X × X)) (A : Set X) :
    cl R A = ⋃ n, stage R A n := by
  rw [← lfp_Phi, lfp_eq_iterates]
  apply Set.Subset.antisymm
  · refine Set.iUnion_subset fun n => ?_
    exact ((iterates_increase R A n).trans (compare R A n).2).trans
      (Set.subset_iUnion (stage R A) (n + 1))
  · refine Set.iUnion_subset fun n => ?_
    exact (compare R A n).1.trans (Set.subset_iUnion (fun n => (Phi R A)^[n] ∅) (n + 1))

end Arche.Lessons.GroupProofs.Order.GenerationByStages
