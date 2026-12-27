import Arche.Lessons.Next.N9Corners.SharedB
import Arche.Lessons.First.W2Laws.Values
import Arche.Lessons.First.W2Structures.Products
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.OrdConnected

/-! # What a majority term does

Atoms: `alg.corners.pairs`, `alg.corners.common-point`, `alg.corners.distributive-congruences`. -/

namespace Arche.Lessons.Next.N9Corners.Votes
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.UniversalAlgebra.Birkhoff
open Arche.Lessons.UniversalAlgebra.Malcev
open Arche.Lessons.First.W2Structures.Basic Arche.Lessons.First.W2Structures.Products
open Arche.Lessons.First.W2Laws.Shared Arche.Lessons.First.W2Laws.Values
open Arche.Lessons.First.W2Closure.Congruences SharedB
universe u v w
variable {σ : Signature.{u}}

/-! ## Pairs of places -/

/-- At each two places some member of `R` agrees with `a`. -/
def PairsIn {n : ℕ} {A : Fin n → Alg.{u,u} σ} (R : Subalg (prod A)) (a : ∀ i, A i) : Prop :=
  ∀ i j, i < j → ∃ r ∈ R.set, r i = a i ∧ r j = a j

/-- Leave out the place `k`. -/
def leaveOut {n : ℕ} (A : Fin (n + 1) → Alg.{u,u} σ) (k : Fin (n + 1)) :
    Hom (prod A) (prod fun i => A (k.succAbove i)) :=
  tuple fun i => projection A (k.succAbove i)

/-- Step 1. The term `m` votes at each place. -/
lemma pairs_of_term {m : Term σ Three.{u}} {n : ℕ} (hn : 2 ≤ n) :
    ∀ (A : Fin n → Alg.{u,u} σ), (∀ i, Majority (A i) m) → ∀ (R : Subalg (prod A))
      (a : ∀ i, A i), PairsIn R a → a ∈ R.set := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro A _ R a h
    obtain ⟨r, hr, h0, h1⟩ := h 0 1 (by decide)
    have e : r = a := funext fun i => by
      rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
      · exact h0
      · exact h1
    exact e ▸ hr
  | succ n hn ih =>
    intro A hA R a h
    -- the member `r^k` agrees with `a` except perhaps at `k`
    have key (k : Fin (n + 1)) : ∃ r ∈ R.set, ∀ i, i ≠ k → r i = a i := by
      obtain ⟨r, hr, e⟩ := ih (fun i => A (k.succAbove i)) (fun i => hA _)
        (image (leaveOut A k) R) (fun i => a (k.succAbove i)) (by
          intro i j hij
          obtain ⟨r, hr, h1, h2⟩ := h _ _ (Fin.strictMono_succAbove k hij)
          exact ⟨leaveOut A k r, ⟨r, hr, rfl⟩, h1, h2⟩)
      refine ⟨r, hr, fun i hi => ?_⟩
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      exact congrFun e j
    let k1 : Fin (n + 1) := ⟨0, by omega⟩
    let k2 : Fin (n + 1) := ⟨1, by omega⟩
    let k3 : Fin (n + 1) := ⟨2, by omega⟩
    have h12 : k1 ≠ k2 := by simp [k1, k2]
    have h13 : k1 ≠ k3 := by simp [k1, k3]
    have h23 : k2 ≠ k3 := by simp [k2, k3]
    obtain ⟨r1, hr1, e1⟩ := key k1
    obtain ⟨r2, hr2, e2⟩ := key k2
    obtain ⟨r3, hr3, e3⟩ := key k3
    have mem : at3 m r1 r2 r3 ∈ R.set :=
      value_mem R _ (by rintro (_ | _ | _); exacts [hr1, hr2, hr3]) m
    have e : at3 m r1 r2 r3 = a := by
      funext i
      have p : at3 m r1 r2 r3 i = at3 m (r1 i) (r2 i) (r3 i) :=
        map_at3 (projection A i) m r1 r2 r3
      rw [p]
      have M := (majority_iff (A i) m).mp (hA i) (a i)
      by_cases c1 : i = k1
      · rw [e2 i (c1 ▸ h12), e3 i (c1 ▸ h13)]
        exact (M _).2.2
      by_cases c2 : i = k2
      · rw [e1 i c1, e3 i (c2 ▸ h23)]
        exact (M _).2.1
      · rw [e1 i c1, e2 i c2]
        exact (M _).1
    exact e ▸ mem

/-- Step 2. The term comes from the free algebra on two letters. -/
lemma term_of_pairs {V : Alg.{u,u} σ → Prop} (hV : IsVariety V)
    (h : ∀ A : Fin 3 → Alg.{u,u} σ, (∀ i, V (A i)) → ∀ (R : Subalg (prod A)) (a : ∀ i, A i),
      PairsIn R a → a ∈ R.set) :
    ∃ m : Term σ Three.{u}, ∀ A, V A → Majority A m := by
  let x : F V Two.{u} := cls V (.var .u)
  let y : F V Two.{u} := cls V (.var .v)
  let P : Alg.{u,u} σ := prod fun _ : Fin 3 => F V Two.{u}
  let g1 : P := ![x, x, y]
  let g2 : P := ![x, y, x]
  let g3 : P := ![y, x, x]
  let a : P := fun _ => x
  let R : Subalg P := gen (Set.range (triple g1 g2 g3))
  have m1 : g1 ∈ R.set := subset_gen _ ⟨.x, rfl⟩
  have m2 : g2 ∈ R.set := subset_gen _ ⟨.y, rfl⟩
  have m3 : g3 ∈ R.set := subset_gen _ ⟨.z, rfl⟩
  have ha : a ∈ R.set := by
    refine h _ (fun _ => ((birkhoff.{u,u} V).1.mp hV).free Two) R a fun i j hij => ?_
    rcases (by decide : ∀ i j : Fin 3, i < j → (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨
      (i = 1 ∧ j = 2)) i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨g1, m1, rfl, rfl⟩
    · exact ⟨g2, m2, rfl, rfl⟩
    · exact ⟨g3, m3, rfl, rfl⟩
  -- `alg.laws.values`: the members of `R` are the values of terms at the generators
  obtain ⟨m, hm⟩ : ∃ m : Term σ Three.{u}, at3 m g1 g2 g3 = a :=
    gen_le (evaluation (triple g1 g2 g3)).range
      (by rintro _ ⟨i, rfl⟩; exact ⟨.var i, rfl⟩) ha
  have at_place (i : Fin 3) : at3 m (g1 i) (g2 i) (g3 i) = x :=
    (map_at3 (projection (fun _ : Fin 3 => F V Two.{u}) i) m g1 g2 g3).symm.trans (congrFun hm i)
  have back (t t' t'' : Term σ Two.{u}) (e : at3 m (cls V t) (cls V t') (cls V t'') = x) :
      ∀ A, V A → Holds A (sub3 m t t' t'') (.var .u) :=
    (cls_eq V _ _).mp ((map_at3 (sim V Two).proj m t t' t'').trans e)
  exact ⟨m, fun A hA => ⟨back _ _ _ (at_place 0) A hA, back _ _ _ (at_place 1) A hA,
    back _ _ _ (at_place 2) A hA⟩⟩

/-- `alg.corners.pairs.proof`. A variety has a majority term if and only if membership in a
subalgebra of a product of `n ≥ 2` members can be tested at two places at a time. -/
theorem pairs (V : Alg.{u,u} σ → Prop) (hV : IsVariety V) :
    (∃ m : Term σ Three.{u}, ∀ A, V A → Majority A m) ↔
    ∀ n, 2 ≤ n → ∀ A : Fin n → Alg.{u,u} σ, (∀ i, V (A i)) → ∀ (R : Subalg (prod A))
      (a : ∀ i, A i), (∀ i j, i < j → ∃ r ∈ R.set, r i = a i ∧ r j = a j) → a ∈ R.set :=
  ⟨fun ⟨_, hm⟩ _ hn A hA => pairs_of_term hn A fun i => hm _ (hA i),
    fun h => term_of_pairs hV (h 3 (by decide))⟩

/-! ## A common point -/

/-- At least two of `a, b, c` belong to `C`. -/
def TwoIn {X : Type w} (C : Set X) (a b c : X) : Prop :=
  (a ∈ C ∧ b ∈ C) ∨ (a ∈ C ∧ c ∈ C) ∨ (b ∈ C ∧ c ∈ C)

/-- Step 1. Induction on the number of sets. -/
lemma common {X : Type w} (m : X → X → X → X) {n : ℕ} (hn : 2 ≤ n) :
    ∀ C : Fin n → Set X, (∀ i a b c, TwoIn (C i) a b c → m a b c ∈ C i) →
      (∀ i j, i ≠ j → ∃ p, p ∈ C i ∧ p ∈ C j) → ∃ p, ∀ i, p ∈ C i := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro C _ h
    obtain ⟨p, h0, h1⟩ := h 0 1 (by decide)
    refine ⟨p, fun i => ?_⟩
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
    · exact h0
    · exact h1
  | succ n hn ih =>
    intro C hC h
    have key (k : Fin (n + 1)) : ∃ p, ∀ i, i ≠ k → p ∈ C i := by
      obtain ⟨p, hp⟩ := ih (fun i => C (k.succAbove i)) (fun i => hC _)
        fun i j hij => h _ _ (Fin.succAbove_right_injective.ne hij)
      refine ⟨p, fun i hi => ?_⟩
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      exact hp j
    let k1 : Fin (n + 1) := ⟨0, by omega⟩
    let k2 : Fin (n + 1) := ⟨1, by omega⟩
    let k3 : Fin (n + 1) := ⟨2, by omega⟩
    have h12 : k1 ≠ k2 := by simp [k1, k2]
    have h13 : k1 ≠ k3 := by simp [k1, k3]
    have h23 : k2 ≠ k3 := by simp [k2, k3]
    obtain ⟨p1, e1⟩ := key k1
    obtain ⟨p2, e2⟩ := key k2
    obtain ⟨p3, e3⟩ := key k3
    refine ⟨m p1 p2 p3, fun i => hC i _ _ _ ?_⟩
    by_cases c1 : i = k1
    · exact .inr (.inr ⟨e2 i (c1 ▸ h12), e3 i (c1 ▸ h13)⟩)
    by_cases c2 : i = k2
    · exact .inr (.inl ⟨e1 i c1, e3 i (c2 ▸ h23)⟩)
    · exact .inl ⟨e1 i c1, e2 i c2⟩

/-- `m` gives the middle one of three numbers, in whatever order they are given. -/
def Middle (m : ℝ → ℝ → ℝ → ℝ) : Prop := ∀ a b c, a ≤ b → b ≤ c →
  m a b c = b ∧ m a c b = b ∧ m b a c = b ∧ m b c a = b ∧ m c a b = b ∧ m c b a = b

/-- There is such a map. -/
lemma middle_exists : Middle fun a b c => max (min a b) (min (max a b) c) := by
  intro a b c h k
  have l := h.trans k
  simp [h, k, l]

/-- Step 2. If an interval contains two of three numbers, it contains the middle one. -/
lemma middle_mem {m : ℝ → ℝ → ℝ → ℝ} (hm : Middle m) {C : Set ℝ} (hC : C.OrdConnected)
    {a b c : ℝ} (h : TwoIn C a b c) : m a b c ∈ C := by
  -- the sorted case: the middle one is one of the two or lies between them
  have key {x y z : ℝ} (h1 : x ≤ y) (h2 : y ≤ z) (h : TwoIn C x y z) : y ∈ C := by
    rcases h with h | h | h
    · exact h.2
    · exact hC.out h.1 h.2 ⟨h1, h2⟩
    · exact h.1
  unfold TwoIn at h key
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3
  · rw [(hm a b c h1 h2).1]; exact key h1 h2 (by tauto)
  · rw [(hm a b c h1 h2).1]; exact key h1 h2 (by tauto)
  · rw [(hm a c b h3 h2).2.1]; exact key h3 h2 (by tauto)
  · rw [(hm c a b h3 h1).2.2.2.1]; exact key h3 h1 (by tauto)
  · rw [(hm b a c h1 h3).2.2.1]; exact key h1 h3 (by tauto)
  · rw [(hm b c a h2 h3).2.2.2.2.1]; exact key h2 h3 (by tauto)
  · rw [(hm c b a h2 h1).2.2.2.2.2]; exact key h2 h1 (by tauto)
  · rw [(hm c b a h2 h1).2.2.2.2.2]; exact key h2 h1 (by tauto)

/-- Step 2. The same for the classes of a congruence and a majority term. -/
lemma class_mem {A : Alg.{u,v} σ} {m : Term σ Three.{u}} (hm : Majority A m) (α : Cong A) (x : A)
    {a b c : A} (h : TwoIn {y | α.rel x y} a b c) : α.rel x (at3 m a b c) := by
  have M := (majority_iff A m).mp hm
  have change {a a' b b' c c' : A} (h1 : α.rel a a') (h2 : α.rel b b') (h3 : α.rel c c') :
      α.rel (at3 m a b c) (at3 m a' b' c') :=
    respects_value α (by rintro (_ | _ | _); exacts [h1, h2, h3]) m
  have rf := α.equiv.refl
  rcases h with ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩
  · have r := change (rf a) (α.equiv.trans (α.equiv.symm k) h) (rf c)
    rw [(M a c).1] at r
    exact α.equiv.trans h (α.equiv.symm r)
  · have r := change (rf a) (rf b) (α.equiv.trans (α.equiv.symm k) h)
    rw [(M a b).2.1] at r
    exact α.equiv.trans h (α.equiv.symm r)
  · have r := change (rf a) (rf b) (α.equiv.trans (α.equiv.symm k) h)
    rw [(M b a).2.2] at r
    exact α.equiv.trans h (α.equiv.symm r)

/-- `alg.corners.common-point.proof`. If `m(a,b,c) ∈ C_i` whenever two of `a, b, c` belong to `C_i`,
and each two of the `n ≥ 2` sets have a common point, then all have. This applies to intervals in
`ℝ` with the middle one of three numbers, and to classes of congruences on an algebra with a
majority term. -/
theorem common_point :
    (∀ (X : Type w) (m : X → X → X → X) (n : ℕ), 2 ≤ n → ∀ C : Fin n → Set X,
      (∀ i a b c, TwoIn (C i) a b c → m a b c ∈ C i) →
      (∀ i j, i ≠ j → ∃ p, p ∈ C i ∧ p ∈ C j) → ∃ p, ∀ i, p ∈ C i) ∧
    ((∃ m, Middle m) ∧ (∀ m, Middle m → ∀ C : Set ℝ, C.OrdConnected →
        ∀ a b c, TwoIn C a b c → m a b c ∈ C) ∧
      ∀ n, 2 ≤ n → ∀ C : Fin n → Set ℝ, (∀ i, (C i).OrdConnected) →
        (∀ i j, i ≠ j → ∃ p, p ∈ C i ∧ p ∈ C j) → ∃ p, ∀ i, p ∈ C i) ∧
    ∀ (A : Alg.{u,v} σ) (m : Term σ Three.{u}), Majority A m →
      (∀ (α : Cong A) (x a b c : A), TwoIn {y | α.rel x y} a b c →
        at3 m a b c ∈ {y | α.rel x y}) ∧
      ∀ n, 2 ≤ n → ∀ (α : Fin n → Cong A) (x : Fin n → A),
        (∀ i j, i ≠ j → ∃ p, (α i).rel (x i) p ∧ (α j).rel (x j) p) →
          ∃ p, ∀ i, (α i).rel (x i) p :=
  ⟨fun _ m _ hn => common m hn,
    ⟨⟨_, middle_exists⟩, fun _ hm _ hC _ _ _ => middle_mem hm hC,
      fun _ hn C hC => common _ hn C fun i _ _ _ => middle_mem middle_exists (hC i)⟩,
    fun _ m hm => ⟨fun α x _ _ _ => class_mem hm α x,
      fun _ hn α x => common (at3 m) hn (fun i => {y | (α i).rel (x i) y})
        fun i _ _ _ => class_mem hm (α i) (x i)⟩⟩

/-! ## Distributive congruences -/

/-- `alg.corners.distributive-congruences.proof`. Meet and join are those of the lattice of
congruences: the intersection, and the relation given by chains. -/
theorem distributive_congruences (A : Alg.{u,v} σ) (m : Term σ Three.{u}) (hm : Majority A m)
    (α β γ : Cong A) : α ⊓ (β ⊔ γ) = (α ⊓ β) ⊔ (α ⊓ γ) := by
  have M := (majority_iff A m).mp hm
  apply le_antisymm
  · -- Step 2. Pull the chain into the class
    intro a b h
    obtain ⟨hab, h⟩ := (inf_rel _ _ a b).mp h
    obtain ⟨k, c, h0, hk, step⟩ := (sup_rel β γ a b).mp h
    let d : ℕ → A := fun j => at3 m a (c j) b
    have change (δ : Cong A) {b' b'' c' c'' : A} (h2 : δ.rel b' b'') (h3 : δ.rel c' c'') :
        δ.rel (at3 m a b' c') (at3 m a b'' c'') :=
      respects_value δ (by rintro (_ | _ | _); exacts [δ.equiv.refl a, h2, h3]) m
    have near (j : ℕ) : α.rel (d j) a := by
      have := change α (α.equiv.refl (c j)) (α.equiv.symm hab)
      rwa [(M a (c j)).2.1] at this
    have all (i j : ℕ) : α.rel (d i) (d j) := α.equiv.trans (near i) (α.equiv.symm (near j))
    refine (sup_rel _ _ a b).mpr ⟨k, d, ?_, ?_, fun j hj => ?_⟩
    · simp only [d, h0, (M a b).1]
    · simp only [d, hk, (M b a).2.2]
    · exact (step j hj).imp
        (fun r => (inf_rel _ _ _ _).mpr ⟨all _ _, change β r (β.equiv.refl b)⟩)
        (fun r => (inf_rel _ _ _ _).mpr ⟨all _ _, change γ r (γ.equiv.refl b)⟩)
  · -- Step 1
    exact sup_le (inf_le_inf_left α le_sup_left) (inf_le_inf_left α le_sup_right)

/-- So the congruences form a distributive lattice, and the other distributive law holds. -/
lemma sup_inf_congruences {A : Alg.{u,v} σ} {m : Term σ Three.{u}} (hm : Majority A m)
    (θ β γ : Cong A) : θ ⊔ (β ⊓ γ) = (θ ⊔ β) ⊓ (θ ⊔ γ) :=
  letI : DistribLattice (Cong A) :=
    DistribLattice.ofInfSupLe fun a b c => (distributive_congruences A m hm a b c).le
  sup_inf_left θ β γ

/-- If `θ` is no intersection of two other congruences, then `β ∩ γ ⊆ θ` implies `β ⊆ θ` or
`γ ⊆ θ`. -/
lemma le_or_le {A : Alg.{u,v} σ} {m : Term σ Three.{u}} (hm : Majority A m) {θ β γ : Cong A}
    (irr : ∀ φ ψ : Cong A, θ = φ ⊓ ψ → θ = φ ∨ θ = ψ) (h : β ⊓ γ ≤ θ) : β ≤ θ ∨ γ ≤ θ := by
  have e : θ = (θ ⊔ β) ⊓ (θ ⊔ γ) := (sup_eq_left.mpr h).symm.trans (sup_inf_congruences hm θ β γ)
  rcases irr _ _ e with k | k
  · exact .inl (k ▸ le_sup_right)
  · exact .inr (k ▸ le_sup_right)

end Arche.Lessons.Next.N9Corners.Votes
