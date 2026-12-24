import Mathlib
import Arche.Lessons.Simplicial.Chains

noncomputable section
namespace Arche.Lessons.Simplicial.Hall
open Arche.Lessons.Simplicial.Chains
open Finset
open scoped Classical
variable {P : Type} [Fintype P] [PartialOrder P]

def interval (x y : P) : Chains.Complex P where
  faces := {s | (∀ z ∈ s, x < z ∧ z < y) ∧ ∀ u ∈ s, ∀ v ∈ s, u ≤ v ∨ v ≤ u}
  empty := by simp
  down := fun h g => ⟨fun z hz => h.1 z (g hz),fun u hu v hv => h.2 u (g hu) v (g hv)⟩

def mid (x y : P) := Finset.univ.filter (fun z => x < z ∧ z < y)
abbrev F (x y : P) := Face (interval x y)
abbrev Last (x y : P) (k : ℕ) := Σ z : ↥(mid x y), F x z.val k

lemma inside {x y : P} (z : ↥(mid x y)) : x < z.val ∧ z.val < y :=
  (mem_filter.mp z.property).2

lemma earlier {x y : P} {k : ℕ} (p : Last x y k) : p.1.val ∉ p.2.val :=
  fun h => (lt_irrefl _) (p.2.property.1.1 _ h).2

def appendLast {x y : P} {k : ℕ} (p : Last x y k) : F x y (k+1) := by
  refine ⟨insert p.1.val p.2.val,⟨?_,?_⟩,by rw [card_insert_of_notMem (earlier p),p.2.property.2]⟩
  · intro u hu
    rcases mem_insert.mp hu with rfl|h
    · exact inside _
    · have a := p.2.property.1.1 u h
      exact ⟨a.1,a.2.trans (inside p.1).2⟩
  · intro u hu v hv
    rcases mem_insert.mp hu with rfl|h <;> rcases mem_insert.mp hv with rfl|g
    · exact .inl le_rfl
    · exact .inr (p.2.property.1.1 v g).2.le
    · exact .inl (p.2.property.1.1 u h).2.le
    · exact p.2.property.1.2 u h v g

lemma grouping (x y : P) (k : ℕ) :
    Nat.card (F x y (k+1)) = ∑ z ∈ mid x y, Nat.card (F x z k) := by
  have inj : Function.Injective (@appendLast P _ _ x y k) := by
    have le {p q : Last x y k} (h : appendLast p = appendLast q) : p.1.val ≤ q.1.val := by
      have m : p.1.val ∈ (appendLast q).val := h ▸ (show p.1.val ∈ (appendLast p).val from mem_insert_self _ _)
      rcases mem_insert.mp m with e|e
      · exact e.le
      · exact (q.2.property.1.1 _ e).2.le
    rintro ⟨z,s⟩ ⟨t,u⟩ h
    have e : z = t := Subtype.ext (le_antisymm (le h) (le h.symm))
    subst t
    have g : insert z.val s.val = insert z.val u.val := congrArg Subtype.val h
    have d := congrArg (fun a : Finset P => a.erase z.val) g
    simp only [erase_insert (earlier (x:=x) (y:=y) (k:=k) ⟨z,s⟩),
      erase_insert (earlier (x:=x) (y:=y) (k:=k) ⟨z,u⟩)] at d
    exact congrArg (Sigma.mk z) (Subtype.ext d)
  have sur : Function.Surjective (@appendLast P _ _ x y k) := by
    intro s
    obtain ⟨z,hz,hmax⟩ := s.val.exists_maximal (card_pos.mp (by rw [s.property.2]; omega))
    let t : ↥(mid x y) := ⟨z,mem_filter.mpr ⟨mem_univ _,s.property.1.1 z hz⟩⟩
    have sub := erase_subset z s.val
    have g : s.val.erase z ∈ (interval x z).faces := by
      refine ⟨?_,fun a ha b hb => s.property.1.2 a (sub ha) b (sub hb)⟩
      intro a ha
      have u := sub ha
      have v := (mem_erase.mp ha).1
      refine ⟨(s.property.1.1 a u).1,lt_of_le_of_ne ?_ v⟩
      exact (s.property.1.2 a u z hz).elim id (hmax u)
    exact ⟨⟨t,⟨_,g,by rw [card_erase_of_mem hz,s.property.2]; rfl⟩⟩,
      Subtype.ext (insert_erase hz)⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ ⟨inj,sur⟩),Nat.card_sigma]
  exact sum_attach (mid x y) (fun z => Nat.card (F x z k))

-- A k-step chain is specified uniquely by its k-1 interior elements.
def c (x y : P) (k : ℕ) : ℤ := Nat.card (F x y (k-1))
def m (x y : P) := ∑ i ∈ range (Fintype.card P+1), (-1:ℤ)^(i+1)*c x y (i+1)

lemma direct (x y : P) : c x y 1 = 1 := by
  have : Unique (F x y 0) := ⟨⟨⟨∅,(interval x y).empty,rfl⟩⟩,fun s =>
    Subtype.ext (card_eq_zero.mp s.property.2)⟩
  unfold c
  exact_mod_cast (Nat.card_unique (α := F x y 0))

lemma lastZero (x y : P) : c x y (Fintype.card P+1) = 0 := by
  have e : IsEmpty (F x y (Fintype.card P)) := by
    refine ⟨fun s => ?_⟩
    have h := eq_univ_of_card _ s.property.2
    exact (lt_irrefl x) (s.property.1.1 x (by rw [h]; simp)).1
  simp [c, F]

lemma recursion (x y : P) : m x y = -1 - ∑ z ∈ mid x y, m x z := by
  unfold m
  rw [sum_range_succ',direct]
  have step (i : ℕ) : c x y (i+1+1) = ∑ z ∈ mid x y, c x z (i+1) := by
    simpa [c] using congrArg (Nat.cast : ℕ → ℤ) (grouping x y i)
  have cut (z : P) : (∑ i ∈ range (Fintype.card P+1), (-1:ℤ)^(i+1)*c x z (i+1)) =
      ∑ i ∈ range (Fintype.card P), (-1:ℤ)^(i+1)*c x z (i+1) := by
    rw [sum_range_succ,lastZero,mul_zero,add_zero]
  simp_rw [cut,step,mul_sum]
  rw [sum_comm]
  simp only [pow_succ (-1:ℤ) (_+1),mul_neg_one,neg_mul,sum_neg_distrib]
  ring

/-- top.simplicial.hall.proof. Group by penultimate element and use Möbius recursion. -/
theorem hall (μ : P → P → ℤ)
    (recM : ∀ x y, x < y → μ x y = -1 - ∑ z ∈ mid x y, μ x z)
    (x y : P) (h : x < y) :
    μ x y = m x y ∧ μ x y = -1 + ∑ i ∈ range (Fintype.card P),
      (-1:ℤ)^i * Nat.card (F x y (i+1)) := by
  have eq : μ x y = m x y := by
    induction y using WellFoundedLT.induction with
    | ind y ih =>
      rw [recM x y h,recursion]
      congr 1
      exact sum_congr rfl fun z hz => ih z (mem_filter.mp hz).2.2 (mem_filter.mp hz).2.1
  refine ⟨eq,?_⟩
  rw [eq,m,sum_range_succ',direct,add_comm]
  simp [c,pow_succ]

open Module
-- Choose a vertex order solely for orientation, independently of the poset.
def exactOver (R : Type) [Field R] {V : Type} [Fintype V] (K : Chains.Complex V) :=
  letI := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  ∀ i, Z R K true i = B R K true i

lemma euler (R : Type) [Field R] {V : Type} [Fintype V] (K : Chains.Complex V)
    (h : exactOver R K) :
    (∑ i ∈ range (Fintype.card V+1), (-1:ℤ)^i * Nat.card (Face K i)) = 0 := by
  let := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let : Module.Finite R (E R V) := Module.Finite.of_basis (basis R)
  let b (i : ℕ) := (finrank R ((C R K i).map (d R)) : ℤ)
  have step (i : ℕ) : (Nat.card (Face K i) : ℤ) = b i + b (i+1) := by
    let p := C R K i
    have r := ((d R).domRestrict p).finrank_range_add_finrank_ker
    rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
      (Submodule.equivMapOfInjective p.subtype p.subtype_injective _).finrank_eq,
      Submodule.map_comap_subtype] at r
    have eq : p ⊓ LinearMap.ker (d R) = (C R K (i+1)).map (d R) := by
      simpa only [Z,B,diff,ite_true,true_or] using h i
    rw [eq,finrank_eq_card_basis (faceBasis R K i)] at r
    rw [Nat.card_eq_fintype_card]
    unfold b
    exact_mod_cast r.symm
  have lo : b 0 = 0 := by
    have z : (C R K 0).map (d R) = ⊥ := by
      rw [← span_faces,Submodule.map_span,← Set.range_comp]
      apply bot_unique
      apply Submodule.span_le.mpr
      rintro _ ⟨s,rfl⟩
      have g : ordered s.val = [] := List.length_eq_zero_iff.mp (by simp [ordered,s.property.2])
      simp [canonical,g,word]
    simp [b,z]
  have hi : b (Fintype.card V+1) = 0 := by
    have : IsEmpty (Face K (Fintype.card V+1)) := by
      refine ⟨fun s => ?_⟩
      have e := card_le_univ s.val
      rw [s.property.2] at e
      omega
    unfold b
    rw [← span_faces,Set.range_eq_empty,Submodule.span_empty]
    simp
  have tel (n : ℕ) : (∑ i ∈ range n, (-1:ℤ)^i * Nat.card (Face K i)) =
      -(-1:ℤ)^n * b n := by
    induction n with
    | zero => simp [lo]
    | succ i ih => rw [sum_range_succ,ih,step,pow_succ]; ring
  rw [tel,hi,mul_zero]

/-- top.simplicial.hall.proof. Acyclicity expressed by exact augmented chains. -/
theorem acyclic (R : Type) [Field R] (μ : P → P → ℤ)
    (recM : ∀ x y, x < y → μ x y = -1 - ∑ z ∈ mid x y, μ x z)
    (x y : P) (h : x < y) (ac : exactOver R (interval x y)) : μ x y = 0 := by
  rw [(hall μ recM x y h).1,m,← neg_zero,← euler R _ ac,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  simp [c,F,pow_succ]

local instance : LocallyFiniteOrder P := Fintype.toLocallyFiniteOrder
open IncidenceAlgebra

/-- top.simplicial.hall.proof. Both chain sums and the vanishing criterion for the
incidence algebra Möbius function of any finite poset. -/
theorem mobius (x y : P) (h : x < y) :
    mu ℤ x y = m x y ∧
    mu ℤ x y = -1 + ∑ i ∈ range (Fintype.card P), (-1:ℤ)^i * Nat.card (F x y (i+1)) ∧
    ∀ (R : Type) [Field R], exactOver R (interval x y) → mu ℤ x y = 0 := by
  have recM (u v : P) (g : u < v) : mu ℤ u v = -1 - ∑ z ∈ mid u v, mu ℤ u z := by
    have e : Ico u v = insert u (mid u v) := by
      ext z
      simp only [mem_Ico,mem_insert,mid,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨le,lt⟩
        exact le.eq_or_lt.elim (fun d => .inl d.symm) fun d => .inr ⟨d,lt⟩
      · rintro (rfl|⟨a,b⟩)
        · exact ⟨le_rfl,g⟩
        · exact ⟨a.le,b⟩
    rw [mu_eq_neg_sum_Ico_of_ne g.ne,e,sum_insert (by simp [mid]),mu_self]
    ring
  exact ⟨(hall _ recM x y h).1,(hall _ recM x y h).2,fun R _ => acyclic R _ recM x y h⟩
end Arche.Lessons.Simplicial.Hall
