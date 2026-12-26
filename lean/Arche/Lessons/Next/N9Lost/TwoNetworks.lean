import Arche.Lessons.ExactSequences.Snake
import Arche.Lessons.First.W2Sequences.Graph

/-! # The loops of two networks together

Graphs, the boundary map `d` and the spaces `H1` and `H0` are those of the certificate of
`mod.sequences.graph`. A part is a set of vertices and a set of edges that contains the two ends of
each of its edges. -/

namespace Arche.Lessons.Next.N9Lost.TwoNetworks

open Finsupp Function Arche.Lessons.First.W2Sequences

variable {V E : Type*}

/-- The usual group structure of a subspace of `k^Y`, named so that Lean finds it at once. -/
noncomputable instance subGroup {Y k : Type*} [Field k] (A : Submodule k (Y →₀ k)) :
    AddCommGroup A := Submodule.addCommGroup A

/-- A part of a graph. -/
structure Part (s t : E → V) where
  verts : Set V
  edges : Set E
  s_mem : ∀ e ∈ edges, s e ∈ verts
  t_mem : ∀ e ∈ edges, t e ∈ verts

namespace Part
variable {s t : E → V}

/-- The beginning of an edge of the part. -/
def src (P : Part s t) (e : P.edges) : P.verts := ⟨s e, P.s_mem e e.2⟩
/-- The end of an edge of the part. -/
def tgt (P : Part s t) (e : P.edges) : P.verts := ⟨t e, P.t_mem e e.2⟩

/-- What lies in both parts. -/
def inter (P Q : Part s t) : Part s t where
  verts := P.verts ∩ Q.verts
  edges := P.edges ∩ Q.edges
  s_mem e h := ⟨P.s_mem e h.1, Q.s_mem e h.2⟩
  t_mem e h := ⟨P.t_mem e h.1, Q.t_mem e h.2⟩

end Part

section Rows
variable (k : Type*) [Field k] {Y : Type*}

/-- For `A ⊆ B` the inclusion `k^A → k^B`. -/
noncomputable def inc {A B : Set Y} (h : A ⊆ B) : (A →₀ k) →ₗ[k] (B →₀ k) :=
  lmapDomain k k (Set.inclusion h)

/-- The inclusion `k^A → k^Y`. -/
noncomputable def emb (A : Set Y) : (A →₀ k) →ₗ[k] (Y →₀ k) := lmapDomain k k Subtype.val

/-- `c ↦ (c, -c)`. -/
noncomputable def anti (A B : Set Y) :
    (↥(A ∩ B) →₀ k) →ₗ[k] (A →₀ k) × (B →₀ k) :=
  (inc k Set.inter_subset_left).prod (-inc k Set.inter_subset_right)

/-- `(p, q) ↦ p + q`. -/
noncomputable def plus (A B : Set Y) : (A →₀ k) × (B →₀ k) →ₗ[k] (Y →₀ k) :=
  (emb k A).coprod (emb k B)

variable {k}

theorem emb_injective (A : Set Y) : Injective (emb k A) :=
  mapDomain_injective Subtype.val_injective

theorem inc_injective {A B : Set Y} (h : A ⊆ B) : Injective (inc k h) :=
  mapDomain_injective (Set.inclusion_injective h)

@[simp] theorem emb_inc {A B : Set Y} (h : A ⊆ B) (c : A →₀ k) :
    emb k B (inc k h c) = emb k A c := by
  simp only [emb, inc, lmapDomain_apply, ← mapDomain_comp]
  rfl

theorem emb_apply {A : Set Y} (p : A →₀ k) (y : A) : emb k A p y = p y :=
  mapDomain_apply_of_injective Subtype.val_injective _ _

theorem emb_notin {A : Set Y} (p : A →₀ k) {y : Y} (h : y ∉ A) : emb k A p y = 0 :=
  mapDomain_of_notMem_range _ _ (by simpa using h)

/-- Step 1. The first map is injective. -/
theorem anti_injective (A B : Set Y) : Injective (anti k A B) := fun _ _ h =>
  inc_injective _ (congrArg Prod.fst h)

/-- Step 1. The second map is surjective, as each element lies in `A` or in `B`. -/
theorem plus_surjective {A B : Set Y} (h : ∀ y, y ∈ A ∨ y ∈ B) : Surjective (plus k A B) := by
  intro x
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
  | single y r =>
    rcases h y with h | h
    · exact ⟨(single ⟨y, h⟩ r, 0), by simp [plus, emb]⟩
    · exact ⟨(0, single ⟨y, h⟩ r), by simp [plus, emb]⟩

/-- An element of `k^A` that uses only elements of `B` comes from `k^(A ∩ B)`. -/
theorem from_inter {A B : Set Y} (p : A →₀ k) (h : ∀ y, y ∉ B → emb k A p y = 0) :
    ∃ c : ↥(A ∩ B) →₀ k, inc k Set.inter_subset_left c = p := by
  refine ⟨p.comapDomain (Set.inclusion Set.inter_subset_left)
    (Set.inclusion_injective _).injOn, ?_⟩
  refine mapDomain_comapDomain _ (Set.inclusion_injective _) _ ?_
  intro y hy
  by_cases hB : (y : Y) ∈ B
  · exact ⟨⟨y, y.2, hB⟩, rfl⟩
  · exact absurd ((emb_apply p y).symm.trans (h y hB)) (mem_support_iff.1 hy)

/-- Step 1. If `p + q = 0`, then `p = -q` uses only what lies in both parts. -/
theorem anti_plus (A B : Set Y) : Exact (anti k A B) (plus k A B) := by
  rintro ⟨p, q⟩
  constructor
  · intro h
    have h : emb k A p + emb k B q = 0 := h
    obtain ⟨c, hc⟩ := from_inter (B := B) p fun y hy => by
      rw [eq_neg_of_add_eq_zero_left h, neg_apply, emb_notin q hy, neg_zero]
    refine ⟨c, Prod.ext hc (emb_injective B ?_)⟩
    change emb k B (-inc k _ c) = _
    rw [map_neg, emb_inc, ← emb_inc Set.inter_subset_left, hc]
    exact (eq_neg_of_add_eq_zero_right h).symm
  · rintro ⟨c, h⟩
    rw [← h]
    change emb k A (inc k _ c) + emb k B (-inc k _ c) = 0
    rw [map_neg, emb_inc, emb_inc, add_neg_cancel]

end Rows

variable {s t : E → V} (k : Type*) [Field k]

/-- The boundary map of a part. -/
noncomputable abbrev Part.d (P : Part s t) := Graph.d P.src P.tgt k
/-- The loops of a part. -/
noncomputable abbrev Part.H1 (P : Part s t) := Graph.H1 P.src P.tgt k
/-- The pieces of a part. -/
abbrev Part.H0 (P : Part s t) := Graph.H0 P.src P.tgt k

variable {k}

/-- The boundary in a part is the boundary in the graph. -/
theorem emb_d (P : Part s t) (c : P.edges →₀ k) :
    emb k P.verts (P.d k c) = Graph.d s t k (emb k P.edges c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single e r => simp [emb, Part.src, Part.tgt, mapDomain_sub]

theorem inc_d {P Q : Part s t} (he : P.edges ⊆ Q.edges) (hv : P.verts ⊆ Q.verts)
    (c : P.edges →₀ k) : Q.d k (inc k he c) = inc k hv (P.d k c) :=
  emb_injective _ (by rw [emb_d, emb_inc, emb_inc, emb_d])

/-- For a part `P` of `Q`, the map `H₁(P) → H₁(Q)`. -/
noncomputable def h1 {P Q : Part s t} (he : P.edges ⊆ Q.edges) (hv : P.verts ⊆ Q.verts) :
    P.H1 k →ₗ[k] Q.H1 k :=
  (inc k he).restrict fun c hc => by
    rw [LinearMap.mem_ker] at hc ⊢
    rw [inc_d he hv, hc, map_zero]

/-- The map `H₁(P) → H₁(X)`. -/
noncomputable def h1X (P : Part s t) : P.H1 k →ₗ[k] Graph.H1 s t k :=
  (emb k P.edges).restrict fun c hc => by
    rw [LinearMap.mem_ker] at hc ⊢
    rw [← emb_d, hc, map_zero]

/-- For a part `P` of `Q`, the map `H₀(P) → H₀(Q)`. -/
noncomputable def h0 {P Q : Part s t} (he : P.edges ⊆ Q.edges) (hv : P.verts ⊆ Q.verts) :
    P.H0 k →ₗ[k] Q.H0 k :=
  Submodule.mapQ _ _ (inc k hv) (by rintro _ ⟨c, rfl⟩; exact ⟨inc k he c, inc_d he hv c⟩)

/-- The map `H₀(P) → H₀(X)`. -/
noncomputable def h0X (P : Part s t) : P.H0 k →ₗ[k] Graph.H0 s t k :=
  Submodule.mapQ _ _ (emb k P.verts) (by rintro _ ⟨c, rfl⟩; exact ⟨emb k _ c, (emb_d P c).symm⟩)

/-- The class of a sum of vertices of a part. -/
noncomputable abbrev Part.proj (P : Part s t) : (P.verts →₀ k) →ₗ[k] P.H0 k :=
  (LinearMap.range (P.d k)).mkQ

/-- `H₁(P ∩ Q) → H₁(P) ⊕ H₁(Q)`, `c ↦ (c, -c)`. -/
noncomputable def low (P Q : Part s t) : (P.inter Q).H1 k →ₗ[k] P.H1 k × Q.H1 k :=
  (h1 (k := k) (P := P.inter Q) Set.inter_subset_left Set.inter_subset_left).prod
    (-h1 (k := k) (P := P.inter Q) Set.inter_subset_right Set.inter_subset_right)

/-- `H₁(P) ⊕ H₁(Q) → H₁(X)`, `(p, q) ↦ p + q`. -/
noncomputable def sum1 (P Q : Part s t) : P.H1 k × Q.H1 k →ₗ[k] Graph.H1 s t k :=
  (h1X P).coprod (h1X Q)

/-- `H₀(P ∩ Q) → H₀(P) ⊕ H₀(Q)`, `c ↦ (c, -c)`. -/
noncomputable def high (P Q : Part s t) : (P.inter Q).H0 k →ₗ[k] P.H0 k × Q.H0 k :=
  (h0 (k := k) (P := P.inter Q) Set.inter_subset_left Set.inter_subset_left).prod
    (-h0 (k := k) (P := P.inter Q) Set.inter_subset_right Set.inter_subset_right)

/-- `H₀(P) ⊕ H₀(Q) → H₀(X)`, `(p, q) ↦ p + q`. -/
noncomputable def sum0 (P Q : Part s t) : P.H0 k × Q.H0 k →ₗ[k] Graph.H0 s t k :=
  (h0X P).coprod (h0X Q)

/-- The rule for the connecting map. If `x ∈ H₁(X)` is `p + q`, with `p` on the edges of `P` and
`q` on the edges of `Q`, then `dp` uses only vertices of `P ∩ Q`, and `δ x` is its class. -/
def Rule (P Q : Part s t) (δ : Graph.H1 s t k →ₗ[k] (P.inter Q).H0 k) : Prop :=
  ∀ (x : Graph.H1 s t k) (p : P.edges →₀ k) (q : Q.edges →₀ k),
    (x : E →₀ k) = emb k P.edges p + emb k Q.edges q →
    ∃ y : (P.inter Q).verts →₀ k,
      emb k (P.inter Q).verts y = Graph.d s t k (emb k P.edges p) ∧ δ x = (P.inter Q).proj y

/-- Step 2. The snake lemma for the two rows. -/
theorem sequence (P Q : Part s t) (hV : ∀ v, v ∈ P.verts ∨ v ∈ Q.verts)
    (hE : ∀ e, e ∈ P.edges ∨ e ∈ Q.edges) :
    ∃ δ : Graph.H1 s t k →ₗ[k] (P.inter Q).H0 k, Rule P Q δ ∧
      Injective (low (k := k) P Q) ∧ Exact (low (k := k) P Q) (sum1 P Q) ∧ Exact (sum1 P Q) δ ∧
      Exact δ (high P Q) ∧ Exact (high (k := k) P Q) (sum0 P Q) ∧
      Surjective (sum0 (k := k) P Q) := by
  have left : ∀ x, (P.d k).prodMap (Q.d k) (anti k P.edges Q.edges x) =
      anti k P.verts Q.verts ((P.inter Q).d k x) := fun x =>
    Prod.ext (inc_d (P := P.inter Q) Set.inter_subset_left Set.inter_subset_left x)
      ((map_neg _ _).trans (congrArg Neg.neg
        (inc_d (P := P.inter Q) Set.inter_subset_right Set.inter_subset_right x)))
  have right : ∀ y, Graph.d s t k (plus k P.edges Q.edges y) =
      plus k P.verts Q.verts ((P.d k).prodMap (Q.d k) y) := fun y => by
    change Graph.d s t k (emb k _ y.1 + emb k _ y.2) = emb k _ (P.d k y.1) + emb k _ (Q.d k y.2)
    rw [map_add, emb_d, emb_d]
  have kers : Exact ((P.H1 k).subtype.prodMap (Q.H1 k).subtype) ((P.d k).prodMap (Q.d k)) :=
    fun y => ⟨fun h => ⟨(⟨y.1, congrArg Prod.fst h⟩, ⟨y.2, congrArg Prod.snd h⟩), rfl⟩, by
      rintro ⟨x, rfl⟩; exact Prod.ext x.1.2 x.2.2⟩
  have cokers : Exact ((P.d k).prodMap (Q.d k)) (P.proj.prodMap Q.proj) :=
    fun y => ⟨fun h => by
        obtain ⟨a, ha⟩ := (LinearMap.exact_map_mkQ_range (P.d k) _).1 (congrArg Prod.fst h)
        obtain ⟨b, hb⟩ := (LinearMap.exact_map_mkQ_range (Q.d k) _).1 (congrArg Prod.snd h)
        exact ⟨(a, b), Prod.ext ha hb⟩, by
      rintro ⟨x, rfl⟩
      exact Prod.ext ((LinearMap.exact_map_mkQ_range (P.d k)).apply_apply_eq_zero _)
        ((LinearMap.exact_map_mkQ_range (Q.d k)).apply_apply_eq_zero _)⟩
  obtain ⟨δ, rule, h1, h2, h3, h4, h5, h6⟩ := ExactSequences.Snake.snake (R := k)
    (A := (P.inter Q).edges →₀ k) (D := (P.inter Q).verts →₀ k)
    (anti k P.edges Q.edges) (plus k P.edges Q.edges)
    (anti k P.verts Q.verts) (plus k P.verts Q.verts)
    ((P.inter Q).d k) ((P.d k).prodMap (Q.d k)) (Graph.d s t k)
    (anti_plus _ _) (plus_surjective hE) (anti_injective _ _) (anti_plus _ _) left right
    ((P.inter Q).H1 k).subtype ((P.H1 k).subtype.prodMap (Q.H1 k).subtype)
    (Graph.H1 s t k).subtype
    Subtype.val_injective (Subtype.val_injective.prodMap Subtype.val_injective)
    Subtype.val_injective
    (LinearMap.exact_subtype_ker_map _)
    kers
    (LinearMap.exact_subtype_ker_map _)
    (P.inter Q).proj (P.proj.prodMap Q.proj) (Graph.d s t k).range.mkQ
    (Submodule.mkQ_surjective _)
    ((Submodule.mkQ_surjective _).prodMap (Submodule.mkQ_surjective _))
    (Submodule.mkQ_surjective _)
    (LinearMap.exact_map_mkQ_range _)
    cokers
    (LinearMap.exact_map_mkQ_range _)
    (low P Q) (sum1 P Q) (high P Q) (sum0 P Q)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  refine ⟨δ, ?_, h5 (anti_injective _ _), h1, h2, h3, h4, h6 (plus_surjective hV)⟩
  -- `dp + dq = dx = 0`, so the pair `(dp, dq)` comes from `P ∩ Q`.
  intro x p q hx
  obtain ⟨y, hy⟩ := (anti_plus P.verts Q.verts (P.d k p, Q.d k q)).1 (by
    have : plus k P.verts Q.verts (P.d k p, Q.d k q) = Graph.d s t k x := by
      rw [hx]; exact (right (p, q)).symm
    rw [this, x.2])
  refine ⟨y, ?_, rule x (p, q) y hx.symm hy⟩
  rw [← emb_d, ← show inc k Set.inter_subset_left y = P.d k p from congrArg Prod.fst hy, emb_inc]
  rfl

/-- `mod.lost.two-networks.proof`, parts (a) and (b). -/
theorem two_networks [Finite V] [Finite E] (P Q : Part s t)
    (hV : ∀ v, v ∈ P.verts ∨ v ∈ Q.verts) (hE : ∀ e, e ∈ P.edges ∨ e ∈ Q.edges) :
    (∃ δ : Graph.H1 s t k →ₗ[k] (P.inter Q).H0 k, Rule P Q δ ∧
      Injective (low (k := k) P Q) ∧ Exact (low (k := k) P Q) (sum1 P Q) ∧ Exact (sum1 P Q) δ ∧
      Exact δ (high P Q) ∧ Exact (high (k := k) P Q) (sum0 P Q) ∧
      Surjective (sum0 (k := k) P Q)) ∧
    (Module.finrank k (Graph.H1 s t k) : ℤ) =
      Module.finrank k (P.H1 k) + Module.finrank k (Q.H1 k)
        - Module.finrank k ((P.inter Q).H1 k) + Module.finrank k ((P.inter Q).H0 k)
        - Module.finrank k (P.H0 k) - Module.finrank k (Q.H0 k)
        + Module.finrank k (Graph.H0 s t k) := by
  refine ⟨sequence P Q hV hE, ?_⟩
  obtain ⟨δ, -, i, e1, e2, e3, e4, o⟩ := sequence (k := k) P Q hV hE
  -- Step 3. The alternating sum of the dimensions is `0`.
  have r1 := LinearMap.finrank_range_add_finrank_ker (K := k) (low (k := k) P Q)
  have r2 := LinearMap.finrank_range_add_finrank_ker (K := k) (sum1 (k := k) P Q)
  have r3 := LinearMap.finrank_range_add_finrank_ker (K := k) δ
  have r4 := LinearMap.finrank_range_add_finrank_ker (K := k) (high (k := k) P Q)
  have r5 := LinearMap.finrank_range_add_finrank_ker (K := k) (sum0 (k := k) P Q)
  rw [LinearMap.ker_eq_bot.2 i, finrank_bot] at r1
  rw [LinearMap.exact_iff.1 e1, Module.finrank_prod] at r2
  rw [LinearMap.exact_iff.1 e2] at r3
  rw [LinearMap.exact_iff.1 e3] at r4
  rw [LinearMap.exact_iff.1 e4, LinearMap.range_eq_top.2 o, finrank_top, Module.finrank_prod] at r5
  omega

end Arche.Lessons.Next.N9Lost.TwoNetworks
