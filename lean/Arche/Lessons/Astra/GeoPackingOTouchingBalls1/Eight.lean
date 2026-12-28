import Arche.Lessons.RootSystems.Classification
import Arche.Lessons.Packing.Roots

noncomputable section
open scoped RealInnerProductSpace
open Arche.Lessons.RootSystems
open Shared Simple CartanMatrix Dynkin ClassificationDiagram ClassificationModels
open ClassificationSeries Classification
open Arche.Lessons.Packing

namespace Arche.Lessons.Astra.GeoPackingOTouchingBalls1.Eight

set_option maxHeartbeats 1600000
set_option autoImplicit false

section Models
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Φ : Set E} {v : E}
variable (h : IsRootSystem Φ) (hv : Regular Φ v) (hn : ∀ x ∈ Φ, ⟪x,x⟫ = 2)
include h hv hn

/-- Send a numbered simple system into an integral coordinate model.
The matching Gram matrices give an injection, and positive-root induction
puts the images of all roots in the designated lattice. -/
private theorem model {ι : Type} {D : Diagram ι} {a : ι ≃ simple Φ v}
    (hd : IsDiagram D a) (single : ∀ i j, D.edges i j ≤ 1)
    {N : ℕ} (u : ι → Fin N → ℤ) (c : ℝ)
    (diag : ∀ i, c * c * dot (u i) (u i) = 2)
    (off : ∀ i j, i ≠ j → c * c * dot (u i) (u j) = -(D.edges i j : ℝ))
    (L : Set (Fin N → ℤ)) (hu : ∀ i, u i ∈ L)
    (ha : ∀ x ∈ L, ∀ y ∈ L, x + y ∈ L) (hm : ∀ x ∈ L, -x ∈ L)
    {J : Type} [Finite J] (f : J → Fin N → ℤ)
    (cover : ∀ b ∈ L, c * c * dot b b = 2 → ∃ j, f j = b) :
    Φ.ncard ≤ Nat.card J := by
  classical
  let F := (numbered h hv a).constr ℝ (fun i => emb c (u i))
  have map (i : ι) : F (a i : E) = emb c (u i) := by
    rw [← numbered_apply h hv a i]
    exact Module.Basis.constr_basis _ _ _ _
  have gram : (innerₛₗ ℝ).compl₁₂ F F = innerₛₗ ℝ (E := E) := by
    apply (numbered h hv a).ext
    intro i
    apply (numbered h hv a).ext
    intro j
    simp only [LinearMap.compl₁₂_apply, numbered_apply, map]
    change ⟪emb c (u i), emb c (u j)⟫ = ⟪(a i : E), (a j : E)⟫
    rw [emb_inner]
    by_cases hij : i = j
    · subst j
      rw [diag, hn _ (simple_subset (a i).2)]
    rw [off i j hij]
    have hentry := entry h hv hd i j hij
    have hh := single i j
    rw [n, hn _ (simple_subset (a j).2), min_eq_left hh, ite_self] at hentry
    linarith
  have preserve (x y : E) : ⟪F x, F y⟫ = ⟪x,y⟫ :=
    LinearMap.congr_fun (LinearMap.congr_fun gram x) y
  have posMem : ∀ x ∈ pos Φ v, ∃ b ∈ L, F x = emb c b := by
    intro z hz
    refine pos_induction h hv (p := fun x => ∃ b ∈ L, F x = emb c b) ?_ ?_ hz
    · intro x hx
      obtain ⟨i, hi⟩ := a.surjective ⟨x, hx⟩
      exact ⟨u i, hu i, by simpa [hi] using map i⟩
    · rintro x _ y hy _ ⟨b,hb,hb'⟩
      obtain ⟨i, hi⟩ := a.surjective ⟨y, hy⟩
      have hy' : F y = emb c (u i) := by simpa [hi] using map i
      refine ⟨b + u i, ha b hb _ (hu i), ?_⟩
      rw [map_add, hb', hy']
      ext j
      simp [emb, mul_add]
  have allMem (x : Φ) : ∃ b ∈ L, F x = emb c b := by
    rcases h.pos_or_neg hv x.2 with hx | hx
    · exact posMem _ hx
    obtain ⟨b,hb,he⟩ := posMem _ hx
    refine ⟨-b, hm b hb, ?_⟩
    rw [map_neg, neg_eq_iff_eq_neg] at he
    rw [he]
    ext i
    simp [emb]
  have key (x : Φ) : ∃ j, F x = emb c (f j) := by
    obtain ⟨b,hb,he⟩ := allMem x
    have eq := preserve x x
    rw [he, emb_inner, hn x x.2] at eq
    obtain ⟨j,rfl⟩ := cover b hb eq
    exact ⟨j, he⟩
  choose index hi using key
  exact Nat.card_le_card_of_injective index fun x y he => Subtype.ext
    ((F.isometryOfInner preserve).injective (by
      change F x = F y
      rw [hi, hi, he]))

/-- Use a loose bound for both classical series. Three signed forms per
ordered pair cover the roots, and the overcount still gives strict inequality. -/
private theorem classical_bound {ι : Type} {D : Diagram ι} {a : ι ≃ simple Φ v}
    (hd : IsDiagram D a) (single : ∀ i j, D.edges i j ≤ 1)
    {N : ℕ} (u : ι → Fin N → ℤ)
    (diag : ∀ i, dot (u i) (u i) = 2)
    (off : ∀ i j, i ≠ j → dot (u i) (u j) = -(D.edges i j : ℤ)) :
    Φ.ncard ≤ (N * N - N) * 3 := by
  let J := ↥(Finset.univ : Finset (Fin N)).offDiag × Fin 3
  let f : J → Fin N → ℤ := fun j =>
    let x := sg j.1.val.1
    let y := sg j.1.val.2
    if j.2 = 0 then x - y else if j.2 = 1 then x + y else -(x + y)
  have hc : Nat.card J = (N * N - N) * 3 := by
    simp only [J, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_coe, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
  rw [← hc]
  refine model h hv hn hd single u 1 (by simp [diag]) (fun i j hij => by simp [off i j hij])
    Set.univ (by simp) (by simp) (by simp) f ?_
  intro b _ eq
  simp only [one_mul] at eq
  obtain ⟨i,j,hij,hb⟩ := norm_two (a := b) (by exact_mod_cast eq)
  let q : ↥(Finset.univ : Finset (Fin N)).offDiag :=
    ⟨(i,j), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij⟩⟩
  rcases hb with rfl | rfl | rfl
  · exact ⟨(q,0),rfl⟩
  · exact ⟨(q,1),rfl⟩
  · exact ⟨(q,2),rfl⟩

private theorem abound (k : ℕ) {a : Fin (k+1) ≃ simple Φ v}
    (hd : IsDiagram (Name.A k).diagram a) :
    Φ.ncard ≤ ((k+2)*(k+2) - (k+2))*3 := by
  have dd : ∀ i j : Fin (k+1), dot (P (k+2) i) (P (k+2) j) = g i j - g i (j+1) :=
    fun i j => by rw [dot_PP _ _ (by omega), ite_eq_left (by omega)]
  refine classical_bound h hv hn hd ?_ (fun i : Fin (k+1) => P (k+2) i) ?_ ?_
  · intro i j
    simp only [Name.diagram, path]
    split_ifs <;> omega
  · intro i
    rw [dd]
    simp [g]
  · intro i j hij
    have : i.val ≠ j.val := fun q => hij (Fin.ext q)
    rw [dd]
    simp only [Name.diagram, path, g]
    split_ifs <;> omega

private theorem dbound (k : ℕ) {a : S ![1,1,k+1] ≃ simple Φ v}
    (hd : IsDiagram (Name.D k).diagram a) :
    Φ.ncard ≤ ((k+4)*(k+4) - (k+4))*3 := by
  -- Same dot products as in ClassificationSeries.occurs_D.

  let α : S ![1,1,k+1] → Fin (k+4) → ℤ := fun i x => rootD k i x.val
  -- products with the simple roots
  have dg : ∀ (b : ℕ → ℤ) (i : ℕ), i + 1 < k+4 →
      dot (fun x : Fin (k+4) => b x.val) (fun x => g i x.val) = b i - b (i+1) := fun b i hi => by
    have := dot_P b i (N := k+4) (by omega)
    rwa [ite_eq_left hi] at this
  have dq : ∀ b : ℕ → ℤ, dot (fun x : Fin (k+4) => b x.val)
      (fun x => (if x.val = k+2 then 1 else 0) + (if x.val = k+3 then 1 else 0)) =
      b (k+2) + b (k+3) := fun b => by
    have : (fun x : Fin (k+4) => ((if x.val = k+2 then 1 else 0) + (if x.val = k+3 then 1 else 0) : ℤ))
        = sg ⟨k+2, by omega⟩ + sg ⟨k+3, by omega⟩ := by
      funext x; simp [sg, Pi.single_apply, Fin.ext_iff]
    rw [this, dot_add, dot_sg, dot_sg]
  have t2 : ∀ t : Fin (![1,1,k+1] 2), t.val < k+1 := fun t => t.2
  have t0 : ∀ t : Fin (![1,1,k+1] 0), t.val = 0 := fun t => Nat.lt_one_iff.mp t.2
  have t1 : ∀ t : Fin (![1,1,k+1] 1), t.val = 0 := fun t => Nat.lt_one_iff.mp t.2
  have val : ∀ (b : ℕ → ℤ) (i : S ![1,1,k+1]), dot (fun x : Fin (k+4) => b x.val) (α i) =
      match i with
      | none => b (k+1) - b (k+2)
      | some p => if p.1 = 0 then b (k+2) - b (k+3) else if p.1 = 1 then b (k+2) + b (k+3)
          else b (k - p.2.val) - b (k - p.2.val + 1) := by
    rintro b (_ | ⟨i, t⟩)
    · exact dg b (k+1) (by omega)
    · fin_cases i
      · exact dg b (k+2) (by omega)
      · exact dq b
      · exact dg b (k - t.val) (by omega)
  have dn : ∀ i, dot (α i) (α i) = 2 := by
    intro i
    refine (val (rootD k i) i).trans ?_
    rcases i with _ | ⟨i, t⟩
    · simp [rootD, g]
    · fin_cases i <;> simp [rootD, g]
  -- the products of two different simple roots
  have de : ∀ i j, i ≠ j → dot (α i) (α j) = -(arms ![1,1,k+1] i j : ℤ) := by
    intro i j hij
    refine (val (rootD k i) j).trans ?_
    rcases i with _ | ⟨i, t⟩ <;> rcases j with _ | ⟨j, u⟩
    · exact absurd rfl hij
    · fin_cases j
      · have := t0 u
        simp [rootD, g, arms, this]
      · have := t1 u
        simp [rootD, g, arms, this]
      · have := t2 u
        simp only [rootD, g, arms, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ite_false]
        split_ifs <;> omega
    · fin_cases i
      · have := t0 t
        simp [rootD, g, arms, this]
      · have := t1 t
        simp [rootD, arms, this]
      · have := t2 t
        simp only [rootD, g, arms, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ite_false]
        split_ifs <;> omega
    · fin_cases i <;> fin_cases j
      · exact absurd (by have := t0 t; have := t0 u; congr 2; exact Fin.ext (by simp only at *; omega)) hij
      · simp [rootD, g, arms]
      · have := t2 u
        simp only [rootD, g, arms, Fin.zero_eta, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          ite_false, ite_true, false_and]
        split_ifs <;> omega
      · simp [rootD, arms]
      · exact absurd (by have := t1 t; have := t1 u; congr 2; exact Fin.ext (by simp only at *; omega)) hij
      · have := t2 u
        simp only [rootD, arms, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          ite_false, ite_true, false_and]
        split_ifs <;> omega
      · have := t2 t
        simp only [rootD, g, arms, Fin.zero_eta, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          ite_false, ite_true, false_and]
        split_ifs <;> omega
      · have := t2 t
        simp only [rootD, g, arms, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          ite_false, ite_true, false_and]
        split_ifs <;> omega
      · have := t2 t
        have := t2 u
        have hne : t.val ≠ u.val := fun q => hij (by congr 2; exact Fin.ext q)
        simp only [rootD, g, arms, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ite_false, true_and]
        split_ifs <;> omega
  have a1 : ∀ i j, arms ![1,1,k+1] i j ≤ 1 := by
    rintro (_ | i) (_ | j) <;> simp only [arms] <;> (try split_ifs) <;> omega
  exact classical_bound h hv hn hd a1 α dn de

/-- For either proper exceptional section the last two coordinates are
opposite. We keep all 112 integral possibilities as an upper bound. -/
private theorem ebound (l : Fin 3 → ℕ) {a : S l ≃ simple Φ v}
    (hd : IsDiagram (⟨arms l, fun _ _ => False⟩ : Diagram (S l)) a)
    (hu : ∀ i, Par (rootE l i) ∧ 4 ∣ ∑ x, rootE l i x)
    (he : ∀ i, rootE l i 6 = -rootE l i 7)
    (h2 : ∀ i, dot (rootE l i) (rootE l i) = 8)
    (h4 : ∀ i j, i ≠ j → dot (rootE l i) (rootE l j) = -4 * arms l i j) :
    Φ.ncard ≤ 176 := by
  let T := ((Finset.univ : Finset (Fin 8)).powerset.filter fun s =>
    s.card % 2 = 0 ∧ Roots.layer 1 (Roots.signs s) 6 = -Roots.layer 1 (Roots.signs s) 7)
  have size : T.card = 64 := by unfold T; decide +kernel
  let J := Roots.Signed ⊕ ↥T
  let f : J → Fin 8 → ℤ := Sum.elim (fun p => Roots.layer 0 (Roots.signed p))
    (fun s => Roots.layer 1 (Roots.signs s.val))
  have hc : Nat.card J = 176 := by
    simp only [J, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Roots.integerCount, size]; decide
  rw [← hc]
  let L : Set (Fin 8 → ℤ) := {x | x ∈ L8 ∧ x 6 = -x 7}
  have single : ∀ i j, arms l i j ≤ 1 := by
    rintro (_ | i) (_ | j) <;> simp only [arms] <;> (try split_ifs) <;> omega
  refine model h hv hn hd single (rootE l) (1/2) (fun i => by norm_num [h2])
    (fun i j hij => ?_) L (fun i => ⟨hu i, he i⟩) ?_ ?_ f ?_
  · rw [h4 i j hij]
    push_cast
    ring
  · rintro x ⟨⟨hx,hx'⟩,hx6⟩ y ⟨⟨hy,hy'⟩,hy6⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa using Par.sub hy hx (-1)
    · simp only [Pi.add_apply, Finset.sum_add_distrib]
      exact dvd_add hx' hy'
    · simp only [Pi.add_apply]; omega
  · rintro x ⟨⟨hx,hx'⟩,hx6⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have h0 : Par (0 : Fin 8 → ℤ) := Or.inl (by simp)
      simpa using Par.sub hx h0 1
    · simp only [Pi.neg_apply, Finset.sum_neg_distrib]
      exact dvd_neg.mpr hx'
    · simp only [Pi.neg_apply]; omega
  · rintro b ⟨⟨hp,hs⟩,hb⟩ hbb
    have norm : dot b b = 8 := by
      have : (dot b b : ℝ) = 8 := by linarith
      exact_mod_cast this
    obtain ⟨p, x, hp', hx⟩ := par_form hp
    have layer : b = Roots.layer p x := by rw [hx]; funext i; simp [Roots.layer, add_comm]
    rw [layer] at hb norm hs
    have hD := (Roots.sumLayer p x).mp (Int.emod_eq_zero_of_dvd hs)
    rcases hp' with rfl | rfl
    · have hQ : Roots.Q x = 2 := by
        have hmul : dot (Roots.layer 0 x) (Roots.layer 0 x) = 4 * Roots.Q x := by
          simp only [dot, Roots.layer, Roots.Q, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        omega
      obtain ⟨p, rfl⟩ := (Roots.signedRange x).mp ⟨hD, hQ⟩
      exact ⟨Sum.inl p, layer.symm⟩
    · have hH : Roots.H x = 8 := by simpa [Roots.H, sq, dot, Roots.layer] using norm
      obtain ⟨s, hs', rfl⟩ := (Roots.signsRange x).mp ⟨hD, hH⟩
      exact ⟨Sum.inr ⟨s, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hs', hb⟩⟩, layer.symm⟩

omit h hv in
private theorem noArrow {ι : Type} {D : Diagram ι} {a : ι ≃ simple Φ v}
    (hd : IsDiagram D a) (i j : ι) : ¬ D.arrow i j := by
  intro hij
  have hh := (hd.2.2 i j).mp hij
  have hi := hn _ (simple_subset (a i).2)
  have hj := hn _ (simple_subset (a j).2)
  rw [real_inner_self_eq_norm_sq] at hi hj
  nlinarith [hh.2, norm_nonneg (a j : E)]

/-- Rank at most eight, equal root lengths. Outside type E8 every
irreducible system has strictly fewer than thirty roots per rank. -/
theorem rankBound [Nontrivial E] [FiniteDimensional ℝ E] (hi : Shared.Irreducible Φ)
    (hr : Module.finrank ℝ E ≤ 8) :
    Φ.ncard < 30 * Module.finrank ℝ E ∨
    (Module.finrank ℝ E = 8 ∧ ∃ a : Name.E8.V ≃ simple Φ v, IsDiagram Name.E8.diagram a) := by
  obtain ⟨t,a,hd⟩ := part_a h hv hi
  have rank : Module.finrank ℝ E = Nat.card t.V := by
    let := (finite_simple (v := v) h).fintype
    rw [Nat.card_congr a, Nat.card_eq_fintype_card, Module.finrank_eq_card_basis (basis h hv)]
  cases t with
  | A k =>
    have key := abound h hv hn k hd
    simp [Name.V] at rank
    left
    have : k ≤ 7 := by omega
    interval_cases k <;> omega
  | D k =>
    have key := dbound h hv hn k hd
    simp [Name.V, S, Nat.card_eq_fintype_card, Fintype.card_sigma, Fin.sum_univ_succ] at rank
    left
    have : k ≤ 4 := by omega
    interval_cases k <;> omega
  | E6 =>
    have key := ebound h hv hn ![1,2,2] hd (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
    rw [rank]
    left
    exact key.trans_lt (by rw [Nat.card_eq_fintype_card]; decide +kernel)
  | E7 =>
    have key := ebound h hv hn ![1,2,3] hd (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
    rw [rank]
    left
    exact key.trans_lt (by rw [Nat.card_eq_fintype_card]; decide +kernel)
  | E8 =>
    right
    refine ⟨?_, a, hd⟩
    rw [rank, Nat.card_eq_fintype_card]
    decide +kernel
  | B k =>
    exact (noArrow hn hd ⟨k,by omega⟩ ⟨k+1,by omega⟩ (by simp [Name.diagram,wdiag])).elim
  | C k =>
    exact (noArrow hn hd ⟨k+2,by omega⟩ ⟨k+1,by omega⟩ (by simp [Name.diagram,wdiag])).elim
  | F4 => exact (noArrow hn hd 1 2 (by simp [Name.diagram,wdiag])).elim
  | G2 => exact (noArrow hn hd 0 1 (by simp [Name.diagram,wdiag])).elim

end Models


section Components
open Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Full (Φ : Set E) : Prop where
  card : Φ.ncard = 240
  norm : ∀ x ∈ Φ, ⟪x,x⟫ = 2
  integral : ∀ x ∈ Φ, ∀ y ∈ Φ, ∃ k : ℤ, ⟪x,y⟫ = (k:ℝ)
  refl : ∀ x ∈ Φ, ∀ y ∈ Φ, y - ⟪y,x⟫ • x ∈ Φ

private structure Family (Φ : Set E) : Prop where
  finite : Φ.Finite
  norm : ∀ x ∈ Φ, ⟪x,x⟫ = 2
  integral : ∀ x ∈ Φ, ∀ y ∈ Φ, ∃ k : ℤ, ⟪x,y⟫ = (k:ℝ)
  refl : ∀ x ∈ Φ, ∀ y ∈ Φ, y - ⟪y,x⟫ • x ∈ Φ

variable {Φ A B : Set E}

private theorem Family.nz (h : Family Φ) {x : E} (hx : x ∈ Φ) : x ≠ 0 := by
  rintro rfl
  simpa using h.norm _ hx

private theorem Family.system (h : Family Φ) (hs : Submodule.span ℝ Φ = ⊤) :
    IsRootSystem Φ := by
  have hn (x : E) (hx : x ∈ Φ) (y : E) : n y x = ⟪y,x⟫ := by
    rw [n, h.norm _ hx]; ring
  refine ⟨h.finite, fun h0 => h.nz h0 rfl, hs, ?_, ?_, ?_⟩
  · intro x hx y hy
    rw [s_apply, hn x hx]; exact h.refl x hx y hy
  · intro x hx y hy
    rw [hn x hx]; exact h.integral y hy x hx
  · intro x hx c hc
    have hh := h.norm _ hc
    rw [real_inner_smul_left, real_inner_smul_right, h.norm _ hx] at hh
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (by nlinarith : c^2 = (1:ℝ)^2)

private theorem Family.part (h : Family (A ∪ B))
    (orth : ∀ x ∈ A, ∀ y ∈ B, ⟪x,y⟫ = 0) : Family A := by
  refine ⟨h.finite.subset Set.subset_union_left, fun x hx => h.norm x (.inl hx),
    fun x hx y hy => h.integral x (.inl hx) y (.inl hy), ?_⟩
  intro x hx y hy
  by_cases hz : ⟪y,x⟫ = 0
  · simpa [hz]
  rcases h.refl x (.inl hx) y (.inl hy) with ht | ht
  · exact ht
  have hh := orth x hx _ ht
  rw [inner_sub_right, real_inner_smul_right, real_inner_comm x y, h.norm _ (.inl hx)] at hh
  exact (hz (by linarith)).elim

private theorem orthogonal_spans (orth : ∀ x ∈ A, ∀ y ∈ B, ⟪x,y⟫ = 0) :
    Disjoint (Submodule.span ℝ A) (Submodule.span ℝ B) := by
  apply (Submodule.orthogonal_disjoint (Submodule.span ℝ A)).mono_right
  rw [Submodule.span_le]
  intro y hy x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact orth x hx y hy
  | zero => simp
  | add _ _ _ _ ih ih' => simp [inner_add_left, ih, ih']
  | smul _ _ _ ih => simp [real_inner_smul_left, ih]

variable [FiniteDimensional ℝ E]

private theorem Family.positive (h : Family Φ) (ne : Φ.Nonempty) :
    0 < finrank ℝ (Submodule.span ℝ Φ) := by
  obtain ⟨x,hx⟩ := ne
  exact finrank_pos_iff.mpr ⟨⟨x,Submodule.subset_span hx⟩, 0,
    fun eq => h.nz hx (congrArg Subtype.val eq)⟩

private theorem Family.small (h : Family Φ) (ne : Φ.Nonempty)
    (hi : Shared.Irreducible Φ) (hr : finrank ℝ (Submodule.span ℝ Φ) < 8) :
    Φ.ncard < 30 * finrank ℝ (Submodule.span ℝ Φ) := by
  let U := Submodule.span ℝ Φ
  let Ψ : Set U := {x | (x : E) ∈ Φ}
  have : Nontrivial U := finrank_pos_iff.mp (h.positive ne)
  have he : U.subtype '' Ψ = Φ := by
    ext x
    exact ⟨by rintro ⟨p,hp,rfl⟩; exact hp,
      fun hx => ⟨⟨x, Submodule.subset_span hx⟩, hx, rfl⟩⟩
  have hf : Family Ψ := ⟨h.finite.preimage Subtype.val_injective.injOn,
    fun x hx => h.norm x hx, fun x hx y hy => h.integral x hx y hy,
    fun x hx y hy => h.refl x hx y hy⟩
  have sys := hf.system (by
    apply Submodule.map_injective_of_injective U.injective_subtype
    rw [Submodule.map_span, he, Submodule.map_top, Submodule.range_subtype])
  have ir : Shared.Irreducible Ψ := by
    rintro ⟨A,B,hA,hB,eq,ho⟩
    refine hi ⟨U.subtype '' A, U.subtype '' B, hA.image _, hB.image _, ?_, ?_⟩
    · rw [← Set.image_union, ← eq, he]
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      exact ho x hx y hy
  obtain ⟨v,hv⟩ := sys.exists_regular
  have hc : Ψ.ncard = Φ.ncard := by
    rw [← Set.ncard_image_of_injective Ψ U.injective_subtype, he]
  rw [← hc]
  exact (rankBound sys hv hf.norm ir hr.le).resolve_right (fun h => hr.ne h.1)

/-- Split orthogonal components recursively, adding their ranks.
A reducible family has a strict deficit when the total rank is at most eight. -/
private theorem dichotomy (h : Family Φ) (ne : Φ.Nonempty)
    (hr : finrank ℝ (Submodule.span ℝ Φ) ≤ 8) :
    Φ.ncard < 30 * finrank ℝ (Submodule.span ℝ Φ) ∨
    (finrank ℝ (Submodule.span ℝ Φ) = 8 ∧ Shared.Irreducible Φ) := by
  generalize he : finrank ℝ (Submodule.span ℝ Φ) = d at *
  induction d using Nat.strong_induction_on generalizing Φ with
  | ind d ih =>
    by_cases hi : Shared.Irreducible Φ
    · rcases hr.eq_or_lt with hd | hd
      · exact .inr ⟨hd,hi⟩
      · subst d; exact .inl (h.small ne hi hd)
    unfold Shared.Irreducible at hi
    obtain ⟨A,B,hA,hB,rfl,orth⟩ := not_not.mp hi
    have ha := h.part orth
    have h' : Family (B ∪ A) := by rwa [Set.union_comm]
    have hb := h'.part (fun x hx y hy => by rw [real_inner_comm]; exact orth y hy x hx)
    have add := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ A) (Submodule.span ℝ B)
    rw [← Submodule.span_union, he, (orthogonal_spans orth).eq_bot, finrank_bot, add_zero] at add
    have pa := ha.positive hA
    have pb := hb.positive hB
    have ltA : finrank ℝ (Submodule.span ℝ A) < d := by omega
    have ltB : finrank ℝ (Submodule.span ℝ B) < d := by omega
    have ca := (ih _ ltA ha hA (by omega) rfl).resolve_right (fun h => by omega)
    have cb := (ih _ ltB hb hB (by omega) rfl).resolve_right (fun h => by omega)
    have := Set.ncard_union_le A B
    left; omega

private theorem identify (hr : finrank ℝ E = 8) (h : Full Φ) :
    IsRootSystem Φ ∧ ∃ v, Regular Φ v ∧
      ∃ a : Name.E8.V ≃ simple Φ v, IsDiagram Name.E8.diagram a := by
  have hf : Family Φ :=
    ⟨Set.finite_of_ncard_pos (by rw [h.card]; decide), h.norm, h.integral, h.refl⟩
  have ne := (Set.ncard_pos hf.finite).mp (by rw [h.card]; decide)
  have bound := Submodule.finrank_le (Submodule.span ℝ Φ)
  have card := h.card
  obtain ⟨he,hi⟩ := (dichotomy hf ne (by omega)).resolve_left (by omega)
  have sys := hf.system (Submodule.eq_top_of_finrank_eq (he.trans hr.symm))
  obtain ⟨v,hv⟩ := sys.exists_regular
  have : Nontrivial E := finrank_pos_iff.mp (by rw [hr]; decide : 0 < finrank ℝ E)
  have hd := (rankBound sys hv h.norm hi hr.le).resolve_left (by omega)
  exact ⟨sys, v, hv, hd.2⟩

/-- Two full families have diagram E8. The isomorphism preserves all
pairings on roots, and extension from a basis makes it orthogonal. -/
theorem unique (hr : Module.finrank ℝ E = 8) {Φ Ψ : Set E} (h : Full Φ) (h' : Full Ψ) :
    ∃ f : E ≃ₗᵢ[ℝ] E, f '' Φ = Ψ := by
  obtain ⟨sys,v,hv,a,hd⟩ := identify hr h
  obtain ⟨sys',v',hv',a',hd'⟩ := identify hr h'
  obtain ⟨f,eq,hn⟩ := determines sys hv sys' hv' hd hd'
  have gram : (innerₛₗ ℝ).compl₁₂ (f : E →ₗ[ℝ] E) (f : E →ₗ[ℝ] E) = innerₛₗ ℝ (E := E) := by
    apply (basis sys hv).ext
    intro x
    apply (basis sys hv).ext
    intro y
    simp only [LinearMap.compl₁₂_apply, basis_apply, LinearEquiv.coe_toLinearMap]
    have hy := simple_subset y.2
    have hp : f y ∈ Ψ := eq ▸ Set.mem_image_of_mem f hy
    have key := hn _ hy _ (simple_subset x.2)
    rw [n, n, h'.norm _ hp, h.norm _ hy] at key
    change ⟪f x,f y⟫ = ⟪(x:E),(y:E)⟫
    linarith
  exact ⟨f.isometryOfInner (fun x y => LinearMap.congr_fun (LinearMap.congr_fun gram x) y), eq⟩

end Components
end Arche.Lessons.Astra.GeoPackingOTouchingBalls1.Eight

