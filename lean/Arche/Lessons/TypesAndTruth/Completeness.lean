import Mathlib.Order.Zorn
import Arche.Lessons.TypesAndTruth.Schemes

/-!
# What holds in all models of a theory that contains `PA` is provable

This is Gödel's completeness theorem, by Henkin's construction, for the proofs of
`Provability.lean`. It is used to show that something is provable in `PA`: one argues in an
arbitrary model of `PA`.
-/

noncomputable section
namespace Arche.Lessons.TypesAndTruth.Completeness
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.TypesAndTruth.Provability
open Arche.Lessons.TypesAndTruth.Models

/-! ### Conclusions from sets of sentences with parameters -/

section
variable {Δ : Set (Fm ℕ 0)} {A B G : Fm ℕ 0}

lemma neg_of_imp (h : Hil Δ (.imp A G)) : Hil (insert G.neg Δ) A.neg := by
  have s : Δ ⊆ insert A.neg.neg (insert G.neg Δ) := fun _ hx => .inr (.inr hx)
  exact .contra (.mp (h.mono s) (.mem (by rw [Fm.neg_neg]; exact .inl rfl))) (.mem (.inr (.inl rfl)))

lemma by_cases' (h : Hil Δ (.imp A G)) (h' : Hil Δ (.imp A.neg G)) : Hil Δ G := by
  have := neg_of_imp h'
  rw [Fm.neg_neg] at this
  exact .contra this (neg_of_imp h)

lemma of_neg_imp (h : Hil Δ (Fm.imp A B).neg) : Hil Δ A ∧ Hil Δ B.neg := by
  have s : ∀ C, Δ ⊆ insert C Δ := fun _ _ hx => .inr hx
  constructor
  · refine .contra (B := .imp A B) ?_ (h.mono (s _))
    refine .ded ?_
    exact .explode (.mem (Set.mem_insert A _)) (.mem (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) _
  · refine .contra (B := .imp A B) ?_ (h.mono (s _))
    rw [Fm.neg_neg]; exact .const _ (.mem (.inl rfl))

lemma Hil.inst {A : Fm ℕ 1} (h : Hil Δ (.all A)) (t : Tm (ℕ ⊕ Fin 0)) : Hil Δ (A.at_ t) :=
  .mp (.mp (.log (.sch (.inst A t))) h) (.self _)

/-- A sentence `∃x A(x) → A(c)` with a new parameter `c` may be added. -/
lemma henkin_step {A : Fm ℕ 1} {c : ℕ} (hΔ : ∀ B ∈ Δ, ¬ B.has c) (hG : ¬ G.has c) (hA : ¬ A.has c)
    (h : Hil (insert (.imp (.ex A) (A.at_ (par c))) Δ) G) : Hil Δ G := by
  have hn : ∀ {n} (B : Fm ℕ n), B.neg.has c → B.has c := by
    intro n B
    induction B with
    | eq s t => exact id
    | ne s t => exact id
    | and A B ia ib => exact Or.imp ia ib
    | or A B ia ib => exact Or.imp ia ib
    | all A ih => exact ih
    | ex A ih => exact ih
  obtain ⟨h1, h2⟩ := of_neg_imp (neg_of_imp h.ded)
  refine .contra h1 (Hil.gen (A := A.neg) (c := c) ?_ (fun e => hA (hn _ e)) ?_)
  · rintro B (rfl | hB) e
    · exact hG (hn _ e)
    · exact hΔ B hB e
  · rwa [Fm.at_, ← Fm.neg_sub]
end

/-! ### Complete sets of sentences with examples -/

/-- `Δ` does not prove `G`, it decides each sentence, and it has examples. -/
structure Full (Δ : Set (Fm ℕ 0)) : Prop where
  closed : ∀ {A}, Hil Δ A → A ∈ Δ
  neg : ∀ A, A.neg ∈ Δ ↔ A ∉ Δ
  wit : ∀ A : Fm ℕ 1, .ex A ∈ Δ → ∃ t, A.at_ t ∈ Δ

lemma exists_full (Δ₀ : Set (Fm ℕ 0)) (h₀ : ∀ B ∈ Δ₀, ∀ c, ¬ B.has c) (G : Fm ℕ 0)
    (hG : ¬ Hil Δ₀ G) : ∃ Δ, Full Δ ∧ Δ₀ ⊆ Δ ∧ G ∉ Δ := by
  have : Nonempty (Fm ℕ 1) := ⟨.eq (x_ 0) (x_ 0)⟩
  obtain ⟨en, hen⟩ := exists_surjective_nat (Fm ℕ 1)
  choose bd hbd using fun A : Fm ℕ 1 => fm_fresh A
  obtain ⟨g, hg⟩ := fm_fresh G
  -- the numbers `b i` bound the parameters used before the step `i`
  let b : ℕ → ℕ := fun i => Nat.rec g (fun i x => max x (bd (en i)) + 1) i
  let c : ℕ → ℕ := fun i => max (b i) (bd (en i))
  have hb : ∀ i, b (i + 1) = c i + 1 := fun i => rfl
  let ax : ℕ → Fm ℕ 0 := fun i => .imp (.ex (en i)) ((en i).at_ (par (c i)))
  let Δ : ℕ → Set (Fm ℕ 0) := fun i => Δ₀ ∪ ax '' {j | j < i}
  have mono : Monotone b := monotone_nat_of_le_succ fun i => by
    rw [hb]; exact (le_max_left _ _).trans (Nat.le_succ _)
  have hat : ∀ (A : Fm ℕ 1) (c p : ℕ), (A.at_ (par c)).has p → A.has p ∨ p = c := by
    intro A c p h
    by_contra! H
    -- `p` could be renamed without a change
    have key : ∀ {n m} (A : Fm ℕ n) (σ : ℕ ⊕ Fin n → Tm (ℕ ⊕ Fin m)),
        (∀ q, A.has q → ¬ (σ (.inl q)).has (.inl p)) → (∀ i, ¬ (σ (.inr i)).has (.inl p)) →
        ¬ (A.sub σ).has p := by
      have T : ∀ {n m} (t : Tm (ℕ ⊕ Fin n)) (σ : ℕ ⊕ Fin n → Tm (ℕ ⊕ Fin m)),
          (∀ q, t.has (.inl q) → ¬ (σ (.inl q)).has (.inl p)) →
          (∀ i, ¬ (σ (.inr i)).has (.inl p)) → ¬ (t.bind σ).has (.inl p) := by
        intro n m t σ h1 h2
        induction t with
        | var x =>
          rcases x with x | i
          · exact h1 x rfl
          · exact h2 i
        | app f a ih => rintro ⟨i, hi⟩; exact ih i (fun q hq => h1 q ⟨i, hq⟩) hi
      have W : ∀ {m} (t : Tm (ℕ ⊕ Fin m)), (t.bind wk).has (.inl p) → t.has (.inl p) := by
        intro m t
        induction t with
        | var x =>
          rcases x with x | i
          · intro h; exact congrArg _ (Sum.inl.inj h)
          · intro h; cases h
        | app f a ih => rintro ⟨i, hi⟩; exact ⟨i, ih i hi⟩
      intro n m A
      induction A generalizing m with
      | eq s t => intro σ h1 h2; rintro (h | h)
                  · exact T s σ (fun q hq => h1 q (.inl hq)) h2 h
                  · exact T t σ (fun q hq => h1 q (.inr hq)) h2 h
      | ne s t => intro σ h1 h2; rintro (h | h)
                  · exact T s σ (fun q hq => h1 q (.inl hq)) h2 h
                  · exact T t σ (fun q hq => h1 q (.inr hq)) h2 h
      | and A B ia ib => intro σ h1 h2; rintro (h | h)
                         · exact ia σ (fun q hq => h1 q (.inl hq)) h2 h
                         · exact ib σ (fun q hq => h1 q (.inr hq)) h2 h
      | or A B ia ib => intro σ h1 h2; rintro (h | h)
                        · exact ia σ (fun q hq => h1 q (.inl hq)) h2 h
                        · exact ib σ (fun q hq => h1 q (.inr hq)) h2 h
      | all A ih | ex A ih =>
        intro σ h1 h2
        refine ih (lift σ) (fun q hq h => h1 q hq (W _ ?_)) fun i => ?_
        · simpa [lift] using h
        · refine Fin.lastCases ?_ (fun j h => h2 j (W _ ?_)) i
          · rw [lift, snoc_last]; intro h; cases h
          · simpa [lift] using h
    refine key A _ (fun q hq h => ?_) (fun i => ?_) h
    · simp only [snoc_inl] at h
      exact H.1 ((Sum.inl.inj h : q = p) ▸ hq)
    · refine Fin.lastCases ?_ (fun j => j.elim0) i
      rw [snoc_last]; intro h; exact H.2 (Sum.inl.inj h).symm
  have fresh : ∀ i, ∀ B ∈ Δ i, ∀ p, B.has p → p < b i := by
    rintro i B (hB | ⟨j, hj, rfl⟩) p hp
    · exact absurd hp (h₀ B hB p)
    · have h1 : b (j + 1) ≤ b i := mono hj
      rw [hb] at h1
      have : (en j).has p ∨ p = c j := by
        rcases hp with hp | hp
        · left
          have hn : ∀ {n} (B : Fm ℕ n), B.neg.has p → B.has p := by
            intro n B
            induction B with
            | eq s t => exact id
            | ne s t => exact id
            | and A B ia ib => exact Or.imp ia ib
            | or A B ia ib => exact Or.imp ia ib
            | all A ih => exact ih
            | ex A ih => exact ih
          exact hn _ hp
        · exact hat _ _ _ hp
      rcases this with h | rfl
      · have := (hbd _ p h).trans_le (le_max_right (b j) (bd (en j)))
        exact this.trans h1
      · exact h1
  have step : ∀ i, ¬ Hil (Δ i) G := by
    intro i
    induction i with
    | zero =>
      have : Δ 0 = Δ₀ := by simp [Δ]
      rwa [this]
    | succ i ih =>
      intro h
      have e : Δ (i + 1) = insert (ax i) (Δ i) := by
        ext x
        simp only [Δ, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff,
          Nat.lt_succ_iff_lt_or_eq]
        constructor
        · rintro (h | ⟨j, h | rfl, rfl⟩)
          · exact .inr (.inl h)
          · exact .inr (.inr ⟨j, h, rfl⟩)
          · exact .inl rfl
        · rintro (rfl | h | ⟨j, h, rfl⟩)
          · exact .inr ⟨i, .inr rfl, rfl⟩
          · exact .inl h
          · exact .inr ⟨j, .inl h, rfl⟩
      rw [e] at h
      refine ih (henkin_step (c := c i) (fun B hB hp => ?_) (fun hp => ?_) (fun hp => ?_) h)
      · exact absurd (fresh i B hB _ hp) (not_lt.2 (le_max_left _ _))
      · exact absurd ((hg _ hp).trans_le (mono (Nat.zero_le i))) (not_lt.2 (le_max_left _ _))
      · exact absurd (hbd _ _ hp) (not_lt.2 (le_max_right _ _))
  have hmono : Monotone Δ := fun i j hij => Set.union_subset_union_right _
    (Set.image_mono fun x (hx : x < i) => hx.trans_le hij)
  have hω : ¬ Hil (⋃₀ Set.range Δ) G := by
    intro h
    obtain ⟨_, ⟨i, rfl⟩, h⟩ := Hil.chain (c := Set.range Δ)
      hmono.isChain_range ⟨_, 0, rfl⟩ h
    exact step i h
  -- a largest set that does not prove `G`
  obtain ⟨M, hM, hmax⟩ := zorn_subset_nonempty {S : Set (Fm ℕ 0) | ¬ Hil S G}
    (fun C hC hch hne => ⟨⋃₀ C, fun h => by
      obtain ⟨s, hs, h⟩ := Hil.chain hch hne h
      exact hC hs h, fun s hs => Set.subset_sUnion_of_mem hs⟩) _ hω
  have hMG : ¬ Hil M G := hmax.prop
  have ins : ∀ A, A ∉ M → Hil M (.imp A G) := fun A hA => by
    by_contra h
    have : ¬ Hil (insert A M) G := fun h' => h h'.ded
    exact hA (hmax.le_of_ge this (Set.subset_insert _ _) (.inl rfl))
  have closed : ∀ {A}, Hil M A → A ∈ M := fun {A} h => by
    by_contra hA; exact hMG (.mp (ins A hA) h)
  have hneg : ∀ A, A.neg ∈ M ↔ A ∉ M := fun A =>
    ⟨fun h h' => hMG (.explode (.mem h') (.mem h) _), fun h => by
      by_contra h'; exact hMG (by_cases' (ins A h) (ins _ h'))⟩
  refine ⟨M, ⟨closed, hneg, fun A hA => ?_⟩, ?_, fun h => hMG (.mem h)⟩
  · obtain ⟨i, rfl⟩ := hen A
    refine ⟨par (c i), closed (.mp (.mem (hM ?_)) (.mem hA))⟩
    exact ⟨_, ⟨i + 1, rfl⟩, .inr ⟨i, Nat.lt_succ_self i, rfl⟩⟩
  · exact fun x hx => hM ⟨_, ⟨0, rfl⟩, .inl hx⟩

namespace Full
variable {Δ : Set (Fm ℕ 0)} (hF : Full Δ)
include hF

lemma imp (A B : Fm ℕ 0) : .imp A B ∈ Δ ↔ (A ∈ Δ → B ∈ Δ) := by
  refine ⟨fun h h' => hF.closed (.mp (.mem h) (.mem h')), fun h => ?_⟩
  by_cases hA : A ∈ Δ
  · exact hF.closed (.const _ (.mem (h hA)))
  · refine hF.closed (.ded ?_)
    exact .explode (.mem (Set.mem_insert A _)) (.mem (Set.mem_insert_of_mem _ ((hF.neg A).2 hA))) _

lemma or (A B : Fm ℕ 0) : .or A B ∈ Δ ↔ A ∈ Δ ∨ B ∈ Δ := by
  have := hF.imp A.neg B
  rw [Fm.imp, Fm.neg_neg, hF.neg] at this
  rw [this]; tauto

lemma and (A B : Fm ℕ 0) : .and A B ∈ Δ ↔ A ∈ Δ ∧ B ∈ Δ := by
  have h := hF.neg (.or A.neg B.neg)
  rw [Fm.neg, Fm.neg_neg, Fm.neg_neg, hF.or, hF.neg, hF.neg] at h
  rw [h]; tauto

lemma inst {A : Fm ℕ 1} (h : .all A ∈ Δ) (t) : A.at_ t ∈ Δ := hF.closed (Hil.inst (.mem h) t)

lemma ex (A : Fm ℕ 1) : .ex A ∈ Δ ↔ ∃ t, A.at_ t ∈ Δ := by
  refine ⟨hF.wit A, fun ⟨t, h⟩ => ?_⟩
  by_contra h'
  have := hF.inst (A := A.neg) ((hF.neg (.ex A)).2 h') t
  rw [Fm.at_, ← Fm.neg_sub, hF.neg] at this
  exact this h

lemma all (A : Fm ℕ 1) : .all A ∈ Δ ↔ ∀ t, A.at_ t ∈ Δ := by
  refine ⟨hF.inst, fun h => ?_⟩
  by_contra h'
  obtain ⟨t, ht⟩ := hF.wit A.neg ((hF.neg (.all A)).2 h')
  rw [Fm.at_, ← Fm.neg_sub, hF.neg] at ht
  exact ht (h t)

/-- Insert terms for the variables bound in front. -/
lemma close {P : Type} : ∀ (n : ℕ) (B : Fm P n) (σ : P ⊕ Fin 0 → Tm (ℕ ⊕ Fin 0)),
    B.close.sub σ ∈ Δ → ∀ τ : P ⊕ Fin n → Tm (ℕ ⊕ Fin 0), (∀ p, τ (.inl p) = σ (.inl p)) →
    B.sub τ ∈ Δ
  | 0, B, σ, h, τ, e => by
    have : τ = σ := by
      funext x; rcases x with p | i
      · exact e p
      · exact i.elim0
    rw [this]; exact h
  | n + 1, B, σ, h, τ, e => by
    let τ' : P ⊕ Fin n → Tm (ℕ ⊕ Fin 0) := Sum.elim (fun p => τ (.inl p)) fun i => τ (.inr i.castSucc)
    have := hF.inst (close n (.all B) σ h τ' e) (τ (.inr (Fin.last n)))
    rw [Fm.lift_at] at this
    convert this using 2
    funext x; refine snoc_cases ?_ ?_ ?_ x <;> simp [τ']
end Full

/-! ### The model of the closed terms -/

section model
variable {Δ : Set (Fm ℕ 0)} (hF : Full Δ) (hPA : ∀ E, IsAxiom E → emb E ∈ Δ)
include hF hPA

lemma axm {n : ℕ} {B : Fm Empty n} (h : Ax n B) (τ : Empty ⊕ Fin n → Tm (ℕ ⊕ Fin 0)) :
    B.sub τ ∈ Δ :=
  hF.close n B _ (hPA _ ⟨n, B, h, rfl⟩) τ fun p => p.elim

lemma eq_refl (s : Tm (ℕ ⊕ Fin 0)) : .eq s s ∈ Δ := axm hF hPA .refl fun _ => s

/-- Equal terms may be exchanged in an equation. -/
lemma eq_subst {j : ℕ} (A : Fm Empty (j + 1)) (hA : A.IsLit) (e : Fin j → Tm (ℕ ⊕ Fin 0))
    {s t : Tm (ℕ ⊕ Fin 0)} (h : .eq s t ∈ Δ) (h' : A.sub (snoc (Sum.elim Empty.elim e) s) ∈ Δ) :
    A.sub (snoc (Sum.elim Empty.elim e) t) ∈ Δ := by
  have := axm hF hPA (.subst A hA) (snoc (snoc (Sum.elim Empty.elim e) s) t)
  rw [imp_sub, hF.imp] at this
  have q : ∀ u, (fun x => (plug (P := Empty) (fun i : Fin j => i.castSucc.castSucc) u x).bind
      (snoc (snoc (Sum.elim Empty.elim e) s) t)) = snoc (Sum.elim Empty.elim e)
        (u.bind (snoc (snoc (Sum.elim Empty.elim e) s) t)) := by
    intro u; funext x
    refine snoc_cases (fun p => p.elim) ?_ (fun i => ?_) x
    · simp [plug]
    · simp only [plug, Fin.lastCases_castSucc, x_, Tm.bind]
      rw [snoc_cast, snoc_cast, snoc_cast]
  simp only [Fm.sub, hF.and, Fm.sub_sub, q] at this
  have e1 : (x_ (Fin.last j).castSucc : Tm (Empty ⊕ Fin (j + 2))).bind
      (snoc (snoc (Sum.elim Empty.elim e) s) t) = s := by
    simp only [x_, Tm.bind]; rw [snoc_cast, snoc_last]
  have e2 : (x_ (Fin.last (j + 1)) : Tm (Empty ⊕ Fin (j + 2))).bind
      (snoc (snoc (Sum.elim Empty.elim e) s) t) = t := by
    simp only [x_, Tm.bind]; rw [snoc_last]
  rw [e1, e2] at this
  exact this ⟨h, h'⟩

lemma eq_symm {s t : Tm (ℕ ⊕ Fin 0)} (h : .eq s t ∈ Δ) : .eq t s ∈ Δ := by
  have := eq_subst hF hPA (j := 1) (.eq (x_ 1) (x_ 0)) trivial (fun _ => s) h
  exact this (eq_refl hF hPA s)
lemma eq_trans {s t u : Tm (ℕ ⊕ Fin 0)} (h : .eq s t ∈ Δ) (h' : .eq t u ∈ Δ) : .eq s u ∈ Δ := by
  have := eq_subst hF hPA (j := 1) (.eq (x_ 0) (x_ 1)) trivial (fun _ => s) h'
  exact this h

lemma eq_app {k : ℕ} (f : Sym k) {a b : Fin k → Tm (ℕ ⊕ Fin 0)} (h : ∀ i, .eq (a i) (b i) ∈ Δ) :
    .eq (.app f a) (.app f b) ∈ Δ := by
  classical
  -- exchange the arguments one after the other
  have key : ∀ s : Finset (Fin k),
      .eq (.app f a) (.app f fun i => if i ∈ s then b i else a i) ∈ Δ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using eq_refl hF hPA (.app f a)
    | insert i s hi ih =>
      refine eq_trans hF hPA ih ?_
      let c : Fin k → Tm (ℕ ⊕ Fin 0) := fun i => if i ∈ s then b i else a i
      have := eq_subst hF hPA (j := k) (.eq (.app f fun j => x_ j.castSucc)
        (.app f fun j => if j = i then x_ (Fin.last k) else x_ j.castSucc)) trivial c (h i)
      have e : ∀ t, (Fm.eq (P := Empty) (.app f fun j => x_ j.castSucc)
          (.app f fun j => if j = i then x_ (Fin.last k) else x_ j.castSucc)).sub
          (snoc (Sum.elim Empty.elim c) t) =
          .eq (.app f c) (.app f fun j => if j = i then t else c j) := by
        intro t
        simp only [Fm.sub, Tm.bind]
        congr 2
        · funext j; simp only [x_, Tm.bind]; rw [snoc_cast]; rfl
        · funext j; split_ifs <;> simp only [x_, Tm.bind]
          · rw [snoc_last]
          · rw [snoc_cast]; rfl
      rw [e, e] at this
      have q : (fun j => if j = i then a i else c j) = c := by
        funext j; split_ifs with hj
        · subst hj; simp [c, hi]
        · rfl
      have q' : (fun j => if j = i then b i else c j) = fun j => if j ∈ insert i s then b j else a j := by
        funext j; by_cases hj : j = i
        · subst hj; simp
        · simp [c, hj]
      rw [q, q'] at this
      exact this (eq_refl hF hPA _)
  simpa using key Finset.univ

/-- Closed terms are identified if `Δ` contains the equation. -/
def sd : Setoid (Tm (ℕ ⊕ Fin 0)) where
  r s t := .eq s t ∈ Δ
  iseqv := ⟨eq_refl hF hPA, eq_symm hF hPA, eq_trans hF hPA⟩

def Hen : Interp where
  M := Quotient (sd hF hPA)
  fn f v := Quotient.mk (sd hF hPA) (.app f fun i => (v i).out)

lemma hen_tm {X : Type} (σ : X → Tm (ℕ ⊕ Fin 0)) (t : Tm X) :
    (Hen hF hPA).tm (fun x => Quotient.mk (sd hF hPA) (σ x)) t = Quotient.mk (sd hF hPA) (t.bind σ) := by
  induction t with
  | var x => rfl
  | app f a ih =>
    simp only [Interp.tm, ih, Tm.bind]
    exact Quotient.sound (s := sd hF hPA)
      (eq_app hF hPA f fun i => Quotient.mk_out (s := sd hF hPA) _)

lemma hen_sat {n : ℕ} (A : Fm ℕ n) : ∀ σ : ℕ ⊕ Fin n → Tm (ℕ ⊕ Fin 0),
    (Hen hF hPA).Sat (fun x => Quotient.mk (sd hF hPA) (σ x)) A ↔ A.sub σ ∈ Δ := by
  have E : ∀ s t : Tm (ℕ ⊕ Fin 0),
      Quotient.mk (sd hF hPA) s = Quotient.mk (sd hF hPA) t ↔ .eq s t ∈ Δ :=
    fun s t => Quotient.eq (r := sd hF hPA)
  have S : ∀ {n} (σ : ℕ ⊕ Fin n → Tm (ℕ ⊕ Fin 0)) t,
      snoc (α := (Hen hF hPA).M) (fun x => Quotient.mk (sd hF hPA) (σ x)) (Quotient.mk (sd hF hPA) t) =
        fun x => Quotient.mk (sd hF hPA) (snoc σ t x) := fun σ t =>
    (comp_snoc (fun x => Quotient.mk (sd hF hPA) x) σ t).symm
  induction A with
  | eq s t => intro σ; simp only [Interp.Sat, hen_tm, Fm.sub]; exact E _ _
  | ne s t =>
    intro σ; simp only [Interp.Sat, hen_tm, Fm.sub]
    exact (not_congr (E _ _)).trans (hF.neg (.eq _ _)).symm
  | and A B ia ib => intro σ; simp only [Interp.Sat, Fm.sub, hF.and, ia, ib]
  | or A B ia ib => intro σ; simp only [Interp.Sat, Fm.sub, hF.or, ia, ib]
  | all A ih =>
    intro σ; simp only [Interp.Sat, Fm.sub, hF.all, Fm.lift_at, ← ih]
    refine ⟨fun h t => by rw [← S]; exact h _, fun h a => ?_⟩
    obtain ⟨t, rfl⟩ := Quotient.exists_rep a
    have := h t; rwa [← S] at this
  | ex A ih =>
    intro σ; simp only [Interp.Sat, Fm.sub, hF.ex, Fm.lift_at, ← ih]
    refine ⟨fun ⟨a, h⟩ => ?_, fun ⟨t, h⟩ =>
      ⟨Quotient.mk (sd hF hPA) t, by rw [S]; exact h⟩⟩
    obtain ⟨t, rfl⟩ := Quotient.exists_rep a
    exact ⟨t, by rw [← S]; exact h⟩

lemma hen_holds (A : Fm Empty 0) : (Hen hF hPA).Holds A ↔ emb A ∈ Δ := by
  have := hen_sat hF hPA (emb A) .var
  rw [Fm.sub_var] at this
  rw [← this]; exact (Interp.holds_emb _ _ _).symm
end model

/-- Gödel's completeness theorem for theories that contain `PA`. -/
theorem complete {T : Fm Empty 0 → Prop} (hT : ∀ E, IsAxiom E → T E) {A : Fm Empty 0}
    (h : ∀ I : Mod, (∀ B, T B → I.Holds B) → I.Holds A) : Hil {B | T B} A := by
  by_contra hA
  have h0 : ¬ Hil (emb '' {B | T B}) (emb A) := by
    intro h'
    refine hA ?_
    -- parameters are replaced by `0`
    have b : ∀ B : Fm Empty 0, (emb B).sub (Sum.elim (fun _ => .zero) Fin.elim0) = B := by
      intro B
      rw [emb, Fm.sub_sub]
      conv_rhs => rw [← B.sub_var]
      congr 1; funext x; rcases x with x | x
      · exact x.elim
      · exact x.elim0
    have := h'.sub (Sum.elim (fun _ => .zero) Fin.elim0 : ℕ ⊕ Fin 0 → Tm (Empty ⊕ Fin 0))
    rw [b, Set.image_image] at this
    simpa [b] using this
  have np : ∀ (B : Fm Empty 0) c, ¬ (emb B).has c := by
    have Tn : ∀ {n m} (c : ℕ) (σ : Empty ⊕ Fin n → Tm (ℕ ⊕ Fin m)),
        (∀ i, ¬ (σ (.inr i)).has (.inl c)) → ∀ t : Tm (Empty ⊕ Fin n), ¬ (t.bind σ).has (.inl c) := by
      intro n m c σ h t
      induction t with
      | var x => rcases x with x | i
                 · exact x.elim
                 · exact h i
      | app f a ih => rintro ⟨i, hi⟩; exact ih i hi
    have : ∀ {n m} (c : ℕ) (B : Fm Empty n) (σ : Empty ⊕ Fin n → Tm (ℕ ⊕ Fin m)),
        (∀ i, ¬ (σ (.inr i)).has (.inl c)) → ¬ (B.sub σ).has c := by
      have W : ∀ {m} (c : ℕ) (t : Tm (ℕ ⊕ Fin m)), (t.bind wk).has (.inl c) → t.has (.inl c) := by
        intro m c t
        induction t with
        | var x =>
          rcases x with x | i
          · intro h; exact congrArg _ (Sum.inl.inj h)
          · intro h; cases h
        | app f a ih => rintro ⟨i, hi⟩; exact ⟨i, ih i hi⟩
      intro n m c B
      induction B generalizing m with
      | eq s t => intro σ h; rintro (h' | h') <;> exact Tn c σ h _ h'
      | ne s t => intro σ h; rintro (h' | h') <;> exact Tn c σ h _ h'
      | and A B ia ib => intro σ h; rintro (h' | h')
                         · exact ia σ h h'
                         · exact ib σ h h'
      | or A B ia ib => intro σ h; rintro (h' | h')
                        · exact ia σ h h'
                        · exact ib σ h h'
      | all A ih | ex A ih =>
        intro σ h
        refine ih (lift σ) fun i => ?_
        refine Fin.lastCases ?_ (fun j h' => h j (W _ _ ?_)) i
        · rw [lift, snoc_last]; intro h; cases h
        · simpa [lift] using h'
    exact fun B c => this c B _ fun i => i.elim0
  obtain ⟨Δ, hF, h1, h2⟩ := exists_full _ (by rintro _ ⟨B, _, rfl⟩ c; exact np B c) _ h0
  have hPA : ∀ E, IsAxiom E → emb E ∈ Δ := fun E hE => h1 ⟨E, hT E hE, rfl⟩
  have := h ⟨Hen hF hPA, fun B hB => (hen_holds hF hPA B).2 (hPA B hB)⟩
    fun B hB => (hen_holds hF hPA B).2 (h1 ⟨B, hB, rfl⟩)
  exact h2 ((hen_holds hF hPA A).1 this)

/-- Provable in the finite calculus, provable by proofs that consist of sentences, and true in all
models are the same. -/
theorem proves_iff {T : Fm Empty 0 → Prop} (hT : ∀ E, IsAxiom E → T E) (A : Fm Empty 0) :
    (Proves T A ↔ Hil {B | T B} A) ∧
      (Proves T A ↔ ∀ I : Mod, (∀ B, T B → I.Holds B) → I.Holds A) :=
  ⟨⟨fun h => complete hT fun I hI => h.sound I.toInterp hI, Hil.proves⟩,
    ⟨fun h I hI => h.sound I.toInterp hI, fun h => (complete hT h).proves⟩⟩

lemma pa_iff (A : Fm Empty 0) : PA A ↔ ∀ I : Mod, I.Holds A :=
  (proves_iff (T := IsAxiom) (fun _ h => h) A).2.trans ⟨fun h I => h I I.pa, fun h I _ => h I⟩

end Arche.Lessons.TypesAndTruth.Completeness
