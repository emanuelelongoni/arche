import Arche.Lessons.Quivers.IntervalOrder
import Mathlib.Order.Prod.Lex.Basic

/-! Representations of a line, steps 3 and 4. The decomposition is built by induction on the number
of vertices: the vectors of the intervals that end at the last vertex are changed by elimination in
the order that is given by the homomorphisms between these intervals. -/

namespace Arche.Lessons.Quivers.Interval

open Rep Adapted IntervalOrder

universe u
variable {K : Type u} [Field K] {n : ℕ} {Q : Quiv (Fin n) (Fin (n - 1))} {V : Rep K Q}

/-- The bar from `lo x` to `hi x` lives at `k`. -/
def Live {ι : Type} (lo hi : ι → ℕ) (x : ι) (k : Fin n) : Prop := lo x ≤ k ∧ k ≤ hi x

/-- The number of the vectors is the dimension, so a new family that spans is a basis. -/
lemma indep_of_span {E : Type u} [AddCommGroup E] [Module K E] {ι : Type} [Fintype ι]
    {v u : ι → E} {P : ι → Prop} (hv0 : ∀ x, ¬ P x → v x = 0) (hu0 : ∀ x, ¬ P x → u x = 0)
    (hi : ∀ c : ι → K, ∑ x, c x • v x = 0 → ∀ x, P x → c x = 0)
    (hs : ∀ y, ∃ c : ι → K, ∑ x, c x • v x = y) (hu : ∀ y, ∃ c : ι → K, ∑ x, c x • u x = y) :
    ∀ c : ι → K, ∑ x, c x • u x = 0 → ∀ x, P x → c x = 0 := by
  classical
  have res (w : ι → E) (h0 : ∀ x, ¬ P x → w x = 0) (c : ι → K) :
      ∑ x : {x // P x}, c x • w x = ∑ x, c x • w x := by
    rw [← Fintype.sum_subtype_add_sum_subtype P, Finset.sum_eq_zero
      (s := (Finset.univ : Finset {x // ¬ P x})) (fun x _ => by rw [h0 x x.2, smul_zero]), add_zero]
  let Φ (w : ι → E) : ({x // P x} → K) →ₗ[K] E :=
    ∑ x : {x // P x}, (LinearMap.toSpanSingleton K _ (w x)) ∘ₗ LinearMap.proj x
  have hΦ w c : Φ w c = ∑ x : {x // P x}, c x • w x := by simp [Φ]
  have surj (w : ι → E) (h0 : ∀ x, ¬ P x → w x = 0) (h : ∀ y, ∃ c : ι → K, ∑ x, c x • w x = y) :
      Function.Surjective (Φ w) := by
    intro y
    obtain ⟨c, hc⟩ := h y
    exact ⟨fun x => c x, by rw [hΦ, ← hc, ← res w h0 c]⟩
  have inj : Function.Injective (Φ v) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have h1 := hi (fun x => if hx : P x then c ⟨x, hx⟩ else 0) (by
      rw [← res v hv0, ← hc, hΦ]
      exact Finset.sum_congr rfl fun x _ => by simp [x.2])
    funext x
    simpa [x.2] using h1 x x.2
  have e := LinearEquiv.ofBijective (Φ v) ⟨inj, surj v hv0 hs⟩
  have : FiniteDimensional K E := Module.Finite.equiv e
  have inj' : Function.Injective (Φ u) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e.finrank_eq).2 (surj u hu0 hu)
  intro c hc x hx
  have : Φ u (fun x => c x) = 0 := by rw [hΦ, res u hu0 c, hc]
  exact congrFun ((injective_iff_map_eq_zero _).1 inj' _ this) ⟨x, hx⟩

section Extend

variable {m : ℕ} {ι : Type} [Fintype ι] {lo hi : ι → ℕ} {v : ι → ∀ k, V.obj k}

/-- Step 2 for the vectors: if the bars `x` and `b` end at the last vertex and `x ≤ b`, then
`v x ↦ v b` commutes with the maps of the arrows. -/
lemma hom_vectors (hQ : IsLine Q) (h : Adapted V (fun k => (k : ℕ) < m) (Live lo hi) v)
    {x b : ι} (hx : hi x + 1 = m) (hb : hi b + 1 = m) (hk : key Q (lo x) ≤ key Q (lo b))
    (a : Fin (n - 1)) (hs : (Q.src a : ℕ) < m) (ht : (Q.tgt a : ℕ) < m)
    (hl : Live lo hi x (Q.src a)) :
    (Live lo hi x (Q.tgt a) → V.map a (v b _) = v b _) ∧
    (¬ Live lo hi x (Q.tgt a) → V.map a (v b _) = 0) := by
  have ha := hQ a
  have hup := up_iff hQ a
  unfold Live at hl ⊢
  have hbs : ¬ lo b ≤ Q.src a → v b (Q.src a) = 0 := fun h' => h.dead _ _ fun h2 => h' h2.1
  have hbt : ¬ lo b ≤ Q.tgt a → v b (Q.tgt a) = 0 := fun h' => h.dead _ _ fun h2 => h' h2.1
  have hbm : lo b ≤ Q.src a → V.map a (v b _) = v b _ :=
    fun h' => h.map a hs ht b ⟨h', by omega⟩
  constructor
  · intro hl'
    by_cases h1 : lo b ≤ Q.src a
    · exact hbm h1
    · rw [hbs h1, map_zero, hbt]
      intro h2
      have e1 : lo b = a + 1 := by omega
      have := key_up (Q := Q) (i := lo x) (j := lo b) (by omega) (by rw [e1, hup]; omega)
      omega
  · intro hl'
    by_cases h1 : lo b ≤ Q.src a
    · rw [hbm h1, hbt]
      intro h2
      have e1 : lo x = a + 1 := by omega
      have := key_down (Q := Q) (i := lo b) (j := lo x) (by omega) (by rw [e1, hup]; omega)
      omega
    · rw [hbs h1, map_zero]

/-- Step 3: one more vertex, joined by an arrow that goes to it. -/
theorem extend (hQ : IsLine Q) (a : Fin (n - 1)) (hs : (Q.src a : ℕ) + 1 = m)
    (ht : (Q.tgt a : ℕ) = m) (hlo : ∀ x, lo x ≤ hi x ∧ hi x < m)
    (h : Adapted V (fun k => (k : ℕ) < m) (Live lo hi) v) :
    ∃ (κ : Type) (_ : Fintype κ) (lo' hi' : κ → ℕ) (v' : κ → ∀ k, V.obj k),
      (∀ x, lo' x ≤ hi' x ∧ hi' x < m + 1) ∧
        Adapted V (fun k => (k : ℕ) < m + 1) (Live lo' hi') v' := by
  classical
  -- a linear order of the bars that refines the order of the second step
  let ρ : ι → ℤ ×ₗ Fin (Fintype.card ι) := fun x => toLex (key Q (lo x), Fintype.equivFin ι x)
  have hρ : Function.Injective ρ := fun x y hxy =>
    (Fintype.equivFin ι).injective (congrArg Prod.snd (toLex.injective hxy))
  let _ : LinearOrder ι := LinearOrder.lift' ρ hρ
  have hord {x y : ι} (hxy : x < y) : key Q (lo x) ≤ key Q (lo y) := by
    have : ρ x ≤ ρ y := hxy.le
    rcases Prod.Lex.toLex_le_toLex.1 this with h | h
    exacts [h.le, h.1.le]
  -- `x` is redundant if `f (e x)` is a combination of the later values
  let Red (x : ι) (c : ι → K) : Prop := (∀ b, c b ≠ 0 → x < b ∧ hi b + 1 = m) ∧
    V.map a (v x _) = ∑ b, c b • V.map a (v b _)
  let Piv (x : ι) : Prop := hi x + 1 = m ∧ ¬ ∃ c, Red x c
  have hC : ∀ x, ∃ c : ι → K, (hi x + 1 = m → ¬ Piv x → Red x c) ∧
      (¬ (hi x + 1 = m ∧ ¬ Piv x) → c = 0) := by
    intro x
    by_cases hx : hi x + 1 = m ∧ ¬ Piv x
    · have : ∃ c, Red x c := by
        by_contra h'; exact hx.2 ⟨hx.1, h'⟩
      obtain ⟨c, hc⟩ := this
      exact ⟨c, fun _ _ => hc, fun h' => absurd hx h'⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hx, fun _ => rfl⟩
  choose C hC1 hC2 using hC
  have hCb {x b : ι} (hb : C x b ≠ 0) : (hi x + 1 = m ∧ ¬ Piv x) ∧ x < b ∧ hi b + 1 = m := by
    have h1 : hi x + 1 = m ∧ ¬ Piv x := by
      by_contra h1; exact hb (by rw [hC2 x h1]; rfl)
    exact ⟨h1, (hC1 x h1.1 h1.2).1 b hb⟩
  -- the new vectors at the old vertices
  let u (x : ι) (k : Fin n) : V.obj k :=
    if Live lo hi x k then v x k - ∑ b, C x b • v b k else 0
  have hu0 x k (hx : ¬ Live lo hi x k) : u x k = 0 := ite_eq_right hx
  have hu1 x k (hx : Live lo hi x k) : u x k = v x k - ∑ b, C x b • v b k := ite_eq_left hx
  have hu_map (a' : Fin (n - 1)) (h1 : (Q.src a' : ℕ) < m) (h2 : (Q.tgt a' : ℕ) < m) (x : ι)
      (hx : Live lo hi x (Q.src a')) : V.map a' (u x _) = u x _ := by
    rw [hu1 _ _ hx, map_sub, map_sum, h.map a' h1 h2 x hx]
    by_cases hx' : Live lo hi x (Q.tgt a')
    · rw [hu1 _ _ hx']
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : C x b = 0
      · rw [hb, zero_smul, zero_smul, map_zero]
      · obtain ⟨hx1, hxb, hb1⟩ := hCb hb
        rw [map_smul, (hom_vectors hQ h hx1.1 hb1 (hord hxb) a' h1 h2 hx).1 hx']
    · rw [hu0 _ _ hx', h.dead _ _ hx', zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : C x b = 0
      · rw [hb, zero_smul, map_zero]
      · obtain ⟨hx1, hxb, hb1⟩ := hCb hb
        rw [map_smul, (hom_vectors hQ h hx1.1 hb1 (hord hxb) a' h1 h2 hx).2 hx', smul_zero]
  -- the sum remains direct
  have hu_span (k : Fin n) (hk : (k : ℕ) < m) : ∀ y, ∃ c : ι → K, ∑ x, c x • u x k = y := by
    have hv : ∀ x, v x k ∈ Submodule.span K (Set.range fun x => u x k) := by
      intro x
      induction x using WellFoundedGT.induction with
      | ind x ih =>
        by_cases hx : Live lo hi x k
        · have : v x k = u x k + ∑ b, C x b • v b k := by rw [hu1 _ _ hx, sub_add_cancel]
          rw [this]
          refine Submodule.add_mem _ (Submodule.subset_span ⟨x, rfl⟩)
            (Submodule.sum_mem _ fun b _ => ?_)
          by_cases hb : C x b = 0
          · rw [hb, zero_smul]; exact Submodule.zero_mem _
          · exact Submodule.smul_mem _ _ (ih b (hCb hb).2.1)
        · rw [h.dead _ _ hx]; exact Submodule.zero_mem _
    intro y
    refine (Submodule.mem_span_range_iff_exists_fun K).1 ?_
    obtain ⟨c, rfl⟩ := h.span k hk y
    exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (hv x)
  have hu_indep (k : Fin n) (hk : (k : ℕ) < m) : ∀ c : ι → K, ∑ x, c x • u x k = 0 →
      ∀ x, Live lo hi x k → c x = 0 :=
    indep_of_span (fun x => h.dead x k) (fun x => hu0 x k) (h.indep k hk) (h.span k hk)
      (hu_span k hk)
  -- the values of the last map
  let w (x : ι) : V.obj (Q.tgt a) := if Piv x then V.map a (v x _) else 0
  have hw (x : ι) : V.map a (u x _) = w x := by
    by_cases hx : hi x + 1 = m
    · have hl : Live lo hi x (Q.src a) := ⟨by have := (hlo x).1; omega, by omega⟩
      rw [hu1 _ _ hl]
      by_cases hp : Piv x
      · have : C x = 0 := hC2 x fun h => h.2 hp
        simp [w, hp, this]
      · rw [map_sub, (hC1 x hx hp).2, map_sum]
        simp [w, hp]
    · have hl : ¬ Live lo hi x (Q.src a) := fun h' => hx (by have := h'.2; have := (hlo x).2; omega)
      have hp : ¬ Piv x := fun h => hx h.1
      rw [hu0 _ _ hl, map_zero]
      simp [w, hp]
  have hw_indep (c : ι → K) (hc : ∑ x, c x • w x = 0) : ∀ x, Piv x → c x = 0 := by
    intro x
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      intro hp
      by_contra h0
      refine hp.2 ⟨fun b => if x < b ∧ Piv b then -(c x)⁻¹ * c b else 0, fun b hb => ?_, ?_⟩
      · have : x < b ∧ Piv b := by by_contra h'; exact hb (ite_eq_right h')
        exact ⟨this.1, this.2.1⟩
      · have h1 : c x • V.map a (v x _) +
            ∑ b, (if x < b ∧ Piv b then c b else 0) • V.map a (v b _) = 0 := by
          rw [← hc, ← Finset.add_sum_erase _ _ (Finset.mem_univ x),
            ← Finset.add_sum_erase _ (fun x => c x • w x) (Finset.mem_univ x)]
          simp only [lt_irrefl, false_and, ite_false, zero_smul, zero_add]
          congr 1
          · simp [w, hp]
          · refine Finset.sum_congr rfl fun b hb => ?_
            by_cases hpb : Piv b
            · rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hb) with hlt | hgt
              · simp [ih b hlt hpb, not_lt_of_gt hlt]
              · simp [hgt, hpb, w]
            · simp [hpb, w]
        have h2 : V.map a (v x _) = (c x)⁻¹ • (c x • V.map a (v x _)) := by
          rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
        rw [h2, eq_neg_of_add_eq_zero_left h1, smul_neg, ← neg_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : x < b ∧ Piv b <;>
          simp only [hb, and_self, ite_true, ite_false, smul_smul, zero_smul, smul_zero]
  -- a complement of the image at the new vertex
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl (LinearMap.range (V.map a))
  let β := Module.finBasis K D
  have hwr (c : ι → K) : ∑ x, c x • w x ∈ LinearMap.range (V.map a) :=
    Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (hw x ▸ ⟨_, rfl⟩)
  have hne {k : Fin n} (hk : (k : ℕ) < m) : k ≠ Q.tgt a := by rintro rfl; omega
  refine ⟨ι ⊕ Fin (Module.finrank K D), inferInstance, Sum.elim lo fun _ => m,
    Sum.elim (fun x => if Piv x then m else hi x) fun _ => m,
    Sum.elim (fun x => Function.update (u x) (Q.tgt a) (w x)) fun t => Pi.single (Q.tgt a) (β t : V.obj _),
    ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro (x | t)
    · have := hlo x
      simp only [Sum.elim_inl]
      split_ifs <;> omega
    · simp
  · rintro (x | t) k hk
    · simp only [Live, Sum.elim_inl] at hk ⊢
      by_cases e : k = Q.tgt a
      · subst e
        rw [Function.update_self]
        by_cases hp : Piv x
        · refine absurd ⟨?_, ?_⟩ hk
          · have := hlo x; omega
          · rw [ite_eq_left hp]; omega
        · exact ite_eq_right hp
      · rw [Function.update_of_ne e]
        refine hu0 _ _ fun hl => hk ⟨hl.1, ?_⟩
        have := hl.2
        have := hlo x
        split_ifs <;> omega
    · simp only [Live, Sum.elim_inr] at hk ⊢
      refine Pi.single_eq_of_ne ?_ _
      rintro rfl
      exact hk ⟨ht.ge, ht.le⟩
  · intro k hk c hc
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hc
    by_cases e : k = Q.tgt a
    · subst e
      simp only [Function.update_self, Pi.single_eq_same] at hc
      have h1 : ∑ t, c (.inr t) • (β t : V.obj (Q.tgt a)) ∈ D :=
        Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (β t).2
      have h2 : ∑ x, c (.inl x) • w x = 0 := by
        refine Submodule.disjoint_def.1 hD.1 _ (hwr _) ?_
        rw [eq_neg_of_add_eq_zero_left hc]
        exact Submodule.neg_mem _ h1
      have h3 : ∑ t, c (.inr t) • β t = 0 := by
        apply Subtype.ext
        rw [h2, zero_add] at hc
        simpa using hc
      rintro (x | t) hl
      · refine hw_indep _ h2 x ?_
        by_contra hp
        have h4 : (Q.tgt a : ℕ) ≤ if Piv x then m else hi x := hl.2
        rw [ite_eq_right hp] at h4
        have := hlo x
        omega
      · exact Fintype.linearIndependent_iff.1 β.linearIndependent _ h3 t
    · have hk' : (k : ℕ) < m := by
        have : (k : ℕ) ≠ m := fun h' => e (Fin.ext (by omega))
        omega
      simp only [Function.update_of_ne e, Pi.single_eq_of_ne e, smul_zero, Finset.sum_const_zero,
        add_zero] at hc
      rintro (x | t) hl
      · refine hu_indep k hk' _ hc x ⟨hl.1, ?_⟩
        have h4 : (k : ℕ) ≤ if Piv x then m else hi x := hl.2
        by_cases hp : Piv x
        · have := hp.1; omega
        · rwa [ite_eq_right hp] at h4
      · have : m ≤ (k : ℕ) := hl.1
        omega
  · intro k hk y
    by_cases e : k = Q.tgt a
    · subst e
      have hy : y ∈ LinearMap.range (V.map a) ⊔ D := by rw [hD.sup_eq_top]; trivial
      obtain ⟨_, ⟨z, rfl⟩, d, hd, rfl⟩ := Submodule.mem_sup.1 hy
      obtain ⟨c, hc⟩ := hu_span (Q.src a) (by omega) z
      refine ⟨Sum.elim c (β.repr ⟨d, hd⟩), ?_⟩
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Function.update_self,
        Pi.single_eq_same]
      congr 1
      · rw [← hc, map_sum]
        exact Finset.sum_congr rfl fun x _ => by rw [map_smul, hw]
      · have := congrArg D.subtype (β.sum_repr ⟨d, hd⟩)
        rw [map_sum] at this
        exact this
    · have hk' : (k : ℕ) < m := by
        have : (k : ℕ) ≠ m := fun h' => e (Fin.ext (by omega))
        omega
      obtain ⟨c, hc⟩ := hu_span k hk' y
      refine ⟨Sum.elim c 0, ?_⟩
      simp [Fintype.sum_sum_type, Function.update_of_ne e, hc]
  · intro a' h1 h2 x hl
    have ha := hQ a
    have ha' := hQ a'
    by_cases e : a' = a
    · subst e
      rcases x with x | t
      · simp only [Sum.elim_inl, Function.update_self]
        rw [Function.update_of_ne (hne (by omega)), hw]
      · have : m ≤ (Q.src a' : ℕ) := hl.1
        omega
    · have hav : (a' : ℕ) ≠ a := fun h' => e (Fin.ext h')
      have h1' : (Q.src a' : ℕ) < m := by omega
      have h2' : (Q.tgt a' : ℕ) < m := by omega
      rcases x with x | t
      · simp only [Sum.elim_inl]
        rw [Function.update_of_ne (hne h1'), Function.update_of_ne (hne h2')]
        refine hu_map a' h1' h2' x ⟨hl.1, ?_⟩
        have h4 : (Q.src a' : ℕ) ≤ if Piv x then m else hi x := hl.2
        by_cases hp : Piv x
        · have := hp.1; omega
        · rwa [ite_eq_right hp] at h4
      · have : m ≤ (Q.src a' : ℕ) := hl.1
        omega

end Extend

/-- The induction on the number `m` of the vertices, for all directions of the arrows. -/
theorem exists_adapted (m : ℕ) (hm : m ≤ n) : ∀ (Q : Quiv (Fin n) (Fin (n - 1))) (_ : IsLine Q)
    (V : Rep K Q), ∃ (ι : Type) (_ : Fintype ι) (lo hi : ι → ℕ) (v : ι → ∀ k, V.obj k),
      (∀ x, lo x ≤ hi x ∧ hi x < m) ∧ Adapted V (fun k => (k : ℕ) < m) (Live lo hi) v := by
  classical
  induction m with
  | zero =>
    intro Q _ V
    exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun x => x.elim, fun x => x.elim,
      ⟨fun x => x.elim, fun _ h => absurd h (by omega), fun _ h => absurd h (by omega),
        fun _ h => absurd h (by omega)⟩⟩
  | succ m ih =>
    intro Q hQ V
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · -- one vertex: a basis of its space
      let o : Fin n := ⟨0, by omega⟩
      let β := Module.finBasis K (V.obj o)
      have ho (k : Fin n) (hk : (k : ℕ) < 0 + 1) : k = o := Fin.ext (by change (k : ℕ) = 0; omega)
      refine ⟨Fin (Module.finrank K (V.obj o)), inferInstance, fun _ => 0, fun _ => 0,
        fun x => Pi.single o (β x), fun _ => ⟨le_rfl, Nat.zero_lt_one⟩, ⟨?_, ?_, ?_, ?_⟩⟩
      · intro x k hk
        refine Pi.single_eq_of_ne ?_ _
        rintro rfl
        exact hk ⟨le_rfl, le_rfl⟩
      · intro k hk c hc x _
        obtain rfl := ho k hk
        simp only [Pi.single_eq_same] at hc
        exact Fintype.linearIndependent_iff.1 β.linearIndependent _ hc x
      · intro k hk y
        obtain rfl := ho k hk
        refine ⟨β.repr y, ?_⟩
        simp only [Pi.single_eq_same]
        exact β.sum_repr y
      · intro a h1 h2
        have := hQ a
        omega
    · let a : Fin (n - 1) := ⟨m - 1, by omega⟩
      have ha : (a : ℕ) + 1 = m := by change m - 1 + 1 = m; omega
      rcases hQ a with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨ι, _, lo, hi, v, hlo, h⟩ := ih (by omega) Q hQ V
        exact extend hQ a (by omega) (by omega) hlo h
      · -- Step 4: the last arrow goes back; use the dual spaces
        obtain ⟨ι, _, lo, hi, v, hlo, h⟩ := ih (by omega) Q.op hQ.op V.dual
        obtain ⟨κ, _, lo', hi', v', hlo', h'⟩ := extend hQ.op a (m := m)
          (by change (Q.tgt a : ℕ) + 1 = m; omega) (by change (Q.src a : ℕ) = m; omega) hlo h
        obtain ⟨w, hw⟩ := of_dual h'
        exact ⟨κ, _, lo', hi', w, hlo', hw⟩

/-- Certifies `ring.quivers.interval.proof`. For a line with `n` vertices and arrows in any
directions the representations `[i, j]` are indecomposable, no two of them are isomorphic, and
every representation is a direct sum of representations of this form. -/
theorem interval_decomposition (hQ : IsLine Q) :
    (∀ i j : Fin n, i ≤ j → (interval Q i j : Rep K Q).Indec) ∧
    (∀ i j i' j' : Fin n, i ≤ j → i' ≤ j' →
      (interval Q i j : Rep K Q).Iso (interval Q i' j') → i = i' ∧ j = j') ∧
    ∀ V : Rep K Q, ∃ (r : ℕ) (lo hi : Fin r → Fin n), (∀ x, lo x ≤ hi x) ∧
      V.Iso (dsum fun x => interval Q (lo x) (hi x)) := by
  refine ⟨fun i j => interval_indec hQ, fun i j i' j' h h' => interval_inj h h', fun V => ?_⟩
  obtain ⟨ι, _, lo, hi, v, hlo, h⟩ := exists_adapted n le_rfl Q hQ V
  let e := (Fintype.equivFin ι).symm
  refine ⟨_, fun x => ⟨lo (e x), by have := hlo (e x); omega⟩, fun x => ⟨hi (e x), (hlo _).2⟩,
    fun x => (hlo _).1, ?_⟩
  have h' : Adapted V (fun _ => True) (Live lo hi) v :=
    ⟨h.dead, fun k _ => h.indep k k.2, fun k _ => h.span k k.2, fun a _ _ => h.map a
      (Q.src a).2 (Q.tgt a).2⟩
  exact h'.iso_dsum.trans (dsum_reindex e _)

end Arche.Lessons.Quivers.Interval
