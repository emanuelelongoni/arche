import Arche.Lessons.SimplicialSets.Simplices
import Arche.Lessons.SimplicialSets.Horns

/-!
Categories as simplicial sets: horns in a nerve, the category of a simplicial set with unique inner
fillers, and groupoids. Mathlib's strict Segal condition, its homotopy category and its theorems on
the nerve functor are not used. Step 1 of the proof is in `Simplices`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

open CategoryTheory Opposite
open scoped Simplicial

namespace Arche.Lessons.SimplicialSets.Nerve

open Simplices Horns

section Values

variable {X : SSet.{u}} {l m n : ℕ}

/-- Two faces of a horn have the same value on every common simplex. -/
theorem common_lt {k : Fin (n + 2)} {y : Faces X n k} (hy : IsHorn y) {i j : Fin (n + 2)}
    (hij : i < j) (hi : i ≠ k) (hj : j ≠ k) (α β : ⦋l⦌ ⟶ ⦋n⦌)
    (h : α ≫ SimplexCategory.δ i = β ≫ SimplexCategory.δ j) :
    pull α (y i hi) = pull β (y j hj) := by
  cases n with
  | zero =>
    exact absurd (show i = j by omega) hij.ne
  | succ n =>
    obtain ⟨i, rfl⟩ : ∃ i' : Fin (n + 2), i = i'.castSucc :=
      ⟨i.castPred (Fin.ne_last_of_lt hij), (Fin.castSucc_castPred _ _).symm⟩
    obtain ⟨j, rfl⟩ : ∃ j' : Fin (n + 2), j = j'.succ :=
      ⟨j.pred (Fin.ne_zero_of_lt hij), (Fin.succ_pred _ _).symm⟩
    have hle : i ≤ j := Fin.castSucc_lt_succ_iff.1 hij
    have miss (a : Fin (l + 1)) : α.toOrderHom a ≠ j := fun e => by
      have := SimplexCategory.congr_toOrderHom_apply h a
      change i.castSucc.succAbove (α.toOrderHom a) = j.succ.succAbove (β.toOrderHom a) at this
      rw [e, Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 hle)] at this
      exact Fin.succAbove_ne _ _ this.symm
    obtain ⟨γ, rfl⟩ : ∃ γ : ⦋l⦌ ⟶ ⦋n⦌, α = γ ≫ SimplexCategory.δ j :=
      ⟨_, (SimplexCategory.factor_δ_spec α j miss).symm⟩
    obtain rfl : β = γ ≫ SimplexCategory.δ i := by
      rw [← cancel_mono (SimplexCategory.δ j.succ), ← h, Category.assoc, Category.assoc,
        SimplexCategory.δ_comp_δ hle]
    rw [← pull_pull, ← pull_pull]
    exact congrArg (pull γ) (hy i j hi hj hle).symm

theorem common {k : Fin (n + 2)} {y : Faces X n k} (hy : IsHorn y) {i j : Fin (n + 2)}
    (hi : i ≠ k) (hj : j ≠ k) (α β : ⦋l⦌ ⟶ ⦋n⦌)
    (h : α ≫ SimplexCategory.δ i = β ≫ SimplexCategory.δ j) :
    pull α (y i hi) = pull β (y j hj) := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact common_lt hy hij hi hj α β h
  · rw [(cancel_mono _).1 h]
  · exact (common_lt hy hij hj hi β α h.symm).symm

/-- `v` is the value of the horn on the simplex `θ`, which lies in a face `i ≠ k`. -/
def IsVal {k : Fin (n + 2)} (y : Faces X n k) (θ : ⦋l⦌ ⟶ ⦋n + 1⦌) (v : X _⦋l⦌) : Prop :=
  ∃ (i : Fin (n + 2)) (hi : i ≠ k) (α : ⦋l⦌ ⟶ ⦋n⦌), α ≫ SimplexCategory.δ i = θ ∧
    v = pull α (y i hi)

variable {k : Fin (n + 2)} {y : Faces X n k}

theorem IsVal.unique (hy : IsHorn y) {θ : ⦋l⦌ ⟶ ⦋n + 1⦌} {v w : X _⦋l⦌} (hv : IsVal y θ v)
    (hw : IsVal y θ w) : v = w := by
  obtain ⟨i, hi, α, hα, rfl⟩ := hv
  obtain ⟨j, hj, β, hβ, rfl⟩ := hw
  exact common hy hi hj α β (hα.trans hβ.symm)

theorem IsVal.pull {θ : ⦋l⦌ ⟶ ⦋n + 1⦌} {v : X _⦋l⦌} (hv : IsVal y θ v) (γ : ⦋m⦌ ⟶ ⦋l⦌) :
    IsVal y (γ ≫ θ) (Simplices.pull γ v) := by
  obtain ⟨i, hi, α, rfl, rfl⟩ := hv
  exact ⟨i, hi, γ ≫ α, Category.assoc _ _ _, pull_pull _ _ _⟩

theorem exists_isVal (y : Faces X n k) (θ : ⦋l⦌ ⟶ ⦋n + 1⦌) (i : Fin (n + 2)) (hi : i ≠ k)
    (h : ∀ a, θ.toOrderHom a ≠ i) : ∃ v, IsVal y θ v :=
  ⟨_, i, hi, SimplexCategory.factor_δ θ i, SimplexCategory.factor_δ_spec θ i h, rfl⟩

theorem isVal_face (i : Fin (n + 2)) (hi : i ≠ k) (a b : Fin (n + 1)) (h : a ≤ b) :
    IsVal y (SimplexCategory.mkOfLe _ _ ((SimplexCategory.δ i).toOrderHom.monotone h))
      (edge (y i hi) a b h) :=
  ⟨i, hi, SimplexCategory.mkOfLe a b h, SimplexCategory.Hom.ext_one_left _ _, rfl⟩

/-- The edges of a filler are the values of the horn. -/
theorem isVal_filler {x : X _⦋n + 1⦌} (hx : IsFiller y x) (a b i : Fin (n + 2)) (h : a ≤ b)
    (hi : i ≠ k) (ha : a ≠ i) (hb : b ≠ i) :
    IsVal y (SimplexCategory.mkOfLe a b h) (edge x a b h) := by
  have miss : ∀ c, (SimplexCategory.mkOfLe a b h).toOrderHom c ≠ i := by
    intro c
    change Fin 2 at c
    fin_cases c
    · exact ha
    · exact hb
  refine ⟨i, hi, SimplexCategory.factor_δ _ i, SimplexCategory.factor_δ_spec _ i miss, ?_⟩
  rw [← hx i hi, δ_eq, pull_pull, SimplexCategory.factor_δ_spec _ i miss]
  rfl

/-- In dimension at least `3` there is a face `i ≠ k` that contains two given corners. -/
theorem exists_face (hn : 2 ≤ n) (k a b : Fin (n + 2)) : ∃ i, i ≠ k ∧ a ≠ i ∧ b ≠ i := by
  have : ({k, a, b} : Finset (Fin (n + 2))) ≠ Finset.univ := fun h => by
    have h1 := congrArg Finset.card h
    have h2 := Finset.card_le_three (a := k) (b := a) (c := b)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  obtain ⟨i, hi⟩ : ∃ i, i ∉ ({k, a, b} : Finset (Fin (n + 2))) := by
    by_contra! h
    exact this (Finset.eq_univ_of_forall h)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
  exact ⟨i, hi.1, Ne.symm hi.2.1, Ne.symm hi.2.2⟩

end Values

section HornsInNerves

open ComposableArrows

variable {C : Type u} [Category.{v} C]

theorem eq_id {a c : C} (g : a ⟶ a) (h : mk₁ g = mk₁ (𝟙 c)) : g = 𝟙 a := by
  obtain rfl : a = c := Functor.congr_obj h 0
  exact mk₁_inj h

/-- Step 2 for dimension at least `3`. The horn contains all edges, and so a string of arrows, the
only possible filler. It is one if all triangles of the edges commute, and at most one triangle is
missing. The same computation serves step 6: if the missing triangle is the one of an outer horn, the
arrow at the corner `k` is cancelled. -/
theorem filler_ge_three {n : ℕ} (hn : 2 ≤ n) {k : Fin (n + 2)} (y : Faces (nerve C) n k)
    (hy : IsHorn y) (hk : IsInner k ∨ ∀ (a b : C) (f : a ⟶ b), IsIso f) :
    ∃! x, IsFiller y x := by
  -- the edges
  have hV : ∀ (a b : Fin (n + 2)) (h : a ≤ b), ∃ v, IsVal y (SimplexCategory.mkOfLe a b h) v :=
    fun a b h => by
      obtain ⟨i, hi, ha, hb⟩ := exists_face hn k a b
      refine exists_isVal y _ i hi fun c => ?_
      change Fin 2 at c
      fin_cases c
      · exact ha
      · exact hb
  have hO : ∀ a : Fin (n + 2), ∃ v, IsVal y (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ a) v := fun a => by
    obtain ⟨i, hi, ha, -⟩ := exists_face hn k a a
    exact exists_isVal y _ i hi fun _ => ha
  choose V hV using hV
  choose O hO using hO
  let ob (a : Fin (n + 2)) : C := ComposableArrows.obj' (O a) 0
  have hf : ∀ (a b : Fin (n + 2)) (h : a ≤ b), ∃ f : ob a ⟶ ob b, V a b h = mk₁ f := by
    intro a b h
    have c0 : corner (V a b h) 0 = O a := by
      refine IsVal.unique hy ?_ (hO a)
      have := (hV a b h).pull (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
      exact this
    have c1 : corner (V a b h) 1 = O b := by
      refine IsVal.unique hy ?_ (hO b)
      have := (hV a b h).pull (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
      exact this
    refine exists_arrow (V a b h) ?_ ?_
    · change _ = ComposableArrows.obj' (O a) 0
      rw [← c0]; rfl
    · change _ = ComposableArrows.obj' (O b) 0
      rw [← c1]; rfl
  choose f hf using hf
  have hid : ∀ a, f a a le_rfl = 𝟙 _ := fun a => by
    refine eq_id (c := ob a) _ ?_
    rw [← hf]
    refine Eq.trans (IsVal.unique hy (hV a a le_rfl) ?_) (degenerate_nerve (O a))
    have := (hO a).pull (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
    rwa [SimplexCategory.mkOfLe_refl]
  -- a triangle in the horn commutes
  have tri : ∀ (a b c i : Fin (n + 2)) (hab : a ≤ b) (hbc : b ≤ c), i ≠ k → a ≠ i → b ≠ i → c ≠ i →
      f a c (hab.trans hbc) = f a b hab ≫ f b c hbc := by
    intro a b c i hab hbc hi ha hb hc
    obtain ⟨t, ht⟩ := exists_isVal y (SimplexCategory.mkOfLeComp a b c hab hbc) i hi (by
      intro d
      change Fin 3 at d
      fin_cases d
      · exact ha
      · exact hb
      · exact hc)
    refine triangle t ?_ ?_ ?_
    · rw [← hf]
      refine IsVal.unique hy (ht.pull _) ?_
      convert hV a b hab using 1
      exact SimplexCategory.Hom.ext_one_left _ _
    · rw [← hf]
      refine IsVal.unique hy (ht.pull _) ?_
      convert hV b c hbc using 1
      exact SimplexCategory.Hom.ext_one_left _ _
    · rw [← hf]
      refine IsVal.unique hy (ht.pull _) ?_
      convert hV a c (hab.trans hbc) using 1
      exact SimplexCategory.Hom.ext_one_left _ _
  -- all triangles commute
  have all : ∀ (a b c : Fin (n + 2)) (hab : a ≤ b) (hbc : b ≤ c),
      f a c (hab.trans hbc) = f a b hab ≫ f b c hbc := by
    intro a b c hab hbc
    by_cases hi : ∃ i, i ≠ k ∧ a ≠ i ∧ b ≠ i ∧ c ≠ i
    · obtain ⟨i, hi, ha, hb, hc⟩ := hi
      exact tri a b c i hab hbc hi ha hb hc
    push Not at hi
    -- the triangle is the missing one: the corners are `a, b, c, k`
    have hcard : (Finset.univ : Finset (Fin (n + 2))) ⊆ {k, a, b, c} := by
      intro i _
      by_contra h
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      exact h.2.2.2 (hi i h.1 (Ne.symm h.2.1) (Ne.symm h.2.2.1)).symm
    have h4 := Finset.card_le_card hcard
    rw [Finset.card_univ, Fintype.card_fin] at h4
    have distinct : a ≠ k ∧ b ≠ k ∧ c ≠ k ∧ a ≠ b ∧ b ≠ c := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      · rintro rfl
        have : ∀ p q r : Fin (n + 2), ({p, q, r} : Finset (Fin (n + 2))).card ≤ 3 :=
          fun p q r => Finset.card_le_three
        simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true,
          Finset.insert_eq_of_mem] at h4
        have := h4.trans (this _ _ _)
        omega
    obtain ⟨hak, hbk, hck, hab', hbc'⟩ := distinct
    have hac' : a ≠ c := (lt_of_lt_of_le (lt_of_le_of_ne hab hab') hbc).ne
    rcases lt_or_gt_of_ne hak with ak | ka
    · rcases lt_or_gt_of_ne hck with ck | kc
      · -- `a < b < c < k`: cancel the last arrow
        have iso : IsIso (f c k ck.le) := by
          rcases hk with hk | hk
          · exfalso
            have : k.1 < n + 1 := hk.2
            have hlast := hcard (Finset.mem_univ (Fin.last (n + 1)))
            simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_last] at hlast
            simp only [Fin.lt_def, Fin.le_def] at *
            omega
          · exact hk _ _ _
        rw [← cancel_mono (f c k ck.le), Category.assoc,
          ← tri a c k b (hab.trans hbc) ck.le hbk hab' hbc'.symm hbk.symm,
          ← tri b c k a hbc ck.le hak hab'.symm hac'.symm hak.symm,
          ← tri a b k c hab (hbc.trans ck.le) hck hac' hbc' hck.symm]
      · -- `a < k < c`
        rcases lt_or_gt_of_ne hbk with bk | kb
        · rw [tri a k c b ak.le kc.le hbk hab' hbk.symm hbc'.symm,
            tri a b k c hab bk.le hck hac' hbc' hck.symm,
            tri b k c a bk.le kc.le hak hab'.symm hak.symm hac'.symm, Category.assoc]
        · rw [tri a k c b ak.le kc.le hbk hab' hbk.symm hbc'.symm,
            tri k b c a kb.le hbc hak hak.symm hab'.symm hac'.symm,
            tri a k b c ak.le kb.le hck hac' hck.symm hbc', Category.assoc]
    · -- `k < a < b < c`: cancel the first arrow
      have iso : IsIso (f k a ka.le) := by
        rcases hk with hk | hk
        · exfalso
          have : 0 < k.1 := hk.1
          have hz := hcard (Finset.mem_univ (0 : Fin (n + 2)))
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero] at hz
          simp only [Fin.lt_def, Fin.le_def] at *
          omega
        · exact hk _ _ _
      rw [← cancel_epi (f k a ka.le), ← Category.assoc,
        ← tri k a c b ka.le (hab.trans hbc) hbk hbk.symm hab' hbc'.symm,
        ← tri k a b c ka.le hab hck hck.symm hac' hbc',
        ← tri k b c a (ka.le.trans hab) hbc hak hak.symm hab'.symm hac'.symm]
  -- the string of arrows is a filler
  let x : ComposableArrows C (n + 1) :=
    { obj := ob
      map := fun {a b} h => f a b (leOfHom h)
      map_id := hid
      map_comp := fun g h => all _ _ _ (leOfHom g) (leOfHom h) }
  have hx : ∀ (a b : Fin (n + 2)) (h : a ≤ b), edge (X := nerve C) x a b h = V a b h :=
    fun a b h => (edge_nerve x a b h).trans (hf a b h).symm
  refine ⟨x, fun i hi => ?_, fun z hz => ?_⟩
  · refine nerve_ext fun a b h => ?_
    rw [δ_eq, edge_pull, hx]
    exact IsVal.unique hy (hV _ _ _) (isVal_face i hi a b h)
  · refine nerve_ext fun a b h => ?_
    rw [hx]
    obtain ⟨i, hi, ha, hb⟩ := exists_face hn k a b
    exact IsVal.unique hy (isVal_filler hz a b i h hi ha hb) (hV a b h)

end HornsInNerves

section Triangles

variable {X : SSet.{u}}

theorem edge_congr {n : ℕ} (x : X _⦋n⦌) {a b a' b' : Fin (n + 1)} (h : a ≤ b) (ha : a = a')
    (hb : b = b') : edge x a b h = edge x a' b' (ha ▸ hb ▸ h) := by
  subst ha hb; rfl

theorem edge_one (f : X _⦋1⦌) : edge f 0 1 (by decide) = f := by
  have : SimplexCategory.mkOfLe (0 : Fin 2) 1 (by decide) = 𝟙 _ :=
    SimplexCategory.Hom.ext_one_left _ _
  rw [edge, this, pull_id]

theorem corner_zero (a : X _⦋0⦌) : corner a 0 = a := by
  have : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := SimplexCategory.Hom.ext_zero_left _ _
  rw [corner, this, pull_id]

theorem δ_two (t : X _⦋2⦌) : X.δ 2 t = edge t 0 1 (by decide) :=
  (edge_one _).symm.trans (edge_pull _ _ _ _ _)

theorem δ_one (t : X _⦋2⦌) : X.δ 1 t = edge t 0 2 (by decide) :=
  (edge_one _).symm.trans (edge_pull _ _ _ _ _)

theorem δ_zero (t : X _⦋2⦌) : X.δ 0 t = edge t 1 2 (by decide) :=
  (edge_one _).symm.trans (edge_pull _ _ _ _ _)

theorem δ_corner_one (f : X _⦋1⦌) : X.δ 1 f = corner f 0 :=
  (corner_zero _).symm.trans (corner_pull _ _ _)

theorem δ_corner_zero (f : X _⦋1⦌) : X.δ 0 f = corner f 1 :=
  (corner_zero _).symm.trans (corner_pull _ _ _)

/-- Two arrows out of one corner, as a horn `Λ_0[2]`; two arrows one after the other, as `Λ_1[2]`;
two arrows into one corner, as `Λ_2[2]`. -/
theorem horn_two (y : Fin 3 → X _⦋1⦌) (k : Fin 3)
    (h01 : k = 2 → corner (y 1) 1 = corner (y 0) 1) (h02 : k = 1 → corner (y 2) 1 = corner (y 0) 0)
    (h12 : k = 0 → corner (y 2) 0 = corner (y 1) 0) :
    IsHorn (n := 1) (k := k) (fun i _ => y i) := by
  intro i j hi hj hij
  fin_cases i <;> fin_cases j
  · refine (δ_corner_zero _).trans (Eq.trans (h01 ?_) (δ_corner_zero _).symm)
    change (0 : Fin 3) ≠ k at hi; change (1 : Fin 3) ≠ k at hj; omega
  · refine (δ_corner_zero _).trans (Eq.trans (h02 ?_) (δ_corner_one _).symm)
    change (0 : Fin 3) ≠ k at hi; change (2 : Fin 3) ≠ k at hj; omega
  · exact absurd hij (by decide)
  · refine (δ_corner_one _).trans (Eq.trans (h12 ?_) (δ_corner_one _).symm)
    change (1 : Fin 3) ≠ k at hi; change (2 : Fin 3) ≠ k at hj; omega

/-- The condition on the corners of a horn of dimension `2`. -/
theorem corners_of_horn {k : Fin 3} {y : Faces X 1 k} (hy : IsHorn y) (i j : Fin 2)
    (hi : i.castSucc ≠ k) (hj : j.succ ≠ k) (h : i ≤ j) :
    X.δ i (y j.succ hj) = X.δ j (y i.castSucc hi) := hy i j hi hj h

end Triangles

section SmallHorns

open ComposableArrows

variable {C : Type u} [Category.{v} C]

/-- Step 2 for `Λ_1[2]`: the filler is the composition. -/
theorem filler_two (y : Faces (nerve C) 1 1) (hy : IsHorn y) : ∃! x, IsFiller y x := by
  obtain ⟨a, b, f, hf⟩ := mk₁_surjective (y 2 (by decide))
  have h := corners_of_horn hy 0 1 (by decide) (by decide) (by decide)
  obtain ⟨g, hg⟩ : ∃ g : b ⟶ ComposableArrows.obj' (y 0 (by decide)) 1, y 0 (by decide) = mk₁ g := by
    refine exists_arrow _ ?_ rfl
    have h0 := Functor.congr_obj h 0
    change ComposableArrows.obj' (y 2 (by decide)) 1 = ComposableArrows.obj' (y 0 (by decide)) 0 at h0
    rw [hf] at h0
    exact h0.symm
  refine ⟨mk₂ f g, fun i hi => ?_, fun z hz => ?_⟩
  · fin_cases i
    · exact (nerve.δ₀_mk₂_eq f g).trans hg.symm
    · exact absurd rfl hi
    · exact (nerve.δ₂_mk₂_eq f g).trans hf.symm
  · refine nerve_ext_chain fun i => ?_
    fin_cases i
    · exact (δ_two (X := nerve C) z).symm.trans (((hz 2 (by decide)).trans hf).trans
        ((nerve.δ₂_mk₂_eq f g).symm.trans (δ_two (X := nerve C) _)))
    · exact (δ_zero (X := nerve C) z).symm.trans (((hz 0 (by decide)).trans hg).trans
        ((nerve.δ₀_mk₂_eq f g).symm.trans (δ_zero (X := nerve C) _)))

/-- `cat.simplicial.nerve.proof`, step 2: in a nerve every inner horn has exactly one filler. -/
theorem inner_filler (n : ℕ) (k : Fin (n + 2)) (y : Faces (nerve C) n k) (hk : IsInner k)
    (hy : IsHorn y) : ∃! x, IsFiller y x := by
  have h1 : 0 < k.1 := hk.1
  have h2 : k.1 < n + 1 := hk.2
  rcases Nat.lt_or_ge n 2 with hn | hn
  · obtain rfl : n = 1 := by omega
    obtain rfl : k = 1 := Fin.ext (by change k.1 = 1; omega)
    exact filler_two y hy
  · exact filler_ge_three hn y hy (.inl hk)

/-- Step 6 for `Λ_0[2]`: `x_{12} = x_{02} x_{01}^{-1}`. -/
theorem filler_two_zero (iso : ∀ (a b : C) (f : a ⟶ b), IsIso f) (y : Faces (nerve C) 1 0)
    (hy : IsHorn y) : ∃ x, IsFiller y x := by
  obtain ⟨a, b, f, hf⟩ := mk₁_surjective (y 2 (by decide))
  have h := corners_of_horn hy 1 1 (by decide) (by decide) (by decide)
  obtain ⟨g, hg⟩ : ∃ g : a ⟶ ComposableArrows.obj' (y 1 (by decide)) 1, y 1 (by decide) = mk₁ g := by
    refine exists_arrow _ ?_ rfl
    have h0 := Functor.congr_obj h 0
    change ComposableArrows.obj' (y 2 (by decide)) 0 = ComposableArrows.obj' (y 1 (by decide)) 0 at h0
    rw [hf] at h0
    exact h0.symm
  have := iso _ _ f
  refine ⟨mk₂ f (inv f ≫ g), fun i hi => ?_⟩
  fin_cases i
  · exact absurd rfl hi
  · refine (nerve.δ₁_mk₂_eq f _).trans (Eq.trans ?_ hg.symm)
    rw [IsIso.hom_inv_id_assoc]
  · exact (nerve.δ₂_mk₂_eq f _).trans hf.symm

/-- Step 6 for `Λ_2[2]`, in the same way. -/
theorem filler_two_two (iso : ∀ (a b : C) (f : a ⟶ b), IsIso f) (y : Faces (nerve C) 1 2)
    (hy : IsHorn y) : ∃ x, IsFiller y x := by
  obtain ⟨b, c, g, hg⟩ := mk₁_surjective (y 0 (by decide))
  have h := corners_of_horn hy 0 0 (by decide) (by decide) (by decide)
  obtain ⟨f, hf⟩ : ∃ f : ComposableArrows.obj' (y 1 (by decide)) 0 ⟶ c, y 1 (by decide) = mk₁ f := by
    refine exists_arrow _ rfl ?_
    have h0 := Functor.congr_obj h 0
    change ComposableArrows.obj' (y 1 (by decide)) 1 = ComposableArrows.obj' (y 0 (by decide)) 1 at h0
    rw [hg] at h0
    exact h0
  have := iso _ _ g
  refine ⟨mk₂ (f ≫ inv g) g, fun i hi => ?_⟩
  fin_cases i
  · exact (nerve.δ₀_mk₂_eq _ g).trans hg.symm
  · refine (nerve.δ₁_mk₂_eq _ g).trans (Eq.trans ?_ hf.symm)
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  · exact absurd rfl hi

/-- The horns with `n = 1` are filled by identities. -/
theorem filler_one {X : SSet.{u}} (k : Fin 2) (y : Faces X 0 k) : ∃ x, IsFiller y x := by
  fin_cases k
  · refine ⟨X.σ 0 (y 1 (by decide)), fun i hi => ?_⟩
    fin_cases i
    · exact absurd rfl hi
    · exact SSet.δ_comp_σ_succ_apply (S := X) 0 _
  · refine ⟨X.σ 0 (y 0 (by decide)), fun i hi => ?_⟩
    fin_cases i
    · exact SSet.δ_comp_σ_self_apply (S := X) 0 _
    · exact absurd rfl hi

/-- `cat.simplicial.nerve.proof`, step 6, first half. A filler of `Λ_0[2]` with `x_{01} = f` and
`x_{02} = 1` gives `g` with `gf = 1`, and `Λ_2[2]` gives `h` with `fh = 1`. -/
theorem iso_of_kan (h : IsKan (nerve C)) (a b : C) (f : a ⟶ b) : IsIso f := by
  have left : ∃ g : b ⟶ a, 𝟙 a = f ≫ g := by
    let y : Fin 3 → (nerve C) _⦋1⦌ := ![mk₁ f, mk₁ (𝟙 a), mk₁ f]
    obtain ⟨x, hx⟩ := h 1 0 (fun i _ => y i)
      (horn_two y 0 (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) fun _ => ComposableArrows.ext₀ rfl)
    have e01 := (δ_two (X := nerve C) x).symm.trans (hx 2 (by decide))
    have e02 := (δ_one (X := nerve C) x).symm.trans (hx 1 (by decide))
    obtain ⟨g, hg⟩ : ∃ g : b ⟶ a, edge (X := nerve C) x 1 2 (by decide) = mk₁ g := by
      refine exists_arrow _ ?_ ?_
      · exact Functor.congr_obj e01 1
      · exact Functor.congr_obj e02 1
    exact ⟨g, triangle x e01 hg e02⟩
  have right : ∃ g : b ⟶ a, 𝟙 b = g ≫ f := by
    let y : Fin 3 → (nerve C) _⦋1⦌ := ![mk₁ f, mk₁ (𝟙 b), mk₁ f]
    obtain ⟨x, hx⟩ := h 1 2 (fun i _ => y i)
      (horn_two y 2 (fun _ => ComposableArrows.ext₀ rfl) (fun h => absurd h (by decide))
        (fun h => absurd h (by decide)))
    have e12 := (δ_zero (X := nerve C) x).symm.trans (hx 0 (by decide))
    have e02 := (δ_one (X := nerve C) x).symm.trans (hx 1 (by decide))
    obtain ⟨g, hg⟩ : ∃ g : b ⟶ a, edge (X := nerve C) x 0 1 (by decide) = mk₁ g := by
      refine exists_arrow _ ?_ ?_
      · exact Functor.congr_obj e02 0
      · exact Functor.congr_obj e12 0
    exact ⟨g, triangle x hg e12 e02⟩
  obtain ⟨g, hg⟩ := left
  obtain ⟨g', hg'⟩ := right
  have : g' = g := by
    rw [← Category.comp_id g', hg, ← Category.assoc, ← hg', Category.id_comp]
  exact ⟨g, hg.symm, this ▸ hg'.symm⟩

/-- Step 6, second half: if all arrows are isomorphisms, every horn has a filler. -/
theorem kan_of_iso (iso : ∀ (a b : C) (f : a ⟶ b), IsIso f) : IsKan (nerve C) := by
  intro n k y hy
  match n, k, y, hy with
  | 0, k, y, _ => exact filler_one k y
  | 1, 0, y, hy => exact filler_two_zero iso y hy
  | 1, 1, y, hy => exact (filler_two y hy).exists
  | 1, 2, y, hy => exact filler_two_two iso y hy
  | n + 2, k, y, hy => exact (filler_ge_three (by omega) y hy (.inr iso)).exists

end SmallHorns

section CategoryOfASimplicialSet

/-- Every inner horn in `X` has exactly one filler. -/
def UniqueInner (X : SSet.{u}) : Prop :=
  ∀ (n : ℕ) (k : Fin (n + 2)) (y : Faces X n k), IsInner k → IsHorn y → ∃! x, IsFiller y x

variable {X : SSet.{u}}

/-- Step 3: `σ(f, g)` is the `2`-simplex with `x_{01} = f`, `x_{12} = g`. -/
theorem exists_σ (hX : UniqueInner X) (f g : X _⦋1⦌) (h : corner f 1 = corner g 0) :
    ∃! t : X _⦋2⦌, edge t 0 1 (by decide) = f ∧ edge t 1 2 (by decide) = g := by
  have key := hX 1 1 (fun i _ => (![g, g, f] : Fin 3 → X _⦋1⦌) i) (by constructor <;> decide)
    (horn_two ![g, g, f] 1 (fun h => absurd h (by decide)) (fun _ => h)
      (fun h => absurd h (by decide)))
  have eq : ∀ t : X _⦋2⦌, IsFiller (k := (1 : Fin 3)) (fun i _ => (![g, g, f] : Fin 3 → X _⦋1⦌) i) t ↔
      edge t 0 1 (by decide) = f ∧ edge t 1 2 (by decide) = g := by
    intro t
    rw [← δ_two, ← δ_zero]
    refine ⟨fun ht => ⟨ht 2 (by decide), ht 0 (by decide)⟩, fun ht i hi => ?_⟩
    fin_cases i
    · exact ht.2
    · exact absurd rfl hi
    · exact ht.1
  simpa only [eq] using key

/-- The composition `gf = x_{02}` in the triangle `σ(f, g)`. -/
noncomputable def mul (hX : UniqueInner X) (f g : X _⦋1⦌) (h : corner f 1 = corner g 0) : X _⦋1⦌ :=
  edge (exists_σ hX f g h).choose 0 2 (by decide)

theorem mul_eq (hX : UniqueInner X) {f g : X _⦋1⦌} (h : corner f 1 = corner g 0) (t : X _⦋2⦌)
    (h1 : edge t 0 1 (by decide) = f) (h2 : edge t 1 2 (by decide) = g) :
    edge t 0 2 (by decide) = mul hX f g h := by
  have hu := exists_σ hX f g h
  rw [mul, hu.unique ⟨h1, h2⟩ hu.choose_spec.1]

/-- The objects of the category of `X`: the `0`-simplices. -/
structure Ob (X : SSet.{u}) (_ : UniqueInner X) : Type u where
  pt : X _⦋0⦌

variable {hX : UniqueInner X}

/-- An arrow `a → b` is a `1`-simplex with these corners. -/
abbrev Arr (a b : Ob X hX) : Type u := {f : X _⦋1⦌ // corner f 0 = a.pt ∧ corner f 1 = b.pt}

/-- The edge `s_0 a` as an arrow. -/
def one (a : Ob X hX) : Arr a a :=
  ⟨pull (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) a.pt, by
    constructor <;> exact (corner_pull _ _ _).trans (corner_zero _)⟩

/-- The composition of arrows. -/
noncomputable def comp {a b c : Ob X hX} (f : Arr a b) (g : Arr b c) : Arr a c :=
  ⟨mul hX f.1 g.1 (f.2.2.trans g.2.1.symm), by
    have h := (exists_σ hX f.1 g.1 (f.2.2.trans g.2.1.symm)).choose_spec.1
    constructor
    · refine (corner_edge_zero _ _ _ _).trans ?_
      rw [← corner_edge_zero _ 0 1 (by decide), h.1, f.2.1]
    · refine (corner_edge_one _ _ _ _).trans ?_
      rw [← corner_edge_one _ 1 2 (by decide), h.2, g.2.2]⟩

theorem comp_val {a b c : Ob X hX} (f : Arr a b) (g : Arr b c) (t : X _⦋2⦌)
    (h1 : edge t 0 1 (by decide) = f.1) (h2 : edge t 1 2 (by decide) = g.1) :
    edge t 0 2 (by decide) = (comp f g).1 :=
  mul_eq hX (f.2.2.trans g.2.1.symm) t h1 h2

/-- `s_0 f` shows that `s_0 a` is an identity on one side. -/
theorem one_comp {a b : Ob X hX} (f : Arr a b) : comp (one a) f = f := by
  apply Subtype.ext
  refine (comp_val (one a) f (X.σ 0 f.1) ?_ ?_).symm.trans ?_
  · rw [σ_eq, edge_pull]
    exact (edge_self f.1 0).trans (congrArg _ f.2.1)
  · rw [σ_eq, edge_pull]
    exact edge_one f.1
  · rw [σ_eq, edge_pull]
    exact edge_one f.1

/-- `s_1 f` shows it on the other side. -/
theorem comp_one {a b : Ob X hX} (f : Arr a b) : comp f (one b) = f := by
  apply Subtype.ext
  refine (comp_val f (one b) (X.σ 1 f.1) ?_ ?_).symm.trans ?_
  · rw [σ_eq, edge_pull]
    exact edge_one f.1
  · rw [σ_eq, edge_pull]
    exact (edge_self f.1 1).trans (congrArg _ f.2.2)
  · rw [σ_eq, edge_pull]
    exact edge_one f.1

/-- The associative law, from the horn `Λ_1[3]` with the faces `σ(f,g)` on `012`, `σ(g,h)` on `123`
and `σ(f,hg)` on `013`. -/
theorem comp_assoc {a b c d : Ob X hX} (f : Arr a b) (g : Arr b c) (h : Arr c d) :
    comp (comp f g) h = comp f (comp g h) := by
  apply Subtype.ext
  obtain ⟨s, ⟨s1, s2⟩, -⟩ := exists_σ hX f.1 g.1 (f.2.2.trans g.2.1.symm)
  obtain ⟨t, ⟨t1, t2⟩, -⟩ := exists_σ hX g.1 h.1 (g.2.2.trans h.2.1.symm)
  obtain ⟨r, ⟨r1, r2⟩, -⟩ := exists_σ hX f.1 (comp g h).1 (f.2.2.trans (comp g h).2.1.symm)
  have s3 : edge s 0 2 (by decide) = (comp f g).1 := comp_val f g s s1 s2
  have t3 : edge t 0 2 (by decide) = (comp g h).1 := comp_val g h t t1 t2
  have r3 : edge r 0 2 (by decide) = (comp f (comp g h)).1 := comp_val f (comp g h) r r1 r2
  let y : Fin 4 → X _⦋2⦌ := ![t, t, r, s]
  have hy : IsHorn (n := 2) (k := 1) (fun i _ => y i) := by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hj
    · exact ((δ_zero r).trans r2).trans (t3.symm.trans (δ_one t).symm)
    · exact ((δ_zero s).trans s2).trans (t1.symm.trans (δ_two t).symm)
    · exact absurd rfl hi
    · exact absurd rfl hi
    · exact absurd rfl hi
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact ((δ_two s).trans s1).trans (r1.symm.trans (δ_two r).symm)
  obtain ⟨w, hw, -⟩ := hX 2 1 (fun i _ => y i) (by constructor <;> decide) hy
  have w0 : X.δ 0 w = t := hw 0 (by decide)
  have w2 : X.δ 2 w = r := hw 2 (by decide)
  have w3 : X.δ 3 w = s := hw 3 (by decide)
  refine (comp_val (comp f g) h (X.δ 1 w) ?_ ?_).symm.trans ?_
  · rw [← s3, ← w3, δ_eq, δ_eq, edge_pull, edge_pull]; rfl
  · rw [← t2, ← w0, δ_eq, δ_eq, edge_pull, edge_pull]; rfl
  · rw [← r3, ← w2, δ_eq, δ_eq, edge_pull, edge_pull]; rfl

/-- `cat.simplicial.nerve.proof`, step 3: `X_0` and `X_1` are the objects and arrows of a category. -/
noncomputable instance : Category.{u} (Ob X hX) where
  Hom := Arr
  id := one
  comp := comp
  id_comp := one_comp
  comp_id := comp_one
  assoc := comp_assoc

end CategoryOfASimplicialSet

section Chains

open ComposableArrows

variable {X : SSet.{u}} {hX : UniqueInner X}

theorem mk₁_ext {a b c d : Ob X hX} (f : a ⟶ b) (g : c ⟶ d) (h : f.1 = g.1) : mk₁ f = mk₁ g := by
  obtain rfl : a = c := by
    cases a; cases c; congr 1
    exact f.2.1.symm.trans ((congrArg (corner · 0) h).trans g.2.1)
  obtain rfl : b = d := by
    cases b; cases d; congr 1
    exact f.2.2.symm.trans ((congrArg (corner · 1) h).trans g.2.2)
  obtain rfl : f = g := Subtype.ext h
  rfl

/-- The edges of a simplex of `X` are a string of arrows with its compositions. -/
noncomputable def chain {n : ℕ} (x : X _⦋n⦌) : ComposableArrows (Ob X hX) n where
  obj a := ⟨corner x a⟩
  map {a b} h := ⟨edge x a b (leOfHom h), corner_edge_zero _ _ _ _, corner_edge_one _ _ _ _⟩
  map_id a := Subtype.ext (edge_self x a)
  map_comp {a b c} g h := by
    apply Subtype.ext
    have := mul_eq hX (f := edge x a b (leOfHom g)) (g := edge x b c (leOfHom h))
      ((corner_edge_one _ _ _ _).trans (corner_edge_zero _ _ _ _).symm)
      (pull (SimplexCategory.mkOfLeComp a b c (leOfHom g) (leOfHom h)) x)
      (edge_pull _ _ _ _ _) (edge_pull _ _ _ _ _)
    exact (edge_pull _ _ _ _ _).symm.trans this

theorem edge_chain {n : ℕ} (x : X _⦋n⦌) (a b : Fin (n + 1)) (h : a ≤ b) :
    edge (X := nerve (Ob X hX)) (chain x) a b h =
      mk₁ (⟨edge x a b h, corner_edge_zero _ _ _ _, corner_edge_one _ _ _ _⟩ :
        (⟨corner x a⟩ : Ob X hX) ⟶ ⟨corner x b⟩) := edge_nerve _ _ _ _

theorem chain_pull {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) :
    chain (hX := hX) (pull α x) = pull (X := nerve (Ob X hX)) α (chain x) := by
  refine nerve_ext fun a b h => ?_
  refine (edge_chain _ a b h).trans (Eq.trans ?_ (edge_pull _ _ _ _ _).symm)
  exact (mk₁_ext _ _ (edge_pull _ _ _ _ _)).trans (edge_chain _ _ _ _).symm

/-- The map `X → N(C)` that sends a simplex to its chain. It respects faces and degeneracies. -/
noncomputable def chainMap (hX : UniqueInner X) : X ⟶ nerve (Ob X hX) where
  app n := ↾fun x => chain (n := n.unop.len) x
  naturality m n α := by
    ext x
    exact chain_pull (m := n.unop.len) (n := m.unop.len) α.unop x

theorem edges_eq {n : ℕ} {x y : X _⦋n⦌} (h : chain (hX := hX) x = chain y) (a b : Fin (n + 1))
    (hab : a ≤ b) : edge x a b hab = edge y a b hab := by
  have h1 := congrArg (fun z => edge (X := nerve (Ob X hX)) z a b hab) h
  simp only [edge_chain] at h1
  have key : ∀ {p q r s : Ob X hX} (f : p ⟶ q) (g : r ⟶ s), mk₁ f = mk₁ g → f.1 = g.1 := by
    intro p q r s f g e
    obtain rfl : p = r := Functor.congr_obj e 0
    obtain rfl : q = s := Functor.congr_obj e 1
    rw [mk₁_inj e]
  exact key _ _ h1

theorem chain_zero : Function.Bijective (chain (hX := hX) : X _⦋0⦌ → _) := by
  constructor
  · intro x y h
    have := congrArg Ob.pt (Functor.congr_obj h 0)
    exact (corner_zero x).symm.trans (this.trans (corner_zero y))
  · intro c
    refine ⟨(ComposableArrows.obj' c 0).pt, ComposableArrows.ext₀ ?_⟩
    exact congrArg Ob.mk (corner_zero _)

theorem chain_one : Function.Bijective (chain (hX := hX) : X _⦋1⦌ → _) := by
  constructor
  · intro x y h
    exact (edge_one x).symm.trans ((edges_eq h 0 1 (by decide)).trans (edge_one y))
  · intro c
    obtain ⟨a, b, f, rfl⟩ := mk₁_surjective c
    refine ⟨f.1, nerve_ext_chain fun i => ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [edge_chain]
    refine Eq.trans (mk₁_ext _ f ?_) (edge_one (X := nerve (Ob X hX)) (mk₁ f)).symm
    exact edge_one f.1

theorem chain_two : Function.Bijective (chain (hX := hX) : X _⦋2⦌ → _) := by
  constructor
  · intro x y h
    have hc : corner (edge y 0 1 (by decide)) 1 = corner (edge y 1 2 (by decide)) 0 :=
      (corner_edge_one _ _ _ _).trans (corner_edge_zero _ _ _ _).symm
    exact (exists_σ hX _ _ hc).unique ⟨edges_eq h 0 1 (by decide), edges_eq h 1 2 (by decide)⟩
      ⟨rfl, rfl⟩
  · intro c
    let f := c.map (homOfLE (by decide : (0 : Fin 3) ≤ 1))
    let g := c.map (homOfLE (by decide : (1 : Fin 3) ≤ 2))
    obtain ⟨t, ⟨t1, t2⟩, -⟩ := exists_σ hX f.1 g.1 (f.2.2.trans g.2.1.symm)
    refine ⟨t, nerve_ext_chain fun i => ?_⟩
    rw [edge_chain, edge_nerve]
    fin_cases i
    · exact mk₁_ext _ f t1
    · exact mk₁_ext _ g t2

/-- `cat.simplicial.nerve.proof`, step 4: each string of arrows is the chain of exactly one simplex
of `X`, and its edges are the compositions. -/
theorem chain_bijective (hX : UniqueInner X) :
    ∀ n : ℕ, Function.Bijective (chain (hX := hX) : X _⦋n⦌ → _)
  | 0 => chain_zero
  | 1 => chain_one
  | 2 => chain_two
  | n + 3 => by
    have lower := chain_bijective hX (n + 1)
    have ih := chain_bijective hX (n + 2)
    have inner : IsInner (n := n + 2) 1 := by
      constructor <;> simp [Fin.lt_def]
    have chain_δ {m : ℕ} (i : Fin (m + 2)) (x : X _⦋m + 1⦌) :
        chain (hX := hX) (X.δ i x) = (nerve (Ob X hX)).δ i (chain x) := chain_pull _ _
    constructor
    · -- simplices with the same chain have the same faces, so both fill the same inner horn
      intro x y h
      have faces (i : Fin (n + 4)) : X.δ i x = X.δ i y :=
        ih.1 ((chain_δ i x).trans ((congrArg _ h).trans (chain_δ i y).symm))
      exact (hX (n + 2) 1 (fun i _ => X.δ i y) inner (isHorn_faces 1 y)).unique
        (fun i _ => faces i) (fun i _ => rfl)
    · -- the simplices of the faces of the string form an inner horn
      intro c
      choose y hy using fun i : Fin (n + 4) => ih.2 ((nerve (Ob X hX)).δ i c)
      have horn : IsHorn (n := n + 2) (k := 1) (fun i _ => y i) := by
        intro i j _ _ hij
        apply lower.1
        refine (chain_δ _ _).trans (Eq.trans ?_ (chain_δ _ _).symm)
        rw [hy, hy]
        exact SSet.δ_comp_δ_apply (S := nerve (Ob X hX)) hij c
      obtain ⟨x, hx, -⟩ := hX (n + 2) 1 _ inner horn
      have face (i : Fin (n + 4)) (hi : i ≠ 1) :
          (nerve (Ob X hX)).δ i (chain x) = (nerve (Ob X hX)).δ i c :=
        (chain_δ i x).symm.trans ((congrArg chain (hx i hi)).trans (hy i))
      refine ⟨x, nerve_ext_chain fun i => ?_⟩
      -- each arrow is an edge of the face `0` or of the last face
      by_cases hi : i = 0
      · subst hi
        have h1 := congrArg (fun z => edge (X := nerve (Ob X hX)) z 0 1 (Fin.zero_le _))
          (face (Fin.last _) (by simp [Fin.ext_iff]))
        simp only [δ_eq, edge_pull] at h1
        exact h1
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
        have h1 := congrArg (fun z => edge (X := nerve (Ob X hX)) z j.castSucc j.succ
          j.castSucc_lt_succ.le) (face 0 (by simp))
        simp only [δ_eq, edge_pull] at h1
        exact h1

/-- `cat.simplicial.nerve.proof`, step 5: `X` is isomorphic to the nerve of its category. -/
theorem iso_nerve (hX : UniqueInner X) : Nonempty (X ≅ nerve (Ob X hX)) := by
  have (n : SimplexCategoryᵒᵖ) : IsIso ((chainMap hX).app n) :=
    (isIso_iff_bijective _).2 (chain_bijective hX n.unop.len)
  have : IsIso (chainMap hX) := NatIso.isIso_of_isIso_app _
  exact ⟨asIso (chainMap hX)⟩

/-- Unique inner fillers pass to an isomorphic simplicial set. -/
theorem uniqueInner_of_iso {Y : SSet.{u}} (e : X ≅ Y) (hY : UniqueInner Y) : UniqueInner X := by
  intro n k y hk hy
  have back {m : ℕ} (x : X _⦋m⦌) : e.inv.app _ (e.hom.app _ x) = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋m⦌)) x
  have forth {m : ℕ} (x : Y _⦋m⦌) : e.hom.app _ (e.inv.app _ x) = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋m⦌)) x
  have horn : IsHorn (X := Y) (k := k) (fun i hi => e.hom.app _ (y i hi)) := by
    cases n with
    | zero => trivial
    | succ n =>
      intro i j hi hj hij
      rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, hy i j hi hj hij]
  obtain ⟨x, hx, hu⟩ := hY n k _ hk horn
  refine ⟨e.inv.app _ x, fun i hi => ?_, fun z hz => ?_⟩
  · rw [← SSet.δ_naturality_apply, hx i hi, back]
  · rw [← hu (e.hom.app _ z) fun i hi => by rw [← SSet.δ_naturality_apply, hz i hi], back]

end Chains

/-- `cat.simplicial.nerve.proof`.
(a) The maps `NC → ND` of simplicial sets are exactly the maps given by functors `C → D`, each by
exactly one.
(b) A simplicial set `X` is isomorphic to the nerve of a small category if and only if every inner
horn in `X` has exactly one filler.
(c) `NC` is a Kan complex if and only if all arrows of `C` are isomorphisms. -/
theorem nerve :
    (∀ (C D : Type u) [Category.{v} C] [Category.{v} D],
      Function.Bijective (nerveMap : (C ⥤ D) → (CategoryTheory.nerve C ⟶ CategoryTheory.nerve D))) ∧
    (∀ X : SSet.{u}, (∃ (C : Type u) (_ : Category.{u} C), Nonempty (X ≅ CategoryTheory.nerve C)) ↔
      ∀ (n : ℕ) (k : Fin (n + 2)) (y : Faces X n k), IsInner k → IsHorn y → ∃! x, IsFiller y x) ∧
    ∀ (C : Type u) [Category.{v} C],
      IsKan (CategoryTheory.nerve C) ↔ ∀ (a b : C) (f : a ⟶ b), IsIso f :=
  ⟨fun _ _ _ _ => nerveMap_bijective,
    fun _ => ⟨fun ⟨_, _, ⟨e⟩⟩ => uniqueInner_of_iso e inner_filler,
      fun h => ⟨Ob _ h, inferInstance, iso_nerve h⟩⟩,
    fun _ _ => ⟨iso_of_kan, kan_of_iso⟩⟩

end Arche.Lessons.SimplicialSets.Nerve
