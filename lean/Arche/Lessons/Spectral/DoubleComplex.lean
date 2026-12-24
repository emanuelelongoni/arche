import Arche.Lessons.Spectral.Pages

/-!
# The two filtrations of a double complex

`Tot^n` is realised as the families `x p q ∈ C^{p,q}` that vanish off the diagonal `p + q = n`.
When only finitely many modules of a diagonal differ from zero, which is the hypothesis of the
atom, this is the direct sum over the diagonal.
-/

namespace Arche.Lessons.Spectral.DoubleComplex
open Pages Pages.Filt

universe u v
variable {R : Type u} [Ring R] {C : ℤ → ℤ → Type v} [∀ p q, AddCommGroup (C p q)]
  [∀ p q, Module R (C p q)]

variable (R C) in
/-- A double complex: `d' : C^{p,q} → C^{p+1,q}` and `d'' : C^{p,q} → C^{p,q+1}` that anticommute. -/
structure DC where
  d₁ : ∀ p p' q, C p q →ₗ[R] C p' q
  d₂ : ∀ p q q', C p q →ₗ[R] C p q'
  shape₁ : ∀ p p' q, p + 1 ≠ p' → d₁ p p' q = 0
  shape₂ : ∀ p q q', q + 1 ≠ q' → d₂ p q q' = 0
  d₁₁ : ∀ p p' p'' q x, d₁ p' p'' q (d₁ p p' q x) = 0
  d₂₂ : ∀ p q q' q'' x, d₂ p q' q'' (d₂ p q q' x) = 0
  anti : ∀ p p' q q' x, d₁ p p' q' (d₂ p q q' x) + d₂ p' q q' (d₁ p p' q x) = 0

namespace DC
variable (D : DC R C)

/-- Exchange the two indices. -/
def swap : DC R (fun p q => C q p) where
  d₁ p p' q := D.d₂ q p p'
  d₂ p q q' := D.d₁ q q' p
  shape₁ p p' q := D.shape₂ q p p'
  shape₂ p q q' := D.shape₁ q q' p
  d₁₁ p p' p'' q := D.d₂₂ q p p' p''
  d₂₂ p q q' q'' := D.d₁₁ q q' q'' p
  anti p p' q q' x := by rw [add_comm]; exact D.anti q q' p p' x

variable (R C) in
/-- `Tot^n`. -/
def Tot (n : ℤ) : Submodule R (∀ p q, C p q) where
  carrier := {x | ∀ p q, p + q ≠ n → x p q = 0}
  add_mem' hx hy p q h := by simp [hx p q h, hy p q h]
  zero_mem' _ _ _ := rfl
  smul_mem' r x hx p q h := by simp [hx p q h]

/-- `d = d' + d''`. -/
def del : (∀ p q, C p q) →ₗ[R] ∀ p q, C p q where
  toFun x p q := D.d₁ (p - 1) p q (x (p - 1) q) + D.d₂ p (q - 1) q (x p (q - 1))
  map_add' x y := by funext p q; simp; abel
  map_smul' r x := by funext p q; simp

lemma del_apply (x : ∀ p q, C p q) {p q a b : ℤ} (ha : a + 1 = p) (hb : b + 1 = q) :
    D.del x p q = D.d₁ a p q (x a q) + D.d₂ p b q (x p b) := by
  obtain rfl : a = p - 1 := by omega
  obtain rfl : b = q - 1 := by omega
  rfl

lemma del_del (x : ∀ p q, C p q) : D.del (D.del x) = 0 := by
  funext p q
  rw [D.del_apply _ (sub_add_cancel p 1) (sub_add_cancel q 1),
    D.del_apply _ (sub_add_cancel (p - 1) 1) (sub_add_cancel q 1),
    D.del_apply _ (sub_add_cancel p 1) (sub_add_cancel (q - 1) 1)]
  rw [map_add, map_add, D.d₁₁, D.d₂₂, zero_add, add_zero, D.anti]
  rfl

lemma del_mem {n : ℤ} (x : ∀ p q, C p q) (hx : x ∈ Tot R C n) : D.del x ∈ Tot R C (n + 1) := by
  intro p q h
  rw [D.del_apply x (sub_add_cancel p 1) (sub_add_cancel q 1), hx _ _ (by omega),
    hx _ _ (by omega), map_zero, map_zero, add_zero]

open Classical in
/-- The total complex. -/
noncomputable def tot : Cx R (fun n => Tot R C n) where
  d i j := if h : i + 1 = j then
    LinearMap.restrict D.del (fun x hx => h ▸ D.del_mem x hx) else 0
  shape i j h := by rw [dite_eq_right h]
  dd i j k x := by
    by_cases h : i + 1 = j
    · by_cases h' : j + 1 = k
      · rw [dite_eq_left h, dite_eq_left h']
        exact Subtype.ext (D.del_del _)
      · rw [dite_eq_right h']; rfl
    · rw [dite_eq_right h, LinearMap.zero_apply, map_zero]

lemma tot_d {i j : ℤ} (h : i + 1 = j) (x : Tot R C i) :
    ((D.tot.d i j x : Tot R C j) : ∀ p q, C p q) = D.del x := by
  simp only [tot, dite_eq_left h]; rfl

/-- `Tot^n`: a family on the diagonal has only finitely many entries, by the hypothesis. -/
lemma finite_entries {n : ℤ} (h : {x : ℤ × ℤ | x.1 + x.2 = n ∧ Nontrivial (C x.1 x.2)}.Finite)
    (x : Tot R C n) : {y : ℤ × ℤ | (x : ∀ p q, C p q) y.1 y.2 ≠ 0}.Finite :=
  h.subset fun _ hy => ⟨by_contra fun e => hy (x.2 _ _ e), ⟨_, _, hy⟩⟩

/-- The filtration by columns, `F^p Tot^n = ⨁_{i ≥ p} C^{i,n-i}`. -/
noncomputable def columns : Filt D.tot where
  F p n :=
    { carrier := {x | ∀ a b, a < p → (x : ∀ p q, C p q) a b = 0}
      add_mem' := fun hx hy a b h => by simp [hx a b h, hy a b h]
      zero_mem' := fun _ _ _ => rfl
      smul_mem' := fun r x hx a b h => by simp [hx a b h] }
  anti p q n h x hx a b ha := hx a b (by omega)
  d_mem p i j x hx a b ha := by
    by_cases h : i + 1 = j
    · rw [D.tot_d h, D.del_apply _ (sub_add_cancel a 1) (sub_add_cancel b 1),
        hx _ _ (by omega), hx _ _ ha, map_zero, map_zero, add_zero]
    · rw [D.tot.shape _ _ h]; rfl

lemma mem_columns {p n : ℤ} {x : Tot R C n} :
    x ∈ D.columns.F p n ↔ ∀ a b, a < p → (x : ∀ p q, C p q) a b = 0 := Iff.rfl

/-- On each diagonal only finitely many modules differ from zero. -/
def FiniteDiagonals (_ : DC R C) : Prop :=
  ∀ n : ℤ, {x : ℤ × ℤ | x.1 + x.2 = n ∧ Nontrivial (C x.1 x.2)}.Finite

lemma columns_bounded (hD : D.FiniteDiagonals) : D.columns.Bounded := by
  intro n
  have fin := (hD n).image Prod.fst
  obtain ⟨a, ha⟩ := fin.bddBelow
  obtain ⟨b, hb⟩ := fin.bddAbove
  have zero {x : Tot R C n} {p q : ℤ} (h : p < a ∨ b < p) : (x : ∀ p q, C p q) p q = 0 := by
    by_contra e
    have : p ∈ Prod.fst '' {x : ℤ × ℤ | x.1 + x.2 = n ∧ Nontrivial (C x.1 x.2)} :=
      ⟨(p, q), ⟨by_contra fun k => e (x.2 _ _ k), ⟨_, _, e⟩⟩, rfl⟩
    have h1 := ha this
    have h2 := hb this
    omega
  refine ⟨min a (b + 1), b + 1, min_le_right _ _, ?_, ?_⟩
  · exact eq_top_iff.2 fun x _ p q h => zero (Or.inl (h.trans_le (min_le_left _ _)))
  · refine eq_bot_iff.2 fun x hx => ?_
    refine (Submodule.mem_bot R).2 (Subtype.ext (funext fun p => funext fun q => ?_))
    by_cases h : p < b + 1
    · exact hx p q h
    · exact zero (Or.inr (by omega))

/-! ### Step 1 -/

/-- The column `C^{p,•}` with `d''`. -/
def col (p : ℤ) : Cx R (fun q => C p q) where
  d := D.d₂ p
  shape := D.shape₂ p
  dd := D.d₂₂ p

/-- The complex `H^q(C^{p,•}, d'')`, `p ∈ ℤ`, with the differential induced by `d'`. -/
def colH (q : ℤ) : Cx R (fun p => (D.col p).H q) where
  d p p' := sqMap (D.d₁ p p' q)
    (fun x hx => by
      have := D.anti p p' q (q + 1) x
      rw [LinearMap.mem_ker] at *
      change D.d₂ p q (q + 1) x = 0 at hx
      rwa [hx, map_zero, zero_add] at this)
    (by
      rintro _ ⟨x, rfl⟩
      exact ⟨-D.d₁ p p' (q - 1) x, by
        rw [map_neg, neg_eq_iff_add_eq_zero, add_comm]; exact D.anti _ _ _ _ _⟩)
  shape p p' h := by ext e; simp [sqMap, D.shape₁ p p' q h]
  dd p p' p'' e := by
    obtain ⟨x, rfl⟩ := cl_surj e
    rw [sqMap_cl, sqMap_cl, cl_zero]
    simp only [D.d₁₁]
    exact zero_mem _

/-- The entry at `(p, q)`. -/
def entry (p q n : ℤ) : Tot R C n →ₗ[R] C p q :=
  (LinearMap.proj q ∘ₗ LinearMap.proj p) ∘ₗ (Tot R C n).subtype

@[simp] lemma entry_apply (p q n : ℤ) (x : Tot R C n) :
    entry p q n x = (x : ∀ p q, C p q) p q := rfl

variable (R C) in
/-- The element of `Tot^n` with the single entry `c` at `(p, q)`. -/
def one {p q n : ℤ} (h : p + q = n) : C p q →ₗ[R] Tot R C n :=
  LinearMap.codRestrict _ (LinearMap.single R _ p ∘ₗ LinearMap.single R _ q) fun c a b hab => by
    by_cases ha : a = p
    · subst ha
      have hb : b ≠ q := by omega
      simp [hb]
    · simp [ha]

lemma one_same {p q n : ℤ} (h : p + q = n) (c : C p q) :
    (one R C h c : ∀ p q, C p q) p q = c := by
  change (Pi.single p (Pi.single q c) : ∀ p q, C p q) p q = c
  simp

lemma one_off {p q n a b : ℤ} (h : p + q = n) (c : C p q) (hab : a ≠ p ∨ b ≠ q) :
    (one R C h c : ∀ p q, C p q) a b = 0 := by
  change (Pi.single p (Pi.single q c) : ∀ p q, C p q) a b = 0
  by_cases ha : a = p
  · subst ha
    have hb : b ≠ q := by tauto
    simp [hb]
  · simp [ha]

/-- `F^p/F^{p+1}` is the column `C^{p,•}`. -/
noncomputable def grEntry (p q n : ℤ) : SQ (D.columns.F p n) (D.columns.F (p + 1) n) →ₗ[R] C p q :=
  Submodule.liftQ _ (entry p q n ∘ₗ Submodule.subtype _) fun x hx => hx p q (by omega)

lemma grEntry_cl (p q n : ℤ) (x : D.columns.F p n) :
    D.grEntry p q n (cl x) = (x.1 : ∀ p q, C p q) p q := rfl

lemma grEntry_bij {p q n : ℤ} (h : p + q = n) : Function.Bijective (D.grEntry p q n) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro e he
    obtain ⟨x, rfl⟩ := cl_surj e
    rw [grEntry_cl] at he
    refine (cl_zero _).2 fun a b hab => ?_
    rcases lt_or_eq_of_le (Int.lt_add_one_iff.1 hab) with ha | rfl
    · exact x.2 a b ha
    · by_cases hb : b = q
      · rw [hb]; exact he
      · exact x.1.2 _ _ (by omega)
  · intro c
    exact ⟨cl ⟨one R C h c, fun a b ha => one_off h c (Or.inl ha.ne)⟩, one_same h c⟩

lemma grEntry_d {p q q' n n' : ℤ} (hn : n + 1 = n') (hq : q + 1 = q')
    (e : SQ (D.columns.F p n) (D.columns.F (p + 1) n)) :
    D.grEntry p q' n' ((D.columns.gr p).d n n' e) = (D.col p).d q q' (D.grEntry p q n e) := by
  obtain ⟨x, rfl⟩ := cl_surj e
  change ((D.tot.d n n' x.1 : Tot R C n') : ∀ p q, C p q) p q' = D.d₂ p q q' _
  rw [D.tot_d hn, D.del_apply _ (sub_add_cancel p 1) hq, x.2 _ _ (by omega), map_zero, zero_add]
  rfl

/-- `E_1^{p,q} ≅ H^q(C^{p,•}, d'')`. -/
noncomputable def firstIso {p q n : ℤ} (h : p + q = n) :
    D.columns.Page 1 p n ≃ₗ[R] (D.col p).H q :=
  (D.columns.firstPage p n).trans (LinearEquiv.ofBijective
    (midMap (D.grEntry p (q - 1) (n - 1)) (D.grEntry p q n) (D.grEntry p (q + 1) (n + 1))
      (D.grEntry_d (by omega) (by omega)) (D.grEntry_d rfl rfl))
    (midMap_bij (D.grEntry_bij (by omega)).2 (D.grEntry_bij h) (D.grEntry_bij (by omega)).1))

lemma firstIso_cl {p q n : ℤ} (h : p + q = n) (x : D.columns.Z 1 p n) :
    ∃ h', D.firstIso h (cl x) = (cl (⟨(x.1 : ∀ p q, C p q) p q, h'⟩ :
      LinearMap.ker (D.d₂ p q (q + 1))) : (D.col p).H q) := ⟨_, rfl⟩

/-- `d_1` is induced by `d'`. -/
lemma firstIso_dr {p q n p' n' : ℤ} (h : p + q = n) (hp : p + 1 = p') (hn : n + 1 = n')
    (h' : p' + q = n') (e : D.columns.Page 1 p n) :
    D.firstIso h' (D.columns.dr 1 hn hp e) = (D.colH q).d p p' (D.firstIso h e) := by
  obtain ⟨x, rfl⟩ := cl_surj e
  obtain ⟨k, hk⟩ := D.firstIso_cl h x
  rw [hk, dr_cl]
  obtain ⟨k', hk'⟩ := D.firstIso_cl h' ⟨D.tot.d n n' x, dZ hn hp x.2⟩
  rw [hk']
  refine (cl_eq _ _).2 ⟨(x.1 : ∀ p q, C p q) p' (q - 1), ?_⟩
  change _ = ((D.tot.d n n' x.1 : Tot R C n') : ∀ p q, C p q) p' q - D.d₁ p p' q _
  rw [D.tot_d hn, D.del_apply _ hp (sub_add_cancel q 1)]
  exact (add_sub_cancel_left _ _).symm

/-- `E_2^{p,q} ≅ H^p(H^q(C, d''), d')`. -/
noncomputable def secondIso {p q n : ℤ} (h : p + q = n) :
    D.columns.Page 2 p n ≃ₗ[R] (D.colH q).H p :=
  (D.columns.next 1 p n).trans (LinearEquiv.ofBijective
    (midMap (D.firstIso (show (p - 1) + q = n - 1 by omega)).toLinearMap (D.firstIso h).toLinearMap
      (D.firstIso (show (p + 1) + q = n + 1 by omega)).toLinearMap
      (D.firstIso_dr _ _ _ _) (D.firstIso_dr _ _ _ _))
    (midMap_bij (D.firstIso _).surjective (D.firstIso h).bijective (D.firstIso _).injective))

/-! ### Step 2 -/

lemma swap_finite (hD : D.FiniteDiagonals) : D.swap.FiniteDiagonals := fun n =>
  ((hD n).image Prod.swap).subset fun x hx => ⟨x.swap, ⟨(add_comm _ _).trans hx.1, hx.2⟩, rfl⟩

/-- The filtration of the same total complex by rows. -/
noncomputable def rows : Filt D.tot where
  F p n :=
    { carrier := {x | ∀ a b, b < p → (x : ∀ p q, C p q) a b = 0}
      add_mem' := fun hx hy a b h => by simp [hx a b h, hy a b h]
      zero_mem' := fun _ _ _ => rfl
      smul_mem' := fun r x hx a b h => by simp [hx a b h] }
  anti p q n h x hx a b ha := hx a b (by omega)
  d_mem p i j x hx a b ha := by
    by_cases h : i + 1 = j
    · rw [D.tot_d h, D.del_apply _ (sub_add_cancel a 1) (sub_add_cancel b 1),
        hx _ _ ha, hx _ _ (by omega), map_zero, map_zero, add_zero]
    · rw [D.tot.shape _ _ h]; rfl

/-- The total complex is the same after the exchange of the indices. -/
noncomputable def toSwap : D.tot.Hom D.swap.tot where
  f n :=
    { toFun := fun x => ⟨fun a b => (x : ∀ p q, C p q) b a, fun a b h => x.2 b a (by omega)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  comm i j x := by
    by_cases h : i + 1 = j
    · refine Subtype.ext (funext fun a => funext fun b => ?_)
      rw [D.swap.tot_d h]
      change ((D.tot.d i j x : Tot R C j) : ∀ p q, C p q) b a = _
      rw [D.tot_d h]
      exact add_comm _ _
    · rw [D.tot.shape _ _ h, D.swap.tot.shape _ _ h, LinearMap.zero_apply, map_zero,
        LinearMap.zero_apply]

lemma toSwap_bij (n : ℤ) : Function.Bijective (D.toSwap.f n) :=
  ⟨fun x y h => Subtype.ext (funext fun a => funext fun b =>
      congrFun (congrFun (congrArg Subtype.val h) b) a),
    fun y => ⟨⟨fun a b => (y : ∀ p q, C q p) b a, fun a b h => y.2 b a (by omega)⟩, rfl⟩⟩

lemma toSwap_mem (p n : ℤ) (x : Tot R C n) :
    x ∈ D.rows.F p n ↔ D.toSwap.f n x ∈ D.swap.columns.F p n :=
  ⟨fun h a b => h b a, fun h a b => h b a⟩

lemma rows_bounded (hD : D.FiniteDiagonals) : D.rows.Bounded := by
  intro n
  obtain ⟨s, t, h, hs, ht⟩ := D.swap.columns_bounded (D.swap_finite hD) n
  refine ⟨s, t, h, eq_top_iff.2 fun x _ => (D.toSwap_mem _ _ _).2 (by rw [hs]; trivial),
    eq_bot_iff.2 fun x hx => (Submodule.mem_bot R).2 ((D.toSwap_bij n).1 ?_)⟩
  have := (D.toSwap_mem _ _ _).1 hx
  rw [ht, Submodule.mem_bot] at this
  rw [this, map_zero]

end DC

section Transport
variable {X Y : ℤ → Type*} [∀ n, AddCommGroup (X n)] [∀ n, Module R (X n)]
  [∀ n, AddCommGroup (Y n)] [∀ n, Module R (Y n)] {K : Cx R X} {L : Cx R Y}
  {Φ : Filt K} {Ψ : Filt L}

/-- An isomorphism of filtered complexes is an isomorphism on every page. -/
lemma page_bij_of_iso (φ : K.Hom L) (hφ : ∀ n, Function.Bijective (φ.f n))
    (hF : ∀ p n x, x ∈ Φ.F p n ↔ φ.f n x ∈ Ψ.F p n) (r p n : ℤ) :
    Function.Bijective (φ.page (fun p n x => (hF p n x).1) r p n) := by
  have hZ {r p n : ℤ} (x : X n) (h : φ.f n x ∈ Ψ.Z r p n) : x ∈ Φ.Z r p n :=
    ⟨(hF _ _ _).2 h.1, (hF _ _ _).2 (by rw [φ.comm]; exact h.2)⟩
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro e he
    obtain ⟨x, rfl⟩ := cl_surj e
    obtain ⟨y, hy, z, hz, e⟩ := (mem_B rfl rfl rfl (sub_add_cancel n 1)).1 ((cl_zero _).1 he)
    obtain ⟨y, rfl⟩ := (hφ _).2 y
    obtain ⟨z, rfl⟩ := (hφ _).2 z
    refine (cl_zero _).2 ((mem_B rfl rfl rfl (sub_add_cancel n 1)).2 ⟨y, hZ _ hy, z, hZ _ hz, ?_⟩)
    exact (hφ n).1 (by rw [map_add, φ.comm]; exact e)
  · intro e
    obtain ⟨⟨y, hy⟩, rfl⟩ := cl_surj e
    obtain ⟨x, rfl⟩ := (hφ _).2 y
    exact ⟨cl ⟨x, hZ _ hy⟩, rfl⟩

/-- A complex, regarded as a double complex in one row, filtered by columns. -/
def step (K : Cx R X) : Filt K where
  F p n :=
    { carrier := {x | n < p → x = 0}
      add_mem' := fun hx hy h => by rw [hx h, hy h, add_zero]
      zero_mem' := fun _ => rfl
      smul_mem' := fun r x hx h => by rw [hx h, smul_zero] }
  anti p q n h x hx hn := hx (by omega)
  d_mem p i j x hx hj := by
    by_cases h : i + 1 = j
    · rw [hx (by omega), map_zero]
    · rw [K.shape _ _ h]; rfl

lemma step_bounded (K : Cx R X) : (step K).Bounded := fun n =>
  ⟨n, n + 1, by omega, eq_top_iff.2 fun x _ h => absurd h (lt_irrefl n),
    eq_bot_iff.2 fun x hx => (Submodule.mem_bot R).2 (hx (by omega))⟩

lemma step_page (K : Cx R X) {p n : ℤ} (h : n ≠ p) : Subsingleton ((step K).Page 1 p n) := by
  refine ⟨fun a b => ?_⟩
  have z (e : (step K).Page 1 p n) : e = 0 := by
    obtain ⟨x, rfl⟩ := cl_surj e
    have hF : x.1 ∈ (step K).F (p + 1) n := fun hn => x.2.1 (by omega)
    refine (cl_zero _).2 ((mem_B (a := 0) rfl rfl rfl (sub_add_cancel n 1)).2
      ⟨x, ?_, 0, zero_mem _, by rw [map_zero, add_zero]⟩)
    rw [Z_zero]; exact hF
  rw [z a, z b]

lemma step_Z (K : Cx R X) {p : ℤ} (x : X p) : x ∈ (step K).Z 1 p p :=
  ⟨fun h => absurd h (lt_irrefl p), fun h => absurd h (lt_irrefl _)⟩

lemma step_B (K : Cx R X) {p : ℤ} (x : X p) : x ∈ (step K).B 1 p p ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ zero_mem _⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := (mem_B rfl rfl rfl (sub_add_cancel p 1)).1 h
  rw [hy.1 (by omega), hz.1 (by omega), map_zero, add_zero]

end Transport

namespace DC
variable (D : DC R C)

/-- `'E_2^{p,q} ≅ H^p(H^q(C, d'), d'')`. -/
noncomputable def rowsSecondIso {p q n : ℤ} (h : p + q = n) :
    D.rows.Page 2 p n ≃ₗ[R] (D.swap.colH q).H p :=
  (LinearEquiv.ofBijective _ (page_bij_of_iso D.toSwap D.toSwap_bij D.toSwap_mem 2 p n)).trans
    (D.swap.secondIso h)

/-! ### Step 3 -/

/-- The complex `A^p = ker (d'' : C^{p,0} → C^{p,1})` with `d'`. -/
def kerCx : Cx R (fun p => LinearMap.ker (D.d₂ p 0 1)) where
  d p p' := (D.d₁ p p' 0).restrict fun x hx => by
    have := D.anti p p' 0 1 x
    rw [LinearMap.mem_ker] at *
    rwa [hx, map_zero, zero_add] at this
  shape p p' h := by ext x; simp [D.shape₁ p p' 0 h]
  dd p p' p'' x := Subtype.ext (D.d₁₁ _ _ _ _ _)

/-- The inclusion `A → Tot`. -/
noncomputable def incl : D.kerCx.Hom D.tot where
  f n := one R C (add_zero n) ∘ₗ Submodule.subtype _
  comm i j x := by
    by_cases h : i + 1 = j
    · refine Subtype.ext (funext fun a => funext fun b => ?_)
      rw [D.tot_d h, D.del_apply _ (sub_add_cancel a 1) (sub_add_cancel b 1)]
      change (one R C (add_zero j) (D.d₁ i j 0 x) : ∀ p q, C p q) a b =
        D.d₁ _ _ _ ((one R C (add_zero i) (x : C i 0) : ∀ p q, C p q) _ _) +
          D.d₂ _ _ _ ((one R C (add_zero i) (x : C i 0) : ∀ p q, C p q) _ _)
      have h2 : D.d₂ a (b - 1) b ((one R C (add_zero i) (x : C i 0) : ∀ p q, C p q) a (b - 1)) = 0 := by
        by_cases e : a = i ∧ b = 1
        · obtain ⟨rfl, rfl⟩ := e
          exact (congrArg _ (one_same (add_zero a) (x : C a 0))).trans x.2
        · rw [one_off _ _ (by omega), map_zero]
      rw [h2, add_zero]
      by_cases e : a = j ∧ b = 0
      · obtain ⟨rfl, rfl⟩ := e
        obtain rfl : i = a - 1 := by omega
        rw [one_same, one_same]
      · rw [one_off _ _ (by omega), one_off _ _ (by omega), map_zero]
    · rw [D.kerCx.shape _ _ h, D.tot.shape _ _ h, LinearMap.zero_apply, map_zero,
        LinearMap.zero_apply]

lemma incl_mem (p n : ℤ) (x) (h : x ∈ (step D.kerCx).F p n) : D.incl.f n x ∈ D.columns.F p n := by
  intro a b ha
  by_cases hn : n < p
  · rw [h hn, map_zero]; rfl
  · exact one_off (add_zero n) _ (by omega)

/-- On the first page the inclusion is the identity `A^p → H^0(C^{p,•}, d'')`. -/
lemma incl_page (h0 : ∀ p q, q < 0 → Subsingleton (C p q))
    (hH : ∀ p q, q ≠ 0 → Subsingleton ((D.col p).H q)) (p n : ℤ) :
    Function.Bijective (D.incl.page D.incl_mem 1 p n) := by
  by_cases h : n = p
  · subst h
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro e he
      obtain ⟨x, rfl⟩ := cl_surj e
      have h1 := congrArg (D.firstIso (add_zero n)) he
      rw [map_zero] at h1
      obtain ⟨c, hc⟩ := (cl_zero _).1 h1
      have := h0 n (0 - 1) (by omega)
      rw [Subsingleton.elim c 0, map_zero] at hc
      refine (cl_zero _).2 ((step_B _ _).2 (Subtype.ext ?_))
      exact (hc.trans (one_same (add_zero n) (x.1 : C n 0))).symm
    · intro e
      obtain ⟨c, hc⟩ := cl_surj (D.firstIso (add_zero n) e)
      refine ⟨cl ⟨c, step_Z _ _⟩, (D.firstIso (add_zero n)).injective ?_⟩
      rw [← hc]
      exact congrArg cl (Subtype.ext (one_same (add_zero n) (c : C n 0)))
  · have := step_page D.kerCx h
    have := hH p (n - p) (by omega)
    have := (D.firstIso (show p + (n - p) = n by omega)).toEquiv.subsingleton
    exact ⟨Function.injective_of_subsingleton _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩

/-- The complex `A^p = C^{p,0}/d''C^{p,-1}` with the differential induced by `d'`. -/
def cokCx : Cx R (fun p => C p 0 ⧸ LinearMap.range (D.d₂ p (-1) 0)) where
  d p p' := Submodule.mapQ _ _ (D.d₁ p p' 0) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨-D.d₁ p p' (-1) x, by
      rw [map_neg, neg_eq_iff_add_eq_zero, add_comm]; exact D.anti _ _ _ _ _⟩)
  shape p p' h := by ext x; simp [D.shape₁ p p' 0 h]
  dd p p' p'' e := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ e
    exact congrArg (Submodule.mkQ _) (D.d₁₁ _ _ _ _ _)

/-- The projection `Tot → A`. -/
noncomputable def proj : D.tot.Hom D.cokCx where
  f n := Submodule.mkQ _ ∘ₗ entry n 0 n
  comm i j x := by
    by_cases h : i + 1 = j
    · change Submodule.mkQ _ (((D.tot.d i j x : Tot R C j) : ∀ p q, C p q) j 0) =
        Submodule.mkQ _ (D.d₁ i j 0 ((x : ∀ p q, C p q) i 0))
      rw [D.tot_d h, D.del_apply _ h (show (-1 : ℤ) + 1 = 0 by norm_num), map_add, add_eq_left]
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨_, rfl⟩
    · rw [D.tot.shape _ _ h, D.cokCx.shape _ _ h, LinearMap.zero_apply, map_zero,
        LinearMap.zero_apply]

lemma proj_mem (p n : ℤ) (x) (h : x ∈ D.columns.F p n) : D.proj.f n x ∈ (step D.cokCx).F p n :=
  fun hn => by
    change Submodule.mkQ _ ((x : ∀ p q, C p q) n 0) = 0
    rw [h _ _ hn, map_zero]

/-- On the first page the projection is the identity of `H^0(C^{p,•}, d'') = A^p`. -/
lemma proj_page (h0 : ∀ p q, 0 < q → Subsingleton (C p q))
    (hH : ∀ p q, q ≠ 0 → Subsingleton ((D.col p).H q)) (p n : ℤ) :
    Function.Bijective (D.proj.page D.proj_mem 1 p n) := by
  by_cases h : n = p
  · subst h
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro e he
      obtain ⟨x, rfl⟩ := cl_surj e
      have h1 := (step_B _ _).1 ((cl_zero _).1 he)
      refine (D.firstIso (add_zero n)).injective (Eq.trans ?_ (map_zero _).symm)
      exact (cl_zero _).2 ((Submodule.Quotient.mk_eq_zero _).1 h1)
    · intro e
      obtain ⟨⟨b, hb⟩, rfl⟩ := cl_surj e
      obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ b
      have := h0 n (0 + 1) (by omega)
      obtain ⟨e, he⟩ := (D.firstIso (add_zero n)).surjective
        (cl ⟨c, LinearMap.mem_ker.2 (Subsingleton.elim _ _)⟩)
      obtain ⟨x, rfl⟩ := cl_surj e
      refine ⟨cl x, congrArg cl (Subtype.ext ?_)⟩
      exact (Submodule.Quotient.eq _).2 ((cl_eq _ _).1 he)
  · have := step_page D.cokCx h
    have := hH p (n - p) (by omega)
    have := (D.firstIso (show p + (n - p) = n by omega)).toEquiv.subsingleton
    exact ⟨Function.injective_of_subsingleton _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩

/-- `mod.spectral.double.proof`, all four parts. -/
theorem double (hD : D.FiniteDiagonals) :
    -- (a)
    (D.columns.Bounded ∧
      (∀ p q, ∃ e : D.columns.Page 1 p (p + q) ≃ₗ[R] (D.col p).H q, ∀ x, ∃ h, e (cl x) =
        (cl (⟨(x.1 : ∀ p q, C p q) p q, h⟩ : LinearMap.ker (D.d₂ p q (q + 1))) : (D.col p).H q)) ∧
      (∀ p q, Nonempty (D.columns.Page 2 p (p + q) ≃ₗ[R] (D.colH q).H p)) ∧
      ∀ p q, ∃ r₀, ∀ r, r₀ ≤ r →
        Nonempty (D.columns.Page r p (p + q) ≃ₗ[R] D.columns.GrH p (p + q))) ∧
    -- (b)
    (D.rows.Bounded ∧
      (∀ p q, Nonempty (D.rows.Page 2 p (p + q) ≃ₗ[R] (D.swap.colH q).H p)) ∧
      ∀ p q, ∃ r₀, ∀ r, r₀ ≤ r →
        Nonempty (D.rows.Page r p (p + q) ≃ₗ[R] D.rows.GrH p (p + q))) ∧
    -- (c)
    ((∀ p q, q < 0 → Subsingleton (C p q)) → (∀ p q, q ≠ 0 → Subsingleton ((D.col p).H q)) →
      ∀ n, Function.Bijective (D.incl.H n)) ∧
    -- (d)
    ((∀ p q, 0 < q → Subsingleton (C p q)) → (∀ p q, q ≠ 0 → Subsingleton ((D.col p).H q)) →
      ∀ n, Function.Bijective (D.proj.H n)) := by
  have lim {Φ : Filt D.tot} (h : Φ.Bounded) (p q : ℤ) : ∃ r₀, ∀ r, r₀ ≤ r →
      Nonempty (Φ.Page r p (p + q) ≃ₗ[R] Φ.GrH p (p + q)) := by
    obtain ⟨r₀, -, hr⟩ := exists_arrived h p (p + q)
    exact ⟨r₀, fun r h => ⟨limit (hr r h)⟩⟩
  exact ⟨⟨D.columns_bounded hD, fun p q => ⟨D.firstIso rfl, D.firstIso_cl rfl⟩,
      fun p q => ⟨D.secondIso rfl⟩, lim (D.columns_bounded hD)⟩,
    ⟨D.rows_bounded hD, fun p q => ⟨D.rowsSecondIso rfl⟩, lim (D.rows_bounded hD)⟩,
    fun h0 hH => D.incl.H_bij D.incl_mem (step_bounded _) (D.columns_bounded hD)
      (D.incl_page h0 hH),
    fun h0 hH => D.proj.H_bij D.proj_mem (D.columns_bounded hD) (step_bounded _)
      (D.proj_page h0 hH)⟩

end DC
end Arche.Lessons.Spectral.DoubleComplex

