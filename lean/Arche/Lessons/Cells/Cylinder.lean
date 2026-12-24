import Arche.Lessons.Cells.CubeSphere

/-! `top.cells.complex`: the product of a cell complex with `[0,1]` is a cell complex with the cells
`e×{0}`, `e×{1}` and `e×(0,1)`. -/

set_option autoImplicit false

namespace Arche.Lessons.Cells.Cylinder
open Set Metric Topology ContinuousMap CubeSphere
open Arche.Lessons.Cells.Complex
open scoped unitInterval
universe u v
variable {P : Type u} [TopologicalSpace P]

/-- The cells `e×{0}`, `e×{1}` (`false`, `true`) and `e×(0,1)`. -/
inductive PCell (C : CW.{u, v} P) : ℕ → Type v
  | edge {n : ℕ} (e : C.Cell n) (t : Bool) : PCell C n
  | mid {n : ℕ} (e : C.Cell n) : PCell C (n + 1)

/-- The two ends of the interval. -/
def fin (t : Bool) : I := if t then 1 else 0
lemma fin_or (t : Bool) : fin t = 0 ∨ fin t = 1 := by cases t <;> simp [fin]
lemma exists_fin {t : I} (h : t = 0 ∨ t = 1) : ∃ b, fin b = t := by
  rcases h with rfl | rfl; exacts [⟨false, rfl⟩, ⟨true, rfl⟩]

noncomputable def θ (n : ℕ) : (D n × I) ≃ₜ D (n + 1) := (cylinder_ball n).choose
lemma θ_border {n : ℕ} (p : D n × I) : ‖(θ n p).1‖ = 1 ↔ (‖p.1.1‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1) :=
  (cylinder_ball n).choose_spec p
lemma θ_inner {n : ℕ} (p : D n × I) : ‖(θ n p).1‖ < 1 ↔ (‖p.1.1‖ < 1 ∧ ¬ (p.2 = 0 ∨ p.2 = 1)) := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, Ne, θ_border]
  simp [D_le, not_or]

variable (C : CW.{u, v} P)

/-- The characteristic map of `e`, times the interval. -/
def times {n : ℕ} (e : C.Cell n) : C(D n × I, P × I) := (C.Φ e).prodMap (.id I)

noncomputable def Ψ : ∀ {n : ℕ}, PCell C n → C(D n, P × I)
  | _, .edge e t => (C.Φ e).prodMk (.const _ (fin t))
  | _, .mid (n := n) e => (times C e).comp ⟨(θ n).symm, (θ n).symm.continuous⟩

lemma Ψ_mid {n : ℕ} (e : C.Cell n) (p : D n × I) : Ψ C (.mid e) (θ n p) = (C.Φ e p.1, p.2) := by
  change times C e ((θ n).symm (θ n p)) = _
  rw [Homeomorph.symm_apply_apply]; rfl

/-- The union of the open cells of dimension `< n`. -/
def low (n : ℕ) : Set (P × I) :=
  {x | ∃ c : (Σ n, PCell C n), c.1 < n ∧ ∃ w : D c.1, ‖w.1‖ < 1 ∧ Ψ C c.2 w = x}

variable {C}
lemma low_edge {n : ℕ} {x : P} {t : I} (hx : x ∈ C.sk n) (ht : t = 0 ∨ t = 1) : (x, t) ∈ low C n := by
  obtain ⟨c, hc, w, hw, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := exists_fin ht
  exact ⟨⟨c.1, .edge c.2 b⟩, hc, w, hw, rfl⟩

lemma low_mid {n : ℕ} {x : P} {t : I} (hx : x ∈ C.sk n) : (x, t) ∈ low C (n + 1) := by
  by_cases ht : t = 0 ∨ t = 1
  · exact low_edge (C.sk_mono n.le_succ hx) ht
  · obtain ⟨c, hc, w, hw, rfl⟩ := hx
    exact ⟨⟨c.1 + 1, .mid c.2⟩, Nat.succ_lt_succ hc, θ _ (w, t), (θ_inner _).mpr ⟨hw, ht⟩, Ψ_mid C _ _⟩

lemma of_low {n : ℕ} {x : P} {t : I} (h : (x, t) ∈ low C n) :
    (x ∈ C.sk n ∧ (t = 0 ∨ t = 1)) ∨ ∃ k, k + 1 = n ∧ x ∈ C.sk k := by
  obtain ⟨⟨m, c⟩, hc, w, hw, e⟩ := h
  cases c with
  | edge e' b =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .inl ⟨⟨⟨m, e'⟩, hc, w, hw, rfl⟩, fin_or b⟩
  | @mid m e' =>
    obtain ⟨p, rfl⟩ := (θ m).surjective w
    have e := (Ψ_mid C e' p).symm.trans e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have hc : m + 1 < n := hc
    exact .inr ⟨n - 1, by omega, ⟨m, e'⟩, by change m < n - 1; omega, p.1, ((θ_inner p).mp hw).1, rfl⟩

/-- Products of the characteristic maps decide which sets are closed. -/
theorem closed_product (J : Set (Σ n, C.Cell n)) (Z : Set P) (hZ : IsClosed Z)
    (sub : ∀ c ∈ J, ∀ z, C.Φ c.2 z ∈ Z) (cov : ∀ x ∈ Z, ∃ c ∈ J, ∃ z, C.Φ c.2 z = x)
    (test : ∀ A ⊆ Z, (∀ c ∈ J, IsClosed (C.Φ c.2 ⁻¹' A)) → IsClosed A)
    (B : Set (P × I)) (hB : ∀ x ∈ B, x.1 ∈ Z) (h : ∀ c ∈ J, IsClosed (times C c.2 ⁻¹' B)) : IsClosed B := by
  let π : (Σ c : J, D c.1.1) → Z := fun x => ⟨C.Φ x.1.1.2 x.2, sub _ x.1.2 _⟩
  have cπ : Continuous π := continuous_sigma fun c => by
    change Continuous fun z => (⟨C.Φ c.1.2 z, _⟩ : Z)
    fun_prop
  have hπ : IsQuotientMap π := by
    refine isQuotientMap_iff_isClosed.mpr ⟨fun x => ?_, fun A => ⟨fun h => h.preimage cπ, fun h => ?_⟩⟩
    · obtain ⟨c, hc, z, hz⟩ := cov x.1 x.2
      exact ⟨⟨⟨c, hc⟩, z⟩, Subtype.ext hz⟩
    · have : IsClosed (Subtype.val '' A) := by
        refine test _ (by rintro _ ⟨x, _, rfl⟩; exact x.2) fun c hc => ?_
        convert isClosed_sigma_iff.mp h ⟨c, hc⟩ using 1
        ext z
        constructor
        · rintro ⟨x, hx, e⟩
          have : x = π ⟨⟨c, hc⟩, z⟩ := Subtype.ext e
          rw [this] at hx; exact hx
        · exact fun hz => ⟨_, hz, rfl⟩
      convert this.preimage continuous_subtypeVal using 1
      exact (preimage_image_eq _ Subtype.val_injective).symm
  let B' : Set (Z × I) := {x | (x.1.1, x.2) ∈ B}
  have cB' : IsClosed B' := by
    rw [← isOpen_compl_iff]
    refine continuous_Prop.mp (hπ.continuous_lift_prod_left (g := fun x => x ∉ B') ?_)
    have : (fun p : (Σ c : J, D c.1.1) × I => (π p.1, p.2) ∉ B') ∘ Homeomorph.sigmaProdDistrib.symm =
        fun p : (Σ c : J, D c.1.1 × I) => times C p.1.1.2 p.2 ∉ B := by
      ext ⟨c, z, t⟩; rfl
    rw [← Homeomorph.comp_continuous_iff' Homeomorph.sigmaProdDistrib.symm, this]
    exact continuous_sigma fun c => continuous_Prop.mpr (h c.1 c.2).isOpen_compl
  have emb : IsClosedEmbedding (Prod.map Subtype.val id : Z × I → P × I) :=
    hZ.isClosedEmbedding_subtypeVal.prodMap .id
  convert emb.isClosedMap _ cB' using 1
  ext ⟨x, t⟩
  constructor
  · exact fun hx => ⟨(⟨x, hB _ hx⟩, t), hx, rfl⟩
  · rintro ⟨y, hy, e⟩
    rw [← e]; exact hy

/-- The case of a skeleton. -/
theorem closed_product_sk (m : ℕ) (B : Set (P × I)) (hB : ∀ x ∈ B, x.1 ∈ C.sk m)
    (h : ∀ k < m, ∀ e : C.Cell k, IsClosed (times C e ⁻¹' B)) : IsClosed B :=
  closed_product {c | c.1 < m} (C.sk m) (C.closed_sk m) (fun c hc z => C.sk_mono hc (C.Φ_sk c.2 z))
    (fun _ hx => ⟨_, C.mem_sk.mp hx, _, C.Φ_coord _⟩)
    (fun A hA h => C.closed_attach m A (fun _ hx => hA hx) fun k hk e => h ⟨k, e⟩ hk) B hB
    fun c hc => h c.1 hc c.2

theorem closed_attach (n : ℕ) (A : Set (P × I)) (hA : A ⊆ low C n)
    (h : ∀ m < n, ∀ e : PCell C m, IsClosed (Ψ C e ⁻¹' A)) : IsClosed A := by
  have key : ∀ k ≤ n, IsClosed (A ∩ {x | x.1 ∈ C.sk k}) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      refine closed_product_sk k _ (fun x hx => hx.2) fun j hj e => ?_
      have eq : times C e ⁻¹' (A ∩ {x | x.1 ∈ C.sk k}) = times C e ⁻¹' A := by
        ext p; exact and_iff_left (C.sk_mono hj (C.Φ_sk e p.1))
      rw [eq]
      rcases (show j + 1 ≤ n by omega).lt_or_eq with hn | hn
      · convert (h (j + 1) hn (.mid e)).preimage (θ j).continuous using 1
        ext p
        change _ ↔ Ψ C (.mid e) (θ j p) ∈ A
        rw [Ψ_mid]; rfl
      · have c0 := ((ih j hj (by omega)).preimage (times C e).continuous).inter
          (isClosed_eq (f := fun p : D j × I => ‖p.1.1‖) (g := fun _ => 1) (by fun_prop) continuous_const)
        have cb : ∀ b, IsClosed {p : D j × I | (C.Φ e p.1, fin b) ∈ A ∧ p.2 = fin b} := fun b =>
          ((h j (by omega) (.edge e b)).preimage continuous_fst).inter
            (isClosed_eq continuous_snd continuous_const)
        convert (c0.union (cb false)).union (cb true) using 1
        ext ⟨z, t⟩
        constructor
        · intro hz
          have hz : (C.Φ e z, t) ∈ A := hz
          have ends : t = 0 ∨ t = 1 → ((C.Φ e z, fin false) ∈ A ∧ t = fin false) ∨
              ((C.Φ e z, fin true) ∈ A ∧ t = fin true) := fun ht => by
            obtain ⟨b, rfl⟩ := exists_fin ht
            cases b
            · exact Or.inl ⟨hz, rfl⟩
            · exact Or.inr ⟨hz, rfl⟩
          rcases of_low (hA hz) with ⟨_, ht⟩ | ⟨k', hk', hx⟩
          · exact (ends ht).elim (fun h => .inl (.inr h)) .inr
          · obtain rfl : k' = j := by omega
            refine Or.inl (Or.inl ⟨⟨hz, hx⟩, (D_le z).lt_or_eq.resolve_left fun hlt => ?_⟩)
            have := C.mem_sk.mp hx
            rw [C.cell_eq e z hlt] at this
            exact lt_irrefl _ this
        · rintro ((hz | ⟨hz, ht⟩) | ⟨hz, ht⟩)
          · exact hz.1.1
          · have ht : t = _ := ht
            subst ht; exact hz
          · have ht : t = _ := ht
            subst ht; exact hz
  convert key n le_rfl using 1
  refine (inter_eq_left.mpr fun x hx => ?_).symm
  rcases of_low (hA hx) with ⟨h', _⟩ | ⟨k, rfl, h'⟩
  · exact h'
  · exact C.sk_mono k.le_succ h'

theorem closed_union (A : Set (P × I)) (h : ∀ n, IsClosed (A ∩ low C n)) : IsClosed A := by
  refine closed_product (C := C) univ univ isClosed_univ (fun _ _ _ => mem_univ _)
    (fun x _ => ⟨_, mem_univ _, _, C.Φ_coord x⟩)
    (fun A _ h => (C.closed_iff A).mpr fun n e => h ⟨n, e⟩ (mem_univ _)) A (fun _ _ => mem_univ _) ?_
  rintro ⟨n, e⟩ -
  convert (h (n + 2)).preimage (times C e).continuous using 1
  ext p
  exact (and_iff_left (low_mid (C.Φ_sk e p.1))).symm

variable (C) in
/-- `P × [0,1]` as a cell complex. -/
noncomputable def prod : CW.{u, v} (P × I) where
  Cell := PCell C
  Φ := Ψ C
  cover := by
    rintro ⟨x, t⟩
    obtain ⟨c, _, w, hw, e⟩ := low_mid (t := t) (C.mem_sk.mpr (Nat.lt_succ_self _) : x ∈ C.sk _)
    exact ⟨c, w, hw, e⟩
  inj := by
    rintro ⟨_, c⟩ ⟨_, c'⟩ z z' hz hz' h
    cases c with
    | edge e t =>
      cases c' with
      | edge e' t' =>
        obtain ⟨h1, h3⟩ := Prod.mk.inj h
        have h2 : t = t' := by
          have h2 : fin t = fin t' := h3
          clear h3
          cases t <;> cases t' <;> simp_all [fin]
        have := C.inj ⟨_, e⟩ ⟨_, e'⟩ z z' hz hz' h1
        clear h3
        cases this; subst h2; rfl
      | mid e' =>
        obtain ⟨p, rfl⟩ := (θ _).surjective z'
        obtain ⟨_, h2⟩ := Prod.mk.inj (h.trans (Ψ_mid C e' p))
        exact absurd (h2 ▸ fin_or t) ((θ_inner p).mp hz').2
    | mid e =>
      obtain ⟨p, rfl⟩ := (θ _).surjective z
      cases c' with
      | edge e' t' =>
        obtain ⟨_, h2⟩ := Prod.mk.inj ((Ψ_mid C e p).symm.trans h)
        exact absurd (h2 ▸ fin_or t') ((θ_inner p).mp hz).2
      | mid e' =>
        obtain ⟨p', rfl⟩ := (θ _).surjective z'
        obtain ⟨h1, h3⟩ := Prod.mk.inj ((Ψ_mid C e p).symm.trans (h.trans (Ψ_mid C e' p')))
        obtain ⟨a, t⟩ := p
        obtain ⟨a', t'⟩ := p'
        have := C.inj ⟨_, e⟩ ⟨_, e'⟩ a a' ((θ_inner _).mp hz).1 ((θ_inner _).mp hz').1 h1
        have h2 : t = t' := h3
        clear h3
        cases this; subst h2; rfl
  border := by
    intro n c z hz
    cases c with
    | edge e t => exact low_edge (C.border_sk e z hz) (fin_or t)
    | @mid n e =>
      obtain ⟨p, rfl⟩ := (θ _).surjective z
      have : (C.Φ e p.1, p.2) ∈ low C (n + 1) := by
        rcases (θ_border p).mp hz with h | h
        · exact low_mid (C.border_sk e _ h)
        · exact low_edge (C.Φ_sk e _) h
      rw [Ψ_mid]; exact this
  closed_attach n A hA h := closed_attach n A hA h
  closed_union A h := closed_union A h

variable (C) in
/-- The subcomplex `P × {0,1}`. -/
def ends : (prod C).Sub where
  cells := {c | ∃ (n : ℕ) (e : C.Cell n) (t : Bool), c = ⟨n, .edge e t⟩}
  closure := by
    rintro _ ⟨n, e, t, rfl⟩ z
    refine ⟨_, (C.cell (C.Φ e z)).2, t, ?_⟩
    have := (prod C).cell_eq (n := (C.cell (C.Φ e z)).1) (.edge (C.cell (C.Φ e z)).2 t)
      (C.coord (C.Φ e z)) (C.coord_lt _)
    rw [← this]
    refine congrArg _ (Prod.ext (C.Φ_coord _).symm rfl)

lemma mem_ends {x : P} {t : I} : (x, t) ∈ (ends C).carrier ↔ t = 0 ∨ t = 1 := by
  constructor
  · rintro ⟨n, e, b, h⟩
    have h1 := (prod C).Φ_coord (x, t)
    generalize (prod C).coord (x, t) = z at h1
    revert z
    rw [h]
    intro z h1
    obtain ⟨_, rfl⟩ := Prod.mk.inj h1
    exact fin_or b
  · intro h
    obtain ⟨b, rfl⟩ := exists_fin h
    refine ⟨(C.cell x).1, (C.cell x).2, b, ?_⟩
    have := (prod C).cell_eq (n := (C.cell x).1) (.edge (C.cell x).2 b) (C.coord x) (C.coord_lt x)
    rw [← this]
    exact congrArg _ (Prod.ext (C.Φ_coord _).symm rfl)
end Arche.Lessons.Cells.Cylinder
