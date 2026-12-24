import Arche.Lessons.ModelsOfSetTheory.Shared
import TauCeti.ModelTheory.SetTheory.Function
import Mathlib.SetTheory.Ordinal.Arithmetic

/-! Counting inside a transitive set `M` in which the axioms of ZFC are true: a cardinal number of
`M` that is larger than `ω` is not a union of fewer sets that are countable in `M`. -/

namespace Arche.Lessons.ModelsOfSetTheory.Counting

open ZFSet FirstOrder Language Structure Order

universe u

variable {M : ZFSet.{u}} {α : Type*}

/-- `κ` is a cardinal number in `N`: an ordinal in `N` such that no function in `N` maps a smaller
ordinal onto `κ`. -/
def CardIn (N κ : ZFSet.{u}) : Prop :=
  κ ∈ N ∧ κ.IsOrdinal ∧ ∀ l ∈ κ, ∀ f ∈ N, ¬ IsSurjFunc l κ f

/-- The walk `(0,0), (0,1), (1,0), (0,2), (1,1), (2,0), …` through all pairs of numbers. -/
def walk : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 => match walk n with
    | (m, 0) => (0, m + 1)
    | (m, k + 1) => (m + 1, k)

lemma walk_surj (m n : ℕ) : ∃ k, walk k = (m, n) := by
  have h : ∀ s, (∃ k, walk k = (0, s)) → ∀ m ≤ s, ∃ k, walk k = (m, s - m) := by
    rintro s hs m
    induction m with
    | zero => exact fun _ ↦ hs
    | succ m ih =>
      intro hm
      obtain ⟨k, hk⟩ := ih (by omega)
      refine ⟨k + 1, ?_⟩
      obtain ⟨t, ht⟩ : ∃ t, s - m = t + 1 := ⟨s - m - 1, by omega⟩
      rw [walk, hk, ht]
      simp only [Prod.mk.injEq, true_and]; omega
  have h0 : ∀ s, ∃ k, walk k = (0, s) := by
    intro s
    induction s with
    | zero => exact ⟨0, rfl⟩
    | succ s ih =>
      obtain ⟨k, hk⟩ := h s ih s le_rfl
      exact ⟨k + 1, by rw [walk, hk, Nat.sub_self]⟩
  obtain ⟨k, hk⟩ := h (m + n) (h0 _) m (by omega)
  exact ⟨k, by rw [hk]; congr 1; omega⟩

/-- An ordinal is in exactly one way `δ + m` with a natural number `m` and `δ` not a successor. -/
lemma split (β : Ordinal.{u}) : ∃ (δ : Ordinal.{u}) (m : ℕ), IsSuccPrelimit δ ∧ β = δ + m := by
  obtain ⟨m, hm⟩ := Ordinal.lt_omega0.1 (Ordinal.mod_lt β Ordinal.omega0_ne_zero)
  exact ⟨_, m, Ordinal.isSuccPrelimit_iff_omega0_dvd.2 (dvd_mul_right _ (β / Ordinal.omega0)),
    by rw [← hm, Ordinal.div_add_mod]⟩

lemma split_unique {δ ε : Ordinal.{u}} (hδ : IsSuccPrelimit δ) (hε : IsSuccPrelimit ε) :
    ∀ m n : ℕ, δ + m = ε + n → δ = ε ∧ m = n := by
  have h : ∀ {δ ε : Ordinal.{u}}, IsSuccPrelimit δ → ∀ n : ℕ, δ ≠ ε + (n + 1 : ℕ) := by
    intro δ ε hδ n h
    rw [Nat.cast_succ, ← add_assoc] at h
    exact (hδ.add_one_lt (h ▸ lt_add_one (ε + n))).ne h.symm
  intro m
  induction m with
  | zero =>
    intro n e
    cases n with
    | zero => simpa using e
    | succ n => exact absurd (by simpa using e) (h hδ n)
  | succ m ih =>
    intro n e
    cases n with
    | zero => exact absurd (by simpa using e.symm) (h hε m)
    | succ n =>
      rw [Nat.cast_succ, Nat.cast_succ, ← add_assoc, ← add_assoc] at e
      obtain ⟨h1, h2⟩ := ih n (Order.succ_injective e)
      exact ⟨h1, by rw [h2]⟩

section
variable [Fact M.IsTransitive] [M ⊨ Theory.zf]

lemma suc_ord {x : M} {o : Ordinal.{u}} (h : x.1 = o.toZFSet) : (suc x).1 = (o + 1).toZFSet := by
  rw [Ordinal.toZFSet_add_one, ← h]; rfl

/-- The ordinal `d + n` in `M`. -/
noncomputable def addNat (d : M) (n : ℕ) : M := suc^[n] d

lemma addNat_val {d : M} {δ : Ordinal.{u}} (h : d.1 = δ.toZFSet) (n : ℕ) :
    (addNat d n).1 = (δ + n).toZFSet := by
  induction n with
  | zero => simpa [addNat] using h
  | succ n ih =>
    rw [addNat, Function.iterate_succ_apply', Nat.cast_succ, ← add_assoc]
    exact suc_ord ih

lemma num_val (n : ℕ) : (num n : M).1 = (n : Ordinal.{u}).toZFSet := by
  induction n with
  | zero => simp [num]
  | succ n ih => rw [Nat.cast_succ]; exact suc_ord ih

lemma num_inj {m n : ℕ} (h : (num m : M) = num n) : m = n := by
  have := congrArg Subtype.val h
  rw [num_val, num_val] at this
  exact Nat.cast_injective (Ordinal.toZFSet_injective this)

/-- `M` contains `ω`. -/
lemma omega_mem : Ordinal.omega0.{u}.toZFSet ∈ M := by
  obtain ⟨x, ⟨e, he, he0⟩, h⟩ := set.realize_infinity.1
    (Theory.realize_sentence_of_mem (M := M) Theory.zf (φ := set.infinity) (by simp))
  have hx : ∀ n, (num n : M).1 ∈ x.1 := by
    intro n
    induction n with
    | zero =>
      have : (zero : M) = e := Subtype.ext (by
        rw [zero_val]; exact ((eq_empty _).2 fun y hy ↦ he0 (el hy) hy).symm)
      exact (congrArg Subtype.val this : (zero : M).1 = e.1) ▸ he
    | succ n ih =>
      obtain ⟨s, hs, h'⟩ := h (num n) ih
      have : suc (num n) = s := ext_iff'.2 fun t ↦ by rw [mem_suc, or_comm]; exact (h' t).symm
      exact (congrArg Subtype.val this) ▸ hs
  refine (tr.toZFSet_mem_iff _).2 (lt_of_le_of_lt ?_ (rank_lt_of_mem x.2))
  refine Ordinal.omega0_le.2 fun n ↦ ?_
  have := rank_lt_of_mem (hx n)
  rw [num_val, Ordinal.rank_toZFSet] at this
  exact this.le

/-- The set `ω` in `M`. -/
noncomputable def om : M := ⟨_, omega_mem⟩

lemma mem_om {x : M} : x.1 ∈ (om : M).1 ↔ ∃ n, x = num n := by
  constructor
  · intro h
    obtain ⟨a, ha, h⟩ := Ordinal.mem_toZFSet_iff.1 h
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 ha
    exact ⟨n, Subtype.ext (by rw [num_val, h])⟩
  · rintro ⟨n, rfl⟩
    exact Ordinal.mem_toZFSet_iff.2 ⟨n, Ordinal.natCast_lt_omega0 n, (num_val n).symm⟩

/-- `d` is an ordinal that is not a successor. -/
def Lim0 (d : M) : Prop :=
  (∀ a : M, a.1 ∈ d.1 → ∀ b : M, b.1 ∈ a.1 → b.1 ∈ d.1 ∧ ∀ c : M, c.1 ∈ b.1 → c.1 ∈ a.1) ∧
    ∀ a : M, a.1 ∈ d.1 → ∃ b : M, b.1 ∈ d.1 ∧ a.1 ∈ b.1

omit [M ⊨ Theory.zf] in
lemma lim0_iff {d : M} : Lim0 d ↔ ∃ δ : Ordinal.{u}, IsSuccPrelimit δ ∧ d.1 = δ.toZFSet := by
  constructor
  · rintro ⟨h1, h2⟩
    have hd : d.1.IsOrdinal := isOrdinal_iff_forall_mem_isTransitive.2
      ⟨fun a ha b hb ↦ (h1 (el ha) ha (el (y := el ha) hb) hb).1,
        fun a ha b hb c hc ↦ (h1 (el ha) ha (el (y := el ha) hb) hb).2
          (el (y := el (y := el ha) hb) hc) hc⟩
    refine ⟨rank d.1, isSuccPrelimit_iff_succ_lt.2 fun a ha ↦ ?_, hd.toZFSet_rank_eq.symm⟩
    have ha' : a.toZFSet ∈ d.1 := by
      rw [← hd.toZFSet_rank_eq]; exact Ordinal.toZFSet_mem_toZFSet_iff.2 ha
    obtain ⟨b, hb, hab⟩ := h2 (el ha') ha'
    have h3 := rank_lt_of_mem hab
    rw [show (el ha').1 = a.toZFSet from rfl, Ordinal.rank_toZFSet] at h3
    exact (succ_le_of_lt h3).trans_lt (rank_lt_of_mem hb)
  · rintro ⟨δ, hδ, h⟩
    have hd : d.1.IsOrdinal := h ▸ isOrdinal_toZFSet δ
    refine ⟨fun a ha b hb ↦ ⟨hd.mem_trans hb ha, fun c hc ↦ (hd.mem ha).mem_trans hc hb⟩,
      fun a ha ↦ ?_⟩
    obtain ⟨o, ho, ha'⟩ := Ordinal.mem_toZFSet_iff.1 (h ▸ ha)
    have : (o + 1).toZFSet ∈ d.1 := h ▸ Ordinal.toZFSet_mem_toZFSet_iff.2 (hδ.add_one_lt ho)
    exact ⟨el this, this, by
      rw [← ha']; exact Ordinal.toZFSet_mem_toZFSet_iff.2 (lt_add_one o)⟩

/-- One step of the walk through the pairs of numbers. -/
def Step (x y : M) : Prop := ∃ m n : M, x = pr m n ∧
  ((n = zero ∧ y = pr zero (suc m)) ∨ ∃ k, n = suc k ∧ y = pr (suc m) k)

lemma walk_step {k x : M} : Walk Step (pr zero zero) k x ↔
    ∃ n, k = num n ∧ x = pr (num (walk n).1) (num (walk n).2) := by
  refine walk_iff (fun n ↦ pr (num (walk n).1) (num (walk n).2)) rfl fun n y ↦ ?_
  have hw : walk (n + 1) = match walk n with
    | (m, 0) => (0, m + 1)
    | (m, k + 1) => (m + 1, k) := rfl
  rw [hw]
  rcases walk n with ⟨m, _ | k⟩
  · constructor
    · rintro ⟨a, b, h, ⟨rfl, rfl⟩ | ⟨c, rfl, -⟩⟩
      · rw [← (pr_inj.1 h).1]; rfl
      · exact absurd (pr_inj.1 h).2.symm (suc_ne_zero c)
    · rintro rfl
      exact ⟨_, _, rfl, .inl ⟨rfl, rfl⟩⟩
  · constructor
    · rintro ⟨a, b, h, ⟨rfl, -⟩ | ⟨c, rfl, rfl⟩⟩
      · exact absurd (pr_inj.1 h).2 (suc_ne_zero _)
      · rw [← (pr_inj.1 h).1, ← suc_inj (pr_inj.1 h).2]; rfl
    · rintro rfl
      exact ⟨_, _, rfl, .inr ⟨_, rfl, rfl⟩⟩

lemma walk_suc {d k x : M} : Walk (fun a b ↦ b = suc a) d k x ↔
    ∃ n, k = num n ∧ x = addNat d n :=
  walk_iff (addNat d) rfl fun n y ↦ by rw [addNat, addNat, Function.iterate_succ_apply']

/-- The partial map `δ + k ↦ (δ + m, n)`, where `(m, n)` is the pair number `k` of the walk. It
maps every limit ordinal `l` onto `l × ω`. -/
def T (ξ β n : M) : Prop := ∃ d k m : M, Lim0 d ∧ Walk (fun a b ↦ b = suc a) d k ξ ∧
  Walk Step (pr zero zero) k (pr m n) ∧ Walk (fun a b ↦ b = suc a) d m β

lemma dfb_T {f g h : (α → M) → M} (hf : DfbF Set.univ f) (hg : DfbF Set.univ g)
    (hh : DfbF Set.univ h) : Dfb Set.univ fun v ↦ T (f v) (g v) (h v) := by
  refine Dfb.comp₃ (M := M) (p := T) ?_ hf hg hh
  have h1 : Dfb (Set.univ : Set M) fun v : Fin 2 → M ↦ v 1 = suc (v 0) := by dfb [DfbF.suc ?_]
  have h2 : Dfb (Set.univ : Set M) fun v : Fin 2 → M ↦ Step (v 0) (v 1) := by
    unfold Step
    dfb [DfbF.suc ?_, DfbF.const (Set.mem_univ zero)]
  unfold T Lim0
  dfb [dfb_Walk h1 ?_ ?_ ?_, dfb_Walk h2 ?_ ?_ ?_, DfbF.const (Set.mem_univ zero)]

lemma T_iff {ξ β n : M} : T ξ β n ↔ ∃ (δ : Ordinal.{u}) (k : ℕ), IsSuccPrelimit δ ∧
    ξ.1 = (δ + k).toZFSet ∧ β.1 = (δ + (walk k).1).toZFSet ∧ n = num (walk k).2 := by
  constructor
  · rintro ⟨d, k, m, hd, h1, h2, h3⟩
    obtain ⟨δ, hδ, hd⟩ := lim0_iff.1 hd
    obtain ⟨k, rfl, rfl⟩ := walk_suc.1 h1
    obtain ⟨k', h, h2⟩ := walk_step.1 h2
    obtain rfl := num_inj h
    obtain ⟨rfl, rfl⟩ := pr_inj.1 h2
    obtain ⟨m, h, rfl⟩ := walk_suc.1 h3
    obtain rfl := num_inj h
    exact ⟨δ, k, hδ, addNat_val hd _, addNat_val hd _, rfl⟩
  · rintro ⟨δ, k, hδ, h1, h2, rfl⟩
    have hd : δ.toZFSet ∈ M := by
      rw [tr.toZFSet_mem_iff]
      refine lt_of_le_of_lt ?_ (rank_lt_of_mem ξ.2)
      rw [h1, Ordinal.rank_toZFSet]
      exact le_self_add
    refine ⟨⟨_, hd⟩, num k, num (walk k).1, lim0_iff.2 ⟨δ, hδ, rfl⟩, walk_suc.2 ⟨k, rfl, ?_⟩,
      walk_step.2 ⟨k, rfl, rfl⟩, walk_suc.2 ⟨_, rfl, ?_⟩⟩
    · exact Subtype.ext (h1.trans (addNat_val rfl k).symm)
    · exact Subtype.ext (h2.trans (addNat_val rfl _).symm)

lemma T_unique {ξ β n β' n' : M} (h : T ξ β n) (h' : T ξ β' n') : β = β' ∧ n = n' := by
  obtain ⟨δ, k, hδ, h1, h2, rfl⟩ := T_iff.1 h
  obtain ⟨ε, j, hε, h3, h4, rfl⟩ := T_iff.1 h'
  obtain ⟨rfl, rfl⟩ := split_unique hδ hε k j (Ordinal.toZFSet_injective (h1.symm.trans h3))
  exact ⟨Subtype.ext (h2.trans h4.symm), rfl⟩

lemma limit_add {l δ : Ordinal.{u}} (hl : IsSuccPrelimit l) (h : δ < l) (n : ℕ) : δ + n < l := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [Nat.cast_succ, ← add_assoc]; exact hl.add_one_lt ih

lemma T_onto {l : M} {o : Ordinal.{u}} (hl : l.1 = o.toZFSet) (ho : IsSuccPrelimit o) {β : M}
    (hβ : β.1 ∈ l.1) (n : ℕ) : ∃ ξ : M, ξ.1 ∈ l.1 ∧ T ξ β (num n) := by
  obtain ⟨b, hb, h⟩ := Ordinal.mem_toZFSet_iff.1 (hl ▸ hβ)
  obtain ⟨δ, m, hδ, rfl⟩ := split b
  obtain ⟨k, hk⟩ := walk_surj m n
  have h1 : (δ + k).toZFSet ∈ l.1 := hl ▸ Ordinal.toZFSet_mem_toZFSet_iff.2
    (limit_add ho ((le_self_add).trans_lt hb) k)
  exact ⟨el h1, h1, T_iff.2 ⟨δ, k, hδ, rfl, by rw [hk, h], by rw [hk]⟩⟩

/-- No partial function that is definable over `M` maps a smaller ordinal onto a cardinal. -/
lemma no_onto {κ l : M} (hκ : CardIn M κ.1) (hl : l.1 ∈ κ.1) {R : M → M → Prop}
    (hR : Dfb Set.univ fun v : Fin 2 → M ↦ R (v 0) (v 1))
    (hu : ∀ ξ y y', R ξ y → R ξ y' → y = y')
    (ho : ∀ y : M, y.1 ∈ κ.1 → ∃ ξ : M, ξ.1 ∈ l.1 ∧ R ξ y) : False := by
  have h0 : (zero : M).1 ∈ κ.1 := by
    rw [zero_val, ← hκ.2.1.toZFSet_rank_eq, ← Ordinal.toZFSet_zero,
      Ordinal.toZFSet_mem_toZFSet_iff]
    exact (zero_le).trans_lt (rank_lt_of_mem hl)
  obtain ⟨f, hf⟩ := collect (p := fun w ↦ ∃ ξ y : M, w = pr ξ y ∧ ξ.1 ∈ l.1 ∧ y.1 ∈ κ.1 ∧
      (R ξ y ∨ ((¬ ∃ y' : M, y'.1 ∈ κ.1 ∧ R ξ y') ∧ y = zero)))
    (by dfb [hR.comp₂ ?_ ?_, DfbF.const (Set.mem_univ _)]) (pr (pr l κ) l) (by
      rintro w ⟨ξ, y, rfl, h1, h2, -⟩
      exact pr_rank (rank_lt_of_mem h1).le (rank_lt_of_mem h2).le)
  have hp : ∀ ξ y : M, (pr ξ y).1 ∈ f.1 ↔ ξ.1 ∈ l.1 ∧ y.1 ∈ κ.1 ∧
      (R ξ y ∨ ((¬ ∃ y' : M, y'.1 ∈ κ.1 ∧ R ξ y') ∧ y = zero)) := by
    intro ξ y
    rw [hf]
    constructor
    · rintro ⟨ξ', y', h, k⟩
      obtain ⟨rfl, rfl⟩ := pr_inj.1 h
      exact k
    · exact fun k ↦ ⟨ξ, y, rfl, k⟩
  refine hκ.2.2 l.1 hl f.1 f.2 ⟨⟨fun w hw ↦ ?_, fun ξ hξ ↦ ?_⟩, fun y hy ↦ ?_⟩
  · obtain ⟨ξ, y, h, h1, h2, -⟩ := (hf (el hw)).1 hw
    exact mem_prod.2 ⟨ξ.1, h1, y.1, h2, congrArg Subtype.val h⟩
  · by_cases h : ∃ y' : M, y'.1 ∈ κ.1 ∧ R (el hξ) y'
    · obtain ⟨y, hy, h'⟩ := h
      refine ⟨y.1, (hp (el hξ) y).2 ⟨hξ, hy, .inl h'⟩, fun z hz ↦ ?_⟩
      have hzM : z ∈ M := (comp_mem hz).2
      rcases ((hp (el hξ) ⟨z, hzM⟩).1 hz).2.2 with h2 | h2
      · exact congrArg Subtype.val (hu _ _ _ h2 h')
      · exact absurd ⟨y, hy, h'⟩ h2.1
    · refine ⟨(zero : M).1, (hp (el hξ) zero).2 ⟨hξ, h0, .inr ⟨h, rfl⟩⟩, fun z hz ↦ ?_⟩
      have hzM : z ∈ M := (comp_mem hz).2
      obtain ⟨-, h1, h2 | h2⟩ := (hp (el hξ) ⟨z, hzM⟩).1 hz
      · exact absurd ⟨_, h1, h2⟩ h
      · exact congrArg Subtype.val h2.2
  · obtain ⟨ξ, hξ, h⟩ := ho (el hy) hy
    exact ⟨ξ.1, (hp ξ (el hy)).2 ⟨hξ, hy, .inl h⟩⟩

/-- `g` is a set of pairs `(n, y)` with `n ∈ ω` and `y ∈ s`, a function on a part of `ω` with
image `s`. -/
def Onto (g s : M) : Prop := (∀ w : M, w.1 ∈ g.1 → ∃ n y : M, w = pr n y ∧ n.1 ∈ (om : M).1 ∧
    y.1 ∈ s.1) ∧
  (∀ n y y' : M, (pr n y).1 ∈ g.1 → (pr n y').1 ∈ g.1 → y = y') ∧
  ∀ y : M, y.1 ∈ s.1 → ∃ n : M, (pr n y).1 ∈ g.1

/-- `s` is countable in `M`: some function in `M` maps a part of `ω` onto `s`. -/
def CountableIn (s : M) : Prop := ∃ g, Onto g s

lemma dfb_Onto {f g : (α → M) → M} (hf : DfbF Set.univ f) (hg : DfbF Set.univ g) :
    Dfb Set.univ fun v ↦ Onto (f v) (g v) := by
  refine Dfb.comp₂ (M := M) (p := Onto) ?_ hf hg
  unfold Onto
  dfb [DfbF.const (Set.mem_univ om)]

/-- In `M` a cardinal number `κ` is not a union of `|l|` countable sets, if `l < κ` is an infinite
ordinal. Here `s` belongs to `β` if `F β s`. -/
theorem no_cover (hAC : M ⊨ wellOrdering) {κ l : M} (hκ : CardIn M κ.1) (hl : l.1 ∈ κ.1)
    (hω : (om : M).1 ⊆ l.1) {F : M → M → Prop}
    (hF : Dfb Set.univ fun v : Fin 2 → M ↦ F (v 0) (v 1))
    (hFu : ∀ β s s', F β s → F β s' → s = s')
    (hFc : ∀ β s, F β s → CountableIn s ∧ ∀ y : M, y.1 ∈ s.1 → y.1 ∈ κ.1)
    (hcov : ∀ y : M, y.1 ∈ κ.1 → ∃ β s : M, β.1 ∈ l.1 ∧ F β s ∧ y.1 ∈ s.1) : False := by
  -- choose a counting of each of the countable sets, by a well-order in `M`
  obtain ⟨W, hW⟩ := collect (p := fun g ↦ ∀ w : M, w.1 ∈ g.1 → ∃ n y : M, w = pr n y ∧
      n.1 ∈ (om : M).1 ∧ y.1 ∈ κ.1) (by dfb [DfbF.const (Set.mem_univ _)])
    (suc (pr (pr om κ) om)) (by
      intro g hg
      refine lt_of_le_of_lt (rank_le_iff.2 fun w hw ↦ ?_)
        (rank_lt_of_mem (mem_suc (t := pr (pr om κ) om).2 (.inl rfl)))
      obtain ⟨n, y, h, h1, h2⟩ := hg (el hw) hw
      rw [show w = (pr n y).1 from congrArg Subtype.val h]
      exact pr_rank (rank_lt_of_mem h1).le (rank_lt_of_mem h2).le)
  obtain ⟨r, ⟨hr1, hr2⟩, hr3⟩ := (realize_wellOrdering tr).1 hAC W
  let L : M → M → Prop := fun s g ↦ Onto g s ∧ ∀ g', Onto g' s → g' = g ∨ (pr g g').1 ∈ r.1
  have hL : ∀ β s, F β s → ∃ g, L s g := by
    intro β s hs
    obtain ⟨⟨g₀, hg₀⟩, hsκ⟩ := hFc β s hs
    have hOW : ∀ g, Onto g s → g.1 ∈ W.1 := fun g hg ↦ (hW g).2 fun w hw ↦ by
      obtain ⟨n, y, h, h1, h2⟩ := hg.1 w hw
      exact ⟨n, y, h, h1, hsκ y h2⟩
    obtain ⟨Z, hZ⟩ := separate (p := fun g ↦ Onto g s)
      (dfb_Onto (.proj _) (.const (Set.mem_univ s))) W
    obtain ⟨g, hg, h⟩ := hr3 Z ⟨g₀, (hZ g₀).2 ⟨hOW _ hg₀, hg₀⟩⟩ fun a ha ↦ ((hZ a).1 ha).1
    exact ⟨g, ((hZ g).1 hg).2, fun g' hg' ↦ h g' ((hZ g').2 ⟨hOW _ hg', hg'⟩)⟩
  have hLu : ∀ s g g', L s g → L s g' → g = g' := by
    intro s g g' h h'
    rcases h.2 g' h'.1 with e | h1
    · exact e.symm
    · rcases h'.2 g h.1 with e | h2
      · exact e
      · exact absurd (hr2 _ _ _ h1 h2) (hr1 g)
  -- the element number `n` of the set that belongs to `β`
  let E : M → M → M → Prop := fun β n y ↦ ∃ s g, F β s ∧ L s g ∧ (pr n y).1 ∈ g.1
  have hE : Dfb Set.univ fun v : Fin 3 → M ↦ E (v 0) (v 1) (v 2) := by
    dfb [hF.comp₂ ?_ ?_, dfb_Onto ?_ ?_, DfbF.const (Set.mem_univ _)]
  have hEu : ∀ β n y y', E β n y → E β n y' → y = y' := by
    rintro β n y y' ⟨s, g, h1, h2, h3⟩ ⟨s', g', h1', h2', h3'⟩
    obtain rfl := hFu _ _ _ h1 h1'
    obtain rfl := hLu _ _ _ h2 h2'
    exact h2.1.2.1 n y y' h3 h3'
  have hEo : ∀ y : M, y.1 ∈ κ.1 → ∃ (β : M) (n : ℕ), β.1 ∈ l.1 ∧ E β (num n) y := by
    intro y hy
    obtain ⟨β, s, hβ, hs, hys⟩ := hcov y hy
    obtain ⟨g, hg⟩ := hL β s hs
    obtain ⟨n, hn⟩ := hg.1.2.2 y hys
    obtain ⟨n', y', h, hn', -⟩ := hg.1.1 _ hn
    obtain ⟨m, rfl⟩ := mem_om.1 ((pr_inj.1 h).1 ▸ hn')
    exact ⟨β, m, hβ, s, g, hs, hg, hn⟩
  -- the ordinal `δ₀ + ω` lies above `l`
  have hlo : l.1.IsOrdinal := hκ.2.1.mem hl
  obtain ⟨δ, m, hδ, hlδ⟩ := split (rank l.1)
  have hl' : l.1 = (δ + m).toZFSet := by rw [← hlδ, hlo.toZFSet_rank_eq]
  have hκ' : κ.1 = (rank κ.1).toZFSet := hκ.2.1.toZFSet_rank_eq.symm
  have hωδ : Ordinal.omega0 ≤ δ := by
    by_contra h
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 (not_le.1 h)
    have h1 : Ordinal.omega0.{u} ≤ (k : Ordinal.{u}) + m :=
      Ordinal.toZFSet_subset_toZFSet_iff.1 (hl' ▸ hω)
    rw [← Nat.cast_add] at h1
    exact absurd (Ordinal.natCast_lt_omega0 _) (not_lt.2 h1)
  have hδκ : δ < rank κ.1 := lt_of_le_of_lt (by rw [hlδ]; exact le_self_add)
    (rank_lt_of_mem hl)
  have hlim : IsSuccPrelimit (δ + Ordinal.omega0) :=
    (Ordinal.isSuccLimit_add δ Ordinal.isSuccLimit_omega0).isSuccPrelimit
  have hmem : ∀ o < rank κ.1, o.toZFSet ∈ κ.1 := fun o ho ↦ by
    rw [hκ']; exact Ordinal.toZFSet_mem_toZFSet_iff.2 ho
  rcases lt_or_ge (δ + Ordinal.omega0) (rank κ.1) with hlt | hle
  · -- first case: `δ₀ + ω` is mapped onto `(δ₀ + ω) × ω`, and this onto `κ`
    have h1 := hmem _ hlt
    refine no_onto hκ (l := el h1) h1 (R := fun ξ y ↦ ∃ β n, T ξ β n ∧ E β n y)
      (by dfb [dfb_T ?_ ?_ ?_, hE.comp₃ ?_ ?_ ?_]) ?_ ?_
    · rintro ξ y y' ⟨β, n, h, h'⟩ ⟨β', n', k, k'⟩
      obtain ⟨rfl, rfl⟩ := T_unique h k
      exact hEu _ _ _ _ h' k'
    · intro y hy
      obtain ⟨β, n, hβ, h⟩ := hEo y hy
      have hβ' : β.1 ∈ (el h1).1 := by
        rw [hl'] at hβ
        exact Ordinal.toZFSet_subset_toZFSet_iff.2
          (add_le_add_right (Ordinal.natCast_lt_omega0 m).le δ) hβ
      obtain ⟨ξ, hξ, h'⟩ := T_onto (l := el h1) rfl hlim hβ' n
      exact ⟨ξ, hξ, β, num n, h', h⟩
  · -- second case: `δ₀` is mapped onto `δ₀ × ω`, and this onto `δ₀ + ω`
    have h1 := hmem _ hδκ
    let d : M := el h1
    refine no_onto hκ (l := d) h1 (R := fun ξ y ↦ ∃ β n, T ξ β n ∧ ((n = zero ∧ y = β) ∨
      (n = num 1 ∧ Walk (fun a b ↦ b = suc a) d β y))) ?_ ?_ ?_
    · have h2 : Dfb (Set.univ : Set M) fun v : Fin 2 → M ↦ v 1 = suc (v 0) := by
        dfb [DfbF.suc ?_]
      dfb [dfb_T ?_ ?_ ?_, dfb_Walk h2 ?_ ?_ ?_, DfbF.const (Set.mem_univ _)]
    · have h01 : (num 1 : M) ≠ zero := suc_ne_zero _
      rintro ξ y y' ⟨β, n, h, h'⟩ ⟨β', n', k, k'⟩
      obtain ⟨rfl, rfl⟩ := T_unique h k
      rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, h'⟩ <;> rcases k' with ⟨e, rfl⟩ | ⟨e, k'⟩
      · rfl
      · exact absurd e.symm h01
      · exact absurd e h01
      · obtain ⟨a, rfl, rfl⟩ := walk_suc.1 h'
        obtain ⟨b, e, rfl⟩ := walk_suc.1 k'
        rw [num_inj e]
    · intro y hy
      obtain ⟨o, ho, hoy⟩ := Ordinal.mem_toZFSet_iff.1 (hκ' ▸ hy)
      rcases lt_or_ge o δ with hoδ | hoδ
      · have hyd : y.1 ∈ d.1 := by
          rw [← hoy]; exact Ordinal.toZFSet_mem_toZFSet_iff.2 hoδ
        obtain ⟨ξ, hξ, h⟩ := T_onto (l := d) rfl hδ hyd 0
        exact ⟨ξ, hξ, y, zero, h, .inl ⟨rfl, rfl⟩⟩
      · obtain ⟨a, rfl⟩ := exists_add_of_le hoδ
        obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 (lt_of_add_lt_add_left (ho.trans_le hle))
        have hkd : (num k : M).1 ∈ d.1 := by
          rw [num_val]
          exact Ordinal.toZFSet_mem_toZFSet_iff.2 ((Ordinal.natCast_lt_omega0 k).trans_le hωδ)
        obtain ⟨ξ, hξ, h⟩ := T_onto (l := d) rfl hδ hkd 1
        exact ⟨ξ, hξ, num k, num 1, h, .inr ⟨rfl, walk_suc.2 ⟨k, rfl,
          Subtype.ext (by rw [← hoy, addNat_val (d := d) rfl])⟩⟩⟩

end
end Arche.Lessons.ModelsOfSetTheory.Counting
