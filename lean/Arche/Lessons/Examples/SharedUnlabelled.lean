import Arche.Lessons.Examples.Shared

/-!
# Structures without labels

Shared lemmas for `comb.species.eg-unlabelled-trees`: classes of structures under renaming, their
series, the series of a product, and the series of sets of structures, `comb.species.plethysm` (d).
The last formula is proved here by counting multisets of classes.
-/
namespace Arche.Lessons.Examples.SharedUnlabelled
open Shared Shared.Species
open scoped Classical Nat
noncomputable section

/-! ### Counting by size -/

/-- The series that counts the elements of `T` by their size. -/
def ser {T : Type} (s : T → ℕ) : PowerSeries ℚ := PowerSeries.mk fun n => (Nat.card {t // s t = n} : ℚ)

lemma ser_prod {T T' : Type} (s : T → ℕ) (s' : T' → ℕ) (h : ∀ n, Finite {t // s t = n})
    (h' : ∀ n, Finite {t // s' t = n}) : ser (fun p : T × T' => s p.1 + s' p.2) = ser s * ser s' := by
  ext n
  rw [PowerSeries.coeff_mul]
  simp only [ser, PowerSeries.coeff_mk]
  let e : {p : T × T' // s p.1 + s' p.2 = n} ≃ Σ q : {q // q ∈ Finset.HasAntidiagonal.antidiagonal n},
      {t // s t = q.1.1} × {t // s' t = q.1.2} :=
    { toFun := fun p => ⟨⟨(s p.1.1, s' p.1.2), by simpa using p.2⟩, ⟨p.1.1, rfl⟩, ⟨p.1.2, rfl⟩⟩
      invFun := fun q => ⟨(q.2.1.1, q.2.2.1), by
        have h : q.1.1.1 + q.1.1.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp q.1.2
        change s q.2.1.1 + s' q.2.2.1 = n
        rw [q.2.1.2, q.2.2.2, h]⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨⟨a, b⟩, hq⟩, ⟨t, ht⟩, ⟨t', ht'⟩⟩
        dsimp only at ht ht'
        subst ht ht'
        rfl }
  rw [Nat.card_congr e, Nat.card_sigma, Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal n)
    (fun q => Nat.card ({t // s t = q.1} × {t // s' t = q.2}))]
  push_cast [Nat.card_prod]
  rfl

/-! ### Classes of structures -/
variable (F G : Species) {U V : Type} [Finite U] [Finite V]

/-- Two structures on `{1, …, n}` are the same without labels if a transport sends one to the other. -/
def orb (n : ℕ) : Setoid (F.S (Fin n)) where
  r a b := ∃ σ : Equiv.Perm (Fin n), F.map σ a = b
  iseqv :=
    { refl := fun a => ⟨Equiv.refl _, F.map_id a⟩
      symm := by
        rintro a b ⟨σ, rfl⟩
        exact ⟨σ.symm, (F.tr σ).symm_apply_apply a⟩
      trans := by
        rintro a b c ⟨σ, rfl⟩ ⟨τ, rfl⟩
        exact ⟨σ.trans τ, F.map_comp σ τ a⟩ }

/-- The series `F̃(x)` of the unlabelled structures. -/
def ut : PowerSeries ℚ := PowerSeries.mk fun n => (Nat.card (Quotient (orb F n)) : ℚ)

/-- All unlabelled structures. -/
abbrev Ty := Σ n, Quotient (orb F n)

variable {F G}
/-- The unlabelled structure of a structure on any finite set. -/
def cl (a : F.S U) : Ty F := ⟨Nat.card U, Quotient.mk _ (F.map (Finite.equivFin U) a)⟩

lemma cl_of {n : ℕ} (e : U ≃ Fin n) (a : F.S U) : cl a = ⟨n, Quotient.mk _ (F.map e a)⟩ := by
  obtain rfl : Nat.card U = n := by rw [Nat.card_congr e, Nat.card_fin]
  refine congrArg (Sigma.mk _) (Quotient.sound ⟨(Finite.equivFin U).symm.trans e, ?_⟩)
  rw [← F.map_comp]; congr 1; ext; simp

lemma cl_eq (a : F.S U) (b : F.S V) : cl a = cl b ↔ ∃ σ : U ≃ V, F.map σ a = b := by
  constructor
  · intro h
    have hc : Nat.card V = Nat.card U := (congrArg Sigma.fst h).symm
    let e := Finite.equivFinOfCardEq hc
    rw [cl_of e b] at h
    obtain ⟨σ, hσ⟩ := Quotient.exact (eq_of_heq (Sigma.mk.inj h).2)
    refine ⟨((Finite.equivFin U).trans σ).trans e.symm, ?_⟩
    rw [F.map_comp, F.map_comp, hσ]
    exact (F.tr e).symm_apply_apply b
  · rintro ⟨σ, rfl⟩
    rw [cl_of (σ.trans (Finite.equivFin V)) a, F.map_comp]; rfl

lemma cl_map (σ : U ≃ V) (a : F.S U) : cl (F.map σ a) = cl a := ((cl_eq _ _).mpr ⟨σ, rfl⟩).symm

lemma cl_surj (t : Ty F) : ∃ a : F.S (Fin t.1), cl a = t := by
  obtain ⟨n, q⟩ := t
  obtain ⟨a, rfl⟩ := Quotient.mk_surjective q
  exact ⟨a, by rw [cl_of (Equiv.refl _), F.map_id]⟩

variable (F) in
/-- The classes of size `n` are the classes of structures on `{1, …, n}`. -/
def fib (n : ℕ) : {t : Ty F // t.1 = n} ≃ Quotient (orb F n) where
  toFun t := t.2 ▸ t.1.2
  invFun q := ⟨⟨n, q⟩, rfl⟩
  left_inv := by rintro ⟨⟨m, q⟩, rfl⟩; rfl
  right_inv _ := rfl

lemma finite_fib (n : ℕ) : Finite {t : Ty F // t.1 = n} := .of_equiv _ (fib F n).symm

lemma ut_eq : ut F = ser (fun t : Ty F => t.1) := by
  ext n; simp only [ut, ser, PowerSeries.coeff_mk, Nat.card_congr (fib F n)]

/-- A complete invariant `w` of the structures counts the unlabelled ones. -/
lemma ut_of {T : Type} (s : T → ℕ) (w : ∀ (U : Type) [Finite U], F.S U → T)
    (inv : ∀ {U V : Type} [Finite U] [Finite V] (a : F.S U) (b : F.S V),
      w U a = w V b ↔ ∃ σ : U ≃ V, F.map σ a = b)
    (sur : ∀ t, ∃ (U : Type) (_ : Finite U) (a : F.S U), w U a = t)
    (size : ∀ (U : Type) [Finite U] (a : F.S U), s (w U a) = Nat.card U) : ut F = ser s := by
  ext n
  simp only [ut, ser, PowerSeries.coeff_mk]
  congr 1
  refine Nat.card_congr (Equiv.ofBijective (Quotient.lift (fun a : F.S (Fin n) =>
    (⟨w _ a, by rw [size, Nat.card_fin]⟩ : {t // s t = n}))
    fun a b h => Subtype.ext ((inv a b).mpr h)) ⟨?_, ?_⟩)
  · intro p q
    refine Quotient.inductionOn₂ p q fun a b h => Quotient.sound ?_
    exact (inv a b).mp (congrArg Subtype.val h)
  · rintro ⟨t, ht⟩
    obtain ⟨U, _, a, rfl⟩ := sur t
    rw [size] at ht
    refine ⟨Quotient.mk _ (F.map (Finite.equivFinOfCardEq ht) a), Subtype.ext ?_⟩
    exact ((inv _ _).mpr ⟨_, rfl⟩).symm

/-- Isomorphic species have the same unlabelled series. -/
lemma ut_iso (i : Iso F G) : ut F = ut G := by
  rw [ut_eq (F := G)]
  refine ut_of _ (fun U _ a => cl (i.e U a)) (fun a b => ?_) (fun t => ?_) (fun _ _ _ => rfl)
  · rw [cl_eq]
    exact exists_congr fun σ => by rw [← i.nat, (i.e _).apply_eq_iff_eq]
  · obtain ⟨a, ha⟩ := cl_surj t
    exact ⟨_, inferInstance, (i.e _).symm a, by rw [Equiv.apply_symm_apply, ha]⟩

/-- The unlabelled series of a product. -/
lemma ut_prod : ut (prod F G) = ut F * ut G := by
  rw [ut_eq (F := F), ut_eq (F := G), ← ser_prod _ _ finite_fib finite_fib]
  refine ut_of (F := prod F G) _ (fun U _ (x : ProdS F G U) => (cl x.a, cl x.b)) ?_ ?_ ?_
  · intro U V _ _ (x : ProdS F G U) (y : ProdS F G V)
    refine Iff.trans ?_ (exists_congr fun σ => (ProdS.map_eq σ x y).symm)
    rw [Prod.mk.injEq, cl_eq, cl_eq]
    constructor
    · rintro ⟨⟨σ, h⟩, ⟨τ, k⟩⟩
      let ρ : U ≃ V := (Equiv.sumCompl (· ∈ x.s)).symm.trans
        ((Equiv.sumCongr σ τ).trans (Equiv.sumCompl (· ∈ y.s)))
      have r1 (u : {u // u ∈ x.s}) : ρ u.1 = (σ u).1 := by
        simp [ρ, Equiv.sumCompl_symm_apply_of_pos u.2]
      have r2 (u : {u // u ∉ x.s}) : ρ u.1 = (τ u).1 := by
        simp [ρ, Equiv.sumCompl_symm_apply_of_neg u.2]
      have hs (u : U) : u ∈ x.s ↔ ρ u ∈ y.s := by
        by_cases m : u ∈ x.s
        · rw [r1 ⟨u, m⟩]; exact iff_of_true m (σ _).2
        · rw [r2 ⟨u, m⟩]; exact iff_of_false m (τ _).2
      refine ⟨ρ, hs, ?_, ?_⟩
      · rw [← h]; congr 1; ext u; exact r1 u
      · rw [← k]; congr 1; ext u; exact r2 u
    · rintro ⟨σ, h, ha, hb⟩
      exact ⟨⟨_, ha⟩, ⟨_, hb⟩⟩
  · rintro ⟨t, t'⟩
    obtain ⟨a, ha⟩ := cl_surj t
    obtain ⟨b, hb⟩ := cl_surj t'
    let W := Fin t.1 ⊕ Fin t'.1
    let e : Fin t.1 ≃ {u : W // u ∈ Set.range Sum.inl} :=
      Equiv.ofInjective _ Sum.inl_injective
    let e' : Fin t'.1 ≃ {u : W // u ∉ Set.range Sum.inl} := Equiv.ofBijective
      (fun i => ⟨Sum.inr i, by simp⟩) ⟨fun i j h => Sum.inr_injective (congrArg Subtype.val h), by
        rintro ⟨i | i, h⟩
        · exact absurd ⟨i, rfl⟩ h
        · exact ⟨i, rfl⟩⟩
    exact ⟨W, inferInstance, (⟨Set.range Sum.inl, F.map e a, G.map e' b⟩ : ProdS F G W),
      Prod.ext ((cl_map e a).trans ha) ((cl_map e' b).trans hb)⟩
  · intro U _ (x : ProdS F G U)
    change Nat.card {u // u ∈ x.s} + Nat.card {u // u ∉ x.s} = _
    rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl (· ∈ x.s))]

lemma ut_X : ut X = PowerSeries.X := by
  ext n
  rw [ut, PowerSeries.coeff_mk, PowerSeries.coeff_X]
  split_ifs with h
  · subst h
    have : Unique (Quotient (orb X 1)) :=
      { default := Quotient.mk _ ⟨(), Nat.card_fin 1⟩
        uniq := fun q => Quotient.inductionOn q fun a =>
          congrArg _ (Subsingleton.elim (α := (one _).S _) _ _) }
    simp
  · have : IsEmpty (Quotient (orb X n)) := ⟨fun q => Quotient.inductionOn q fun a =>
      h ((Nat.card_fin n).symm.trans a.2)⟩
    simp

/-! ### Sets of structures: multisets of classes -/

/-- Equal multisets of values are matched by a bijection. -/
lemma match_values {α β T : Type} [Fintype α] [Fintype β] (f : α → T) (g : β → T)
    (h : Finset.univ.val.map f = Finset.univ.val.map g) : ∃ e : α ≃ β, ∀ a, g (e a) = f a := by
  have c (t : T) : Nonempty ({a // f a = t} ≃ {b // g b = t}) := by
    have := congrArg (Multiset.count t) h
    rw [Multiset.count_map, Multiset.count_map] at this
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [eq_comm, Finset.card, Finset.filter] using this
  exact ⟨Equiv.ofFiberEquiv fun t => (c t).some, fun a => Equiv.ofFiberEquiv_map _ a⟩

/-- The multiset of the classes of the parts. -/
def parts (x : CompS E G U) : Multiset (Ty G) :=
  letI := Fintype.ofFinite (Quotient x.r)
  Finset.univ.val.map fun c => cl (x.b c)

lemma parts_eq (x : CompS E G U) (y : CompS E G V) :
    parts x = parts y ↔ ∃ σ : U ≃ V, x.map σ = y := by
  let := Fintype.ofFinite (Quotient x.r)
  let := Fintype.ofFinite (Quotient y.r)
  constructor
  · intro h
    obtain ⟨e, he⟩ := match_values _ _ h
    have hτ (c : Quotient x.r) := (cl_eq (x.b c) (y.b (e c))).mp (he c).symm
    choose τ hτ using hτ
    let σ : U ≃ V := (Equiv.sigmaFiberEquiv (Quotient.mk x.r)).symm.trans
      ((Equiv.sigmaCongr e τ).trans (Equiv.sigmaFiberEquiv (Quotient.mk y.r)))
    have hσ (u : U) : σ u = (τ (Quotient.mk x.r u) ⟨u, rfl⟩).1 := rfl
    have hσ' (c : Quotient x.r) (u : {u // Quotient.mk x.r u = c}) : σ u.1 = (τ c u).1 := by
      obtain ⟨u, rfl⟩ := u; rfl
    have hq (u : U) : Quotient.mk y.r (σ u) = e (Quotient.mk x.r u) := by
      rw [hσ]; exact (τ _ _).2
    have hr (u v : U) : x.r u v ↔ y.r (σ u) (σ v) := by
      rw [← Quotient.eq, ← Quotient.eq, hq, hq, e.apply_eq_iff_eq]
    refine ⟨σ, (CompS.map_eq σ x y).mpr ⟨hr, Subsingleton.elim (α := (one _).S _) _ _, fun c => ?_⟩⟩
    have hc : e c = blocks σ hr c := Quotient.inductionOn c fun u => (hq u).symm
    rw [← block_congr y.b hc, ← hτ, ← G.map_comp]
    congr 1
    ext u
    exact hσ' c u
  · rintro ⟨σ, h⟩
    obtain ⟨h, -, hb⟩ := (CompS.map_eq σ x y).mp h
    unfold parts
    rw [← Multiset.map_univ_val_equiv (blocks σ h), Multiset.map_map]
    refine Multiset.map_congr rfl fun c _ => ?_
    exact (cl_eq _ _).mpr ⟨_, hb c⟩

lemma parts_surj (g0 : G.num 0 = 0) (m : Multiset (Ty G)) :
    ∃ (U : Type) (_ : Finite U) (x : CompS E G U), parts x = m := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep m
  let W := Σ i : Fin l.length, Fin (l.get i).1
  let f : W → Fin l.length := Sigma.fst
  have ne (t : Ty G) : t.1 ≠ 0 := by
    intro h
    obtain ⟨a, -⟩ := cl_surj t
    have := G.card_S (U := Fin t.1) (n := 0) (by simp [h])
    rw [g0] at this
    have : Nonempty (G.S (Fin t.1)) := ⟨a⟩
    have : 0 < Nat.card (G.S (Fin t.1)) := Nat.card_pos
    omega
  have hf : Function.Surjective f := fun i => ⟨⟨i, ⟨0, Nat.pos_of_ne_zero (ne _)⟩⟩, rfl⟩
  let ι : Quotient (Setoid.ker f) ≃ Fin l.length := Setoid.quotientKerEquivOfSurjective f hf
  have hι (w : W) : ι (Quotient.mk _ w) = w.1 := rfl
  have he (c : Quotient (Setoid.ker f)) : Nonempty (Fin (l.get (ι c)).1 ≃
      {u : W // Quotient.mk (Setoid.ker f) u = c}) := by
    refine ⟨Equiv.ofBijective (fun j => ⟨⟨ι c, j⟩, ι.injective (hι _)⟩) ⟨fun i j h => ?_, ?_⟩⟩
    · exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2
    · rintro ⟨⟨i, j⟩, h⟩
      obtain rfl : i = ι c := by rw [← h, hι]
      exact ⟨j, rfl⟩
  let x : CompS E G W := ⟨Setoid.ker f, ⟨(), trivial⟩,
    fun c => G.map (he c).some (cl_surj (l.get (ι c))).choose⟩
  refine ⟨W, inferInstance, x, ?_⟩
  let := Fintype.ofFinite (Quotient (Setoid.ker f))
  have : parts x = (Finset.univ : Finset (Quotient (Setoid.ker f))).val.map (l.get ∘ ι) := by
    refine Multiset.map_congr (by congr!) fun c _ => ?_
    exact (cl_map _ _).trans (cl_surj (l.get (ι c))).choose_spec
  rw [this, ← Multiset.map_map, Multiset.map_univ_val_equiv, Fin.univ_val_map, List.ofFn_get]
  rfl

lemma parts_size (x : CompS E G U) : ((parts x).map fun t => t.1).sum = Nat.card U := by
  let := Fintype.ofFinite (Quotient x.r)
  unfold parts
  rw [Multiset.map_map, ← Nat.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk x.r)), Nat.card_sigma]
  exact Finset.sum_congr (by congr!) fun _ _ => rfl

/-- The unlabelled structures of `E ∘ G` are the multisets of unlabelled `G`-structures. -/
lemma ut_sets (g0 : G.num 0 = 0) :
    ut (comp E G) = ser (fun m : Multiset (Ty G) => (m.map fun t => t.1).sum) :=
  ut_of (F := comp E G) _ (fun _ _ x => parts x) (fun x y => parts_eq x y)
    (fun m => parts_surj g0 m) (fun _ _ x => parts_size x)

/-! ### The series of multisets -/

section Multisets
variable {T : Type} (s : T → ℕ)

/-- The size of a multiset. -/
def wt (m : Multiset T) : ℕ := (m.map s).sum

/-- `∑ₖ f(xᵏ)/k`, the exponent in `comb.species.plethysm` (d). The coefficient of `xⁿ` gets
contributions from `k ≤ n` only. -/
def spread (f : PowerSeries ℚ) : PowerSeries ℚ := PowerSeries.mk fun n =>
  ∑ k ∈ Finset.Icc 1 n, PowerSeries.coeff n (f.subst (PowerSeries.X ^ k : PowerSeries ℚ)) / k

open scoped PowerSeries.WithPiTopology in
/-- `spread f` is the sum of the series `f(xᵏ)/k`, coefficient by coefficient. -/
lemma spread_hasSum (f : PowerSeries ℚ) (h0 : PowerSeries.constantCoeff f = 0) :
    HasSum (fun k : ℕ => (1 / (k + 1 : ℚ)) • f.subst (PowerSeries.X ^ (k + 1) : PowerSeries ℚ))
      (spread f) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  have : PowerSeries.coeff n (spread f) = ∑ k ∈ Finset.range n, PowerSeries.coeff n
      ((1 / (k + 1 : ℚ)) • f.subst (PowerSeries.X ^ (k + 1) : PowerSeries ℚ)) := by
    rw [spread, PowerSeries.coeff_mk]
    refine Finset.sum_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk; have := Finset.mem_Icc.mp hk; exact Finset.mem_range.mpr (by omega)
    · intro k hk; have := Finset.mem_range.mp hk; exact Finset.mem_Icc.mpr (by omega)
    · intro k hk; have := Finset.mem_Icc.mp hk; omega
    · intro k _; rfl
    · intro k hk
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := Finset.mem_Icc.mp hk; omega⟩
      rw [Nat.add_sub_cancel, map_smul, smul_eq_mul]
      push_cast; ring
  rw [this]
  refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
  have hk : n ≤ k := by simpa using hk
  rw [map_smul, PowerSeries.coeff_subst_X_pow (Nat.succ_ne_zero k)]
  split_ifs with d
  · rcases Nat.eq_zero_or_pos n with rfl | pos
    · simp [h0]
    · have := Nat.le_of_dvd pos d; omega
  · simp

lemma coeff_spread (f : PowerSeries ℚ) (n : ℕ) : PowerSeries.coeff n (spread f) =
    ∑ k ∈ Finset.Icc 1 n, if k ∣ n then PowerSeries.coeff (n / k) f / k else 0 := by
  rw [spread, PowerSeries.coeff_mk]
  refine Finset.sum_congr rfl fun k hk => ?_
  have : k ≠ 0 := by have := Finset.mem_Icc.mp hk; omega
  rw [PowerSeries.coeff_subst_X_pow this]
  split_ifs <;> simp

variable (h0 : ∀ t, s t ≠ 0) (hf : ∀ n, Finite {t // s t = n})

include hf in
lemma finite_le (n : ℕ) : {t | s t ≤ n}.Finite := by
  have : {t | s t ≤ n} = ⋃ i ∈ Finset.range (n + 1), {t | s t = i} := by
    ext t; simp
  rw [this]
  exact Set.Finite.biUnion (Finset.finite_toSet _) fun i _ => Set.finite_coe_iff.mp (hf i)

lemma le_wt {m : Multiset T} {t : T} (h : t ∈ m) : s t ≤ wt s m :=
  Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem s h)

include h0 in
lemma card_le_wt (m : Multiset T) : Multiset.card m ≤ wt s m := by
  have := Multiset.card_nsmul_le_sum (s := m.map s) (a := 1) (by
    intro x hx
    obtain ⟨t, _, rfl⟩ := Multiset.mem_map.mp hx
    exact Nat.one_le_iff_ne_zero.mpr (h0 t))
  simpa [wt] using this

include h0 hf in
lemma finite_wt (n : ℕ) : Finite {m : Multiset T // wt s m = n} := by
  let A := (finite_le s hf n).toFinset
  suffices h : {m : Multiset T | wt s m = n}.Finite from h.to_subtype
  refine ((Multiset.powerset (n • A.val)).toFinset.finite_toSet).subset ?_
  intro m hm
  have hm : wt s m = n := hm
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_powerset]
  rw [Multiset.le_iff_count]
  intro t
  by_cases ht : t ∈ m
  · have hA : t ∈ A := by
      simp only [A, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact hm ▸ le_wt s ht
    rw [Multiset.count_nsmul, Multiset.count_eq_one_of_mem A.nodup hA, mul_one]
    exact (Multiset.count_le_card _ _).trans (hm ▸ card_le_wt s h0 m)
  · rw [Multiset.count_eq_zero_of_notMem ht]; exact Nat.zero_le _

/-- The number of multisets of size `n`. -/
def M (n : ℕ) : ℕ := Nat.card {m : Multiset T // wt s m = n}

/-- Multisets that contain `t` at least `k` times: take `k` copies away. -/
lemma card_contains (n k : ℕ) (t : T) (hk : k * s t ≤ n) :
    Nat.card {m : {m : Multiset T // wt s m = n} // k ≤ m.1.count t} = M s (n - k * s t) := by
  have wr : wt s (Multiset.replicate k t) = k * s t := by simp [wt]
  have wa (a b : Multiset T) : wt s (a + b) = wt s a + wt s b := by simp [wt]
  refine Nat.card_congr
    { toFun := fun m => ⟨m.1.1 - Multiset.replicate k t, ?_⟩
      invFun := fun m => ⟨⟨m.1 + Multiset.replicate k t, ?_⟩, ?_⟩
      left_inv := fun m => ?_
      right_inv := fun m => ?_ }
  · have := wa (m.1.1 - Multiset.replicate k t) (Multiset.replicate k t)
    rw [Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp m.2), wr, m.1.2] at this
    omega
  · rw [wa, wr, m.2]; omega
  · rw [Multiset.count_add, Multiset.count_replicate_self]; omega
  · exact Subtype.ext (Subtype.ext
      (Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp m.2)))
  · exact Subtype.ext Multiset.add_sub_cancel_right

include h0 hf in
/-- Count the pairs of a multiset of size `n` and one of its elements with its size. -/
lemma count_pairs (n : ℕ) : n * M s n = ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ Finset.Icc 1 n,
    if k * d ≤ n then d * Nat.card {t // s t = d} * M s (n - k * d) else 0 := by
  let := finite_wt s h0 hf n
  let := Fintype.ofFinite {m : Multiset T // wt s m = n}
  let A := (finite_le s hf n).toFinset
  have mA (t : T) : t ∈ A ↔ s t ≤ n := by simp [A]
  have one (m : {m : Multiset T // wt s m = n}) : n = ∑ t ∈ A, ∑ k ∈ Finset.Icc 1 n,
      if k ≤ m.1.count t then s t else 0 := by
    conv_lhs => rw [← m.2, wt]
    rw [Finset.sum_multiset_map_count]
    rw [Finset.sum_subset (s₂ := A) (fun t ht => (mA t).mpr
      ((le_wt s (Multiset.mem_toFinset.mp ht)).trans m.2.le))
      (fun t _ ht => by rw [Multiset.count_eq_zero_of_notMem (by simpa using ht), zero_smul])]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hc : m.1.count t ≤ n := (Multiset.count_le_card _ _).trans
      ((card_le_wt s h0 m.1).trans m.2.le)
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    congr 1
    have : (Finset.Icc 1 n).filter (fun k => k ≤ m.1.count t) = Finset.Icc 1 (m.1.count t) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [this, Nat.card_Icc]; omega
  have two : n * M s n = ∑ m : {m : Multiset T // wt s m = n}, n := by
    rw [Finset.sum_const, Finset.card_univ, M, Nat.card_eq_fintype_card, smul_eq_mul, mul_comm]
  rw [two, Finset.sum_congr rfl fun m _ => one m, Finset.sum_comm]
  have three (t : T) (ht : t ∈ A) : ∑ m : {m : Multiset T // wt s m = n},
      ∑ k ∈ Finset.Icc 1 n, (if k ≤ m.1.count t then s t else 0) =
      ∑ k ∈ Finset.Icc 1 n, if k * s t ≤ n then s t * M s (n - k * s t) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    split_ifs with h
    · rw [← card_contains s n k t h, Nat.card_eq_fintype_card, Fintype.card_subtype]
    · have : (Finset.univ.filter fun m : {m : Multiset T // wt s m = n} => k ≤ m.1.count t) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun m _ hm => h ?_
        have le := Multiset.le_count_iff_replicate_le.mp hm
        obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp le
        have := m.2
        rw [hr] at this
        simp only [wt, Multiset.map_add, Multiset.map_replicate, Multiset.sum_add,
          Multiset.sum_replicate, smul_eq_mul] at this
        omega
      rw [this, Finset.card_empty, mul_zero]
  rw [Finset.sum_congr rfl three, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_fiberwise_of_maps_to (s := A) (t := Finset.Icc 1 n) (g := s) (fun t ht =>
    Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (h0 t), (mA t).mp ht⟩)]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.sum_congr rfl (g := fun _ => if k * d ≤ n then d * M s (n - k * d) else 0)
    (fun t ht => by rw [(Finset.mem_filter.mp ht).2]), Finset.sum_const, smul_eq_mul]
  have : (A.filter fun t => s t = d).card = Nat.card {t // s t = d} := by
    refine (Nat.subtype_card _ fun t => ?_).symm
    have := Finset.mem_Icc.mp hd
    rw [Finset.mem_filter, mA]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  rw [this]
  split_ifs <;> ring

/-- A series with constant term `0` and its exponential: `Y' = Y P'`. -/
lemma exp_unique {Y P : PowerSeries ℚ} (hP : PowerSeries.constantCoeff P = 0)
    (hY : PowerSeries.constantCoeff Y = 1)
    (h : PowerSeries.derivative Y = Y * PowerSeries.derivative P) :
    Y = (PowerSeries.exp ℚ).subst P := by
  have e1 := Partitions.ExpLog.de hP
  have e0 := Partitions.ExpLog.ec hP
  change Y = Partitions.ExpLog.E P
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hY, e0]
    | succ n =>
      have a := congrArg (PowerSeries.coeff n) h
      have b := congrArg (PowerSeries.coeff n) e1
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at a b
      have : ((n : ℚ) + 1) ≠ 0 := by positivity
      refine mul_right_cancel₀ this (a.trans (Eq.trans ?_ b.symm))
      refine Finset.sum_congr rfl fun p hp => ?_
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [ih p.1 (by omega)]

include h0 hf in
/-- The series of the multisets is `exp (∑ₖ T(xᵏ)/k)`. -/
lemma ser_multiset : ser (wt s) = (PowerSeries.exp ℚ).subst (spread (ser s)) := by
  refine exp_unique ?_ ?_ ?_
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [spread]
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ser, PowerSeries.coeff_mk]
    have : Unique {m : Multiset T // wt s m = 0} :=
      { default := ⟨0, by simp [wt]⟩
        uniq := fun m => Subtype.ext (Multiset.card_eq_zero.mp
          (Nat.le_zero.mp ((card_le_wt s h0 m.1).trans m.2.le))) }
    simp
  · ext n
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul]
    set g : ℕ → ℕ := fun d => Nat.card {t // s t = d} with hg
    have hy (i : ℕ) : PowerSeries.coeff i (ser (wt s)) = (M s i : ℚ) := by
      rw [ser, PowerSeries.coeff_mk]; rfl
    -- the coefficients of the derivative of the exponent
    have hc (e : ℕ) (he : 1 ≤ e) (hn : e ≤ n + 1) : PowerSeries.coeff e (spread (ser s)) * e =
        ∑ k ∈ Finset.Icc 1 (n + 1), ∑ d ∈ Finset.Icc 1 (n + 1),
          if k * d = e then (d * g d : ℚ) else 0 := by
      rw [coeff_spread, Finset.sum_mul]
      rw [← Finset.sum_subset (s₁ := Finset.Icc 1 e) (s₂ := Finset.Icc 1 (n + 1))
        (Finset.Icc_subset_Icc_right hn)]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hk := Finset.mem_Icc.mp hk
        split_ifs with d
        · obtain ⟨d, rfl⟩ := d
          have dp : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; omega)
          have dn : d ≤ n + 1 := (Nat.le_mul_of_pos_left d (by omega)).trans hn
          rw [Finset.sum_eq_single d]
          · rw [ite_eq_left rfl, Nat.mul_div_cancel_left _ (by omega), ser, PowerSeries.coeff_mk]
            have : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
            push_cast; field_simp; rfl
          · intro d' _ ne
            exact ite_eq_right fun h => ne (Nat.eq_of_mul_eq_mul_left (by omega) h)
          · intro h; exact absurd (Finset.mem_Icc.mpr ⟨dp, dn⟩) h
        · rw [zero_mul]
          exact (Finset.sum_eq_zero fun d' _ => ite_eq_right fun h => d ⟨d', h.symm⟩).symm
      · intro k _ hk
        refine Finset.sum_eq_zero fun d hd => ite_eq_right fun h => hk ?_
        have := Finset.mem_Icc.mp hd
        rw [← h]
        refine Finset.mem_Icc.mpr ⟨?_, Nat.le_mul_of_pos_right k (by omega)⟩
        by_contra z
        obtain rfl : k = 0 := by omega
        omega
    have hp := count_pairs s h0 hf (n + 1)
    have hp' : ((n + 1 : ℕ) : ℚ) * M s (n + 1) = ∑ k ∈ Finset.Icc 1 (n + 1),
        ∑ d ∈ Finset.Icc 1 (n + 1), if k * d ≤ n + 1 then (d * g d * M s (n + 1 - k * d) : ℚ) else 0 := by
      exact_mod_cast hp
    rw [hy, mul_comm]
    push_cast at hp'
    rw [hp', Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Finset.sum_range_reflect]
    have term (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
        PowerSeries.coeff (n + 1 - 1 - j) (ser (wt s)) *
          PowerSeries.coeff (n - (n + 1 - 1 - j)) (PowerSeries.derivative (spread (ser s))) =
        ∑ k ∈ Finset.Icc 1 (n + 1), ∑ d ∈ Finset.Icc 1 (n + 1),
          if k * d = j + 1 then (d * g d * M s (n + 1 - k * d) : ℚ) else 0 := by
      have hj := Finset.mem_range.mp hj
      rw [show n - (n + 1 - 1 - j) = j by omega, PowerSeries.coeff_derivative, hy]
      have := hc (j + 1) (by omega) (by omega)
      push_cast at this
      rw [this, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs with h
      · rw [h, show n + 1 - 1 - j = n + 1 - (j + 1) by omega]; ring
      · rw [mul_zero]
    rw [Finset.sum_congr rfl term]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hk := Finset.mem_Icc.mp hk
    have hd := Finset.mem_Icc.mp hd
    have pos : 0 < k * d := Nat.mul_pos (by omega) (by omega)
    split_ifs with h
    · rw [Finset.sum_eq_single (k * d - 1)]
      · rw [ite_eq_left (by omega)]
      · intro j _ ne; exact ite_eq_right (by omega)
      · intro h'; exact absurd (Finset.mem_range.mpr (by omega)) h'
    · refine (Finset.sum_eq_zero fun j hj => ite_eq_right ?_).symm
      have := Finset.mem_range.mp hj
      omega

end Multisets

/-- `comb.species.plethysm` (d): the unlabelled sets of structures. -/
lemma ut_comp (g0 : G.num 0 = 0) :
    ut (comp E G) = (PowerSeries.exp ℚ).subst (spread (ut G)) := by
  rw [ut_sets g0, ut_eq (F := G)]
  refine ser_multiset _ (fun t h => ?_) finite_fib
  obtain ⟨a, -⟩ := cl_surj t
  have := G.card_S (U := Fin t.1) (n := 0) (by simp [h])
  rw [g0] at this
  have : Nonempty (G.S (Fin t.1)) := ⟨a⟩
  have : 0 < Nat.card (G.S (Fin t.1)) := Nat.card_pos
  omega

end
end Arche.Lessons.Examples.SharedUnlabelled
