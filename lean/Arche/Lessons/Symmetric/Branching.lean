import Arche.Lessons.Symmetric.Restriction
import Arche.Lessons.TableauxAndPaths.UpDown

/-!
# The branching rule

Certificate of `grp.symmetric.branching.proof`. The largest label is taken out of its row, and the
rows are treated one after the other.
-/
namespace Arche.Lessons.Symmetric.Branching
open Arche.Lessons.Symmetric.Standard Arche.Lessons.Symmetric.Rational Arche.Lessons.Symmetric.Restriction
open Arche.Lessons.Symmetric.Submodule Arche.Lessons.Symmetric.Shared
open Arche.Lessons.Symmetric.Classification Finset Module
open Arche.Lessons.TableauxAndPaths.Tableaux (Y Shape Tab Inc AddRow sz f strictRow addFacts
  sizeChain byRows rowUnique)
open Arche.Lessons.TableauxAndPaths.UpDown (Preds Short append shortInj shortSurj)
open Representation (IsIrreducible IntertwiningMap)
noncomputable section
open Classical
set_option linter.unusedSectionVars false
variable {n : ℕ} (K : Type) [Field K] [CharZero K]

/-! ### Step 1: removing the largest number -/

/-- The labels `1, …, n` among `1, …, n+1`. -/
abbrev inj (x : Fin n) : Fin (n + 1) := Fin.castLE (Nat.le_succ n) x

abbrev last (n : ℕ) : Fin (n + 1) := Fin.last n

lemma inj_ex {x : Fin (n + 1)} (h : x ≠ last n) : ∃ y, inj y = x :=
  ⟨⟨x.val, by have := Fin.val_ne_of_ne h; simp at this; omega⟩, rfl⟩

lemma inj_ne (x : Fin n) : inj x ≠ last n := fun h => by
  have := congrArg Fin.val h
  have := x.isLt
  simp at *
  omega

abbrev e1 : G n →* G (n + 1) := emb (Nat.le_succ n)

lemma e1_last (p : G n) : e1 p (last n) = last n := emb_high _ p _ (by simp)

lemma relabel_e1 (p : G n) (r : Row (n + 1)) :
    (relabel (e1 p) r) ∘ inj = relabel p (r ∘ inj) := by
  funext x
  change r ((e1 p)⁻¹ (inj x)) = r (inj (p⁻¹ x))
  rw [← map_inv, emb_low]

/-- `θ_i` sends a tabloid with the largest number in row `i` to the tabloid without it, and every
other tabloid to `0`. -/
def theta (i : ℕ) : V K (n + 1) →ₗ[K] V K n :=
  Finsupp.linearCombination K fun r =>
    if r (last n) = i then Finsupp.single (r ∘ inj) 1 else 0

lemma theta_single (i : ℕ) (r : Row (n + 1)) (c : K) : theta K i (Finsupp.single r c) =
    if r (last n) = i then Finsupp.single (r ∘ inj) c else 0 := by
  by_cases h : r (last n) = i <;> simp [theta, Finsupp.linearCombination_single, h]

/-- `θ_i` commutes with `S_{n-1}`. -/
lemma theta_act (i : ℕ) (p : G n) (x : V K (n + 1)) :
    theta K i (act K (e1 p) x) = act K p (theta K i x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single r c =>
    have fix : relabel (e1 p) r (last n) = r (last n) := by
      change r ((e1 p)⁻¹ (last n)) = _
      rw [← map_inv, e1_last]
    rw [act_single, theta_single, theta_single, fix, relabel_e1]
    split_ifs
    · rw [act_single]
    · rw [map_zero]

/-- A standard tableau without its largest number. -/
def cut (t : Submodule.Numbering (n + 1)) (h : Std t) : Submodule.Numbering n where
  row := t.row ∘ inj
  col := t.col ∘ inj
  unique x y hr hc := Fin.castLE_injective _ (t.unique _ _ hr hc)
  down x i j hi hj := by
    obtain ⟨y, hy, gy⟩ := t.down (inj x) i j hi hj
    have le := std_mono h (x := y) (y := inj x) (by rw [hy]; exact hi) (by rw [gy]; exact hj)
    have ne : y ≠ last n := by
      rintro rfl
      exact inj_ne x (Fin.last_le_iff.mp le)
    obtain ⟨z, rfl⟩ := inj_ex ne
    exact ⟨z, hy, gy⟩

/-- In a standard tableau the largest number stands at the bottom of its column. -/
lemma bottom {t : Submodule.Numbering (n + 1)} (h : Std t) (x) (e : t.col x = t.col (last n)) :
    t.row x ≤ t.row (last n) := by
  by_contra! l
  exact (h.2 _ x e.symm l).not_ge (Fin.le_last x)

/-- `grp.symmetric.branching.proof`, step 1: the row of the largest number. -/
theorem theta_own {t : Submodule.Numbering (n + 1)} (h : Std t) :
    theta K (t.row (last n)) (poly K t) = poly K (cut t h) := by
  unfold poly alt
  rw [map_sum]
  have stay {p : G (n + 1)} (hp : p ∈ C t) :
      relabel p t.row (last n) = t.row (last n) ↔ p (last n) = last n := by
    constructor
    · intro e
      have := t.unique (p⁻¹ (last n)) (last n) e (colMem.mp (invCol hp) _)
      simpa using (congrArg p this).symm
    · intro e
      have : p⁻¹ (last n) = last n := p.injective (by simpa using e.symm)
      simp [relabel, this]
  rw [← sum_subset (s₁ := (C (cut t h)).image e1)]
  · rw [sum_image fun p _ q _ e => ?_]
    · refine sum_congr rfl fun q hq => ?_
      have hq' : e1 q ∈ C t := by
        refine colMem.mpr fun x => ?_
        by_cases hx : x = last n
        · rw [hx, e1_last]
        · obtain ⟨y, rfl⟩ := inj_ex hx
          rw [emb_low]
          exact colMem.mp hq y
      rw [theta_single, ite_eq_left ((stay hq').mpr (e1_last q)), relabel_e1, ε, emb_sign]
      rfl
    · apply Equiv.ext
      intro x
      have := congrArg (fun g : G (n + 1) => g (inj x)) e
      simp only [emb_low] at this
      exact Fin.castLE_injective _ this
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    refine colMem.mpr fun x => ?_
    by_cases hx : x = last n
    · rw [hx, e1_last]
    · obtain ⟨y, rfl⟩ := inj_ex hx
      rw [emb_low]
      exact colMem.mp hq y
  · intro p hp no
    rw [theta_single, ite_eq_right]
    intro e
    apply no
    have fix := (stay hp).mp e
    obtain ⟨q, rfl⟩ := emb_ex (Nat.le_succ n) p fun x hx => by
      rw [show x = last n from Fin.ext (by simp; omega)]
      exact fix
    refine mem_image.mpr ⟨q, colMem.mpr fun x => ?_, rfl⟩
    have := colMem.mp hp (inj x)
    rwa [emb_low] at this

/-- `grp.symmetric.branching.proof`, step 1: the rows below. -/
theorem theta_below {t : Submodule.Numbering (n + 1)} (h : Std t) {j : ℕ} (hj : t.row (last n) < j) :
    theta K j (poly K t) = 0 := by
  unfold poly alt
  rw [map_sum]
  refine sum_eq_zero fun p hp => ?_
  rw [theta_single, ite_eq_right]
  have := bottom h (p⁻¹ (last n)) (colMem.mp (invCol hp) _)
  exact (this.trans_lt hj).ne

/-! ### The boxes that can be removed -/

variable {d : Shape (n + 1)}

lemma row_ex (a : Preds d) : ∃ i, AddRow a.val.val d.val i := by
  refine strictRow a.property.1 fun e => ?_
  have h := a.property.2
  have := congrArg sz e
  omega

/-- The row from which the box is removed. -/
def rowOf (a : Preds d) : ℕ := (row_ex a).choose

lemma rowOf_inj : Function.Injective (rowOf (d := d)) := by
  intro a b h
  have ha := (row_ex a).choose_spec
  have hb := (row_ex b).choose_spec
  change AddRow _ _ (rowOf a) at ha
  change AddRow _ _ (rowOf b) at hb
  rw [h] at ha
  exact Subtype.ext (Subtype.ext (Arche.Lessons.TableauxAndPaths.Tableaux.prevUnique ha hb))

/-- Each standard tableau of a smaller shape comes from one of `d` with the largest number in the
removed box. -/
lemma extend (a : Preds d) (s : StdTab a.val) :
    ∃ t : StdTab d, t.val.row (last n) = rowOf a ∧ cut t.val t.property.2 = s.val := by
  obtain ⟨t, ht⟩ := chain_ex (append ⟨a, chain s⟩)
  have low (i : ℕ) (hi : i ≤ n) : (append ⟨a, chain s⟩).val i = (chain s).val i := by
    simp [append, hi]
  have er : cut t.val t.property.2 = s.val := by
    refine follows_unique (T := (chain s).val) ?_ (follows_chain s)
    intro i hi c
    rw [← low i hi, ht i (by omega) c]
    constructor
    · rintro ⟨x, hx, e⟩
      obtain ⟨y, rfl⟩ := inj_ex (x := x) (fun h => by rw [h] at hx; simp at hx; omega)
      exact ⟨y, hx, e⟩
    · rintro ⟨x, hx, e⟩
      exact ⟨inj x, hx, e⟩
  refine ⟨t, ?_, er⟩
  have hr : AddRow a.val.val d.val (rowOf a) := (row_ex a).choose_spec
  have mem : cell t.val (last n) ∈ d.val := (t.property.1 _).mpr ⟨_, rfl⟩
  have no : cell t.val (last n) ∉ a.val.val := by
    intro h
    obtain ⟨x, hx⟩ := (s.property.1 _).mp h
    rw [← er] at hx
    exact inj_ne x (cell_inj t.val hx)
  rw [← YoungDiagram.mem_cells, hr, mem_insert, YoungDiagram.mem_cells] at mem
  exact congrArg Prod.fst (mem.resolve_right no)

lemma count_last (d : Shape (n + 1)) : f d = ∑ a : Preds d, f a.val := by
  let e : Short d ≃ Tab d := Equiv.ofBijective append ⟨shortInj, shortSurj⟩
  change Fintype.card (Tab d) = _
  rw [← Fintype.card_congr e]
  exact Fintype.card_sigma

/-! ### Step 2: the filtration -/

/-- `θ_i` on the Specht module. -/
def th (d : Shape (n + 1)) (i : ℕ) : Sp K d →ₗ[K] V K n := (theta K i).comp (inc K d)

/-- The vectors that `θ_j` sends to `0` for all `j ≥ i`. -/
def F (d : Shape (n + 1)) (i : ℕ) : Submodule K (Sp K d) :=
  ⨅ j, ⨅ _ : i ≤ j, LinearMap.ker (th K d j)

lemma mem_F {i : ℕ} {x : Sp K d} : x ∈ F K d i ↔ ∀ j, i ≤ j → th K d j x = 0 := by
  simp [F, Submodule.mem_iInf]

lemma F_mono {i j : ℕ} (h : i ≤ j) : F K d i ≤ F K d j := fun _ hx =>
  (mem_F K).mpr fun l hl => (mem_F K).mp hx l (h.trans hl)

lemma F_stable (i : ℕ) (p : G n) {x : Sp K d} (hx : x ∈ F K d i) :
    srep K d (e1 p) x ∈ F K d i := by
  refine (mem_F K).mpr fun j hj => ?_
  change theta K j (inc K d (srep K d (e1 p) x)) = 0
  rw [inc_srep, theta_act]
  have : theta K j (inc K d x) = 0 := (mem_F K).mp hx j hj
  rw [this, map_zero]

/-- The kernel of `θ_i` on a member of the filtration is the member before. -/
lemma dim_step (i : ℕ) : finrank K (F K d (i + 1)) =
    finrank K (F K d i) + finrank K ((F K d (i + 1)).map (th K d i)) := by
  have h := LinearMap.finrank_range_add_finrank_ker ((th K d i).domRestrict (F K d (i + 1)))
  rw [LinearMap.range_domRestrict] at h
  rw [← h, add_comm]
  congr 1
  have e : F K d i = (LinearMap.ker ((th K d i).domRestrict (F K d (i + 1)))).map
      (F K d (i + 1)).subtype := by
    ext x
    constructor
    · intro hx
      exact ⟨⟨x, F_mono K (Nat.le_succ i) hx⟩, (mem_F K).mp hx i le_rfl, rfl⟩
    · rintro ⟨⟨y, hy⟩, h0, rfl⟩
      refine (mem_F K).mpr fun j hj => ?_
      rcases hj.eq_or_lt with rfl | l
      · exact h0
      · exact (mem_F K).mp hy j l
  rw [e]
  exact ((F K d (i + 1)).equivSubtypeMap _).symm.finrank_eq.symm

lemma dim_sum (N : ℕ) : finrank K (F K d N) =
    finrank K (F K d 0) + ∑ i ∈ range N, finrank K ((F K d (i + 1)).map (th K d i)) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, dim_step, ih, add_assoc]

lemma pt_mem_F (t : StdTab d) : pt K t.property.1 ∈ F K d (t.val.row (last n) + 1) :=
  (mem_F K).mpr fun _ hj => theta_below K t.property.2 hj

/-- For a removable row the image of `θ_i` contains the smaller Specht module. -/
lemma image_ge (a : Preds d) : S K a.val ≤ (F K d (rowOf a + 1)).map (th K d (rowOf a)) := by
  rw [← ((classification K n).2.2.2 a.val).2.2]
  apply Submodule.span_le.mpr
  rintro _ ⟨s, rfl⟩
  obtain ⟨t, ht, er⟩ := extend a s
  refine ⟨pt K t.property.1, by rw [← ht]; exact pt_mem_F K t, ?_⟩
  change theta K (rowOf a) (poly K t.val) = poly K s.val
  rw [← ht, theta_own K t.property.2, er]

lemma F_top (d : Shape (n + 1)) : ∃ N, F K d N = ⊤ := by
  refine ⟨univ.sup (fun t : StdTab d => t.val.row (last n)) + 1, ?_⟩
  rw [eq_top_iff, ← std_span K d]
  apply Submodule.span_le.mpr
  rintro _ ⟨t, rfl⟩
  exact F_mono K (Nat.succ_le_succ (le_sup (f := fun t : StdTab d => t.val.row (last n))
    (mem_univ t))) (pt_mem_F K t)

lemma row_lt {N : ℕ} (hN : F K d N = ⊤) (a : Preds d) : rowOf a < N := by
  by_contra! l
  obtain ⟨t, ht⟩ := fills_ex a.val
  obtain ⟨x, _, hx⟩ := image_ge K a (poly_mem K ht)
  have : x ∈ F K d N := by rw [hN]; trivial
  rw [(mem_F K).mp this _ l] at hx
  exact poly_ne K t hx.symm

/-- The dimensions leave no room: the common kernel is `0`, and the images are the smaller Specht
modules. -/
lemma tight (d : Shape (n + 1)) : F K d 0 = ⊥ ∧
    ∀ a : Preds d, (F K d (rowOf a + 1)).map (th K d (rowOf a)) = S K a.val := by
  obtain ⟨N, hN⟩ := F_top K d
  have total := dim_sum K (d := d) N
  rw [hN, finrank_top, dim, count_last] at total
  have sub : ∑ a : Preds d, finrank K ((F K d (rowOf a + 1)).map (th K d (rowOf a))) ≤
      ∑ i ∈ range N, finrank K ((F K d (i + 1)).map (th K d i)) := by
    rw [← sum_image (f := fun i => finrank K ((F K d (i + 1)).map (th K d i)))
      (rowOf_inj.injOn : Set.InjOn (rowOf (d := d)) (univ : Finset (Preds d)))]
    refine sum_le_sum_of_subset fun i hi => ?_
    obtain ⟨a, _, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (row_lt K hN a)
  have ge (a : Preds d) : f a.val ≤
      finrank K ((F K d (rowOf a + 1)).map (th K d (rowOf a))) := by
    rw [← dim K a.val]
    exact Submodule.finrank_mono (image_ge K a)
  have ge' := sum_le_sum fun a (_ : a ∈ (univ : Finset (Preds d))) => ge a
  constructor
  · exact Submodule.finrank_eq_zero.mp (by omega)
  · intro a
    symm
    refine Submodule.eq_of_le_of_finrank_le (image_ge K a) ?_
    have := (sum_eq_sum_iff_of_le fun a _ => ge a).mp (by omega) a (mem_univ a)
    rw [← this]
    exact (dim K a.val).ge

/-- The restriction of `S^d` to the smaller group. -/
abbrev down (d : Shape (n + 1)) : Representation K (G n) (Sp K d) := (srep K d).comp e1

/-- By complete reducibility the quotient of two members of the filtration is a part. -/
lemma part_ex (a : Preds d) : ∃ g : (srep K a.val).IntertwiningMap (down K d),
    (∀ x, g x ∈ F K d (rowOf a + 1)) ∧ ∀ x, th K d (rowOf a) (g x) = inc K a.val x := by
  let W : Subrepresentation (down K d) :=
    ⟨F K d (rowOf a + 1), fun p _ hx => F_stable K _ p hx⟩
  have im (x : F K d (rowOf a + 1)) : th K d (rowOf a) x.val ∈ S K a.val := by
    rw [← (tight K d).2 a]
    exact ⟨_, x.property, rfl⟩
  let q : W.toRepresentation.IntertwiningMap (srep K a.val) :=
    ⟨(((th K d (rowOf a)).domRestrict (F K d (rowOf a + 1))).codRestrict (S K a.val) im :
      F K d (rowOf a + 1) →ₗ[K] S K a.val), fun p => LinearMap.ext fun x =>
        Subtype.ext (theta_act K (rowOf a) p (inc K d x.val))⟩
  obtain ⟨s, hs⟩ := Multiplicity.section_ex W.toRepresentation (srep K a.val) q (by
    intro y
    have := inc_mem K y
    rw [← (tight K d).2 a] at this
    obtain ⟨x, hx, e⟩ := this
    exact ⟨⟨x, hx⟩, inc_inj K a.val e⟩)
  refine ⟨⟨W.toSubmodule.subtype.comp s.toLinearMap, fun p => LinearMap.ext fun x => ?_⟩,
    fun x => (s x).property, fun x => congrArg (inc K a.val) (hs x)⟩
  exact congrArg Subtype.val (IntertwiningMap.isIntertwining _ _ s p x)

/-- The inclusions of the parts. -/
def ins (a : Preds d) : (srep K a.val).IntertwiningMap (down K d) := (part_ex K a).choose

open DirectSum in
/-- The sum of the inclusions. -/
def glue (d : Shape (n + 1)) :
    (Representation.directSum fun a : Preds d => srep K a.val).IntertwiningMap (down K d) :=
  ⟨DirectSum.toModule K _ _ fun a => (ins K a).toLinearMap, fun p => by
    ext a x
    simp only [LinearMap.comp_apply, Representation.directSum_apply, DirectSum.lmap_lof,
      DirectSum.toModule_lof]
    exact IntertwiningMap.isIntertwining _ _ (ins K a) p x⟩

lemma glue_lof (a : Preds d) (x : Sp K a.val) :
    glue K d (DirectSum.lof K (Preds d) (fun a => Sp K a.val) a x) = ins K a x := by
  change DirectSum.toModule K (Preds d) (Sp K d) (fun a => (ins K a).toLinearMap)
    (DirectSum.lof K (Preds d) (fun a => Sp K a.val) a x) = _
  rw [DirectSum.toModule_lof]
  rfl

lemma glue_apply (x : DirectSum (Preds d) fun a => Sp K a.val) :
    glue K d x = ∑ a, ins K a (x a) := by
  conv_lhs => rw [← DirectSum.sum_univ_of x]
  rw [map_sum]
  exact sum_congr rfl fun a _ => glue_lof K a (x a)

open DirectSum in
/-- The first component from below that is not `0` is seen by its `θ`. -/
lemma glue_bijective (d : Shape (n + 1)) : Function.Bijective (glue K d) := by
  have inj : Function.Injective (glue K d) := by
    rw [injective_iff_map_eq_zero]
    intro x h
    by_contra ne
    have : (univ.filter fun a => x a ≠ 0).Nonempty := by
      by_contra e
      exact ne (DFinsupp.ext fun a => by_contra fun z => e ⟨a, mem_filter.mpr ⟨mem_univ _, z⟩⟩)
    obtain ⟨a, ha, big⟩ := exists_max_image _ rowOf this
    apply (mem_filter.mp ha).2
    apply inc_inj K a.val
    rw [map_zero, ← (part_ex K a).choose_spec.2]
    have z := congrArg (th K d (rowOf a)) ((glue_apply K x).symm.trans h)
    rw [map_sum, map_zero, sum_eq_single_of_mem a (mem_univ a)] at z
    · exact z
    · intro b _ hb
      by_cases zb : x b = 0
      · rw [zb, map_zero, map_zero]
      · have l := lt_of_le_of_ne (big b (mem_filter.mpr ⟨mem_univ _, zb⟩)) fun e => hb (rowOf_inj e)
        exact (mem_F K).mp ((part_ex K b).choose_spec.1 (x b)) _ l
  refine ⟨inj, ?_⟩
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (glue K d).toLinearMap) ?_).mp inj
  rw [Module.finrank_directSum, dim, count_last]
  exact sum_congr rfl fun a _ => dim K a.val

/-- `grp.symmetric.branching.proof`, step 2: the branching rule. -/
theorem rule (d : Shape (n + 1)) : Nonempty ((down K d).Equiv
    (Representation.directSum fun a : Preds d => srep K a.val)) :=
  ⟨(IntertwiningMap.ofBijective (glue K d) (glue_bijective K d)).symm⟩

/-! ### Step 3: the lines -/

/-- The shape of the boxes with the numbers `1, …, k`. -/
def stage {d : Shape n} (T : Tab d) (k : ℕ) (h : k ≤ n) : Shape k :=
  ⟨T.val k, sizeChain T.property.1 k h⟩

lemma stage_top {d : Shape n} (T : Tab d) : stage T n le_rfl = d :=
  Subtype.ext (T.property.2 n le_rfl)

/-- Repeating the branching rule down to the smallest group gives one vector for each standard
tableau. -/
theorem basis_ex : ∀ (n : ℕ) (d : Shape n), ∃ b : Basis (Tab d) K (Sp K d),
    ∀ (T : Tab d) (k : ℕ) (h : k ≤ n), b T ∈ low K (srep K d) h (stage T k h) := by
  intro n
  induction n with
  | zero =>
    intro d
    refine ⟨(finBasisOfFinrankEq K (Sp K d) (dim K d)).reindex (Fintype.equivFin (Tab d)).symm,
      fun T k h => ?_⟩
    obtain rfl : k = 0 := by omega
    rw [stage_top T, low_top]
    trivial
  | succ n ih =>
    intro d
    choose b hb using ih
    let e : Short d ≃ Tab d := Equiv.ofBijective append ⟨shortInj, shortSurj⟩
    let v : Short d → Sp K d := fun s => ins K s.1 (b s.1.val s.2)
    have span : ⊤ ≤ Submodule.span K (Set.range v) := by
      intro x _
      obtain ⟨y, rfl⟩ := (glue_bijective K d).2 x
      rw [glue_apply]
      refine Submodule.sum_mem _ fun a _ => ?_
      rw [← (b a.val).sum_repr (y a), map_sum]
      refine Submodule.sum_mem _ fun T _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a, T⟩, rfl⟩)
    have card : Fintype.card (Short d) = finrank K (Sp K d) := by
      rw [dim, Fintype.card_congr e]
      rfl
    refine ⟨(basisOfTopLeSpanOfCardEqFinrank v span card).reindex e, fun T k h => ?_⟩
    obtain ⟨⟨a, U⟩, rfl⟩ := e.surjective T
    rw [Basis.reindex_apply, Equiv.symm_apply_apply, coe_basisOfTopLeSpanOfCardEqFinrank]
    rcases h.eq_or_lt with rfl | l
    · rw [stage_top (e ⟨a, U⟩), low_top]
      trivial
    · have hk : k ≤ n := by omega
      have es : stage (e ⟨a, U⟩) k h = stage U k hk := by
        apply Subtype.ext
        change (append ⟨a, U⟩).val k = U.val k
        simp [append, hk]
      rw [es]
      exact low_trans K hk (Nat.le_succ n) (ins K a) _ (hb a.val U k hk)

/-- The line `L_T`: the vectors that lie for each `k` in the part of the restriction to `S_k` that
belongs to the shape of the boxes with the numbers `1, …, k`. -/
def line {d : Shape n} (T : Tab d) : Submodule K (Sp K d) :=
  ⨅ k, ⨅ h : k ≤ n, low K (srep K d) h (stage T k h)

lemma mem_line {d : Shape n} {T : Tab d} {x : Sp K d} :
    x ∈ line K T ↔ ∀ k (h : k ≤ n), x ∈ low K (srep K d) h (stage T k h) := by
  simp [line, Submodule.mem_iInf]

/-- The parts of different shapes are independent, so a line is spanned by its basis vector. -/
lemma line_eq {d : Shape n} (b : Basis (Tab d) K (Sp K d))
    (hb : ∀ (T : Tab d) (k : ℕ) (h : k ≤ n), b T ∈ low K (srep K d) h (stage T k h)) (T : Tab d) :
    line K T = K ∙ b T := by
  apply le_antisymm
  · intro x hx
    have zero (U : Tab d) (ne : U ≠ T) : b.repr x U = 0 := by
      obtain ⟨k, hk, hs⟩ : ∃ k, ∃ h : k ≤ n, stage U k h ≠ stage T k h := by
        by_contra! all
        exact ne (Arche.Lessons.TableauxAndPaths.Tableaux.tabExt fun i hi =>
          congrArg Subtype.val (all i hi))
      let σ := (srep K d).comp (emb hk)
      have fix : E K σ (stage T k hk) x = x := by
        rw [E_part K _ _ ((mem_line K).mp hx k hk), ite_eq_left rfl]
      change b.coord U x = 0
      rw [← fix]
      conv_lhs => rw [← b.sum_repr x]
      rw [map_sum, map_sum]
      refine sum_eq_zero fun S _ => ?_
      rw [map_smul, map_smul, E_part K _ _ (hb S k hk)]
      split_ifs with h
      · have : S ≠ U := by rintro rfl; exact hs h
        rw [Basis.coord_apply, b.repr_self, Finsupp.single_eq_of_ne (Ne.symm this), smul_zero]
      · rw [map_zero, smul_zero]
    rw [← b.sum_repr x, sum_eq_single T (fun U _ ne => by rw [zero U ne, zero_smul])
      (fun h => absurd (mem_univ T) h)]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_singleton_le_iff_mem]
    exact (mem_line K).mpr (hb T)

/-- `grp.symmetric.branching.proof`, step 3: the lines and their sum. -/
theorem lines (d : Shape n) :
    DirectSum.IsInternal (fun T : Tab d => line K T) ∧ ∀ T : Tab d, finrank K (line K T) = 1 := by
  obtain ⟨b, hb⟩ := basis_ex K n d
  have e : (fun T : Tab d => line K T) = fun T => K ∙ b T := funext (line_eq K b hb)
  constructor
  · rw [e]
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      b.linearIndependent.iSupIndep_span_singleton ?_
    rw [← Submodule.span_range_eq_iSup]
    exact b.span_eq
  · intro T
    rw [line_eq K b hb]
    exact finrank_span_singleton (b.ne_zero T)

/-- **`grp.symmetric.branching.proof`.** Let `K` be a field of characteristic `0`. The Specht module
of a diagram `d` with `n+1` boxes is, for the permutations that fix the last label, the direct sum
of the Specht modules of the diagrams that arise from `d` by removing a box. The lines
`L_T`, cut out by the shapes of the boxes with the numbers `1, …, k` for all `k`, are one-dimensional,
and the Specht module is their direct sum over the standard tableaux `T`. -/
theorem branching :
    (∀ (n : ℕ) (d : Shape (n + 1)), Nonempty (Representation.Equiv ((srep K d).comp (emb (Nat.le_succ n)))
      (Representation.directSum fun a : {a : Shape n // Inc 1 a.val d.val} => srep K a.val))) ∧
    ∀ (n : ℕ) (d : Shape n), DirectSum.IsInternal (fun T : Tab d => line K T) ∧
      ∀ T : Tab d, finrank K (line K T) = 1 :=
  ⟨fun _ d => rule K d, fun _ d => lines K d⟩

end
end Arche.Lessons.Symmetric.Branching
