import Arche.Lessons.Braids.LinkGroupDef
import Arche.Lessons.Braids.Jones
import Arche.Lessons.Knots.KnotGroup

/-! # The group of a closed braid

A word with `m` letters is a map `w : Fin m → Fin (n-1) × Bool`, as in `Jones`; `(i, true)` is `σ_i`
and `(i, false)` its inverse. The closed braid `D_w` is a diagram in the sense of `Knots.Diagram`,
and its group is the one of the certificate of `top.knots.group`. -/

namespace Arche.Lessons.Braids.LinkGroup
open LinkGroupDef Knots.Diagram Knots.KnotGroup

variable {n m : ℕ} {H : Type} [Group H]

/-! ### Step 1: the diagram -/

/-- The piece of the diagram in the position `j` between the letters `k` and `k+1`. -/
abbrev Piece (m n : ℕ) : Type := Fin (m + 1) × Fin n

/-- A piece as a wire of the diagram. The number `c` of its component plays no role for the group. -/
def wr (c : Piece m n → ℕ) (a : Piece m n) : Wire (Piece m n) := ⟨a, c a⟩

/-- The part of the diagram at the letter `k`: the crossing, the upper strand, which goes on without
an interruption, and the strands that do not take part in the crossing. In `cross s x y z` the upper
arc is `x`, the lower strand comes from `y` and goes on as `z`, and `s` tells whether the crossing is
positive. -/
def letterCode (c : Piece m n → ℕ) (w : Fin m → Fin (n - 1) × Bool) (k : Fin m) :
    Code (Piece m n) :=
  (if (w k).2 then
    [.straight (wr c (k.succ, lo (w k).1)) (wr c (k.castSucc, hi (w k).1)),
      .cross true (wr c (k.castSucc, hi (w k).1)) (wr c (k.castSucc, lo (w k).1))
        (wr c (k.succ, hi (w k).1))]
  else
    [.straight (wr c (k.succ, hi (w k).1)) (wr c (k.castSucc, lo (w k).1)),
      .cross false (wr c (k.castSucc, lo (w k).1)) (wr c (k.castSucc, hi (w k).1))
        (wr c (k.succ, lo (w k).1))]) ++
  ((List.finRange n).filter fun j => j ≠ lo (w k).1 ∧ j ≠ hi (w k).1).map fun j =>
    .straight (wr c (k.succ, j)) (wr c (k.castSucc, j))

/-- The closed braid `D_w`: the letters, and the curves that join the right ends to the left ends. -/
def closed (c : Piece m n → ℕ) (w : Fin m → Fin (n - 1) × Bool) : Code (Piece m n) :=
  (List.finRange m).flatMap (letterCode c w) ++
    (List.finRange n).map fun j => .straight (wr c (Fin.last m, j)) (wr c (0, j))

/-- The relations at one letter, where `a` and `a'` are the generators before and after it. -/
def Letter (l : Fin (n - 1) × Bool) (a a' : Fin n → H) : Prop :=
  (if l.2 then a' (lo l.1) = a (hi l.1) ∧
      a' (hi l.1) = a (hi l.1) * a (lo l.1) * (a (hi l.1))⁻¹
    else a' (hi l.1) = a (lo l.1) ∧
      a' (lo l.1) = (a (lo l.1))⁻¹ * a (hi l.1) * a (lo l.1)) ∧
  ∀ j, j ≠ lo l.1 → j ≠ hi l.1 → a' j = a j

/-- Step 1. The relations of the group of `D_w` are the listed ones. -/
lemma valid_iff (c : Piece m n → ℕ) (w : Fin m → Fin (n - 1) × Bool) (f : Piece m n → H) :
    Valid Knots.KnotGroup.act (closed c w) f ↔
      (∀ k : Fin m, Letter (w k) (fun j => f (k.castSucc, j)) fun j => f (k.succ, j)) ∧
        ∀ j, f (Fin.last m, j) = f (0, j) := by
  have L : ∀ k, (∀ q ∈ letterCode c w k, holds Knots.KnotGroup.act f q) ↔
      Letter (w k) (fun j => f (k.castSucc, j)) fun j => f (k.succ, j) := by
    intro k
    simp only [letterCode, Letter, List.forall_mem_append, List.forall_mem_map, List.mem_filter,
      List.mem_finRange, true_and, decide_eq_true_eq, and_imp]
    refine and_congr ?_ (by simp [holds, wr])
    cases (w k).2 <;> simp only [holds, wr, Knots.KnotGroup.act, Bool.false_eq_true, ↓reduceIte,
      List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, inv_inv]
    all_goals exact and_congr_right fun _ => eq_comm
  simp only [Valid, closed, List.forall_mem_append, List.forall_mem_map, List.mem_flatMap,
    List.mem_finRange, true_and, forall_exists_index, forall_const]
  refine and_congr ?_ (by simp [holds, wr])
  rw [forall_comm]
  exact forall_congr' L

/-! ### Step 2 -/

/-- The automorphism `ι` with `x_j ↦ x_j⁻¹`. -/
def ι (n : ℕ) : FreeGroup (Fin n) →* FreeGroup (Fin n) := FreeGroup.lift fun j => (.of j)⁻¹

@[simp] lemma ι_of (j : Fin n) : ι n (.of j) = (.of j)⁻¹ := FreeGroup.lift_apply_of ..

@[simp] lemma ι_ι (z : FreeGroup (Fin n)) : ι n (ι n z) = z := by
  have : (ι n).comp (ι n) = .id _ := FreeGroup.ext_hom _ _ fun j => by simp
  exact DFunLike.congr_fun this z

/-- The braid of one letter. -/
def br (l : Fin (n - 1) × Bool) : Braid n := if l.2 then σ l.1 else (σ l.1)⁻¹

/-- Step 2. The relations at a letter say `a_{k,j} = α(ι w_k ι(x_j))`. -/
lemma letter_iff (l : Fin (n - 1) × Bool) (α : FreeGroup (Fin n) →* H) (a' : Fin n → H) :
    Letter l (fun j => α (.of j)) a' ↔
      ∀ j, a' j = α (ι n (Braids.act n (br l) (ι n (.of j)))) := by
  obtain ⟨i, b⟩ := l
  have ne : lo i ≠ hi i := by simp [Fin.ext_iff]
  have gen : ∀ j, Braids.act n (σ i) (.of j) = if j = lo i then .of (hi i)
      else if j = hi i then (.of (hi i))⁻¹ * .of (lo i) * .of (hi i) else .of j := fun j => by
    rw [act_σ, ← X_val j, sAut_X, ← X_val (hi i), ← X_val (lo i)]
    simp only [Fin.ext_iff, lo_val, hi_val]
  have inv : ∀ j, Braids.act n (σ i)⁻¹ (.of j) = if j = hi i then .of (lo i)
      else if j = lo i then .of (lo i) * .of (hi i) * (.of (lo i))⁻¹ else .of j := fun j => by
    have e : Braids.act n (σ i)⁻¹ (.of j) = sInv i (.of j) := by rw [map_inv, act_σ]; rfl
    rw [e, ← X_val j, sInv_X, ← X_val (hi i), ← X_val (lo i)]
    simp only [Fin.ext_iff, lo_val, hi_val]
  cases b
  · simp only [Letter, br, Bool.false_eq_true, ↓reduceIte, ι_of, map_inv (Braids.act n _), inv]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩ j
      split_ifs with e1 e2
      · subst e1; simp [h1]
      · subst e2; simp [h2, mul_assoc]
      · simp [h3 j e2 e1]
    · intro h
      refine ⟨⟨by simp [h], by simp [h, ne, mul_assoc]⟩, fun j e1 e2 => by simp [h, e1, e2]⟩
  · simp only [Letter, br, ↓reduceIte, ι_of, map_inv (Braids.act n _), gen]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩ j
      split_ifs with e1 e2
      · subst e1; simp [h1]
      · subst e2; simp [h2, mul_assoc]
      · simp [h3 j e1 e2]
    · intro h
      refine ⟨⟨by simp [h], by simp [h, ne.symm, mul_assoc]⟩, fun j e1 e2 => by simp [h, e1, e2]⟩

/-! ### Step 3 -/

/-- The braid `w_1 ⋯ w_k`. -/
def pre (w : Fin m → Fin (n - 1) × Bool) (k : ℕ) : Braid n :=
  ((List.ofFn fun k => br (w k)).take k).prod

lemma pre_zero (w : Fin m → Fin (n - 1) × Bool) : pre w 0 = 1 := by simp [pre]

lemma pre_succ (w : Fin m → Fin (n - 1) × Bool) (k : Fin m) :
    pre w (k + 1) = pre w k * br (w k) := by
  rw [pre, List.prod_take_succ _ _ (by simp)]
  simp [pre]

lemma pre_last (w : Fin m → Fin (n - 1) × Bool) : pre w m = Jones.braid w := by
  rw [pre, List.take_of_length_le (by simp)]; rfl

/-- The relations at the letters express all generators by `a_{0,1}, …, a_{0,n}`. -/
lemma expressed {w : Fin m → Fin (n - 1) × Bool} {f : Piece m n → H}
    (h : ∀ k : Fin m, Letter (w k) (fun j => f (k.castSucc, j)) fun j => f (k.succ, j))
    (k : Fin (m + 1)) (j : Fin n) :
    f (k, j) = FreeGroup.lift (fun j => f (0, j))
      (ι n (Braids.act n (pre w k) (ι n (.of j)))) := by
  induction k using Fin.induction generalizing j with
  | zero =>
    rw [Fin.val_zero, pre_zero, map_one, MulAut.one_apply, ι_ι, FreeGroup.lift_apply_of]
  | succ k ih =>
    let α : FreeGroup (Fin n) →* H := (FreeGroup.lift fun j => f (0, j)).comp
      ((ι n).comp ((Braids.act n (pre w k)).toMonoidHom.comp (ι n)))
    have e : (fun j => f (k.castSucc, j)) = fun j => α (.of j) := funext fun j => ih j
    have := h k
    rw [e, letter_iff] at this
    rw [this j, Fin.val_succ, pre_succ, map_mul]
    simp only [α, MonoidHom.comp_apply, ι_ι]
    rfl

/-- The images of the pieces in `G_β`. -/
def image (w : Fin m → Fin (n - 1) × Bool) (a : Piece m n) : G (Jones.braid w) :=
  proj _ (Braids.act n (pre w a.1) (ι n (.of a.2)))

lemma image_valid (c : Piece m n → ℕ) (w : Fin m → Fin (n - 1) × Bool) :
    Valid Knots.KnotGroup.act (closed c w) (image w) := by
  rw [valid_iff]
  refine ⟨fun k => ?_, fun j => ?_⟩
  · let α : FreeGroup (Fin n) →* G (Jones.braid w) :=
      (proj _).comp ((Braids.act n (pre w k)).toMonoidHom.comp (ι n))
    have e : (fun j => image w (k.castSucc, j)) = fun j => α (.of j) := rfl
    rw [e, letter_iff]
    intro j
    simp only [α, MonoidHom.comp_apply, ι_ι]
    change proj _ (Braids.act n (pre w (k.succ : Fin (m + 1))) _) = _
    rw [Fin.val_succ, pre_succ, map_mul]
    rfl
  · change proj _ (Braids.act n (pre w (Fin.last m : Fin (m + 1))) _) =
      proj _ (Braids.act n (pre w (0 : Fin (m + 1))) _)
    rw [Fin.val_last, pre_last, proj_act, Fin.val_zero, pre_zero, map_one, MulAut.one_apply]

/-- The homomorphism from the free group to the group of `D_w` with `x_j ↦ a_{0,j}⁻¹`. -/
def back (c : Piece m n → ℕ) (w : Fin m → Fin (n - 1) × Bool) :
    FreeGroup (Fin n) →* PiD (closed c w) :=
  (FreeGroup.lift fun j => gen (closed c w) (0, j)).comp (ι n)

lemma back_of (c : Piece m n → ℕ) (w : Fin m → Fin (n - 1) × Bool) (j : Fin n) :
    back c w (.of j) = (gen (closed c w) (0, j))⁻¹ := by simp [back]

/-- `β(x_j) = x_j` holds for the elements `a_{0,j}⁻¹`. -/
lemma back_rel (c : Piece m n → ℕ) (w : Fin m → Fin (n - 1) × Bool) (j : Fin n) :
    back c w (Braids.act n (Jones.braid w) (.of j)) = back c w (.of j) := by
  obtain ⟨h1, h2⟩ := (valid_iff c w _).1 (generators (closed c w))
  have := expressed h1 (Fin.last m) j
  rw [h2, Fin.val_last, pre_last, ι_of, map_inv, map_inv, map_inv] at this
  rw [back_of, this, inv_inv]; rfl

/-- Step 3. The isomorphism. -/
def iso (c : Piece m n → ℕ) (w : Fin m → Fin (n - 1) × Bool) :
    PiD (closed c w) ≃* G (Jones.braid w) :=
  (Knots.KnotGroup.lift (image w) (image_valid c w)).toMulEquiv
    (LinkGroupDef.lift _ (back c w) (back_rel c w))
    (by
      obtain ⟨h1, -⟩ := (valid_iff c w _).1 (generators (closed c w))
      refine PresentedGroup.ext fun a => ?_
      obtain ⟨k, j⟩ := a
      change LinkGroupDef.lift _ (back c w) (back_rel c w)
        (Knots.KnotGroup.lift (image w) (image_valid c w) (gen (closed c w) (k, j))) = gen (closed c w) (k, j)
      rw [lift_gen, expressed h1 k j]
      have : (LinkGroupDef.lift _ (back c w) (back_rel c w)).comp (proj _) = back c w :=
        FreeGroup.ext_hom _ _ fun i => lift_x (Jones.braid w) (back c w) (back_rel c w) i
      exact DFunLike.congr_fun this _)
    (by
      refine LinkGroupDef.hom_ext fun i => ?_
      rw [MonoidHom.comp_apply, lift_x, back_of, map_inv, lift_gen, image, Fin.val_zero, pre_zero,
        map_one, MulAut.one_apply, ι_of, map_inv, inv_inv, proj_of]
      rfl)

lemma iso_gen (c : Piece m n → ℕ) (w : Fin m → Fin (n - 1) × Bool) (a : Piece m n) :
    iso c w (gen _ a) = image w a := by
  change Knots.KnotGroup.lift (image w) (image_valid c w) (gen (closed c w) a) = _
  rw [lift_gen]

lemma iso_left (c : Piece m n → ℕ) (w : Fin m → Fin (n - 1) × Bool) (j : Fin n) :
    iso c w (gen _ (0, j)) = (x _ j)⁻¹ := by
  rw [iso_gen, image, Fin.val_zero, pre_zero, map_one, MulAut.one_apply, ι_of, map_inv, proj_of]

/-- The generator of every piece goes to a conjugate of some `x_j⁻¹`. -/
lemma iso_conj (c : Piece m n → ℕ) (w : Fin m → Fin (n - 1) × Bool) (a : Piece m n) :
    ∃ j, IsConj (x _ j)⁻¹ (iso c w (gen _ a)) := by
  obtain ⟨j, hj⟩ := act_conj_gen (pre w a.1) a.2
  refine ⟨j, ?_⟩
  rw [iso_gen, image, ι_of, map_inv, map_inv]
  obtain ⟨g, hg⟩ := isConj_iff.1 (((proj (Jones.braid w)).map_isConj hj))
  refine isConj_iff.2 ⟨g, ?_⟩
  rw [← hg, proj_of]; group

/-! ### Step 4 -/

/-- If two products agree and all factors but one agree, then the last factors agree as well. -/
lemma cancel_factor : ∀ {n : ℕ} {f g : Fin n → H} (_ : (List.ofFn f).prod = (List.ofFn g).prod)
    (j : Fin n) (_ : ∀ i, i ≠ j → f i = g i), f j = g j
  | 0, _, _, _, j, _ => j.elim0
  | n + 1, f, g, h, j, hj => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons] at h
    cases j using Fin.cases with
    | zero =>
      have : (fun i : Fin n => f i.succ) = fun i => g i.succ :=
        funext fun i => hj _ (Fin.succ_ne_zero i)
      rw [this] at h
      exact mul_right_cancel h
    | succ j =>
      rw [hj 0 (Fin.succ_ne_zero j).symm] at h
      exact cancel_factor (mul_left_cancel h) j fun i hi => hj _ fun e => hi (Fin.succ_injective _ e)

/-- Step 4. Each relation follows from the others. -/
lemma superfluous (b : Braid n) (j : Fin n) :
    relator b j ∈ Subgroup.normalClosure (relator b '' {i | i ≠ j}) := by
  set N := Subgroup.normalClosure (relator b '' {i | i ≠ j})
  let π := QuotientGroup.mk' N
  have h : ∀ i, i ≠ j → π (Braids.act n b (.of i)) = π (.of i) := fun i hi => by
    have : π (relator b i) = 1 :=
      (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨i, hi, rfl⟩)
    rw [relator, map_mul, map_inv, mul_inv_eq_one] at this
    exact this.symm
  have pr := congrArg π (act_prod b)
  rw [map_list_prod, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn,
    List.map_ofFn] at pr
  have := cancel_factor pr j h
  rw [← QuotientGroup.eq_one_iff (N := N)]
  change π (relator b j) = 1
  rw [relator, map_mul, map_inv, mul_inv_eq_one]
  exact this.symm

/-- `grp.braids.link-group.proof`. -/
theorem link_group (n : ℕ) :
    -- (a) for every word `w` and the closed diagram `D_w`
    (∀ (m : ℕ) (w : Fin m → Fin (n - 1) × Bool) (c : Piece m n → ℕ),
      ∃ f : PiD (closed c w) ≃* G (Jones.braid w),
        (∀ i, f (gen (closed c w) (0, i)) = (x (Jones.braid w) i)⁻¹) ∧
        ∀ a, ∃ j, IsConj (x (Jones.braid w) j)⁻¹ (f (gen (closed c w) a))) ∧
    -- every braid is given by a word
    (∀ b : Braid n, ∃ (m : ℕ) (w : Fin m → Fin (n - 1) × Bool), Jones.braid w = b) ∧
    -- (b) each relation follows from the others
    ∀ (b : Braid n) (j : Fin n),
      relator b j ∈ Subgroup.normalClosure (relator b '' {i | i ≠ j}) ∧
      Subgroup.normalClosure (relator b '' {i | i ≠ j}) = Subgroup.normalClosure (rels b) := by
  refine ⟨fun m w c => ⟨iso c w, iso_left c w, iso_conj c w⟩, Jones.braid_surjective,
    fun b j => ⟨superfluous b j, le_antisymm
      (Subgroup.normalClosure_mono (Set.image_subset_range _ _)) ?_⟩⟩
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨i, rfl⟩
  by_cases hi : i = j
  · rw [hi]; exact superfluous b j
  · exact Subgroup.subset_normalClosure ⟨i, hi, rfl⟩

end Arche.Lessons.Braids.LinkGroup
