import Arche.Lessons.GroupProofs.FreeUniversal2.CoreGraphs
import Arche.Lessons.GroupProofs.FreeWords1.Shared

/-! The theorem on the Schreier basis, which the text of
`grp.free.basis-from-spanning-tree.proof-schreier-basis-of-the-tree-transversal` cites. It is proved
here by rewriting an element of `H` as a word in the Schreier generators; spanning trees are not
used. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeGraphs1.SchreierBasis

open FreeGroup hiding map_one map_mul map_inv
open Arche.Lessons.GroupProofs.FreeUniversal2.CoreGraphs
open Arche.Lessons.GroupProofs.FreeWords1.Shared

universe u

variable {X : Type u} (H : Subgroup (FreeGroup X))

/-- A Schreier transversal of `H`, given by the representative `r c` of each right coset `c`: the
set `T` of representatives is closed under prefixes of reduced words. -/
structure IsSchreier (r : Cosets H → FreeGroup X) : Prop where
  ofRep ::
  mem : ∀ c, coset H (r c) = c
  pre : ∀ c l l', IsReduced (l ++ l') → r c = mk (l ++ l') → mk l ∈ Set.range r

variable {H} {r : Cosets H → FreeGroup X}

/-- The Schreier generator `γ(t, x) = t x (rep (t x))⁻¹` for `t` the representative of `c`. -/
def gen (r : Cosets H → FreeGroup X) (c : Cosets H) (x : X) : FreeGroup X :=
  r c * of x * (r (move H (of x) c))⁻¹

namespace IsSchreier

variable (h : IsSchreier H r)
include h

theorem move_rep (c : Cosets H) (a : FreeGroup X) : move H a c = coset H (r c * a) := by
  conv_lhs => rw [← h.mem c]
  exact move_coset H a (r c)

/-- An element of `T` is the representative of its own coset. -/
theorem rep_of_mem {a : FreeGroup X} (ha : a ∈ Set.range r) : r (coset H a) = a := by
  obtain ⟨c, rfl⟩ := ha
  rw [h.mem]

theorem rep_one : r (coset H 1) = 1 := by
  classical
  obtain ⟨c, hc⟩ := h.pre (coset H 1) [] (r (coset H 1)).toWord isReduced_toWord mk_toWord.symm
  have h1 : r c = 1 := hc
  rw [← h1, h.rep_of_mem ⟨c, rfl⟩]

/-- Statement 1: `γ(t, x) = 1` exactly when `t x ∈ T`. -/
theorem gen_eq_one_iff (c : Cosets H) (x : X) : gen r c x = 1 ↔ r c * of x ∈ Set.range r := by
  rw [gen, mul_inv_eq_one]
  constructor
  · exact fun h1 => ⟨_, h1.symm⟩
  · intro h1
    rw [h.move_rep, h.rep_of_mem h1]

theorem gen_mem (c : Cosets H) (x : X) : gen r c x ∈ H := by
  have h1 := h.move_rep c (of x)
  rw [← h.mem (move H (of x) c), coset_eq] at h1
  rw [← inv_mem_iff, gen, mul_inv_rev, inv_inv]
  have h2 := H.inv_mem h1
  rwa [mul_inv_rev, inv_inv] at h2

/-- Statement 2: if `t x ∉ T`, the word `t x s⁻¹` with `s` the representative of `t x` is reduced as
written. -/
theorem gen_reduced [DecidableEq X] {c : Cosets H} {x : X} (hx : r c * of x ∉ Set.range r) :
    IsReduced ((r c).toWord ++ (x, true) :: invRev (r (move H (of x) c)).toWord) := by
  rw [isReduced_append, ← List.singleton_append, isReduced_append]
  refine ⟨isReduced_toWord, ⟨IsReduced.singleton, isReduced_invRev isReduced_toWord, ?_⟩, ?_⟩
  · -- if `s` ends with `x`, then `s x⁻¹ ∈ T` lies in the coset of `t`, so it is `t`
    intro a ha b hb hab
    obtain rfl : (x, true) = a := by simpa using ha
    obtain ⟨l, hl⟩ : ∃ l, (r (move H (of x) c)).toWord = l ++ [(x, true)] := by
      rcases List.eq_nil_or_concat (r (move H (of x) c)).toWord with h0 | ⟨l, y, h0⟩
      · rw [h0] at hb
        simp at hb
      · rw [List.concat_eq_append] at h0
        rw [h0, invRev_concat] at hb
        have h1 : bar y = b := by simpa using hb
        refine ⟨l, ?_⟩
        rw [h0, ← bar_bar y, h1, hab, bar_bar]
    have h2 : r (move H (of x) c) = mk (l ++ [(x, true)]) := by rw [← hl, mk_toWord]
    have h3 := h.pre _ l [(x, true)] (hl ▸ isReduced_toWord) h2
    have h4 : mk l * of x = r (move H (of x) c) := by rw [h2, ← mul_mk]; rfl
    have h5 : coset H (mk l) = c := by
      have h6 := congrArg (move H (of x)⁻¹) (h.mem (move H (of x) c))
      rw [← h4, move_coset, mul_inv_cancel_right, move_move, mul_inv_cancel, move_one] at h6
      exact h6
    refine hx ⟨move H (of x) c, ?_⟩
    rw [← h4, ← h.rep_of_mem h3, h5]
  · -- if `t` ends with `x⁻¹`, then `t x` is a prefix of `t`
    intro a ha b hb hab
    obtain rfl : (x, true) = b := by simpa using hb
    obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp ha
    have h1 : a = (x, false) := by rw [← bar_bar a, ← hab]; rfl
    rw [h1] at hl
    have h2 : r c = mk (l ++ [(x, false)]) := by rw [← hl, mk_toWord]
    have h3 := h.pre _ l _ (hl ▸ isReduced_toWord) h2
    refine hx ?_
    rw [h2, ← mul_mk]
    have h4 : mk l * mk [(x, false)] * of x = mk l := inv_mul_cancel_right (mk l) (of x)
    rwa [h4]

end IsSchreier

/-! ### Rewriting -/

/-- The pairs `(t, x)` with `t x ∉ T`. -/
abbrev Pairs (r : Cosets H → FreeGroup X) : Type u :=
  {p : Cosets H × X // r p.1 * of p.2 ∉ Set.range r}

open Classical in
/-- The symbol of the pair `(t, x)`, or `1` if `t x ∈ T`. -/
noncomputable def sym (r : Cosets H → FreeGroup X) (c : Cosets H) (x : X) :
    FreeGroup (Pairs r) :=
  if hp : r c * of x ∉ Set.range r then of ⟨(c, x), hp⟩ else 1

/-- Reading `x` from the coset `c`: record the symbol of `(c, x)` and go to `c x`. -/
noncomputable def step (r : Cosets H → FreeGroup X) (x : X) :
    Equiv.Perm (FreeGroup (Pairs r) × Cosets H) where
  toFun p := (p.1 * sym r p.2 x, move H (of x) p.2)
  invFun p := (p.1 * (sym r (move H (of x)⁻¹ p.2) x)⁻¹, move H (of x)⁻¹ p.2)
  left_inv p := by
    simp only [move_move, mul_inv_cancel, move_one, mul_inv_cancel_right]
  right_inv p := by
    simp only [move_move, inv_mul_cancel, move_one, inv_mul_cancel_right]

/-- Reading a word from left to right. -/
noncomputable def read (r : Cosets H → FreeGroup X) :
    FreeGroup X →* (Equiv.Perm (FreeGroup (Pairs r) × Cosets H))ᵐᵒᵖ :=
  FreeGroup.lift fun x => MulOpposite.op (step r x)

/-- The word in the symbols that is recorded when `a` is read from `c`. -/
noncomputable def rec' (r : Cosets H → FreeGroup X) (a : FreeGroup X) (c : Cosets H) :
    FreeGroup (Pairs r) := ((read r a).unop (1, c)).1

theorem read_apply (a : FreeGroup X) (w : FreeGroup (Pairs r)) (c : Cosets H) :
    (read r a).unop (w, c) = (w * rec' r a c, move H a c) := by
  unfold rec'
  induction a using FreeGroup.induction_on generalizing w c with
  | one => simp [move_one]
  | of x => simp [read, step]
  | inv_of x _ => simp [read, step, Equiv.Perm.inv_def]
  | mul a b ha hb =>
    simp only [map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply]
    rw [ha w c, ha 1 c, hb, hb (1 * _), one_mul, move_move, mul_assoc]

theorem rec_mul (a b : FreeGroup X) (c : Cosets H) :
    rec' r (a * b) c = rec' r a c * rec' r b (move H a c) := by
  have h1 : (read r (a * b)).unop (1, c) = (read r b).unop ((read r a).unop (1, c)) := by
    rw [map_mul]; rfl
  rw [read_apply a 1 c, read_apply b, read_apply, one_mul, one_mul] at h1
  exact congrArg Prod.fst h1

theorem rec_of (x : X) (c : Cosets H) : rec' r (of x) c = sym r c x := by
  simp [rec', read, step]

theorem rec_one (c : Cosets H) : rec' r 1 c = 1 := by simp [rec']

theorem rec_inv (a : FreeGroup X) (c : Cosets H) :
    rec' r a⁻¹ (move H a c) = (rec' r a c)⁻¹ := by
  have h1 := rec_mul (r := r) a a⁻¹ c
  rw [mul_inv_cancel, rec_one] at h1
  exact (inv_eq_of_mul_eq_one_right h1.symm).symm

namespace IsSchreier

variable (h : IsSchreier H r)
include h

/-- Nothing is recorded when an element of `T` is read from the base: all its prefixes lie in
`T`. -/
theorem rec_word (l : List (X × Bool)) (c : Cosets H) (hl : IsReduced l) (hc : r c = mk l) :
    rec' r (mk l) (coset H 1) = 1 := by
  induction l using List.reverseRecOn generalizing c with
  | nil => exact rec_one _
  | append_singleton l y ih =>
    obtain ⟨c', hc'⟩ := h.pre c l [y] hl hc
    have h1 := ih c' (hl.infix ⟨[], [y], rfl⟩) hc'
    have h2 : c' = move H (mk l) (coset H 1) := by
      rw [move_coset, one_mul, ← hc', h.mem]
    rw [← mul_mk, rec_mul, h1, one_mul, ← h2]
    rw [← mul_mk, ← hc'] at hc
    obtain ⟨x, b⟩ := y
    cases b
    · -- the step backwards along the pair of `t x⁻¹` and `x`
      have h3 : c' = move H (of x) c := by
        rw [h.move_rep, hc, show r c' * mk [(x, false)] * of x = r c' from
          inv_mul_cancel_right (r c') (of x), h.mem]
      have h4 : sym r c x = 1 := dite_eq_right fun hn => hn ⟨c', by
        rw [hc]; exact (inv_mul_cancel_right (r c') (of x)).symm⟩
      rw [h3, show (mk [(x, false)] : FreeGroup X) = (of x)⁻¹ from rfl, rec_inv, rec_of, h4,
        inv_one]
    · exact (rec_of x c').trans (dite_eq_right fun hn => hn ⟨c, hc⟩)

theorem rec_rep (c : Cosets H) : rec' r (r c) (coset H 1) = 1 := by
  classical
  have h1 := h.rec_word (r c).toWord c isReduced_toWord mk_toWord.symm
  rwa [mk_toWord] at h1

/-- Reading `γ(t, x)` records the symbol of `(t, x)`. -/
theorem rec_gen (c : Cosets H) (x : X) : rec' r (gen r c x) (coset H 1) = sym r c x := by
  have h1 (c : Cosets H) : move H (r c) (coset H 1) = c := by
    rw [move_coset, one_mul, h.mem]
  rw [gen, rec_mul, rec_mul, h.rec_rep, one_mul, h1, rec_of, ← move_move, h1]
  conv_lhs => rw [← h1 (move H (of x) c)]
  rw [h1 (move H (of x) c), show rec' r (r (move H (of x) c))⁻¹ (move H (of x) c) = 1 from ?_,
    mul_one]
  have h2 := rec_inv (r := r) (r (move H (of x) c)) (coset H 1)
  rwa [h1, h.rec_rep, inv_one] at h2

/-- Replacing the symbols by the Schreier generators turns the record of `a`, read from `c`, into
`t a s⁻¹`, where `t` and `s` represent `c` and `c a`. -/
theorem lift_rec (a : FreeGroup X) (c : Cosets H) :
    lift (fun p : Pairs r => gen r p.1.1 p.1.2) (rec' r a c) = r c * a * (r (move H a c))⁻¹ := by
  have hof (x : X) (c : Cosets H) :
      lift (fun p : Pairs r => gen r p.1.1 p.1.2) (sym r c x) = gen r c x := by
    by_cases hp : r c * of x ∈ Set.range r
    · rw [sym, dite_eq_right (not_not.mpr hp), map_one, (h.gen_eq_one_iff c x).mpr hp]
    · rw [sym, dite_eq_left hp, lift_apply_of]
  induction a using FreeGroup.induction_on generalizing c with
  | one => rw [rec_one, move_one, map_one, mul_one, mul_inv_cancel]
  | of x => rw [rec_of, hof, gen]
  | inv_of x _ =>
    have h1 : c = move H (of x) (move H (of x)⁻¹ c) := by
      rw [move_move, inv_mul_cancel, move_one]
    have h2 := rec_inv (r := r) (of x) (move H (of x)⁻¹ c)
    rw [← h1] at h2
    rw [h2, rec_of, map_inv, hof, gen, ← h1]
    simp [mul_assoc]
  | mul a b ha hb =>
    rw [rec_mul, map_mul, ha, hb, move_move]
    simp only [mul_assoc, inv_mul_cancel_left]

/-- Statements 3 and 4: the Schreier generators of the pairs `(t, x)` with `t x ∉ T` are pairwise
different and are a free basis of `H`. -/
theorem exists_basis : ∃ b : FreeGroupBasis (Pairs r) H, ∀ p, (b p : FreeGroup X) =
    gen r p.1.1 p.1.2 := by
  let φ : FreeGroup (Pairs r) →* H := lift fun p => ⟨gen r p.1.1 p.1.2, h.gen_mem _ _⟩
  have hφ (w : FreeGroup (Pairs r)) :
      (φ w : FreeGroup X) = lift (fun p : Pairs r => gen r p.1.1 p.1.2) w := by
    have h1 : H.subtype.comp φ = lift (fun p : Pairs r => gen r p.1.1 p.1.2) := by
      ext p
      simp [φ]
    exact DFunLike.congr_fun h1 w
  have hbase (a : H) : move H a.1 (coset H 1) = coset H 1 := (move_base H a.1).mpr a.2
  let κ : H →* FreeGroup (Pairs r) :=
    { toFun a := rec' r a.1 (coset H 1)
      map_one' := rec_one _
      map_mul' a b := by
        change rec' r (a.1 * b.1) _ = _
        rw [rec_mul, hbase] }
  have h1 : κ.comp φ = MonoidHom.id _ := by
    ext p
    change rec' r (φ (of p)).1 (coset H 1) = of p
    rw [hφ, lift_apply_of, h.rec_gen]
    exact dite_eq_left p.2
  have h2 (a : H) : φ (κ a) = a := by
    refine Subtype.ext ((hφ _).trans ?_)
    change lift _ (rec' r a.1 (coset H 1)) = a.1
    rw [h.lift_rec, hbase, h.rep_one, one_mul, inv_one, mul_one]
  let e : FreeGroup (Pairs r) ≃* H :=
    { φ with invFun := κ, left_inv := DFunLike.congr_fun h1, right_inv := h2 }
  exact ⟨⟨e.symm⟩, fun p => (hφ (of p)).trans lift_apply_of⟩

end IsSchreier

end Arche.Lessons.GroupProofs.FreeGraphs1.SchreierBasis
