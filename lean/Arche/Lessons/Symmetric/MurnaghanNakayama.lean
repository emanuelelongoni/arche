import Arche.Lessons.Symmetric.Frobenius
import Arche.Lessons.Symmetric.RimHooks
import Arche.Lessons.TableauxAndPaths.UpDown

/-!
# The rule of Murnaghan and Nakayama

Certificate of `grp.symmetric.murnaghan-nakayama.proof`, with `n` variables in Frobenius's formula
and rows numbered from `0`. Rim hooks are defined in `RimHooks.lean`.
-/
namespace Arche.Lessons.Symmetric.MurnaghanNakayama
open Arche.Lessons.Symmetric.Standard Arche.Lessons.Symmetric.Rational
open Arche.Lessons.Symmetric.Submodule Arche.Lessons.Symmetric.Shared
open Arche.Lessons.Symmetric.CycleSums Arche.Lessons.Symmetric.Cauchy
open Arche.Lessons.Symmetric.Frobenius Arche.Lessons.Symmetric.RimHooks
open Arche.Lessons.Symmetric.TabloidModules (rows_sum)
open Finset Equiv
open Arche.Lessons.TableauxAndPaths.Tableaux (Y Shape sz f byRows)
noncomputable section
open Classical
set_option linter.unusedSectionVars false
variable {n n' m r : ℕ} (K : Type) [Field K]

/-! ### The coefficient changes its sign with the exponents -/

lemma diff_perm {A : Type} [CommRing A] (x : Fin m → A) (c : Perm (Fin m)) :
    diff (fun i => x (c i)) = ((Perm.sign c : ℤ) : A) * diff x := by
  rw [diff_sum, diff_sum, mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight c⁻¹) _ _ fun w => ?_
  have e : ∏ i, x (c i) ^ delta (w i) = ∏ i, x i ^ delta ((w * c⁻¹) i) := by
    rw [← Equiv.prod_comp c fun i => x i ^ delta ((w * c⁻¹) i)]
    simp
  rw [e, Equiv.coe_mulRight, ← mul_assoc, Perm.sign_mul, Perm.sign_inv]
  congr 1
  rcases Int.units_eq_one_or (Perm.sign c) with h | h <;> simp [h]

/-- The product `Δ ∏ p_r` over the cycles of `p`. -/
def body (m : ℕ) (p : G n) : MvPolynomial (Fin m) K :=
  diff (fun i : Fin m => (MvPolynomial.X i : MvPolynomial (Fin m) K)) * sums K m p

lemma body_perm (p : G n) (c : Perm (Fin m)) :
    MvPolynomial.rename c (body K m p) = ((Perm.sign c : ℤ) : MvPolynomial (Fin m) K) * body K m p := by
  have h1 : MvPolynomial.rename c (diff fun i : Fin m => (MvPolynomial.X i :
      MvPolynomial (Fin m) K)) = ((Perm.sign c : ℤ) : MvPolynomial (Fin m) K) *
      diff fun i : Fin m => (MvPolynomial.X i : MvPolynomial (Fin m) K) := by
    rw [← diff_perm]
    refine (diff_hom (MvPolynomial.rename (R := K) c).toRingHom _).trans ?_
    congr 1
    funext i
    exact MvPolynomial.rename_X _ _
  have h2 : MvPolynomial.rename c (sums K m p) = sums K m p := by
    refine (prod_hom (MvPolynomial.rename (R := K) c).toRingHom p _).trans ?_
    unfold sums
    refine congrArg (prodCycles p) (funext fun k => ?_)
    change MvPolynomial.rename c _ = _
    rw [map_sum]
    exact (sum_congr rfl fun i _ => by rw [map_pow, MvPolynomial.rename_X]).trans
      (Equiv.sum_comp c fun i => (MvPolynomial.X i : MvPolynomial (Fin m) K) ^ k)
  rw [body, map_mul, h1, h2, mul_assoc]

/-- The coefficient `[l_1, …, l_m]`. -/
def bracket (m : ℕ) (p : G n) (e : Fin m → ℕ) : K :=
  (body K m p).coeff (Finsupp.equivFunOnFinite.symm e)

lemma bracket_perm (p : G n) (c : Perm (Fin m)) (e : Fin m → ℕ) :
    bracket K m p (e ∘ c) = ((Perm.sign c : ℤ) : K) * bracket K m p e := by
  have h := MvPolynomial.coeff_rename_mapDomain c c.injective (body K m p)
    (Finsupp.equivFunOnFinite.symm (e ∘ c))
  have d : (Finsupp.equivFunOnFinite.symm (e ∘ c)).mapDomain c =
      Finsupp.equivFunOnFinite.symm e := by
    ext i
    obtain ⟨j, rfl⟩ := c.surjective i
    rw [Finsupp.mapDomain_apply_of_injective c.injective]
    rfl
  rw [d, body_perm, ← map_intCast (MvPolynomial.C (σ := Fin m) (R := K)),
    MvPolynomial.coeff_C_mul] at h
  exact h.symm

/-- Equal exponents give the coefficient `0`. -/
lemma bracket_zero [CharZero K] (p : G n) (e : Fin m → ℕ) {i j : Fin m} (ne : i ≠ j)
    (h : e i = e j) : bracket K m p e = 0 := by
  have s := bracket_perm K p (swap i j) e
  have : e ∘ swap i j = e := funext fun x => by
    change e (swap i j x) = e x
    by_cases h1 : x = i
    · rw [h1, swap_apply_left, h]
    by_cases h2 : x = j
    · rw [h2, swap_apply_right, h]
    rw [swap_apply_of_ne_of_ne h1 h2]
  rw [this, Perm.sign_swap ne] at s
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at s
  exact self_eq_neg.mp s

variable [CharZero K]

/-- Frobenius's formula with the brackets. -/
lemma char_bracket (a : Shape n) (h : ∀ i, m ≤ i → a.val.rowLen i = 0) (p : G n) :
    (srep K a).character p = bracket K m p (level m a.val.rowLen) :=
  frobenius K a h p

/-- `grp.symmetric.murnaghan-nakayama.proof`, step 1. -/
theorem lower (a : Shape n) (h : ∀ i, m ≤ i → a.val.rowLen i = 0) (p : G n) (p' : G n')
    (cycles : p.partition.parts = r ::ₘ p'.partition.parts) :
    (srep K a).character p = ∑ i : Fin m, if r ≤ level m a.val.rowLen i then
      bracket K m p' (Function.update (level m a.val.rowLen) i (level m a.val.rowLen i - r))
      else 0 := by
  have split : body K m p = body K m p' * ∑ i : Fin m, MvPolynomial.X i ^ r := by
    unfold body sums prodCycles
    rw [cycles, Multiset.map_cons, Multiset.prod_cons]
    ring
  rw [char_bracket K a h, bracket, split, mul_sum, MvPolynomial.coeff_sum]
  refine sum_congr rfl fun i _ => ?_
  let l := level m a.val.rowLen
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial']
  have iff : Finsupp.single i r ≤ Finsupp.equivFunOnFinite.symm l ↔ r ≤ l i := by
    rw [Finsupp.single_le_iff]
    rfl
  by_cases g : r ≤ l i
  · rw [ite_eq_left (iff.mpr g), ite_eq_left g, mul_one, bracket]
    congr 1
    ext j
    change l j - Finsupp.single i r j = Function.update l i (l i - r) j
    by_cases e : j = i
    · subst e
      rw [Finsupp.single_eq_same, Function.update_self]
    · rw [Finsupp.single_eq_of_ne e, Function.update_of_ne e, Nat.sub_zero]
  · rw [ite_eq_right (fun e => g (iff.mp e)), ite_eq_right g]

/-! ### Step 2 -/

lemma anti_rows (a : Y) : Antitone a.rowLen := fun i j => a.rowLen_anti i j

/-- The sum of the decreasing numbers. -/
lemma level_sum (a : Shape n) (h : ∀ i, m ≤ i → a.val.rowLen i = 0) :
    ∑ j, level m a.val.rowLen j = n + ∑ j : Fin m, (m - 1 - j.val) := by
  unfold level
  rw [sum_add_distrib, rows_sum a h]

/-- For a strip with `r` boxes the lowered numbers are those of the smaller diagram, up to a
cycle with `h` exchanges. -/
lemma strip_level {u : Shape n'} {l : Shape n} (hu : ∀ i, m ≤ i → u.val.rowLen i = 0)
    (hl : ∀ i, m ≤ i → l.val.rowLen i = 0) (size : n = n' + r) {i h : ℕ}
    (s : Strip i h u.val.rowLen l.val.rowLen) (hm : i + h < m) (hi : i < m) :
    r ≤ level m l.val.rowLen ⟨i, hi⟩ ∧ ∃ c : Perm (Fin m), Perm.sign c = (-1) ^ h ∧
      Function.update (level m l.val.rowLen) ⟨i, hi⟩ (level m l.val.rowLen ⟨i, hi⟩ - r) ∘ c =
        level m u.val.rowLen := by
  obtain ⟨c, sign, ci, cj⟩ := strip_cycle s hm
  have sl := level_sum l hl
  have su := level_sum u hu
  rw [← Equiv.sum_comp c, ← add_sum_erase _ _ (mem_univ ⟨i + h, hm⟩), ci] at sl
  rw [← add_sum_erase _ _ (mem_univ ⟨i + h, hm⟩)] at su
  have same : ∑ j ∈ univ.erase ⟨i + h, hm⟩, level m l.val.rowLen (c j) =
      ∑ j ∈ univ.erase ⟨i + h, hm⟩, level m u.val.rowLen j :=
    sum_congr rfl fun j hj => cj j (mem_erase.mp hj).1
  have eq : level m l.val.rowLen ⟨i, hi⟩ = level m u.val.rowLen ⟨i + h, hm⟩ + r := by omega
  refine ⟨by omega, c, sign, funext fun j => ?_⟩
  by_cases e : j = ⟨i + h, hm⟩
  · rw [e, Function.comp_apply, ci, Function.update_self]
    omega
  · rw [Function.comp_apply, Function.update_of_ne, cj j e]
    intro g
    exact e (c.injective (g.trans ci.symm))

lemma sign_pow {c : Perm (Fin m)} {h : ℕ} (e : Perm.sign c = (-1) ^ h) :
    ((Perm.sign c : ℤ) : K) = (-1) ^ h := by
  rw [e]
  push_cast
  rfl

/-- The rule, step 2. -/
theorem rule (size : n = n' + r) (a : Shape n) (p : G n) (p' : G n')
    (cycles : p.partition.parts = r ::ₘ p'.partition.parts) :
    (srep K a).character p = ∑ b : Shape n' with RimHook b.val a.val,
      (-1) ^ height b.val a.val * (srep K b).character p' := by
  -- all diagrams have at most `n` rows
  have rows (a : Shape n) : ∀ i, n ≤ i → a.val.rowLen i = 0 := by
    intro i hi
    by_contra g
    have sub : (range (i + 1)).image (fun j => (j, 0)) ⊆ a.val.cells := by
      intro c hc
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hc
      rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
      have := a.val.rowLen_anti j i (Nat.le_of_lt_succ (mem_range.mp hj))
      omega
    have := card_le_card sub
    rw [card_image_of_injective _ fun x y e => congrArg Prod.fst e, card_range] at this
    have h2 : #a.val.cells = n := a.property
    omega
  have rpos : 0 < r := p.partition.parts_pos (by rw [cycles]; exact Multiset.mem_cons_self _ _)
  let l := level n a.val.rowLen
  have la : StrictAnti l := level_anti (anti_rows a.val)
  let hooks := univ.filter fun b : Shape n' => RimHook b.val a.val
  have hookRows {b : Shape n'} (hb : b ∈ hooks) : ∀ i, n ≤ i → b.val.rowLen i = 0 := by
    intro i hi
    by_contra g
    have := (mem_filter.mp hb).2.le (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero g))
    have := YoungDiagram.mem_iff_lt_rowLen.mp this
    rw [rows a i hi] at this
    exact lt_irrefl _ this
  -- the first row of each rim hook
  have ex (b : Shape n') : ∃ i : Fin n, b ∈ hooks → ∃ h, i.val + h < n ∧
      Strip i.val h b.val.rowLen a.val.rowLen := by
    by_cases hb : b ∈ hooks
    · obtain ⟨i, h, s⟩ := strip_of_hook (mem_filter.mp hb).2
      have lt : i + h < n := by
        by_contra! g
        have := s.last
        rw [rows a _ g] at this
        omega
      exact ⟨⟨i, by omega⟩, fun _ => ⟨h, lt, s⟩⟩
    · exact ⟨⟨0, by omega⟩, fun h => absurd h hb⟩
  choose first hfirst using ex
  rw [lower K a (rows a) p p' cycles]
  symm
  refine sum_of_injOn first ?_ (fun _ _ => mem_univ _) ?_ ?_
  · -- the numbers of the smaller diagram are determined by the row
    intro b hb b' hb' e
    obtain ⟨h, hm, s⟩ := hfirst b hb
    obtain ⟨h', hm', s'⟩ := hfirst b' hb'
    obtain ⟨_, c, _, hc⟩ := strip_level (hookRows hb) (rows a) size s hm (first b).isLt
    obtain ⟨_, c', _, hc'⟩ := strip_level (hookRows hb') (rows a) size s' hm' (first b').isLt
    have e : first b = first b' := e
    simp only [Fin.eta] at hc hc'
    rw [← e] at hc'
    have range : Set.range (level n b.val.rowLen) = Set.range (level n b'.val.rowLen) := by
      rw [← hc, ← hc', c.surjective.range_comp, c'.surjective.range_comp]
    have eq := ((level_anti (anti_rows b.val)).range_inj_of_wellFoundedGT
      (level_anti (anti_rows b'.val))).mp range
    apply Subtype.ext
    apply byRows
    intro j
    by_cases hj : j < n
    · have := congrFun eq ⟨j, hj⟩
      simp only [level] at this
      omega
    · rw [hookRows hb j (not_lt.mp hj), hookRows hb' j (not_lt.mp hj)]
  · -- the other rows do not contribute
    intro i _ no
    by_cases g : r ≤ l i
    swap
    · exact ite_eq_right g
    rw [ite_eq_left g]
    by_cases eq : ∃ j ≠ i, l i - r = l j
    · obtain ⟨j, ne, e⟩ := eq
      refine bracket_zero K p' _ ne ?_
      rw [Function.update_of_ne ne, Function.update_self]
      exact e.symm
    · exfalso
      push Not at eq
      obtain ⟨h, u, hm, anti, zero, s, val⟩ := strip_ex (anti_rows a.val) (rows a) i.isLt
        (v := l i - r) (by change l i - r < l i; omega)
        (fun j hj ne => eq ⟨j, hj⟩ fun e => ne (congrArg Fin.val e))
      have len := ofRows_len anti zero
      have s : Strip i.val h (ofRows u anti n).rowLen a.val.rowLen := by rwa [funext len]
      -- the number of the boxes
      have card : sz (ofRows u anti n) = n' := by
        obtain ⟨c, _, ci, cj⟩ := strip_cycle s hm
        have sl := level_sum a (rows a)
        have su := level_sum (⟨ofRows u anti n, rfl⟩ : Shape (sz (ofRows u anti n)))
          (fun j hj => by rw [len, zero j hj])
        rw [← Equiv.sum_comp c, ← add_sum_erase _ _ (mem_univ ⟨i.val + h, hm⟩), ci] at sl
        rw [← add_sum_erase _ _ (mem_univ ⟨i.val + h, hm⟩)] at su
        have same : ∑ j ∈ univ.erase ⟨i.val + h, hm⟩, level n a.val.rowLen (c j) =
            ∑ j ∈ univ.erase ⟨i.val + h, hm⟩, level n (ofRows u anti n).rowLen j :=
          sum_congr rfl fun j hj => cj j (mem_erase.mp hj).1
        have v : level n (ofRows u anti n).rowLen ⟨i.val + h, hm⟩ = l i - r := by
          rw [← val, level, len]
        have li : level n a.val.rowLen ⟨i.val, i.isLt⟩ = l i := rfl
        simp only [] at su
        rw [li] at sl
        omega
      let b : Shape n' := ⟨ofRows u anti n, card⟩
      have hb : b ∈ hooks := mem_filter.mpr ⟨mem_univ _, hook_of_strip s⟩
      obtain ⟨h', _, s'⟩ := hfirst b hb
      exact no ⟨b, hb, Fin.ext (strip_first (anti_rows a.val) s' s)⟩
  · -- sorting the lowered numbers
    intro b hb
    obtain ⟨h, hm, s⟩ := hfirst b hb
    obtain ⟨le, c, sign, hc⟩ := strip_level (hookRows hb) (rows a) size s hm (first b).isLt
    have sq : ((-1 : K) ^ h) * (-1) ^ h = 1 := by rw [← mul_pow]; simp
    rw [ite_eq_left le, char_bracket K b (hookRows hb), ← hc, bracket_perm, sign_pow K sign,
      height_strip s, ← mul_assoc, sq, one_mul]

instance : Unique (Shape 0) := Arche.Lessons.TableauxAndPaths.UpDown.emptyShape

/-- `χ^∅ = 1`. -/
lemma empty_char (b : Shape 0) (p : G 0) : (srep K b).character p = 1 := by
  have h := Arche.Lessons.TableauxAndPaths.SquareSumGrowth.squareSum 0
  rw [Fintype.sum_unique, Subsingleton.elim default b] at h
  have h : f b = 1 := by
    have : f b ^ 2 = 1 := h
    simpa using this
  rw [Subsingleton.elim p 1, Representation.char_one, Classification.dim, h, Nat.cast_one]

/-- **`grp.symmetric.murnaghan-nakayama.proof`.** Let `K` be a field of characteristic `0`, let the
cycles of `p` have the lengths of those of `p'` and the length `r` once more, with fixed points as
cycles of length `1`. The value of the character of `S^a` at `p` is the sum over all diagrams `b`
that remain after the removal of a rim hook with `r` boxes from `a`, of the values of the characters
of `S^b` at `p'`, with the sign given by the height. The character of the empty diagram is `1`. -/
theorem murnaghan_nakayama :
    (∀ {n n' r : ℕ}, n = n' + r → ∀ (a : Shape n) (p : G n) (p' : G n'),
      p.partition.parts = r ::ₘ p'.partition.parts →
      (srep K a).character p = ∑ b : Shape n' with RimHook b.val a.val,
        (-1) ^ height b.val a.val * (srep K b).character p') ∧
    ∀ (b : Shape 0) (p : G 0), (srep K b).character p = 1 :=
  ⟨fun size a p p' cycles => rule K size a p p' cycles, empty_char K⟩

end
end Arche.Lessons.Symmetric.MurnaghanNakayama
