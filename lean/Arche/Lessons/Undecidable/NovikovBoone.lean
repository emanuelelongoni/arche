import Arche.Lessons.Undecidable.Shared
import Arche.Lessons.Undecidable.Tower
import Arche.Lessons.Undecidable.ModularHalting

/-! Step 5 of grp.undecidable.novikov-boone.proof: the group with the last letter `k`. -/
namespace Arche.Lessons.Undecidable.NovikovBoone
open Shared BaseGroup ModularMachine Tower

/-- The word `x⁻ʳ y⁻ˢ t xʳ yˢ`. The letters `x`, `y`, `t` have the numbers `0`, `1`, `2`. -/
def tw (r s : ℕ) : Word := neg 0 r ++ neg 1 s ++ pos 2 1 ++ pos 0 r ++ pos 1 s

/-- The relation `x_i u x_i⁻¹ = v`. -/
def conj (i : ℕ) (u v : Word) : Word := pos i 1 ++ u ++ neg i 1 ++ inv v

/-- The three relations for the letter `x_i` that belongs to a quadruple. -/
def letterRels (m i : ℕ) (q : Quad) : List Word :=
  [conj i (tw q.1 q.2.1) (if q.2.2.2 then tw q.2.2.1 0 else tw 0 q.2.2.1),
    conj i (pos 0 m) (pos 0 (if q.2.2.2 then m ^ 2 else 1)),
    conj i (pos 1 m) (pos 1 (if q.2.2.2 then 1 else m ^ 2))]

/-- The generators `x, y, t, r_1, …, r_n, k` and the relations of `G`. -/
def G (M : Machine) : Code :=
  (4 + M.quads.length,
    conj 0 (pos 1 1) (pos 1 1) ::
      M.quads.flatMap (fun q => letterRels M.m (3 + M.quads.idxOf q) q) ++
      (List.range (M.quads.length + 1)).map fun j =>
        conj (3 + M.quads.length) (pos (2 + j) 1) (pos (2 + j) 1))

/-- The word `k t(α, β) k⁻¹ t(α, β)⁻¹`. -/
def test (M : Machine) (α β : ℕ) : Word := conj (3 + M.quads.length) (tw α β) (tw α β)

lemma lt_conj {n i : ℕ} {u v : Word} (hi : i < n) (hu : ∀ l ∈ u, l.1 < n) (hv : ∀ l ∈ v, l.1 < n) :
    ∀ l ∈ conj i u v, l.1 < n := by
  intro l hl
  simp only [conj, List.mem_append] at hl
  rcases hl with ((hl | hl) | hl) | hl
  · simp only [pos, List.mem_replicate] at hl; rw [hl.2]; exact hi
  · exact hu l hl
  · simp only [neg, List.mem_replicate] at hl; rw [hl.2]; exact hi
  · obtain ⟨a, ha, e⟩ := mem_inv hl; rw [← e]; exact hv a ha

lemma lt_pos {n i k : ℕ} (hi : i < n) : ∀ l ∈ pos i k, l.1 < n := by
  intro l hl
  simp only [pos, List.mem_replicate] at hl; rw [hl.2]; exact hi

lemma lt_tw {n : ℕ} (hn : 3 ≤ n) (r s : ℕ) : ∀ l ∈ tw r s, l.1 < n := by
  intro l hl
  simp only [tw, pos, neg, List.mem_append, List.mem_replicate] at hl
  rcases hl with (((hl | hl) | hl) | hl) | hl <;> rw [hl.2] <;> dsimp <;> omega

lemma G_wf (M : Machine) : WF (G M) := by
  intro r hr
  have h4 : (G M).1 = 4 + M.quads.length := rfl
  simp only [G, List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_range] at hr
  rcases hr with rfl | ⟨q, hq, hr⟩ | ⟨j, hj, rfl⟩
  · exact lt_conj (by omega) (lt_pos (by omega)) (lt_pos (by omega))
  · have := List.idxOf_lt_length_of_mem hq
    simp only [letterRels, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · refine lt_conj (by omega) (lt_tw (by omega) _ _) ?_
      split <;> exact lt_tw (by omega) _ _
    · exact lt_conj (by omega) (lt_pos (by omega)) (lt_pos (by omega))
    · exact lt_conj (by omega) (lt_pos (by omega)) (lt_pos (by omega))
  · exact lt_conj (by omega) (lt_pos (by omega)) (lt_pos (by omega))

section values
variable {H : Type*} [Group H] (e : ℕ → H)

lemma ev_conj (i : ℕ) (u v : Word) : ev e (conj i u v) = 1 ↔ e i * ev e u * (e i)⁻¹ = ev e v := by
  simp only [conj, ev_append, ev_pos, ev_neg, ev_inv, pow_one, mul_inv_eq_one]

variable (κ : K →* H) (hx : e 0 = κ (xy 1 0)) (hy : e 1 = κ (xy 0 1)) (ht : e 2 = κ (tt 1))

include hx in
lemma pow_x (n : ℕ) : e 0 ^ n = κ (xy n 0) := by rw [hx, ← map_pow, xy_pow]; simp
include hy in
lemma pow_y (n : ℕ) : e 1 ^ n = κ (xy 0 n) := by rw [hy, ← map_pow, xy_pow]; simp

include hx hy ht
lemma ev_tw (r s : ℕ) : ev e (tw r s) = κ (T (r, s)) := by
  have : xy (r : ℤ) s = xy r 0 * xy 0 s := by rw [xy_mul]; simp
  have h2 : xy (r : ℤ) s = xy 0 s * xy r 0 := by rw [xy_mul]; simp
  simp only [tw, ev_append, ev_pos, ev_neg, pow_x e κ hx, pow_y e κ hy, ht, pow_one, T]
  conv_rhs => rw [map_mul, map_mul, map_inv, h2, map_mul, mul_inv_rev, ← map_mul, ← h2, this,
    map_mul]
  simp only [mul_assoc]

/-- The three relations for a quadruple say that the letter conjugates `A_i` to `B_i` by `φ_i`. -/
lemma letterRels_iff (M : Machine) (i : ℕ) (q : Quad) :
    (∀ r ∈ letterRels M.m i q, ev e r = 1) ↔
      ∀ k, e i * κ (src M q k) * (e i)⁻¹ = κ (tgt M q k) := by
  have h1 : src M q (tt 1) = T (q.1, q.2.1) := ψ_t _ _ _ _
  have h2 : src M q (xy 1 0) = xy M.m 0 := by rw [src, ψ_xy]; simp
  have h3 : src M q (xy 0 1) = xy 0 M.m := by rw [src, ψ_xy]; simp
  have h1' : tgt M q (tt 1) = if q.2.2.2 then T (q.2.2.1, (0 : ℕ)) else T ((0 : ℕ), q.2.2.1) := by
    unfold tgt; split <;> exact ψ_t _ _ _ _
  have h2' : tgt M q (xy 1 0) = xy (if q.2.2.2 then M.m ^ 2 else 1 : ℕ) 0 := by
    unfold tgt; split <;> rw [ψ_xy] <;> simp
  have h3' : tgt M q (xy 0 1) = xy 0 (if q.2.2.2 then 1 else M.m ^ 2 : ℕ) := by
    unfold tgt; split <;> rw [ψ_xy] <;> simp
  have key : (∀ r ∈ letterRels M.m i q, ev e r = 1) ↔
      e i * κ (src M q (tt 1)) * (e i)⁻¹ = κ (tgt M q (tt 1)) ∧
      e i * κ (src M q (xy 1 0)) * (e i)⁻¹ = κ (tgt M q (xy 1 0)) ∧
      e i * κ (src M q (xy 0 1)) * (e i)⁻¹ = κ (tgt M q (xy 0 1)) := by
    simp only [letterRels, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      ev_conj, ev_pos, h1, h2, h3, h1', h2', h3', pow_x e κ hx, pow_y e κ hy,
      ev_tw e κ hx hy ht]
    refine and_congr_left fun _ => ?_
    split <;> rw [ev_tw e κ hx hy ht]
  rw [key]
  constructor
  · rintro ⟨a, b, c⟩ k
    have : ((MulAut.conj (e i)).toMonoidHom.comp κ).comp (src M q) = κ.comp (tgt M q) :=
      ext b c a
    exact DFunLike.congr_fun this k
  · exact fun h => ⟨h _, h _, h _⟩
end values

section group
variable (M : Machine) {H : Type*} [Group H] (e : ℕ → H) (κ : K →* H) (hx : e 0 = κ (xy 1 0))
  (hy : e 1 = κ (xy 0 1)) (ht : e 2 = κ (tt 1))
include hx hy ht

/-- What the relations of `G` say in a group. -/
lemma rels_iff : (∀ r ∈ (G M).2, ev e r = 1) ↔
    (∀ q ∈ M.quads, ∀ k, e (3 + M.quads.idxOf q) * κ (src M q k) * (e (3 + M.quads.idxOf q))⁻¹ =
      κ (tgt M q k)) ∧
    ∀ j < M.quads.length + 1, Commute (e (3 + M.quads.length)) (e (2 + j)) := by
  have h0 : ev e (conj 0 (pos 1 1) (pos 1 1)) = 1 := by
    rw [ev_conj, ev_pos, pow_one, hx, hy, ← map_mul, ← map_inv, ← map_mul, xy_mul, xy_inv, xy_mul]
    simp
  simp only [G, List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_range, or_imp, forall_and, forall_eq, h0, true_and, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, ev_conj, ev_pos, pow_one, mul_inv_eq_iff_eq_mul]
  refine and_congr ⟨fun h q hq => ?_, fun h r q hq hr => ?_⟩ Iff.rfl
  · simpa only [mul_inv_eq_iff_eq_mul] using
      (letterRels_iff e κ hx hy ht M _ q).mp fun r hr => h r q hq hr
  · exact (letterRels_iff e κ hx hy ht M _ q).mpr (by
      simpa only [mul_inv_eq_iff_eq_mul] using h q hq) r hr
end group

/-- The word `k t(α, β) k⁻¹ t(α, β)⁻¹` is `1` in `G` if and only if the machine reaches `(0, 0)`
from `(α, β)`. -/
theorem test_iff (M : Machine) (h0 : StopsAtZero M) (α β : ℕ) :
    ev (gen (G M)) (test M α β) = 1 ↔ (α, β) ∈ H₀ M := by
  constructor
  · intro h
    obtain ⟨L, _, κ, r, hκ, hr, hU⟩ := tower M h0 M.quads fun _ h => h
    let U : Subgroup L := Subgroup.closure (κ '' Cl (Z M) ∪ r '' {q | q ∈ M.quads})
    let N := HNNExtension L U U (MulEquiv.refl U)
    let κ' : K →* N := HNNExtension.of.comp κ
    let n := M.quads.length
    -- the values of the generators in the last extension
    let e : ℕ → N := fun i => if i = 0 then κ' (xy 1 0) else if i = 1 then κ' (xy 0 1)
      else if i = 2 then κ' (tt 1) else if h : i - 3 < n then HNNExtension.of (r M.quads[i - 3])
      else if i = 3 + n then HNNExtension.t else 1
    have ek : e (3 + n) = HNNExtension.t := by
      simp only [e]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        dite_eq_right (by omega), ite_eq_left trivial]
    have er (q) (hq : q ∈ M.quads) : e (3 + M.quads.idxOf q) = HNNExtension.of (r q) := by
      have := List.idxOf_lt_length_of_mem hq
      have h' : M.quads.idxOf q < n := this
      simp only [e]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        dite_eq_left (by omega)]
      simp
    have hrel : ∀ s ∈ (G M).2, ev e s = 1 := by
      rw [rels_iff M e κ' rfl rfl rfl]
      constructor
      · intro q hq k
        rw [er q hq]
        simp only [κ', MonoidHom.comp_apply, ← map_mul, ← map_inv, hr q hq k]
      · intro j hj
        change Commute (e (3 + n)) _
        rw [ek]
        have key : ∃ u ∈ U, e (2 + j) = HNNExtension.of u := by
          rcases j with _ | j
          · refine ⟨κ (tt 1), Subgroup.subset_closure (Or.inl ⟨_, ?_, rfl⟩), rfl⟩
            have : T (0, 0) ∈ Cl (Z M) :=
              T_mem _ ((mem_Z M 0 0).mpr Relation.ReflTransGen.refl)
            simpa [T, xy_zero] using this
          · have hj : j < n := by omega
            refine ⟨r M.quads[j], Subgroup.subset_closure
              (Or.inr ⟨_, List.getElem_mem hj, rfl⟩), ?_⟩
            have : 2 + (j + 1) - 3 = j := by omega
            simp [e, this, hj]
            omega
        obtain ⟨u, hu, eu⟩ := key
        rw [eu]
        exact HNNExtension.t_mul_of (φ := MulEquiv.refl U) ⟨u, hu⟩
    have big (i : ℕ) (hi : (G M).1 ≤ i) : e i = 1 := by
      have hi : 4 + n ≤ i := hi
      simp only [e]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        dite_eq_right (by omega), ite_eq_right (by omega)]
    have h' : ev e (test M α β) = 1 := by
      rw [← lift_ev (G M) e big hrel, h, map_one]
    rw [test, ev_conj, ev_tw e κ' rfl rfl rfl, ← mul_inv_eq_one] at h'
    change e (3 + n) * _ * (e (3 + n))⁻¹ * _ = 1 at h'
    rw [ek] at h'
    have := (StableLetter.commutes_iff U _).mp h'
    have := hU _ this
    rwa [T_mem_iff, mem_Z] at this
  · intro h
    let e := gen (G M)
    have rel : ∀ r ∈ (G M).2, ev e r = 1 := fun r hr => relation _ hr
    have hc : Commute (e 0) (e 1) := by
      have := rel (conj 0 (pos 1 1) (pos 1 1)) List.mem_cons_self
      rw [ev_conj, ev_pos, pow_one, mul_inv_eq_iff_eq_mul] at this
      exact this
    let κ : K →* Grp (G M) := out (e 0) (e 1) (e 2) hc
    have hx : e 0 = κ (xy 1 0) := by simp [κ]
    have hy : e 1 = κ (xy 0 1) := by simp [κ]
    have ht : e 2 = κ (tt 1) := by simp [κ]
    obtain ⟨h1, h2⟩ := (rels_iff M e κ hx hy ht).mp rel
    -- `t(α, β)` is in the subgroup of the elements that commute with `k`
    have := reach M κ (fun q => e (3 + M.quads.idxOf q)) h1
      (Subgroup.centralizer {e (3 + M.quads.length)}) ?_ ?_ (α, β) h
    · rw [Subgroup.mem_centralizer_singleton_iff] at this
      change ev e _ = 1
      rw [test, ev_conj, ev_tw e κ hx hy ht, mul_inv_eq_iff_eq_mul]
      exact this.symm
    · rw [Subgroup.mem_centralizer_singleton_iff, ← ht]
      exact (h2 0 (by omega)).symm.eq
    · intro q hq
      rw [Subgroup.mem_centralizer_singleton_iff]
      have := List.idxOf_lt_length_of_mem hq
      have := h2 (M.quads.idxOf q + 1) (by omega)
      rw [show 2 + (M.quads.idxOf q + 1) = 3 + M.quads.idxOf q by omega] at this
      exact this.symm.eq

/-! ### A program writes down the word -/
lemma computable_power (i : ℕ) (b : Bool) :
    Primrec fun k : ℕ => (List.replicate k (i, b) : Word) := by
  refine (Primrec.list_map Primrec.list_range (Primrec.const (i, b)).to₂).of_eq fun k => ?_
  simp

lemma computable_test (M : Machine) : Computable fun p : ℕ × ℕ => test M p.1 p.2 := by
  have app : Computable₂ fun a b : Word => a ++ b := Primrec.list_append.to_comp
  have f (i : ℕ) (b : Bool) : Computable fun p : ℕ × ℕ => (List.replicate p.1 (i, b) : Word) :=
    ((computable_power i b).comp Primrec.fst).to_comp
  have s (i : ℕ) (b : Bool) : Computable fun p : ℕ × ℕ => (List.replicate p.2 (i, b) : Word) :=
    ((computable_power i b).comp Primrec.snd).to_comp
  have h : Computable fun p : ℕ × ℕ => tw p.1 p.2 :=
    app.comp (app.comp (app.comp (app.comp (f 0 false) (s 1 false)) (Computable.const _))
      (f 0 true)) (s 1 true)
  exact app.comp (app.comp (app.comp (Computable.const _) h) (Computable.const _))
    (computable_inv.comp h)

/-- Step 5. If `H₀(M)` is not decidable, the word problem of `G` is not decidable. -/
theorem last (M : Machine) (h0 : StopsAtZero M) (h : ¬ ComputablePred fun x => x ∈ H₀ M) :
    ¬ WordProblemDecidable (G M) := by
  rintro ⟨d, hd, hdG⟩
  refine h (ComputablePred.computable_iff.mpr ⟨_, hd.comp (computable_test M), ?_⟩)
  funext ⟨α, β⟩
  rw [← test_iff M h0 α β, ← hdG]
  have h4 : (G M).1 = 4 + M.quads.length := rfl
  exact lt_conj (by omega) (lt_tw (by omega) _ _) (lt_tw (by omega) _ _)

/-- grp.undecidable.novikov-boone.proof. There are finitely many generators and relations such that
for the group that they define no program decides for each word in the generators and their inverses
whether it is `1`. -/
theorem novikovBoone : ∃ p : Code, WF p ∧ ¬ WordProblemDecidable p := by
  obtain ⟨M, h0, h⟩ := ModularHalting.modularHalting
  exact ⟨G M, G_wf M, last M h0 h⟩

end Arche.Lessons.Undecidable.NovikovBoone
