import Arche.Lessons.HardTours.VertexCover
import Arche.Lessons.Complexity.SubsetSum
import Arche.Lessons.SumCheck.Modular
import Arche.Lessons.Next.N13NearlyBest.HalfBag
import Arche.Lessons.Next.N13NearlyBest.Machine
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Three conclusions `P = NP`

A good approximation for the number of colours, a scheme for vertex covers whose time is polynomial
in the size and in `1/ε`, and an exact method for the bag would each decide an NP-complete problem.
Polynomial time is time on a finite stack machine, and inputs are words, as in the lessons on
complexity.
-/

namespace Arche.Lessons.Next.N13NearlyBest.Gaps

open Function Polynomial TauCeti.Computability TauCeti.BitString
open Arche.Lessons.Complexity
open Arche.Lessons.Complexity.Loops (Word)
open Computability (encodeNat)
open GraphsCode
open HardTours
open HardTours.CoverMatching (IsCover tau tau_le exists_tau)
open HardTours.TourHardness (tourWord encodeNat_inj)

/-- `P = NP`. -/
abbrev PEqNP : Prop := {L : Language Bool | InP L} = {L | InNP L}

/-! ### Colours -/

/-- The least number of colours. -/
noncomputable def chi {V : Type*} (G : SimpleGraph V) : ℕ := sInf {k | G.Colorable k}

lemma chi_colorable {N : ℕ} (G : SimpleGraph (Fin N)) : G.Colorable (chi G) :=
  Nat.sInf_mem (s := {k | G.Colorable k}) ⟨N, by simpa using G.colorable_of_fintype⟩

/-- The function `A` on words gives for each graph with at least one vertex a colouring by natural
numbers with at most `c` times the least number of colours. The word lists the colours of the
vertices `0, 1, …`. -/
def ColourGuarantee (A : Word → Word) (c : ℝ) : Prop :=
  ∀ N, 1 ≤ N → ∀ G : SimpleGraph (Fin N), ∃ f : Fin N → ℕ, (∀ i j, G.Adj i j → f i ≠ f j) ∧
    A (graphWord G) = listWord (List.ofFn fun i => encodeNat (f i)) ∧
    ((Finset.univ.image f).card : ℝ) ≤ c * chi G

/-- Step 1: at most three colours are used exactly if three colours are enough. -/
lemma three_iff {N : ℕ} {G : SimpleGraph (Fin N)} {c : ℝ} (hc : c < 4 / 3) {f : Fin N → ℕ}
    (hf : ∀ i j, G.Adj i j → f i ≠ f j) (h : ((Finset.univ.image f).card : ℝ) ≤ c * chi G) :
    (Finset.univ.image f).card ≤ 3 ↔ chi G ≤ 3 := by
  constructor
  · -- no colouring has fewer than `chi G` colours
    intro h3
    refine le_trans (Nat.sInf_le ?_) h3
    have C : G.Coloring (Finset.univ.image f) := SimpleGraph.Coloring.mk
      (fun i => ⟨f i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
      fun e he => hf _ _ e (congrArg Subtype.val he)
    simpa using C.colorable
  · intro h3
    have h3' : (chi G : ℝ) ≤ 3 := by exact_mod_cast h3
    have : ((Finset.univ.image f).card : ℝ) < 4 := by
      refine h.trans_lt ?_
      rcases (Nat.cast_nonneg (α := ℝ) (chi G)).eq_or_lt with e | e
      · rw [← e]; norm_num
      · nlinarith
    have : (Finset.univ.image f).card < 4 := by exact_mod_cast this
    omega

lemma mem_threeCol_iff {N : ℕ} (G : SimpleGraph (Fin N)) :
    graphWord G ∈ threeCol ↔ chi G ≤ 3 := by
  rw [GraphsClique.mem_threeCol]
  constructor
  · rintro ⟨c, hc⟩
    exact Nat.sInf_le (SimpleGraph.Coloring.mk c fun {i j} e => hc i j e).colorable
  · intro h
    obtain ⟨C⟩ := (chi_colorable G).mono h
    exact ⟨C, fun i j e => C.valid e⟩

/-- comb.approx.colour-gap.proof. -/
theorem colour_gap {c : ℝ} (_ : 1 ≤ c) (hc : c < 4 / 3) {A : Word → Word} (hA : IsPolyTime A)
    (h : ColourGuarantee A c) : PEqNP := by
  refine NpFacts.p_eq_np Graphs.threeCol_complete (inP_iff_poly.mpr ?_)
  -- the word is a graph, and it has no vertices or at most three colours are used
  let ans (x : Word) : Bool := decide (rewrite (readList x) = x) &&
    (decide (readList x = []) || decide ((nub (readList (A x))).length ≤ 3))
  refine ⟨ans, (Poly.eq (Poly.rewrite (by fun_prop)) .id).and ((Poly.eq (by fun_prop)
    (.const _)).or (SumCheck.Modular.poly_le (.const 3)
      (Poly.length (Poly.nub (Poly.readList (Poly.ofPolyTime hA)))))), fun x => ?_⟩
  by_cases hx : rewrite (readList x) = x
  swap
  · refine iff_of_false ?_ (by simp [ans, hx])
    rintro ⟨N, G, rfl, -⟩
    exact hx (by rw [readList_graphWord, rewrite_matrix])
  obtain ⟨N, G, rfl⟩ : ∃ (N : ℕ) (G : SimpleGraph (Fin N)), x = graphWord G :=
    ⟨_, readGraph (readList x), by rw [graphWord_readGraph, hx]⟩
  simp only [ans, hx, decide_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine iff_of_true ⟨0, G, rfl, fun i => i.elim0, fun i => i.elim0⟩ (.inl ?_)
    rw [readList_graphWord]; simp [GraphsCode.matrix]
  · obtain ⟨f, hf, e, hle⟩ := h N hN G
    have ne : readList (graphWord G) ≠ [] := by
      rw [readList_graphWord]; intro h0
      have := congrArg List.length h0
      simp [GraphsCode.matrix] at this; omega
    have count : (nub (readList (A (graphWord G)))).length = (Finset.univ.image f).card := by
      rw [e, readList_listWord, length_nub]
      have : (List.ofFn fun i => encodeNat (f i)).toFinset =
          (Finset.univ.image f).image encodeNat := by ext w; simp
      rw [this, Finset.card_image_of_injective _ fun a b h => encodeNat_inj.mp h]
    rw [mem_threeCol_iff, count, three_iff hc hf hle]
    simp [ne]

/-! ### A scheme for vertex covers -/

/-- The input: the numerator and the denominator of `ε` in binary form, and the graph. -/
noncomputable def schemeWord {N : ℕ} (G : SimpleGraph (Fin N)) (ε : ℚ) : Word :=
  pair (pair (encodeNat ε.num.toNat) (encodeNat ε.den)) (graphWord G)

/-- The machine `M` writes, for each graph and each rational `ε` with `0 < ε ≤ 1`, a vertex cover
with at most `(1 + ε) τ(G)` elements. The number of its steps is at most `T n m`, where `n` is the
length of the word of the graph and `m` is the integer with `1/ε ≤ m < 1/ε + 1`. -/
def Scheme (M : Turing.TM2ComputableAux Bool Bool) (T : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N : ℕ) (G : SimpleGraph (Fin N)) (ε : ℚ), 0 < ε → ε ≤ 1 →
    ∃ l : List (Fin N), l.Nodup ∧ IsCover G l.toFinset ∧
      (l.length : ℚ) ≤ (1 + ε) * tau G ∧
      Machine.Writes M (schemeWord G ε) (tourWord l) (T (graphWord G).length ⌈1 / ε⌉₊)

/-- A bound by a polynomial in two variables is one by a polynomial in their sum. -/
lemma exists_bound (P : Polynomial (Polynomial ℕ)) :
    ∃ R : Polynomial ℕ, ∀ n m, (P.eval (C m)).eval n ≤ R.eval (n + m) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨R, hR⟩ := hp
    obtain ⟨R', hR'⟩ := hq
    exact ⟨R + R', fun n m => by
      simp only [eval_add]; exact Nat.add_le_add (hR n m) (hR' n m)⟩
  | monomial k a =>
    refine ⟨a * X ^ k, fun n m => ?_⟩
    simp only [eval_monomial, eval_mul, eval_pow, eval_C, eval_X]
    exact Nat.mul_le_mul (eval_mono a (Nat.le_add_right n m))
      (Nat.pow_le_pow_left (Nat.le_add_left m n) k)

lemma writes_mono {M : Turing.TM2ComputableAux Bool Bool} {x y : Word} {t t' : ℕ}
    (h : Machine.Writes M x y t) (ht : t ≤ t') : Machine.Writes M x y t' :=
  h.map fun h => ⟨h.toEvalsTo, h.steps_le_m.trans ht⟩

lemma tau_le_card {N : ℕ} (G : SimpleGraph (Fin N)) : tau G ≤ N := by
  have := tau_le (G := G) (C := Finset.univ) fun _ _ _ => .inl (Finset.mem_univ _)
  simpa using this

/-- Step 1: for `ε = 1/(n+1)` the cover is a smallest one. -/
lemma exact_cover {N : ℕ} {G : SimpleGraph (Fin N)} {l : List (Fin N)} (hn : l.Nodup)
    (hl : IsCover G l.toFinset) (h : (l.length : ℚ) ≤ (1 + 1 / ((N : ℚ) + 1)) * tau G) :
    l.length = tau G := by
  have low := tau_le hl
  rw [List.toFinset_card_of_nodup hn] at low
  have t : (tau G : ℚ) < (N : ℚ) + 1 := by
    have := tau_le_card G
    exact_mod_cast Nat.lt_succ_of_le this
  have : (1 + 1 / ((N : ℚ) + 1)) * tau G < tau G + 1 := by
    have p : (0 : ℚ) < (N : ℚ) + 1 := by positivity
    have : 1 / ((N : ℚ) + 1) * tau G < 1 := by
      rw [one_div_mul_eq_div, div_lt_one p]; exact t
    linarith
  have : (l.length : ℚ) < (tau G + 1 : ℕ) := by push_cast; linarith
  have : l.length < tau G + 1 := by exact_mod_cast this
  omega

/-- comb.approx.no-scheme.proof. The time is bounded by a polynomial `∑ a_{ij} n^i m^j`, given as a
polynomial `P` in `m` with coefficients that are polynomials in `n`. -/
theorem no_scheme {M : Turing.TM2ComputableAux Bool Bool} {P : Polynomial (Polynomial ℕ)}
    (h : Scheme M fun n m => (P.eval (C m)).eval n) : PEqNP := by
  classical
  refine NpFacts.p_eq_np VertexCover.vertexCover_complete (inP_iff_poly.mpr ?_)
  -- the bound is not larger than a polynomial in `n + m`
  obtain ⟨R, hR⟩ := exists_bound P
  -- the graph of an input, and `ε = 1/(n+1)`
  let N (x : Word) : ℕ := (range (VertexCover.graphOf x)).length
  let G (x : Word) : SimpleGraph (Fin (N x)) := readGraph (VertexCover.graphOf x)
  let ε (x : Word) : ℚ := ((N x + 1 : ℕ) : ℚ)⁻¹
  have pos (x) : (0 : ℚ) < (N x + 1 : ℕ) := by positivity
  have num (x) : (ε x).num = 1 := Rat.inv_natCast_num_of_pos (Nat.succ_pos _)
  have den (x) : (ε x).den = N x + 1 := Rat.inv_natCast_den_of_pos (Nat.succ_pos _)
  have ceil (x) : ⌈1 / ε x⌉₊ = N x + 1 := by
    rw [one_div, inv_inv, Nat.ceil_natCast]
  choose l nodup cover size writes using fun x => h (N x) (G x) (ε x) (inv_pos.mpr (pos x))
    (inv_le_one_of_one_le₀ (by push_cast; linarith [(Nat.cast_nonneg (N x) : (0 : ℚ) ≤ N x)]))
  -- its input and a word with the length of its time are computed in polynomial time
  let u (x : Word) : Word := rewrite (VertexCover.graphOf x) ++
    true :: (range (VertexCover.graphOf x)).flatMap fun _ => [true]
  have pr : Poly fun x => rewrite (VertexCover.graphOf x) := Poly.rewrite VertexCover.poly_graphOf
  have pN : Poly fun x => N x + 1 :=
    Poly.add (Poly.length (Poly.range VertexCover.poly_graphOf)) (.const 1)
  have pu : Poly u := pr.append (Poly.cons (.const true)
    (Poly.joinWords (Poly.range VertexCover.poly_graphOf) (f := fun _ _ => [true]) (.const _)))
  have lu (x) : (u x).length = (graphWord (G x)).length + (N x + 1) := by
    have : ∀ L : List Word, (L.flatMap fun _ => [true]).length = L.length := by
      intro L; induction L <;> simp_all
    rw [graphWord_readGraph]; simp only [u, List.length_append, List.length_cons, this]; rfl
  have pl : Poly fun x => tourWord (l x) := by
    refine Machine.poly_of_writes (g := fun x => schemeWord (G x) (ε x))
      (c := fun x => List.replicate (R.eval (u x).length) true) ?_ (Poly.clock R pu) M fun x => ?_
    · have := Poly.pair (Poly.pair (Poly.const (encodeNat 1)) pN.digits) pr
      convert this using 2 with x
      rw [schemeWord, num, den, graphWord_readGraph]; rfl
    · refine writes_mono (writes x) ?_
      rw [List.length_replicate, lu, ceil]; exact hR _ _
  -- the answer: compare the number of the elements with `k`
  refine ⟨fun x => VertexCover.isInput x &&
    decide ((readList (tourWord (l x))).length ≤ VertexCover.number x),
    VertexCover.poly_isInput.and (SumCheck.Modular.poly_le VertexCover.poly_number
      (Poly.length (Poly.readList pl))), fun x => ?_⟩
  by_cases hx : VertexCover.isInput x = true
  swap
  · refine iff_of_false ?_ (by simp [hx])
    rintro ⟨N, G, k, rfl, -⟩
    exact hx (VertexCover.isInput_iff.mpr ⟨N, G, k, rfl⟩)
  have hl : (l x).length = tau (G x) := exact_cover (nodup x) (cover x) (by
    have := size x
    simpa only [ε, one_div, Nat.cast_add, Nat.cast_one] using this)
  obtain ⟨N', G', k, rfl⟩ := VertexCover.isInput_iff.mp hx
  have same : tau G' = tau (G (pair (encodeNat k) (graphWord G'))) := by
    refine GraphsClique.graphWord_inj (fun _ H => tau H =
      tau (G (pair (encodeNat k) (graphWord G')))) (H := G (pair (encodeNat k) (graphWord G'))) ?_ rfl
    rw [graphWord_readGraph, VertexCover.graphOf_pair, rewrite_matrix]
  dsimp only
  rw [VertexCover.mem_vertexCover, hx, Bool.true_and, decide_eq_true_iff,
    VertexCover.number_pair, tourWord, readList_listWord, List.length_map, hl, ← same]
  constructor
  · rintro ⟨C, hC, hk⟩; exact (tau_le hC).trans hk
  · intro hk
    obtain ⟨C, hC, e⟩ := exists_tau G'
    exact ⟨C, hC, e ▸ hk⟩

/-! ### An exact method for the bag -/

/-- The input: `W`, the weights and the values, all in binary form. -/
def bagWord {n : ℕ} (w v : Fin n → ℕ) (W : ℕ) : Word :=
  pair (encodeNat W) (pair (listWord (List.ofFn fun i => encodeNat (w i)))
    (listWord (List.ofFn fun i => encodeNat (v i))))

/-- The function `A` on words gives the best value for all inputs. -/
def ComputesOpt (A : Word → Word) : Prop :=
  ∀ (n : ℕ) (w v : Fin n → ℕ) (W opt : ℕ), 1 ≤ n → (∀ i, 0 < w i) → (∀ i, 0 < v i) → 0 < W →
    (∀ i, w i ≤ W) → HalfBag.IsOpt w v W opt → A (bagWord w v W) = encodeNat opt

lemma exists_opt {n : ℕ} (w v : Fin n → ℕ) (W : ℕ) : ∃ opt, HalfBag.IsOpt w v W opt := by
  classical
  let S := (Finset.univ : Finset (Finset (Fin n))).filter fun I => ∑ i ∈ I, w i ≤ W
  obtain ⟨I, hI, h⟩ := S.exists_max_image (fun I => ∑ i ∈ I, v i) ⟨∅, by simp [S]⟩
  refine ⟨_, ⟨I, by simpa [S] using hI, rfl⟩, ?_⟩
  rintro _ ⟨J, hJ, rfl⟩
  exact h J (by simpa [S] using hJ)

open SubsetSum in
/-- Numbers larger than `s` do not occur in a sum `s`. -/
lemma solvable_filter (as : List ℕ) (s : ℕ) :
    Solvable as s ↔ Solvable (as.filter fun a => decide (a ≤ s)) s := by
  rw [Solvable, Solvable, ← SubsetSumTable.sublist_iff, ← SubsetSumTable.sublist_iff]
  constructor
  · rintro ⟨zs, h, e⟩
    refine ⟨zs, ?_, e⟩
    have := h.filter fun a => decide (a ≤ s)
    rwa [List.filter_eq_self.mpr fun a ha => by
      simpa [e] using List.single_le_sum (fun _ _ => Nat.zero_le _) a ha] at this
  · rintro ⟨zs, h, e⟩; exact ⟨zs, h.trans List.filter_sublist, e⟩

open SubsetSum in
/-- comb.approx.knapsack, part (a). -/
theorem knapsack_a {A : Word → Word} (hA : IsPolyTime A) (h : ComputesOpt A) : PEqNP := by
  refine NpFacts.p_eq_np subsetSum_complete (inP_iff_poly.mpr ?_)
  let as (x : Word) : List ℕ := (readSum x).1
  let s (x : Word) : ℕ := (readSum x).2
  let bs (x : Word) : List ℕ := (as x).filter fun a => decide (a ≤ s x)
  let W (x : Word) : Word := pair (encodeNat (s x)) (pair (listWord ((bs x).map encodeNat))
    (listWord ((bs x).map encodeNat)))
  let ok (x : Word) : Bool := decide (sumWord (as x) (s x) = x) &&
    ((as x).all (fun a => decide (1 ≤ a)) && decide (1 ≤ s x))
  let ans (x : Word) : Bool := ok x && (!decide (bs x = []) && decide (value (A (W x)) = s x))
  have pas : Poly as := Poly.map (Poly.readList (Poly.cut .id).snd') (f := fun _ w => value w)
    (Poly.value (by fun_prop))
  have ps : Poly s := Poly.value (Poly.cut .id).fst'
  have pbs : Poly bs := Poly.filter pas (f := fun x a => decide (a ≤ s x))
    (SumCheck.Modular.poly_le (ps.comp (by fun_prop)) (by fun_prop))
  have pl : Poly fun x => listWord ((bs x).map encodeNat) :=
    Poly.listWord (Poly.map pbs (f := fun _ a => encodeNat a) (Poly.digits (by fun_prop)))
  have pW : Poly W := Poly.pair ps.digits (Poly.pair pl pl)
  have pok : Poly ok := (Poly.eq (Poly.sumWord pas ps) .id).and
    ((Poly.all pas (f := fun _ a => decide (1 ≤ a))
      (SumCheck.Modular.poly_le (by fun_prop) (.const 1))).and
        (SumCheck.Modular.poly_le ps (.const 1)))
  refine ⟨ans, pok.and ((Poly.eq pbs (.const _)).not.and
    (Poly.eq (Poly.value ((Poly.ofPolyTime hA).comp pW)) ps)), fun x => ?_⟩
  by_cases hx : ok x = true
  swap
  · refine iff_of_false ?_ (by simp [ans, hx])
    rintro ⟨as', s', h1, h2, rfl, -⟩
    refine hx ?_
    simp only [ok, as, s, readSum_sumWord, decide_true, Bool.true_and, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq]
    exact ⟨h1, h2⟩
  have hx' := hx
  simp only [ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hx'
  obtain ⟨ex, h1, h2⟩ := hx'
  have mem : x ∈ subsetSum ↔ Solvable (bs x) (s x) := by
    conv_lhs => rw [← ex]
    rw [mem_subsetSum h1 h2]; exact solvable_filter _ _
  rw [mem]
  simp only [ans, hx, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq]
  -- if no number is left, the answer is no
  by_cases h0 : bs x = []
  · refine iff_of_false ?_ fun h => h.1 h0
    rw [h0]; rintro ⟨I, hI⟩
    have : I = ∅ := Finset.eq_empty_of_forall_notMem fun i _ => i.elim0
    subst this
    simp at hI; omega
  -- the things have the weights and the values `a_i`
  let f (i : Fin (bs x).length) : ℕ := (bs x)[i]
  have hf (i) : 0 < f i ∧ f i ≤ s x := by
    have := List.getElem_mem i.2
    have := List.mem_filter.mp (this : (bs x)[i.val] ∈ (as x).filter fun a => decide (a ≤ s x))
    exact ⟨h1 _ this.1, of_decide_eq_true this.2⟩
  obtain ⟨opt, hopt⟩ := exists_opt f f (s x)
  have eW : W x = bagWord f f (s x) := by
    have : (bs x).map encodeNat = List.ofFn fun i => encodeNat (f i) := by
      refine List.ext_getElem (by simp) fun i _ _ => by simp [f]
    rw [bagWord, ← this]
  have eA : value (A (W x)) = opt := by
    rw [eW, h _ f f (s x) opt (List.length_pos_iff.mpr h0) (fun i => (hf i).1) (fun i => (hf i).1)
      h2 (fun i => (hf i).2) hopt, value_encodeNat]
  rw [eA]
  -- the best value is `s` exactly if some of the numbers have the sum `s`
  obtain ⟨I, hI, e⟩ := hopt.1
  constructor
  · rintro ⟨J, hJ⟩
    exact ⟨h0, le_antisymm (e ▸ hI) (hopt.2 ⟨J, hJ.le, hJ⟩)⟩
  · rintro ⟨-, h3⟩
    exact ⟨I, e.trans h3⟩

end Arche.Lessons.Next.N13NearlyBest.Gaps
