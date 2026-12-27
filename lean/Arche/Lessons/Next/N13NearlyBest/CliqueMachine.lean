import Arche.Lessons.HardTours.TourHardness
import Arche.Lessons.SumCheck.Modular
import Arche.Lessons.Next.N13NearlyBest.CliquePower
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# For cliques, near once is near always

Part (b) of `comb.approx.clique-power`: for a fixed `k` a machine writes the graph `G^k`, calls the
given approximation, and takes the largest set of entries at one place.
-/

namespace Arche.Lessons.Next.N13NearlyBest.CliqueMachine

open Function Polynomial TauCeti.Computability TauCeti.BitString
open Arche.Lessons.Complexity
open Arche.Lessons.Complexity.Loops (Word)
open Computability (encodeNat)
open GraphsCode
open HardTours.TourHardness (tourWord encodeNat_inj range_graph Poly.wordLength)
open CliquePower (power entries entries_clique box_clique exists_large)

/-- The function `A` on words gives, for each graph with at least one vertex, a clique with at
least `β` times the largest number of elements. -/
def Guarantee (A : Word → Word) (β : ℝ) : Prop :=
  ∀ N, 1 ≤ N → ∀ G : SimpleGraph (Fin N), ∃ l : List (Fin N), l.Nodup ∧
    G.IsClique (l.toFinset : Finset (Fin N)) ∧ A (graphWord G) = tourWord l ∧
    β * G.cliqueNum ≤ l.length

/-! ### The power as a word -/

/-- All lists with `k` entries from `L`. -/
def tuples (L : List Word) : ℕ → List (List Word)
  | 0 => [[]]
  | k + 1 => L.flatMap fun u => (tuples L k).map (u :: ·)

lemma mem_tuples {L : List Word} : ∀ {k : ℕ} {t : List Word},
    t ∈ tuples L k ↔ t.length = k ∧ ∀ u ∈ t, u ∈ L
  | 0, t => by simp only [tuples, List.mem_singleton]; constructor
               · rintro rfl; simp
               · exact fun h => List.eq_nil_of_length_eq_zero h.1
  | k + 1, t => by
    simp only [tuples, List.mem_flatMap, List.mem_map, mem_tuples (k := k)]
    constructor
    · rintro ⟨u, hu, t, ⟨h1, h2⟩, rfl⟩
      simpa [h1, hu] using h2
    · rintro ⟨h1, h2⟩
      cases t with
      | nil => simp at h1
      | cons u t =>
        exact ⟨u, h2 u (by simp), t, ⟨by simpa using h1, fun v hv => h2 v (by simp [hv])⟩, rfl⟩

/-- The entry at the place `i`. -/
def at' (i : ℕ) (x : List Word) : Word := (x[i]?).getD []

/-- Two different lists are joined if at each place the entries are equal or joined. -/
def rel (M : List Word) (k : ℕ) (x y : List Word) : Bool :=
  !decide (x = y) && (List.range k).all fun i =>
    decide (at' i x = at' i y) || joined M (at' i x) (at' i y)

lemma rel_symm (M : List Word) (k : ℕ) (x y) : rel M k x y = rel M k y x := by
  simp only [rel, joined_symm M (at' _ x), eq_comm]
lemma rel_irrefl (M : List Word) (k : ℕ) (x) : rel M k x x = false := by simp [rel]

/-- The power of the graph with the matrix `M`; its vertices are the places in the list of all
`k`-tuples. -/
def powerGraph (M : List Word) (k : ℕ) : SimpleGraph (Fin (tuples (range M) k).length) :=
  listGraph (tuples (range M) k) (rel M k) (rel_symm M k) (rel_irrefl M k)

/-! ### Back from the clique in the power -/

/-- The lists whose numbers are given. -/
def chosen (V : List (List Word)) (I : List Word) : List (List Word) :=
  ((places V).filter fun p => decide (encodeNat p.1.length ∈ I)).map Prod.snd

/-- The different entries at the place `i`. -/
def column (C : List (List Word)) (i : ℕ) : List Word := nub (C.map (at' i))

/-- The longest one of the columns `0, …, k - 1`. -/
def longest (C : List (List Word)) : ℕ → List Word
  | 0 => []
  | k + 1 => if decide ((longest C k).length ≤ (column C k).length) then column C k
    else longest C k

lemma longest_spec (C : List (List Word)) : ∀ k, 1 ≤ k →
    (∃ i < k, longest C k = column C i) ∧ ∀ i < k, (column C i).length ≤ (longest C k).length
  | 0, h => absurd h (by omega)
  | k + 1, _ => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have : longest C 1 = column C 0 := by simp [longest]
      exact ⟨⟨0, by omega, this⟩, fun i hi => by rw [this, show i = 0 by omega]⟩
    · obtain ⟨⟨i, hi, e⟩, h⟩ := longest_spec C k hk
      by_cases c : (longest C k).length ≤ (column C k).length
      · have r : longest C (k + 1) = column C k := by simp [longest, c]
        refine ⟨⟨k, by omega, r⟩, fun j hj => ?_⟩
        rw [r]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        exacts [(h j hj).trans c, le_rfl]
      · have r : longest C (k + 1) = longest C k := by simp [longest, c]
        refine ⟨⟨i, by omega, r.trans e⟩, fun j hj => ?_⟩
        rw [r]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        exacts [h j hj, (not_le.mp c).le]

/-- The new method. -/
def improve (A : Word → Word) (k : ℕ) (x : Word) : Word :=
  let V := tuples (range (readList x)) k
  let I := readList (A (listWord (table V (rel (readList x) k))))
  listWord ((longest (chosen V I) k).map fun u => encodeNat u.length)

/-! ### Polynomial time -/

section
variable {α : Type} [Coded α]

lemma Poly.tuples {L : α → List Word} (hL : Poly L) (k : ℕ) : Poly fun a => tuples (L a) k := by
  induction k with
  | zero => exact .const _
  | succ k ih =>
    refine Poly.flatMap hL (f := fun a u => (CliqueMachine.tuples (L a) k).map (u :: ·)) ?_
    exact Poly.map (α := α × Word) (l := fun p => CliqueMachine.tuples (L p.1) k)
      (ih.comp (by fun_prop)) (f := fun p t => p.2 :: t) (Poly.listCons (by fun_prop) (by fun_prop))

lemma Poly.at' (i : ℕ) {x : α → List Word} (hx : Poly x) : Poly fun a => at' i (x a) := by
  have := (Poly.get hx (.const (ones i))).optElim (.const []) (s := fun _ (w : Word) => w)
    (by fun_prop)
  convert this using 2 with a
  rw [length_ones, CliqueMachine.at']
  cases (x a)[i]? <;> rfl

lemma Poly.rel {M : α → List Word} (hM : Poly M) (k : ℕ) {x y : α → List Word} (hx : Poly x)
    (hy : Poly y) : Poly fun a => rel (M a) k (x a) (y a) :=
  (Poly.eq hx hy).not.and (Poly.allConst _ fun i _ =>
    (Poly.eq (Poly.at' i hx) (Poly.at' i hy)).or
      (Poly.joined hM (Poly.at' i hx) (Poly.at' i hy)))

lemma Poly.chosen {V : α → List (List Word)} (hV : Poly V) {I : α → List Word} (hI : Poly I) :
    Poly fun a => chosen (V a) (I a) := by
  have hm : Poly fun p : α × Word × List Word => decide (encodeNat p.2.1.length ∈ I p.1) := by
    convert Poly.mem (hI.comp (f := fun p : α × Word × List Word => p.1) (by fun_prop))
      (Poly.digits (Poly.wordLength (w := fun p : α × Word × List Word => p.2.1) (by fun_prop)))
  exact Poly.map (Poly.filter (Poly.places hV) (f := fun a p => decide (encodeNat p.1.length ∈ I a))
    hm) (f := fun _ p => p.2) (by fun_prop)

lemma Poly.column {C : α → List (List Word)} (hC : Poly C) (i : ℕ) :
    Poly fun a => column (C a) i :=
  Poly.nub (Poly.map hC (f := fun _ x => CliqueMachine.at' i x) (Poly.at' i (by fun_prop)))

lemma Poly.longest {C : α → List (List Word)} (hC : Poly C) (k : ℕ) :
    Poly fun a => longest (C a) k := by
  induction k with
  | zero => exact .const _
  | succ k ih =>
    exact (SumCheck.Modular.poly_le (Poly.length (Poly.column hC k)) (Poly.length ih)).ite
      (Poly.column hC k) ih
end

lemma poly_improve {A : Word → Word} (hA : IsPolyTime A) (k : ℕ) : Poly (improve A k) := by
  have hM : Poly readList := Poly.readList .id
  have hV : Poly fun x => tuples (range (readList x)) k := Poly.tuples (Poly.range hM) k
  have hW : Poly fun x => listWord (table (tuples (range (readList x)) k) (rel (readList x) k)) :=
    Poly.listWord (Poly.table hV (r := fun x => rel (readList x) k)
      (Poly.rel (hM.comp (by fun_prop)) k (by fun_prop) (by fun_prop)))
  exact Poly.listWord (Poly.map (Poly.longest (Poly.chosen hV
    (Poly.readList ((Poly.ofPolyTime hA).comp hW))) k) (f := fun _ u => encodeNat u.length)
      (Poly.digits (Poly.wordLength (by fun_prop))))

/-! ### Step 3 -/

section
variable {N k : ℕ} (G : SimpleGraph (Fin N))

/-- A vertex of the power as a list. -/
def code (x : Fin k → Fin N) : List Word := List.ofFn fun i => ones (x i).val

lemma at_code (x : Fin k → Fin N) (i : Fin k) : at' i (code x) = ones (x i).val := by
  simp [at', code]

lemma code_inj : Injective (code : (Fin k → Fin N) → List Word) := fun x y h => by
  funext i
  have := congrArg (at' i) h
  rw [at_code, at_code] at this
  exact Fin.ext (ones_inj this)

lemma mem_code {t : List Word} :
    t ∈ tuples (range (matrix G)) k ↔ ∃ x : Fin k → Fin N, code x = t := by
  rw [mem_tuples, range_graph]
  constructor
  · rintro ⟨rfl, h⟩
    have h' : ∀ i : Fin t.length, ∃ j : Fin N, ones j.val = t[i] := fun i => by
      simpa using h _ (List.getElem_mem i.2)
    choose x hx using h'
    exact ⟨x, List.ext_getElem (by simp [code]) fun i h1 h2 => by simpa [code] using hx ⟨i, h2⟩⟩
  · rintro ⟨x, rfl⟩
    refine ⟨by simp [code], fun u hu => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
    simp

lemma rel_code (x y : Fin k → Fin N) :
    rel (matrix G) k (code x) (code y) = true ↔ (power G k).Adj x y := by
  simp only [rel, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, decide_eq_true_eq, power, ne_eq, code_inj.eq_iff]
  refine and_congr_right fun _ => ⟨fun h i => ?_, fun h i hi => ?_⟩
  · have := h i i.2
    rwa [at_code, at_code, ones_eq, joined_matrix, Fin.val_inj] at this
  · have := h ⟨i, hi⟩
    rw [show at' i (code x) = _ from at_code x ⟨i, hi⟩,
      show at' i (code y) = _ from at_code y ⟨i, hi⟩]
    rwa [ones_eq, joined_matrix, Fin.val_inj]

/-- The power has a clique with `ω(G)^k` elements, also when it is written as a word. -/
lemma pow_le_powerGraph (hk : 1 ≤ k) : G.cliqueNum ^ k ≤ (powerGraph (matrix G) k).cliqueNum := by
  classical
  obtain ⟨K, hK⟩ := (power G k).exists_isNClique_cliqueNum
  rw [(CliquePower.part_a G hk).1] at hK
  obtain ⟨s, hs, h⟩ := (clique_iff (tuples (range (matrix G)) k) (rel (matrix G) k)
    (rel_symm _ k) (rel_irrefl _ k) (G.cliqueNum ^ k)).mpr ⟨K.image code, by
      rw [Finset.card_image_of_injective _ code_inj, hK.card_eq], by
      intro t ht
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ht
      exact (mem_code G).mpr ⟨x, rfl⟩, by
      intro t ht t' ht' ne
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht'
      exact (rel_code G x y).mpr (hK.isClique hx hy fun e => ne (by rw [e]))⟩
  rw [← hs]
  exact SimpleGraph.IsClique.card_le_cliqueNum (G := powerGraph (matrix G) k)
    fun i hi j hj ne => h i hi j hj ne

/-- What the method does with a clique in the power. -/
lemma improve_spec (hk : 1 ≤ k) {A : Word → Word}
    {l : List (Fin (tuples (range (matrix G)) k).length)} (hl : l.Nodup)
    (hc : (powerGraph (matrix G) k).IsClique (l.toFinset : Finset _))
    (hA : A (graphWord (powerGraph (matrix G) k)) = tourWord l) :
    ∃ m : List (Fin N), m.Nodup ∧ G.IsClique (m.toFinset : Finset (Fin N)) ∧
      improve A k (graphWord G) = tourWord m ∧ l.length ≤ m.length ^ k := by
  classical
  let V := tuples (range (matrix G)) k
  have ex (i : Fin V.length) : ∃ x : Fin k → Fin N, code x = V[i] :=
    (mem_code G).mp (List.getElem_mem i.2)
  choose f hf using ex
  -- the clique `M` in the power
  let M : Finset (Fin k → Fin N) := l.toFinset.image f
  have adj {i j} (h : (powerGraph (matrix G) k).Adj i j) : (power G k).Adj (f i) (f j) := by
    rw [← rel_code, hf, hf]; exact h
  have hM : (power G k).IsClique M := by
    intro x hx y hy ne
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact adj (hc hi hj fun e => ne (by rw [e]))
  have cM : M.card = l.length := by
    rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup hl]
    intro i hi j hj e
    by_contra ne
    exact (adj (hc hi hj ne)).1 e
  -- the machine finds the lists of `M`, and its columns are the sets of entries
  let I : List Word := l.map fun i => encodeNat i.val
  have hch : ∀ t, t ∈ chosen V I ↔ ∃ x ∈ M, code x = t := by
    intro t
    simp only [chosen, I, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.exists,
      mem_places]
    constructor
    · rintro ⟨u, b, ⟨⟨i, rfl, hb⟩, j, hj, e⟩, rfl⟩
      rw [length_ones, encodeNat_inj] at e
      subst e
      refine ⟨f j, Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hj), ?_⟩
      rw [hf]
      rw [List.getElem?_eq_getElem j.2] at hb
      exact Option.some.inj hb
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨ones j, _, ⟨⟨j, rfl, by rw [hf]; simp⟩, j, List.mem_toFinset.mp hj, by simp⟩, rfl⟩
  have hcol (i : Fin k) : (column (chosen V I) i).toFinset =
      (entries M i).image fun j : Fin N => ones j.val := by
    ext u
    rw [List.mem_toFinset, column, (nub_spec _).2]
    simp only [List.mem_map, hch, entries, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x i, ⟨x, hx, rfl⟩, (at_code x i).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, at_code x i⟩
  have hlen (i : Fin k) : (column (chosen V I) i).length = (entries M i).card := by
    have := List.toFinset_card_of_nodup (nub_spec ((chosen V I).map (at' i))).1
    rw [column, ← this]
    change (column (chosen V I) i).toFinset.card = _
    rw [hcol, Finset.card_image_of_injective _ fun a b h => Fin.ext (ones_inj h)]
  obtain ⟨⟨i, hi, e⟩, big⟩ := longest_spec (chosen V I) k hk
  -- the longest column belongs to a clique in `G`
  let u := column (chosen V I) i
  have hu : ∀ w ∈ u, ∃ j : Fin N, j ∈ entries M ⟨i, hi⟩ ∧ ones j.val = w := by
    intro w hw
    have : w ∈ (column (chosen V I) (⟨i, hi⟩ : Fin k)).toFinset := List.mem_toFinset.mpr hw
    rw [hcol] at this
    simpa using this
  obtain ⟨m, hm⟩ : ∃ m : List (Fin N), m.map (fun j => ones j.val) = u := by
    have : u ∈ Set.range (List.map fun j : Fin N => ones j.val) := by
      rw [Set.range_list_map]
      exact fun w hw => (hu w hw).imp fun _ h => h.2
    exact this
  have unodup : u.Nodup := (nub_spec _).1
  refine ⟨m, (hm ▸ unodup).of_map, ?_, ?_, ?_⟩
  · refine (entries_clique hM ⟨i, hi⟩).subset fun j hj => ?_
    have : ones j.val ∈ u := by
      rw [← hm]; exact List.mem_map_of_mem (List.mem_toFinset.mp (Finset.mem_coe.mp hj))
    obtain ⟨j', h, e'⟩ := hu _ this
    rwa [← Fin.ext (ones_inj e')]
  · have hword : listWord (table V (rel (matrix G) k)) = graphWord (powerGraph (matrix G) k) :=
      (graphWord_listGraph _ _ _ _).symm
    simp only [improve, readList_graphWord]
    rw [hword, hA, tourWord, readList_listWord]
    change listWord ((longest (chosen V I) k).map _) = _
    rw [e, show column (chosen V I) i = m.map (fun j => ones j.val) from hm.symm, tourWord,
      List.map_map]
    simp [comp_def]
  · -- the largest set of entries
    obtain ⟨i', -, h, -⟩ := exists_large hk M
    rw [← cM]
    refine h.trans (Nat.pow_le_pow_left ?_ k)
    have := big i' i'.2
    rw [hlen, e] at this
    refine this.trans_eq ?_
    change u.length = _
    rw [← hm, List.length_map]
end

/-- comb.approx.clique-power, part (b). -/
theorem part_b {β β' : ℝ} (h0 : 0 < β) (h1' : β' < 1) (h0' : 0 < β') {A : Word → Word}
    (hA : IsPolyTime A) (h : Guarantee A β) :
    ∃ B : Word → Word, IsPolyTime B ∧ Guarantee B β' := by
  -- choose `k ≥ 1` with `β'^k ≤ β`, that is, `β' ≤ β^(1/k)`
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one h0 h1'
  let k := k₀ + 1
  have hk : 1 ≤ k := by omega
  have hβ : β' ^ k ≤ β := by
    refine le_trans ?_ hk₀.le
    rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) h1'.le
  have root : β' ≤ β ^ (1 / k : ℝ) := by
    rw [one_div]
    calc β' = (β' ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast h0'.le (by omega)).symm
      _ ≤ _ := by gcongr
  refine ⟨improve A k, (poly_improve hA k).isPolyTime, fun N hN G => ?_⟩
  have ne : 1 ≤ (tuples (range (matrix G)) k).length :=
    List.length_pos_of_mem ((mem_code G).mpr ⟨fun _ => ⟨0, hN⟩, rfl⟩)
  obtain ⟨l, hl, hc, e, big⟩ := h _ ne (powerGraph (matrix G) k)
  obtain ⟨m, hm, hmc, e', hle⟩ := improve_spec G hk hl hc e
  refine ⟨m, hm, hmc, e', ?_⟩
  have w := pow_le_powerGraph G hk
  have c1 : β * (G.cliqueNum : ℝ) ^ k ≤ (m.length : ℝ) ^ k := by
    calc β * (G.cliqueNum : ℝ) ^ k ≤ β * (powerGraph (matrix G) k).cliqueNum := by
          gcongr; exact_mod_cast w
      _ ≤ l.length := big
      _ ≤ _ := by exact_mod_cast hle
  -- take the `k`-th root
  calc β' * G.cliqueNum ≤ β ^ (1 / k : ℝ) * G.cliqueNum := by gcongr
    _ = (β * (G.cliqueNum : ℝ) ^ k) ^ ((k : ℝ)⁻¹) := by
        rw [Real.mul_rpow h0.le (by positivity), Real.pow_rpow_inv_natCast (by positivity) (by omega),
          one_div]
    _ ≤ ((m.length : ℝ) ^ k) ^ ((k : ℝ)⁻¹) := by gcongr
    _ = m.length := Real.pow_rpow_inv_natCast (by positivity) (by omega)

/-- comb.approx.clique-power.proof. (a) The cliques of the power, for every finite graph. (b) From
one factor `β` to every factor `β' < 1`. The last clause has the numbers of the remark. -/
theorem clique_power :
    (∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) (k : ℕ), 1 ≤ k →
      (power G k).cliqueNum = G.cliqueNum ^ k ∧
      ∀ M : Finset (Fin k → V), (power G k).IsClique M →
        (∀ i, G.IsClique (entries M i)) ∧
        ∃ i, (M.card : ℝ) ^ (1 / k : ℝ) ≤ (entries M i).card) ∧
    (∀ β : ℝ, 0 < β → β ≤ 1 → (∃ A : Word → Word, IsPolyTime A ∧ Guarantee A β) →
      ∀ β' : ℝ, 0 < β' → β' < 1 → ∃ B : Word → Word, IsPolyTime B ∧ Guarantee B β') ∧
    ((0.9 : ℝ) ^ 7 ≤ 1 / 2 ∧ (0.99 : ℝ) ^ 69 ≤ 1 / 2) :=
  ⟨fun _ _ _ _ G _ hk => CliquePower.part_a G hk,
    fun _ h0 _ ⟨_, hA, h⟩ _ h0' h1' => part_b h0 h1' h0' hA h, by norm_num, by norm_num⟩

end Arche.Lessons.Next.N13NearlyBest.CliqueMachine
