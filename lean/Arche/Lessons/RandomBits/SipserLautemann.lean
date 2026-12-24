import Arche.Lessons.RandomBits.Amplify

/-!
# Chance can be replaced by two quantifiers

A large set of words covers all words with few translates, and a very small set does not. This puts
the problems in `BPP` into the form "there is `u` such that for all `v`" with a test in `P`. The
last section contains what follows from `P = NP`.
-/

namespace Arche.Lessons.RandomBits.SipserLautemann

open Shared PolyTime Amplify Arche.Lessons.LowerBounds.Shannon

/-! ### Step 1: a small error -/

/-- The number of random bits after the amplification with `p(n) = D (n + 1)`. -/
def bits (D C k n : ℕ) : ℕ := 18 * (D * (n + 1)) * poly C k n

lemma bits_poly (D C k n : ℕ) : bits D C k n = poly (18 * D * C) (k + 1) n := by
  unfold bits poly; ring

/-- For a suitable `D` the number `r(n)` of random bits is smaller than `2 ^ (D (n + 1))`. -/
lemma choice (C k : ℕ) : ∃ D, 1 ≤ D ∧ ∀ n, bits D C k n < 2 ^ (D * (n + 1)) := by
  have lim := tendsto_pow_const_div_const_pow_of_one_lt (k + 1) (one_lt_two (α := ℝ))
  have pos : (0 : ℝ) < 1 / (18 * C + 1) := by positivity
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp (lim.eventually_lt_const pos)
  refine ⟨Y + 1, by omega, fun n => ?_⟩
  set y := (Y + 1) * (n + 1) with hy
  have large : Y ≤ y := by rw [hy]; nlinarith
  have le : n + 1 ≤ y := by rw [hy]; nlinarith
  have h := hY y large
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at h
  have h' : y ^ (k + 1) * (18 * C + 1) < 2 ^ y := by exact_mod_cast h
  calc bits (Y + 1) C k n = 18 * C * (y * (n + 1) ^ k) := by unfold bits poly; rw [← hy]; ring
    _ ≤ 18 * C * (y * y ^ k) := by gcongr
    _ ≤ y ^ (k + 1) * (18 * C + 1) := by rw [pow_succ]; nlinarith [Nat.zero_le (y ^ k * y)]
    _ < _ := h'

/-- The error of the test `R'` is less than `1 / r(n)` and less than `1 / 2`. -/
theorem small_error {L R : Set Word} {C k D : ℕ} (h : Coins L R (poly C k)) (hC : 1 ≤ C)
    (hD : 1 ≤ D) (hr : ∀ n, bits D C k n < 2 ^ (D * (n + 1))) (x : Word) :
    18 ≤ bits D C k x.length ∧
    (chance fun w : Cube (bits D C k x.length) =>
      Wrong L (repeated R (fun n => D * (n + 1)) (poly C k)) x (List.ofFn w)) <
        1 / bits D C k x.length ∧
    (chance fun w : Cube (bits D C k x.length) =>
      Wrong L (repeated R (fun n => D * (n + 1)) (poly C k)) x (List.ofFn w)) < 1 / 2 := by
  have e := partB h (fun n => D * (n + 1)) (fun n => Nat.mul_pos hD n.succ_pos) x
  have m : 1 ≤ poly C k x.length := Nat.mul_pos hC (Nat.pow_pos (by omega))
  have p : 1 ≤ D * (x.length + 1) := Nat.mul_pos hD (by omega)
  have big : 18 ≤ bits D C k x.length := by
    unfold bits
    calc 18 = 18 * 1 * 1 := rfl
      _ ≤ _ := by gcongr
  have r₀ : (18 : ℝ) ≤ bits D C k x.length := by exact_mod_cast big
  have less : (2 : ℝ)⁻¹ ^ (D * (x.length + 1)) < 1 / bits D C k x.length := by
    rw [inv_pow, ← one_div]
    exact one_div_lt_one_div_of_lt (by linarith) (by exact_mod_cast hr x.length)
  refine ⟨big, e.trans_lt less, (e.trans_lt less).trans ?_⟩
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)

/-! ### Steps 2 and 3: translates of a set of words -/

section translates
variable {r : ℕ}

/-- The sum mod 2, letter by letter. -/
def plus (v u : Cube r) : Cube r := fun j => xor (v j) (u j)

lemma plus_plus (v u : Cube r) : plus v (plus v u) = u := by funext j; simp [plus]

lemma plus_comm (v u : Cube r) : plus v u = plus u v := by funext j; simp [plus, Bool.xor_comm]

/-- The translation by `v` is a bijection. -/
def shiftBy (v : Cube r) : Cube r ≃ Cube r :=
  ⟨plus v, plus v, plus_plus v, plus_plus v⟩

/-- For independent choices the probabilities are multiplied. -/
lemma chance_all {Ω : Type} [Fintype Ω] (B : Ω → Prop) (t : ℕ) :
    (chance fun w : Fin t → Ω => ∀ i, B (w i)) = chance B ^ t := by
  classical
  rw [chance_eq, chance_eq, div_pow]
  have : (Finset.univ.filter fun w : Fin t → Ω => ∀ i, B (w i)) =
      Fintype.piFinset fun _ => Finset.univ.filter B := by ext; simp
  rw [this, Fintype.card_piFinset]
  simp

/-- Step 2: a large set covers all words with `r` translates. -/
theorem covers_of_large (hr : 1 ≤ r) {A : Cube r → Prop} (hA : (chance fun w => ¬ A w) < 1 / 2) :
    ∃ u : Fin r → Cube r, ∀ v, ∃ i, A (plus v (u i)) := by
  have one : ∀ v : Cube r, (chance fun u : Fin r → Cube r => ∀ i, ¬ A (plus v (u i))) <
      (1 / 2) ^ r := by
    intro v
    have same : (chance fun u => ¬ A (plus v u)) = chance fun w => ¬ A w :=
      chance_equiv (shiftBy v) fun w => ¬ A w
    rw [chance_all fun u => ¬ A (plus v u), same]
    exact pow_lt_pow_left₀ hA (by unfold chance; positivity) (by omega)
  have all : (chance fun u : Fin r → Cube r => ∃ v, ∀ i, ¬ A (plus v (u i))) < 1 := by
    refine (chance_union _).trans_lt ?_
    refine (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun v _ => one v).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [← mul_pow]; norm_num
  obtain ⟨u, hu⟩ := exists_of_chance all
  push Not at hu
  exact ⟨u, hu⟩

/-- Step 3: `r` translates of a very small set do not cover all words. -/
theorem not_covers_of_small (hr : 1 ≤ r) {A : Cube r → Prop} (hA : chance A < 1 / r)
    (u : Fin r → Cube r) : ∃ v, ∀ i, ¬ A (plus v (u i)) := by
  have r₀ : (0 : ℝ) < r := by exact_mod_cast hr
  have all : (chance fun v : Cube r => ∃ i, A (plus v (u i))) < 1 := by
    refine (chance_union _).trans_lt ?_
    have each : ∀ i, (chance fun v => A (plus v (u i))) = chance A := by
      intro i
      simp only [plus_comm _ (u i)]
      exact chance_equiv (shiftBy (u i)) A
    simp only [each, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [lt_div_iff₀ r₀] at hA
    linarith
  obtain ⟨v, hv⟩ := exists_of_chance all
  push Not at hv
  exact ⟨v, hv⟩

end translates

/-! ### Step 4: the two quantifiers -/

/-- `x ∈ L` exactly if there is `u` with `|u| = a(|x|)` such that for all `v` with `|v| = b(|x|)`
the triple `(x, u, v)`, written as `((x, u), v)`, belongs to `T`. -/
def TwoQuantifiers (L T : Set Word) (a b : ℕ → ℕ) : Prop := ∀ x : Word,
  x ∈ L ↔ ∃ u : Cube (a x.length), ∀ v : Cube (b x.length),
    pair (pair x (List.ofFn u)) (List.ofFn v) ∈ T

/-- The test after the quantifiers, for a test `R'` with `r(n)` random bits: the word `u` of length
`r²` is cut into `u_1, …, u_r`, and one of the `r` pairs `(x, v + u_i)` belongs to `R'`. -/
def Covers (R' : Set Word) (r : ℕ → ℕ) : Set Word :=
  {y | ∃ x u v, y = pair (pair x u) v ∧ u.length = r x.length * r x.length ∧
    v.length = r x.length ∧
    ∃ i : Fin (r x.length), pair x (List.zipWith xor v (piece (r x.length) u i)) ∈ R'}

lemma mem_covers {R' : Set Word} {r : ℕ → ℕ} {x : Word} (u : Cube (r x.length * r x.length))
    (v : Cube (r x.length)) : pair (pair x (List.ofFn u)) (List.ofFn v) ∈ Covers R' r ↔
      ∃ i, pair x (List.ofFn (plus v (cut _ _ u i))) ∈ R' := by
  have e : ∀ i : Fin (r x.length), List.zipWith xor (List.ofFn v) (piece (r x.length)
      (List.ofFn u) i) = List.ofFn (plus v (cut _ _ u i)) := by
    intro i
    rw [piece_cut]
    refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
    simp [plus]
  constructor
  · rintro ⟨x', u', v', h, -, -, i, hi⟩
    obtain ⟨h₁, rfl⟩ := pair_inj h
    obtain ⟨rfl, rfl⟩ := pair_inj h₁
    exact ⟨i, e i ▸ hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨x, _, _, rfl, by simp, by simp, i, (e i).symm ▸ hi⟩

/-- The complement has the same property, with the complement of the test. -/
lemma Coins.compl {L R : Set Word} {m : ℕ → ℕ} (h : Coins L R m) : Coins Lᶜ Rᶜ m := by
  intro x
  have e : (chance fun w : Cube (m x.length) => pair x (List.ofFn w) ∈ Rᶜ) =
      1 - chance fun w : Cube (m x.length) => pair x (List.ofFn w) ∈ R := chance_not _
  rw [e]
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · linarith [(h x).2 hx]
  · linarith [(h x).1 (not_not.mp hx)]

/-- The test for `Σ₂` that is made from the test `R` in the definition of `BPP`: `r(n)` tests of
`R'`, each of which consists of `18 D (n + 1)` tests of `R`. -/
def test (R : Set Word) (D C k : ℕ) : Set Word :=
  Covers (repeated R (fun n => D * (n + 1)) (poly C k)) (bits D C k)

theorem form {L R : Set Word} {C k D : ℕ} (h : Coins L R (poly C k)) (hC : 1 ≤ C)
    (hD : 1 ≤ D) (hr : ∀ n, bits D C k n < 2 ^ (D * (n + 1))) :
    TwoQuantifiers L (test R D C k) (fun n => bits D C k n * bits D C k n) (bits D C k) := by
  intro x
  obtain ⟨big, e₁, e₂⟩ := small_error h hC hD hr x
  simp only [test, mem_covers]
  constructor
  · intro hx
    simp only [Wrong, hx, iff_true] at e₂
    obtain ⟨u, hu⟩ := covers_of_large (by omega) e₂
    exact ⟨(cut _ _).symm u, by simpa using hu⟩
  · rintro ⟨u, hu⟩
    by_contra hx
    simp only [Wrong, hx, iff_false, not_not] at e₁
    obtain ⟨v, hv⟩ := not_covers_of_small (by omega) e₁ (cut _ _ u)
    obtain ⟨i, hi⟩ := hu v
    exact hv i hi

/-- The test after the quantifiers is in `P` if `R'` is: it consists of `r(n)` tests. -/
theorem covers_mem {R' : Set Word} (hR : R' ∈ PTime) {r : ℕ → ℕ} (hr : IsPolynomial r) :
    Covers R' r ∈ PTime := by
  obtain ⟨d, hd, e⟩ := ptime_iff_poly.mp hR
  let x (y : Word) : Word := (split (split y).1).1
  let u (y : Word) : Word := (split (split y).1).2
  let v (y : Word) : Word := (split y).2
  have hx : Complexity.Poly x := (poly_split (poly_split .id).fst').fst'
  have hu : Complexity.Poly u := (poly_split (poly_split .id).fst').snd'
  have hv : Complexity.Poly v := (poly_split .id).snd'
  have hc : Complexity.Poly fun y => List.replicate (r (x y).length) true := poly_clock hr hx
  have hl : Complexity.Poly fun y => pieces (r (x y).length) (r (x y).length) (u y) := by
    simpa only [List.length_replicate] using poly_pieces hc hc hu
  have some : Complexity.Poly fun y => (pieces (r (x y).length) (r (x y).length) (u y)).any
      fun p => d (pair (x y) (List.zipWith xor (v y) p)) :=
    Complexity.Poly.any hl (f := fun y p => d (pair (x y) (List.zipWith xor (v y) p)))
      (hd.comp (poly_pair (hx.comp .fst) (poly_xor (hv.comp .fst) .snd)))
  refine ptime_iff_poly.mpr ⟨fun y => (isPair y && isPair (split y).1) &&
    ((decide ((u y).length = (List.replicate (r (x y).length * r (x y).length) true).length) &&
      decide ((v y).length = (List.replicate (r (x y).length) true).length)) &&
      (pieces (r (x y).length) (r (x y).length) (u y)).any
        fun p => d (pair (x y) (List.zipWith xor (v y) p))),
    ((poly_isPair .id).and (poly_isPair (poly_split .id).fst')).and
      (((poly_lengthEq hu (poly_clock (hr.mul hr) hx)).and (poly_lengthEq hv hc)).and some),
    fun y => ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_replicate, isPair_iff,
    List.any_eq_true, pieces, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨x', u', v', rfl, h₁, h₂, i, hi⟩
    simp only [x, u, v, split_pair]
    exact ⟨⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩, ⟨h₁, h₂⟩, _, ⟨i, i.2, rfl⟩, (e _).mp hi⟩
  · rintro ⟨⟨⟨z, v', rfl⟩, h⟩, h'⟩
    rw [split_pair] at h
    obtain ⟨x', u', rfl⟩ := h
    simp only [x, u, v, split_pair] at h'
    obtain ⟨⟨h₁, h₂⟩, _, ⟨i, hi, rfl⟩, h₃⟩ := h'
    exact ⟨x', u', v', rfl, h₁, h₂, ⟨i, hi⟩, (e _).mpr h₃⟩

lemma isPolynomial_bits (D C k : ℕ) : IsPolynomial (bits D C k) := by
  have : bits D C k = poly (18 * D * C) (k + 1) := funext (bits_poly D C k)
  rw [this]; exact isPolynomial_poly _ _

theorem test_mem {R : Set Word} (hR : R ∈ PTime) (D C k : ℕ) : test R D C k ∈ PTime :=
  covers_mem (repeated_mem hR ((IsPolynomial.const D).mul (IsPolynomial.id.add (.const 1)))
    (isPolynomial_poly C k)) (isPolynomial_bits D C k)

open Arche.Lessons.Complexity.Machine in
/-- The class `P` contains with a problem also its complement: exchange the answers. -/
lemma compl_mem {L : Set Word} (hL : L ∈ PTime) : Lᶜ ∈ PTime := by
  obtain ⟨M, C, k, ⟨det, halt, acc⟩, time⟩ := hL
  let N : TM := { M with
    acc := M.rej
    rej := M.acc
    disj := M.disj.symm
    total := fun q h => M.total q (by rwa [Set.union_comm]) }
  have step : ∀ x, N.Step x = M.Step x := by
    intro x
    funext c c'
    change (c.q ∉ M.rej ∪ M.acc ∧ _) = (c.q ∉ M.acc ∪ M.rej ∧ _)
    rw [Set.union_comm]
  have reach : ∀ x c, N.Reach x c ↔ M.Reach x c := by
    intro x c
    change Relation.ReflTransGen (N.Step x) _ _ ↔ _
    rw [step]; rfl
  refine ⟨N, C, k, ⟨fun q h => det q (by rwa [Set.union_comm]), fun x => ?_, fun x => ?_⟩,
    fun x f N' hf => time x f N' ⟨hf.1, fun i hi => step x ▸ hf.2 i hi⟩⟩
  · obtain ⟨c, hc, s⟩ := halt x
    exact ⟨c, (reach x c).mpr hc, by change c.q ∈ M.rej ∪ M.acc; rwa [Set.union_comm]⟩
  · constructor
    · rintro ⟨c, hc, rej⟩ hx
      obtain ⟨e, he, a⟩ := (acc x).mpr hx
      have := det.path ((reach x c).mp hc) he (.inl a)
      rcases Relation.ReflTransGen.cases_head this with h | ⟨b, s, -⟩
      · exact Set.disjoint_left.mp M.disj a (h ▸ rej)
      · exact s.1 (.inr rej)
    · intro hx
      obtain ⟨c, hc, s⟩ := halt x
      rcases s with a | r
      · exact absurd ((acc x).mp ⟨c, hc, a⟩) hx
      · exact ⟨c, (reach x c).mpr hc, r⟩

/-- The class `Σ₂` of the atom `logic.complexity.sigma-two`. The triple `(x, u, v)` is written as
`((x, u), v)`. -/
def Sigma2 : Set (Set Word) := {L | ∃ T ∈ PTime, ∃ C k C' k' : ℕ, 1 ≤ C ∧ 1 ≤ C' ∧
  TwoQuantifiers L T (poly C k) (poly C' k')}

/-- The class `Π₂`: the complements of the problems in `Σ₂`. -/
def Pi2 : Set (Set Word) := {L | Lᶜ ∈ Sigma2}

/-- `L` has the form with two quantifiers. -/
theorem bpp_sub_sigma2 : BPP ⊆ Sigma2 := by
  rintro L ⟨R, hR, C, k, hC, h⟩
  obtain ⟨D, hD, hr⟩ := choice C k
  have f := form h hC hD hr
  have e₁ : bits D C k = poly (18 * D * C) (k + 1) := funext (bits_poly D C k)
  have e₂ : (fun n => bits D C k n * bits D C k n) = poly ((18 * D * C) ^ 2) (2 * (k + 1)) := by
    funext n; rw [e₁]; unfold poly; ring
  rw [e₂, e₁] at f
  have pos : 0 < 18 * D * C := by positivity
  exact ⟨test R D C k, test_mem hR D C k, _, _, _, _, Nat.pow_pos pos, pos, f⟩

/-- The complement of `L` is also in `BPP`. -/
lemma bpp_compl {L : Set Word} (hL : L ∈ BPP) : Lᶜ ∈ BPP := by
  obtain ⟨R, hR, C, k, hC, h⟩ := hL
  exact ⟨Rᶜ, compl_mem hR, C, k, hC, Coins.compl h⟩

theorem bpp_sub_pi2 : BPP ⊆ Pi2 := fun _ hL => bpp_sub_sigma2 (bpp_compl hL)

/-! ### What follows from `P = NP` -/

/-- The class `NP`. -/
def NPTime : Set (Set Word) := {L | ∃ S ∈ PTime, ∃ C k : ℕ, ∀ x : Word,
  x ∈ L ↔ ∃ w : Word, w.length ≤ poly C k x.length ∧ pair x w ∈ S}

/-- The test whose projection is the complement of the set `Q` of the pairs `(x, u)`: the length of
`u` is wrong, or `v` has the right length and `(x, u, v)` does not belong to `T`. -/
def refute (T : Set Word) (a b : ℕ → ℕ) : Set Word :=
  {y | ∃ x u v, y = pair (pair x u) v ∧
    (u.length ≠ a x.length ∨ (v.length = b x.length ∧ y ∉ T))}

lemma refute_mem {T : Set Word} (hT : T ∈ PTime) {a b : ℕ → ℕ} (ha : IsPolynomial a)
    (hb : IsPolynomial b) : refute T a b ∈ PTime := by
  obtain ⟨d, hd, e⟩ := ptime_iff_poly.mp hT
  let x (y : Word) : Word := (split (split y).1).1
  let u (y : Word) : Word := (split (split y).1).2
  let v (y : Word) : Word := (split y).2
  have hx : Complexity.Poly x := (poly_split (poly_split .id).fst').fst'
  have hu : Complexity.Poly u := (poly_split (poly_split .id).fst').snd'
  have hv : Complexity.Poly v := (poly_split .id).snd'
  refine ptime_iff_poly.mpr ⟨fun y => (isPair y && isPair (split y).1) &&
    (!decide ((u y).length = (List.replicate (a (x y).length) true).length) ||
      (decide ((v y).length = (List.replicate (b (x y).length) true).length) && !d y)),
    ((poly_isPair .id).and (poly_isPair (poly_split .id).fst')).and
      ((poly_lengthEq hu (poly_clock ha hx)).not.or
        ((poly_lengthEq hv (poly_clock hb hx)).and hd.not)), fun y => ?_⟩
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.length_replicate, isPair_iff]
  have no : ∀ y, d y = false ↔ y ∉ T := fun y => by rw [e, Bool.not_eq_true]
  constructor
  · rintro ⟨x', u', v', rfl, h⟩
    simp only [x, u, v, split_pair, no]
    exact ⟨⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩, h⟩
  · rintro ⟨⟨⟨z, v', rfl⟩, h⟩, h'⟩
    rw [split_pair] at h
    obtain ⟨x', u', rfl⟩ := h
    simp only [x, u, v, split_pair, no] at h'
    exact ⟨x', u', v', rfl, h'⟩

lemma poly_mono (C k : ℕ) {m n : ℕ} (h : m ≤ n) : poly C k m ≤ poly C k n := by
  unfold poly; gcongr

/-- If `P = NP`, then `Σ₂ ⊆ P`. -/
theorem sigma2_sub_p (eq : PTime = NPTime) : Sigma2 ⊆ PTime := by
  rintro L ⟨T, hT, C, k, C', k', -, -, h⟩
  replace hT := refute_mem hT (isPolynomial_poly C k) (isPolynomial_poly C' k')
  -- the pairs `(x, u)` that some `v` refutes
  let Z : Set Word := {z | ∃ v : Word, v.length ≤ poly C' k' z.length ∧
    pair z v ∈ refute T (poly C k) (poly C' k')}
  have hZ : Z ∈ PTime := by rw [eq]; exact ⟨_, hT, C', k', fun _ => Iff.rfl⟩
  rw [eq]
  refine ⟨Zᶜ, compl_mem hZ, C, k, fun x => (h x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨u, hu⟩
    refine ⟨List.ofFn u, by simp, ?_⟩
    rintro ⟨v, -, x', u', v', e, bad⟩
    obtain ⟨e₁, rfl⟩ := pair_inj e
    obtain ⟨rfl, rfl⟩ := pair_inj e₁
    rcases bad with bad | ⟨len, bad⟩
    · exact bad (by simp)
    · refine bad ?_
      have := hu fun j => v[j.val]'(by omega)
      convert this
      refine List.ext_getElem (by simp [len]) fun j h₁ h₂ => by simp
  · rintro ⟨w, -, hw⟩
    have len : w.length = poly C k x.length := by
      by_contra bad
      exact hw ⟨[], Nat.zero_le _, x, w, [], rfl, .inl bad⟩
    refine ⟨fun j => w[j.val]'(by omega), fun v => ?_⟩
    have e : List.ofFn (fun j : Fin (poly C k x.length) => w[j.val]'(by omega)) = w :=
      List.ext_getElem (by simp [len]) fun j h₁ h₂ => by simp
    rw [e]
    by_contra bad
    refine hw ⟨List.ofFn v, ?_, x, w, List.ofFn v, rfl, .inr ⟨by simp, bad⟩⟩
    rw [List.length_ofFn]
    exact poly_mono C' k' (by rw [length_pair]; omega)

/-- An algorithm may ignore its random bits. -/
theorem p_sub_bpp : PTime ⊆ BPP := by
  classical
  intro L hL
  obtain ⟨d, hd, e⟩ := ptime_iff_poly.mp hL
  let R : Set Word := {y | d (split y).1 = true}
  have hR : R ∈ PTime := ptime_iff_poly.mpr ⟨_, hd.comp (poly_split .id).fst', fun _ => Iff.rfl⟩
  have mem : ∀ x w, pair x w ∈ R ↔ x ∈ L := by
    intro x w
    change d (split (pair x w)).1 = true ↔ _
    rw [split_pair, e]
  refine ⟨R, hR, 1, 0, le_rfl, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have := chance_not (Ω := Cube (poly 1 0 x.length)) fun _ => False
    simp only [mem, hx]
    simp only [not_false_eq_true] at this
    rw [this]
    simp [chance]; norm_num
  · simp only [mem, hx]
    simp [chance]

/-- `logic.complexity.sipser-lautemann.proof`. `BPP ⊆ Σ₂ ∩ Π₂`, and if `P = NP`, then
`BPP = P`. -/
theorem certificate : BPP ⊆ Sigma2 ∩ Pi2 ∧ (PTime = NPTime → BPP = PTime) :=
  ⟨fun _ h => ⟨bpp_sub_sigma2 h, bpp_sub_pi2 h⟩, fun eq =>
    (bpp_sub_sigma2.trans (sigma2_sub_p eq)).antisymm p_sub_bpp⟩

end Arche.Lessons.RandomBits.SipserLautemann
