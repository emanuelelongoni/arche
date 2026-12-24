import Arche.Lessons.MissingAlgebra.Modules.Shared
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Order.OrderIsoNat

/-! Steps 1 to 5 of the proof of Goldie's theorem `ring.ore.goldie.proof`: in a prime left
Goldie ring every essential left ideal contains a regular element, and the partial maps on
essential left ideals form a ring of left fractions. -/

namespace Arche.Lessons.MissingAlgebra.Modules.Essential
open Shared

variable {R : Type*} [Ring R]

/-- The left ideal `l(S)` of all `r` with `r s = 0` for all `s ∈ S`. -/
def l (S : Set R) : Ideal R where
  carrier := {r | ∀ s ∈ S, r * s = 0}
  zero_mem' := fun s _ => zero_mul s
  add_mem' := fun {a b} ha hb s hs => by rw [add_mul, ha s hs, hb s hs, add_zero]
  smul_mem' := fun r a ha s hs => by
    change r * a * s = 0
    rw [mul_assoc, ha s hs, mul_zero]

lemma mem_l {S : Set R} {r : R} : r ∈ l S ↔ ∀ s ∈ S, r * s = 0 := Iff.rfl

lemma mem_l1 {a r : R} : r ∈ l {a} ↔ r * a = 0 := by
  rw [mem_l]; exact ⟨fun h => h a rfl, fun h s hs => by rw [show s = a from hs]; exact h⟩

/-- `R` is left Goldie: a direct sum of a sequence of left ideals has a term `0`, and the left
ideals `l(S)` satisfy the ascending chain condition. -/
structure Goldie (R : Type*) [Ring R] : Prop where
  sums : ∀ N : ℕ → Ideal R, iSupIndep N → ∃ n, N n = ⊥
  chains : ∀ S : ℕ → Set R, Monotone (fun n => l (S n)) → ∃ n, ∀ m ≥ n, l (S m) = l (S n)

/-- `E` meets every nonzero left ideal. -/
def Ess (E : Ideal R) : Prop := ∀ N : Ideal R, N ≠ ⊥ → E ⊓ N ≠ ⊥

/-- A sequence of left ideals is independent if finite sums over its first terms vanish only
termwise. -/
lemma indep {N : ℕ → Ideal R} (h : ∀ k, ∀ x : ℕ → R, (∀ n, x n ∈ N n) →
    ∑ n ∈ Finset.range k, x n = 0 → ∀ n < k, x n = 0) : iSupIndep N := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv e i hi
  obtain ⟨k, hk⟩ := s.exists_nat_subset_range
  have := h k (fun n => if n ∈ s then v n else 0) (fun n => by
    split_ifs with hn
    · exact hv n hn
    · exact (N n).zero_mem) (by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hk, e]) i (Finset.mem_range.mp (hk hi))
  simpa [hi] using this

lemma Ess.inf {E E' : Ideal R} (h : Ess E) (h' : Ess E') : Ess (E ⊓ E') := fun N hN => by
  rw [inf_assoc]; exact h _ (h' N hN)

/-- The preimage of an essential left ideal under `f : L → R` meets every nonzero left ideal in
`L`: either `f(N) = 0`, or `f(N)` meets `E`. -/
lemma pre_meets {L E : Ideal R} (hE : Ess E) {f : R → R} (h : LinOn L f) {N : Ideal R}
    (hN : N ≠ ⊥) (le : N ≤ L) : pre h E ⊓ N ≠ ⊥ := by
  let fN : Ideal R :=
    { carrier := f '' N
      zero_mem' := ⟨0, N.zero_mem, h.zero⟩
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, N.add_mem hx hy, h.add x (le hx) y (le hy)⟩
      smul_mem' := by
        rintro r _ ⟨x, hx, rfl⟩
        exact ⟨r * x, N.mul_mem_left r hx, h.mul r x (le hx)⟩ }
  by_cases z : fN = ⊥
  · obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
    have : f x ∈ fN := ⟨x, hx, rfl⟩
    rw [z] at this
    intro e
    have mem : x ∈ pre h E ⊓ N :=
      ⟨⟨le hx, by rw [(Submodule.mem_bot R).mp this]; exact E.zero_mem⟩, hx⟩
    rw [e] at mem
    exact x0 mem
  · obtain ⟨_, ⟨hy, ⟨x, hx, rfl⟩⟩, y0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hE _ z)
    intro e
    have mem : x ∈ pre h E ⊓ N := ⟨⟨le hx, hy⟩, hx⟩
    rw [e] at mem
    exact y0 (by rw [(Submodule.mem_bot R).mp mem, h.zero])

/-- For essential `L` the preimage is essential. -/
lemma Ess.pre {L E : Ideal R} (hL : Ess L) (hE : Ess E) {f : R → R} (h : LinOn L f) :
    Ess (pre h E) := fun N hN e => pre_meets hE h (hL N hN) inf_le_left
  (eq_bot_iff.mpr (le_trans (inf_le_inf le_rfl inf_le_right) e.le))

lemma ess_top : Ess (⊤ : Ideal R) := fun N hN => by rwa [top_inf_eq]

section
variable (P : Prime R) (G : Goldie R)

include G in
/-- A nonempty set of elements has a member `a` with `l(a)` as large as possible. -/
lemma largest (S : Set R) (hS : S.Nonempty) :
    ∃ a ∈ S, ∀ b ∈ S, l {a} ≤ l {b} → l {b} = l {a} := by
  by_contra! no
  choose! next mem le ne using no
  obtain ⟨a, ha⟩ := hS
  let f : ℕ → R := fun n => next^[n] a
  have inS (n) : f n ∈ S := by
    induction n with
    | zero => exact ha
    | succ n ih => simpa only [f, Function.iterate_succ_apply'] using mem _ ih
  obtain ⟨n, hn⟩ := G.chains (fun n => {f n}) (monotone_nat_of_le_succ fun n => by
    simpa only [f, Function.iterate_succ_apply'] using le _ (inS n))
  have := hn (n + 1) (by omega)
  simp only [f, Function.iterate_succ_apply'] at this
  exact ne _ (inS n) this

include G in
/-- The left ideals `l(b) ⊆ l(b²) ⊆ …` become constant. -/
lemma powers (b : R) : ∃ n, ∀ m ≥ n, l {b ^ m} = l {b ^ n} :=
  G.chains (fun n => {b ^ n}) (monotone_nat_of_le_succ fun n r hr => by
    rw [mem_l1] at hr ⊢
    rw [pow_succ, ← mul_assoc, hr, zero_mul])

include P G in
/-- Step 1. A left ideal in which every element is nilpotent is zero. -/
lemma nil {N : Ideal R} (h : ∀ x ∈ N, ∃ j, x ^ j = 0) : N = ⊥ := by
  by_contra ne
  obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨a, ⟨ha, a0⟩, big⟩ := largest G {a | a ∈ N ∧ a ≠ 0} ⟨x, hx, x0⟩
  refine a0 (or_self_iff.mp (P a a fun x => ?_))
  by_contra n
  have same : l {a * x * a} = l {a} := big _ ⟨N.mul_mem_left _ ha, n⟩ fun r hr => by
    rw [mem_l1] at hr ⊢
    rw [← mul_assoc, ← mul_assoc, hr, zero_mul, zero_mul]
  have ex : ∃ j, (a * x) ^ j * a = 0 := by
    obtain ⟨j, hj⟩ := h _ (N.mul_mem_left x ha)
    exact ⟨j, by rw [mul_pow_mul, hj, mul_zero]⟩
  classical
  obtain ⟨hj, least⟩ := And.intro (Nat.find_spec ex) fun m => Nat.find_min ex (m := m)
  generalize Nat.find ex = j at hj least
  match j with
  | 0 => exact a0 (by simpa using hj)
  | 1 => exact n (by simpa using hj)
  | j + 2 =>
    have : (a * x) ^ (j + 1) ∈ l {a * x * a} := by
      rw [mem_l1, ← mul_assoc, ← pow_succ]; exact hj
    rw [same, mem_l1] at this
    exact least (j + 1) (by omega) this

include P G in
/-- Every nonzero left ideal contains some `a ≠ 0` with `l(a) = l(a²)`. -/
lemma good {N : Ideal R} (hN : N ≠ ⊥) : ∃ a ∈ N, a ≠ 0 ∧ l {a * a} = l {a} := by
  have : ∃ b ∈ N, ∀ j, b ^ j ≠ 0 := by
    by_contra! h
    exact hN (nil P G h)
  obtain ⟨b, hb, h⟩ := this
  obtain ⟨n, hn⟩ := powers G b
  refine ⟨b ^ (n + 1), by rw [pow_succ]; exact N.mul_mem_left _ hb, h _, ?_⟩
  rw [← pow_add, hn _ (by omega), hn (n + 1) (by omega)]

/-- The sum of the `R a_j` is direct if `a_j a_i = 0` for `j > i` and `l(a_i²) = l(a_i)`:
multiply a relation by `a_0`, then by `a_1`, and so on. -/
lemma direct {k : ℕ} {a r : ℕ → R} (z : ∀ i < k, ∀ j < k, i < j → a j * a i = 0)
    (sq : ∀ i < k, l {a i * a i} = l {a i})
    (e : ∑ n ∈ Finset.range k, r n * a n = 0) : ∀ i < k, r i * a i = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi
  have := congrArg (· * a i) e
  simp only [Finset.sum_mul, zero_mul] at this
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi) fun j hj ne => ?_] at this
  · rw [← mem_l1, ← sq i hi, mem_l1, ← mul_assoc]; exact this
  · rcases lt_or_gt_of_ne ne with lt | gt
    · rw [ih j lt (Finset.mem_range.mp hj), zero_mul]
    · rw [mul_assoc, z i hi j (Finset.mem_range.mp hj) gt, mul_zero]

include P G in
/-- Step 2. Every essential left ideal contains an element `c` with `l(c) = 0`. -/
lemma free {E : Ideal R} (hE : Ess E) : ∃ c ∈ E, l {c} = ⊥ := by
  classical
  choose! g mem ne sq using fun (N : Ideal R) (hN : N ≠ ⊥) => good P G hN
  -- `I n = E ∩ l(a_0) ∩ … ∩ l(a_(n-1))`, and `a_n` is chosen in it.
  let I : ℕ → Ideal R := fun n => Nat.rec E (fun _ J => J ⊓ l {g J}) n
  let a : ℕ → R := fun n => g (I n)
  have step (n) : I (n + 1) = I n ⊓ l {a n} := rfl
  have anti : Antitone I := antitone_nat_of_succ_le fun n => by rw [step]; exact inf_le_left
  have kills {i j} (h : i < j) {x} (hx : x ∈ I j) : x * a i = 0 := by
    have : x ∈ I (i + 1) := anti h hx
    rw [step] at this
    exact mem_l1.mp this.2
  -- The process stops, as there are no infinite direct sums.
  have stop : ∃ n, I n = ⊥ := by
    by_contra! nz
    obtain ⟨n, hn⟩ := G.sums (fun n => Ideal.span {a n}) (indep fun k x hx e i hi => by
      choose r hr using fun n => Ideal.mem_span_singleton'.mp (hx n)
      rw [← hr]
      refine direct (fun i _ j _ h => kills h (mem _ (nz j))) (fun i _ => sq _ (nz i)) ?_ i hi
      rw [← e]; exact Finset.sum_congr rfl fun n _ => hr n)
    exact ne _ (nz n) (Ideal.span_singleton_eq_bot.mp hn)
  obtain ⟨k, hk, least⟩ : ∃ k, I k = ⊥ ∧ ∀ m < k, I m ≠ ⊥ :=
    ⟨sInf {n | I n = ⊥}, Nat.sInf_mem (s := {n | I n = ⊥}) stop,
      fun _ h => Nat.notMem_of_lt_sInf (s := {n | I n = ⊥}) h⟩
  refine ⟨∑ n ∈ Finset.range k, a n, E.sum_mem fun n hn =>
    anti (Nat.zero_le n) (mem _ (least n (Finset.mem_range.mp hn))), ?_⟩
  -- `l(a_0) ∩ … ∩ l(a_(k-1)) = 0`, since its intersection with `E` is zero.
  let M : Ideal R := l {x | ∃ i < k, x = a i}
  have inI (n) (hn : n ≤ k) : E ⊓ M ≤ I n := by
    induction n with
    | zero => exact inf_le_left
    | succ n ih =>
      rw [step]
      exact le_inf (ih (by omega)) fun x hx => mem_l1.mpr (hx.2 _ ⟨n, by omega, rfl⟩)
  have M0 : M = ⊥ := by
    by_contra h
    exact hE M h (eq_bot_iff.mpr (hk ▸ inI k le_rfl))
  rw [eq_bot_iff, ← M0]
  rintro r hr _ ⟨i, hi, rfl⟩
  refine direct (r := fun _ => r)
    (fun i _ j hj h => kills h (mem _ (least j hj))) (fun i hi => sq _ (least i hi)) ?_ i hi
  rw [← Finset.mul_sum]; exact mem_l1.mp hr

lemma linRight (I : Ideal R) (r : R) : LinOn I (· * r) :=
  ⟨fun x _ y _ => add_mul x y r, fun s x _ => mul_assoc s x r⟩

include P G in
/-- Step 3. If `l(z)` is essential, then `z = 0`. -/
lemma singular {z : R} (hz : Ess (l {z})) : z = 0 := by
  let Z : Ideal R :=
    { carrier := {z | Ess (l {z})}
      zero_mem' := by
        have : l {(0 : R)} = ⊤ := eq_top_iff.mpr fun x _ => mem_l1.mpr (mul_zero x)
        rw [Set.mem_ofPred_eq, this]; exact ess_top
      add_mem' := fun {z z'} h h' N hN e => (h.inf h') N hN (eq_bot_iff.mpr (le_trans
        (inf_le_inf (fun x hx => mem_l1.mpr (by
          rw [mul_add, mem_l1.mp hx.1, mem_l1.mp hx.2, add_zero])) le_rfl) e.le))
      smul_mem' := fun r z h N hN e => (ess_top.pre h (linRight ⊤ r)) N hN
        (eq_bot_iff.mpr (le_trans (inf_le_inf (fun x hx => mem_l1.mpr (by
          rw [smul_eq_mul, ← mul_assoc]; exact mem_l1.mp hx.2)) le_rfl) e.le)) }
  have : Z = ⊥ := nil P G fun z hz => by
    obtain ⟨n, hn⟩ := powers G z
    refine ⟨n + 1, ?_⟩
    by_contra ne
    obtain ⟨y, ⟨hy, hy'⟩, y0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (hz (Ideal.span {z ^ (n + 1)}) (by simpa using ne))
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy'
    have : r ∈ l {z ^ (n + 2)} := by
      rw [mem_l1, pow_succ _ (n + 1), ← mul_assoc]; exact mem_l1.mp hy
    rw [hn _ (by omega), ← hn (n + 1) (by omega), mem_l1] at this
    exact y0 this
  have mem : z ∈ Z := hz
  rwa [this] at mem

include G in
/-- Step 4. If `l(c) = 0`, then `R c` is essential: if `N` does not meet `R c`, the sum of the
`N cⁱ` is direct. -/
lemma ess_span {c : R} (hc : l {c} = ⊥) : Ess (Ideal.span {c}) := by
  have cancel {x : R} (h : x * c = 0) : x = 0 := by
    have : x ∈ l {c} := mem_l1.mpr h
    rwa [hc] at this
  have cancels (n) {x : R} (h : x * c ^ n = 0) : x = 0 := by
    induction n with
    | zero => simpa using h
    | succ n ih => exact ih (cancel (by rwa [mul_assoc, ← pow_succ]))
  intro N hN e
  have rel (k) : ∀ n : ℕ → R, (∀ i, n i ∈ N) →
      ∑ i ∈ Finset.range k, n i * c ^ i = 0 → ∀ i < k, n i = 0 := by
    induction k with
    | zero => intro n _ _ i hi; omega
    | succ k ih =>
      intro n hn h
      have split : (∑ i ∈ Finset.range k, n (i + 1) * c ^ i) * c + n 0 = 0 := by
        rw [Finset.sum_range_succ', pow_zero, mul_one] at h
        rw [Finset.sum_mul, ← h]
        simp only [mul_assoc, pow_succ]
      have n0 : n 0 = 0 := by
        have : n 0 ∈ Ideal.span {c} ⊓ N := ⟨Ideal.mem_span_singleton'.mpr
          ⟨-∑ i ∈ Finset.range k, n (i + 1) * c ^ i, by
            rw [neg_mul]; exact neg_eq_of_add_eq_zero_right split⟩, hn 0⟩
        rwa [e] at this
      rw [n0, add_zero] at split
      rintro (_ | i) hi
      · exact n0
      · exact ih (fun i => n (i + 1)) (fun i => hn _) (cancel split) i (by omega)
  obtain ⟨n, hn⟩ := G.sums (fun i => Submodule.map (LinearMap.toSpanSingleton R R (c ^ i)) N)
    (indep fun k x hx h i hi => by
      choose n hn hx using hx
      have := rel k n hn (by rw [← h]; exact Finset.sum_congr rfl fun j _ => hx j) i hi
      rw [← hx, this, map_zero])
  obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  have : x * c ^ n ∈ Submodule.map (LinearMap.toSpanSingleton R R (c ^ n)) N := ⟨x, hx, rfl⟩
  rw [hn] at this
  exact x0 (cancels n this)

include P G in
/-- Step 4. If `l(c) = 0`, then `c` is regular. -/
lemma regular {c : R} (hc : l {c} = ⊥) : Regular c := by
  refine ⟨fun r h => ?_, fun y h => singular P G fun N hN e =>
    ess_span G hc N hN (eq_bot_iff.mpr (le_trans (inf_le_inf ?_ le_rfl) e.le))⟩
  · have : r ∈ l {c} := mem_l1.mpr h
    rwa [hc] at this
  · exact (Ideal.span_singleton_le_iff_mem _).mpr (mem_l1.mpr h)

include P G in
/-- Step 4. Every essential left ideal contains a regular element. -/
lemma exists_regular {E : Ideal R} (hE : Ess E) : ∃ c ∈ E, Regular c := by
  obtain ⟨c, hc, h⟩ := free P G hE
  exact ⟨c, hc, regular P G h⟩

end

/-- The essential left ideals. -/
def ES (R : Type*) [Ring R] : Set (Ideal R) := {E | Ess E}

instance : Large (ES R) where
  top := ess_top
  inf _ h _ h' := Ess.inf h h'
  pre _ h _ f _ h' := Ess.pre h h' f

/-- Step 5. The classes of the partial maps on essential left ideals are a ring of left fractions
of `R`. -/
theorem fractions (P : Prime R) (G : Goldie R) : Fractions (rho (ES R)) where
  inj := (injective_iff_map_eq_zero _).mpr fun r hr => by
    obtain ⟨E, hE, h⟩ := rho_zero hr
    exact singular P G fun N hN e => hE N hN (eq_bot_iff.mpr (le_trans
      (inf_le_inf (fun x hx => mem_l1.mpr (h x hx)) le_rfl) e.le))
  unit c hc := by
    -- The map `x c ↦ x` on `R c`.
    have inj : Function.Injective (· * c) := fun x y e => sub_eq_zero.mp
      (hc.1 _ (by rw [sub_mul]; exact sub_eq_zero.mpr e))
    have back (x) : Function.invFun (· * c) (x * c) = x := Function.leftInverse_invFun inj x
    let g : PMap (ES R) :=
      { dom := Ideal.span {c}
        mem := ess_span G (eq_bot_iff.mpr fun r hr => hc.1 r (mem_l1.mp hr))
        map := Function.invFun (· * c)
        lin := by
          constructor
          · intro _ hx _ hy
            obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.mp hx
            obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hy
            rw [← add_mul, back, back, back]
          · intro r _ hx
            obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.mp hx
            rw [← mul_assoc, back, back] }
    refine isUnit_iff_exists.mpr ⟨cl g, agree fun x _ _ => ?_, agree fun y hy _ => ?_⟩
    · exact (back x).trans (mul_one x).symm
    · obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.mp hy.1
      change Function.invFun (· * c) (x * c) * c = x * c * 1
      rw [back, mul_one]
  frac q := by
    obtain ⟨f, rfl⟩ := cl_surj q
    obtain ⟨c, hc, h⟩ := exists_regular P G f.mem
    exact ⟨f.map c, c, h, rho_mul f hc⟩

end Arche.Lessons.MissingAlgebra.Modules.Essential
