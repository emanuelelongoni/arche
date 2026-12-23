import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic

/-!
The extended real numbers of the cluster `logic-nonstandard`: the ultrapower of `ℝ` along an
arbitrary ultrafilter on `ℕ` that contains no finite set, extensions of sets and functions,
internal sets, and standard parts. Mathlib supplies the germs along a filter with their field
operations and their order; nothing from Mathlib's theory of standard parts is used.
-/

open Filter
namespace Arche.Lessons.Nonstandard.Shared
noncomputable section

/-- The ultrafilter contains no finite set. -/
def Free (U : Ultrafilter ℕ) : Prop := ∀ s : Set ℕ, s.Finite → s ∉ U

lemma exists_free : ∃ U : Ultrafilter ℕ, Free U :=
  ⟨hyperfilter ℕ, fun _ hs => hs.notMem_hyperfilter⟩

variable {U : Ultrafilter ℕ}

/-- A set with a finite complement is in a free ultrafilter. -/
lemma Free.eventually_ge (hU : Free U) (m : ℕ) : ∀ᶠ n in (U : Filter ℕ), m ≤ n := by
  have h := hU {n | ¬ m ≤ n} ((Set.finite_lt_nat m).subset fun n hn => not_le.mp hn)
  by_contra hc
  exact h (Ultrafilter.eventually_not.mpr hc)

lemma Free.le_atTop (hU : Free U) : (U : Filter ℕ) ≤ atTop := by
  intro s hs
  obtain ⟨m, hm⟩ := mem_atTop_sets.mp hs
  exact (hU.eventually_ge m).mono hm

/-- `*ℝ`: sequences of real numbers, compared along `U`. -/
abbrev Hyper (U : Ultrafilter ℕ) : Type := Germ (U : Filter ℕ) ℝ

/-- The class `[a₀, a₁, …]`. The real number `r` is the class of the constant sequence. -/
abbrev mk (a : ℕ → ℝ) : Hyper U := Germ.ofFun a

lemma exists_rep (x : Hyper U) : ∃ a : ℕ → ℝ, x = mk a :=
  Germ.inductionOn x fun a => ⟨a, rfl⟩

lemma mk_eq {a b : ℕ → ℝ} : (mk a : Hyper U) = mk b ↔ ∀ᶠ n in (U : Filter ℕ), a n = b n :=
  Germ.coe_eq
lemma mk_le {a b : ℕ → ℝ} : (mk a : Hyper U) ≤ mk b ↔ ∀ᶠ n in (U : Filter ℕ), a n ≤ b n :=
  Germ.coe_le
lemma mk_lt {a b : ℕ → ℝ} : (mk a : Hyper U) < mk b ↔ ∀ᶠ n in (U : Filter ℕ), a n < b n :=
  Germ.coe_lt
lemma mk_abs (a : ℕ → ℝ) : |(mk a : Hyper U)| = mk fun n => |a n| := Germ.abs_def _
lemma real_mk (r : ℝ) : (r : Hyper U) = mk fun _ => r := rfl
lemma real_le {r s : ℝ} : (r : Hyper U) ≤ s ↔ r ≤ s := Germ.const_le_iff
lemma real_lt {r s : ℝ} : (r : Hyper U) < s ↔ r < s := Germ.const_lt_iff
lemma real_abs (r : ℝ) : ((|r| : ℝ) : Hyper U) = |(r : Hyper U)| := Germ.const_abs r

/-! ### Extensions of sets and functions, internal sets -/

/-- The extension `*A` of a set of real numbers: `[a] ∈ *A` if `aₙ ∈ A` for almost all `n`. -/
def star (A : Set ℝ) : Set (Hyper U) := {x | x.LiftPred (· ∈ A)}

lemma mem_star {A : Set ℝ} {a : ℕ → ℝ} :
    (mk a : Hyper U) ∈ star A ↔ ∀ᶠ n in (U : Filter ℕ), a n ∈ A := Iff.rfl

lemma real_mem_star {A : Set ℝ} {r : ℝ} : (r : Hyper U) ∈ star A ↔ r ∈ A :=
  Germ.liftPred_const_iff

/-- The extension of `f`. For a function `f` that is defined on `A` only, take any values outside
`A`: on `*A` the extension does not depend on them (`fn_congr`). -/
def fn (f : ℝ → ℝ) (x : Hyper U) : Hyper U := x.map f

lemma fn_mk (f : ℝ → ℝ) (a : ℕ → ℝ) : fn f (mk a : Hyper U) = mk fun n => f (a n) := rfl
lemma fn_real (f : ℝ → ℝ) (r : ℝ) : fn f (r : Hyper U) = (f r : ℝ) := rfl

lemma fn_congr {f g : ℝ → ℝ} {A : Set ℝ} (h : ∀ x ∈ A, f x = g x) {x : Hyper U}
    (hx : x ∈ star A) : fn f x = fn g x := by
  obtain ⟨a, rfl⟩ := exists_rep x
  exact mk_eq.mpr ((mem_star.mp hx).mono fun _ hn => h _ hn)

variable {ι : Type*}

/-- The point `([a¹], …, [aᵏ])` of `(*ℝ)ᵏ`. -/
def tuple (a : ι → ℕ → ℝ) : ι → Hyper U := fun i => mk (a i)

lemma exists_tuple (x : ι → Hyper U) : ∃ a : ι → ℕ → ℝ, x = tuple a :=
  ⟨fun i => (exists_rep (x i)).choose, funext fun i => (exists_rep (x i)).choose_spec⟩

lemma tuple_eq [Finite ι] {a b : ι → ℕ → ℝ} (h : (tuple a : ι → Hyper U) = tuple b) :
    ∀ᶠ n in (U : Filter ℕ), (fun i => a i n) = fun i => b i n :=
  (eventually_all.mpr fun i => mk_eq.mp (congrFun h i)).mono fun _ hn => funext hn

/-- The extension of `A ⊆ ℝᵏ`: the `([a¹], …, [aᵏ])` with `(a¹ₙ, …, aᵏₙ) ∈ A` for almost all `n`. -/
def starT (A : Set (ι → ℝ)) : Set (ι → Hyper U) :=
  {x | ∃ a : ι → ℕ → ℝ, x = tuple a ∧ ∀ᶠ n in (U : Filter ℕ), (fun i => a i n) ∈ A}

lemma mem_starT [Finite ι] {A : Set (ι → ℝ)} {a : ι → ℕ → ℝ} :
    (tuple a : ι → Hyper U) ∈ starT A ↔ ∀ᶠ n in (U : Filter ℕ), (fun i => a i n) ∈ A := by
  refine ⟨?_, fun h => ⟨a, rfl, h⟩⟩
  rintro ⟨b, hb, h⟩
  filter_upwards [tuple_eq hb, h] with n h1 h2
  rwa [h1]

/-- The extension of a function of `k` variables, `*f([a¹], …, [aᵏ]) = [f(a¹ₙ, …, aᵏₙ)]`. -/
def fnT (f : (ι → ℝ) → ℝ) (x : ι → Hyper U) : Hyper U :=
  mk fun n => f fun i => (exists_tuple x).choose i n

lemma fnT_tuple [Finite ι] (f : (ι → ℝ) → ℝ) (a : ι → ℕ → ℝ) :
    fnT f (tuple a : ι → Hyper U) = mk fun n => f fun i => a i n :=
  mk_eq.mpr ((tuple_eq (exists_tuple (tuple a : ι → Hyper U)).choose_spec).mono
    fun _ hn => (congrArg f hn).symm)

lemma fnT_congr [Finite ι] {f g : (ι → ℝ) → ℝ} {A : Set (ι → ℝ)} (h : ∀ x ∈ A, f x = g x)
    {x : ι → Hyper U} (hx : x ∈ starT A) : fnT f x = fnT g x := by
  obtain ⟨a, rfl, ha⟩ := hx
  rw [fnT_tuple, fnT_tuple]
  exact mk_eq.mpr (ha.mono fun _ hn => h _ hn)

/-- For one variable the two extensions of a set agree. -/
lemma star_iff_starT {A : Set ℝ} {x : Hyper U} :
    x ∈ star A ↔ ![x] ∈ starT {v : Fin 1 → ℝ | v 0 ∈ A} := by
  obtain ⟨a, rfl⟩ := exists_rep x
  have e : (![mk a] : Fin 1 → Hyper U) = tuple ![a] := by funext i; fin_cases i; rfl
  rw [e, mem_starT]; exact Iff.rfl

/-- For one variable the two extensions of a function agree. -/
lemma fn_eq_fnT (f : ℝ → ℝ) (x : Hyper U) : fn f x = fnT (fun v : Fin 1 → ℝ => f (v 0)) ![x] := by
  obtain ⟨a, rfl⟩ := exists_rep x
  have e : (![mk a] : Fin 1 → Hyper U) = tuple ![a] := by funext i; fin_cases i; rfl
  rw [e, fnT_tuple]; rfl

/-- `S = [Aₙ]`: a class `[a]` is in `S` if and only if `aₙ ∈ Aₙ` for almost all `n`. -/
def Represents (A : ℕ → Set ℝ) (S : Set (Hyper U)) : Prop :=
  ∀ a : ℕ → ℝ, (mk a : Hyper U) ∈ S ↔ ∀ᶠ n in (U : Filter ℕ), a n ∈ A n

/-- Internal sets. -/
def Internal (S : Set (Hyper U)) : Prop := ∃ A : ℕ → Set ℝ, Represents A S

/-- Every sequence of sets defines an internal set. -/
lemma exists_represents (A : ℕ → Set ℝ) : ∃ S : Set (Hyper U), Represents A S := by
  refine ⟨{x | ∃ a, x = mk a ∧ ∀ᶠ n in (U : Filter ℕ), a n ∈ A n}, fun a => ⟨?_, fun h => ⟨a, rfl, h⟩⟩⟩
  rintro ⟨b, hb, h⟩
  filter_upwards [mk_eq.mp hb, h] with n h1 h2
  rwa [h1]

lemma internal_star (A : Set ℝ) : Internal (star A : Set (Hyper U)) :=
  ⟨fun _ => A, fun _ => Iff.rfl⟩

lemma Represents.inter {A B : ℕ → Set ℝ} {S T : Set (Hyper U)} (hA : Represents A S)
    (hB : Represents B T) : Represents (fun n => A n ∩ B n) (S ∩ T) := fun a => by
  rw [Set.mem_inter_iff, hA, hB, ← eventually_and]; rfl

lemma Represents.compl {A : ℕ → Set ℝ} {S : Set (Hyper U)} (hA : Represents A S) :
    Represents (fun n => (A n)ᶜ) Sᶜ := fun a => by
  rw [Set.mem_compl_iff, hA, ← Ultrafilter.eventually_not]; rfl

lemma Represents.union {A B : ℕ → Set ℝ} {S T : Set (Hyper U)} (hA : Represents A S)
    (hB : Represents B T) : Represents (fun n => A n ∪ B n) (S ∪ T) := fun a => by
  rw [Set.mem_union, hA, hB, ← Ultrafilter.eventually_or]; rfl

lemma Internal.union {S T : Set (Hyper U)} (hS : Internal S) (hT : Internal T) :
    Internal (S ∪ T) := ⟨_, hS.choose_spec.union hT.choose_spec⟩
lemma Internal.inter {S T : Set (Hyper U)} (hS : Internal S) (hT : Internal T) :
    Internal (S ∩ T) := ⟨_, hS.choose_spec.inter hT.choose_spec⟩
lemma Internal.compl {S : Set (Hyper U)} (hS : Internal S) : Internal Sᶜ :=
  ⟨_, hS.choose_spec.compl⟩
lemma Internal.diff {S T : Set (Hyper U)} (hS : Internal S) (hT : Internal T) :
    Internal (S \ T) := hS.inter hT.compl

/-! ### The numbers of `*ℕ` and sequences -/

/-- `*ℕ`, with `0`, as a subset of `*ℝ`. -/
def starNat : Set (Hyper U) := star (Set.range ((↑) : ℕ → ℝ))

lemma mk_nat (k : ℕ → ℕ) : (mk (fun n => (k n : ℝ)) : Hyper U) ∈ starNat :=
  mem_star.mpr (Eventually.of_forall fun n => ⟨k n, rfl⟩)

lemma exists_nat_rep {N : Hyper U} (hN : N ∈ starNat) :
    ∃ k : ℕ → ℕ, N = mk fun n => (k n : ℝ) := by
  obtain ⟨a, rfl⟩ := exists_rep N
  refine ⟨fun n => ⌊a n⌋₊, mk_eq.mpr ((mem_star.mp hN).mono ?_)⟩
  rintro n ⟨k, hk⟩
  simp [← hk]

/-- The extension of a sequence `n ↦ aₙ`, which is a function on `ℕ ⊆ ℝ`, to `*ℕ`. -/
def seq (a : ℕ → ℝ) (N : Hyper U) : Hyper U := fn (fun x => a ⌊x⌋₊) N

lemma seq_mk (a : ℕ → ℝ) (k : ℕ → ℕ) :
    seq a (mk (fun n => (k n : ℝ)) : Hyper U) = mk fun n => a (k n) := by simp [seq, fn_mk]

lemma seq_nat (a : ℕ → ℝ) (k : ℕ) : seq a (((k : ℝ)) : Hyper U) = (a k : ℝ) :=
  seq_mk a fun _ => k

/-! ### Finite and infinitesimal numbers -/

def IsFin (x : Hyper U) : Prop := ∃ r : ℝ, |x| ≤ r
def Infinitesimal (x : Hyper U) : Prop := ∀ r : ℝ, 0 < r → |x| ≤ r
/-- `x ≈ y`. -/
def Near (x y : Hyper U) : Prop := Infinitesimal (x - y)
/-- The standard part, defined for all `x` and of interest for finite `x`: the real number at the
cut that `x` makes. -/
def st (x : Hyper U) : ℝ := sSup {q : ℝ | (q : Hyper U) ≤ x}

lemma isFin_mk {a : ℕ → ℝ} :
    IsFin (mk a : Hyper U) ↔ ∃ r : ℝ, ∀ᶠ n in (U : Filter ℕ), |a n| ≤ r := by
  simp only [IsFin, mk_abs, real_mk, mk_le]
lemma near_mk {a b : ℕ → ℝ} :
    Near (mk a : Hyper U) (mk b) ↔ ∀ r : ℝ, 0 < r → ∀ᶠ n in (U : Filter ℕ), |a n - b n| ≤ r := by
  have : (mk a - mk b : Hyper U) = mk fun n => a n - b n := rfl
  simp only [Near, Infinitesimal, this, mk_abs, real_mk, mk_le]

lemma isFin_real (r : ℝ) : IsFin (r : Hyper U) := ⟨|r|, (real_abs r).ge⟩
lemma Infinitesimal.isFin {x : Hyper U} (h : Infinitesimal x) : IsFin x := ⟨1, h 1 one_pos⟩
lemma IsFin.add {x y : Hyper U} (hx : IsFin x) (hy : IsFin y) : IsFin (x + y) := by
  obtain ⟨r, hr⟩ := hx; obtain ⟨s, hs⟩ := hy
  exact ⟨r + s, (abs_add_le x y).trans (add_le_add hr hs)⟩
lemma IsFin.mul {x y : Hyper U} (hx : IsFin x) (hy : IsFin y) : IsFin (x * y) := by
  obtain ⟨r, hr⟩ := hx; obtain ⟨s, hs⟩ := hy
  exact ⟨r * s, (abs_mul x y).le.trans
    (mul_le_mul hr hs (abs_nonneg _) ((abs_nonneg _).trans hr))⟩
lemma IsFin.neg {x : Hyper U} (hx : IsFin x) : IsFin (-x) := by simpa [IsFin] using hx
lemma IsFin.of_abs_le {x y : Hyper U} (hy : IsFin y) (h : |x| ≤ |y|) : IsFin x :=
  hy.imp fun _ hr => h.trans hr

lemma infinitesimal_zero : Infinitesimal (0 : Hyper U) := fun r hr => by
  rw [abs_zero]; exact real_le.mpr hr.le
lemma Infinitesimal.add {x y : Hyper U} (hx : Infinitesimal x) (hy : Infinitesimal y) :
    Infinitesimal (x + y) := fun r hr => by
  refine (abs_add_le x y).trans ((add_le_add (hx (r/2) (half_pos hr)) (hy (r/2) (half_pos hr))).trans ?_)
  exact (real_le (U := U)).mpr (add_halves r).le
lemma Infinitesimal.neg {x : Hyper U} (hx : Infinitesimal x) : Infinitesimal (-x) := by
  simpa [Infinitesimal] using hx
lemma Infinitesimal.mul_fin {x y : Hyper U} (hx : Infinitesimal x) (hy : IsFin y) :
    Infinitesimal (x * y) := fun r hr => by
  obtain ⟨s, hs⟩ := hy
  have s0 : 0 ≤ s := (real_le (U := U)).mp ((abs_nonneg y).trans hs)
  have h1 := hx (r / (s + 1)) (by positivity)
  refine (abs_mul x y).le.trans ((mul_le_mul h1 hs (abs_nonneg _)
    (real_le.mpr (by positivity))).trans ((real_le (U := U)).mpr ?_))
  change r / (s + 1) * s ≤ r
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith
lemma Infinitesimal.of_abs_le {x y : Hyper U} (hy : Infinitesimal y) (h : |x| ≤ |y|) :
    Infinitesimal x := fun r hr => h.trans (hy r hr)

lemma Near.refl (x : Hyper U) : Near x x := by simpa [Near] using infinitesimal_zero
lemma Near.symm {x y : Hyper U} (h : Near x y) : Near y x := by simpa [Near] using h.neg
lemma Near.trans {x y z : Hyper U} (h : Near x y) (g : Near y z) : Near x z := by
  simpa [Near] using h.add g
lemma Near.isFin {x y : Hyper U} (h : Near x y) (hy : IsFin y) : IsFin x := by
  simpa using Infinitesimal.isFin h |>.add hy

/-- hyperreals, step 3: two real numbers with an infinitesimal difference are equal. -/
lemma near_real {s t : ℝ} (h : Near (s : Hyper U) t) : s = t := by
  refine eq_of_abs_sub_le_all fun r hr => (real_le (U := U)).mp ?_
  rw [real_abs]; exact h r hr

/-- hyperreals, step 3: the supremum of the real numbers `q ≤ x` is infinitely near to `x`. -/
lemma near_st {x : Hyper U} (hx : IsFin x) : Near x (st x) := by
  obtain ⟨b, hb⟩ := hx
  have ne : {q : ℝ | (q : Hyper U) ≤ x}.Nonempty := ⟨-b, (abs_le.mp hb).1⟩
  have bd : BddAbove {q : ℝ | (q : Hyper U) ≤ x} :=
    ⟨b, fun q hq => real_le.mp (hq.trans (abs_le.mp hb).2)⟩
  intro r hr
  obtain ⟨q, hq, hqr⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (st x) hr)
  have lower : ((st x - r : ℝ) : Hyper U) ≤ x := (real_le.mpr hqr.le).trans hq
  have upper : x < ((st x + r : ℝ) : Hyper U) := by
    by_contra h
    linarith [le_csSup bd (show st x + r ∈ {q : ℝ | (q : Hyper U) ≤ x} from not_lt.mp h),
      show sSup {q : ℝ | (q : Hyper U) ≤ x} = st x from rfl]
  have e1 : ((st x - r : ℝ) : Hyper U) = (st x : Hyper U) - r := rfl
  have e2 : ((st x + r : ℝ) : Hyper U) = (st x : Hyper U) + r := rfl
  rw [e1] at lower; rw [e2] at upper
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- hyperreals, step 3: the standard part is the only real number infinitely near to `x`. -/
lemma st_eq {x : Hyper U} {s : ℝ} (h : Near x s) : st x = s :=
  near_real ((near_st (h.isFin (isFin_real s))).symm.trans h)

lemma st_real (r : ℝ) : st (r : Hyper U) = r := st_eq (Near.refl _)
lemma st_congr {x y : Hyper U} (hy : IsFin y) (h : Near x y) : st x = st y :=
  st_eq (h.trans (near_st hy))

/-- hyperreals, step 4, sums. -/
lemma st_add {x y : Hyper U} (hx : IsFin x) (hy : IsFin y) : st (x + y) = st x + st y := by
  refine st_eq ?_
  have h := (near_st hx).add (near_st hy)
  have e : ((st x + st y : ℝ) : Hyper U) = (st x : Hyper U) + st y := rfl
  rw [Near, e]; convert h using 1; ring

/-- hyperreals, step 4, products: `xy - st = sη + tε + εη`. -/
lemma st_mul {x y : Hyper U} (hx : IsFin x) (hy : IsFin y) : st (x * y) = st x * st y := by
  refine st_eq ?_
  have hε := near_st hx
  have hη := near_st hy
  have h := ((hη.mul_fin (isFin_real (st x))).add (hε.mul_fin (isFin_real (st y)))).add
    (hε.mul_fin (Infinitesimal.isFin hη))
  have e : ((st x * st y : ℝ) : Hyper U) = (st x : Hyper U) * st y := rfl
  rw [Near, e]; convert h using 1; ring

/-- hyperreals, step 4, order: `s - t ≤ η - ε` is at most every positive real number. -/
lemma st_mono {x y : Hyper U} (hx : IsFin x) (hy : IsFin y) (h : x ≤ y) : st x ≤ st y := by
  refine le_of_forall_pos_le_add fun r hr => (real_le (U := U)).mp ?_
  have hd := (le_abs_self _).trans (((near_st hy).add (near_st hx).neg) r hr)
  have e : ((st y + r : ℝ) : Hyper U) = (st y : Hyper U) + r := rfl
  rw [e]; linarith

/-- An element of `*ℕ` that is not finite is larger than every real number. -/
lemma lt_of_infinite {N : Hyper U} (hN : N ∈ starNat) (h : ¬ IsFin N) (r : ℝ) : (r : Hyper U) < N := by
  by_contra hr
  obtain ⟨k, rfl⟩ := exists_nat_rep hN
  have h0 : (0 : Hyper U) ≤ mk fun n => (k n : ℝ) :=
    mk_le.mpr (Eventually.of_forall fun n => Nat.cast_nonneg _)
  exact h ⟨r, by rw [abs_of_nonneg h0]; exact not_lt.mp hr⟩

lemma not_isFin_of_lt {x : Hyper U} (h : ∀ r : ℝ, (r : Hyper U) < x) : ¬ IsFin x :=
  fun ⟨r, hr⟩ => (h r).not_ge ((le_abs_self x).trans hr)

/-- hyperreals (b): a sequence that tends to infinity is an infinite number. -/
lemma not_isFin_of_tendsto (hU : Free U) {a : ℕ → ℝ} (h : Tendsto a atTop atTop) :
    ¬ IsFin (mk a : Hyper U) :=
  not_isFin_of_lt fun r => mk_lt.mpr (hU.le_atTop (h.eventually_gt_atTop r))

/-- There is an infinite number in `*ℕ`. -/
lemma exists_infinite (hU : Free U) : ∃ N ∈ (starNat : Set (Hyper U)), ¬ IsFin N :=
  ⟨_, mk_nat id, not_isFin_of_tendsto hU tendsto_natCast_atTop_atTop⟩

/-- `ℕ` as a subset of `*ℝ`. -/
def stdNat : Set (Hyper U) := {x | ∃ n : ℕ, x = ((n : ℝ) : Hyper U)}

lemma stdNat_subset : (stdNat : Set (Hyper U)) ⊆ starNat := by
  rintro _ ⟨n, rfl⟩; exact mk_nat fun _ => n

/-- A finite element of `*ℕ` is a natural number: a sequence that takes finitely many values is
constant for almost all indices. -/
lemma finite_nat {N : Hyper U} (hN : N ∈ starNat) (h : IsFin N) : N ∈ stdNat := by
  obtain ⟨k, rfl⟩ := exists_nat_rep hN
  obtain ⟨r, hr⟩ := isFin_mk.mp h
  have hm : Set.Iic ⌊r⌋₊ ∈ U.map k := hr.mono fun n hn =>
    Nat.le_floor ((le_abs_self _).trans hn)
  obtain ⟨m, -, hm⟩ := Ultrafilter.eq_pure_of_finite_mem (Set.finite_Iic _) hm
  refine ⟨m, mk_eq.mpr ?_⟩
  have h1 : {m} ∈ U.map k := by rw [hm]; exact rfl
  exact mem_of_superset (Ultrafilter.mem_map.mp h1) fun n hn => congrArg Nat.cast hn

/-! ### Points of `(*ℝ)ᵏ`, coordinate by coordinate -/

variable {κ : Type*}

/-- A point of `ℝᵏ` as a point of `(*ℝ)ᵏ`. -/
def realT (p : ι → ℝ) : ι → Hyper U := fun i => (p i : Hyper U)
/-- `x ≈ y` in each coordinate. -/
def NearT (x y : ι → Hyper U) : Prop := ∀ i, Near (x i) (y i)
def IsFinT (x : ι → Hyper U) : Prop := ∀ i, IsFin (x i)
def stT (x : ι → Hyper U) : ι → ℝ := fun i => st (x i)
/-- The extension of a function with values in `ℝᵐ`. -/
def fnV (f : (ι → ℝ) → κ → ℝ) (x : ι → Hyper U) : κ → Hyper U := fun j => fnT (fun v => f v j) x

lemma fnV_tuple [Finite ι] (f : (ι → ℝ) → κ → ℝ) (a : ι → ℕ → ℝ) :
    fnV f (tuple a : ι → Hyper U) = tuple fun j n => f (fun i => a i n) j :=
  funext fun _ => fnT_tuple _ a

end
end Arche.Lessons.Nonstandard.Shared
