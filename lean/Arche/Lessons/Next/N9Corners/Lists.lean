import Arche.Lessons.Next.N9Corners.FiniteMembers
import Arche.Lessons.First.W2Structures.Signatures
import Arche.Lessons.Next.N13Memory.Syntactic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.ZMod.Basic

/-! # Endless lists of laws

Lists of identities such that a finite algebra belongs to a class exactly if all but finitely many
of them hold in it: groups of order a power of two, groups of odd order, monoids without a group
inside, nilpotent groups. -/

namespace Arche.Lessons.Next.N9Corners.Lists
open Arche.Lessons.UniversalAlgebra.Free SharedA FiniteMembers
open Arche.Lessons.First.W2Structures.Signatures (monoidSig monoidAlg)

/-! ## The laws `L`, repeated again and again between the others -/

section
variable {σ : Signature.{0}} {m : ℕ} [NeZero m]

/-- At the even places the finitely many laws `L` again and again, at the odd places the list `d`. -/
def listed (L : Fin m → Term σ ℕ × Term σ ℕ) (d : ℕ → Term σ ℕ × Term σ ℕ) :
    ℕ → Term σ ℕ × Term σ ℕ :=
  fun n => if n % 2 = 0 then L (Fin.ofNat m (n / 2)) else d (n / 2)

variable {L : Fin m → Term σ ℕ × Term σ ℕ} {d : ℕ → Term σ ℕ × Term σ ℕ}

lemma listed_odd (n : ℕ) : listed L d (2 * n + 1) = d n := by
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  simp [listed, h1, h2]

lemma listed_even (i : Fin m) (k : ℕ) : listed L d (2 * (i + m * k)) = L i := by
  have h1 : 2 * (i.1 + m * k) % 2 = 0 := by omega
  have h2 : 2 * (i.1 + m * k) / 2 = i + m * k := by omega
  have h3 : Fin.ofNat m (i + m * k) = i := by
    apply Fin.ext
    simp [Fin.ofNat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]
  simp only [listed, h1, h2, h3, ite_true]

/-- The laws `L` hold in every algebra that is counted. -/
lemma almost_listed (A : Alg.{0,0} σ) : Almost (listed L d) A ↔
    (∀ i, Holds A (L i).1 (L i).2) ∧ {n | ¬ Holds A (d n).1 (d n).2}.Finite := by
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · by_contra no
      refine Set.infinite_of_injective_forall_mem (f := fun k => 2 * (i.1 + m * k)) ?_ (fun k => ?_) h
      · intro k l e
        have : m * k = m * l := by simp only at e; omega
        exact Nat.eq_of_mul_eq_mul_left (NeZero.pos m) this
      · simpa only [Set.mem_ofPred_eq, listed_even] using no
    · refine (h.preimage (f := fun n => 2 * n + 1) (fun a _ b _ e => by simp only at e; omega)).subset
        fun n hn => ?_
      simpa only [Set.mem_preimage, Set.mem_ofPred_eq, listed_odd] using hn
  · rintro ⟨h, k⟩
    refine (k.image fun n => 2 * n + 1).subset fun n hn => ?_
    rcases Nat.mod_two_eq_zero_or_one n with e | e
    · refine absurd (h (Fin.ofNat m (n / 2))) ?_
      simpa only [Set.mem_ofPred_eq, listed, e, ite_true] using hn
    · refine ⟨n / 2, ?_, by simp only; omega⟩
      have : n = 2 * (n / 2) + 1 := by omega
      rw [Set.mem_ofPred_eq, this, listed_odd] at hn
      exact hn

/-- If the class consists of the models of `L` with a property `Q`, and `Q` means for the finite
models that almost all identities of `d` hold, the list describes the class. -/
lemma listed_by {P : Alg.{0,0} σ → Prop} (h : ∀ A : Alg.{0,0} σ, Finite A → Nonempty A →
    (P A ↔ (∀ i, Holds A (L i).1 (L i).2) ∧ {n | ¬ Holds A (d n).1 (d n).2}.Finite)) :
    ListedBy P (listed L d) := fun A f n => (h A f n).trans (almost_listed A).symm

/-- If a law fails only finitely often, it holds somewhere. -/
lemma holds_somewhere {A : Alg.{0,0} σ} (h : {n | ¬ Holds A (d n).1 (d n).2}.Finite) :
    ∃ n, Holds A (d n).1 (d n).2 := by
  obtain ⟨n, hn⟩ := h.exists_notMem
  exact ⟨n, not_not.mp hn⟩
end

/-- The laws of groups with a list `d`, for a property `Q` of groups. -/
lemma group_list {d : ℕ → Term (gSig Empty) ℕ × Term (gSig Empty) ℕ} (Q : ∀ (G : Type) [Group G], Prop)
    (h : ∀ (G : Type) [Group G] [Finite G], Q G ↔ {n | ¬ Holds (grp G) (d n).1 (d n).2}.Finite) :
    ListedBy (fun A => ∃ (G : Type) (_ : Group G), A = grp G ∧ Finite G ∧ Q G)
      (listed (law Empty) d) := by
  refine listed_by fun A f n => ?_
  rw [laws_iff_grp]
  constructor
  · rintro ⟨G, _, rfl, _, q⟩
    exact ⟨⟨G, _, rfl⟩, (h G).mp q⟩
  · rintro ⟨⟨G, _, rfl⟩, k⟩
    have : Finite G := f
    exact ⟨G, _, rfl, f, (h G).mpr k⟩

/-- `xⁿ ≈ e`. -/
def powLaw (n : ℕ) : Term (gSig Empty) ℕ × Term (gSig Empty) ℕ := (powT (.var 0) n, oneT)

lemma powLaw_iff (G : Type) [Group G] (n : ℕ) :
    Holds (grp G) (powLaw n).1 (powLaw n).2 ↔ ∀ x : G, x ^ n = 1 :=
  ⟨fun h x => (value_powT G (fun i : Empty => i.elim) (fun _ => x) (.var 0) n).symm.trans (h fun _ => x),
    fun h a => (value_powT G (fun i : Empty => i.elim) a (.var 0) n).trans (h (a 0))⟩

/-! ## Powers of two -/

lemma powers_of_two (G : Type) [Group G] [Finite G] : (∃ k, Nat.card G = 2 ^ k) ↔
    {n | ¬ Holds (grp G) (powLaw (2 ^ (n + 1))).1 (powLaw (2 ^ (n + 1))).2}.Finite := by
  constructor
  · rintro ⟨k, hk⟩
    refine (Set.finite_Iio k).subset fun n hn => ?_
    by_contra le
    refine hn ((powLaw_iff G _).mpr fun x => ?_)
    -- all laws from `x ^ (2 ^ k) = e` on hold
    obtain ⟨c, hc⟩ : 2 ^ k ∣ 2 ^ (n + 1) := pow_dvd_pow 2 (by simp only [Set.mem_Iio] at le; omega)
    rw [hc, ← hk, pow_mul, pow_card_eq_one', one_pow]
  · intro h
    obtain ⟨n, hn⟩ := holds_somewhere h
    rw [powLaw_iff] at hn
    refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun {p} hp hd => ?_⟩
    -- by Cauchy's theorem no other prime number divides the number of elements
    have := Fact.mk hp
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hd
    have d : p ∣ 2 ^ (n + 1) := hx ▸ orderOf_dvd_of_pow_eq_one (hn x)
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow d)

/-! ## Odd order -/

/-- `1·3·5 ⋯ (2n+3)`. -/
def odds (n : ℕ) : ℕ := ∏ i ∈ Finset.range (n + 2), (2 * i + 1)

lemma odds_odd (n : ℕ) : Odd (odds n) := by
  unfold odds
  induction n + 2 with
  | zero => exact odd_one
  | succ k ih => rw [Finset.prod_range_succ]; exact ih.mul ⟨k, rfl⟩

lemma odd_order (G : Type) [Group G] [Finite G] : Odd (Nat.card G) ↔
    {n | ¬ Holds (grp G) (powLaw (odds n)).1 (powLaw (odds n)).2}.Finite := by
  constructor
  · rintro ⟨k, hk⟩
    refine (Set.finite_Iio k).subset fun n hn => ?_
    by_contra le
    refine hn ((powLaw_iff G _).mpr fun x => ?_)
    -- the number of elements is one of the factors
    obtain ⟨c, hc⟩ : 2 * k + 1 ∣ odds n := Finset.dvd_prod_of_mem (fun i => 2 * i + 1)
      (Finset.mem_range.mpr (by simp only [Set.mem_Iio] at le; omega))
    rw [hc, ← hk, pow_mul, pow_card_eq_one', one_pow]
  · intro h
    obtain ⟨n, hn⟩ := holds_somewhere h
    rw [powLaw_iff] at hn
    by_contra even
    have := Fact.mk Nat.prime_two
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (Nat.not_odd_iff_even.mp even).two_dvd
    have d : 2 ∣ odds n := hx ▸ orderOf_dvd_of_pow_eq_one (hn x)
    exact Nat.not_even_iff_odd.mpr (odds_odd n) (even_iff_two_dvd.mpr d)

/-! ## Monoids without a group inside -/

section
variable {X : Type}
def mulM (t u : Term monoidSig X) : Term monoidSig X := .app .mul (![t, u] : Fin 2 → _)
def oneM : Term monoidSig X := .app .one (Fin.elim0 : Fin 0 → _)
def powM (t : Term monoidSig X) : ℕ → Term monoidSig X
  | 0 => oneM
  | n + 1 => mulM (powM t n) t
end

instance (M : Type) [h : Monoid M] : Monoid (monoidAlg M) := h

lemma value_powM (M : Type) [Monoid M] {X : Type} (a : X → monoidAlg M) (t : Term monoidSig X)
    (n : ℕ) : value a (powM t n) = value a t ^ n := by
  induction n with
  | zero => exact (pow_zero (value a t)).symm
  | succ n ih =>
    refine Eq.trans ?_ (pow_succ (value a t) n).symm
    exact congrArg (fun z : monoidAlg M => z * value a t) ih

/-- The laws of monoids. -/
def lawM : Fin 3 → Term monoidSig ℕ × Term monoidSig ℕ
  | 0 => (mulM (mulM (.var 0) (.var 1)) (.var 2), mulM (.var 0) (mulM (.var 1) (.var 2)))
  | 1 => (mulM oneM (.var 0), .var 0)
  | 2 => (mulM (.var 0) oneM, .var 0)

lemma lawM_iff (A : Alg.{0,0} monoidSig) :
    (∀ i, Holds A (lawM i).1 (lawM i).2) ↔ ∃ (M : Type) (_ : Monoid M), A = monoidAlg M := by
  constructor
  · intro h
    let m : A → A → A := fun x y => A.op .mul (![x, y] : Fin 2 → _)
    let e : A := A.op .one (Fin.elim0 : Fin 0 → _)
    have vm (a : ℕ → A) (t u : Term monoidSig ℕ) : value a (mulM t u) = m (value a t) (value a u) :=
      congrArg (A.op .mul) (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))
    have ve (a : ℕ → A) : value a (oneM : Term monoidSig ℕ) = e :=
      congrArg (A.op .one) (funext fun i : Fin 0 => i.elim0)
    let val (x y z : A) : ℕ → A := fun | 0 => x | 1 => y | _ => z
    have h0 (x y z : A) : m (m x y) z = m x (m y z) := by
      have := h 0 (val x y z)
      simp only [lawM, vm] at this
      exact this
    have h1 (x : A) : m e x = x := by
      have := h 1 (val x x x)
      simp only [lawM, vm, ve] at this
      exact this
    have h2 (x : A) : m x e = x := by
      have := h 2 (val x x x)
      simp only [lawM, vm, ve] at this
      exact this
    let g : Monoid A.carrier := { mul := m, one := e, mul_assoc := h0, one_mul := h1, mul_one := h2 }
    refine ⟨A.carrier, g, congrArg (Alg.mk A.carrier) (funext fun c => funext fun a => ?_)⟩
    match c, a with
    | .mul, a => exact congrArg (A.op .mul) (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))
    | .one, a => exact congrArg (A.op .one) (funext fun i : Fin 0 => i.elim0)
  · rintro ⟨M, _, rfl⟩ i a
    match i with
    | 0 => exact mul_assoc (G := M) _ _ _
    | 1 => exact one_mul (M := M) _
    | 2 => exact mul_one (M := M) _

/-- `S ⊆ M` is closed under multiplication and a group with it, with the neutral element `e`,
which may be another one than that of `M`. -/
structure IsGroupIn {M : Type} [Monoid M] (S : Set M) (e : M) : Prop where
  mul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S
  mem : e ∈ S
  one : ∀ a ∈ S, e * a = a ∧ a * e = a
  inv : ∀ a ∈ S, ∃ b ∈ S, b * a = e ∧ a * b = e

/-- Every group inside `M` has one element. -/
def NoGroup (M : Type) [Monoid M] : Prop := ∀ (S : Set M) (e : M), IsGroupIn S e → S = {e}

/-- If `x ^ (n+1) = x ^ n`, the same holds with every larger `n`. -/
lemma stays {M : Type} [Monoid M] {x : M} {n k : ℕ} (h : x ^ (n + 1) = x ^ n) (le : n ≤ k) :
    x ^ (k + 1) = x ^ k := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [show n + c + 1 = n + 1 + c by omega, pow_add, h, ← pow_add]

/-- In a group `g ^ (n+1) = g ^ n` gives that `g` is the neutral element. -/
lemma neutral {M : Type} [Monoid M] {S : Set M} {e : M} (h : IsGroupIn S e) {g : M} (hg : g ∈ S)
    (n : ℕ) (k : g ^ (n + 2) = g ^ (n + 1)) : g = e := by
  obtain ⟨b, -, -, hb⟩ := h.inv g hg
  have mem (j : ℕ) : g ^ (j + 1) ∈ S := by
    induction j with
    | zero => simpa using hg
    | succ j ih => rw [pow_succ]; exact h.mul _ ih _ hg
  have cancel (j : ℕ) : g ^ (j + 2) * b = g ^ (j + 1) := by
    rw [pow_succ, mul_assoc, hb, (h.one _ (mem j)).2]
  induction n with
  | zero =>
    have c := cancel 0
    rw [k] at c
    simpa [hb] using c.symm
  | succ n ih =>
    apply ih
    rw [← cancel (n + 1), k, cancel n]

/-- The powers that occur again and again form a group. -/
lemma powers_group {M : Type} [Monoid M] {x : M} {i p : ℕ} (hp : 1 ≤ p)
    (h : x ^ (i + p) = x ^ i) : IsGroupIn {y | ∃ m, i ≤ m ∧ y = x ^ m} (x ^ (i * p)) := by
  have per (m q : ℕ) (hm : i ≤ m) : x ^ (m + q * p) = x ^ m := by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show i + c + (q + 1) * p = (i + p) + (c + q * p) by ring, pow_add, h, ← pow_add,
        show i + (c + q * p) = i + c + q * p by ring, ih]
  have ip : i ≤ i * p := Nat.le_mul_of_pos_right i hp
  refine ⟨?_, ⟨_, ip, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨m, hm, rfl⟩ _ ⟨n, hn, rfl⟩
    exact ⟨m + n, by omega, (pow_add x m n).symm⟩
  · rintro _ ⟨m, hm, rfl⟩
    rw [← pow_add, ← pow_add, add_comm (i * p), per m i hm]
    exact ⟨rfl, rfl⟩
  · rintro _ ⟨m, hm, rfl⟩
    -- an exponent that makes with `m` a multiple of the period
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hp
    have e : i * (1 + c) + m * c + m = i * (1 + c) + m * (1 + c) := by ring
    refine ⟨x ^ (i * (1 + c) + m * c), ⟨_, by omega, rfl⟩, ?_, ?_⟩
    · rw [← pow_add, e, per _ _ ip]
    · rw [← pow_add, add_comm m, e, per _ _ ip]

/-- If `M` has `n` elements and no group with more than one element inside, `x ^ (n+1) = x ^ n`. -/
lemma settles {M : Type} [Monoid M] [Finite M] (h : NoGroup M) (x : M) :
    x ^ (Nat.card M + 1) = x ^ Nat.card M := by
  -- among `x, …, x ^ (n+1)` two are equal
  obtain ⟨a, b, ne, e⟩ : ∃ a b : Fin (Nat.card M + 1), a ≠ b ∧ x ^ (a.1 + 1) = x ^ (b.1 + 1) := by
    by_contra no
    push Not at no
    have inj : Function.Injective fun a : Fin (Nat.card M + 1) => x ^ (a.1 + 1) := fun a b e => by
      by_contra ne
      exact no a b ne e
    have := Nat.card_le_card_of_injective _ inj
    simp at this
  wlog lt : a < b generalizing a b
  · exact this b a ne.symm e.symm (lt_of_le_of_ne (not_lt.mp lt) ne.symm)
  have lt' : a.1 < b.1 := lt
  have hb := b.2
  have per : x ^ (a.1 + 1 + (b.1 - a.1)) = x ^ (a.1 + 1) := by
    rw [show a.1 + 1 + (b.1 - a.1) = b.1 + 1 by omega]; exact e.symm
  have one := h _ _ (powers_group (by omega) per)
  have e1 : x ^ (a.1 + 1 + 1) = _ := one.subset ⟨_, by omega, rfl⟩
  have e2 : x ^ (a.1 + 1) = _ := one.subset ⟨_, le_rfl, rfl⟩
  exact stays (e1.trans e2.symm) (by omega)

/-- `x ^ (n+1) ≈ x ^ n`. -/
def settleLaw (n : ℕ) : Term monoidSig ℕ × Term monoidSig ℕ := (powM (.var 0) (n + 1), powM (.var 0) n)

lemma settleLaw_iff (M : Type) [Monoid M] (n : ℕ) :
    Holds (monoidAlg M) (settleLaw n).1 (settleLaw n).2 ↔ ∀ x : M, x ^ (n + 1) = x ^ n :=
  ⟨fun h x => (value_powM M (fun _ => x) (.var 0) (n + 1)).symm.trans
      ((h fun _ => x).trans (value_powM M (fun _ => x) (.var 0) n)),
    fun h a => (value_powM M a (.var 0) (n + 1)).trans
      ((h (a 0)).trans (value_powM M a (.var 0) n).symm)⟩

lemma no_group (M : Type) [Monoid M] [Finite M] : NoGroup M ↔
    {n | ¬ Holds (monoidAlg M) (settleLaw (n + 1)).1 (settleLaw (n + 1)).2}.Finite := by
  constructor
  · intro h
    refine (Set.finite_Iio (Nat.card M)).subset fun n hn => ?_
    by_contra le
    exact hn ((settleLaw_iff M _).mpr fun x =>
      stays (settles h x) (by simp only [Set.mem_Iio] at le; omega))
  · intro h S e hS
    obtain ⟨n, hn⟩ := holds_somewhere (d := fun n => settleLaw (n + 1)) h
    rw [settleLaw_iff] at hn
    exact Set.eq_singleton_iff_unique_mem.mpr ⟨hS.mem, fun g hg => neutral hS hg n (hn g)⟩

/-- `alg.corners.eg-lists`. Three lists of identities; a finite algebra, not empty, belongs to the
class exactly if all but finitely many identities of the list hold in it. -/
theorem lists :
    ListedBy (fun A => ∃ (G : Type) (_ : Group G), A = grp G ∧ Finite G ∧ ∃ k, Nat.card G = 2 ^ k)
      (listed (law Empty) fun n => powLaw (2 ^ (n + 1))) ∧
    ListedBy (fun A => ∃ (G : Type) (_ : Group G), A = grp G ∧ Finite G ∧ Odd (Nat.card G))
      (listed (law Empty) fun n => powLaw (∏ i ∈ Finset.range (n + 2), (2 * i + 1))) ∧
    ListedBy (fun A => ∃ (M : Type) (_ : Monoid M), A = monoidAlg M ∧ Finite M ∧ NoGroup M)
      (listed lawM fun n => settleLaw (n + 1)) := by
  refine ⟨group_list (fun G _ => ∃ k, Nat.card G = 2 ^ k) fun G _ _ => powers_of_two G,
    group_list (fun G _ => Odd (Nat.card G)) fun G _ _ => odd_order G, listed_by fun A f _ => ?_⟩
  rw [lawM_iff]
  constructor
  · rintro ⟨M, _, rfl, _, q⟩
    exact ⟨⟨M, _, rfl⟩, (no_group M).mp q⟩
  · rintro ⟨⟨M, _, rfl⟩, k⟩
    have : Finite M := f
    exact ⟨M, _, rfl, f, (no_group M).mpr k⟩

/-! ## The exercise: (a) nilpotent groups -/

/-- `[x,y] = x y x⁻¹ y⁻¹`. -/
def commT {X : Type} (t u : Term (gSig Empty) X) : Term (gSig Empty) X :=
  mulT (mulT (mulT t u) (invT t)) (invT u)

/-- `cT n` is the term `c_{n+1}`: `c₁ = x₁` and `c_{n+1} = [c_n, x_{n+1}]`, with letters counted from
`0`. -/
def cT : ℕ → Term (gSig Empty) ℕ
  | 0 => .var 0
  | n + 1 => commT (cT n) (.var (n + 1))

/-- The value of `c_{n+1}` in a group. -/
def c {G : Type} [Group G] (a : ℕ → G) : ℕ → G
  | 0 => a 0
  | n + 1 => c a n * a (n + 1) * (c a n)⁻¹ * (a (n + 1))⁻¹

lemma value_cT (G : Type) [Group G] (a : ℕ → G) (n : ℕ) : value (A := grp G) a (cT n) = c a n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun z : G => z * a (n + 1) * z⁻¹ * (a (n + 1))⁻¹) ih

lemma cT_iff (G : Type) [Group G] (n : ℕ) : Holds (grp G) (cT n) oneT ↔ ∀ a : ℕ → G, c a n = 1 :=
  ⟨fun h a => (value_cT G a n).symm.trans (h a), fun h a => (value_cT G a n).trans (h a)⟩

/-- Step 1. If `c_n ≈ e` holds, then `c_{n+1} = [e, x_{n+1}] = e` holds as well. -/
lemma c_stays {G : Type} [Group G] {n k : ℕ} (h : ∀ a : ℕ → G, c a n = 1) (le : n ≤ k) (a : ℕ → G) :
    c a k = 1 := by
  induction k, le using Nat.le_induction with
  | base => exact h a
  | succ k _ ih => simp [c, ih]

lemma nilpotent_iff (G : Type) [Group G] : (∃ n, Holds (grp G) (cT n) oneT) ↔
    {n | ¬ Holds (grp G) (cT n) oneT}.Finite := by
  constructor
  · rintro ⟨n, hn⟩
    refine (Set.finite_Iio n).subset fun k hk => ?_
    by_contra le
    exact hk ((cT_iff G k).mpr (c_stays ((cT_iff G n).mp hn) (not_lt.mp le)))
  · exact holds_somewhere (d := fun n => (cT n, oneT))

/-! ## (b) no list -/

/-- The finite groups whose order is a power of `2` or a power of `3`. -/
def TwoOrThree (A : Alg.{0,0} (gSig Empty)) : Prop :=
  ∃ (G : Type) (_ : Group G), A = grp G ∧ ∃ k, Nat.card G = 2 ^ k ∨ Nat.card G = 3 ^ k

/-- Step 2. `ℤ/2` and `ℤ/3` belong to the class and their product does not. -/
lemma no_list : ¬ ∃ e, ListedBy TwoOrThree e := by
  rintro ⟨e, h⟩
  have fin : ∀ A, TwoOrThree A → Finite A ∧ Nonempty A := by
    rintro _ ⟨G, _, rfl, k, hk⟩
    refine ⟨Nat.finite_of_card_ne_zero (α := G) ?_, ⟨(1 : G)⟩⟩
    rcases hk with hk | hk <;> rw [hk] <;> positivity
  have h2 : TwoOrThree (grp (Multiplicative (ZMod 2))) := ⟨_, _, rfl, 1, .inl (by simp)⟩
  have h3 : TwoOrThree (grp (Multiplicative (ZMod 3))) := ⟨_, _, rfl, 1, .inr (by simp)⟩
  obtain ⟨G, _, e, k, hk⟩ := (closed_of_list fin h).pair _ _ h2 h3
  have six : Nat.card G = 6 := by
    have : Nat.card (grp G) = 6 := by
      rw [← e]
      exact (Nat.card_prod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))).trans (by simp)
    exact this
  rw [six] at hk
  rcases hk with hk | hk
  · have d : 3 ∣ 2 ^ k := hk ▸ (by decide)
    exact absurd (Nat.prime_three.dvd_of_dvd_pow d) (by decide)
  · have d : 2 ∣ 3 ^ k := hk ▸ (by decide)
    exact absurd (Nat.prime_two.dvd_of_dvd_pow d) (by decide)

/-! ## (c) two languages -/

open Arche.Lessons.Next.N13Memory.Syntactic (Rel S cls isoOf)

/-- The words over `a` with an even number of letters. -/
def evenWords : Language Unit := {w : List Unit | Even w.length}

/-- The words over `a = true` and `b = false` in which `a` occurs. -/
def withA : Language Bool := {w : List Bool | true ∈ w}

lemma even_rel (u v : List Unit) : Rel evenWords u v ↔ (Even u.length ↔ Even v.length) := by
  constructor
  · intro h
    have k := h [] []
    simp only [List.nil_append, List.append_nil] at k
    exact k
  · intro h x y
    change Even (x ++ u ++ y).length ↔ Even (x ++ v ++ y).length
    simp only [List.length_append, Nat.even_add, h]

lemma a_rel (u v : List Bool) : Rel withA u v ↔ (true ∈ u ↔ true ∈ v) := by
  constructor
  · intro h
    have k := h [] []
    simp only [List.nil_append, List.append_nil] at k
    exact k
  · intro h x y
    change true ∈ x ++ u ++ y ↔ true ∈ x ++ v ++ y
    simp only [List.mem_append, h]

/-- The number of letters modulo `2`. -/
def parity : FreeMonoid Unit →* Multiplicative (ZMod 2) := FreeMonoid.lift fun _ => .ofAdd 1

lemma parity_eq (u : List Unit) : parity (FreeMonoid.ofList u) = .ofAdd (u.length : ZMod 2) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [FreeMonoid.ofList_cons, map_mul, ih, List.length_cons, Nat.cast_succ, add_comm, ofAdd_add]
    rfl

/-- The letter `a` goes to `0` and `b` to `1`, in the monoid `{0,1}` with multiplication. -/
def occurs : FreeMonoid Bool →* ZMod 2 := FreeMonoid.lift fun x => if x then 0 else 1

lemma occurs_eq (u : List Bool) : occurs (FreeMonoid.ofList u) = if true ∈ u then 0 else 1 := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [FreeMonoid.ofList_cons, map_mul, ih]
    cases a <;> simp [occurs]

/-- Step 3. The smallest monoid of `L` is `ℤ/2` with the addition. -/
lemma even_monoid : ∃ e : S evenWords ≃* Multiplicative (ZMod 2),
    ∀ u, e (cls evenWords u) = .ofAdd (u.length : ZMod 2) := by
  obtain ⟨e, he⟩ := isoOf evenWords parity (fun z => by
    refine ⟨FreeMonoid.ofList (List.replicate z.toAdd.val ()), ?_⟩
    rw [parity_eq, List.length_replicate, ZMod.natCast_zmod_val, ofAdd_toAdd]) (fun u v => by
      rw [even_rel, parity_eq, parity_eq, Multiplicative.ofAdd.injective.eq_iff,
        ZMod.natCast_eq_natCast_iff', Nat.even_iff, Nat.even_iff]
      omega)
  exact ⟨e, fun u => (he u).trans (parity_eq u)⟩

/-- Step 3. The smallest monoid of `L'` is `{0,1}` with the multiplication; the class of the words
with `a` is `0`. -/
lemma a_monoid : ∃ e : S withA ≃* ZMod 2, ∀ u, e (cls withA u) = if true ∈ u then 0 else 1 := by
  obtain ⟨e, he⟩ := isoOf withA occurs (fun z => by
    have : z = 0 ∨ z = 1 := by revert z; decide
    rcases this with rfl | rfl
    · exact ⟨FreeMonoid.ofList [true], by rw [occurs_eq]; simp⟩
    · exact ⟨FreeMonoid.ofList [], by rw [occurs_eq]; simp⟩) (fun u v => by
      rw [a_rel, occurs_eq, occurs_eq]
      by_cases h : true ∈ u <;> by_cases k : true ∈ v <;> simp [h, k])
  exact ⟨e, fun u => (he u).trans (occurs_eq u)⟩

/-- `x.alg.corners.lists.solution`. (a) A list for the finite nilpotent groups; (b) there is none
for the groups whose order is a power of `2` or of `3`; (c) the smallest monoids of the two
languages, and where `x ^ (n+1) ≈ x ^ n` holds. -/
theorem lists_solution :
    ListedBy (fun A => ∃ (G : Type) (_ : Group G), A = grp G ∧ Finite G ∧
        ∃ n, Holds (grp G) (cT n) oneT) (listed (law Empty) fun n => (cT n, oneT)) ∧
    (¬ ∃ e, ListedBy TwoOrThree e) ∧
    ((∀ u v, Rel evenWords u v ↔ (Even u.length ↔ Even v.length)) ∧
      Nonempty (S evenWords ≃* Multiplicative (ZMod 2)) ∧ Nat.card (S evenWords) = 2 ∧
      ∀ n, ∃ x : S evenWords, x ^ (n + 1) ≠ x ^ n) ∧
    ((∀ u v, Rel withA u v ↔ (true ∈ u ↔ true ∈ v)) ∧
      (∃ e : S withA ≃* ZMod 2, ∀ u, e (cls withA u) = if true ∈ u then 0 else 1) ∧
      Nat.card (S withA) = 2 ∧ ∀ n, 1 ≤ n → ∀ x : S withA, x ^ (n + 1) = x ^ n) := by
  obtain ⟨e, -⟩ := even_monoid
  obtain ⟨e', he'⟩ := a_monoid
  refine ⟨group_list (fun G _ => ∃ n, Holds (grp G) (cT n) oneT) fun G _ _ => nilpotent_iff G,
    no_list, ⟨even_rel, ⟨e⟩, (Nat.card_congr e.toEquiv).trans (by simp), fun n => ?_⟩,
    a_rel, ⟨e', he'⟩, (Nat.card_congr e'.toEquiv).trans (by simp), fun n hn x => ?_⟩
  · -- `(n+1)·1 ≠ n·1` in `ℤ/2`
    refine ⟨e.symm (.ofAdd 1), fun h => ?_⟩
    have k := congrArg e h
    rw [map_pow, map_pow, MulEquiv.apply_symm_apply, pow_succ, mul_eq_left] at k
    exact absurd k (by decide)
  · -- `x² = x` for both elements
    have sq : x ^ 2 = x ^ 1 := by
      apply e'.injective
      rw [map_pow, map_pow]
      generalize e' x = z
      revert z
      decide
    exact stays sq hn

end Arche.Lessons.Next.N9Corners.Lists
