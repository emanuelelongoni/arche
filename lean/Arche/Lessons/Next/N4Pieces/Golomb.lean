import Mathlib.Topology.Bases
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic

/-!
# Golomb's space

Certifies `top.connected.golomb.proof`: the progressions `B(a,b) = {a, a+b, a+2b, …}` of positive
integers with `gcd(a,b) = 1` are a base of a Hausdorff topology in which any two nonempty open sets
have closures with a common point, so that every continuous map to a metric space is constant.
-/

namespace Arche.Lessons.Next.N4Pieces.Golomb

open Topology Set

/-- The set `ℕ⁺` of the positive integers, under a new name because it gets a new topology. -/
def Space : Type := {n : ℕ // 0 < n}

/-- The progression `B(a,b) = {a, a+b, a+2b, …}`. -/
def B (a b : Space) : Set Space := {x | ∃ k : ℕ, x.1 = a.1 + k * b.1}

/-- The progressions `B(a,b)` with `gcd(a,b) = 1`. -/
def progressions : Set (Set Space) := {S | ∃ a b : Space, Nat.Coprime a.1 b.1 ∧ S = B a b}

/-- The topology that the progressions generate. By `basis` they are a base of it. -/
instance : TopologicalSpace Space := TopologicalSpace.generateFrom progressions

theorem self_mem (a b : Space) : a ∈ B a b := ⟨0, by simp⟩

theorem ext_val {x y : Space} (h : x.1 = y.1) : x = y := Subtype.ext h

/-- The remark before Step 1, first part: every term of `B(a,b)` has no common factor with `b`. -/
theorem coprime_of_mem {a b x : Space} (h : Nat.Coprime a.1 b.1) (hx : x ∈ B a b) :
    Nat.Coprime x.1 b.1 := by
  obtain ⟨k, hk⟩ := hx
  rw [hk]
  exact (Nat.coprime_add_mul_right_left _ _ _).mpr h

/-- The remark before Step 1, second part: `B(x,d) ⊆ B(a,b)` for `x ∈ B(a,b)` and `b ∣ d`. -/
theorem tail_subset {a b d x : Space} (hx : x ∈ B a b) (hd : b.1 ∣ d.1) : B x d ⊆ B a b := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨c, hc⟩ := hd
  rintro y ⟨l, hl⟩
  exact ⟨k + l * c, by rw [hl, hk, hc]; ring⟩

/-- A number is a term of `B(a,b)` if it is at least `a` and congruent to `a` modulo `b`. -/
theorem mem_of_modEq {a b x : Space} (h : a.1 ≤ x.1) (hm : a.1 ≡ x.1 [MOD b.1]) : x ∈ B a b := by
  obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' h).mp hm
  exact ⟨c, by rw [mul_comm c, ← hc]; omega⟩

/-- Step 1. The two conditions of the base criterion: the sets cover the space, and around a common
point `x` of `B(a,b)` and `B(c,d)` there is `B(x,bd)`. -/
theorem basis : TopologicalSpace.IsTopologicalBasis progressions where
  exists_subset_inter := by
    rintro _ ⟨a, b, hab, rfl⟩ _ ⟨c, d, hcd, rfl⟩ x ⟨hx, hx'⟩
    have hb := coprime_of_mem hab hx
    have hd := coprime_of_mem hcd hx'
    let bd : Space := ⟨b.1 * d.1, Nat.mul_pos b.2 d.2⟩
    exact ⟨B x bd, ⟨x, bd, hb.mul_right hd, rfl⟩, self_mem x bd,
      subset_inter (tail_subset hx (Dvd.intro _ rfl)) (tail_subset hx' (Dvd.intro_left _ rfl))⟩
  sUnion_eq := by
    refine eq_univ_of_forall fun a => ?_
    let one : Space := ⟨1, one_pos⟩
    exact ⟨B a one, ⟨a, one, Nat.coprime_one_right _, rfl⟩, self_mem a one⟩
  eq_generateFrom := rfl

theorem isOpen_B {a b : Space} (h : Nat.Coprime a.1 b.1) : IsOpen (B a b) :=
  basis.isOpen ⟨a, b, h, rfl⟩

/-- An open set that contains `m` contains some `B(m,e)` with `gcd(m,e) = 1`. -/
theorem room {U : Set Space} (hU : IsOpen U) {m : Space} (hm : m ∈ U) :
    ∃ e : Space, Nat.Coprime m.1 e.1 ∧ B m e ⊆ U := by
  obtain ⟨_, ⟨a, e, hae, rfl⟩, hme, hs⟩ := basis.exists_subset_of_mem_open hm hU
  exact ⟨e, coprime_of_mem hae hme, (tail_subset hme dvd_rfl).trans hs⟩

/-- Step 2, for `x < y`: a prime number `p > y` gives the disjoint sets `B(x,p)` and `B(y,p)`. -/
theorem separate {x y : Space} (h : x.1 < y.1) :
    ∃ U V : Set Space, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V := by
  obtain ⟨n, hn, hp⟩ := Nat.exists_infinite_primes (y.1 + 1)
  let p : Space := ⟨n, hp.pos⟩
  have hx : Nat.Coprime x.1 p.1 := ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun h' => by
    have := Nat.le_of_dvd x.2 h'; omega).symm
  have hy : Nat.Coprime y.1 p.1 := ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun h' => by
    have := Nat.le_of_dvd y.2 h'; omega).symm
  refine ⟨B x p, B y p, isOpen_B hx, isOpen_B hy, self_mem x p, self_mem y p, ?_⟩
  refine Set.disjoint_left.mpr ?_
  rintro z ⟨k, hk⟩ ⟨l, hl⟩
  have congruent : x.1 ≡ y.1 [MOD n] := by
    have e : x.1 + k * n = y.1 + l * n := hk.symm.trans hl
    have := congrArg (· % n) e
    simpa [Nat.ModEq] using this
  have divides := (Nat.modEq_iff_dvd' h.le).mp congruent
  have := Nat.le_of_dvd (by omega) divides
  omega

/-- Step 2. The space is Hausdorff. -/
theorem hausdorff : T2Space Space := by
  refine ⟨fun x y hxy => ?_⟩
  rcases lt_or_gt_of_ne (fun h => hxy (ext_val h) : x.1 ≠ y.1) with h | h
  · exact separate h
  · obtain ⟨U, V, hU, hV, hy, hx, hd⟩ := separate h
    exact ⟨V, U, hV, hU, hx, hy, hd.symm⟩

/-- Step 3. Every multiple `m` of `b` lies in the closure of `B(a,b)`: a neighbourhood contains some
`B(m,e)`, where `e` has no common factor with `b`, and the Chinese remainder theorem gives a common
term, which can be made large by adding a multiple of `be`. -/
theorem touched {a b m : Space} (_ : Nat.Coprime a.1 b.1) (hm : b.1 ∣ m.1) :
    m ∈ closure (B a b) := by
  refine mem_closure_iff.mpr fun U hU hmU => ?_
  obtain ⟨e, hme, hs⟩ := room hU hmU
  have hbe : Nat.Coprime b.1 e.1 := Nat.Coprime.coprime_dvd_left hm hme
  obtain ⟨k, hk, hk'⟩ := Nat.chineseRemainder hbe.symm m.1 a.1
  have large : m.1 + a.1 ≤ b.1 * e.1 * (m.1 + a.1) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos b.2 e.2)
  let x : Space := ⟨k + b.1 * e.1 * (m.1 + a.1), by have := m.2; omega⟩
  have e1 : x.1 ≡ k [MOD e.1] := by
    change k + b.1 * e.1 * (m.1 + a.1) ≡ k [MOD e.1]
    rw [show k + b.1 * e.1 * (m.1 + a.1) = k + e.1 * (b.1 * (m.1 + a.1)) by ring]
    simp [Nat.ModEq]
  have e2 : x.1 ≡ k [MOD b.1] := by
    change k + b.1 * e.1 * (m.1 + a.1) ≡ k [MOD b.1]
    rw [mul_assoc]
    simp [Nat.ModEq]
  have hxm : m.1 ≤ x.1 := by change m.1 ≤ k + b.1 * e.1 * (m.1 + a.1); omega
  have hxa : a.1 ≤ x.1 := by change a.1 ≤ k + b.1 * e.1 * (m.1 + a.1); omega
  exact ⟨x, hs (mem_of_modEq hxm (e1.trans hk).symm), mem_of_modEq hxa (e2.trans hk').symm⟩

/-- Step 3, the consequence. For `B(a,b) ⊆ U` and `B(c,d) ⊆ V` the number `bd` lies in both
closures. -/
theorem closures_meet {U V : Set Space} (hU : IsOpen U) (hV : IsOpen V) (nU : U.Nonempty)
    (nV : V.Nonempty) : (closure U ∩ closure V).Nonempty := by
  obtain ⟨a, ha⟩ := nU
  obtain ⟨c, hc⟩ := nV
  obtain ⟨b, hab, hB⟩ := room hU ha
  obtain ⟨d, hcd, hD⟩ := room hV hc
  let bd : Space := ⟨b.1 * d.1, Nat.mul_pos b.2 d.2⟩
  exact ⟨bd, closure_mono hB (touched hab (Dvd.intro _ rfl)),
    closure_mono hD (touched hcd (Dvd.intro_left _ rfl))⟩

/-- Step 4. A continuous map to a metric space is constant: with `3r = d(f(x),f(y))` a common point
`w` of the two closures would give `3r ≤ 2r`. -/
theorem constant {M : Type*} [MetricSpace M] {f : Space → M} (hf : Continuous f) (x y : Space) :
    f x = f y := by
  by_contra hne
  obtain ⟨r, hr⟩ : ∃ r, 3 * r = dist (f x) (f y) := ⟨dist (f x) (f y) / 3, by ring⟩
  have hpos : 0 < r := by have := dist_pos.mpr hne; linarith
  have opens (z : Space) : IsOpen {t | dist (f t) (f z) < r} :=
    isOpen_lt (hf.dist continuous_const) continuous_const
  have closeds (z : Space) : IsClosed {t | dist (f t) (f z) ≤ r} :=
    isClosed_le (hf.dist continuous_const) continuous_const
  obtain ⟨w, hwx, hwy⟩ := closures_meet (opens x) (opens y)
    ⟨x, by simpa using hpos⟩ ⟨y, by simpa using hpos⟩
  have h1 : dist (f w) (f x) ≤ r :=
    closure_minimal (Set.ofPred_subset_ofPred.mpr fun _ ht => ht.le) (closeds x) hwx
  have h2 : dist (f w) (f y) ≤ r :=
    closure_minimal (Set.ofPred_subset_ofPred.mpr fun _ ht => ht.le) (closeds y) hwy
  have := dist_triangle_left (f x) (f y) (f w)
  linarith

/-- Step 4, the consequence. The colours `0` and `1` are two real numbers with the distance `1`, so
every continuous colouring is constant and the space is connected. -/
theorem connected : ConnectedSpace Space := by
  have colours : PreconnectedSpace Space := by
    refine preconnectedSpace_of_forall_constant fun k hk x y => ?_
    let number : Bool → ℝ := fun b => if b then 1 else 0
    have e : number (k x) = number (k y) :=
      constant ((continuous_of_discreteTopology (f := number)).comp hk) x y
    cases hx : k x <;> cases hy : k y <;> simp [number, hx, hy] at e ⊢
  exact { colours with toNonempty := ⟨⟨1, one_pos⟩⟩ }

/-- Certifies `top.connected.golomb.proof`. (a) The progressions `B(a,b)` with `gcd(a,b) = 1` are a
base of the topology, and the space is Hausdorff. (b) If `gcd(a,b) = 1`, every multiple of `b` lies
in the closure of `B(a,b)`, and the closures of any two nonempty open sets have a common point.
(c) Every continuous map to a metric space is constant, and the space is connected. -/
theorem golomb :
    (TopologicalSpace.IsTopologicalBasis {S | ∃ a b : Space, Nat.gcd a.1 b.1 = 1 ∧ S = B a b} ∧
      T2Space Space) ∧
    ((∀ a b : Space, Nat.gcd a.1 b.1 = 1 → ∀ m : Space, b.1 ∣ m.1 → m ∈ closure (B a b)) ∧
      ∀ U V : Set Space, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty →
        (closure U ∩ closure V).Nonempty) ∧
    (∀ (M : Type*) [MetricSpace M] (f : Space → M), Continuous f → ∃ c, ∀ x, f x = c) ∧
    ConnectedSpace Space :=
  ⟨⟨basis, hausdorff⟩, ⟨fun _ _ h _ hm => touched h hm, fun _ _ => closures_meet⟩,
    fun _ _ f hf => ⟨f ⟨1, one_pos⟩, fun x => constant hf x _⟩, connected⟩

end Arche.Lessons.Next.N4Pieces.Golomb
