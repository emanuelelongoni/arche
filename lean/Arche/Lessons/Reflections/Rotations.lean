import Mathlib
noncomputable section
namespace Arche.Lessons.Reflections.Rotations
open Finset MulAction
def term (n : ℕ) : ℚ := 1 - 1/(n : ℚ)
def table (N : ℕ) (l : List ℕ) :=
  l = [N,N] ∨ (∃ n, l = [2,2,n] ∧ N = 2*n) ∨
  (l = [2,3,3] ∧ N = 12) ∨ (l = [2,3,4] ∧ N = 24) ∨ (l = [2,3,5] ∧ N = 60)

lemma mono {a b : ℕ} (p : 0 < a) (h : a ≤ b) : term a ≤ term b :=
  sub_le_sub_left (one_div_le_one_div_of_le (by exact_mod_cast p) (by exact_mod_cast h)) _
lemma small {a : ℕ} (p : 0 < a) : term a < 1 :=
  sub_lt_self _ (one_div_pos.mpr (by exact_mod_cast p))
lemma value {a b : ℕ} (pa : 0 < a) (pb : 0 < b) (h : term a = term b) : a = b := by
  unfold term at h
  have : (a : ℚ) = b := by
    have e : 1/(a : ℚ) = 1/b := by linarith
    field_simp at e
    linarith
  exact_mod_cast this

lemma bounds (l : List ℕ) (h : ∀ a ∈ l, 2 ≤ a) :
    (l.length : ℚ)/2 ≤ (l.map term).sum ∧ (l.map term).sum ≤ l.length := by
  induction l with
  | nil => norm_num
  | cons a l ih =>
    simp only [List.forall_mem_cons] at h
    obtain ⟨x,y⟩ := ih h.2
    have u := mono (by decide : 0 < 2) h.1
    norm_num [show term 2 = 1/2 by norm_num [term]] at u
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    constructor <;> linarith [small (show 0 < a by omega)]

lemma solve (N : ℕ) (l : List ℕ) (big : 2 ≤ N) (range : ∀ a ∈ l, 2 ≤ a ∧ a ≤ N)
    (sorted : l.Pairwise (· ≤ ·)) (eq : (l.map term).sum = 2-2/(N : ℚ)) : table N l := by
  have hn : 0 < N := by omega
  have mid : 1 ≤ (l.map term).sum ∧ (l.map term).sum < 2 := by
    rw [eq]
    have t : (2 : ℚ) ≤ N := by exact_mod_cast big
    constructor
    · field_simp; linarith
    exact sub_lt_self _ (by positivity)
  have size := (bounds l (fun a h => (range a h).1)).1
  have len : l.length < 4 := by exact_mod_cast (show (l.length : ℚ) < 4 by linarith)
  match l with
  | [] => norm_num at mid
  | [a] =>
    have := small (show 0 < a by have := range a (by simp); omega)
    simp at mid; linarith
  | [a,b] =>
    simp only [List.forall_mem_cons] at range
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at eq
    have x := mono (show 0 < a by omega) range.1.2
    have y := mono (show 0 < b by omega) range.2.1.2
    have e : term a + term b = term N + term N := by rw [eq]; unfold term; ring
    left
    rw [value (show 0 < a by omega) hn (by linarith),value (show 0 < b by omega) hn (by linarith)]
  | [a,b,c] =>
    simp at range sorted eq
    have total : term a + term b + term c < 2 := by simp at mid; linarith
    have first : a = 2 := by
      by_contra ne
      have u := mono (by decide : 0 < 3) (show 3 ≤ a by omega)
      have v := mono (by decide : 0 < 3) (show 3 ≤ b by omega)
      have w := mono (by decide : 0 < 3) (show 3 ≤ c by omega)
      norm_num [term] at u v w total; linarith
    subst a
    have second : b ≤ 3 := by
      by_contra ne
      have v := mono (by decide : 0 < 4) (show 4 ≤ b by omega)
      have w := mono (by decide : 0 < 4) (show 4 ≤ c by omega)
      norm_num [term] at v w total; linarith
    by_cases two : b = 2
    · subst b
      refine .inr (.inl ⟨c,rfl,?_⟩)
      have pos : 0 < c := by omega
      norm_num [term] at eq
      field_simp at eq
      exact_mod_cast (show (N : ℚ) = 2*c by linarith)
    have three : b = 3 := by omega
    subst b
    have last : c < 6 := by
      by_contra ne
      have w := mono (by decide : 0 < 6) (show 6 ≤ c by omega)
      norm_num [term] at w total; linarith
    have low : 3 ≤ c := by omega
    interval_cases c <;> norm_num [table,term] at eq ⊢ <;> field_simp at eq <;>
      first | exact_mod_cast (show (N : ℚ) = 12 by linarith)
            | exact_mod_cast (show (N : ℚ) = 24 by linarith)
            | exact_mod_cast (show (N : ℚ) = 60 by linarith)
  | _::_::_::_::_ => simp at len; omega
open scoped Classical
variable {G P : Type} [Group G] [Fintype G] [Fintype P] [MulAction G P]
def order (G : Type) [Group G] [Fintype G] [MulAction G P] (p : P) :=
  Fintype.card (stabilizer G p)
lemma orbitSize (p : P) : Fintype.card (orbit G p) * order G p = Fintype.card G :=
  card_orbit_mul_card_stabilizer_eq_card_group G p

structure Poles (G P : Type) [Group G] [Fintype G] [Fintype P] [MulAction G P] where
  two : ∀ g : G, g ≠ 1 → #{p : P | g • p = p} = 2
  nontrivial : ∀ p : P, ∃ g : G, g ≠ 1 ∧ g • p = p
  opp : P → P
  ne : ∀ p, opp p ≠ p
  antipodal : ∀ (g : G) p, g • opp p = opp (g • p)

variable (D : Poles G P)
include D in
lemma limits (p : P) : 2 ≤ order G p ∧ order G p ≤ Fintype.card G := by
  obtain ⟨g,ne,e⟩ := D.nontrivial p
  let x : stabilizer G p := ⟨g,e⟩
  have : Nontrivial (stabilizer G p) := ⟨x,1,fun h => ne (congrArg Subtype.val h)⟩
  exact ⟨Fintype.one_lt_card,Fintype.card_le_of_injective Subtype.val Subtype.val_injective⟩

lemma constantOrder {p q : P} (h : q ∈ orbit G p) : order G q = order G p := by
  have e := orbitSize (G := G) q
  have o := orbit_eq_iff.mpr h
  have same : Fintype.card (orbit G q) = Fintype.card (orbit G p) := by
    exact Fintype.card_congr (Set.equivOfEq o)
  rw [same,← orbitSize (G := G) p] at e
  have : Nonempty (orbit G p) := ⟨⟨p,mem_orbit_self p⟩⟩
  exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos e

def enumerate (G : Type) [Group G] [MulAction G P] (l : List P) :=
  l.Nodup ∧ ∀ p : P, ∃! q, q ∈ l ∧ p ∈ orbit G q

include D in
lemma count (l : List P) (rep : enumerate G l) :
    ((l.map (order G)).map term).sum = 2-2/(Fintype.card G : ℚ) := by
  let N := (Fintype.card G : ℚ)
  have hn : 0 < N := by unfold N; positivity
  let f (g : G) (p : P) : ℚ := if g • p = p then 1 else 0
  have column (p : P) : ∑ g, f g p = order G p := by
    rw [show (∑ g, f g p) = _ from sum_boole (R := ℚ) (fun g : G => g • p = p) univ]
    simp [order, Fintype.card_subtype,mem_stabilizer_iff]
  have pairs : ∑ p : P, ((order G p : ℚ)-1) = 2*(N-1) := by
    simp_rw [← column]
    rw [sum_sub_distrib,sum_comm]
    have rows : ∀ g : G, ∑ p, f g p = if g = 1 then (Fintype.card P : ℚ) else 2 := by
      intro g
      by_cases h : g = 1
      · simp [f,h]
      simp only [f,sum_boole,D.two g h,ite_eq_right h,Nat.cast_ofNat]
    simp_rw [rows]
    rw [← add_sum_erase _ _ (mem_univ (1 : G))]
    have t : ∑ g ∈ univ.erase (1 : G), (if g = 1 then (Fintype.card P : ℚ) else 2) =
        ∑ _g ∈ univ.erase (1 : G), (2 : ℚ) :=
      sum_congr rfl fun g h => ite_eq_right (mem_erase.mp h).1
    rw [t]
    simp [N,card_erase_of_mem,Nat.cast_sub (Fintype.card_pos (α := G))]
    ring
  let weight (q p : P) : ℚ := if p ∈ orbit G q then (order G p : ℚ)-1 else 0
  have orbitSum (q : P) : ∑ p, weight q p = N * term (order G q) := by
    unfold weight
    rw [← sum_filter]
    have h : ∀ p ∈ univ.filter (fun p => p ∈ orbit G q), (order G p : ℚ)-1 = (order G q : ℚ)-1 :=
      fun p hp => by rw [constantOrder (mem_filter.mp hp).2]
    rw [sum_congr rfl h,sum_const,nsmul_eq_mul,← Fintype.card_subtype]
    have pos : 0 < order G q := by have := limits D q; omega
    unfold N term
    rw [← orbitSize (G := G) q,Nat.cast_mul]
    field_simp
  have total : N * ((l.map (order G)).map term).sum = 2*(N-1) := by
    rw [List.map_map,← List.sum_toFinset _ rep.1,mul_sum,← pairs]
    simp only [Function.comp_apply,← orbitSum]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    obtain ⟨q,⟨hq,hp⟩,uniq⟩ := rep.2 p
    rw [sum_eq_single_of_mem q (List.mem_toFinset.mpr hq)]
    · exact ite_eq_left hp
    intro r hr ne
    exact ite_eq_right fun a => ne (uniq r ⟨List.mem_toFinset.mp hr,a⟩)
  change _ = 2-2/N
  field_simp
  linarith
-- In an orthonormal frame with last vector p, an axis-preserving
-- rotation has an orthogonal plane block with columns u and w.
def sign (G : Type) [Group G] [MulAction G P] (p : P) (g : G) : ℝ :=
  if g • p = p then 1 else -1
def axis (D : Poles G P) (p : P) (g : G) := g • p = p ∨ g • p = D.opp p
structure Frame (D : Poles G P) (p : P) where
  u : G → ℂ
  w : G → ℂ
  unit : ∀ g, axis D p g → ‖u g‖ = 1
  orth : ∀ g, axis D p g → (u g).re*(w g).re + (u g).im*(w g).im = 0
  det : ∀ g, axis D p g → (u g).re*(w g).im - (u g).im*(w g).re = sign G p g
  faithful : ∀ g h, axis D p g → axis D p h → u g = u h → w g = w h →
    sign G p g = sign G p h → g = h
  comp : ∀ g h, axis D p g → axis D p h → ∀ z : ℂ,
    z.re • u (g*h) + z.im • w (g*h) =
      (z.re • u h + z.im • w h).re • u g + (z.re • u h + z.im • w h).im • w g

variable {D} {p : P} (A : Frame D p)
def plane (g : G) (z : ℂ) := z.re • A.u g + z.im • A.w g
lemma column (g : G) (h : axis D p g) :
    A.w g = (sign G p g : ℂ)*Complex.I*A.u g := by
  have n := Complex.sq_norm (A.u g)
  rw [A.unit g h,Complex.normSq_apply] at n
  have d := A.det g h
  have a := A.orth g h
  apply Complex.ext <;> simp
  · linear_combination (A.u g).re*a - (A.u g).im*d + (A.w g).re*n
  · linear_combination (A.u g).im*a + (A.u g).re*d + (A.w g).im*n

open scoped ComplexConjugate
lemma restriction (g : G) (h : axis D p g) (z : ℂ) :
    plane A g z = if g • p = p then A.u g*z else A.u g*conj z := by
  rw [plane,column A g h]
  unfold sign
  split <;> apply Complex.ext <;> simp <;> ring

lemma faithfulPlane (all : ∀ g, axis D p g) : Function.Injective (plane A) := by
  intro g h e
  have a : A.u g = A.u h := by simpa [plane] using congrFun e 1
  have b : A.w g = A.w h := by simpa [plane] using congrFun e Complex.I
  apply A.faithful g h (all g) (all h) a b
  rw [← A.det g (all g),← A.det h (all h),a,b]

-- The m angles exhaust the m-th roots, in particular the first positive one.
lemma cyclicAngles {H : Type} [Group H] [Fintype H] (f : H →* ℂ)
    (inj : Function.Injective f) : IsCyclic H := by
  let m := Fintype.card H
  have pos : 0 < m := Fintype.card_pos
  let : NeZero m := ⟨pos.ne'⟩
  let ζ := Complex.exp (2*Real.pi*Complex.I/m)
  have prim : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp _ pos.ne'
  have lift (g : H) : ∃ i : Fin m, ζ^i.val = f g := by
    have e : f g ^ m = 1 := by rw [← map_pow,pow_card_eq_one,map_one]
    obtain ⟨i,hi,eq⟩ := prim.eq_pow_of_pow_eq_one e
    exact ⟨⟨i,hi⟩,eq⟩
  choose i hi using lift
  have ii : Function.Injective i := fun x y h => inj (by rw [← hi,← hi y,h])
  have sur := (Fintype.bijective_iff_injective_and_card i).mpr ⟨ii,by simp [m]⟩
  obtain ⟨g,hg⟩ := sur.2 ⟨1%m,Nat.mod_lt _ pos⟩
  have gen : f g = ζ := by
    rw [← hi,hg]
    change ζ^(1%m) = ζ
    rw [prim.eq_orderOf,pow_mod_orderOf,pow_one]
  apply isCyclic_of_orderOf_eq_card g
  rw [Nat.card_eq_fintype_card,← orderOf_injective f inj g,gen]
  exact prim.eq_orderOf.symm

include A in
lemma cyclicAxis : IsCyclic (stabilizer G p) := by
  have ax (g : stabilizer G p) : axis D p g.val := Or.inl g.property
  have plus (g : stabilizer G p) : sign G p g.val = 1 := ite_eq_left (show g.val • p = p from g.property)
  have mul (g h : stabilizer G p) : A.u (g*h) = A.u g * A.u h := by
    have e : plane A (g.val*h.val) 1 = plane A g (plane A h 1) := A.comp _ _ (ax g) (ax h) _
    rw [restriction A g (ax g),ite_eq_left (show g.val • p = p from g.property)] at e
    simpa [plane] using e
  have one : A.u 1 = 1 := by
    have e := mul 1 1
    simp only [one_mul,Subgroup.coe_one] at e
    have nz : A.u 1 ≠ 0 := norm_ne_zero_iff.mp (by rw [A.unit 1 (ax 1)]; norm_num)
    exact mul_left_cancel₀ nz (by rw [mul_one]; exact e.symm)
  apply cyclicAngles (⟨⟨fun g => A.u g,one⟩,mul⟩ : stabilizer G p →* ℂ)
  intro g h eq
  change A.u g = A.u h at eq
  exact Subtype.ext (A.faithful _ _ (ax g) (ax h) eq
    (by rw [column A _ (ax g),column A _ (ax h),plus,plus,eq]) ((plus g).trans (plus h).symm))
variable (D)
-- These are the n rotations and n reflections of the plane in Step 4.
def DihedralPlane (G : Type) [Group G] [Fintype G] (n : ℕ) :=
  ∃ (H : Subgroup G) (f : G → ℂ → ℂ) (u : G → ℂ),
    IsCyclic H ∧ Nat.card H = n ∧ Nat.card {g : G // g ∉ H} = n ∧
    Function.Injective f ∧ (∀ g h z, f (g*h) z = f g (f h z)) ∧
    (∀ g, ‖u g‖ = 1) ∧ ∀ g z, f g z = if g ∈ H then u g*z else u g*conj z

lemma opposite {l : List P} (rep : enumerate G l) {n : ℕ} (big : 3 ≤ n)
    (orders : l.map (order G) = [2,2,n]) (size : Fintype.card G = 2*n) :
    ∃ p : P, order G p = n ∧ ∀ g, axis D p g := by
  obtain ⟨a,b,c,rfl⟩ : ∃ a b c, l = [a,b,c] := by
    have e := congrArg List.length orders
    simp at e
    simpa using List.length_eq_three.mp e
  simp at orders
  obtain ⟨ha,hb,hc⟩ := orders
  have two : Fintype.card (orbit G c) = 2 := by
    have eq := orbitSize (G := G) c
    rw [size,hc] at eq
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) eq
  have large : n ≤ order G (D.opp c) := by
    rw [← hc]
    apply Fintype.card_le_of_injective (fun g : stabilizer G c =>
      (⟨g.val,show g.val • D.opp c = D.opp c by
        rw [D.antipodal,show g.val • c = c from g.property]⟩ : stabilizer G (D.opp c)))
    exact fun _ _ e => Subtype.ext (congrArg (fun x : stabilizer G (D.opp c) => x.val) e)
  obtain ⟨q,⟨hq,h⟩,_⟩ := rep.2 (D.opp c)
  rw [constantOrder h] at large
  simp at hq
  have ho : D.opp c ∈ orbit G c := by rcases hq with rfl|rfl|rfl <;> first | exact h | omega
  have pair : ({c,D.opp c} : Finset P) = (orbit G c).toFinset := by
    apply eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact Set.mem_toFinset.mpr (mem_orbit_self _)
      exact Set.mem_toFinset.mpr ho
    simp [Set.toFinset_card,two,(D.ne c).symm]
  refine ⟨c,hc,fun g => ?_⟩
  have hit : g • c ∈ (orbit G c).toFinset := Set.mem_toFinset.mpr ⟨g,rfl⟩
  rw [← pair] at hit
  simpa [axis] using hit

/-- grp.reflections.rotations.proof. Pole and orthogonal frame coordinates
are the geometric input. The final group is exhibited by its faithful plane action. -/
theorem classification (frames : ∀ p, Frame D p) (l : List P) (rep : enumerate G l)
    (big : 2 ≤ Fintype.card G) (sort : (l.map (order G)).Pairwise (· ≤ ·)) :
    table (Fintype.card G) (l.map (order G)) ∧
    (l.map (order G) = [Fintype.card G,Fintype.card G] →
      IsCyclic G ∧ ∃ p : P, ∀ g : G, g • p = p) ∧
    (∀ n, 3 ≤ n → l.map (order G) = [2,2,n] → Fintype.card G = 2*n → DihedralPlane G n) := by
  have equation := count D l rep
  have rows := solve _ _ big (by
    intro a ha
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp ha
    exact limits D q) sort equation
  refine ⟨rows,?_,?_⟩
  · intro eq
    obtain ⟨q,_,e⟩ := List.mem_map.mp (show Fintype.card G ∈ l.map (order G) by simp [eq])
    have top := (stabilizer G q).eq_top_of_card_eq (by simp only [Nat.card_eq_fintype_card]; exact e)
    have cyc := cyclicAxis (frames q)
    rw [top] at cyc
    exact ⟨isCyclic_of_surjective Subgroup.topEquiv.toMonoidHom Subgroup.topEquiv.surjective,
      q,fun g => mem_stabilizer_iff.mp (by rw [top]; trivial)⟩
  intro n hn eq size
  obtain ⟨q,hq,all⟩ := opposite D rep hn eq size
  let B := frames q
  refine ⟨stabilizer G q,plane B,B.u,cyclicAxis B,by rw [Nat.card_eq_fintype_card]; exact hq,
    ?_,faithfulPlane B all,fun g h => B.comp g h (all g) (all h),fun g => B.unit g (all g),?_⟩
  · rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,size]
    have t : Fintype.card {g : G // g ∈ stabilizer G q} = n := hq
    omega
  intro g z
  simpa only [mem_stabilizer_iff] using restriction B g (all g) z
end Arche.Lessons.Reflections.Rotations
