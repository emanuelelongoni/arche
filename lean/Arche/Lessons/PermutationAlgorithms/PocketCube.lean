import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! The cube of size two (`grp.permutation-groups.eg-pocket-cube`).

The 21 stickers are numbered so that `3 c, 3 c + 1, 3 c + 2` are the stickers of the corner `c` in
clockwise order, beginning with the one on the upper or lower face. The names are in `name`. -/

namespace Arche.Lessons.PermutationAlgorithms.PocketCube

open Equiv MulAction

inductive Corner | RFU | LFU | LBU | RBU | RFD | LFD | RBD
  deriving DecidableEq
inductive Face | r | l | u | d | f | b
  deriving DecidableEq
open Corner Face

/-- The names of the stickers. -/
def name : Fin 21 → Face × Corner :=
  ![(u, RFU), (r, RFU), (f, RFU), (u, LFU), (f, LFU), (l, LFU), (u, LBU), (l, LBU), (b, LBU),
    (u, RBU), (b, RBU), (r, RBU), (d, RFD), (f, RFD), (r, RFD), (d, LFD), (l, LFD), (f, LFD),
    (d, RBD), (r, RBD), (b, RBD)]

/-- The turn `R`: `RBU → RBD → RFD → RFU → RBU`, and `u → b → d → f → u`, `r → r`. -/
def ruleR : Face × Corner → Face × Corner
  | (x, c) =>
    let y := match x with | u => b | b => d | d => f | f => u | z => z
    match c with
    | RBU => (y, RBD) | RBD => (y, RFD) | RFD => (y, RFU) | RFU => (y, RBU) | c => (x, c)
/-- The turn `U`: `RBU → RFU → LFU → LBU → RBU`, and `b → r → f → l → b`, `u → u`. -/
def ruleU : Face × Corner → Face × Corner
  | (x, c) =>
    let y := match x with | b => r | r => f | f => l | l => b | z => z
    match c with
    | RBU => (y, RFU) | RFU => (y, LFU) | LFU => (y, LBU) | LBU => (y, RBU) | c => (x, c)
/-- The turn `F`: `RFU → RFD → LFD → LFU → RFU`, and `u → r → d → l → u`, `f → f`. -/
def ruleF : Face × Corner → Face × Corner
  | (x, c) =>
    let y := match x with | u => r | r => d | d => l | l => u | z => z
    match c with
    | RFU => (y, RFD) | RFD => (y, LFD) | LFD => (y, LFU) | LFU => (y, RFU) | c => (x, c)

/-- The three turns as permutations of the numbers. -/
def R : Perm (Fin 21) where
  toFun := ![10, 11, 9, 3, 4, 5, 6, 7, 8, 20, 18, 19, 2, 0, 1, 15, 16, 17, 13, 14, 12]
  invFun := ![13, 14, 12, 3, 4, 5, 6, 7, 8, 2, 0, 1, 20, 18, 19, 15, 16, 17, 10, 11, 9]
  left_inv := by decide
  right_inv := by decide
def U : Perm (Fin 21) where
  toFun := ![3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 1, 2, 12, 13, 14, 15, 16, 17, 18, 19, 20]
  invFun := ![9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 18, 19, 20]
  left_inv := by decide
  right_inv := by decide
def F : Perm (Fin 21) where
  toFun := ![14, 12, 13, 1, 2, 0, 6, 7, 8, 9, 10, 11, 16, 17, 15, 5, 3, 4, 18, 19, 20]
  invFun := ![5, 3, 4, 16, 17, 15, 6, 7, 8, 9, 10, 11, 1, 2, 0, 14, 12, 13, 18, 19, 20]
  left_inv := by decide
  right_inv := by decide

/-- The names are different, and the three permutations are the turns described. -/
theorem turns : Function.Injective name ∧ (∀ s, name (R s) = ruleR (name s)) ∧
    (∀ s, name (U s) = ruleU (name s)) ∧ ∀ s, name (F s) = ruleF (name s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b; revert a b; decide +kernel
  all_goals decide +kernel

/-- The group of the cube. -/
def G : Subgroup (Perm (Fin 21)) := Subgroup.closure {R, U, F}

/-- A word is carried out from left to right. -/
def word (l : List (Perm (Fin 21))) : Perm (Fin 21) := l.reverse.prod

def v := word [U, R, F, R⁻¹, F⁻¹, U⁻¹, R⁻¹]
def w := word [F⁻¹, U, F, R, U, R⁻¹, U⁻¹]
def c := word [R, U ^ 2, F ^ 2, U, R, U⁻¹, F ^ 2, U, R⁻¹, U]
def t := word [R, U, R⁻¹, U, F⁻¹, R, U⁻¹, R⁻¹, F ^ 2, U ^ 2]
/-- `U' R U`. -/
def r3 := word [U⁻¹, R, U]

/-- A cycle, given by the list of its stickers. -/
def cyc (l : List (Face × Corner)) (s : Face × Corner) : Face × Corner :=
  match l.idxOf? s with
  | some i => l.getD ((i + 1) % l.length) s
  | none => s

/-- The effect of `v`, `w`, `c` and `t`. -/
theorem effects :
    (∀ s, name (v s) = cyc [(r, RBU), (r, RFD), (u, RBU), (d, RFD), (b, RBU), (f, RFD)]
      (cyc [(r, RFU), (u, RFU), (f, RFU)] (name s))) ∧
    (∀ s, name (w s) = cyc [(r, RBU), (u, RFU), (b, RBU), (f, RFU), (u, RBU), (r, RFU)]
      (cyc [(r, RFD), (d, RFD), (f, RFD)] (name s))) ∧
    (∀ s, name (c s) = cyc [(r, RFU), (r, RFD)] (cyc [(f, RFU), (d, RFD)]
      (cyc [(u, RFU), (f, RFD)] (name s)))) ∧
    ∀ s, name (t s) = cyc [(r, RFU), (f, RFU), (u, RFU)]
      (cyc [(r, RFD), (f, RFD), (d, RFD)] (name s)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The base points `l:LFD, l:LBU, l:LFU, r:RBD, r:RBU, r:RFD`. -/
def base : List (Fin 21) := [16, 7, 5, 19, 11, 14]

theorem base_names : base.map name =
    [(l, LFD), (l, LBU), (l, LFU), (r, RBD), (r, RBU), (r, RFD)] := by decide +kernel

/-- `K i` is the group of all elements of `G` that fix the first `i` base points. -/
def K (i : ℕ) : Subgroup (Perm (Fin 21)) where
  carrier := {g | g ∈ G ∧ ∀ x ∈ base.take i, g x = x}
  one_mem' := ⟨one_mem _, fun _ _ => rfl⟩
  mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, fun x hx => by
    rw [Perm.mul_apply, hb.2 x hx, ha.2 x hx]⟩
  inv_mem' := fun ha => ⟨inv_mem ha.1, fun x hx => by
    rw [Perm.inv_eq_iff_eq]; exact (ha.2 x hx).symm⟩

lemma R_mem : R ∈ G := Subgroup.subset_closure (by simp)
lemma U_mem : U ∈ G := Subgroup.subset_closure (by simp)
lemma F_mem : F ∈ G := Subgroup.subset_closure (by simp)

lemma word_mem (l : List (Perm (Fin 21))) (h : ∀ x ∈ l, x ∈ G) : word l ∈ G :=
  Subgroup.list_prod_mem _ fun x hx => h x (List.mem_reverse.mp hx)

lemma v_mem : v ∈ G := word_mem _ (by simp [R_mem, U_mem, F_mem])
lemma w_mem : w ∈ G := word_mem _ (by simp [R_mem, U_mem, F_mem])
lemma c_mem : c ∈ G := word_mem _ (by simp [R_mem, U_mem, F_mem, pow_mem])
lemma t_mem : t ∈ G := word_mem _ (by simp [R_mem, U_mem, F_mem, pow_mem])
lemma r3_mem : r3 ∈ G := word_mem _ (by simp [R_mem, U_mem])

/-! ### A corner is a rigid body -/

/-- The next sticker of the same corner, clockwise. -/
def rho (s : Fin 21) : Fin 21 :=
  ![1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9, 13, 14, 12, 16, 17, 15, 19, 20, 18] s

/-- `rho` runs through the stickers of a corner. -/
theorem rho_corner : ∀ s s', (name s).2 = (name s').2 ↔ s' = s ∨ s' = rho s ∨ s' = rho (rho s) := by
  decide +kernel

/-- Every element of `G` carries corners to corners and keeps the clockwise order. -/
lemma rigid {g : Perm (Fin 21)} (hg : g ∈ G) : ∀ s, g (rho s) = rho (g s) := by
  induction hg using Subgroup.closure_induction with
  | mem x hx => rcases hx with rfl | rfl | rfl <;> decide +kernel
  | one => intro s; rfl
  | mul a b _ _ ha hb => intro s; rw [Perm.mul_apply, hb, ha, Perm.mul_apply]
  | inv a _ ha => intro s; rw [Perm.inv_eq_iff_eq, ha]; exact congrArg rho (a.apply_symm_apply s).symm

/-- An element that fixes one sticker of a corner fixes the other two. -/
lemma fixes_corner {g : Perm (Fin 21)} (hg : g ∈ G) {s s' : Fin 21} (h : g s = s)
    (hc : (name s).2 = (name s').2) : g s' = s' := by
  have h1 : g (rho s) = rho s := by rw [rigid hg, h]
  rcases (rho_corner s s').mp hc with rfl | rfl | rfl
  · exact h
  · exact h1
  · rw [rigid hg, h1]

/-! ### The orbits -/

/-- The points reached from the points of `l` with one more step. -/
def grow (gens : List (Perm (Fin 21))) (l : Finset (Fin 21)) : Finset (Fin 21) :=
  gens.foldr (fun g m => l.image g ∪ m) l

lemma grow_sub (gens : List (Perm (Fin 21))) {H : Subgroup (Perm (Fin 21))} {x : Fin 21}
    (hg : ∀ g ∈ gens, g ∈ H) (l : Finset (Fin 21)) (hl : ∀ y ∈ l, y ∈ orbit H x) :
    ∀ y ∈ grow gens l, y ∈ orbit H x := by
  induction gens with
  | nil => exact hl
  | cons g gens ih =>
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨k, rfl⟩ := hl z hz
      exact ⟨⟨g, hg g (by simp)⟩ * k, mul_smul _ _ _⟩
    · exact ih (fun k hk => hg k (by simp [hk])) y hy

lemma grow_orbit (gens : List (Perm (Fin 21))) {H : Subgroup (Perm (Fin 21))} {x : Fin 21}
    (hg : ∀ g ∈ gens, g ∈ H) (n : ℕ) : ∀ y ∈ (grow gens)^[n] {x}, y ∈ orbit H x := by
  induction n with
  | zero => intro y hy; rw [Finset.mem_singleton.mp hy]; exact mem_orbit_self x
  | succ n ih => rw [Function.iterate_succ_apply']; exact grow_sub gens hg _ ih

/-- The elements of the table. -/
def gens : Fin 6 → List (Perm (Fin 21)) :=
  ![[R, U, F], [R, U], [R, r3], [R, v, w], [v, w], [c, t]]

/-- The elements of level `i + 1` of the table fix the earlier points. -/
theorem gens_mem (i : Fin 6) : ∀ g ∈ gens i, g ∈ K i := by
  match i with
  | 0 => exact List.forall_mem_cons.mpr ⟨⟨R_mem, by decide +kernel⟩,
      List.forall_mem_cons.mpr ⟨⟨U_mem, by decide +kernel⟩,
      List.forall_mem_cons.mpr ⟨⟨F_mem, by decide +kernel⟩,
      fun _ h => absurd h List.not_mem_nil⟩⟩⟩
  | 1 => exact List.forall_mem_cons.mpr ⟨⟨R_mem, by decide +kernel⟩,
      List.forall_mem_cons.mpr ⟨⟨U_mem, by decide +kernel⟩,
      fun _ h => absurd h List.not_mem_nil⟩⟩
  | 2 => exact List.forall_mem_cons.mpr ⟨⟨R_mem, by decide +kernel⟩,
      List.forall_mem_cons.mpr ⟨⟨r3_mem, by decide +kernel⟩,
      fun _ h => absurd h List.not_mem_nil⟩⟩
  | 3 => exact List.forall_mem_cons.mpr ⟨⟨R_mem, by decide +kernel⟩,
      List.forall_mem_cons.mpr ⟨⟨v_mem, by decide +kernel⟩,
      List.forall_mem_cons.mpr ⟨⟨w_mem, by decide +kernel⟩,
      fun _ h => absurd h List.not_mem_nil⟩⟩⟩
  | 4 => exact List.forall_mem_cons.mpr ⟨⟨v_mem, by decide +kernel⟩,
      List.forall_mem_cons.mpr ⟨⟨w_mem, by decide +kernel⟩,
      fun _ h => absurd h List.not_mem_nil⟩⟩
  | 5 => exact List.forall_mem_cons.mpr ⟨⟨c_mem, by decide +kernel⟩,
      List.forall_mem_cons.mpr ⟨⟨t_mem, by decide +kernel⟩,
      fun _ h => absurd h List.not_mem_nil⟩⟩

/-- The orbit at level `i + 1` consists of all stickers of the corners that have no earlier base
point: the elements of the table reach them, and the other stickers are fixed. -/
theorem orbit_eq (i : Fin 6) : orbit (K i) (base[i.1]'(i.2.trans_eq rfl)) =
    {s | ∀ x ∈ base.take i, (name x).2 ≠ (name s).2} := by
  have reach : ∀ i : Fin 6, ∀ s, (∀ x ∈ base.take i, (name x).2 ≠ (name s).2) →
      s ∈ (grow (gens i))^[8] {base[i.1]'(i.2.trans_eq rfl)} := by decide +kernel
  have start : ∀ i : Fin 6, ∀ x ∈ base.take i,
      (name x).2 ≠ (name (base[i.1]'(i.2.trans_eq rfl))).2 := by decide +kernel
  apply Set.Subset.antisymm
  · rintro _ ⟨g, rfl⟩ x hx hc
    have hg := g.2
    -- `g` fixes the corner of `x`, so nothing else is carried to it
    have h1 := fixes_corner hg.1 (hg.2 x hx) hc
    have h2 : g.1 (base[i.1]'(i.2.trans_eq rfl)) = base[i.1]'(i.2.trans_eq rfl) := g.1.injective h1
    refine start i x hx (hc.trans ?_)
    exact congrArg (fun s => (name s).2) h2
  · intro s hs
    exact grow_orbit (gens i) (gens_mem i) 8 s (reach i s hs)

/-- The lengths of the orbits. -/
theorem orbit_card (i : Fin 6) : Nat.card (orbit (K i) (base[i.1]'(i.2.trans_eq rfl))) =
    ![21, 18, 15, 12, 9, 6] i := by
  rw [orbit_eq i]
  have : ∀ i : Fin 6, (Finset.univ.filter fun s => ∀ x ∈ base.take i, (name x).2 ≠ (name s).2).card
      = ![21, 18, 15, 12, 9, 6] i := by decide +kernel
  rw [← this i, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun s => by simp)

/-! ### The end of the chain: twists -/

/-- The number of clockwise thirds of a turn by which a sticker is away from the marked sticker of
its corner, the one on the upper or lower face. -/
def third (s : Fin 21) : ZMod 3 := (s.1 : ZMod 3)

/-- The marked stickers of the seven corners. -/
def mark (i : Fin 7) : Fin 21 := ⟨3 * i.1, by omega⟩

theorem mark_names : ∀ i, (name (mark i)).1 = u ∨ (name (mark i)).1 = d := by decide +kernel

lemma third_rho : ∀ s, third (rho s) = third s + 1 := by decide +kernel

/-- The number of the corner of a sticker. -/
def corner (s : Fin 21) : Fin 7 := ⟨s.1 / 3, by omega⟩

lemma corner_eq : ∀ s s', corner s = corner s' → s' = s ∨ s' = rho s ∨ s' = rho (rho s) := by
  decide +kernel
lemma corner_mark : ∀ i, corner (mark i) = i := by decide +kernel
lemma corner_rho : ∀ s, corner (rho s) = corner s := by decide +kernel

/-- The sum of all twists of a position. -/
def twist (g : Perm (Fin 21)) : ZMod 3 := ∑ i, third (g (mark i))

/-- `U` changes no twist; `R` and `F` change the twists of the four corners by `1, 2, 1, 2`. -/
lemma change :
    (∀ s, third (U s) = third s) ∧
    (∀ s, third (R s) = third s + ![1, 0, 0, 2, 2, 0, 1] (corner s)) ∧
    (∀ s, third (F s) = third s + ![2, 1, 0, 0, 1, 2, 0] (corner s)) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- The elements of `G` permute the corners. -/
lemma corner_perm {g : Perm (Fin 21)} (hg : g ∈ G) :
    Function.Bijective fun i => corner (g (mark i)) := by
  refine Finite.injective_iff_bijective.mp fun i j h => ?_
  have h1 : mark j = mark i ∨ mark j = rho (mark i) ∨ mark j = rho (rho (mark i)) := by
    rcases corner_eq _ _ h with e | e | e
    · exact Or.inl (g.injective e)
    · exact Or.inr (Or.inl (g.injective (by rw [e, rigid hg])))
    · exact Or.inr (Or.inr (g.injective (by rw [e, rigid hg, rigid hg])))
  have h2 : corner (mark j) = corner (mark i) := by
    rcases h1 with e | e | e <;> rw [e] <;> simp only [corner_rho]
  rw [corner_mark, corner_mark] at h2
  exact h2.symm

/-- A turn after `g` does not change the sum of the twists. -/
lemma twist_turn {x g : Perm (Fin 21)} (hx : x = R ∨ x = U ∨ x = F) (hg : g ∈ G) :
    twist (x * g) = twist g := by
  have key : ∀ a : Fin 7 → ZMod 3, ∑ i, a i = 0 → (∀ s, third (x s) = third s + a (corner s)) →
      twist (x * g) = twist g := fun a ha h => by
    have h1 : ∑ i, a (corner (g (mark i))) = 0 := by
      rw [← ha]; exact (corner_perm hg).sum_comp a
    simp only [twist, Perm.mul_apply, h, Finset.sum_add_distrib, h1, add_zero]
  rcases hx with rfl | rfl | rfl
  · exact key _ (by decide +kernel) change.2.1
  · exact key 0 (by simp) fun s => by rw [change.1]; simp
  · exact key _ (by decide +kernel) change.2.2

/-- The sum of all twists stays divisible by `3`. -/
theorem twist_zero {g : Perm (Fin 21)} (hg : g ∈ G) : twist g = 0 := by
  induction hg using Subgroup.closure_induction_left with
  | one => decide +kernel
  | mul_left x hx y hy ih =>
    rw [twist_turn (by simpa using hx) hy, ih]
  | inv_mul_cancel x hx y hy ih =>
    have hxG : x ∈ G := Subgroup.subset_closure hx
    rw [← twist_turn (x := x) (by simpa using hx) (mul_mem (inv_mem hxG) hy), mul_inv_cancel_left, ih]

/-- No element except `1` fixes the six base points. -/
theorem trivial_end : K 6 = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  rintro g ⟨hg, hfix⟩
  -- the six corners with a base point stay fixed
  have h6 : ∀ s, (name s).2 ≠ RFU → g s = s := fun s hs => by
    have : ∀ s, (name s).2 ≠ RFU → ∃ x ∈ base.take 6, (name x).2 = (name s).2 := by decide +kernel
    obtain ⟨x, hx, hc⟩ := this s hs
    exact fixes_corner hg (hfix x hx) hc
  -- so `g` can only turn the corner `RFU` in its place
  have h0 : (name (g 0)).2 = RFU := by
    by_contra h
    have h1 := g.injective (h6 _ h)
    rw [h1] at h; exact h rfl
  -- its twist is `0`, since the sum is `0`
  have ht : third (g 0) = 0 := by
    have h1 := twist_zero hg
    rw [twist, Fin.sum_univ_succ] at h1
    have h2 : ∀ i : Fin 6, third (g (mark i.succ)) = 0 := fun i => by
      have : ∀ i : Fin 6, (name (mark i.succ)).2 ≠ RFU ∧ third (mark i.succ) = 0 := by decide +kernel
      rw [h6 _ (this i).1, (this i).2]
    have h3 : third (g (mark 0)) = 0 := by simpa [h2] using h1
    exact h3
  have h00 : g 0 = 0 := by
    have : ∀ s, (name s).2 = RFU → third s = 0 → s = 0 := by decide +kernel
    exact this _ h0 ht
  ext s
  by_cases hs : (name s).2 = RFU
  · rw [fixes_corner hg h00 (show (name 0).2 = (name s).2 from hs.symm)]; rfl
  · rw [h6 s hs]; rfl

/-- One level of the chain: `|K_i|` is the length of the orbit times `|K_{i+1}|`. -/
lemma level (i : Fin 6) : Nat.card (K i) = ![21, 18, 15, 12, 9, 6] i * Nat.card (K (i + 1)) := by
  rw [← orbit_card i]
  have h := Nat.card_congr (orbitProdStabilizerEquivGroup (K i) (base[i.1]'(i.2.trans_eq rfl)))
  rw [Nat.card_prod] at h
  rw [← h]
  congr 1
  have htake : base.take (i + 1) = base.take i ++ [base[i.1]'(i.2.trans_eq rfl)] :=
    (List.take_append_getElem _).symm
  refine Nat.card_congr
    { toFun := fun g => ⟨g.1.1, g.1.2.1, fun x hx => by
        rw [htake] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact g.1.2.2 x hx
        · rw [List.mem_singleton.mp hx]; exact g.2⟩
      invFun := fun g => ⟨⟨g.1, g.2.1, fun x hx => g.2.2 x (by rw [htake]; simp [hx])⟩,
        g.2.2 _ (by rw [htake]; simp)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- **`grp.permutation-groups.eg-pocket-cube`.** The six base points form a base of `G`, the orbits
of the chain have `21, 18, 15, 12, 9, 6` points, and `|G| = 3674160 = 7! · 3 ^ 6`. -/
theorem pocketCube :
    (∀ g ∈ G, (∀ x ∈ base, g x = x) → g = 1) ∧
    (∀ i : Fin 6, (∀ g ∈ gens i, g ∈ K i) ∧
      Nat.card (orbit (K i) (base[i.1]'(i.2.trans_eq rfl))) = ![21, 18, 15, 12, 9, 6] i) ∧
    Nat.card G = 21 * 18 * 15 * 12 * 9 * 6 ∧ Nat.card G = 3674160 ∧
    Nat.card G = Nat.factorial 7 * 3 ^ 6 := by
  have hK0 : K 0 = G := by
    ext g; exact ⟨fun h => h.1, fun h => ⟨h, by simp⟩⟩
  have hcard : Nat.card G = 21 * 18 * 15 * 12 * 9 * 6 := by
    have h0 := level 0
    have h1 := level 1
    have h2 := level 2
    have h3 := level 3
    have h4 := level 4
    have h5 := level 5
    have h6 : Nat.card (K 6) = 1 := by rw [trivial_end]; simp
    change Nat.card (K 0) = 21 * Nat.card (K 1) at h0
    change Nat.card (K 1) = 18 * Nat.card (K 2) at h1
    change Nat.card (K 2) = 15 * Nat.card (K 3) at h2
    change Nat.card (K 3) = 12 * Nat.card (K 4) at h3
    change Nat.card (K 4) = 9 * Nat.card (K 5) at h4
    change Nat.card (K 5) = 6 * Nat.card (K 6) at h5
    rw [← hK0, h0, h1, h2, h3, h4, h5, h6]
  refine ⟨fun g hg hx => ?_, fun i => ⟨gens_mem i, orbit_card i⟩, hcard, hcard, ?_⟩
  · have : g ∈ K 6 := ⟨hg, hx⟩
    rwa [trivial_end, Subgroup.mem_bot] at this
  · rw [hcard]; decide

end Arche.Lessons.PermutationAlgorithms.PocketCube
