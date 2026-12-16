import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coset.Card

/-! M090. Both coordinates are additive. A mark is a subgroup, not a generator. -/
namespace Arche.Labels

open AddSubgroup

abbrev Bit2 := ZMod 2
abbrev Dial := ZMod 4
abbrev V := Bit2 × Bit2

def BySize (G : Type*) [AddGroup G] : Prop :=
  ∀ d : ℕ, 0 < d → d ∣ Nat.card G → ∃! H : AddSubgroup G, Nat.card H = d

/-- In a two-element subgroup the element besides zero cancels itself. -/
theorem cancels {G : Type*} [AddGroup G] (H : AddSubgroup G) (h : Nat.card H = 2) :
    ∃ t : G, t ≠ 0 ∧ (H : Set G) = {0, t} ∧ t + t = 0 := by
  obtain ⟨x, y, hxy, eq⟩ := Set.ncard_eq_two.mp (show (H : Set G).ncard = 2 from h)
  have hz : (0 : G) ∈ ({x, y} : Set G) := eq ▸ H.zero_mem
  have two : ∃ t : G, t ≠ 0 ∧ (H : Set G) = {0, t} := by
    rcases (show 0 = x ∨ 0 = y from hz) with rfl | rfl
    · exact ⟨y, hxy.symm, eq⟩
    · exact ⟨x, hxy, eq.trans (Set.pair_comm _ _)⟩
  obtain ⟨t, ht, et⟩ := two
  have mem : t ∈ H := by change t ∈ (H : Set G); rw [et]; exact Or.inr rfl
  have inside : t + t ∈ ({0, t} : Set G) := et ▸ H.add_mem mem mem
  refine ⟨t, ht, et, ?_⟩
  rcases (show t + t = 0 ∨ t + t = t from inside) with ok | bad
  · exact ok
  · exact (ht (add_left_cancel (bad.trans (add_zero t).symm))).elim

theorem doubles : ∀ t : Dial, t + t = 0 ↔ t = 0 ∨ t = 2 := by decide

theorem dialMiss (H : AddSubgroup Dial) (h : Nat.card H = 2) :
    (H : Set Dial) = {0, 2} := by
  obtain ⟨t, ht, eq, add⟩ := cancels H h
  rw [((doubles t).mp add).resolve_left ht] at eq
  exact eq

def pair {G : Type*} [AddGroup G] (t : G) (hh : t + t = 0) : AddSubgroup G where
  carrier := {0, t}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp [hh]
  neg_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl neg_zero
    · exact Or.inr (neg_eq_of_add_eq_zero_right hh)

def A := pair ((1, 0) : V) (by decide)
def B := pair ((0, 1) : V) (by decide)

theorem rivals : Nat.card V = 4 ∧
    (A : Set V) = {0, (1, 0)} ∧ (B : Set V) = {0, (0, 1)} ∧
    Nat.card A = 2 ∧ Nat.card B = 2 ∧ A ≠ B ∧ ¬ BySize V := by
  have n : Nat.card V = 4 := by rw [Nat.card_eq_fintype_card]; decide
  have a : Nat.card A = 2 := Set.ncard_pair (show (0 : V) ≠ (1, 0) by decide)
  have b : Nat.card B = 2 := Set.ncard_pair (show (0 : V) ≠ (0, 1) by decide)
  have diff : A ≠ B := by
    intro eq
    have mem : ((1, 0) : V) ∈ A := Or.inr rfl
    rw [eq] at mem
    exact (by decide : ¬ (((1, 0) : V) = 0 ∨ ((1, 0) : V) = (0, 1))) mem
  refine ⟨n, rfl, rfl, a, b, diff, fun claim => ?_⟩
  exact diff ((claim 2 (by decide) (by rw [n]; decide)).unique a b)

/-- Swapping bits preserves the coordinate sums and undoes itself. -/
def swap : V ≃+ V where
  toFun p := (p.2, p.1)
  invFun p := (p.2, p.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem moveMark : swap (1, 0) = (0, 1) ∧ (0, 1) ∉ A ∧
    swap '' (A : Set V) = (B : Set V) ∧ ¬ A.Characteristic := by
  have out : ((0, 1) : V) ∉ A :=
    (by decide : ¬ (((0, 1) : V) = 0 ∨ ((0, 1) : V) = (1, 0)))
  refine ⟨rfl, out, ?_, fun h => out (characteristic_iff_le_comap.mp h swap
    (show ((1, 0) : V) ∈ A from Or.inr rfl))⟩
  change swap '' ({0, (1, 0)} : Set V) = {0, (0, 1)}
  rw [Set.image_insert_eq, Set.image_singleton]
  rfl

/-- Exhaust sizes first, then use Lagrange to exhaust subgroups. -/
theorem belowFour (G : Type*) [AddGroup G] [Finite G] (n : Nat.card G < 4) :
    BySize G ∧ ∀ H : AddSubgroup G, H.Characteristic := by
  have pos : 0 < Nat.card G := Nat.card_pos
  have ends (d : ℕ) (dvd : d ∣ Nat.card G) : d = 1 ∨ d = Nat.card G := by
    rcases (show Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 by omega) with a | b | c
    · exact .inl (Nat.dvd_one.mp (a ▸ dvd))
    · rw [b] at dvd ⊢
      exact (Nat.dvd_prime (by decide : Nat.Prime 2)).mp dvd
    · rw [c] at dvd ⊢
      exact (Nat.dvd_prime (by decide : Nat.Prime 3)).mp dvd
  constructor
  · intro d _ hd
    rcases ends d hd with one | full
    · rw [one]
      exact ⟨⊥, card_bot, fun H h => H.eq_bot_of_card_eq h⟩
    · rw [full]
      exact ⟨⊤, card_top, fun H h => H.eq_top_of_card_eq h⟩
  · intro H
    rcases ends _ H.card_addSubgroup_dvd_card with one | full
    · rw [H.eq_bot_of_card_eq one]
      apply characteristic_iff_le_comap.mpr
      intro f x hx
      rw [mem_bot] at hx
      change f x = 0
      rw [hx, map_zero]
    · rw [H.eq_top_of_card_eq full]
      exact characteristic_iff_le_comap.mpr fun _ _ _ => mem_top _

theorem bothMinima : (Nat.card V = 4 ∧ ¬ BySize V ∧ ¬ A.Characteristic) ∧
    ∀ (G : Type*) [AddCommGroup G] [Finite G], Nat.card G < 4 →
      BySize G ∧ ∀ H : AddSubgroup G, H.Characteristic := by
  obtain ⟨n, _, _, _, _, _, bad⟩ := rivals
  exact ⟨⟨n, bad, moveMark.2.2.2⟩, fun G _ _ => belowFour G⟩

abbrev W := Dial × Bit2

def h : Bit2 →+ Dial where
  toFun x := if x = 0 then 0 else 2
  map_zero' := by decide
  map_add' := by decide

def install : V →+ W where
  toFun v := (h v.1, v.2)
  map_zero' := by decide
  map_add' x y := Prod.ext (h.map_add x.1 y.1) rfl

theorem faithful : Function.Injective install := by
  have hh : ∀ x y, h x = h y → x = y := by decide
  intro x y he
  exact Prod.ext (hh _ _ (congrArg Prod.fst he)) (congrArg (fun w : W => w.2) he)

/-- Both shortcuts that add an offset have the same two checks. -/
def offset {G : Type*} [AddCommGroup G] (g : Bit2 →+ G) (hg : ∀ y, g y + g y = 0) :
    G × Bit2 ≃+ G × Bit2 :=
  let f : G × Bit2 → G × Bit2 := fun p => (p.1 + g p.2, p.2)
  have twice : Function.Involutive f := by
    intro p
    exact Prod.ext (show p.1 + g p.2 + g p.2 = p.1 by rw [add_assoc, hg, add_zero]) rfl
  { toFun := f
    invFun := f
    left_inv := twice
    right_inv := twice
    map_add' := by
      intro p q
      refine Prod.ext ?_ rfl
      change p.1 + q.1 + g (p.2 + q.2) = p.1 + g p.2 + (q.1 + g q.2)
      rw [map_add, add_add_add_comm] }

def toggle := offset (AddMonoidHom.id Bit2) (by decide)
def turn := offset h (by decide)

theorem obstruction (F : W →+ W) : F (install (1, 0)) ≠ install (0, 1) := by
  have old : install (1, 0) = (1, 0) + ((1, 0) : W) := by decide
  have always : ∀ z : W, (z + z).2 = 0 := by decide
  intro e
  rw [old, map_add] at e
  exact (by decide : (0 : Bit2) ≠ 1) ((always _).symm.trans (congrArg Prod.snd e))

theorem square (v : V) : turn (install v) = install (toggle v) :=
  Prod.ext (h.map_add v.1 v.2).symm rfl

theorem shortcuts :
    (∀ x y : Bit2, install (x, y) = (if x = 0 then 0 else 2, y)) ∧
    Function.Injective install ∧
    (∀ x y : Bit2, swap (x, y) = (y, x) ∧ toggle (x, y) = (x + y, y)) ∧
    (¬ ∃ F : W →+ W, ∀ v, F (install v) = install (swap v)) ∧
    (¬ ∃ F : W ≃+ W, ∀ v, F (install v) = install (swap v)) ∧
    (∀ u : Dial, ∀ y : Bit2, turn (u, y) = (u + (if y = 0 then 0 else 2), y)) ∧
    (∀ v, turn (install v) = install (toggle v)) := by
  have stop : ¬ ∃ F : W →+ W, ∀ v, F (install v) = install (swap v) := by
    rintro ⟨F, eq⟩
    exact obstruction F (eq (1, 0))
  exact ⟨fun _ _ => rfl, faithful, fun _ _ => ⟨rfl, rfl⟩, stop,
    fun ⟨F, eq⟩ => stop ⟨F.toAddMonoidHom, eq⟩, fun _ _ => rfl, square⟩

theorem returnToMarks : Nat.card (A.map install) = 2 ∧ Nat.card (B.map install) = 2 ∧
    A.map install ≠ B.map install ∧
    ¬ ∃ F : W ≃+ W, F '' (A.map install : Set W) = (B.map install : Set W) := by
  obtain ⟨_, _, _, a, b, _, _⟩ := rivals
  have no : ¬ ∃ F : W ≃+ W, F '' (A.map install : Set W) = (B.map install : Set W) := by
    rintro ⟨F, eq⟩
    have mem : install (0, 1) ∈ (B.map install : Set W) := ⟨(0, 1), Or.inr rfl, rfl⟩
    rw [← eq] at mem
    obtain ⟨_, ⟨v, hv, rfl⟩, hit⟩ := mem
    rcases (show v = 0 ∨ v = (1, 0) from hv) with rfl | rfl
    · rw [map_zero, map_zero] at hit
      exact (by decide : (0 : W) ≠ install (0, 1)) hit
    · exact obstruction F.toAddMonoidHom hit
  refine ⟨(card_map_of_injective faithful).trans a, (card_map_of_injective faithful).trans b,
    fun eq => no ⟨AddEquiv.refl W, ?_⟩, no⟩
  rw [eq]
  exact Set.image_id _

end Arche.Labels
