import Mathlib
import Arche.Lessons.Next.N2Pieces.CubeGroup
namespace Arche.Lessons.Astra.ClaimsGrpActionsCauchy2.Cube
open Set
noncomputable section
open Arche.Lessons.Next.N2Pieces.CubeGroup Equiv

/-- Sticker zero is the first face in each of
URF UFL ULB UBR DFR DLF DBL DRB and UR UF UL UB DR DF DL DB FR FL BL BR.
Subsequent stickers follow the indicated order. -/
abbrev Sticker := (Fin 8 × ZMod 3) ⊕ (Fin 12 × ZMod 2)

def act (g : B) : Sticker → Sticker
  | .inl (i,j) => .inl (g.σ i, g.x (g.σ i) + j)
  | .inr (i,j) => .inr (g.τ i, g.y (g.τ i) + j)

lemma act_mul (a b : B) (x : Sticker) : act (a*b) x = act a (act b x) := by
  rcases x with ⟨i,j⟩|⟨i,j⟩ <;>
    simp [act, mul_x, mul_y, mul_σ, mul_τ, move, add_assoc]

lemma act_one (x : Sticker) : act 1 x = x := by
  rcases x with ⟨i,j⟩|⟨i,j⟩
  · change Sum.inl (i, (0:ZMod 3) + j) = (Sum.inl (i,j) : Sticker)
    rw [zero_add]
  · change Sum.inr (i, (0:ZMod 2) + j) = (Sum.inr (i,j) : Sticker)
    rw [zero_add]

def push : B →* Perm Sticker where
  toFun g := ⟨act g,act g⁻¹,fun x => by rw [← act_mul,inv_mul_cancel,act_one],
    fun x => by rw [← act_mul,mul_inv_cancel,act_one]⟩
  map_one' := Equiv.ext act_one
  map_mul' a b := Equiv.ext (act_mul a b)

def cycle {n : ℕ} (a b c d : Fin n) := swap a d * swap a c * swap a b

def face (c : Fin 8 × Fin 8 × Fin 8 × Fin 8) (e : Fin 12 × Fin 12 × Fin 12 × Fin 12)
    (x : Fin 8 → ZMod 3) (y : Fin 12 → ZMod 2)
    (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0)
    (hc : c.1 ≠ c.2.1 ∧ c.1 ≠ c.2.2.1 ∧ c.1 ≠ c.2.2.2)
    (he : e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2.1 ∧ e.1 ≠ e.2.2.2) : B :=
  ⟨x,y,cycle c.1 c.2.1 c.2.2.1 c.2.2.2,cycle e.1 e.2.1 e.2.2.1 e.2.2.2,hx,hy,by
    simp [cycle, Perm.sign_swap hc.1, Perm.sign_swap hc.2.1, Perm.sign_swap hc.2.2,
      Perm.sign_swap he.1, Perm.sign_swap he.2.1, Perm.sign_swap he.2.2]⟩

/-- Clockwise from outside, in the order U R F D L B. Each cycle gives
the destinations, with the orientation increments indexed by destination. -/
def turn : Fin 6 → B
  | 0 => face (0,1,2,3) (0,1,2,3) ![0,0,0,0,0,0,0,0] ![0,0,0,0,0,0,0,0,0,0,0,0]
      (by decide) (by decide) (by decide) (by decide)
  | 1 => face (0,3,7,4) (0,11,4,8) ![2,0,0,1,1,0,0,2] ![0,0,0,0,0,0,0,0,0,0,0,0]
      (by decide) (by decide) (by decide) (by decide)
  | 2 => face (0,4,5,1) (1,8,5,9) ![1,2,0,0,2,1,0,0] ![0,1,0,0,0,1,0,0,1,1,0,0]
      (by decide) (by decide) (by decide) (by decide)
  | 3 => face (4,7,6,5) (4,7,6,5) ![0,0,0,0,0,0,0,0] ![0,0,0,0,0,0,0,0,0,0,0,0]
      (by decide) (by decide) (by decide) (by decide)
  | 4 => face (1,5,6,2) (2,9,6,10) ![0,1,2,0,0,2,1,0] ![0,0,0,0,0,0,0,0,0,0,0,0]
      (by decide) (by decide) (by decide) (by decide)
  | 5 => face (2,6,7,3) (3,10,7,11) ![0,0,1,2,0,0,2,1] ![0,0,0,1,0,0,0,1,0,0,1,1]
      (by decide) (by decide) (by decide) (by decide)

def P := Subgroup.closure (range fun i => push (turn i))

abbrev Word := List (Fin 6)
def eval (x : Sticker) (w : Word) := w.foldl (fun y i => act (turn i) y) x

abbrev F (xs : List Sticker) := {g : P // ∀ x ∈ xs, g.val x = x}

lemma positive (xs : List Sticker) : 1 ≤ Nat.card (F xs) := by
  have : Nonempty (F xs) := ⟨⟨1,fun _ _ => rfl⟩⟩
  exact Nat.card_pos

lemma realises (w : Word) : ∃ g : P, ∀ x, g.val x = eval x w := by
  induction w with
  | nil => exact ⟨1,fun _ => rfl⟩
  | cons i w ih =>
    obtain ⟨g,hg⟩ := ih
    exact ⟨g * (⟨push (turn i),Subgroup.subset_closure ⟨i,rfl⟩⟩ : P),fun x => hg (act (turn i) x)⟩

lemma lower (xs : List Sticker) (x : Sticker) (ws : List Word)
    (h : ∀ w ∈ ws, ∀ y ∈ xs, eval y w = y)
    (hn : (ws.map (eval x)).Nodup) :
    ws.length * Nat.card (F (x::xs)) ≤ Nat.card (F xs) := by
  choose g hg using realises
  let W := Fin ws.length
  let f : W × F (x::xs) → F xs := fun ⟨i,u⟩ =>
    ⟨g (ws.get i) * u.val,fun y hy => by
      change (g (ws.get i)).val (u.val.val y) = y
      rw [u.property y (List.mem_cons_of_mem x hy),hg,h _ (List.get_mem _ _) y hy]⟩
  have inj : Function.Injective f := by
    rintro ⟨i,u⟩ ⟨j,v⟩ eq
    have e : g (ws.get i) * u.val = g (ws.get j) * v.val := congrArg Subtype.val eq
    have E := congrArg (fun a : P => a.val x) e
    change (g (ws.get i)).val (u.val.val x) = (g (ws.get j)).val (v.val.val x) at E
    rw [u.property x (by simp),v.property x (by simp),hg,hg] at E
    have ij : i = j := by
      have q := List.nodup_iff_injective_get.mp hn
      have r : (⟨i.val,by simp⟩ : Fin (ws.map (eval x)).length) = ⟨j.val,by simp⟩ :=
        q (by simpa using E)
      have r₀ := congrArg Fin.val r
      exact Fin.ext r₀
    subst j
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel e))
  have := Nat.card_le_card_of_injective f inj
  rwa [Nat.card_prod,Nat.card_fin] at this


lemma empty_bound : Nat.card (F []) ≤ Nat.card P :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

lemma generation (hl : Nat.card B ≤ Nat.card P) :
    P = push.range ∧ Function.Injective push ∧ Nat.card P = Nat.card B := by
  have sub : P ≤ push.range := by
    unfold P
    rw [Subgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    exact ⟨turn i,rfl⟩
  have up : Nat.card push.range ≤ Nat.card B :=
    Nat.card_le_card_of_surjective push.rangeRestrict push.rangeRestrict_surjective
  have eq := Subgroup.eq_of_le_of_card_ge sub (up.trans hl)
  rw [eq] at hl
  refine ⟨eq,?_,eq ▸ le_antisymm up hl⟩
  apply injOn_univ.mp
  refine injOn_of_ncard_image_eq ?_
  rw [image_univ, ncard_univ, ← Nat.card_coe_set_eq]
  exact le_antisymm up hl

end
end Arche.Lessons.Astra.ClaimsGrpActionsCauchy2.Cube
