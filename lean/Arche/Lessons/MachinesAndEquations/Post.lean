import Arche.Lessons.MachinesAndEquations.Rewriting

/-! Post's correspondence problem: tiles that write down the history of a rewriting. -/
namespace Arche.Lessons.MachinesAndEquations.Post
open Shared

variable {A : Type}

/-! ### Step 1: the tiles -/

/-- The letters of `A` and the two new letters `|` and `$`. -/
abbrev B (A : Type) := Option (Option A)
@[match_pattern] abbrev bar : B A := none
@[match_pattern] abbrev dol : B A := some none
@[match_pattern] abbrev lt (a : A) : B A := some (some a)

def emb (w : List A) : List (B A) := w.map lt

def first (w : List A) : List (B A) × List (B A) := ([dol], dol :: (emb w ++ [bar]))
def last (z : List A) : List (B A) × List (B A) := (emb z ++ [bar, dol], [dol])
/-- The pairs `(a,a)`, `(|,|)` and the rules. The list `E` contains all letters. -/
def mid (E : List A) (R : Tiles A) : Tiles (B A) :=
  ([bar], [bar]) :: (E.map (fun a => ([lt a], [lt a])) ++ R.map fun p => (emb p.1, emb p.2))
def tiles (E : List A) (R : Tiles A) (z w : List A) : Tiles (B A) :=
  first w :: last z :: mid E R

/-- A solution that begins with the first pair. -/
def Begins (P : Tiles (B A)) (w : List A) : Prop :=
  ∃ t, (∀ p ∈ t, p ∈ P) ∧ top (first w :: t) = bot (first w :: t)

section
variable {E : List A} {R : Tiles A} {z w : List A}

lemma mem_mid {p : List (B A) × List (B A)} : p ∈ mid E R ↔ p = ([bar], [bar]) ∨
    (∃ a ∈ E, p = ([lt a], [lt a])) ∨ ∃ r ∈ R, p = (emb r.1, emb r.2) := by
  simp [mid, eq_comm]

lemma top_append {X : Type*} (s t : Tiles X) : top (s ++ t) = top s ++ top t := by simp [top]
lemma bot_append {X : Type*} (s t : Tiles X) : bot (s ++ t) = bot s ++ bot t := by simp [bot]
lemma emb_append (u v : List A) : emb (u ++ v) = emb u ++ emb v := by simp [emb]

/-! ### Step 2: from steps to a solution -/

lemma copy (hE : ∀ a, a ∈ E) (u : List A) :
    ∃ t, (∀ p ∈ t, p ∈ mid E R) ∧ top t = emb u ∧ bot t = emb u :=
  ⟨u.map fun a => ([lt a], [lt a]), by
    intro p hp
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hp
    exact mem_mid.mpr (.inr (.inl ⟨a, hE a, rfl⟩)), by
    constructor <;> induction u with
    | nil => rfl
    | cons a u ih => simpa [top, bot, emb] using ih⟩

/-- Tiles whose upper words give `w|` write the next word `w'|` into the lower row. -/
lemma one_step (hE : ∀ a, a ∈ E) {w w' : List A} (s : Step R w w') :
    ∃ t, (∀ p ∈ t, p ∈ mid E R) ∧ top t = emb w ++ [bar] ∧ bot t = emb w' ++ [bar] := by
  obtain ⟨u, v, p, r, m, rfl, rfl⟩ := s
  obtain ⟨t, ht, a, b⟩ := copy (R := R) hE p
  obtain ⟨t', ht', a', b'⟩ := copy (R := R) hE r
  refine ⟨t ++ ((emb u, emb v) :: (t' ++ [([bar], [bar])])), ?_, ?_, ?_⟩
  · intro q hq
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with hq | rfl | hq | rfl
    · exact ht q hq
    · exact mem_mid.mpr (.inr (.inr ⟨_, m, rfl⟩))
    · exact ht' q hq
    · exact mem_mid.mpr (.inl rfl)
  · rw [top_append, a, ← List.singleton_append, top_append, top_append, a']
    simp [top, emb_append]
  · rw [bot_append, b, ← List.singleton_append, bot_append, bot_append, b']
    simp [bot, emb_append]

lemma chase (hE : ∀ a, a ∈ E) (h : Reach R w z) : ∃ t, (∀ p ∈ t, p ∈ mid E R) ∧
    top t ++ (emb z ++ [bar]) = emb w ++ [bar] ++ bot t := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], by simp, by simp [top, bot]⟩
  | head s _ ih =>
    obtain ⟨t, ht, e⟩ := ih
    obtain ⟨t', ht', a, b⟩ := one_step hE s
    refine ⟨t' ++ t, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      exacts [ht' p hp, ht p hp]
    · rw [top_append, bot_append, a, b, List.append_assoc, e]

theorem forth (hE : ∀ a, a ∈ E) (h : Reach R w z) : Begins (tiles E R z w) w := by
  obtain ⟨t, ht, e⟩ := chase hE h
  refine ⟨t ++ [last z], ?_, ?_⟩
  · intro p hp
    simp only [List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · simp [tiles, ht p hp]
    · simp [tiles]
  · rw [← List.singleton_append, top_append, top_append, bot_append, bot_append]
    have := congrArg (fun l => dol :: (l ++ [dol])) e
    simpa [top, bot, first, last] using this

/-! ### Step 3: from a solution to steps -/

/-- Words separated by the letter `|`. -/
def blocks (h : List (List A)) : List (B A) := h.flatMap fun y => emb y ++ [bar]

lemma blocks_inj (g h : List (List A)) (x y : List A)
    (e : blocks g ++ emb x = blocks h ++ emb y) : g = h ∧ x = y := by
  have hn : ∀ x : List A, bar ∉ emb x := by intro x; simp [emb]
  have cut : ∀ (u v : List A) (r s : List (B A)),
      emb u ++ bar :: r = emb v ++ bar :: s → u = v ∧ r = s := by
    intro u
    induction u with
    | nil => intro v r s h; cases v <;> simp_all [emb]
    | cons a u ih =>
      intro v r s h
      cases v with
      | nil => simp [emb] at h
      | cons b v =>
        simp only [emb, List.map_cons, List.cons_append, List.cons.injEq, Option.some.injEq] at h
        obtain ⟨rfl, k⟩ := ih v r s h.2
        exact ⟨by rw [h.1], k⟩
  induction g generalizing h with
  | nil =>
    cases h with
    | nil => exact ⟨rfl, List.map_injective_iff.mpr (fun a b h => by simpa using h) e⟩
    | cons b h =>
      refine absurd ?_ (hn x)
      have : emb x = blocks (b :: h) ++ emb y := e
      rw [this]; simp [blocks]
  | cons a g ih =>
    cases h with
    | nil =>
      refine absurd ?_ (hn y)
      have : blocks (a :: g) ++ emb x = emb y := e
      rw [← this]; simp [blocks]
    | cons b h =>
      obtain ⟨rfl, k⟩ := cut a b (blocks g ++ emb x) (blocks h ++ emb y)
        (by simpa [blocks] using e)
      obtain ⟨rfl, k'⟩ := ih h k
      exact ⟨rfl, k'⟩

/-- Without the first and the last pair the rows are `y₁|…|y_m|y` and `x₁|…|x_m|x`, and
`yᵢ ⇒ xᵢ`, `y ⇒ x`. -/
lemma parse (t : Tiles (B A)) (ht : ∀ p ∈ t, p ∈ mid E R) :
    ∃ (h : List (List A × List A)) (y x : List A),
      top t = blocks (h.map Prod.fst) ++ emb y ∧ bot t = blocks (h.map Prod.snd) ++ emb x ∧
      (∀ p ∈ h, Reach R p.1 p.2) ∧ Reach R y x := by
  induction t using List.reverseRecOn with
  | nil => exact ⟨[], [], [], rfl, rfl, by simp, .refl⟩
  | append_singleton t p ih =>
    obtain ⟨h, y, x, a, b, hh, r⟩ := ih fun q hq => ht q (by simp [hq])
    rw [top_append, bot_append, a, b]
    rcases mem_mid.mp (ht p (by simp)) with rfl | ⟨c, -, rfl⟩ | ⟨⟨u, v⟩, m, rfl⟩
    · refine ⟨h ++ [(y, x)], [], [], by simp [blocks, top, emb], by simp [blocks, bot, emb],
        ?_, .refl⟩
      intro q hq
      simp only [List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | rfl
      exacts [hh q hq, r]
    · refine ⟨h, y ++ [c], x ++ [c], by simp [top, emb], by simp [bot, emb], hh, ?_⟩
      simpa using r.context [] [c]
    · refine ⟨h, y ++ u, x ++ v, by simp [top, emb], by simp [bot, emb], hh, ?_⟩
      have s := Step.mk m y []
      have k := r.context [] v
      simp only [List.append_nil, List.nil_append] at s k
      exact .head s k

/-- The parts up to a letter that occurs in neither of them are equal. -/
lemma upto {X : Type*} {c : X} {p q r s : List X} (hp : c ∉ p) (hq : c ∉ q)
    (e : p ++ c :: r = q ++ c :: s) : p = q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons a q => simp only [List.nil_append, List.cons_append, List.cons.injEq] at e; simp_all
  | cons a p ih =>
    cases q with
    | nil => simp only [List.nil_append, List.cons_append, List.cons.injEq] at e; simp_all
    | cons b q =>
      simp only [List.cons_append, List.cons.injEq] at e
      rw [e.1, ih (by simp_all) (by simp_all) e.2]

lemma dol_blocks (h : List (List A)) (x : List A) : dol ∉ blocks h ++ emb x := by
  simp [blocks, emb]

/-- The first place where a member of a list has a property. -/
lemma first_place {X : Type*} (Q : X → Prop) (t : List X) :
    (∀ p ∈ t, ¬ Q p) ∨ ∃ s p r, t = s ++ p :: r ∧ Q p ∧ ∀ q ∈ s, ¬ Q q := by
  induction t with
  | nil => exact .inl (by simp)
  | cons a t ih =>
    by_cases ha : Q a
    · exact .inr ⟨[], a, t, rfl, ha, by simp⟩
    rcases ih with h | ⟨s, p, r, rfl, hp, hs⟩
    · exact .inl (by simpa [ha] using h)
    · exact .inr ⟨a :: s, p, r, rfl, hp, by simpa [ha] using hs⟩

lemma reach_nil (hR : ∀ p ∈ R, p.1 ≠ [] ∧ p.2 ≠ []) {y : List A} (h : Reach R y []) : y = [] := by
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨x, -, u, v, p, r, m, -, e⟩
  · exact h.symm
  · simp only [List.nil_eq, List.append_eq_nil_iff] at e
    exact absurd e.1.2 (hR _ m).2

/-- `w = y₁ ⇒ x₁ = y₂ ⇒ ⋯ ⇒ x_m = z`. -/
lemma chain (h : List (List A × List A)) (hh : ∀ p ∈ h, Reach R p.1 p.2) (w : List A)
    (e : h.map Prod.fst ++ [z] = w :: h.map Prod.snd) : Reach R w z := by
  induction h generalizing w with
  | nil => obtain rfl : z = w := by simpa using e
           exact .refl
  | cons p h ih =>
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at e
    rw [← e.1]
    exact (hh p (by simp)).trans (ih (fun q hq => hh q (by simp [hq])) p.2 e.2)

theorem back (hR : ∀ p ∈ R, p.1 ≠ [] ∧ p.2 ≠ []) (h : Begins (tiles E R z w) w) :
    Reach R w z := by
  classical
  obtain ⟨t, ht, e⟩ := h
  have count (h : List (List A)) (x : List A) : (blocks h ++ emb x).count bar = h.length := by
    have hx : ∀ x : List A, (emb x).count bar = 0 := fun x =>
      List.count_eq_zero.mpr (by simp [emb])
    rw [List.count_append, hx]
    induction h with
    | nil => rfl
    | cons a h ih =>
      have : blocks (a :: h) = emb a ++ ([bar] ++ blocks h) := by simp [blocks]
      rw [this, List.count_append, List.count_append, hx]
      simp at ih ⊢; omega
  have split (t : Tiles (B A)) : top (first w :: t) = dol :: top t ∧
      bot (first w :: t) = dol :: (blocks [w] ++ bot t) := by
    simp [top, bot, first, blocks]
  have merge (h : List (List A)) (x : List A) :
      blocks [w] ++ (blocks h ++ emb x) = blocks (w :: h) ++ emb x := by simp [blocks]
  rw [(split t).1, (split t).2, List.cons.injEq] at e
  replace e := e.2
  rcases first_place (fun p => p = first w ∨ p = last z) t with h | ⟨s, p, r, rfl, hp, hs⟩
  · -- the lower row would contain one letter `|` more
    obtain ⟨h, y, x, a, b, -, -⟩ := parse (E := E) (R := R) t fun p hp => by
      have := ht p hp
      have := h p hp
      simp_all [tiles]
    rw [a, b, merge] at e
    have := congrArg (List.count bar) e
    rw [count, count] at this
    simp at this
  · obtain ⟨h, y, x, a, b, hh, k⟩ := parse (E := E) (R := R) s fun p hp => by
      have := ht p (by simp [hp])
      have := hs p hp
      simp_all [tiles]
    rw [top_append, bot_append, a, b, ← List.append_assoc (blocks [w]), merge] at e
    rcases hp with rfl | rfl
    · -- the numbers of letters `|` are different
      rw [(split r).1, (split r).2] at e
      have := congrArg (List.count bar) (upto (dol_blocks _ _) (dol_blocks _ _) e)
      rw [count, count] at this
      simp at this
    · have e' : (blocks (h.map Prod.fst ++ [y ++ z]) ++ emb []) ++ dol :: top r =
          (blocks (w :: h.map Prod.snd) ++ emb x) ++ dol :: bot r := by
        simpa [last, top, bot, blocks, emb] using e
      obtain ⟨g, rfl⟩ := blocks_inj _ _ _ _ (upto (dol_blocks _ _) (dol_blocks _ _) e')
      obtain rfl := reach_nil hR k
      exact chain h hh w g

/-! ### Step 4: the first tile -/

/-- The new letters `*` and `⋄`, and the words `λu` and `ϱu`. -/
def lam {X : Type} (u : List X) : List (B X) := u.flatMap fun a => [bar, lt a]
def rho {X : Type} (u : List X) : List (B X) := u.flatMap fun a => [lt a, bar]

def special (w : List A) : List (B (B A)) × List (B (B A)) :=
  (lam [dol], bar :: rho (first w).2)
def final : List (B (B A)) × List (B (B A)) := ([bar, dol], [dol])
def star (p : List (B A) × List (B A)) : List (B (B A)) × List (B (B A)) := (lam p.1, rho p.2)

def tiles' (E : List A) (R : Tiles A) (z w : List A) : Tiles (B (B A)) :=
  special w :: final :: (tiles E R z w).map star

lemma lam_append {X : Type} (u v : List X) : lam (u ++ v) = lam u ++ lam v := by simp [lam]
lemma rho_append {X : Type} (u v : List X) : rho (u ++ v) = rho u ++ rho v := by simp [rho]

lemma shift {X : Type} (u : List X) : lam u ++ [bar] = bar :: rho u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    have h : lam (a :: u) = [bar, lt a] ++ lam u := rfl
    have k : rho (a :: u) = [lt a, bar] ++ rho u := rfl
    rw [h, k, List.append_assoc, ih]; rfl

lemma star_rows (t : Tiles (B A)) :
    top (t.map star) = lam (top t) ∧ bot (t.map star) = rho (bot t) := by
  induction t with
  | nil => exact ⟨rfl, rfl⟩
  | cons p t ih =>
    have h : top (p :: t) = p.1 ++ top t := rfl
    have k : bot (p :: t) = p.2 ++ bot t := rfl
    rw [h, k, lam_append, rho_append, ← ih.1, ← ih.2]
    exact ⟨rfl, rfl⟩

lemma forth' (h : Begins (tiles E R z w) w) : Solvable (tiles' E R z w) := by
  obtain ⟨t, ht, e⟩ := h
  rw [solvable_iff]
  refine ⟨special w :: (t.map star ++ [final]), by simp, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | hp | rfl
    · simp [tiles']
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (ht q hq)))
    · simp [tiles']
  · have a : top (special w :: (t.map star ++ [final])) =
        lam (top (first w :: t)) ++ [bar] ++ [dol] := by
      have : top (special w :: (t.map star ++ [final])) =
        lam [dol] ++ top (t.map star ++ [final]) := rfl
      rw [this, top_append, (star_rows t).1]
      have : top (first w :: t) = [dol] ++ top t := rfl
      rw [this, lam_append]; simp [top, final]
    have b : bot (special w :: (t.map star ++ [final])) =
        bar :: rho (bot (first w :: t)) ++ [dol] := by
      have : bot (special w :: (t.map star ++ [final])) =
        bar :: rho (first w).2 ++ bot (t.map star ++ [final]) := rfl
      rw [this, bot_append, (star_rows t).2]
      have : bot (first w :: t) = (first w).2 ++ bot t := rfl
      rw [this, rho_append]; simp [bot, final]
    rw [a, b, e, shift]

/-- Delete all letters `*` (and `⋄`). -/
def del {X : Type} (u : List (B X)) : List X := u.filterMap fun
  | lt a => some a
  | _ => none

lemma del_append {X : Type} (u v : List (B X)) : del (u ++ v) = del u ++ del v := by simp [del]

lemma del_lam {X : Type} (u : List X) : del (lam u) = u ∧ del (rho u) = u := by
  induction u with
  | nil => exact ⟨rfl, rfl⟩
  | cons a u ih =>
    have h : lam (a :: u) = [bar, lt a] ++ lam u := rfl
    have k : rho (a :: u) = [lt a, bar] ++ rho u := rfl
    rw [h, k, del_append, del_append, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

lemma tiles_ne (hR : ∀ p ∈ R, p.1 ≠ [] ∧ p.2 ≠ [])
    {p : List (B A) × List (B A)} (h : p ∈ tiles E R z w) : p.1 ≠ [] ∧ p.2 ≠ [] := by
  simp only [tiles, List.mem_cons, mem_mid] at h
  rcases h with rfl | rfl | rfl | ⟨a, -, rfl⟩ | ⟨r, hr, rfl⟩
  · simp [first]
  · simp [last]
  · simp
  · simp
  · simpa [emb] using hR r hr

lemma dol_star (u : List (B A)) : dol ∉ lam u ∧ dol ∉ rho u := by simp [lam, rho]

lemma back' (hR : ∀ p ∈ R, p.1 ≠ [] ∧ p.2 ≠ [])
    (h : Solvable (tiles' E R z w)) : Begins (tiles E R z w) w := by
  obtain ⟨t, hne, ht, e⟩ := solvable_iff.mp h
  have kinds : ∀ p ∈ t, p = special w ∨ p = final ∨ ∃ q ∈ tiles E R z w, p = star q := by
    intro p hp
    have := ht p hp
    simpa only [tiles', List.mem_cons, List.mem_map, eq_comm] using this
  -- the solution begins with the special pair
  obtain ⟨t, rfl⟩ : ∃ t', t = special w :: t' := by
    cases t with
    | nil => exact absurd rfl hne
    | cons p t =>
      rcases kinds p (by simp) with rfl | rfl | ⟨⟨u, v⟩, hq, rfl⟩
      · exact ⟨t, rfl⟩
      · simp [top, bot, final] at e
      · obtain ⟨hu, hv⟩ := tiles_ne hR hq
        obtain ⟨a, u, rfl⟩ := List.exists_cons_of_ne_nil hu
        obtain ⟨b, v, rfl⟩ := List.exists_cons_of_ne_nil hv
        simp [top, bot, star, lam, rho] at e
  rcases first_place (fun p => p = final) (special w :: t) with h | ⟨s, p, r, hs, rfl, hn⟩
  · -- the pair with `⋄` is used: otherwise only the lower row ends with `*`
    exfalso
    obtain ⟨s, p, hs⟩ : ∃ s p, special w :: t = s ++ [p] :=
      ⟨_, _, (List.dropLast_append_getLast (by simp)).symm⟩
    rw [hs] at e h kinds
    have hu : ∃ x a, p.1 = x ++ [lt a] := by
      rcases kinds p (by simp) with rfl | hp | ⟨⟨u, v⟩, hq, rfl⟩
      · exact ⟨[bar], dol, rfl⟩
      · exact absurd hp (h p (by simp))
      · obtain ⟨hu, -⟩ := tiles_ne hR hq
        obtain ⟨u, a, rfl⟩ : ∃ x a, u = x ++ [a] :=
          ⟨_, _, (List.dropLast_append_getLast hu).symm⟩
        exact ⟨lam u ++ [bar], a, by simp [star, lam]⟩
    have hv : ∃ x, p.2 = x ++ [bar] := by
      have key : ∀ v : List (B A), v ≠ [] → ∃ x, rho v = x ++ [bar] := by
        intro v hv
        obtain ⟨v, a, rfl⟩ : ∃ x a, v = x ++ [a] :=
          ⟨_, _, (List.dropLast_append_getLast hv).symm⟩
        exact ⟨rho v ++ [lt a], by simp [rho]⟩
      rcases kinds p (by simp) with rfl | hp | ⟨⟨u, v⟩, hq, rfl⟩
      · obtain ⟨x, hx⟩ := key (first w).2 (by simp [first])
        exact ⟨bar :: x, by simp [special, hx]⟩
      · exact absurd hp (h p (by simp))
      · exact key v (tiles_ne hR hq).2
    obtain ⟨x, a, hx⟩ := hu
    obtain ⟨y, hy⟩ := hv
    rw [top_append, bot_append] at e
    have e' : (top s ++ x) ++ [lt a] = (bot s ++ y) ++ [bar] := by
      simpa [top, bot, hx, hy] using e
    have := (List.append_inj' e' rfl).2
    simp at this
  · -- up to its first use both rows are equal
    have hk : ∀ p ∈ s, p = special w ∨ ∃ q ∈ tiles E R z w, p = star q := by
      intro p hp
      rcases kinds p (by rw [hs]; simp [hp]) with h | h | h
      exacts [.inl h, absurd h (hn p hp), .inr h]
    have rows : ∀ s : Tiles (B (B A)),
        (∀ p ∈ s, p = special w ∨ ∃ q ∈ tiles E R z w, p = star q) →
        dol ∉ top s ∧ dol ∉ bot s ∧ ∃ s', (∀ p ∈ s', p ∈ tiles E R z w) ∧
          del (top s) = top s' ∧ del (bot s) = bot s' := by
      intro s hs
      induction s with
      | nil => exact ⟨by simp, by simp, [], by simp, rfl, rfl⟩
      | cons p s ih =>
        obtain ⟨a, b, s', hs', c, d⟩ := ih fun q hq => hs q (by simp [hq])
        have ha : top (p :: s) = p.1 ++ top s := rfl
        have hb : bot (p :: s) = p.2 ++ bot s := rfl
        rw [ha, hb, del_append, del_append, c, d]
        rcases hs p (by simp) with rfl | ⟨q, hq, rfl⟩
        · refine ⟨?_, ?_, first w :: s', ?_, ?_, ?_⟩
          · simpa [special, a] using (dol_star _).1
          · simpa [special, b] using (dol_star _).2
          · simpa [tiles] using hs'
          · simp [special, (del_lam _).1, top, first]
          · have : del (bar :: rho (first w).2) = del (rho (first w).2) := rfl
            simp [special, this, (del_lam _).2, bot]
        · refine ⟨by simp [star, a, (dol_star _).1], by simp [star, b, (dol_star _).2],
            q :: s', ?_, ?_, ?_⟩
          · simpa [hq] using hs'
          · simp [star, (del_lam _).1, top]
          · simp [star, (del_lam _).2, bot]
    rw [hs] at e
    obtain ⟨a, b, -⟩ := rows s hk
    -- `s` begins with the special pair
    obtain ⟨s, rfl⟩ : ∃ s', s = special w :: s' := by
      cases s with
      | nil => simp [special, final, lam] at hs
      | cons p s => exact ⟨s, by rw [(List.cons.inj hs).1]⟩
    obtain ⟨-, -, s', hs', c, d⟩ := rows s fun p hp => hk p (by simp [hp])
    have e' : (top (special w :: s) ++ [bar]) ++ dol :: top r =
        bot (special w :: s) ++ dol :: bot r := by
      rw [top_append, bot_append] at e
      simpa [top, bot, final] using e
    have e₂ := congrArg del (upto (by simpa using a) b e')
    refine ⟨s', hs', ?_⟩
    have ha : top (special w :: s) = lam [dol] ++ top s := rfl
    have hb : bot (special w :: s) = [bar] ++ (rho (first w).2 ++ bot s) := rfl
    rw [ha, hb, del_append, del_append, del_append, del_append, c, d, (del_lam _).1,
      (del_lam _).2] at e₂
    simpa [del, top, bot, first] using e₂
end

/-! ### Step 5: two letters are enough -/

/-- The letter with the number `i` becomes `0^i 1`. -/
def code {X : Type} [Encodable X] (a : X) : List Bool :=
  List.replicate (Encodable.encode a + 1) false ++ [true]
def coded {X : Type} [Encodable X] (u : List X) : List Bool := u.flatMap code

lemma coded_inj {X : Type} [Encodable X] : Function.Injective (coded (X := X)) := by
  have cut : ∀ (m n : ℕ) (r s : List Bool), List.replicate m false ++ true :: r =
      List.replicate n false ++ true :: s → m = n ∧ r = s := by
    intro m
    induction m with
    | zero => intro n r s h; cases n <;> simp_all [List.replicate_succ]
    | succ m ih =>
      intro n r s h
      cases n with
      | zero => simp [List.replicate_succ] at h
      | succ n =>
        simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
        obtain ⟨rfl, k⟩ := ih n r s h
        exact ⟨rfl, k⟩
  intro u
  induction u with
  | nil => intro v h; cases v <;> simp_all [coded, code]
  | cons a u ih =>
    intro v h
    cases v with
    | nil => simp [coded, code] at h
    | cons b v =>
      obtain ⟨h, k⟩ := cut (Encodable.encode a + 1) (Encodable.encode b + 1) (coded u) (coded v)
        (by simpa [coded, code] using h)
      rw [Encodable.encode_injective (Nat.succ.inj h), ih k]

lemma binary {X : Type} [Encodable X] (P : Tiles X) :
    Solvable P ↔ Solvable (P.map fun p => (coded p.1, coded p.2)) := by
  have rows (t : Tiles X) : top (t.map fun p => (coded p.1, coded p.2)) = coded (top t) ∧
      bot (t.map fun p => (coded p.1, coded p.2)) = coded (bot t) := by
    induction t with
    | nil => exact ⟨rfl, rfl⟩
    | cons p t ih =>
      have h : ∀ u v : List X, coded (u ++ v) = coded u ++ coded v := by simp [coded]
      have h1 : top (p :: t) = p.1 ++ top t := rfl
      have h2 : bot (p :: t) = p.2 ++ bot t := rfl
      rw [h1, h2, h, h, ← ih.1, ← ih.2]
      exact ⟨rfl, rfl⟩
  rw [solvable_iff, solvable_iff]
  constructor
  · rintro ⟨t, hne, ht, e⟩
    refine ⟨t.map fun p => (coded p.1, coded p.2), by simpa using hne, ?_, ?_⟩
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact List.mem_map_of_mem (ht q hq)
    · rw [(rows t).1, (rows t).2, e]
  · rintro ⟨t, hne, ht, e⟩
    obtain ⟨s, rfl⟩ := indices _ t ht
    have : ∃ t' : Tiles X, (∀ p ∈ t', p ∈ P) ∧ t'.map (fun p => (coded p.1, coded p.2)) =
        s.map (P.map fun p => (coded p.1, coded p.2)).get := by
      refine ⟨s.map fun i => P.get (i.cast (by simp)), ?_, ?_⟩
      · intro p hp
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
        exact List.get_mem _ _
      · simp [Function.comp_def]
    obtain ⟨t', ht', h⟩ := this
    rw [← h, (rows t').1, (rows t').2] at e
    exact ⟨t', by rintro rfl; rw [← h] at hne; exact hne rfl, ht', coded_inj e⟩

variable [Primcodable A] (E : List A) (R : Tiles A) (z : List A)

/-- The tiles over `{0,1}` that belong to the word `w`. -/
def translation (w : List A) : Tiles Bool :=
  (tiles' E R z w).map fun p => (coded p.1, coded p.2)

/-- The translation preserves the answer. -/
theorem translate (hE : ∀ a, a ∈ E) (hR : ∀ p ∈ R, p.1 ≠ [] ∧ p.2 ≠ [])
    (w : List A) : Reach R w z ↔ Solvable (translation E R z w) := by
  rw [translation, ← binary]
  exact ⟨fun h => forth' (forth hE h), fun h => back hR (back' hR h)⟩

/-- The tiles can be computed from the word: the rules and `z` are fixed. -/
theorem translation_computable [Finite A] : Computable (translation E R z) := by
  have fl {X Y : Type} [Primcodable X] [Primcodable Y] [Finite X] (f : X → List Y) :
      Primrec fun u : List X => u.flatMap f :=
    Primrec.list_flatMap Primrec.id ((Primrec.dom_finite f).comp Primrec.snd).to₂
  have hw : Primrec fun w : List A => (first w).2 :=
    Primrec.list_cons.comp (Primrec.const dol) (Primrec.list_append.comp
      ((fl fun a => [lt a]).of_eq fun w => by
        rw [emb, List.map_eq_flatMap])
      (Primrec.const [bar]))
  have hr : Primrec fun w : List A => rho (first w).2 := (fl _).comp hw
  have h1 : Primrec fun w : List A => coded (special w).2 :=
    (fl code).comp (Primrec.list_cons.comp (Primrec.const bar) hr)
  have h2 : Primrec fun w : List A => coded (rho (first w).2) := (fl code).comp hr
  have h : Primrec fun w : List A =>
      (coded (lam [(dol : B A)]), coded (special w).2) :: (coded (final (A := A)).1, coded (final (A := A)).2) ::
      (coded (lam [(dol : B A)]), coded (rho (first w).2)) ::
      ((last z :: mid E R).map star).map fun p => (coded p.1, coded p.2) :=
    Primrec.list_cons.comp ((Primrec.const _).pair h1) (Primrec.list_cons.comp (Primrec.const _)
      (Primrec.list_cons.comp ((Primrec.const _).pair h2) (Primrec.const _)))
  exact h.to_comp

/-- logic.diagonal.post.proof. No algorithm decides for every correspondence problem over `{0,1}`
whether it has a solution. -/
theorem cert : ¬ ComputablePred fun P : Tiles Bool => Solvable P := by
  obtain ⟨A, _, _, R, z, hz, hR, h⟩ := Rewriting.cert
  refine fun d => h (pull (translation Finset.univ.toList R z)
    (translation_computable _ R z) (fun w => ?_) d)
  rw [← translate _ R z (by simp) hR w]
  refine ⟨And.right, fun r => ⟨?_, r⟩⟩
  -- the empty word does not lead to the nonempty word `z`
  rintro rfl
  rcases Relation.ReflTransGen.cases_head r with r | ⟨x, ⟨u, v, p, q, m, e, -⟩, -⟩
  · exact hz r.symm
  · simp only [List.nil_eq, List.append_eq_nil_iff] at e
    exact (hR _ m).1 e.1.2

end Arche.Lessons.MachinesAndEquations.Post
