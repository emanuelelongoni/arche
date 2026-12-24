import Arche.Lessons.MachinesAndEquations.Post

/-! Two questions about context-free grammars, derived from tiles. -/
namespace Arche.Lessons.MachinesAndEquations.Grammars
open Shared

/-- A letter `inl a` or a variable `inr X`. Both kinds are numbered, so that a grammar is a finite
object that an algorithm can read. -/
abbrev Sym := ℕ ⊕ ℕ
abbrev Rules := List (ℕ × List Sym)
/-- The beginning and the finite list of rules. -/
abbrev Grammar := ℕ × Rules

/-- The language: a step replaces one variable by the right side of a rule. -/
def Lang (G : Grammar) (w : List ℕ) : Prop :=
  Reach (G.2.map fun r => ([Sum.inr r.1], r.2)) [.inr G.1] (w.map .inl)

/-- An ordered forest of derivation trees: `leaf a f` puts the letter `a` before `f`, and
`node X c f` puts before `f` a tree whose root carries `X` and whose children are `c`. -/
inductive Forest where
  | nil : Forest
  | leaf : ℕ → Forest → Forest
  | node : ℕ → Forest → Forest → Forest

namespace Forest
def roots : Forest → List Sym
  | nil => []
  | leaf a f => .inl a :: f.roots
  | node X _ f => .inr X :: f.roots

/-- The leaves from left to right. -/
def yield : Forest → List ℕ
  | nil => []
  | leaf a f => a :: f.yield
  | node _ c f => c.yield ++ f.yield

/-- At each node a rule is used. -/
def Valid (R : Rules) : Forest → Prop
  | nil => True
  | leaf _ f => f.Valid R
  | node X c f => (X, c.roots) ∈ R ∧ c.Valid R ∧ f.Valid R

def app : Forest → Forest → Forest
  | nil, g => g
  | leaf a f, g => leaf a (f.app g)
  | node X c f, g => node X c (f.app g)
end Forest
open Forest

/-- `f` is a derivation tree of `G` for the word `w`. -/
def IsTree (G : Grammar) (w : List ℕ) (f : Forest) : Prop :=
  f.roots = [.inr G.1] ∧ f.Valid G.2 ∧ f.yield = w

/-- Some word has two different derivation trees. -/
def Ambiguous (G : Grammar) : Prop := ∃ w f g, IsTree G w f ∧ IsTree G w g ∧ f ≠ g

lemma app_props {R : Rules} (f g : Forest) : (f.app g).roots = f.roots ++ g.roots ∧
    (f.app g).yield = f.yield ++ g.yield ∧ (f.Valid R → g.Valid R → (f.app g).Valid R) := by
  induction f with
  | nil => simp [app, roots, yield]
  | leaf a f ih => simpa [app, roots, yield, Valid] using ih
  | node X c f _ ih =>
    refine ⟨by simp [app, roots, ih], by simp [app, yield, ih], fun h k => ?_⟩
    exact ⟨h.1, h.2.1, ih.2.2 h.2.2 k⟩

lemma split {R : Rules} (f : Forest) (a b : List Sym) (h : f.roots = a ++ b) (v : f.Valid R) :
    ∃ g k : Forest, f = g.app k ∧ g.roots = a ∧ k.roots = b ∧ g.Valid R ∧ k.Valid R := by
  induction f generalizing a with
  | nil =>
    obtain ⟨rfl, rfl⟩ : a = [] ∧ b = [] := by simpa [roots] using h
    exact ⟨nil, nil, rfl, rfl, rfl, trivial, trivial⟩
  | leaf x f ih =>
    cases a with
    | nil => exact ⟨nil, _, rfl, rfl, h, trivial, v⟩
    | cons y a =>
      replace h : Sum.inl x = y ∧ f.roots = a ++ b := by simpa [roots] using h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨g, k, rfl, rfl, hk, vg, vk⟩ := ih a h v
      exact ⟨leaf x g, k, rfl, rfl, hk, vg, vk⟩
  | node X c f _ ih =>
    cases a with
    | nil => exact ⟨nil, _, rfl, rfl, h, trivial, v⟩
    | cons y a =>
      replace h : Sum.inr X = y ∧ f.roots = a ++ b := by simpa [roots] using h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨g, k, rfl, rfl, hk, vg, vk⟩ := ih a h v.2.2
      exact ⟨node X c g, k, rfl, rfl, hk, ⟨v.1, v.2.1, vg⟩, vk⟩

/-- A derivation tree shows the steps without their order. -/
lemma lang_iff (G : Grammar) (w : List ℕ) : Lang G w ↔ ∃ f, IsTree G w f := by
  constructor
  · intro h
    have key : ∀ a b, Reach (G.2.map fun r => ([Sum.inr r.1], r.2)) a b → b = w.map .inl →
        ∃ f : Forest, f.roots = a ∧ f.Valid G.2 ∧ f.yield = w := by
      intro a b h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl =>
        rintro rfl
        clear h
        induction w with
        | nil => exact ⟨nil, rfl, trivial, rfl⟩
        | cons x w ih =>
          obtain ⟨f, h, v, y⟩ := ih
          exact ⟨leaf x f, by simp [roots, h], v, by simp [yield, y]⟩
      | head s _ ih =>
        intro e
        obtain ⟨f, h, v, y⟩ := ih e
        obtain ⟨u, z, p, r, m, rfl, rfl⟩ := s
        obtain ⟨⟨X, α⟩, m', e⟩ := List.mem_map.mp m
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        obtain ⟨f, k, rfl, h', rfl, v, vk⟩ := split f _ _ h v
        obtain ⟨g, c, rfl, rfl, hc, vg, vc⟩ := split f _ _ h' v
        simp only at hc; subst hc
        refine ⟨(g.app (node X c nil)).app k, ?_, ?_, ?_⟩
        · simp [(app_props (R := G.2) _ _).1, roots]
        · exact (app_props _ _).2.2 ((app_props _ _).2.2 vg ⟨m', vc, trivial⟩) vk
        · simpa [(app_props (R := G.2) _ _).2.1, yield] using y
    exact key _ _ h rfl
  · rintro ⟨f, h, v, rfl⟩
    have key : ∀ f : Forest, f.Valid G.2 →
        Reach (G.2.map fun r => ([Sum.inr r.1], r.2)) f.roots (f.yield.map .inl) := by
      intro f v
      induction f with
      | nil => exact .refl
      | leaf a f ih => simpa [roots, yield] using (ih v).context [.inl a] []
      | node X c f ihc ihf =>
        have s := Step.mk (R := G.2.map fun r => ([Sum.inr r.1], r.2))
          (List.mem_map_of_mem v.1) [] f.roots
        have a := (ihc v.2.1).context [] f.roots
        have b := (ihf v.2.2).context (c.yield.map .inl) []
        simp only [List.append_nil, List.nil_append] at s a b
        have := (Relation.ReflTransGen.head s a).trans b
        simpa [roots, yield, Reach] using this
    have := key f v
    rwa [h] at this

/-! ### Step 1: a grammar for one row -/

/-- The letters 0, 1; the new letter `c_i` is the number `i + 2`. -/
def bits (u : List Bool) : List ℕ := u.map fun a => if a then 1 else 0

/-- The rules `X → uᵢ X cᵢ` and `X → uᵢ cᵢ`. -/
def rules (X : ℕ) (L : List (List Bool)) : Rules :=
  (List.range L.length).flatMap fun i =>
    [(X, (bits (L.getD i [])).map .inl ++ [.inr X, .inl (i + 2)]),
     (X, (bits (L.getD i [])).map .inl ++ [.inl (i + 2)])]

def lead (w : List ℕ) (f : Forest) : Forest := w.foldr leaf f

/-- The children of the root of the tree for the sequence `i :: s`. -/
def kids (X : ℕ) (L : List (List Bool)) : ℕ → List ℕ → Forest
  | i, [] => lead (bits (L.getD i [])) (leaf (i + 2) nil)
  | i, j :: s => lead (bits (L.getD i [])) (node X (kids X L j s) (leaf (i + 2) nil))

/-- The words `u_{i₁}⋯u_{i_m}`. -/
def row (L : List (List Bool)) (s : List ℕ) : List Bool := (s.map fun i => L.getD i []).flatten
/-- The letters `c_{i_m}⋯c_{i₁}`. -/
def marks (s : List ℕ) : List ℕ := s.reverse.map (· + 2)

lemma lead_props {R : Rules} (w : List ℕ) (f : Forest) :
    (lead w f).roots = w.map .inl ++ f.roots ∧ (lead w f).yield = w ++ f.yield ∧
    ((lead w f).Valid R ↔ f.Valid R) := by
  induction w with
  | nil => simp [lead]
  | cons a w ih => simpa [lead, roots, yield, Valid] using ih

lemma lead_inv (w : List ℕ) (r : List Sym) (f : Forest)
    (h : f.roots = w.map .inl ++ r) :
    ∃ g : Forest, f = lead w g ∧ g.roots = r ∧ sizeOf g ≤ sizeOf f := by
  induction w generalizing f with
  | nil => exact ⟨f, rfl, h, le_rfl⟩
  | cons a w ih =>
    cases f with
    | nil => simp [roots] at h
    | node X c f => simp [roots] at h
    | leaf b f =>
      replace h : b = a ∧ f.roots = w.map .inl ++ r := by simpa [roots] using h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨g, rfl, e, z⟩ := ih f h
      exact ⟨g, rfl, e, z.trans (by simp)⟩

lemma nil_of_roots {f : Forest} (h : f.roots = []) : f = nil := by
  cases f <;> simp_all [roots]

lemma mem_rules {X : ℕ} {L : List (List Bool)} {Y : ℕ} {α : List Sym} :
    (Y, α) ∈ rules X L ↔ Y = X ∧ ∃ i < L.length,
      α = (bits (L.getD i [])).map .inl ++ [.inr X, .inl (i + 2)] ∨
      α = (bits (L.getD i [])).map .inl ++ [.inl (i + 2)] := by
  simp only [rules, List.mem_flatMap, List.mem_range, List.mem_cons, Prod.mk.injEq,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨i, hi, ⟨h, k⟩ | ⟨h, k⟩⟩
    exacts [⟨h, i, hi, .inl k⟩, ⟨h, i, hi, .inr k⟩]
  · rintro ⟨h, i, hi, k | k⟩
    exacts [⟨i, hi, .inl ⟨h, k⟩⟩, ⟨i, hi, .inr ⟨h, k⟩⟩]

section
variable {R : Rules} {X : ℕ} {L : List (List Bool)}

lemma kids_valid (hR : rules X L ⊆ R) (s : List ℕ) (i : ℕ) (hi : i < L.length)
    (hs : ∀ j ∈ s, j < L.length) :
    (X, (kids X L i s).roots) ∈ R ∧ (kids X L i s).Valid R := by
  induction s generalizing i with
  | nil =>
    refine ⟨hR (mem_rules.mpr ⟨rfl, i, hi, .inr ?_⟩), ?_⟩
    · simp [kids, (lead_props (R := R) _ _).1, roots]
    · simp [kids, (lead_props _ _).2.2, Valid]
  | cons j s ih =>
    obtain ⟨a, b⟩ := ih j (hs j (by simp)) fun k hk => hs k (by simp [hk])
    refine ⟨hR (mem_rules.mpr ⟨rfl, i, hi, .inl ?_⟩), ?_⟩
    · simp [kids, (lead_props (R := R) _ _).1, roots]
    · simp [kids, (lead_props _ _).2.2, Valid, a, b]

lemma bits_append (u v : List Bool) : bits (u ++ v) = bits u ++ bits v := by simp [bits]

lemma kids_yield (s : List ℕ) (i : ℕ) :
    (kids X L i s).yield = bits (row L (i :: s)) ++ marks (i :: s) := by
  induction s generalizing i with
  | nil => simp [kids, (lead_props (R := []) _ _).2.1, yield, row, marks]
  | cons j s ih =>
    have e : row L (i :: j :: s) = L.getD i [] ++ row L (j :: s) := by simp [row]
    rw [kids, (lead_props (R := []) _ _).2.1, yield, ih, e, bits_append]
    simp [yield, marks]

/-- The rule used first is one with some `cᵢ`, and so on: the tree is one of the listed ones. -/
lemma kids_inv (hR : ∀ α, (X, α) ∈ R → (X, α) ∈ rules X L) (f : Forest)
    (h : (X, f.roots) ∈ R) (v : f.Valid R) :
    ∃ i s, (∀ j ∈ i :: s, j < L.length) ∧ f = kids X L i s := by
  induction hn : sizeOf f using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    obtain ⟨-, i, hi, h | h⟩ := mem_rules.mp (hR _ h)
    · obtain ⟨g, rfl, hg, z⟩ := lead_inv _ _ _ h
      have vg := (lead_props _ _).2.2.mp v
      cases g with
      | nil => simp [roots] at hg
      | leaf b f => simp [roots] at hg
      | node Y c g =>
        replace hg : Y = X ∧ g.roots = [.inl (i + 2)] := by simpa [roots] using hg
        obtain ⟨rfl, hg⟩ := hg
        cases g with
        | nil => simp [roots] at hg
        | node Y c g => simp [roots] at hg
        | leaf b g =>
          replace hg : b = i + 2 ∧ g.roots = [] := by simpa [roots] using hg
          obtain ⟨rfl, hg⟩ := hg
          obtain rfl := nil_of_roots hg
          obtain ⟨j, s, hj, rfl⟩ := ih (sizeOf c) (by
            rw [← hn]; refine lt_of_lt_of_le ?_ z; simp; omega) c vg.1 vg.2.1 rfl
          exact ⟨i, j :: s, by simpa [hi] using hj, rfl⟩
    · obtain ⟨g, rfl, hg, -⟩ := lead_inv _ _ _ h
      cases g with
      | nil => simp [roots] at hg
      | node Y c g => simp [roots] at hg
      | leaf b g =>
        replace hg : b = i + 2 ∧ g.roots = [] := by simpa [roots] using hg
        obtain ⟨rfl, hg⟩ := hg
        obtain rfl := nil_of_roots hg
        exact ⟨i, [], by simpa using hi, rfl⟩
end

/-- The letters `c` at the end determine the sequence, and what is left is the row. -/
lemma marks_inj {u v : List Bool} {s t : List ℕ} (h : bits u ++ marks s = bits v ++ marks t) :
    s = t ∧ u = v := by
  have f (u : List Bool) (s : List ℕ) : (bits u ++ marks s).filter (2 ≤ ·) = marks s := by
    rw [List.filter_append, List.filter_eq_nil_iff.mpr, List.filter_eq_self.mpr, List.nil_append]
    · simp [marks]
    · intro a ha
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
      cases b <;> simp
  have e := congrArg (List.filter (2 ≤ ·)) h
  rw [f, f] at e
  have hs : s = t := by
    have := List.map_injective_iff.mpr (add_left_injective 2) e
    exact List.reverse_injective this
  subst hs
  exact ⟨rfl, List.map_injective_iff.mpr (by decide) (List.append_cancel_right h)⟩

lemma row_map (P : Tiles Bool) (s : List (Fin P.length)) :
    row (P.map Prod.fst) (s.map Fin.val) = upper P s ∧
    row (P.map Prod.snd) (s.map Fin.val) = lower P s := by
  constructor <;> simp [row, upper, lower, Function.comp_def]

lemma solvable_nat (P : Tiles Bool) : Solvable P ↔ ∃ i s, (∀ j ∈ i :: s, j < P.length) ∧
    row (P.map Prod.fst) (i :: s) = row (P.map Prod.snd) (i :: s) := by
  constructor
  · rintro ⟨s, hs, e⟩
    rw [← (row_map P s).1, ← (row_map P s).2] at e
    cases s with
    | nil => exact absurd rfl hs
    | cons i s => exact ⟨i, s.map Fin.val, by simp, by simpa using e⟩
  · rintro ⟨i, s, h, e⟩
    let t : List (Fin P.length) := (i :: s).pmap Fin.mk h
    have ht : t.map Fin.val = i :: s := by simp [t, List.map_pmap]
    refine ⟨t, by simp [t], ?_⟩
    rw [← (row_map P t).1, ← (row_map P t).2, ht, e]

/-! ### Step 2: part (a) -/

/-- The language of the grammar for one row. -/
lemma one_row (X : ℕ) (L : List (List Bool)) (w : List ℕ) : Lang (X, rules X L) w ↔
    ∃ i s, (∀ j ∈ i :: s, j < L.length) ∧ w = bits (row L (i :: s)) ++ marks (i :: s) := by
  rw [lang_iff]
  constructor
  · rintro ⟨f, h, v, rfl⟩
    cases f with
    | nil => simp [roots] at h
    | leaf a f => simp [roots] at h
    | node Y c f =>
      replace h : Y = X ∧ f.roots = [] := by simpa [roots] using h
      obtain ⟨rfl, h⟩ := h
      obtain rfl := nil_of_roots h
      obtain ⟨i, s, hs, rfl⟩ := kids_inv (fun _ h => h) c v.1 v.2.1
      exact ⟨i, s, hs, by simp [yield, kids_yield]⟩
  · rintro ⟨i, s, hs, rfl⟩
    obtain ⟨a, b⟩ := kids_valid (R := rules X L) (fun _ h => h) s i (hs i (by simp))
      fun j hj => hs j (by simp [hj])
    exact ⟨node X (kids X L i s) nil, rfl, ⟨a, b, trivial⟩, by
      simp [yield, kids_yield]⟩

/-- Step 1, second claim: each word has only one derivation tree. -/
lemma one_tree (X : ℕ) (L : List (List Bool)) : ¬ Ambiguous (X, rules X L) := by
  rintro ⟨w, f, g, ⟨hf, vf, yf⟩, ⟨hg, vg, yg⟩, ne⟩
  have key (f : Forest) (h : f.roots = [.inr X]) (v : f.Valid (rules X L)) :
      ∃ i s, f = node X (kids X L i s) nil := by
    cases f with
    | nil => simp [roots] at h
    | leaf a f => simp [roots] at h
    | node Y c f =>
      replace h : Y = X ∧ f.roots = [] := by simpa [roots] using h
      obtain ⟨rfl, h⟩ := h
      obtain rfl := nil_of_roots h
      obtain ⟨i, s, -, rfl⟩ := kids_inv (fun _ h => h) c v.1 v.2.1
      exact ⟨i, s, rfl⟩
  obtain ⟨i, s, rfl⟩ := key f hf vf
  obtain ⟨j, t, rfl⟩ := key g hg vg
  rw [← yg] at yf
  simp only [yield, kids_yield, List.append_nil] at yf
  obtain ⟨rfl, rfl⟩ := List.cons.inj (marks_inj yf).1
  exact ne rfl

def pair (P : Tiles Bool) : Grammar × Grammar :=
  ((1, rules 1 (P.map Prod.fst)), (2, rules 2 (P.map Prod.snd)))

theorem translateA (P : Tiles Bool) :
    Solvable P ↔ ∃ w, Lang (pair P).1 w ∧ Lang (pair P).2 w := by
  simp only [pair, one_row, List.length_map]
  rw [solvable_nat]
  constructor
  · rintro ⟨i, s, hs, e⟩
    exact ⟨_, ⟨i, s, hs, rfl⟩, i, s, hs, by rw [e]⟩
  · rintro ⟨w, ⟨i, s, hs, rfl⟩, j, t, -, e⟩
    obtain ⟨h, k⟩ := marks_inj e
    exact ⟨i, s, hs, by rw [k, h]⟩

/-! ### Step 3: part (b) -/

def both (P : Tiles Bool) : Grammar :=
  (0, (0, [.inr 1]) :: (0, [.inr 2]) :: (rules 1 (P.map Prod.fst) ++ rules 2 (P.map Prod.snd)))

/-- The tree that begins with `S → X`, where `X` is `U` or `V`. -/
def big (X : ℕ) (L : List (List Bool)) (i : ℕ) (s : List ℕ) : Forest :=
  node 0 (node X (kids X L i s) nil) nil

lemma big_yield (X : ℕ) (L : List (List Bool)) (i : ℕ) (s : List ℕ) :
    (big X L i s).yield = bits (row L (i :: s)) ++ marks (i :: s) := by
  simp [big, yield, kids_yield]

lemma both_trees (P : Tiles Bool) (w : List ℕ) (f : Forest) (h : IsTree (both P) w f) :
    ∃ i s, (∀ j ∈ i :: s, j < P.length) ∧
      (f = big 1 (P.map Prod.fst) i s ∨ f = big 2 (P.map Prod.snd) i s) := by
  obtain ⟨h, v, -⟩ := h
  have r1 : ∀ α, (1, α) ∈ (both P).2 → (1, α) ∈ rules 1 (P.map Prod.fst) := by
    intro α h; simpa [both, mem_rules] using h
  have r2 : ∀ α, (2, α) ∈ (both P).2 → (2, α) ∈ rules 2 (P.map Prod.snd) := by
    intro α h; simpa [both, mem_rules] using h
  cases f with
  | nil => simp [roots] at h
  | leaf a f => simp [roots] at h
  | node Y c f =>
    replace h : Y = 0 ∧ f.roots = [] := by simpa [roots, both] using h
    obtain ⟨rfl, h⟩ := h
    obtain rfl := nil_of_roots h
    have m : c.roots = [.inr 1] ∨ c.roots = [.inr 2] := by
      simpa [both, mem_rules] using v.1
    have vc := v.2.1
    cases c with
    | nil => simp [roots] at m
    | leaf a c => simp [roots] at m
    | node Z d c =>
      obtain rfl : c = nil := nil_of_roots (by
        rcases m with m | m <;> · simp only [roots, List.cons.injEq] at m; exact m.2)
      rcases m with m | m
      · obtain rfl : Z = 1 := by simpa [roots] using m
        obtain ⟨i, s, hs, rfl⟩ := kids_inv r1 d vc.1 vc.2.1
        exact ⟨i, s, by simpa using hs, .inl rfl⟩
      · obtain rfl : Z = 2 := by simpa [roots] using m
        obtain ⟨i, s, hs, rfl⟩ := kids_inv r2 d vc.1 vc.2.1
        exact ⟨i, s, by simpa using hs, .inr rfl⟩

theorem translateB (P : Tiles Bool) : Solvable P ↔ Ambiguous (both P) := by
  rw [solvable_nat]
  constructor
  · rintro ⟨i, s, hs, e⟩
    have a := kids_valid (R := (both P).2) (X := 1) (L := P.map Prod.fst)
      (by intro x hx; simp [both, hx]) s i (by simpa using hs i (by simp))
      fun j hj => by simpa using hs j (by simp [hj])
    have b := kids_valid (R := (both P).2) (X := 2) (L := P.map Prod.snd)
      (by intro x hx; simp [both, hx]) s i (by simpa using hs i (by simp))
      fun j hj => by simpa using hs j (by simp [hj])
    refine ⟨_, big 1 (P.map Prod.fst) i s, big 2 (P.map Prod.snd) i s,
      ⟨rfl, ⟨by simp [both, roots], ⟨a.1, a.2, trivial⟩, trivial⟩, rfl⟩,
      ⟨rfl, ⟨by simp [both, roots], ⟨b.1, b.2, trivial⟩, trivial⟩, ?_⟩, by simp [big]⟩
    rw [big_yield, big_yield, e]
  · rintro ⟨w, f, g, hf, hg, ne⟩
    have y : f.yield = g.yield := hf.2.2.trans hg.2.2.symm
    obtain ⟨i, s, hs, rfl | rfl⟩ := both_trees P w f hf <;>
    obtain ⟨j, t, ht, rfl | rfl⟩ := both_trees P w g hg <;>
    · rw [big_yield, big_yield] at y
      obtain ⟨h, k⟩ := marks_inj y
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      first
      | exact absurd rfl ne
      | exact ⟨i, s, hs, k⟩
      | exact ⟨i, s, hs, k.symm⟩

/-! ### The grammars can be computed from the tiles -/

lemma rules_primrec (X : ℕ) : Primrec (rules X) := by
  have hb : Primrec bits := Primrec.list_map Primrec.id ((Primrec.dom_bool
    fun a => if a then 1 else 0).comp Primrec.snd).to₂
  have hw : Primrec fun p : List (List Bool) × ℕ =>
      (bits (p.1.getD p.2 [])).map (Sum.inl : ℕ → Sym) :=
    Primrec.list_map (hb.comp (Primrec.list_getD [])) (Primrec.sumInl.comp Primrec.snd).to₂
  have hi : Primrec fun p : List (List Bool) × ℕ => (Sum.inl (p.2 + 2) : Sym) :=
    Primrec.sumInl.comp (Primrec.succ.comp (Primrec.succ.comp Primrec.snd))
  refine Primrec.list_flatMap (Primrec.list_range.comp Primrec.list_length) ?_
  have h1 := Primrec.list_append.comp hw (Primrec.list_cons.comp (Primrec.const (.inr X))
    (Primrec.list_cons.comp hi (Primrec.const [])))
  have h2 := Primrec.list_append.comp hw (Primrec.list_cons.comp hi (Primrec.const []))
  exact Primrec.list_cons.comp ((Primrec.const X).pair h1)
    (Primrec.list_cons.comp ((Primrec.const X).pair h2) (Primrec.const []))

lemma fst_primrec : Primrec fun P : Tiles Bool => P.map Prod.fst :=
  Primrec.list_map Primrec.id (Primrec.fst.comp Primrec.snd).to₂
lemma snd_primrec : Primrec fun P : Tiles Bool => P.map Prod.snd :=
  Primrec.list_map Primrec.id (Primrec.snd.comp Primrec.snd).to₂

theorem pair_computable : Computable pair :=
  (((Primrec.const 1).pair ((rules_primrec 1).comp fst_primrec)).pair
    ((Primrec.const 2).pair ((rules_primrec 2).comp snd_primrec))).to_comp

theorem both_computable : Computable both :=
  ((Primrec.const 0).pair (Primrec.list_cons.comp (Primrec.const _) (Primrec.list_cons.comp
    (Primrec.const _) (Primrec.list_append.comp ((rules_primrec 1).comp fst_primrec)
      ((rules_primrec 2).comp snd_primrec))))).to_comp

/-- logic.diagonal.post-grammars.proof. No algorithm decides for every two context-free grammars
whether their languages have a common word, and none whether a grammar is ambiguous. -/
theorem cert :
    (¬ ComputablePred fun p : Grammar × Grammar => ∃ w, Lang p.1 w ∧ Lang p.2 w) ∧
    ¬ ComputablePred fun G : Grammar => Ambiguous G :=
  ⟨fun d => Post.cert (pull pair pair_computable translateA d),
    fun d => Post.cert (pull both both_computable translateB d)⟩

end Arche.Lessons.MachinesAndEquations.Grammars
