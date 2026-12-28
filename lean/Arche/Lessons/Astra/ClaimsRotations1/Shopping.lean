import Arche.Lessons.Astra.ClaimsRotations1.Cheapest

namespace Arche.Lessons.Astra.ClaimsRotations1.Shopping
open Cheapest

/-- Sorting removes spurious distinctions between bills. The only possible
multi-border bill has no corners at all. -/
abbrev Ordered (l : List ℕ) := (2 :: l).Pairwise (· ≤ ·)
def cost (l : List ℕ) : ℚ := (l.map price).sum

@[simp] lemma nil : cost [] = 0 := rfl
@[simp] lemma cons (a : ℕ) (l : List ℕ) : cost (a::l) = price a + cost l := rfl

lemma peel {a : ℕ} {l : List ℕ} (h : Ordered (a::l)) : 2 ≤ a ∧ Ordered l := by
  simp only [Ordered, List.pairwise_cons, List.forall_mem_cons] at *
  exact ⟨h.1.1,h.1.2,h.2.2⟩

lemma half {a : ℕ} (h : 2 ≤ a) : 1/2 ≤ price a := by
  exact (show (1:ℚ)/2 = price 2 by decide +kernel).le.trans (mono (by decide) h)

lemma strict {a : ℕ} (h : 2 ≤ a) : price a < 1 :=
  sub_lt_self _ (one_div_pos.mpr (by exact_mod_cast (by omega : 0 < a)))

lemma minimal {a : ℕ} (h : 2 ≤ a) (e : price a ≤ 1/2) : a = 2 := by
  by_contra hh
  have := mono (a := 3) (by decide) (by omega : 3 ≤ a)
  exact (show (1:ℚ)/2 < price 3 by decide +kernel).not_ge (this.trans e)

lemma nonneg {l : List ℕ} (h : Ordered l) : 0 ≤ cost l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    obtain ⟨ha,ht⟩ := peel h
    rw [cons]
    linarith [half ha, ih ht]

lemma free {l : List ℕ} (h : Ordered l) (e : cost l ≤ 0) : l = [] := by
  cases l with
  | nil => rfl
  | cons a t =>
    rw [cons] at e
    linarith [half (peel h).1, nonneg (peel h).2]

lemma pair {a b : ℕ} {l : List ℕ} (h : Ordered (a::b::l)) (e : cost (a::b::l) ≤ 1) :
    a = 2 ∧ b = 2 ∧ l = [] := by
  obtain ⟨ha,hb'⟩ := peel h
  obtain ⟨hb,hl⟩ := peel hb'
  simp only [cons] at e
  have := nonneg hl
  exact ⟨minimal ha (by linarith [half hb]), minimal hb (by linarith [half ha]),
    free hl (by linarith [half ha, half hb])⟩

lemma one {l : List ℕ} (h : Ordered l) (e : cost l = 1) : l = [2,2] := by
  match l with
  | [] => simp at e
  | [a] => simp at e; exact absurd e (strict (peel h).1).ne
  | a::b::t =>
    obtain ⟨rfl,rfl,rfl⟩ := pair h e.le
    rfl

lemma two {l : List ℕ} (h : Ordered l) (e : cost l = 2) :
    l = [2,2,2,2] ∨ l = [3,3,3] ∨ l = [2,4,4] ∨ l = [2,3,6] := by
  match l with
  | [] => simp at e
  | [a] => simp at e; linarith [strict (peel h).1]
  | [a,b] => simp at e; linarith [strict (peel h).1, strict (peel (peel h).2).1]
  | [a,b,c] =>
    simp [Ordered, List.pairwise_cons] at h
    simp [← add_assoc] at e
    rcases small (p:=a) (q:=b) (r:=c) (by tauto) (by tauto) (by tauto)
      (by rw [e]; norm_num) with ⟨rfl,rfl⟩ | ⟨rfl,rfl,hc⟩ | ⟨rfl,rfl,hc⟩ | ⟨rfl,rfl,hc⟩
    · have h2 : 2 ≤ c := by tauto
      rw [show price 2 = 1/2 by decide +kernel] at e
      linarith [strict h2]
    · have h3 : 3 ≤ c := by tauto
      interval_cases c <;> first | decide +kernel | exact absurd e (by decide +kernel)
    · obtain rfl : c = 4 := le_antisymm hc (by tauto)
      simp
    · obtain rfl : c = 3 := le_antisymm hc (by tauto)
      simp
  | a::b::c::d::t =>
    obtain ⟨ha,hb'⟩ := peel h
    obtain ⟨hb,hc'⟩ := peel hb'
    have low : 1 ≤ cost (c::d::t) := by
      obtain ⟨hc,hd'⟩ := peel hc'
      obtain ⟨hd,ht⟩ := peel hd'
      rw [cons,cons]
      linarith [half hc,half hd, nonneg ht]
    rw [cons,cons] at e
    rw [minimal ha (by linarith [half hb]), minimal hb (by linarith [half ha]),
      one hc' (by linarith [half ha, half hb])]
    simp

lemma mixed {a : ℕ} {l : List ℕ} (ha : 2 ≤ a) (h : Ordered l)
    (e : price a + cost l / 2 = 1) :
    (a = 2 ∧ l = [2,2]) ∨ (a = 3 ∧ l = [3]) ∨ (a = 4 ∧ l = [2]) := by
  match l with
  | [] => simp at e; exact absurd e (strict ha).ne
  | b::c::t =>
    obtain ⟨rfl,rfl,rfl⟩ := pair h (by linarith [half ha])
    norm_num [cost,price] at e
    exact .inl ⟨minimal ha (by norm_num [price]; linarith),rfl⟩
  | [b] =>
    have hb := (peel h).1
    simp at e
    have a4 : a ≤ 4 := by
      by_contra! h5
      have := mono (a:=5) (by decide) h5
      linarith [half hb, show price 5 = 4/5 by decide +kernel]
    have a3 : 3 ≤ a := by
      by_contra! h2
      obtain rfl : a = 2 := by omega
      linarith [strict hb, show price 2 = 1/2 by decide +kernel]
    have b3 : b ≤ 3 := by
      by_contra! h4
      linarith [mono (a:=4) (by decide) h4, mono (a:=3) (by decide) a3,
        show price 3 = 2/3 by decide +kernel, show price 4 = 3/4 by decide +kernel]
    interval_cases a <;> interval_cases b <;> first | decide +kernel | exact absurd e (by decide +kernel)

structure Bill where
  borders : ℕ
  twists : ℕ
  handles : ℕ
  centres : List ℕ
  corners : List ℕ
  deriving DecidableEq

abbrev Valid (b : Bill) : Prop :=
  Ordered b.centres ∧ Ordered b.corners ∧
  (b.borders = 0 → b.corners = []) ∧ (b.handles = 0 ∨ b.twists = 0) ∧
  (b.borders:ℚ) + b.twists + 2*b.handles + cost b.centres + cost b.corners/2 = 2

def bills : List Bill := [
  ⟨0,0,0,[2,2,2,2],[]⟩, ⟨0,0,0,[3,3,3],[]⟩,
  ⟨0,0,0,[2,4,4],[]⟩, ⟨0,0,0,[2,3,6],[]⟩,
  ⟨0,0,1,[],[]⟩, ⟨0,1,0,[2,2],[]⟩, ⟨0,2,0,[],[]⟩,
  ⟨1,0,0,[],[2,2,2,2]⟩, ⟨1,0,0,[],[3,3,3]⟩,
  ⟨1,0,0,[],[2,4,4]⟩, ⟨1,0,0,[],[2,3,6]⟩,
  ⟨1,0,0,[2],[2,2]⟩, ⟨1,0,0,[3],[3]⟩,
  ⟨1,0,0,[4],[2]⟩, ⟨1,0,0,[2,2],[]⟩,
  ⟨2,0,0,[],[]⟩, ⟨1,1,0,[],[]⟩]

lemma complete (b : Bill) (h : Valid b) : b ∈ bills := by
  rcases b with ⟨b,t,g,u,v⟩
  rcases h with ⟨hu,hv,corner,_,e⟩
  dsimp only at hu hv corner e
  have n := nonneg hu
  have m := nonneg hv
  have lim : b + t + 2*g ≤ 2 := by
    exact_mod_cast (show (b:ℚ) + t + 2*g ≤ 2 by linarith)
  rcases (by omega : (b=0 ∧ t=0 ∧ g=0) ∨ (b=0 ∧ t=1 ∧ g=0) ∨
      (b=1 ∧ t=0 ∧ g=0) ∨ b+t+2*g=2) with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
        ⟨rfl,rfl,rfl⟩ | full
  · obtain rfl := corner rfl
    simp at e
    rcases two hu e with rfl|rfl|rfl|rfl <;> decide +kernel
  · obtain rfl := corner rfl
    simp at e
    rw [one hu (by linarith)]
    decide +kernel
  · simp at e
    match u with
    | [] =>
      rw [nil] at e
      rcases two hv (by linarith) with rfl|rfl|rfl|rfl <;> decide +kernel
    | [a] =>
      simp at e
      rcases mixed (peel hu).1 hv (by linarith) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        decide +kernel
    | a::a'::us =>
      obtain ⟨rfl,rfl,rfl⟩ := pair hu (by linarith)
      rw [free hv (by linarith [show cost [2,2] = 1 by decide +kernel])]
      decide +kernel
  · have eq : (b:ℚ) + t + 2*g = 2 := by exact_mod_cast full
    rw [free hu (by linarith), free hv (by linarith)]
    rcases (by omega : (b=0 ∧ t=0 ∧ g=1) ∨ (b=0 ∧ t=2 ∧ g=0) ∨
      (b=1 ∧ t=1 ∧ g=0) ∨ (b=2 ∧ t=0 ∧ g=0)) with
        ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel

theorem certificate : {b : Bill | Valid b}.ncard = 17 ∧ ∀ b : Bill, Valid b ↔ b ∈ bills := by
  have iff' : ∀ b : Bill, Valid b ↔ b ∈ bills := by
    have sound : ∀ b ∈ bills, Valid b := by decide +kernel
    exact fun b => ⟨complete b, sound b⟩
  refine ⟨?_,iff'⟩
  rw [show {b : Bill | Valid b} = (bills.toFinset : Set Bill) by ext; simp [iff'],
    Set.ncard_coe_finset]
  decide +kernel

end Arche.Lessons.Astra.ClaimsRotations1.Shopping
