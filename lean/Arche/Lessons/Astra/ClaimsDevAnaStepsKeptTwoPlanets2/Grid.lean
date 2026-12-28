import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaStepsKeptTwoPlanets2.Grid

open Function Equiv Equiv.Perm
noncomputable section

abbrev Pair := ℤ × ℤ

def first (x : Pair) : Pair := (x.1 + ⌊(x.2 : ℝ)/10⌋, x.2)
def second (x : Pair) : Pair := (⌊(x.1 : ℝ)/2⌋, x.2)
def third (x : Pair) : Pair := (x.1, x.2+x.1^2)
def fourth (x : Pair) : Pair := (2*x.1,x.2)

theorem which_permute :
    Bijective first ∧ ¬ Bijective second ∧ Bijective third ∧ ¬ Bijective fourth ∧
    second (0,0) = second (1,0) ∧ ∀ q p : ℤ, Odd q → (q,p) ∉ Set.range fourth := by
  have eq : second (0,0) = second (1,0) := by norm_num [second]
  have miss (q p : ℤ) (hq : Odd q) : (q,p) ∉ Set.range fourth := by
    rintro ⟨⟨u,v⟩,e⟩
    have h : 2*u = q := congrArg Prod.fst e
    obtain ⟨k,hk⟩ := hq
    omega
  refine ⟨?_, fun h => absurd (h.1 eq) (by decide), ?_, fun h => miss 1 0 odd_one (h.2 _), eq, miss⟩
  · apply bijective_iff_has_inverse.mpr
    exact ⟨fun y => (y.1 - ⌊(y.2 : ℝ)/10⌋, y.2), fun x => by simp [first], fun y => by simp [first]⟩
  · apply bijective_iff_has_inverse.mpr
    exact ⟨fun y => (y.1,y.2-y.1^2), fun x => by simp [third], fun y => by simp [third]⟩

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma four (f : Perm α) (x : α) (h : (f.cycleOf x).supportFinset.card = 4) :
    IsLeast {n : ℕ | 0 < n ∧ (f ^ n) x = x} 4 := by
  have hx : f x ≠ x := by
    intro e
    rw [(cycleOf_eq_one_iff f).mpr e] at h
    simp at h
  have iff' (n : ℕ) : (f ^ n) x = x ↔ n % 4 = 0 := by
    rw [← Nat.dvd_iff_mod_eq_zero]
    have t : (f ^ n) x = x ↔ (4 : ℤ) ∣ (n : ℤ) := by
      simpa [h] using (zpow_eq_zpow_on_iff f (m := (n:ℤ)) (n := 0) hx)
    exact_mod_cast t
  refine ⟨⟨by decide, (iff' 4).mpr rfl⟩, ?_⟩
  rintro n ⟨hn, he⟩
  have := (iff' n).mp he
  omega

theorem all_back (size : Fintype.card α = 12) :
    (∃ f : Perm α, f.cycleType = {3,4,5}) ∧
    ∀ f : Perm α, f.cycleType = {3,4,5} →
      (∃ x, (f.cycleOf x).supportFinset.card = 4) ∧
      (∀ x, (f.cycleOf x).supportFinset.card = 4 →
        IsLeast {n : ℕ | 0 < n ∧ (f ^ n) x = x} 4) ∧
      (∀ n : ℕ, (∀ x, (f ^ n) x = x) ↔ 3 ∣ n ∧ 4 ∣ n ∧ 5 ∣ n) ∧
      IsLeast {n : ℕ | 0 < n ∧ ∀ x, (f ^ n) x = x} 60 ∧
      ∀ y, {x | f x = y}.ncard = 1 := by
  refine ⟨(exists_with_cycleType_iff α).mpr ?_, fun f hf => ?_⟩
  · norm_num [size]
  have iff' (n : ℕ) : (∀ x, (f ^ n) x = x) ↔ 3 ∣ n ∧ 4 ∣ n ∧ 5 ∣ n := by
    have eq : (∀ x, (f ^ n) x = x) ↔ f ^ n = 1 :=
      ⟨fun h => Equiv.ext h, fun h x => by rw [h, one_apply]⟩
    rw [eq, ← orderOf_dvd_iff_pow_eq_one, ← lcm_cycleType, Multiset.lcm_dvd, hf]
    simp
  refine ⟨?_, four f, iff', ⟨⟨by decide, (iff' 60).mpr (by decide)⟩, ?_⟩, ?_⟩
  · have mem : 4 ∈ f.cycleType := by simp [hf]
    rw [cycleType_def, Multiset.mem_map] at mem
    obtain ⟨c, hc, he⟩ := mem
    have hc' : c ∈ f.cycleFactorsFinset := hc
    obtain ⟨x,hx⟩ := (mem_cycleFactorsFinset_iff.mp hc').1.nonempty_supportFinset
    exact ⟨x, by rw [← (eq_cycleOf_of_mem_cycleFactorsFinset_iff f c hc' x).mpr hx]; exact he⟩
  · rintro n ⟨hn, he⟩
    obtain ⟨u,v,w⟩ := (iff' n).mp he
    exact Nat.le_of_dvd hn ((show 60 = Nat.lcm 3 (Nat.lcm 4 5) by decide).symm ▸
      Nat.lcm_dvd u (Nat.lcm_dvd v w))
  · intro y
    apply Set.ncard_eq_one.mpr
    exact ⟨f.symm y, by ext x; simp [Equiv.eq_symm_apply]⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaStepsKeptTwoPlanets2.Grid
