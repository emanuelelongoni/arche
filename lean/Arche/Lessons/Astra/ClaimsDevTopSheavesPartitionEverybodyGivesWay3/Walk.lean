import Arche.Lessons.Astra.ClaimsDevTopSheavesPartitionEverybodyGivesWay3.Glue
import Arche.Lessons.Astra.ClaimsDevTopSheavesPartitionEverybodyGivesWay3.Weights

namespace Arche.Lessons.Astra.ClaimsDevTopSheavesPartitionEverybodyGivesWay3.Walk
open TopologicalSpace
open scoped unitInterval

abbrev Circle := AddCircle (2 : ℝ)
abbrev Turn := AddCircle (1 : ℝ)
abbrev Table := Fin 3 → Fin 3 → ℤ

lemma mod_eq (a b : ℝ) : (a : Turn) = b ↔ ∃ n : ℤ, a - b = n := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp [zsmul_eq_mul, eq_comm]

def Circuit (U : Fin 3 → Opens Circle) (p : Fin 3 → I → Circle) : Prop :=
  (∀ i, Continuous (p i)) ∧ (∀ i t, p i t ∈ U i) ∧
  p 0 1 = p 1 0 ∧ p 1 1 = p 2 0 ∧ p 2 1 = p 0 0

def Lift (h : Circle → Turn) (p : Fin 3 → I → Circle) (l : Fin 3 → I → ℝ) : Prop :=
  (∀ i, Continuous (l i)) ∧ (∀ i t, (l i t : Turn) = h (p i t)) ∧
  l 0 1 = l 1 0 ∧ l 1 1 = l 2 0

theorem exists_circuit (U : Fin 3 → Opens Circle)
    (arcs : ∀ i, IsPathConnected (U i : Set Circle))
    (meet : ∀ i j, ∃ x, x ∈ U i ∧ x ∈ U j) :
    ∃ p, Circuit U p := by
  obtain ⟨a,a2,a0⟩ := meet 2 0
  obtain ⟨b,b0,b1⟩ := meet 0 1
  obtain ⟨c,c1,c2⟩ := meet 1 2
  have u := (arcs 0).joinedIn a a0 b b0
  have v := (arcs 1).joinedIn b b1 c c1
  have w := (arcs 2).joinedIn c c2 a a2
  refine ⟨![⇑u.somePath, ⇑v.somePath, ⇑w.somePath], ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact u.somePath.continuous
    · exact v.somePath.continuous
    · exact w.somePath.continuous
  · intro i
    fin_cases i
    · exact u.somePath_mem
    · exact v.somePath_mem
    · exact w.somePath_mem
  all_goals simp

lemma fixed {a b : I → ℝ} (ha : Continuous a) (hb : Continuous b)
    (eq : ∀ t, (a t : Turn) = b t) : a 1 - b 1 = a 0 - b 0 := by
  choose m hm using fun t => (mod_eq _ _).mp (eq t)
  have cm : IsLocallyConstant m := by
    refine (IsLocallyConstant.iff_continuous _).2
      (Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 ?_)
    exact (ha.sub hb).congr hm
  rw [hm, hm, cm.apply_eq_of_preconnectedSpace 1 0]

theorem around {U : Fin 3 → Opens Circle} {f : Table} {g : Fin 3 → Circle → ℝ}
    {h : Circle → Turn}
    (hg : ∀ i, Continuous (g i))
    (dif : ∀ i j x, x ∈ U i → x ∈ U j → g j x - g i x = (f i j : ℝ))
    (hh : ∀ i x, x ∈ U i → h x = (g i x : Turn))
    (p : Fin 3 → I → Circle) (hp : Circuit U p) :
    (∃ l, Lift h p l) ∧ ∀ l, Lift h p l →
      l 2 1 - l 0 0 = ((f 0 2 - f 0 1 - f 1 2 : ℤ) : ℝ) := by
  obtain ⟨cp,mem,e01,e12,e20⟩ := hp
  have d01 := dif 0 1 _ (mem 0 1) (e01.symm ▸ mem 1 0)
  have d12 := dif 1 2 _ (mem 1 1) (e12.symm ▸ mem 2 0)
  have d02 := dif 0 2 _ (mem 0 0) (e20 ▸ mem 2 1)
  constructor
  · let s : Fin 3 → ℤ := ![0, f 0 1, f 0 1 + f 1 2]
    refine ⟨fun i t => g i (p i t) - s i, fun i =>
      ((hg i).comp (cp i)).sub continuous_const, fun i t => ?_, ?_, ?_⟩
    · rw [hh i _ (mem i t)]
      exact (mod_eq _ _).mpr ⟨-s i, by push_cast; ring⟩
    · simp [s, ← e01]; linarith
    · simp [s, ← e12]; linarith
  · rintro l ⟨cl,hl,a,b⟩
    have off (i) := fixed (cl i) ((hg i).comp (cp i))
      (fun t => (hl i t).trans (hh i _ (mem i t)))
    simp only [Function.comp_apply] at off
    have A := off 0
    have B := off 1
    have C := off 2
    rw [← e01] at B
    rw [← e12,e20] at C
    push_cast
    linarith

open Weights

theorem exact_table (f : Table) (anti : ∀ i j, f i j = -f j i) :
    f 0 2 - f 0 1 - f 1 2 = 0 ↔ ∃ s : Fin 3 → ℤ, ∀ i j, f i j = s j - s i := by
  constructor
  · intro eq
    have diag (i) : f i i = 0 := by have := anti i i; omega
    refine ⟨f 0, fun i j => ?_⟩
    have := anti 1 0
    have a := anti 2 0
    have b := anti 2 1
    fin_cases i <;> fin_cases j <;> simp [diag] <;> omega
  · rintro ⟨s,hs⟩
    simp_rw [hs]
    ring

theorem certificate (U : Fin 3 → Opens Circle) (f : Table) (cover : ⨆ i, U i = ⊤)
    (arcs : ∀ i, IsPathConnected (U i : Set Circle))
    (meet : ∀ i j, ∃ x, x ∈ U i ∧ x ∈ U j)
    (no3 : ∀ x : Circle, ¬ ∀ i, x ∈ U i) (anti : ∀ i j, f i j = -f j i) :
    ∃ h : Circle → Turn, Continuous h ∧
      (∀ i x, x ∈ U i → h x = (avg U f i x : Turn)) ∧
      (∃ p, Circuit U p) ∧
      (∀ p, Circuit U p → (∃ l, Lift h p l) ∧ ∀ l, Lift h p l →
        l 2 1 - l 0 0 = ((f 0 2 - f 0 1 - f 1 2 : ℤ) : ℝ)) ∧
      ((∃ a : Circle → ℝ, Continuous a ∧ ∀ x, (a x : Turn) = h x) ↔
        f 0 2 - f 0 1 - f 1 2 = 0) ∧
      (f 0 2 - f 0 1 - f 1 2 = 0 ↔ ∃ s : Fin 3 → ℤ, ∀ i j, f i j = s j - s i) := by
  obtain ⟨cg,dif⟩ := averages U f cover no3 anti
  obtain ⟨h,ch,hh⟩ := Glue.glue U cover (fun i x => (avg U f i x : Turn))
    (fun i => (AddCircle.continuous_mk' 1).comp (cg i))
    (fun i j x hi hj => (mod_eq _ _).mpr ⟨f j i, dif j i x hj hi⟩)
  have circ := exists_circuit U arcs meet
  refine ⟨h,ch,hh,circ,around cg dif hh,?_,exact_table f anti⟩
  constructor
  · rintro ⟨a,ca,ha⟩
    obtain ⟨p,hp⟩ := circ
    have eq := (around cg dif hh p hp).2 (fun i => a ∘ p i)
      ⟨fun i => ca.comp (hp.1 i), fun i t => ha _, congrArg a hp.2.2.1,
        congrArg a hp.2.2.2.1⟩
    simp only [Function.comp_apply, hp.2.2.2.2, sub_self] at eq
    exact_mod_cast eq.symm
  · intro zero
    obtain ⟨s,hs⟩ := (exact_table f anti).mp zero
    have agree (i j x) (hi : x ∈ U i) (hj : x ∈ U j) :
        avg U f i x - s i = avg U f j x - s j := by
      have := dif i j x hi hj
      rw [hs, Int.cast_sub] at this
      linarith
    obtain ⟨a,ca,ha⟩ := Glue.glue U cover (fun i x => avg U f i x - s i)
      (fun i => (cg i).sub continuous_const) agree
    refine ⟨a,ca,fun x => ?_⟩
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show x ∈ ⨆ i, U i by rw [cover]; trivial)
    rw [ha i x hi, hh i x hi]
    exact (mod_eq _ _).mpr ⟨-s i, by push_cast; ring⟩

end Arche.Lessons.Astra.ClaimsDevTopSheavesPartitionEverybodyGivesWay3.Walk
