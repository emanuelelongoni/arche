import Arche.Lessons.Braids.Combing
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Sym.Sym2

namespace Arche.Lessons.Braids.FalseGenerators

variable {n : ℕ}

/-- The free abelian group on the pairs of strands, written multiplicatively. A pair is an element
of `Sym2 (Fin n)`, so `m_{ij} = m_{ji}` holds by definition. -/
abbrev M (n : ℕ) : Type := Multiplicative (Sym2 (Fin n) →₀ ℤ)

/-- The basis element `m_{ij}`. -/
noncomputable def m (i j : Fin n) : Sym2 (Fin n) →₀ ℤ := Finsupp.single s(i, j) 1

/-- A permutation of the strands permutes the pairs. -/
def pairs (s : Equiv.Perm (Fin n)) : Sym2 (Fin n) ≃ Sym2 (Fin n) where
  toFun := Sym2.map s
  invFun := Sym2.map s.symm
  left_inv z := by induction z using Sym2.ind; simp
  right_inv z := by induction z using Sym2.ind; simp

/-- The symmetric group permutes the indices. -/
noncomputable def permute (n : ℕ) : Equiv.Perm (Fin n) →* MulAut (M n) where
  toFun s := AddEquiv.toMultiplicative (Finsupp.domCongr (pairs s))
  map_one' := by
    ext x : 1
    change Multiplicative.ofAdd (Finsupp.equivMapDomain _ x.toAdd) = x
    have : pairs (1 : Equiv.Perm (Fin n)) = Equiv.refl _ := by
      ext z; induction z using Sym2.ind; rfl
    rw [this, Finsupp.equivMapDomain_refl]; rfl
  map_mul' s t := by
    ext x : 1
    change Multiplicative.ofAdd (Finsupp.equivMapDomain _ x.toAdd) =
      Multiplicative.ofAdd (Finsupp.equivMapDomain _ (Finsupp.equivMapDomain _ x.toAdd))
    rw [← Finsupp.equivMapDomain_trans]
    congr 2
    ext z; induction z using Sym2.ind; rfl

lemma permute_m (s : Equiv.Perm (Fin n)) (i j : Fin n) :
    permute n s (.ofAdd (m i j)) = .ofAdd (m (s i) (s j)) := by
  change Multiplicative.ofAdd (Finsupp.equivMapDomain _ (m i j)) = _
  rw [m, Finsupp.equivMapDomain_single]; rfl

/-- The semidirect product `M ⋊ S_n`, where `(m,s)(m',s') = (m + s(m'), s s')`. -/
abbrev G (n : ℕ) : Type := M n ⋊[permute n] Equiv.Perm (Fin n)

/-- The elements `g_i = (m_{i,i+1}, (i i+1))`. -/
noncomputable def gen (i : Fin (n - 1)) : G n := ⟨.ofAdd (m (lo i) (hi i)), s i⟩

lemma s_other (i : Fin (n - 1)) {x : Fin n} (h1 : x.val ≠ i) (h2 : x.val ≠ i + 1) : s i x = x :=
  Equiv.swap_apply_of_ne_of_ne (fun e => h1 (congrArg Fin.val e)) (fun e => h2 (congrArg Fin.val e))

/-- The homomorphism that counts for each pair of strands how often they cross. -/
noncomputable def count (n : ℕ) : Braid n →* G n :=
  lift gen
    (fun i j h => by
      refine SemidirectProduct.ext ?_ (s_far i j h)
      change Multiplicative.ofAdd (m _ _) * permute n (s i) (.ofAdd (m _ _)) =
        .ofAdd (m _ _) * permute n (s j) (.ofAdd (m _ _))
      rw [permute_m, permute_m, s_other i, s_other i, s_other j, s_other j, mul_comm] <;>
        simp <;> omega)
    (fun i j h => by
      refine SemidirectProduct.ext ?_ (s_near i j h)
      change Multiplicative.ofAdd (m _ _) * permute n (s i) (.ofAdd (m _ _)) *
          permute n (s i * s j) (.ofAdd (m _ _)) =
        .ofAdd (m _ _) * permute n (s j) (.ofAdd (m _ _)) *
          permute n (s j * s i) (.ofAdd (m _ _))
      have e : lo j = hi i := Fin.ext h.symm
      have a1 : s i (lo i) = hi i := Equiv.swap_apply_left _ _
      have a2 : s i (hi i) = lo i := Equiv.swap_apply_right _ _
      have a3 : s j (hi i) = hi j := by rw [← e]; exact Equiv.swap_apply_left _ _
      have a4 : s j (hi j) = hi i := by rw [← e]; exact Equiv.swap_apply_right _ _
      have a5 : s i (hi j) = hi j := s_other i (by simp; omega) (by simp; omega)
      have a6 : s j (lo i) = lo i := s_other j (by simp; omega) (by simp; omega)
      -- both first parts are the sum of the three elements `m`
      simp only [permute_m, Equiv.Perm.mul_apply, e, a1, a2, a3, a4, a5, a6]
      rw [mul_right_comm, mul_comm (Multiplicative.ofAdd (m (lo i) (hi i))), mul_right_comm])

@[simp] lemma count_σ (i : Fin (n - 1)) : count n (σ i) = gen i := lift_σ ..

lemma count_right (b : Braid n) : (count n b).right = p n b :=
  DFunLike.congr_fun (hom_ext (φ := SemidirectProduct.rightHom.comp (count n)) (ψ := p n)
    fun i => by simp [gen]) b

/-- The square of `σ_i` is mapped to `(2 m_{i,i+1}, 1)`. -/
lemma count_sq (i : Fin (n - 1)) :
    count n (σ i ^ 2) = ⟨.ofAdd (2 • m (lo i) (hi i)), 1⟩ := by
  rw [map_pow, count_σ, pow_two]
  refine SemidirectProduct.ext ?_ (Equiv.swap_mul_self _ _)
  change Multiplicative.ofAdd (m _ _) * permute n (s i) (.ofAdd (m _ _)) = _
  have a1 : s i (lo i) = hi i := Equiv.swap_apply_left _ _
  have a2 : s i (hi i) = lo i := Equiv.swap_apply_right _ _
  rw [permute_m, a1, a2, two_smul, ofAdd_add]
  congr 2
  rw [m, m, Sym2.eq_swap]

/-- The squares of different generators are different. -/
lemma sq_ne {i j : Fin (n - 1)} (h : i.val < j.val) : σ i ^ 2 ≠ σ j ^ 2 := by
  intro e
  have e := congrArg (fun b => (count n b).left.toAdd s(lo i, hi i)) e
  simp only [count_sq, toAdd_ofAdd] at e
  have ne : s(lo j, hi j) ≠ s(lo i, hi i) := by
    rw [Ne, Sym2.eq_iff]
    simp only [Fin.ext_iff, lo_val, hi_val]; omega
  simp [m, Finsupp.single_eq_of_ne' ne] at e

lemma same (i j : Fin (n - 1)) :
    p n (σ i ^ 2) = p n (σ j ^ 2) ∧ e (σ i ^ 2) = e (σ j ^ 2) := by
  have sq : ∀ i : Fin (n - 1), p n (σ i ^ 2) = 1 := fun i => by
    rw [map_pow, p_σ, pow_two]; exact Equiv.swap_mul_self _ _
  exact ⟨by rw [sq, sq], by simp⟩

/-- The claim for `n` strands. -/
def Claim (n : ℕ) : Prop := ∀ b c : Braid n, p n b = p n c → e b = e c → b = c

/-- The claim holds for one strand, since `B_1` is trivial, and for two strands, since `B_2` is
generated by one element, on whose powers `e` is injective. -/
lemma claim_small (h : n ≤ 2) : Claim n := by
  by_cases h1 : n ≤ 1
  · have : IsEmpty (Fin (n - 1)) := ⟨fun i => by have := i.2; omega⟩
    have triv : ∀ b : Braid n, b = 1 := fun b => by
      induction b using braid_induction with
      | one => rfl
      | gen i => exact isEmptyElim i
      | inv i => exact isEmptyElim i
      | mul a b ha hb => rw [ha, hb, one_mul]
    exact fun b c _ _ => by rw [triv b, triv c]
  · obtain rfl : n = 2 := by omega
    have pow : ∀ b : Braid 2, ∃ k : ℤ, b = σ 0 ^ k := fun b => by
      induction b using braid_induction with
      | one => exact ⟨0, by simp⟩
      | gen i => obtain rfl : i = 0 := Fin.ext (by omega)
                 exact ⟨1, by simp⟩
      | inv i => obtain rfl : i = 0 := Fin.ext (by omega)
                 exact ⟨-1, by simp⟩
      | mul a b ha hb =>
        obtain ⟨k, rfl⟩ := ha; obtain ⟨l, rfl⟩ := hb
        exact ⟨k + l, by rw [zpow_add]⟩
    intro b c _ h
    obtain ⟨k, rfl⟩ := pow b; obtain ⟨l, rfl⟩ := pow c
    simp at h; rw [h]

/-- Even all numbers of crossings together do not determine a pure braid: a commutator in the free
group `U` of `grp.braids.combing` is counted as zero. -/
lemma linking (h : 3 ≤ n) : ∃ b ∈ pure n, b ≠ 1 ∧ count n b = 1 := by
  obtain ⟨-, ⟨f, hf⟩, -⟩ := Combing.combing n (by omega)
  let x : FreeGroup (Fin (n - 1)) := .of ⟨0, by omega⟩
  let y : FreeGroup (Fin (n - 1)) := .of ⟨1, by omega⟩
  have pur : ∀ k : Fin (n - 1), Combing.A n k ∈ pure n := fun k => by
    have sq : p n (Combing.g n k ^ 2) = 1 := by
      rw [Combing.g_val, map_pow, p_σ, s, pow_two, Equiv.swap_mul_self]
    rw [pure, MonoidHom.mem_ker]; simp [Combing.A, sq]
  have comm : ∀ a b : Braid n, a ∈ pure n → b ∈ pure n → count n (a * b) = count n (b * a) := by
    intro a b ha hb
    have ra : (count n a).right = 1 := (count_right a).trans ha
    have rb : (count n b).right = 1 := (count_right b).trans hb
    rw [map_mul, map_mul]
    refine SemidirectProduct.ext ?_ ?_
    · rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, ra, rb, map_one,
        MulAut.one_apply, MulAut.one_apply, mul_comm]
    · rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right, ra, rb]
  refine ⟨(f (x * y * (y * x)⁻¹) : Braid n), ?_, ?_, ?_⟩
  · have hx : (f x : Braid n) ∈ pure n := by rw [hf]; exact pur _
    have hy : (f y : Braid n) ∈ pure n := by rw [hf]; exact pur _
    simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv]
    exact mul_mem (mul_mem hx hy) (inv_mem (mul_mem hy hx))
  · intro e
    have e : f (x * y * (y * x)⁻¹) = 1 := Subtype.ext e
    rw [map_eq_one_iff f f.injective, mul_inv_eq_one] at e
    -- the generators of a free group do not commute
    have := congrArg FreeGroup.toWord e
    revert this
    simp only [x, y, FreeGroup.of, FreeGroup.mul_mk, FreeGroup.toWord_mk]
    simp [FreeGroup.reduce]
  · have hx : (f x : Braid n) ∈ pure n := by rw [hf]; exact pur _
    have hy : (f y : Braid n) ∈ pure n := by rw [hf]; exact pur _
    simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv]
    rw [← map_mul, ← map_mul, comm _ _ hx hy, mul_inv_cancel]

/-- `grp.braids.false-generators.witness`. -/
theorem falseGenerators :
    -- the example in `B_3`
    ((p 3 (σ 0 ^ 2) = 1 ∧ p 3 (σ 1 ^ 2) = 1 ∧ e (n := 3) (σ 0 ^ 2) = 2 ∧ e (n := 3) (σ 1 ^ 2) = 2 ∧
      (σ 0 ^ 2 : Braid 3) ≠ σ 1 ^ 2) ∧
      ¬ ∀ n, 1 ≤ n → Claim n) ∧
    -- what is true
    (Claim 1 ∧ Claim 2 ∧ ∀ n (h : 3 ≤ n), ¬ Claim n ∧
      p n (σ ⟨0, by omega⟩ ^ 2) = p n (σ ⟨1, by omega⟩ ^ 2) ∧
      e (n := n) (σ ⟨0, by omega⟩ ^ 2) = e (n := n) (σ ⟨1, by omega⟩ ^ 2) ∧
      (σ ⟨0, by omega⟩ ^ 2 : Braid n) ≠ σ ⟨1, by omega⟩ ^ 2) ∧
    -- the crossing numbers of all pairs together do not determine a pure braid
    ∀ n, 3 ≤ n → ∃ b ∈ pure n, b ≠ 1 ∧ count n b = 1 := by
  have sq : ∀ i : Fin (3 - 1), p 3 (σ i ^ 2) = 1 := fun i => by
    rw [map_pow, p_σ, pow_two]; exact Equiv.swap_mul_self _ _
  have big : ∀ n (h : 3 ≤ n), ¬ Claim n := fun n h c =>
    sq_ne (n := n) (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp)
      (c _ _ (same _ _).1 (same _ _).2)
  exact ⟨⟨⟨sq 0, sq 1, by simp, by simp, sq_ne (by simp)⟩, fun h => big 3 le_rfl (h 3 (by simp))⟩,
    ⟨claim_small (by simp), claim_small le_rfl, fun n h => ⟨big n h, (same _ _).1, (same _ _).2,
      sq_ne (by simp)⟩⟩, fun n h => linking h⟩

end Arche.Lessons.Braids.FalseGenerators
