import Arche.Lessons.FiniteLinear.Steinberg
import Arche.Lessons.FiniteLinear.Cuspidal

/-!
# The character table of the invertible two by two matrices over a finite field

`grp.finite-linear.table.proof`. `Irr` is the set of the irreducible complex characters. The
character `cus b θ` of `π_θ` is that of `Cuspidal.lean`.
-/
noncomputable section
namespace Arche.Lessons.FiniteLinear.Table
open Matrix Module Representation
open Arche.Lessons.Induction.Support hiding splitChars splitSimple splitTrace
open Arche.Lessons.FiniteLinear.Setting Arche.Lessons.FiniteLinear.Classes
open Arche.Lessons.FiniteLinear.Principal hiding inner
open Arche.Lessons.FiniteLinear.Steinberg
open Arche.Lessons.FiniteLinear.SupportB (decompose pr_mult)
open Arche.Lessons.FiniteLinear.Cuspidal (cus cus_tab cus_irr cus_eq count inc Reg no_fixed Tab)
open scoped Classical MatrixGroups
attribute [local instance 2000] Fintype.ofFinite

/-! ### The sum of the squares of all degrees -/

section Regular
variable {G : Type*} [Group G] [Finite G]

/-- The character of the regular representation, induced from the trivial subgroup. -/
lemma regular : (fun x : G => if x = 1 then (Nat.card G : ℂ) else 0) ∈ Chars ℂ G := by
  have h := chars_ind (⊥ : Subgroup G).subtype (chars_one (k := ℂ) (G := (⊥ : Subgroup G)))
  convert h using 1
  funext x
  rw [ind_subgroup]
  have m (g : G) : g * x * g⁻¹ ∈ (⊥ : Subgroup G) ↔ x = 1 := by
    rw [Subgroup.mem_bot, conj_eq_one_iff]
  by_cases h : x = 1
  · simp [h, Nat.card_eq_fintype_card]
  · simp [h]

/-- The sum of the squares of the degrees of all irreducible characters is the order. -/
lemma sum_squares : ∃ T : Finset (G → ℂ), (T : Set (G → ℂ)) = Irr ℂ G ∧
    ∑ χ ∈ T, χ 1 ^ 2 = (Nat.card G : ℂ) := by
  obtain ⟨n, s, hs, h⟩ := decompose (regular (G := G))
  have mult {χ : G → ℂ} (hχ : χ ∈ Irr ℂ G) :
      ((Finset.univ.filter fun i => s i = χ).card : ℂ) = χ 1 := by
    rw [← pr_mult hs hχ, ← h]
    simp [pr]
  refine ⟨Finset.univ.image s, ?_, ?_⟩
  · ext χ
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    refine ⟨fun ⟨i, e⟩ => e ▸ hs i, fun hχ => ?_⟩
    obtain ⟨d, hd, e⟩ := irr_one hχ
    have m := mult hχ
    rw [e, Nat.cast_inj] at m
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (m ▸ hd : 0 < _)
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  · have h1 := congrFun h 1
    simp only [ite_true, Finset.sum_apply] at h1
    rw [h1, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image s)
      (fun i _ => Finset.mem_image_of_mem s (Finset.mem_univ i))]
    refine Finset.sum_congr rfl fun χ hχ => ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hχ
    rw [Finset.sum_congr rfl (g := fun _ => s i 1)
      (fun j hj => by rw [(Finset.mem_filter.mp hj).2]), Finset.sum_const, nsmul_eq_mul,
      mult (hs i), sq]

end Regular

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite F] (b : Basis (Fin 2) F E)

/-- The four rows of the table: `α ∘ det`, `St_α`, `I(α, β)` with `α ≠ β`, and `π_θ` with
`θ ^ q ≠ θ`. -/
def Row : Fin 4 → Set (GL (Fin 2) F → ℂ)
  | 0 => Set.range fun α : Fˣ →* ℂˣ => (lin (dt α)).character
  | 1 => Set.range fun α : Fˣ →* ℂˣ => (StT α).character
  | 2 => Set.range fun p : Off (Fˣ →* ℂˣ) => (I p.1.1 p.1.2).character
  | 3 => letI := fin_E b; Set.range fun θ : Reg F E => cus b θ.1

/-- The degrees in the four rows. -/
def deg (F : Type*) : Fin 4 → ℕ := ![1, Nat.card F, Nat.card F + 1, Nat.card F - 1]

lemma row_deg {i : Fin 4} {χ : GL (Fin 2) F → ℂ} (h : χ ∈ Row b i) : χ 1 = deg F i := by
  have := fin_E b
  fin_cases i <;> obtain ⟨p, rfl⟩ := h
  · simp [deg]
  · exact (char_one _).trans (congrArg _ (StT_degree p))
  · exact (char_one _).trans (congrArg _ (degree _ _))
  · exact (cus_tab b p.1).one

/-- The values at `u₁`. -/
lemma row_uu {i : Fin 4} {χ : GL (Fin 2) F → ℂ} (h : χ ∈ Row b i) :
    χ (uu 1) = (![1, 0, 1, -1] : Fin 4 → ℂ) i := by
  have := fin_E b
  fin_cases i <;> obtain ⟨p, rfl⟩ := h
  · simp [dt_uu]
  · exact StT_uu p 1
  · simp [value_uu]
  · exact ((cus_tab b p.1).uu 1).trans (by simp)

lemma row_irr {i : Fin 4} {χ : GL (Fin 2) F → ℂ} (h : χ ∈ Row b i) : χ ∈ Irr ℂ (GL (Fin 2) F) := by
  have := fin_E b
  fin_cases i <;> obtain ⟨p, rfl⟩ := h
  · have := lin_irr (dt p); exact irr_mem _
  · have := StT_irr b p; exact irr_mem _
  · have := (principal b p.1.1 p.1.2 1 1).2.2.1 p.2; exact irr_mem _
  · exact cus_irr b p.2

/-- Step 1: characters from different rows are different. -/
lemma row_unique {i j : Fin 4} {χ : GL (Fin 2) F → ℂ} (hi : χ ∈ Row b i) (hj : χ ∈ Row b j) :
    i = j := by
  have h := (row_uu b hi).symm.trans (row_uu b hj)
  have d : deg F i = deg F j := by exact_mod_cast (row_deg b hi).symm.trans (row_deg b hj)
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso; norm_num at h; done)
    | (exfalso; simp [deg] at d)

/-- The numbers in the rows. -/
lemma row_card : (Row b 0).ncard = Nat.card F - 1 ∧ (Row b 1).ncard = Nat.card F - 1 ∧
    (Row b 2).ncard = (Nat.card F - 1) * (Nat.card F - 2) / 2 ∧
    (Row b 3).ncard = Nat.card F * (Nat.card F - 1) / 2 := by
  have := fin_E b
  have s := (steinberg b 1).2.2.2.2
  refine ⟨s.1, s.2, ?_, count b⟩
  rw [← (principal b 1 1 1 1).2.2.2.2.2.1]
  congr 1
  ext χ
  exact ⟨fun ⟨p, e⟩ => ⟨_, _, p.2, e⟩, fun ⟨α, β, h, e⟩ => ⟨⟨(α, β), h⟩, e⟩⟩

/-- Step 2: nothing is missing, because the squares of the degrees have the sum `|G|`. -/
lemma complete : ∃ T : Fin 4 → Finset (GL (Fin 2) F → ℂ), (∀ i, (T i : Set _) = Row b i) ∧
    (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧
    ((Finset.univ.biUnion T : Finset _) : Set (GL (Fin 2) F → ℂ)) = Irr ℂ (GL (Fin 2) F) := by
  obtain ⟨A, hA, sA⟩ := sum_squares (G := GL (Fin 2) F)
  have sub (i : Fin 4) : Row b i ⊆ A := fun χ h => by rw [hA]; exact row_irr b h
  have fin (i : Fin 4) : (Row b i).Finite := A.finite_toSet.subset (sub i)
  let T : Fin 4 → Finset (GL (Fin 2) F → ℂ) := fun i => (fin i).toFinset
  have hT (i : Fin 4) : (T i : Set _) = Row b i := (fin i).coe_toFinset
  have mem {i : Fin 4} {χ : GL (Fin 2) F → ℂ} : χ ∈ T i ↔ χ ∈ Row b i := (fin i).mem_toFinset
  have dis (i j : Fin 4) (ij : i ≠ j) : Disjoint (T i) (T j) :=
    Finset.disjoint_left.mpr fun χ h k => ij (row_unique b (mem.mp h) (mem.mp k))
  refine ⟨T, hT, dis, ?_⟩
  have TA : Finset.univ.biUnion T ⊆ A := fun χ h => by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
    exact sub i (mem.mp hi)
  -- the sum of the squares over the table
  have sT : ∑ χ ∈ Finset.univ.biUnion T, χ 1 ^ 2 = (Nat.card (GL (Fin 2) F) : ℂ) := by
    rw [Finset.sum_biUnion fun i _ j _ ij => dis i j ij]
    have row (i : Fin 4) : ∑ χ ∈ T i, χ 1 ^ 2 = (((Row b i).ncard * deg F i ^ 2 : ℕ) : ℂ) := by
      rw [Finset.sum_congr rfl fun χ h => by rw [row_deg b (mem.mp h)], Finset.sum_const, ← hT i,
        Set.ncard_coe_finset, nsmul_eq_mul]
      push_cast; rfl
    simp only [row, Fin.sum_univ_four]
    obtain ⟨c0, c1, c2, c3⟩ := row_card b
    obtain ⟨k, hk, k1, _, _, e3⟩ := nats (F := F)
    have t2 : 2 * (Row b 2).ncard = k * (k - 1) := by
      rw [c2, e3, hk]; exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self k)
    have t3 : 2 * (Row b 3).ncard = (k + 1) * k := by
      rw [c3, e3, hk]; exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self (k + 1))
    have t2 : (2 : ℂ) * (Row b 2).ncard = k * (k - 1) := by
      rw [← Nat.cast_one (R := ℂ), ← Nat.cast_sub k1]; exact_mod_cast t2
    have t3 : (2 : ℂ) * (Row b 3).ncard = (k + 1) * k := by exact_mod_cast t3
    rw [card_G', c0, c1]
    simp only [deg, hk, cons_val]
    push_cast
    linear_combination ((k : ℂ) + 2) ^ 2 / 2 * t2 + (k : ℂ) ^ 2 / 2 * t3
  rw [← hA, Finset.coe_inj]
  by_contra ne
  obtain ⟨χ, hχ, nχ⟩ := Finset.exists_of_ssubset (TA.ssubset_of_ne ne)
  have z : ∑ χ ∈ A \ Finset.univ.biUnion T, χ 1 ^ 2 = 0 := by
    have := Finset.sum_sdiff TA (f := fun χ => χ 1 ^ 2)
    rw [sA, sT] at this
    linear_combination this
  have ex (ψ : GL (Fin 2) F → ℂ) (h : ψ ∈ Irr ℂ (GL (Fin 2) F)) := irr_one h
  choose! d d1 hd using ex
  have irr {ψ} (h : ψ ∈ A \ Finset.univ.biUnion T) : ψ ∈ Irr ℂ (GL (Fin 2) F) := by
    rw [← hA]; exact (Finset.mem_sdiff.mp h).1
  rw [Finset.sum_congr rfl fun ψ h => by rw [hd ψ (irr h)]] at z
  have z : ∑ χ ∈ A \ Finset.univ.biUnion T, d χ ^ 2 = 0 := by exact_mod_cast z
  have mχ : χ ∈ A \ Finset.univ.biUnion T := Finset.mem_sdiff.mpr ⟨hχ, nχ⟩
  have := Finset.sum_eq_zero_iff.mp z χ mχ
  have := d1 χ (irr mχ)
  simp_all

/-! ### Step 3: cuspidal representations -/

section Cuspidal
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Only `0` is fixed by all elements of `U`. -/
def IsCuspidal (ρ : Representation ℂ (GL (Fin 2) F) V) : Prop :=
  ∀ v, (∀ u ∈ U F, ρ u v = v) → v = 0

/-- What occurs in the principal series contains, by Frobenius reciprocity, a character of `B` that
is trivial on `U`, and so a vector fixed by `U`. -/
lemma not_cuspidal (ρ : Representation ℂ (GL (Fin 2) F) V) {α β : Fˣ →* ℂˣ}
    (f : ρ.IntertwiningMap (I α β)) (hf : f ≠ 0) : ¬ IsCuspidal ρ := by
  intro cu
  have p : pr (I α β).character ρ.character ≠ 0 := by
    rw [pr_char]; exact_mod_cast (finrank_pos_iff_exists_ne_zero.mpr ⟨f, hf⟩).ne'
  have r2 := reciprocity (B F).subtype (lin (chB α β)).character ρ.character
    fun g x => char_conj _ x g
  have r3 : pr (fun x : B F => ρ.character ((B F).subtype x)) (lin (chB α β)).character =
      (finrank ℂ ((lin (chB α β)).IntertwiningMap (ρ.comp (B F).subtype)) : ℂ) :=
    pr_char (lin (chB α β)) (ρ.comp (B F).subtype)
  rw [I, coind_character, r2, pr_symm, r3, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero] at p
  obtain ⟨g, hg⟩ := finrank_pos_iff_exists_ne_zero.mp p
  apply hg
  have g1 : g 1 = 0 := by
    refine cu _ fun u hu => ?_
    obtain ⟨x, rfl⟩ := mem_U.mp hu
    have hB : uni x ∈ B F := by simp [mem_B]
    have t : chB α β (⟨uni x, hB⟩ : B F) = 1 := by
      rw [chB_apply, show diagB F (⟨uni x, hB⟩ : B F) = 1 by ext <;> simp [diagB]]; simp
    have := IntertwiningMap.isIntertwining _ _ g (⟨uni x, hB⟩ : B F) (1 : ℂ)
    rw [lin_apply, t] at this
    simpa using this.symm
  ext
  exact g1

include b in
/-- Every irreducible representation belongs to a row. -/
lemma row_of_irr (ρ : Representation ℂ (GL (Fin 2) F) V) [Representation.IsIrreducible ρ] :
    ∃ i, ρ.character ∈ Row b i := by
  obtain ⟨T, hT, _, h⟩ := complete b
  have m : ρ.character ∈ Irr ℂ (GL (Fin 2) F) := irr_mem ρ
  rw [← h] at m
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp m)
  exact ⟨i, by rw [← hT]; exact hi⟩

/-- The first two rows occur in `I(α, α)`, and the third consists of members of the series. -/
lemma occurs_of_row (ρ : Representation ℂ (GL (Fin 2) F) V) [Representation.IsIrreducible ρ]
    {i : Fin 4} (h3 : i ≠ 3) (hi : ρ.character ∈ Row b i) :
    ∃ (α β : Fˣ →* ℂˣ) (f : ρ.IntertwiningMap (I α β)), f ≠ 0 := by
  have s1 : pr ρ.character ρ.character = 1 := pr_self (irr_mem ρ)
  fin_cases i
  · obtain ⟨p, e⟩ := hi
    have e : (lin (dt p)).character = ρ.character := e
    refine ⟨p, p, exists_map _ _ ?_⟩
    rw [I_twist b, pr_add, e, s1, pr_char]
    rw [add_comm]; exact Nat.cast_add_one_ne_zero _
  · obtain ⟨p, e⟩ := hi
    have e : (StT p).character = ρ.character := e
    refine ⟨p, p, exists_map _ _ ?_⟩
    rw [I_twist b, pr_add, e, s1, pr_char]
    exact Nat.cast_add_one_ne_zero _
  · obtain ⟨p, e⟩ := hi
    have e : (I p.1.1 p.1.2).character = ρ.character := e
    refine ⟨p.1.1, p.1.2, exists_map _ _ ?_⟩
    rw [e, s1]; exact one_ne_zero
  · exact absurd rfl h3

/-- The `π_θ` are cuspidal. -/
lemma cuspidal_of_row (ρ : Representation ℂ (GL (Fin 2) F) V) (h : ρ.character ∈ Row b 3) :
    IsCuspidal ρ := by
  have := fin_E b
  obtain ⟨p, e⟩ := h
  have e : cus b p.1 = ρ.character := e
  exact no_fixed ρ (e ▸ cus_tab b p.1)

include b in
/-- Step 3. -/
lemma occurs_iff (ρ : Representation ℂ (GL (Fin 2) F) V) [Representation.IsIrreducible ρ] :
    (∃ (α β : Fˣ →* ℂˣ) (f : ρ.IntertwiningMap (I α β)), f ≠ 0) ↔ ¬ IsCuspidal ρ := by
  refine ⟨fun ⟨α, β, f, hf⟩ => not_cuspidal ρ f hf, fun nc => ?_⟩
  obtain ⟨i, hi⟩ := row_of_irr b ρ
  exact occurs_of_row b ρ (fun e => nc (cuspidal_of_row b ρ (e ▸ hi))) hi

end Cuspidal

/-- `grp.finite-linear.table.proof`, all parts of the statement. -/
theorem table :
    -- the irreducible characters are those of the four rows, each in exactly one row
    (∀ χ : GL (Fin 2) F → ℂ, χ ∈ Irr ℂ (GL (Fin 2) F) ↔ ∃ i, χ ∈ Row b i) ∧
    (∀ (χ : GL (Fin 2) F → ℂ) i j, χ ∈ Row b i → χ ∈ Row b j → i = j) ∧
    -- the values
    (∀ α : Fˣ →* ℂˣ,
      (∀ a, (lin (dt α)).character (sc a) = α (a ^ 2)) ∧
      (∀ a, (lin (dt α)).character (uu a) = α (a ^ 2)) ∧
      (∀ a c, a ≠ c → (lin (dt α)).character (dg a c) = α (a * c)) ∧
      ∀ z : Eˣ, Out F z → ∃ n : Fˣ, algebraMap F E n = (z : E) ^ (Nat.card F + 1) ∧
        (lin (dt α)).character (mz b z) = α n) ∧
    (∀ α : Fˣ →* ℂˣ,
      (∀ a, (StT α).character (sc a) = Nat.card F * α (a ^ 2)) ∧
      (∀ a, (StT α).character (uu a) = 0) ∧
      (∀ a c, a ≠ c → (StT α).character (dg a c) = α (a * c)) ∧
      ∀ z : Eˣ, Out F z → ∃ n : Fˣ, algebraMap F E n = (z : E) ^ (Nat.card F + 1) ∧
        (StT α).character (mz b z) = - α n) ∧
    (∀ α β : Fˣ →* ℂˣ, α ≠ β →
      (∀ a, (I α β).character (sc a) = (Nat.card F + 1) * (α a * β a)) ∧
      (∀ a, (I α β).character (uu a) = α a * β a) ∧
      (∀ a c, a ≠ c → (I α β).character (dg a c) = α a * β c + α c * β a) ∧
      ∀ z : Eˣ, Out F z → (I α β).character (mz b z) = 0) ∧
    (letI := fin_E b
      ∀ θ : Reg F E,
      (∀ a, cus b θ.1 (sc a) = (Nat.card F - 1) * θ.1 (inc F E a)) ∧
      (∀ a, cus b θ.1 (uu a) = - θ.1 (inc F E a)) ∧
      (∀ a c, a ≠ c → cus b θ.1 (dg a c) = 0) ∧
      ∀ z : Eˣ, Out F z → cus b θ.1 (mz b z) = - θ.1 z - θ.1 (z ^ Nat.card F)) ∧
    -- the only coincidences
    (∀ α γ : Fˣ →* ℂˣ, (lin (dt α)).character = (lin (dt γ)).character ↔ α = γ) ∧
    (∀ α γ : Fˣ →* ℂˣ, (StT α).character = (StT γ).character ↔ α = γ) ∧
    (∀ α β γ δ : Fˣ →* ℂˣ, (I α β).character = (I γ δ).character ↔
      (γ, δ) = (α, β) ∨ (γ, δ) = (β, α)) ∧
    (letI := fin_E b
      ∀ θ θ' : Reg F E, cus b θ.1 = cus b θ'.1 ↔ θ'.1 = θ.1 ∨ θ'.1 = θ.1 ^ Nat.card F) ∧
    -- the numbers and the degrees
    ((Row b 0).ncard = Nat.card F - 1 ∧ (Row b 1).ncard = Nat.card F - 1 ∧
      (Row b 2).ncard = (Nat.card F - 1) * (Nat.card F - 2) / 2 ∧
      (Row b 3).ncard = Nat.card F * (Nat.card F - 1) / 2) ∧
    ((∀ χ ∈ Row b 0, χ 1 = 1) ∧ (∀ χ ∈ Row b 1, χ 1 = Nat.card F) ∧
      (∀ χ ∈ Row b 2, χ 1 = Nat.card F + 1) ∧ ∀ χ ∈ Row b 3, χ 1 = Nat.card F - 1) ∧
    (Irr ℂ (GL (Fin 2) F)).ncard = Nat.card F ^ 2 - 1 ∧
    (Irr ℂ (GL (Fin 2) F)).ncard = Nat.card (ConjClasses (GL (Fin 2) F)) ∧
    -- cuspidal representations
    ∀ (n : ℕ) (ρ : Representation ℂ (GL (Fin 2) F) (Fin n → ℂ)),
      Representation.IsIrreducible ρ →
      ((∃ (α β : Fˣ →* ℂˣ) (f : ρ.IntertwiningMap (I α β)), f ≠ 0) ↔
        ¬ ∀ v, (∀ u ∈ U F, ρ u v = v) → v = 0) := by
  have := fin_E b
  obtain ⟨T, hT, dis, h⟩ := complete b
  obtain ⟨c0, c1, c2, c3⟩ := row_card b
  obtain ⟨k, hk, k1, e1, _, e3⟩ := nats (F := F)
  have total : (Irr ℂ (GL (Fin 2) F)).ncard = Nat.card F ^ 2 - 1 := by
    rw [← h, Set.ncard_coe_finset, Finset.card_biUnion fun i _ j _ ij => dis i j ij]
    simp only [← Set.ncard_coe_finset, hT, Fin.sum_univ_four, c0, c1, c2, c3]
    rw [e1, e3, hk]
    have t2 : 2 * (k * (k + 1 - 2) / 2) = k * (k - 1) :=
      Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self k)
    have t3 : 2 * ((k + 1) * k / 2) = (k + 1) * k :=
      Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self (k + 1))
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at t2
    nlinarith
  refine ⟨fun χ => ?_, fun χ i j => row_unique b, fun α => ⟨fun a => ?_, fun a => ?_,
    fun a c _ => ?_, fun z _ => ⟨GeneralLinearGroup.det (mz b z), mz_det b z, lin_char _ _⟩⟩,
    fun α => (steinberg b α).2.2.1.2.2, fun α β _ => (principal b α β 1 1).1,
    fun θ => ⟨(cus_tab b θ.1).sc, (cus_tab b θ.1).uu, fun a c => (cus_tab b θ.1).dg a c,
      fun z => (cus_tab b θ.1).mz z⟩,
    fun α γ => ⟨fun e => ?_, fun e => e ▸ rfl⟩, fun α γ => ⟨fun e => ?_, fun e => e ▸ rfl⟩,
    char_iff b, fun θ θ' => cus_eq b θ.2 θ'.2, ⟨c0, c1, c2, c3⟩,
    ⟨fun χ m => ?_, fun χ m => ?_, fun χ m => ?_, fun χ m => ?_⟩, total,
    total.trans (classes b).2.2.2.1.2.2.2.2.symm, fun n ρ hρ => occurs_iff b ρ⟩
  · rw [← h]
    constructor
    · intro m
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp m)
      exact ⟨i, by rw [← hT]; exact hi⟩
    · rintro ⟨i, hi⟩
      rw [← hT] at hi
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩)
  · rw [lin_char, dt_sc]
  · rw [lin_char, dt_uu]
  · rw [lin_char, dt_dg]
  · by_contra q
    have := lin_irr (dt α)
    exact ((steinberg b α).2.2.2.1 γ q).1.false (iso_of_char (lin (dt α)) (lin (dt γ)) e.symm).some
  · by_contra q
    have := StT_irr b α
    exact ((steinberg b α).2.2.2.1 γ q).2.false (iso_of_char (StT α) (StT γ) e.symm).some
  · rw [row_deg b m]; simp [deg]
  · rw [row_deg b m]; simp [deg]
  · rw [row_deg b m]; simp [deg]
  · rw [row_deg b m]
    simp only [deg, cons_val]
    rw [Nat.cast_sub Nat.card_pos, Nat.cast_one]

end Arche.Lessons.FiniteLinear.Table
