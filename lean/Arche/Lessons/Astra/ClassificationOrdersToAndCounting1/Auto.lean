import Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.AutoData
namespace Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Auto
open Tables AutoData

/- Each table comes with two or three generators, a word for each element,
a few pairs of words whose equality or inequality rules out impossible
generator images, and a byte per image tuple pointing into the proposed list.
The checker verifies these witnesses independently of their construction. -/
private inductive Word where
  | x | y | z | mul (u v : Word)
open Word

private def eval (m : ℕ → ℕ → ℕ) (a b c : ℕ) : Word → ℕ
  | x => a
  | y => b
  | z => c
  | mul u v => m (eval m a b c u) (eval m a b c v)

private structure Test where
  a : ℕ
  b : ℕ
  c : ℕ
  width : ℕ
  words : List Word
  tests : List (Word × Word)
  pointers : ℕ

private def data : ℕ → ℕ → Test
  | 8, 0 => ⟨1,2,4,8,
    [(mul x x), x, y, (mul y x), z, (mul z x), (mul z y), (mul z (mul y x))],
    [(x, y), (x, z), (y, z), (x, (mul x x)), (x, (mul x y)), (x, (mul x z)), (x, (mul y z))],
    0xa7a6a5a4000000a300a2a100a000009f9e00009d9c00009b9a000099980000970096950094000000939291900000000000000000000000008f8e8d8c000000000000000000008b00008a00898800870086008500840083000082008180007f007e007d007c0000007b7a7978000000000000000000000077007675007400730000720071700000000000000000006f6e00006d6c00006b00006a00696800006700666500640063620000616000000000000000000000005f5e00005d5c005b005a00590058005756000055540000000000000000000000535200005150004f004e004d004c004b4a0000494800000000000000000000004746000045440043000042004140003f00003e003d3c00003b3a00003938000000000000000000373635340000000033323130000000000000000000000000002f002e2d002c002b002a0029002800002700262500240023002200210020001f1e1d1c0000000000000000000000001b1a1918000000000000000000000000000017161514000000001312111000000f0e00000d0c00000b0a000009080000070605040000000003020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
  | 8, 1 => ⟨2,4,2,1,
    [(mul x x), (mul y y), x, (mul y (mul y x)), y, (mul y (mul y y)), (mul y x), (mul y (mul y (mul y x)))],
    [(x, (mul x (mul x x))), (x, (mul x (mul y y))), (x, (mul x x)), (x, (mul y y))],
    0x605020100000000070403000000000000000000000000000000000000000000⟩
  | 8, 2 => ⟨2,6,2,1,
    [(mul x x), (mul y y), x, (mul y (mul y x)), (mul x y), (mul y x), y, (mul x (mul y x))],
    [(x, (mul x (mul y y))), (x, (mul y (mul x y)))],
    0x70300000000000006020000000000000501000000000000040000000000000000000000000000000000000000000000⟩
  | 8, 3 => ⟨2,6,2,1,
    [(mul y (mul y x)), (mul x x), x, (mul y y), (mul y (mul y y)), (mul y x), y, (mul y (mul x x))],
    [(x, (mul x (mul y (mul y x)))), (x, (mul y y))],
    0x30200000000010000000000000000000000000000000000000000000000⟩
  | 8, 4 => ⟨2,4,2,1,
    [(mul x (mul x (mul x x))), (mul x x), x, (mul x (mul x x)), y, (mul y (mul x x)), (mul x y), (mul y x)],
    [((mul x y), (mul y x))],
    0x17161514000000001312111000000f0e00000d0c00000b0a0000090800000706050400000000030201000000000000000000000000000000000000000000⟩
  | 12, 0 => ⟨4,8,4,1,
    [(mul y (mul y (mul x x))), (mul y y), (mul x x), (mul x (mul x x)), x, (mul y (mul y x)), (mul y (mul y y)), (mul y (mul x x)), y, (mul y x), (mul y (mul y (mul y x))), (mul y (mul x (mul x x)))],
    [(x, (mul x (mul y (mul y (mul x x))))), (x, (mul x (mul x x))), (x, (mul y y)), (y, (mul x x)), (x, (mul x (mul y x)))],
    0xb00000a00000000000000090000080000000000000000000000000000000000000700000000000600000000050000000000040000000000000000000000000000000000000300000200000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
  | 12, 1 => ⟨1,6,1,1,
    [(mul x (mul x x)), x, (mul x x), (mul y y), (mul y (mul y x)), (mul y (mul y (mul x x))), y, (mul y x), (mul y (mul x x)), (mul y (mul y y)), (mul y (mul y (mul y x))), (mul y (mul y (mul y (mul x x))))],
    [((mul x (mul x x)), (mul y (mul y (mul y y)))), (x, (mul x (mul y y))), (x, (mul x x))],
    0x3000001000000000000000002000000000000000000000000000000000000000000⟩
  | 12, 2 => ⟨4,6,4,1,
    [(mul y y), (mul x (mul x (mul x x))), (mul x x), (mul x (mul x x)), x, (mul y (mul x y)), y, (mul y (mul x x)), (mul x (mul x y)), (mul y (mul x (mul x x))), (mul x y), (mul y x)],
    [((mul x (mul x y)), (mul y (mul x x))), (x, (mul x (mul x (mul x x))))],
    0xb0a09080706000000000000050403020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
  | 12, 3 => ⟨1,6,1,1,
    [(mul x (mul x x)), x, (mul x x), (mul y y), (mul y (mul y x)), (mul y (mul x y)), y, (mul x y), (mul y x), (mul y (mul y y)), (mul y (mul y (mul x y))), (mul y (mul y (mul y x)))],
    [((mul x y), (mul y (mul x x))), (x, (mul x x))],
    0xb0a09080706000000000000050403020100000000000000000000000000000000000000⟩
  | 12, 4 => ⟨4,9,4,1,
    [(mul x (mul x x)), (mul y x), (mul x y), (mul x (mul y (mul y x))), x, (mul y (mul x x)), (mul y y), (mul x (mul x y)), (mul x x), y, (mul y (mul y x)), (mul x (mul y y))],
    [((mul x x), (mul y (mul x y))), (x, (mul y y))],
    0x1615001700000000000000000014121300000000000000000f00101100000000000000000e0d0c00000000000b00090a0000000000000000060700080000000000000000000305040000000000000000020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
  | _,_ => ⟨0,0,0,0,[],[],0⟩

private def check (n i : ℕ) (t : Test) (a b c : ℕ) : Bool :=
  let m := op n (table n i)
  let src := eval m t.a t.b t.c
  let dst := eval m a b c
  let j := ((a*n+b)*t.width+(if t.width = 1 then 0 else c))
  if t.tests.all (fun p => (src p.1 == src p.2) == (dst p.1 == dst p.2)) then
    match (autos n i)[(t.pointers >>> (8*j)) % 256]? with
    | none => false
    | some r => t.words.all (fun w => dst w == atIdx r (src w))
  else true

private def verified (n i : ℕ) (t : Test) : Prop :=
  t.a < n ∧ t.b < n ∧ t.c < n ∧ (t.width = n ∨ t.width = 1 ∧ t.c = t.a) ∧
  (∀ j : Fin n, t.words.any (fun w => eval (op n (table n i)) t.a t.b t.c w == j.val) = true) ∧
  ∀ a b : Fin n, ∀ c : Fin t.width,
    check n i t a.val b.val (if t.width = 1 then a.val else c.val) = true

instance (n i : ℕ) (t : Test) : Decidable (verified n i t) := by
  unfold verified
  infer_instance

set_option maxHeartbeats 1500000 in
private theorem verified_all (n i : ℕ) (h : (n = 8 ∨ n = 12) ∧ i < 5) :
    verified n i (data n i) := by
  rcases h with ⟨rfl|rfl,hi⟩ <;> interval_cases i <;> decide +kernel

private lemma read (n i : ℕ) (t : Test) (a b c : ℕ)
    (good : check n i t a b c = true)
    (relations : ∀ u v, eval (op n (table n i)) t.a t.b t.c u =
      eval (op n (table n i)) t.a t.b t.c v ↔
      eval (op n (table n i)) a b c u = eval (op n (table n i)) a b c v) :
    ∃ r ∈ autos n i, ∀ w ∈ t.words, eval (op n (table n i)) a b c w =
      atIdx r (eval (op n (table n i)) t.a t.b t.c w) := by
  simp only [check] at good
  split at good
  · split at good
    · contradiction
    · rename_i r hr
      refine ⟨r,List.mem_of_getElem? hr,fun w hw => ?_⟩
      exact eq_of_beq (List.all_eq_true.mp good w hw)
  · rename_i bad
    exfalso
    apply bad
    apply List.all_eq_true.mpr
    intro p _
    rw [beq_iff_eq, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    exact relations _ _

theorem complete {M : Type} [Group M] (n i : ℕ) (h : (n = 8 ∨ n = 12) ∧ i < 5)
    (e : M ≃ Fin n) (he : ∀ a b, (e (a*b)).val = op n (table n i) (e a).val (e b).val)
    (φ : MulAut M) : ∃ r ∈ autos n i, ∀ a, (e (φ a)).val = atIdx r (e a).val := by
  have vf := verified_all n i h
  generalize data n i = t at vf
  obtain ⟨ha,hb,hc,width,cover,valid⟩ := vf
  let A := e.symm ⟨t.a,ha⟩
  let B := e.symm ⟨t.b,hb⟩
  let C := e.symm ⟨t.c,hc⟩
  let a := e (φ A)
  let b := e (φ B)
  let c := e (φ C)
  have good : check n i t a.val b.val c.val = true := by
    by_cases one : t.width = 1
    · have eq : t.c = t.a := by rcases width with hw|hw <;> omega
      have ca : c = a := by
        unfold c a C A
        exact congrArg (fun j => e (φ (e.symm j))) (Fin.ext eq)
      rw [ca]
      simpa [one] using valid a b ⟨0,by omega⟩
    · have eq : t.width = n := width.resolve_right fun hw => one hw.1
      simpa [one] using valid a b ⟨c.val,eq.symm ▸ c.isLt⟩
  let src := eval (op n (table n i)) t.a t.b t.c
  let dst := eval (op n (table n i)) a.val b.val c.val
  have paired (w : Word) : ∃ g, (e g).val = src w ∧ (e (φ g)).val = dst w := by
    induction w with
    | x => exact ⟨A,by simp [A,src,eval],rfl⟩
    | y => exact ⟨B,by simp [B,src,eval],rfl⟩
    | z => exact ⟨C,by simp [C,src,eval],rfl⟩
    | mul u v iu iv =>
      obtain ⟨g,hg,kg⟩ := iu
      obtain ⟨l,hl,kl⟩ := iv
      exact ⟨g*l, by rw [he,hg,hl]; rfl, by rw [map_mul,he,kg,kl]; rfl⟩
  have respect (u v : Word) : src u = src v ↔ dst u = dst v := by
    obtain ⟨g,hg,kg⟩ := paired u
    obtain ⟨l,hl,kl⟩ := paired v
    rw [← hg,← hl,← kg,← kl,Fin.val_inj,Fin.val_inj,e.apply_eq_iff_eq,e.apply_eq_iff_eq,
      φ.injective.eq_iff]
  obtain ⟨r,hr,acts⟩ := read n i t a.val b.val c.val good respect
  refine ⟨r,hr,fun g => ?_⟩
  obtain ⟨w,hw,eq⟩ := List.any_eq_true.mp (cover (e g))
  obtain ⟨l,hl,kl⟩ := paired w
  have zl : l = g := e.injective (Fin.ext (hl.trans (eq_of_beq eq)))
  subst l
  rw [kl,hl]
  exact acts w hw

end Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Auto
