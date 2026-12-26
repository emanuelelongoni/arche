import Arche.Lessons.Next.N7Chains.Generate
import Arche.Lessons.Next.N7Chains.Powers
import Arche.Lessons.Permutations.AutByThreeCycles

namespace Arche.Lessons.Next.N7Chains.A5
open Finset Equiv Shared

/-! ## A table of `A₅`

The sixty even permutations are numbered `0, …, 59`, with `0` for the identity. A set of them is
the number whose binary digits mark its members. Everything taken from the table is checked by the
kernel. -/

abbrev G := alternatingGroup (Fin 5)

/-- Three binary digits for each value: permutation `i` maps `x` to the digits from `15 i + 3 x`. -/
def codes : ℕ :=
  0x8132a06588888d18c229c06260b88129c0ca81330231831311160b8842d070a0d4214644688 <<< 0 |||
  0x8816540e141a84305c4c188b11111a10b5086838540ca7014cc08c61464241c21a85a108519 <<< 300 |||
  0x5388170a0e10d40ca8c850266308c4c188b10b4234442146118d111831380a6604d085888b <<< 600

/-- Row `j` holds the numbers of the products `i * j`, six binary digits each. -/
def rows : List ℕ := [
  0xefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,
  0xeb9ef6e37d33d70cb1b6fbabaac9e9a259268a18de81f71b7586995575934943d140d30e2892c6207103140081,
  0xe7beb7db8cf5d31c32badbeab2ba27a649a586389f7a06dd71961a5955d251340f44c38d24b2871880c5101002,
  0xe35cbbd31eb7c39db3b299afa25bab92daa781d6a371989f62179b51139740d59331548f20508b101287009183,
  0xdf3c79d70ef6cbae34aa892e9e6b6c96fae97db6617588de6a281c4903163ce5543574d11c30491402c608a204,
  0xdb4c3acf2e78c7bdf5ae796da64bea9aeb2879c6226da8606637dd4cf35544c5d239651018400a0c224804b1c5,
  0xd72e31ef4df0eb3e769aca6896f92eaea9ed75a8198dc7d889b85e3944503573164d23d51422012c41c0283246,
  0xd30db2eb3e31e75ef796b9e992d9afaaca2e71879a89b81985d8df3533d13153974944161001822832012452c7,
  0xcf1df0e75db2ef4eb892aa279ae96db2ba6f6d97d885d79a8dc8a031240f3963555134570c11c02451822c4288,
  0xcb8d74c7bc3adf6cf9a66b25be8ae4ba7b6a6a075c6636227de6e144e50d5d04cc58f55208814404b00a1c60c9,
  0xc77cf5c39cbbdb8d3aa24aa6ba7b25b69beb65f6dd6216a37a072240c48e58f50d5515d30470c500908b18810a,
  0xc36d33cbac79e37d7b9e5ae4b69aa6be8bac61e71b6a266181f7633cd4cc55148e5d059400610308a04920714b,
  0xbeeb638a15d654b289efae607de5134881c6e37dacaea4503c5103d74ce9a2775c6c2040cb1c2696469960e34c,
  0xbadbe18e25955c92cae7be9f7a04944c7188df6e2ab2b40f443144cf5d289e96dd701002c70ca49a565868c38d,
  0xb6fba286355758a24beb9ede81f4d2506207db8debaac3d14040c5d33d67a6871b740081c32c6592661a64d30e,
  0xb299a075a511388142e35ca37195d034b101ef4c6fa2559330a1c0eb7c2eae489f609183e76cedaa785e6d548f,
  0xae795e7184cf346100db4c226da55130a0c2eb3cada645d2389201e78c6faa686064b1c5ef7d6eb288df756510,
  0xaa891f6d94903070c1df3c6175858f389140e75c2e9e655434b182ef6cadb258de68a204eb8d2fae98a07174d1,
  0xa66b1a81d44e502205cb8d5c66335740404bd31ee5be84cc580287c3adeb92e6227c60c9db3e67b6a79b84f552,
  0xa24a997db40c4811c3c77cdd6213963c5009d70e66ba750d5422c6cbbdac96d6a378810ae34ea9beb81c8915d3,
  0x9e5ad879c3cd4c0184c36d1b6a231544308acf2ea4b6948e5c1248c79e2a9af66180714bdf5ee8bac7dd8d0594,
  0x9aca5d6a0394445088d72e198dc40d5c12c4c7bd2896f3164c700adf0ea4bab7d8883246cf9daa9ed6e17923d5,
  0x96b9dc61e3533c4006d30d9a89b44c542283cbace992d397488049e31e66bea8198452c7d7bdeca2e7637d4416,
  0x92aa1b65f312403047cf1dd885d3ce580245c39d679ae35550608bdb2ee5b6c79a8c4288d3ae2ba6f722813457,
  0x8d72ef58aba226d85581423b4c7e9f1b9792b11178404deb0f6a8fa5d0b5701d280339db99a3b264dc65330918,
  0x8952ad5c9be12ee8d67931ba488e601fb7d4acf136443e2a177b109dc0346c2ce9075a1d95837068cca43b1999,
  0x85626e54bb632af8977d21f9506ede23a813a900f73c5dac138ad1a1b073740d670b4a5c91933160ec2637295a,
  0x81422c445a5d0a668e8d72f8404d5c07264dbd62bb4c7d2803194cba227a7c6deb0f0918b61579792daa3f39db,
  0x7d21ea403a1b06464c8562773c5cdd03160eb952f9506d670b098db632bb788dac13295abe25fa813e2b474a5c,
  0x7931ab3c49dc02560d8952b6443d1b0b068cb5727a488ce907290ebe12f9807e2a171999ba35bb7d4dec435a1d,
  0x74e166502b1a22981165007534bca3138717a0c1f1580ee52b4bd391f0f7609c2e1baae2a9b4b384fe67576b5e,
  0x70d1254c0ad81a778f6910b430ac220f66d5a4e2325c1ea4273b529a017864bc6f1f9aa1b1d5358d0ee85b7b9f,
  0x6cc0e4481a991e87d060f033389c611777569cd1b0542e662f5b9495e13668acad23bb23adc4f4891ea95f8be0,
  0x6910a93889a016c75470d1325c1e192f58d095303430ac6f1fba16ad81b0883ea4277b9f9de3f66d5ced4b9aa1,
  0x65006830791f0ea6d274e171580dd827384f9940b534bc2e1b99d5b1a2328c4ee52b6b5ea60478717d2f4faae2,
  0x60f02734695e12b7136cc0f0542d9a2b4891912073389cad23aa57a991f1845e662f8be0a1f437756d6e53bb23,
  0x5cb8cabd6889b95b612205131fb1ba7de4b9445b04e10ac3dcfdaa0a975c075034a276f368e98dc9994cc58c24,
  0x58984bb958cab57be21df4941b923b7a04fa403a85dcfb04d91e2b0686dd0330b59e973464c90ec5898dc1aca5,
  0x54a889b5784bbd6ba319e4d223a1f981f53b3c4ac3d91a85e10dec02771b0b4073a6877560d94cc1a90ec99c66,
  0x508805b11742a4e99a2e35d013807571937258abc7ed3a00d0cc6526e89f1ba0f7ae4630855b52e5ea8fd9bce7,
  0x4c6784acf7009cd9582a25510f60b46da3305c9b48e92a41cceca42ef8601f9178aa66718d6b94edfb10dddd68,
  0x4877c3a906c1a0c91926158f1770337583b154bb86e549c2d4dc262ad8de23b136b256b2897bd3ea0ad1e1cd29,
  0x442688a4e805994b1d11c3570722f86634354c094ad0cbc7c56ee81ab6220f027a92e7f778f9d5d9bb52ce1e6a,
  0x401647a0c7c3912a9b15d3960312776213f350298bd4db86c15e6722c6a31322bb96d7b6811a57e1cbd3d22eab,
  0x3c06069cd784953adc0db3150b02b66a2474481909cceb48c97ea91ea6611712f99af8387d0a16dddb94d63eec,
  0x385742994688b11a6005940d2f51328dc5f8307a00c5694aed3d2f0e47d82771b0bab8ba6d2a8fce19d5e5edad,
  0x344700953606acf9de09a44c2b40f089b576388a41c97909e92ced1668192f81f1bea879754b10d63a16edfdee,
  0x3036c1912647a90a1f0183ce27317185d5b73469c2c1598be54d6e12579a2b6232b6c8fb713ad1d22a57ea0e2f,
  0x2e35d62af26e8a156d508807ed37c6e92e5e16c4501380f7aea3f6742a41d5ca00d1bce73a6699372331964630,
  0x2a255726d2ef8635ae4c6788e92807e54edf12b3d10f6178aac4377009c2d1ba41cddd6836561a3303b2926671,
  0x2615952ee2ad8e25ef4877c6e54788ed3ea00ea40f177136b2b4786c1a00cdd9c2d5cd293246583b13709a56b2,
  0x22051116c0a975a3a65cb8c4e10701d4dc992af5931fb034a25331889b86e9fac3dd8c2456d85e4b93f6aa76f3,
  0x1df4900ea0686d9324589845dcf740ccec582ee5541b90b59e63708cab48edeb04d9aca55ef8a04fa478ae9734,
  0x19e4cf12b02771836554a883d916c2d0cc1a26d5d223a073a643b284bbc7e60a85e19c665ae8df53b437b28775,
  0x15d3940a622c6a046940164bd4d8c4c97e1c1e83160312bb96f4f47c3909dd8b86c22eab4aa6e13f35799ed7b6,
  0x11c3530251ab61e3e744268ad0c883c15d9b22939707227a92d4b380598be19bc7c61e6a52c7634355bba2e7f7,
  0xdb3120641ea65f4283c0609cce845c56ddd1a73550b02f99ae53578494ad9ab48ca3eec4eb7224745faa6f838,
  0x9a44e22916681d52c344701c9764be10d630254cc2b41f1be85bb606ac3c22909e9fdee3e779b5764b3b6a879,
  0x5940c1e80e47db4aa385740c56609dcfce10a650d2f51b0ba7579688b04ca394aededad46981c5f84f4beb8ba,
  0x183cd1a712579c4eb3036c2c1568ad91d2206448e273232b695fa647a85c6198be60e2f4287dd5b7535bac8fb]

/-- The fifty-nine subgroups, each with the number of its elements. -/
def data : List (ℕ × ℕ) := [
  (0x1, 1), (0x9, 2), (0x101, 2), (0x801, 2), (0x1001, 2), (0x2001, 2), (0x4001, 2),
  (0x8000001, 2), (0x40000001, 2), (0x200000001, 2), (0x20000000001, 2), (0x80000000001, 2),
  (0x800000000001, 2), (0x20000000000001, 2), (0x80000000000001, 2), (0x800000000000001, 2),
  (0x7, 3), (0x51, 3), (0x221, 3), (0x481, 3), (0x1008001, 3), (0x2000080001, 3),
  (0x8010000001, 3), (0x2000000400001, 3), (0x8000020000001, 3), (0x10010000000001, 3),
  (0x909, 4), (0x80040002001, 4), (0x20020008000001, 4), (0x80000200004001, 4),
  (0x800800000001001, 4), (0x1200100010001, 5), (0x4040400100001, 5), (0x40004080800001, 5),
  (0x100400004040001, 5), (0x200001800020001, 5), (0x400100002200001, 5), (0x7007, 6),
  (0x9009009, 6), (0x248000481, 6), (0x22000084101, 6), (0x808210000801, 6), (0x8a0000000221, 6),
  (0x22000000402801, 6), (0x90090000000009, 6), (0x808000060000101, 6), (0x8a0000000000051, 6),
  (0x60084280801101, 10), (0x84060440101801, 10), (0x280801808022101, 10),
  (0x420900042204009, 10), (0x801280108014801, 10), (0x900420204042009, 10), (0xfff, 12),
  (0x8a05108a051, 12), (0x38038038000007, 12), (0x8a00022140c221, 12), (0x812812000481481, 12),
  (0xfffffffffffffff, 60)]

def act (i x : ℕ) : ℕ := (codes >>> (15 * i + 3 * x)) % 8
def times (i j : ℕ) : ℕ := ((rows.getD j 0) >>> (6 * i)) % 64

/-- The point that permutation `i` maps to `y`. -/
def back (i y : ℕ) : ℕ :=
  if act i 0 = y then 0 else if act i 1 = y then 1 else if act i 2 = y then 2 else
    if act i 3 = y then 3 else 4

def perm (i : Fin 60) : Perm (Fin 5) where
  toFun x := Fin.ofNat 5 (act i x)
  invFun y := Fin.ofNat 5 (back i y)
  left_inv := by revert i; decide +kernel
  right_inv := by revert i; decide +kernel

/-- The even permutation with the number `i`. -/
def el (i : Fin 60) : G := ⟨perm i, by
  have h : ∀ i, Perm.sign (perm i) = 1 := by decide +kernel
  exact Perm.mem_alternatingGroup.mpr (h i)⟩

lemma el_injective : Function.Injective el := by
  have h : ∀ i j : Fin 60, (∀ x, perm i x = perm j x) → i = j := by decide +kernel
  exact fun i j e => h i j fun x => DFunLike.congr_fun (congrArg Subtype.val e) x

lemma card_G : Nat.card G = 60 := by
  rw [nat_card_alternatingGroup]; simp [Nat.factorial]

lemma el_bijective : Function.Bijective el := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨el_injective, by rw [← Nat.card_eq_fintype_card (α := G), card_G]; simp⟩

lemma times_lt (i j : Fin 60) : times i j < 60 := by revert i j; decide +kernel

lemma el_mul (i j : Fin 60) : el ⟨times i j, times_lt i j⟩ = el i * el j := by
  have h : ∀ i j : Fin 60, ∀ x : Fin 5, act (times i j) x = act i (act j x) := by decide +kernel
  have small : ∀ i : Fin 60, ∀ x : Fin 5, act i x < 5 := by decide +kernel
  ext x
  change ((Fin.ofNat 5 (act (times i j) x) : Fin 5) : ℕ) =
    (Fin.ofNat 5 (act i (Fin.ofNat 5 (act j x) : Fin 5)) : Fin 5)
  have e : ((Fin.ofNat 5 (act j x) : Fin 5) : ℕ) = act j x := Nat.mod_eq_of_lt (small j x)
  rw [h, e]

lemma el_zero : el 0 = 1 := by
  have h : ∀ x, perm 0 x = x := by decide +kernel
  exact Subtype.ext (Equiv.ext h)

/-! ## The list of the subgroups is complete

The functions of this section are written for the kernel: plain recursion on numbers, and `strict`
to evaluate a number before it is used. -/

def strict {α : Type} (n : ℕ) (f : ℕ → α) : α := Nat.rec (f 0) (fun m _ => f m.succ) n

lemma strict_eq {α : Type} (n : ℕ) (f : ℕ → α) : strict n f = f n := by cases n <;> rfl

/-- The binary digit of `A` at the place `i`. -/
def bit (A i : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight A i) 1) 1

/-- The products of the members of `A` with an element, given by its row `R`. The members are
taken off from the largest one down. -/
def right (R f : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ acc => acc) (fun _ next A acc => cond (Nat.beq A 0) acc
    (strict (Nat.log2 A) fun i => strict (Nat.xor A (Nat.shiftLeft 1 i)) fun A' =>
      strict (Nat.lor acc (Nat.shiftLeft 1 (Nat.mod (Nat.shiftRight R (Nat.mul 6 i)) 64)))
        (next A'))) f

/-- A quick test that the numbers in `data` pass. -/
def hits : ℕ :=
  0x180418834000000040484124120000802d014920802c842c4400a0220083ac2

/-- Multiply a set again and again by one of its members, until it is a subgroup of the list
that is larger than `K`. -/
def grow (K f : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => false) (fun _ next A e =>
    strict (Nat.lor A (right (rows.getD e 0) 60 A 0)) fun B =>
      cond (bit hits (Nat.mod B 251) && (Nat.blt K B && data.any fun d => Nat.beq d.1 B)) true
        (strict (cond (Nat.beq B A)
            (strict (Nat.mod B (Nat.pow 2 e)) fun r => cond (Nat.beq r 0) (Nat.log2 B) (Nat.log2 r))
            (Nat.log2 (Nat.xor B A)))
          fun e' => bit B e' && next B e')) f

/-- For the subgroup `K` and each `g` outside `K`, the table contains a larger subgroup inside
every subgroup that contains `K` and `g`. An element `g` is left out if a product `k * g` outside
`K` has a larger number. -/
def larger (K : ℕ) : Bool := Nat.rec true (fun g before => test K g && before) 60
where
  test (K g : ℕ) : Bool := bit K g ||
    (strict (Nat.log2 (right (rows.getD g 0) 60 K 0)) fun i => Nat.blt g i && !bit K i) ||
    grow K 13 K g

lemma checked0 : (((data.drop 0).take 10).all fun d => larger d.1) = true := by
  decide +kernel
lemma checked1 : (((data.drop 10).take 10).all fun d => larger d.1) = true := by
  decide +kernel
lemma checked2 : (((data.drop 20).take 10).all fun d => larger d.1) = true := by
  decide +kernel
lemma checked3 : (((data.drop 30).take 10).all fun d => larger d.1) = true := by
  decide +kernel
lemma checked4 : (((data.drop 40).take 10).all fun d => larger d.1) = true := by
  decide +kernel
lemma checked5 : (((data.drop 50).take 10).all fun d => larger d.1) = true := by
  decide +kernel

lemma checked (d) (hd : d ∈ data) : larger d.1 = true := by
  have split : data = (data.drop 0).take 10 ++ ((data.drop 10).take 10 ++ ((data.drop 20).take 10 ++
      ((data.drop 30).take 10 ++ ((data.drop 40).take 10 ++ (data.drop 50).take 10)))) := by
    decide +kernel
  rw [split] at hd
  simp only [List.mem_append] at hd
  rcases hd with h | h | h | h | h | h
  · exact List.all_eq_true.mp checked0 d h
  · exact List.all_eq_true.mp checked1 d h
  · exact List.all_eq_true.mp checked2 d h
  · exact List.all_eq_true.mp checked3 d h
  · exact List.all_eq_true.mp checked4 d h
  · exact List.all_eq_true.mp checked5 d h

lemma bit_eq (A i : ℕ) : bit A i = A.testBit i := by
  rw [Bool.eq_iff_iff, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
  change Nat.beq ((A >>> i) &&& 1) 1 = true ↔ _
  rw [Nat.beq_eq, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]

section Sound
variable {T : ℕ → Prop} (mul : ∀ i j, T i → T j → T (times i j))

/-- All members of the set `A` satisfy `T`. -/
def Inside (T : ℕ → Prop) (A : ℕ) : Prop := ∀ i, A.testBit i = true → T i

lemma inside_or {A B : ℕ} (hA : Inside T A) (hB : Inside T B) : Inside T (Nat.lor A B) := by
  intro i hi
  have : (A ||| B).testBit i = true := hi
  rw [Nat.testBit_or, Bool.or_eq_true] at this
  exact this.elim (hA i) (hB i)

lemma inside_one {j : ℕ} (hj : T j) : Inside T (Nat.shiftLeft 1 j) := by
  intro i hi
  have : (1 <<< j).testBit i = true := hi
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at this
  exact of_decide_eq_true this ▸ hj

include mul in
lemma right_inside {e : ℕ} (he : T e) : ∀ f A acc, Inside T A → Inside T acc →
    Inside T (right (rows.getD e 0) f A acc)
  | 0, _, _, _, h => h
  | f + 1, A, acc, hA, h => by
    change Inside T (cond (Nat.beq A 0) acc (strict _ _))
    cases hb : Nat.beq A 0
    · have A0 : A ≠ 0 := Nat.ne_of_beq_eq_false hb
      rw [Bool.cond_false, strict_eq, strict_eq, strict_eq]
      have top : T (Nat.log2 A) := hA _ (Nat.testBit_log2 A0)
      refine right_inside he f _ _ ?_ (inside_or h (inside_one (mul _ _ top he)))
      intro i hi
      have : (A ^^^ 1 <<< A.log2).testBit i = true := hi
      rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow] at this
      by_cases c : A.log2 = i
      · exact c ▸ top
      · exact hA i (by simpa [c] using this)
    · exact h

lemma grow_succ (K f A e : ℕ) : grow K (f + 1) A e =
    strict (Nat.lor A (right (rows.getD e 0) 60 A 0)) fun B =>
      cond (bit hits (Nat.mod B 251) && (Nat.blt K B && data.any fun d => Nat.beq d.1 B)) true
        (strict (cond (Nat.beq B A)
            (strict (Nat.mod B (Nat.pow 2 e)) fun r => cond (Nat.beq r 0) (Nat.log2 B) (Nat.log2 r))
            (Nat.log2 (Nat.xor B A)))
          fun e' => bit B e' && grow K f B e') := rfl

include mul in
lemma grow_sound (K : ℕ) : ∀ f A e, Inside T A → T e → grow K f A e = true →
    ∃ d ∈ data, K < d.1 ∧ Inside T d.1
  | 0, _, _, _, _, h => by cases h
  | f + 1, A, e, hA, he, h => by
    rw [grow_succ, strict_eq] at h
    have hB := inside_or hA (right_inside mul he 60 A 0 hA fun i hi => by simp at hi)
    generalize Nat.lor A (right (rows.getD e 0) 60 A 0) = B at h hB
    cases c : bit hits (Nat.mod B 251) && (Nat.blt K B && data.any fun d => Nat.beq d.1 B)
    · rw [c, Bool.cond_false, strict_eq, Bool.and_eq_true, bit_eq] at h
      exact grow_sound K f B _ hB (hB _ h.1) h.2
    · simp only [Bool.and_eq_true, List.any_eq_true, Nat.beq_eq, Nat.blt_eq] at c
      obtain ⟨-, l, d, hd, rfl⟩ := c
      exact ⟨d, hd, l, hB⟩

lemma loop (p : ℕ → Bool) : ∀ n, (Nat.rec true (fun g b => p g && b) n : Bool) = true ↔
    ∀ i < n, p i = true
  | 0 => by simp
  | n + 1 => by
    change (p n && _) = true ↔ _
    rw [Bool.and_eq_true, loop p n, Nat.forall_lt_succ_right, and_comm]

include mul in
/-- A set of numbers that contains `0` and is closed under products is in the table. -/
lemma complete (zero : T 0) (small : ∀ i, T i → i < 60) :
    ∃ d ∈ data, ∀ i, d.1.testBit i = true ↔ T i := by
  classical
  obtain ⟨d, hd, max⟩ := (data.toFinset.filter fun d => Inside T d.1).exists_max_image (·.1)
    ⟨(1, 1), mem_filter.mpr ⟨by decide +kernel, fun i hi => by
      rw [← Nat.pow_zero 2, Nat.testBit_two_pow] at hi
      exact of_decide_eq_true hi ▸ zero⟩⟩
  obtain ⟨hd, ins⟩ := mem_filter.mp hd
  have hd := List.mem_toFinset.mp hd
  refine ⟨d, hd, fun i => ⟨ins i, ?_⟩⟩
  by_contra bad
  push Not at bad
  -- the largest member of `T` outside `d`
  obtain ⟨g, hg, gmax⟩ := ((range 60).filter fun i => T i ∧ d.1.testBit i ≠ true).exists_max_image id
    ⟨i, mem_filter.mpr ⟨mem_range.mpr (small i bad.1), bad⟩⟩
  obtain ⟨hr, tg, out⟩ := mem_filter.mp hg
  have c := (loop (larger.test d.1) 60).mp (checked d hd) g (mem_range.mp hr)
  rw [larger.test, strict_eq, Bool.or_eq_true, Bool.or_eq_true, bit_eq, Bool.and_eq_true, Nat.blt_eq,
    bit_eq] at c
  rcases c with (c | ⟨l, c⟩) | c
  · exact out c
  · have r := right_inside mul tg 60 d.1 0 ins fun i hi => by simp at hi
    have ne : right (rows.getD g 0) 60 d.1 0 ≠ 0 := by
      intro e; rw [e] at l; simp at l
    have t := r _ (Nat.testBit_log2 ne)
    exact (gmax _ (mem_filter.mpr ⟨mem_range.mpr (small _ t), t, by simpa using c⟩)).not_gt l
  · obtain ⟨d', hd', l, ins'⟩ := grow_sound mul d.1 13 d.1 g ins tg c
    exact (max d' (mem_filter.mpr ⟨List.mem_toFinset.mpr hd', ins'⟩)).not_gt l
end Sound

/-- The members of the table are closed under products and contain `0`. -/
def closed (A : ℕ) : Bool := Nat.rec true (fun j b => row A j && b) 60
where
  entry (A j i : ℕ) : Bool := !bit A i || bit A (times i j)
  row (A j : ℕ) : Bool := !bit A j || Nat.rec true (fun i b => entry A j i && b) 60

lemma all_closed : (data.all fun d => bit d.1 0 && closed d.1) = true := by decide +kernel

/-! ## The subgroups of `A₅` as the table -/

section Bridge
open scoped Classical

noncomputable def mask (H : Subgroup G) : ℕ := Nat.ofBits fun i : Fin 60 => decide (el i ∈ H)

lemma mask_bit (H : Subgroup G) (i : Fin 60) : (mask H).testBit i = true ↔ el i ∈ H := by
  rw [mask, Nat.testBit_ofBits_lt _ _ i.isLt]; simp

lemma mask_lt (H : Subgroup G) (i : ℕ) (h : (mask H).testBit i = true) : i < 60 := by
  by_contra c
  rw [mask, Nat.testBit_ofBits_ge _ _ (not_lt.mp c)] at h
  cases h

/-- A subgroup is described by its set of numbers and by its order. -/
noncomputable def e (H : Subgroup G) : ℕ × ℕ := (mask H, Nat.card H)

lemma mask_le (H K : Subgroup G) : H ≤ K ↔ Nat.land (mask H) (mask K) = mask H := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    change (mask H &&& mask K).testBit i = _
    rw [Nat.testBit_and, Bool.eq_iff_iff, Bool.and_eq_true, and_iff_left_iff_imp]
    intro b
    have l := mask_lt H i b
    exact (mask_bit K ⟨i, l⟩).mpr (h ((mask_bit H ⟨i, l⟩).mp b))
  · intro h g hg
    obtain ⟨i, rfl⟩ := el_bijective.2 g
    have b := (mask_bit H i).mpr hg
    have h : mask H &&& mask K = mask H := h
    rw [← h, Nat.testBit_and, Bool.and_eq_true] at b
    exact (mask_bit K i).mp b.2

lemma e_injective : Function.Injective e := by
  intro H K h
  have h : mask H = mask K := congrArg Prod.fst h
  exact le_antisymm ((mask_le H K).mpr (by rw [h]; exact Nat.and_self _))
    ((mask_le K H).mpr (by rw [h]; exact Nat.and_self _))

lemma orders : ∀ d ∈ data, d.2 = #{i : Fin 60 | d.1.testBit i = true} := by decide +kernel

lemma order (H : Subgroup G) : Nat.card H = #{i : Fin 60 | (mask H).testBit i = true} := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine (Nat.card_congr ((Equiv.ofBijective el el_bijective).subtypeEquiv fun i => ?_)).symm
  exact mask_bit H i

lemma e_mem (H : Subgroup G) : e H ∈ data := by
  let T : ℕ → Prop := fun i => (mask H).testBit i = true
  have mul (i j : ℕ) (hi : T i) (hj : T j) : T (times i j) := by
    have li := mask_lt H i hi
    have lj := mask_lt H j hj
    have m := H.mul_mem ((mask_bit H ⟨i, li⟩).mp hi) ((mask_bit H ⟨j, lj⟩).mp hj)
    rw [← el_mul] at m
    exact (mask_bit H _).mpr m
  obtain ⟨d, hd, h⟩ := complete mul ((mask_bit H 0).mpr (el_zero ▸ H.one_mem)) (mask_lt H)
  have a : d.1 = mask H := Nat.eq_of_testBit_eq fun i => Bool.eq_iff_iff.mpr (h i)
  have b : d.2 = Nat.card H := by rw [orders d hd, order, a]
  exact (Prod.ext a b : d = e H) ▸ hd

lemma e_onto (d) (hd : d ∈ data) : ∃ H, e H = d := by
  obtain ⟨z, c⟩ := Bool.and_eq_true _ _ ▸ List.all_eq_true.mp all_closed d hd
  rw [bit_eq] at z
  have m (i j : Fin 60) (hi : d.1.testBit i = true) (hj : d.1.testBit j = true) :
      d.1.testBit (times i j) = true := by
    have a := (loop (closed.row d.1) 60).mp c j j.isLt
    rw [closed.row, bit_eq, hj, Bool.not_true, Bool.false_or] at a
    have b := (loop (closed.entry d.1 j) 60).mp a i i.isLt
    rwa [closed.entry, bit_eq, bit_eq, hi, Bool.not_true, Bool.false_or] at b
  let M : Submonoid G :=
    { carrier := {g | ∃ i, el i = g ∧ d.1.testBit i = true}
      one_mem' := ⟨0, el_zero, z⟩
      mul_mem' := by
        rintro _ _ ⟨i, rfl, hi⟩ ⟨j, rfl, hj⟩
        exact ⟨_, el_mul i j, m i j hi hj⟩ }
  let H : Subgroup G :=
    { M with
      inv_mem' := by
        intro x hx
        have : x⁻¹ = x ^ 59 := by
          have := pow_card_eq_one' (x := x)
          rw [card_G] at this
          rw [inv_eq_iff_mul_eq_one, ← pow_succ', this]
        rw [this]; exact M.pow_mem hx 59 }
  have b (i : Fin 60) : (mask H).testBit i = d.1.testBit i := by
    rw [Bool.eq_iff_iff, mask_bit]
    constructor
    · rintro ⟨j, hj, h⟩
      exact el_injective hj ▸ h
    · exact fun h => ⟨i, rfl, h⟩
  obtain ⟨d', hd', h'⟩ : ∃ d' ∈ data, d' = e H := ⟨_, e_mem H, rfl⟩
  have key : ∀ a ∈ data, ∀ i, 60 ≤ i → a.1.testBit i = false := by
    have bound : ∀ a ∈ data, a.1 < 2 ^ 60 := by decide +kernel
    intro a ha i hi
    exact Nat.testBit_lt_two_pow ((bound a ha).trans_le (Nat.pow_le_pow_right (by norm_num) hi))
  have one : mask H = d.1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases l : i < 60
    · exact b ⟨i, l⟩
    · rw [key d hd i (not_lt.mp l), show mask H = d'.1 from (congrArg Prod.fst h').symm,
        key d' hd' i (not_lt.mp l)]
  exact ⟨H, Prod.ext one (by rw [orders d hd, ← one]; exact order H)⟩

/-- The table as a finite set. -/
def L : Finset (ℕ × ℕ) := ⟨data, by decide +kernel⟩

lemma table {M : Type*} [AddCommMonoid M] (f : ℕ × ℕ → M) : ∑ H, f (e H) = ∑ a ∈ L, f a :=
  Generate.table_sum L e e_injective e_mem e_onto f

lemma count (q : ℕ × ℕ → Prop) [DecidablePred q] : #{H | q (e H)} = #{a ∈ L | q a} := by
  rw [card_filter, card_filter]; exact table fun a => if q a then 1 else 0

/-! ## Numbers of subgroups above a subgroup -/

/-- The number of subgroups with `m` elements that contain `H` properly. -/
noncomputable def above (H : Subgroup G) (m : ℕ) : ℕ := #{K | H < K ∧ Nat.card K = m}

/-- How many subgroups with `m` elements contain a given subgroup with `n` elements properly. -/
def tab (n m : ℕ) : ℕ :=
  if m = 60 ∧ n < 60 then 1 else
  if n = 5 then (if m = 10 then 1 else 0) else
  if n = 4 then (if m = 12 then 1 else 0) else
  if n = 3 then (if m = 12 then 2 else if m = 6 then 1 else 0) else
  if n = 2 then (if m = 4 ∨ m = 12 then 1 else if m = 6 ∨ m = 10 then 2 else 0) else
  if n = 1 then number m else 0
where
  /-- The number of subgroups with `m` elements. -/
  number (m : ℕ) : ℕ :=
    if m = 2 then 15 else if m = 3 then 10 else if m = 4 then 5 else if m = 5 then 6 else
    if m = 6 then 10 else if m = 10 then 6 else if m = 12 then 5 else 0

def sizes : Finset ℕ := {1, 2, 3, 4, 5, 6, 10, 12, 60}

lemma size (H : Subgroup G) : Nat.card H ∈ sizes :=
  (by decide +kernel : ∀ d ∈ data, d.2 ∈ sizes) _ (e_mem H)

lemma lt_iff (H K : Subgroup G) :
    H < K ↔ Nat.land (e H).1 (e K).1 = (e H).1 ∧ e H ≠ e K := by
  rw [lt_iff_le_and_ne, mask_le, e_injective.ne_iff]; rfl

lemma tab_checked : ∀ a ∈ data, ∀ m ∈ sizes,
    #{b ∈ L | (Nat.land a.1 b.1 = a.1 ∧ a ≠ b) ∧ b.2 = m} = tab a.2 m := by
  decide +kernel

lemma above_eq (H : Subgroup G) (m : ℕ) : above H m = tab (Nat.card H) m := by
  by_cases hm : m ∈ sizes
  · rw [show Nat.card H = (e H).2 from rfl, ← tab_checked _ (e_mem H) m hm, ← count, above]
    congr 1; ext K; simp only [mem_filter, mem_univ, true_and, lt_iff]; rfl
  · have : above H m = 0 := by
      rw [above, card_eq_zero, filter_eq_empty_iff]
      rintro K - ⟨-, rfl⟩
      exact hm (size K)
    rw [this]
    simp only [sizes, mem_insert, mem_singleton, not_or] at hm
    simp [tab, tab.number, hm]

/-! ## The weights -/

/-- The weight of a subgroup with `n` elements. -/
def weight (n : ℕ) : ℤ :=
  if n = 60 then 1 else if n = 12 ∨ n = 10 ∨ n = 6 then -1 else if n = 3 then 2 else
  if n = 2 then 4 else if n = 1 then -60 else 0

lemma top_iff (H : Subgroup G) : H = ⊤ ↔ Nat.card H = 60 := by
  rw [← Subgroup.card_eq_iff_eq_top, card_G]

/-- `μ(H, G)` is minus the sum of the weights above, and these depend only on the orders. -/
lemma weights (H : Subgroup G) : mu H ⊤ = weight (Nat.card H) := by
  induction H using WellFoundedGT.induction with
  | ind H ih =>
    by_cases t : H = ⊤
    · subst t; rw [mu_self, (top_iff ⊤).mp rfl]; rfl
    have eq := mu_col (le_top (a := H))
    rw [ite_eq_right t, show Icc H ⊤ = insert H (univ.filter (H < ·)) by
      ext K; simp [le_iff_eq_or_lt, eq_comm], sum_insert (by simp),
      sum_congr rfl fun K hK => ih K (mem_filter.mp hK).2,
      ← sum_fiberwise_of_maps_to (t := sizes) (g := fun K : Subgroup G => Nat.card K)
        fun K _ => size K] at eq
    have inner : ∀ m ∈ sizes, ∑ K ∈ (univ.filter (H < ·)).filter (fun K : Subgroup G => Nat.card K = m),
        weight (Nat.card K) = tab (Nat.card H) m * weight m := by
      intro m _
      rw [sum_congr rfl fun K hK => by rw [(mem_filter.mp hK).2], sum_const, filter_filter,
        ← above_eq, above, nsmul_eq_mul]
    rw [sum_congr rfl inner] at eq
    have calc' : ∀ n ∈ sizes, n ≠ 60 → weight n + ∑ m ∈ sizes, tab n m * weight m = 0 := by
      decide +kernel
    linarith [calc' _ (size H) (fun h => t ((top_iff H).mpr h))]

lemma number_eq (m : ℕ) : #{H : Subgroup G | Nat.card H = m} =
    if m = 1 ∨ m = 60 then 1 else tab.number m := by
  by_cases hm : m ∈ sizes
  · rw [(by decide +kernel : ∀ m ∈ sizes, (if m = 1 ∨ m = 60 then 1 else tab.number m) =
      #{a ∈ L | a.2 = m}) m hm, ← count]; rfl
  · have none : #{H : Subgroup G | Nat.card H = m} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro K - rfl
      exact hm (size K)
    rw [none]
    simp only [sizes, mem_insert, mem_singleton, not_or] at hm
    simp [tab.number, hm]

lemma maximal (H : Subgroup G) :
    IsCoatom H ↔ Nat.card H = 12 ∨ Nat.card H = 10 ∨ Nat.card H = 6 := by
  have some (K : Subgroup G) (h : H < K) : 0 < tab (Nat.card H) (Nat.card K) := by
    rw [← above_eq]; exact card_pos.mpr ⟨K, by simp [h]⟩
  constructor
  · intro c
    have n60 : Nat.card H ≠ 60 := fun h => c.1 ((top_iff H).mpr h)
    by_contra n
    obtain ⟨m, -, m60, pos⟩ := (by decide +kernel : ∀ n ∈ sizes, n ≠ 60 →
      ¬ (n = 12 ∨ n = 10 ∨ n = 6) → ∃ m ∈ sizes, m ≠ 60 ∧ 0 < tab n m) _ (size H) n60 n
    rw [← above_eq] at pos
    obtain ⟨K, hK⟩ := card_pos.mp pos
    obtain ⟨-, l, rfl⟩ := mem_filter.mp hK
    exact m60 ((top_iff K).mp (c.2 K l))
  · intro h
    refine ⟨fun t => ?_, fun K l => (top_iff K).mpr ?_⟩
    · have := (top_iff H).mp t; omega
    · by_contra n
      have := some K l
      generalize Nat.card K = m at this n
      rcases h with h | h | h <;> rw [h] at this <;> simp [tab, n] at this

/-- The subgroup of order `10` above a subgroup of order `5` is its normaliser. -/
lemma normaliser (H K : Subgroup G) (h : Nat.card H = 5) (l : H < K) (k : Nat.card K = 10) :
    K = Subgroup.normalizer (H : Set G) := by
  have ind : (H.subgroupOf K).index = 2 := by
    have a := (H.subgroupOf K).card_mul_index
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe l.le).toEquiv, h, k] at a
    omega
  have le : K ≤ Subgroup.normalizer (H : Set G) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer l.le).mp (Subgroup.normal_of_index_eq_two ind)
  refine ((((maximal K).mpr (.inr (.inl k))).le_iff.mp le).resolve_left fun t => ?_).symm
  have nor : H.Normal := Subgroup.normalizer_eq_top_iff.mp t
  have : IsSimpleGroup G := alternatingGroup.isSimpleGroup (by simp)
  rcases nor.eq_bot_or_eq_top with b | b
  · rw [b, Subgroup.card_bot] at h; omega
  · have := (top_iff H).mp b; omega

/-- The subgroups of order `12` are the stabilisers of the five points. -/
lemma stabiliser (K : Subgroup G) (h : Nat.card K = 12) :
    ∃ x : Fin 5, ∀ g : G, g ∈ K ↔ (g : Perm (Fin 5)) x = x := by
  obtain ⟨x, hx⟩ := (by decide +kernel : ∀ d ∈ data, d.2 = 12 → ∃ x : Fin 5, ∀ i : Fin 60,
    d.1.testBit i = true ↔ perm i x = x) _ (e_mem K) h
  refine ⟨x, fun g => ?_⟩
  obtain ⟨i, rfl⟩ := el_bijective.2 g
  rw [← mask_bit]; exact hx i

lemma pairs : (∀ K : Subgroup G, Nat.card K = 6 → #{H | H < K ∧ Nat.card H = 2} = 3) ∧
    (∀ K : Subgroup G, Nat.card K = 10 → #{H | H < K ∧ Nat.card H = 2} = 5) := by
  have c : ∀ a ∈ data, (a.2 = 6 → #{b ∈ L | (Nat.land b.1 a.1 = b.1 ∧ b ≠ a) ∧ b.2 = 2} = 3) ∧
      (a.2 = 10 → #{b ∈ L | (Nat.land b.1 a.1 = b.1 ∧ b ≠ a) ∧ b.2 = 2} = 5) := by
    decide +kernel
  have t (K : Subgroup G) : #{H | H < K ∧ Nat.card H = 2} =
      #{b ∈ L | (Nat.land b.1 (e K).1 = b.1 ∧ b ≠ e K) ∧ b.2 = 2} := by
    rw [← count]
    congr 1; ext H; simp only [mem_filter, mem_univ, true_and, lt_iff]; rfl
  exact ⟨fun K h => (t K).trans ((c _ (e_mem K)).1 h), fun K h => (t K).trans ((c _ (e_mem K)).2 h)⟩

/-- The number of generating pairs by part (a) of `comb.chains.generating-tuples`. -/
lemma generating_pairs : (tuples 2 G : ℤ) =
    3600 - 5 * 144 - 6 * 100 - 10 * 36 + 10 * 2 * 9 + 15 * 4 * 4 - 60 := by
  rw [(Generate.generatingTuples (G := G) 2).1, sum_congr rfl fun H _ => by rw [weights],
    ← sum_fiberwise_of_maps_to (t := sizes) (g := fun K : Subgroup G => Nat.card K)
      fun K _ => size K]
  have inner : ∀ m ∈ sizes, ∑ K ∈ (univ : Finset (Subgroup G)).filter (fun K : Subgroup G => Nat.card K = m),
      weight (Nat.card K) * (Nat.card K : ℤ) ^ 2 =
        (if m = 1 ∨ m = 60 then 1 else tab.number m : ℕ) * (weight m * m ^ 2) := by
    intro m _
    rw [sum_congr rfl fun K hK => by rw [(mem_filter.mp hK).2], sum_const, number_eq, nsmul_eq_mul]
  rw [sum_congr rfl inner]
  decide +kernel

end Bridge

open scoped Classical in
/-- comb.chains.eg-a5. The weights of the subgroups of `A₅`, its generating pairs, and the
products of copies of `A₅`. -/
theorem a5 :
    -- the subgroups and the maximal ones
    Nat.card (Subgroup G) = 59 ∧
    (∀ m, #{H : Subgroup G | Nat.card H = m} =
      if m = 1 ∨ m = 60 then 1 else if m = 2 then 15 else if m = 3 then 10 else if m = 4 then 5 else
      if m = 5 then 6 else if m = 6 then 10 else if m = 10 then 6 else if m = 12 then 5 else 0) ∧
    (∀ H : Subgroup G, IsCoatom H ↔ Nat.card H = 12 ∨ Nat.card H = 10 ∨ Nat.card H = 6) ∧
    -- the rule
    mu (⊤ : Subgroup G) ⊤ = 1 ∧
    (∀ H : Subgroup G, H ≠ ⊤ → mu H ⊤ = -∑ K with H < K, mu K ⊤) ∧
    -- maximal subgroups
    (∀ H : Subgroup G, IsCoatom H → mu H ⊤ = -1) ∧
    -- order `5`
    (∀ H : Subgroup G, Nat.card H = 5 → (∀ K, H < K ↔ K = Subgroup.normalizer (H : Set G) ∨ K = ⊤) ∧
      Nat.card (Subgroup.normalizer (H : Set G)) = 10 ∧ mu H ⊤ = 0) ∧
    -- order `4`
    (∀ H : Subgroup G, Nat.card H = 4 →
      (∀ m, above H m = if m = 12 ∨ m = 60 then 1 else 0) ∧ mu H ⊤ = 0) ∧
    -- order `3`; the subgroups of order `12` are the stabilisers of the points
    (∀ K : Subgroup G, Nat.card K = 12 → ∃ x : Fin 5, ∀ g : G, g ∈ K ↔ (g : Perm (Fin 5)) x = x) ∧
    (∀ H : Subgroup G, Nat.card H = 3 →
      (∀ m, above H m = if m = 12 then 2 else if m = 6 ∨ m = 60 then 1 else 0) ∧ mu H ⊤ = 2) ∧
    -- order `2`, with the pairs counted from above
    (∀ H : Subgroup G, Nat.card H = 2 →
      (∀ m, above H m = if m = 6 ∨ m = 10 then 2 else if m = 4 ∨ m = 12 ∨ m = 60 then 1 else 0) ∧
      mu H ⊤ = 4) ∧
    (∀ K : Subgroup G, Nat.card K = 6 → #{H | H < K ∧ Nat.card H = 2} = 3) ∧
    (∀ K : Subgroup G, Nat.card K = 10 → #{H | H < K ∧ Nat.card H = 2} = 5) ∧
    -- the trivial subgroup
    mu (⊥ : Subgroup G) ⊤ = -(1 - 5 - 6 - 10 + 0 + 0 + 10 * 2 + 15 * 4) ∧
    mu (⊥ : Subgroup G) ⊤ = -60 ∧
    -- the pairs
    (tuples 2 G : ℤ) = 3600 - 5 * 144 - 6 * 100 - 10 * 36 + 10 * 2 * 9 + 15 * 4 * 4 - 60 ∧
    tuples 2 G = 2280 ∧
    (tuples 2 G : ℚ) / Nat.card (Fin 2 → G) = 19 / 30 ∧
    -- products of copies
    Nat.card (MulAut G) = 120 ∧ 2280 / 120 = 19 ∧
    (∃ a : Fin 2 → Fin 19 → G, Subgroup.closure (Set.range a) = ⊤) ∧
    Nat.card (Fin 19 → G) = 60 ^ 19 ∧
    ¬ ∃ a : Fin 2 → Fin 20 → G, Subgroup.closure (Set.range a) = ⊤ := by
  have two : tuples 2 G = 2280 := by
    have := generating_pairs; norm_num at this; exact_mod_cast this
  have aut : Nat.card (MulAut G) = 120 :=
    ((Permutations.AutByThreeCycles.alternatingByThreeCycles 5).2.2.1 (by norm_num) (by norm_num)).2.1
  have : IsSimpleGroup G := alternatingGroup.isSimpleGroup (by simp)
  have nab : ¬ ∀ a b : G, a * b = b * a := by
    intro h
    have c : ∀ i j : Fin 60, times i j = times j i := by
      intro i j
      have := h (el i) (el j)
      rw [← el_mul, ← el_mul] at this
      exact congrArg Fin.val (el_injective this)
    exact absurd c (by decide +kernel)
  have pow := (Powers.generatePowers G nab 2 (by norm_num)).2
  rw [two, aut] at pow
  have w (H : Subgroup G) {n : ℕ} (h : Nat.card H = n) : mu H ⊤ = weight n := h ▸ weights H
  have ab (H : Subgroup G) {n : ℕ} (h : Nat.card H = n) (m : ℕ) : above H m = tab n m :=
    h ▸ above_eq H m
  refine ⟨?_, fun m => number_eq m, maximal, mu_self _, fun H t => ?_, fun H c => ?_,
    fun H h => ?_, fun H h => ⟨fun m => ?_, w H h⟩, stabiliser, fun H h => ⟨fun m => ?_, w H h⟩,
    fun H h => ⟨fun m => ?_, w H h⟩, pairs.1, pairs.2, ?_, ?_, generating_pairs, two, ?_, aut,
    by norm_num, (pow 19 (by norm_num)).mpr (by norm_num), ?_,
    fun h => absurd ((pow 20 (by norm_num)).mp h) (by norm_num)⟩
  · rw [Nat.card_eq_fintype_card, ← card_univ, card_eq_sum_ones, table fun _ => 1]; decide +kernel
  · have eq := mu_col (le_top (a := H))
    rw [ite_eq_right t, show Icc H ⊤ = insert H (univ.filter (H < ·)) by
      ext K; simp [le_iff_eq_or_lt, eq_comm], sum_insert (by simp)] at eq
    linarith
  · rcases (maximal H).mp c with h | h | h <;> exact w H h
  · have one : above H 10 = 1 := ab H h 10
    obtain ⟨K, hK⟩ := card_pos.mp (one ▸ Nat.one_pos : 0 < above H 10)
    obtain ⟨-, l, k⟩ := mem_filter.mp hK
    have n := normaliser H K h l k
    refine ⟨fun K' => ⟨fun l' => ?_, ?_⟩, n ▸ k, w H h⟩
    · have pos : 0 < tab 5 (Nat.card K') := by
        rw [← ab H h]; exact card_pos.mpr ⟨K', by simp [l']⟩
      by_cases c : Nat.card K' = 60
      · exact .inr ((top_iff K').mpr c)
      · refine .inl (normaliser H K' h l' ?_)
        by_contra c'
        generalize Nat.card K' = m at pos c c'
        simp [tab, c, c'] at pos
    · rintro (rfl | rfl)
      · exact n ▸ l
      · exact lt_top_iff_ne_top.mpr fun t => by have := (top_iff H).mp t; omega
  · rw [ab H h]; simp only [tab]; split_ifs <;> omega
  · rw [ab H h]; simp only [tab]; split_ifs <;> omega
  · rw [ab H h]; simp only [tab]; split_ifs <;> omega
  · rw [w ⊥ Subgroup.card_bot]; decide
  · rw [w ⊥ Subgroup.card_bot]; decide
  · rw [two, Nat.card_fun, card_G]; norm_num
  · rw [Nat.card_fun, card_G, Nat.card_fin]

end Arche.Lessons.Next.N7Chains.A5
