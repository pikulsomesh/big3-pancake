import Flips2.Chain
import Flips2.Close

/-!
# The starting window, of width 6

The switched squares were found by a random search. Everything about them is checked here by the kernel:
`go` follows the network from port to port on lists, and `Win4` collects the results.
-/

namespace Flips2
open List

/-- exchange the entries `j` and `j + 1` of a list -/
def sw : ℕ → List ℕ → List ℕ
  | 0, a :: b :: r => b :: a :: r
  | j + 1, a :: r => a :: sw j r
  | _, l => l

theorem sw_append (P : List ℕ) (a b : ℕ) (Q : List ℕ) : sw P.length (P ++ a :: b :: Q) = P ++ b :: a :: Q := by
  induction P with
  | nil => rfl
  | cons c P ih => simp [sw, ih]

theorem word_s {M j : ℕ} (hj : j + 1 < M) (x : W) : word M (x * s j) = sw j (word M x) := by
  obtain ⟨P, Q, a, b, h1, h2, h3⟩ := word_split hj x
  rw [h2, h3, ← h1, sw_append]

/-- the word reached from `1, 2, …` by a list of exchanges -/
def pr (js : List ℕ) : W := (js.map s).prod
def evl (js : List ℕ) : List ℕ := js.foldl (fun l j => sw j l) [1, 2, 3, 4, 5, 6, 7, 8]

theorem pr_append (a b : List ℕ) : pr (a ++ b) = pr a * pr b := by simp [pr]
theorem pr_sup {js : List ℕ} (h : ∀ j ∈ js, j < 7) : Sup 8 (pr js) := by
  induction js with
  | nil => intro i _; rfl
  | cons j js ih =>
    have : pr (j :: js) = s j * pr js := by simp [pr]
    rw [this]
    intro i hi
    rw [Equiv.Perm.mul_apply, ih (fun k hk => h k (mem_cons_of_mem _ hk)) i hi]
    have := h j mem_cons_self
    exact s_ne (by omega) (by omega)
theorem word_pr {js : List ℕ} (h : ∀ j ∈ js, j < 7) : word 8 (pr js) = evl js := by
  induction js using List.reverseRecOn with
  | nil => decide
  | append_singleton js j ih =>
    have h1 : pr (js ++ [j]) = pr js * s j := by rw [pr_append]; simp [pr]
    have := h j (by simp)
    rw [h1, word_s (by omega), ih (fun k hk => h k (by simp [hk]))]
    simp [evl]

theorem word_get {x : W} {i : ℕ} (h : i < 8) : (word 8 x)[i]? = some (x i + 1) := by simp [word, h]

theorem mem_G6 {x : W} : x ∈ G 6 ↔ Sup 8 x ∧ x 0 = 0 ∧ x 7 = 7 := by
  constructor
  · intro h; exact ⟨fun i hi => h i (.inr (by omega)), h 0 (.inl rfl), h 7 (.inr (by omega))⟩
  · rintro ⟨h1, h2, h3⟩ i hi
    rcases hi with rfl | hi
    · exact h2
    · by_cases h : i = 7
      · subst h; exact h3
      · exact h1 i (by omega)

/-! ## All words of a window -/

def chk (P : List ℕ → Bool) : ℕ → List ℕ → Bool
  | 0, acc => P (1 :: (acc ++ [8]))
  | n + 1, acc => [2, 3, 4, 5, 6, 7].all fun a => acc.contains a || chk P n (a :: acc)

theorem chk_sound {P : List ℕ → Bool} : ∀ (n : ℕ) (l acc : List ℕ), l.length = n → (l ++ acc).Nodup →
    (∀ a ∈ l, 2 ≤ a ∧ a ≤ 7) → chk P n acc = true → P (1 :: ((l ++ acc) ++ [8])) = true := by
  intro n
  induction n with
  | zero => intro l acc hl _ _ h; rw [length_eq_zero_iff.1 hl]; exact h
  | succ n ih =>
    intro l acc hl hn hr h
    obtain ⟨l', a, rfl⟩ : ∃ l' a, l = l' ++ [a] := by
      rcases eq_nil_or_concat l with rfl | ⟨l', a, h⟩
      · simp at hl
      · exact ⟨l', a, by simpa using h⟩
    have ha := hr a (by simp)
    simp only [chk, all_eq_true, Bool.or_eq_true] at h
    have h1 := h a (by simp; omega)
    have hna : a ∉ acc := by
      intro hc
      rw [nodup_append] at hn
      exact hn.2.2 a (by simp) a hc rfl
    have h2 := h1.resolve_left (by simpa using hna)
    have := ih l' (a :: acc) (by simpa using hl) (by simpa using hn) (fun b hb => hr b (by simp [hb])) h2
    simpa using this

theorem chk_word {P : List ℕ → Bool} (h : chk P 6 [] = true) {x : W} (hx : x ∈ G 6) : P (word 8 x) = true := by
  have e : word 8 x = 1 :: (([1, 2, 3, 4, 5, 6].map fun i => x i + 1) ++ [8]) := by
    obtain ⟨_, h0, h7⟩ := mem_G6.1 hx
    show [x 0 + 1, x 1 + 1, x 2 + 1, x 3 + 1, x 4 + 1, x 5 + 1, x 6 + 1, x 7 + 1] = _
    rw [h0, h7]; rfl
  have hp := word_perm (mem_G6.1 hx).1
  have hn : (word 8 x).Nodup := hp.nodup_iff.2 nodup_range'
  rw [e] at hn hp ⊢
  have := chk_sound 6 ([1, 2, 3, 4, 5, 6].map fun i => x i + 1) [] rfl ?_ ?_ h
  · simpa using this
  · rw [append_nil]
    exact (nodup_append.1 (nodup_cons.1 hn).2).1
  · intro a ha
    have h1 : a ∈ range' 1 8 := hp.mem_iff.1 (by simp at ha ⊢; tauto)
    rw [mem_range'_1] at h1
    have h2 : a ≠ 1 := fun h => (nodup_cons.1 hn).1 (mem_append_left _ (h ▸ ha))
    have h3 : a ≠ 8 := fun h => (nodup_append.1 (nodup_cons.1 hn).2).2.2 a ha 8 (by simp) h
    omega

/-! ## The data -/

def jsB : Item → List ℕ
  | .J 0 => [3]
  | .J _ => [4, 3, 2, 1, 2, 5, 4, 3, 5, 4]
  | .K => [2, 1, 5, 4, 3, 2, 5, 4]
  | .L _ => [2, 1, 3, 2, 4, 3, 5]

def mask2 : ℕ := 0x104600000000000000100400000000000000000000000104600000000000100005200000000000401000000000000000000000000100005200000000000100001000008020000000000000000100400000000000100001000000000000401000000000000000000000000401000000008020000401000000000000000000000000000000000000004200000004200010800000008230000000000000000000000000000000000000000000000000000000000000004200000000000000000008000080000000000010002000000000004200000000008000080000000000024080002000008020000010800000000000000000000024080002000000000000000000000008230000000000010002000000008020000000000000000000000000000000000210000000000000200044200000000000000210000000210000000000000000000004000002010002100418002080000000000000000000000000000000000000000000000000000000000200044204000002000000000000000000046100003042000000000000000010002100400000000046100003000000000000401000000000210018002080000000000042000000000401000000000000000000000000004004a00200040000000000000004000800008020000004004a00000000000000004200000000024080002028080080000200040000000004200000000000000000000000000042200040000000000000000000000000000000000000000000000000000000000004000824080002000000000000000000000000000000000000000008020028080080042200040000000000000000000000000000000000000000004000800000100400840000000000000000000000000004000800000000010002100400000000000000000030082000000000100410002100400000000000100001000000000052002000000840000000000000000100001000000000000000000042000000000000000000000000000000000000000000000000000000000000000000000030082000052002000042000000000000000000000000000000000000000000000200040000a40040000850800000000000000000000000000000000000000000000000030082000000000000000200040000000000000000000008000080000000000000000000000a400400000000000080000800000000000628c00000000000000008508000300820000000000000628c00000000000000000000000000000000000000000000000000000000000000000000000000000
def mask3 : ℕ := 0x31440000c020200014800c0001023000000000000000010420000000000010000400010010140020005000000000000000402480010004520000000000094400000084800000000000000001490080050110140094400180000000000085180000000000000001821000060124000024806000044180000000000000000000000000000000000031440000c020200014800c0001023000000000000000000000000000000000000000000000000000000000000030460000000000000000000c00008420400210241800029000000c02000000000000c000006200000000020004002000088080000014100c00000000014002102404084002800000000030092800000010a300000000000100020100280800a003001280000000000000000000000000010420000000000010000400010010140020005000000030460000000000000000000c00008420400210241800029000000000000000000000000000000000000000000000000000000000010004520400008400000000000000000004610000104800004000010010140400200240000000000600000300000000005240300000040121001000220000000000004a20008001000200000000000000000000000000402480010004520000000000094400000084800000000c02000000000000c0000062000000000200040020000880800001000452040000840000000000000000000461000010480000400000000000000000000000000000000000000000000000000000000009440000240840020461000000000000000000000000020000000000080000000080a00082000c00000000000028c0000000000000000000000000014900800501101400944001800000000000851800000014100c000000000140021024040840028000000000300928000001001014040020024000000000060000030000000000524030000009440000240840020461000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000010000000100000004030000400c0000000000000000000000000000000000018210000601240000248060000441800000000000000010a300000000000100020100280800a003001280000000000000040121001000220000000000004a2000800100020000000000000000080000000080a00082000c00000000000028c00000000000000000010000000100000004030000400c00000000000000000000000000000000000000000000000000000000000000000000000000000
def mask4 : ℕ := 0x21000000c004a0000080080001883000000000000000021000000000000020004000040110100000021000000000000000c004a00200040000000000000000000800a40040000000000000000800800401101000000000800000000000850000000000000000018830000000210000a400400008500000000000000000000000000000000000000100000080208000001000000108000000000000000000000000000000000000000000000000000000000000000100000000000000000000040000020140021020080002900000080208000000000040000020000000000000000008280800800000001000000000000140021020000000008000000000200900000000108000000000000080002900280800800200900000000000000000000000000000004000000000000000010005011010006010400000000004000000000000000000080000042000000000000000100000000000000000000000000000000000000000000000000000000000000010080000042000000000000000000000000000082000c00005011010000000000000000000000000000000000000420000000006010400000000100000000000082000c0042000000000000000000000000000008020000100000000000000000100001000a400400000080200000000000080000820000000000000000008000080200001000000080000820000000000000000000460000030080000800000000000000000000000000000000000000000000000000000000001000010000000008460000030000000000000000000628c0000000a400400000080200080000800000000000628c0000000000000000000000000000800400501000000000001800000000000c518000000008004000000000000000020200840008000000000000108000005010000000000020000000000460000020000000000000000000000000018200840008460000020000000000000000000208c0000000000000000000000000000000000000000000000000000000000000c518000000108000000000000208c00000000000000000000000000000000000088200004010100000080200004010000000000000000088200000000000080002900280880000000008000000000000004010100080002900000000000422000400524030000000000000000080200280880000422000400000000000000000000000000000004010000000008000524030000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- index of a word in the tables of switched squares -/
def c5 : List ℕ → ℕ
  | _ :: a :: b :: c :: d :: e :: _ => (a - 2) + 6 * ((b - 2) + 6 * ((c - 2) + 6 * ((d - 2) + 6 * (e - 2))))
  | _ => 0
/-- another index, with one digit for each letter -/
def c6 : List ℕ → ℕ
  | _ :: a :: b :: c :: d :: e :: f :: _ => a + 8 * (b + 8 * (c + 8 * (d + 8 * (e + 8 * f))))
  | _ => 0

/-- is the square of the word `l` at gap `g` switched? -/
def tb (g : ℕ) (l : List ℕ) : Bool :=
  match g with
  | 2 => mask2.testBit (c5 l)
  | 3 => mask3.testBit (c5 l)
  | 4 => mask4.testBit (c5 l)
  | _ => false

def Tb : Set (W × ℕ) := {q | q.1 ∈ G 6 ∧ tb q.2 (word 8 q.1) = true}
def bB (a : Item) : W := pr (jsB a)
def BB : Set Item := {.J 0, .K, .J 1, .L 0}
def itemOf : ℕ → Item
  | 0 => .J 0
  | 1 => .K
  | 2 => .J 1
  | _ => .L 0

def zj : Item → List ℕ
  | .L _ => [4, 5]
  | _ => [1, 2]
def tj : Item → ℕ
  | .K => 5
  | .J _ => 4
  | .L _ => 2
/-- exchanges that lead to word `p` of six-set `a` -/
def jsW (a : Item) (p : ℕ) : List ℕ :=
  jsB a ++ (List.replicate (p / 4) (zj a)).flatten ++ List.replicate (p / 2 % 2) (tj a)

theorem wd_jsW (a : Item) (p : ℕ) : wd a.z (a.t 4) (bB a) p = pr (jsW a p) := by
  have h1 : pr (zj a) = a.z := by cases a <;> simp [pr, zj, Item.z]
  have h2 : ∀ k, pr (List.replicate k (zj a)).flatten = a.z ^ k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [replicate_succ, flatten_cons, pr_append, ih, h1, pow_succ']
  have h3 : ∀ k, pr (List.replicate k (tj a)) = a.t 4 ^ k := by
    intro k; cases a <;> simp [pr, tj, Item.t]
  unfold wd jsW bB
  rw [pr_append, pr_append, h2, h3]

/-- the 24 words of the six-sets, by index -/
def spc : List ℕ := (List.range 4).flatMap fun i => (List.range 6).map fun q => c6 (evl (jsW (itemOf i) (2 * q)))
def spcL : List ℕ := [256346, 249178, 256171, 249003, 256213, 249045, 179388, 122044, 179479, 122135, 179682, 122338, 142302, 153054, 142267, 153019, 142071, 152823, 128428, 128372, 81836, 81780, 239532, 239476]
theorem spc_eq : spc = spcL := by decide +kernel
def stop (l : List ℕ) : Bool := spcL.any fun c => Nat.beq c (c6 l)

/-! ## Following the network -/

/-- force a list / a number to be evaluated before going on -/
def fl {α : Type} : List ℕ → (List ℕ → α) → α
  | [], k => k []
  | a :: l, k => fl l fun l' => k (a :: l')
def fn {α : Type} (n : ℕ) (k : ℕ → α) : α := Nat.rec (k 0) (fun m _ => k (m + 1)) n
theorem fl_eq {α : Type} : ∀ (l : List ℕ) (k : List ℕ → α), fl l k = k l
  | [], _ => rfl
  | _ :: l, _ => fl_eq l _
theorem fn_eq {α : Type} (n : ℕ) (k : ℕ → α) : fn n k = k n := by cases n <;> rfl

/-- Go through the window from word `l`, starting at gap `g` (to the right if `d`), up to the next
word with `st l`. Returns the word, whether it was reached at its left end, and the set of words seen. -/
def go (st : List ℕ → Bool) : ℕ → List ℕ → ℕ → Bool → ℕ → Option (List ℕ × Bool × ℕ)
  | 0, _, _, _, _ => none
  | f + 1, l, g, true, M => 
    match g with
    | 4 => bif st l then some (l, false, M) else fn (M ||| 1 <<< c6 l) fun M' => go st f l 1 true M'
    | 1 => bif tb 2 l then fl (sw 3 l) fun l' => go st f l' 2 false M else go st f l 2 true M
    | 2 => bif tb 3 l then fl (sw 4 l) fun l' => go st f l' 3 false M else go st f l 3 true M
    | 3 => bif tb 4 l then fl (sw 5 l) fun l' => go st f l' 4 false M else go st f l 4 true M
    | _ => none
  | f + 1, l, g, false, M =>
    match g with
    | 2 => bif st l then some (l, true, M) else fn (M ||| 1 <<< c6 l) fun M' => go st f l 5 false M'
    | 3 => bif tb 2 l then fl (sw 1 l) fun l' => go st f l' 2 true M else go st f l 2 false M
    | 4 => bif tb 3 l then fl (sw 2 l) fun l' => go st f l' 3 true M else go st f l 3 false M
    | 5 => bif tb 4 l then fl (sw 3 l) fun l' => go st f l' 4 true M else go st f l 4 false M
    | _ => none

theorem c6_inj {x y : W} (hx : x ∈ G 6) (hy : y ∈ G 6) (h : c6 (word 8 x) = c6 (word 8 y)) : x = y := by
  have key : ∀ z ∈ G 6, ∀ i, z i < 8 ∨ 8 ≤ i := by
    intro z hz i
    by_cases hi : 8 ≤ i
    · exact .inr hi
    · left; by_contra hc
      have := z.injective (hz (z i) (.inr (by omega))); omega
  have h' : (x 1 + 1) + 8 * ((x 2 + 1) + 8 * ((x 3 + 1) + 8 * ((x 4 + 1) + 8 * ((x 5 + 1) + 8 * (x 6 + 1))))) =
      (y 1 + 1) + 8 * ((y 2 + 1) + 8 * ((y 3 + 1) + 8 * ((y 4 + 1) + 8 * ((y 5 + 1) + 8 * (y 6 + 1))))) := h
  have no7 : ∀ z ∈ G 6, ∀ i, i ≤ 6 → z i ≤ 6 := by
    intro z hz i hi
    by_contra hc
    have := z.injective (hz (z i) (.inr (by omega))); omega
  have X := fun i hi => no7 x hx i hi
  have Y := fun i hi => no7 y hy i hi
  have X1 := X 1 (by omega); have X2 := X 2 (by omega); have X3 := X 3 (by omega)
  have X4 := X 4 (by omega); have X5 := X 5 (by omega); have X6 := X 6 (by omega)
  have Y1 := Y 1 (by omega); have Y2 := Y 2 (by omega); have Y3 := Y 3 (by omega)
  have Y4 := Y 4 (by omega); have Y5 := Y 5 (by omega); have Y6 := Y 6 (by omega)
  ext i
  by_cases h0 : i = 0 ∨ 6 < i
  · rw [hx i h0, hy i h0]
  · obtain h1 | h1 | h1 | h1 | h1 | h1 : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    all_goals subst h1; omega

def SpB : Set W := {x | ∃ a ∈ BB, InSet a.z (a.t 4) (bB a) x}

theorem jsW_lt : ∀ i < 4, ∀ p < 12, ∀ j ∈ jsW (itemOf i) p, j < 7 := by decide +kernel
theorem BB_iff {a : Item} : a ∈ BB ↔ ∃ i < 4, a = itemOf i := by
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩
    · exact ⟨3, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))

theorem stop_sound {x : W} (h : stop (word 8 x) = false) : x ∉ SpB := by
  rintro ⟨a, ha, p, hp, rfl⟩
  obtain ⟨i, hi, rfl⟩ := BB_iff.1 ha
  rw [wd_jsW, word_pr (jsW_lt i hi p hp)] at h
  have : c6 (evl (jsW (itemOf i) p)) ∈ spcL := by
    rw [← spc_eq]
    simp only [spc, mem_flatMap, mem_range, mem_map]
    refine ⟨i, hi, p / 2, by omega, ?_⟩
    unfold jsW; rw [show 2 * (p / 2) / 4 = p / 4 by omega, show 2 * (p / 2) / 2 % 2 = p / 2 % 2 by omega]
  simp only [stop, any_eq_false] at h
  exact h _ this (Nat.beq_refl _)

abbrev N6 := Net 4 (G 6 : Set W) Tb SpB

/-- what a run of `go` proves -/
theorem go_sound {st : List ℕ → Bool} (hst : ∀ x ∈ G 6, st (word 8 x) = false → x ∉ SpB) :
    ∀ (f : ℕ) (x : W) (g : ℕ) (d : Bool) (M : ℕ) (l' : List ℕ) (e : Bool) (M' : ℕ), x ∈ G 6 →
      go st f (word 8 x) g d M = some (l', e, M') →
      (∃ x' ∈ G 6, word 8 x' = l' ∧ Conn N6 (x, g, d) (if e then (x', 1, true) else (x', 5, false))) ∧
      ∀ y ∈ G 6, M'.testBit (c6 (word 8 y)) = true → M.testBit (c6 (word 8 y)) = true ∨ Conn N6 (x, g, d) (y, 1, true) := by
  have mb : ∀ (M : ℕ) (x y : W), x ∈ G 6 → y ∈ G 6 →
      (M ||| 1 <<< c6 (word 8 x)).testBit (c6 (word 8 y)) = true → M.testBit (c6 (word 8 y)) = true ∨ x = y := by
    intro M x y hx hy h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    refine h.imp id fun h => ?_
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at h
    exact c6_inj hx hy (by simpa using h)
  have sG : ∀ j, 1 ≤ j → j ≤ 5 → ∀ x ∈ G 6, x * s j ∈ G 6 := fun j h1 h2 x hx => mul_mem hx (s_mem h1 (by omega))
  intro f
  induction f with
  | zero => intro x g d M l' e M' _ h; simp [go] at h
  | succ f ih =>
    -- continue after one step
    have cont : ∀ {x : W} {v : Vx} {x1 : W} {g1 d1 M l' e M'}, x1 ∈ G 6 → Conn N6 v (x1, g1, d1) →
        go st f (word 8 x1) g1 d1 M = some (l', e, M') →
        (∃ x' ∈ G 6, word 8 x' = l' ∧ Conn N6 v (if e then (x', 1, true) else (x', 5, false))) ∧
        ∀ y ∈ G 6, M'.testBit (c6 (word 8 y)) = true → M.testBit (c6 (word 8 y)) = true ∨ Conn N6 v (y, 1, true) := by
      intro _ v x1 g1 d1 M l' e M' hx1 c h
      obtain ⟨⟨x', h1, h2, h3⟩, h4⟩ := ih x1 g1 d1 M l' e M' hx1 h
      exact ⟨⟨x', h1, h2, c.trans h3⟩, fun y hy hb => (h4 y hy hb).imp id fun h => c.trans h⟩
    have bd : ∀ x ∈ G 6, ∀ g, 1 ≤ g → g ≤ 4 → Conn N6 (x, g, true) (x, g + 1, false) := fun x hx g h1 h2 =>
      .of (.bead x g hx h1 h2)
    have no : ∀ {x : W} {g}, tb g (word 8 x) = false → (x, g) ∉ Tb := fun h h' => by
      have := h'.2; dsimp only at this; rw [h] at this; cases this
    intro x g d M l' e M' hx h
    have right : ∀ g, 1 ≤ g → g ≤ 3 → (bif tb (g + 1) (word 8 x) then fl (sw (g + 2) (word 8 x)) fun l' => go st f l' (g + 1) false M
        else go st f (word 8 x) (g + 1) true M) = some (l', e, M') →
        (∃ x' ∈ G 6, word 8 x' = l' ∧ Conn N6 (x, g, true) (if e then (x', 1, true) else (x', 5, false))) ∧
        ∀ y ∈ G 6, M'.testBit (c6 (word 8 y)) = true → M.testBit (c6 (word 8 y)) = true ∨ Conn N6 (x, g, true) (y, 1, true) := by
      intro g h1 h2 h
      cases ht : tb (g + 1) (word 8 x)
      · rw [ht] at h
        exact cont (x := x) hx ((bd x hx g h1 (by omega)).trans (.of (.str x (g + 1) hx (by omega) (by omega) (no ht)))) h
      · rw [ht] at h
        simp only [Bool.cond_true, fl_eq] at h
        rw [← word_s (by omega)] at h
        exact cont (x := x) (sG _ (by omega) (by omega) x hx) ((bd x hx g h1 (by omega)).trans (.of (.tl x g hx ⟨hx, ht⟩))) h
    have left : ∀ g, 1 ≤ g → g ≤ 3 → (bif tb (g + 1) (word 8 x) then fl (sw g (word 8 x)) fun l' => go st f l' (g + 1) true M
        else go st f (word 8 x) (g + 1) false M) = some (l', e, M') →
        (∃ x' ∈ G 6, word 8 x' = l' ∧ Conn N6 (x, g + 2, false) (if e then (x', 1, true) else (x', 5, false))) ∧
        ∀ y ∈ G 6, M'.testBit (c6 (word 8 y)) = true → M.testBit (c6 (word 8 y)) = true ∨ Conn N6 (x, g + 2, false) (y, 1, true) := by
      intro g h1 h2 h
      cases ht : tb (g + 1) (word 8 x)
      · rw [ht] at h
        exact cont (x := x) hx ((bd x hx (g + 1) (by omega) (by omega)).symm.trans
          (Conn.of (.str x (g + 1) hx (by omega) (by omega) (no ht))).symm) h
      · rw [ht] at h
        simp only [Bool.cond_true, fl_eq] at h
        rw [← word_s (by omega)] at h
        exact cont (x := x) (sG _ (by omega) (by omega) x hx) ((bd x hx (g + 1) (by omega) (by omega)).symm.trans
          (.of (.tr x g hx ⟨hx, ht⟩))) h
    cases d
    · -- to the left
      unfold go at h
      split at h
      · cases hs : st (word 8 x)
        · rw [hs] at h
          simp only [Bool.cond_false, fn_eq] at h
          have c1 : Conn N6 (x, 2, false) (x, 1, true) := (bd x hx 1 (by omega) (by omega)).symm
          have c2 : Conn N6 (x, 2, false) (x, 5, false) := c1.trans (Conn.of (.arc x hx (hst x hx hs))).symm
          obtain ⟨h1, h2⟩ := cont (x := x) hx c2 h
          refine ⟨h1, fun y hy hb => ?_⟩
          rcases h2 y hy hb with h3 | h3
          · rcases mb M x y hx hy h3 with h4 | rfl
            · exact .inl h4
            · exact .inr c1
          · exact .inr h3
        · rw [hs] at h
          simp only [Bool.cond_true, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨⟨x, hx, rfl, (bd x hx 1 (by omega) (by omega)).symm⟩, fun y _ h => .inl h⟩
      · exact left 1 (by omega) (by omega) h
      · exact left 2 (by omega) (by omega) h
      · exact left 3 (by omega) (by omega) h
      · cases h
    · unfold go at h
      split at h
      · cases hs : st (word 8 x)
        · rw [hs] at h
          simp only [Bool.cond_false, fn_eq] at h
          have c2 : Conn N6 (x, 4, true) (x, 1, true) :=
            (bd x hx 4 (by omega) (by omega)).trans (.of (.arc x hx (hst x hx hs)))
          obtain ⟨h1, h2⟩ := cont (x := x) hx c2 h
          refine ⟨h1, fun y hy hb => ?_⟩
          rcases h2 y hy hb with h3 | h3
          · rcases mb M x y hx hy h3 with h4 | rfl
            · exact .inl h4
            · exact .inr c2
          · exact .inr h3
        · rw [hs] at h
          simp only [Bool.cond_true, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨⟨x, hx, rfl, bd x hx 4 (by omega) (by omega)⟩, fun y _ h => .inl h⟩
      · exact right 1 (by omega) (by omega) h
      · exact right 2 (by omega) (by omega) h
      · exact right 3 (by omega) (by omega) h
      · cases h

/-! ## The 24 arcs between the ports -/

/-- six-set, point, six-set, point -/
def arcs : List (ℕ × ℕ × ℕ × ℕ) := [(1, 0, 1, 5), (1, 1, 1, 3), (1, 2, 1, 11), (1, 4, 1, 9), (1, 6, 1, 8), (0, 0, 0, 5), (0, 1, 0, 3), (0, 2, 0, 11), (0, 4, 0, 9), (0, 6, 0, 8), (0, 7, 3, 2), (0, 10, 1, 10), (2, 0, 2, 5), (2, 1, 2, 3), (2, 2, 2, 11), (2, 4, 2, 9), (2, 6, 1, 7), (2, 7, 2, 10), (2, 8, 3, 8), (3, 0, 3, 5), (3, 1, 3, 7), (3, 3, 3, 10), (3, 4, 3, 9), (3, 6, 3, 11)]

def runArc (a : ℕ × ℕ × ℕ × ℕ) : Option (List ℕ × Bool × ℕ) :=
  fl (evl (jsW (itemOf a.1) a.2.1)) fun l => bif a.2.1 % 2 == 1 then go stop 600 l 5 false 0 else go stop 600 l 1 true 0

def arcTest (a : ℕ × ℕ × ℕ × ℕ) : Bool :=
  match runArc a with
  | none => false
  | some r => Nat.beq (c6 r.1) (c6 (evl (jsW (itemOf a.2.2.1) a.2.2.2))) && (r.2.1 == (a.2.2.2 % 2 == 0))

def seen (a : ℕ × ℕ × ℕ × ℕ) : ℕ := match runArc a with
  | none => 0
  | some r => r.2.2

theorem arcs_small : ∀ a ∈ arcs, a.1 < 4 ∧ a.2.1 < 12 ∧ a.2.2.1 < 4 ∧ a.2.2.2 < 12 := by decide +kernel
theorem arcs_ok : arcs.all arcTest = true := by decide +kernel
/-- together the arcs pass every word -/
theorem arcs_all : fn (arcs.foldl (fun M a => M ||| seen a) 0) (fun M => chk (fun l => stop l || M.testBit (c6 l)) 6 []) = true := by
  decide +kernel

def P6 (i : ℕ) : Port Vx := port (itemOf i).z ((itemOf i).t 4) 5 (bB (itemOf i)) ((itemOf i).ty T0 T0)

theorem jsW_G {i p : ℕ} (hi : i < 4) (hp : p < 12) : pr (jsW (itemOf i) p) ∈ G 6 := by
  rw [mem_G6]
  have h1 := jsW_lt i hi p hp
  have h2 : ∀ i < 4, ∀ p < 12, (evl (jsW (itemOf i) p))[0]? = some 1 ∧ (evl (jsW (itemOf i) p))[7]? = some 8 := by
    decide +kernel
  have h3 := h2 i hi p hp
  rw [← word_pr h1, word_get (by omega), word_get (by omega)] at h3
  simp only [Option.some.injEq] at h3
  exact ⟨pr_sup h1, by omega, by omega⟩

theorem P6_f (i p : ℕ) : (P6 i).f p = if p % 2 = 1 then (pr (jsW (itemOf i) p), 5, false) else (pr (jsW (itemOf i) p), 1, true) := by
  show pt 5 (wd _ _ _ p) p = _
  rw [wd_jsW]; rfl

theorem arc_conn {a : ℕ × ℕ × ℕ × ℕ} (ha : a ∈ arcs) : Conn N6 ((P6 a.1).f a.2.1) ((P6 a.2.2.1).f a.2.2.2) ∧
    ∀ y ∈ G 6, (seen a).testBit (c6 (word 8 y)) = true → Conn N6 ((P6 a.1).f a.2.1) (y, 1, true) := by
  obtain ⟨h1, h2, h3, h4⟩ := arcs_small a ha
  have h := all_eq_true.1 arcs_ok a ha
  unfold arcTest at h
  have e := P6_f a.1 a.2.1
  have hw := word_pr (jsW_lt _ h1 _ h2)
  have hG := jsW_G h1 h2
  cases hr : runArc a with
  | none => rw [hr] at h; cases h
  | some r =>
    obtain ⟨l', e', M'⟩ := r
    rw [hr] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h5, h6⟩ := h
    have hse : seen a = M' := by unfold seen; rw [hr]
    have main : ∀ g d, go stop 600 (word 8 (pr (jsW (itemOf a.1) a.2.1))) g d 0 = some (l', e', M') →
        (P6 a.1).f a.2.1 = (pr (jsW (itemOf a.1) a.2.1), g, d) →
        Conn N6 ((P6 a.1).f a.2.1) ((P6 a.2.2.1).f a.2.2.2) ∧
        ∀ y ∈ G 6, (seen a).testBit (c6 (word 8 y)) = true → Conn N6 ((P6 a.1).f a.2.1) (y, 1, true) := by
      intro g d hgo hf
      obtain ⟨⟨x', q1, q2, q3⟩, q4⟩ := go_sound (fun x _ h => stop_sound h) _ _ _ _ _ _ _ _ hG hgo
      rw [hf, hse]
      refine ⟨?_, fun y hy hb => (q4 y hy hb).resolve_left (by simp)⟩
      have hx' : x' = pr (jsW (itemOf a.2.2.1) a.2.2.2) := by
        refine c6_inj q1 (jsW_G h3 h4) ?_
        rw [q2, word_pr (jsW_lt _ h3 _ h4)]
        exact Nat.eq_of_beq_eq_true h5
      rw [P6_f, ← hx']
      cases e'
      · have : a.2.2.2 % 2 = 1 := by simp at h6; omega
        simpa [this] using q3
      · have : a.2.2.2 % 2 = 0 := by simp at h6; omega
        simpa [this] using q3
    unfold runArc at hr
    rw [fl_eq, ← hw] at hr
    by_cases hp : a.2.1 % 2 = 1
    · rw [show (a.2.1 % 2 == 1) = true by simpa using hp] at hr
      exact main 5 false hr (by rw [e]; simp [hp])
    · rw [show (a.2.1 % 2 == 1) = false by simpa using hp] at hr
      exact main 1 true hr (by rw [e]; simp [hp])

end Flips2
