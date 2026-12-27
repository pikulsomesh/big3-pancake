import Pgl2.FamilyBig

/-! Finite checks for the dense family over `ZMod p`. The lines are numbered `0, …, p`: line `i < p` is spanned by
`(i, 1)` and line `p` by `(1, 0)`. The points are the pairs `(i, j)`, `i ≠ j`. Sets of points and the set of squares are
stored as the binary digits of a number. The checks are functions with values in `Bool`, evaluated by the kernel. -/

namespace Pgl2

universe u

open TheoremD (Invs)
open HardCase PathTheorem LargeOdd
open scoped MatrixGroups
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

/-! ### The checks -/

/-- `[i, j]` modulo `p` -/
def brn (p i j : ℕ) : ℕ := if i = j then 0 else if i = p then 1 else if j = p then p - 1 else i + (p - j)

/-- the triple of lines is positively oriented -/
def orb (M p i j k : ℕ) : Bool := M.testBit (brn p i j * brn p j k * brn p k i % p)

/-- `M` is the set of nonzero squares -/
def goodMask (M p : ℕ) : Bool :=
  ((List.range p).all fun x => !M.testBit x || (List.range p).any fun w => w != 0 && w * w % p == x) &&
  (List.range p).all fun w => w == 0 || M.testBit (w * w % p)

/-- an upper bound for the distance of the point `(i, j)` from the point `D = (p, 0)` -/
def dB (M p i j : ℕ) : ℕ :=
  if i = p ∧ j = 0 then 0
  else if (i = 0 ∧ orb M p p 0 j) ∨ (j = p ∧ orb M p p 0 i) then 1
  else if j = 0 ∨ i = p ∨ (orb M p p 0 i ∧ orb M p 0 i j) ∨ (orb M p p 0 j ∧ orb M p j p i) then 2
  else if orb M p i j 0 ∨ orb M p p i j ∨ orb M p p 0 j ∨ orb M p p 0 i then 3
  else if ((List.range p).any fun r => (orb M p p 0 r && orb M p 0 r i && orb M p r i j) ||
      (orb M p p 0 r && orb M p r p j && orb M p j r i)) then 3
  else 4

/-- `f 0 + ⋯ + f (n - 1)` -/
def tot (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => tot f n + f n

/-- the sum of the distances is small -/
def distOk (M p : ℕ) : Bool :=
  Nat.ble (8 * tot (fun i => tot (fun j => if i = j then 0 else dB M p i j) (p + 1)) (p + 1))
    ((p - 1) / 2 * ((p + 1) * p))

/-- the number of the point `(i, j)` -/
def cd (p i j : ℕ) : ℕ := i * (p + 1) + j

/-- `l` is a list of hexagons, each of which joins two new points to the set `W`, and in the end all points
are in the set. The number `t` stands for the triple with the digits of `t` to the base `p + 1`. -/
def run (M p : ℕ) : List ℕ → ℕ → Bool
  | [], W => (List.range (p + 1)).all fun i => (List.range (p + 1)).all fun j => i == j || W.testBit (cd p i j)
  | t :: l, W =>
    let i := t / (p + 1) / (p + 1); let j := t / (p + 1) % (p + 1); let k := t % (p + 1)
    Nat.ble i p && orb M p i j k && W.testBit (cd p i j) && !W.testBit (cd p j k) && !W.testBit (cd p k i) &&
      run M p l (W ||| 2 ^ cd p j k ||| 2 ^ cd p k i)

/-- the line through `(x, z)` -/
def ln (p x z : ℕ) : ℕ := if z % p = 0 then p else x * z ^ (p - 2) % p

/-- the point of the matrix `(x y; z t)` -/
def code (M p x y z t : ℕ) : ℕ :=
  if M.testBit ((x * t + (p - y * z % p)) % p) then cd p (ln p x z) (ln p y t) else cd p (ln p y t) (ln p x z)

/-- The matrix of `(abac)ᵏ` and the points of the loop up to there. -/
def loop (M p s : ℕ) : ℕ → (ℕ × ℕ × ℕ × ℕ) × ℕ
  | 0 => ((1, 0, 0, 1), 0)
  | k + 1 =>
    match loop M p s k with
    | ((x, y, z, t), W) =>
      -- `abac = (-1 s; -1 0)`
      (((x + y) * (p - 1) % p, x * s % p, (z + t) * (p - 1) % p, z * s % p),
        W ||| 2 ^ code M p x y z t ||| 2 ^ code M p (x + y) (y * (p - 1)) (z + t) (t * (p - 1)))

/-- The loop has `k` turns and the forest `l` exists. -/
def chk (M p s k : ℕ) (l : List ℕ) : Bool :=
  match loop M p s k with
  | ((x, y, z, t), W) => y == 0 && z == 0 && x == t && x != 0 && Nat.ble 1 k && run M p l W

/-- Every `s` of order `m` has a forest in the table. -/
def tableOk (M p m : ℕ) (T : List (ℕ × ℕ × List ℕ)) : Bool :=
  (List.range p).all fun s => s ^ m % p != 1 || ((List.range m).any fun d => d != 0 && s ^ d % p == 1) ||
    T.any fun e => e.1 == s && chk M p s e.2.1 e.2.2

/-! ### What they say -/

variable {p : ℕ} [hp : Fact p.Prime]

/-- the line number `i` -/
def L (p i : ℕ) : ZMod p × ZMod p := if i = p then (1, 0) else ((i : ZMod p), 1)

lemma L_top : L p p = (1, 0) := by simp [L]
lemma L_lt {i : ℕ} (h : i < p) : L p i = ((i : ZMod p), 1) := by simp [L, h.ne]
lemma L_zero : L p 0 = (0, 1) := by rw [L_lt hp.out.pos]; simp

lemma cast_br {i j : ℕ} (hi : i ≤ p) (hj : j ≤ p) : ((brn p i j : ℕ) : ZMod p) = bk (L p i) (L p j) := by
  unfold brn
  split_ifs with h1 h2 h3
  · rw [h1, bk_self]; simp
  · rw [h2, L_top, L_lt (by omega)]; simp [bk]
  · rw [h3, L_top, L_lt (by omega)]
    simp [bk, Nat.cast_sub hp.out.one_le]
  · rw [L_lt (by omega), L_lt (by omega)]
    simp [bk, Nat.cast_sub hj]; ring

lemma mask_sq {M : ℕ} (hM : goodMask M p = true) {x : ℕ} (h : M.testBit (x % p) = true) : Sq (x : ZMod p) := by
  have hx := Nat.mod_lt x hp.out.pos
  simp only [goodMask, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', bne_iff_ne, beq_iff_eq] at hM
  obtain ⟨w, hw, h1, h2⟩ := (hM.1 _ hx).resolve_left (by rw [h]; simp)
  refine ⟨w, ?_, ?_⟩
  · rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => h1 (Nat.eq_zero_of_dvd_of_lt h hw)
  · rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
    exact h2.symm

lemma mask_of_sq {M : ℕ} (hM : goodMask M p = true) {x : ℕ} (h : Sq (x : ZMod p)) : M.testBit (x % p) = true := by
  obtain ⟨w, w0, hw⟩ := h
  simp only [goodMask, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at hM
  have h1 := (hM.2 w.val (ZMod.val_lt w)).resolve_left (by rwa [ZMod.val_eq_zero])
  have h2 : x % p = w.val * w.val % p := by
    rw [← ZMod.natCast_eq_natCast_iff']; push_cast; rw [ZMod.natCast_zmod_val]; exact hw
  rw [h2]; exact h1

lemma orb_ori {M : ℕ} (hM : goodMask M p = true) {i j k : ℕ} (hi : i ≤ p) (hj : j ≤ p) (hk : k ≤ p)
    (h : orb M p i j k = true) : Ori (L p i) (L p j) (L p k) := by
  have := mask_sq hM h
  push_cast at this
  rwa [cast_br hi hj, cast_br hj hk, cast_br hk hi] at this

lemma bk_L {i j : ℕ} (hi : i ≤ p) (hj : j ≤ p) (h : i ≠ j) : bk (L p i) (L p j) ≠ 0 := by
  rw [← cast_br hi hj, Ne, ZMod.natCast_eq_zero_iff]
  have h2 := hp.out.two_le
  have : brn p i j ≠ 0 ∧ brn p i j < 2 * p ∧ brn p i j ≠ p := by
    unfold brn; split_ifs <;> omega
  rintro ⟨k, hk⟩
  rcases k with _ | _ | k
  · omega
  · omega
  · nlinarith [this.2.1]

/-- Every line has a number. -/
lemma exists_L (P : ZMod p × ZMod p) (hP : P ≠ 0) : ∃ i ≤ p, ∃ l : ZMod p, l ≠ 0 ∧ P = l • L p i := by
  by_cases h : P.2 = 0
  · refine ⟨p, le_rfl, P.1, fun h' => hP (Prod.ext h' h), ?_⟩
    rw [L_top]; exact Prod.ext (by simp) (by simp [h])
  · refine ⟨(P.1 / P.2).val, (ZMod.val_lt _).le, P.2, h, ?_⟩
    rw [L_lt (ZMod.val_lt _), ZMod.natCast_zmod_val]
    exact Prod.ext (by simp; field_simp) (by simp)

/-- the pairs of different lines -/
def prs (p : ℕ) : Finset (ℕ × ℕ) := (Finset.range (p + 1)).offDiag

omit hp in
lemma mem_prs {i j : ℕ} : (i, j) ∈ prs p ↔ i ≤ p ∧ j ≤ p ∧ i ≠ j := by
  simp [prs, Finset.mem_offDiag, Nat.lt_succ_iff]

lemma card_prs : (prs p).card = (p + 1) * p := by
  rw [prs, Finset.offDiag_card, Finset.card_range]
  rw [← Nat.mul_sub_one]; rfl

omit hp in
lemma tot_eq (f : ℕ → ℕ) (n : ℕ) : tot f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tot, ih, Finset.sum_range_succ]

variable {G : Type u} [Group G] {f : G →* PGL(2, ZMod p)} {a b c : G} {s : ZMod p}

namespace Fam
variable (K : Fam f a b c s)
include K

/-- The numbering of the points. -/
lemma exists_num [Finite G] (hd : Dif (ZMod p)) :
    ∃ g : ℕ × ℕ → G ⧸ Subgroup.closure ({b, c} : Set G),
      (∀ i j, (i, j) ∈ prs p → On f b c (L p i) (L p j) (g (i, j))) ∧ Set.InjOn g (prs p) ∧
      ∀ z, ∃ x ∈ prs p, g x = z := by
  have h : ∀ x : ℕ × ℕ, ∃ z, x ∈ prs p → On f b c (L p x.1) (L p x.2) z := by
    rintro ⟨i, j⟩
    by_cases h : (i, j) ∈ prs p
    · obtain ⟨h1, h2, h3⟩ := mem_prs.1 h
      obtain ⟨z, hz, -⟩ := K.near_four hd (bk_L h1 h2 h3)
      exact ⟨z, fun _ => hz⟩
    · exact ⟨((1 : G) : G ⧸ _), fun h' => absurd h' h⟩
  choose g hg using h
  refine ⟨g, fun i j => hg (i, j), ?_, fun z => ?_⟩
  · rintro ⟨i, j⟩ hx ⟨i', j'⟩ hy he
    obtain ⟨h1, h2⟩ := K.on_conv (hg _ hx) (by rw [he]; exact hg _ hy)
    obtain ⟨a1, a2, -⟩ := mem_prs.1 hx
    obtain ⟨b1, b2, -⟩ := mem_prs.1 hy
    have e1 : i = i' := by by_contra h; exact bk_L a1 b1 h h1
    have e2 : j = j' := by by_contra h; exact bk_L a2 b2 h h2
    rw [e1, e2]
  · obtain ⟨P, Q, h1, h2⟩ := K.exists_on z
    obtain ⟨i, hi, l, l0, rfl⟩ := exists_L P (left_ne h1)
    obtain ⟨j, hj, k, k0, rfl⟩ := exists_L Q (right_ne h1)
    have h3 := h2.smul l0 k0 rfl rfl
    have h4 : (i, j) ∈ prs p := mem_prs.2 ⟨hi, hj, by rintro rfl; rw [bk_smul, bk_smul', bk_self] at h1; simp at h1⟩
    exact ⟨_, h4, K.on_uniq (hg _ h4) h3⟩

lemma near_dB [Finite G] (hd : Dif (ZMod p)) {M : ℕ} (hM : goodMask M p = true) {i j : ℕ} (hi : i ≤ p) (hj : j ≤ p)
    (h : i ≠ j) : Near f a b c (dB M p i j) (L p i) (L p j) := by
  have p0 := hp.out.pos
  have n0 : Near f a b c 0 (L p p) (L p 0) := by rw [L_top, L_zero]; exact K.near_one
  have O : ∀ {i j k}, i ≤ p → j ≤ p → k ≤ p → orb M p i j k = true → Ori (L p i) (L p j) (L p k) :=
    fun hi hj hk => orb_ori hM hi hj hk
  have ne := bk_L (p := p) hi hj h
  have ne0 := bk_L (p := p) le_rfl (Nat.zero_le p) p0.ne'
  unfold dB
  split_ifs with h1 h2 h3 h4 h5
  · rw [h1.1, h1.2]; exact n0
  · rcases h2 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · exact (K.near_step n0 (O le_rfl (Nat.zero_le _) hj h2)).1
    · exact (K.near_step n0 (O le_rfl (Nat.zero_le _) hi h2)).2
  · rcases h3 with rfl | rfl | ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact K.near_left hd n0 ne0 ne
    · exact K.near_right hd n0 ne0 ne
    · exact (K.near_step (K.near_step n0 (O le_rfl (Nat.zero_le _) hi h2)).1 (O (Nat.zero_le _) hi hj h3)).1
    · exact (K.near_step (K.near_step n0 (O le_rfl (Nat.zero_le _) hj h2)).2 (O hj le_rfl hi h3)).2
  · have nz : ∀ {i j k}, i ≤ p → j ≤ p → k ≤ p → orb M p i j k = true →
        bk (L p i) (L p j) ≠ 0 ∧ bk (L p j) (L p k) ≠ 0 ∧ bk (L p k) (L p i) ≠ 0 := by
      intro i j k hi hj hk h
      have := (O hi hj hk h).ne
      exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul this), right_ne_zero_of_mul (left_ne_zero_of_mul this),
        right_ne_zero_of_mul this⟩
    rcases h4 with h4 | h4 | h4 | h4
    · have h6 := nz hi hj (Nat.zero_le _) h4
      exact (K.near_step (K.near_left hd n0 ne0 h6.2.1) (O hi hj (Nat.zero_le _) h4).rot).2
    · have h6 := nz le_rfl hi hj h4
      exact (K.near_step (K.near_right hd n0 ne0 h6.1) (O le_rfl hi hj h4)).1
    · have h6 := nz le_rfl (Nat.zero_le _) hj h4
      exact K.near_left hd (K.near_step n0 (O le_rfl (Nat.zero_le _) hj h4)).1 h6.2.1 ne
    · have h6 := nz le_rfl (Nat.zero_le _) hi h4
      exact K.near_right hd (K.near_step n0 (O le_rfl (Nat.zero_le _) hi h4)).2 h6.2.2 ne
  · simp only [List.any_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true] at h5
    obtain ⟨r, hr, ⟨⟨h5, h6⟩, h7⟩ | ⟨⟨h5, h6⟩, h7⟩⟩ := h5
    · exact (K.near_step (K.near_step (K.near_step n0 (O le_rfl (Nat.zero_le _) hr.le h5)).1
        (O (Nat.zero_le _) hr.le hi h6)).1 (O hr.le hi hj h7)).1
    · exact (K.near_step (K.near_step (K.near_step n0 (O le_rfl (Nat.zero_le _) hr.le h5)).2
        (O hr.le le_rfl hj h6)).2 (O hj hr.le hi h7)).2
  · exact K.near_four hd ne

/-- The Hamilton cycle, if the count of the distances succeeds. -/
lemma hamilton_of_distOk [Fintype G] [DecidableEq G] (hd : Dif (ZMod p)) {M : ℕ} (hM : goodMask M p = true)
    (hs : orderOf s = (p - 1) / 2) (h12 : 12 ≤ (p - 1) / 2) (h : distOk M p = true) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  obtain ⟨g, g1, g2, g3⟩ := K.exists_num hd
  have hu : (Finset.univ : Finset (G ⧸ Subgroup.closure ({b, c} : Set G))) = (prs p).image g := by
    ext z; simpa using g3 z
  refine K.hamilton_of_dist (hs ▸ h12) ?_
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, hu, Finset.card_image_of_injOn g2, card_prs, hs,
    Finset.sum_image g2]
  refine le_trans (Nat.mul_le_mul_left 8 ?_) (Nat.le_of_ble_eq_true h)
  rw [tot_eq]
  simp_rw [tot_eq]
  rw [← Finset.sum_product', prs, ← Finset.sum_filter_add_sum_filter_not (Finset.range (p + 1) ×ˢ Finset.range (p + 1))
    (fun x => x.1 ≠ x.2)]
  refine le_trans ?_ (Nat.le_add_right _ _)
  rw [show (Finset.range (p + 1)).offDiag = (Finset.range (p + 1) ×ˢ Finset.range (p + 1)).filter (fun x => x.1 ≠ x.2) by
    ext x; simp [Finset.mem_offDiag, and_assoc]]
  refine Finset.sum_le_sum ?_
  rintro ⟨i, j⟩ hx
  have h1 : (i, j) ∈ prs p := by simpa [prs, Finset.mem_offDiag, and_assoc] using hx
  obtain ⟨hi, hj, hij⟩ := mem_prs.1 h1
  obtain ⟨z, hz, h2⟩ := K.near_dB hd hM hi hj hij
  rw [K.on_uniq (g1 _ _ h1) hz, if_neg hij]
  exact h2

end Fam
end Pgl2
