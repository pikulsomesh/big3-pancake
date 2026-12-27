import FaceAny.Low

/-! The account of the parts (`lovasz/FACE_ALL.md`, with one weight for all degrees). A two-part triple is paid by the part with two of its points. -/

namespace FaceAny

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Face (nZ)
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {s : V} {w n : ℚ}
  {Z : Finset V} {e o : ℕ}

section
variable (N : Normal τ e o)

/-- the points of a part -/
noncomputable def PY (Y : N.P) : Finset V := univ.filter fun x => N.π x = Y

lemma mem_PY {Y : N.P} {x : V} : x ∈ PY N Y ↔ N.π x = Y := by simp [PY]

lemma ct_eq (Y : N.P) (t : T) : ct N Y t = np τ (PY N Y) t := by
  rw [ct, np]; congr 1; ext x; simp [PY]

lemma card_PY (Y : N.P) : (PY N Y).card = sz N Y := rfl

lemma PY_disj {Y Y' : N.P} (h : Y ≠ Y') : Disjoint (PY N Y) (PY N Y') :=
  disjoint_left.2 fun x hx hx' => h (((mem_PY N).1 hx).symm.trans ((mem_PY N).1 hx'))

/-- unblocked triples with two points in `Y` -/
noncomputable def qq (w : ℚ) (Z : Finset V) (Y : N.P) : ℚ :=
  μ w fun t => if nZ τ Z t ≤ 1 ∧ ct N Y t = 2 then 1 else 0
/-- unblocked triples with one point in `Y` and two in another part -/
noncomputable def gg (w : ℚ) (Z : Finset V) (Y : N.P) : ℚ :=
  μ w fun t => if nZ τ Z t ≤ 1 ∧ ct N Y t = 1 ∧ (im N t).card = 2 then 1 else 0
/-- those with two points in the special part, none in `Z` -/
noncomputable def g0 (w : ℚ) (Z : Finset V) (s : V) (Y : N.P) : ℚ :=
  μ w fun t => if nZ τ Z t = 0 ∧ ct N Y t = 1 ∧ ct N (N.π s) t = 2 then 1 else 0
/-- triples inside `Y` -/
noncomputable def ee (w : ℚ) (Z : Finset V) (Y : N.P) : ℚ :=
  μ w fun t => if nZ τ Z t ≤ 1 ∧ ct N Y t = 3 then 1 else 0
/-- blocked incidences of `Y` -/
noncomputable def bP (w : ℚ) (Z : Finset V) (Y : N.P) : ℚ :=
  μ w fun t => if 2 ≤ nZ τ Z t then ct N Y t else 0
/-- incidences of `Y` with triples that avoid `Z` -/
noncomputable def fP (w : ℚ) (Z : Finset V) (Y : N.P) : ℚ :=
  μ w fun t => if nZ τ Z t = 0 then ct N Y t else 0
/-- incidences of `Y` with the three-part triples of a block -/
noncomputable def tt (w : ℚ) (B : Finset N.P) (Y : N.P) : ℚ :=
  μ w fun t => if In3 N B t then ct N Y t else 0
/-- the same for the points of the special part outside `Z` -/
noncomputable def ta (w : ℚ) (Z : Finset V) (s : V) (B : Finset N.P) : ℚ :=
  μ w fun t => if In3 N B t then ct N (N.π s) t - nZ τ Z t else 0
/-- unblocked incidences of `Y` outside the block -/
noncomputable def cc (w : ℚ) (Z : Finset V) (B : Finset N.P) (Y : N.P) : ℚ :=
  μ w fun t => if nZ τ Z t ≤ 1 ∧ ¬ In3 N B t then ct N Y t else 0
/-- triples with two points in `Y` and one in `S` -/
noncomputable def hh (w : ℚ) (s : V) (S Y : N.P) : ℚ :=
  μ w fun t => if ct N Y t = 2 ∧ ct N S t = 1 ∧ Y ≠ N.π s then 1 else 0
/-- the free singles: parts of one point in no block -/
noncomputable def Fr (s : V) : Finset N.P :=
  univ.filter fun Y => sz N Y = 1 ∧ Y ≠ N.π s ∧ ∀ B ∈ big N, Y ∉ B
/-- the singles in blocks -/
noncomputable def Sg (s : V) : Finset N.P :=
  univ.filter fun Y => sz N Y = 1 ∧ Y ≠ N.π s ∧ ∃ B ∈ big N, Y ∈ B
/-- the additional pay for a free single -/
noncomputable def rho (w : ℚ) (Z : Finset V) (S : N.P) : ℚ := bP N w Z S / fP N w Z S
noncomputable def XX (w : ℚ) (Z : Finset V) (s : V) (Y : N.P) : ℚ :=
  ∑ S ∈ Fr N s, rho N w Z S * hh N w s S Y
/-- the number of blocks at a part -/
noncomputable def be (Y : N.P) : ℕ := ((big N).filter fun B => Y ∈ B).card
end

/-- shares of a part with `k ≥ 3` points -/
def sh (k : ℕ) : ℚ := if k = 3 then 1 / 6 else if k = 4 then 1 / 3 else if k = 5 then 4 / 9 else 1 / 2

/-- what the part `Y` gives to the block `B` -/
noncomputable def xx (N : Normal τ e o) (w n : ℚ) (Z : Finset V) (B : Finset N.P) (Y : N.P) : ℚ :=
  if sz N Y = 1 then cc N w Z B Y - n else if sz N Y = 2 then eta n - 2 else sh (sz N Y) * tt N w B Y

/-- the value of a block -/
noncomputable def val (N : Normal τ e o) (w n : ℚ) (Z : Finset V) (s : V) (B : Finset N.P) : ℚ :=
  n * wt B.card + ∑ Y ∈ B.erase (N.π s), xx N w n Z B Y + ta N w Z s B

section
variable (H : Sys τ s w n Z) (N : Normal τ e o) (hZ : ∀ z ∈ Z, N.π z = N.π s)
include H

/-- a triple has three points -/
lemma ct_sum_le (S : Finset N.P) (t : T) : ∑ Y ∈ S, ct N Y t ≤ 3 := by
  simp only [ct_eq]
  rw [← np_biUnion S (PY N) fun i _ j _ h => PY_disj N h]
  exact np_le H _ t

lemma ct_pair {Y Y' : N.P} (h : Y ≠ Y') (t : T) : ct N Y t + ct N Y' t ≤ 3 := by
  have := ct_sum_le H N {Y, Y'} t
  rwa [sum_pair h] at this

lemma ct_tri {a b c : N.P} (h : a ≠ b) (h' : a ≠ c) (h'' : b ≠ c) (t : T) :
    ct N a t + ct N b t + ct N c t ≤ 3 := by
  have := ct_sum_le H N {a, b, c} t
  rw [sum_insert (by simp [h, h']), sum_pair h''] at this
  omega

omit H in
include hZ in
lemma nZ_le (t : T) : nZ τ Z t ≤ ct N (N.π s) t := by
  rw [← np_Z, ct_eq]
  exact np_mono (fun z hz => (mem_PY N).2 (hZ z hz)) t

omit H in
lemma ct_le_sz (Y : N.P) (t : T) : ct N Y t ≤ sz N Y := by
  rw [ct_eq, ← card_PY]
  exact card_le_card fun x hx => (mem_filter.1 hx).2

/-- the block of a three-part triple -/
lemma exists_big {t : T} (h : (im N t).card = 3) : ∃ B ∈ big N, In3 N B t := by
  obtain ⟨B, hB, hs⟩ := N.cover t (by change 2 ≤ (im N t).card; omega)
  exact ⟨B, mem_filter.2 ⟨hB, h ▸ card_le_card hs⟩, h, hs⟩

omit H in
lemma In3_unique {B C : Finset N.P} {t : T} (hB : B ∈ big N) (hC : C ∈ big N) (h : In3 N B t)
    (h' : In3 N C t) : B = C := by
  by_contra hne
  have h6 := N.inter B (mem_filter.1 hB).1 C (mem_filter.1 hC).1 hne
  have h7 := card_le_card (subset_inter h.2 h'.2)
  have := h.1
  omega

/-- the three-part triples of the blocks -/
lemma sum_In3 (f : T → ℕ) (t : T) :
    ∑ B ∈ big N, (if In3 N B t then f t else 0) = if (im N t).card = 3 then f t else 0 := by
  split_ifs with h
  · obtain ⟨B, hB, hb⟩ := exists_big H N h
    rw [sum_eq_single_of_mem B hB, ite_eq_left hb]
    exact fun C hC hne => ite_eq_right fun hc => hne (In3_unique N hC hB hc hb)
  · exact sum_eq_zero fun B _ => ite_eq_right fun h' => h h'.1

include hZ in
lemma In3_nZ {B : Finset N.P} {t : T} (h : In3 N B t) : nZ τ Z t ≤ 1 := by
  refine (nZ_le N hZ t).trans ?_
  by_cases h' : N.π s ∈ im N t
  · exact (ct_one H.card3 N h' h.1).le
  · rw [ct_zero N h']; omega

/-- the shapes of a triple at a part -/
lemma shape (Y : N.P) (t : T) : ct N Y t = 0 ∨ (ct N Y t = 1 ∧ ((im N t).card = 2 ∨ (im N t).card = 3)) ∨
    (ct N Y t = 2 ∧ (im N t).card = 2) ∨ (ct N Y t = 3 ∧ (im N t).card = 1) := by
  by_cases hY : Y ∈ im N t
  swap
  · exact Or.inl (ct_zero N hY)
  have h2 := (ct_pos N).2 hY
  have h3 := ct_le H.card3 N Y t
  have h4 := ct_add H.card3 N hY
  rcases (by omega : ct N Y t = 1 ∨ ct N Y t = 2 ∨ ct N Y t = 3) with h | h | h
  · have h7 := card_pos.2 ⟨Y, hY⟩
    have : (im N t).card ≠ 1 := by
      intro h8
      obtain ⟨Z, hZ⟩ := card_eq_one.1 h8
      have h9 := sum_ct H.card3 N t
      rw [hZ, mem_singleton] at hY
      rw [hZ, sum_singleton, ← hY, h] at h9
      omega
    omega
  · have := ct_two H.card3 N h; omega
  · have := ct_three H.card3 N h; rw [this]; simp [h]

include hZ in
/-- all incidences of a part -/
lemma split_part (Y : N.P) : sz N Y * n = bP N w Z Y + gg N w Z Y + 2 * qq N w Z Y +
    3 * ee N w Z Y + ∑ B ∈ big N, tt N w B Y := by
  rw [← card_PY, ← inc_all H]
  simp only [tt]
  rw [← μ_sum, bP, gg, qq, ee, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num,
    show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num, ← μ_mul, ← μ_mul, ← μ_add, ← μ_add, ← μ_add, ← μ_add]
  refine μ_congr fun t => ?_
  rw [sum_In3 H N (fun t => ct N Y t), ← ct_eq]
  have h1 := shape H N Y t
  have h2 : (im N t).card = 3 → nZ τ Z t ≤ 1 := fun h => by
    obtain ⟨B, _, hb⟩ := exists_big H N h
    exact In3_nZ H N hZ hb
  rcases h1 with h | h1
  · simp [h]
  rcases h1 with ⟨h, h' | h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp only [h, h', true_implies] at h2 ⊢ <;>
    by_cases h5 : nZ τ Z t ≤ 1 <;> simp [h5] <;> omega

include hZ in
lemma cc_eq {B : Finset N.P} (Y : N.P) : cc N w Z B Y = sz N Y * n - bP N w Z Y - tt N w B Y := by
  rw [← card_PY, ← inc_all H, sub_sub, eq_sub_iff_add_eq, cc, bP, tt, ← μ_add, ← μ_add]
  refine μ_congr fun t => ?_
  rw [← ct_eq]
  have := In3_nZ H N hZ (B := B) (t := t)
  by_cases h : In3 N B t
  · have := this h
    simp [h]; omega
  · simp only [h, not_false_eq_true, and_true, ite_false]; split_ifs <;> omega

lemma bP_nonneg (Y : N.P) : 0 ≤ bP N w Z Y := μ_nonneg H.wpos
lemma tt_nonneg (B : Finset N.P) (Y : N.P) : 0 ≤ tt N w B Y := μ_nonneg H.wpos
lemma cc_nonneg (B : Finset N.P) (Y : N.P) : 0 ≤ cc N w Z B Y := μ_nonneg H.wpos
lemma ta_nonneg (B : Finset N.P) : 0 ≤ ta N w Z s B := μ_nonneg H.wpos
lemma fP_nonneg (Y : N.P) : 0 ≤ fP N w Z Y := μ_nonneg H.wpos
lemma hh_nonneg (S Y : N.P) : 0 ≤ hh N w s S Y := μ_nonneg H.wpos

lemma bP_sum (Y : N.P) : bP N w Z Y = ∑ x ∈ PY N Y, bl τ w Z x := by
  rw [sum_bl H, bP]; exact μ_congr fun t => by rw [ct_eq]

omit H in
/-- a single is one point -/
lemma single {Y : N.P} (h : sz N Y = 1) : ∃ x, N.π x = Y ∧ PY N Y = {x} := by
  obtain ⟨x, hx⟩ := card_eq_one.1 h
  exact ⟨x, (mem_PY N).1 (by rw [PY, hx]; exact mem_singleton_self x), hx⟩

omit H in
include hZ in
lemma not_Z {Y : N.P} (h : Y ≠ N.π s) {x : V} (hx : N.π x = Y) : x ∉ Z := fun h' => h (hx ▸ hZ x h')

include hZ in
lemma bP_single {Y : N.P} (h : sz N Y = 1) (h' : Y ≠ N.π s) :
    2 * bP N w Z Y ≤ n ∧ bP N w Z Y ≤ fP N w Z Y := by
  obtain ⟨x, hx, hY⟩ := single N h
  have hxZ := not_Z N hZ h' hx
  have e1 : bP N w Z Y = bl τ w Z x := by rw [bP_sum H, hY, sum_singleton]
  have e2 : fP N w Z Y = fr τ w Z x := by
    refine μ_congr fun t => ?_
    rw [ct_eq, hY, np_single]; by_cases h : nZ τ Z t = 0 <;> simp [h]
  rw [e1, e2]
  exact ⟨bl_half H hxZ, bl_le_fr H hxZ⟩

include hZ in
lemma bP_le {Y : N.P} (h' : Y ≠ N.π s) : 2 * bP N w Z Y ≤ sz N Y * n := by
  rw [bP_sum H, mul_sum, ← card_PY, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun x hx => bl_half H (not_Z N hZ h' ((mem_PY N).1 hx))

/-- the points of a set of parts -/
noncomputable def UP (N : Normal τ e o) (S : Finset N.P) : Finset V := univ.filter fun x => N.π x ∈ S

omit H in
lemma mem_UP {S : Finset N.P} {x : V} : x ∈ UP N S ↔ N.π x ∈ S := by simp [UP]

omit H in
lemma UP_eq (S : Finset N.P) : UP N S = S.biUnion (PY N) := by
  ext x; simp [mem_UP, mem_PY]

omit H in
lemma card_UP (S : Finset N.P) : (UP N S).card = ∑ Y ∈ S, sz N Y := by
  rw [UP_eq, card_biUnion fun i _ j _ h => PY_disj N h]; rfl

omit H in
lemma np_UP (S : Finset N.P) (t : T) : np τ (UP N S) t = ∑ Y ∈ S, ct N Y t := by
  rw [UP_eq, np_biUnion S (PY N) fun i _ j _ h => PY_disj N h]
  exact sum_congr rfl fun Y _ => (ct_eq N Y t).symm

omit H in
lemma sum_bP_UP (H : Sys τ s w n Z) (S : Finset N.P) :
    ∑ Y ∈ S, bP N w Z Y = ∑ x ∈ UP N S, bl τ w Z x := by
  rw [UP_eq, sum_biUnion fun i _ j _ h => PY_disj N h]
  exact sum_congr rfl fun Y _ => bP_sum H N Y

omit H in
include hZ in
lemma UP_Z {S : Finset N.P} (h : N.π s ∉ S) : Disjoint (UP N S) Z :=
  disjoint_left.2 fun x hx hxZ => h (hZ x hxZ ▸ (mem_UP N).1 hx)

/-- pairs of points of a part on two-part triples -/
lemma qq_le (Y : N.P) : 2 * qq N w Z Y ≤ sz N Y * (sz N Y - 1) := by
  refine le_trans ?_ (pairs_self H (PY N Y))
  rw [qq, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, ← μ_mul]
  refine μ_le H.wpos fun t => ?_
  rw [← ct_eq]
  split_ifs with h
  · rw [h.2]
  · exact Nat.zero_le _

/-! ### The guests and hosts -/

/-- triples with two points in the special part, none in `Z` -/
noncomputable def q0 (N : Normal τ e o) (w : ℚ) (Z : Finset V) (s : V) : ℚ :=
  μ w fun t => if nZ τ Z t = 0 ∧ ct N (N.π s) t = 2 then 1 else 0

lemma guests0 : ∑ Y ∈ univ.erase (N.π s), g0 N w Z s Y ≤ q0 N w Z s := by
  simp only [g0, q0]
  rw [← μ_sum]
  refine μ_le H.wpos fun t => ?_
  split_ifs with h
  swap
  · exact (sum_eq_zero fun Y _ => ite_eq_right fun h' => h ⟨h'.1, h'.2.2⟩).le
  have h1 := ct_sum_le H N univ t
  rw [← sum_erase_add _ _ (mem_univ (N.π s)), h.2] at h1
  refine le_trans (sum_le_sum fun Y _ => ?_) (by omega : ∑ Y ∈ univ.erase (N.π s), ct N Y t ≤ 1)
  split_ifs <;> omega

/-- what a part has after the first payments -/
noncomputable def LL (N : Normal τ e o) (w n : ℚ) (Z : Finset V) (s : V) (Y : N.P) : ℚ :=
  n * (sz N Y - 2) + gg N w Z Y + g0 N w Z s Y - qq N w Z Y

end

section
/-- unblocked triples inside the special part with a point of `Z` -/
noncomputable def iS (N : Normal τ e o) (w : ℚ) (Z : Finset V) (s : V) : ℚ :=
  μ w fun t => if nZ τ Z t = 1 ∧ ct N (N.π s) t = 3 then 1 else 0

/-- `n (val₁ + 3) ≤ Δ + G* + 2 I*` -/
def Slack (N : Normal τ e o) (w n : ℚ) (Z : Finset V) (s : V) (Δ : ℚ) : Prop :=
  n * ((Fintype.card V : ℕ) + 4 + ∑ B ∈ big N, (wt B.card : ℚ) - 2 * (Fintype.card N.P : ℕ) - Z.card) ≤
    Δ + gg N w Z (N.π s) + 2 * iS N w Z s

lemma slack_count (H : Sys τ s w n Z) (N : Normal τ e o) : n * ((Fintype.card V : ℕ) + e +
    ∑ B ∈ big N, (wt B.card : ℚ) - 2 * (Fintype.card N.P : ℕ) - o) ≤ 0 := by
  have h4 : ((Fintype.card V : ℕ) : ℚ) + e + ∑ B ∈ big N, (wt B.card : ℚ) ≤ 2 * (Fintype.card N.P : ℕ) + o := by
    have a1 := N.count
    have a2 : ∑ B ∈ big N, wt B.card ≤ ∑ B ∈ N.𝓑, wt B.card :=
      sum_le_sum_of_subset (filter_subset _ _)
    exact_mod_cast (Nat.add_le_add_left a2 _).trans a1
  exact mul_nonpos_of_nonneg_of_nonpos (by linarith [H.hn]) (by linarith)

/-- without any spare weight, for a failure -/
lemma slack_zero (H : Sys τ s w n Z) (N : Normal τ 4 Z.card) : Slack N w n Z s 0 := by
  have h1 := slack_count H N
  have h2 : 0 ≤ gg N w Z (N.π s) := μ_nonneg H.wpos
  have h3 : 0 ≤ iS N w Z s := μ_nonneg H.wpos
  unfold Slack
  push_cast at h1
  linarith

/-- if the formula misses a failure by one, `n` is missing -/
lemma slack_one (H : Sys τ s w n Z) (N : Normal τ 3 Z.card) {Δ : ℚ}
    (h : n ≤ Δ + gg N w Z (N.π s) + 2 * iS N w Z s) : Slack N w n Z s Δ := by
  have h1 := slack_count H N
  unfold Slack
  push_cast at h1
  linarith

/-- incidences of the special part outside `Z`, with the triples inside the part that have a point in `Z` -/
lemma special' (H : Sys τ s w n Z) (N : Normal τ e o) (hZ : ∀ z ∈ Z, N.π z = N.π s) :
    qq N w Z (N.π s) + q0 N w Z s + ∑ B ∈ big N, ta N w Z s B + 2 * iS N w Z s ≤ (sz N (N.π s) - Z.card) * n := by
  rw [sub_mul, ← inc_all H Z, ← card_PY, ← inc_all H, le_sub_iff_add_le]
  simp only [ta]
  rw [← μ_sum, qq, q0, iS, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, ← μ_mul, ← μ_add, ← μ_add, ← μ_add, ← μ_add]
  refine μ_le H.wpos fun t => ?_
  rw [sum_In3 H N (fun t => ct N (N.π s) t - nZ τ Z t), ← ct_eq, np_Z]
  have h1 := shape H N (N.π s) t
  have h2 := nZ_le N hZ t
  split_ifs <;> omega

/-- each guest triple is paid by a host, also in the special part -/
lemma guests' (H : Sys τ s w n Z) (N : Normal τ e o) : ∑ Y, gg N w Z Y ≤ ∑ Y, qq N w Z Y := by
  simp only [gg, qq]
  rw [← μ_sum, ← μ_sum]
  refine μ_le H.wpos fun t => ?_
  rw [← card_filter, ← card_filter]
  by_cases h : ∃ Y, nZ τ Z t ≤ 1 ∧ ct N Y t = 1 ∧ (im N t).card = 2
  swap
  · rw [filter_eq_empty_iff.2 fun Y _ h' => h ⟨Y, h'⟩]; exact Nat.zero_le _
  obtain ⟨A, h0, h1, h2⟩ := h
  have hA : A ∈ im N t := (ct_pos N).1 (by omega)
  obtain ⟨B, hB, hne⟩ := exists_mem_ne (by omega : 1 < (im N t).card) A
  have he : im N t = {A, B} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx; rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    · rw [h2, card_pair hne.symm]
  have h3 := sum_ct H.card3 N t
  rw [he, sum_pair hne.symm, h1] at h3
  calc _ ≤ ({A} : Finset N.P).card := card_le_card fun Y hY => by
        obtain ⟨-, -, hY, -⟩ := mem_filter.1 hY
        have := (ct_pos N).1 (by omega : 0 < ct N Y t)
        rw [he, mem_insert, mem_singleton] at this
        rcases this with rfl | rfl
        · exact mem_singleton_self _
        · omega
    _ = ({B} : Finset N.P).card := by simp
    _ ≤ _ := card_le_card fun Y hY => by
        rw [mem_singleton] at hY; subst hY
        exact mem_filter.2 ⟨mem_univ _, h0, by omega⟩

variable (H : Sys τ s w n Z) (N : Normal τ e o) (hZ : ∀ z ∈ Z, N.π z = N.π s) {Δ : ℚ} (hc : Slack N w n Z s Δ)
include H hZ hc

lemma base : 2 * n + ∑ B ∈ big N, ta N w Z s B + ∑ Y ∈ univ.erase (N.π s), LL N w n Z s Y +
    n * ∑ B ∈ big N, (wt B.card : ℚ) ≤ Δ := by
  have h1 := guests' H N
  have h2 := guests0 H N
  have h3 := special' H N hZ
  rw [← sum_erase_add _ _ (mem_univ (N.π s)), ← sum_erase_add _ _ (mem_univ (N.π s))] at h1
  unfold Slack at hc
  have h5 : ∑ Y ∈ univ.erase (N.π s), ((sz N Y : ℚ) - 2) + (sz N (N.π s) - 2) =
      (Fintype.card V : ℕ) - 2 * (Fintype.card N.P : ℕ) := by
    rw [sum_erase_add _ _ (mem_univ (N.π s)), sum_sub_distrib, ← sum_sz N]
    simp; ring
  simp only [LL]
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum]
  have h8 : n * ∑ Y ∈ univ.erase (N.π s), ((sz N Y : ℚ) - 2) + n * (sz N (N.π s) - 2) =
      n * ((Fintype.card V : ℕ) - 2 * (Fintype.card N.P : ℕ)) := by rw [← mul_add, h5]
  linarith
end

end FaceAny
