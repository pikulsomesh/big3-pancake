import OrderFiveSeven.Seven
import OrderFiveSeven.Checked.Reasons77
import OrderFiveSeven.Checked.Items77
import OrderFiveSeven.Checked.Hex0
import OrderFiveSeven.Checked.Hex1
import OrderFiveSeven.Checked.Hex2
import OrderFiveSeven.Checked.Pair0
import OrderFiveSeven.Checked.Pair1
import OrderFiveSeven.Checked.Pair10
import OrderFiveSeven.Checked.Pair11
import OrderFiveSeven.Checked.Pair2
import OrderFiveSeven.Checked.Pair3
import OrderFiveSeven.Checked.Pair4
import OrderFiveSeven.Checked.Pair5
import OrderFiveSeven.Checked.Pair6
import OrderFiveSeven.Checked.Pair7
import OrderFiveSeven.Checked.Pair8
import OrderFiveSeven.Checked.Pair9
import OrderFiveSeven.Checked.Rel77_1
import OrderFiveSeven.Checked.Rel77_2
import OrderFiveSeven.Checked.Rel77_3
import OrderFiveSeven.Checked.Rel77_4
import OrderFiveSeven.Checked.Rel77_5
import OrderFiveSeven.Checked.Rel77_6
import OrderFiveSeven.Checked.Rel77_8
import OrderFiveSeven.Checked.Rel77_9
import OrderFiveSeven.Checked.Rel77_10
import OrderFiveSeven.Checked.Rel77_11
import OrderFiveSeven.Checked.Rel77_12
import OrderFiveSeven.Checked.Rel77_13
import OrderFiveSeven.Checked.Rel77_14
import OrderFiveSeven.Checked.Rel77_16
import OrderFiveSeven.Checked.Rel77_18
import OrderFiveSeven.Checked.Rel77_19
import OrderFiveSeven.Checked.Rel77_20
import OrderFiveSeven.Checked.Rel77_21
import OrderFiveSeven.Checked.Rel77_22
import OrderFiveSeven.Checked.Rel77_23
import OrderFiveSeven.Checked.Rel77_24
import OrderFiveSeven.Checked.Rel77_25
import OrderFiveSeven.Checked.Rel77_26
import OrderFiveSeven.Checked.Rel77_28
import OrderFiveSeven.Checked.Rel77_29
import OrderFiveSeven.Checked.Rel77_30
import OrderFiveSeven.Checked.Rel77_31
import OrderFiveSeven.Checked.Rel77_32
import OrderFiveSeven.Checked.Rel77_33
import OrderFiveSeven.Checked.Rel77_34
import OrderFiveSeven.Checked.Rel77_35
import OrderFiveSeven.Checked.Rel77_36
import OrderFiveSeven.Checked.Rel77_37
import OrderFiveSeven.Checked.Rel77_38
import OrderFiveSeven.Checked.Rel77_39
import OrderFiveSeven.Checked.Rel77_40
import OrderFiveSeven.Checked.Rel77_41
import OrderFiveSeven.Checked.Rel77_42
import OrderFiveSeven.Checked.Rel77_43
import OrderFiveSeven.Checked.Rel77_45
import OrderFiveSeven.Checked.Rel77_46
import OrderFiveSeven.Checked.Rel77_47
import OrderFiveSeven.Checked.Rel77_48
import OrderFiveSeven.Checked.Rel77_49
import OrderFiveSeven.Checked.Rel77_50
import OrderFiveSeven.Checked.Rel77_51
import OrderFiveSeven.Checked.Rel77_52
import OrderFiveSeven.Checked.Rel77_53
import OrderFiveSeven.Checked.Rel77_54
import OrderFiveSeven.Checked.Rel77_55
import OrderFiveSeven.Checked.Rel77_56
import OrderFiveSeven.Checked.Rel77_58
import OrderFiveSeven.Checked.Rel77_59
import OrderFiveSeven.Checked.Rel77_60
import OrderFiveSeven.Checked.Rel77_61
import OrderFiveSeven.Checked.Rel77_62
import OrderFiveSeven.Checked.Rel77_63
import OrderFiveSeven.Checked.Rel77_64
import OrderFiveSeven.Checked.Rel77_65
import OrderFiveSeven.Checked.Rel77_66
import OrderFiveSeven.Checked.Rel77_67
import OrderFiveSeven.Checked.Rel77_68
import OrderFiveSeven.Checked.Rel77_69
import OrderFiveSeven.Checked.Rel77_70
import OrderFiveSeven.Checked.Rel77_71

/-! **Orders 7 and 7**: the main theorem. The certificates are in the folder `Checked`; this file puts them together. Written by
`certificates/items77.py`. -/

set_option maxRecDepth 100000

namespace OrderFiveSeven

universe u

open OrderSix PathTheorem HardCase

/-- the relations with a file of their own -/
def relK : List ℕ := [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71]

/-- the relations for which no certificate is known -/
def openR : List ℕ := [44, 57]

theorem good77 : ∀ i < 72, i ∉ [0, 7, 15, 17, 27] → i ∉ openR → Good.{u} 16 [] [] [] i := by
  intro i hi h h'
  have key : allN 72 (fun i => [0, 7, 15, 17, 27].any (Nat.beq i) || (openR.any (Nat.beq i) || relK.any (Nat.beq i))) = true := by decide +kernel
  have h1 := allN_spec key hi
  rw [Bool.or_eq_true, Bool.or_eq_true] at h1
  rcases h1 with h1 | h1 | h1
  · obtain ⟨x, hx, e⟩ := List.any_eq_true.1 h1
    exact (h (Nat.eq_of_beq_eq_true e ▸ hx)).elim
  · obtain ⟨x, hx, e⟩ := List.any_eq_true.1 h1
    exact (h' (Nat.eq_of_beq_eq_true e ▸ hx)).elim
  obtain ⟨x, hx, e⟩ := List.any_eq_true.1 h1
  rw [Nat.eq_of_beq_eq_true e]
  simp only [relK, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [@good77_1_42, @good77_2_14, @good77_3_7, @good77_4_28, @good77_5_0, @good77_6_0, @good77_8_0, @good77_9_0, @good77_10_0, @good77_11_0, @good77_12_0, @good77_13_0, @good77_14_0, @good77_16_0, @good77_18_0, @good77_19_0, @good77_20_0, @good77_21_0, @good77_22_0, @good77_23_0, @good77_24_0, @good77_25_3, @good77_26_7, @good77_28_0, @good77_29_0, @good77_30_0, @good77_31_0, @good77_32_0, @good77_33_0, @good77_34_0, @good77_35_0, @good77_36_0, @good77_37_17, @good77_38_0, @good77_39_28, @good77_40_0, @good77_41_30, @good77_42_0, @good77_43_0, @good77_45_0, @good77_46_8, @good77_47_0, @good77_48_0, @good77_49_45, @good77_50_0, @good77_51_0, @good77_52_56, @good77_53_0, @good77_54_0, @good77_55_8, @good77_56_0, @good77_58_0, @good77_59_0, @good77_60_0, @good77_61_0, @good77_62_0, @good77_63_0, @good77_64_0, @good77_65_0, @good77_66_0, @good77_67_0, @good77_68_0, @good77_69_0, @good77_70_0, @good77_71_0]

/-- the excluded combinations of a word and a relation -/
def hexK : List (ℕ × ℕ) := Hex0_0K ++ (Hex0_1K ++ (Hex0_2K ++ (Hex0_3K ++ (Hex0_4K ++ (Hex0_5K ++ (Hex0_6K ++ (Hex1_0K ++ (Hex1_1K ++ (Hex1_2K ++ (Hex1_3K ++ (Hex1_4K ++ (Hex1_5K ++ (Hex2_0K ++ (Hex2_1K ++ (Hex2_2K ++ (Hex2_3K ++ (Hex2_4K)))))))))))))))))
/-- the excluded pairs of combinations -/
def pairK : List ((ℕ × ℕ) × (ℕ × ℕ)) := Pair0_0K ++ (Pair0_1K ++ (Pair0_2K ++ (Pair0_3K ++ (Pair0_4K ++ (Pair1_0K ++ (Pair1_1K ++ (Pair1_2K ++ (Pair1_3K ++ (Pair1_4K ++ (Pair10_0K ++ (Pair11_0K ++ (Pair2_0K ++ (Pair2_1K ++ (Pair2_2K ++ (Pair2_3K ++ (Pair2_4K ++ (Pair2_5K ++ (Pair3_0K ++ (Pair3_1K ++ (Pair3_2K ++ (Pair3_3K ++ (Pair3_4K ++ (Pair4_0K ++ (Pair4_1K ++ (Pair4_2K ++ (Pair4_3K ++ (Pair5_0K ++ (Pair5_1K ++ (Pair5_2K ++ (Pair6_0K ++ (Pair6_1K ++ (Pair7_0K ++ (Pair7_1K ++ (Pair8_0K ++ (Pair8_1K ++ (Pair9_0K))))))))))))))))))))))))))))))))))))

variable {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G} {χ : G →* ℤˣ}

theorem hex_all (O : OkS a b c 7 7) (N : NoBoth a b c) {k : ℕ × ℕ} (hk : k ∈ hexK) : ¬ Item a b c k.1 k.2 := by
  simp only [hexK, List.mem_append] at hk
  rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk
  exacts [rows_spec O N Hex0_0 hk, rows_spec O N Hex0_1 hk, rows_spec O N Hex0_2 hk, rows_spec O N Hex0_3 hk, rows_spec O N Hex0_4 hk, rows_spec O N Hex0_5 hk, rows_spec O N Hex0_6 hk, rows_spec O N Hex1_0 hk, rows_spec O N Hex1_1 hk, rows_spec O N Hex1_2 hk, rows_spec O N Hex1_3 hk, rows_spec O N Hex1_4 hk, rows_spec O N Hex1_5 hk, rows_spec O N Hex2_0 hk, rows_spec O N Hex2_1 hk, rows_spec O N Hex2_2 hk, rows_spec O N Hex2_3 hk, rows_spec O N Hex2_4 hk]

theorem pair_all (O : OkS a b c 7 7) (N : NoBoth a b c) {k : (ℕ × ℕ) × (ℕ × ℕ)} (hk : k ∈ pairK) (h : Item a b c k.1.1 k.1.2)
    (h' : Item b a c k.2.1 k.2.2) : False := by
  simp only [pairK, List.mem_append] at hk
  rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk
  exacts [pairL_spec O N Pair0_0 hk h h', pairL_spec O N Pair0_1 hk h h', pairL_spec O N Pair0_2 hk h h', pairL_spec O N Pair0_3 hk h h', pairL_spec O N Pair0_4 hk h h', pairL_spec O N Pair1_0 hk h h', pairL_spec O N Pair1_1 hk h h', pairL_spec O N Pair1_2 hk h h', pairL_spec O N Pair1_3 hk h h', pairL_spec O N Pair1_4 hk h h', pairL_spec O N Pair10_0 hk h h', pairL_spec O N Pair11_0 hk h h', pairL_spec O N Pair2_0 hk h h', pairL_spec O N Pair2_1 hk h h', pairL_spec O N Pair2_2 hk h h', pairL_spec O N Pair2_3 hk h h', pairL_spec O N Pair2_4 hk h h', pairL_spec O N Pair2_5 hk h h', pairL_spec O N Pair3_0 hk h h', pairL_spec O N Pair3_1 hk h h', pairL_spec O N Pair3_2 hk h h', pairL_spec O N Pair3_3 hk h h', pairL_spec O N Pair3_4 hk h h', pairL_spec O N Pair4_0 hk h h', pairL_spec O N Pair4_1 hk h h', pairL_spec O N Pair4_2 hk h h', pairL_spec O N Pair4_3 hk h h', pairL_spec O N Pair5_0 hk h h', pairL_spec O N Pair5_1 hk h h', pairL_spec O N Pair5_2 hk h h', pairL_spec O N Pair6_0 hk h h', pairL_spec O N Pair6_1 hk h h', pairL_spec O N Pair7_0 hk h h', pairL_spec O N Pair7_1 hk h h', pairL_spec O N Pair8_0 hk h h', pairL_spec O N Pair8_1 hk h h', pairL_spec O N Pair9_0 hk h h']

theorem word_all (O : OkS a b c 7 7) (N : NoBoth a b c) {j : ℕ} (hj : j ∈ [0, 1, 2, 5, 7, 8]) : ¬ Holds words77 a b c j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [word_spec O N word77_0, word_spec O N word77_1, word_spec O N word77_2, word_spec O N word77_5, word_spec O N word77_7, word_spec O N word77_8]

/-- the combinations that need both sides -/
def twoK : List (ℕ × ℕ) := [(3, 37), (3, 26), (3, 39), (3, 2), (4, 2), (9, 67), (3, 70), (3, 24), (3, 33), (3, 44), (3, 55), (4, 33), (4, 3), (4, 44), (4, 57), (6, 1), (6, 4), (6, 57), (4, 24), (4, 41), (4, 54), (6, 10), (6, 46), (6, 52), (9, 57)]
/-- the combinations for which no certificate is known if they hold on one side -/
def openI : List (ℕ × ℕ) := []
/-- the combinations for which no certificate is known if they hold on both sides -/
def openK : List (ℕ × ℕ) := [(3, 70), (3, 55), (6, 57)]

/-- what is left open on one side: a relation of `openR`, or a word and a relation of `openI` -/
def Left (a b c : G) : Prop := (∃ i ∈ openR, ev a b c (relW i) = 1) ∨ ∃ k ∈ openI, Item a b c k.1 k.2

def eqP (k k' : ℕ × ℕ) : Bool := Nat.beq k.1 k'.1 && Nat.beq k.2 k'.2
lemma eqP_spec {k k' : ℕ × ℕ} (h : eqP k k' = true) : k = k' := by
  rw [eqP, Bool.and_eq_true] at h; exact Prod.ext (Nat.eq_of_beq_eq_true h.1) (Nat.eq_of_beq_eq_true h.2)
lemma any_mem {k : ℕ × ℕ} {L : List (ℕ × ℕ)} (h : L.any (eqP k) = true) : k ∈ L := by
  obtain ⟨x, hx, e⟩ := List.any_eq_true.1 h; rw [eqP_spec e]; exact hx
def inP (k l : ℕ × ℕ) (L : List ((ℕ × ℕ) × (ℕ × ℕ))) : Bool := L.any fun x => eqP k x.1 && eqP l x.2
lemma inP_mem {k l : ℕ × ℕ} {L : List ((ℕ × ℕ) × (ℕ × ℕ))} (h : inP k l L = true) : (k, l) ∈ L := by
  obtain ⟨x, hx, e⟩ := List.any_eq_true.1 h
  rw [Bool.and_eq_true] at e; rw [eqP_spec e.1, eqP_spec e.2]; exact hx

theorem cover1 : (allN 16 fun j => allN 72 fun i => [0, 1, 2, 5, 7, 8].any (Nat.beq j) || (hexK.any (eqP (j, i)) || (oneK.any (eqP (j, i)) ||
    (openI.any (eqP (j, i)) || twoK.any (eqP (j, i)))))) = true := by decide +kernel
theorem cover2 : (twoK.all fun k => twoK.all fun l => (inP k l pairK || inP l k pairK) || ((inP k l loopK || inP l k loopK) ||
    (openK.any (eqP k) && eqP k l))) = true := by decide +kernel

/-- a word with a small number and a relation hold -/
theorem exists_item (B : Both a b c χ) (hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite) :
    OrderFive.HC a b c ∨ Left a b c ∨ ∃ k ∈ twoK, Item a b c k.1 k.2 := by
  by_contra hne
  obtain ⟨h0, h1⟩ := not_or.1 hne
  obtain ⟨hL, h1⟩ := not_or.1 h1
  obtain ⟨i, hi, e⟩ := (exists_relation B.O B.L B.L.gen B.N.l).resolve_left h0
  have hi : i < 72 := lt_of_lt_of_eq hi (by decide +kernel)
  have e : ev a b c (relW i) = 1 := by
    have e1 : rels77.getD i 0 = (tab77.opens.getD i (0, [])).1 := by
      rw [rels77, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]; cases tab77.opens[i]? <;> rfl
    rw [relW, e1]; exact e
  by_cases h5 : i ∈ [0, 7, 15, 17, 27]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
    rcases h5 with rfl | rfl | rfl | rfl | rfl
    exacts [h0 (rel_B3 B e), h0 (rel_B4 B e), h0 (rel_C2 B e), h0 (rel_C4 B e), h0 (rel_D4 B e)]
  have h2 : ∃ j < 16, Holds words77 a b c j := by
    by_contra h2
    push Not at h2
    exact h0 (good77 i hi h5 (fun h => hL (Or.inl ⟨i, h, e⟩)) B.O B.L B.L.gen hbip B.N.l h2 (by simp) (by simp) (by simp) e)
  obtain ⟨j, hj, H⟩ := h2
  have h3 := allN_spec (allN_spec cover1 hj) hi
  simp only [Bool.or_eq_true] at h3
  rcases h3 with h3 | h3 | h3 | h3 | h3
  · obtain ⟨x, hx, e⟩ := List.any_eq_true.1 h3
    exact word_all B.O B.N hx (Nat.eq_of_beq_eq_true e ▸ H)
  · exact hex_all B.O B.N (any_mem h3) ⟨H, e⟩
  · exact h0 (one_side B (any_mem h3) ⟨H, e⟩)
  · exact hL (Or.inr ⟨_, any_mem h3, ⟨H, e⟩⟩)
  · exact h1 ⟨_, any_mem h3, ⟨H, e⟩⟩

theorem both77 (B : Both a b c χ) (hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite) :
    OrderFive.HC a b c ∨ Left a b c ∨ Left b a c ∨ ∃ k ∈ openK, Item a b c k.1 k.2 ∧ Item b a c k.1 k.2 := by
  by_contra hne
  obtain ⟨h0, h1⟩ := not_or.1 hne
  obtain ⟨hL, h1⟩ := not_or.1 h1
  obtain ⟨hL', h1⟩ := not_or.1 h1
  have hbip' := hbip
  rw [show ({a, b, c} : Set G) = {b, a, c} from Set.insert_comm a b {c}] at hbip'
  obtain ⟨k, hk, H⟩ := ((exists_item B hbip).resolve_left h0).resolve_left hL
  obtain ⟨l, hl, H'⟩ := ((exists_item B.swap hbip').resolve_left fun h => h0 (hc_swap h)).resolve_left hL'
  have h := List.all_eq_true.1 (List.all_eq_true.1 cover2 k hk) l hl
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (h | h) | (h | h) | ⟨h, e⟩
  · exact pair_all B.O B.N (inP_mem h) H H'
  · exact pair_all B.O' B.N.swap (inP_mem h) H' H
  · exact h0 (loop_pairs B (inP_mem h) H H')
  · exact h0 (hc_swap (loop_pairs B.swap (inP_mem h) H' H))
  · exact h1 ⟨k, any_mem h, H, (eqP_spec e) ▸ H'⟩

/-- **Orders 7 and 7.** A finite group is generated by distinct involutions `a, b, c` with `(ab)³ = 1` and `|ac| = |bc| = 7`, the subgroup
`⟨b, c⟩` meets its conjugate by `a` in 1, and `⟨a, c⟩` meets its conjugate by `b` in 1. Then the Cayley graph for `a, b, c` has a
Hamilton cycle, or one side has one of the relations of `openR` or one of the combinations of `openI`, or one of the combinations of
`openK` holds both for `a, b, c` and for `b, a, c`. -/
theorem hamilton_cycle_or_open_7_7 {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hl : orderOf (a * c) = 7) (hm : orderOf (b * c) = 7)
    (hfree : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (hfree' : ∀ x ∈ Subgroup.closure {a, c}, b * x * b ∈ Subgroup.closure {a, c} → x = 1) :
    OrderFive.HC a b c ∨ Left a b c ∨ Left b a c ∨ ∃ k ∈ openK, Item a b c k.1 k.2 ∧ Item b a c k.1 k.2 := by
  classical
  have I := invs_of_order ha hb hc hab hac hbc
  have O : OkS a b c 7 7 := ⟨⟨I, h3, hl, hm, hfree⟩, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  have h3' : (b * a) ^ 3 = 1 := by
    have : b * a = (a * b)⁻¹ := by rw [mul_inv_rev, inv_eq_of_mul_eq_one_left I.a2, inv_eq_of_mul_eq_one_left I.b2]
    rw [this, inv_pow, h3, inv_one]
  have O' : OkS b a c 7 7 := ⟨⟨invs_of_order hb ha hc hab.symm hbc hac, h3', hm, hl, hfree'⟩, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact Or.inl (hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip)
  have c1 := card_dihedral I
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.closure {b, c})
  rw [c1] at h1
  rcases Nat.even_or_odd (Nat.card (G ⧸ Subgroup.closure {b, c})) with hv | hv
  swap
  · refine Or.inl (hamilton_cycle_of_odd a b c ha hb hc hab hac hbc hgen h3 ?_)
    rw [h1, Nat.mul_div_cancel _ (Nat.mul_pos two_pos (orderOf_pos _))]; exact hv
  obtain ⟨χ, L⟩ := exists_loop ha hb hc hab hac hbc hgen h3 hbip hv
  obtain ⟨L', -⟩ := loop_swap O O' L hgen
  rcases no_extra O O' L with h | N
  · exact Or.inl h
  rcases no_extra O' O L' with h | N'
  · exact Or.inl (hc_swap h)
  exact both77 ⟨O, O', L, L', ⟨N, N'⟩⟩ hbip

end OrderFiveSeven

#print axioms OrderFiveSeven.hamilton_cycle_or_open_7_7
