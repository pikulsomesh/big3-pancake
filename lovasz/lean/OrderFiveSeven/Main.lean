import OrderFiveSeven.OneSide
import OrderFiveSeven.Group29
import OrderFiveSeven.Checked.Short57
import OrderFiveSeven.Checked.Short75
import OrderFiveSeven.Checked.Place57
import OrderFiveSeven.Checked.Place75
import OrderFiveSeven.Checked.Pairs
import OrderFiveSeven.Checked.Swap
import OrderFiveSeven.Checked.Alone
import OrderFiveSeven.Checked.Cross0
import OrderFiveSeven.Checked.Cross1
import OrderFiveSeven.Checked.Cross2
import OrderFiveSeven.Checked.Cross3
import OrderFiveSeven.Checked.Cross4
import OrderFiveSeven.Checked.Cross5
import OrderFiveSeven.Checked.Cross6
import OrderFiveSeven.Checked.Conn57_7
import OrderFiveSeven.Checked.Conn57_8
import OrderFiveSeven.Checked.Conn57_9
import OrderFiveSeven.Checked.Conn57_10
import OrderFiveSeven.Checked.Conn57_11
import OrderFiveSeven.Checked.Conn75_8
import OrderFiveSeven.Checked.Conn75_9
import OrderFiveSeven.Checked.Conn75_10
import OrderFiveSeven.Checked.Conn57_0_2
import OrderFiveSeven.Checked.Conn57_0_7
import OrderFiveSeven.Checked.Conn57_1_5
import OrderFiveSeven.Checked.Lead0
import OrderFiveSeven.Checked.Lead4
import OrderFiveSeven.Checked.G29

/-! **Theorem F′** of `lovasz/order57/ORDER57.md`: if `(ab)³ = 1`, one of `|ac|`, `|bc|` is 5 and the other one is 7, and
`⟨b, c⟩ ∩ a⟨b, c⟩a = 1`, then the cubic Cayley graph of `a, b, c` has a Hamilton cycle. -/

namespace OrderFiveSeven

universe u

open Tits HardCase Tiling OrderSix PathTheorem
open OrderFive (HC)

lemma tagsLt_of {n : ℕ} {tg : ℕ → Bool → Bool → List ℕ} (h3 : ∀ x, tg (x + 3) = tg 3)
    (h : ((List.range 4).all fun x => [false, true].all fun u => [false, true].all fun v => (tg x u v).all fun t => Nat.blt t (n + 2)) = true) :
    TagsLt n tg := by
  intro x u v t ht
  have key : ∀ x < 4, t ∈ tg x u v → t < n + 2 := fun x hx ht =>
    Nat.le_of_ble_eq_true (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h x (List.mem_range.2 hx)) u
      (by cases u <;> simp)) v (by cases v <;> simp)) t ht)
  by_cases hx : x < 3
  · exact key x (by omega) ht
  · obtain ⟨y, rfl⟩ : ∃ y, x = y + 3 := ⟨x - 3, by omega⟩
    rw [h3] at ht; exact key 3 (by norm_num) ht

theorem tags57_lt : TagsLt words57.length tags57 := tagsLt_of (fun _ => by funext u v; cases u <;> cases v <;> rfl) (by decide +kernel)
theorem tags75_lt : TagsLt words75.length tags75 := tagsLt_of (fun _ => by funext u v; cases u <;> cases v <;> rfl) (by decide +kernel)

section
variable {G : Type u} [Group G] {a b c : G}

lemma holds_mem {P : List (List ℕ)} {r : ℕ} (h : Holds P a b c r) : ∀ w ∈ [P.getD r []], ev a b c w ∈ Subgroup.zpowers (turn a b c) := by
  intro w hw
  obtain ⟨n, hn⟩ := h
  rw [List.mem_singleton.1 hw, hn]; exact Subgroup.zpow_mem_zpowers _ _

/-- two words of a list of pairs do not both hold -/
lemma pairs_spec {l m : ℕ} (O : OkS a b c l m) {P : List (List ℕ)} {ps : List (ℕ × ℕ)} (h : ∃ cs, runL l m [] (pairsL P ps) cs = true)
    {i j : ℕ} (hij : (i, j) ∈ ps) (hi : Holds P a b c i) (hj : Holds P a b c j) : False := by
  refine runL_spec O.toOk h (by simp) (List.mem_map_of_mem hij) fun v hv => ?_
  rcases List.mem_append.1 hv with hv | hv
  exacts [OrderFive.invRel_spec O.I hi.choose_spec v hv, OrderFive.invRel_spec O.I hj.choose_spec v hv]

variable [Fintype G] [DecidableEq G] {χ : G →* ℤˣ}

/-- |ac| = 5, |bc| = 7: a Hamilton cycle, or a bad word holds -/
theorem one57 (O : OkS a b c 5 7) (L : Loop a b c χ) (hgen : Subgroup.closure {a, b, c} = ⊤)
    (hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite) : HC a b c ∨ ∃ i < 7, Holds words57 a b c i := by
  by_cases h : ∃ i < 7, Holds words57 a b c i
  · exact Or.inr h
  left
  push Not at h
  have hV : Bd 7 10 2 := Or.inl ⟨rfl, rfl, rfl⟩
  by_cases h' : ∃ r < 12, Holds words57 a b c r
  · obtain ⟨r, hr, h1⟩ := h'
    have r7 : 7 ≤ r := by by_contra h2; exact h r (by omega) h1
    have hH : ∀ r' < words57.length, Holds words57 a b c r' → r' ∈ [r] := by
      intro r' hr' h2
      change r' < 12 at hr'
      have r7' : 7 ≤ r' := by by_contra h3; exact h r' (by omega) h2
      rw [List.mem_singleton]
      rcases Nat.lt_trichotomy r r' with h3 | h3 | h3
      · refine (pairs_spec O pairs57_ok (i := r) (j := r') ?_ h1 h2).elim
        clear h1 h2 h; interval_cases r <;> interval_cases r' <;> first | omega | decide
      · exact h3.symm
      · refine (pairs_spec O pairs57_ok (i := r') (j := r) ?_ h2 h1).elim
        clear h1 h2 h; interval_cases r <;> interval_cases r' <;> first | omega | decide
    refine side O L hgen hbip tags57_ok (tab57_ok.toH O.toOk) hV ord57_ok tags57_lt hH ?_ (Or.inr ⟨_, holds_mem h1, ?_⟩)
    · clear h1 hH h; interval_cases r <;> decide +kernel
    · clear h1 hH h; interval_cases r
      exacts [conn57_7, conn57_8, conn57_9, conn57_10, conn57_11]
  · push Not at h'
    exact side O L hgen hbip tags57_ok (tab57_ok.toH O.toOk) hV ord57_ok tags57_lt (Hs := []) (fun r hr h1 => (h' r hr h1).elim) (by decide +kernel) (Or.inl rfl)

/-- |ac| = 7, |bc| = 5: a Hamilton cycle, or a bad word holds, or two words -/
theorem one75 (O : OkS a b c 7 5) (L : Loop a b c χ) (hgen : Subgroup.closure {a, b, c} = ⊤)
    (hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite) :
    HC a b c ∨ ∃ k < 9, HoldsL words75 a b c (bad75.getD k []) := by
  by_cases h : ∃ k < 9, HoldsL words75 a b c (bad75.getD k [])
  · exact Or.inr h
  left
  push Not at h
  have hb : ∀ i < 8, ¬ Holds words75 a b c i := fun i hi h1 => h i (by omega) (by
    have e : bad75.getD i [] = [i] := by clear h1; interval_cases i <;> rfl
    rw [e]; intro j hj; rw [List.mem_singleton.1 hj]; exact h1)
  have h9 : ¬ (Holds words75 a b c 9 ∧ Holds words75 a b c 10) := fun ⟨h1, h2⟩ => h 8 (by norm_num) (by
    intro j hj
    have : j = 9 ∨ j = 10 := by simpa [bad75] using hj
    rcases this with rfl | rfl
    exacts [h1, h2])
  have hV : Bd 5 4 2 := Or.inr ⟨rfl, rfl, rfl⟩
  by_cases h' : ∃ r < 11, Holds words75 a b c r
  · obtain ⟨r, hr, h1⟩ := h'
    have r8 : 8 ≤ r := by by_contra h2; exact hb r (by omega) h1
    have key : ∀ i j, i < j → 8 ≤ i → j < 11 → Holds words75 a b c i → Holds words75 a b c j → False := by
      intro i j hij hi hj h1 h2
      by_cases e : i = 9
      · subst e
        obtain rfl : j = 10 := by omega
        exact h9 ⟨h1, h2⟩
      · obtain rfl : i = 8 := by omega
        refine pairs_spec O pairs75_ok (i := 8) (j := j) ?_ h1 h2
        clear h1 h2; interval_cases j <;> decide
    have hH : ∀ r' < words75.length, Holds words75 a b c r' → r' ∈ [r] := by
      intro r' hr' h2
      change r' < 11 at hr'
      have r8' : 8 ≤ r' := by by_contra h3; exact hb r' (by omega) h2
      rw [List.mem_singleton]
      rcases Nat.lt_trichotomy r r' with h3 | h3 | h3
      · exact (key r r' h3 r8 hr' h1 h2).elim
      · exact h3.symm
      · exact (key r' r h3 r8' hr h2 h1).elim
    refine side O L hgen hbip tags75_ok (tab75_ok.toH O.toOk) hV ord75_ok tags75_lt hH ?_ (Or.inr ⟨_, holds_mem h1, ?_⟩)
    · clear h1 hH; interval_cases r <;> decide +kernel
    · clear h1 hH; interval_cases r
      exacts [conn75_8, conn75_9, conn75_10]
  · push Not at h'
    exact side O L hgen hbip tags75_ok (tab75_ok.toH O.toOk) hV ord75_ok tags75_lt (Hs := []) (fun r hr h1 => (h' r hr h1).elim) (by decide +kernel) (Or.inl rfl)

/-- A bad word holds for `a, b, c` and a bad word holds for `b, a, c`. -/
theorem both (O : OkS a b c 5 7) (L : Loop a b c χ) (hgen : Subgroup.closure {a, b, c} = ⊤)
    (hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite) {i k : ℕ} (hi : i < 7) (hk : k < 9)
    (h : Holds words57 a b c i) (h' : HoldsL words75 b a c (bad75.getD k [])) : HC a b c := by
  have h1 : HoldsL words57 a b c [i] := fun j hj => by rw [List.mem_singleton.1 hj]; exact h
  have X : Odd3 χ a b c := ⟨L.xa, L.xb, L.xc⟩
  have hR := crossR_spec O h1 h'
  -- most pairs are impossible
  have cr : ∀ {ks : List ℕ}, (∃ cs, runL 5 7 [] (ks.map fun k => crossR [i] (bad75.getD k [])) cs = true) → k ∈ ks → HC a b c :=
    fun hc hk' => (runL_spec O.toOk hc (by simp) (List.mem_map_of_mem (f := fun k => crossR [i] (bad75.getD k [])) hk') hR).elim
  -- the word for `a, b, c` holds alone
  have al : ∀ {k' : ℕ}, bad75.getD k [] = [k'] → (∃ cs, runL 5 7 [] ((others i).map fun j => crossR [i, j] [k']) cs = true) →
      noHex tags57 [i] = true → Conn 5 7 tags57 [i] (allW [i] [k']) → HC a b c := by
    intro k' e hc hx hcon
    rw [e] at h'
    refine side O L hgen hbip tags57_ok (tab57_ok.toH O.toOk) (Or.inl ⟨rfl, rfl, rfl⟩) ord57_ok tags57_lt (Hs := [i]) (fun r hr h2 => ?_) hx
      (Or.inr ⟨_, allW_spec O h1 h', hcon⟩)
    rw [List.mem_singleton]
    by_contra hne
    refine runL_spec O.toOk hc (by simp) (List.mem_map_of_mem (f := fun j => crossR [i, j] [k']) (a := r) ?_)
      (crossR_spec O (js := [i, r]) (fun j hj => ?_) h')
    · refine List.mem_filter.2 ⟨List.mem_range.2 hr, ?_⟩
      rw [Bool.not_eq_true']; exact Bool.eq_false_iff.2 fun h => hne (Nat.eq_of_beq_eq_true h)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      exacts [h, h2]
  have t1 : turn a b c ≠ 1 := fun e => by
    have := three_le O ord57_ok
    rw [e, orderOf_one] at this; omega
  have gr : ∀ {k' : ℕ}, i = 2 → bad75.getD k [] = [k'] → k' = 0 ∨ k' = 4 → Lead k' → HC a b c := by
    intro k' hi2 e hk' hl
    subst hi2
    rw [e] at h'
    exact cycle29 O X hgen t1 g29_ok (lead_ok O hk' h1 h' hl)
  clear hR h1 h h'
  interval_cases i
  · by_cases e : k = 2
    · subst e; exact al (k' := 2) rfl alone_0_2 (by decide +kernel) conn57_0_2
    by_cases e : k = 7
    · subst e; exact al (k' := 7) rfl alone_0_7 (by decide +kernel) conn57_0_7
    exact cr cross_0 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  · by_cases e : k = 5
    · subst e; exact al (k' := 5) rfl alone_1_5 (by decide +kernel) conn57_1_5
    exact cr cross_1 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  · by_cases e : k = 0
    · subst e; exact gr (k' := 0) rfl rfl (Or.inl rfl) lead0_ok
    by_cases e : k = 4
    · subst e; exact gr (k' := 4) rfl rfl (Or.inr rfl) lead4_ok
    exact cr cross_2 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  · exact cr cross_3 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  · exact cr cross_4 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  · exact cr cross_5 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  · exact cr cross_6 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)

omit [Fintype G] [DecidableEq G] in
theorem swap57 (O : OkS a b c 5 7) (X : Odd3 χ a b c) {i : ℕ} (hi : i < 7) (h : Holds words57 a b c i) : OkS b a c 7 5 := by
  refine swap O X (P := words57) (js := [i]) (fun j hj => by rw [List.mem_singleton.1 hj]; exact h) ?_
  clear h; interval_cases i
  exacts [swap57_0, swap57_1, swap57_2, swap57_3, swap57_4, swap57_5, swap57_6]

omit [Fintype G] [DecidableEq G] in
theorem swap75 (O : OkS a b c 7 5) (X : Odd3 χ a b c) {k : ℕ} (hk : k < 9) (h : HoldsL words75 a b c (bad75.getD k [])) :
    OkS b a c 5 7 := by
  refine swap O X h ?_
  clear h; interval_cases k
  exacts [swap75_0, swap75_1, swap75_2, swap75_3, swap75_4, swap75_5, swap75_6, swap75_7, swap75_8]

omit [DecidableEq G] in
/-- the loop for `b, a, c` -/
lemma loop_swap {l m : ℕ} (O : OkS a b c l m) (O' : OkS b a c m l) (L : Loop a b c χ) (hgen : Subgroup.closure {a, b, c} = ⊤) :
    Loop b a c χ ∧ Subgroup.closure {b, a, c} = ⊤ := by
  have hs : ({a, b, c} : Set G) = {b, a, c} := Set.insert_comm a b {c}
  rw [hs] at hgen
  have c1 : Nat.card (Subgroup.closure {b, c}) = 2 * m := by rw [card_dihedral O.I, O.hm]
  have c2 : Nat.card (Subgroup.closure {a, c}) = 2 * l := by rw [card_dihedral O'.I, O'.hm]
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.closure {b, c})
  have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.closure {a, c})
  rw [c1] at h1
  rw [c2] at h2
  refine ⟨⟨⟨O'.I, L.braid.symm, hgen, L.xb, L.xa, L.xc⟩, ?_⟩, hgen⟩
  obtain ⟨y, hy⟩ := L.even
  rw [hy] at h1
  rw [Nat.even_iff]
  rcases O.nm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

omit [Fintype G] [DecidableEq G] in
lemma hc_swap [Fintype G] [DecidableEq G] (h : HC b a c) : HC a b c := by
  unfold HC at h ⊢
  rwa [show ({a, b, c} : Set G) = {b, a, c} from Set.insert_comm a b {c}]
end

/-- **Theorem F′**: a Hamilton cycle if `(ab)³ = 1`, `|ac|` and `|bc|` are 5 and 7, in any order, and
`⟨b, c⟩ ∩ a⟨b, c⟩a = 1`. -/
theorem hamilton_cycle_of_orders_5_7 {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hlm : orderOf (a * c) = 5 ∧ orderOf (b * c) = 7 ∨ orderOf (a * c) = 7 ∧ orderOf (b * c) = 5)
    (hfree : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  classical
  have I := invs_of_order ha hb hc hab hac hbc
  have O : OkS a b c (orderOf (a * c)) (orderOf (b * c)) := ⟨⟨I, h3, rfl, rfl, hfree⟩, hlm.imp_right Or.inl⟩
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  have c1 := card_dihedral I
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.closure {b, c})
  rw [c1] at h1
  rcases Nat.even_or_odd (Nat.card (G ⧸ Subgroup.closure {b, c})) with hv | hv
  swap
  · refine hamilton_cycle_of_odd a b c ha hb hc hab hac hbc hgen h3 ?_
    rw [h1, Nat.mul_div_cancel _ (Nat.mul_pos two_pos (orderOf_pos _))]; exact hv
  obtain ⟨χ, L⟩ := exists_loop ha hb hc hab hac hbc hgen h3 hbip hv
  have X : Odd3 χ a b c := ⟨L.xa, L.xb, L.xc⟩
  have hs : ({a, b, c} : Set G) = {b, a, c} := Set.insert_comm a b {c}
  have hbip' := hbip
  rw [hs] at hbip'
  rcases hlm with ⟨hl, hm⟩ | ⟨hl, hm⟩ <;> rw [hl, hm] at O
  · rcases one57 O L hgen hbip with h | ⟨i, hi, h⟩
    · exact h
    have O' := swap57 O X hi h
    obtain ⟨L', hgen'⟩ := loop_swap O O' L hgen
    rcases one75 O' L' hgen' hbip' with h' | ⟨k, hk, h'⟩
    · exact hc_swap h'
    · exact both O L hgen hbip hi hk h h'
  · rcases one75 O L hgen hbip with h | ⟨k, hk, h⟩
    · exact h
    have O' := swap75 O X hk h
    obtain ⟨L', hgen'⟩ := loop_swap O O' L hgen
    rcases one57 O' L' hgen' hbip' with h' | ⟨i, hi, h'⟩
    · exact hc_swap h'
    · exact hc_swap (both O' L' hgen' hbip' hi hk h' h)

end OrderFiveSeven

#print axioms OrderFiveSeven.hamilton_cycle_of_orders_5_7
