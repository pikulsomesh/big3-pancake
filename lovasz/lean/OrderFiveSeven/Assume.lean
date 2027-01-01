import OrderFiveSeven.OneSide

/-! The table for the count when some relations with 3 or 4 letters `a`, and some pairs of them, are not impossible but
assumed not to hold. -/

namespace OrderFiveSeven

universe u

open OrderSix PathTheorem OrderFive

variable {G : Type u} [Group G] {a b c : G} {l m : ℕ}

/-- None of the relations in `L1` holds, and no pair in `L2`. -/
structure NoExtra (a b c : G) (L1 : List ℕ) (L2 : List (ℕ × ℕ)) : Prop where
  one : ∀ n ∈ L1, ev a b c (cyc (dig n)) ≠ 1
  two : ∀ p ∈ L2, ev a b c (cyc (dig p.1)) = 1 → ev a b c (cyc (dig p.2)) ≠ 1

lemma mem_zip {i : ℕ} : ∀ {A B : List (List ℕ)} {j : ℕ}, i ∈ (List.zipWith (· ++ ·) A B).getD j [] →
    i ∈ A.getD j [] ∨ i ∈ B.getD j []
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: A, y :: B, 0, h => by simpa using h
  | x :: A, y :: B, j + 1, h => by
    simp only [List.zipWith_cons_cons, List.getD_cons_succ] at h ⊢; exact mem_zip (j := j) h

/-- a search tree for the sets of relations that can hold together: at each node one relation holds or not, and the list `L` at a
leaf has what is left -/
inductive Br
  | leaf (L : List ℕ)
  | node (i : ℕ) (A B : Br)

/-- `c` has the bits of the relations that are still possible, `nb` has for each relation the bits of those that cannot hold with it -/
def Br.ok (p : List ℕ → Bool) (nb : List ℕ) : Br → ℕ → Bool
  | .leaf L, c => Nat.beq c (bits L) && p L
  | .node i A B, c => A.ok p nb (Nat.xor c (Nat.land c (nb.getD i 0))) && B.ok p nb (Nat.xor c (Nat.land c (Nat.shiftLeft 1 i)))

lemma Br.spec {p : List ℕ → Bool} {nb : List ℕ} {H : ℕ → Prop} (hno : ∀ i j, H i → H j → bit (nb.getD j 0) i = false) (t : Br) :
    ∀ {c : ℕ}, (∀ i, H i → bit c i = true) → t.ok p nb c = true → ∃ L, (∀ i, H i → bit (bits L) i = true) ∧ p L = true := by
  have del : ∀ {c d i : ℕ}, bit c i = true → bit d i = false → bit (Nat.xor c (Nat.land c d)) i = true := by
    intro c d i h1 h2
    rw [bit_eq] at *
    change Nat.testBit (c ^^^ (c &&& d)) i = true
    rw [Nat.testBit_xor, Nat.testBit_and, h1, h2]; rfl
  induction t with
  | leaf L =>
    intro c hc h
    rw [Br.ok, Bool.and_eq_true] at h
    exact ⟨L, Nat.eq_of_beq_eq_true h.1 ▸ hc, h.2⟩
  | node j A B iA iB =>
    intro c hc h
    rw [Br.ok, Bool.and_eq_true] at h
    by_cases hj : H j
    · exact iA (fun i hi => del (hc i hi) (hno i j hi hj)) h.1
    · refine iB (fun i hi => del (hc i hi) ?_) h.2
      have h3 : j ≠ i := fun e => hj (e ▸ hi)
      rw [bit_eq]
      change Nat.testBit (1 <<< j) i = false
      rw [Nat.one_shiftLeft, Nat.testBit_two_pow_of_ne h3]

/-- the pairs of numbers of relations for the pairs of positions in `no` -/
def pairsOf (os : List (ℕ × List ℕ)) (no : List (List ℕ)) : List (ℕ × ℕ) :=
  (List.range no.length).flatMap fun j => (no.getD j []).map fun i => ((os.getD i (0, [])).1, (os.getD j (0, [])).1)

lemma mem_pairsOf {os : List (ℕ × List ℕ)} {no : List (List ℕ)} {i j : ℕ} (h : i ∈ no.getD j []) :
    ((os.getD i (0, [])).1, (os.getD j (0, [])).1) ∈ pairsOf os no := by
  refine List.mem_flatMap.2 ⟨j, List.mem_range.2 ?_, List.mem_map.2 ⟨i, h, rfl⟩⟩
  by_contra h2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 h2)] at h; simp at h

/-- the number of pairs of paths for the first difference `z` in the list of the relation number `i` -/
def cnt (T : Tab) (i z : ℕ) : ℕ := ((T.opens.getD i (0, [])).2.filter fun t => Nat.beq (Nat.div t 256) z).length

lemma cc_le (T : Tab) (L : List ℕ) (z : ℕ) : cc T (bits L) z ≤ (L.map fun i => cnt T i z).sum := by
  have e : ∀ M, cc T M z = ∑ i ∈ Finset.range T.opens.length, bif bit M i then cnt T i z else 0 := fun M => by
    rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]; rfl
  rw [e]
  induction L with
  | nil => simp [bit_eq, bits]
  | cons x L ih =>
    rw [List.map_cons, List.sum_cons]
    refine le_trans (Finset.sum_le_sum (g := fun i => (if i = x then cnt T x z else 0) + bif bit (bits L) i then cnt T i z else 0) fun i _ => ?_) ?_
    · by_cases h : i = x
      · subst h; rw [if_pos rfl]; cases bit (bits (i :: L)) i <;> simp
      · have h1 : bit (bits (x :: L)) i = bit (bits L) i := by
          rw [Bool.eq_iff_iff, bit_eq, bit_eq, testBit_bits, testBit_bits, List.mem_cons]; simp [h]
        rw [if_neg h, zero_add, h1]
    · rw [Finset.sum_add_distrib]
      refine Nat.add_le_add ?_ ih
      rw [Finset.sum_ite_eq']; split_ifs <;> simp

/-- the sums of the rows `L` of the table `K` -/
def vec (K : List (List ℕ)) (m : ℕ) (L : List ℕ) : List ℕ :=
  L.foldr (fun i v => List.zipWith Nat.add (K.getD i []) v) (List.replicate (2 * m) 0)
/-- `cliqueOk` with the numbers in the table `K` -/
def setOk (K : List (List ℕ)) (m V E : ℕ) (L : List ℕ) : Bool :=
  (L.all fun i => Nat.blt i K.length) && (fun v => (Nat.ble v.sum V && Nat.ble (v.map fun x => Nat.sub x 1).sum E) && Nat.beq (v.headD 1) 0) (vec K m L)

lemma setOk_spec {T : Tab} {K : List (List ℕ)} {m V E : ℕ}
    (hK : K = (List.range T.opens.length).map fun i => (List.range (2 * m)).map (cnt T i)) {L : List ℕ} (h : setOk K m V E L = true) :
    cliqueOk m T V E (bits L) = true := by
  rw [setOk, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have e : vec K m L = (List.range (2 * m)).map fun z => (L.map fun i => cnt T i z).sum := by
    clear h2
    induction L with
    | nil => rw [vec, List.foldr_nil]; simp
    | cons x L ih =>
      rw [List.all_cons, Bool.and_eq_true] at h1
      have hx : x < T.opens.length := by simpa [hK] using Nat.le_of_ble_eq_true h1.1
      have k : K.getD x [] = (List.range (2 * m)).map (cnt T x) := by
        rw [hK, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hx]; rfl
      change List.zipWith Nat.add (K.getD x []) (vec K m L) = _
      rw [ih h1.2, k, List.zipWith_map, List.zipWith_self]
      simp
  rw [e] at h2
  simp only [Bool.and_eq_true] at h2
  obtain ⟨⟨c1, c2⟩, c3⟩ := h2
  have mono : ∀ g : ℕ → ℕ, (∀ x y, x ≤ y → g x ≤ g y) → (((List.range (2 * m)).map (cc T (bits L))).map g).sum ≤
      (((List.range (2 * m)).map fun z => (L.map fun i => cnt T i z).sum).map g).sum := fun g hg => by
    rw [List.map_map, List.map_map]
    exact List.sum_le_sum fun z _ => hg _ _ (cc_le T L z)
  simp only [cliqueOk, Bool.and_eq_true]
  refine ⟨⟨Nat.ble_eq_true_of_le ?_, Nat.ble_eq_true_of_le ?_⟩, ?_⟩
  · refine le_trans ?_ (Nat.le_of_ble_eq_true c1)
    simpa using mono id fun _ _ h => h
  · exact (mono (fun x => Nat.sub x 1) fun x y h => Nat.sub_le_sub_right h 1).trans (Nat.le_of_ble_eq_true c2)
  · have h3 := Nat.eq_of_beq_eq_true c3
    have h4 := cc_le T L 0
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp at h3
    · obtain ⟨k, hk⟩ : ∃ k, 2 * m = k + 1 := ⟨2 * m - 1, by omega⟩
      rw [hk, List.range_succ_eq_map] at h3
      simp only [List.map_cons, List.headD_cons] at h3
      rw [Nat.le_zero.1 (h4.trans_eq h3)]; rfl

/-- the bits in `nb` belong to pairs of positions in `no` -/
def nbOk (no : List (List ℕ)) (nb : List ℕ) (n : ℕ) : Bool :=
  allN n fun j => (fun x => allN n fun i => !bit x i || ((no.getD j []).any (Nat.beq i) || (no.getD i []).any (Nat.beq j))) (nb.getD j 0)

/-- The table for the count: `A1` and `A2` are impossible, `L1` and `L2` are assumed not to hold. -/
lemma tabH_of (O : Ok a b c l m) {T : Tab} {V E : ℕ} {A1 L1 : List ℕ} {A2 L2 : List (ℕ × ℕ)} {no : List (List ℕ)} {nb : List ℕ} {t : Br}
    {K : List (List ℕ)} (hK : K = (List.range T.opens.length).map fun i => (List.range (2 * m)).map (cnt T i))
    (h1 : ∀ n ∈ A1, ∃ C, CD.ok l m [cyc (dig n)] C = true)
    (h2 : ∀ p ∈ A2, ∃ C, CD.ok l m [cyc (dig p.1), cyc (dig p.2)] C = true)
    (he : T.ex = bits (A1 ++ L1)) (hA : pairsOf T.opens T.no = A2) (hL : pairsOf T.opens no = L2)
    (tab : ∀ z < 2 * m, tabOk m T z = true) (hn : nbOk (List.zipWith (· ++ ·) T.no no) nb T.opens.length = true)
    (hc : t.ok (setOk K m V E) nb (Nat.sub (Nat.shiftLeft 1 T.opens.length) 1) = true)
    (h : NoExtra a b c L1 L2) : TabH a b c m T V E where
  ex n hb := by
    rw [bit_eq, he, testBit_bits, List.mem_append] at hb
    rcases hb with hb | hb
    · intro h3
      obtain ⟨C, hC⟩ := h1 n hb
      exact excluded O hC (by simpa using h3)
    · exact h.one n hb
  tab := tab
  clique := by
    have key : ∀ i j, i ∈ (List.zipWith (· ++ ·) T.no no).getD j [] → Hol T a b c i → Hol T a b c j → False := by
      intro i j hi h3 h4
      rcases mem_zip (j := j) hi with hi | hi
      · obtain ⟨C, hC⟩ := h2 _ (hA ▸ mem_pairsOf (os := T.opens) hi)
        exact excluded O hC (by simpa using ⟨h3.2, h4.2⟩)
      · exact h.two _ (hL ▸ mem_pairsOf (os := T.opens) hi) h3.2 h4.2
    have mem : ∀ {i : ℕ} {L : List ℕ}, L.any (Nat.beq i) = true → i ∈ L := by
      intro i L h5
      obtain ⟨x, hx, h6⟩ := List.any_eq_true.1 h5
      rw [Nat.eq_of_beq_eq_true h6]; exact hx
    suffices h5 : ∃ L, (∀ i, Hol T a b c i → bit (bits L) i = true) ∧ setOk K m V E L = true by
      obtain ⟨L, h5, h6⟩ := h5; exact ⟨_, h5, setOk_spec hK h6⟩
    refine Br.spec (H := Hol T a b c) (fun i j hi hj => ?_) t (fun i hi => ?_) hc
    · have h3 := allN_spec (allN_spec hn hj.1) hi.1
      cases hb : bit (nb.getD j 0) i with
      | false => rfl
      | true =>
        rw [hb, Bool.not_true, Bool.false_or, Bool.or_eq_true] at h3
        rcases h3 with h3 | h3
        exacts [(key i j (mem h3) hi hj).elim, (key j i (mem h3) hj hi).elim]
    · rw [bit_eq]
      change Nat.testBit (1 <<< T.opens.length - 1) i = true
      rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]; simpa using hi.1

/-- certificates for lists of relations and of pairs -/
lemma certs_one {L : List ℕ} (h : ∃ cs, runL l m [] (codes L) cs = true) : ∀ n ∈ L, ∃ C, CD.ok l m [cyc (dig n)] C = true :=
  fun n h' => exists_cert h (List.mem_map_of_mem (f := fun n => [cyc (dig n)]) h')
lemma certs_two {L : List (ℕ × ℕ)} (h : ∃ cs, runL l m [] (codes2 L) cs = true) :
    ∀ p ∈ L, ∃ C, CD.ok l m [cyc (dig p.1), cyc (dig p.2)] C = true :=
  fun p h' => exists_cert h (List.mem_map_of_mem (f := fun p : ℕ × ℕ => [cyc (dig p.1), cyc (dig p.2)]) h')

end OrderFiveSeven
