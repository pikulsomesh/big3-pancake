import OrderFiveNine.Count

/-! The table for the count when some relations `R` are known to hold: open relations with 3 or 4 letters `a`, and pairs of
them, are impossible together with `R`. A search tree goes through the sets of relations that are left. -/

namespace OrderFiveNine

universe u

open OrderSix PathTheorem OrderFive

variable {G : Type u} [Group G] {a b c : G} {l m : ℕ}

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

/-- the number of pairs of paths for the first difference `z` in the list of the relation number `i` -/
def cnt (T : Tab) (i z : ℕ) : ℕ := ((T.opens.getD i (0, [])).2.filter fun t => Nat.beq (Nat.div t 1024) z).length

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

lemma vec_spec {T : Tab} {K : List (List ℕ)} {m : ℕ} (hK : K = (List.range T.opens.length).map fun i => (List.range (2 * m)).map (cnt T i))
    {L : List ℕ} (h : (L.all fun i => Nat.blt i K.length) = true) : ∀ z < 2 * m, cc T (bits L) z ≤ (vec K m L).getD z 0 := by
  have e : vec K m L = (List.range (2 * m)).map fun z => (L.map fun i => cnt T i z).sum := by
    induction L with
    | nil => rw [vec, List.foldr_nil]; simp
    | cons x L ih =>
      rw [List.all_cons, Bool.and_eq_true] at h
      have hx : x < T.opens.length := by simpa [hK] using Nat.le_of_ble_eq_true h.1
      have k : K.getD x [] = (List.range (2 * m)).map (cnt T x) := by
        rw [hK, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hx]; rfl
      change List.zipWith Nat.add (K.getD x []) (vec K m L) = _
      rw [ih h.2, k, List.zipWith_map, List.zipWith_self]
      simp
  intro z hz
  rw [e, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hz]
  exact cc_le T L z

/-- the sum, and the excess over 1, of a list of numbers of pairs -/
def veOk (V E : ℕ) (v : List ℕ) : Bool := Nat.ble v.sum V && Nat.ble (v.map fun x => Nat.sub x 1).sum E

/-- the bounds for the subsets of the exits, |bc| = 5 -/
def kap5 : List ℕ := [0, 0, 6, 8, 16, 20, 30, 30, 40, 40, 50]

/-- a set of relations that is no obstacle for the count -/
def setOk (K : List (List ℕ)) (m : ℕ) (L : List ℕ) : Bool :=
  (L.all fun i => Nat.blt i K.length) && (fun v => Nat.beq (v.headD 1) 0 && (bif Nat.beq m 9 then veOk 11 11 v || veOk 17 3 v else
    Nat.beq m 5 && (veOk 4 4 v || veOk 5 0 v || brute (fun x y => v.getD (mulD m (invD m x) y) 0) kap5 10 [] 0))) (vec K m L)

lemma cap9a : Cap 9 fun n => n * min (n - 1 + 11) 11 := Cap.of_list [(5, 0), (3, 0), (3, 0), (3, 2), (3, 2), (3, 2), (3, 2), (3, 2), (4, 7), (4, 7), (5, 12), (5, 12), (6, 17), (6, 17), (7, 22), (7, 22), (7, 22), (8, 28), (9, 34), (9, 34), (10, 40), (11, 46), (12, 53), (13, 60), (14, 67), (15, 74), (15, 74), (13, 60), (13, 60), (12, 53), (12, 53), (12, 53), (11, 46), (11, 46), (11, 46), (11, 46), (11, 46), (11, 46), (11, 46), (11, 46), (11, 46), (12, 53), (12, 53), (12, 53), (12, 53), (12, 53), (12, 53), (12, 53), (12, 53), (12, 53)] (by decide +kernel) (by decide) (by decide)
lemma cap9b : Cap 9 fun n => n * min (n - 1 + 3) 17 := Cap.of_list [(5, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (4, 0), (4, 0), (4, 0), (4, 0), (4, 0), (5, 0), (5, 0), (5, 0), (5, 0), (5, 0), (6, 0), (6, 0), (6, 0), (6, 0), (6, 0), (7, 4), (7, 4), (7, 4), (7, 4), (7, 4), (7, 4), (7, 4), (7, 4), (7, 4), (8, 11), (8, 11), (8, 11), (8, 11), (8, 11), (8, 11), (8, 11), (9, 18), (9, 18), (9, 18), (9, 18), (9, 18), (9, 18), (10, 26), (10, 26), (10, 26), (10, 26)] (by decide +kernel) (by decide) (by decide)
lemma cap5a : Cap 5 fun n => n * min (n - 1 + 4) 4 := Cap.of_list [(5, 0), (4, 0), (4, 0), (4, 0), (4, 0), (4, 0), (5, 0), (5, 0), (5, 0), (6, 2), (6, 2), (6, 2), (6, 2), (6, 2), (6, 2), (6, 2), (7, 6), (7, 6), (7, 6), (8, 10), (8, 10)] (by decide +kernel) (by decide) (by decide)
lemma cap5c : Cap 5 fun n => n * min (n - 1 + 0) 5 := Cap.of_list [(5, 0), (4, 0), (4, 0), (4, 0), (4, 0), (4, 0), (5, 0), (5, 0), (5, 0), (6, 0), (6, 0), (6, 0), (6, 0), (6, 0), (6, 0), (6, 0), (6, 0), (6, 0), (7, 3), (7, 3), (7, 3)] (by decide +kernel) (by decide) (by decide)
lemma cap5b : Cap 5 fun n => kap5.getD n 0 := Cap.of_list [(5, 0), (4, 0), (4, 0), (4, 0), (4, 0), (4, 0), (5, 0), (5, 0), (5, 0), (6, 2), (6, 2), (6, 2), (6, 2), (6, 2), (6, 2), (6, 2), (7, 6), (7, 6), (7, 6), (8, 10), (8, 10)] (by decide +kernel) (by decide) (by decide)

lemma setOk_spec (O : OkS a b c l m) {T : Tab} {K : List (List ℕ)} (hK : K = (List.range T.opens.length).map fun i => (List.range (2 * m)).map (cnt T i))
    {L : List ℕ} (h : setOk K m L = true) : ∃ κ, KB m (cc T (bits L)) κ ∧ Cap m κ := by
  rw [setOk, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have hv := vec_spec hK h1
  have hlen : (vec K m L).length = 2 * m := by
    clear hv h2
    induction L with
    | nil => simp [vec]
    | cons x L ih =>
      rw [List.all_cons, Bool.and_eq_true] at h1
      have hx : x < T.opens.length := by simpa [hK] using Nat.le_of_ble_eq_true h1.1
      have k : K.getD x [] = (List.range (2 * m)).map (cnt T x) := by
        rw [hK, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hx]; rfl
      change (List.zipWith Nat.add (K.getD x []) (vec K m L)).length = _
      rw [List.length_zipWith, ih h1.2, k]; simp
  generalize vec K m L = v at hv h2 hlen
  simp only [Bool.and_eq_true] at h2
  obtain ⟨h0, h2⟩ := h2
  have p := O.pos
  have v0 : v.getD 0 0 = 0 := by
    have h3 := Nat.eq_of_beq_eq_true h0
    cases v with
    | nil => rfl
    | cons x v => simpa using h3
  have sum_eq : ∀ g : ℕ → ℕ, ∑ z ∈ Finset.range (2 * m), g (v.getD z 0) = (v.map g).sum := fun g => by
    rw [← hlen, Finset.sum_range, ← List.sum_ofFn]
    congr 1
    refine List.ext_getElem (by simp) fun i h3 h4 => ?_
    have h5 : i < v.length := by simpa using h3
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h5]
  have ve : ∀ {V E : ℕ}, veOk V E v = true → KB m (fun z => v.getD z 0) fun n => n * min (n - 1 + E) V := fun {V E} h => by
    rw [veOk, Bool.and_eq_true] at h
    refine KB_VE O v0 ?_ ?_ fun n => le_rfl
    · refine (sum_eq id).trans_le ?_
      rw [List.map_id]; exact Nat.le_of_ble_eq_true h.1
    · rw [sum_eq fun x => x - 1]; exact Nat.le_of_ble_eq_true h.2
  have mono : ∀ {κ}, KB m (fun z => v.getD z 0) κ → KB m (cc T (bits L)) κ := fun {κ} h S hS => by
    refine le_trans (Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun d' hd' => ?_) (h S hS)
    exact hv _ (mulD_lt O _ _)
  rcases O.h57 with rfl | rfl
  · simp only [show Nat.beq 5 9 = false from rfl, show Nat.beq 5 5 = true from rfl, cond_false, Bool.true_and, Bool.or_eq_true] at h2
    rcases h2 with (h2 | h2) | h2
    · exact ⟨_, mono (ve h2), cap5a⟩
    · exact ⟨_, mono (ve h2), cap5c⟩
    · exact ⟨_, mono (KB_brute h2), cap5b⟩
  · simp only [show Nat.beq 9 9 = true from rfl, _root_.cond_true, Bool.or_eq_true] at h2
    rcases h2 with h2 | h2
    · exact ⟨_, mono (ve h2), cap9a⟩
    · exact ⟨_, mono (ve h2), cap9b⟩

/-- the bits in `nb` belong to pairs in the list `Y` -/
def nbOk (Y : List (ℕ × ℕ)) (nb : List ℕ) (n : ℕ) : Bool :=
  allN n fun j => (fun x => Nat.beq x 0 || allN n fun i => !bit x i || Y.any fun p => (Nat.beq p.1 i && Nat.beq p.2 j) || (Nat.beq p.1 j && Nat.beq p.2 i)) (nb.getD j 0)

/-- the relation number `i` of the open ones -/
def opR (T : Tab) (i : ℕ) : List ℕ := cyc (dig (T.opens.getD i (0, [])).1)

/-- the facts about the table that do not depend on the case -/
structure TabD (l m : ℕ) (T : Tab) (K : List (List ℕ)) : Prop where
  ex : ∀ {G : Type u} [Group G] {a b c : G}, OkS a b c l m → ∀ n, bit T.ex n = true → ev a b c (cyc (dig n)) ≠ 1
  tab : ∀ z < 2 * m, tabOk m T z = true
  cnt : K = (List.range T.opens.length).map fun i => (List.range (2 * m)).map (cnt T i)

/-- The table for the count: the open relations with numbers in `X`, and the pairs in `Y`, are impossible together with `R`. -/
lemma tabH_of (O : OkS a b c l m) {T : Tab} {K : List (List ℕ)} (D : TabD.{u} l m T K) {R : List (List ℕ)} (hR : ∀ v ∈ R, ev a b c v = 1)
    {X : List ℕ} (hX : ∀ i ∈ X, ev a b c (opR T i) ≠ 1)
    {Y : List (ℕ × ℕ)} (hY : ∃ cs, runS l m R (Y.map fun p => [opR T p.1, opR T p.2]) cs = true)
    {nb : List ℕ} {t : Br} (hn : nbOk Y nb T.opens.length = true)
    (hc : t.ok (setOk K m) nb (Nat.xor (Nat.sub (Nat.shiftLeft 1 T.opens.length) 1) (bits X)) = true) : TabH a b c m T where
  ex := D.ex O
  tab := D.tab
  clique := by
    suffices h5 : ∃ L, (∀ i, Hol T a b c i → bit (bits L) i = true) ∧ setOk K m L = true by
      obtain ⟨L, h5, h6⟩ := h5
      obtain ⟨κ, h7, h8⟩ := setOk_spec O D.cnt h6
      exact ⟨_, κ, h5, h7, h8⟩
    have no : ∀ i j, Hol T a b c i → Hol T a b c j → ∀ p ∈ Y, ¬ (p.1 = i ∧ p.2 = j) := by
      rintro i j hi hj p hp ⟨rfl, rfl⟩
      exact runS_spec O hY hR (List.mem_map_of_mem hp) (by simpa using ⟨hi.2, hj.2⟩)
    refine Br.spec (H := Hol T a b c) (fun i j hi hj => ?_) t (fun i hi => ?_) hc
    · have h3 := allN_spec hn hj.1
      cases hb : bit (nb.getD j 0) i with
      | false => rfl
      | true =>
        rw [Bool.or_eq_true] at h3
        rcases h3 with h3 | h3
        · rw [Nat.eq_of_beq_eq_true h3, bit_eq] at hb; simp at hb
        · have h3 := allN_spec h3 hi.1
          rw [hb, Bool.not_true, Bool.false_or] at h3
          obtain ⟨p, hp, h4⟩ := List.any_eq_true.1 h3
          rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h4
          rcases h4 with h4 | h4
          · exact (no i j hi hj p hp ⟨Nat.eq_of_beq_eq_true h4.1, Nat.eq_of_beq_eq_true h4.2⟩).elim
          · exact (no j i hj hi p hp ⟨Nat.eq_of_beq_eq_true h4.1, Nat.eq_of_beq_eq_true h4.2⟩).elim
    · rw [bit_eq]
      change Nat.testBit ((1 <<< T.opens.length - 1) ^^^ bits X) i = true
      rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
      have h1 : Nat.testBit (bits X) i = false := by
        cases h : Nat.testBit (bits X) i with
        | false => rfl
        | true => exact (hX i (testBit_bits.1 h) hi.2).elim
      rw [h1]; simpa using hi.1

/-- certificates for a list of open relations -/
lemma certs_one (O : OkS a b c l m) {T : Tab} {R : List (List ℕ)} (hR : ∀ v ∈ R, ev a b c v = 1) {X : List ℕ}
    (h : ∃ cs, runS l m R (X.map fun i => [opR T i]) cs = true) : ∀ i ∈ X, ev a b c (opR T i) ≠ 1 := fun _ hi h1 =>
  runS_spec O h hR (List.mem_map_of_mem hi) (by simpa using h1)

/-- certificates for a list of numbers of relations -/
lemma certs_num (O : OkS a b c l m) {L : List ℕ} (h : ∃ cs, runS l m [] (codes L) cs = true) : ∀ n ∈ L, ev a b c (cyc (dig n)) ≠ 1 := fun _ hn h1 =>
  runS_spec O h (by simp) (List.mem_map_of_mem hn) (by simpa using h1)

end OrderFiveNine
