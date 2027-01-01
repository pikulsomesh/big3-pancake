import OrderFiveSeven.Collapse
import OrderFiveSeven.Main
import OrderFiveSeven.Tree
import OrderFiveSeven.FinLoop

/-! Certificates that some relations are impossible, for both sides together: a table of cosets of `⟨b, c⟩`, a table of cosets of
`⟨aba, c⟩`, or a derivation of a relation that is assumed not to hold. -/

namespace OrderFiveSeven

universe u

open OrderSix PathTheorem HardCase

/-- the relation number `n` for `a, b, c`, or for `b, a, c` -/
def sideW (s : Bool) (n : ℕ) : List ℕ := bif s then swapW (cyc (dig n)) else cyc (dig n)

/-- a certificate that relations are impossible -/
inductive Ct
  | cd (C : CD)
  | co (A : OrderFive.Facts) (n S : ℕ)
  | one (s : Bool) (i : ℕ) (E : ED)
  | two (s : Bool) (i j : ℕ) (E F : ED)

/-- `Q` is a list of words that are powers of `t` -/
noncomputable def Ct.ok (Q R : List (List ℕ)) : Ct → Bool
  | .cd C => C.ok 7 7 R
  | .co A n S => thm 7 7 A R ([0, 1, 0] :: [2] :: Q) [0] n S
  | .one s i E => extra77.any (Nat.beq i) && E.ok 7 7 R (sideW s i)
  | .two s i j E F => (extraP77.any fun p => Nat.beq p.1 i && Nat.beq p.2 j) && (E.ok 7 7 R (sideW s i) && F.ok 7 7 R (sideW s j))

/-- No relation and no pair of relations of the lists holds, for `a, b, c` and for `b, a, c`. -/
structure NoBoth {G : Type u} [Group G] (a b c : G) : Prop where
  l : NoExtra a b c extra77 extraP77
  r : NoExtra b a c extra77 extraP77

variable {G : Type u} [Group G] {a b c : G}

lemma NoBoth.swap (h : NoBoth a b c) : NoBoth b a c := ⟨h.r, h.l⟩

lemma ev_sideW (s : Bool) (n : ℕ) : ev a b c (sideW s n) = bif s then ev b a c (cyc (dig n)) else ev a b c (cyc (dig n)) := by
  cases s
  · rfl
  · exact ev_swapW _

theorem Ct.spec (O : OkS a b c 7 7) (N : NoBoth a b c) {Q R : List (List ℕ)} : ∀ {C : Ct}, C.ok Q R = true →
    (∀ v ∈ R, ev a b c v = 1) → (∀ q ∈ Q, ev a b c q ∈ Subgroup.zpowers (turn a b c)) → False
  | .cd C, h, hR, _ => excluded O.toOk h hR
  | .co A n S, h, hR, hQ => collapse O h hR hQ
  | .one s i E, h, hR, _ => by
    rw [Ct.ok, Bool.and_eq_true] at h
    obtain ⟨j, hj, e⟩ := List.any_eq_true.1 h.1
    obtain rfl := Nat.eq_of_beq_eq_true e
    have h1 := big_elem O.toOk h.2 hR
    rw [ev_sideW] at h1
    cases s
    · exact N.l.one _ hj h1
    · exact N.r.one _ hj h1
  | .two s i j E F, h, hR, _ => by
    rw [Ct.ok, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨p, q⟩, hj, e⟩ := List.any_eq_true.1 h.1
    rw [Bool.and_eq_true] at e
    obtain rfl := Nat.eq_of_beq_eq_true e.1
    obtain rfl := Nat.eq_of_beq_eq_true e.2
    have h1 := big_elem O.toOk h.2.1 hR
    have h2 := big_elem O.toOk h.2.2 hR
    rw [ev_sideW] at h1 h2
    cases s
    · exact N.l.two _ hj h1 h2
    · exact N.r.two _ hj h1 h2

/-! ### One word and one relation -/

/-- the relations if the word number `j` is a power of `t` and the relation number `i` holds -/
def itemR (j i : ℕ) : List (List ℕ) := tRel (words77.getD j []) ++ [relW i]
/-- the word number `j` is a power of `t` and the relation number `i` holds -/
structure Item (a b c : G) (j i : ℕ) : Prop where
  w : Holds words77 a b c j
  r : ev a b c (relW i) = 1

lemma Item.rel (I : TheoremD.Invs a b c) {j i : ℕ} (h : Item a b c j i) : ∀ v ∈ itemR j i, ev a b c v = 1 := by
  intro v hv
  rcases List.mem_append.1 hv with hv | hv
  · exact holds_rel I h.w v hv
  · rw [List.mem_singleton.1 hv]; exact h.r

/-- a word alone is impossible -/
theorem word_spec (O : OkS a b c 7 7) (N : NoBoth a b c) {j : ℕ} (h : ∃ C : Ct, C.ok [words77.getD j []] (tRel (words77.getD j [])) = true) :
    ¬ Holds words77 a b c j := by
  intro H
  obtain ⟨C, h⟩ := h
  refine Ct.spec O N h (holds_rel O.I H) fun q hq => ?_
  obtain ⟨k, hk⟩ := H
  rw [List.mem_singleton.1 hq, hk]; exact Subgroup.zpow_mem_zpowers _ k

/-- one certificate for each pair of a word and a relation -/
noncomputable def rowsOk : List (ℕ × ℕ) → List Ct → Bool
  | [], _ => true
  | _ :: _, [] => false
  | k :: ks, C :: cs => C.ok [words77.getD k.1 []] (itemR k.1 k.2) && rowsOk ks cs

theorem rows_spec (O : OkS a b c 7 7) (N : NoBoth a b c) {ks : List (ℕ × ℕ)} (h : ∃ cs, rowsOk ks cs = true) {k : ℕ × ℕ} (hk : k ∈ ks) :
    ¬ Item a b c k.1 k.2 := by
  intro H
  obtain ⟨cs, h⟩ := h
  induction ks generalizing cs with
  | nil => simp at hk
  | cons k' ks ih =>
    cases cs with
    | nil => simp [rowsOk] at h
    | cons C cs =>
      rw [rowsOk, Bool.and_eq_true] at h
      rcases List.mem_cons.1 hk with rfl | hk
      · refine Ct.spec O N h.1 (H.rel O.I) fun q hq => ?_
        obtain ⟨n, hn⟩ := H.w
        rw [List.mem_singleton.1 hq, hn]; exact Subgroup.zpow_mem_zpowers _ n
      · exact ih hk cs h.2

/-! ### The same for both sides -/

def pairR (j i j' i' : ℕ) : List (List ℕ) := itemR j i ++ (itemR j' i').map swapW

lemma pair_rel (O : OkS a b c 7 7) {j i j' i' : ℕ} (H : Item a b c j i) (H' : Item b a c j' i') : ∀ v ∈ pairR j i j' i', ev a b c v = 1 := by
  intro v hv
  rcases List.mem_append.1 hv with hv | hv
  · exact H.rel O.I v hv
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
    rw [ev_swapW]; exact H'.rel (swap_invs' O.I) w hw

def pairQ (j j' : ℕ) : List (List ℕ) := [words77.getD j [], swapW (words77.getD j' [])]

lemma pair_pow (O : OkS a b c 7 7) {j i j' i' : ℕ} (H : Item a b c j i) (H' : Item b a c j' i') :
    ∀ q ∈ pairQ j j', ev a b c q ∈ Subgroup.zpowers (turn a b c) := by
  intro q hq
  simp only [pairQ, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · obtain ⟨k, hk⟩ := H.w
    rw [hk]; exact Subgroup.zpow_mem_zpowers _ k
  · obtain ⟨k, hk⟩ := H'.w
    rw [ev_swapW, hk, turn_swap O.I O.h3]; exact Subgroup.zpow_mem_zpowers _ k

/-- one certificate for each pair of items `(j, i), (j', i')` -/
noncomputable def pairsOk : List ((ℕ × ℕ) × (ℕ × ℕ)) → List Ct → Bool
  | [], _ => true
  | _ :: _, [] => false
  | k :: ks, C :: cs => C.ok (pairQ k.1.1 k.2.1) (pairR k.1.1 k.1.2 k.2.1 k.2.2) && pairsOk ks cs

theorem pairL_spec (O : OkS a b c 7 7) (N : NoBoth a b c) {ks : List ((ℕ × ℕ) × (ℕ × ℕ))} (h : ∃ cs, pairsOk ks cs = true)
    {k : (ℕ × ℕ) × (ℕ × ℕ)} (hk : k ∈ ks) (H : Item a b c k.1.1 k.1.2) (H' : Item b a c k.2.1 k.2.2) : False := by
  obtain ⟨cs, h⟩ := h
  induction ks generalizing cs with
  | nil => simp at hk
  | cons k' ks ih =>
    cases cs with
    | nil => simp [pairsOk] at h
    | cons C cs =>
      rw [pairsOk, Bool.and_eq_true] at h
      rcases List.mem_cons.1 hk with rfl | hk
      · exact Ct.spec O N h.1 (pair_rel O H H') (pair_pow O H H')
      · exact ih hk cs h.2

/-! ### Derived relations and short loops -/

/-- each word of the list is derived from `R` -/
noncomputable def drL (R : List (List ℕ)) : List (List ℕ) → List ED → Bool
  | [], _ => true
  | _ :: _, [] => false
  | w :: ws, E :: es => E.ok 7 7 R w && drL R ws es

lemma dr_spec (O : OkS a b c 7 7) {R ws : List (List ℕ)} (h : ∃ es, drL R ws es = true) (hR : ∀ v ∈ R, ev a b c v = 1) :
    ∀ w ∈ ws, ev a b c w = 1 := by
  obtain ⟨es, h⟩ := h
  induction ws generalizing es with
  | nil => simp
  | cons w ws ih =>
    cases es with
    | nil => simp [drL] at h
    | cons E es =>
      rw [drL, Bool.and_eq_true] at h
      intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact big_elem O.toOk h.1 hR
      · exact ih es h.2 v hv

/-- each word of the list is impossible together with `R` -/
noncomputable def exL (Q R : List (List ℕ)) : List (List ℕ) → List Ct → Bool
  | [], _ => true
  | _ :: _, [] => false
  | w :: ws, C :: cs => C.ok Q (R ++ [w]) && exL Q R ws cs

lemma ex_spec (O : OkS a b c 7 7) (N : NoBoth a b c) {Q R ws : List (List ℕ)} (h : ∃ cs, exL Q R ws cs = true) (hR : ∀ v ∈ R, ev a b c v = 1)
    (hQ : ∀ q ∈ Q, ev a b c q ∈ Subgroup.zpowers (turn a b c)) : ∀ w ∈ ws, ev a b c w ≠ 1 := by
  obtain ⟨cs, h⟩ := h
  induction ws generalizing cs with
  | nil => simp
  | cons w ws ih =>
    cases cs with
    | nil => simp [exL] at h
    | cons C cs =>
      rw [exL, Bool.and_eq_true] at h
      intro v hv e
      rcases List.mem_cons.1 hv with rfl | hv
      · exact Ct.spec O N h.1 (rel_snoc hR e) hQ
      · exact ih cs h.2 v hv e

/-- A short loop follows from the relations `P`, and its exceptions are impossible. -/
theorem loop_use [Fintype G] [DecidableEq G] {χ : G →* ℤˣ} (O : OkS a b c 7 7) (L : Loop a b c χ) (N : NoBoth a b c)
    {R X P Q : List (List ℕ)} {xs : List ℕ} {p : ℕ} (C : LoopC R X xs p) (h1 : ∃ es, drL P R es = true)
    (h2 : ∃ cs, exL Q (P ++ R) X cs = true) (hP : ∀ v ∈ P, ev a b c v = 1) (hQ : ∀ q ∈ Q, ev a b c q ∈ Subgroup.zpowers (turn a b c)) :
    OrderFive.HC a b c := by
  have h3 := dr_spec O h1 hP
  exact loop_hamilton O L N.l C h3 (ex_spec O N h2 (fun v hv => (List.mem_append.1 hv).elim (hP v) (h3 v)) hQ)

/-- the same with separate lists: `R` holds, and the exceptions are impossible together with `S` -/
theorem loop_use2 [Fintype G] [DecidableEq G] {χ : G →* ℤˣ} (O : OkS a b c 7 7) (L : Loop a b c χ) (N : NoBoth a b c)
    {R X S Q : List (List ℕ)} {xs : List ℕ} {p : ℕ} (C : LoopC R X xs p) (hR : ∀ v ∈ R, ev a b c v = 1)
    (h2 : ∃ cs, exL Q S X cs = true) (hS : ∀ v ∈ S, ev a b c v = 1) (hQ : ∀ q ∈ Q, ev a b c q ∈ Subgroup.zpowers (turn a b c)) :
    OrderFive.HC a b c :=
  loop_hamilton O L N.l C hR (ex_spec O N h2 hS hQ)

/-- Two sides with overlap 1, as one structure. -/
structure Both (a b c : G) [Fintype G] (χ : G →* ℤˣ) : Prop where
  O : OkS a b c 7 7
  O' : OkS b a c 7 7
  L : Loop a b c χ
  L' : Loop b a c χ
  N : NoBoth a b c

lemma Both.swap [Fintype G] {χ : G →* ℤˣ} (B : Both a b c χ) : Both b a c χ := ⟨B.O', B.O, B.L', B.L, B.N.swap⟩

lemma ev_swapW' {w : List ℕ} (h : ev a b c w = 1) : ∀ v ∈ [swapW w], ev b a c v = 1 := fun v hv => by
  rw [List.mem_singleton.1 hv, ev_swapW]; exact h

end OrderFiveSeven

#print axioms OrderFiveSeven.rows_spec
#print axioms OrderFiveSeven.pairL_spec
#print axioms OrderFiveSeven.loop_use
