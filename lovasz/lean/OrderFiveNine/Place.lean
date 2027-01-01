import OrderFiveNine.Relations
import OrderFive.Place

/-! The places of the loop `(abac)ᵏ` (section 5 of `ORDER59.md`). Two places that are closer than in `Δ` give a word
`u d x e v` that is a power of `t = abac`, with `u, v ∈ {1, a}`, `d, e ∈ ⟨b, c⟩`, `x ∈ {1, a, aca, acaca, acacaca}`. Such an element is
inverted by `c` and `aba`. Each word gets a number, its tag: 0 if it is excluded or has odd length, 1 if it is a power of
`abac` already in `Δ`, and `r + 2` if it is a conjugate of the word number `r` of a list `P` or of its inverse. -/

namespace OrderFiveNine

universe u

open OrderSix PathTheorem HardCase
open OrderFive (aif tpow invRel invRel_spec ev_tpow ev_rev conj_cs cs)

/-- a certificate for a relation in the group: a table of elements and a path -/
structure ED where
  A : OrderFive.Facts
  n : ℕ
  S : ℕ

noncomputable def ED.ok (l m : ℕ) (R : List (List ℕ)) (w : List ℕ) (C : ED) : Bool := thm l m C.A R [] w C.n C.S

lemma elem_spec {W : Type*} [Group W] {x y z : W} {l m : ℕ} (hx : x * x = 1) (hy : y * y = 1) (hz : z * z = 1)
    (hW : ∀ w ∈ base l m, ev x y z w = 1) {C : ED} {R : List (List ℕ)} {w : List ℕ} (h : C.ok l m R w = true)
    (hR : ∀ v ∈ R, ev x y z v = 1) : ev x y z w = 1 := by
  obtain ⟨h1, h2⟩ := thm_ok h
  have := h1.word hx hy hz (fun v hv => (List.mem_append.1 hv).elim (hW v) (hR v)) (1 : W) (by simp) h2
  simpa [OrderFive.ac] using this

/-- the reason for one word: excluded, a power of `abac` in `Δ`, a conjugate of one of the words of the list, or odd length -/
inductive Kind
  | ex (C : CS)
  | pw (neg : Bool) (k : ℕ) (C : ED)
  | rp (r : ℕ) (g : List Bool) (inv : Bool) (C : ED)
  | odd

def mid : ℕ → List ℕ
  | 0 => []
  | 1 => [0]
  | 2 => [0, 2, 0]
  | 3 => [0, 2, 0, 2, 0]
  | _ => [0, 2, 0, 2, 0, 2, 0]
def placeW (x : ℕ) (u v : Bool) (d e : ℕ) : List ℕ := aif u ++ (dw d ++ (mid x ++ (dw e ++ aif v)))

/-- the check of a reason for the tag `t` -/
noncomputable def Kind.ok (l m : ℕ) (P : List (List ℕ)) (t : ℕ) (w : List ℕ) : Kind → Bool
  | .ex C => Nat.beq t 0 && C.ok l m (invRel w)
  | .pw s k C => Nat.beq t 1 && C.ok l m [] (w ++ tpow s k)
  | .rp r g s C => Nat.beq t (Nat.add r 2) &&
      C.ok l m [] (w ++ (cs g ++ ((bif s then (P.getD r []).reverse else P.getD r []) ++ (cs g).reverse)))
  | .odd => Nat.beq t 0 && Nat.beq (Nat.mod w.length 2) 1

/-- all words of a list, the tags and the reasons are in two other lists -/
noncomputable def kindsOk (l m : ℕ) (P : List (List ℕ)) : List ℕ → List (List ℕ) → List Kind → Bool
  | [], [], _ => true
  | t :: ts, w :: ws, k :: ks => k.ok l m P t w && kindsOk l m P ts ws ks
  | _, _, _ => false

def placesOf (m x : ℕ) (u v : Bool) : List (List ℕ) :=
  (List.range (2 * m)).flatMap fun d => (if x = 0 then [0] else List.range (2 * m)).map fun e => placeW x u v d e

/-- the position of `placeW x u v d e` in the list -/
def pos (m x d e : ℕ) : ℕ := if x = 0 then d else d * (2 * m) + e

lemma flatMap_get {α : Type*} (f : ℕ → List α) (k : ℕ) (hf : ∀ i, (f i).length = k) (n : ℕ) {d e : ℕ} (hd : d < n) (he : e < k) :
    ((List.range n).flatMap f)[d * k + e]? = (f d)[e]? := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hl : ((List.range n).flatMap f).length = n * k := by
      rw [List.length_flatMap, List.map_congr_left (g := fun _ => k) fun i _ => hf i]; simp
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hd with h | rfl
    · rw [List.getElem?_append_left, ih h]
      rw [hl]; calc d * k + e < d * k + k := by omega
        _ = (d + 1) * k := by ring
        _ ≤ n * k := Nat.mul_le_mul_right _ h
    · rw [List.getElem?_append_right (by rw [hl]; omega), hl]; congr 1; omega

lemma placesOf_get {m x : ℕ} {u v : Bool} {d e : ℕ} (hd : d < 2 * m) (he : if x = 0 then e = 0 else e < 2 * m) :
    (placesOf m x u v)[pos m x d e]? = some (placeW x u v d e) := by
  unfold placesOf pos
  by_cases h : x = 0
  · simp only [h, if_true] at he ⊢
    subst he
    have := flatMap_get (fun d => [placeW 0 u v d 0]) 1 (fun _ => rfl) (2 * m) hd (e := 0) (by norm_num)
    simpa using this
  · simp only [h, if_false] at he ⊢
    rw [flatMap_get _ (2 * m) (by simp) (2 * m) hd he]
    simp [he]

/-- the word number `r` is a power of `abac` -/
def Holds {G : Type u} [Group G] (P : List (List ℕ)) (a b c : G) (r : ℕ) : Prop := ∃ n : ℤ, ev a b c (P.getD r []) = turn a b c ^ n

section
variable {G : Type u} [Group G] {a b c : G} {l m : ℕ}

lemma ev_parity {χ : G →* ℤˣ} (X : Odd3 χ a b c) {w : List ℕ} (hw : ∀ g ∈ w, g < 3) {n : ℤ} (h : ev a b c w = turn a b c ^ n) :
    w.length % 2 = 0 := by
  have key : ∀ w : List ℕ, (∀ g ∈ w, g < 3) → χ (ev a b c w) = (-1) ^ w.length := by
    intro w
    induction w with
    | nil => simp
    | cons g w ih =>
      intro hw
      rw [ev_cons, map_mul, ih fun g hg => hw g (by simp [hg]), List.length_cons, pow_succ']
      have := hw g (by simp)
      congr 1
      interval_cases g
      exacts [X.xa, X.xb, X.xc]
  have h3 := key w hw
  rcases Nat.mod_two_eq_zero_or_one w.length with h2 | h2
  · exact h2
  · rw [h, map_zpow, show χ (turn a b c) = 1 by simp [turn, X.xa, X.xb, X.xc], one_zpow,
      ← Nat.div_add_mod w.length 2, h2, pow_add, pow_mul] at h3
    exact absurd h3 (by simp)

lemma placeW_lt {x : ℕ} {u v : Bool} {d e : ℕ} : ∀ g ∈ placeW x u v d e, g < 3 := by
  have hdw : ∀ n, ∀ g ∈ dw n, g < 3 := by
    intro n g hg
    simp only [dw, List.mem_append, List.mem_flatten, List.mem_replicate] at hg
    rcases hg with ⟨l, ⟨-, rfl⟩, h⟩ | ⟨-, rfl⟩
    · simp at h; omega
    · norm_num
  have hif : ∀ u, ∀ g ∈ aif u, g < 3 := by
    intro u; cases u <;> simp [aif]
  intro g hg
  simp only [placeW, List.mem_append] at hg
  rcases hg with h | h | h | h | h
  · exact hif u g h
  · exact hdw d g h
  · rcases x with _ | _ | _ | _ | x <;> simp [mid] at h <;> omega
  · exact hdw e g h
  · exact hif v g h

/-- the words of one list: a power of `t` in `G` is a power of `τ` in `Δ`, or one of the words of `P` is a power of `t` -/
theorem kinds_spec {W : Type*} [Group W] {x y z : W} (hx : x * x = 1) (hy : y * y = 1) (hz : z * z = 1)
    (hW : ∀ w ∈ base l m, ev x y z w = 1) (hτ : ∀ s k, ∃ n : ℤ, ev x y z (tpow s k) = turn x y z ^ n)
    (O : OkS a b c l m) {χ : G →* ℤˣ} (X : Odd3 χ a b c) {P : List (List ℕ)} {ts : List ℕ} {ws : List (List ℕ)} {ks : List Kind}
    (h : kindsOk l m P ts ws ks = true) {i : ℕ} {w : List ℕ} (hw : ws[i]? = some w) (hlt : ∀ g ∈ w, g < 3)
    {n : ℤ} (h1 : ev a b c w = turn a b c ^ n) :
    (ts.getD i 0 = 1 ∧ ∃ k : ℤ, ev x y z w = turn x y z ^ k) ∨ ∃ r, ts.getD i 0 = r + 2 ∧ Holds P a b c r := by
  have I := O.I
  induction ws generalizing ks ts i with
  | nil => simp at hw
  | cons v ws ih =>
    cases ts with
    | nil => simp [kindsOk] at h
    | cons t ts =>
    cases ks with
    | nil => simp [kindsOk] at h
    | cons k ks =>
      rw [kindsOk, Bool.and_eq_true] at h
      cases i with
      | succ i => simpa using ih h.2 (by simpa using hw)
      | zero =>
        obtain rfl : v = w := by simpa using hw
        rw [List.getD_cons_zero]
        obtain ⟨h, -⟩ := h
        cases k with
        | ex C =>
          rw [Kind.ok, Bool.and_eq_true] at h
          exact (excludedS O h.2 (invRel_spec I h1)).elim
        | pw s k C =>
          rw [Kind.ok, Bool.and_eq_true] at h
          refine Or.inl ⟨Nat.eq_of_beq_eq_true h.1, ?_⟩
          have h2 := elem_spec hx hy hz hW h.2 (by simp)
          obtain ⟨n, hn⟩ := hτ s k
          rw [ev_append, hn] at h2
          exact ⟨-n, by rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left h2⟩
        | rp r g s C =>
          rw [Kind.ok, Bool.and_eq_true] at h
          refine Or.inr ⟨r, Nat.eq_of_beq_eq_true h.1, ?_⟩
          have h2 := elem_spec I.a2 I.b2 I.c2 (fun v hv => O.base hv) h.2 (by simp)
          rw [ev_append, ev_append, ev_append, ev_rev I (cs g), ← mul_assoc (ev a b c (cs g)), h1] at h2
          obtain ⟨j, hj⟩ := conj_cs I g (n := -n) (by rw [zpow_neg]; exact eq_inv_of_mul_eq_one_right h2)
          cases s
          · exact ⟨j, hj⟩
          · refine ⟨-j, ?_⟩
            rw [_root_.cond_true, ev_rev I] at hj
            rw [zpow_neg, ← hj, inv_inv]
        | odd =>
          rw [Kind.ok, Bool.and_eq_true] at h
          have h2 : v.length % 2 = 1 := Nat.eq_of_beq_eq_true h.2
          have := ev_parity X hlt h1
          omega
end

/-- the lists of all words with their tags -/
def TagsOk (l m : ℕ) (P : List (List ℕ)) (tg : ℕ → Bool → Bool → List ℕ) : Prop :=
  ∀ x < (l + 1) / 2, ∀ u v, ∃ ks, kindsOk l m P (tg x u v) (placesOf m x u v) ks = true

end OrderFiveNine
