import OrderFive.Relations

/-! The places of the loop `(abac)ᵏ` (section 5 of `lovasz/order5/ORDER5.md`). Two places that are closer than in `Δ` give
a word `u d x e v` that is a power of `t = abac`, with `u, v ∈ {1, a}`, `d, e ∈ ⟨b, c⟩`, `x ∈ {1, a, aca}`. Such an element
is inverted by `c` and `aba`. Each word is excluded, or a power of `abac` already in `Δ`, or one of 16 words up to
conjugation and inversion. -/

namespace OrderFive

universe u

open OrderSix PathTheorem HardCase

/-- the reason for one word: excluded, a power of `abac` in `Δ`, a conjugate of one of the 16 words, or odd length -/
inductive Kind
  | ex (C : Cert)
  | pw (neg : Bool) (k : ℕ) (C : Cert)
  | rp (r : ℕ) (g : List Bool) (inv : Bool) (C : Cert)
  | odd

/-- the 16 words -/
def places : List (List ℕ) := [
  [0,1,2,1,2,1,0,2,0,2,1,2], [1,2,0,2,0,1,2,1,2,0], [0,1,2,1,2,0,2,0,1,2,1,2], [1,2,1,0,2,0,2,1,2,0],
  [1,2,1,0,1,2,1,0], [1,2,1,2,1,2,0,1,2,0], [0,1,2,1,2,0,2,0,1,2], [1,0,2,0,2,1,2,0],
  [1,2,1,2,1,2,1,0,2,1,2,0], [1,2,1,2,1,0,2,1,2,1], [0,1,2,1,2,1,0,2,0,1,2,1,2,0], [0,1,2,1,2,1,0,1,2,1,2,0],
  [0,1,2,1,2,0,2,1,2,0], [1,2,1,0,2,0,2,0,1,2,1,2], [0,1,2,1,0,2,0,1,2,0], [1,2,1,0,2,0,1,2,1,2]]

def aif (u : Bool) : List ℕ := bif u then [0] else []
def mid : ℕ → List ℕ
  | 0 => []
  | 1 => [0]
  | _ => [0, 2, 0]
def placeW (x : ℕ) (u v : Bool) (d e : ℕ) : List ℕ := aif u ++ (dw d ++ (mid x ++ (dw e ++ aif v)))

/-- the power `t ^ k` or `t ^ (-k)` -/
def tpow (neg : Bool) (k : ℕ) : List ℕ := (List.replicate k (bif neg then [2, 0, 1, 0] else [0, 1, 0, 2])).flatten
/-- a product of the elements `c` and `aba` -/
def cs (g : List Bool) : List ℕ := g.flatMap fun x => bif x then [2] else [0, 1, 0]

/-- the two relations that hold if `w` is a power of `t` -/
def invRel (w : List ℕ) : List (List ℕ) := [2 :: (w ++ 2 :: w), 0 :: 1 :: 0 :: (w ++ 0 :: 1 :: 0 :: w)]

/-- the check of a reason; the words number 14 and more may only be used if their number is `m` -/
def Kind.ok (m : ℕ) (w : List ℕ) : Kind → Bool
  | .ex C => bad 5 5 C.t && check (base 5 5 ++ invRel w) (target C.t) C
  | .pw s k C => check (base 5 5) (w ++ tpow s k) C
  | .rp r g s C => (Nat.blt r 14 || Nat.beq r m) && check (base 5 5) (w ++ (cs g ++ ((bif s then (places.getD r []).reverse else places.getD r []) ++ (cs g).reverse))) C
  | .odd => Nat.beq (Nat.mod w.length 2) 1

/-- all words of a list, the reasons are in a second list -/
def kindsOk (m : ℕ) : List (List ℕ) → List Kind → Bool
  | [], _ => true
  | _ :: _, [] => false
  | w :: ws, k :: ks => k.ok m w && kindsOk m ws ks

def tens : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
def placesOf (x : ℕ) (u v : Bool) : List (List ℕ) :=
  tens.flatMap fun d => (if x = 0 then [0] else tens).map fun e => placeW x u v d e

section
variable {G : Type u} [Group G] {a b c : G}

lemma cc_t (I : TheoremD.Invs a b c) (n : ℤ) : c * turn a b c ^ n * c = turn a b c ^ (-n) := by
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left I.c2
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left I.b2
  have h : c * turn a b c * c⁻¹ = (turn a b c)⁻¹ := by
    simp only [turn, mul_inv_rev, ia, ib, ic, mul_assoc, I.c2, mul_one]
  calc _ = c * turn a b c ^ n * c⁻¹ := by rw [ic]
    _ = _ := by rw [← conj_zpow, h, inv_zpow, zpow_neg]
lemma ss_t (I : TheoremD.Invs a b c) (n : ℤ) : (a * b * a) * turn a b c ^ n * (a * b * a) = turn a b c ^ (-n) := by
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left I.b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left I.c2
  have is : (a * b * a)⁻¹ = a * b * a := by simp only [mul_inv_rev, ia, ib, mul_assoc]
  have h : (a * b * a) * turn a b c * (a * b * a)⁻¹ = (turn a b c)⁻¹ := by
    have h1 : turn a b c = (a * b * a) * c := by simp only [turn, mul_assoc]
    have h2 : (a * b * a) * (a * b * a) = 1 := by nth_rewrite 1 [← is]; exact inv_mul_cancel _
    rw [is, h1, mul_inv_rev, is, ic, ← mul_assoc (a * b * a), h2, one_mul]
  calc _ = (a * b * a) * turn a b c ^ n * (a * b * a)⁻¹ := by rw [is]
    _ = _ := by rw [← conj_zpow, h, inv_zpow, zpow_neg]

lemma invRel_spec (I : TheoremD.Invs a b c) {w : List ℕ} {n : ℤ} (h : ev a b c w = turn a b c ^ n) :
    ∀ v ∈ invRel w, ev a b c v = 1 := by
  intro v hv
  simp only [invRel, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · simp only [ev_cons, ev_append, let2, h]
    rw [← mul_assoc, ← mul_assoc, cc_t I, zpow_neg, inv_mul_cancel]
  · simp only [ev_cons, ev_append, let0, let1, h]
    have := ss_t I n
    rw [← mul_left_inj (turn a b c ^ n), zpow_neg, inv_mul_cancel] at this
    simpa only [mul_assoc] using this

lemma ev_tpow (I : TheoremD.Invs a b c) (s : Bool) (k : ℕ) : ∃ n : ℤ, ev a b c (tpow s k) = turn a b c ^ n := by
  induction k with
  | zero => exact ⟨0, by simp [tpow]⟩
  | succ k ih =>
    obtain ⟨n, hn⟩ := ih
    cases s
    · refine ⟨1 + n, ?_⟩
      rw [zpow_add, zpow_one, ← hn, tpow, List.replicate_succ, List.flatten_cons, ev_append]
      simp [ev_cons, turn, tpow, mul_assoc]
    · refine ⟨-1 + n, ?_⟩
      have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
      have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left I.b2
      have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left I.c2
      rw [zpow_add, zpow_neg, zpow_one, ← hn, tpow, List.replicate_succ, List.flatten_cons, ev_append]
      simp [ev_cons, turn, tpow, mul_assoc, ia, ib, ic]

lemma ev_rev (I : TheoremD.Invs a b c) (w : List ℕ) : ev a b c w.reverse = (ev a b c w)⁻¹ := by
  induction w with
  | nil => simp
  | cons g w ih =>
    have h : ∀ g, (let3 a b c g)⁻¹ = let3 a b c g := fun g => by
      refine inv_eq_of_mul_eq_one_left ?_
      unfold let3; split_ifs
      exacts [I.a2, I.b2, I.c2, one_mul 1]
    rw [List.reverse_cons, ev_append, ih, ev_cons, ev_cons, mul_inv_rev, h]; simp

lemma conj_step {s y z t t' : G} (hs : s * s = 1) (ht : s * t * s = t') (h : s * z * y * (s * z)⁻¹ = t) : z * y * z⁻¹ = t' := by
  rw [← ht, ← h, mul_inv_rev, inv_eq_of_mul_eq_one_left hs]
  simp only [← mul_assoc, hs, one_mul]
  rw [mul_assoc _ s s, hs, mul_one]

/-- conjugation by `c` and `aba` keeps the powers of `t` -/
lemma conj_cs (I : TheoremD.Invs a b c) (g : List Bool) {y : G} {n : ℤ} (h : ev a b c (cs g) * y * (ev a b c (cs g))⁻¹ = turn a b c ^ n) :
    ∃ n : ℤ, y = turn a b c ^ n := by
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left I.b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left I.c2
  induction g generalizing n with
  | nil => exact ⟨n, by simpa [cs] using h⟩
  | cons x g ih =>
    rw [cs, List.flatMap_cons, ev_append] at h
    change _ * ev a b c (cs g) * y * (_ * ev a b c (cs g))⁻¹ = _ at h
    generalize ev a b c (cs g) = z at h ih
    cases x
    · have e : ev a b c [0, 1, 0] = a * b * a := by simp [ev_cons, mul_assoc]
      rw [_root_.cond_false, e] at h
      refine ih (n := -n) (conj_step ?_ (ss_t I n) h)
      simp only [mul_assoc]; rw [← mul_assoc a a, I.a2, one_mul, ← mul_assoc b b, I.b2, one_mul, I.a2]
    · have e : ev a b c [2] = c := by simp [ev_cons]
      rw [_root_.cond_true, e] at h
      exact ih (n := -n) (conj_step I.c2 (cc_t I n) h)

/-- the word number `r` is a power of `abac` -/
def Holds (a b c : G) (r : ℕ) : Prop := ∃ n : ℤ, ev a b c (places.getD r []) = turn a b c ^ n

/-- the words of one list: a power of `t` in `G` is a power of `τ` in `Δ`, or one of the 16 words is a power of `t` -/
theorem kinds_spec {W : Type} [Group W] {x y z : W} (hx : x * x = 1) (hy : y * y = 1) (hz : z * z = 1)
    (hW : ∀ w ∈ base 5 5, ev x y z w = 1) (hτ : ∀ s k, ∃ n : ℤ, ev x y z (tpow s k) = turn x y z ^ n)
    (O : Ok a b c 5 5) {χ : G →* ℤˣ} (X : Odd3 χ a b c) {m : ℕ} {ws : List (List ℕ)} {ks : List Kind}
    (h : kindsOk m ws ks = true) {w : List ℕ} (hw : w ∈ ws) (hlt : ∀ w ∈ ws, ∀ g ∈ w, g < 3)
    {n : ℤ} (h1 : ev a b c w = turn a b c ^ n) :
    (∃ k : ℤ, ev x y z w = turn x y z ^ k) ∨ ∃ r, (r < 14 ∨ r = m) ∧ Holds a b c r := by
  have I := O.I
  induction ws generalizing ks with
  | nil => simp at hw
  | cons v ws ih =>
    cases ks with
    | nil => simp [kindsOk] at h
    | cons k ks =>
      rw [kindsOk, Bool.and_eq_true] at h
      rcases List.mem_cons.1 hw with rfl | hw
      · obtain ⟨h, -⟩ := h
        cases k with
        | ex C => exact (excluded O (invRel_spec I h1) h).elim
        | pw s k C =>
          left
          have h2 := check_spec hx hy hz hW (show check (base 5 5) (w ++ tpow s k) C = true from h)
          obtain ⟨n, hn⟩ := hτ s k
          rw [ev_append, hn] at h2
          exact ⟨-n, by rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left h2⟩
        | rp r g s C =>
          right
          rw [Kind.ok, Bool.and_eq_true] at h
          have h2 := check_spec I.a2 I.b2 I.c2 (fun v hv => O.base hv) h.2
          rw [ev_append, ev_append, ev_append, ev_rev I (cs g), ← mul_assoc (ev a b c (cs g)), h1] at h2
          have h3 := conj_cs I g (n := -n) (by rw [zpow_neg]; exact eq_inv_of_mul_eq_one_right h2)
          refine ⟨r, (Bool.or_eq_true_iff.1 h.1).imp Nat.le_of_ble_eq_true Nat.eq_of_beq_eq_true, ?_⟩
          obtain ⟨j, hj⟩ := h3
          cases s
          · exact ⟨j, hj⟩
          · refine ⟨-j, ?_⟩
            rw [_root_.cond_true, ev_rev I] at hj
            rw [zpow_neg, ← hj, inv_inv]
        | odd =>
          exfalso
          have h2 : w.length % 2 = 1 := Nat.eq_of_beq_eq_true h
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
          have h3 := key w (hlt w (by simp))
          rw [h1, map_zpow, show χ (turn a b c) = 1 by simp [turn, X.xa, X.xb, X.xc], one_zpow,
            ← Nat.div_add_mod w.length 2, h2, pow_add, pow_mul] at h3
          exact absurd h3 (by simp)
      · exact ih h.2 hw (fun w hw => hlt w (by simp [hw]))
end

end OrderFive
