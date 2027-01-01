import OrderFiveNine.Count
import OrderFiveNine.Place
import OrderFiveNine.Parity
import OrderFive.Power
import HardCase.LoopConnected

/-! The points outside the loop are connected when a word of the list `P` is a power of `t = abac`. The exits of `x₀` are
joined to each other, and the exits of `y₀` are joined to each other, by arcs of the `⟨a, c⟩`-cosets, as far as these arcs do
not meet the loop, and by some other paths. Then `Parity.lean` joins the two sets. The steps are given by lists, which are
checked. -/

set_option linter.unusedSectionVars false

namespace OrderFiveNine

universe u

open OrderSix PathTheorem HardCase
open OrderFive (aif tpow invRel invRel_spec ev_rev commW)

/-! ### The data -/

/-- the word of a point: exit number `i` of `x₀` or `y₀` (for `s = true`), then `mid x`; the exit itself is `x = 1` -/
def midW (s : Bool) (i x : ℕ) : List ℕ := aif s ++ (dw i ++ mid x)

/-- no place at the point `midW s i x` has a tag of the list `Hs` -/
def okPt (m : ℕ) (tg : ℕ → Bool → Bool → List ℕ) (Hs : List ℕ) (s : Bool) (i x : ℕ) : Bool :=
  allN (2 * m) fun e => [false, true].all fun v => (fun t => !Nat.beq t 1 && !(Hs.any fun r => Nat.beq t (r + 2))) ((tg x s v).getD (pos m x i e) 0)

/-- an exit that does not lead to the loop -/
def okEx (m : ℕ) (n : Bool × ℕ) : Bool := Nat.ble 2 n.2 && Nat.blt n.2 (bif n.1 then 2 * m else 2 * m - 2)

/-- a step between two exits: `B` in one hexagon, `C`, `F1`, `F2` along an `⟨a, c⟩`-coset, `L` is a path of a list -/
inductive Stp
  | B (s : Bool) (j : ℕ)
  | C (s : Bool) (j : ℕ)
  | F1
  | F2
  | L (i : ℕ)

/-- a path from the exit `i₀`: the numbers of the steps, the exit at the end, and the power of `t` between them, as a
product of words and inverses -/
structure LinkD where
  s0 : Bool
  i0 : ℕ
  ds : List ℕ
  s1 : Bool
  i1 : ℕ
  z : List (ℕ × Bool × ℕ)

def Stp.ends (m : ℕ) (Ls : List LinkD) : Stp → (Bool × ℕ) × (Bool × ℕ)
  | .B s j => ((s, 2 * j), (s, 2 * j + 1))
  | .C s j => ((s, 2 * j + 1), (s, 2 * j + 2))
  | .F1 => ((true, 2 * m - 1), (true, 2))
  | .F2 => ((false, 2), (false, 2 * m - 3))
  | .L i => match Ls[i]? with
    | some K => ((K.s0, K.i0), (K.s1, K.i1))
    | none => ((true, 0), (true, 0))

/-- the points between the two exits of a step -/
def Stp.mids (l m : ℕ) : Stp → List (Bool × ℕ × ℕ)
  | .C s j => bif Nat.beq l 5 then [(s, 2 * j + 1, 2), (s, 2 * j + 2, 2)] else
      [(s, 2 * j + 1, 2), (s, 2 * j + 1, 3), (s, 2 * j + 1, 4), (s, 2 * j + 2, 2), (s, 2 * j + 2, 3), (s, 2 * j + 2, 4)]
  | .F1 => bif Nat.beq l 5 then [] else [(true, 2 * m - 1, 2), (true, 2 * m - 1, 3), (true, 2, 2), (true, 2, 3)]
  | .F2 => bif Nat.beq l 5 then [(false, 2, 2)] else
      [(false, 2, 2), (false, 2, 3), (false, 2, 4), (false, 2 * m - 3, 2), (false, 2 * m - 3, 3)]
  | _ => []

def neq (n n' : Bool × ℕ) : Bool := (bif n.1 then n'.1 else !n'.1) && Nat.beq n.2 n'.2
lemma neq_spec {n n' : Bool × ℕ} (h : neq n n' = true) : n = n' := by
  obtain ⟨s, i⟩ := n
  obtain ⟨s', i'⟩ := n'
  rw [neq, Bool.and_eq_true] at h
  have h2 : i = i' := Nat.eq_of_beq_eq_true h.2
  cases s <;> cases s' <;> simp_all

def Stp.ok (l m : ℕ) (tg : ℕ → Bool → Bool → List ℕ) (Hs : List ℕ) (Ls : List LinkD) (S : Stp) : Bool :=
  okEx m (S.ends m Ls).1 && okEx m (S.ends m Ls).2 && (S.mids l m).all fun p => okPt m tg Hs p.1 p.2.1 p.2.2

/-- the exits that are reached -/
def reach (m : ℕ) (Ls : List LinkD) : List Stp → List (Bool × ℕ) → Option (List (Bool × ℕ))
  | [], R => some R
  | S :: Ss, R => bif R.any (neq (S.ends m Ls).1) then reach m Ls Ss ((S.ends m Ls).2 :: R) else
      bif R.any (neq (S.ends m Ls).2) then reach m Ls Ss ((S.ends m Ls).1 :: R) else none

def Stp.plain : Stp → Bool
  | .B _ _ => true
  | .C _ _ => true
  | _ => false

/-- the relations for a word that is a power of `t` -/
def tRel (w : List ℕ) : List (List ℕ) := invRel w ++ [commW w OrderFive.tw]

/-- the commutators of the words of a list -/
def commsW : List (List ℕ) → List (List ℕ)
  | [] => []
  | w :: ws => ws.map (commW w) ++ commsW ws

/-- `v` for `v D` and `v a D` on the loop, the one with an even number of letters -/
def evenW (w : List ℕ) : List ℕ := w ++ bif Nat.beq (Nat.mod w.length 2) 0 then [] else [0]
/-- the points of a path between the exits -/
def ptsW : List ℕ → List ℕ → List (List ℕ)
  | _, [] => []
  | _, [_] => []
  | u, d :: ds => (u ++ (dw d ++ [0])) :: ptsW (u ++ (dw d ++ [0])) ds
def endW : List ℕ → List ℕ → List ℕ
  | u, [] => u
  | u, d :: ds => endW (u ++ (dw d ++ [0])) ds
def zW (Q : List (List ℕ)) (z : List (ℕ × Bool × ℕ)) : List ℕ :=
  z.flatMap fun x : ℕ × Bool × ℕ => (List.replicate x.2.2 (bif x.2.1 then ((OrderFive.tw :: Q).getD x.1 []).reverse else (OrderFive.tw :: Q).getD x.1 [])).flatten

def memL (N : List (List ℕ)) (w : List ℕ) : Bool := N.any (eqL w)
lemma memL_spec {N : List (List ℕ)} {w : List ℕ} (h : memL N w = true) : w ∈ N := by
  obtain ⟨v, hv, h⟩ := List.any_eq_true.1 h
  rw [eqL_spec h]; exact hv

/-- the words that must not be powers of `t` if the points of the path are not on the loop, without those of the list `N`; such a
word would also commute with the words `Q` -/
def freeW (m : ℕ) (Q N : List (List ℕ)) (L : LinkD) : List (List (List ℕ)) :=
  (((ptsW (midW L.s0 L.i0 1) L.ds).flatMap fun w => (List.range (2 * m)).map fun e => evenW (w ++ dw e)).filter fun v => !memL N v).map fun v => tRel v ++ Q.map (commW v)

/-- the check of a path, with the relations `R`: a table of the cosets of `⟨b, c⟩` shows where it ends, and its points are not on the
loop -/
noncomputable def LinkD.okR (l m : ℕ) (Q R N : List (List ℕ)) (L : LinkD) (E : ED) (cs : List CS) : Bool :=
  thm l m E.A R [[1], [2]] ((zW Q L.z ++ midW L.s1 L.i1 1).reverse ++ endW (midW L.s0 L.i0 1) L.ds) E.n E.S && runS l m R (freeW m Q N L) cs

/-- the exponent of `t` in a step, if it is known -/
def Stp.val (Ls : List LinkD) : Stp → Option ℤ
  | .F1 => some (-1)
  | .F2 => some 1
  | .L i => match Ls[i]? with
    | some K => match K.z with
      | [] => some 0
      | [(0, s, k)] => some (bif s then -(k : ℤ) else k)
      | _ => none
    | none => none
  | _ => some 0

/-- a walk along steps, forwards or backwards: the last exit and the exponent of `t` -/
def walkS (m : ℕ) (Ls : List LinkD) : List (Stp × Bool) → (Bool × ℕ) × ℤ → Option ((Bool × ℕ) × ℤ)
  | [], x => some x
  | (S, d) :: W, x => match S.val Ls with
    | none => none
    | some v => bif d then (bif neq (S.ends m Ls).1 x.1 then walkS m Ls W ((S.ends m Ls).2, x.2 + v) else none)
      else (bif neq (S.ends m Ls).2 x.1 then walkS m Ls W ((S.ends m Ls).1, x.2 - v) else none)

/-- all exits of one kind are reached -/
def allEx (m : ℕ) (s : Bool) : Option (List (Bool × ℕ)) → Bool
  | none => false
  | some R => allN (2 * m) fun i => !okEx m (s, i) || R.any (neq (s, i))

/-- the check of the steps: the walk `W` goes from an exit `o` to its translate by `t` or its inverse, the list `S1` joins `o` to
all exits of the same kind, and the list `S2` joins the exit `o'` to all exits of the other kind -/
def joinOk (l m : ℕ) (tg : ℕ → Bool → Bool → List ℕ) (Hs : List ℕ) (Ls : List LinkD) (o o' : Bool × ℕ) (W : List (Stp × Bool))
    (S1 S2 : List Stp) : Bool :=
  (okEx m o && okEx m o') && ((W.all fun S => S.1.ok l m tg Hs Ls) && ((S1.all fun S => S.ok l m tg Hs Ls) && ((S2.all fun S => S.ok l m tg Hs Ls) &&
  ((match walkS m Ls W (o, 0) with
    | none => false
    | some x => neq o x.1 && (decide (x.2 = 1) || decide (x.2 = -1))) &&
  (allEx m o.1 (reach m Ls S1 [o]) && allEx m (!o.1) (reach m Ls S2 [o']))))))

/-! ### The proof -/

section
variable {G : Type u} [Group G] {a b c : G} {l m : ℕ} {χ : G →* ℤˣ}

set_option quotPrecheck false in
local notation "𝔻" => (Subgroup.closure {b, c} : Subgroup G)
set_option quotPrecheck false in
local notation "T0" => Subgroup.zpowers (turn a b c)
set_option quotPrecheck false in
local notation "D[" x "]" => ev a b c (dw x)

variable {Z : Finset (G ⧸ (Subgroup.closure {b, c} : Subgroup G))} (H : LoopX a b c χ (Subgroup.closure {b, c}) Z) (O : OkS a b c l m)

lemma ev_tw : ev a b c OrderFive.tw = turn a b c := by simp [OrderFive.tw, ev_cons, turn, mul_assoc]

lemma ev_mem_T (I : TheoremD.Invs a b c) {Q : List (List ℕ)} (hQ : ∀ w ∈ Q, ev a b c w ∈ T0) {w : List ℕ} (hw : w ∈ Q) :
    ∀ v ∈ tRel w, ev a b c v = 1 := by
  intro v hv
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hQ w hw)
  rcases List.mem_append.1 hv with hv | hv
  · exact invRel_spec I hn.symm v hv
  · rw [List.mem_singleton.1 hv, commW, ev_append, ev_append, ev_append, ev_rev I, ev_rev I, ev_tw, ← hn]
    group

lemma flat_spec (I : TheoremD.Invs a b c) {Q : List (List ℕ)} (hQ : ∀ w ∈ Q, ev a b c w ∈ T0) :
    ∀ v ∈ Q.flatMap tRel, ev a b c v = 1 := by
  intro v hv
  obtain ⟨w, hw, hv⟩ := List.mem_flatMap.1 hv
  exact ev_mem_T I hQ hw v hv

lemma ev_commW (I : TheoremD.Invs a b c) (u v : List ℕ) :
    ev a b c (commW u v) = ev a b c u * ev a b c v * (ev a b c u)⁻¹ * (ev a b c v)⁻¹ := by
  rw [commW, ev_append, ev_append, ev_append, ev_rev I, ev_rev I]; simp only [mul_assoc]

lemma commsW_spec (I : TheoremD.Invs a b c) {Q : List (List ℕ)} (hQ : ∀ w ∈ Q, ev a b c w ∈ T0) :
    ∀ v ∈ commsW Q, ev a b c v = 1 := by
  induction Q with
  | nil => simp [commsW]
  | cons w ws ih =>
    intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hQ w (by simp))
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hQ u (by simp [hu]))
      rw [ev_commW I, ← hn, ← hk, ← zpow_add, add_comm, zpow_add]; group
    · exact ih (fun w hw => hQ w (by simp [hw])) v hv

lemma link_rel (I : TheoremD.Invs a b c) {Q : List (List ℕ)} (hQ : ∀ w ∈ Q, ev a b c w ∈ T0) :
    ∀ v ∈ Q.flatMap tRel ++ commsW Q, ev a b c v = 1 := fun v hv =>
  (List.mem_append.1 hv).elim (flat_spec I hQ v) (commsW_spec I hQ v)

lemma zW_mem (I : TheoremD.Invs a b c) {Q : List (List ℕ)} (hQ : ∀ w ∈ Q, ev a b c w ∈ T0) (z : List (ℕ × Bool × ℕ)) :
    ev a b c (zW Q z) ∈ T0 := by
  have h1 : ∀ i, ev a b c ((OrderFive.tw :: Q).getD i []) ∈ T0 := by
    intro i
    rw [List.getD_eq_getElem?_getD]
    cases h : (OrderFive.tw :: Q)[i]? with
    | none => simp
    | some w =>
      rcases List.mem_cons.1 (List.mem_of_getElem? h) with rfl | h
      · rw [Option.getD_some, ev_tw]; exact Subgroup.mem_zpowers _
      · exact hQ w h
  have h2 : ∀ (w : List ℕ) (k : ℕ), ev a b c w ∈ T0 → ev a b c (List.replicate k w).flatten ∈ T0 := by
    intro w k h
    induction k with
    | zero => simp
    | succ k ih => rw [List.replicate_succ, List.flatten_cons, ev_append]; exact mul_mem h ih
  induction z with
  | nil => simp [zW]
  | cons x z ih =>
    rw [zW, List.flatMap_cons, ev_append]
    refine mul_mem (h2 _ _ ?_) ih
    cases x.2.1
    · exact h1 _
    · rw [_root_.cond_true, ev_rev I]; exact inv_mem (h1 _)

include O in
lemma dw_last : D[2 * m - 1] = c ∧ D[2 * m - 2] = c * b := by
  have I := O.I
  have p := O.pos
  have h1 : (b * c) ^ (m - 1) * (b * c) = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel p, ← O.hm]; exact pow_orderOf_eq_one _
  have h2 : (b * c) ^ (m - 1) = c * b := by
    rw [eq_inv_of_mul_eq_one_left h1, mul_inv_rev, inv_eq_of_mul_eq_one_left I.b2, inv_eq_of_mul_eq_one_left I.c2]
  constructor
  · rw [ev_dw, show (2 * m - 1) / 2 = m - 1 by omega, show (2 * m - 1) % 2 = 1 by omega, h2]; simp [mul_assoc, I.b2]
  · rw [ev_dw, show (2 * m - 2) / 2 = m - 1 by omega, show (2 * m - 2) % 2 = 0 by omega, h2]; simp

include H O

/-- a point without places on the loop -/
lemma offZ {g : G} (h : ∀ e < 2 * m, ∀ n : ℤ, g * D[e] ≠ turn a b c ^ n ∧ g * D[e] * a ≠ turn a b c ^ n) : (g : G ⧸ 𝔻) ∉ Z := by
  intro hz
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left O.I.a2
  obtain ⟨τ, hτ, h1⟩ := (H.mz g).1 hz
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hτ
  rcases h1 with h1 | h1
  · obtain ⟨e, he, h2⟩ := D_ex O (inv_mem h1)
    exact (h e he n).1 (by rw [h2]; group)
  · obtain ⟨e, he, h2⟩ := D_ex O (inv_mem h1)
    refine (h e he n).2 ?_
    rw [h2, mul_inv_rev, ia, mul_assoc, mul_assoc, O.I.a2]; group

omit H in
lemma ev_midW (s : Bool) (i x : ℕ) : ev a b c (midW s i x) = (bif s then a else 1) * D[i] * ev a b c (mid x) := by
  cases s <;> simp [midW, ev_append, aif, ev_cons, mul_assoc]

/-- the points of the arcs that the tags allow -/
lemma off_mid (X : Odd3 χ a b c) {P : List (List ℕ)} {tg : ℕ → Bool → Bool → List ℕ} (hP : TagsOk l m P tg) {Hs : List ℕ}
    (hH : ∀ r, (∃ x u v, r + 2 ∈ tg x u v) → Holds P a b c r → r ∈ Hs) {s : Bool} {i x : ℕ} (hi : i < 2 * m) (hx0 : x ≠ 0) (hx : x < (l + 1) / 2)
    (h : okPt m tg Hs s i x = true) : ((ev a b c (midW s i x) : G) : G ⧸ 𝔻) ∉ Z := by
  have I := O.I
  have key : ∀ e < 2 * m, ∀ v, ∀ n : ℤ, ev a b c (placeW x s v i e) ≠ turn a b c ^ n := by
    intro e he v n h1
    obtain ⟨ks, hk⟩ := hP x hx s v
    have h2 := kinds_spec I.a2 I.b2 I.c2 (fun v hv => O.base hv) (fun s k => OrderFive.ev_tpow I s k) O X hk
      (placesOf_get hi (by simpa [hx0] using he)) placeW_lt h1
    have h3 := List.all_eq_true.1 (allN_spec h he) v (by cases v <;> simp)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h3
    rcases h2 with ⟨h2, -⟩ | ⟨r, h2, h4⟩
    · rw [h2] at h3; exact absurd h3.1 (by decide)
    · have h5 : (Hs.any fun r' => Nat.beq ((tg x s v).getD (pos m x i e) 0) (r' + 2)) = true :=
        List.any_eq_true.2 ⟨r, hH r ⟨x, s, v, by
          rw [← h2, List.getD_eq_getElem?_getD]
          cases h3 : (tg x s v)[pos m x i e]? with
          | none => rw [List.getD_eq_getElem?_getD, h3] at h2; simp at h2
          | some t => exact List.mem_of_getElem? h3⟩ h4, by rw [h2]; exact Nat.beq_refl _⟩
      rw [h5] at h3; exact absurd h3.2 (by decide)
  refine offZ H O fun e he n => ⟨fun h1 => key e he false n ?_, fun h1 => key e he true n ?_⟩
  · rw [← h1]; simp [placeW, midW, ev_append, aif, mul_assoc]
  · rw [← h1]; simp [placeW, midW, ev_append, aif, ev_cons, mul_assoc]

/-- the exits are not on the loop -/
lemma off_ex {n : Bool × ℕ} (h : okEx m n = true) : ((ev a b c (midW n.1 n.2 1) : G) : G ⧸ 𝔻) ∉ Z := by
  obtain ⟨s, i⟩ := n
  rw [okEx, Bool.and_eq_true] at h
  have h1 : 2 ≤ i := Nat.le_of_ble_eq_true h.1
  have h2 : i < bif s then 2 * m else 2 * m - 2 := Nat.le_of_ble_eq_true h.2
  have p := O.pos
  have e0 : D[0] = 1 := ev_dw0
  have e1 : D[1] = b := ev_dw1
  obtain ⟨e2, e3⟩ := dw_last O
  have hi : i < 2 * m := by cases s <;> simp at h2 <;> omega
  have inj : ∀ {j}, j < 2 * m → D[i] = D[j] → i = j := fun hj h => D_inj O hi hj h
  rw [ev_midW O]
  have em : ev a b c (mid 1) = a := by simp [mid, ev_cons]
  rw [em]
  cases s with
  | false =>
    rw [_root_.cond_false] at h2 ⊢
    refine H.off (by rw [QuotientGroup.mk_mul_of_mem _ (dw_mem i)]; exact H.onZ_x (one_mem _)) fun hr => ?_
    rcases H.ring_x (one_mem _) (dw_mem i) hr with h | h | h | h
    · have := inj (by omega) (h.trans e0.symm); omega
    · have := inj (by omega) (h.trans e1.symm); omega
    · have := inj (by omega) (h.trans e2.symm); omega
    · have := inj (by omega) (h.trans e3.symm); omega
  | true =>
    rw [_root_.cond_true] at h2 ⊢
    have hz := H.onZ_y (one_mem _)
    rw [one_mul] at hz
    refine H.off (by rw [QuotientGroup.mk_mul_of_mem _ (dw_mem i)]; exact hz) fun hr => ?_
    rcases H.ring_y (one_mem _) (dw_mem i) (by rwa [one_mul]) with h | h
    · have := inj (by omega) (h.trans e0.symm); omega
    · have := inj (by omega) (h.trans e1.symm); omega

omit H O in
/-- two neighbours of one point with a common hexagon -/
lemma nb {g d : G} {p q : G ⧸ 𝔻} (hd : d ∈ 𝔻) (h : ((g : G) : G ⧸ 𝔻) = p) (h' : ((g * d * a : G) : G ⧸ 𝔻) = q)
    (h1 : p ∉ Z) (h2 : q ∉ Z) : HardCase.Rel a b 𝔻 Z p q := by
  subst h; subst h'
  refine HardCase.Rel.of_tri (g := g * d) h1 h2 ?_ (by simp [tri])
  rw [← QuotientGroup.mk_mul_of_mem g hd]; simp [tri]

/-- the walk along an `⟨a, c⟩`-coset -/
lemma mid_step {s : Bool} {i : ℕ} (h1 : ((ev a b c (midW s i 1) : G) : G ⧸ 𝔻) ∉ Z) :
    ∀ x, 1 ≤ x → x ≤ 4 → (∀ y, 2 ≤ y → y ≤ x → ((ev a b c (midW s i y) : G) : G ⧸ 𝔻) ∉ Z) →
      HardCase.Rel a b 𝔻 Z (ev a b c (midW s i 1) : G) (ev a b c (midW s i x) : G) := by
  have hc : c ∈ 𝔻 := Subgroup.subset_closure (by simp)
  have st : ∀ x, 1 ≤ x → x ≤ 3 → ((ev a b c (midW s i x) : G) : G ⧸ 𝔻) ∉ Z → ((ev a b c (midW s i (x + 1)) : G) : G ⧸ 𝔻) ∉ Z →
      HardCase.Rel a b 𝔻 Z (ev a b c (midW s i x) : G) (ev a b c (midW s i (x + 1)) : G) := by
    intro x h h' h2 h3
    refine nb (a := a) hc rfl ?_ h2 h3
    interval_cases x <;> rw [ev_midW O, ev_midW O] <;> congr 1 <;> simp [mid, ev_cons, mul_assoc]
  intro x
  induction x with
  | zero => intro h; omega
  | succ x ih =>
    intro _ h4 h2
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · exact HardCase.Rel.refl h1
    · have h3 := ih hx (by omega) fun y h h' => h2 y h (by omega)
      exact h3.trans (st x hx (by omega) h3.2.1 (h2 (x + 1) (by omega) le_rfl))

/-- the two halves of an arc -/
lemma halves {n n' : Bool × ℕ} {x x' : ℕ} (hx : 1 ≤ x ∧ x ≤ 4) (hx' : 1 ≤ x' ∧ x' ≤ 4)
    (h1 : ((ev a b c (midW n.1 n.2 1) : G) : G ⧸ 𝔻) ∉ Z) (h1' : ((ev a b c (midW n'.1 n'.2 1) : G) : G ⧸ 𝔻) ∉ Z)
    (h2 : ∀ y, 2 ≤ y → y ≤ x → ((ev a b c (midW n.1 n.2 y) : G) : G ⧸ 𝔻) ∉ Z)
    (h2' : ∀ y, 2 ≤ y → y ≤ x' → ((ev a b c (midW n'.1 n'.2 y) : G) : G ⧸ 𝔻) ∉ Z) {σ : G} (hσ : σ ∈ T0)
    (h : ev a b c (midW n.1 n.2 x) * c * a = σ * ev a b c (midW n'.1 n'.2 x') * c) :
    HardCase.Rel a b 𝔻 Z (ev a b c (midW n.1 n.2 1) : G) (σ • ((ev a b c (midW n'.1 n'.2 1) : G) : G ⧸ 𝔻)) := by
  have hc : c ∈ 𝔻 := Subgroup.subset_closure (by simp)
  have r1 := mid_step H O h1 x hx.1 hx.2 h2
  have r2 := H.rel_smul hσ (mid_step H O h1' x' hx'.1 hx'.2 h2')
  refine r1.trans (HardCase.Rel.trans (nb hc rfl ?_ r1.2.1 r2.2.1) r2.symm)
  rw [h, QuotientGroup.mk_mul_of_mem _ hc]; rfl

/-- `p` and a translate of `q` are joined -/
def Lk (a b c : G) (Z : Finset (G ⧸ (Subgroup.closure {b, c} : Subgroup G))) (p q : G ⧸ (Subgroup.closure {b, c} : Subgroup G)) : Prop :=
  ∃ σ ∈ Subgroup.zpowers (turn a b c), HardCase.Rel a b (Subgroup.closure {b, c}) Z p (σ • q)

omit O in
lemma Lk.symm {p q : G ⧸ 𝔻} (h : Lk a b c Z p q) : Lk a b c Z q p := by
  obtain ⟨σ, hσ, h⟩ := h
  refine ⟨σ⁻¹, inv_mem hσ, ?_⟩
  have := H.rel_smul (inv_mem hσ) h.symm
  rwa [inv_smul_smul] at this
omit O in
lemma Lk.trans {p q r : G ⧸ 𝔻} (h : Lk a b c Z p q) (h' : Lk a b c Z q r) : Lk a b c Z p r := by
  obtain ⟨σ, hσ, h⟩ := h
  obtain ⟨σ', hσ', h'⟩ := h'
  refine ⟨σ * σ', mul_mem hσ hσ', ?_⟩
  rw [mul_smul]
  exact h.trans (H.rel_smul hσ h')

omit H O in
/-- the exits that are reached are related to the first one -/
lemma reach_spec {Q : Bool × ℕ → Bool × ℕ → Prop} (qs : ∀ x y, Q x y → Q y x) (qt : ∀ x y z, Q x y → Q y z → Q x z)
    {Ls : List LinkD} {o : Bool × ℕ} : ∀ {Ss : List Stp} {R R' : List (Bool × ℕ)}, (∀ S ∈ Ss, Q (S.ends m Ls).1 (S.ends m Ls).2) →
      (∀ n ∈ R, Q o n) → reach m Ls Ss R = some R' → ∀ n ∈ R', Q o n
  | [], R, R', _, hR, h => by
    simp only [reach, Option.some.injEq] at h; subst h; exact hR
  | S :: Ss, R, R', hS, hR, h => by
    have hS1 := hS S (List.mem_cons_self ..)
    have hS2 := fun S' h => hS S' (List.mem_cons_of_mem _ h)
    have key : ∀ n, R.any (neq n) = true → Q o n := fun n hn => by
      obtain ⟨n', h1, h2⟩ := List.any_eq_true.1 hn
      rw [neq_spec h2]; exact hR _ h1
    rw [reach] at h
    cases h1 : R.any (neq (S.ends m Ls).1) with
    | true =>
      rw [h1, _root_.cond_true] at h
      refine reach_spec qs qt hS2 (fun n hn => ?_) h
      rcases List.mem_cons.1 hn with rfl | hn
      exacts [qt _ _ _ (key _ h1) hS1, hR n hn]
    | false =>
      rw [h1, _root_.cond_false] at h
      cases h2 : R.any (neq (S.ends m Ls).2) with
      | true =>
        rw [h2, _root_.cond_true] at h
        refine reach_spec qs qt hS2 (fun n hn => ?_) h
        rcases List.mem_cons.1 hn with rfl | hn
        exacts [qt _ _ _ (key _ h2) (qs _ _ hS1), hR n hn]
      | false => rw [h2] at h; simp at h

/-- the point of an exit -/
def ex (a b c : G) (n : Bool × ℕ) : G ⧸ (Subgroup.closure {b, c} : Subgroup G) := ((ev a b c (midW n.1 n.2 1) : G) : G ⧸ _)

omit H in
lemma acl : (a * c) ^ l = 1 := by rw [← O.hl]; exact pow_orderOf_eq_one _

section
variable (X : Odd3 χ a b c) {P : List (List ℕ)} {tg : ℕ → Bool → Bool → List ℕ} (hP : TagsOk l m P tg) {Hs : List ℕ}
    (hH : ∀ r, (∃ x u v, r + 2 ∈ tg x u v) → Holds P a b c r → r ∈ Hs) {Ls : List LinkD}
include X hP hH

/-- the steps along `⟨a, c⟩`-cosets and in one hexagon -/
lemma step_spec {S : Stp} (h : S.ok l m tg Hs Ls = true) (hL : ∀ i, S ≠ .L i) :
    ∃ σ ∈ T0, HardCase.Rel a b 𝔻 Z (ex a b c (S.ends m Ls).1) (σ • ex a b c (S.ends m Ls).2) ∧
      (S.plain = true → σ = 1) ∧ (S = .F1 → σ = (turn a b c)⁻¹) ∧ (S = .F2 → σ = turn a b c) := by
  have I := O.I
  have p : 5 ≤ m := by rcases O.h57 with h | h <;> omega
  have hc : c ∈ 𝔻 := Subgroup.subset_closure (by simp)
  have a2 : ∀ x, a * (a * x) = x := fun x => by rw [← mul_assoc, I.a2, one_mul]
  have b2 : ∀ x, b * (b * x) = x := fun x => by rw [← mul_assoc, I.b2, one_mul]
  have c2 : ∀ x, c * (c * x) = x := fun x => by rw [← mul_assoc, I.c2, one_mul]
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left I.b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left I.c2
  have br : a * b * a = b * a * b := braid_of_pow I O.h3
  rw [Stp.ok, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have o1 := off_ex H O h1
  have o2 := off_ex H O h2
  have h3 := List.all_eq_true.1 h3
  have om : ∀ {s i x}, i < 2 * m → x ≠ 0 → x < (l + 1) / 2 → (s, i, x) ∈ S.mids l m → ((ev a b c (midW s i x) : G) : G ⧸ 𝔻) ∉ Z :=
    fun hi hx0 hx h => off_mid H O X hP hH hi hx0 hx (h3 _ h)
  have lt : ∀ {n : Bool × ℕ}, okEx m n = true → n.2 < 2 * m := by
    intro n h
    rw [okEx, Bool.and_eq_true] at h
    have := Nat.le_of_ble_eq_true h.2
    cases hn : n.1 <;> rw [hn] at this <;> simp at this <;> omega
  have l1 := lt h1
  have l2 := lt h2
  have rel5 : l = 5 → a * (c * (a * (c * a))) = c * (a * (c * (a * c))) := fun hl => by
    have h5 := acl O
    rw [hl] at h5
    have h7 : a * (c * (a * (c * a))) * (c * (a * (c * (a * c)))) = 1 := by rw [← h5]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    have h8 := eq_inv_of_mul_eq_one_left h7
    simpa only [mul_inv_rev, ia, ic, mul_assoc] using h8
  have rel9 : l = 9 → a * (c * (a * (c * (a * (c * (a * (c * a))))))) = c * (a * (c * (a * (c * (a * (c * (a * c))))))) := fun hl => by
    have h5 := acl O
    rw [hl] at h5
    have h7 : a * (c * (a * (c * (a * (c * (a * (c * a))))))) * (c * (a * (c * (a * (c * (a * (c * (a * c)))))))) = 1 := by
      rw [← h5]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    have h8 := eq_inv_of_mul_eq_one_left h7
    simpa only [mul_inv_rev, ia, ic, mul_assoc] using h8
  have e2 : D[2] = b * c := by simp [ev_dw]
  have e3 : D[2 * m - 3] = c * (b * c) := by
    have h := D_sw I (2 * m - 4)
    have h' : D[2 * m - 2] = D[2 * m - 4] * (b * c) := by
      rw [ev_dw, ev_dw, show (2 * m - 2) / 2 = (2 * m - 4) / 2 + 1 by omega, show (2 * m - 2) % 2 = 0 by omega, show (2 * m - 4) % 2 = 0 by omega,
        pow_succ]; simp
    rw [sw_eq, if_pos (by omega), show 2 * m - 4 + 1 = 2 * m - 3 by omega] at h
    rw [(dw_last O).2] at h'
    have h'' := eq_mul_inv_of_mul_eq h'.symm
    rw [h, h'']; simp [mul_assoc, ib, ic, I.b2]
  obtain ⟨e4, -⟩ := dw_last O
  cases S with
  | L i => exact absurd rfl (hL i)
  | B s j =>
    refine ⟨1, one_mem _, ?_, fun _ => rfl, fun h => by simp at h, fun h => by simp at h⟩
    rw [one_smul]
    refine HardCase.Rel.of_tri (g := (bif s then a else 1) * D[2 * j]) o1 o2 ?_ ?_
    · change ((ev a b c (midW s (2 * j) 1) : G) : G ⧸ 𝔻) ∈ _
      rw [ev_midW O]; simp [tri, mid, ev_cons]
    · change ((ev a b c (midW s (2 * j + 1) 1) : G) : G ⧸ 𝔻) ∈ _
      have : D[2 * j + 1] = D[2 * j] * b := by simp [ev_dw, show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega]
      rw [ev_midW O, this]; simp [tri, mid, ev_cons, mul_assoc]
  | C s j =>
    refine ⟨1, one_mem _, ?_, fun _ => rfl, fun h => by simp at h, fun h => by simp at h⟩
    have e : D[2 * j + 2] = D[2 * j + 1] * c := by
      simp only [ev_dw, show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega, show (2 * j + 2) / 2 = j + 1 by omega,
        show (2 * j + 2) % 2 = 0 by omega, pow_succ, pow_zero, one_mul, mul_one, mul_assoc]
    rcases O.l57 with hl | hl
    · refine halves H O (n := (s, 2 * j + 1)) (n' := (s, 2 * j + 2)) (x := 2) (x' := 2) (by norm_num) (by norm_num) o1 o2 (fun y h h' => ?_) (fun y h h' => ?_) (one_mem _) ?_
      · obtain rfl : y = 2 := by omega
        exact om l1 (by norm_num) (by omega) (by simp [Stp.mids, hl])
      · obtain rfl : y = 2 := by omega
        exact om l2 (by norm_num) (by omega) (by simp [Stp.mids, hl])
      · simp only [ev_midW O, e, mid, ev_cons, ev_nil, let0, let2, mul_one, one_mul, mul_assoc, rel5 hl]
    · have k : ∀ y, 2 ≤ y → y ≤ 4 → y = 2 ∨ y = 3 ∨ y = 4 := by omega
      refine halves H O (n := (s, 2 * j + 1)) (n' := (s, 2 * j + 2)) (x := 4) (x' := 4) (by norm_num) (by norm_num) o1 o2 (fun y h h' => ?_) (fun y h h' => ?_) (one_mem _) ?_
      · rcases k y h h' with rfl | rfl | rfl <;> exact om l1 (by norm_num) (by omega) (by simp [Stp.mids, hl])
      · rcases k y h h' with rfl | rfl | rfl <;> exact om l2 (by norm_num) (by omega) (by simp [Stp.mids, hl])
      · simp only [ev_midW O, e, mid, ev_cons, ev_nil, let0, let2, mul_one, one_mul, mul_assoc, rel9 hl]
  | F1 =>
    refine ⟨(turn a b c)⁻¹, inv_mem (Subgroup.mem_zpowers _), ?_, fun h => by simp [Stp.plain] at h, fun _ => rfl, fun h => by simp at h⟩
    have et : (turn a b c)⁻¹ * (a * (b * c)) = c * (a * c) := by
      simp only [turn, mul_inv_rev, ia, ib, ic, mul_assoc, a2, b2]
    have et' : ∀ y, (turn a b c)⁻¹ * (a * (b * (c * y))) = c * (a * (c * y)) := fun y => by
      have := congrArg (· * y) et
      simpa only [mul_assoc] using this
    rcases O.l57 with hl | hl
    · refine halves H O (n := (true, 2 * m - 1)) (n' := (true, 2)) (x := 1) (x' := 1) (by norm_num) (by norm_num) o1 o2 (fun y h h' => by omega) (fun y h h' => by omega)
        (inv_mem (Subgroup.mem_zpowers _)) ?_
      simp only [ev_midW O, e4, e2, mid, ev_cons, ev_nil, let0, let2, mul_one, _root_.cond_true, mul_assoc, rel5 hl, et']
    · have k : ∀ y, 2 ≤ y → y ≤ 3 → y = 2 ∨ y = 3 := by omega
      refine halves H O (n := (true, 2 * m - 1)) (n' := (true, 2)) (x := 3) (x' := 3) (by norm_num) (by norm_num) o1 o2 (fun y h h' => ?_) (fun y h h' => ?_)
        (inv_mem (Subgroup.mem_zpowers _)) ?_
      · rcases k y h h' with rfl | rfl <;> exact om l1 (by norm_num) (by omega) (by simp [Stp.mids, hl])
      · rcases k y h h' with rfl | rfl <;> exact om l2 (by norm_num) (by omega) (by simp [Stp.mids, hl])
      · simp only [ev_midW O, e4, e2, mid, ev_cons, ev_nil, let0, let2, mul_one, _root_.cond_true, mul_assoc, rel9 hl, et']
  | F2 =>
    refine ⟨turn a b c, Subgroup.mem_zpowers _, ?_, fun h => by simp [Stp.plain] at h, fun h => by simp at h, fun _ => rfl⟩
    have et : ∀ y, turn a b c * (c * (b * y)) = b * (a * y) := fun y => by
      have : turn a b c * (c * b) = b * a := by
        simp only [turn, mul_assoc, c2]
        rw [← mul_assoc, ← mul_assoc, br, mul_assoc, I.b2, mul_one]
      calc _ = turn a b c * (c * b) * y := by simp only [mul_assoc]
        _ = _ := by rw [this, mul_assoc]
    rcases O.l57 with hl | hl
    · refine halves H O (n := (false, 2)) (n' := (false, 2 * m - 3)) (x := 2) (x' := 1) (by norm_num) (by norm_num) o1 o2 (fun y h h' => ?_) (fun y h h' => by omega)
        (Subgroup.mem_zpowers _) ?_
      · obtain rfl : y = 2 := by omega
        exact om l1 (by norm_num) (by omega) (by simp [Stp.mids, hl])
      · have r := rel5 hl
        have r' : c * (a * (c * (a * (c * a)))) = a * (c * (a * c)) := by rw [r, c2]
        simp only [ev_midW O, e2, e3, mid, ev_cons, ev_nil, let0, let2, mul_one, one_mul, _root_.cond_false, mul_assoc, r', et]
    · have k : ∀ y, 2 ≤ y → y ≤ 4 → y = 2 ∨ y = 3 ∨ y = 4 := by omega
      have k' : ∀ y, 2 ≤ y → y ≤ 3 → y = 2 ∨ y = 3 := by omega
      refine halves H O (n := (false, 2)) (n' := (false, 2 * m - 3)) (x := 4) (x' := 3) (by norm_num) (by norm_num) o1 o2 (fun y h h' => ?_) (fun y h h' => ?_)
        (Subgroup.mem_zpowers _) ?_
      · rcases k y h h' with rfl | rfl | rfl <;> exact om l1 (by norm_num) (by omega) (by simp [Stp.mids, hl])
      · rcases k' y h h' with rfl | rfl <;> exact om l2 (by norm_num) (by omega) (by simp [Stp.mids, hl])
      · have r' : c * (a * (c * (a * (c * (a * (c * (a * (c * a)))))))) = a * (c * (a * (c * (a * (c * (a * c)))))) := by rw [rel9 hl, c2]
        simp only [ev_midW O, e2, e3, mid, ev_cons, ev_nil, let0, let2, mul_one, one_mul, _root_.cond_false, mul_assoc, r', et]

end

omit H O in
lemma lt3_dw (i : ℕ) : ∀ g ∈ dw i, g < 3 := by
  intro g hg
  simp only [dw, List.mem_append, List.mem_flatten, List.mem_replicate] at hg
  rcases hg with ⟨l, ⟨-, rfl⟩, h⟩ | ⟨-, rfl⟩
  · simp at h; omega
  · norm_num

omit H O in
lemma lt3_midW (s : Bool) (i : ℕ) : ∀ g ∈ midW s i 1, g < 3 := by
  intro g hg
  simp only [midW, mid, List.mem_append, List.mem_singleton] at hg
  rcases hg with h | h | rfl
  · cases s <;> simp [aif] at h; omega
  · exact lt3_dw i g h
  · norm_num

/-- the steps of a path -/
lemma path_specR (X : Odd3 χ a b c) :
    ∀ {ds : List ℕ} {u : List ℕ}, (∀ g ∈ u, g < 3) → ((ev a b c u : G) : G ⧸ 𝔻) ∉ Z → ((ev a b c (endW u ds) : G) : G ⧸ 𝔻) ∉ Z →
      (∀ w ∈ ptsW u ds, ∀ e < 2 * m, ev a b c (evenW (w ++ dw e)) ∉ T0) →
      HardCase.Rel a b 𝔻 Z (ev a b c u : G) (ev a b c (endW u ds) : G)
  | [], u, _, h, _, _ => HardCase.Rel.refl h
  | [d], u, _, h, h', _ => by
    refine nb (d := D[d]) (dw_mem d) rfl ?_ h h'
    simp [endW, ev_append, ev_cons, mul_assoc]
  | d :: d' :: ds, u, hu, h, h', hp => by
    set w := u ++ (dw d ++ [0]) with hw
    have hw3 : ∀ g ∈ w, g < 3 := by
      intro g hg
      simp only [hw, List.mem_append, List.mem_singleton] at hg
      rcases hg with h | h | rfl
      exacts [hu g h, lt3_dw d g h, by norm_num]
    have h1 : ((ev a b c w : G) : G ⧸ 𝔻) ∉ Z := by
      refine offZ H O fun e he n => ⟨fun h1 => ?_, fun h1 => ?_⟩
      · refine hp w (List.mem_cons_self ..) e he ?_
        have h2 : ev a b c (w ++ dw e) = turn a b c ^ n := by rw [ev_append]; exact h1
        have h3 := ev_parity X (fun g hg => (List.mem_append.1 hg).elim (hw3 g) (lt3_dw e g)) h2
        have h4 : evenW (w ++ dw e) = w ++ dw e := by
          rw [evenW, show Nat.mod (w ++ dw e).length 2 = 0 from h3]; simp
        rw [h4, h2]; exact Subgroup.zpow_mem_zpowers _ n
      · refine hp w (List.mem_cons_self ..) e he ?_
        have h2 : ev a b c (w ++ dw e ++ [0]) = turn a b c ^ n := by rw [ev_append, ev_append, ev_cons, ev_nil, mul_one]; exact h1
        have h3 := ev_parity X (fun g hg => by
          rcases List.mem_append.1 hg with hg | hg
          · exact (List.mem_append.1 hg).elim (hw3 g) (lt3_dw e g)
          · rw [List.mem_singleton.1 hg]; norm_num) h2
        have h4 : evenW (w ++ dw e) = w ++ dw e ++ [0] := by
          rw [List.length_append, List.length_singleton] at h3
          rw [evenW, show Nat.mod (w ++ dw e).length 2 = 1 from by change (w ++ dw e).length % 2 = 1; omega]; rfl
        rw [h4, h2]; exact Subgroup.zpow_mem_zpowers _ n
    have s1 : HardCase.Rel a b 𝔻 Z (ev a b c u : G) (ev a b c w : G) :=
      nb (d := D[d]) (dw_mem d) rfl (by simp [hw, ev_append, ev_cons, mul_assoc]) h h1
    exact s1.trans (path_specR X hw3 h1 h' fun v hv => hp v (List.mem_cons_of_mem _ hv))

lemma link_specR {Q R N : List (List ℕ)} (hQ : ∀ w ∈ Q, ev a b c w ∈ T0) (hR : ∀ v ∈ R, ev a b c v = 1) (hN : ∀ w ∈ N, ev a b c w ∉ T0)
    (X : Odd3 χ a b c) {L : LinkD}
    (h : ∃ E cs, L.okR l m Q R N E cs = true) (h0 : okEx m (L.s0, L.i0) = true) (h1 : okEx m (L.s1, L.i1) = true) :
    HardCase.Rel a b 𝔻 Z (ex a b c (L.s0, L.i0)) (ev a b c (zW Q L.z) • ex a b c (L.s1, L.i1)) := by
  have I := O.I
  obtain ⟨E, cs, h⟩ := h
  rw [LinkD.okR, Bool.and_eq_true] at h
  have h2 := big_coset O.toOk h.1 hR
  rw [ev_append, ev_rev I, ev_append] at h2
  have hz := zW_mem I hQ L.z
  have e : ((ev a b c (endW (midW L.s0 L.i0 1) L.ds) : G) : G ⧸ 𝔻) = ev a b c (zW Q L.z) • ex a b c (L.s1, L.i1) :=
    (QuotientGroup.eq.2 h2).symm
  rw [← e]
  refine path_specR H O X (lt3_midW _ _) (off_ex H O h0) ?_ fun w hw e he hv => ?_
  · rw [e, H.smul_mem hz]; exact off_ex H O h1
  · set v := evenW (w ++ dw e) with hv'
    cases hm : memL N v with
    | true => exact hN v (memL_spec hm) hv
    | false =>
      refine runS_spec O ⟨cs, h.2⟩ hR (w := tRel v ++ Q.map (commW v)) (List.mem_map.2 ⟨v, List.mem_filter.2
        ⟨List.mem_flatMap.2 ⟨w, hw, List.mem_map.2 ⟨e, List.mem_range.2 he, rfl⟩⟩, by simp [hm]⟩, rfl⟩) fun x hx => ?_
      rcases List.mem_append.1 hx with hx | hx
      · exact ev_mem_T I (Q := [v]) (fun x hx => by rw [List.mem_singleton.1 hx]; exact hv) (by simp) x hx
      · refine commsW_spec I (Q := v :: Q) (fun x hx => ?_) x (List.mem_append_left _ hx)
        rcases List.mem_cons.1 hx with rfl | hx
        exacts [hv, hQ _ hx]

/-- the exits that lead out of the loop at a point `xᵢ` -/
lemma ex_x {g τ : G} (hτ : τ ∈ T0) (h : τ⁻¹ * g ∈ 𝔻) (hr : ¬ LoopX.Ring a b c g) :
    ∃ n, n.1 = false ∧ okEx m n = true ∧ n.2 < 2 * m ∧ ((g * a : G) : G ⧸ 𝔻) = τ • ex a b c n := by
  have p : 5 ≤ m := by rcases O.h57 with h | h <;> omega
  obtain ⟨e2, e3⟩ := dw_last O
  have em : ev a b c (mid 1) = a := by simp [mid, ev_cons]
  obtain ⟨i, hi, h1⟩ := D_ex O h
  have e : g = τ * D[i] := by rw [h1]; group
  refine ⟨(false, i), rfl, ?_, hi, ?_⟩
  · have k0 : i ≠ 0 := by rintro rfl; exact hr (by rw [e, ev_dw0]; exact LoopX.ring_t hτ (one_mem _))
    have k1 : i ≠ 1 := by rintro rfl; exact hr (by rw [e, ev_dw1]; exact LoopX.ring_t hτ LoopX.mb)
    have k2 : i ≠ 2 * m - 1 := by rintro rfl; exact hr (by rw [e, e2]; exact H.ring_c hτ)
    have k3 : i ≠ 2 * m - 2 := by
      rintro rfl; refine hr ?_
      rw [e, e3, ← mul_assoc]; exact (H.ring_mul (Or.inr rfl)).2 (H.ring_c hτ)
    rw [okEx, Bool.and_eq_true]
    exact ⟨Nat.ble_eq_true_of_le (by change 2 ≤ i; omega), Nat.ble_eq_true_of_le (by change i + 1 ≤ 2 * m - 2; omega)⟩
  · rw [e]; change _ = ((τ * ev a b c (midW false i 1) : G) : G ⧸ 𝔻)
    rw [ev_midW O, em]; simp [mul_assoc]

/-- the exits that lead out of the loop at a point `yᵢ` -/
lemma ex_y {g τ : G} (hτ : τ ∈ T0) (h : a * (τ⁻¹ * g) ∈ 𝔻) (hr : ¬ LoopX.Ring a b c g) :
    ∃ n, n.1 = true ∧ okEx m n = true ∧ n.2 < 2 * m ∧ ((g * a : G) : G ⧸ 𝔻) = τ • ex a b c n := by
  have I := O.I
  have em : ev a b c (mid 1) = a := by simp [mid, ev_cons]
  obtain ⟨i, hi, h1⟩ := D_ex O h
  have e : g = τ * a * D[i] := by
    rw [h1]; calc g = τ * (a * a) * (τ⁻¹ * g) := by rw [I.a2]; group
      _ = _ := by simp only [mul_assoc]
  refine ⟨(true, i), rfl, ?_, hi, ?_⟩
  · have k0 : i ≠ 0 := by rintro rfl; exact hr (by rw [e, ev_dw0, mul_one]; exact LoopX.ring_t hτ LoopX.ma)
    have k1 : i ≠ 1 := by
      rintro rfl; refine hr ?_
      rw [e, ev_dw1]; exact (H.ring_mul (Or.inr rfl)).2 (LoopX.ring_t hτ LoopX.ma)
    rw [okEx, Bool.and_eq_true]
    exact ⟨Nat.ble_eq_true_of_le (by change 2 ≤ i; omega), Nat.ble_eq_true_of_le (by change i + 1 ≤ 2 * m; omega)⟩
  · rw [e]; change _ = ((τ * ev a b c (midW true i 1) : G) : G ⧸ 𝔻)
    rw [ev_midW O, em]; simp [mul_assoc]

/-- **The points outside the loop are connected**, if the list of steps passes the check. -/
theorem connectedR [Finite G] (X : Odd3 χ a b c) {P : List (List ℕ)} {tg : ℕ → Bool → Bool → List ℕ} (hP : TagsOk l m P tg) {Hs : List ℕ}
    (hH : ∀ r, (∃ x u v, r + 2 ∈ tg x u v) → Holds P a b c r → r ∈ Hs) {Ls : List LinkD} {Q R N : List (List ℕ)}
    (hQ : ∀ w ∈ Q, ev a b c w ∈ T0) (hR : ∀ v ∈ R, ev a b c v = 1) (hN : ∀ w ∈ N, ev a b c w ∉ T0)
    (hL : ∀ L ∈ Ls, ∃ E cs, L.okR l m Q R N E cs = true) {o o' : Bool × ℕ} {W : List (Stp × Bool)} {S1 S2 : List Stp}
    (hS : joinOk l m tg Hs Ls o o' W S1 S2 = true)
    {p : G ⧸ 𝔻} (hp : p ∉ Z) : HardCase.Rel a b 𝔻 Z (ex a b c o) p := by
  simp only [joinOk, Bool.and_eq_true] at hS
  obtain ⟨⟨s0, s0'⟩, s1, s2, s2', s4, s5, s5'⟩ := hS
  have oo : ex a b c o ∉ Z := off_ex H O s0
  have oo' : ex a b c o' ∉ Z := off_ex H O s0'
  -- one step
  have sp : ∀ S : Stp, S.ok l m tg Hs Ls = true → ∃ σ ∈ T0, HardCase.Rel a b 𝔻 Z (ex a b c (S.ends m Ls).1) (σ • ex a b c (S.ends m Ls).2) ∧
      ∀ v, S.val Ls = some v → σ = turn a b c ^ v := by
    intro S h3
    have sq := fun h => step_spec H O X hP hH (S := S) (Ls := Ls) h3 h
    cases S with
    | L i =>
      rw [Stp.ok, Bool.and_eq_true, Bool.and_eq_true] at h3
      obtain ⟨⟨h4, h5⟩, -⟩ := h3
      simp only [Stp.ends, Stp.val] at h4 h5 ⊢
      cases h6 : Ls[i]? with
      | none => rw [h6] at h4; simp [okEx] at h4
      | some L =>
        rw [h6] at h4 h5
        refine ⟨_, zW_mem O.I hQ L.z, link_specR H O hQ hR hN X (hL L (List.mem_of_getElem? h6)) h4 h5, fun v hv => ?_⟩
        dsimp only at hv
        have pw : ∀ (w : List ℕ) (k : ℕ), ev a b c (List.replicate k w).flatten = ev a b c w ^ k := by
          intro w k
          induction k with
          | zero => simp
          | succ k ih => rw [List.replicate_succ, List.flatten_cons, ev_append, ih, pow_succ']
        split at hv
        · rename_i hz; rw [hz]; simp only [Option.some.injEq] at hv; rw [← hv]; simp [zW]
        · rename_i s k hz
          simp only [Option.some.injEq] at hv
          rw [hz, ← hv]
          cases s
          · simp [zW, pw, ev_tw]
          · simp [zW, pw, ev_rev O.I, ev_tw]
        · simp at hv
    | B s j => obtain ⟨σ, hσ, h4, h5, -⟩ := sq (by simp); exact ⟨σ, hσ, h4, fun v hv => by rw [h5 rfl]; simp only [Stp.val, Option.some.injEq] at hv; rw [← hv, zpow_zero]⟩
    | C s j => obtain ⟨σ, hσ, h4, h5, -⟩ := sq (by simp); exact ⟨σ, hσ, h4, fun v hv => by rw [h5 rfl]; simp only [Stp.val, Option.some.injEq] at hv; rw [← hv, zpow_zero]⟩
    | F1 => obtain ⟨σ, hσ, h4, -, h5, -⟩ := sq (by simp); exact ⟨σ, hσ, h4, fun v hv => by rw [h5 rfl]; simp only [Stp.val, Option.some.injEq] at hv; rw [← hv, zpow_neg_one]⟩
    | F2 => obtain ⟨σ, hσ, h4, -, -, h5⟩ := sq (by simp); exact ⟨σ, hσ, h4, fun v hv => by rw [h5 rfl]; simp only [Stp.val, Option.some.injEq] at hv; rw [← hv, zpow_one]⟩
  have tz : ∀ k : ℤ, turn a b c ^ k ∈ T0 := fun k => Subgroup.zpow_mem_zpowers _ k
  -- the walk
  have wk : ∀ (W : List (Stp × Bool)) (x x' : (Bool × ℕ) × ℤ), (W.all fun S => S.1.ok l m tg Hs Ls) = true → walkS m Ls W x = some x' →
      HardCase.Rel a b 𝔻 Z (ex a b c o) (turn a b c ^ x.2 • ex a b c x.1) → HardCase.Rel a b 𝔻 Z (ex a b c o) (turn a b c ^ x'.2 • ex a b c x'.1) := by
    intro W
    induction W with
    | nil => intro x x' _ h h'; simp only [walkS, Option.some.injEq] at h; rw [← h]; exact h'
    | cons y W ih =>
      obtain ⟨S, d⟩ := y
      intro x x' h1 h h'
      rw [List.all_cons, Bool.and_eq_true] at h1
      obtain ⟨σ, -, h4, h5⟩ := sp S h1.1
      rw [walkS] at h
      cases h6 : S.val Ls with
      | none => rw [h6] at h; simp at h
      | some v =>
        rw [h6] at h
        rw [h5 v h6] at h4
        cases d with
        | true =>
          simp only [_root_.cond_true] at h
          cases h7 : neq (S.ends m Ls).1 x.1 with
          | false => rw [h7] at h; simp at h
          | true =>
            rw [h7, _root_.cond_true] at h
            refine ih _ _ h1.2 h ?_
            rw [← neq_spec h7] at h'
            have := H.rel_smul (tz x.2) h4
            rw [smul_smul, ← zpow_add] at this
            exact h'.trans this
        | false =>
          simp only [_root_.cond_false] at h
          cases h7 : neq (S.ends m Ls).2 x.1 with
          | false => rw [h7] at h; simp at h
          | true =>
            rw [h7, _root_.cond_true] at h
            refine ih _ _ h1.2 h ?_
            rw [← neq_spec h7] at h'
            have := H.rel_smul (tz (x.2 - v)) h4
            rw [smul_smul, ← zpow_add, sub_add_cancel] at this
            exact h'.trans this.symm
  have r2 : HardCase.Rel a b 𝔻 Z (ex a b c o) (turn a b c • ex a b c o) := by
    cases h : walkS m Ls W (o, 0) with
    | none => rw [h] at s4; simp at s4
    | some x =>
      rw [h] at s4
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at s4
      have h1 := wk W _ _ s1 h (by simpa using HardCase.Rel.refl oo)
      rw [← neq_spec s4.1] at h1
      rcases s4.2 with h2 | h2
      · rw [h2, zpow_one] at h1; exact h1
      · rw [h2] at h1
        have := H.rel_smul (tz 1) h1
        rw [smul_smul, ← zpow_add, zpow_one] at this
        simpa using this.symm
  have r3 : ∀ τ ∈ T0, HardCase.Rel a b 𝔻 Z (ex a b c o) (τ • ex a b c o) := fun τ hτ => by
    have := LoopX.walk (f := fun τ => τ • ex a b c o) (by simpa using oo) (fun τ hτ => by
      have := H.rel_smul hτ r2
      rwa [smul_smul] at this) hτ
    simpa using this
  -- all exits of one kind
  have r4 : ∀ (o : Bool × ℕ) (_ : ex a b c o ∉ Z) (s : Bool) (S2 : List Stp), (S2.all fun S => S.ok l m tg Hs Ls) = true →
      allEx m s (reach m Ls S2 [o]) = true → ∀ n, n.1 = s → okEx m n = true → n.2 < 2 * m → Lk a b c Z (ex a b c o) (ex a b c n) := by
    rintro o oo s S2 s2 s5 ⟨_, i⟩ rfl hn hi
    cases h : reach m Ls S2 [o] with
    | none => rw [h] at s5; simp [allEx] at s5
    | some R =>
      rw [h] at s5
      have h1 := allN_spec s5 hi
      rw [hn] at h1
      simp only [Bool.not_true, Bool.false_or] at h1
      obtain ⟨n, h1, h2⟩ := List.any_eq_true.1 h1
      rw [neq_spec h2]
      refine reach_spec (Q := fun n n' => Lk a b c Z (ex a b c n) (ex a b c n')) (fun _ _ h => Lk.symm H h) (fun _ _ _ h h' => Lk.trans H h h')
        (fun S hS => ?_) (fun n hn => ?_) h n h1
      · obtain ⟨σ, hσ, h4, -⟩ := sp S (List.all_eq_true.1 s2 S hS)
        exact ⟨σ, hσ, h4⟩
      · rw [List.mem_singleton.1 hn]; exact ⟨1, one_mem _, by rw [one_smul]; exact HardCase.Rel.refl oo⟩
  have q1 := r4 o oo o.1 S1 s2 s5
  have q2 := r4 o' oo' (!o.1) S2 s2' s5'
  -- parity joins the two kinds
  have q3 : Lk a b c Z (ex a b c o) (ex a b c o') := by
    obtain ⟨g, g', ⟨τ, hτ, h1⟩, h2, ⟨τ', hτ', h1', h2'⟩, h3⟩ := parity_link H (by rw [O.hl]; rcases O.l57 with h | h <;> rw [h] <;> decide)
      (by rw [O.hm]; rcases O.h57 with h | h <;> omega) (by rw [O.hm]; rcases O.h57 with h | h <;> rw [h] <;> decide)
    obtain ⟨n, n1, n2, n3, e⟩ := ex_x H O hτ h1 h2
    obtain ⟨n', n1', n2', n3', e'⟩ := ex_y H O hτ' h1' h2'
    rw [e, e'] at h3
    have h4 : Lk a b c Z (ex a b c n) (ex a b c n') := by
      refine ⟨τ⁻¹ * τ', mul_mem (inv_mem hτ) hτ', ?_⟩
      have := H.rel_smul (inv_mem hτ) h3
      rwa [inv_smul_smul, smul_smul] at this
    cases ho : o.1 with
    | false =>
      rw [ho] at q1 q2
      exact Lk.trans H (q1 n n1 n2 n3) (Lk.trans H h4 (Lk.symm H (q2 n' n1' n2' n3')))
    | true =>
      rw [ho] at q1 q2
      exact Lk.trans H (q1 n' n1' n2' n3') (Lk.trans H (Lk.symm H h4) (Lk.symm H (q2 n n1 n2 n3)))
  have q4 : ∀ n : Bool × ℕ, okEx m n = true → n.2 < 2 * m → Lk a b c Z (ex a b c o) (ex a b c n) := fun n hn hi => by
    by_cases h : n.1 = o.1
    · exact q1 n h hn hi
    · exact Lk.trans H q3 (q2 n (by revert h; cases n.1 <;> cases o.1 <;> simp) hn hi)
  obtain ⟨g, ⟨h1, h2⟩, h3⟩ := H.cover hp
  obtain ⟨τ, hτ, n, hn, hi, e⟩ : ∃ τ ∈ T0, ∃ n, okEx m n = true ∧ n.2 < 2 * m ∧ ((g * a : G) : G ⧸ 𝔻) = τ • ex a b c n := by
    obtain ⟨τ, hτ, h | h⟩ := (H.mz g).1 h1
    · obtain ⟨n, -, h⟩ := ex_x H O hτ h h2; exact ⟨τ, hτ, n, h⟩
    · obtain ⟨n, -, h⟩ := ex_y H O hτ h h2; exact ⟨τ, hτ, n, h⟩
  obtain ⟨σ, hσ, h4⟩ := q4 n hn hi
  rw [e] at h3
  have hs : τ * σ⁻¹ ∈ T0 := mul_mem hτ (inv_mem hσ)
  have h5 := H.rel_smul hs h4
  rw [smul_smul, inv_mul_cancel_right] at h5
  exact ((r3 _ hs).trans h5).trans h3

end

end OrderFiveNine
