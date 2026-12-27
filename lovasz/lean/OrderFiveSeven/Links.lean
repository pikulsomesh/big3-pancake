import OrderFiveSeven.Count
import OrderFiveSeven.Place
import OrderFive.Power
import HardCase.LoopConnected

/-! The points outside the loop are connected when a good word of the list `P` is a power of `t = abac` (section 6 of
`ORDER57.md`). The exits of `x₀` and `y₀` are joined by arcs of the `⟨a, c⟩`-cosets, as far as these arcs do not meet the
loop, and by some other paths. The steps are given by a list, which is checked. -/

set_option linter.unusedSectionVars false

namespace OrderFiveSeven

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
  e : ℕ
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
      [(s, 2 * j + 1, 2), (s, 2 * j + 1, 3), (s, 2 * j + 2, 2), (s, 2 * j + 2, 3)]
  | .F1 => bif Nat.beq l 5 then [] else [(true, 2 * m - 1, 2), (true, 2, 2)]
  | .F2 => bif Nat.beq l 5 then [(false, 2, 2)] else [(false, 2, 2), (false, 2, 3), (false, 2 * m - 3, 2)]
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

/-- the check of the steps: the first list joins the exits of one kind, the second list all exits; `line` is `true` if the
first list is about `y₀` -/
def stepsOk (l m : ℕ) (tg : ℕ → Bool → Bool → List ℕ) (Hs : List ℕ) (Ls : List LinkD) (line : Bool) (S1 S2 : List Stp) : Bool :=
  (S1.all fun S => S.plain && S.ok l m tg Hs Ls) && ((S2.all fun S => S.ok l m tg Hs Ls) &&
  ((bif line then Stp.F1 else Stp.F2).ok l m tg Hs Ls &&
  ((match reach m Ls S1 [(line, 2)] with
    | none => false
    | some R => R.any (neq (line, bif line then 2 * m - 1 else 2 * m - 3))) &&
  (match reach m Ls S2 [(line, 2)] with
    | none => false
    | some R => [false, true].all fun s => allN (2 * m) fun i => !okEx m (s, i) || R.any (neq (s, i))))))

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

noncomputable def LinkD.ok (l m : ℕ) (Q : List (List ℕ)) (L : LinkD) (E : ED) (cs : List CD) : Bool :=
  E.ok l m (Q.flatMap tRel ++ commsW Q) (endW (midW L.s0 L.i0 1) L.ds ++ (dw L.e ++ ((midW L.s1 L.i1 1).reverse ++ (zW Q L.z).reverse))) &&
    runL l m (Q.flatMap tRel ++ commsW Q) ((ptsW (midW L.s0 L.i0 1) L.ds).flatMap fun w => (List.range (2 * m)).map fun e => tRel (evenW (w ++ dw e))) cs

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
lemma mid_step {s : Bool} {i : ℕ} (h1 : ((ev a b c (midW s i 1) : G) : G ⧸ 𝔻) ∉ Z) (h2 : ((ev a b c (midW s i 2) : G) : G ⧸ 𝔻) ∉ Z) :
    HardCase.Rel a b 𝔻 Z (ev a b c (midW s i 1) : G) (ev a b c (midW s i 2) : G) ∧
      (((ev a b c (midW s i 3) : G) : G ⧸ 𝔻) ∉ Z → HardCase.Rel a b 𝔻 Z (ev a b c (midW s i 1) : G) (ev a b c (midW s i 3) : G)) := by
  have hc : c ∈ 𝔻 := Subgroup.subset_closure (by simp)
  have s1 := nb (a := a) hc rfl (by rw [ev_midW O, ev_midW O]; congr 1; simp [mid, ev_cons, mul_assoc]) h1 h2
  exact ⟨s1, fun h3 => s1.trans (nb (a := a) hc rfl (by rw [ev_midW O, ev_midW O]; congr 1; simp [mid, ev_cons, mul_assoc]) h2 h3)⟩

/-- the two halves of an arc -/
lemma halves {n n' : Bool × ℕ} {x x' : ℕ} (hx : x = 1 ∨ x = 2 ∨ x = 3) (hx' : x' = 1 ∨ x' = 2 ∨ x' = 3)
    (h1 : ((ev a b c (midW n.1 n.2 1) : G) : G ⧸ 𝔻) ∉ Z) (h1' : ((ev a b c (midW n'.1 n'.2 1) : G) : G ⧸ 𝔻) ∉ Z)
    (h2 : ∀ y, 2 ≤ y → y ≤ x → ((ev a b c (midW n.1 n.2 y) : G) : G ⧸ 𝔻) ∉ Z)
    (h2' : ∀ y, 2 ≤ y → y ≤ x' → ((ev a b c (midW n'.1 n'.2 y) : G) : G ⧸ 𝔻) ∉ Z) {σ : G} (hσ : σ ∈ T0)
    (h : ev a b c (midW n.1 n.2 x) * c * a = σ * ev a b c (midW n'.1 n'.2 x') * c) :
    HardCase.Rel a b 𝔻 Z (ev a b c (midW n.1 n.2 1) : G) (σ • ((ev a b c (midW n'.1 n'.2 1) : G) : G ⧸ 𝔻)) := by
  have hc : c ∈ 𝔻 := Subgroup.subset_closure (by simp)
  have k : ∀ {n : Bool × ℕ} {x : ℕ}, (x = 1 ∨ x = 2 ∨ x = 3) → ((ev a b c (midW n.1 n.2 1) : G) : G ⧸ 𝔻) ∉ Z →
      (∀ y, 2 ≤ y → y ≤ x → ((ev a b c (midW n.1 n.2 y) : G) : G ⧸ 𝔻) ∉ Z) →
      HardCase.Rel a b 𝔻 Z (ev a b c (midW n.1 n.2 1) : G) (ev a b c (midW n.1 n.2 x) : G) := by
    rintro n x (rfl | rfl | rfl) h1 h2
    · exact HardCase.Rel.refl h1
    · exact (mid_step H O h1 (h2 2 le_rfl le_rfl)).1
    · exact (mid_step H O h1 (h2 2 le_rfl (by norm_num))).2 (h2 3 (by norm_num) le_rfl)
  have r1 := k hx h1 h2
  have r2 := H.rel_smul hσ (k hx' h1' h2')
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
  have rel7 : l = 7 → a * (c * (a * (c * (a * (c * a))))) = c * (a * (c * (a * (c * (a * c))))) := fun hl => by
    have h5 := acl O
    rw [hl] at h5
    have h7 : a * (c * (a * (c * (a * (c * a))))) * (c * (a * (c * (a * (c * (a * c)))))) = 1 := by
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
    rcases O.nm with ⟨hl, -⟩ | ⟨hl, -⟩
    · refine halves H O (n := (s, 2 * j + 1)) (n' := (s, 2 * j + 2)) (x := 2) (x' := 2) (by simp) (by simp) o1 o2 (fun y h h' => ?_) (fun y h h' => ?_) (one_mem _) ?_
      · obtain rfl : y = 2 := by omega
        exact om l1 (by norm_num) (by omega) (by simp [Stp.mids, hl])
      · obtain rfl : y = 2 := by omega
        exact om l2 (by norm_num) (by omega) (by simp [Stp.mids, hl])
      · simp only [ev_midW O, e, mid, ev_cons, ev_nil, let0, let2, mul_one, one_mul, mul_assoc, rel5 hl]
    · have k : ∀ y, 2 ≤ y → y ≤ 3 → y = 2 ∨ y = 3 := by omega
      refine halves H O (n := (s, 2 * j + 1)) (n' := (s, 2 * j + 2)) (x := 3) (x' := 3) (by simp) (by simp) o1 o2 (fun y h h' => ?_) (fun y h h' => ?_) (one_mem _) ?_
      · rcases k y h h' with rfl | rfl <;> exact om l1 (by norm_num) (by omega) (by simp [Stp.mids, hl])
      · rcases k y h h' with rfl | rfl <;> exact om l2 (by norm_num) (by omega) (by simp [Stp.mids, hl])
      · simp only [ev_midW O, e, mid, ev_cons, ev_nil, let0, let2, mul_one, one_mul, mul_assoc, rel7 hl]
  | F1 =>
    refine ⟨(turn a b c)⁻¹, inv_mem (Subgroup.mem_zpowers _), ?_, fun h => by simp [Stp.plain] at h, fun _ => rfl, fun h => by simp at h⟩
    have et : (turn a b c)⁻¹ * (a * (b * c)) = c * (a * c) := by
      simp only [turn, mul_inv_rev, ia, ib, ic, mul_assoc, a2, b2]
    have et' : ∀ y, (turn a b c)⁻¹ * (a * (b * (c * y))) = c * (a * (c * y)) := fun y => by
      have := congrArg (· * y) et
      simpa only [mul_assoc] using this
    rcases O.nm with ⟨hl, -⟩ | ⟨hl, -⟩
    · refine halves H O (n := (true, 2 * m - 1)) (n' := (true, 2)) (x := 1) (x' := 1) (by simp) (by simp) o1 o2 (fun y h h' => by omega) (fun y h h' => by omega)
        (inv_mem (Subgroup.mem_zpowers _)) ?_
      simp only [ev_midW O, e4, e2, mid, ev_cons, ev_nil, let0, let2, mul_one, _root_.cond_true, mul_assoc, rel5 hl, et']
    · refine halves H O (n := (true, 2 * m - 1)) (n' := (true, 2)) (x := 2) (x' := 2) (by simp) (by simp) o1 o2 (fun y h h' => ?_) (fun y h h' => ?_)
        (inv_mem (Subgroup.mem_zpowers _)) ?_
      · obtain rfl : y = 2 := by omega
        exact om l1 (by norm_num) (by omega) (by simp [Stp.mids, hl])
      · obtain rfl : y = 2 := by omega
        exact om l2 (by norm_num) (by omega) (by simp [Stp.mids, hl])
      · simp only [ev_midW O, e4, e2, mid, ev_cons, ev_nil, let0, let2, mul_one, _root_.cond_true, mul_assoc, rel7 hl, et']
  | F2 =>
    refine ⟨turn a b c, Subgroup.mem_zpowers _, ?_, fun h => by simp [Stp.plain] at h, fun h => by simp at h, fun _ => rfl⟩
    have et : ∀ y, turn a b c * (c * (b * y)) = b * (a * y) := fun y => by
      have : turn a b c * (c * b) = b * a := by
        simp only [turn, mul_assoc, c2]
        rw [← mul_assoc, ← mul_assoc, br, mul_assoc, I.b2, mul_one]
      calc _ = turn a b c * (c * b) * y := by simp only [mul_assoc]
        _ = _ := by rw [this, mul_assoc]
    rcases O.nm with ⟨hl, -⟩ | ⟨hl, -⟩
    · refine halves H O (n := (false, 2)) (n' := (false, 2 * m - 3)) (x := 2) (x' := 1) (by simp) (by simp) o1 o2 (fun y h h' => ?_) (fun y h h' => by omega)
        (Subgroup.mem_zpowers _) ?_
      · obtain rfl : y = 2 := by omega
        exact om l1 (by norm_num) (by omega) (by simp [Stp.mids, hl])
      · have r := rel5 hl
        have r' : c * (a * (c * (a * (c * a)))) = a * (c * (a * c)) := by rw [r, c2]
        simp only [ev_midW O, e2, e3, mid, ev_cons, ev_nil, let0, let2, mul_one, one_mul, _root_.cond_false, mul_assoc, r', et]
    · have k : ∀ y, 2 ≤ y → y ≤ 3 → y = 2 ∨ y = 3 := by omega
      refine halves H O (n := (false, 2)) (n' := (false, 2 * m - 3)) (x := 3) (x' := 2) (by simp) (by simp) o1 o2 (fun y h h' => ?_) (fun y h h' => ?_)
        (Subgroup.mem_zpowers _) ?_
      · rcases k y h h' with rfl | rfl <;> exact om l1 (by norm_num) (by omega) (by simp [Stp.mids, hl])
      · obtain rfl : y = 2 := by omega
        exact om l2 (by norm_num) (by omega) (by simp [Stp.mids, hl])
      · have r' : c * (a * (c * (a * (c * (a * (c * a)))))) = a * (c * (a * (c * (a * c)))) := by rw [rel7 hl, c2]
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
lemma path_spec {Q : List (List ℕ)} (hQ : ∀ w ∈ Q, ev a b c w ∈ T0) (X : Odd3 χ a b c) :
    ∀ {ds : List ℕ} {u : List ℕ}, (∀ g ∈ u, g < 3) → ((ev a b c u : G) : G ⧸ 𝔻) ∉ Z → ((ev a b c (endW u ds) : G) : G ⧸ 𝔻) ∉ Z →
      (∀ w ∈ ptsW u ds, ∀ e < 2 * m, (∀ v ∈ tRel (evenW (w ++ dw e)), ev a b c v = 1) → False) →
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
    have I := O.I
    have h1 : ((ev a b c w : G) : G ⧸ 𝔻) ∉ Z := by
      refine offZ H O fun e he n => ⟨fun h1 => ?_, fun h1 => ?_⟩
      · refine hp w (List.mem_cons_self ..) e he ?_
        have h2 : ev a b c (w ++ dw e) = turn a b c ^ n := by rw [ev_append]; exact h1
        have h3 := ev_parity X (fun g hg => (List.mem_append.1 hg).elim (hw3 g) (lt3_dw e g)) h2
        have h4 : evenW (w ++ dw e) = w ++ dw e := by
          rw [evenW, show Nat.mod (w ++ dw e).length 2 = 0 from h3]; simp
        rw [h4]
        exact ev_mem_T I (Q := [w ++ dw e]) (fun v hv => by rw [List.mem_singleton.1 hv, h2]; exact Subgroup.zpow_mem_zpowers _ n) (by simp)
      · refine hp w (List.mem_cons_self ..) e he ?_
        have h2 : ev a b c (w ++ dw e ++ [0]) = turn a b c ^ n := by rw [ev_append, ev_append, ev_cons, ev_nil, mul_one]; exact h1
        have h3 := ev_parity X (fun g hg => by
          rcases List.mem_append.1 hg with hg | hg
          · exact (List.mem_append.1 hg).elim (hw3 g) (lt3_dw e g)
          · rw [List.mem_singleton.1 hg]; norm_num) h2
        have h4 : evenW (w ++ dw e) = w ++ dw e ++ [0] := by
          rw [List.length_append, List.length_singleton] at h3
          rw [evenW, show Nat.mod (w ++ dw e).length 2 = 1 from by change (w ++ dw e).length % 2 = 1; omega]; rfl
        rw [h4]
        exact ev_mem_T I (Q := [w ++ dw e ++ [0]]) (fun v hv => by rw [List.mem_singleton.1 hv, h2]; exact Subgroup.zpow_mem_zpowers _ n) (by simp)
    have s1 : HardCase.Rel a b 𝔻 Z (ev a b c u : G) (ev a b c w : G) :=
      nb (d := D[d]) (dw_mem d) rfl (by simp [hw, ev_append, ev_cons, mul_assoc]) h h1
    exact s1.trans (path_spec hQ X hw3 h1 h' fun v hv => hp v (List.mem_cons_of_mem _ hv))

lemma link_spec {Q : List (List ℕ)} (hQ : ∀ w ∈ Q, ev a b c w ∈ T0) (X : Odd3 χ a b c) {L : LinkD}
    (h : ∃ E cs, L.ok l m Q E cs = true) (h0 : okEx m (L.s0, L.i0) = true) (h1 : okEx m (L.s1, L.i1) = true) :
    Lk a b c Z (ex a b c (L.s0, L.i0)) (ex a b c (L.s1, L.i1)) := by
  have I := O.I
  obtain ⟨E, cs, h⟩ := h
  rw [LinkD.ok, Bool.and_eq_true] at h
  have hR := link_rel I hQ
  have h2 := elem_spec I.a2 I.b2 I.c2 (fun v hv => O.base hv) h.1 hR
  rw [ev_append, ev_append, ev_append, ev_rev I, ev_rev I, ← mul_assoc, ← mul_inv_rev, mul_inv_eq_one] at h2
  have hz := zW_mem I hQ L.z
  have e : ((ev a b c (endW (midW L.s0 L.i0 1) L.ds) : G) : G ⧸ 𝔻) = ev a b c (zW Q L.z) • ex a b c (L.s1, L.i1) := by
    rw [← QuotientGroup.mk_mul_of_mem _ (dw_mem (a := a) L.e), h2]; rfl
  refine ⟨_, hz, ?_⟩
  rw [← e]
  refine path_spec H O hQ X (lt3_midW _ _) (off_ex H O h0) ?_ fun w hw e he hv => ?_
  · rw [e, H.smul_mem hz]; exact off_ex H O h1
  · exact runL_spec O.toOk ⟨cs, h.2⟩ hR (List.mem_flatMap.2 ⟨w, hw, List.mem_map.2 ⟨e, List.mem_range.2 he, rfl⟩⟩) hv

/-- the exits that lead out of the loop -/
lemma ex_of_out {g : G} (hg : (g : G ⧸ 𝔻) ∈ Z) (hr : ¬ LoopX.Ring a b c g) :
    ∃ τ ∈ T0, ∃ n, okEx m n = true ∧ n.2 < 2 * m ∧ ((g * a : G) : G ⧸ 𝔻) = τ • ex a b c n := by
  have I := O.I
  have p : 5 ≤ m := by rcases O.h57 with h | h <;> omega
  obtain ⟨e2, e3⟩ := dw_last O
  have em : ev a b c (mid 1) = a := by simp [mid, ev_cons]
  obtain ⟨τ, hτ, h⟩ := (H.mz g).1 hg
  rcases h with h | h
  · obtain ⟨i, hi, h1⟩ := D_ex O h
    have e : g = τ * D[i] := by rw [h1]; group
    refine ⟨τ, hτ, (false, i), ?_, hi, ?_⟩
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
  · obtain ⟨i, hi, h1⟩ := D_ex O h
    have e : g = τ * a * D[i] := by
      rw [h1]; calc g = τ * (a * a) * (τ⁻¹ * g) := by rw [I.a2]; group
        _ = _ := by simp only [mul_assoc]
    refine ⟨τ, hτ, (true, i), ?_, hi, ?_⟩
    · have k0 : i ≠ 0 := by rintro rfl; exact hr (by rw [e, ev_dw0, mul_one]; exact LoopX.ring_t hτ LoopX.ma)
      have k1 : i ≠ 1 := by
        rintro rfl; refine hr ?_
        rw [e, ev_dw1]; exact (H.ring_mul (Or.inr rfl)).2 (LoopX.ring_t hτ LoopX.ma)
      rw [okEx, Bool.and_eq_true]
      exact ⟨Nat.ble_eq_true_of_le (by change 2 ≤ i; omega), Nat.ble_eq_true_of_le (by change i + 1 ≤ 2 * m; omega)⟩
    · rw [e]; change _ = ((τ * ev a b c (midW true i 1) : G) : G ⧸ 𝔻)
      rw [ev_midW O, em]; simp [mul_assoc]

/-- **The points outside the loop are connected**, if the list of steps passes the check. -/
theorem connected [Finite G] (X : Odd3 χ a b c) {P : List (List ℕ)} {tg : ℕ → Bool → Bool → List ℕ} (hP : TagsOk l m P tg) {Hs : List ℕ}
    (hH : ∀ r, (∃ x u v, r + 2 ∈ tg x u v) → Holds P a b c r → r ∈ Hs) {Ls : List LinkD} {Q : List (List ℕ)} (hQ : ∀ w ∈ Q, ev a b c w ∈ T0)
    (hL : ∀ L ∈ Ls, ∃ E cs, L.ok l m Q E cs = true) {line : Bool} {S1 S2 : List Stp} (hS : stepsOk l m tg Hs Ls line S1 S2 = true)
    {p : G ⧸ 𝔻} (hp : p ∉ Z) : HardCase.Rel a b 𝔻 Z (ex a b c (line, 2)) p := by
  simp only [stepsOk, Bool.and_eq_true] at hS
  obtain ⟨s1, s2, s3, s4, s5⟩ := hS
  have sp := fun {S} => step_spec H O X hP hH (S := S) (Ls := Ls)
  set o := ex a b c (line, 2) with ho
  have oo : o ∉ Z := by
    have : okEx m (line, 2) = true := by
      rw [Stp.ok, Bool.and_eq_true, Bool.and_eq_true] at s3
      cases line
      · exact s3.1.1
      · exact s3.1.2
    exact off_ex H O this
  -- the translates of the first exit
  have r1 : HardCase.Rel a b 𝔻 Z o (ex a b c (line, bif line then 2 * m - 1 else 2 * m - 3)) := by
    cases h : reach m Ls S1 [(line, 2)] with
    | none => rw [h] at s4; simp at s4
    | some R =>
      rw [h] at s4
      obtain ⟨n, h1, h2⟩ := List.any_eq_true.1 s4
      rw [neq_spec h2]
      refine reach_spec (Q := fun n n' => HardCase.Rel a b 𝔻 Z (ex a b c n) (ex a b c n')) (fun _ _ h => h.symm) (fun _ _ _ h h' => h.trans h')
        (fun S hS => ?_) (fun n hn => ?_) h n h1
      · have h3 := List.all_eq_true.1 s1 S hS
        rw [Bool.and_eq_true] at h3
        obtain ⟨σ, -, h4, h5, -⟩ := sp h3.2 (by rintro i rfl; simp [Stp.plain] at h3)
        rw [h5 h3.1, one_smul] at h4; exact h4
      · rw [List.mem_singleton.1 hn]; exact HardCase.Rel.refl oo
  have r2 : HardCase.Rel a b 𝔻 Z o (turn a b c • o) := by
    cases line with
    | true =>
      obtain ⟨σ, -, h4, -, h5, -⟩ := sp s3 (by simp)
      rw [h5 rfl] at h4
      have h6 := H.rel_smul (Subgroup.mem_zpowers _) (r1.trans h4)
      rw [smul_inv_smul] at h6
      exact h6.symm
    | false =>
      obtain ⟨σ, hσ, h4, -, -, h5⟩ := sp s3 (by simp)
      rw [h5 rfl] at h4
      exact h4.trans (H.rel_smul (Subgroup.mem_zpowers _) r1).symm
  have r3 : ∀ τ ∈ T0, HardCase.Rel a b 𝔻 Z o (τ • o) := fun τ hτ => by
    have := LoopX.walk (f := fun τ => τ • o) (by simpa using oo) (fun τ hτ => by
      have := H.rel_smul hτ r2
      rwa [smul_smul] at this) hτ
    simpa using this
  -- all exits
  have r4 : ∀ n, okEx m n = true → n.2 < 2 * m → Lk a b c Z o (ex a b c n) := by
    rintro ⟨s, i⟩ hn hi
    cases h : reach m Ls S2 [(line, 2)] with
    | none => rw [h] at s5; simp at s5
    | some R =>
      rw [h] at s5
      have h1 := allN_spec (List.all_eq_true.1 s5 s (by cases s <;> simp)) hi
      rw [hn] at h1
      simp only [Bool.not_true, Bool.false_or] at h1
      obtain ⟨n, h1, h2⟩ := List.any_eq_true.1 h1
      rw [neq_spec h2]
      refine reach_spec (Q := fun n n' => Lk a b c Z (ex a b c n) (ex a b c n')) (fun _ _ h => Lk.symm H h) (fun _ _ _ h h' => Lk.trans H h h')
        (fun S hS => ?_) (fun n hn => ?_) h n h1
      · have h3 := List.all_eq_true.1 s2 S hS
        cases S with
        | L i =>
          rw [Stp.ok, Bool.and_eq_true, Bool.and_eq_true] at h3
          obtain ⟨⟨h4, h5⟩, -⟩ := h3
          simp only [Stp.ends] at h4 h5 ⊢
          cases h6 : Ls[i]? with
          | none => rw [h6] at h4; simp [okEx] at h4
          | some L =>
            rw [h6] at h4 h5
            exact link_spec H O hQ X (hL L (List.mem_of_getElem? h6)) h4 h5
        | B s j => obtain ⟨σ, hσ, h4, -⟩ := sp h3 (by simp); exact ⟨σ, hσ, h4⟩
        | C s j => obtain ⟨σ, hσ, h4, -⟩ := sp h3 (by simp); exact ⟨σ, hσ, h4⟩
        | F1 => obtain ⟨σ, hσ, h4, -⟩ := sp h3 (by simp); exact ⟨σ, hσ, h4⟩
        | F2 => obtain ⟨σ, hσ, h4, -⟩ := sp h3 (by simp); exact ⟨σ, hσ, h4⟩
      · rw [List.mem_singleton.1 hn]; exact ⟨1, one_mem _, by rw [one_smul]; exact HardCase.Rel.refl oo⟩
  obtain ⟨g, ⟨h1, h2⟩, h3⟩ := H.cover hp
  obtain ⟨τ, hτ, n, hn, hi, e⟩ := ex_of_out H O h1 h2
  obtain ⟨σ, hσ, h4⟩ := r4 n hn hi
  rw [e] at h3
  have hs : τ * σ⁻¹ ∈ T0 := mul_mem hτ (inv_mem hσ)
  have h5 := H.rel_smul hs h4
  rw [smul_smul, inv_mul_cancel_right] at h5
  exact ((r3 _ hs).trans h5).trans h3
end

end OrderFiveSeven
