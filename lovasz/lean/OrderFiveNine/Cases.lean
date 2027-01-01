import OrderFiveNine.OneSide
import OrderFiveNine.Assume

/-! Tools for the case analysis: which words of a list can be powers of `abac` together, the exits of the loop when some of them
are, and the exchange of `a` and `b`. -/

namespace OrderFiveNine

universe u

open Tits HardCase Tiling OrderSix PathTheorem
open OrderFive (HC)

/-- The exits are joined if the words `Q` are powers of `abac` and the words of the list with other numbers than those in `Hs` are
not. -/
def Joined (l m : ℕ) (tg : ℕ → Bool → Bool → List ℕ) (Hs : List ℕ) (Q : List (List ℕ)) : Prop :=
  ∃ Ls o o' W S1 S2, joinOk l m tg Hs Ls o o' W S1 S2 = true ∧ ∀ L ∈ Ls, ∃ E cs, L.okR l m Q (relQ Q) [] E cs = true

/-- pairs of words that are not both powers of `abac` -/
def pairRel (P : List (List ℕ)) (ps : List (ℕ × ℕ)) : List (List (List ℕ)) := ps.map fun p => relQ [P.getD p.1 [], P.getD p.2 []]

/-- `Hs` has the numbers of all words that can be powers of `abac` together with the word `q`, without the words `no` -/
def hsOk (n : ℕ) (no : List ℕ) (ps : List (ℕ × ℕ)) (q : ℕ) (Hs : List ℕ) : Bool :=
  (List.range n).all fun r => Hs.any (Nat.beq r) || (no.any (Nat.beq r) || ps.any fun p =>
    (Nat.beq p.1 q && Nat.beq p.2 r) || (Nat.beq p.1 r && Nat.beq p.2 q))

lemma tagsLt_of (N : ℕ) {n : ℕ} {tg : ℕ → Bool → Bool → List ℕ} (h3 : ∀ x, tg (x + N) = tg N)
    (h : ((List.range (N + 1)).all fun x => [false, true].all fun u => [false, true].all fun v => (tg x u v).all fun t => Nat.blt t (n + 2)) = true) :
    TagsLt n tg := by
  intro x u v t ht
  have key : ∀ x < N + 1, t ∈ tg x u v → t < n + 2 := fun x hx ht =>
    Nat.le_of_ble_eq_true (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h x (List.mem_range.2 hx)) u
      (by cases u <;> simp)) v (by cases v <;> simp)) t ht)
  by_cases hx : x < N
  · exact key x (by omega) ht
  · obtain ⟨y, rfl⟩ : ∃ y, x = y + N := ⟨x - N, by omega⟩
    rw [h3] at ht; exact key N (by omega) ht

section
variable {G : Type u} [Group G] {a b c : G} {l m : ℕ}

lemma holds_mem {P : List (List ℕ)} {r : ℕ} (h : Holds P a b c r) : ev a b c (P.getD r []) ∈ Subgroup.zpowers (turn a b c) := by
  obtain ⟨n, hn⟩ := h
  rw [hn]; exact Subgroup.zpow_mem_zpowers _ _

lemma holds_mem1 {P : List (List ℕ)} {r : ℕ} (h : Holds P a b c r) :
    ∀ w ∈ [P.getD r []], ev a b c w ∈ Subgroup.zpowers (turn a b c) := by
  intro w hw; rw [List.mem_singleton.1 hw]; exact holds_mem h

lemma holds_mem2 {P P' : List (List ℕ)} {r s : ℕ} (h : Holds P a b c r) (h' : Holds P' a b c s) :
    ∀ w ∈ [P.getD r [], P'.getD s []], ev a b c w ∈ Subgroup.zpowers (turn a b c) := by
  intro w hw
  rcases List.mem_cons.1 hw with rfl | hw
  · exact holds_mem h
  · rw [List.mem_singleton.1 hw]; exact holds_mem h'

/-- two words of a list of pairs do not both hold -/
lemma pair_spec (O : OkS a b c l m) {P : List (List ℕ)} {ps : List (ℕ × ℕ)} (h : ∃ cs, runS l m [] (pairRel P ps) cs = true)
    {i j : ℕ} (hij : (i, j) ∈ ps) (hi : Holds P a b c i) (hj : Holds P a b c j) : False :=
  runS_spec O h (by simp) (List.mem_map_of_mem hij) (relQ_spec O.I (holds_mem2 hi hj))

lemma hs_spec (O : OkS a b c l m) {P : List (List ℕ)} {ps : List (ℕ × ℕ)} (h : ∃ cs, runS l m [] (pairRel P ps) cs = true)
    {no Hs : List ℕ} (hno : ∀ r ∈ no, ¬ Holds P a b c r) {q : ℕ} (hq : Holds P a b c q) (hk : hsOk P.length no ps q Hs = true) :
    ∀ r < P.length, Holds P a b c r → r ∈ Hs := by
  intro r hr h1
  have h2 := List.all_eq_true.1 hk r (List.mem_range.2 hr)
  have mem : ∀ {L : List ℕ}, L.any (Nat.beq r) = true → r ∈ L := fun {L} h => by
    obtain ⟨x, hx, h⟩ := List.any_eq_true.1 h
    rw [Nat.eq_of_beq_eq_true h]; exact hx
  rw [Bool.or_eq_true, Bool.or_eq_true] at h2
  rcases h2 with h2 | h2 | h2
  · exact mem h2
  · exact (hno r (mem h2) h1).elim
  · obtain ⟨⟨i, j⟩, hp, h3⟩ := List.any_eq_true.1 h2
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h3
    rcases h3 with h3 | h3
    · obtain rfl : i = q := Nat.eq_of_beq_eq_true h3.1
      obtain rfl : j = r := Nat.eq_of_beq_eq_true h3.2
      exact (pair_spec O h hp hq h1).elim
    · obtain rfl : i = r := Nat.eq_of_beq_eq_true h3.1
      obtain rfl : j = q := Nat.eq_of_beq_eq_true h3.2
      exact (pair_spec O h hp h1 hq).elim

variable [Fintype G] [DecidableEq G] {χ : G →* ℤˣ}

/-- `side` for joined exits -/
lemma side_joined (O : OkS a b c l m) (L : Loop a b c χ) (hgen : Subgroup.closure {a, b, c} = ⊤)
    (hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite)
    {P : List (List ℕ)} {tg : ℕ → Bool → Bool → List ℕ} (hP : Data l m P tg)
    {T : Tab} (hT : TabH a b c m T) {Q : List (List ℕ)} (hQ : ∀ w ∈ Q, ev a b c w ∈ Subgroup.zpowers (turn a b c))
    {Hs : List ℕ} (hJ : Joined l m tg Hs Q) (hx : noHex tg Hs = true) (hH : ∀ r < P.length, Holds P a b c r → r ∈ Hs) : HC a b c := by
  obtain ⟨Ls, o, o', W, S1, S2, h1, h2⟩ := hJ
  exact side O L hgen hbip hP hT hH hx hQ (relQ_spec O.I hQ) (N := []) (by simp) h2 h1

omit [DecidableEq G] in
/-- the loop for `b, a, c` -/
lemma loop_swap (O : OkS a b c l m) (L : Loop a b c χ) (hgen : Subgroup.closure {a, b, c} = ⊤) :
    Loop b a c χ ∧ Subgroup.closure {b, a, c} = ⊤ := by
  have O' := O.swap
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
  rcases O.nm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

omit [Fintype G] [DecidableEq G] in
lemma hc_swap [Fintype G] [DecidableEq G] (h : HC b a c) : HC a b c := by
  unfold HC at h ⊢
  rwa [show ({a, b, c} : Set G) = {b, a, c} from Set.insert_comm a b {c}]
end

end OrderFiveNine
