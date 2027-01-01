import OrderFiveNine.Side
import OrderFiveNine.Links
import OrderFive.Finite

/-! A Hamilton cycle if the words of a list that are powers of `abac` put no two points of the loop on a hexagon, and if steps
and paths join the exits of each kind. -/

namespace OrderFiveNine

universe u

open Tits HardCase Tiling OrderSix PathTheorem
open OrderFive (HC)

/-- the words of the list `Hs` do not put two points of the loop on a hexagon -/
def noHex (tg : ℕ → Bool → Bool → List ℕ) (Hs : List ℕ) : Bool :=
  [0, 1].all fun i => [false, true].all fun u => [false, true].all fun v => (tg i u v).all fun t => !(Hs.any fun r => Nat.beq t (r + 2))

/-- all tags are numbers of words of a list of length `n` -/
def TagsLt (n : ℕ) (tg : ℕ → Bool → Bool → List ℕ) : Prop := ∀ x u v, ∀ t ∈ tg x u v, t < n + 2

lemma noHex_spec {tg : ℕ → Bool → Bool → List ℕ} {Hs : List ℕ} (h : noHex tg Hs = true) :
    ∀ r ∈ Hs, ∀ i < 2, ∀ u v, r + 2 ∉ tg i u v := by
  intro r hr i hi u v ht
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h i (by interval_cases i <;> simp)) u
    (by cases u <;> simp)) v (by cases v <;> simp)) _ ht
  rw [Bool.not_eq_true', List.any_eq_false] at h1
  exact h1 r hr (by simp)

variable {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G} {l m : ℕ} {χ : G →* ℤˣ}

/-- the facts that do not depend on the case: the tags of all places, and `|abac| ≥ 3` -/
structure Data (l m : ℕ) (P : List (List ℕ)) (tg : ℕ → Bool → Bool → List ℕ) : Prop where
  tags : TagsOk l m P tg
  lt : TagsLt P.length tg
  ord : ∃ cs, runL l m [] ordW cs = true

/-- **One side.** The numbers of the words of `P` that are powers of `abac` are in `Hs`. The words `Q` are powers of `abac`,
the relations `R` hold, and the words `N` are not powers of `abac`. -/
theorem side (O : OkS a b c l m) (L : Loop a b c χ) (hgen : Subgroup.closure {a, b, c} = ⊤)
    (hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite)
    {P : List (List ℕ)} {tg : ℕ → Bool → Bool → List ℕ} (hP : Data l m P tg)
    {T : Tab} (hT : TabH a b c m T) {Hs : List ℕ} (hH : ∀ r < P.length, Holds P a b c r → r ∈ Hs) (hx : noHex tg Hs = true)
    {Q R N : List (List ℕ)} (hQ : ∀ w ∈ Q, ev a b c w ∈ Subgroup.zpowers (turn a b c)) (hR : ∀ v ∈ R, ev a b c v = 1)
    (hN : ∀ w ∈ N, ev a b c w ∉ Subgroup.zpowers (turn a b c))
    {Ls : List LinkD} (hL : ∀ L ∈ Ls, ∃ E cs, L.okR l m Q R N E cs = true) {o o' : Bool × ℕ} {W : List (Stp × Bool)} {S1 S2 : List Stp}
    (hS : joinOk l m tg Hs Ls o o' W S1 S2 = true) : HC a b c := by
  classical
  replace hH : ∀ r, (∃ x u v, r + 2 ∈ tg x u v) → Holds P a b c r → r ∈ Hs := fun r ⟨x, u, v, h⟩ h1 =>
    hH r (by have := hP.lt x u v _ h; omega) h1
  have I := O.I
  have X : Odd3 χ a b c := ⟨L.xa, L.xb, L.xc⟩
  have two : ∀ {x : G}, x * x = 1 → x ≠ 1 → orderOf x = 2 := fun h h' => orderOf_eq_prime (by rwa [pow_two]) h'
  have ha := two I.a2 I.a1
  have hb := two I.b2 I.b1
  have hc' := two I.c2 I.c1
  have hl : 4 ≤ l := by rcases O.l57 with h | h <;> omega
  have hm : 5 ≤ m := by rcases O.h57 with h | h <;> omega
  let cs := (triM l m hl hm).toCoxeterSystem
  obtain ⟨π, hπ⟩ := exists_map hl hm cs I.a2 I.b2 I.c2 O.h3
    (by rw [← O.hm]; exact pow_orderOf_eq_one _) (by rw [← O.hl]; exact pow_orderOf_eq_one _)
  have S := ps_of hP.tags hπ O X (fun r h i hi u v ht => noHex_spec hx r (hH r ⟨i, u, v, ht⟩ h) i hi u v ht) L (three_le O hP.ord)
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, L.braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, a_not O⟩
  let Z : Finset (G ⧸ Subgroup.closure {b, c}) :=
    Finset.univ.filter fun p => p ∈ loopPoints a b c (Subgroup.closure {b, c})
  have hZ : ∀ p, p ∈ Z ↔ p ∈ loopPoints a b c (Subgroup.closure {b, c}) := fun p => by simp [Z]
  have hcut := fun (B : Finset (G ⧸ Subgroup.closure {b, c})) (_ : Disjoint B Z) h => cut S O hT X hZ H B h
  have hd := S.hd (by rw [O.hm]; exact hm)
  have HX := L.loopX rfl S.h2k S.hring hZ
  exact loop_connected_hamiltonian a b c ha hb hc' I.ab I.ac I.bc hgen O.h3 hbip L.even hd S.h2k S.hring Z hZ
    (fun p hp => connectedR HX O X hP.tags hH hQ hR hN hL hS hp) hcut

/-- the relations if all words of a list are powers of `abac` -/
def relQ (Q : List (List ℕ)) : List (List ℕ) := Q.flatMap tRel ++ commsW Q

omit [Fintype G] [DecidableEq G] in
lemma relQ_spec (I : TheoremD.Invs a b c) {Q : List (List ℕ)} (hQ : ∀ w ∈ Q, ev a b c w ∈ Subgroup.zpowers (turn a b c)) :
    ∀ v ∈ relQ Q, ev a b c v = 1 := link_rel I hQ

omit [Fintype G] [DecidableEq G] in
lemma turn_swap (I : TheoremD.Invs a b c) (h3 : (a * b) ^ 3 = 1) : turn b a c = turn a b c := by
  have := PathTheorem.braid_of_pow I h3
  simp only [turn, this]

end OrderFiveNine
