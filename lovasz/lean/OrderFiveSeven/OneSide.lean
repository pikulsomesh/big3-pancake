import OrderFiveSeven.Side
import OrderFiveSeven.Links
import OrderFive.Finite

/-! A Hamilton cycle if no word of the list, or only words that leave the rest of the graph connected, is a power of
`abac` (sections 5 and 6 of `ORDER57.md`). -/

namespace OrderFiveSeven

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

/-- pairs of words of a list -/
def pairsL (P : List (List ℕ)) (ps : List (ℕ × ℕ)) : List (List (List ℕ)) :=
  ps.map fun p => OrderFive.invRel (P.getD p.1 []) ++ OrderFive.invRel (P.getD p.2 [])
/-- the pairs of good words that cannot both hold -/
def goodP57 : List (ℕ × ℕ) := [(7, 8), (7, 9), (7, 10), (7, 11), (8, 9), (8, 10), (8, 11), (9, 10), (9, 11), (10, 11)]
def goodP75 : List (ℕ × ℕ) := [(8, 9), (8, 10)]

/-- the rest of the graph is connected, by steps and paths that pass the checks -/
def Conn (l m : ℕ) (tg : ℕ → Bool → Bool → List ℕ) (Hs : List ℕ) (Q : List (List ℕ)) : Prop :=
  ∃ Ls : List LinkD, (∀ K ∈ Ls, ∃ E cs, K.ok l m Q E cs = true) ∧ ∃ line S1 S2, stepsOk l m tg Hs Ls line S1 S2 = true

variable {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G} {l m : ℕ} {χ : G →* ℤˣ}

/-- **One side.** The numbers of the words of `P` that are powers of `abac` are in `Hs`. Either there is none, or the
points outside the loop are connected by the steps `S1`, `S2` and the paths `Ls`. -/
theorem side (O : OkS a b c l m) (L : Loop a b c χ) (hgen : Subgroup.closure {a, b, c} = ⊤)
    (hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite)
    {P : List (List ℕ)} {tg : ℕ → Bool → Bool → List ℕ} (hP : TagsOk l m P tg)
    {T : Tab} {V E : ℕ} (hT : TabH a b c m T V E) (hV : Bd m V E) (ho : ∃ cs, runL l m [] ordW cs = true)
    (hlt : TagsLt P.length tg) {Hs : List ℕ} (hH : ∀ r < P.length, Holds P a b c r → r ∈ Hs) (hx : noHex tg Hs = true)
    (hc : Hs = [] ∨ ∃ Q : List (List ℕ), (∀ w ∈ Q, ev a b c w ∈ Subgroup.zpowers (turn a b c)) ∧
      Conn l m tg Hs Q) : HC a b c := by
  classical
  by_contra hne
  replace hH : ∀ r, (∃ x u v, r + 2 ∈ tg x u v) → Holds P a b c r → r ∈ Hs := fun r ⟨x, u, v, h⟩ h1 =>
    hH r (by have := hlt x u v _ h; omega) h1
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
  have S := ps_of hP hπ O X (fun r h i hi u v ht => noHex_spec hx r (hH r ⟨i, u, v, ht⟩ h) i hi u v ht) L (three_le O ho)
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, L.braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, a_not O⟩
  let Z : Finset (G ⧸ Subgroup.closure {b, c}) :=
    Finset.univ.filter fun p => p ∈ loopPoints a b c (Subgroup.closure {b, c})
  have hZ : ∀ p, p ∈ Z ↔ p ∈ loopPoints a b c (Subgroup.closure {b, c}) := fun p => by simp [Z]
  have hcut := fun (B : Finset (G ⧸ Subgroup.closure {b, c})) (_ : Disjoint B Z) h => cut57 S O hT hV X hZ H B h
  have hd := S.hd (by rw [O.hm]; exact hm)
  refine hne ?_
  rcases hc with rfl | ⟨Q, hQ, Ls, hL, line, S1, S2, hS⟩
  · refine loop_sides_hamiltonian a b c ha hb hc' I.ab I.ac I.bc hgen O.h3 hbip L.even hd S.hk
      (by rw [O.hm]; rcases O.h57 with h | h <;> rw [h] <;> decide) S.h2k S.hring (S.loopF_of ?_) Z hZ hcut
    exact fun u u' d d' x n h1 h2 h3 h4 h5 h6 => pwF hP hπ O X (fun r h i u v ht => absurd (hH r ⟨i, u, v, ht⟩ h) (by simp)) h1 h2 h3 h4 h5 h6
  · have HX := L.loopX rfl S.h2k S.hring hZ
    exact loop_connected_hamiltonian a b c ha hb hc' I.ab I.ac I.bc hgen O.h3 hbip L.even hd S.h2k S.hring Z hZ
      (fun p hp => connected HX O X hP hH hQ hL hS hp) hcut

end OrderFiveSeven
