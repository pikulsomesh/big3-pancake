import OrderFive.Index
import OrderSix.Even

/-! From a table to a Hamilton cycle in every quotient of a finite group. -/

namespace OrderFive

universe u

open OrderSix PathTheorem HardCase

/-- there is a Hamilton cycle -/
def HC {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G) : Prop :=
  ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle

/-- Every word in `ws` is excluded together with the relations `R`, or it is in `surv`. -/
def runR (R surv : List (List ℕ)) : List (List ℕ) → List Cert → Bool
  | [], _ => true
  | _ :: _, [] => false
  | w :: ws, C :: cs =>
    (surv.elem w || (bad 5 5 C.t && check (base 5 5 ++ (R ++ [w])) (target C.t) C)) && runR R surv ws cs

variable {G : Type u} [Group G] {a b c : G}

lemma runR_spec (O : Ok a b c 5 5) {R surv ws : List (List ℕ)} (hR : ∀ w ∈ R, ev a b c w = 1) {cs : List Cert}
    (h : runR R surv ws cs = true) {w : List ℕ} (hw : w ∈ ws) (h1 : ev a b c w = 1) : w ∈ surv := by
  induction ws generalizing cs with
  | nil => simp at hw
  | cons v ws ih =>
    cases cs with
    | nil => simp [runR] at h
    | cons C cs =>
      rw [runR, Bool.and_eq_true, Bool.or_eq_true] at h
      rcases List.mem_cons.1 hw with rfl | hw
      · rcases h.1 with h | h
        · simpa using h
        · refine (O.check (fun v hv => ?_) h).elim
          rcases List.mem_append.1 hv with hv | hv
          · exact hR v hv
          · rw [List.mem_singleton.1 hv]; exact h1
      · exact ih h.2 hw

/-- a word that follows from the relations of the list -/
lemma derive (O : Ok a b c 5 5) {R : List (List ℕ)} (hR : ∀ w ∈ R, ev a b c w = 1) {w : List ℕ} {C : Cert}
    (h : check (base 5 5 ++ R) w C = true) : ev a b c w = 1 :=
  check_spec O.I.a2 O.I.b2 O.I.c2 (fun v hv => (List.mem_append.1 hv).elim O.base (hR v)) h

lemma even_length {χ : G →* ℤˣ} (X : Odd3 χ a b c) {w : List ℕ} (hw : ∀ g ∈ w, g < 3) (h : ev a b c w = 1) :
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
  have h1 := key w hw
  rw [h, map_one] at h1
  exact neg_pow_even h1.symm

/-- all checks for a finite group -/
structure Good (T : Cyc) (R reps surv : List (List ℕ)) : Prop where
  ok : T.toData.Ok (base 5 5 ++ R) []
  conj : ∀ x < T.N, T.conjOk reps x = true
  ham : ∀ i < T.N, T.hamOk i = true
  pos : ∀ x < T.N, T.posOk x = true
  N3 : 3 ≤ T.N
  el0 : T.el.fld T.q 0 = 0
  lt : reps.all (fun R => R.all fun g => decide (g < 3)) = true
  run : ∃ cs, runR R surv reps cs = true

/-- A Hamilton cycle in a quotient of the group of the table, except when an even word of the list `surv` is 1. -/
theorem Good.cycle [Fintype G] [DecidableEq G] {T : Cyc} {R reps surv : List (List ℕ)} (h : Good T R reps surv)
    (O : Ok a b c 5 5) {χ : G →* ℤˣ} (X : Odd3 χ a b c) (hgen : Subgroup.closure {a, b, c} = ⊤)
    (hR : ∀ w ∈ R, ev a b c w = 1) : HC a b c ∨ ∃ w ∈ surv, w.length % 2 = 0 ∧ ev a b c w = 1 := by
  have hlt : ∀ R ∈ reps, ∀ g ∈ R, g < 3 := by simpa using h.lt
  by_cases h1 : ∃ w ∈ reps, ev a b c w = 1
  · obtain ⟨w, hw, h1⟩ := h1
    obtain ⟨cs, hcs⟩ := h.run
    exact Or.inr ⟨w, runR_spec O hR hcs hw h1, even_length X (hlt w hw) h1, h1⟩
  · push Not at h1
    exact Or.inl (Cyc.cycle h.ok O.I hgen
      (fun w hw => (List.mem_append.1 hw).elim O.base (hR w)) h.conj hlt h1 h.N3 h.el0 h.ham h.pos)

/-- An odd number of points: a table of the points is enough. -/
theorem cycle_of_points [Fintype G] [DecidableEq G] {T : Data} {R : List (List ℕ)} (h : T.Ok (base 5 5 ++ R) [[1], [2]])
    (h0 : 0 < T.N) (hd : ∀ x < T.N, T.downOk x = true) (hodd : T.N % 2 = 1)
    (O : Ok a b c 5 5) (hgen : Subgroup.closure {a, b, c} = ⊤) (hR : ∀ w ∈ R, ev a b c w = 1) : HC a b c := by
  have I := O.I
  have ho : ∀ x : G, x * x = 1 → x ≠ 1 → orderOf x = 2 := fun x h h' =>
    orderOf_eq_prime (p := 2) (by rw [pow_two, h]) h'
  refine hamilton_cycle_of_odd a b c (ho a I.a2 I.a1) (ho b I.b2 I.b1) (ho c I.c2 I.c1) I.ab I.ac I.bc hgen O.h3 ?_
  have h1 := Data.index_dvd h I.a2 I.b2 I.c2 hgen (fun w hw => (List.mem_append.1 hw).elim O.base (hR w)) h0 hd
  have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.closure {b, c})
  rw [PathTheorem.card_dihedral I] at h2
  rw [h2, Nat.mul_div_cancel _ (Nat.mul_pos two_pos (orderOf_pos _))]
  exact Odd.of_dvd_nat (Nat.odd_iff.2 hodd) h1

lemma all_of {p : ℕ → Bool} {n : ℕ} (h : Facts.all p n 0 = true) : ∀ i < n, p i = true := fun i hi =>
  Facts.all_spec h i (Nat.zero_le _) (by omega)

end OrderFive
