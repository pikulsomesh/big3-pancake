import OrderFiveSeven.Seven
import OrderFiveSeven.Group29

/-! The reasons why the loop `(abac)ᵏ` may not work for |ac| = |bc| = 7, each as a list of relations. -/

namespace OrderFiveSeven

universe u

open OrderSix PathTheorem HardCase

/-- the word number `r` of `words77` is a power of `abac` -/
def reasonW (r : ℕ) : List (List ℕ) := tRel (words77.getD r [])
/-- the relations of a reason -/
inductive Reason
  | word (r : ℕ)
  | one (n : ℕ)
  | two (p : ℕ × ℕ)
def Reason.rels : Reason → List (List ℕ)
  | .word r => reasonW r
  | .one n => [cyc (dig n)]
  | .two p => [cyc (dig p.1), cyc (dig p.2)]
def Reason.Mem : Reason → Prop
  | .word r => r < words77.length
  | .one n => n ∈ extra77
  | .two p => p ∈ extraP77

/-- the word `x v x v` for `v = (babcbc)²` -/
def invTwo (x : ℕ) : List ℕ := x :: ([1, 0, 1, 2, 1, 2, 1, 0, 1, 2, 1, 2] ++ x :: [1, 0, 1, 2, 1, 2, 1, 0, 1, 2, 1, 2])
/-- certificates that `a`, `b`, `c` invert `(babcbc)²`, and that `a` and `b` can be exchanged -/
structure TwoOk (r : Reason) : Prop where
  xa : ∃ C : ED, C.ok 7 7 r.rels (invTwo 0) = true
  xb : ∃ C : ED, C.ok 7 7 r.rels (invTwo 1) = true
  xc : ∃ C : ED, C.ok 7 7 r.rels (invTwo 2) = true
  u : ∃ cs, runL 7 7 r.rels ((listU 7).map fun w => [w]) cs = true
/-- the second family -/
def famTwo : List Reason := [.one 1193, .two (9509, 17733), .two (9509, 13685), .two (9509, 22102), .two (9509, 23389), .two (9509, 18077),
  .two (17733, 13685), .two (17733, 22102), .two (17733, 23389), .two (17733, 18077), .two (13685, 22102), .two (13685, 23389),
  .two (13685, 18077), .two (22102, 23389), .two (22102, 18077), .two (23389, 18077)]

variable {G : Type u} [Group G] {a b c : G}

/-- all relations of a reason hold -/
def Reason.Holds (R : Reason) (a b c : G) : Prop := ∀ v ∈ R.rels, ev a b c v = 1

lemma hard_reason (I : TheoremD.Invs a b c) (h : Hard77 a b c) : ∃ R : Reason, R.Mem ∧ R.Holds a b c := by
  rcases h with ⟨r, hr, n, hn⟩ | h
  · refine ⟨.word r, hr, ?_⟩
    have := flat_spec (a := a) (b := b) (c := c) I (Q := [words77.getD r []]) (fun w hw => by
      rw [List.mem_singleton.1 hw, hn]; exact Subgroup.zpow_mem_zpowers _ _)
    simpa [Reason.Holds, Reason.rels, reasonW] using this
  · by_contra h2
    push Not at h2
    refine h ⟨fun n hn h3 => h2 (.one n) hn ?_, fun p hp h3 h4 => h2 (.two p) hp ?_⟩
    · intro v hv; rw [Reason.rels, List.mem_singleton] at hv; rw [hv]; exact h3
    · intro v hv
      simp only [Reason.rels, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      exacts [h3, h4]

/-- the relations of a reason for `b, a, c` -/
lemma Reason.swap {R : Reason} (h : R.Holds b a c) : ∀ v ∈ R.rels.map swapW, ev a b c v = 1 := by
  intro v hv
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
  rw [ev_swapW]; exact h w hw

end OrderFiveSeven
