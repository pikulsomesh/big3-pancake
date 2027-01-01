import OrderFiveSeven.Impossible

/-! A word is 1 when it and its conjugate by `a` lie in `⟨b, c⟩`: one table of the cosets of `⟨b, c⟩` with two paths. -/

namespace OrderFiveSeven

open OrderSix PathTheorem HardCase

/-- a table of cosets of `⟨b, c⟩`, a path that spells `w` and a path that spells `a w a` -/
structure WD where
  A : OrderFive.Facts
  n : ℕ
  S : ℕ
  n' : ℕ
  S' : ℕ

noncomputable def WD.ok (R : List (List ℕ)) (w : List ℕ) (C : WD) : Bool :=
  thm 7 7 C.A R [[1], [2]] w C.n C.S && C.A.wordOk (0 :: (w ++ [0])) C.n' C.S'

variable {G : Type*} [Group G] {a b c : G}

lemma WD.spec (O : OkS a b c 7 7) {R : List (List ℕ)} {w : List ℕ} (h : ∃ C : WD, C.ok R w = true) (hR : ∀ v ∈ R, ev a b c v = 1) :
    ev a b c w = 1 := by
  obtain ⟨C, h⟩ := h
  rw [WD.ok, Bool.and_eq_true] at h
  have h1 := big_coset O.toOk h.1 hR
  have h2 : thm 7 7 C.A R [[1], [2]] (0 :: (w ++ [0])) C.n' C.S' = true := by
    have h3 := h.1
    rw [thm, Bool.and_eq_true, Bool.and_eq_true] at h3 ⊢
    exact ⟨h3.1, h3.2.1, h.2⟩
  refine O.free _ h1 ?_
  simpa [ev_cons, ev_append, mul_assoc] using big_coset O.toOk h2 hR

lemma rel_app {R E : List (List ℕ)} (h : ∀ v ∈ R, ev a b c v = 1) (h' : ∀ v ∈ E, ev a b c v = 1) : ∀ v ∈ R ++ E, ev a b c v = 1 :=
  fun v hv => (List.mem_append.1 hv).elim (h v) (h' v)

/-- several words, each with its own table -/
lemma WD.spec2 (O : OkS a b c 7 7) {R : List (List ℕ)} {v w : List ℕ} (h : ∃ C : WD, C.ok R v = true) (h' : ∃ C : WD, C.ok R w = true)
    (hR : ∀ v ∈ R, ev a b c v = 1) : ∀ x ∈ [v, w], ev a b c x = 1 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl)
  exacts [WD.spec O h hR, WD.spec O h' hR]

/-- the same with two tables -/
noncomputable def ok2 (R : List (List ℕ)) (w : List ℕ) (E F : ED) : Bool :=
  thm 7 7 E.A R [[1], [2]] w E.n E.S && thm 7 7 F.A R [[1], [2]] (0 :: (w ++ [0])) F.n F.S

lemma ok2_spec (O : OkS a b c 7 7) {R : List (List ℕ)} {w : List ℕ} (h : ∃ E F : ED, ok2 R w E F = true) (hR : ∀ v ∈ R, ev a b c v = 1) :
    ev a b c w = 1 := by
  obtain ⟨E, F, h⟩ := h
  rw [ok2, Bool.and_eq_true] at h
  refine O.free _ (big_coset O.toOk h.1 hR) ?_
  simpa [ev_cons, ev_append, mul_assoc] using big_coset O.toOk h.2 hR

/-- `loop_use`, where the closed walk is known to be 1 -/
theorem loop_use3 [Fintype G] [DecidableEq G] {χ : G →* ℤˣ} (O : OkS a b c 7 7) (L : Loop a b c χ) (N : NoBoth a b c)
    {X P Q : List (List ℕ)} {w : List ℕ} {xs : List ℕ} {p : ℕ} (C : LoopC [w] X xs p) (h1 : ev a b c w = 1)
    (h2 : ∃ cs, exL Q (P ++ [w]) X cs = true) (hP : ∀ v ∈ P, ev a b c v = 1) (hQ : ∀ q ∈ Q, ev a b c q ∈ Subgroup.zpowers (turn a b c)) :
    OrderFive.HC a b c := by
  have h3 := rel_snoc hP h1
  exact loop_hamilton O L N.l C (fun v hv => h3 v (List.mem_append_right _ hv)) (ex_spec O N h2 h3 hQ)

end OrderFiveSeven

#print axioms OrderFiveSeven.WD.spec2
