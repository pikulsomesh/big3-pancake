import OrderFiveSeven.Words

/-! Certificates that a list of relations is impossible: a table of cosets of `⟨b, c⟩` shows `a y a ∈ ⟨b, c⟩` for some
`y ≠ 1` in `⟨b, c⟩`. And lists of relations `a y₁ a y₂ …` given by the digits `y₁ y₂ …` of one number in base 16. -/

namespace OrderFiveSeven

universe u

open OrderSix PathTheorem OrderFive

/-- The word `w` leads back to the first row, in the table for the relations `R`; with `Q = [[1], [2]]` the rows are
cosets of `⟨b, c⟩`. -/
noncomputable def thm (l m : ℕ) (A : Facts) (R Q : List (List ℕ)) (w : List ℕ) (n S : ℕ) : Bool :=
  Facts.all A.defOk A.nd 0 && (Facts.all (A.stepsOk (base l m ++ R) Q) ((A.nf - A.nd + 31) / 32) 0 && A.wordOk w n S)

/-- a certificate: a table of cosets, a path that spells `a y a`, and the number `y` -/
structure CD where
  A : Facts
  n : ℕ
  S : ℕ
  y : ℕ

noncomputable def CD.ok (l m : ℕ) (R : List (List ℕ)) (C : CD) : Bool :=
  (!Nat.beq C.y 0 && Nat.blt C.y (Nat.mul 2 m)) && thm l m C.A R [[1], [2]] (0 :: (dw C.y ++ [0])) C.n C.S

/-- the digits of a number with 3 or 4 digits -/
def dig (n : ℕ) : List ℕ :=
  bif Nat.blt n 4096 then [Nat.div n 256, Nat.mod (Nat.div n 16) 16, Nat.mod n 16]
  else [Nat.div n 4096, Nat.mod (Nat.div n 256) 16, Nat.mod (Nat.div n 16) 16, Nat.mod n 16]

/-- each of the lists of relations is impossible, together with `R` -/
noncomputable def runL (l m : ℕ) (R : List (List ℕ)) : List (List (List ℕ)) → List CD → Bool
  | [], _ => true
  | _ :: _, [] => false
  | w :: ws, C :: cs => C.ok l m (R ++ w) && runL l m R ws cs

variable {G : Type u} [Group G] {a b c : G} {l m : ℕ} (O : Ok a b c l m)
include O

omit O in
lemma thm_ok {A : Facts} {R Q : List (List ℕ)} {w : List ℕ} {n S : ℕ} (h : thm l m A R Q w n S = true) :
    A.Ok (base l m ++ R) Q ∧ A.wordOk w n S = true := by
  rw [thm, Bool.and_eq_true, Bool.and_eq_true] at h
  exact ⟨⟨fun i hi => Facts.all_spec h.1 i (Nat.zero_le _) (by omega), fun i hi => Facts.all_spec h.2.1 i (Nat.zero_le _) (by omega)⟩, h.2.2⟩

lemma big_elem {A : Facts} {R : List (List ℕ)} {w : List ℕ} {n S : ℕ} (h : thm l m A R [] w n S = true)
    (hR : ∀ v ∈ R, ev a b c v = 1) : ev a b c w = 1 := by
  obtain ⟨h1, h2⟩ := thm_ok h
  have := h1.word O.I.a2 O.I.b2 O.I.c2 (fun v hv => (List.mem_append.1 hv).elim O.base (hR v)) (1 : G) (by simp) h2
  simpa [ac] using this

lemma big_coset {A : Facts} {R : List (List ℕ)} {w : List ℕ} {n S : ℕ} (h : thm l m A R [[1], [2]] w n S = true)
    (hR : ∀ v ∈ R, ev a b c v = 1) : ev a b c w ∈ Subgroup.closure {b, c} := by
  obtain ⟨h1, h2⟩ := thm_ok h
  have mb : b ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have mc : c ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have := h1.word O.I.a2 O.I.b2 O.I.c2 (fun v hv => (List.mem_append.1 hv).elim O.base (hR v))
    (((1 : G) : G ⧸ Subgroup.closure ({b, c} : Set G))) (by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> simp only [ev_cons, ev_nil, mul_one, let1, let2, ac, MulAction.Quotient.smul_mk, smul_eq_mul]
      · exact QuotientGroup.eq.2 (by simpa using mb)
      · exact QuotientGroup.eq.2 (by simpa using mc)) h2
  simp only [ac, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at this
  simpa using QuotientGroup.eq.1 this

/-- The relations `R` are impossible. -/
lemma excluded {C : CD} {R : List (List ℕ)} (h : C.ok l m R = true) (hR : ∀ v ∈ R, ev a b c v = 1) : False := by
  rw [CD.ok, Bool.and_eq_true, Bool.and_eq_true] at h
  have h1 := big_coset O h.2 hR
  refine dw_ne O.I (Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false (by simpa using h.1.1)))
    (by rw [O.hm]; exact Nat.le_of_ble_eq_true h.1.2) (O.free _ (dw_mem C.y) ?_)
  simpa [ev_cons, ev_append, mul_assoc] using h1

lemma runL_spec {R : List (List ℕ)} {ws : List (List (List ℕ))} (h : ∃ cs, runL l m R ws cs = true)
    (hR : ∀ v ∈ R, ev a b c v = 1) {w : List (List ℕ)} (hw : w ∈ ws) (h1 : ∀ v ∈ w, ev a b c v = 1) : False := by
  obtain ⟨cs, h⟩ := h
  induction ws generalizing cs with
  | nil => simp at hw
  | cons v ws ih =>
    cases cs with
    | nil => simp [runL] at h
    | cons C cs =>
      rw [runL, Bool.and_eq_true] at h
      rcases List.mem_cons.1 hw with rfl | hw
      · exact excluded O h.1 fun v hv => (List.mem_append.1 hv).elim (hR v) (h1 v)
      · exact ih hw cs h.2

/-- a list of numbers of relations -/
def codes (ns : List ℕ) : List (List (List ℕ)) := ns.map fun n => [cyc (dig n)]
def codes2 (ns : List (ℕ × ℕ)) : List (List (List ℕ)) := ns.map fun p => [cyc (dig p.1), cyc (dig p.2)]

lemma runN_spec {ns : List ℕ} (h : ∃ cs, runL l m [] (codes ns) cs = true) {n : ℕ} (hn : n ∈ ns) :
    ev a b c (cyc (dig n)) ≠ 1 := fun h1 =>
  runL_spec O h (by simp) (List.mem_map_of_mem hn) (by simpa using h1)

lemma runP_spec {ns : List (ℕ × ℕ)} (h : ∃ cs, runL l m [] (codes2 ns) cs = true) {p : ℕ × ℕ} (hn : p ∈ ns)
    (h1 : ev a b c (cyc (dig p.1)) = 1) (h2 : ev a b c (cyc (dig p.2)) = 1) : False :=
  runL_spec O h (by simp) (List.mem_map_of_mem (f := fun p : ℕ × ℕ => [cyc (dig p.1), cyc (dig p.2)]) hn) (by simp [h1, h2])

end OrderFiveSeven
