import OrderFiveSeven.QuotCert
import OrderFiveSeven.Impossible

/-! `quot_side` with a short word in place of the closed walk. -/

namespace OrderFiveSeven

universe u

open OrderFive OrderSix HardCase

variable {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G} {χ : G →* ℤˣ}

/-- the word `w` leads from the first row to itself, and from the row of `a` to itself -/
noncomputable def trivB (A : OrderFive.Data) (w : List ℕ) : Bool :=
  (Nat.blt 0 A.N && w.all fun g => Nat.blt g 3) && (Nat.beq (A.follow w 0) 0 && Nat.beq (A.follow w (A.follow [0] 0)) (A.follow [0] 0))

/-- a table of cosets of `⟨b, c⟩` shows that a word is 1, because `⟨b, c⟩` and its conjugate by `a` meet in 1 -/
theorem tab_triv {A : OrderFive.Data} (O : OkS a b c 7 7) {R : List (List ℕ)} (hA : A.Ok (base 7 7 ++ R) [[1], [2]])
    (hR : ∀ v ∈ R, ev a b c v = 1) {w : List ℕ} (hw : trivB A w = true) : ev a b c w = 1 := by
  have I := O.I
  have hB := base_ok I O.h3 O.hl O.hm
  simp only [trivB, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Nat.beq_eq] at hw
  obtain ⟨⟨f3, hlt⟩, hw⟩ := hw
  have fixD : ∀ d ∈ Subgroup.closure {b, c}, ac (((1 : G) : G ⧸ Subgroup.closure {b, c})) d = ((1 : G) : G ⧸ Subgroup.closure {b, c}) := fun d hd => by
    rw [ac, Pts.smul_mk, mul_one]; exact QuotientGroup.eq.2 (by simpa using hd)
  obtain ⟨V, h0, H⟩ := hA.spec I.a2 I.b2 I.c2 (fun w hw => (List.mem_append.1 hw).elim (hB w) (hR w)) (((1 : G) : G ⧸ Subgroup.closure {b, c})) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact fixD _ (by simpa [ev_cons] using Subgroup.subset_closure (show b ∈ ({b, c} : Set G) by simp))
    · exact fixD _ (by simpa [ev_cons] using Subgroup.subset_closure (show c ∈ ({b, c} : Set G) by simp)))
  have l0 : ∀ g ∈ [0], g < 3 := by simp
  have e1 := H.follow hA hlt f3
  have e2 := H.follow hA hlt (hA.follow_lt l0 f3)
  have e3 := H.follow hA l0 f3
  rw [hw.1, h0, ac, Pts.smul_mk, mul_one] at e1
  rw [hw.2, e3, h0, ac, ac, Pts.smul_mk, Pts.smul_mk, mul_one] at e2
  have e1 := QuotientGroup.eq.1 e1
  have e2 := QuotientGroup.eq.1 e2
  rw [inv_one, one_mul] at e1
  have e1 := inv_mem_iff.1 e1
  have ia := inv_eq_of_mul_eq_one_left I.a2
  rw [show ev a b c [0] = a by simp [ev_cons], ia, ia] at e2
  have e2 := inv_mem_iff.2 e2
  rw [mul_inv_rev, mul_inv_rev, inv_inv, ia] at e2
  exact O.free _ e1 e2

/-- the word that says that the letter `x` fixes (`s = true`) or inverts `z` -/
def conW (z : List ℕ) (x : ℕ) (s : Bool) : List ℕ := x :: (z ++ x :: bif s then z.reverse else z)

/-- as `normal_cert`, with a short word `z` for the inverse element -/
theorem normal_cert_short (O : OkS a b c 7 7) (hgen : Subgroup.closure {a, b, c} = ⊤) {w z : List ℕ}
    (h0 : ∃ s, ev a b c (conW z 0 s) = 1) (h1 : ∃ s, ev a b c (conW z 1 s) = 1) (h2 : ∃ s, ev a b c (conW z 2 s) = 1)
    (hz : ev a b c (w ++ z) = 1) : (Subgroup.zpowers (ev a b c w)).Normal := by
  have I := O.I
  rw [ev_append] at hz
  rw [eq_inv_of_mul_eq_one_left hz, Subgroup.zpowers_inv]
  have key : ∀ x < 3, (∃ s, ev a b c (conW z x s) = 1) → let3 a b c x * ev a b c z * let3 a b c x * ev a b c z = 1 ∨
      let3 a b c x * ev a b c z * let3 a b c x = ev a b c z := by
    rintro x - ⟨s, h1⟩
    cases s
    · left
      simpa [conW, ev_cons, ev_append, mul_assoc] using h1
    · right
      simp only [conW, show ∀ x y : List ℕ, (bif true then x else y) = x from fun _ _ => rfl, ev_cons, ev_append, OrderFive.ev_rev I] at h1
      rw [← mul_assoc, ← mul_assoc] at h1
      exact mul_inv_eq_one.1 h1
  refine normal_of_conj hgen ?_
  rintro x (rfl | rfl | rfl)
  · exact ⟨I.a2, key 0 (by norm_num) h0⟩
  · exact ⟨I.b2, key 1 (by norm_num) h1⟩
  · exact ⟨I.c2, key 2 (by norm_num) h2⟩

/-- as `quot_side`, where all certificates use a short word `z` for the inverse of the closed walk -/
theorem quot_side_short {A : OrderFive.Data} (O : OkS a b c 7 7) (O' : OkS b a c 7 7) (L : Loop a b c χ) {R : List (List ℕ)} {z xs S reps : List ℕ}
    (h0 : ∃ s, ev a b c (conW z 0 s) = 1) (h1 : ∃ s, ev a b c (conW z 1 s) = 1) (h2 : ∃ s, ev a b c (conW z 2 s) = 1)
    (hz : ev a b c (wL xs ++ z) = 1) {cs : List ED} (hov : bcL (R ++ [z]) ovA cs = true)
    (hA : A.Ok (base 7 7 ++ (R ++ [z])) [[1], [2]]) (F : finL A xs S reps = true) (hw : closeB A xs = true)
    (hC : ∃ cs, runL 7 7 (R ++ [z]) (((repW reps).filter (okP [])).map fun w => [w]) cs = true) (hR : ∀ w ∈ R, ev a b c w = 1) :
    HC a b c := by
  have f1 : ∀ x ∈ xs, x = 1 ∨ x = 2 := by
    have F' := F
    simp only [finL, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Nat.beq_eq] at F'
    exact F'.1.1
  refine normal_hamilton O O' L f1 (normal_cert_short O L.gen h0 h1 h2 hz) fun {H} _ _ a' b' c' χ' Q hev hw1 D hD _ => ?_
  have hz1 : ev a' b' c' z = 1 := by
    have h := hev _ hz
    rwa [ev_append, hw1, one_mul] at h
  have hR' := rel_snoc (fun v hv => hev v (hR v hv)) hz1
  have O1 : OkS a' b' c' 7 7 := ⟨⟨Q.I, Q.h3, Q.hl, Q.hm, free_of_cert Q.I Q.X Q.h3 Q.hl Q.hm hR' hov⟩, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  rcases fin_loop O1 Q.X Q.gen hD hA F hw hC hR' with h | ⟨x, hx, -⟩
  exacts [h, absurd hx (by simp)]

end OrderFiveSeven

#print axioms OrderFiveSeven.quot_side_short
