import OrderFiveSeven.SixHam
import OrderFiveSeven.Checked.FamilyTwo0
import OrderFiveSeven.Checked.FamilyTwo1
import OrderFiveSeven.Checked.FamilyTwo2
import OrderFiveSeven.Checked.FamilyTwo3

/-! The second family: 16 of the reasons make the powers of `(babcbc)²` a normal subgroup. Then Theorem S for `b, a, c` gives a
Hamilton cycle. -/

namespace OrderFiveSeven

universe u

open HardCase OrderSix PathTheorem
open OrderFive (HC)

theorem famTwo_two {R : Reason} (hR : R ∈ famTwo) : TwoOk R := by
  simp only [famTwo, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [famTwo_0, famTwo_1, famTwo_2, famTwo_3, famTwo_4, famTwo_5, famTwo_6, famTwo_7, famTwo_8, famTwo_9, famTwo_10, famTwo_11,
    famTwo_12, famTwo_13, famTwo_14, famTwo_15]

variable {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G} {χ : G →* ℤˣ}

/-- a subgroup of powers is normal if the generators invert its generator -/
lemma normal_of_inv {w : G} (hgen : Subgroup.closure {a, b, c} = ⊤) (h : ∀ x ∈ ({a, b, c} : Set G), x * x = 1 ∧ x * w * x * w = 1) :
    (Subgroup.zpowers w).Normal := by
  have key : ∀ x ∈ ({a, b, c} : Set G), ∀ n ∈ Subgroup.zpowers w, x * n * x⁻¹ ∈ Subgroup.zpowers w := by
    intro x hx n hn
    obtain ⟨h1, h2⟩ := h x hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hn
    have h3 : x * w * x⁻¹ = w⁻¹ := by
      rw [inv_eq_of_mul_eq_one_left h1]; exact eq_inv_of_mul_eq_one_left h2
    rw [← conj_zpow, h3]
    exact Subgroup.zpow_mem _ (inv_mem (Subgroup.mem_zpowers w)) k
  refine ⟨fun n hn g => ?_⟩
  have hg : g ∈ Subgroup.closure {a, b, c} := by rw [hgen]; trivial
  induction hg using Subgroup.closure_induction_left with
  | one => simpa using hn
  | mul_left x hx y _ ih =>
    have := key x hx _ ih
    rwa [show x * (y * n * y⁻¹) * x⁻¹ = x * y * n * (x * y)⁻¹ by group] at this
  | inv_mul_cancel x hx y _ ih =>
    rw [inv_eq_of_mul_eq_one_left (h x hx).1]
    have := key x hx _ ih
    rwa [show x * (y * n * y⁻¹) * x⁻¹ = x * y * n * (x * y)⁻¹ by group] at this

theorem famTwo_ok (O : OkS a b c 7 7) (L : Loop a b c χ) (hgen : Subgroup.closure {a, b, c} = ⊤) {R : Reason} (hR : R ∈ famTwo)
    (h : R.Holds a b c) : HC a b c := by
  have T := famTwo_two hR
  have I := O.I
  have X : Odd3 χ a b c := ⟨L.xa, L.xb, L.xc⟩
  have O' : OkS b a c 7 7 := swap_of O X h T.u
  obtain ⟨L', hgen'⟩ := loop_swap O O' L hgen
  have e : ∀ x < 3, (∃ C : ED, C.ok 7 7 R.rels (invTwo x) = true) →
      let3 a b c x * ev b a c sixW * let3 a b c x * ev b a c sixW = 1 := by
    intro x _ ⟨C, hC⟩
    have h1 := big_elem O.toOk hC h
    rw [← ev_swapW]
    rw [invTwo, ev_cons, ev_append, ev_cons] at h1
    rw [mul_assoc, mul_assoc]; exact h1
  refine hc_swap (six_hamilton O' O L' (normal_of_inv hgen' ?_))
  rintro x (rfl | rfl | rfl)
  · exact ⟨I.b2, e 1 (by norm_num) T.xb⟩
  · exact ⟨I.a2, e 0 (by norm_num) T.xa⟩
  · exact ⟨I.c2, e 2 (by norm_num) T.xc⟩

end OrderFiveSeven

#print axioms OrderFiveSeven.famTwo_ok
