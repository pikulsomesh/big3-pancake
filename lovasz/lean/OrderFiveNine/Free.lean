import OrderFiveNine.Cases

/-! If `⟨b, c⟩ ∩ a⟨b, c⟩a = 1`, and no word `b x b y` with `x, y ∈ ⟨a, c⟩` is 1, then `⟨a, c⟩ ∩ b⟨a, c⟩b = 1`. -/

namespace OrderFiveNine

universe u

open OrderSix PathTheorem HardCase

/-- the words `b x b y` for elements `x, y` of `⟨a, c⟩` with numbers `i ≤ j` -/
def listU (l : ℕ) : List (List ℕ) :=
  (List.range' 1 (2 * l - 1)).flatMap fun i => ((List.range' 1 (2 * l - 1)).filter fun j => Nat.ble i j && (i + j) % 2 == 0).map fun j => ow i j

variable {G : Type u} [Group G] {a b c : G} {l m : ℕ}

theorem okS_of (O : Ok a b c l m) (nm : l = 5 ∧ m = 9 ∨ l = 9 ∧ m = 5) {χ : G →* ℤˣ} (X : Odd3 χ a b c)
    (hc : ∃ cs, runL l m [] ((listU l).map fun w => [w]) cs = true) : OkS a b c l m := by
  have I' := swap_invs O.I
  have hl0 : 0 < l := by rcases nm with h | h <;> omega
  refine ⟨O, nm, ?_⟩
  -- the words of the list
  have key : ∀ i j, 0 < i → i ≤ j → j < 2 * l → (i + j) % 2 = 0 → ev a b c (ow i j) = 1 → False := by
    intro i j hi hij hj h2 h1
    refine runL_spec O hc (by simp) (w := [ow i j]) (List.mem_map_of_mem ?_) (by simpa using h1)
    simp only [listU, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range'_1]
    exact ⟨i, by omega, j, ⟨by omega, by simp [hij, h2]⟩, rfl⟩
  intro x hx hy
  by_contra h1
  obtain ⟨i, hi, rfl⟩ := exists_dw I' (by rw [O.hl]; exact hl0) hx
  obtain ⟨j, hj, h2⟩ := exists_dw I' (by rw [O.hl]; exact hl0) (Subgroup.inv_mem _ hy)
  rw [O.hl] at hi hj
  have h0 : ev b a c (dw 0) = 1 := by simp [ev_dw]
  have es : ∀ x, ev a b c (ew x) = ev b a c (dw x) := fun x => by rw [ev_ew, ev_dw]
  have X' : Odd3 χ b a c := ⟨X.xb, X.xa, X.xc⟩
  have hrel : ev a b c (ow i j) = 1 := by
    rw [ow, ev_cons, ev_append, ev_cons, es, es, h2]
    simp only [let1]
    group
  have hrel' : ev a b c (ow j i) = 1 := by
    have e : ev a b c (ow j i) = (b * ev b a c (dw i))⁻¹ * ev a b c (ow i j) * (b * ev b a c (dw i)) := by
      simp only [ow, ev_cons, ev_append, es, let1]; group
    rw [e, hrel]; group
  have i0 : 0 < i := Nat.pos_of_ne_zero (by rintro rfl; exact h1 h0)
  have j0 : 0 < j := by
    refine Nat.pos_of_ne_zero ?_
    rintro rfl
    refine h1 ?_
    rw [h0, eq_comm, inv_eq_one] at h2
    have e : ev b a c (dw i) = b⁻¹ * (b * ev b a c (dw i) * b) * b⁻¹ := by group
    rw [e, h2, mul_one, inv_eq_of_mul_eq_one_left O.I.b2, O.I.b2]
  have hp : (i + j) % 2 = 0 := by
    have := congrArg χ hrel
    rw [ow, ev_cons, ev_append, ev_cons, es, es] at this
    simp only [let1, map_mul, X.xb, X'.dw, map_one] at this
    apply neg_pow_even
    rw [pow_add]
    simpa using this
  rcases Nat.le_total i j with h | h
  · exact key i j i0 h hj hp hrel
  · exact key j i j0 h hi (by omega) hrel'

end OrderFiveNine
