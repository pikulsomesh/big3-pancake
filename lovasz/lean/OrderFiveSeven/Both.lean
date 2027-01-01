import OrderFiveSeven.Links
import OrderFiveSeven.Data.Places57
import OrderFiveSeven.Data.Places75

/-! The case that a bad word is a power of `abac` (sections 7 and 8 of `ORDER57.md`): the lists of relations. If a bad
word holds for `a, b, c`, then `⟨a, c⟩ ∩ b⟨a, c⟩b = 1`, and `a` and `b` can be exchanged. -/

namespace OrderFiveSeven

universe u

open OrderSix PathTheorem HardCase
open OrderFive (aif tpow invRel invRel_spec ev_rev commW)

/-! ### The lists -/

/-- the words `b x b y` for elements `x, y` of `⟨a, c⟩` with numbers `i ≤ j` -/
def listU (l : ℕ) : List (List ℕ) :=
  (List.range' 1 (2 * l - 1)).flatMap fun i => ((List.range' 1 (2 * l - 1)).filter fun j => Nat.ble i j && (i + j) % 2 == 0).map fun j => ow i j

/-- the words of `P` with the given numbers -/
def wordsOf (P : List (List ℕ)) (js : List ℕ) : List (List ℕ) := js.map fun j => P.getD j []

/-- the bad words for |ac| = 5, |bc| = 7 -/
def bad57 : List (List ℕ) := (List.range 7).map fun i => [i]
/-- the bad words for |ac| = 7, |bc| = 5; the words 9 and 10 are bad if both hold -/
def bad75 : List (List ℕ) := (List.range 8).map (fun i => [i]) ++ [[9, 10]]

/-- all numbers of `words57` but one -/
def others (i : ℕ) : List ℕ := (List.range 12).filter fun j => !Nat.beq j i

/-- exchange `a` and `b` -/
def swapW (w : List ℕ) : List ℕ := w.map fun g => bif Nat.beq g 0 then 1 else bif Nat.beq g 1 then 0 else g

/-- the words `js` of `words57` and the words `is` of `words75`, the latter for `b, a, c` -/
def allW (js is : List ℕ) : List (List ℕ) := wordsOf words57 js ++ (wordsOf words75 is).map swapW

/-- the relations if all these words are powers of `abac` -/
def crossR (js is : List ℕ) : List (List ℕ) := (allW js is).flatMap tRel ++ commsW (allW js is)

section
variable {G : Type u} [Group G] {a b c : G} {l m : ℕ}

lemma ev_swapW (w : List ℕ) : ev a b c (swapW w) = ev b a c w := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [swapW, List.map_cons, ev_cons, ev_cons, ← swapW, ih]
    congr 1
    rcases g with _ | _ | g <;> rfl

/-- several words hold -/
def HoldsL (P : List (List ℕ)) (a b c : G) (js : List ℕ) : Prop := ∀ j ∈ js, Holds P a b c j

lemma swap_invs' (I : TheoremD.Invs a b c) : TheoremD.Invs b a c :=
  ⟨I.b2, I.a2, I.c2, I.b1, I.a1, I.c1, I.ab.symm, I.bc, I.ac⟩

/-- If the relations `R` hold, and none of the words of `listU` can hold with them, then `a` and `b` can be exchanged. -/
theorem swap_of (O : OkS a b c l m) {χ : G →* ℤˣ} (X : Odd3 χ a b c) {R : List (List ℕ)} (hR : ∀ v ∈ R, ev a b c v = 1)
    (hc : ∃ cs, runL l m R ((listU l).map fun w => [w]) cs = true) : OkS b a c m l := by
  have I' := swap_invs' O.I
  have h3 : (b * a) ^ 3 = 1 := by
    have : (b * a) ^ 3 = ((a * b) ^ 3)⁻¹ := by
      rw [← inv_pow, mul_inv_rev, inv_eq_of_mul_eq_one_left O.I.a2, inv_eq_of_mul_eq_one_left O.I.b2]
    rw [this, O.h3, inv_one]
  have hl0 : 0 < l := by rcases O.l57 with h | h <;> omega
  refine ⟨⟨I', h3, O.hm, O.hl, ?_⟩, nm_swap O.nm⟩
  -- the words of the list
  have key : ∀ i j, 0 < i → i ≤ j → j < 2 * l → (i + j) % 2 = 0 → ev a b c (ow i j) = 1 → False := by
    intro i j hi hij hj h2 h1
    refine runL_spec O.toOk hc hR (w := [ow i j]) (List.mem_map_of_mem ?_) (by simpa using h1)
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

/-- If a bad word is a power of `abac`, then `a` and `b` can be exchanged. -/
theorem swap (O : OkS a b c l m) {χ : G →* ℤˣ} (X : Odd3 χ a b c) {P : List (List ℕ)} {js : List ℕ} (h : HoldsL P a b c js)
    (hc : ∃ cs, runL l m ((wordsOf P js).flatMap invRel) ((listU l).map fun w => [w]) cs = true) : OkS b a c m l := by
  have hR : ∀ v ∈ (wordsOf P js).flatMap invRel, ev a b c v = 1 := by
    intro v hv
    obtain ⟨w, hw, hv⟩ := List.mem_flatMap.1 hv
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hw
    exact invRel_spec O.I (h j hj).choose_spec v hv
  exact swap_of O X hR hc

lemma turn_swap (I : TheoremD.Invs a b c) (h3 : (a * b) ^ 3 = 1) : turn b a c = turn a b c := by
  have := PathTheorem.braid_of_pow I h3
  simp only [turn, this]

lemma allW_spec (O : OkS a b c l m) {js is : List ℕ} (h : HoldsL words57 a b c js) (h' : HoldsL words75 b a c is) :
    ∀ w ∈ allW js is, ev a b c w ∈ Subgroup.zpowers (turn a b c) := by
  have e := turn_swap O.I O.h3
  intro w hw
  rcases List.mem_append.1 hw with hw | hw
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hw
    obtain ⟨n, hn⟩ := h j hj
    rw [hn]; exact Subgroup.zpow_mem_zpowers _ _
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hv
    obtain ⟨n, hn⟩ := h' j hj
    rw [ev_swapW, hn, e]; exact Subgroup.zpow_mem_zpowers _ _

/-- the relations of the words hold -/
lemma crossR_spec (O : OkS a b c l m) {js is : List ℕ} (h : HoldsL words57 a b c js) (h' : HoldsL words75 b a c is) :
    ∀ v ∈ crossR js is, ev a b c v = 1 := by
  have hQ := allW_spec O h h'
  intro v hv
  rcases List.mem_append.1 hv with hv | hv
  · obtain ⟨w, hw, hv⟩ := List.mem_flatMap.1 hv
    exact ev_mem_T O.I hQ hw v hv
  · exact commsW_spec O.I hQ v hv
end

end OrderFiveSeven
