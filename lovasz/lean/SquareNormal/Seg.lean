import SquareNormal.Family
import HexWords.Visits

/-! Hamilton cycles written as a word, in pieces. Let `s` be an element of the group, in the applications
`s = (a * b) ^ 2`. A piece leads from `g` to `s ^ e * h`. When pieces are put together the exponents `e` are added,
so every piece can start at a simple element without a power of `s`. A closed word that meets every coset of the
powers of `s`, with a total exponent prime to the order of `s`, gives a Hamilton cycle. -/

set_option linter.unusedSectionVars false

namespace SquareNormal
open HexWords (visits visits_append mem_visits visits_replicate ham_of_word visits_cons visits_nil)
open scoped Classical

universe u
variable {G : Type u} [Group G]

/-- A word with `n` letters `a, b, c` leads from `g` to `s ^ e * h` and passes a translate, by a power of `s`, of
each element of `V`. -/
def Seg (a b c s : G) (V : Set G) (g : G) (e : ℤ) (h : G) (n : ℕ) : Prop :=
  ∃ L : List G, (∀ x ∈ L, x = a ∨ x = b ∨ x = c) ∧ L.length = n ∧ g * L.prod = s ^ e * h ∧
    ∀ v ∈ V, ∃ l : ℤ, s ^ l * v ∈ visits g L

lemma visits_left {g u : G} (x : G) {L : List G} (h : u ∈ visits g L) : x * u ∈ visits (x * g) L := by
  obtain ⟨i, hi, rfl⟩ := mem_visits.1 h
  exact mem_visits.2 ⟨i, hi, by rw [mul_assoc]⟩

namespace Seg
variable {a b c s : G}

lemma trans {V V' : Set G} {g h k : G} {e e' : ℤ} {n n' : ℕ} (A : Seg a b c s V g e h n)
    (B : Seg a b c s V' h e' k n') : Seg a b c s (V ∪ V') g (e + e') k (n + n') := by
  obtain ⟨L, h1, h2, h3, h4⟩ := A
  obtain ⟨M, k1, k2, k3, k4⟩ := B
  refine ⟨L ++ M, ?_, by rw [List.length_append, h2, k2], ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h1 x hx
    · exact k1 x hx
  · rw [List.prod_append, ← mul_assoc, h3, mul_assoc, k3, ← mul_assoc, ← zpow_add]
  · rintro v (hv | hv)
    · obtain ⟨l, hl⟩ := h4 v hv
      exact ⟨l, by rw [visits_append]; exact Or.inl hl⟩
    · obtain ⟨l, hl⟩ := k4 v hv
      refine ⟨e + l, ?_⟩
      rw [visits_append, h3, zpow_add, mul_assoc]
      exact Or.inr (visits_left _ hl)

/-- The same piece with another name for its end. -/
lemma tail {V : Set G} {g h k : G} {e : ℤ} {n : ℕ} (A : Seg a b c s V g e h n) (e' : ℤ) (hk : h = s ^ e' * k) :
    Seg a b c s V g (e + e') k n := by
  obtain ⟨L, h1, h2, h3, h4⟩ := A
  exact ⟨L, h1, h2, by rw [h3, hk, ← mul_assoc, ← zpow_add], h4⟩

lemma letter {x : G} (hx : x = a ∨ x = b ∨ x = c) (g : G) : Seg a b c s {g} g 0 (g * x) 1 := by
  refine ⟨[x], ?_, rfl, ?_, ?_⟩
  · intro y hy; rw [List.mem_singleton.1 hy]; exact hx
  · rw [List.prod_singleton, zpow_zero, one_mul]
  · rintro v rfl
    exact ⟨0, by rw [zpow_zero, one_mul, visits_cons]; exact Or.inl rfl⟩

lemma nil (g : G) : Seg a b c s ∅ g 0 g 0 :=
  ⟨[], by simp, rfl, by simp, by simp⟩

lemma mono {V V' : Set G} {g h : G} {e : ℤ} {n : ℕ} (A : Seg a b c s V g e h n) (hV : V' ⊆ V) :
    Seg a b c s V' g e h n := by
  obtain ⟨L, h1, h2, h3, h4⟩ := A
  exact ⟨L, h1, h2, h3, fun v hv => h4 v (hV hv)⟩

/-- The letters `x, y, x, y, …`. -/
lemma alt {x y : G} (hx : x = a ∨ x = b ∨ x = c) (hy : y = a ∨ y = b ∨ y = c) (g : G) (m : ℕ) :
    Seg a b c s {v | ∃ i : ℕ, i < m ∧ (v = g * (x * y) ^ i ∨ v = g * (x * y) ^ i * x)} g 0 (g * (x * y) ^ m)
      (2 * m) := by
  induction m with
  | zero =>
    rw [pow_zero, mul_one]
    exact (nil g).mono (by rintro v ⟨i, hi, -⟩; omega)
  | succ m ih =>
    have h1 := (ih.trans (letter hx (g * (x * y) ^ m))).trans (letter hy (g * (x * y) ^ m * x))
    have e : g * (x * y) ^ m * x * y = g * (x * y) ^ (m + 1) := by rw [pow_succ]; simp only [mul_assoc]
    rw [e, add_zero, add_zero, show 2 * m + 1 + 1 = 2 * (m + 1) by ring] at h1
    refine h1.mono ?_
    rintro v ⟨i, hi, h⟩
    by_cases him : i = m
    · subst him
      rcases h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · exact Or.inl (Or.inl ⟨i, by omega, h⟩)

/-- A closed piece that meets every coset gives a Hamilton cycle. -/
theorem ham [Fintype G] (a1 : a ≠ 1) (b1 : b ≠ 1) (c1 : c ≠ 1) {V : Set G} {g : G} {e : ℤ} {n : ℕ}
    (A : Seg a b c s V g e g n) (hn : n * orderOf s = Fintype.card G) (h3 : 3 ≤ Fintype.card G)
    (he : IsCoprime e (orderOf s : ℤ)) (hV : ∀ x : G, ∃ l : ℤ, ∃ v ∈ V, x = s ^ l * v) : Ham a b c := by
  obtain ⟨L, h1, h2, hL, h4⟩ := A
  have hk : 0 < orderOf s := orderOf_pos s
  have hp : L.prod = g⁻¹ * s ^ e * g := by rw [mul_assoc, ← hL, inv_mul_cancel_left]
  have hpz : ∀ r : ℕ, L.prod ^ r = g⁻¹ * s ^ (e * r) * g := by
    intro r
    have := (conj_zpow : (g⁻¹ * s ^ e * g⁻¹⁻¹) ^ (r : ℤ) = g⁻¹ * (s ^ e) ^ (r : ℤ) * g⁻¹⁻¹)
    rw [inv_inv] at this
    rw [hp, ← zpow_natCast, this, ← zpow_mul]
  refine ham_of_word ({a, b, c} : Set G) ?_ (List.replicate (orderOf s) L).flatten ?_ ?_ h3 ?_ ?_
  · rintro (h | h | h)
    · exact a1 h.symm
    · exact b1 h.symm
    · exact c1 h.symm
  · intro x hx
    obtain ⟨M, hM, hx⟩ := List.mem_flatten.1 hx
    rw [List.eq_of_mem_replicate hM] at hx
    exact h1 x hx
  · rw [← hn, ← h2]; simp [mul_comm]
  · rw [List.prod_flatten, List.map_replicate, List.prod_replicate, hpz, mul_comm e, zpow_mul, zpow_natCast,
      pow_orderOf_eq_one, one_zpow, mul_one, inv_mul_cancel]
  · intro u
    obtain ⟨l, v, hv, hx⟩ := hV (g * u)
    obtain ⟨l', hl'⟩ := h4 v hv
    obtain ⟨i, hi, hiv⟩ := mem_visits.1 hl'
    obtain ⟨x, y, hxy⟩ := he
    have hk' : (0 : ℤ) < orderOf s := by exact_mod_cast hk
    obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = ((l - l') * x) % orderOf s :=
      ⟨(((l - l') * x) % orderOf s).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ hk'.ne')⟩
    have hrk : r < orderOf s := by
      have := Int.emod_lt_of_pos ((l - l') * x) hk'
      omega
    have hsr : s ^ (e * r) = s ^ (l - l') := by
      rw [← mul_inv_eq_one, ← zpow_neg, ← zpow_add]
      refine orderOf_dvd_iff_zpow_eq_one.1 ?_
      have h5 := Int.emod_add_mul_ediv ((l - l') * x) (orderOf s)
      refine ⟨-(e * ((l - l') * x / orderOf s)) - (l - l') * y, ?_⟩
      rw [hr]
      linear_combination e * h5 + (l - l') * hxy
    have hu : u = L.prod ^ r * (L.take i).prod := by
      have e1 : v = s ^ (-l') * (g * (L.take i).prod) := by
        rw [← hiv, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
      rw [hpz, hsr, sub_eq_add_neg, zpow_add]
      calc u = g⁻¹ * (g * u) := by rw [inv_mul_cancel_left]
        _ = _ := by rw [hx, e1]; simp only [mul_assoc]
    refine visits_replicate hrk ?_
    rw [one_mul]
    exact mem_visits.2 ⟨i, hi, hu⟩

end Seg
end SquareNormal
