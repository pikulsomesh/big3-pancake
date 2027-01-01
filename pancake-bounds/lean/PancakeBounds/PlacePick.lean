import PancakeBounds.PlaceStart
import PancakeBounds.BurntPick

/-!
# Choosing places

Two pancakes are near each other if their numbers differ by at most one or if at most `m` pancakes are between them in the
input. If a fixed share of the pancakes has a place nearby, then a fixed share of these places can be used together:
`places_bound`.
-/

namespace Pancake.FT
open Pancake.Rows
namespace Pos
variable {t : ℕ}

/-- next to each other in the target, or at most `m` steps apart in the input -/
def near (m : ℕ) (pos : Pos t) (a b : Lt t) : Prop :=
  ((goal t a : ℕ) ≤ goal t b + 1 ∧ (goal t b : ℕ) ≤ goal t a + 1) ∨ ((pos a : ℕ) ≤ pos b + m ∧ (pos b : ℕ) ≤ pos a + m)
/-- at most `d` such steps apart -/
def Ball (m : ℕ) (pos : Pos t) : ℕ → Lt t → Lt t → Prop
  | 0, a, b => a = b
  | d + 1, a, b => ∃ c, Ball m pos d a c ∧ near m pos c b

variable {m : ℕ} {pos : Pos t}
theorem near.symm {a b : Lt t} (h : near m pos a b) : near m pos b a := h.imp And.symm And.symm
theorem near.refl (a : Lt t) : near m pos a a := .inl ⟨Nat.le_succ _, Nat.le_succ _⟩
theorem Ball.succ {d : ℕ} {a b : Lt t} (h : Ball m pos d a b) : Ball m pos (d + 1) a b := ⟨b, h, near.refl b⟩
theorem Ball.mono {d e : ℕ} {a b : Lt t} (h : Ball m pos d a b) (hd : d ≤ e) : Ball m pos e a b := by
  induction hd with
  | refl => exact h
  | step _ ih => exact ih.succ
theorem Ball.trans {d : ℕ} {a b : Lt t} (h : Ball m pos d a b) : ∀ {e : ℕ} {c : Lt t}, Ball m pos e b c → Ball m pos (d + e) a c
  | 0, _, h' => by cases h'; exact h
  | _ + 1, _, ⟨_, h1, h2⟩ => ⟨_, h.trans h1, h2⟩
theorem near.ball {a b : Lt t} (h : near m pos a b) : Ball m pos 1 a b := ⟨a, rfl, h⟩
theorem Ball.symm : ∀ {d : ℕ} {a b : Lt t}, Ball m pos d a b → Ball m pos d b a
  | 0, _, _, h => Eq.symm h
  | d + 1, _, _, ⟨_, h1, h2⟩ => by rw [Nat.add_comm]; exact h2.symm.ball.trans h1.symm

open Classical in
theorem card_near (a : Lt t) : (Finset.univ.filter (near m pos a)).card ≤ 2 * m + 4 := by
  have h1 : (Finset.univ.filter fun b : Lt t => (goal t b : ℕ) ∈ Finset.Icc ((goal t a : ℕ) - 1) (goal t a + 1)).card ≤ 3 := by
    refine (Finset.card_le_card_of_injOn (fun b => (goal t b : ℕ)) (fun b hb => (Finset.mem_filter.1 hb).2)
      (fun b _ b' _ h => (goal t).injective (Fin.ext h))).trans ?_
    rw [Nat.card_Icc]; omega
  have h2 : (Finset.univ.filter fun b : Lt t => (pos b : ℕ) ∈ Finset.Icc ((pos a : ℕ) - m) (pos a + m)).card ≤ 2 * m + 1 := by
    refine (Finset.card_le_card_of_injOn (fun b => (pos b : ℕ)) (fun b hb => (Finset.mem_filter.1 hb).2)
      (fun b _ b' _ h => pos.injective (Fin.ext h))).trans ?_
    rw [Nat.card_Icc]; omega
  have h3 : Finset.univ.filter (near m pos a) ⊆
      (Finset.univ.filter fun b : Lt t => (goal t b : ℕ) ∈ Finset.Icc ((goal t a : ℕ) - 1) (goal t a + 1)) ∪
      Finset.univ.filter fun b : Lt t => (pos b : ℕ) ∈ Finset.Icc ((pos a : ℕ) - m) (pos a + m) := by
    intro b hb
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc] at hb ⊢
    rcases hb with h | h
    · left; omega
    · right; omega
  have := (Finset.card_le_card h3).trans (Finset.card_union_le _ _)
  omega

open Classical in
theorem card_ball (a : Lt t) : ∀ d : ℕ, (Finset.univ.filter (Ball m pos d a)).card ≤ (2 * m + 4) ^ d
  | 0 => by
    have : Finset.univ.filter (Ball m pos 0 a) = {a} := by
      ext b; rw [Finset.mem_filter, Finset.mem_singleton]; exact ⟨fun h => h.2.symm, fun h => ⟨Finset.mem_univ _, h.symm⟩⟩
    rw [this]; simp
  | d + 1 => by
    have h1 : Finset.univ.filter (Ball m pos (d + 1) a) ⊆
        (Finset.univ.filter (Ball m pos d a)).biUnion fun c => Finset.univ.filter (near m pos c) := by
      intro b hb
      obtain ⟨c, h1, h2⟩ := (Finset.mem_filter.1 hb).2
      exact Finset.mem_biUnion.2 ⟨c, by simpa using h1, by simpa using h2⟩
    refine (Finset.card_le_card h1).trans ((Finset.card_biUnion_le_card_mul _ _ _ fun c _ => card_near c).trans ?_)
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (card_ball a d)

open Classical in
/-- a large part of a set where no two elements are near each other -/
theorem exists_apart (C : Finset (Lt t)) (d : ℕ) : ∃ S ⊆ C, (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ Ball m pos d a b) ∧
    C.card ≤ S.card * (2 * m + 4) ^ d := by
  obtain ⟨S, h1, h2, h3⟩ := Burnt.exists_greedy C (fun a => (pos a : ℕ)) (Ball m pos d)
  refine ⟨S, h1, fun a ha b hb hne h => ?_, ?_⟩
  · have : (pos a : ℕ) ≠ pos b := fun h => hne (pos.injective (Fin.ext h))
    rcases lt_or_gt_of_ne this with h4 | h4
    · exact h2 a ha b hb h4 h
    · exact h2 b hb a ha h4 h.symm
  · have h4 : C ⊆ S.biUnion fun a => Finset.univ.filter (Ball m pos d a) := by
      intro r hr
      rcases h3 r hr with h | ⟨s, hs, -, h⟩
      · exact Finset.mem_biUnion.2 ⟨r, h, by simpa using (show Ball m pos 0 r r from rfl).mono (Nat.zero_le d)⟩
      · exact Finset.mem_biUnion.2 ⟨s, hs, by simpa using h⟩
    exact (Finset.card_le_card h4).trans (Finset.card_biUnion_le_card_mul _ _ _ fun a _ => card_ball a d)

/-- the triples near a wall -/
def Bad (K : ℕ) (pos : Pos t) (i : Fin t) : Prop := K ∣ (i : ℕ) ∨ ∃ k, Wall K pos (i, k)

open Classical in
theorem card_bad {K : ℕ} (hK : 0 < K) : (Finset.univ.filter fun a : Lt t => Bad K pos a.1).card ≤ 15 * (t / K + 1) := by
  have h1 : (Finset.univ.filter (Bad K pos)).card ≤ 5 * (t / K + 1) := by
    have h2 := card_V (t := t) hK
    have h3 : {i | ∃ k, Wall K pos (i, k)}.ncard ≤ 4 * (t / K + 1) :=
      (card_rel (A := {i | ∃ k, Wall K pos (i, k)}) (B := {a | Wall K pos a}) (Set.toFinite _) (fun i (a : Lt t) => a.1 = i)
        (fun i ⟨k, h⟩ => ⟨(i, k), h, rfl⟩) fun a b i _ _ h h' => h.symm.trans h').trans (card_wall hK)
    have h4 := Set.ncard_union_le {i : Fin t | K ∣ (i : ℕ)} {i | ∃ k, Wall K pos (i, k)}
    have h5 : ((Finset.univ.filter (Bad K pos) : Finset (Fin t)) : Set (Fin t)) =
        {i : Fin t | K ∣ (i : ℕ)} ∪ {i | ∃ k, Wall K pos (i, k)} := by ext i; simp [Bad]
    rw [← Set.ncard_coe_finset, h5]; omega
  have h2 : Finset.univ.filter (fun a : Lt t => Bad K pos a.1) = Finset.univ.filter (Bad K pos) ×ˢ (Finset.univ : Finset (Fin 3)) := by
    ext ⟨i, k⟩; simp
  rw [h2, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  omega

/-- **Places for a fixed share of the pancakes give a bound below `4 t`.** -/
theorem places_bound (h : Joining) (m d B : ℕ) (η : ℚ) (hη : 0 < η) : ∃ K₀ : ℕ, ∀ K, K₀ ≤ K → 0 < K → ∃ n₀ : ℕ, ∀ t, n₀ ≤ t →
    ∀ (pos : Pos t) (C : Finset (Lt t)), η * t ≤ C.card →
      (∀ c ∈ C, ∃ p : Place K m pos, {i | ∃ b, (i, b) ∈ p.g}.ncard + 1 ≤ p.g.ncard ∧
        (Long.lets p.rows).length + 4 * p.pre.length ≤ B ∧ ∀ a ∈ p.core, Ball m pos d c a) →
      ∃ N : ℕ, Reach N (List.ofFn pos.symm) (List.ofFn (goal t).symm) ∧
        (N : ℚ) ≤ (4 - η / (4 * (2 * m + 4) ^ (2 * d + 2))) * t := by
  classical
  obtain ⟨c', hc, h⟩ := Fam.bound h
  set M : ℕ := 2 * m + 4
  set D : ℚ := (M : ℚ) ^ (2 * d + 2)
  have hM : (1 : ℚ) ≤ M := by exact_mod_cast (by omega : 1 ≤ 2 * m + 4)
  have hD : 1 ≤ D := one_le_pow₀ hM
  have hD0 : 0 < D := by linarith
  obtain ⟨K₁, h⟩ := h B (η / (4 * D)) (by positivity)
  obtain ⟨K₂, hK₂⟩ := exists_nat_gt (15 * (M : ℚ) ^ d * 4 / η)
  refine ⟨max K₁ K₂, fun K hKK hK => ?_⟩
  obtain ⟨n₀, h⟩ := h K ((le_max_left _ _).trans hKK) hK
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt ((15 * (M : ℚ) ^ d / D + c') * (4 * D) / η)
  refine ⟨max n₀ n₁, fun t ht pos C hC hp => ?_⟩
  have hK0 : (0 : ℚ) < K := by exact_mod_cast hK
  -- the pancakes far from the walls
  let C₁ := C.filter fun c => ∀ a, Ball m pos d c a → ¬ Bad K pos a.1
  have hC₁ : C.card ≤ C₁.card + 15 * (t / K + 1) * M ^ d := by
    have h1 : C ⊆ C₁ ∪ (Finset.univ.filter fun a : Lt t => Bad K pos a.1).biUnion fun a => Finset.univ.filter (Ball m pos d a) := by
      intro c hc
      by_cases h1 : ∀ a, Ball m pos d c a → ¬ Bad K pos a.1
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hc, h1⟩)
      · push Not at h1
        obtain ⟨a, h1, h2⟩ := h1
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨a, by simpa using h2, by simpa using h1.symm⟩)
    refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    exact (Finset.card_biUnion_le_card_mul _ _ _ fun a _ => card_ball a d).trans (Nat.mul_le_mul_right _ (card_bad hK))
  obtain ⟨S, hS, hS1, hS2⟩ := exists_apart (m := m) (pos := pos) C₁ (2 * d + 2)
  have hSC : ∀ c ∈ S, c ∈ C := fun c hc => (Finset.mem_filter.1 (hS hc)).1
  choose! p hp1 hp2 hp3 using hp
  let F : Fam K m pos {c // c ∈ S} :=
    { p := fun c => p c.1 (hSC _ c.2)
      far := fun c c' hne a ha a' ha' => by
        by_contra hc
        refine hS1 c.1 c.2 c'.1 c'.2 (fun e => hne (Subtype.ext e)) ?_
        have h1 : near m pos a a' := .inr (by omega)
        exact (((hp3 _ (hSC _ c.2) a ha).trans h1.ball).trans (hp3 _ (hSC _ c'.2) a' ha').symm).mono (by omega)
      far' := fun c c' hne a ha a' ha' e => by
        refine hS1 c.1 c.2 c'.1 c'.2 (fun e => hne (Subtype.ext e)) ?_
        have hv : ∀ b : Lt t, b.1 = a.1 → near m pos b (a.1, 1) := fun b hb => by
          refine .inl ?_
          rw [goal_val, goal_val, hb]
          have := b.2.2
          simp; omega
        have h1 := hv a rfl
        have h2 := hv a' e.symm
        exact ((((hp3 _ (hSC _ c.2) a ha).trans h1.ball).trans h2.symm.ball).trans (hp3 _ (hSC _ c'.2) a' ha').symm).mono (by omega)
      clean := fun c a ha => by
        have h1 := (Finset.mem_filter.1 (hS c.2)).2 a (hp3 _ (hSC _ c.2) a ha)
        exact ⟨fun h => h1 (.inl (Nat.dvd_of_mod_eq_zero h)), fun k h => h1 (.inr ⟨k, h⟩)⟩ }
  have ht0 : n₀ ≤ t := (le_max_left _ _).trans ht
  obtain ⟨N, h1, h2⟩ := h t (by omega) pos m _ inferInstance F (fun c => hp1 _ (hSC _ c.2)) (fun c => hp2 _ (hSC _ c.2))
  refine ⟨N, h1, h2.trans ?_⟩
  have e1 : (Nat.card {c // c ∈ S} : ℚ) = S.card := by simp
  have ht1 : (n₁ : ℚ) ≤ t := by exact_mod_cast (le_max_right _ _).trans ht
  have hK3 : (K₂ : ℚ) ≤ K := by exact_mod_cast (le_max_right _ _).trans hKK
  have e2 : (C.card : ℚ) ≤ S.card * D + 15 * (t / K + 1) * M ^ d := by
    have : C.card ≤ S.card * M ^ (2 * d + 2) + 15 * (t / K + 1) * M ^ d := hC₁.trans (Nat.add_le_add_right hS2 _)
    have h3 : (C.card : ℚ) ≤ S.card * D + 15 * ((t / K : ℕ) + 1) * M ^ d := by
      have h6 : (C.card : ℚ) ≤ ((S.card * M ^ (2 * d + 2) + 15 * (t / K + 1) * M ^ d : ℕ) : ℚ) := Nat.cast_le.2 this
      push_cast at h6; exact h6
    have h4 : ((t / K : ℕ) : ℚ) ≤ t / K := Nat.cast_div_le
    have h5 : (0 : ℚ) < (M : ℚ) ^ d := by positivity
    nlinarith
  have e3 : 15 * (M : ℚ) ^ d * (t / K) ≤ η / 4 * t := by
    have h3 : 15 * (M : ℚ) ^ d * 4 / η < K := hK₂.trans_le hK3
    rw [div_lt_iff₀ hη] at h3
    rw [← mul_div_assoc, div_le_iff₀ hK0]
    have : (0 : ℚ) ≤ t := t.cast_nonneg
    nlinarith
  have e4 : (15 * (M : ℚ) ^ d / D + c') * (4 * D) ≤ η * t := by
    have h3 := hn₁.le.trans ht1
    rwa [div_le_iff₀ hη, mul_comm (t : ℚ)] at h3
  rw [e1]
  have e5 : 15 * (M : ℚ) ^ d / D * (4 * D) = 60 * M ^ d := by field_simp; ring
  rw [add_mul, e5] at e4
  have e6 : (S.card : ℚ) * D ≥ 3 / 4 * η * t - 15 * M ^ d := by
    have : 15 * ((t : ℚ) / K + 1) * M ^ d = 15 * M ^ d * (t / K) + 15 * M ^ d := by ring
    rw [this] at e2; linarith
  have e7 : ((2 * (m : ℚ) + 4)) = M := by simp [M]
  rw [e7]
  have e8 : η / (4 * D) * (4 * D) = η := by field_simp
  have e9 : (4 * (t : ℚ) - S.card + η / (4 * D) * t + c') * (4 * D) ≤ (4 - η / (4 * D)) * t * (4 * D) := by
    have h3 : (4 * (t : ℚ) - S.card + η / (4 * D) * t + c') * (4 * D) =
      16 * D * t - 4 * (S.card * D) + η / (4 * D) * (4 * D) * t + c' * (4 * D) := by ring
    have h4 : (4 - η / (4 * D)) * t * (4 * D) = 16 * D * t - η / (4 * D) * (4 * D) * t := by ring
    rw [h3, h4, e8]
    nlinarith
  exact le_of_mul_le_mul_right e9 (by positivity)
end Pos
end Pancake.FT
