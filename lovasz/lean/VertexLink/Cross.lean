import VertexLink.Cycle

/-! One cycle at a face and two hexagons that cross on it (`lovasz/VERTEX_LINK.md`, Lemma 4). Each of the two
hexagons has two of its three corners on the face and the third one at a point off the face. If the corners of the
two hexagons alternate on the face, then toggling the face and switching both hexagons leaves one cycle. -/

namespace VertexLink

open HardCase PathTheorem Rim
open TheoremD hiding Good Good.const Good.connected
open Classical

universe u

variable {G : Type u} [Group G]

/-- The hexagon of `row s₁` has its corners at the places `s₁, s₂` and at the point `row s₁·b·a`, that of `row s₃` at
`s₃, s₄` and at `row s₃·b·a`. The places alternate: `s₁ < s₃ < s₂ < s₄`. -/
structure Cross (a b c : G) (D : Subgroup G) (m j l s₁ s₂ s₃ s₄ : ℕ) : Prop
    extends Rim a b c D m j l where
  h13 : s₁ < s₃
  h32 : s₃ < s₂
  h24 : s₂ < s₄
  h41 : s₄ < s₁ + m * l
  e₁ : row a b c m s₁ * a = row a b c m s₂ * b
  e₂ : row a b c m s₃ * a = row a b c m s₄ * b
  mid : ∀ s, s = s₁ ∨ s = s₂ ∨ s = s₃ ∨ s = s₄ → 0 < s % m ∧ s % m + 1 < m
  off₁ : ∀ i : ℕ, ((c * a) ^ i)⁻¹ * (row a b c m s₁ * b * a) ∉ D
  off₂ : ∀ i : ℕ, ((c * a) ^ i)⁻¹ * (row a b c m s₃ * b * a) ∉ D
  ne : (row a b c m s₁ * b * a)⁻¹ * (row a b c m s₃ * b * a) ∉ D

namespace Rim
variable {a b c : G} {D : Subgroup G} {m j l : ℕ} (L : Rim a b c D m j l)
include L

lemma row_D (s : ℕ) : ((row a b c m s : G) : G ⧸ D) = ((c * a) ^ (s / m) : G) :=
  QuotientGroup.mk_mul_of_mem _ (L.ρD _)

/-- Different places have different flags. -/
lemma row_inj {s s' : ℕ} (h : row a b c m s = row a b c m s') : s % (m * l) = s' % (m * l) := by
  have hm : 0 < m := by have := L.jm; omega
  obtain ⟨h1, h2⟩ := L.face_inj (L.ρD _) (L.ρD _) h
  have h3 := L.ρ_inj (Nat.mod_lt _ hm) (Nat.mod_lt _ hm) h2
  rw [Nat.mod_mul, Nat.mod_mul, h1, h3]

lemma row_ne (s s' : ℕ) : row a b c m s ≠ row a b c m s' * b := fun h => by
  unfold row at h
  rw [mul_assoc] at h
  exact L.ρ_ne _ _ (L.face_inj (L.ρD _) (D.mul_mem (L.ρD _) L.bD) h).2

lemma row_not_face {s : ℕ} (h0 : 0 < s % m) (h1 : s % m + 1 < m) :
    ¬ Face a c (row a b c m s) ∧ ¬ Face a c (row a b c m s * b) := by
  unfold row
  rw [mul_assoc, L.face_iff _ (L.ρD _), L.face_iff _ (D.mul_mem (L.ρD _) L.bD)]
  refine ⟨?_, ?_⟩ <;> rintro (h2 | h2)
  · have := L.ρ_inj (k := s % m) (k' := 0) (by omega) (by omega) (by rw [h2, pow_zero]); omega
  · exact L.ρ_ne _ (m - 1) (h2.trans L.c_eq)
  · exact L.ρ_ne 0 (s % m) (by rw [h2, pow_zero])
  · have := L.ρ_inj (k := s % m) (k' := m - 1) (by omega) (by omega)
      (mul_right_cancel (h2.trans L.c_eq)); omega

lemma row_per (s : ℕ) : row a b c m (s + m * l) = row a b c m s := by
  have hm : 0 < m := by have := L.jm; omega
  unfold row
  rw [Nat.add_mul_div_left _ _ hm, Nat.add_mul_mod_self_left, pow_add, L.pow, mul_one]

/-- Every flag at a point of the face has a place in one full turn. -/
lemma place (s₀ i : ℕ) {d : G} (hd : d ∈ D) : ∃ s, s₀ ≤ s ∧ s < s₀ + m * l ∧
    ((c * a) ^ i * d = row a b c m s ∨ (c * a) ^ i * d = row a b c m s * b) := by
  have hm : 0 < m := by have := L.jm; omega
  have hM : 0 < m * l := Nat.mul_pos hm (by have := L.l3; omega)
  obtain ⟨k, hk, h⟩ := L.mem_D hd
  have per : ∀ n s, row a b c m (s + n * (m * l)) = row a b c m s := fun n s => by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.succ_mul, ← add_assoc, L.row_per, ih]
  -- a representative at least `s₀`
  let t := m * i + k + s₀ * (m * l)
  have ht : s₀ ≤ t := (Nat.le_mul_of_pos_right s₀ hM).trans (Nat.le_add_left _ _)
  refine ⟨s₀ + (t - s₀) % (m * l), Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mod_lt _ hM) _, ?_⟩
  have e : row a b c m (s₀ + (t - s₀) % (m * l)) = (c * a) ^ i * (b * c) ^ k := by
    rw [← row_eq hk, ← per s₀ (m * i + k), ← per ((t - s₀) / (m * l))]
    congr 1
    have h1 := Nat.div_add_mod (t - s₀) (m * l)
    rw [mul_comm] at h1
    omega
  rw [e]
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (mul_assoc _ _ _).symm

end Rim

namespace Cross

variable {a b c : G} {D : Subgroup G} {m j l s₁ s₂ s₃ s₄ : ℕ}

/-- The flags of the two hexagons. -/
def Hexs (a b c : G) (m s₁ s₃ : ℕ) (g : G) : Prop :=
  g ∈ hexagon a b (row a b c m s₁) ∨ g ∈ hexagon a b (row a b c m s₃)

/-- The edge that is left out at each flag. -/
noncomputable def col (a b c : G) (m s₁ s₃ : ℕ) (g : G) : G :=
  if Face a c g then c else if Hexs a b c m s₁ s₃ g then b else a

variable (L : Cross a b c D m j l s₁ s₂ s₃ s₄)
include L

lemma hexs_b {g : G} (h : Hexs a b c m s₁ s₃ g) : Hexs a b c m s₁ s₃ (g * b) := by
  have : ∀ e : G, g ∈ hexagon a b e → g * b ∈ hexagon a b e := fun e he => by
    rw [mem_hexagon] at he ⊢
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [mul_assoc, L.I.b2]
  exact h.imp (this _) (this _)

lemma hexs_a {g : G} (h : Hexs a b c m s₁ s₃ g) : Hexs a b c m s₁ s₃ (g * a) :=
  h.imp (hexagon_a L.hex) (hexagon_a L.hex)

/-- The flags of the hexagons, sorted by points. -/
lemma hexs_cases {g : G} (h : Hexs a b c m s₁ s₃ g) :
    (∃ s, (s = s₁ ∨ s = s₂ ∨ s = s₃ ∨ s = s₄) ∧ (g = row a b c m s ∨ g = row a b c m s * b)) ∨
    (g = row a b c m s₁ * b * a * 1 ∨ g = row a b c m s₁ * b * a * b) ∨
    (g = row a b c m s₃ * b * a * 1 ∨ g = row a b c m s₃ * b * a * b) := by
  have b1 : ∀ g : G, g * b * b = g := fun g => by rw [mul_assoc, L.I.b2, mul_one]
  simp only [mul_one]
  rcases h with h | h <;> rw [mem_hexagon] at h
  · rw [L.e₁, b1] at h
    rcases h with h | h | h | h | h | h
    · exact Or.inl ⟨s₁, Or.inl rfl, Or.inl h⟩
    · exact Or.inl ⟨s₁, Or.inl rfl, Or.inr h⟩
    · exact Or.inl ⟨s₂, Or.inr (Or.inl rfl), Or.inr h⟩
    · exact Or.inl ⟨s₂, Or.inr (Or.inl rfl), Or.inl h⟩
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr h))
  · rw [L.e₂, b1] at h
    rcases h with h | h | h | h | h | h
    · exact Or.inl ⟨s₃, Or.inr (Or.inr (Or.inl rfl)), Or.inl h⟩
    · exact Or.inl ⟨s₃, Or.inr (Or.inr (Or.inl rfl)), Or.inr h⟩
    · exact Or.inl ⟨s₄, Or.inr (Or.inr (Or.inr rfl)), Or.inr h⟩
    · exact Or.inl ⟨s₄, Or.inr (Or.inr (Or.inr rfl)), Or.inl h⟩
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

/-- The face and the hexagons have no common flag. -/
lemma disj {g : G} (h : Hexs a b c m s₁ s₃ g) : ¬ Face a c g := by
  rcases L.hexs_cases h with ⟨s, hs, h | h⟩ | (h | h) | (h | h) <;> rw [h]
  · exact (L.row_not_face (L.mid s hs).1 (L.mid s hs).2).1
  · exact (L.row_not_face (L.mid s hs).1 (L.mid s hs).2).2
  · exact L.not_face L.off₁ D.one_mem
  · exact L.not_face L.off₁ L.bD
  · exact L.not_face L.off₂ D.one_mem
  · exact L.not_face L.off₂ L.bD

lemma valid : Valid a b c (col a b c m s₁ s₃) := by
  intro g
  unfold col
  by_cases h1 : Face a c g
  · simp [h1, L.face_c h1]
  by_cases h2 : Hexs a b c m s₁ s₃ g
  · have h3 := L.hexs_b h2
    simp [h1, h2, h3, L.disj h3]
  have h3 : ¬ Face a c (g * a) := fun h => h1 (by have := L.face_a h; rwa [mul_assoc, L.I.a2, mul_one] at this)
  have h4 : ¬ Hexs a b c m s₁ s₃ (g * a) := fun h => h2 (by
    have := L.hexs_a h; rwa [mul_assoc, L.I.a2, mul_one] at this)
  simp [h1, h2, h3, h4]

/-- Being on one cycle. -/
local notation "R" => SimpleGraph.Reachable (fac a b c (col a b c m s₁ s₃))

lemma step_a {g : G} (h : Face a c g ∨ Hexs a b c m s₁ s₃ g) : R g (g * a) := by
  refine (L.I.adj L.valid (by simp) g ?_).reachable
  unfold col
  by_cases h1 : Face a c g
  · simp only [h1, ite_true]; exact L.I.ac
  · simp only [h1, h.resolve_left h1, ite_true, ite_false]; exact L.I.ab

lemma step_b {g : G} (h : ¬ Hexs a b c m s₁ s₃ g) : R g (g * b) := by
  refine (L.I.adj L.valid (by simp) g ?_).reachable
  unfold col
  by_cases h1 : Face a c g
  · simp only [h1, ite_true]; exact L.I.bc
  · simp only [h1, h, ite_false]; exact L.I.ab.symm

lemma step_c {g : G} (h : ¬ Face a c g) : R g (g * c) := by
  refine (L.I.adj L.valid (by simp) g ?_).reachable
  unfold col
  by_cases h1 : Hexs a b c m s₁ s₃ g
  · simp only [h, h1, ite_true, ite_false]; exact L.I.bc.symm
  · simp only [h, h1, ite_false]; exact L.I.ac.symm

/-- Going along places without a cut. -/
lemma arc {F : ℕ → G} (h1 : ∀ s, R (F s * b) (F (s + 1))) {s t : ℕ}
    (h2 : ∀ u, s < u → u < t → ¬ Hexs a b c m s₁ s₃ (F u)) :
    ∀ u, s < u → u ≤ t → R (F s * b) (F u) := by
  intro u
  induction u with
  | zero => intro h; omega
  | succ u ih =>
    intro h4 h5
    rcases Nat.lt_succ_iff_lt_or_eq.1 h4 with h | rfl
    · exact ((ih h (by omega)).trans (L.step_b (h2 u h (by omega)))).trans (h1 u)
    · exact h1 _

/-- A point off the face with one cut: everything is on one cycle. -/
lemma off_one {x : G} (hx : ∀ i : ℕ, ((c * a) ^ i)⁻¹ * x ∉ D)
    (h1 : x = row a b c m s₁ * b * a ∨ x⁻¹ * (row a b c m s₁ * b * a) ∉ D)
    (h2 : x = row a b c m s₃ * b * a ∨ x⁻¹ * (row a b c m s₃ * b * a) ∉ D) {d : G} (hd : d ∈ D) :
    R (x * b) (x * d) := by
  have hm := L.jm
  have link : ∀ s, R (x * (b * c) ^ s * b) (x * (b * c) ^ (s + 1)) := fun s => by
    have h := L.step_c (g := x * (b * c) ^ s * b) (by
      rw [mul_assoc]; exact L.not_face hx (D.mul_mem (L.ρD _) L.bD))
    rwa [mul_assoc _ b c, mul_assoc x _ (b * c), ← pow_succ] at h
  have hc : ∀ k, 0 < k → k < m → ¬ Hexs a b c m s₁ s₃ (x * (b * c) ^ k) := by
    intro k hk hkm h
    have two : ∀ x' : G, (x = x' ∨ x⁻¹ * x' ∉ D) →
        ¬ (x * (b * c) ^ k = x' * 1 ∨ x * (b * c) ^ k = x' * b) := by
      rintro x' (rfl | hn) (h | h)
      · have := L.ρ_inj (k := k) (k' := 0) hkm (by omega) (by rw [mul_left_cancel h, pow_zero]); omega
      · exact L.ρ_ne k 0 (by rw [mul_left_cancel h, pow_zero, one_mul])
      · exact apart hn (L.ρD _) D.one_mem h
      · exact apart hn (L.ρD _) L.bD h
    rcases L.hexs_cases h with ⟨s, -, h | h⟩ | h | h
    · exact apart' (hx (s / m)) (L.ρD _) (L.ρD _) h
    · unfold row at h
      rw [mul_assoc _ _ b] at h
      exact apart' (hx (s / m)) (L.ρD _) (D.mul_mem (L.ρD _) L.bD) h
    · exact two _ h1 h
    · exact two _ h2 h
  have h := L.arc (F := fun s => x * (b * c) ^ s) link hc
  simp only [pow_zero, mul_one] at h
  have h0 := h m (by omega) le_rfl
  rw [L.ρm, mul_one] at h0
  obtain ⟨k, hk, rfl | rfl⟩ := L.mem_D hd
  · rcases Nat.eq_zero_or_pos k with rfl | h1
    · rwa [pow_zero, mul_one]
    · exact h k h1 hk.le
  · rcases Nat.eq_zero_or_pos k with rfl | h1
    · rw [pow_zero, one_mul]
    · rw [← mul_assoc]; exact (h k h1 hk.le).trans (L.step_b (hc k h1 hk))

lemma row_link (s : ℕ) : R (row a b c m s * b) (row a b c m (s + 1)) := by
  have hm : 0 < m := by have := L.jm; omega
  obtain ⟨i, k, hk, rfl⟩ : ∃ i k, k < m ∧ s = m * i + k :=
    ⟨s / m, s % m, Nat.mod_lt _ hm, (Nat.div_add_mod s m).symm⟩
  rw [row_eq hk]
  by_cases h1 : k + 1 < m
  · rw [add_assoc, row_eq h1]
    have h := L.step_c (g := (c * a) ^ i * (b * c) ^ k * b) (by
      rw [mul_assoc, L.face_iff _ (D.mul_mem (L.ρD _) L.bD)]
      rintro (h2 | h2)
      · exact L.ρ_ne 0 k (by rw [h2, pow_zero])
      · have := L.ρ_inj (k := k) (k' := m - 1) (by omega) (by omega)
          (mul_right_cancel (h2.trans L.c_eq)); omega)
    rwa [mul_assoc _ b c, mul_assoc _ _ (b * c), ← pow_succ] at h
  · obtain rfl : k = m - 1 := by omega
    rw [show m * i + (m - 1) + 1 = m * (i + 1) + 0 by rw [Nat.mul_succ]; omega, row_eq hm, pow_zero,
      mul_one, mul_assoc, ← L.c_eq, pow_succ, ← mul_assoc]
    exact L.step_a (Or.inl ⟨i, Or.inr rfl⟩)

/-- The cuts of the row in one full turn. -/
lemma cut_places {s : ℕ} (h1 : s₁ ≤ s) (h2 : s < s₁ + m * l) (h : Hexs a b c m s₁ s₃ (row a b c m s)) :
    s = s₁ ∨ s = s₂ ∨ s = s₃ ∨ s = s₄ := by
  have := L.h13; have := L.h32; have := L.h24; have := L.h41
  have on : ((row a b c m s : G) : G ⧸ D) = ((c * a) ^ (s / m) : G) := L.row_D s
  have offp : ∀ x d : G, (∀ i : ℕ, ((c * a) ^ i)⁻¹ * x ∉ D) → d ∈ D → row a b c m s ≠ x * d := fun x d hx hd h => by
    rw [h, QuotientGroup.mk_mul_of_mem _ hd] at on
    exact hx _ (QuotientGroup.eq.1 on.symm)
  rcases L.hexs_cases h with ⟨s', hs, h | h⟩ | (h | h) | (h | h)
  · have h3 := L.row_inj h
    have h4 : s₁ ≤ s' ∧ s' < s₁ + m * l := by omega
    have : s = s' := by
      have e1 := Nat.sub_mod_eq_zero_of_mod_eq h3
      have e2 := Nat.sub_mod_eq_zero_of_mod_eq h3.symm
      rcases le_total s s' with h5 | h5
      · have := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero e2) (by omega); omega
      · have := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero e1) (by omega); omega
    rwa [this]
  · exact absurd h (L.row_ne _ _)
  · exact absurd h (offp _ _ L.off₁ D.one_mem)
  · exact absurd h (offp _ _ L.off₁ L.bD)
  · exact absurd h (offp _ _ L.off₂ D.one_mem)
  · exact absurd h (offp _ _ L.off₂ L.bD)

/-- **The eight ends of the arcs are on one cycle**, and with them the whole face and the two points. -/
lemma joined : (∀ s, s₁ ≤ s → s < s₁ + m * l →
      R (row a b c m s₁) (row a b c m s) ∧ R (row a b c m s₁) (row a b c m s * b)) ∧
    R (row a b c m s₁) (row a b c m s₁ * b * a * b) ∧ R (row a b c m s₁) (row a b c m s₃ * b * a * b) := by
  have h13 := L.h13; have h32 := L.h32; have h24 := L.h24; have h41 := L.h41
  have aba' : ∀ g : G, g * a * b * a = g * b * a * b := L.hex.aba
  have b1 : ∀ g : G, g * b * b = g := fun g => by rw [mul_assoc, L.I.b2, mul_one]
  have A0 : Hexs a b c m s₁ s₃ (row a b c m s₁) := Or.inl (mem_hexagon_self _)
  have B0 : Hexs a b c m s₁ s₃ (row a b c m s₃) := Or.inr (mem_hexagon_self _)
  -- the hexagons
  have u1 := L.step_a (Or.inr A0)
  have u2 := L.step_a (Or.inr (L.hexs_b A0))
  have u3 := L.step_a (Or.inr (L.hexs_b (L.hexs_a A0)))
  have v1 := L.step_a (Or.inr B0)
  have v2 := L.step_a (Or.inr (L.hexs_b B0))
  have v3 := L.step_a (Or.inr (L.hexs_b (L.hexs_a B0)))
  rw [aba', L.e₁, b1] at u3
  rw [aba', L.e₂, b1] at v3
  rw [L.e₁] at u1
  rw [L.e₂] at v1
  have xw := L.off_one L.off₁ (Or.inl rfl) (Or.inr L.ne) D.one_mem
  have xu := L.off_one L.off₂ (Or.inr (Link.flip L.ne)) (Or.inl rfl) D.one_mem
  rw [mul_one] at xw xu
  have u4 := u2.trans (xw.symm.trans u3.symm)
  have v4 := v2.trans (xu.symm.trans v3.symm)
  -- the arcs
  have cp : ∀ s, s₁ < s → s < s₁ + m * l → Hexs a b c m s₁ s₃ (row a b c m s) → s = s₂ ∨ s = s₃ ∨ s = s₄ :=
    fun s h1 h2 h => (L.cut_places h1.le h2 h).resolve_left (by omega)
  have g1 : ∀ u, s₁ < u → u < s₃ → ¬ Hexs a b c m s₁ s₃ (row a b c m u) := fun u h1 h2 h => by
    rcases cp u h1 (by omega) h with h | h | h <;> omega
  have g2 : ∀ u, s₃ < u → u < s₂ → ¬ Hexs a b c m s₁ s₃ (row a b c m u) := fun u h1 h2 h => by
    rcases cp u (by omega) (by omega) h with h | h | h <;> omega
  have g3 : ∀ u, s₂ < u → u < s₄ → ¬ Hexs a b c m s₁ s₃ (row a b c m u) := fun u h1 h2 h => by
    rcases cp u (by omega) (by omega) h with h | h | h <;> omega
  have g4 : ∀ u, s₄ < u → u < s₁ + m * l → ¬ Hexs a b c m s₁ s₃ (row a b c m u) := fun u h1 h2 h => by
    rcases cp u (by omega) h2 h with h | h | h <;> omega
  have a1 := L.arc L.row_link g1
  have a2 := L.arc L.row_link g2
  have a3 := L.arc L.row_link g3
  have a4 := L.arc L.row_link g4
  have t4 := a4 _ (by omega) le_rfl
  rw [L.row_per] at t4
  -- the eight ends
  have k0 : R (row a b c m s₁) (row a b c m s₁) := SimpleGraph.Reachable.rfl
  have k1 : R (row a b c m s₁) (row a b c m s₂ * b) := u1
  have k2 : R (row a b c m s₁) (row a b c m s₄) := k1.trans (a3 _ (by omega) le_rfl)
  have k3 : R (row a b c m s₁) (row a b c m s₃ * b) := k2.trans v4.symm
  have k4 : R (row a b c m s₁) (row a b c m s₂) := k3.trans (a2 _ (by omega) le_rfl)
  have k5 : R (row a b c m s₁) (row a b c m s₁ * b) := k4.trans u4.symm
  have k6 : R (row a b c m s₁) (row a b c m s₃) := k5.trans (a1 _ (by omega) le_rfl)
  have k7 : R (row a b c m s₁) (row a b c m s₄ * b) := k6.trans v1
  refine ⟨fun s h1 h2 => ?_, k5.trans (u2.trans xw.symm), k3.trans (v2.trans xu.symm)⟩
  have go : ∀ {t t'}, R (row a b c m s₁) (row a b c m t * b) →
      (∀ u, t < u → u ≤ t' → R (row a b c m t * b) (row a b c m u)) → t < s → s ≤ t' →
      ¬ Hexs a b c m s₁ s₃ (row a b c m s) →
      R (row a b c m s₁) (row a b c m s) ∧ R (row a b c m s₁) (row a b c m s * b) := fun h h' h3 h4 h5 =>
    ⟨h.trans (h' s h3 h4), (h.trans (h' s h3 h4)).trans (L.step_b h5)⟩
  rcases h1.eq_or_lt with rfl | h1
  · exact ⟨k0, k5⟩
  rcases lt_trichotomy s s₃ with h | rfl | h
  · exact go k5 a1 h1 h.le (g1 s h1 h)
  · exact ⟨k6, k3⟩
  rcases lt_trichotomy s s₂ with h' | rfl | h'
  · exact go k3 a2 h h'.le (g2 s h h')
  · exact ⟨k4, k1⟩
  rcases lt_trichotomy s s₄ with h | rfl | h
  · exact go k1 a3 h' h.le (g3 s h' h)
  · exact ⟨k2, k7⟩
  · exact go k7 a4 h h2.le (g4 s h h2)

omit L in
/-- The points of the face and the two points off the face. -/
def OnZ (a b c : G) (D : Subgroup G) (m s₁ s₃ : ℕ) (x : G ⧸ D) : Prop :=
  (∃ i : ℕ, x = ((c * a) ^ i : G)) ∨ x = (row a b c m s₁ * b * a : G) ∨ x = (row a b c m s₃ * b * a : G)

lemma reach_Z {g : G} (h : OnZ a b c D m s₁ s₃ (g : G ⧸ D)) : R (row a b c m s₁) g := by
  obtain ⟨h1, h2, h3⟩ := L.joined
  have get : ∀ x : G, (g : G ⧸ D) = (x : G) → ∃ d ∈ D, g = x * d := fun x hx =>
    ⟨x⁻¹ * g, QuotientGroup.eq.1 hx.symm, (mul_inv_cancel_left _ _).symm⟩
  rcases h with ⟨i, h⟩ | h | h <;> obtain ⟨d, hd, rfl⟩ := get _ h
  · obtain ⟨s, h4, h5, h | h⟩ := L.place s₁ i hd
    · rw [h]; exact (h1 s h4 h5).1
    · rw [h]; exact (h1 s h4 h5).2
  · exact h2.trans (L.off_one L.off₁ (Or.inl rfl) (Or.inr L.ne) hd)
  · exact h3.trans (L.off_one L.off₂ (Or.inr (Link.flip L.ne)) (Or.inl rfl) hd)

lemma face_Z {g : G} (h : Face a c g) : OnZ a b c D m s₁ s₃ (g : G ⧸ D) := by
  obtain ⟨i, rfl | rfl⟩ := h
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inl ⟨i, QuotientGroup.mk_mul_of_mem _ L.cD⟩

lemma hexs_Z {g : G} (h : Hexs a b c m s₁ s₃ g) : OnZ a b c D m s₁ s₃ (g : G ⧸ D) := by
  rcases L.hexs_cases h with ⟨s, -, rfl | rfl⟩ | (rfl | rfl) | (rfl | rfl)
  · exact Or.inl ⟨s / m, L.row_D s⟩
  · exact Or.inl ⟨s / m, by rw [QuotientGroup.mk_mul_of_mem _ L.bD]; exact L.row_D s⟩
  · exact Or.inr (Or.inl (QuotientGroup.mk_mul_of_mem _ D.one_mem))
  · exact Or.inr (Or.inl (QuotientGroup.mk_mul_of_mem _ L.bD))
  · exact Or.inr (Or.inr (QuotientGroup.mk_mul_of_mem _ D.one_mem))
  · exact Or.inr (Or.inr (QuotientGroup.mk_mul_of_mem _ L.bD))

/-- **Two crossing hexagons.** Toggling the face and switching the two hexagons leaves one cycle on `Z`, and nothing
changes outside `Z`. -/
theorem good {Z : Set (G ⧸ D)} (hZ : ∀ x, x ∈ Z ↔ OnZ a b c D m s₁ s₃ x) :
    HardCase.Good a b c Z ∅ (col a b c m s₁ s₃) := by
  have hcol : ∀ g : G, (g : G ⧸ D) ∉ Z → col a b c m s₁ s₃ g = a := fun g hg => by
    have h1 : ¬ Face a c g := fun h => hg ((hZ _).2 (L.face_Z h))
    have h2 : ¬ Hexs a b c m s₁ s₃ g := fun h => hg ((hZ _).2 (L.hexs_Z h))
    simp [col, h1, h2]
  have rZ : ∀ g g' : G, (g : G ⧸ D) ∈ Z → (g' : G ⧸ D) ∈ Z → R g g' := fun g g' h h' =>
    (L.reach_Z ((hZ _).1 h)).symm.trans (L.reach_Z ((hZ _).1 h'))
  have pb : ∀ g : G, ((g * b : G) : G ⧸ D) = g := fun g => QuotientGroup.mk_mul_of_mem g L.bD
  have pc : ∀ g : G, ((g * c : G) : G ⧸ D) = g := fun g => QuotientGroup.mk_mul_of_mem g L.cD
  refine ⟨L.valid, fun g => ?_, fun g => ?_, rZ, by simp, fun g => ?_⟩
  · by_cases hg : (g : G ⧸ D) ∈ Z
    · exact rZ _ _ hg (by rwa [pb])
    · exact (L.I.adj L.valid (by simp) g (by rw [hcol g hg]; exact L.I.ab.symm)).reachable
  · by_cases hg : (g : G ⧸ D) ∈ Z
    · exact rZ _ _ hg (by rwa [pc])
    · exact (L.I.adj L.valid (by simp) g (by rw [hcol g hg]; exact L.I.ac.symm)).reachable
  · by_cases h : Face a c g ∨ Hexs a b c m s₁ s₃ g
    · refine Or.inr fun S hS => hS.1 _ ((hZ _).2 ?_) _ ((hZ _).2 ?_)
      · exact h.elim L.face_Z L.hexs_Z
      · exact h.elim (fun h => L.face_Z (L.face_a h)) fun h => L.hexs_Z (L.hexs_a h)
    · left
      rw [not_or] at h
      simp [col, h.1, h.2]

end Cross

end VertexLink

#print axioms VertexLink.Cross.good
