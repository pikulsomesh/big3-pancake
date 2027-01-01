import PancakeBounds.ThreeBlock

/-!
# The counting part: one scale

`one_scale`: if nearly all letters are in `V`, then a fixed share of the letters starts a place, for suitable phases.
-/

namespace Pancake.Three
open Finset Classical

/-- what is known about the letters in `V`; `L`: length of the zones, `G`: near letters are at most `G` apart -/
structure Good (n H G L : ℤ) (p : Equiv.Perm ℤ) (top : ℤ) (V : ℤ → Prop) : Prop where
  rng : ∀ x y, V x → Step p x y → 0 ≤ y ∧ y < n
  rng0 : ∀ x, V x → 0 ≤ x ∧ x < n
  clean : ∀ x, V x → Clean n H p top 50 x
  two : ∀ x, V x → p (p x) ≠ x
  near : ∀ x, V x → ∀ u, Ball p 50 x u → u / H = x / H → |u - x| ≤ G
  lo : ∀ x, V x → G + 10 ≤ x % L
  hi : ∀ x, V x → x % L + G + 10 ≤ L

section
variable {n H G L D μ : ℤ} {p : Equiv.Perm ℤ} {top : ℤ} {Gd : (ℤ → ZMod 3) → ℤ → Prop} {Gd₂ : ℤ → ℤ → Prop} {Dp : ℤ → Prop} {V : ℤ → Prop} {k : ℕ}

/-- there is a place in block `i`, for some phases -/
def PB (Gd : (ℤ → ZMod 3) → ℤ → Prop) (Gd₂ : ℤ → ℤ → Prop) (Dp : ℤ → Prop) (V : ℤ → Prop) (D L μ : ℤ) (k : ℕ) (i : ℤ) : Prop :=
  (∃ m, V m ∧ m / D = i ∧ Dp m) ∨ ∃ (φ : ℤ → ZMod 3) (j₁ j₂ j₃ : ℕ), j₁ < j₂ ∧ j₂ < j₃ ∧ j₃ < k ∧
    ¬ AZ Gd Gd₂ V (D * i + L * j₁) (D * i + L * j₁ + L) (φ (i / μ) - 1) φ ∧ ¬ AZ Gd Gd₂ V (D * i + L * j₂) (D * i + L * j₂ + L) (φ (i / μ)) φ ∧
    ¬ AZ Gd Gd₂ V (D * i + L * j₃) (D * i + L * j₃ + L) (φ (i / μ) + 1) φ

theorem zone_start (hL : 0 < L) (hD : D = k * L) {i x : ℤ} {j : ℕ} (h1 : D * i + L * j ≤ x) (h2 : x < D * i + L * j + L) : L * (x / L) = D * i + L * j := by
  have : x / L = k * i + j := (div_block hL).2 ⟨by rw [hD] at h1; linarith, by rw [hD] at h2; linarith⟩
  rw [this, hD]; ring

theorem block_of (hL : 0 < L) (hD : D = k * L) {i x : ℤ} {j : ℕ} (hj : j < k) (h1 : D * i + L * j ≤ x) (h2 : x < D * i + L * j + L) : x / D = i := by
  have hk : (0 : ℤ) < k := by exact_mod_cast (by omega : 0 < k)
  have hD0 : 0 < D := by rw [hD]; positivity
  have h3 : ((j : ℤ) + 1) ≤ k := by exact_mod_cast hj
  have h4 := mul_le_mul_of_nonneg_left h3 hL.le
  have h5 : 0 ≤ L * (j : ℤ) := by positivity
  refine (div_block hD0).2 ⟨by linarith, ?_⟩
  have h6 : L * k = D := by rw [hD]; ring
  linarith

theorem pb_place (hV : Good n H G L p top V) (hL : 0 < L) (hD : D = k * L) (hD0 : 0 < D) (hH : H = D * μ) {i : ℤ} (h : PB Gd Gd₂ Dp V D L μ k i)
    (h1 : 1 ≤ i % μ) (h2 : i % μ + 3 ≤ μ) {t : ℤ} (ht0 : 0 ≤ t) (ht : t < D) : ∃ χ, Place H p Gd Gd₂ Dp χ (2 * D) (D * i - t) := by
  have hμ : 0 < μ := by omega
  have hH0 : 0 < H := by rw [hH]; positivity
  have hi := Int.mul_ediv_add_emod i μ
  have e1 : D * i = H * (i / μ) + D * (i % μ) := by rw [hH]; linear_combination (-D) * hi
  have e2 : D * (i % μ) + 3 * D ≤ H := by rw [hH]; nlinarith
  have e3 : D ≤ D * (i % μ) := by nlinarith
  have a1 : (D * i - t) / H = i / μ := (div_block hH0).2 ⟨by linarith, by linarith⟩
  have a2 : (D * i - t + 2 * D) / H = i / μ := (div_block hH0).2 ⟨by linarith, by linarith⟩
  have w : ∀ {x : ℤ}, V x → ∀ {a r : ℤ}, a ≤ L * (x / L) → L * (x / L) + L ≤ r → Within H p 50 x a r := fun hx _ _ => 
    within_of (hV.near _ hx) (hV.lo _ hx) (hV.hi _ hx)
  have hLk : L * k = D := by rw [hD]; ring
  have nx : ∀ {j j' : ℕ}, j < j' → L * (j : ℤ) + L ≤ L * j' := fun {j j'} h => by
    have : (j : ℤ) + 1 ≤ j' := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left this hL.le
    linarith
  rcases h with ⟨m, b1, b2, b3⟩ | ⟨φ, j₁, j₂, j₃, c1, c2, c3, g1, g2, g3⟩
  · refine ⟨fun _ => (m : ZMod 3), by rw [a1, a2], Or.inl ⟨m, b3, rfl, ?_⟩⟩
    have b4 := (div_block hD0).1 b2
    have b5 := (div_block hL).1 (rfl : m / L = m / L)
    have b6 : k * i ≤ m / L := (Int.le_ediv_iff_mul_le hL).2 (by rw [hD] at b4; linarith)
    have b7 : m / L < k * i + k := (Int.ediv_lt_iff_lt_mul hL).2 (by rw [hD] at b4; linarith)
    have b8 := mul_le_mul_of_nonneg_left b6 hL.le
    have b9 := mul_le_mul_of_nonneg_left (show m / L + 1 ≤ k * i + k by omega) hL.le
    have b10 : L * (k * i) = D * i := by rw [hD]; ring
    exact w b1 (by linarith) (by linarith)
  · unfold AZ at g1 g2 g3
    push Not at g1 g2 g3
    obtain ⟨x₁, x₁', v1, v1', p1, q1, p1', q1', g1⟩ := g1
    obtain ⟨x₂, x₂', v2, v2', p2, q2, p2', q2', g2⟩ := g2
    obtain ⟨x₃, x₃', v3, v3', p3, q3, p3', q3', g3⟩ := g3
    have z1 := zone_start hL hD p1 q1
    have z1' := zone_start hL hD p1' q1'
    have z2 := zone_start hL hD p2 q2
    have z2' := zone_start hL hD p2' q2'
    have z3 := zone_start hL hD p3 q3
    have z3' := zone_start hL hD p3' q3'
    have n1 := nx c1
    have n2 := nx c2
    have n3 := nx c3
    have n0 : 0 ≤ L * (j₁ : ℤ) := by positivity
    refine ⟨φ, by rw [a1, a2], Or.inr ⟨x₁, x₁', x₂, x₂', x₃, x₃', by rwa [a1], by rwa [a1], by rwa [a1], w v1 ?_ ?_, w v1' ?_ ?_, w v2 ?_ ?_, w v2' ?_ ?_,
      w v3 ?_ ?_, w v3' ?_ ?_⟩⟩ <;> linarith
end

/-- the share of exceptional letters grows by this factor when the letters with far neighbours are removed -/
def C₄ : ℕ := 6 ^ 1 * (6 ^ 14 * (1 + 2 * 6 ^ 12))

set_option maxHeartbeats 2000000 in
theorem blocks_false (K : ℕ) (hK0 : 0 < K) (hK : ∀ {n H : ℤ} {p : Equiv.Perm ℤ} {top : ℤ} {Gd : (ℤ → ZMod 3) → ℤ → Prop} {Gd₂ : ℤ → ℤ → Prop} {Dp : ℤ → Prop}
    {V : ℤ → Prop}, Rules n H p top Gd Gd₂ Dp → 0 < H → (∀ x, V x → Clean n H p top 50 x) → ∀ (s : ℤ) (l : ℕ) (I : ℤ),
    (∀ x, V x → s ≤ x → x < s + 3 * l → ¬ Dp x) → (∀ x, V x → s ≤ x → x < s + 3 * l → x / H = I) →
    (∀ x y, V x → s ≤ x → x < s + 3 * l → Step p x y → y / H = x / H → s ≤ y ∧ y < s + 3 * l) → K * #{x ∈ Ico s (s + 3 * l) | ¬ V x} < l →
    (∀ c : ℤ, ∃ J, J ≠ I ∧ ∃ α : ZMod 3, ∀ φ, AZ Gd Gd₂ V s (s + 3 * l) c φ → φ J = α) ∧
    ((∀ x y, V x → s ≤ x → x < s + 3 * l → Step p x y → y / H = x / H) → ∀ (c : ℤ) φ, ¬ AZ Gd Gd₂ V s (s + 3 * l) c φ))
    {n H G L D μ : ℤ} {p : Equiv.Perm ℤ} {top : ℤ} {Gd : (ℤ → ZMod 3) → ℤ → Prop} {Gd₂ : ℤ → ℤ → Prop} {Dp : ℤ → Prop} {V : ℤ → Prop} {k l : ℕ}
    (hR : Rules n H p top (Loc H p Gd) Gd₂ Dp) (hV : Good n H G L p top V) (hl : 0 < l) (hL : L = 3 * l) (hk : 5 ≤ k) (hD : D = k * L) (hμ : 3 < μ)
    (hH : H = D * μ) (hn : 0 ≤ n)
    (hcount : 3 * K * (C₄ * #{x ∈ Ico 0 n | ¬ (V x ∧ (1 ≤ x / D % μ ∧ x / D % μ + 3 ≤ μ ∧
      (¬ ∃ j : ℕ, j < k ∧ l ≤ K * #{y ∈ Ico (D * (x / D) + L * j) (D * (x / D) + L * j + L) | ¬ V y}) ∧ ¬ PB (Loc H p Gd) Gd₂ Dp V D L μ k (x / D)) ∧
      0 < x / L % k ∧ x / L % k + 1 < k)}) + L ≤ n) : False := by
  have hL0 : 0 < L := by omega
  have hk0 : (0 : ℤ) < k := by exact_mod_cast (by omega : 0 < k)
  have hD0 : 0 < D := by rw [hD]; positivity
  have hH0 : 0 < H := by rw [hH]; positivity
  have hdiv : ∀ x : ℤ, x / H = x / D / μ := fun x => by rw [hH, Int.ediv_ediv_of_nonneg hD0.le]
  set GB : ℤ → Prop := fun i => 1 ≤ i % μ ∧ i % μ + 3 ≤ μ ∧
      (¬ ∃ j : ℕ, j < k ∧ l ≤ K * #{y ∈ Ico (D * i + L * j) (D * i + L * j + L) | ¬ V y}) ∧ ¬ PB (Loc H p Gd) Gd₂ Dp V D L μ k i with hGB
  have stay : ∀ {i : ℤ} {j : ℕ} x y, V x → D * i + L * j ≤ x → x < D * i + L * j + L → Ball p 50 x y → y / H = x / H →
      D * i + L * j ≤ y ∧ y < D * i + L * j + L := by
    intro i j x y hx h1 h2 h3 h4
    have a1 := zone_start hL0 hD h1 h2
    have a2 := abs_le.1 (hV.near x hx y h3 h4)
    have a3 := hV.lo x hx
    have a4 := hV.hi x hx
    have a5 := Int.mul_ediv_add_emod x L
    constructor <;> omega
  have st50 : ∀ {x y}, Step p x y → Ball p 50 x y := fun h => (Ball.one h).le (by omega)
  have rg : ∀ i, ∃ J, ∃ Φ : ZMod 3 → ZMod 3, GB i → J ≠ i / μ ∧ Function.Injective Φ ∧ ∀ j : ℕ, 0 < j → j + 1 < k → ∀ c φ, φ J = Φ c →
      AZ (Loc H p Gd) Gd₂ V (D * i + L * j) (D * i + L * j + L) c φ := by
    intro i
    by_cases hi : GB i
    swap
    · exact ⟨0, id, fun h => absurd h hi⟩
    obtain ⟨g1, g2, g3, g4⟩ := hi
    have hblk : ∀ x, x / D = i → x / H = i / μ := fun x h => by rw [hdiv, h]
    have hr : ∃ J, J ≠ i / μ ∧ ∃ Φ : ZMod 3 → ZMod 3, Function.Injective Φ ∧ ∀ j : ℕ, 0 < j → j + 1 < k → ∀ c φ, φ J = Φ c →
        AZ (Loc H p Gd) Gd₂ V (D * i + L * j) (D * i + L * j + L) c φ := by
      refine rigid (fun j c => AZ (Loc H p Gd) Gd₂ V (D * i + L * j) (D * i + L * j + L) c) k hk (i / μ) ?_ ?_ ?_
      · intro j hj c
        obtain ⟨c, rfl⟩ := ZMod.intCast_surjective c
        have := (hK hR hH0 hV.clean (D * i + L * j) l (i / μ) (fun x hx a1 a2 a3 => g4 (Or.inl ⟨x, hx, block_of hL0 hD hj a1 (by rwa [hL] at a2 ⊢), a3⟩))
          (fun x hx a1 a2 => hblk x (block_of hL0 hD hj a1 (by rwa [hL] at a2 ⊢)))
          (fun x y hx a1 a2 a3 a4 => by have := stay x y hx a1 (by rw [hL] at a2 ⊢; exact a2) (st50 a3) a4; rw [hL] at this ⊢; exact this)
          (by push Not at g3; have := g3 j hj; rw [hL] at this ⊢; exact this)).1 c
        rw [hL] at this ⊢; exact this
      · intro f φ hf j₁ j₂ j₃ a1 a2 a3
        by_contra hcon
        push Not at hcon
        exact g4 (Or.inr ⟨φ, j₁, j₂, j₃, a1, a2, a3, by rw [hf]; exact hcon⟩)
      · rintro j hj c φ φ' h h' x x' hx hx' a1 a2 a3 a4 ⟨b1, b2, b3⟩
        refine h x x' hx hx' a1 a2 a3 a4 ⟨b1, b2, b3.imp (fun b => ⟨b.1, b.2.loc fun y _ c2 => ?_⟩) id⟩
        rw [hblk x (block_of hL0 hD hj a1 a2)] at c2
        exact (h' _ c2).symm
    obtain ⟨J, hJ, Φ, h1, h2⟩ := hr
    exact ⟨J, Φ, fun _ => ⟨hJ, h1, h2⟩⟩
  choose J Φ hJΦ using rg
  set Vf : ℤ → Prop := fun x => V x ∧ GB (x / D) ∧ 0 < x / L % k ∧ x / L % k + 1 < k with hVf
  have dk : ∀ x : ℤ, x / L / k = x / D := fun x => by rw [hD, mul_comm, Int.ediv_ediv_of_nonneg hL0.le]
  -- the zone of a letter
  have zn : ∀ x, 0 < x / L % k → x / L % k + 1 < k → ∃ j : ℕ, 0 < j ∧ j + 1 < k ∧ L * (x / L) = D * (x / D) + L * j := by
    intro x h1 h2
    refine ⟨(x / L % k).toNat, by omega, by omega, ?_⟩
    rw [Int.toNat_of_nonneg h1.le, ← dk x, hD]
    have := Int.mul_ediv_add_emod (x / L) k
    linear_combination (-L) * this
  have zs : ∀ x : ℤ, L * (x / L) ≤ x ∧ x < L * (x / L) + L := fun x => (div_block hL0).1 rfl
  have hC : Ctx n H p top (Loc H p Gd) Gd₂ Dp Vf (fun x => J (x / D)) (fun x => Φ (x / D)) := by
    refine ⟨hR, fun x h => hV.clean x h.1, fun x h => by rw [hdiv]; exact (hJΦ _ h.2.1).1, ?_, fun x h => (hJΦ _ h.2.1).2.1, fun x h => hV.two x h.1, ?_⟩
    · intro x y hx hy hb hi
      have : x / D = y / D := by
        obtain ⟨j, j1, j2, j3⟩ := zn x hx.2.2.1 hx.2.2.2
        have a1 := zs x
        rw [j3] at a1
        have a2 := stay x y hx.1 a1.1 a1.2 (hb.le (by omega)) hi.symm
        exact (block_of hL0 hD (by omega) a2.1 a2.2).symm
      simp only [this, and_self]
    · intro x hx φ hφ hG
      obtain ⟨j, j1, j2, j3⟩ := zn x hx.2.2.1 hx.2.2.2
      have a1 := zs x
      rw [j3] at a1
      exact (hJΦ _ hx.2.1).2.2 j j1 j2 x φ hφ x x hx.1 hx.1 a1.1 a1.2 a1.1 a1.2 ⟨rfl, rfl, Or.inl ⟨rfl, hG⟩⟩
  obtain ⟨V', v1, v2, v3⟩ := far_count hC hH0 (Ico 0 n) (fun x y hx h => mem_Ico.2 (hV.rng x y hx.1 h)) (fun x hx => mem_Ico.2 (hV.rng0 x hx.1))
  have v3' : #{x ∈ Ico 0 n | ¬ V' x} ≤ C₄ * #{x ∈ Ico 0 n | ¬ Vf x} := by
    simp only [ncnt] at v3 ⊢
    refine v3.trans (le_of_eq ?_)
    rw [C₄]; ring
  -- a zone with few exceptional letters
  obtain ⟨z, z1, z2⟩ : ∃ z ∈ Ico 0 (n / L), K * #{y ∈ Ico (L * z) (L * z + L) | ¬ V' y} < l := by
    by_contra hcon
    push Not at hcon
    have h1 := fiber n L hL0 (Ico 0 (n / L)) (subset_refl _) (fun y => ¬ V' y) K l (by simpa only [ncnt] using hcon)
    simp only [ncnt] at h1 v3'
    have h2 := h1.trans (Nat.mul_le_mul_left K v3')
    rw [Int.card_Ico, sub_zero] at h2
    have h3 : ((n / L).toNat : ℤ) = n / L := Int.toNat_of_nonneg (Int.ediv_nonneg hn hL0.le)
    have h4 : (n / L) * l ≤ K * (C₄ * cnt (Ico 0 n) (fun x => ¬ Vf x)) := by
      have := (Nat.cast_le (α := ℤ)).2 h2
      simpa only [Nat.cast_mul, h3] using this
    have h5 := (div_block hL0).1 (rfl : n / L = n / L)
    have h6 : L * (n / L) = 3 * ((n / L) * l) := by rw [hL]; ring
    change 3 * (K : ℤ) * (C₄ * #{x ∈ Ico 0 n | ¬ Vf x}) + L ≤ n at hcount
    simp only [ncnt] at hcount
    have h7 : 3 * (K : ℤ) * (C₄ * cnt (Ico 0 n) (fun x => ¬ Vf x)) = 3 * (K * (C₄ * cnt (Ico 0 n) (fun x => ¬ Vf x))) := by ring
    linarith
  obtain ⟨x, x1, x2, x3⟩ : ∃ x, V' x ∧ L * z ≤ x ∧ x < L * z + L := by
    by_contra hcon
    push Not at hcon
    have h0 : Ico (L * z) (L * z + L) ⊆ ({y ∈ Ico (L * z) (L * z + L) | ¬ V' y} : Finset ℤ) := fun y hy =>
      mem_filter.2 ⟨hy, fun h => by have h3 := mem_Ico.1 hy; have := hcon y h h3.1; omega⟩
    have h1 := card_le_card h0
    rw [Int.card_Ico] at h1
    have : (L * z + L - L * z).toNat = 3 * l := by omega
    rw [this] at h1
    simp only [ncnt] at h1 z2
    nlinarith
  have hzz : x / L = z := (div_block hL0).2 ⟨x2, x3⟩
  obtain ⟨-, x4, x5, x6⟩ := v1 x x1
  obtain ⟨j, j1, j2, j3⟩ := zn x x5 x6
  rw [hzz] at j3
  rw [j3] at z2
  set i := x / D
  obtain ⟨-, r2, r3⟩ := hJΦ i x4
  have fin := (hK (V := V') hR hH0 (fun x h => hV.clean x (v1 x h).1) (D * i + L * j) l (i / μ)
    (fun y hy a1 a2 a3 => x4.2.2.2 (Or.inl ⟨y, (v1 y hy).1, block_of hL0 hD (by omega) a1 (by rw [hL] at a2 ⊢; exact a2), a3⟩))
    (fun y hy a1 a2 => by rw [hdiv, block_of hL0 hD (by omega) a1 (by rw [hL] at a2 ⊢; exact a2)])
    (fun y w hy a1 a2 a3 a4 => by
      have := stay y w (v1 y hy).1 a1 (by rw [hL] at a2 ⊢; exact a2) (st50 a3) a4; rw [hL] at this ⊢; exact this)
    (by rw [hL] at z2 ⊢; exact z2)).2 (fun y w hy _ _ h => v2 y w hy h) 0 (fun _ => Φ i 0)
  refine fin ?_
  have h1 := r3 j j1 j2 0 (fun _ => Φ i 0) rfl
  intro y y' hy hy' a1 a2 a3 a4 hG
  refine h1 y y' (v1 y hy).1 (v1 y' hy').1 a1 (by rw [hL] at a2 ⊢; exact a2) a3 (by rw [hL] at a4 ⊢; exact a4) ?_
  rwa [Int.cast_zero] at hG
end Pancake.Three
