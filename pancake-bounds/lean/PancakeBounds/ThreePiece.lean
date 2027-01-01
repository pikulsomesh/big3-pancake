import PancakeBounds.ThreeGd

/-!
# The last assembly, part 2: a place as one piece of the layout

`Pc`: a set `C` of centres in the interval `j`, with their shapes, and the change `c` of the phase that they make: `c = 0` up to `σ`, `c = h` after `τ`. The letters of the
interval that are near a centre lie between `l` and `r`. `grp_piece`: a group is a piece with `h = 1`. `Pc.join`: two pieces one after another. `place_piece`: a place of three
groups is a piece with `h = 3`, and a direct place one with `h = 0`.
-/

namespace Pancake.Three
open Pancake.FT

/-- the phase with the change `c` in the interval `j` -/
def loc (H : ℤ) (φ : ℤ → ZMod 3) (j e : ℤ) (c : ℤ → ℤ) (z : ℤ) : ℤ := if z / H = j then e + c z else ((φ (z / H)).val : ℤ)

/-- centres with shapes, and the change of the phase -/
structure Pc (n H : ℤ) (p : Equiv.Perm ℤ) (top : ℤ) (φ : ℤ → ZMod 3) (j l r σ τ e h : ℤ) (C : Set ℤ) (c : ℤ → ℤ) (S : ℤ → Shape) (g : ℤ → ℕ → ℤ) (dir : ℤ → ℕ → Bool) : Prop where
  left : ∀ z ≤ σ, c z = 0
  right : ∀ z, τ < z → c z = h
  jmp : ∀ z, c z = c (z - 1) ∨ ((z - 1 - (e + c (z - 1))) % 3 = 2 ∧ ((c z = c (z - 1) + 1 ∧ z - 1 ∈ C) ∨ c z = c (z - 1) - 1))
  win : ∀ m ∈ C, Clean n H p top 50 m ∧ m / H = j ∧ σ ≤ m ∧ m ≤ τ
  near : ∀ m ∈ C, ∀ u, Ball p 50 m u → u / H = j → l < u ∧ u < r
  ins : ∀ m ∈ C, Ins p (loc H φ j e c) m (S m) (g m) (dir m)
  disj : ∀ m ∈ C, ∀ m' ∈ C, ∀ i < (S m).k, ∀ i' < (S m').k, g m i = g m' i' → m = m'
  apart : ∀ m ∈ C, (S m).stuck ≠ [] → ∀ m' ∈ C, ∀ x, Ball p 20 m x → Ball p 20 m' x → m = m'

theorem mod3_of {a b : ℤ} (h : (a : ZMod 3) = b) : a % 3 = b % 3 := by
  have := (ZMod.intCast_eq_intCast_iff' a b 3).1 h
  simpa using this

theorem val_mod (x : ZMod 3) {a : ℤ} (h : (a : ZMod 3) = x) : ((x.val : ℤ) - a) % 3 = 0 := by
  have h1 : (((x.val : ℤ)) : ZMod 3) = (a : ZMod 3) := by rw [h]; simp
  have := mod3_of h1
  omega

theorem Pc.join {n H : ℤ} {p : Equiv.Perm ℤ} {top : ℤ} {φ : ℤ → ZMod 3} {j l₁ r₁ σ₁ τ₁ e h₁ l₂ r₂ σ₂ τ₂ h₂ : ℤ} {C₁ C₂ : Set ℤ} {c₁ c₂ : ℤ → ℤ} {S₁ S₂ : ℤ → Shape}
    {g₁ g₂ : ℤ → ℕ → ℤ} {d₁ d₂ : ℤ → ℕ → Bool} (a₁ : Pc n H p top φ j l₁ r₁ σ₁ τ₁ e h₁ C₁ c₁ S₁ g₁ d₁) (a₂ : Pc n H p top φ j l₂ r₂ σ₂ τ₂ (e + h₁) h₂ C₂ c₂ S₂ g₂ d₂)
    (b1 : r₁ ≤ σ₂) (b2 : τ₁ ≤ l₂) (b3 : τ₁ < σ₂) (b4 : l₁ ≤ l₂) (b5 : r₁ ≤ r₂) (b6 : σ₁ ≤ τ₁) (b7 : σ₂ ≤ τ₂) :
    ∃ C c S g dir, Pc n H p top φ j l₁ r₂ σ₁ τ₂ e (h₁ + h₂) C c S g dir := by
  classical
  have cross : ∀ m ∈ C₁, ∀ m' ∈ C₂, ¬ Ball p 50 m m' := fun m hm m' hm' hb => by
    have h1 := a₁.near m hm m' hb (a₂.win m' hm').2.1
    have h2 := (a₂.win m' hm').2.2.1
    omega
  have n2 : ∀ m ∈ C₂, m ∉ C₁ := fun m hm hm' => cross m hm' m hm ((Ball.zero m).mono (by omega))
  refine ⟨C₁ ∪ C₂, fun z => c₁ z + c₂ z, fun m => if m ∈ C₁ then S₁ m else S₂ m, fun m => if m ∈ C₁ then g₁ m else g₂ m, fun m => if m ∈ C₁ then d₁ m else d₂ m, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz; show c₁ z + c₂ z = 0; rw [a₁.left z hz, a₂.left z (by omega)]; rfl
  · intro z hz; show c₁ z + c₂ z = _; rw [a₁.right z (by omega), a₂.right z hz]
  · intro z
    show c₁ z + c₂ z = c₁ (z - 1) + c₂ (z - 1) ∨ ((z - 1 - (e + (c₁ (z - 1) + c₂ (z - 1)))) % 3 = 2 ∧ ((c₁ z + c₂ z = c₁ (z - 1) + c₂ (z - 1) + 1 ∧ z - 1 ∈ C₁ ∪ C₂) ∨ c₁ z + c₂ z = c₁ (z - 1) + c₂ (z - 1) - 1))
    by_cases hz : z ≤ σ₂
    · rw [a₂.left z hz, a₂.left (z - 1) (by omega)]
      rcases a₁.jmp z with h | ⟨h, ⟨h', h''⟩ | h'⟩
      · left; omega
      · right; exact ⟨by rw [← h]; congr 1; ring, .inl ⟨by omega, .inl h''⟩⟩
      · right; exact ⟨by rw [← h]; congr 1; ring, .inr (by omega)⟩
    · rw [a₁.right z (by omega), a₁.right (z - 1) (by omega)]
      rcases a₂.jmp z with h | ⟨h, ⟨h', h''⟩ | h'⟩
      · left; omega
      · right; exact ⟨by rw [← h]; congr 1; ring, .inl ⟨by omega, .inr h''⟩⟩
      · right; exact ⟨by rw [← h]; congr 1; ring, .inr (by omega)⟩
  · rintro m (hm | hm)
    · have := a₁.win m hm; exact ⟨this.1, this.2.1, this.2.2.1, by omega⟩
    · have := a₂.win m hm; exact ⟨this.1, this.2.1, by omega, this.2.2.2⟩
  · rintro m (hm | hm) u hu hj
    · have := a₁.near m hm u hu hj; omega
    · have := a₂.near m hm u hu hj; omega
  · rintro m (hm | hm)
    · simp only [hm, ite_true]
      refine (a₁.ins m hm).congr fun x hx => ?_
      unfold rr loc
      split_ifs with h
      · have := a₁.near m hm x (hx.mono (by omega)) h
        show (x - (e + (c₁ x + c₂ x))) % 3 = _
        rw [a₂.left x (by omega), add_zero]
      · rfl
    · simp only [n2 m hm, ite_false]
      refine (a₂.ins m hm).congr fun x hx => ?_
      unfold rr loc
      split_ifs with h
      · have := a₂.near m hm x (hx.mono (by omega)) h
        show (x - (e + (c₁ x + c₂ x))) % 3 = _
        rw [a₁.right x (by omega), add_assoc]
      · rfl
  · rintro m (hm | hm) m' (hm' | hm') i hi i' hi' he
    · simp only [hm, hm', ite_true] at hi hi' he; exact a₁.disj m hm m' hm' i hi i' hi' he
    · simp only [hm, n2 m' hm', ite_true, ite_false] at hi hi' he
      have h1 := (a₁.ins m hm).ball i hi; have h2 := (a₂.ins m' hm').ball i' hi'
      rw [he] at h1
      exact absurd ((h1.trans h2.symm).mono (by omega)) (cross m hm m' hm')
    · simp only [hm', n2 m hm, ite_true, ite_false] at hi hi' he
      have h1 := (a₂.ins m hm).ball i hi; have h2 := (a₁.ins m' hm').ball i' hi'
      rw [he] at h1
      exact absurd ((h2.trans h1.symm).mono (by omega)) (cross m' hm' m hm)
    · simp only [n2 m hm, n2 m' hm', ite_false] at hi hi' he; exact a₂.disj m hm m' hm' i hi i' hi' he
  · rintro m (hm | hm) hs m' (hm' | hm') x hx hx'
    · simp only [hm, ite_true] at hs; exact a₁.apart m hm hs m' hm' x hx hx'
    · exact absurd ((hx.trans hx'.symm).mono (by omega)) (cross m hm m' hm')
    · exact absurd ((hx'.trans hx.symm).mono (by omega)) (cross m' hm' m hm)
    · simp only [n2 m hm, ite_false] at hs; exact a₂.apart m hm hs m' hm' x hx hx'

/-- **A group is a piece.** -/
theorem grp_piece {n H : ℤ} {p : Equiv.Perm ℤ} {top : ℤ} {φ : ℤ → ZMod 3} {c : ZMod 3} {x x' : ℤ} (h : Grp (Gd n H p top) (Gd₂ n H p top) φ c x x') {e l r : ℤ}
    (he : (e - (x + 1)) % 3 = 0) (w : Within H p 50 x l r) (w' : Within H p 50 x' l r) :
    ∃ C s S g dir, Pc n H p top φ (x / H) l r x x' e 1 C s S g dir := by
  classical
  obtain ⟨-, -, ⟨rfl, h1, S, g, dir, h2⟩ | ⟨hx, h1, h1', h3, t, h4, h5, h6, h7, h8⟩⟩ := h
  · refine ⟨{x}, fun z => if z ≤ x then 0 else 1, fun _ => S, fun _ => g, fun _ => dir, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz; exact ite_eq_left hz
    · intro z hz; exact ite_eq_right (by omega)
    · intro z
      simp only [Set.mem_singleton_iff]
      split_ifs <;> omega
    · rintro m rfl; exact ⟨h1, rfl, le_rfl, le_rfl⟩
    · rintro m rfl u hu hj; have := w u hu hj; omega
    · rintro m rfl
      refine h2.congr fun z _ => ?_
      unfold rr loc pic
      dsimp only
      split_ifs <;> omega
    · rintro m rfl m' rfl _ _ _ _ _; rfl
    · rintro m rfl _ m' rfl _ _ _; rfl
  · obtain ⟨g, dir, g', dir', i1, i2, i3⟩ := h8 φ
    have h6 := mod3_of h6; have h7 := mod3_of h7
    have key : ∀ z, rr (loc H φ (x / H) e fun z => if z ≤ x then 0 else if z ≤ t + 1 then 1 else if z ≤ x' then 0 else 1) z = rr (pic₂ H φ x t x') z := fun z => by
      unfold rr loc pic₂
      dsimp only
      split_ifs <;> omega
    refine ⟨{x, x'}, fun z => if z ≤ x then 0 else if z ≤ t + 1 then 1 else if z ≤ x' then 0 else 1, fun _ => Shape.s0, fun m => if m = x then g else g', fun m => if m = x then dir else dir', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz; exact ite_eq_left hz
    · intro z hz; show (if _ then _ else _) = _; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · intro z
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      split_ifs <;> omega
    · rintro m (rfl | rfl)
      · exact ⟨h1, rfl, le_rfl, hx.le⟩
      · exact ⟨h1', h3.symm, hx.le, le_rfl⟩
    · rintro m (rfl | rfl) u hu hj
      · have := w u hu hj; omega
      · have := w' u hu (hj.trans h3); omega
    · rintro m (rfl | rfl)
      · simp only [ite_true]; exact i1.congr fun z _ => key z
      · simp only [hx.ne', ite_false]; exact i2.congr fun z _ => key z
    · rintro m (rfl | rfl) m' (rfl | rfl) i hi i' hi' he
      · rfl
      · simp only [hx.ne', ite_true, ite_false] at he; exact absurd he (i3 i hi i' hi')
      · simp only [hx.ne', ite_true, ite_false] at he; exact absurd he.symm (i3 i' hi' i hi)
      · rfl
    · intro m _ hs; exact absurd rfl hs

/-- **A place is a piece.** -/
theorem place_piece {n H : ℤ} {p : Equiv.Perm ℤ} {top : ℤ} {φ : ℤ → ZMod 3} {R a : ℤ} (hH : 0 < H) (h : Place H p (Gd n H p top) (Gd₂ n H p top) (Dp n H p top) φ R a) :
    ∃ (k : ℤ) (σ τ : ℤ) (C : Set ℤ) (c : ℤ → ℤ) (S : ℤ → Shape) (g : ℤ → ℕ → ℤ) (dir : ℤ → ℕ → Bool), Pc n H p top φ (a / H) a (a + R) σ τ ((φ (a / H)).val : ℤ) (3 * k) C c S g dir ∧
      a < σ ∧ σ ≤ τ ∧ τ < a + R ∧ τ + 9 < n ∧
      (k = 1 ∨ k = 0 ∧ ∃ m ∈ C, Two (loc H φ (a / H) ((φ (a / H)).val : ℤ) c) (S m) (g m) (dir m)) := by
  obtain ⟨h0, ⟨m, hm, h1, h2⟩ | ⟨x₁, x₁', x₂, x₂', x₃, x₃', G₁, G₂, G₃, w₁, w₁', w₂, w₂', w₃, w₃'⟩⟩ := h
  have blk : ∀ x, a ≤ x → x ≤ a + R → x / H = a / H := fun x h1 h2 =>
    le_antisymm (h0 ▸ Int.ediv_le_ediv hH h2) (Int.ediv_le_ediv hH h1)
  have ctr : ∀ {m l r}, Within H p 50 m l r → l + 9 < m ∧ m + 9 < r := fun {m l r} w => w m ((Ball.zero m).mono (by omega)) rfl
  · have h3 := ctr h2
    have h4 := blk m (by omega) (by omega)
    obtain ⟨h5, h6⟩ := hm
    obtain ⟨S, g, dir, h7, h8⟩ := h6 φ (by rw [h4, h1])
    have key : ∀ z, rr (loc H φ (a / H) ((φ (a / H)).val : ℤ) fun _ => 0) z = rr (pic₀ H φ) z := fun z => by
      unfold rr loc pic₀
      split_ifs with h
      · rw [h, add_zero]
      · rfl
    have h9 := h5 m ((Ball.zero m).mono (by omega))
    refine ⟨0, m, m, {m}, fun _ => 0, fun _ => S, fun _ => g, fun _ => dir, ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => .inl rfl, ?_, ?_, ?_, ?_, ?_⟩, by omega, le_rfl, by omega, by omega,
      .inr ⟨rfl, m, rfl, h8.congr h7 fun z _ => key z⟩⟩
    · rintro m' rfl; exact ⟨h5, h4, le_rfl, le_rfl⟩
    · rintro m' rfl u hu hj; have := h2 u hu (hj.trans h4.symm); omega
    · rintro m' rfl; exact h7.congr fun z _ => key z
    · rintro m' rfl m'' rfl _ _ _ _ _; rfl
    · rintro m' rfl _ m'' rfl _ _ _; rfl
  · have blk : ∀ x, a ≤ x → x ≤ a + R → x / H = a / H := fun x h1 h2 =>
      le_antisymm (h0 ▸ Int.ediv_le_ediv hH h2) (Int.ediv_le_ediv hH h1)
    have ctr : ∀ {m l r}, Within H p 50 m l r → l + 9 < m ∧ m + 9 < r := fun {m l r} w => w m ((Ball.zero m).mono (by omega)) rfl
    have c₁ := ctr w₁; have c₁' := ctr w₁'; have c₂ := ctr w₂; have c₂' := ctr w₂'; have c₃ := ctr w₃; have c₃' := ctr w₃'
    have o : ∀ {c x x'}, Grp (Gd n H p top) (Gd₂ n H p top) φ c x x' → x ≤ x' := fun h => by
      rcases h.2.2 with ⟨h, -⟩ | ⟨h, -⟩
      · exact h.le
      · exact h.le
    have o₁ := o G₁; have o₂ := o G₂; have o₃ := o G₃
    have e1 : ((φ (a / H)).val - (x₁ + 1)) % 3 = 0 := val_mod _ (by push_cast; rw [G₁.1]; ring)
    have e2 : ((φ (a / H)).val - x₂) % 3 = 0 := val_mod _ G₂.1
    have e3 : ((φ (a / H)).val - (x₃ - 1)) % 3 = 0 := val_mod _ (by push_cast; rw [G₃.1]; ring)
    obtain ⟨C₁, s₁, S₁, g₁, d₁, P₁⟩ := grp_piece G₁ e1 w₁ w₁'
    obtain ⟨C₂, s₂, S₂, g₂, d₂, P₂⟩ := grp_piece (e := (φ (a / H)).val + 1) G₂ (by omega) w₂ w₂'
    obtain ⟨C₃, s₃, S₃, g₃, d₃, P₃⟩ := grp_piece (e := (φ (a / H)).val + (1 + 1)) G₃ (by omega) w₃ w₃'
    rw [blk x₁ (by omega) (by omega)] at P₁; rw [blk x₂ (by omega) (by omega)] at P₂; rw [blk x₃ (by omega) (by omega)] at P₃
    obtain ⟨C', s', S', g', d', P'⟩ := P₁.join P₂ le_rfl le_rfl (by omega) (by omega) (by omega) o₁ o₂
    obtain ⟨C, s, S, g, d, P⟩ := P'.join P₃ le_rfl le_rfl (by omega) (by omega) (by omega) (by omega) o₃
    have h9 : x₃' + 9 < n := by
      have : Clean n H p top 50 x₃' := by
        rcases G₃.2.2 with ⟨h, h'⟩ | ⟨h, h'⟩
        · rw [← h]; exact h'.1
        · exact h'.2.1
      exact (this x₃' ((Ball.zero _).mono (by omega))).2.1
    exact ⟨1, x₁, x₃', C, s, S, g, d, P, by omega, by omega, by omega, h9, .inl rfl⟩
end Pancake.Three
