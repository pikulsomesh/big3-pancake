import OverlapOrder3.Far
import OverlapOrder3.Lift
import OverlapOrder3.Cycle

/-! The set `J` near a far hexagon, moved up along a quotient whose kernel consists of powers of
the rotation `t` of the closed walk. -/

set_option linter.unusedSectionVars false

namespace Order3

open HexMap

universe u
variable {G G' : Type u} [Group G] [Fintype G] [DecidableEq G] [Group G'] [Fintype G'] [DecidableEq G']

namespace Trio

/-- `p` maps `T` to `T'`, and its kernel consists of powers of `t`. -/
structure Above (T : Trio G) (T' : Trio G') (p : G →* G') : Prop where
  surj : Function.Surjective p
  a : p T.a = T'.a
  b : p T.b = T'.b
  c : p T.c = T'.c
  χ : ∀ g, T'.χ (p g) = T.χ g
  ker : ∀ g, p g = 1 → ∃ i : ℤ, g = T.t ^ i

namespace Above
variable {T : Trio G} {T' : Trio G'} {p : G →* G'} (P : Above T T' p)
include P

lemma α (g : G) : p (T.zig.α g) = T'.zig.α (p g) := by
  change p (g * T.b) = p g * T'.b
  rw [map_mul, P.b]

lemma τ (g : G) : p (T.zig.τ g) = T'.zig.τ (p g) := by
  change p (T.tau g) = T'.tau (p g)
  rcases T.x1 g with h | h
  · rw [tau_e h, tau_e (by rw [P.χ, h]), map_mul, map_mul, P.a, P.b]
  · rw [tau_o h, tau_o (by rw [P.χ, h]), map_mul, map_mul, P.c, P.b]

lemma t (i : ℤ) : p (T.t ^ i) = T'.t ^ i := by
  rw [map_zpow, Trio.t, Trio.t]; simp only [map_mul, P.a, P.b, P.c]

lemma D (g : G) : g ∈ T.zig.D ↔ p g ∈ T'.zig.D := by
  rw [mem_D, mem_D]
  constructor
  · rintro ⟨i, rfl | rfl⟩
    · exact ⟨i, Or.inl (P.t i)⟩
    · exact ⟨i, Or.inr (by rw [map_mul, P.t, P.b])⟩
  · rintro ⟨i, h | h⟩
    · obtain ⟨j, hj⟩ := P.ker (g * (T.t ^ i)⁻¹) (by rw [map_mul, map_inv, P.t, h, mul_inv_cancel])
      exact ⟨j + i, Or.inl (by rw [zpow_add, ← hj, inv_mul_cancel_right])⟩
    · obtain ⟨j, hj⟩ := P.ker (g * (T.t ^ i * T.b)⁻¹) (by
        rw [map_mul, map_inv, map_mul, P.t, P.b, h, mul_inv_cancel])
      exact ⟨j + i, Or.inr (by rw [zpow_add, ← hj, mul_assoc _ (T.t ^ i), inv_mul_cancel_right])⟩

lemma φ (g : G) : p (T.zig.φ g) = T'.zig.φ (p g) := by rw [Zig.φ, Zig.φ, P.τ, P.α]
lemma ψ (g : G) : p (T.zig.ψ g) = T'.zig.ψ (p g) := by rw [Zig.ψ, Zig.ψ, P.α, P.τ, P.τ]

lemma C (g : G) : g ∈ T.zig.C ↔ p g ∈ T'.zig.C := by
  constructor
  · rintro ⟨d, hd, rfl | rfl | rfl⟩
    · exact ⟨_, (P.D _).1 hd, Or.inl rfl⟩
    · exact ⟨_, (P.D _).1 hd, Or.inr (Or.inl (P.φ d))⟩
    · exact ⟨_, (P.D _).1 hd, Or.inr (Or.inr (by rw [P.φ, P.φ]))⟩
  · rintro ⟨d, hd, h | h | h⟩
    · exact ⟨g, (P.D _).2 (h ▸ hd), Or.inl rfl⟩
    · exact ⟨T.zig.ψ g, (P.D _).2 (by rw [P.ψ, h, T'.zig.ψφ]; exact hd),
        Or.inr (Or.inl (T.zig.φψ g).symm)⟩
    · exact ⟨T.zig.ψ (T.zig.ψ g), (P.D _).2 (by rw [P.ψ, P.ψ, h, T'.zig.ψφ, T'.zig.ψφ]; exact hd),
        Or.inr (Or.inr (by rw [T.zig.φψ, T.zig.φψ]))⟩

lemma V (g : G) : g ∈ T.zig.V ↔ p g ∈ T'.zig.V := by
  rw [T.zig.mem_V, T'.zig.mem_V, P.C]

lemma cover : ∃ n, Cover T.zig T'.zig p n := by
  refine ⟨(Finset.univ.filter fun g => p g = 1).card, P.α, P.τ, P.V, fun x => ?_⟩
  obtain ⟨g, rfl⟩ := P.surj x
  refine Finset.card_nbij' (fun k => g⁻¹ * k) (fun k => g * k) ?_ ?_ ?_ ?_
  · intro k hk; simp at hk ⊢; rw [hk, inv_mul_cancel]
  · intro k hk; simp at hk ⊢; exact hk
  · intro k _; simp
  · intro k _; simp

lemma hx {x y : G} (e : T.zig.hx x = T.zig.hx y) : T'.zig.hx (p x) = T'.zig.hx (p y) := by
  rcases T.zig.hex_cases e with rfl | rfl | rfl
  · rfl
  · rw [P.τ, T'.zig.hex_t]
  · rw [P.τ, P.τ, T'.zig.hex_t, T'.zig.hex_t]

lemma two (h : G) (s : Bool) : p (two T h s) = Trio.two T' (p h) s := by
  cases s
  · exact P.τ h
  · rfl

lemma st (i : Bool) (g : G) : p (T.st i g) = T'.st i (p g) := by
  cases i
  · change p (T.zig.τ (T.zig.τ (T.zig.α g))) = T'.zig.τ (T'.zig.τ (T'.zig.α (p g)))
    rw [P.τ, P.τ, P.α]
  · change p (T.zig.τ (T.zig.α g)) = T'.zig.τ (T'.zig.α (p g))
    rw [P.τ, P.α]

lemma F7 {h g : G} (hg : g ∈ F7 T h) : p g ∈ Trio.F7 T' (p h) := by
  rcases mem_F7.1 hg with ⟨s, h1⟩ | ⟨s, w, h1, h2⟩
  · have := P.hx h1
    rw [P.α, P.two] at this
    exact mem_F7.2 (Or.inl ⟨s, this⟩)
  · have h1 := P.hx h1
    have h2 := P.hx h2
    rw [P.α, P.two] at h1
    rw [P.α] at h2
    exact mem_F7.2 (Or.inr ⟨s, _, h1, h2⟩)

/-- A Hamilton cycle upstairs with known edges near one hexagon. -/
theorem cycle {m : ℕ} (B : Big T' m) (hm : 4 ^ 1461 ≤ m) (hk : 181 ≤ orderOf T'.t)
    (K : SimpleGraph G) (hα : ∀ g, K.Adj g (T.zig.α g)) (hφ : ∀ g, K.Adj g (T.zig.φ g)) :
    ∃ (F : SimpleGraph G) (h x : G) (w : K.Walk x x), T.χ h = 1 ∧ Near T F h ∧
      w.IsHamiltonianCycle ∧ ∀ u v, s(u, v) ∈ w.edges ↔ F.Adj u v := by
  classical
  obtain ⟨h', hx', hV, hV', hn, S, hS, Tr, hc⟩ := exists_tree B hm hk
  obtain ⟨n, Q⟩ := P.cover
  obtain ⟨S₁, Tr₁, hm₁⟩ := Q.tree Tr hc
  obtain ⟨h, rfl⟩ := P.surj h'
  have hxh : T.χ h = 1 := by rw [← P.χ, hx']
  have e : ∀ s i, p (T.zig.α (T.st i (Trio.two T h s))) =
      T'.zig.α (T'.st i (Trio.two T' (p h) s)) := fun s i => by rw [P.α, P.st, P.two]
  have N := near (h := h) hxh Tr₁ (fun g hg => (P.V g).2 (hV (P.F7 hg)))
    (fun g hg => (P.V _).2 (by rw [P.α]; exact hV' _ (P.F7 hg)))
    (fun s i => (hm₁ _).2 (by
      rw [e, mem_hexUnion]
      exact hS (Finset.mem_image.2 ⟨(s, i), Finset.mem_univ _, rfl⟩)))
    (fun s i h1 => hn s i (by rw [← e]; exact P.hx h1))
  obtain ⟨x, w, hw, he⟩ := ham_edges (factor T.zig (hexUnion T.zig S₁)) K (by
    intro u v huv
    rcases huv with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [hα _, hφ _, (hφ _).symm]) (T.zig.factor_deg Tr₁) T.zig.base (T.zig.factor_conn Tr₁)
  exact ⟨_, h, x, w, hxh, N, hw, he⟩

end Above
end Trio
end Order3
