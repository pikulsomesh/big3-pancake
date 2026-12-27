import ShortRel.Switch

/-! A walk `s₀ a s₁ a ⋯` with `sₖ ∈ {b, c}` that closes up modulo a normal subgroup `N` inverted by
`a`, `b`, `c`, and visits different points modulo `N`. We switch all translates of the walk by `N` and
follow the new cycles (`lovasz/SIX_POINTS.md`, section 5). -/

namespace ShortRel

open HardCase PathTheorem
open TheoremD hiding Good Good.const Good.connected
open Classical

universe u

variable {G : Type u} [Group G] {a b c : G}

/-- The start of step `k`. -/
def start (a : G) (s : ℕ → G) : ℕ → G
  | 0 => 1
  | k + 1 => start a s k * s k * a

/-- The hypotheses on the walk with `r` steps. `(bc)^e ∈ N` exactly for the multiples `e` of `m`. -/
structure Arcs (a b c : G) (N : Subgroup G) (r : ℕ) (s : ℕ → G) (m : ℕ) (χ : G →* ℤˣ) : Prop where
  I : Invs a b c
  braid : a * b * a = b * a * b
  chi : χ a = -1 ∧ χ b = -1 ∧ χ c = -1
  even : ∀ n ∈ N, χ n = 1
  na : ∀ n ∈ N, a * n = n⁻¹ * a
  nb : ∀ n ∈ N, b * n = n⁻¹ * b
  nc : ∀ n ∈ N, c * n = n⁻¹ * c
  letters : ∀ k, s k = b ∨ s k = c
  distinct : ∀ k < r, ∀ l < r, ∀ n ∈ N, (start a s k)⁻¹ * n * start a s l ∈ Subgroup.closure {b, c} →
    k = l
  closed : start a s r ∈ N
  mpos : 0 < m
  hm : ∀ e : ℕ, (b * c) ^ e ∈ N ↔ m ∣ e

/-- `g` is an end of the edge of step `k`, or of a translate by `N`. -/
def IsEnd (a : G) (N : Subgroup G) (s : ℕ → G) (k : ℕ) (g : G) : Prop :=
  ∃ n ∈ N, g = n * start a s k ∨ g = n * start a s k * s k

/-- The edge left out at `g`. -/
noncomputable def out (a : G) (N : Subgroup G) (r : ℕ) (s : ℕ → G) (g : G) : G :=
  if h : ∃ k < r, IsEnd a N s k g then s h.choose else a

namespace Arcs
variable {N : Subgroup G} {r : ℕ} {s : ℕ → G} {m : ℕ} {χ : G →* ℤˣ} (A : Arcs a b c N r s m χ)
include A

local notation "p" => start a s

lemma ss (k : ℕ) : s k * s k = 1 := by
  rcases A.letters k with h | h <;> rw [h]
  exacts [A.I.b2, A.I.c2]

lemma sD (k : ℕ) : s k ∈ Subgroup.closure {b, c} := by
  rcases A.letters k with h | h <;> rw [h] <;> exact Subgroup.subset_closure (by simp)

lemma chi_s (k : ℕ) : χ (s k) = -1 := by
  rcases A.letters k with h | h <;> rw [h]
  exacts [A.chi.2.1, A.chi.2.2]

lemma chi_start (k : ℕ) : χ (p k) = 1 := by
  induction k with
  | zero => simp [start]
  | succ k ih => rw [start, map_mul, map_mul, ih, A.chi_s, A.chi.1]; decide

/-- `N` commutes with the starts. -/
lemma start_comm (k : ℕ) {n : G} (hn : n ∈ N) : p k * n = n * p k := by
  induction k generalizing n with
  | zero => simp [start]
  | succ k ih =>
    have h1 : s k * n⁻¹ = n * s k := by
      rcases A.letters k with h | h <;> rw [h]
      · rw [A.nb _ (N.inv_mem hn), inv_inv]
      · rw [A.nc _ (N.inv_mem hn), inv_inv]
    calc p (k + 1) * n = p k * s k * (a * n) := by simp only [start, mul_assoc]
      _ = p k * (s k * n⁻¹) * a := by rw [A.na n hn]; simp only [mul_assoc]
      _ = (p k * n) * s k * a := by rw [h1]; simp only [mul_assoc]
      _ = _ := by rw [ih hn]; simp only [start, mul_assoc]

lemma end_unique {g : G} {k l : ℕ} (hk : k < r) (hl : l < r) (h : IsEnd a N s k g)
    (h' : IsEnd a N s l g) : k = l := by
  obtain ⟨n, hn, h⟩ := h
  obtain ⟨n', hn', h'⟩ := h'
  have h1 : ∃ d ∈ Subgroup.closure {b, c}, g = n * p k * d := by
    rcases h with h | h
    exacts [⟨1, Subgroup.one_mem _, by rw [h, mul_one]⟩, ⟨_, A.sD k, h⟩]
  have h2 : ∃ d ∈ Subgroup.closure {b, c}, g = n' * p l * d := by
    rcases h' with h | h
    exacts [⟨1, Subgroup.one_mem _, by rw [h, mul_one]⟩, ⟨_, A.sD l, h⟩]
  obtain ⟨d, hd, e⟩ := h1
  obtain ⟨d', hd', e'⟩ := h2
  refine A.distinct k hk l hl (n⁻¹ * n') (N.mul_mem (N.inv_mem hn) hn') ?_
  have : (p k)⁻¹ * (n⁻¹ * n') * p l = d * d'⁻¹ := by
    have h3 : n * p k * d = n' * p l * d' := e.symm.trans e'
    rw [eq_mul_inv_iff_mul_eq]
    calc (p k)⁻¹ * (n⁻¹ * n') * p l * d' = (p k)⁻¹ * n⁻¹ * (n' * p l * d') := by
          simp only [mul_assoc]
      _ = d := by rw [← h3]; group
  rw [this]
  exact Subgroup.mul_mem _ hd (Subgroup.inv_mem _ hd')

lemma out_end {g : G} {k : ℕ} (hk : k < r) (h : IsEnd a N s k g) : out a N r s g = s k := by
  have h1 : ∃ k < r, IsEnd a N s k g := ⟨k, hk, h⟩
  rw [out, dite_eq_left h1, A.end_unique h1.choose_spec.1 hk h1.choose_spec.2 h]

omit A in
lemma out_a {g : G} (h : ¬ ∃ k < r, IsEnd a N s k g) : out a N r s g = a := by rw [out, dite_eq_right h]

lemma end_mul {g : G} {k : ℕ} (h : IsEnd a N s k g) : IsEnd a N s k (g * s k) := by
  obtain ⟨n, hn, rfl | rfl⟩ := h
  exacts [⟨n, hn, Or.inr rfl⟩, ⟨n, hn, Or.inl (by rw [mul_assoc, A.ss, mul_one])⟩]

omit A in
lemma end_left {g n : G} {k : ℕ} (hn : n ∈ N) (h : IsEnd a N s k g) : IsEnd a N s k (n * g) := by
  obtain ⟨n', hn', rfl | rfl⟩ := h
  exacts [⟨n * n', N.mul_mem hn hn', Or.inl (by rw [mul_assoc])⟩,
    ⟨n * n', N.mul_mem hn hn', Or.inr (by simp only [mul_assoc])⟩]

/-- An end is left by the edge `a` to an end again. -/
lemma end_a {g : G} {k : ℕ} (hk : k < r) (h : IsEnd a N s k g) : ∃ l < r, IsEnd a N s l (g * a) := by
  have hr : 0 < r := by omega
  obtain ⟨n, hn, rfl | rfl⟩ := h
  · have back : ∀ l, IsEnd a N s l (n * p (l + 1) * a) := fun l => ⟨n, hn, Or.inr (by
      rw [start]; simp only [mul_assoc, A.I.a2, mul_one])⟩
    rcases k with _ | k
    · refine ⟨r - 1, by omega, ?_⟩
      have h1 := end_left (n := (p r)⁻¹) (N.inv_mem A.closed) (back (r - 1))
      rw [show r - 1 + 1 = r by omega] at h1
      have h2 : (p r)⁻¹ * (n * p r * a) = n * p 0 * a := by
        rw [← A.start_comm r hn]; simp [start, mul_assoc]
      rwa [h2] at h1
    · exact ⟨k, by omega, back k⟩
  · have e : n * p k * s k * a = n * p (k + 1) := by simp only [start, mul_assoc]
    rw [e]
    by_cases hk' : k + 1 = r
    · refine ⟨0, hr, n * p r, N.mul_mem hn A.closed, Or.inl ?_⟩
      rw [hk']; simp [start]
    · exact ⟨k + 1, by omega, n, hn, Or.inl rfl⟩

lemma valid : Valid a b c (out a N r s) := by
  intro g
  by_cases h : ∃ k < r, IsEnd a N s k g
  · obtain ⟨k, hk, h⟩ := h
    rw [A.out_end hk h]
    refine ⟨?_, A.out_end hk (A.end_mul h)⟩
    rcases A.letters k with h | h <;> rw [h] <;> simp
  · rw [out_a h]
    refine ⟨Or.inl rfl, out_a ?_⟩
    rintro ⟨k, hk, h'⟩
    have := A.end_a hk h'
    rw [mul_assoc, A.I.a2, mul_one] at this
    exact h this

lemma out_left {n : G} (hn : n ∈ N) (g : G) : out a N r s (n * g) = out a N r s g := by
  by_cases h : ∃ k < r, IsEnd a N s k g
  · obtain ⟨k, hk, h⟩ := h
    rw [A.out_end hk h, A.out_end hk (end_left hn h)]
  · rw [out_a h, out_a]
    rintro ⟨k, hk, h'⟩
    have := end_left (N.inv_mem hn) h'
    rw [inv_mul_cancel_left] at this
    exact h ⟨k, hk, this⟩

/-- The new 2-factor. -/
noncomputable abbrev F (a b c : G) (N : Subgroup G) (r : ℕ) (s : ℕ → G) : SimpleGraph G :=
  fac a b c (out a N r s)

lemma reach_left {n : G} (hn : n ∈ N) {u v : G} (h : (F a b c N r s).Reachable u v) :
    (F a b c N r s).Reachable (n * u) (n * v) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons h _ ih =>
    refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) ih
    obtain ⟨t, ht, rfl, h1, -⟩ := Invs.adj_iff h
    rw [← mul_assoc]
    exact A.I.adj A.valid ht _ (by rw [A.out_left hn]; exact h1)

lemma edge {t : G} (ht : t = a ∨ t = b ∨ t = c) (g : G) (h : t ≠ out a N r s g) :
    (F a b c N r s).Reachable g (g * t) := (A.I.adj A.valid ht g h).reachable

/-- Along the walk: the edge `a` after step `k` is there. -/
lemma step_a {k : ℕ} (hk : k < r) : (F a b c N r s).Reachable (p k * s k) (p (k + 1)) := by
  refine A.edge (Or.inl rfl) _ ?_
  rw [A.out_end hk ⟨1, N.one_mem, Or.inr (by rw [one_mul])⟩]
  rcases A.letters k with h | h <;> rw [h]
  exacts [A.I.ab, A.I.ac]

/-- The letter of `{b, c}` that step `k` does not use. -/
noncomputable def other (b c : G) (s : ℕ → G) (k : ℕ) : G := if s k = b then c else b

lemma other_ne (k : ℕ) : other b c s k ≠ s k ∧ other b c s k ≠ a := by
  unfold other
  split_ifs with h
  · exact ⟨by rw [h]; exact A.I.bc.symm, A.I.ac.symm⟩
  · exact ⟨fun h' => h h'.symm, A.I.ab.symm⟩

lemma other_letter (k : ℕ) : other b c s k = b ∨ other b c s k = c := by
  unfold other; split_ifs <;> simp

lemma chi_other (k : ℕ) : χ (other b c s k) = -1 := by
  rcases A.other_letter k with h | h <;> rw [h]
  exacts [A.chi.2.1, A.chi.2.2]

/-- `(s's)^e ∈ N` exactly for the multiples of `m`. -/
lemma pow_mem (k e : ℕ) : (other b c s k * s k) ^ e ∈ N ↔ m ∣ e := by
  rw [← A.hm]
  unfold other
  rcases A.letters k with h | h
  · rw [ite_eq_left h, h]
    have : c * b = (b * c)⁻¹ := by
      rw [mul_inv_rev, inv_eq_of_mul_eq_one_left A.I.b2, inv_eq_of_mul_eq_one_left A.I.c2]
    rw [this, inv_pow, N.inv_mem_iff]
  · rw [ite_eq_right (by rw [h]; exact A.I.bc.symm), h]

/-- Points of `D`-cosets of the walk: an end above step `k` lies at step `k`. -/
lemma end_at {k l : ℕ} (hk : k < r) (hl : l < r) {n d : G} (hn : n ∈ N) (hd : d ∈ Subgroup.closure {b, c})
    (h : IsEnd a N s l (n * p k * d)) : l = k := by
  obtain ⟨n', hn', h⟩ := h
  have h2 : ∃ d' ∈ Subgroup.closure {b, c}, n * p k * d = n' * p l * d' := by
    rcases h with h | h
    exacts [⟨1, Subgroup.one_mem _, by rw [h, mul_one]⟩, ⟨_, A.sD l, h⟩]
  obtain ⟨d', hd', e⟩ := h2
  refine A.distinct l hl k hk (n'⁻¹ * n) (N.mul_mem (N.inv_mem hn') hn) ?_
  have : (p l)⁻¹ * (n'⁻¹ * n) * p k = d' * d⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    calc (p l)⁻¹ * (n'⁻¹ * n) * p k * d = (p l)⁻¹ * n'⁻¹ * (n * p k * d) := by
          simp only [mul_assoc]
      _ = d' := by rw [e]; group
  rw [this]
  exact Subgroup.mul_mem _ hd' (Subgroup.inv_mem _ hd)

lemma oD (k : ℕ) : other b c s k ∈ Subgroup.closure {b, c} := by
  rcases A.other_letter k with h | h <;> rw [h] <;> exact Subgroup.subset_closure (by simp)

/-- The edge `s'` is always there at the points of the walk. -/
lemma edge_other {k : ℕ} (hk : k < r) {n d : G} (hn : n ∈ N) (hd : d ∈ Subgroup.closure {b, c}) :
    (F a b c N r s).Reachable (n * p k * d) (n * p k * d * other b c s k) := by
  refine A.edge (Or.inr (A.other_letter k)) _ ?_
  by_cases h : ∃ l < r, IsEnd a N s l (n * p k * d)
  · obtain ⟨l, hl, h⟩ := h
    obtain rfl := A.end_at hk hl hn hd h
    rw [A.out_end hl h]; exact (A.other_ne l).1
  · rw [out_a h]; exact (A.other_ne k).2

/-- **The arc.** From the start of step `k` the new cycle runs the long way round. -/
lemma arc {k : ℕ} (hk : k < r) (e : ℕ) (he : e < m) :
    (F a b c N r s).Reachable (p k) (p k * (other b c s k * s k) ^ e) ∧
    (F a b c N r s).Reachable (p k) (p k * (other b c s k * s k) ^ e * other b c s k) := by
  set t := other b c s k with ht
  have hp : ∀ e, (t * s k) ^ e ∈ Subgroup.closure {b, c} := fun e =>
    Subgroup.pow_mem _ (Subgroup.mul_mem _ (A.oD k) (A.sD k)) e
  have h2 : ∀ e, (F a b c N r s).Reachable (p k * (t * s k) ^ e) (p k * (t * s k) ^ e * t) :=
    fun e => by simpa using A.edge_other hk N.one_mem (hp e)
  induction e with
  | zero => exact ⟨by simp, by simpa using h2 0⟩
  | succ e ih =>
    have h1 : (F a b c N r s).Reachable (p k) (p k * (t * s k) ^ (e + 1)) := by
      refine (ih (by omega)).2.trans ?_
      have e1 : p k * (t * s k) ^ (e + 1) = p k * (t * s k) ^ e * t * s k := by
        rw [pow_succ]; simp only [mul_assoc]
      rw [e1]
      refine A.edge (Or.inr (A.letters k)) _ ?_
      rw [out_a]
      · rcases A.letters k with h | h <;> rw [h]
        exacts [A.I.ab.symm, A.I.ac.symm]
      rintro ⟨l, hl, h⟩
      have h3 : p k * (t * s k) ^ e * t = 1 * p k * ((t * s k) ^ e * t) := by
        simp only [one_mul, mul_assoc]
      rw [h3] at h
      obtain rfl := A.end_at hk hl N.one_mem (Subgroup.mul_mem _ (hp e) (A.oD k)) h
      obtain ⟨n, hn, h | h⟩ := h
      · have h4 := congrArg χ h
        simp only [map_mul, map_pow, map_one, A.even n hn, A.chi_start, ht, A.chi_other, A.chi_s,
          one_mul] at h4
        revert h4; simp
      · have h5 : (t * s l) ^ (e + 1) = n := by
          have h6 := congrArg (fun x => (p l)⁻¹ * x * s l) h
          simp only [one_mul] at h6
          rw [← A.start_comm l hn] at h6
          rw [pow_succ]
          simpa [mul_assoc, A.ss] using h6
        have h7 := (A.pow_mem l (e + 1)).1 (by rw [← ht, h5]; exact hn)
        exact absurd (Nat.le_of_dvd (by omega) h7) (by omega)
    exact ⟨h1, h1.trans (h2 _)⟩

/-- One step of the new cycle: it reaches the next start, moved by `(s's)^m ∈ N`. -/
lemma step {k : ℕ} (hk : k < r) :
    (F a b c N r s).Reachable (p k) ((other b c s k * s k) ^ m * p (k + 1)) := by
  set t := other b c s k with ht
  have hn : (t * s k) ^ m ∈ N := (A.pow_mem k m).2 dvd_rfl
  have h1 := (A.arc hk (m - 1) (by have := A.mpos; omega)).2
  have h2 : p k * (t * s k) ^ (m - 1) * t = (t * s k) ^ m * (p k * s k) := by
    rw [← mul_assoc, ← A.start_comm k hn]
    conv_rhs => rw [show m = m - 1 + 1 by have := A.mpos; omega, pow_succ]
    simp only [mul_assoc, A.ss, mul_one]
  rw [← ht, h2] at h1
  exact h1.trans (A.reach_left hn (A.step_a hk))

/-- Every vertex above the point of step `k` is joined to a translate of the start. -/
lemma above {k : ℕ} (hk : k < r) {d : G} (hd : d ∈ Subgroup.closure {b, c}) :
    ∃ n ∈ N, (F a b c N r s).Reachable (n * p k) (p k * d) := by
  have move : ∀ d ∈ Subgroup.closure {b, c}, (∃ n ∈ N, (F a b c N r s).Reachable (n * p k) (p k * d)) →
      ∀ y, (y = b ∨ y = c) → ∃ n ∈ N, (F a b c N r s).Reachable (n * p k) (p k * (d * y)) := by
    rintro d hd ⟨n, hn, h⟩ y hy
    by_cases hyo : y = other b c s k
    · refine ⟨n, hn, h.trans ?_⟩
      have := A.edge_other hk N.one_mem hd
      rw [one_mul] at this
      rw [← mul_assoc, hyo]; exact this
    have hys : y = s k := by
      unfold other at hyo
      rcases A.letters k with h' | h' <;> rcases hy with hy | hy
      · rw [hy, h']
      · rw [ite_eq_left h'] at hyo; exact absurd hy hyo
      · rw [ite_eq_right (by rw [h']; exact A.I.bc.symm)] at hyo; exact absurd hy hyo
      · rw [hy, h']
    subst hys
    by_cases he : ∃ l < r, IsEnd a N s l (p k * d)
    · obtain ⟨l, hl, he⟩ := he
      have hlk := A.end_at (d := d) hk hl N.one_mem hd (by rwa [one_mul])
      subst hlk
      obtain ⟨n', hn', he⟩ := he
      -- the arc joins both ends, up to `N`
      set z := (other b c s l * s l) ^ m with hz
      have hzN : z ∈ N := (A.pow_mem l m).2 dvd_rfl
      have h1 := (A.arc hk (m - 1) (by have := A.mpos; omega)).2
      have h2 : p l * (other b c s l * s l) ^ (m - 1) * other b c s l = z * (p l * s l) := by
        rw [← mul_assoc, ← A.start_comm l hzN, hz]
        conv_rhs => rw [show m = m - 1 + 1 by have := A.mpos; omega, pow_succ]
        simp only [mul_assoc, A.ss, mul_one]
      rw [h2] at h1
      rcases he with he | he
      · refine ⟨n' * z⁻¹, N.mul_mem hn' (N.inv_mem hzN), ?_⟩
        have := A.reach_left (N.mul_mem hn' (N.inv_mem hzN)) h1
        have e : n' * z⁻¹ * (z * (p l * s l)) = p l * (d * s l) := by
          rw [← mul_assoc (p l), he]; group
        rwa [e] at this
      · refine ⟨n', hn', ?_⟩
        have e : p l * (d * s l) = n' * p l := by
          rw [← mul_assoc, he, mul_assoc _ (s l), A.ss, mul_one]
        rw [e]
    · refine ⟨n, hn, h.trans ?_⟩
      rw [← mul_assoc]
      refine A.edge (Or.inr hy) _ ?_
      rw [out_a he]
      rcases hy with h | h <;> rw [h]
      exacts [A.I.ab.symm, A.I.ac.symm]
  induction hd using Subgroup.closure_induction_right with
  | one => exact ⟨1, N.one_mem, by simp⟩
  | mul_right x hx y hy h => exact move x hx h y (by simpa using hy)
  | mul_inv_cancel x hx y hy h =>
    have hy' : y = b ∨ y = c := by simpa using hy
    have : y⁻¹ = y := by
      rcases hy' with rfl | rfl
      exacts [inv_eq_of_mul_eq_one_left A.I.b2, inv_eq_of_mul_eq_one_left A.I.c2]
    rw [this]; exact move x hx h y hy'

end Arcs
end ShortRel
