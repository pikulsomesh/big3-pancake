import HardCase.EitherParity
import ShortRel.Lift

/-! Short loops of a quotient (`lovasz/NORMAL_LIFTS.md`, section 5). A short closed walk of points in
`Cay(G/N)` gives a Hamilton cycle of `Cay(G)`, for normal subgroups `N` of any order, even or odd. -/

namespace NormalLift

open HardCase ShortRel

universe u v

variable {G : Type u} [Group G] {H : Type v} [Group H] {a b c : G} {D : Subgroup G}

/-- The letters `x₀, …, x_{r-1}` repeated without end. -/
def rep (r : ℕ) (x : ℕ → G) : ℕ → G := fun i => x (i % r)

lemma walk_rep {r : ℕ} (x : ℕ → G) (j : ℕ) :
    ∀ i ≤ r, walk a (rep r x) (r * j + i) = walk a x r ^ j * walk a x i := by
  have step : ∀ j, walk a (rep r x) (r * j) = walk a x r ^ j →
      ∀ i ≤ r, walk a (rep r x) (r * j + i) = walk a x r ^ j * walk a x i := by
    intro j hj i
    induction i with
    | zero => intro _; rw [add_zero, hj]; simp [walk]
    | succ i ih =>
      intro hi
      have h1 : rep r x (r * j + i) = x i := by
        simp only [rep, Nat.mul_add_mod, Nat.mod_eq_of_lt (show i < r by omega)]
      rw [← add_assoc, walk, ih (by omega), h1, walk]
      simp only [mul_assoc]
  refine step j ?_
  induction j with
  | zero => simp [walk]
  | succ j ih => rw [Nat.mul_succ, step j ih r le_rfl, pow_succ]

lemma map_walk (φ : G →* H) (x : ℕ → G) (n : ℕ) :
    φ (walk a x n) = walk (φ a) (φ ∘ x) n := by
  induction n with
  | zero => simp [walk]
  | succ n ih => simp only [walk, map_mul, ih, Function.comp]

/-- A loop of the quotient, run through as often as the order of its voltage `w`, is a loop
of `G` that repeats no point. -/
lemma shortWalk_rep [Finite G] {φ : G →* H} (hND : ∀ n ∈ φ.ker, n ∈ D → n = 1) {r : ℕ}
    {x : ℕ → G} (hr : 0 < r) (hx : ∀ i, x i = b ∨ x i = c)
    (W : ShortWalk (φ a) (φ b) (φ c) (D.map φ) r (φ ∘ x)) :
    ShortWalk a b c D (r * orderOf (walk a x r)) (rep r x) := by
  set w := walk a x r with hw
  have hwk : w ∈ φ.ker := by rw [MonoidHom.mem_ker, hw, map_walk, W.closed]
  refine ⟨fun i => hx _, ?_, ?_⟩
  · have := walk_rep (a := a) (r := r) x (orderOf w) 0 (Nat.zero_le _)
    rw [add_zero] at this
    rw [this, ← hw, pow_orderOf_eq_one]; simp [walk]
  have key : ∀ i < r * orderOf w, walk a (rep r x) i = w ^ (i / r) * walk a x (i % r) := by
    intro i _
    conv_lhs => rw [← Nat.div_add_mod i r]
    exact walk_rep x _ _ (Nat.mod_lt _ hr).le
  intro i hi j hj h
  rw [key i hi, key j hj] at h
  have h1 : i % r = j % r := by
    refine W.distinct _ (Nat.mod_lt _ hr) _ (Nat.mod_lt _ hr) ?_
    have h2 := congrArg (down φ D) h
    simpa only [down_mk, map_mul, map_pow, MonoidHom.mem_ker.1 hwk, one_pow, one_mul,
      map_walk] using h2
  rw [h1] at h
  have h2 := QuotientGroup.eq.1 h
  set p := walk a x (j % r)
  have h3 : (w ^ (i / r) * p)⁻¹ * (w ^ (j / r) * p) = p⁻¹ * ((w ^ (i / r))⁻¹ * w ^ (j / r)) * p := by
    group
  rw [h3] at h2
  have h4 := hND _ (by
    have := (MonoidHom.normal_ker φ).conj_mem _
      (φ.ker.mul_mem (φ.ker.inv_mem (φ.ker.pow_mem hwk (i / r))) (φ.ker.pow_mem hwk (j / r))) p⁻¹
    simpa only [inv_inv] using this) h2
  have h5 : w ^ (i / r) = w ^ (j / r) := by
    have h6 : (w ^ (i / r))⁻¹ * w ^ (j / r) = 1 := by
      have := congrArg (fun y => p * y * p⁻¹) h4
      simpa [mul_assoc] using this
    exact (inv_mul_eq_one.1 h6)
  have h6 : i / r = j / r := pow_injOn_Iio_orderOf
    (Set.mem_Iio.2 (Nat.div_lt_of_lt_mul hi)) (Set.mem_Iio.2 (Nat.div_lt_of_lt_mul hj)) h5
  rw [← Nat.div_add_mod i r, ← Nat.div_add_mod j r, h1, h6]

/-- A point of `G` has at least as many neighbours as a point of the quotient. -/
lemma degree_le [Finite G] (φ : G →* H) :
    (nbrs (φ a) (D.map φ)).ncard ≤ (nbrs a D).ncard := by
  have h : nbrs (φ a) (D.map φ) ⊆ down φ D '' nbrs a D := by
    rintro p ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [down_mk, map_mul]⟩
  exact (Set.ncard_le_ncard h (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))

/-- **Theorem 4** (short loops with small voltage). `w = a x₀ ⋯ a x_{r-1}` with every
`xᵢ ∈ {b, c}` is trivial in the quotient, the `r` points of the walk are different there, `N ∩ ⟨b, c⟩ = 1`
for the kernel `N`, and `12 r |w| ≤ d` for the number `d` of neighbours of a point of the
quotient. Both letters occur, or `r |w|` is even. -/
theorem hamilton_of_short_loop [Fintype G] [DecidableEq G]
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (φ : G →* H) (hND : ∀ n ∈ φ.ker, n ∈ Subgroup.closure {b, c} → n = 1)
    (r : ℕ) (x : ℕ → G) (hx : ∀ i, x i = b ∨ x i = c)
    (W : ShortWalk (φ a) (φ b) (φ c) ((Subgroup.closure {b, c}).map φ) r (φ ∘ x))
    (hmix : ((∃ i < r, x i = b) ∧ ∃ i < r, x i = c) ∨ Even (r * orderOf (walk a x r)))
    (hr4 : 4 ≤ r) (hd : 12 * (r * orderOf (walk a x r)) ≤
      (nbrs (φ a) ((Subgroup.closure {b, c}).map φ)).ncard) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have W' := shortWalk_rep hND (by omega) hx W
  have hd' := hd.trans (degree_le (a := a) (D := Subgroup.closure {b, c}) φ)
  have ho : 0 < orderOf (walk a x r) := orderOf_pos _
  have h4 : 4 ≤ r * orderOf (walk a x r) := hr4.trans (Nat.le_mul_of_pos_right _ ho)
  rcases hmix with ⟨⟨i, hi, hib⟩, j, hj, hjc⟩ | he
  · have hlt : ∀ i < r, i < r * orderOf (walk a x r) := fun i hi =>
      hi.trans_le (Nat.le_mul_of_pos_right _ ho)
    refine mixed_walk_cycle a b c ha hb hc hab hac hbc hgen h3 _ _ W'
      ⟨i, hlt i hi, ?_⟩ ⟨j, hlt j hj, ?_⟩ h4 hd'
    · rw [rep, Nat.mod_eq_of_lt hi, hib]
    · rw [rep, Nat.mod_eq_of_lt hj, hjc]
  · exact corollaryH_words a b c ha hb hc hab hac hbc hgen h3 _ _ W' he h4 hd'

/-- **Corollary.** The same with `12 r |N| ≤ d` and a word that uses both letters. -/
theorem hamilton_of_small_kernel [Fintype G] [DecidableEq G]
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (φ : G →* H) (hND : ∀ n ∈ φ.ker, n ∈ Subgroup.closure {b, c} → n = 1)
    (r : ℕ) (x : ℕ → G) (hx : ∀ i, x i = b ∨ x i = c)
    (W : ShortWalk (φ a) (φ b) (φ c) ((Subgroup.closure {b, c}).map φ) r (φ ∘ x))
    (hxb : ∃ i < r, x i = b) (hxc : ∃ i < r, x i = c)
    (hr4 : 4 ≤ r) (hd : 12 * (r * Nat.card φ.ker) ≤
      (nbrs (φ a) ((Subgroup.closure {b, c}).map φ)).ncard) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hwk : walk a x r ∈ φ.ker := by rw [MonoidHom.mem_ker, map_walk, W.closed]
  have h1 : orderOf (walk a x r) ≤ Nat.card φ.ker := by
    have := orderOf_dvd_natCard (⟨_, hwk⟩ : φ.ker)
    rw [Subgroup.orderOf_mk] at this
    exact Nat.le_of_dvd Nat.card_pos this
  refine hamilton_of_short_loop ha hb hc hab hac hbc hgen h3 φ hND r x hx W (Or.inl ⟨hxb, hxc⟩) hr4
    (le_trans ?_ hd)
  gcongr

/-- A forest of the quotient lifts, if the kernel meets `D` trivially. -/
lemma lift_forest_free [Fintype G] [Finite H] {φ : G →* H} (hφ : Function.Surjective φ)
    (hND : ∀ n ∈ φ.ker, n ∈ D → n = 1)
    {P : Set (H ⧸ D.map φ)} (hP : P.Nonempty) {S : Finset H}
    (hS : JoinsAll (φ a) (φ b) P S) (hc : 2 * S.card + P.ncard = Nat.card (H ⧸ D.map φ)) :
    ∃ T : Finset G, JoinsAll a b (down φ D ⁻¹' P) T ∧
      2 * T.card + (down φ D ⁻¹' P).ncard = Nat.card (G ⧸ D) := by
  classical
  choose σ hσ using hφ
  have : Fintype φ.ker := Fintype.ofFinite _
  let f : H × φ.ker → G := fun x => σ x.1 * x.2.1
  have hφf : ∀ x, φ (f x) = x.1 := fun x => by
    simp only [f, map_mul, hσ, MonoidHom.mem_ker.1 x.2.2, mul_one]
  have hf : Function.Injective f := by
    intro x y h
    have h1 : x.1 = y.1 := by rw [← hφf, ← hφf, h]
    refine Prod.ext h1 (Subtype.ext ?_)
    simp only [f, h1] at h
    exact mul_left_cancel h
  let T : Finset G := (S ×ˢ (Finset.univ : Finset φ.ker)).image f
  have hT : ∀ g : G, φ g ∈ S → g ∈ T := by
    intro g hg
    have hn : (σ (φ g))⁻¹ * g ∈ φ.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, hσ]; simp
    exact Finset.mem_image.2 ⟨(φ g, ⟨_, hn⟩), Finset.mem_product.2 ⟨hg, Finset.mem_univ _⟩,
      by simp only [f]; group⟩
  refine ⟨T, ?_, ?_⟩
  · intro R hR
    let good : H ⧸ D.map φ → Prop := fun p => ∀ q, down φ D q = p → ∀ z ∈ down φ D ⁻¹' P, R q z
    have h1 : ∀ p ∈ P, good p := fun p hp q hq z hz =>
      hR.1 q (by rw [Set.mem_preimage, hq]; exact hp) z hz
    have key : ∀ x y : G, (∀ g : G, φ g ∈ S → R (g * x : G) (g * y : G)) → ∀ h ∈ S,
        good (h * φ x : H) → good (h * φ y : H) := by
      intro x y hxy h hh hg q hq z hz
      obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective q
      have h2 : ((φ (σ h * y) : H) : H ⧸ D.map φ) = φ g₀ := by rw [map_mul, hσ]; exact hq.symm
      obtain ⟨n, hn, h3⟩ := down_eq.1 h2
      let g := σ h * y * n * y⁻¹
      have hg1 : φ g = h := by
        simp only [g, map_mul, hσ, MonoidHom.mem_ker.1 hn, map_inv]; group
      have h4 : g * y = σ h * y * n := by simp only [g]; group
      rw [h3, ← h4]
      exact R.trans (R.symm (hxy g (by rwa [hg1]))) (hg _ (by rw [down_mk, map_mul, hg1]) z hz)
    let R' : Setoid (H ⧸ D.map φ) := ⟨fun p q => good p ↔ good q,
      ⟨fun _ => Iff.rfl, fun h => h.symm, fun h h' => h.trans h'⟩⟩
    have hR' : ∀ x y, R' x y := by
      refine hS R' ⟨fun x hx y hy => iff_of_true (h1 x hx) (h1 y hy), fun h hh => ⟨?_, ?_⟩⟩
      · have e : ∀ g : G, φ g ∈ S → R (g * 1 : G) (g * a : G) := fun g hg => by
          rw [mul_one]; exact (hR.2 g (hT g hg)).1
        have k1 := key 1 a e h hh
        have k2 := key a 1 (fun g hg => R.symm (e g hg)) h hh
        rw [map_one, mul_one] at k1 k2
        exact ⟨k1, k2⟩
      · have e : ∀ g : G, φ g ∈ S → R (g * 1 : G) (g * (b * a) : G) := fun g hg => by
          rw [mul_one, ← mul_assoc]; exact (hR.2 g (hT g hg)).2
        have k1 := key 1 (b * a) e h hh
        have k2 := key (b * a) 1 (fun g hg => R.symm (e g hg)) h hh
        rw [map_one, mul_one, map_mul, ← mul_assoc] at k1 k2
        exact ⟨k1, k2⟩
    obtain ⟨p₀, hp₀⟩ := hP
    obtain ⟨h₀, rfl⟩ := QuotientGroup.mk_surjective p₀
    have hz : ((σ h₀ : G) : G ⧸ D) ∈ down φ D ⁻¹' P := by
      rw [Set.mem_preimage, down_mk, hσ]; exact hp₀
    have hall : ∀ q, R q (σ h₀ : G) := fun q =>
      ((hR' _ (down φ D q)).1 (h1 _ hp₀)) q rfl _ hz
    exact fun x y => R.trans (hall x) (R.symm (hall y))
  · have h0 : D.subgroupOf φ.ker = ⊥ := by
      rw [eq_bot_iff]
      intro n hn
      exact Subgroup.mem_bot.2 (Subtype.ext (hND n.1 n.2 (Subgroup.mem_subgroupOf.1 hn)))
    have hdeg : deg φ D = Nat.card φ.ker := by
      have h := Subgroup.index_bot (G := φ.ker)
      rw [← h0] at h
      exact h
    have h1 : T.card = S.card * deg φ D := by
      rw [Finset.card_image_of_injective _ hf, Finset.card_product, Finset.card_univ, hdeg,
        ← Nat.card_eq_fintype_card]
    rw [h1, card_preimage fun h => ⟨σ h, hσ h⟩, card_points (φ := φ) fun h => ⟨σ h, hσ h⟩, ← hc]
    ring

/-- The loop generates the kernel, and there is a forest around the loop in the quotient. -/
theorem hamilton_of_loop_forest [Fintype G] [DecidableEq G] [Finite H]
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h3 : (a * b) ^ 3 = 1)
    (φ : G →* H) (hφ : Function.Surjective φ)
    (hND : ∀ n ∈ φ.ker, n ∈ Subgroup.closure {b, c} → n = 1)
    (r : ℕ) (x : ℕ → G) (hx : ∀ i, x i = b ∨ x i = c)
    (W : ShortWalk (φ a) (φ b) (φ c) ((Subgroup.closure {b, c}).map φ) r (φ ∘ x))
    (hk : φ.ker = Subgroup.zpowers (walk a x r)) (hr4 : 4 ≤ r) {S : Finset H}
    (hS : JoinsAll (φ a) (φ b) (walkPoints (φ a) ((Subgroup.closure {b, c}).map φ) r (φ ∘ x) : Set (H ⧸ (Subgroup.closure {b, c}).map φ)) S)
    (hS' : 2 * S.card + (walkPoints (φ a) ((Subgroup.closure {b, c}).map φ) r (φ ∘ x)).card = Nat.card (H ⧸ (Subgroup.closure {b, c}).map φ)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  classical
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  have : Fintype H := Fintype.ofFinite H
  set D := Subgroup.closure {b, c} with hD
  have hr0 : 0 < r := by omega
  have hcard := W.card_points
  obtain ⟨T, hT, hT'⟩ := lift_forest_free hφ hND
    (P := (walkPoints (φ a) (D.map φ) r (φ ∘ x) : Set (H ⧸ D.map φ)))
    (Finset.coe_nonempty.2 (Finset.card_pos.1 (by omega))) hS (by rwa [Set.ncard_coe_finset])
  have W' := shortWalk_rep hND hr0 hx W
  set w := walk a x r with hw
  have hwk : w ∈ φ.ker := by rw [hk]; exact Subgroup.mem_zpowers _
  have ho : 0 < orderOf w := orderOf_pos _
  -- the loop of `G` visits exactly the points above the loop of the quotient
  have habove : down φ D ⁻¹' (walkPoints (φ a) (D.map φ) r (φ ∘ x) : Set (H ⧸ D.map φ)) =
      (walkPoints a D (r * orderOf w) (rep r x) : Set (G ⧸ D)) := by
    ext p
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
    rw [Set.mem_preimage, down_mk, Finset.mem_coe, Finset.mem_coe, mem_walkPoints, mem_walkPoints]
    constructor
    · rintro ⟨i, hi, h⟩
      rw [← map_walk] at h
      obtain ⟨n, hn, h1⟩ := down_eq.1 h.symm
      have h2 := (MonoidHom.normal_ker φ).conj_mem n hn (walk a x i)
      rw [hk] at h2
      obtain ⟨k, hkw⟩ := (mem_powers_iff_mem_zpowers (x := w)).2 h2
      change w ^ k = _ at hkw
      refine ⟨r * (k % orderOf w) + i, ?_, ?_⟩
      · have h5 := Nat.mod_lt k ho
        calc r * (k % orderOf w) + i < r * (k % orderOf w) + r := by omega
          _ = r * (k % orderOf w + 1) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ h5
      · rw [walk_rep x _ i hi.le, ← hw, pow_mod_orderOf, hkw, h1]
        congr 1; group
    · rintro ⟨i, -, h⟩
      refine ⟨i % r, Nat.mod_lt _ hr0, ?_⟩
      have h1 := congrArg (down φ D) h
      rw [down_mk, down_mk, ← Nat.div_add_mod i r, walk_rep x _ _ (Nat.mod_lt _ hr0).le, ← hw,
        map_mul, map_pow, MonoidHom.mem_ker.1 hwk, one_pow, one_mul, map_walk] at h1
      exact h1
  rw [habove] at hT hT'
  rw [Set.ncard_coe_finset] at hT'
  exact W'.hamiltonian (Nat.mul_pos hr0 ho) I braid hT hT'

/-- The loop generates the kernel, has an even number of steps, and the quotient has an even
number of points. -/
theorem hamilton_of_generating_loop [Fintype G] [DecidableEq G] [Finite H]
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (φ : G →* H) (hφ : Function.Surjective φ)
    (hND : ∀ n ∈ φ.ker, n ∈ Subgroup.closure {b, c} → n = 1)
    (r : ℕ) (x : ℕ → G) (hx : ∀ i, x i = b ∨ x i = c)
    (W : ShortWalk (φ a) (φ b) (φ c) ((Subgroup.closure {b, c}).map φ) r (φ ∘ x))
    (hk : φ.ker = Subgroup.zpowers (walk a x r)) (hr : Even r)
    (hv : Even (Nat.card (H ⧸ (Subgroup.closure {b, c}).map φ)))
    (hr4 : 4 ≤ r) (hd : 8 * r ≤ (nbrs (φ a) ((Subgroup.closure {b, c}).map φ)).ncard) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  classical
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  have : Fintype H := Fintype.ofFinite H
  set D := Subgroup.closure {b, c} with hD
  have hr0 : 0 < r := by omega
  have hm : ∀ {y z : G}, y * z = 1 → φ y * φ z = 1 := fun h => by rw [← map_mul, h, map_one]
  have PH : Pts (φ a) (φ b) (φ c) (D.map φ) :=
    ⟨⟨hm I.a2, hm I.b2, by simp only [← map_mul, braid],
      Subgroup.mem_map_of_mem _ (Subgroup.subset_closure (by simp))⟩, hm I.c2,
      by rw [hD, MonoidHom.map_closure, Set.image_pair],
      by
        have h1 := congrArg (Subgroup.map φ) hgen
        rwa [MonoidHom.map_closure, Subgroup.map_top_of_surjective φ hφ, Set.image_insert_eq,
          Set.image_pair] at h1,
      notMem_of_degree (by omega)⟩
  have hcard := W.card_points
  obtain ⟨S, hS, hS'⟩ := contraction_eighth PH hv (Z := walkPoints (φ a) _ r (φ ∘ x))
    (by rwa [hcard]) (by rwa [hcard]) (by rwa [hcard])
  exact hamilton_of_loop_forest ha hb hc hab hac hbc h3 φ hφ hND r x hx W hk hr4 hS hS'

/-- **Theorem 5** (long loops). `w = a x₀ ⋯ a x_{r-1}` with every `xᵢ ∈ {b, c}` generates a normal
subgroup `N` with `N ∩ ⟨b, c⟩ = 1`, the `r` points of the walk are different in `G/N`, and `r` or `|w|` is
even. If `4 ≤ r ≤ d/16` for the number `d` of neighbours of a point of `G/N`, there is a
Hamilton cycle. The order of `w` does not matter. -/
theorem hamilton_of_normal_loop [Fintype G] [DecidableEq G] [Finite H]
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (φ : G →* H) (hφ : Function.Surjective φ)
    (hND : ∀ n ∈ φ.ker, n ∈ Subgroup.closure {b, c} → n = 1)
    (r : ℕ) (x : ℕ → G) (hx : ∀ i, x i = b ∨ x i = c)
    (W : ShortWalk (φ a) (φ b) (φ c) ((Subgroup.closure {b, c}).map φ) r (φ ∘ x))
    (hk : φ.ker = Subgroup.zpowers (walk a x r))
    (hpar : Even r ∨ Even (orderOf (walk a x r)))
    (hr4 : 4 ≤ r) (hd : 16 * r ≤ (nbrs (φ a) ((Subgroup.closure {b, c}).map φ)).ncard) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  classical
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  by_cases hvG : Even (Nat.card (G ⧸ Subgroup.closure {b, c}))
  swap
  · exact cycle_of_odd I ha hb hc hgen h3 hvG
  set D := Subgroup.closure {b, c} with hD
  set w := walk a x r with hw
  have hwk : w ∈ φ.ker := by rw [hk]; exact Subgroup.mem_zpowers _
  by_cases ho : Even (orderOf w)
  · -- use the loop twice
    have hn : (Subgroup.zpowers (w ^ 2)).Normal := by
      refine ⟨fun n hn g => ?_⟩
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hn
      have h1 := (MonoidHom.normal_ker φ).conj_mem w hwk g
      rw [hk] at h1
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 h1
      refine Subgroup.mem_zpowers_iff.2 ⟨j * k, ?_⟩
      rw [← conj_zpow, ← conj_pow, ← hj, zpow_mul]
      congr 1
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
    let K := Subgroup.zpowers (w ^ 2)
    let π : G →* G ⧸ K := QuotientGroup.mk' K
    have hπk : π.ker = K := QuotientGroup.ker_mk' K
    have hπ : Function.Surjective π := QuotientGroup.mk'_surjective K
    have hle : K ≤ φ.ker := Subgroup.zpowers_le.2 (φ.ker.pow_mem hwk 2)
    let ψ : G ⧸ K →* H := QuotientGroup.lift K φ hle
    have hψ : ∀ g, ψ (π g) = φ g := fun g => rfl
    have hψs : Function.Surjective ψ := fun h => by
      obtain ⟨g, rfl⟩ := hφ h; exact ⟨π g, rfl⟩
    have hmap : (D.map π).map ψ = D.map φ := by rw [Subgroup.map_map]; rfl
    have hw1 : π w ≠ 1 := by
      intro h
      have h1 : w ∈ K := by rw [← hπk]; exact h
      obtain ⟨k, hk'⟩ := Subgroup.mem_zpowers_iff.1 h1
      have h2 : w ^ (2 * k - 1) = 1 := by
        rw [zpow_sub, zpow_mul, zpow_one, zpow_ofNat, hk', mul_inv_cancel]
      have h4 := orderOf_dvd_iff_zpow_eq_one.2 h2
      obtain ⟨m, hm⟩ := ho
      obtain ⟨l, hl⟩ := h4
      rw [hm] at hl
      push_cast at hl
      have : (2 : ℤ) ∣ 1 := ⟨k - m * l, by linarith⟩
      norm_num at this
    have hw2 : π w ^ 2 = 1 := by
      rw [← map_pow]
      have : w ^ 2 ∈ π.ker := by rw [hπk]; exact Subgroup.mem_zpowers _
      exact this
    have how : orderOf (π w) = 2 := orderOf_eq_prime hw2 hw1
    have hND' : ∀ n ∈ ψ.ker, n ∈ D.map π → n = 1 := by
      rintro n hn ⟨d, hd', rfl⟩
      rw [hND d hn hd', map_one]
    have W1 : ShortWalk (π a) (π b) (π c) (D.map π) (r * orderOf (walk (π a) (π ∘ x) r))
        (rep r (π ∘ x)) := by
      refine shortWalk_rep (φ := ψ) hND' (by omega)
        (fun i => (hx i).imp (congrArg π) (congrArg π)) ?_
      rw [hmap]; exact W
    rw [← map_walk, ← hw, how] at W1
    have hrep : walk a (rep r x) (r * 2) = w ^ 2 := by
      have := walk_rep (a := a) (r := r) x 2 0 (Nat.zero_le _)
      rw [add_zero] at this
      rw [this, ← hw]; simp [walk]
    refine hamilton_of_generating_loop ha hb hc hab hac hbc hgen h3 π hπ
      (fun n hn => hND n (hle (hπk ▸ hn))) (r * 2) (rep r x) (fun i => hx _) W1
      (by rw [hrep, hπk]) ⟨r, by ring⟩ ?_ (by omega) ?_
    · have h1 : deg ψ (D.map π) = Nat.card ψ.ker := by
        have h0 : (D.map π).subgroupOf ψ.ker = ⊥ := by
          rw [eq_bot_iff]
          intro n hn
          exact Subgroup.mem_bot.2 (Subtype.ext (hND' n.1 n.2 (Subgroup.mem_subgroupOf.1 hn)))
        have h := Subgroup.index_bot (G := ψ.ker)
        rw [← h0] at h
        exact h
      have h2 : 2 ∣ Nat.card ψ.ker := by
        have h4 := Subgroup.orderOf_dvd_natCard ψ.ker (show π w ∈ ψ.ker from hwk)
        rwa [how] at h4
      rw [card_points (D := D.map π) hψs, h1]
      exact (even_iff_two_dvd.2 h2).mul_left _
    · have h1 := degree_le (a := π a) (D := D.map π) ψ
      rw [hmap] at h1
      exact le_trans (le_trans (by omega : 8 * (r * 2) ≤ 16 * r) hd) h1
  · have hr : Even r := hpar.resolve_right ho
    refine hamilton_of_generating_loop ha hb hc hab hac hbc hgen h3 φ hφ hND r x hx W hk hr ?_ hr4
      (le_trans (by omega : 8 * r ≤ 16 * r) hd)
    have h0 : D.subgroupOf φ.ker = ⊥ := by
      rw [eq_bot_iff]
      intro n hn
      exact Subgroup.mem_bot.2 (Subtype.ext (hND n.1 n.2 (Subgroup.mem_subgroupOf.1 hn)))
    have h := Subgroup.index_bot (G := φ.ker)
    rw [← h0] at h
    have h1 : deg φ D = orderOf w := by
      rw [← Nat.card_zpowers, ← hk]; exact h
    rw [card_points hφ, h1] at hvG
    exact (Nat.even_mul.1 hvG).resolve_right ho

/-- **Corollary.** `|N| = 2`: a loop of the quotient with both letters and `4 ≤ r ≤ d/16`. -/
theorem hamilton_of_order_two [Fintype G] [DecidableEq G] [Finite H]
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (φ : G →* H) (hφ : Function.Surjective φ) (hN : Nat.card φ.ker = 2)
    (hND : ∀ n ∈ φ.ker, n ∈ Subgroup.closure {b, c} → n = 1)
    (r : ℕ) (x : ℕ → G) (hx : ∀ i, x i = b ∨ x i = c)
    (W : ShortWalk (φ a) (φ b) (φ c) ((Subgroup.closure {b, c}).map φ) r (φ ∘ x))
    (hxb : ∃ i < r, x i = b) (hxc : ∃ i < r, x i = c)
    (hr4 : 4 ≤ r) (hd : 16 * r ≤ (nbrs (φ a) ((Subgroup.closure {b, c}).map φ)).ncard) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hwk : walk a x r ∈ φ.ker := by rw [MonoidHom.mem_ker, map_walk, W.closed]
  have h1 := Subgroup.orderOf_dvd_natCard φ.ker hwk
  rw [hN] at h1
  rcases (Nat.dvd_prime Nat.prime_two).1 h1 with h | h
  · refine hamilton_of_short_loop ha hb hc hab hac hbc hgen h3 φ hND r x hx W
      (Or.inl ⟨hxb, hxc⟩) hr4 ?_
    rw [h, mul_one]
    exact le_trans (by omega : 12 * r ≤ 16 * r) hd
  · refine hamilton_of_normal_loop ha hb hc hab hac hbc hgen h3 φ hφ hND r x hx W ?_
      (Or.inr (by rw [h]; exact even_two)) hr4 hd
    refine (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 hwk) ?_).symm
    rw [hN, Nat.card_zpowers, h]

end NormalLift

#print axioms NormalLift.hamilton_of_small_kernel
#print axioms NormalLift.hamilton_of_normal_loop
#print axioms NormalLift.hamilton_of_order_two
