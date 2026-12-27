import OverlapDense.Lift

/-! **The ear lemma.** In a 2-factor of `G/K` that is one cycle, let `e` be a switched hexagon, and let
the two cycles that it cuts off when the switch is undone have the same shape: two single points, or
two pairs of points on bands. Then `G` has a Hamilton cycle, for each `K = ⟨(bc)ⁿ⟩` normal of odd
order. -/

namespace OverlapDense

open TheoremD hiding Good Good.const Good.connected
open HardCase PathTheorem CoreLoop OddOverlap

universe u

/-- Two circles `yaD`, `ybaD`, joined along the `b`-edge `{y, yb}`; `OverlapDense.Pair` without `K`. -/
structure Band {G : Type u} [Group G] (a b c : G) (D : Subgroup G) (col : G → G) (y : G) : Prop where
  y₁ : col y = c
  y₂ : col (y * b) = c
  p₁ : ∀ w ∈ D, col (y * a * w) = a ∨ col (y * a * w) = b ∧ (w = 1 ∨ w = b)
  p₂ : ∀ w ∈ D, col (y * b * a * w) = a ∨ col (y * b * a * w) = b ∧ (w = 1 ∨ w = b)

/-- Both leaves are single points, or both are pairs. -/
def Twin {G : Type u} [Group G] (a b c : G) (D : Subgroup G) (col : G → G) (e : G) : Prop :=
  (Circle a D col (e * a) ∧ Circle a D col (e * b * a)) ∨
    ∃ y₁ y₂, Band a b c D col y₁ ∧ Band a b c D col y₂ ∧
      ((y₁ * a : G) : G ⧸ D) = (e * a : G) ∧ ((y₂ * a : G) : G ⧸ D) = (e * b * a : G) ∧
      ((y₁ * b * a : G) : G ⧸ D) ≠ e ∧ ((y₁ * b * a : G) : G ⧸ D) ≠ (e * b * a : G) ∧
      ((y₂ * b * a : G) : G ⧸ D) ≠ e ∧ ((y₂ * b * a : G) : G ⧸ D) ≠ (e * a : G)

/-- A 2-factor with one cycle and twin ears at the switched hexagon of `e`. -/
structure Ears {G : Type u} [Group G] (a b c : G) (D : Subgroup G) (col : G → G) (e : G) : Prop where
  valid : Valid a b c col
  one : ∀ x, (fac a b c col).Reachable 1 x
  on : ∀ x ∈ hexagon a b e, col x = b
  twin : Twin a b c D (undo a b col e) e

section
variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {col : G → G} {e : G}

lemma Ear.ears (E : Ear a b c D col e) : Ears a b c D col e :=
  ⟨E.valid, E.one, E.on, Or.inl ⟨E.circle₁, E.circle₂⟩⟩

/-- The cycle of a band has only elements of its two points and `y`, `yb`. -/
lemma Band.stay {y : G} (P : Band a b c D col y) (H : Pts a b c D) (I : Invs a b c)
    {x z : G} (h : (fac a b c col).Reachable x z)
    (hx : (x : G ⧸ D) = (y * a : G) ∨ (x : G ⧸ D) = (y * b * a : G) ∨ x = y ∨ x = y * b) :
    (z : G ⧸ D) = (y * a : G) ∨ (z : G ⧸ D) = (y * b * a : G) ∨ z = y ∨ z = y * b := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact hx
  | @cons x x' z hadj _ ih =>
    refine ih ?_
    obtain ⟨s, hs, rfl, h1, -⟩ := Invs.adj_iff hadj
    have pc : ∀ g : G, ((g * c : G) : G ⧸ D) = g := fun g => by
      rw [QuotientGroup.eq, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      exact D.inv_mem H.c_mem
    rcases hx with hx | hx | hx | hx
    · rcases hs with hs | hs | hs <;> simp only [hs] at h1 ⊢
      · have hw := QuotientGroup.eq.1 hx.symm
        rcases P.p₁ _ hw with h2 | ⟨-, h2 | h2⟩
        · rw [mul_inv_cancel_left] at h2; exact absurd h2.symm h1
        · have : x = y * a := by rw [← mul_inv_cancel_left (y * a) x, h2, mul_one]
          rw [this, H.aa]; exact Or.inr (Or.inr (Or.inl rfl))
        · have : x = y * a * b := by rw [← mul_inv_cancel_left (y * a) x, h2]
          rw [this, H.aba, H.pb]; exact Or.inr (Or.inl rfl)
      · exact Or.inl (by rw [H.pb]; exact hx)
      · exact Or.inl (by rw [pc]; exact hx)
    · rcases hs with hs | hs | hs <;> simp only [hs] at h1 ⊢
      · have hw := QuotientGroup.eq.1 hx.symm
        rcases P.p₂ _ hw with h2 | ⟨-, h2 | h2⟩
        · rw [mul_inv_cancel_left] at h2; exact absurd h2.symm h1
        · have : x = y * b * a := by rw [← mul_inv_cancel_left (y * b * a) x, h2, mul_one]
          rw [this, H.aa]; exact Or.inr (Or.inr (Or.inr rfl))
        · have : x = y * b * a * b := by rw [← mul_inv_cancel_left (y * b * a) x, h2]
          rw [this, ← H.aba, H.aa, H.pb]; exact Or.inl rfl
      · exact Or.inr (Or.inl (by rw [H.pb]; exact hx))
      · exact Or.inr (Or.inl (by rw [pc]; exact hx))
    · subst hx
      rcases hs with hs | hs | hs <;> simp only [hs] at h1 ⊢
      · simp
      · simp
      · exact absurd P.y₁.symm h1
    · subst hx
      rcases hs with hs | hs | hs <;> simp only [hs] at h1 ⊢
      · simp
      · rw [H.bb]; exact Or.inr (Or.inr (Or.inl rfl))
      · exact absurd P.y₂.symm h1

end

variable {G Q : Type u} [Group G] [Group Q] [Fintype G] {a b c : G} {D : Subgroup G} {n : ℕ}
  {χ : G →* ℤˣ} {π : G →* Q} {cq : Q → Q}

/-- `aD`-powers of the rotation: for `m = 1, 2` the element `e zᵐ e⁻¹` generates `K`. -/
lemma gen_conj (O : OddNormal a b c n) (e : G) {m : ℕ} (hm : m = 1 ∨ m = 2) :
    e * ((b * c) ^ n) ^ m * e⁻¹ ∈ Ker b c n ∧
      ∀ κ ∈ Ker b c n, ∃ i : ℕ, κ = (e * ((b * c) ^ n) ^ m * e⁻¹) ^ i := by
  have hN := O.normal
  have hzK : (b * c) ^ n ∈ Ker b c n := Subgroup.mem_zpowers _
  refine ⟨hN.conj_mem _ (pow_mem hzK m) e, fun κ hκ => ?_⟩
  have h1 := hN.conj_mem _ hκ e⁻¹
  rw [inv_inv] at h1
  obtain ⟨j, hj⟩ := (mem_powers_iff_mem_zpowers.2 h1 : _ ∈ Submonoid.powers ((b * c) ^ n))
  simp only at hj
  obtain ⟨i, hi⟩ : ∃ i, (((b * c) ^ n) ^ m) ^ i = ((b * c) ^ n) ^ j := by
    rcases hm with rfl | rfl
    · exact ⟨j, by rw [pow_one]⟩
    · obtain ⟨r, hr⟩ := O.odd
      refine ⟨j * (r + 1), ?_⟩
      rw [← pow_mul, show 2 * (j * (r + 1)) = j + orderOf ((b * c) ^ n) * j by rw [hr]; ring, pow_add,
        pow_mul _ (orderOf _), pow_orderOf_eq_one, one_pow, mul_one]
  exact ⟨i, by rw [conj_pow, hi, hj]; group⟩

/-- **The ear lemma.** `K = ⟨(bc)ⁿ⟩` is normal of odd order in `G`. If `Q = G/K` has a Hamilton cycle
with twin ears, then `G` has a 2-factor that is one cycle. -/
theorem ears_lift (O : OddNormal a b c n) (H : Pts a b c D) (I : Invs a b c)
    (xb : χ b = -1) (xc : χ c = -1) (hπ : Function.Surjective π) (hker : π.ker = Ker b c n)
    (Hq : Pts (π a) (π b) (π c) (D.map π)) (Iq : Invs (π a) (π b) (π c)) {e : Q}
    (E : Ears (π a) (π b) (π c) (D.map π) cq e) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  classical
  obtain ⟨e, rfl⟩ := hπ e
  have h0 := undo_valid E.valid E.on Hq
  have cov := cover E.valid E.one E.on Hq Iq
  set c1 := undo (π a) (π b) cq (π e) with hc1
  have hfree : ∀ x ∈ hexagon (π a) (π b) (π e), c1 x = π a := fun x hx => undo_in hx
  have hk : ∀ κ ∈ Ker b c n, π κ = 1 := fun κ hκ => by rw [← hker] at hκ; exact hκ
  have hk' : ∀ w : G, π w = 1 → w ∈ Ker b c n := fun w hw => by rw [← hker]; exact hw
  have hkb : ∀ w : G, π w = π b → w * b ∈ Ker b c n := fun w hw => hk' _ (by
    rw [map_mul, hw, Iq.b2])
  have hinv : ∀ κ ∈ Ker b c n, ∀ x, pull π a b c c1 (κ * x) = pull π a b c c1 x :=
    fun κ hκ x => pull_ker (hk κ hκ) x
  have hv := pull_valid Iq h0
  have hN := O.normal
  set z := (b * c) ^ n with hz
  have hzK : z ∈ Ker b c n := Subgroup.mem_zpowers _
  have za : a * z * a = z⁻¹ := conj_a I H.braid O.dvd hN
  have zb : b * z * b = z⁻¹ := CoreWalk.conj_b (n := n) I
  -- the hexagon and its lifts
  have hset : ∀ ζ ∈ Ker b c n, ∀ x ∈ liftSet a b ζ e, π x ∈ hexagon (π a) (π b) (π e) := by
    rintro ζ hζ x ⟨i, hx⟩
    have := map_hexagon (π := π) hx
    rwa [map_mul, hk _ (pow_mem hζ i), one_mul] at this
  have ab1 : ((π e * π a : Q) : Q ⧸ D.map π) ≠ π e := fun h => Hq.ne1 (π e) h.symm
  have hexpt : ∀ q ∈ hexagon (π a) (π b) (π e), ((q : Q) : Q ⧸ D.map π) = π e ∨
      (q : Q ⧸ D.map π) = (π e * π a : Q) ∨ (q : Q ⧸ D.map π) = (π e * π b * π a : Q) := by
    intro q hq
    rcases mem_hexagon.1 hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inl (Hq.pb _)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl (Hq.pb _))
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inr (Hq.pb _))
  have hw1 : ∀ w ∈ D, π (e * a * w) ∈ hexagon (π a) (π b) (π e) →
      w ∈ Ker b c n ∨ w * b ∈ Ker b c n := by
    intro w hw h
    have hp : ((π (e * a * w) : Q) : Q ⧸ D.map π) = (π e * π a : Q) := by
      rw [map_mul, map_mul]; exact QuotientGroup.mk_mul_of_mem _ (Subgroup.mem_map_of_mem π hw)
    rcases mem_hexagon.1 h with h | h | h | h | h | h
    · exact absurd (hp.symm.trans (congrArg _ h)) ab1
    · exact absurd (hp.symm.trans ((congrArg _ h).trans (Hq.pb _))) ab1
    · refine Or.inl (hk' _ ?_)
      rw [map_mul, map_mul] at h; exact mul_eq_left.1 h
    · refine Or.inr (hkb _ ?_)
      rw [map_mul, map_mul] at h; exact mul_left_cancel h
    · exact absurd (hp.symm.trans (congrArg _ h)) (Hq.ne3 _)
    · exact absurd (hp.symm.trans ((congrArg _ h).trans (Hq.pb _))) (Hq.ne3 _)
  have hw2 : ∀ w ∈ D, π (e * b * a * b * w) ∈ hexagon (π a) (π b) (π e) →
      w ∈ Ker b c n ∨ w * b ∈ Ker b c n := by
    intro w hw h
    have hp : ((π (e * b * a * b * w) : Q) : Q ⧸ D.map π) = (π e * π b * π a : Q) := by
      rw [map_mul, map_mul, map_mul, map_mul]
      exact (QuotientGroup.mk_mul_of_mem _ (Subgroup.mem_map_of_mem π hw)).trans (Hq.pb _)
    rcases mem_hexagon.1 h with h | h | h | h | h | h
    · exact absurd (hp.symm.trans (congrArg _ h)) (Hq.ne2 _).symm
    · exact absurd (hp.symm.trans ((congrArg _ h).trans (Hq.pb _))) (Hq.ne2 _).symm
    · exact absurd (hp.symm.trans (congrArg _ h)) (Hq.ne3 _).symm
    · exact absurd (hp.symm.trans ((congrArg _ h).trans (Hq.pb _))) (Hq.ne3 _).symm
    · refine Or.inr (hk' _ ?_)
      simp only [map_mul] at h ⊢
      have h3 : π b * π w = 1 := mul_left_cancel (a := π e * π b * π a) (by
        rw [← mul_assoc, h, mul_one])
      rw [show π w = π b * (π b * π w) by rw [← mul_assoc, Iq.b2, one_mul], h3, mul_one, Iq.b2]
    · refine Or.inl (hk' _ ?_)
      simp only [map_mul] at h
      exact mul_eq_left.1 h
  -- the two arcs, for the shift `m`
  have fin : ∀ m : ℕ, (m = 1 ∨ m = 2) →
      (∀ C : Set G, (∀ x ∈ C, π x ∈ hexagon (π a) (π b) (π e)) →
        (cutFac a b c (pull π a b c c1) C).Reachable (e * a) (e * a * z⁻¹ ^ m * b)) →
      (∀ C : Set G, (∀ x ∈ C, π x ∈ hexagon (π a) (π b) (π e)) →
        (cutFac a b c (pull π a b c c1) C).Reachable (e * b * a * b)
          (e * b * a * b * z⁻¹ ^ m * b)) →
      ¬ (fac (π a) (π b) (π c) c1).Reachable (π e) (π (e * a)) →
      ¬ (fac (π a) (π b) (π c) c1).Reachable (π e) (π (e * b * a)) →
      ¬ (fac (π a) (π b) (π c) c1).Reachable (π (e * a)) (π (e * b * a)) →
      ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
    intro m hm a1 a2 n1 n2 n3
    obtain ⟨hζ, hgen⟩ := gen_conj O e hm
    rw [← hz] at hζ hgen
    have zma : a * z⁻¹ ^ m = z ^ m * a := by
      have h1 : a * z⁻¹ * a⁻¹ = z := by
        rw [← za, inv_eq_of_mul_eq_one_left I.a2]
        rw [show a * (a * z * a) * a = (a * a) * z * (a * a) by group, I.a2, one_mul, mul_one]
      have h2 := conj_pow (a := a) (b := z⁻¹) (i := m)
      rw [h1] at h2; rw [h2]; group
    have zmb : b * z⁻¹ ^ m = z ^ m * b := by
      have h1 : b * z⁻¹ * b⁻¹ = z := by
        rw [← zb, inv_eq_of_mul_eq_one_left I.b2]
        rw [show b * (b * z * b) * b = (b * b) * z * (b * b) by group, I.b2, one_mul, mul_one]
      have h2 := conj_pow (a := b) (b := z⁻¹) (i := m)
      rw [h1] at h2; rw [h2]; group
    have zmb' : b * z ^ m = z⁻¹ ^ m * b := by
      calc b * z ^ m = b * (z ^ m * b) * b := by rw [mul_assoc, mul_assoc, I.b2, mul_one]
        _ = b * b * z⁻¹ ^ m * b := by rw [← zmb]; group
        _ = _ := by rw [I.b2, one_mul]
    refine lift_ear O H I xb xc hker Iq h0 hfree (fun q => ?_) n1 n2 n3 hζ hgen ?_ ?_
    · simpa only [map_mul] using cov q
    · have := a1 _ (hset _ hζ)
      rwa [show e * a * z⁻¹ ^ m * b = e * z ^ m * e⁻¹ * (e * a * b) by
        rw [mul_assoc e a, zma]; group] at this
    · have := a2 _ (hset _ hζ)
      rwa [show e * b * a * b * z⁻¹ ^ m * b = e * z ^ m * e⁻¹ * (e * b * a) by
        rw [mul_assoc (e * b * a) b, zmb]
        calc e * b * a * (z ^ m * b) * b = e * b * (a * z ^ m) * (b * b) := by group
          _ = e * b * (z⁻¹ ^ m * a) := by
            rw [I.b2, mul_one, show a * z ^ m = z⁻¹ ^ m * a by
              calc a * z ^ m = a * (z ^ m * a) * a := by rw [mul_assoc, mul_assoc, I.a2, mul_one]
                _ = a * a * z⁻¹ ^ m * a := by rw [← zma]; group
                _ = _ := by rw [I.a2, one_mul]]
          _ = e * (b * z⁻¹ ^ m) * a := by group
          _ = _ := by rw [zmb]; group] at this
  rcases E.twin with ⟨q1, q2⟩ | ⟨y₁, y₂, B1, B2, e1, e2, d1, d2, d3, d4⟩
  · -- two circles
    have stay : ∀ {x y}, Circle (π a) (D.map π) c1 x →
        (fac (π a) (π b) (π c) c1).Reachable x y → (x : Q ⧸ D.map π) = y := fun h h' =>
      h.stay Iq Hq.b_mem Hq.c_mem h0 h'
    have q2' : Circle (π a) (D.map π) c1 (π (e * b * a * b)) := fun d hd => by
      rw [map_mul, map_mul, map_mul, mul_assoc]; exact q2 _ (mul_mem Hq.b_mem hd)
    refine fin 1 (Or.inl rfl) (fun C hC => ?_) (fun C hC => ?_) (fun h => ?_) (fun h => ?_)
      (fun h => ?_)
    · rw [pow_one]
      exact Circle.arc O I H.b_mem H.c_mem hv xb xc
        (pull_circle Iq h0 I (by rw [map_mul]; exact q1)) fun w hw h => hw1 w hw (hC _ h)
    · rw [pow_one]
      exact Circle.arc O I H.b_mem H.c_mem hv xb xc
        (pull_circle Iq h0 I q2') fun w hw h => hw2 w hw (hC _ h)
    · rw [map_mul] at h; exact Hq.ne1 _ (stay q1 h.symm).symm
    · rw [map_mul, map_mul] at h; exact Hq.ne2 _ (stay q2 h.symm).symm
    · rw [map_mul, map_mul, map_mul] at h; exact Hq.ne3 _ (stay q1 h)
  · -- two pairs
    obtain ⟨y₁, rfl⟩ := hπ y₁
    obtain ⟨y₂, rfl⟩ := hπ y₂
    have pair : ∀ y : G, Band (π a) (π b) (π c) (D.map π) c1 (π y) →
        Pair a b c D n (pull π a b c c1) y := by
      intro y B
      refine ⟨?_, ?_, fun w hw => ?_, fun w hw => ?_⟩
      · rw [pull_iff Iq h0 I (by simp)]; exact B.y₁
      · rw [pull_iff Iq h0 I (by simp), map_mul]; exact B.y₂
      · rw [pull_iff Iq h0 I (by simp), pull_iff Iq h0 I (by simp), map_mul, map_mul]
        exact (B.p₁ _ (Subgroup.mem_map_of_mem π hw)).imp id (And.imp id (Or.imp (hk' w) (hkb w)))
      · rw [pull_iff Iq h0 I (by simp), pull_iff Iq h0 I (by simp), map_mul, map_mul, map_mul]
        exact (B.p₂ _ (Subgroup.mem_map_of_mem π hw)).imp id (And.imp id (Or.imp (hk' w) (hkb w)))
    -- one round along a pair, from an element of the hexagon
    have rnd : ∀ y x : G, Band (π a) (π b) (π c) (D.map π) c1 (π y) →
        ((π y * π a : Q) : Q ⧸ D.map π) = π x → π x ∈ hexagon (π a) (π b) (π e) →
        π x * π b ∈ hexagon (π a) (π b) (π e) →
        (∀ q ∈ hexagon (π a) (π b) (π e), ((π y * π b * π a : Q) : Q ⧸ D.map π) ≠ q) →
        (∀ w ∈ D, π (x * w) ∈ hexagon (π a) (π b) (π e) → w ∈ Ker b c n ∨ w * b ∈ Ker b c n) →
        ∀ C : Set G, (∀ x ∈ C, π x ∈ hexagon (π a) (π b) (π e)) →
          (cutFac a b c (pull π a b c c1) C).Reachable x (x * z⁻¹ ^ 2 * b) := by
      intro y x B hyx hx hxb hq hw C hC
      have acol : ∀ q, c1 q ≠ π a → c1 (q * π a) ≠ π a := by
        intro q hq h
        have h3 := (h0 (q * π a)).2
        rw [h, Hq.aa] at h3
        exact hq h3
      have c1a : c1 (π y * π a) = π b := by
        have h3 := B.p₁ 1 (one_mem _)
        rw [mul_one] at h3
        exact (h3.resolve_left (acol _ (by rw [B.y₁]; exact Iq.ac.symm))).1
      have cb : c1 (π y * π a * π b) = π b := by
        have := (h0 (π y * π a)).2; rwa [c1a] at this
      set w₀ := (y * a)⁻¹ * x with hw₀
      have hxw : y * a * w₀ = x := mul_inv_cancel_left _ _
      have hw₀D : w₀ ∈ D := by
        have h1 := QuotientGroup.eq.1 hyx
        rw [← map_mul, ← map_inv, ← map_mul] at h1
        obtain ⟨d, hd, h2⟩ := h1
        have h3 : d⁻¹ * w₀ ∈ Ker b c n := hk' _ (by
          rw [map_mul, map_inv, h2, inv_mul_cancel])
        have hKD : Ker b c n ≤ D := by
          rw [Subgroup.zpowers_le]; exact D.pow_mem (D.mul_mem H.b_mem H.c_mem) n
        have := D.mul_mem hd (hKD h3)
        rwa [mul_inv_cancel_left] at this
      have := (pair y B).arc O H I xb xc hv hinv hw₀D (fun h => ?_) (fun h => ?_) (C := C)
        (fun w hw' h => hw w hw' (hC _ (by rwa [hxw] at h))) (fun w hw' h => ?_) (fun κ hκ => ⟨fun h => ?_, fun h => ?_⟩)
      · rw [hxw, ← hz] at this
        rwa [pow_two, ← mul_assoc]
      · have h1 : π x = π y * π a := by rw [← hxw, map_mul, map_mul, hk _ h, mul_one]
        have := hfree _ hx
        rw [h1, c1a] at this; exact Iq.ab this.symm
      · have h1 : π x * π b = π y * π a := by
          rw [← hxw, ← map_mul, mul_assoc, map_mul, map_mul, hk _ h, mul_one]
        have := hfree _ hxb
        rw [h1, c1a] at this; exact Iq.ab this.symm
      · refine hq _ (hC _ h) ?_
        simp only [map_mul]
        exact (QuotientGroup.mk_mul_of_mem _ (Subgroup.mem_map_of_mem π hw')).symm
      · have h1 := hC _ h
        rw [map_mul, hk _ hκ, mul_one] at h1
        have := hfree _ h1
        rw [B.y₁] at this; exact Iq.ac this.symm
      · have h1 := hC _ h
        rw [map_mul, hk _ hκ, mul_one, map_mul] at h1
        have := hfree _ h1
        rw [B.y₂] at this; exact Iq.ac this.symm
    have d5 : ((π y₁ * π b * π a : Q) : Q ⧸ D.map π) ≠ (π e * π a : Q) := fun h =>
      Hq.ne3 (π y₁) (e1.trans h.symm)
    have d6 : ((π y₂ * π b * π a : Q) : Q ⧸ D.map π) ≠ (π e * π b * π a : Q) := fun h =>
      Hq.ne3 (π y₂) (e2.trans h.symm)
    have qe : c1 (π e) = π a := hfree _ (mem_hexagon_self _)
    have qe2 : c1 (π e * π b * π a) = π a := hfree _ (mem_hexagon.2 (by simp))
    have nin : ∀ y q, Band (π a) (π b) (π c) (D.map π) c1 y → c1 q = π a → q ≠ y ∧ q ≠ y * π b :=
      fun y q B hq => ⟨by rintro rfl; rw [B.y₁] at hq; exact Iq.ac hq.symm,
        by rintro rfl; rw [B.y₂] at hq; exact Iq.ac hq.symm⟩
    refine fin 2 (Or.inr rfl) (rnd y₁ _ B1 (by rw [map_mul]; exact e1)
      (by rw [map_mul]; exact mem_hexagon.2 (by simp)) (by rw [map_mul]; exact mem_hexagon.2 (by simp))
      (fun q hq h => ?_) hw1)
      (rnd y₂ _ B2 (by rw [map_mul, map_mul, map_mul]; exact e2.trans (Hq.pb _).symm)
      (by rw [map_mul, map_mul, map_mul]; exact mem_hexagon.2 (by simp))
      (by rw [map_mul, map_mul, map_mul, Hq.bb]; exact mem_hexagon.2 (by simp))
      (fun q hq h => ?_) hw2) (fun h => ?_) (fun h => ?_) (fun h => ?_)
    · rcases hexpt q hq with h1 | h1 | h1
      exacts [d1 (h.trans h1), d5 (h.trans h1), d2 (h.trans h1)]
    · rcases hexpt q hq with h1 | h1 | h1
      exacts [d3 (h.trans h1), d4 (h.trans h1), d6 (h.trans h1)]
    · rw [map_mul] at h
      rcases B1.stay Hq Iq h.symm (Or.inl e1.symm) with h1 | h1 | h1 | h1
      · exact ab1 (e1.symm.trans h1.symm)
      · exact d1 h1.symm
      · exact (nin _ _ B1 qe).1 h1
      · exact (nin _ _ B1 qe).2 h1
    · rw [map_mul, map_mul] at h
      rcases B2.stay Hq Iq h.symm (Or.inl e2.symm) with h1 | h1 | h1 | h1
      · exact Hq.ne2 _ (h1.trans e2)
      · exact d3 h1.symm
      · exact (nin _ _ B2 qe).1 h1
      · exact (nin _ _ B2 qe).2 h1
    · rw [map_mul, map_mul, map_mul] at h
      rcases B1.stay Hq Iq h (Or.inl e1.symm) with h1 | h1 | h1 | h1
      · exact Hq.ne3 _ (e1.symm.trans h1.symm)
      · exact d2 h1.symm
      · exact (nin _ _ B1 qe2).1 h1
      · exact (nin _ _ B1 qe2).2 h1

end OverlapDense
