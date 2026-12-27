import OddOverlap.Lift
import OddOverlap.Walks

/-! The lifting lemma with its input in the quotient group. `π : G → Q` is a surjective homomorphism
whose kernel is `K = ⟨(bc)ⁿ⟩`, normal of odd order. -/

namespace OddOverlap

open TheoremD hiding Good Good.const Good.connected
open HardCase PathTheorem CoreLoop

universe u

variable {G Q : Type u} [Group G] [Group Q] {a b c : G} {D : Subgroup G} {n : ℕ}

open Classical in
/-- The full preimage in `G` of the 2-factor `cq` of `Q`. -/
noncomputable def pull (π : G →* Q) (a b c : G) (cq : Q → Q) (x : G) : G :=
  if cq (π x) = π a then a else if cq (π x) = π b then b else c

section
variable {π : G →* Q} {cq : Q → Q} (Iq : Invs (π a) (π b) (π c)) (h0 : Valid (π a) (π b) (π c) cq)
include Iq h0

lemma pull_cases (x : G) : (cq (π x) = π a ∧ pull π a b c cq x = a) ∨
    (cq (π x) = π b ∧ pull π a b c cq x = b) ∨ (cq (π x) = π c ∧ pull π a b c cq x = c) := by
  unfold pull
  rcases (h0 (π x)).1 with h | h | h
  · exact Or.inl ⟨h, by rw [ite_eq_left h]⟩
  · exact Or.inr (Or.inl ⟨h, by rw [ite_eq_right (by rw [h]; exact Iq.ab.symm), ite_eq_left h]⟩)
  · exact Or.inr (Or.inr ⟨h, by
      rw [ite_eq_right (by rw [h]; exact Iq.ac.symm), ite_eq_right (by rw [h]; exact Iq.bc.symm)]⟩)

lemma pull_map (x : G) : π (pull π a b c cq x) = cq (π x) := by
  rcases pull_cases Iq h0 x with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']

lemma pull_iff (I : Invs a b c) {s : G} (hs : s = a ∨ s = b ∨ s = c) (x : G) :
    pull π a b c cq x = s ↔ cq (π x) = π s := by
  refine ⟨fun h => by rw [← pull_map Iq h0, h], fun h => ?_⟩
  have h1 := Iq.ab
  have h2 := Iq.ac
  have h3 := Iq.bc
  rcases pull_cases Iq h0 x with ⟨h4, h'⟩ | ⟨h4, h'⟩ | ⟨h4, h'⟩ <;> rw [h'] <;> rw [h4] at h <;>
    rcases hs with rfl | rfl | rfl <;>
    first
      | rfl
      | exact absurd h (by assumption)
      | exact absurd h.symm (by assumption)

lemma pull_valid : Valid a b c (pull π a b c cq) := by
  intro x
  refine ⟨?_, ?_⟩
  · rcases pull_cases Iq h0 x with h | h | h <;> simp [h.2]
  · have h1 := (h0 (π x)).2
    rw [← pull_map Iq h0 x, ← map_mul] at h1
    have h2 : cq (π (x * pull π a b c cq x)) = cq (π x) := by rw [h1, pull_map Iq h0]
    have key : ∀ u w : G, cq (π u) = cq (π w) → pull π a b c cq u = pull π a b c cq w :=
      fun u w h => by unfold pull; rw [h]
    exact key _ _ h2

omit Iq h0 in
lemma pull_ker {κ : G} (hκ : π κ = 1) (x : G) : pull π a b c cq (κ * x) = pull π a b c cq x := by
  unfold pull; rw [map_mul, hκ, one_mul]

lemma pull_down {x y : G} (h : (fac a b c (pull π a b c cq)).Reachable x y) :
    (fac (π a) (π b) (π c) cq).Reachable (π x) (π y) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact .refl _
  | cons hadj _ ih =>
    refine SimpleGraph.Reachable.trans ?_ ih
    obtain ⟨s, hs, rfl, h1, -⟩ := Invs.adj_iff hadj
    rw [map_mul]
    refine (Iq.adj h0 (s := π s) ?_ _ fun h => h1 ?_).reachable
    · rcases hs with rfl | rfl | rfl <;> simp
    · unfold pull
      rcases hs with rfl | rfl | rfl
      · rw [ite_eq_left h.symm]
      · rw [ite_eq_right (by rw [← h]; exact Iq.ab.symm), ite_eq_left h.symm]
      · rw [ite_eq_right (by rw [← h]; exact Iq.ac.symm),
          ite_eq_right (by rw [← h]; exact Iq.bc.symm)]

/-- Paths lift. -/
lemma pull_up (I : Invs a b c) {x : G} {q : Q} (h : (fac (π a) (π b) (π c) cq).Reachable (π x) q) :
    ∃ y, π y = q ∧ (fac a b c (pull π a b c cq)).Reachable x y := by
  obtain ⟨w⟩ := h
  generalize hp : π x = p at w
  induction w generalizing x with
  | nil => exact ⟨x, hp, .refl _⟩
  | cons hadj _ ih =>
    subst hp
    obtain ⟨s, hs, rfl, h1, -⟩ := Invs.adj_iff hadj
    obtain ⟨t, ht, rfl⟩ : ∃ t, (t = a ∨ t = b ∨ t = c) ∧ π t = s := by
      rcases hs with rfl | rfl | rfl
      exacts [⟨a, by simp, rfl⟩, ⟨b, by simp, rfl⟩, ⟨c, by simp, rfl⟩]
    obtain ⟨y, hy, h2⟩ := ih (x := x * t) (map_mul _ _ _)
    refine ⟨y, hy, (I.adj (pull_valid Iq h0) ht x fun h => h1 ?_).reachable.trans h2⟩
    rw [h, pull_map Iq h0]

lemma pull_same (I : Invs a b c) {x y : G}
    (h : (fac (π a) (π b) (π c) cq).Reachable (π x) (π y)) :
    ∃ κ ∈ π.ker, (fac a b c (pull π a b c cq)).Reachable (κ * x) y := by
  obtain ⟨y', hy, h1⟩ := pull_up Iq h0 I h
  have hk : π (y * y'⁻¹) = 1 := by rw [map_mul, map_inv, hy, mul_inv_cancel]
  refine ⟨y * y'⁻¹, hk, ?_⟩
  have := reach_mul (κ := y * y'⁻¹) (pull_ker hk) h1
  rwa [inv_mul_cancel_right] at this

omit Iq h0 in
lemma map_hexagon {e x : G} (hx : x ∈ hexagon a b e) : π x ∈ hexagon (π a) (π b) (π e) := by
  rw [mem_hexagon] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma pull_circle (I : Invs a b c) {x : G} (h : Circle (π a) (D.map π) cq (π x)) :
    Circle a D (pull π a b c cq) x := fun d hd => by
  rw [pull_iff Iq h0 I (by simp), map_mul]
  exact h _ (Subgroup.mem_map_of_mem π hd)

end

/-! ### Which cycles of `G/K` are single -/

section single
variable {col : G → G} {χ : G →* ℤˣ}

/-- "Single" depends only on the cycle. -/
lemma single_transfer (hinv : ∀ κ ∈ Ker b c n, ∀ x, col (κ * x) = col x) {x y : G}
    (h : ∃ κ ∈ Ker b c n, (fac a b c col).Reachable (κ * x) y)
    (hy : ∀ κ ∈ Ker b c n, (fac a b c col).Reachable y (κ * y)) :
    ∀ κ ∈ Ker b c n, (fac a b c col).Reachable x (κ * x) := by
  obtain ⟨κ₀, hκ₀, h⟩ := h
  have h1 : ∀ κ ∈ Ker b c n, (fac a b c col).Reachable (κ * x) y := by
    intro κ hκ
    have h2 := reach_mul (hinv (κ * κ₀⁻¹) (mul_mem hκ (inv_mem hκ₀))) h
    rw [← mul_assoc, inv_mul_cancel_right] at h2
    exact h2.trans (hy _ (mul_mem hκ (inv_mem hκ₀))).symm
  intro κ hκ
  have := h1 1 (one_mem _)
  rw [one_mul] at this
  exact this.trans (h1 κ hκ).symm

/-- One round of a circle that has lost only the `b`-edge at `x` (and its translates). -/
lemma arc_cut (O : OddNormal a b c n) (I : Invs a b c) (hb : b ∈ D) (hc : c ∈ D)
    (h0 : Valid a b c col) (xb : χ b = -1) (xc : χ c = -1) {x : G}
    (h : ∀ w ∈ D, col (x * w) = a ∨ col (x * w) = b ∧ (w ∈ Ker b c n ∨ w * b ∈ Ker b c n)) :
    (fac a b c col).Reachable x (x * ((b * c) ^ n)⁻¹ * b) := by
  have hcb : ∀ j, (c * b) ^ j ∈ D := fun j => D.pow_mem (D.mul_mem hc hb) j
  have := arc_raw (b := b) (c := c) (F := fac a b c col) (x := x) O.pos (fun j hj => ?_)
    (fun j hj => ?_)
  · rwa [turn_b I O.pos] at this
  · refine I.adj h0 (by simp) _ fun h1 => ?_
    rcases h _ (hcb j) with h2 | ⟨h2, -⟩ <;> rw [h2] at h1
    exacts [I.ac h1.symm, I.bc h1.symm]
  · rw [show x * (c * b) ^ (j + 1) = x * (c * b) ^ j * c * b by rw [pow_succ]; simp only [mul_assoc]]
    refine I.adj h0 (by simp) _ fun h1 => ?_
    rw [mul_assoc] at h1
    rcases h _ (D.mul_mem (hcb j) hc) with h2 | ⟨-, h2 | h2⟩
    · rw [h2] at h1; exact I.ab h1.symm
    · have := sign_K xb xc h2; simp [xb, xc] at this
    · rw [mul_assoc, ← pow_succ] at h2
      have h3 := least O.dvd (j + 1) (by
        have := (Ker b c n).inv_mem h2
        rwa [← turn_inv I, inv_inv] at this)
      have := Nat.le_of_dvd (by omega) h3
      omega

/-- **A clean pair is single.** The cycle of `y` goes along the inner `b`-edge `{y, yb}` of an
exploded hexagon and round the two circles `yaD`, `ybaD`. Its monodromy is 2, a unit because `K` has
odd order. -/
lemma pair_single [Finite G] (O : OddNormal a b c n) (H : Pts a b c D) (I : Invs a b c)
    (h0 : Valid a b c col) (xb : χ b = -1) (xc : χ c = -1)
    (hinv : ∀ κ ∈ Ker b c n, ∀ x, col (κ * x) = col x) {y : G}
    (hy : col y = c) (hyb : col (y * b) = c)
    (h1 : ∀ w ∈ D, col (y * a * w) = a ∨
      col (y * a * w) = b ∧ (w ∈ Ker b c n ∨ w * b ∈ Ker b c n))
    (h2 : ∀ w ∈ D, col (y * b * a * w) = a ∨
      col (y * b * a * w) = b ∧ (w ∈ Ker b c n ∨ w * b ∈ Ker b c n)) :
    ∀ κ ∈ Ker b c n, (fac a b c col).Reachable y (κ * y) := by
  set z := (b * c) ^ n with hz
  have hN := O.normal
  have hzK : z ∈ Ker b c n := Subgroup.mem_zpowers _
  have hright : ∀ x, ∀ k ∈ Ker b c n, col (x * k) = col x := by
    intro x k hk
    rw [show x * k = x * k * x⁻¹ * x by group]
    exact hinv _ (hN.conj_mem _ hk x) x
  have acol : ∀ x, col x ≠ a → col (x * a) ≠ a := by
    intro x hx h
    have h3 := (h0 (x * a)).2
    rw [h, H.aa] at h3
    exact hx h3
  have za : z * a = a * z⁻¹ := by
    have := conj_a I H.braid O.dvd hN
    rw [← hz] at this
    rw [← this]; simp only [← mul_assoc, H.a2, one_mul]
  have za' : z⁻¹ * a = a * z := by
    have h3 := congrArg (fun t => z⁻¹ * t * z) za
    simp only [inv_mul_cancel_left, mul_assoc, inv_mul_cancel, mul_one] at h3
    exact h3.symm
  have zb : z * b = b * z⁻¹ := by
    have := CoreWalk.conj_b (n := n) I
    rw [← hz] at this
    rw [← this]; simp only [← mul_assoc, H.b2, one_mul]
  have zb' : z⁻¹ * b = b * z := by
    have h3 := congrArg (fun t => z⁻¹ * t * z) zb
    simp only [inv_mul_cancel_left, mul_assoc, inv_mul_cancel, mul_one] at h3
    exact h3.symm
  have ea : ∀ x, col x ≠ a → (fac a b c col).Reachable x (x * a) := fun x hx =>
    (I.adj h0 (by simp) x (Ne.symm hx)).reachable
  have cy : col y ≠ a := by rw [hy]; exact I.ac.symm
  have cyb : col (y * b) ≠ a := by rw [hyb]; exact I.ac.symm
  -- round `yaD`
  have s1 := (ea y cy).trans (arc_cut O I H.b_mem H.c_mem h0 xb xc h1)
  rw [← hz] at s1
  have cb : ∀ x, col x = b → col (x * b) = b := fun x hx => by
    have := (h0 x).2; rwa [hx] at this
  have c1 : col (y * a) = b := by
    have h3 := h1 1 (one_mem _)
    rw [mul_one] at h3
    exact (h3.resolve_left (acol _ cy)).1
  have c2 : col (y * b * a) = b := by
    have h3 := h2 1 (one_mem _)
    rw [mul_one] at h3
    exact (h3.resolve_left (acol _ cyb)).1
  have s2 := s1.trans (ea _ (by
    rw [mul_assoc (y * a), zb', ← mul_assoc, hright _ _ hzK, cb _ c1]; exact I.ab.symm))
  -- round `ybaD`
  have s3 := arc_cut (x := y * b * a * z * z) O I H.b_mem H.c_mem h0 xb xc (fun w hw => by
    have h3 : ∀ w ∈ D, col (y * b * a * (z * z) * w) = col (y * b * a * w) := fun w _ => by
      rw [show y * b * a * (z * z) * w =
        ((y * b * a) * (z * z) * (y * b * a)⁻¹) * (y * b * a * w) by group]
      exact hinv _ (hN.conj_mem _ (mul_mem hzK hzK) _) _
    have := h3 w hw
    rw [← mul_assoc] at this
    rw [this]; exact h2 w hw)
  rw [← hz, mul_inv_cancel_right] at s3
  have e1 : y * a * z⁻¹ * b * a = y * b * a * z * b := by
    calc y * a * z⁻¹ * b * a = y * (a * b * (z * a)) := by
          rw [mul_assoc (y * a), zb']; simp only [mul_assoc]
      _ = y * (a * b * a * z⁻¹) := by rw [za]; simp only [mul_assoc]
      _ = y * (b * a * (b * z⁻¹)) := by rw [H.braid]; simp only [mul_assoc]
      _ = _ := by rw [← zb]; simp only [mul_assoc]
  rw [e1] at s2
  have s4 := (s2.trans s3.symm).trans (ea _ (by
    rw [hright _ _ hzK, hright _ _ hzK, c2]; exact I.ab.symm))
  have e2 : y * b * a * z * z * a = y * (z * z) * b := by
    calc y * b * a * z * z * a = y * b * a * (z * (z * a)) := by simp only [mul_assoc]
      _ = y * b * (a * a) * (z⁻¹ * z⁻¹) := by
          rw [za, ← mul_assoc z a, za]; simp only [mul_assoc]
      _ = y * ((b * z⁻¹) * z⁻¹) := by rw [H.a2]; simp only [mul_one, mul_assoc]
      _ = y * (z * b * z⁻¹) := by rw [zb]
      _ = y * (z * (b * z⁻¹)) := by simp only [mul_assoc]
      _ = _ := by rw [← zb]; simp only [mul_assoc]
  rw [e2] at s4
  have cz : col (y * (z * z) * b) = c := by
    rw [mul_assoc y, show z * z * b = b * (z⁻¹ * z⁻¹) by
      rw [mul_assoc, zb, ← mul_assoc, zb, mul_assoc], ← mul_assoc,
      hright _ _ (mul_mem (inv_mem hzK) (inv_mem hzK)), hyb]
  have s5 := s4.trans (I.adj h0 (s := b) (by simp) _ (by rw [cz]; exact I.bc)).reachable
  rw [H.bb, ← sq] at s5
  -- twice a generator is a generator
  have s6 : ∀ m : ℕ, (fac a b c col).Reachable y (y * z ^ (2 * m)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      refine ih.trans ?_
      have h3 := reach_mul (hinv _ (hN.conj_mem _ ((Ker b c n).pow_mem hzK (2 * m)) y)) s5
      rw [show y * z ^ (2 * m) * y⁻¹ * y = y * z ^ (2 * m) by group,
        show y * z ^ (2 * m) * y⁻¹ * (y * z ^ 2) = y * (z ^ (2 * m) * z ^ 2) by group, ← pow_add] at h3
      exact h3
  intro κ hκ
  have h3 := hN.conj_mem _ hκ y⁻¹
  rw [inv_inv] at h3
  obtain ⟨j, hj⟩ := (mem_powers_iff_mem_zpowers.2 h3 : _ ∈ Submonoid.powers z)
  obtain ⟨m, hm⟩ := O.odd
  have h4 := s6 (j * (m + 1))
  have h5 : z ^ (2 * (j * (m + 1))) = z ^ j := by
    rw [show 2 * (j * (m + 1)) = j + orderOf z * j by rw [hz, hm]; ring, pow_add, pow_mul,
      pow_orderOf_eq_one, one_pow, mul_one]
  rw [h5, show z ^ j = y⁻¹ * κ * y from hj] at h4
  rwa [show y * (y⁻¹ * κ * y) = κ * y by group] at h4

end single

/-! ### The lifting lemma, input in `Q` -/

section main
variable [Fintype G] {V : Type*} [Fintype V] {v : Q → V} {S : Finset Q} {χ : G →* ℤˣ}
  {π : G →* Q} {cq : Q → Q}

open Classical in
omit [Fintype G] [Fintype V] in
/-- One lift of each hexagon of `S`. -/
lemma exists_section (hπ : Function.Surjective π) (S : Finset Q) {e₀ : Q} (he : e₀ ∈ S) :
    ∃ (S' : Finset G) (e : G), e ∈ S' ∧ π e = e₀ ∧ S'.card ≤ S.card ∧ (∀ x ∈ S', π x ∈ S) ∧
      ∀ q ∈ S, ∃ x ∈ S', π x = q := by
  refine ⟨S.image (Function.surjInv hπ), Function.surjInv hπ e₀, Finset.mem_image_of_mem _ he,
    Function.surjInv_eq hπ _, Finset.card_image_le, fun x hx => ?_, fun q hq =>
    ⟨_, Finset.mem_image_of_mem _ hq, Function.surjInv_eq hπ _⟩⟩
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
  rwa [Function.surjInv_eq hπ]

omit [Fintype G] [Fintype V] in
lemma joins_pull {S' : Finset G} (hS : ∀ q ∈ S, ∃ x ∈ S', π x = q)
    (h : JoinsV (π a) (π b) v S) : JoinsV a b (fun x => v (π x)) S' := by
  intro R hR
  refine h R fun q hq => ?_
  obtain ⟨x, hx, rfl⟩ := hS q hq
  have := hR x hx
  simpa only [map_mul] using this

/-- **The lifting lemma, tree case, for a quotient.** The input is that of
`CoreLoop.one_cycle_of_tree` for `Q = G/K`, with one hexagon `e₀ ∈ S` whose points `e₀aD`, `e₀baD` are
untouched circles; all cycles other than that of `e₀` are single in `G`
(`Circle.single`, `pair_single`). Then `G` has a 2-factor that is one cycle. -/
theorem lift_tree_quot (O : OddNormal a b c n) (H : Pts a b c D) (I : Invs a b c)
    (xb : χ b = -1) (xc : χ c = -1) (hπ : Function.Surjective π) (hker : π.ker = Ker b c n)
    (Iq : Invs (π a) (π b) (π c)) (h0 : Valid (π a) (π b) (π c) cq) (hsurj : Function.Surjective v)
    (hv : ∀ x y, v x = v y ↔ (fac (π a) (π b) (π c) cq).Reachable x y)
    (hfree : ∀ e ∈ S, ∀ x ∈ hexagon (π a) (π b) e, cq x = π a)
    (h : JoinsV (π a) (π b) v S) (hS : 2 * S.card + 1 ≤ Fintype.card V)
    {e₀ : Q} (he : e₀ ∈ S) (h1 : Circle (π a) (D.map π) cq (e₀ * π a))
    (h2 : Circle (π a) (D.map π) cq (e₀ * π b * π a))
    (hsingle : ∀ x : G, v (π x) ≠ v e₀ → ∀ κ ∈ Ker b c n,
      (fac a b c (pull π a b c cq)).Reachable x (κ * x)) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  obtain ⟨S', e, heS, rfl, hS', hS1, hS2⟩ := exists_section hπ S he
  have hk : ∀ κ ∈ Ker b c n, π κ = 1 := fun κ hκ => by rw [← hker] at hκ; exact hκ
  refine lift_tree (v := fun x => v (π x)) O H I (pull_valid Iq h0) xb xc
    (fun κ hκ x => pull_ker (hk κ hκ) x) (hsurj.comp hπ) (fun x y => ?_) heS
    (pull_circle Iq h0 I (by simpa using h1)) (pull_circle Iq h0 I (by simpa using h2)) hsingle
    (fun e he x hx => ?_) (joins_pull hS2 h) (by omega)
  · constructor
    · intro hxy
      have := pull_same Iq h0 I ((hv _ _).1 hxy)
      rwa [hker] at this
    · rintro ⟨κ, hκ, h3⟩
      have := pull_down Iq h0 h3
      rw [map_mul, hk κ hκ, one_mul] at this
      exact (hv _ _).2 this
  · rw [pull_iff Iq h0 I (by simp)]
    exact hfree _ (hS1 e he) _ (map_hexagon hx)

/-- **The lifting lemma, split case, for a quotient.** The input is that of
`CoreLoop.Split.one_cycle` for `Q = G/K`, with one hexagon `e₀ ∈ S` at `z₁` whose two other points
are untouched circles; all cycles other than the split one are single in `G`. -/
theorem lift_split_quot (O : OddNormal a b c n) (H : Pts a b c D) (I : Invs a b c)
    (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (hπ : Function.Surjective π)
    (hker : π.ker = Ker b c n)
    (Iq : Invs (π a) (π b) (π c)) (h0 : Valid (π a) (π b) (π c) cq) {z₁ z₂ : V} {l : Q → Prop}
    (P : Split (π a) (π b) (π c) cq v z₁ z₂ l S)
    (hsurj : Function.Surjective v) (hz : z₁ ≠ z₂)
    (h : JoinsV (π a) (π b) v S) (hS : 2 * S.card + 1 ≤ Fintype.card V)
    {e₀ : Q} (he : e₀ ∈ S) (hez : v e₀ = z₁) (h1 : Circle (π a) (D.map π) cq (e₀ * π a))
    (h2 : Circle (π a) (D.map π) cq (e₀ * π b * π a))
    (hsingle : ∀ x : G, v (π x) ≠ z₁ → v (π x) ≠ z₂ → ∀ κ ∈ Ker b c n,
      (fac a b c (pull π a b c cq)).Reachable x (κ * x)) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  obtain ⟨S', e, heS, rfl, hS', hS1, hS2⟩ := exists_section hπ S he
  have hk : ∀ κ ∈ Ker b c n, π κ = 1 := fun κ hκ => by rw [← hker] at hκ; exact hκ
  have hs : ∀ {x y : G}, (fac (π a) (π b) (π c) cq).Reachable (π x) (π y) →
      ∃ κ ∈ Ker b c n, (fac a b c (pull π a b c cq)).Reachable (κ * x) y := fun h => by
    have := pull_same Iq h0 I h; rwa [hker] at this
  have hi := fun {s} hs x => pull_iff (cq := cq) Iq h0 I (s := s) hs x
  have P' : SplitMod a b c D (Ker b c n) (pull π a b c cq) (fun x => v (π x)) z₁ z₂
      (fun x => l (π x)) S' e := by
    refine ⟨fun κ hκ x => pull_ker (hk κ hκ) x, fun κ hκ x => by
      rw [map_mul, hk κ hκ, one_mul], fun x y hxy => hs (P.same _ _ hxy), ?_,
      fun x y hxy => P.reach _ _ (pull_down Iq h0 hxy), hsingle, heS, hez,
      pull_circle Iq h0 I (by simpa using h1), pull_circle Iq h0 I (by simpa using h2),
      fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => P.l₁ _ hx, fun x hx => P.l₂ _ hx,
      fun e he e' he' x hx y hy hxy => P.agree _ (hS1 e he) _ (hS1 e' he') _ (map_hexagon hx) _
        (map_hexagon hy) hxy, fun e he x hx => ?_⟩
    · obtain ⟨p, q, hp, hq, h3⟩ := P.split
      obtain ⟨x, rfl⟩ := hπ p
      obtain ⟨y, rfl⟩ := hπ q
      exact ⟨x, y, hp, hq, hs h3⟩
    · rw [map_mul]; exact P.lb _ fun h => hx ((hi (by simp) x).2 h)
    · rw [map_mul]; exact P.lc _ fun h => hx ((hi (by simp) x).2 h)
    · rw [hi (by simp)]; exact P.la _ fun h => hx ((hi (by simp) x).2 h)
    · rw [hi (by simp)]
      exact P.free _ (hS1 e he) _ (map_hexagon hx)
  exact P'.one_cycle O H I (pull_valid Iq h0) xa xb xc (hsurj.comp hπ) hz (joins_pull hS2 h)
    (by omega)

end main

end OddOverlap
