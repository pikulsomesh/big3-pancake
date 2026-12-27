import OverlapDense.Ear

/-! One round along a pair of circles. A band of an exploded hexagon in `G/K` is a cycle that goes
round two points. Its lift goes from one lift of a hexagon at the first point to the second next one. -/

namespace OverlapDense

open TheoremD hiding Good Good.const Good.connected
open HardCase PathTheorem CoreLoop OddOverlap

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {n : ℕ} {χ : G →* ℤˣ} {col : G → G}

/-- The two circles `yaD`, `ybaD`, joined along the `b`-edge `{y, yb}` of an exploded hexagon; the
hypotheses of `OddOverlap.pair_single`. -/
structure Pair (a b c : G) (D : Subgroup G) (n : ℕ) (col : G → G) (y : G) : Prop where
  y₁ : col y = c
  y₂ : col (y * b) = c
  p₁ : ∀ w ∈ D, col (y * a * w) = a ∨
    col (y * a * w) = b ∧ (w ∈ Ker b c n ∨ w * b ∈ Ker b c n)
  p₂ : ∀ w ∈ D, col (y * b * a * w) = a ∨
    col (y * b * a * w) = b ∧ (w ∈ Ker b c n ∨ w * b ∈ Ker b c n)

/-- The other end first. -/
lemma Pair.symm (P : Pair a b c D n col y) (I : Invs a b c) : Pair a b c D n col (y * b) :=
  ⟨P.y₂, by rw [mul_assoc, I.b2, mul_one]; exact P.y₁, P.p₂, by
    rw [mul_assoc y b b, I.b2, mul_one]; exact P.p₁⟩

/-- Some steps along a circle. -/
lemma steps {F : SimpleGraph G} {x : G} {i j : ℕ} (hij : i < j)
    (h1 : ∀ l, i ≤ l → l < j → F.Adj (x * (c * b) ^ l) (x * (c * b) ^ l * c))
    (h2 : ∀ l, i ≤ l → l + 1 < j → F.Adj (x * (c * b) ^ l * c) (x * (c * b) ^ (l + 1))) :
    F.Reachable (x * (c * b) ^ i) (x * (c * b) ^ (j - 1) * c) := by
  have e : ∀ l, x * (c * b) ^ i * (c * b) ^ l = x * (c * b) ^ (i + l) := fun l => by
    rw [mul_assoc, ← pow_add]
  have := arc_raw (b := b) (c := c) (F := F) (x := x * (c * b) ^ i) (n := j - i) (by omega)
    (fun l hl => by rw [e]; exact h1 _ (by omega) (by omega))
    (fun l hl => by rw [e, e, ← add_assoc]; exact h2 _ (by omega) (by omega))
  rwa [e, show i + (j - i - 1) = j - 1 by omega] at this

section
variable (O : OddNormal a b c n) (H : Pts a b c D) (I : Invs a b c)
  (xb : χ b = -1) (xc : χ c = -1)

include I in
lemma ker_cb {j : ℕ} (hdvd : n ∣ orderOf (b * c)) (h : (c * b) ^ j ∈ Ker b c n) : n ∣ j :=
  least hdvd j (by
    have := (Ker b c n).inv_mem h
    rwa [← turn_inv I, inv_inv] at this)

include O H I xb xc

/-- **One round along a pair.** `x` is an element of the first circle, not at the cut edge, and the
edges with an end in `C` are left out: on the first circle these are only the lifts of `{x, xb}`. -/
theorem Pair.arc {y : G} (P : Pair a b c D n col y) (h0 : Valid a b c col)
    (hinv : ∀ κ ∈ Ker b c n, ∀ x, col (κ * x) = col x) {w₀ : G} (hw₀ : w₀ ∈ D)
    (hw : w₀ ∉ Ker b c n) (hw' : w₀ * b ∉ Ker b c n) {C : Set G}
    (hC₁ : ∀ w ∈ D, y * a * w₀ * w ∈ C → w ∈ Ker b c n ∨ w * b ∈ Ker b c n)
    (hC₂ : ∀ w ∈ D, y * b * a * w ∉ C)
    (hC₃ : ∀ κ ∈ Ker b c n, y * κ ∉ C ∧ y * b * κ ∉ C) :
    (cutFac a b c col C).Reachable (y * a * w₀)
      (y * a * w₀ * ((b * c) ^ n)⁻¹ * ((b * c) ^ n)⁻¹ * b) := by
  set z := (b * c) ^ n with hz
  set K := Ker b c n with hKd
  have hN : K.Normal := O.normal
  have hzK : z ∈ K := Subgroup.mem_zpowers _
  have hcb : ∀ j, (c * b) ^ j ∈ D := fun j => D.pow_mem (D.mul_mem H.c_mem H.b_mem) j
  have hKD : K ≤ D := by
    rw [hKd, Subgroup.zpowers_le]; exact D.pow_mem (D.mul_mem H.b_mem H.c_mem) n
  have hright : ∀ x, ∀ k ∈ K, col (x * k) = col x := by
    intro x k hk
    rw [show x * k = x * k * x⁻¹ * x by group]
    exact hinv _ (hN.conj_mem _ hk x) x
  have hbK : ∀ k ∈ K, b * k * b ∈ K := fun k hk => by
    have := hN.conj_mem _ hk b
    rwa [inv_eq_of_mul_eq_one_left I.b2] at this
  have haK : ∀ k ∈ K, a * k * a ∈ K := fun k hk => by
    have := hN.conj_mem _ hk a
    rwa [inv_eq_of_mul_eq_one_left I.a2] at this
  have za : a * z⁻¹ * a = z := by
    have := conj_a I H.braid O.dvd hN
    rw [← hz] at this
    calc a * z⁻¹ * a = (a * z * a)⁻¹ := by
          simp only [mul_inv_rev, inv_eq_of_mul_eq_one_left I.a2, mul_assoc]
      _ = z := by rw [this, inv_inv]
  have zb : b * z * b = z⁻¹ := by
    have := CoreWalk.conj_b (n := n) I
    rwa [← hz] at this
  have zb' : b * z⁻¹ * b = z := by
    calc b * z⁻¹ * b = (b * z * b)⁻¹ := by
          simp only [mul_inv_rev, inv_eq_of_mul_eq_one_left I.b2, mul_assoc]
      _ = z := by rw [zb, inv_inv]
  have hcbn : (c * b) ^ n = z⁻¹ := (turn_inv I).symm
  -- edges of the cut graph
  have hne : ∀ x s, s * s = 1 → s ≠ b → x ≠ x * s * b := fun x s hs hsb h => hsb (by
    have h1 : s * b = 1 := mul_left_cancel (a := x) (by rw [← mul_assoc, ← h, mul_one])
    calc s = s * (b * b) := by rw [I.b2, mul_one]
      _ = b := by rw [← mul_assoc, h1, one_mul])
  have ea : ∀ x, col x ≠ a → (cutFac a b c col C).Reachable x (x * a) := fun x hx =>
    SimpleGraph.Adj.reachable ⟨I.adj h0 (by simp) x (Ne.symm hx),
      fun h => I.ab (mul_left_cancel h.1), fun h => hne x a I.a2 I.ab h.1⟩
  have ec : ∀ x, col x ≠ c → (cutFac a b c col C).Adj x (x * c) := fun x hx =>
    ⟨I.adj h0 (by simp) x (Ne.symm hx), fun h => I.bc (mul_left_cancel h.1).symm,
      fun h => hne x c I.c2 I.bc.symm h.1⟩
  have eb : ∀ x, col x ≠ b → x ∉ C → x * b ∉ C → (cutFac a b c col C).Adj x (x * b) :=
    fun x hx h1 h2 => ⟨I.adj h0 (by simp) x (Ne.symm hx), fun h => h1 h.2, fun h => h2 h.2⟩
  set A := c * b with hA
  have xA : ∀ u j, χ (u * A ^ j) = χ u := fun u j => by simp [hA, xb, xc]
  have hAn : A ^ n = z⁻¹ := hcbn
  have hAc : ∀ (x : G) (s : ℕ), 0 < s → x * A ^ (s - 1) * c = x * A ^ s * b := by
    intro x s hs
    obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, hA]
    simp only [mul_assoc, I.b2, mul_one]
  let Q : G → Prop := fun w => w ∈ K ∨ w * b ∈ K
  have hQ : ∀ (u : G) (s t : ℕ), s < t → Q (u * A ^ s) → Q (u * A ^ t) → n ≤ t - s := by
    intro u s t hst h1 h2
    have e : u * A ^ t = u * A ^ s * A ^ (t - s) := by
      rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hst.le]
    have key : A ^ (t - s) ∈ K := by
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · rw [e] at h2; exact (Subgroup.mul_mem_cancel_left K h1).1 h2
      · exfalso
        have k1 := sign_K xb xc h1
        have k2 := sign_K xb xc h2
        rw [map_mul, xA, xb] at k2
        rw [xA] at k1
        rw [k1] at k2; simp at k2
      · exfalso
        have k1 := sign_K xb xc h1
        have k2 := sign_K xb xc h2
        rw [map_mul, xA, xb] at k1
        rw [xA] at k2
        rw [k2] at k1; simp at k1
      · have h3 := K.mul_mem (K.inv_mem h1) h2
        rw [e, show (u * A ^ s * b)⁻¹ * (u * A ^ s * A ^ (t - s) * b) =
          b⁻¹ * A ^ (t - s) * b by group, inv_eq_of_mul_eq_one_left I.b2] at h3
        have := hbK _ h3
        rwa [show b * (b * A ^ (t - s) * b) * b = (b * b) * A ^ (t - s) * (b * b) by group,
          I.b2, one_mul, mul_one] at this
    exact Nat.le_of_dvd (by omega) (ker_cb I O.dvd key)
  have hQb : ∀ u, Q u → Q (u * b) := fun u h => by
    rcases h with h | h
    · exact Or.inr (by rwa [mul_assoc, I.b2, mul_one])
    · exact Or.inl h
  have hQz : ∀ u, Q u → Q (u * z⁻¹) := fun u h => by
    rcases h with h | h
    · exact Or.inl (K.mul_mem h (K.inv_mem hzK))
    · refine Or.inr ?_
      rw [show u * z⁻¹ * b = u * b * (b⁻¹ * z⁻¹ * b) by group, inv_eq_of_mul_eq_one_left I.b2, zb']
      exact K.mul_mem h hzK
  -- the cut edge has a number `t` on the first circle
  obtain ⟨t, t0, tn, hQt⟩ : ∃ t, 0 < t ∧ t < n ∧ Q (w₀ * A ^ t) := by
    have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast O.pos.ne'
    have hn1 : (0 : ℤ) < n := by exact_mod_cast O.pos
    have hzp : ∀ q : ℤ, A ^ ((n : ℤ) * q) ∈ K := fun q => by
      rw [zpow_mul, zpow_natCast, hAn]; exact K.zpow_mem (K.inv_mem hzK) q
    have hb : ∀ m : ℤ, b * A ^ m = A ^ (-m) * b := fun m => zpow_mul_right I.c2 I.b2 m
    have h1 : w₀ ∈ Subgroup.closure {c, b} := by rw [Set.pair_comm, ← H.D_eq]; exact hw₀
    obtain ⟨m, hm | hm⟩ := (HardCase.mem_dihedral I.c2 I.b2).1 h1
    · have r0 := Int.emod_nonneg (-m) hn0
      have r1 := Int.emod_lt_of_pos (-m) hn1
      have r2 := Int.emod_add_mul_ediv (-m) n
      obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le r0
      rw [ht] at r1 r2
      have h2 : w₀ * A ^ t ∈ K := by
        rw [hm, ← zpow_natCast, ← zpow_add, show m + (t : ℤ) = n * -(-m / n) by linarith]
        exact hzp _
      refine ⟨t, Nat.pos_of_ne_zero ?_, by exact_mod_cast r1, Or.inl h2⟩
      rintro rfl
      rw [pow_zero, mul_one] at h2; exact hw h2
    · have r0 := Int.emod_nonneg m hn0
      have r1 := Int.emod_lt_of_pos m hn1
      have r2 := Int.emod_add_mul_ediv m n
      obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le r0
      rw [ht] at r1 r2
      have h2 : w₀ * A ^ t * b ∈ K := by
        rw [hm, ← zpow_natCast, mul_assoc _ b, hb, ← mul_assoc, ← zpow_add, mul_assoc, I.b2, mul_one,
          show m + -(t : ℤ) = n * (m / n) by linarith]
        exact hzp _
      refine ⟨t, Nat.pos_of_ne_zero ?_, by exact_mod_cast r1, Or.inr h2⟩
      rintro rfl
      rw [pow_zero, mul_one] at h2; exact hw' h2
  have hQt' : Q (w₀ * A ^ (t + n)) := by
    rw [pow_add, hAn, ← mul_assoc]; exact hQz _ hQt
  -- edges on the first circle
  have hAC : ∀ s : ℕ, ¬ n ∣ s → y * a * w₀ * A ^ s ∉ C ∧ y * a * w₀ * A ^ s * b ∉ C := by
    intro s hs
    have k1 : A ^ s ∉ K := fun h => hs (ker_cb I O.dvd h)
    have k2 : A ^ s * b ∉ K := fun h => by
      have := sign_K xb xc h; simp [hA, xb, xc] at this
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact (hC₁ _ (hcb s) h).elim k1 k2
    · rw [mul_assoc] at h
      refine (hC₁ _ (D.mul_mem (hcb s) H.b_mem) h).elim k2 fun h => ?_
      rw [mul_assoc, I.b2, mul_one] at h; exact k1 h
  have f1 : ∀ s : ℕ, (cutFac a b c col C).Adj (y * a * w₀ * A ^ s) (y * a * w₀ * A ^ s * c) := by
    intro s
    refine ec _ fun h => ?_
    rw [mul_assoc (y * a)] at h
    rcases P.p₁ _ (D.mul_mem hw₀ (hcb s)) with h1 | ⟨h1, -⟩ <;> rw [h1] at h
    exacts [I.ac h, I.bc h]
  have f2 : ∀ s : ℕ, ¬ Q (w₀ * A ^ (s + 1)) → ¬ n ∣ s + 1 →
      (cutFac a b c col C).Adj (y * a * w₀ * A ^ s * c) (y * a * w₀ * A ^ (s + 1)) := by
    intro s h1 h2
    have h3 := eb (y * a * w₀ * A ^ (s + 1)) (fun h => by
      rw [mul_assoc (y * a)] at h
      rcases P.p₁ _ (D.mul_mem hw₀ (hcb (s + 1))) with h4 | ⟨-, h4⟩
      · rw [h4] at h; exact I.ab h
      · exact h1 h4) (hAC _ h2).1 (hAC _ h2).2
    have h5 := hAc (y * a * w₀) (s + 1) (by omega)
    rw [Nat.add_sub_cancel] at h5
    rw [h5]; exact h3.symm
  -- the first part
  have s1 := steps (b := b) (c := c) (F := cutFac a b c col C) (x := y * a * w₀) t0
    (fun l _ _ => f1 l) (fun l _ hl => f2 l
      (fun h => by have := hQ w₀ (l + 1) t hl h hQt; omega)
      (fun h => by have := Nat.le_of_dvd (by omega) h; omega))
  rw [← hA, hAc _ _ t0, pow_zero, mul_one] at s1
  -- the last part
  have s3 := steps (b := b) (c := c) (F := cutFac a b c col C) (x := y * a * w₀) (i := t + n)
    (j := 2 * n) (by omega) (fun l _ _ => f1 l) (fun l hl hl' => f2 l
      (fun h => by have := hQ w₀ (t + n) (l + 1) (by omega) hQt' h; omega)
      (fun h => by
        obtain ⟨q, hq⟩ := h
        have q1 : 1 < q := by by_contra h; have : q ≤ 1 := by omega
                              have := Nat.mul_le_mul_left n this; omega
        have q2 : q < 2 := by by_contra h; have : 2 ≤ q := by omega
                              have := Nat.mul_le_mul_left n this; omega
        omega))
  rw [← hA, hAc _ _ (by omega), two_mul, pow_add, pow_add, hAn] at s3
  -- the part on the second circle
  have acol : ∀ x, col x ≠ a → col (x * a) ≠ a := by
    intro x hx h
    have h3 := (h0 (x * a)).2
    rw [h, H.aa] at h3
    exact hx h3
  have cb : ∀ x, col x = b → col (x * b) = b := fun x hx => by
    have := (h0 x).2; rwa [hx] at this
  have c1 : col (y * a) = b := by
    have h3 := P.p₁ 1 (one_mem _)
    rw [mul_one] at h3
    exact (h3.resolve_left (acol _ (by rw [P.y₁]; exact I.ac.symm))).1
  have c2 : col (y * b * a) = b := by
    have h3 := P.p₂ 1 (one_mem _)
    rw [mul_one] at h3
    exact (h3.resolve_left (acol _ (by rw [P.y₂]; exact I.ac.symm))).1
  have cQ : ∀ x, col x = b → ∀ u, Q u → col (x * u) ≠ a := by
    intro x hx u hu
    rcases hu with hu | hu
    · rw [hright _ _ hu, hx]; exact I.ab.symm
    · rw [show x * u = x * b * (b⁻¹ * (u * b) * b⁻¹) by group, inv_eq_of_mul_eq_one_left I.b2,
        hright _ _ (hbK _ hu), cb _ hx]
      exact I.ab.symm
  have hKb : ∀ k ∈ K, k ∈ D := fun k hk => hKD hk
  have round : ∀ u ∈ D, Q u → (cutFac a b c col C).Reachable (y * b * a * u)
      (y * b * a * u * z⁻¹ * b) := by
    intro u huD hu
    have := steps (b := b) (c := c) (F := cutFac a b c col C) (x := y * b * a * u) O.pos
      (fun l _ _ => ec _ fun h => ?_) (fun l _ hl => ?_)
    · rw [← hA, hAc _ _ O.pos, pow_zero, mul_one, hAn] at this
      exact this
    · rw [mul_assoc (y * b * a)] at h
      rcases P.p₂ _ (D.mul_mem huD (hcb l)) with h1 | ⟨h1, -⟩ <;> rw [h1] at h
      exacts [I.ac h, I.bc h]
    · have h5 := hAc (y * b * a * u) (l + 1) (by omega)
      rw [Nat.add_sub_cancel] at h5
      rw [← hA, h5]
      refine (eb _ (fun h => ?_) ?_ ?_).symm
      · rw [mul_assoc (y * b * a)] at h
        rcases P.p₂ _ (D.mul_mem huD (hcb (l + 1))) with h4 | ⟨-, h4⟩
        · rw [h4] at h; exact I.ab h
        · have := hQ u 0 (l + 1) (by omega) (by rwa [pow_zero, mul_one]) h4; omega
      · rw [mul_assoc (y * b * a)]; exact hC₂ _ (D.mul_mem huD (hcb _))
      · rw [mul_assoc (y * b * a), mul_assoc (y * b * a)]
        exact hC₂ _ (D.mul_mem (D.mul_mem huD (hcb _)) H.b_mem)
  have inner : ∀ κ ∈ K, (cutFac a b c col C).Reachable (y * κ) (y * κ * b) := by
    intro κ hκ
    have e : y * κ * b = y * b * (b * κ * b) := by
      rw [show y * b * (b * κ * b) = y * (b * b) * κ * b by group, I.b2, mul_one]
    refine (eb _ ?_ (hC₃ κ hκ).1 ?_).reachable
    · rw [hright _ _ hκ, P.y₁]; exact I.bc.symm
    · rw [e]; exact (hC₃ _ (hbK κ hκ)).2
  have ya : ∀ κ ∈ K, col (y * κ) ≠ a := fun κ hκ => by
    rw [hright _ _ hκ, P.y₁]; exact I.ac.symm
  have yba : ∀ κ ∈ K, col (y * b * κ) ≠ a := fun κ hκ => by
    rw [hright _ _ hκ, P.y₂]; exact I.ac.symm
  have ab3 : ∀ x : G, x * a * b * a = x * b * a * b := H.aba
  have s2 : (cutFac a b c col C).Reachable (y * a * w₀ * A ^ t * b) (y * a * w₀ * A ^ t * z⁻¹) := by
    set w := w₀ * A ^ t with hwd
    have hwD : w ∈ D := D.mul_mem hw₀ (hcb t)
    rw [mul_assoc (y * a) w₀, ← hwd]
    have hq := cQ _ c1 _ (hQb _ hQt)
    rw [← mul_assoc] at hq
    have r1 := ea _ hq
    rcases hQt with hk | hk
    · -- directly to the second circle
      let k := b * (a * (b * w * b) * a) * b
      have hkK : k ∈ K := hbK _ (haK _ (hbK _ hk))
      have e1 : y * a * w * b * a = y * b * a * (b * (b * k * b)) := by
        simp only [k]
        calc y * a * w * b * a = y * a * (b * b) * w * b * a := by rw [I.b2, mul_one]
          _ = y * a * b * (a * a) * (b * w * b) * a := by rw [I.a2]; group
          _ = (y * a * b * a) * (a * (b * w * b) * a) := by group
          _ = y * b * a * b * (a * (b * w * b) * a) := by rw [ab3]
          _ = _ := by
            rw [show y * b * a * (b * (b * (b * (a * (b * w * b) * a) * b) * b)) =
              y * b * a * b * (b * b) * (a * (b * w * b) * a) * (b * b) by group, I.b2]
            simp only [mul_one, mul_assoc]
      have hk2 : b * k * b ∈ K := hbK _ hkK
      have hu : Q (b * (b * k * b)) := Or.inr (hbK _ hk2)
      have r2 := round (b * (b * k * b)) (D.mul_mem H.b_mem (hKb _ hk2)) hu
      have r3 := ea _ (by
        have := cQ _ c2 _ (hQb _ (hQz _ hu))
        rwa [← mul_assoc, ← mul_assoc] at this)
      -- now on the inner edge
      let k' := a * (b * (b * k * b * z⁻¹) * b) * a
      have hk' : k' ∈ K := haK _ (hbK _ (K.mul_mem hk2 (K.inv_mem hzK)))
      have e2 : y * b * a * (b * (b * k * b)) * z⁻¹ * b * a = y * b * k' := by
        simp only [k']
        calc _ = y * b * a * (b * (b * k * b * z⁻¹) * b) * a := by group
          _ = y * b * (a * (b * (b * k * b * z⁻¹) * b) * a) := by group
      have hk'' : b * k' * b ∈ K := hbK _ hk'
      have e3 : y * b * k' = y * (b * k' * b) * b := by
        rw [show y * (b * k' * b) * b = y * b * k' * (b * b) by group, I.b2, mul_one]
      have r4 := (inner _ hk'').symm
      have r5 := ea _ (ya _ hk'')
      have e4 : y * (b * k' * b) * a = y * a * w * z⁻¹ := by
        have e5 : y * (b * k' * b) = y * b * a * (b * (b * k * b)) * z⁻¹ * b * a * b := by
          rw [e2]; group
        rw [e5, ← e1]
        calc y * a * w * b * a * z⁻¹ * b * a * b * a
            = y * a * w * b * a * z⁻¹ * (b * a * b) * a := by group
          _ = y * a * w * b * (a * z⁻¹ * a) * b * (a * a) := by rw [← H.braid]; group
          _ = y * a * w * (b * z * b) := by rw [za, I.a2]; group
          _ = _ := by rw [zb]
      rw [e4] at r5
      rw [e1] at r1
      rw [e2, e3] at r3
      exact (((r1.trans r2).trans r3).trans r4).trans r5
    · -- first along the inner edge
      let k := a * (w * b) * a
      have hkK : k ∈ K := haK _ hk
      have e1 : y * a * w * b * a = y * k := by simp only [k]; group
      have r2 := inner _ hkK
      let k' := b * k * b
      have hk' : k' ∈ K := hbK _ hkK
      have e2 : y * k * b = y * b * k' := by
        simp only [k']
        rw [show y * b * (b * k * b) = y * (b * b) * k * b by group, I.b2, mul_one]
      have r3 := ea _ (yba _ hk')
      let u := a * k' * a
      have huK : u ∈ K := haK _ hk'
      have e3 : y * b * k' * a = y * b * a * u := by
        simp only [u]
        rw [show y * b * a * (a * k' * a) = y * b * (a * a) * k' * a by group, I.a2, mul_one]
      have r4 := round u (hKb _ huK) (Or.inl huK)
      have r5 := ea _ (by
        have := cQ _ c2 _ (hQb _ (hQz _ (Or.inl huK)))
        rwa [← mul_assoc, ← mul_assoc] at this)
      have e4 : y * b * a * u * z⁻¹ * b * a = y * a * w * z⁻¹ := by
        rw [← e3, ← e2, ← e1]
        calc y * a * w * b * a * b * a * z⁻¹ * b * a
            = y * a * w * b * (a * b * a) * z⁻¹ * b * a := by group
          _ = y * a * w * (b * b) * a * (b * z⁻¹ * b) * a := by rw [H.braid]; group
          _ = y * a * w * (a * z * a) := by rw [zb', I.b2]; group
          _ = _ := by
            rw [show a * z * a = (a * z⁻¹ * a)⁻¹ by
              simp only [mul_inv_rev, inv_inv, inv_eq_of_mul_eq_one_left I.a2, mul_assoc], za]
      rw [e4] at r5
      rw [e1] at r1
      rw [e2] at r2
      rw [e3] at r3
      exact (((r1.trans r2).trans r3).trans r4).trans r5
  have e : y * a * w₀ * (A ^ t * z⁻¹) = y * a * w₀ * A ^ t * z⁻¹ := by group
  rw [e] at s3
  have := (s1.trans s2).trans s3
  rwa [← mul_assoc] at this

end

end OverlapDense
