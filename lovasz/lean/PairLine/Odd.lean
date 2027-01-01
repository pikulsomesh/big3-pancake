import PairLine.Ring

/-! An odd ring of blocks, with the parity condition for this one ring. -/

set_option linter.unusedSectionVars false

namespace PairLine

open Classical

universe u
variable {G : Type u} [Group G] {a b c z : G} {E : Subgroup G}

section
variable (H : Base a b c z E)
include H

/-- **An odd ring of blocks.** `kap` changes with the letters `b` and `c`. Along the ring of the elements `y i`
the number of letters `b, c` is odd. -/
theorem ham_of_odd [Fintype G] (kap : G → ZMod 2) (kb : ∀ g, kap (g * b) = kap g + 1)
    (kc : ∀ g, kap (g * c) = kap g + 1) (kz : ∀ g, kap (g * z) = kap g)
    (hconn : (blocks a E H.aa H.aE).Connected) (M : G ⧸ E → G ⧸ E) {s : ℕ} (s1 : 1 ≤ s) (y : ℕ → G)
    (hM : ∀ v, M (M v) = v ∧ (M v ≠ v → (blocks a E H.aa H.aE).Adj v (M v)) ∧
      (M v = v ↔ v = ((y 0 : G) : G ⧸ E)))
    (hnx : ∀ i, i < 2 * s → ((y i * a : G) : G ⧸ E) = y (i + 1))
    (hnl : ((y (2 * s) * a : G) : G ⧸ E) = y 0)
    (vinj : ∀ i j, i ≤ 2 * s → j ≤ 2 * s → ((y i : G) : G ⧸ E) = y j → i = j)
    (vM : ∀ i, i ≤ 2 * s → ∃ j, j ≤ 2 * s ∧ M (y i) = y j)
    (odd : ∑ i ∈ Finset.range (2 * s + 1), (kap (y i) + kap (y i * a) + 1) = 1)
    (ha : a ≠ 1) (hb : b ≠ 1) (hc : c ≠ 1) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have : Fintype (G ⧸ E) := Fintype.ofFinite _
  have hm0 : 0 < orderOf (b * c) := orderOf_pos _
  have ai := inv_eq_of_mul_eq_one_left H.aa
  have kr : ∀ (g : G) (i : ℤ), kap (g * (b * c) ^ i) = kap g := by
    have h : ∀ g, kap (g * (b * c)) = kap g := fun g => by
      rw [← mul_assoc, kc, kb]; generalize kap g = s; revert s; decide
    intro g i
    induction i using Int.induction_on with
    | zero => simp
    | succ i ih => rw [zpow_add_one, ← mul_assoc, h, ih]
    | pred i ih => rw [← h, mul_assoc, ← zpow_add_one, sub_add_cancel, ih]
  let pr : G → ZMod 2 := fun t => kap t + kap 1
  have c2 : ∀ u v : ZMod 2, u + u = 0 ∧ u + v + u = v ∧ u + 1 + u = 1 := by decide
  have prt : ∀ g t : G, V4 b z t → kap (g * t) = kap g + pr t := by
    intro g t ht
    have h1 := kb 1; have h2 := kz 1; have h3 := kb z
    rw [one_mul] at h1 h2
    rcases ht with h | h | h | h <;> rw [h] <;> simp only [pr]
    · rw [mul_one, (c2 (kap 1) 0).1, add_zero]
    · rw [kb, h1, (c2 (kap 1) 0).2.2]
    · rw [kz, h2, (c2 (kap 1) 0).1, add_zero]
    · rw [← mul_assoc, kb, kz, h3, h2, (c2 (kap 1) 0).2.2]
  have pr1 : pr 1 = 0 := (c2 (kap 1) 0).1
  have prz : pr z = 0 := by have := prt 1 z (by simp [V4]); rw [kz] at this; simpa using this
  have prb : pr b = 1 := by have := prt 1 b (by simp [V4]); rw [kb] at this; simpa using this.symm
  have prm : ∀ s t : G, V4 b z s → V4 b z t → pr (s * t) = pr s + pr t := fun s t hs ht => by
    simp only [pr]; rw [prt s t ht]; simp only [pr]; ring
  have pra1 : ∀ t : G, V4 b z t → pr (a * t * a) = pr t := by
    have h1 : a * b * a = z * b := by have := H.aba 1; simpa only [one_mul] using this
    have h2 : a * z * a = z := by rw [H.za, H.aa, one_mul]
    have h3 : pr (z * b) = 1 := by rw [prm _ _ (by simp [V4]) (by simp [V4]), prz, prb, zero_add]
    rintro t (h | h | h | h) <;> rw [h]
    · rw [mul_one, H.aa]
    · rw [h1, h3, prb]
    · rw [h2]
    · rw [← h1, show a * (a * b * a) * a = b by simp only [← mul_assoc]; rw [H.aa, one_mul, H.ra], h1, h3, prb]
  have pra : ∀ (i : ℕ) (t : G), V4 b z t → pr (a ^ i * t * (a ^ i)⁻¹) = pr t := by
    intro i t ht
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← ih, ← pra1 _ (v4_pow H ht i), pow_succ', mul_inv_rev, ai]; simp only [mul_assoc]
  set n := 2 * s + 1 with hn
  set v : ℕ → G ⧸ E := fun i => ((y i : G) : G ⧸ E) with hv
  let nx : ℕ → ℕ := fun i => if i + 1 = n then 0 else i + 1
  have nx1 : ∀ i, i + 1 = n → nx i = 0 := fun i h => by simp only [nx, ite_eq_left h]
  have nx2 : ∀ i, i + 1 ≠ n → nx i = i + 1 := fun i h => by simp only [nx, ite_eq_right h]
  have nxl : ∀ i, i < n → nx i < n := fun i h => by
    by_cases h' : i + 1 = n
    · rw [nx1 i h']; omega
    · rw [nx2 i h']; omega
  have hy : ∀ i, i < n → (y i : G ⧸ E) = v i ∧ ((y i * a : G) : G ⧸ E) = v (nx i) := by
    intro i h
    refine ⟨rfl, ?_⟩
    by_cases h' : i + 1 = n
    · rw [nx1 i h', show i = 2 * s by omega]; exact hnl
    · rw [nx2 i h']; exact hnx i (by omega)
  have inj : ∀ i j, i < n → j < n → v i = v j → i = j := fun i j hi hj => vinj i j (by omega) (by omega)
  set W : Finset (G ⧸ E) := (Finset.range n).image v with hW
  have mW : ∀ u, u ∈ W ↔ ∃ i, i < n ∧ v i = u := fun u => by simp [hW]
  obtain ⟨par, rk, hp⟩ := exists_forest hconn W ⟨v 0, (mW _).2 ⟨0, by omega, rfl⟩⟩ M
    (fun v => (hM v).1) (fun v => (hM v).2.1)
    (fun u hu h => hu ((mW u).2 ⟨0, by omega, ((hM u).2.2.1 h).symm⟩))
  have hrep : ∀ u, ∃ y : G, u ∉ W → (y : G ⧸ E) = u ∧ ((y * a : G) : G ⧸ E) = par u := by
    intro u
    by_cases h : u ∉ W
    · obtain ⟨y, hy⟩ := (hp u h).1
      exact ⟨y, fun _ => hy⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose rep hrep using hrep
  let P : Arms a b z E :=
    { W := {u | u ∈ W}
      M := M
      par := par
      rk := rk
      N := ∑ v, rk v
      rep := rep
      rep1 := fun v h1 => (hrep v h1).1
      rep2 := fun v h1 => (hrep v h1).2
      rkl := fun v h1 => (hp v h1).2.1
      rkN := fun v => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      MM := fun v => (hM v).1
      sp := fun v h1 => (hp v h1).2.2 }
  have PW : ∀ u, u ∈ P.W ↔ ∃ i, i < n ∧ v i = u := mW
  let X : Set G := {x | ∃ i, i < n ∧ ∃ t, V4 b z t ∧ (x = y i * t ∨ x = y i * a * t)}
  refine P.ham_more H X ?_ ?_ ?_ ?_ ha hb hc hab hac hbc
  · rintro x ⟨i, hi, t, ht, h | h⟩
    · refine ⟨i, hi, _, v4_a H ht, Or.inr ?_⟩
      rw [h]; simp only [← mul_assoc]; rw [H.ra]
    · refine ⟨i, hi, _, v4_a H ht, Or.inl ?_⟩
      rw [h]; simp only [← mul_assoc]
  · rintro x ⟨i, hi, t, ht, h | h⟩
    · exact ⟨i, hi, t * b, H.v4_mul ht (by simp [V4]), Or.inl (by rw [h, mul_assoc])⟩
    · exact ⟨i, hi, t * b, H.v4_mul ht (by simp [V4]), Or.inr (by rw [h, mul_assoc])⟩
  · rintro x ⟨i, hi, t, ht, h | h⟩
    · rw [PW]; exact ⟨i, hi, by rw [h, H.mk_mul (H.v4_mem ht), (hy i hi).1]⟩
    · rw [PW]; exact ⟨nx i, nxl i hi, by rw [h, H.mk_mul (H.v4_mem ht), (hy i hi).2]⟩
  intro f F fc fa fb
  have S : ∀ x : G, (x : G ⧸ E) ∈ (Set.univ : Set (G ⧸ E)) → f (x * c) = f x := fun x _ => fc x
  -- the other octagons are quiet on the ring
  have quiet : ∀ i, i < n → ∀ x : G, (x : G ⧸ E) = v (nx i) → (¬ ∃ t, V4 b z t ∧ x = y i * a * t) →
      (¬ ∃ t, V4 b z t ∧ x = y (nx i) * t) → Plan.Z0 b z f x := by
    intro i hi x hx h1 h2
    by_cases tg : P.Sw x
    · rcases P.cls H hx tg with ⟨h3, -⟩ | ⟨u, h3, h4, t, ht, rfl⟩
      · exact absurd ((PW _).2 ⟨_, nxl i hi, rfl⟩) h3
      · refine Plan.Z0_v4 H ht (P.child H F hm0 h3 fun h5 => h3 ?_)
        obtain ⟨j, hj, e⟩ := vM (nx i) (by have := nxl i hi; omega)
        have h6 : M u = v (nx i) := h5.symm.trans h4
        exact (PW _).2 ⟨j, by omega, (show v j = M (v (nx i)) from e.symm).trans (by rw [← h6, (hM u).1])⟩
    · have hx' : ∀ t, V4 b z t → x * t ∉ X := by
        rintro t ht ⟨j, hj, t', ht', h | h⟩
        · have h3 : (x : G ⧸ E) = v j := by
            rw [← (hy j hj).1, ← H.mk_mul (H.v4_mem ht') (y j), ← h, H.mk_mul (H.v4_mem ht)]
          have := inj _ _ (nxl i hi) hj (hx.symm.trans h3)
          exact h2 ⟨t' * t⁻¹, H.v4_mul ht' (H.v4_inv ht), by
            rw [this, ← mul_assoc, ← h, mul_inv_cancel_right]⟩
        · have h3 : (x : G ⧸ E) = v (nx j) := by
            rw [← (hy j hj).2, ← H.mk_mul (H.v4_mem ht') (y j * a), ← h, H.mk_mul (H.v4_mem ht)]
          have h4 := inj _ _ (nxl i hi) (nxl j hj) (hx.symm.trans h3)
          have : i = j := by
            simp only [nx] at h4; split_ifs at h4 <;> omega
          exact h1 ⟨t' * t⁻¹, H.v4_mul ht' (H.v4_inv ht), by
            rw [this, ← mul_assoc, ← h, mul_inv_cancel_right]⟩
      refine ⟨fb x tg (by simpa using hx' 1 (by simp [V4])),
        fb _ (P.sw_v4' H (by simp [V4]) tg) (hx' z (by simp [V4]))⟩
  have sX : ∀ i, i < n → ∀ t, V4 b z t → f (y i * a * t) = f (y i * (a * t * a)) := by
    intro i hi t ht
    have := fa (y i * (a * t * a)) ⟨i, hi, _, v4_a H ht, Or.inl rfl⟩
    rw [← this]; simp only [← mul_assoc]; rw [H.ra]
  -- from one block of the ring to the next
  have move : ∀ i, i < n → ∃ t, V4 b z t ∧ kap (y (nx i)) = kap (y i * a) + 1 + pr t ∧
      ∀ s, V4 b z s → f (y (nx i) * s) = f (y i * (a * (t * s) * a)) := by
    intro i hi
    have hg := (hy i hi).2
    have hh := (hy _ (nxl i hi)).1
    obtain ⟨t, ht, ⟨j, e⟩, h⟩ := carry H S (g := y i * a) (h := y (nx i)) trivial (hh.trans hg.symm) hm0
      (by
        rintro ⟨t, ht, e⟩
        have h1 : ((y (nx i) * a : G) : G ⧸ E) = v i := by
          rw [e, Plan.mk_ta H ht, H.ra, (hy i hi).1]
        have := inj _ _ (nxl _ (nxl i hi)) hi ((hy _ (nxl i hi)).2.symm.trans h1)
        simp only [nx] at this; split_ifs at this <;> omega)
      (fun x hx => quiet i hi x (hx.trans hg))
    refine ⟨t, ht, ?_, fun s hs => ?_⟩
    · rw [e, ← mul_assoc, prt _ t ht, kb, kr]
    · rw [h s hs, mul_assoc, sX i hi _ (H.v4_mul ht hs)]
  have along : ∀ i, i < n → ∃ t, V4 b z t ∧ pr t = ∑ l ∈ Finset.range i, (kap (y l * a) + 1 + kap (y (l + 1))) ∧
      ∀ s, V4 b z s → f (y i * s) = f (y 0 * (t * (a ^ i * s * (a ^ i)⁻¹))) := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨1, by simp [V4], by simp [pr1], fun s _ => by simp⟩
    | succ i ih =>
      intro hi
      obtain ⟨t, ht, e, h⟩ := ih (by omega)
      obtain ⟨t', ht', e', h'⟩ := move i (by omega)
      rw [nx2 i (by omega)] at e' h'
      refine ⟨t * (a ^ (i + 1) * t' * (a ^ (i + 1))⁻¹), H.v4_mul ht (v4_pow H ht' _), ?_, fun s hs => ?_⟩
      · rw [prm _ _ ht (v4_pow H ht' _), pra _ _ ht', Finset.sum_range_succ, ← e, e']
        have : ∀ u v w : ZMod 2, u + v = u + (w + (w + v)) := by decide
        exact this _ _ _
      · rw [h' s hs, h _ (v4_a H (H.v4_mul ht' hs))]
        congr 2
        rw [pow_succ, mul_inv_rev, ai]
        simp only [mul_assoc]
        rw [← mul_assoc (a ^ i)⁻¹ (a ^ i), inv_mul_cancel, one_mul, ← mul_assoc a a, H.aa, one_mul]
  -- once around
  obtain ⟨t, ht, e, h⟩ := along (2 * s) (by omega)
  obtain ⟨t', ht', e', h'⟩ := move (2 * s) (by omega)
  rw [nx1 _ rfl] at e' h'
  have ev : a ^ (2 * s) = 1 := by rw [pow_mul, pow_two, H.aa, one_pow]
  set T := t * (a * t' * a) with hT
  have hTv : V4 b z T := H.v4_mul ht (v4_a H ht')
  have χT : pr T = 1 := by
    have h1 := pra 1 _ ht'
    rw [pow_one, ai] at h1
    rw [hT, prm _ _ ht (v4_a H ht'), h1, ← odd, hn, Finset.sum_range_succ, e]
    have h2 : ∀ k, ∑ l ∈ Finset.range k, (kap (y l * a) + 1 + kap (y (l + 1))) + (kap (y k * a) + 1 + kap (y 0)) =
        ∑ i ∈ Finset.range k, (kap (y i) + kap (y i * a) + 1) + (kap (y k) + kap (y k * a) + 1) := by
      intro k
      induction k with
      | zero => simp; ring
      | succ k ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
        have : ∀ A B C D F : ZMod 2, A + (B + 1 + C) + (D + 1 + F) = A + (B + 1 + F) + (C + D + 1) := by decide
        exact this _ _ _ _ _
    rw [← h2, e']
    have : ∀ A B C : ZMod 2, A + C = A + (B + 1 + (B + 1 + C)) := by decide
    exact this _ _ _
  have round : ∀ s, V4 b z s → f (y 0 * s) = f (y 0 * (T * (a * s * a))) := by
    intro s hs
    rw [h' s hs, h _ (v4_a H (H.v4_mul ht' hs)), ev]
    congr 2
    rw [hT]; simp only [one_mul, inv_one, mul_one, mul_assoc]
    rw [← mul_assoc a a, H.aa, one_mul]
  have aba' : a * b * a = z * b := by have := H.aba 1; simpa only [one_mul] using this
  have aza : a * z * a = z := by rw [H.za, H.aa, one_mul]
  have azb : a * (z * b) * a = b := by
    rw [← aba']; simp only [← mul_assoc]; rw [H.aa, one_mul, H.ra]
  have r1 := round 1 (by simp [V4])
  have r2 := round b (by simp [V4])
  have r3 := round z (by simp [V4])
  have r4 := round (z * b) (by simp [V4])
  rw [mul_one a, H.aa, mul_one] at r1
  rw [aba'] at r2; rw [aza] at r3; rw [azb] at r4
  have start : ∀ s, V4 b z s → f (y 0 * s) = f (y 0) := by
    have hT' : T = b ∨ T = z * b := by
      rcases hTv with h | h | h | h
      · rw [h, pr1] at χT; exact absurd χT (by decide)
      · exact Or.inl h
      · rw [h, prz] at χT; exact absurd χT (by decide)
      · exact Or.inr h
    have q1 : b * (z * b) = z := by rw [← mul_assoc, ← H.bz, H.rb]
    have q2 : z * b * (z * b) = 1 := by rw [mul_assoc, q1, H.zz]
    have q3 : z * b * z = b := H.zbz
    rcases hT' with h | h <;> rw [h] at r1 r2 r3 r4
    · rw [q1] at r2; rw [← H.bz] at r3
      rw [mul_one] at r1
      rintro s (h | h | h | h) <;> rw [h]
      · rw [mul_one]
      · exact r1.symm
      · rw [← r2, ← r1]
      · rw [← r3, ← r2, ← r1]
    · rw [q3] at r3; rw [H.rb] at r4
      rw [mul_one] at r1
      rintro s (h | h | h | h) <;> rw [h]
      · rw [mul_one]
      · rw [← r3, ← r4, ← r1]
      · rw [← r4, ← r1]
      · exact r1.symm
  have all : ∀ i, i < n → ∀ s, V4 b z s → f (y i * s) = f (y 0) := by
    intro i hi s hs
    obtain ⟨t, ht, -, h⟩ := along i hi
    rw [h s hs, start _ (H.v4_mul ht (v4_pow H hs i))]
  have all' : ∀ i, i < n → ∀ s, V4 b z s → f (y i * a * s) = f (y 0) := by
    intro i hi s hs
    rw [sX i hi s hs, all i hi _ (v4_a H hs)]
  have z0 : ∀ g : G, (∀ s, V4 b z s → f (g * s) = f (y 0)) → Plan.Z0 b z f g := fun g h =>
    ⟨by rw [h b (by simp [V4])]; simpa using (h 1 (by simp [V4])).symm,
      by rw [mul_assoc, h _ (by simp [V4]), h z (by simp [V4])]⟩
  refine ⟨f (y 0), fun x hx => ?_⟩
  -- the block of `x` is `v (nx i)` for some `i`
  obtain ⟨j, hj, hxj⟩ := (PW _).1 hx
  obtain ⟨i, hi, rfl⟩ : ∃ i, i < n ∧ nx i = j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · exact ⟨2 * s, by omega, by rw [nx1 _ rfl, h]⟩
    · exact ⟨j - 1, by omega, by rw [nx2 _ (by omega)]; omega⟩
  have h1 := (hy _ hj).1
  have k1 := all _ hj 1 (by simp [V4])
  rw [mul_one] at k1
  rw [block_const H S hm0 (v := v (nx i)) trivial (fun g hg => ?_) h1
    (by rw [all _ hj z (by simp [V4]), k1]) x hxj.symm, k1]
  by_cases h2 : ∃ t, V4 b z t ∧ g = y i * a * t
  · obtain ⟨t, ht, rfl⟩ := h2
    exact Plan.Z0_v4 H ht (z0 _ (all' i hi))
  by_cases h3 : ∃ t, V4 b z t ∧ g = y (nx i) * t
  · obtain ⟨t, ht, rfl⟩ := h3
    exact Plan.Z0_v4 H ht (z0 _ (all _ hj))
  exact quiet i hi g hg h2 h3

end

end PairLine
