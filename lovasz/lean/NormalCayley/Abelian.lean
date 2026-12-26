import NormalCayley.Layers

/-!
# Hamilton cycles in Cayley graphs of abelian groups

A classical fact, proved here because mathlib does not have it.
-/

open Relation Equiv

namespace NormalCayley

/-- Joining two cycles of a permutation: if `v` is not in the cycle of `u`, then `f * swap u v`
joins the two cycles. -/
lemma sameCycle_mul_swap {X : Type*} [Finite X] [DecidableEq X] (f : Perm X) (u v : X)
    (huv : ¬ f.SameCycle u v) (x : X) (hx : f.SameCycle u x ∨ f.SameCycle v x) :
    (f * swap u v).SameCycle u x := by
  set g := f * swap u v with hg
  have gu : g u = f v := by simp [hg]
  have gv : g v = f u := by simp [hg]
  have go : ∀ z, z ≠ u → z ≠ v → g z = f z := fun z h1 h2 => by
    simp [hg, swap_apply_of_ne_of_ne h1 h2]
  have key : ∀ w : X, (∀ i : ℕ, ∀ w', (w' = u ∨ w' = v) → (f ^ i) w = w' → w' = w) →
      ∀ i : ℕ, g.SameCycle (f w) ((f ^ (i + 1)) w) := by
    intro w hw i
    induction i with
    | zero => simpa using Perm.SameCycle.refl _ _
    | succ i ih =>
      rw [pow_succ', Perm.mul_apply]
      by_cases h : (f ^ (i + 1)) w = w
      · rw [h]
      · rw [← go _ (fun h' => h (h'.trans (hw _ _ (Or.inl rfl) h')))
          (fun h' => h (h'.trans (hw _ _ (Or.inr rfl) h'))), Perm.sameCycle_apply_right]
        exact ih
  have all : ∀ w : X, (∀ i : ℕ, ∀ w', (w' = u ∨ w' = v) → (f ^ i) w = w' → w' = w) →
      ∀ x, f.SameCycle w x → g.SameCycle (f w) x := by
    intro w hw x hx
    obtain ⟨i, hi⟩ := (Perm.sameCycle_apply_left.2 hx).exists_nat_pow_eq
    have := key w hw i
    rwa [pow_succ, Perm.mul_apply, hi] at this
  have hu := all u (by
    rintro i w' (rfl | rfl) h
    · rfl
    · exact absurd ⟨i, by simpa using h⟩ huv)
  have hv := all v (by
    rintro i w' (rfl | rfl) h
    · exact absurd (Perm.SameCycle.symm ⟨i, by simpa using h⟩) huv
    · rfl)
  have h1 : g.SameCycle u (f v) := by rw [← gu, Perm.sameCycle_apply_right]
  rcases hx with hx | hx
  · exact (hu u (.refl _ _)).symm.trans (hu x hx)
  · exact h1.trans (hv x hx)

variable {G : Type*} [CommGroup G] [Finite G]

/-- A Hamilton cycle on the subset `A`, given by a permutation that fixes everything else. -/
structure On (S A : Set G) (σ : Perm G) : Prop where
  out : ∀ x, x ∉ A → σ x = x
  arc : ∀ x ∈ A, x⁻¹ * σ x ∈ S
  one : ∀ x ∈ A, ∀ y, y ∈ A ↔ σ.SameCycle x y

/-- Adding one more generator. -/
lemma On.extend {S : Set G} (hS : ∀ s ∈ S, s⁻¹ ∈ S) {H : Subgroup G} (hH : H ≠ ⊥) {τ : Perm G}
    (hτ : On S (H : Set G) τ) {s : G} (hs : s ∈ S) :
    ∃ σ, On S ((H ⊔ Subgroup.zpowers s : Subgroup G) : Set G) σ := by
  classical
  let A : ℕ → Set G := fun j => {x | ∃ i ≤ j, ∃ h ∈ H, x = s ^ i * h}
  have hτi : On S (H : Set G) τ⁻¹ := by
    refine ⟨fun x hx => by rw [Perm.inv_eq_iff_eq, hτ.out x hx], fun x hx => ?_, fun x hx y => ?_⟩
    · have h1 : τ⁻¹ x ∈ (H : Set G) := by
        rw [hτ.one x hx, ← Perm.sameCycle_inv, Perm.sameCycle_apply_right]
      have := hS _ (hτ.arc _ h1)
      simpa [mul_comm] using this
    · rw [hτ.one x hx, Perm.sameCycle_inv]
  have hne : ∀ κ, On S (H : Set G) κ → ∀ h ∈ H, κ h ≠ h := by
    intro κ hκ h hh he
    apply hH
    rw [eq_bot_iff]
    have hfix : ∀ y ∈ H, y = h := by
      intro y hy
      obtain ⟨i, hi⟩ := (hκ.one h hh y).1 hy
      rw [← hi]; exact Function.IsFixedPt.perm_zpow he i
    intro y hy
    rw [Subgroup.mem_bot, hfix y hy, ← hfix 1 H.one_mem]
  have hmem : ∀ κ, On S (H : Set G) κ → ∀ h ∈ H, κ h ∈ H := fun κ hκ h hh => by
    have := (hκ.one h hh (κ h)).2 (Perm.sameCycle_apply_right.2 (.refl _ _))
    exact this
  -- as long as the layers are new, one more can be added
  have step : ∀ j, (∀ i < j, s ^ (i + 1) ∉ A i) →
      ∃ σ κ, ∃ h ∈ H, On S (A j) σ ∧ On S (H : Set G) κ ∧ σ (s ^ j * h) = s ^ j * κ h := by
    intro j
    induction j with
    | zero =>
      intro _
      have : A 0 = (H : Set G) := by
        ext x; constructor
        · rintro ⟨i, hi, h, hh, rfl⟩
          obtain rfl : i = 0 := by omega
          simpa using hh
        · intro hx; exact ⟨0, le_rfl, x, hx, by simp⟩
      exact ⟨τ, τ, 1, H.one_mem, this ▸ hτ, hτ, by simp⟩
    | succ j ih =>
      intro hnew
      obtain ⟨σ, κ, h, hh, hσ, hκ, htop⟩ := ih fun i hi => hnew i (by omega)
      have hin := hnew j (by omega)
      set t := s ^ (j + 1) with ht
      have hκi : On S (H : Set G) κ⁻¹ := by
        refine ⟨fun x hx => by rw [Perm.inv_eq_iff_eq, hκ.out x hx], fun x hx => ?_,
          fun x hx y => ?_⟩
        · have h1 : κ⁻¹ x ∈ (H : Set G) := by
            rw [hκ.one x hx, ← Perm.sameCycle_inv, Perm.sameCycle_apply_right]
          have := hS _ (hκ.arc _ h1)
          simpa [mul_comm] using this
        · rw [hκ.one x hx, Perm.sameCycle_inv]
      have hdis : ∀ k ∈ H, t * k ∉ A j := by
        rintro k hk ⟨i, hi, k', hk', he⟩
        exact hin ⟨i, hi, k' * k⁻¹, H.mul_mem hk' (H.inv_mem hk), by
          rw [← mul_assoc, ← he, mul_inv_cancel_right]⟩
      have hA : ∀ x, x ∈ A (j + 1) ↔ x ∈ A j ∨ ∃ k ∈ H, x = t * k := by
        intro x; constructor
        · rintro ⟨i, hi, k, hk, rfl⟩
          rcases Nat.lt_or_ge j i with h' | h'
          · obtain rfl : i = j + 1 := by omega
            exact Or.inr ⟨k, hk, rfl⟩
          · exact Or.inl ⟨i, h', k, hk, rfl⟩
        · rintro (⟨i, hi, k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
          · exact ⟨i, by omega, k, hk, rfl⟩
          · exact ⟨j + 1, le_rfl, k, hk, rfl⟩
      let ν : Perm G := Equiv.mulLeft t * κ⁻¹ * (Equiv.mulLeft t)⁻¹
      have hν : ∀ k, ν (t * k) = t * κ⁻¹ k := by intro k; simp [ν]
      have hνo : ∀ x ∈ A j, ν x = x := by
        intro x hx
        have h1 : t⁻¹ * x ∉ (H : Set G) := fun h' => hdis _ h' (by simpa using hx)
        have := hν (t⁻¹ * x)
        rw [hκi.out _ h1] at this
        simpa using this
      let f := σ * ν
      have hf1 : ∀ x ∈ A j, f x = σ x := fun x hx => by simp [f, hνo x hx]
      have hf2 : ∀ k ∈ H, f (t * k) = t * κ⁻¹ k := fun k hk => by
        simp only [f, Perm.mul_apply, hν]
        exact hσ.out _ (hdis _ (hmem _ hκi k hk))
      have hσm : ∀ x ∈ A j, σ x ∈ A j := fun x hx =>
        (hσ.one x hx _).2 (Perm.sameCycle_apply_right.2 (.refl _ _))
      have hp1 : ∀ x ∈ A j, ∀ i : ℕ, (f ^ i) x = (σ ^ i) x ∧ (σ ^ i) x ∈ A j := by
        intro x hx i
        induction i with
        | zero => exact ⟨rfl, hx⟩
        | succ i ih =>
          rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih.1]
          exact ⟨hf1 _ ih.2, hσm _ ih.2⟩
      have hp2 : ∀ k ∈ H, ∀ i : ℕ, (f ^ i) (t * k) = t * (κ⁻¹ ^ i) k ∧ (κ⁻¹ ^ i) k ∈ H := by
        intro k hk i
        induction i with
        | zero => exact ⟨rfl, hk⟩
        | succ i ih =>
          rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih.1]
          exact ⟨hf2 _ ih.2, hmem _ hκi _ ih.2⟩
      set u := s ^ j * h with hu
      set v := t * κ h with hv
      have huA : u ∈ A j := ⟨j, le_rfl, h, hh, rfl⟩
      have hκh := hmem _ hκ h hh
      have huv : ¬ f.SameCycle u v := by
        intro hc
        obtain ⟨i, hi⟩ := hc.exists_nat_pow_eq
        have := hp1 u huA i
        rw [hi] at this
        exact hdis _ hκh (by rw [← hv, this.1]; exact this.2)
      have hfv : f v = u * s := by
        rw [hv, hf2 _ hκh, show κ⁻¹ (κ h) = h by simp, ht, hu, pow_succ]
        rw [mul_assoc, mul_assoc, mul_comm s h]
      have hfu : f u = v * s⁻¹ := by
        rw [hf1 u huA, hu, htop, hv, ht, pow_succ]
        rw [mul_assoc (s ^ j), mul_comm s, ← mul_assoc, mul_inv_cancel_right]
      have huv' : u ≠ v := fun h' => huv (h' ▸ .refl _ _)
      have hreach : ∀ x ∈ A (j + 1), (f * swap u v).SameCycle u x := by
        intro x hx
        apply sameCycle_mul_swap f u v huv
        rcases (hA x).1 hx with hx | ⟨k, hk, rfl⟩
        · left
          obtain ⟨i, hi⟩ := ((hσ.one u huA x).1 hx).exists_nat_pow_eq
          exact ⟨i, by rw [zpow_natCast, (hp1 u huA i).1, hi]⟩
        · right
          obtain ⟨i, hi⟩ := ((hκi.one _ hκh k).1 hk).exists_nat_pow_eq
          exact ⟨i, by rw [zpow_natCast, (hp2 _ hκh i).1, hi]⟩
      have hout : ∀ x, x ∉ A (j + 1) → (f * swap u v) x = x := by
        intro x hx
        have h1 : x ∉ A j := fun h' => hx ((hA x).2 (Or.inl h'))
        have h2 : t⁻¹ * x ∉ (H : Set G) := fun h' => hx ((hA x).2 (Or.inr ⟨_, h', by simp⟩))
        have h3 : ν x = x := by
          have := hν (t⁻¹ * x)
          rw [hκi.out _ h2] at this
          simpa using this
        rw [Perm.mul_apply, swap_apply_of_ne_of_ne (fun h' => h1 (by rw [h']; exact huA))
          (fun h' => hx ((hA x).2 (Or.inr ⟨_, hκh, h'⟩)))]
        simp only [f, Perm.mul_apply, h3, hσ.out x h1]
      refine ⟨f * swap u v, κ⁻¹, h, hh, ⟨hout, ?_, ?_⟩, hκi, ?_⟩
      · intro x hx
        by_cases hxu : x = u
        · rw [hxu, Perm.mul_apply, swap_apply_left, hfv, inv_mul_cancel_left]; exact hs
        by_cases hxv : x = v
        · rw [hxv, Perm.mul_apply, swap_apply_right, hfu, inv_mul_cancel_left]; exact hS _ hs
        rw [Perm.mul_apply, swap_apply_of_ne_of_ne hxu hxv]
        rcases (hA x).1 hx with hx | ⟨k, hk, rfl⟩
        · rw [hf1 x hx]; exact hσ.arc x hx
        · rw [hf2 k hk]
          have := hκi.arc k hk
          rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      · intro x hx y
        constructor
        · intro hy; exact (hreach x hx).symm.trans (hreach y hy)
        · intro hxy
          by_contra hy
          obtain ⟨i, hi⟩ := hxy.symm
          rw [Function.IsFixedPt.perm_zpow (hout y hy) i] at hi
          exact hy (hi ▸ hx)
      · have h1 : t * h ≠ u := fun h' => hdis h hh (h' ▸ huA)
        have h2 : t * h ≠ v := fun h' => hne κ hκ h hh (mul_left_cancel h').symm
        rw [Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2, hf2 h hh]
  -- the layers cannot all be different
  have hstop : ∃ i, s ^ (i + 1) ∈ A i := by
    refine ⟨orderOf s, 1, orderOf_pos s, 1, H.one_mem, ?_⟩
    rw [pow_succ, pow_orderOf_eq_one]; simp
  classical
  let m := Nat.find hstop
  have hm := Nat.find_spec hstop
  have hmin : ∀ i, i < m → s ^ (i + 1) ∉ A i := fun i hi => Nat.find_min hstop hi
  have hA : A m = ((H ⊔ Subgroup.zpowers s : Subgroup G) : Set G) := by
    have hcl : ∀ x ∈ A m, s * x ∈ A m := by
      rintro x ⟨i, hi, k, hk, rfl⟩
      rcases Nat.lt_or_ge i m with h' | h'
      · exact ⟨i + 1, h', k, hk, by rw [pow_succ', mul_assoc]⟩
      · obtain rfl : i = m := le_antisymm hi h'
        obtain ⟨i', hi', k', hk', he⟩ := hm
        exact ⟨i', hi', k' * k, H.mul_mem hk' hk, by
          rw [← mul_assoc, ← pow_succ', ← mul_assoc]; exact congrArg (· * k) he⟩
    have hclp : ∀ n : ℕ, ∀ x ∈ A m, s ^ n * x ∈ A m := by
      intro n x hx
      induction n with
      | zero => simpa using hx
      | succ n ih => rw [pow_succ', mul_assoc]; exact hcl _ ih
    ext x
    constructor
    · rintro ⟨i, _, k, hk, rfl⟩
      exact Subgroup.mul_mem _ ((le_sup_right : _ ≤ H ⊔ _)
        (Subgroup.pow_mem _ (Subgroup.mem_zpowers s) i)) ((le_sup_left : H ≤ _) hk)
    · intro hx
      obtain ⟨k, hk, z, hz, rfl⟩ := Subgroup.mem_sup.1 hx
      obtain ⟨n, rfl⟩ := (isOfFinOrder_of_finite s).mem_powers_iff_mem_zpowers.2 hz
      rw [mul_comm]
      exact hclp n k ⟨0, Nat.zero_le _, k, hk, by simp⟩
  obtain ⟨σ, κ, h, hh, hσ, -, -⟩ := step m hmin
  exact ⟨σ, hA ▸ hσ⟩

/-- Every Cayley graph of a nontrivial finite abelian group, for a symmetric generating set, has a
Hamilton cycle (on two points: the edge there and back). -/
theorem cyc_of_comm [Nontrivial G] {S : Set G} (hS : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure S = ⊤) : Cyc fun x y : G => x⁻¹ * y ∈ S := by
  classical
  have h1 : ∃ s ∈ S, s ≠ 1 := by
    by_contra hc
    push Not at hc
    have : Subgroup.closure S = ⊥ := Subgroup.closure_eq_bot_iff.2 fun s hs => hc s hs
    exact bot_ne_top (this.symm.trans hgen)
  obtain ⟨s, hs, hs1⟩ := h1
  let P : Set (Subgroup G) := {H | H ≠ ⊥ ∧ ∃ σ, On S (H : Set G) σ}
  have hP : P.Nonempty := by
    refine ⟨Subgroup.zpowers s, by simpa using hs1, ?_⟩
    have hsZ := Subgroup.mem_zpowers s
    let σ : Perm G := Perm.ofSubtype (p := (· ∈ Subgroup.zpowers s))
      (Equiv.mulLeft (⟨s, hsZ⟩ : Subgroup.zpowers s))
    have hσ : ∀ x ∈ Subgroup.zpowers s, σ x = s * x := fun x hx =>
      Perm.ofSubtype_apply_of_mem _ hx
    have hσo : ∀ x, x ∉ Subgroup.zpowers s → σ x = x := fun x hx =>
      Perm.ofSubtype_apply_of_not_mem _ hx
    have hpow : ∀ x ∈ Subgroup.zpowers s, ∀ n : ℕ, (σ ^ n) x = s ^ n * x := by
      intro x hx n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply, ih, hσ _ (Subgroup.mul_mem _ (Subgroup.pow_mem _ hsZ n) hx),
          pow_succ', mul_assoc]
    refine ⟨σ, hσo, fun x hx => ?_, fun x hx y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
    · rw [hσ x hx, mul_comm s x, inv_mul_cancel_left]; exact hs
    · obtain ⟨n, hn⟩ := (isOfFinOrder_of_finite s).mem_powers_iff_mem_zpowers.2
        (Subgroup.mul_mem _ hy (Subgroup.inv_mem _ hx))
      refine ⟨n, ?_⟩
      rw [zpow_natCast, hpow x hx n]
      simp only at hn
      rw [hn, inv_mul_cancel_right]
    · obtain ⟨n, hn⟩ := hy.exists_nat_pow_eq
      rw [hpow x hx n] at hn
      exact hn ▸ Subgroup.mul_mem _ (Subgroup.pow_mem _ hsZ n) hx
  obtain ⟨H, hH⟩ := (Set.toFinite P).exists_maximal hP
  obtain ⟨⟨h0, τ, hτ⟩, hmax⟩ := hH
  have htop : H = ⊤ := by
    rw [eq_top_iff, ← hgen, Subgroup.closure_le]
    intro t ht
    obtain ⟨σ, hσ⟩ := hτ.extend hS h0 ht
    have := hmax (y := H ⊔ Subgroup.zpowers t)
      ⟨fun h => h0 (eq_bot_iff.2 (h ▸ le_sup_left)), σ, hσ⟩ le_sup_left
    exact this ((le_sup_right : _ ≤ H ⊔ _) (Subgroup.mem_zpowers t))
  subst htop
  exact ⟨τ, fun x => hτ.arc x trivial, fun x y => (hτ.one x trivial y).1 trivial⟩

end NormalCayley
