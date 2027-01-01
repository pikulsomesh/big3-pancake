import Parallel.Core
import Parallel.Table

/-! The step for one coset of `⟨x⟩`: one, two or three neighbouring lines of it are old. -/

set_option linter.unusedSectionVars false

namespace Parallel

open Equiv

variable {C : Type*} [Group C] {x r : C} {S : Set C}

/-- The standing assumptions: `x` has order 4, `r ^ e` commutes with `x`, and `x ^ 2` does not
normalize `⟨r⟩`. -/
structure Hyp (x r : C) (e : ℕ) : Prop where
  x4 : x ^ 4 = 1
  cen : x * r ^ e = r ^ e * x
  he : 0 < e
  hm : 4 * e < orderOf r
  nor : x ^ 2 * r * x ^ 2 ∉ Subgroup.zpowers r

namespace Hyp
variable {e : ℕ} (H : Hyp x r e)
include H

lemma x2 : x ^ 2 ∉ Subgroup.zpowers r := fun h =>
  H.nor (mul_mem (mul_mem h (Subgroup.mem_zpowers r)) h)

lemma x1 : x ∉ Subgroup.zpowers r := fun h => H.x2 (pow_mem h 2)

lemma x3 : x ^ 3 ∉ Subgroup.zpowers r := fun h => H.x1 (by
  have : x = (x ^ 3)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_succ']; exact H.x4
  rw [this]; exact inv_mem h)

lemma sep {p : C} {s t : Fin 4} {k : ℤ} (h : p * x ^ (s : ℕ) * r ^ k = p * x ^ (t : ℕ)) : s = t := by
  have h1 : ∀ a b : ℕ, a < 4 → b < 4 → a < b → p * x ^ a * r ^ k ≠ p * x ^ b := by
    intro a b ha hb hab h
    rw [mul_assoc, mul_right_inj] at h
    have h2 : r ^ k = x ^ (b - a) := by
      apply mul_left_cancel (a := x ^ a); rw [h, ← pow_add]; congr 1; omega
    have h3 : x ^ (b - a) ∈ Subgroup.zpowers r := by rw [← h2]; exact Subgroup.zpow_mem_zpowers r k
    have h4 : b - a = 1 ∨ b - a = 2 ∨ b - a = 3 := by omega
    rcases h4 with h4 | h4 | h4 <;> rw [h4] at h3
    · rw [pow_one] at h3; exact H.x1 h3
    · exact H.x2 h3
    · exact H.x3 h3
  rcases lt_trichotomy (s : ℕ) t with h2 | h2 | h2
  · exact absurd h (h1 _ _ s.2 t.2 h2)
  · exact Fin.ext h2
  · have h3 : p * x ^ (t : ℕ) * r ^ (-k) = p * x ^ (s : ℕ) := by
      rw [← h, mul_assoc, ← zpow_add]; simp
    exfalso
    have h4 : ∀ a b : ℕ, a < 4 → b < 4 → a < b → p * x ^ a * r ^ (-k) ≠ p * x ^ b := by
      intro a b ha hb hab h
      rw [mul_assoc, mul_right_inj] at h
      have h2 : r ^ (-k) = x ^ (b - a) := by
        apply mul_left_cancel (a := x ^ a); rw [h, ← pow_add]; congr 1; omega
      have h3 : x ^ (b - a) ∈ Subgroup.zpowers r := by
        rw [← h2]; exact Subgroup.zpow_mem_zpowers r _
      have h4 : b - a = 1 ∨ b - a = 2 ∨ b - a = 3 := by omega
      rcases h4 with h4 | h4 | h4 <;> rw [h4] at h3
      · rw [pow_one] at h3; exact H.x1 h3
      · exact H.x2 h3
      · exact H.x3 h3
    exact h4 _ _ t.2 s.2 h2 h3

lemma next (p : C) (s : Fin 4) : p * x ^ ((s + 1 : Fin 4) : ℕ) = p * x ^ (s : ℕ) * x := by
  rw [mul_assoc, ← pow_succ]
  fin_cases s <;> simp
  exact H.x4

lemma cen_zpow (k : ℤ) : x * (r ^ e) ^ k = (r ^ e) ^ k * x :=
  ((show Commute x (r ^ e) from H.cen).zpow_right k).eq

lemma cen_pow (s k : ℕ) : x ^ s * r ^ (e * k) = r ^ (e * k) * x ^ s := by
  rw [pow_mul]
  exact (((show Commute x (r ^ e) from H.cen).pow_right k).pow_left s).eq

/-- Exponents below the order are determined. -/
lemma expo {g : C} {a b : ℕ} (ha : a < orderOf r) (hb : b < orderOf r)
    (h : g * r ^ a = g * r ^ b) : a = b :=
  pow_injOn_Iio_orderOf ha hb (mul_left_cancel h)

end Hyp

lemma Inv.pow (hS : Inv x S) (g : C) (k : ℕ) : g * x ^ k ∈ S ↔ g ∈ S := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mul_assoc, hS, ih]

section Step
variable [Finite C] {β : Type*} {e : ℕ} {p : β → C}

lemma ret_step (hS : Inv x S) (hinj : Function.Injective (str r e p)) {n n' : β × Fin 4} {d : ℕ}
    (hd : 0 < d) (hval : str r e p n * r ^ d = str r e p n')
    (hfree : ∀ k < d, str r e p n * r ^ k ∉ S)
    (hgap : ∀ n'' k, 0 < k → k < d → str r e p n * r ^ k ≠ str r e p n'') :
    ret (sw x r S hS) (str r e p) n = n' :=
  ret_eq _ hinj hd (by rw [run hS hfree d le_rfl, hval])
    fun k h0 hk m' => by rw [run hS hfree k hk.le]; exact hgap m' k h0 hk

lemma ret_old {U : Set C} (G : Good x r e S U) {n : β × Fin 4} (h : str r e p n ∈ U) :
    str r e p (ret (sw x r S G.inv) (str r e p) n) ∈ U := by
  rw [← ret_spec (sw x r S G.inv) (str r e p) n]; exact G.maps_pow h _

end Step

lemma vec4 (τ : Fin 4 → Fin 4) : ![τ 0, τ 1, τ 2, τ 3] = τ := by
  funext s; fin_cases s <;> rfl

lemma nx1_orb (τ : Fin 4 → Fin 4) (k : ℕ) (n : Fin 4 × Fin 4) :
    ((nx1 τ)^[k] n).1 ∈ orb τ n.1 := by
  induction k with
  | zero => simp [orb, List.iterate]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    unfold nx1 at ih ⊢
    split
    · have := orb_closed (τ 0) (τ 1) (τ 2) (τ 3) _ _ (by rw [vec4]; exact ih)
      rwa [vec4] at this
    · exact ih

lemma good1_spec {τ : Fin 4 → Fin 4} {j : Fin 4} (h : good1 τ j = true) (n : Fin 4 × Fin 4) :
    ∃ k, (stp1 τ j)^[k] (0, 0) = n := by
  unfold good1 at h
  simp only [List.all_eq_true, List.mem_finRange, forall_true_left, List.contains_iff_mem] at h
  have := h n.1 n.2
  rw [List.mem_iterate] at this
  obtain ⟨k, -, hk⟩ := this
  exact ⟨k, hk.symm⟩

variable {U : Set C}

/-- **One coset of `⟨x⟩`.** Its first `o` lines are old, the others new. -/
theorem single [Finite C] {e M : ℕ} (H : Hyp x r e) (hr : orderOf r = e * M) (hM : 48 * e < M)
    (G : Good x r e S U) (p0 : C) (o : Fin 4) (ho : 0 < o)
    (hs0 : ∀ s : Fin 4, p0 * x ^ (s : ℕ) ∈ U ↔ s < o) :
    ∃ S' U', Good x r e S' U' ∧ U ⊆ U' ∧ ∀ s : Fin 4, p0 * x ^ (s : ℕ) ∈ U' := by
  classical
  have he := H.he
  have hm := H.hm
  obtain ⟨i, hi⟩ := window hr hM he G.cnt (fun s => if s < o then p0 * x ^ (s : ℕ) else p0)
  set P : Fin 4 → C := fun s => p0 * r ^ (e * i) * x ^ (s : ℕ) with hP
  have hP0 : ∀ s, P s = p0 * x ^ (s : ℕ) * r ^ (e * i) := fun s => by
    simp only [hP]; rw [mul_assoc, ← H.cen_pow, mul_assoc]
  have hs : ∀ s, P s ∈ U ↔ s < o := fun s => by rw [hP0, G.line_pow, hs0]
  have hfree : ∀ s < o, ∀ k < 3 * e, P s * r ^ k ∉ S := fun s hs k hk => by
    have := hi s k hk; simp only [hs, ite_true] at this; rw [hP0]; exact this
  have hsep : ∀ b b' (i : ℤ), P b * (r ^ e) ^ i = P b' → b = b' := fun b b' i h => by
    rw [← zpow_natCast, ← zpow_mul] at h; exact H.sep h
  have hinj : Function.Injective (str r e P) := by
    rintro ⟨b, c⟩ ⟨b', c'⟩ h
    simp only [str] at h
    have hb : b = b' := by
      apply hsep b b' ((c : ℤ) - c')
      rw [zpow_sub, zpow_natCast, zpow_natCast, ← pow_mul, ← pow_mul, ← mul_assoc, h,
        mul_inv_cancel_right]
    subst hb
    have h2 : ∀ c : Fin 4, e * (c : ℕ) < orderOf r := fun c => by
      have := c.2; calc e * (c : ℕ) < e * 4 := by nlinarith
        _ < _ := by omega
    have h4 : (c : ℕ) = c' := Nat.eq_of_mul_eq_mul_left he (H.expo (h2 c) (h2 c') h)
    rw [Fin.ext h4]
  have hunused : ∀ b (i : ℤ), P b * (r ^ e) ^ i ∉ S := fun b k h => by
    have h1 : ∀ s : Fin 4, P s * (r ^ e) ^ k = p0 * r ^ (e * i) * (r ^ e) ^ k * x ^ (s : ℕ) :=
      fun s => by
        simp only [hP]
        rw [mul_assoc, mul_assoc (p0 * r ^ (e * i)),
          (((show Commute x (r ^ e) from H.cen).zpow_right k).pow_left (s : ℕ)).eq]
    rw [h1, G.inv.pow, ← G.inv.pow _ ((3 : Fin 4) : ℕ), ← h1] at h
    have h2 := G.sub h
    rw [← zpow_natCast, ← zpow_mul, G.line_zpow, hs] at h2
    omega
  -- positions on a line
  have gap : ∀ (s c : Fin 4) (k : ℕ) (n : Fin 4 × Fin 4), e * (c : ℕ) + k < orderOf r →
      str r e P (s, c) * r ^ k = str r e P n → s = n.1 ∧ e * (c : ℕ) + k = e * (n.2 : ℕ) := by
    rintro s c k ⟨s', c'⟩ hk h
    simp only [str, mul_assoc, ← pow_add] at h
    have hb : s = s' := by
      apply H.sep (p := p0 * r ^ (e * i)) (k := ((e * (c : ℕ) + k : ℕ) : ℤ) - ((e * (c' : ℕ) : ℕ) : ℤ))
      rw [zpow_sub, zpow_natCast, zpow_natCast, ← mul_assoc]
      exact mul_inv_eq_of_eq_mul h
    subst hb
    refine ⟨rfl, H.expo hk ?_ h⟩
    have := c'.2; calc e * (c' : ℕ) < e * 4 := by nlinarith
      _ < _ := by omega
  have freeA : ∀ (s c : Fin 4), c ≠ 3 → ∀ k < e, str r e P (s, c) * r ^ k ∉ S := by
    intro s c hc k hk
    simp only [str, mul_assoc, ← pow_add]
    by_cases h : s < o
    · refine hfree s h _ ?_
      have : (c : ℕ) ≤ 2 := by have := c.2; have : (c : ℕ) ≠ 3 := fun h => hc (Fin.ext h); omega
      nlinarith
    · exact G.new_free (by rw [hs]; exact h) _
  have retA : ∀ (s c : Fin 4), c ≠ 3 → ret (sw x r S G.inv) (str r e P) (s, c) = (s, c + 1) := by
    intro s c hc
    have hc' : ((c + 1 : Fin 4) : ℕ) = (c : ℕ) + 1 := by
      have : (c : ℕ) ≠ 3 := fun h => hc (Fin.ext h)
      rw [Fin.val_add]; have := c.2; simp; omega
    refine ret_step G.inv hinj he ?_ (freeA s c hc) ?_
    · simp only [str, mul_assoc, ← pow_add, hc']; rw [mul_add, mul_one]
    · intro n k h0 hk h
      have h3 : e * (c : ℕ) + k < orderOf r := by
        have := c.2; have : e * (c : ℕ) ≤ e * 3 := by nlinarith
        omega
      have h4 := (gap s c k n h3 h).2
      have h5 : (c : ℕ) < (n.2 : ℕ) := by
        by_contra hlt; have : e * (n.2 : ℕ) ≤ e * (c : ℕ) := Nat.mul_le_mul_left e (by omega); omega
      have : e * ((c : ℕ) + 1) ≤ e * (n.2 : ℕ) := Nat.mul_le_mul_left e h5
      rw [mul_add, mul_one] at this; omega
  have retB : ∀ s : Fin 4, ¬ s < o → ret (sw x r S G.inv) (str r e P) (s, 3) = (s, 0) := by
    intro s h
    refine ret_step (d := orderOf r - e * 3) G.inv hinj (by omega) ?_ ?_ ?_
    · simp only [str, mul_assoc, ← pow_add]
      have : e * ((3 : Fin 4) : ℕ) + (orderOf r - e * 3) = orderOf r := by
        have : ((3 : Fin 4) : ℕ) = 3 := rfl
        rw [this]; omega
      rw [this, pow_orderOf_eq_one]; simp
    · intro k _
      simp only [str, mul_assoc, ← pow_add]
      exact G.new_free (by rw [hs]; exact h) _
    · intro n k h0 hk h
      have e3 : ((3 : Fin 4) : ℕ) = 3 := rfl
      have h4 := (gap s 3 k n (by rw [e3]; omega) h).2
      rw [e3] at h4
      have : e * (n.2 : ℕ) ≤ e * 3 := Nat.mul_le_mul_left e (by have := n.2.2; omega)
      omega
  have retC : ∀ s : Fin 4, s < o → ∃ t, t < o ∧
      ret (sw x r S G.inv) (str r e P) (s, 3) = (t, 0) := by
    intro s h
    have h1 := ret_old (p := P) G (n := (s, 3)) (by simp only [str]; rw [G.line_pow, hs]; exact h)
    obtain ⟨t, c, hn⟩ : ∃ t c, ret (sw x r S G.inv) (str r e P) (s, 3) = (t, c) := ⟨_, _, rfl⟩
    rw [hn] at h1
    simp only [str] at h1
    rw [G.line_pow, hs] at h1
    refine ⟨t, h1, ?_⟩
    rw [hn]
    by_cases hc : c = 0
    · rw [hc]
    · exfalso
      have h2 : ret (sw x r S G.inv) (str r e P) (t, c - 1) = (t, c) := by
        rw [retA t (c - 1) (by intro h; apply hc; rw [sub_eq_iff_eq_add] at h; rw [h]; rfl)]
        simp
      have h3 := ret_injective _ hinj (h2.trans hn.symm)
      have h4 : c - 1 = 3 := congrArg Prod.snd h3
      apply hc; rw [sub_eq_iff_eq_add] at h4; rw [h4]; rfl
  set τ : Fin 4 → Fin 4 := fun s => (ret (sw x r S G.inv) (str r e P) (s, 3)).1 with hτ
  have hret : ret (sw x r S G.inv) (str r e P) = nx1 τ := by
    funext ⟨s, c⟩
    by_cases hc : c = 3
    · subst hc
      simp only [nx1, ite_true]
      by_cases h : s < o
      · obtain ⟨t, -, ht⟩ := retC s h
        simp only [hτ, ht]
      · simp only [hτ, retB s h]
    · rw [retA s c hc]; simp [nx1, hc]
  obtain ⟨j, hj⟩ := table1 o ho (τ 0) (τ 1) (τ 2) (τ 3)
    (fun s h => by rw [vec4]; simp only [hτ]; rw [retB s (not_lt.2 h)])
    (fun s t hs' ht => by
      rw [vec4]
      have h1 : (sw x r S G.inv).SameCycle (str r e P (s, 3)) (str r e P (t, 3)) :=
        G.one _ (by simp only [str]; rw [G.line_pow, hs]; exact hs') _
          (by simp only [str]; rw [G.line_pow, hs]; exact ht)
      obtain ⟨k, hk⟩ := ret_trans _ hinj h1
      rw [hret] at hk
      have h2 := nx1_orb τ k (s, 3)
      rw [hk] at h2; exact h2)
  rw [vec4] at hj
  obtain ⟨S', U', G', h1, h2⟩ := op G H.cen he hm.le P (· + 1)
    (fun b => by simp only [hP]; exact H.next _ _)
    (fun b => ⟨b - 1, by simp⟩) hsep hunused (fun _ c => decide (c < j)) (fun _ _ => rfl)
    ⟨0, (hs 0).2 ho⟩ (0, 0) (fun n => by
      obtain ⟨k, hk⟩ := good1_spec hj n
      refine ⟨k, ?_⟩
      rw [hret]; exact hk)
  refine ⟨S', U', G', h1, fun s => ?_⟩
  have := h2 s
  rwa [hP0, G'.line_pow] at this

end Parallel
