import TwoGen.Half
import TwoGen.Four

/-! Two generators of orders 4 and 4, or 4 and 6: a Hamilton cycle. -/

open Finset SimpleGraph Subgroup Girth6

namespace TwoGen

variable {G : Type*} [Group G] [Fintype G]

section Partner
variable {a : G} {n : ℕ} [NeZero n] (h : orderOf a = n) (m : G ⧸ zpowers a → Fin n → Fin n)

/-- The partner map given by a matching in each coset. -/
noncomputable def partner (g : G) : G :=
  ce a n h (((ce a n h).symm g).1, m ((ce a n h).symm g).1 ((ce a n h).symm g).2)

omit [NeZero n] in
lemma partner_ce (q : G ⧸ zpowers a) (i : Fin n) :
    partner h m (ce a n h (q, i)) = ce a n h (q, m q i) := by simp [partner]

omit [NeZero n] in
lemma partner_partner (hm : ∀ q i, m q (m q i) = i) (g : G) : partner h m (partner h m g) = g := by
  obtain ⟨⟨q, i⟩, rfl⟩ := (ce a n h).surjective g
  rw [partner_ce, partner_ce, hm]

lemma partner_adj (hm : ∀ q i, m q i = i + 1 ∨ i = m q i + 1) (g : G) :
    partner h m g = g * a ∨ g = partner h m g * a := by
  obtain ⟨⟨q, i⟩, rfl⟩ := (ce a n h).surjective g
  have h1 : ∀ i, ce a n h (q, i) * a = ce a n h (q, i + 1) := fun i => by
    rw [ce_add, Fin.val_one', pow_mod h, pow_one]
  rw [partner_ce, h1, h1]
  rcases hm q i with h2 | h2
  · left; rw [← h2]
  · right; rw [← h2]

end Partner

lemma m4_adj (c : Bool) (i : Fin 4) : m4 c i = i + 1 ∨ i = m4 c i + 1 := by revert c i; decide
lemma m6_adj (c : Bool) (i : Fin 6) : m6 c i = i + 1 ∨ i = m6 c i + 1 := by revert c i; decide

omit [Group G] in
/-- Functions that agree under a map without fixed points of order two are orthogonal. -/
lemma sum_pair {β : G → G} (h1 : ∀ x, β (β x) = x) (h2 : ∀ x, β x ≠ x) {f g : G → ZMod 2}
    (hf : ∀ x, f (β x) = f x) (hg : ∀ x, g (β x) = g x) : ∑ x, f x * g x = 0 :=
  Finset.sum_involution (fun x _ => β x) (fun x _ => by rw [hf, hg]; exact CharTwo.add_self_eq_zero _)
    (fun x _ _ => h2 x) (fun _ _ => mem_univ _) (fun x _ => h1 x)

omit [Fintype G] in
lemma ne_of_adj {b x y : G} (hb : b ≠ 1) (h : y = x * b ∨ x = y * b) : y ≠ x := by
  rintro rfl
  rcases h with h | h <;> exact hb (left_eq_mul.1 h)

/-- The last step when `a` has order 4: if the `b`-edges are already paired off so that they
connect the cosets of `⟨a⟩`, there is a Hamilton cycle. -/
theorem finish_four {a b : G} (ha : orderOf a = 4) (hb : b ≠ 1) (h1 : a ≠ b) (h2 : a * b ≠ 1)
    {β : G → G} (hβ1 : ∀ g, β (β g) = g) (hβ : ∀ g, β g = g * b ∨ g = β g * b)
    (hc : ∀ f : G → ZMod 2, (∀ g, f (g * a) = f g) → (∀ g, f (β g) = f g) → ∀ x y, f x = f y)
    [DecidableEq G] : ∃ v, ∃ p : (mulCayley ({a, b} : Set G)).Walk v v, p.IsHamiltonianCycle := by
  classical
  have : Fintype (G ⧸ zpowers a) := Fintype.ofFinite _
  have ha1 : a ≠ 1 := by rintro rfl; simp at ha
  obtain ⟨c, hc'⟩ := four_choice (ce a 4 ha) (fun f => ∀ g, f (β g) = f g)
    (fun f g hf hg => sum_pair hβ1 (fun x => ne_of_adj hb (hβ x)) hf hg)
    (fun f hf hq => hc f (of_coset_const ha hq) hf)
  have P : Pairing a b (partner ha fun q => m4 (c q)) β :=
    ⟨partner_partner ha _ fun q => m4_m4 (c q), hβ1, partner_adj ha _ fun q => m4_adj (c q), hβ⟩
  exact P.cycle_of_const ha1 hb h1 h2 fun f hf1 hf2 =>
    hc' f hf2 fun q i => by rw [← hf1 (ce a 4 ha (q, i)), partner_ce]

/-- **Two generators of order 4.** The Cayley graph has a Hamilton cycle. -/
theorem hamilton_four_four [DecidableEq G] (a b : G) (ha : orderOf a = 4) (hb : orderOf b = 4)
    (hgen : closure {a, b} = ⊤) (h1 : a ≠ b) (h2 : a * b ≠ 1) :
    ∃ v, ∃ p : (mulCayley ({a, b} : Set G)).Walk v v, p.IsHamiltonianCycle := by
  classical
  have : Fintype (G ⧸ zpowers b) := Fintype.ofFinite _
  have hb1 : b ≠ 1 := by rintro rfl; simp at hb
  have ha2 : a * a ≠ 1 := fun h => by
    have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one (x := a) (n := 2) (by rwa [pow_two]))
    omega
  have ha4 : a * a * (a * a) = 1 := by
    have := pow_orderOf_eq_one a
    rw [ha] at this
    rw [← this]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  obtain ⟨c, hc⟩ := four_choice (ce b 4 hb) (fun f => ∀ g, f (g * a) = f g)
    (fun f g hf hg => sum_pair (β := fun x => x * (a * a)) (fun x => by rw [mul_assoc, ha4, mul_one])
      (fun x h => ha2 (mul_eq_left.1 h)) (fun x => by rw [← mul_assoc, hf, hf])
      (fun x => by rw [← mul_assoc, hg, hg]))
    (fun f hf hq => const_of_gen hgen hf (of_coset_const hb hq))
  exact finish_four ha hb1 h1 h2 (partner_partner hb _ fun q => m4_m4 (c q))
    (partner_adj hb _ fun q => m4_adj (c q)) fun f hf1 hf2 =>
      hc f hf1 fun q i => by rw [← hf2 (ce b 4 hb (q, i)), partner_ce]

/-- **Generators of orders 4 and 6.** The Cayley graph has a Hamilton cycle. -/
theorem hamilton_four_six [DecidableEq G] (a b : G) (ha : orderOf a = 4) (hb : orderOf b = 6)
    (hgen : closure {a, b} = ⊤) :
    ∃ v, ∃ p : (mulCayley ({a, b} : Set G)).Walk v v, p.IsHamiltonianCycle := by
  have hb1 : b ≠ 1 := by rintro rfl; simp at hb
  have h1 : a ≠ b := by rintro rfl; omega
  have h2 : a * b ≠ 1 := fun h => by
    rw [mul_eq_one_iff_eq_inv] at h
    rw [h, orderOf_inv] at ha; omega
  obtain ⟨c, hc⟩ := half_choice (r := 2) hb ha le_rfl hgen
  exact finish_four ha hb1 h1 h2 (partner_partner hb _ fun q => m6_m6 (c q))
    (partner_adj hb _ fun q => m6_adj (c q)) fun f hf1 hf2 =>
      hc f hf1 fun q i => by rw [← hf2 (ce b 6 hb (q, i)), partner_ce]

end TwoGen
