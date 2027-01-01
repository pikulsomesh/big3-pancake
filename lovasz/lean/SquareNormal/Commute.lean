import SquareNormal.PowerOfTwo

/-! If `c` commutes with `(a * b) ^ 2` and the Cayley graph is bipartite, there is a Hamilton cycle. Here the
case with at least two lines. -/

set_option linter.unusedSectionVars false

namespace SquareNormal
open TwoPower (E Tog form)
open Klein (Lists)
open SimpleGraph Finset
open scoped Classical

universe u
variable {G : Type u} [Group G]

/-- A bipartite Cayley graph of three involutions gives a sign for which they are odd. -/
lemma exists_sign {a b c : G} (ha : a * a = 1 ∧ a ≠ 1) (hb : b * b = 1 ∧ b ≠ 1) (hc : c * c = 1 ∧ c ≠ 1)
    (hgen : Subgroup.closure ({a, b, c} : Set G) = ⊤)
    (h : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite) :
    ∃ σ : G →* ℤˣ, σ a = -1 ∧ σ b = -1 ∧ σ c = -1 := by
  obtain ⟨C⟩ := h
  let κ : G → ℤˣ := fun g => if C g = 0 then 1 else -1
  have hs : ∀ s ∈ ({a, b, c} : Set G), s⁻¹ = s ∧ ∀ g, κ (g * s) = -κ g := by
    intro s hs
    have h1 : s * s = 1 ∧ s ≠ 1 := by rcases hs with rfl | rfl | rfl; exacts [ha, hb, hc]
    refine ⟨inv_eq_of_mul_eq_one_left h1.1, fun g => ?_⟩
    have h2 : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Adj g (g * s) :=
      (SimpleGraph.mulCayley_adj' _ _ _).2 ⟨by simpa using h1.2, s, hs, Or.inl rfl⟩
    have h3 := C.valid h2
    simp only [κ]
    by_cases h4 : C g = 0
    · have h5 : C (g * s) ≠ 0 := fun h5 => h3 (h4.trans h5.symm)
      simp [h4, h5]
    · have h5 : C (g * s) = 0 := by omega
      simp [h4, h5]
  have hmul : ∀ x g : G, κ (g * x) = κ g * (κ 1 * κ x) := by
    intro x
    have hx : x ∈ Subgroup.closure ({a, b, c} : Set G) := by rw [hgen]; trivial
    have hsq : ∀ u : ℤˣ, u * u = 1 := Int.units_mul_self
    induction hx using Subgroup.closure_induction_right with
    | one => intro g; rw [mul_one, hsq, mul_one]
    | mul_right x _ y hy ih => intro g; rw [← mul_assoc, (hs y hy).2, (hs y hy).2, ih]; simp
    | mul_inv_cancel x _ y hy ih =>
      intro g; rw [(hs y hy).1, ← mul_assoc, (hs y hy).2, (hs y hy).2, ih]; simp
  have hgo : ∀ s ∈ ({a, b, c} : Set G), κ 1 * κ s = -1 := by
    intro s hs'
    have := (hs s hs').2 1
    rw [one_mul] at this
    rw [this, mul_neg, Int.units_mul_self]
  refine ⟨⟨⟨fun g => κ 1 * κ g, Int.units_mul_self _⟩, fun x y => ?_⟩, hgo a (by simp), hgo b (by simp),
    hgo c (by simp)⟩
  change κ 1 * κ (x * y) = κ 1 * κ x * (κ 1 * κ y)
  rw [hmul, mul_assoc]

/-- The extra hypotheses: `c` commutes with `t`, the order of `t` is at least 3, and `σ` is the sign of a
bipartite Cayley graph. -/
structure Sign (a b c : G) (σ : G →* ℤˣ) : Prop where
  ct : c * (a * b * a * b) * c⁻¹ = a * b * a * b
  o3 : 3 ≤ orderOf (a * b * a * b)
  σa : σ a = -1
  σb : σ b = -1
  σc : σ c = -1

namespace Setup
variable {a b c : G} (H : Setup a b c) {σ : G →* ℤˣ} (X : Sign a b c σ)
include H X

local notation "ρ" => b * c
local notation "t" => a * b * a * b

lemma t_ne_inv : t ≠ t⁻¹ := by
  intro h
  have h1 : t ^ 2 = 1 := by rw [pow_two]; nth_rw 2 [h]; exact mul_inv_cancel _
  have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h1)
  have := X.o3
  omega

/-- Every conjugate of `t` is `t` or its inverse. -/
lemma t_conj' (y : G) : y * t * y⁻¹ = t ∨ y * t * y⁻¹ = t⁻¹ := by
  have : y ∈ Subgroup.closure ({a, b, c} : Set G) := H.gen ▸ Subgroup.mem_top y
  have key : ∀ s ∈ ({a, b, c} : Set G), ∀ y, (y * t * y⁻¹ = t ∨ y * t * y⁻¹ = t⁻¹) →
      (y * s * t * (y * s)⁻¹ = t ∨ y * s * t * (y * s)⁻¹ = t⁻¹) := by
    intro s hs y hy
    have e : y * s * t * (y * s)⁻¹ = y * (s * t * s⁻¹) * y⁻¹ := by group
    have e' : y * t⁻¹ * y⁻¹ = (y * t * y⁻¹)⁻¹ := by group
    rw [e]
    rcases hs with h | h | h <;> rw [h]
    · rw [H.ata, e']
      rcases hy with h | h <;> rw [h]
      exacts [Or.inr rfl, Or.inl (inv_inv _)]
    · rw [H.btb, e']
      rcases hy with h | h <;> rw [h]
      exacts [Or.inr rfl, Or.inl (inv_inv _)]
    · rw [X.ct]; exact hy
  induction this using Subgroup.closure_induction_right with
  | one => left; simp
  | mul_right x _ s hs ih => exact key s hs x ih
  | mul_inv_cancel x _ s hs ih =>
    have : s⁻¹ = s := by rcases hs with rfl | rfl | rfl; exacts [H.ai, H.bi, H.ci]
    rw [this]; exact key s hs x ih

/-- The sign of the `ab`-cycle through `u`. -/
def Plus (a b : G) (σ : G →* ℤˣ) (u : G) : Prop := σ u = 1 ↔ u * (a * b * a * b) * u⁻¹ = a * b * a * b

lemma flip (u : G) {s : G} (hs : s * t * s⁻¹ = t⁻¹) :
    u * s * t * (u * s)⁻¹ = t ↔ ¬ u * t * u⁻¹ = t := by
  have e : u * s * t * (u * s)⁻¹ = (u * t * u⁻¹)⁻¹ := by
    calc u * s * t * (u * s)⁻¹ = u * (s * t * s⁻¹) * u⁻¹ := by group
      _ = _ := by rw [hs]; group
  rw [e]
  rcases H.t_conj' X u with h | h <;> rw [h]
  · exact ⟨fun h' => absurd h'.symm (H.t_ne_inv X), fun h' => absurd rfl h'⟩
  · rw [inv_inv]; exact ⟨fun _ h' => H.t_ne_inv X h'.symm, fun _ => rfl⟩

lemma σ_flip (u : G) {s : G} (hs : σ s = -1) : σ (u * s) = 1 ↔ ¬ σ u = 1 := by
  rw [map_mul, hs]
  rcases Int.units_eq_one_or (σ u) with h | h <;> rw [h] <;> decide

lemma plus_a (u : G) : Plus a b σ (u * a) ↔ Plus a b σ u := by
  unfold Plus; rw [H.flip X u H.ata, H.σ_flip X u X.σa]; tauto

lemma plus_b (u : G) : Plus a b σ (u * b) ↔ Plus a b σ u := by
  unfold Plus; rw [H.flip X u H.btb, H.σ_flip X u X.σb]; tauto

lemma plus_c (u : G) : Plus a b σ (u * c) ↔ ¬ Plus a b σ u := by
  unfold Plus
  have e : u * c * t * (u * c)⁻¹ = u * t * u⁻¹ := by
    calc u * c * t * (u * c)⁻¹ = u * (c * t * c⁻¹) * u⁻¹ := by group
      _ = _ := by rw [X.ct]
  rw [e, H.σ_flip X u X.σc]; tauto

/-- A spanning tree of the lines with balanced signs. -/
lemma signed_tree [Fintype G] (haD : a ∉ D a b c) : ∃ (N : ℕ) (g : ℕ → G), Tree a b c (range N) g ∧
    (∑ i ∈ range N, (if Plus a b σ (g i) then (1 : ℤ) else -1) = 1 ∨
      ∑ i ∈ range N, (if Plus a b σ (g i) then (1 : ℤ) else -1) = 2) := by
  have hne : ∀ u : G, (u : Line a b c) ≠ (u * a : G) := by
    intro u h
    have := QuotientGroup.eq.1 h
    rw [inv_mul_cancel_left] at this
    exact haD this
  let P : SimpleGraph (Line a b c) :=
    { Adj := fun p q => ∃ u : G, Plus a b σ u ∧ (u : Line a b c) = p ∧ ((u * a : G) : Line a b c) = q
      symm := ⟨by
        rintro p q ⟨u, h1, h2, h3⟩
        exact ⟨u * a, (H.plus_a X u).2 h1, h3, by rwa [H.raa]⟩⟩
      loopless := ⟨by rintro p ⟨u, -, h2, h3⟩; exact hne u (h2.trans h3.symm)⟩ }
  let M : SimpleGraph (Line a b c) :=
    { Adj := fun p q => ∃ u : G, ¬ Plus a b σ u ∧ (u : Line a b c) = p ∧ ((u * a : G) : Line a b c) = q
      symm := ⟨by
        rintro p q ⟨u, h1, h2, h3⟩
        exact ⟨u * a, fun h => h1 ((H.plus_a X u).1 h), h3, by rwa [H.raa]⟩⟩
      loopless := ⟨by rintro p ⟨u, -, h2, h3⟩; exact hne u (h2.trans h3.symm)⟩ }
  have hc : (P ⊔ M).Connected := by
    refine H.connected.mono fun p q hpq => ?_
    obtain ⟨u, h1, h2⟩ := H.adj hpq
    by_cases hu : Plus a b σ u
    · exact Or.inl ⟨u, hu, h1, h2⟩
    · exact Or.inr ⟨u, hu, h1, h2⟩
  have hP : ∀ v, ∃ w, P.Adj v w := by
    intro v
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective v
    by_cases hu : Plus a b σ u
    · exact ⟨_, u, hu, rfl, rfl⟩
    · exact ⟨_, u * c, (H.plus_c X u).2 hu, H.mk_mul H.cD, rfl⟩
  have hM : ∀ v, ∃ w, M.Adj v w := by
    intro v
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective v
    by_cases hu : Plus a b σ u
    · exact ⟨_, u * c, fun h => (H.plus_c X u).1 h hu, H.mk_mul H.cD, rfl⟩
    · exact ⟨_, u, hu, rfl, rfl⟩
  obtain ⟨T, F, hT, hFT, hFP, hTF, hF⟩ := exists_tree_split hc hP hM
  obtain ⟨N, g, s, t', hL, hg, tree⟩ := H.tree_of_graph hT (fun e u => e ∈ F.edgeSet ↔ Plus a b σ u)
    fun p q hpq => by
      by_cases hf : F.Adj p q
      · obtain ⟨u, h1, h2, h3⟩ := hFP hf
        exact ⟨u, h2, h3, by simp [hf, h1]⟩
      · obtain ⟨u, h1, h2, h3⟩ := (hTF hpq).resolve_left hf
        exact ⟨u, h2, h3, by simp [hf, h1]⟩
  refine ⟨N, g, tree, ?_⟩
  have h1 : ((range N).filter fun i => Plus a b σ (g i)).card = F.edgeFinset.card := by
    refine card_bij (fun i _ => s(s i, t' i)) ?_ ?_ ?_
    · intro i hi
      rw [mem_filter, mem_range] at hi
      rw [mem_edgeFinset]; exact ((hg i hi.1).2.2).2 hi.2
    · intro i hi j hj h
      rw [mem_filter, mem_range] at hi hj
      exact hL.inj i hi.1 j hj.1 h
    · intro e he
      rw [mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ p q =>
        obtain ⟨i, hi, h⟩ := hL.surj p q (hFT he)
        refine ⟨i, ?_, h⟩
        rw [mem_filter, mem_range]
        exact ⟨hi, ((hg i hi).2.2).1 (h ▸ he)⟩
  have h2 : ∑ i ∈ range N, (if Plus a b σ (g i) then (1 : ℤ) else -1) = 2 * F.edgeFinset.card - N := by
    have e : ∀ i ∈ range N, (if Plus a b σ (g i) then (1 : ℤ) else -1) =
        2 * (if Plus a b σ (g i) then 1 else 0) - 1 := by
      intro i _; split_ifs <;> norm_num
    rw [sum_congr rfl e, sum_sub_distrib, ← mul_sum, sum_boole, h1]; simp
  have h3 := tree.card
  rw [card_range] at h3
  rw [h2, hF]
  omega

/-- The key equation in the case that `c` commutes with `t`. -/
lemma sum_eq_zero_mod [Fintype G] {I : Finset ℕ} {g : ℕ → G} (S : Simple a b I g) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hpo : p ∣ orderOf t) (f : G → ZMod p) (hf : Good a b c I g f)
    (ft : ∀ u, f (t * u) = f u + 1) :
    (p : ℤ) ∣ ∑ i ∈ I, (if Plus a b σ (g i) then (1 : ℤ) else -1) := by
  have := Fact.mk hp
  obtain ⟨e, he, ea, eb, -, hj⟩ := H.exists_e hpo
  obtain ⟨s, s0, hs⟩ := H.exists_s
  obtain ⟨i₀, hi₀⟩ := H.ρs_form hs
  have hz : ∀ (k : ℤ) u, f (t ^ k * u) = f u + k := by
    intro k
    induction k using Int.induction_on with
    | zero => intro u; simp
    | succ k ih => intro u; rw [zpow_add_one, mul_assoc, ih, ft]; push_cast; ring
    | pred k ih =>
      intro u
      have := ft (t ^ (-(k : ℤ) - 1) * u)
      rw [← mul_assoc, ← zpow_one_add, add_sub_cancel, ih] at this
      rw [eq_sub_of_add_eq this.symm]; push_cast; ring
  have ft' : ∀ u, f (u * t) = f u + e u * 1 := by
    intro u
    obtain ⟨j, hj'⟩ := H.t_conj u
    have e1 : u * t = t ^ j * u := by rw [← hj']; group
    rw [e1, hz, hj u j hj', mul_one]
  have ho : Orient a b c I g (fun u => ((σ u : ℤ) : ZMod p)) := by
    have h1 : ∀ u {s : G}, σ s = -1 → (((σ (u * s) : ℤˣ) : ℤ) : ZMod p) = -((σ u : ℤ) : ZMod p) := by
      intro u s hs; rw [map_mul, hs]; simp
    refine ⟨fun u => h1 u X.σb, fun u => h1 u X.σc, fun u => ?_, fun u _ => h1 u X.σa⟩
    have : σ t = 1 := by simp only [map_mul, X.σa, X.σb]; decide
    change (((σ (u * t) : ℤˣ) : ℤ) : ZMod p) = _
    rw [map_mul, this, mul_one]
  have key := H.total hf ho he ea eb ft' S s0 hs hi₀
  -- `i₀` is zero modulo `p`
  have hi0 : ((i₀ : ℤ) : ZMod p) = 0 := by
    have h1 : c * ρ * c⁻¹ = ρ⁻¹ := by
      rw [mul_inv_rev, H.bi, H.ci, ← mul_assoc, H.rcc]
    have h2 : c * t ^ i₀ * c⁻¹ = t ^ i₀ := by rw [← conj_zpow, X.ct]
    rw [← hi₀, ← conj_zpow, h1, inv_zpow, hi₀, ← zpow_neg] at h2
    have h3 := (Int.natCast_dvd_natCast.2 hpo).trans (orderOf_dvd_sub_iff_zpow_eq_zpow.2 h2)
    have h4 : (p : ℤ) ∣ 2 * i₀ := by
      have := (dvd_neg.2 h3); rwa [show -(-i₀ - i₀) = 2 * i₀ by ring] at this
    rcases (Nat.prime_iff_prime_int.1 hp).dvd_or_dvd h4 with h5 | h5
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (by exact_mod_cast h5)) hp2
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h5
  rw [hi0, zero_mul, add_zero, mul_one] at key
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← key]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  have e1 : e (g i) = if g i * t * (g i)⁻¹ = t then 1 else -1 := by
    rcases H.t_conj' X (g i) with h | h
    · rw [ite_eq_left h, hj _ 1 (by rw [h, zpow_one])]; simp
    · rw [ite_eq_right (by rw [h]; exact fun h' => H.t_ne_inv X h'.symm), hj _ (-1) (by rw [h, zpow_neg_one])]
      simp
  rw [e1]
  unfold Plus
  rcases Int.units_eq_one_or (σ (g i)) with h | h <;> by_cases h' : g i * t * (g i)⁻¹ = t <;>
    simp [h, h']

/-- The theorem if `a` is not in `⟨b, c, t⟩`. -/
theorem ham_of_sign [Fintype G] (haD : a ∉ D a b c) : Ham a b c := by
  obtain ⟨N, g, T, hN⟩ := H.signed_tree X haD
  refine H.ham_of_tree T fun p hp h2 hpo f hf ft => ?_
  have h1 := H.sum_eq_zero_mod X T.simple hp h2 hpo f hf ft
  have h3 := hp.two_le
  rcases hN with h | h <;> rw [h] at h1
  · have := Int.le_of_dvd (by norm_num) h1; omega
  · have := Int.le_of_dvd (by norm_num) h1; omega

end Setup
end SquareNormal
