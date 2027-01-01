import HardCase.Gadget
import HardCase.TheoremJ
import PathTheorem.Main

/-! A 2-factor given by the edges it leaves out at some points, where a point may lose several edges
of the same letter (`TWO_FACES.md`). -/

namespace TwoFaces

universe u

open HardCase
open TheoremD hiding Good Good.const Good.connected

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

/-- `L i` are the elements at the point `f i` that lose their edge of the letter `t i`, for `i < n`. All
other elements lose their `a`-edge. A point may have several indices, with the same `L i` and `t i`. -/
structure Tog (a b c : G) (D : Subgroup G) (L : ℕ → Set G) (t f : ℕ → G) (n : ℕ) : Prop where
  inj : ∀ i < n, ∀ j < n, (f i : G ⧸ D) = f j → L i = L j ∧ t i = t j
  pt : ∀ i < n, ∀ g ∈ L i, (g : G ⧸ D) = f i
  letter : ∀ i, t i = b ∨ t i = c
  cl : ∀ i < n, ∀ g ∈ L i, g * t i ∈ L i
  cla : ∀ i < n, ∀ g ∈ L i, ∃ j < n, g * a ∈ L j
  ne : ∀ i < n, (L i).Nonempty

namespace Tog
variable {L : ℕ → Set G} {t f : ℕ → G} {n : ℕ} (W : Tog a b c D L t f n)

open Classical in
/-- the letter that is left out -/
noncomputable def col (_ : Tog a b c D L t f n) (g : G) : G :=
  if h : ∃ i < n, g ∈ L i then t h.choose else a

include W

lemma uniq {g : G} {i j : ℕ} (hi : i < n) (hj : j < n) (h : g ∈ L i) (h' : g ∈ L j) :
    L i = L j ∧ t i = t j :=
  W.inj i hi j hj ((W.pt i hi g h).symm.trans (W.pt j hj g h'))

lemma col_mem {g : G} {i : ℕ} (hi : i < n) (h : g ∈ L i) : W.col g = t i := by
  have h' : ∃ i < n, g ∈ L i := ⟨i, hi, h⟩
  rw [col, dite_eq_left h', (W.uniq h'.choose_spec.1 hi h'.choose_spec.2 h).2]

lemma col_else {g : G} (h : ¬ ∃ i < n, g ∈ L i) : W.col g = a := by rw [col, dite_eq_right h]

variable (I : Invs a b c)
include I

lemma valid : Valid a b c W.col := by
  intro g
  by_cases h : ∃ i < n, g ∈ L i
  · obtain ⟨i, hi, h⟩ := h
    rw [W.col_mem hi h]
    exact ⟨Or.inr (W.letter i), W.col_mem hi (W.cl i hi g h)⟩
  · rw [W.col_else h]
    refine ⟨Or.inl rfl, W.col_else ?_⟩
    rintro ⟨i, hi, h'⟩
    obtain ⟨j, hj, h2⟩ := W.cla i hi _ h'
    rw [mul_assoc, I.a2, mul_one] at h2
    exact h ⟨j, hj, h2⟩

lemma ra {g : G} {i : ℕ} (hi : i < n) (h : g ∈ L i) : (fac a b c W.col).Reachable g (g * a) :=
  (I.adj (W.valid I) (by simp) g (by
    rw [W.col_mem hi h]
    rcases W.letter i with h | h <;> rw [h]
    exacts [I.ab, I.ac])).reachable

lemma rs {g s : G} {i : ℕ} (hi : i < n) (h : g ∈ L i) (hs : s = b ∨ s = c) (hst : s ≠ t i) :
    (fac a b c W.col).Reachable g (g * s) :=
  (I.adj (W.valid I) (Or.inr hs) g (by rwa [W.col_mem hi h])).reachable

lemma ro {g s : G} (h : ¬ ∃ i < n, g ∈ L i) (hs : s = b ∨ s = c) :
    (fac a b c W.col).Reachable g (g * s) :=
  (I.adj (W.valid I) (Or.inr hs) g (by
    rw [W.col_else h]
    rcases hs with rfl | rfl
    exacts [I.ab.symm, I.ac.symm])).reachable

omit I in
/-- Whether an element at the point of `L i` is touched is seen in `L i`. -/
lemma touched {g : G} {i : ℕ} (hi : i < n) (hg : (g : G ⧸ D) = f i) :
    (∃ j < n, g ∈ L j) ↔ g ∈ L i := by
  refine ⟨?_, fun h => ⟨i, hi, h⟩⟩
  rintro ⟨j, hj, h⟩
  rwa [(W.inj i hi j hj (hg.symm.trans (W.pt j hj g h))).1]

/-- Follow the arc of the point from `y` to the next missing edge, with its length. -/
lemma arc_full [Finite G] (hb : b ∈ D) (hc : c ∈ D) {χ : G →* ℤˣ} (xb : χ b = -1) (xc : χ c = -1)
    {y s : G} {i : ℕ} (hi : i < n) (hy : y ∈ L i) (hs : s = b ∨ s = c) (hst : s ≠ t i) :
    ∃ z ∈ L i, (fac a b c W.col).Reachable y z ∧ χ z = - χ y ∧
      (z = y * s ∨ z * s ∉ L i) ∧ ∃ k, z = y * (s * t i) ^ k * s ∧ ∀ j < k, y * (s * t i) ^ j * s ∉ L i := by
  classical
  have ht := W.letter i
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl; exacts [I.b2, I.c2]
  have ht2 : t i * t i = 1 := by rcases ht with h | h <;> rw [h]; exacts [I.b2, I.c2]
  have hsD : s ∈ D := by rcases hs with rfl | rfl <;> assumption
  have htD : t i ∈ D := by rcases ht with h | h <;> rw [h] <;> assumption
  have xs : χ s = -1 := by rcases hs with rfl | rfl <;> assumption
  have xt : χ (t i) = -1 := by rcases ht with h | h <;> rw [h] <;> assumption
  have hpt : ∀ k, ((y * (s * t i) ^ k : G) : G ⧸ D) = f i := fun k => by
    rw [QuotientGroup.mk_mul_of_mem _ (D.pow_mem (D.mul_mem hsD htD) k)]; exact W.pt i hi y hy
  have hpt' : ∀ k, ((y * (s * t i) ^ k * s : G) : G ⧸ D) = f i := fun k => by
    rw [QuotientGroup.mk_mul_of_mem _ hsD]; exact hpt k
  have hex : ∃ k, y * (s * t i) ^ k * s ∈ L i := by
    refine ⟨orderOf (s * t i) - 1, ?_⟩
    have h1 : (s * t i) ^ (orderOf (s * t i) - 1) * (s * t i) = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos _), pow_orderOf_eq_one]
    have h2 : (s * t i) ^ (orderOf (s * t i) - 1) * s = t i := by
      calc _ = (s * t i) ^ (orderOf (s * t i) - 1) * (s * t i) * t i := by
            simp only [mul_assoc, ht2, mul_one]
        _ = _ := by rw [h1, one_mul]
    rw [mul_assoc, h2]; exact W.cl i hi y hy
  set k := Nat.find hex with hk
  have hmin : ∀ j < k, y * (s * t i) ^ j * s ∉ L i := fun j hj => Nat.find_min hex hj
  have hnot : ∀ j, 0 < j → j ≤ k → y * (s * t i) ^ j ∉ L i := by
    intro j h0 hj h
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    refine hmin j (by omega) ?_
    have := W.cl i hi _ h
    rwa [pow_succ, show y * ((s * t i) ^ j * (s * t i)) * t i = y * (s * t i) ^ j * s by
      simp only [mul_assoc, ht2, mul_one]] at this
  have step : ∀ j ≤ k, (fac a b c W.col).Reachable (y * (s * t i) ^ j) (y * (s * t i) ^ j * s) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · rw [pow_zero, mul_one]; exact W.rs I hi hy hs hst
    · exact W.ro I (fun h => hnot j h0 hj ((W.touched hi (hpt j)).1 h)) hs
  have run : ∀ j ≤ k, (fac a b c W.col).Reachable y (y * (s * t i) ^ j) := by
    intro j
    induction j with
    | zero => intro _; rw [pow_zero, mul_one]
    | succ j ih =>
      intro hj
      refine ((ih (by omega)).trans (step j (by omega))).trans ?_
      have := W.ro I (g := y * (s * t i) ^ j * s)
        (fun h => hmin j (by omega) ((W.touched hi (hpt' j)).1 h)) ht
      rwa [show y * (s * t i) ^ j * s * t i = y * (s * t i) ^ (j + 1) by
        rw [pow_succ]; simp only [mul_assoc]] at this
  refine ⟨_, Nat.find_spec hex, (run k le_rfl).trans (step k le_rfl), ?_, ?_, k, rfl, hmin⟩
  · simp [xs, xt]
  · rcases Nat.eq_zero_or_pos k with h0 | h0
    · left; rw [← hk, h0, pow_zero, mul_one]
    · right
      rw [← hk, mul_assoc _ s s, hs2, mul_one]
      exact hnot k h0 le_rfl

/-- Follow the arc of the point from `y` to the next missing edge. -/
lemma arc [Finite G] (hb : b ∈ D) (hc : c ∈ D) {χ : G →* ℤˣ} (xb : χ b = -1) (xc : χ c = -1)
    {y s : G} {i : ℕ} (hi : i < n) (hy : y ∈ L i) (hs : s = b ∨ s = c) (hst : s ≠ t i) :
    ∃ z ∈ L i, (fac a b c W.col).Reachable y z ∧ χ z = - χ y ∧ (z = y * s ∨ z * s ∉ L i) := by
  obtain ⟨z, h1, h2, h3, h4, -⟩ := W.arc_full I hb hc xb xc hi hy hs hst
  exact ⟨z, h1, h2, h3, h4⟩

/-- At a point that loses two edges, at `y` and `y'` of the same sign, the arc from `y` ends at the
other edge. -/
lemma swap [Finite G] (hD : D = Subgroup.closure {b, c}) {χ : G →* ℤˣ} (xb : χ b = -1) (xc : χ c = -1)
    {y y' : G} {i : ℕ} (hi : i < n) (hL : L i = {y, y * t i, y', y' * t i}) (hyy : y' ≠ y)
    (hχ : χ y' = χ y) : (fac a b c W.col).Reachable y (y' * t i) := by
  have hb : b ∈ D := by rw [hD]; exact Subgroup.subset_closure (by simp)
  have hc : c ∈ D := by rw [hD]; exact Subgroup.subset_closure (by simp)
  have hun : ∀ e : ℤˣ, e ≠ -e := by decide
  obtain ⟨s, hs, hst⟩ : ∃ s, (s = b ∨ s = c) ∧ s ≠ t i := by
    rcases W.letter i with h | h <;> rw [h]
    exacts [⟨c, Or.inr rfl, I.bc.symm⟩, ⟨b, Or.inl rfl, I.bc⟩]
  have hy : y ∈ L i := by rw [hL]; simp
  have hy' : y' ∈ L i := by rw [hL]; simp
  have hyt' : y' * t i ∈ L i := by rw [hL]; simp
  obtain ⟨z, hz, h1, h2, -, k, hk, hmin⟩ := W.arc_full I hb hc xb xc hi hy hs hst
  rw [hL] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact absurd h2 (hun _)
  · exfalso
    have ht2 : t i * t i = 1 := by rcases W.letter i with h | h <;> rw [h]; exacts [I.b2, I.c2]
    -- `y' = y (s t)^j` with `0 < j < |s t|`
    have hrot : y⁻¹ * y' ∈ Subgroup.zpowers (s * t i) := by
      have e1 : Subgroup.zpowers (s * t i) = Subgroup.zpowers (b * c) := by
        rcases hs with rfl | rfl <;> rcases W.letter i with h | h <;> rw [h] at hst ⊢
        · exact absurd rfl hst
        · rw [← Subgroup.zpowers_inv, mul_inv_rev, inv_eq_of_mul_eq_one_left I.b2,
            inv_eq_of_mul_eq_one_left I.c2]
        · exact absurd rfl hst
      rw [e1]
      have h3 : y⁻¹ * y' ∈ Subgroup.closure ({b, c} : Set G) := by
        rw [← hD]; exact QuotientGroup.eq.1 ((W.pt i hi y hy).trans (W.pt i hi y' hy').symm)
      obtain ⟨-, -, hmem⟩ := PathTheorem.dihedral I
      rcases (hmem _).1 h3 with h | h
      · exact h
      · exfalso
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 h
        have h4 := congrArg χ hm
        rw [map_zpow, map_mul, map_mul, map_mul, map_inv, xb, xc, hχ] at h4
        simp at h4
    obtain ⟨j₀, hj₀⟩ := mem_powers_iff_mem_zpowers.2 hrot
    have hj₀ : (s * t i) ^ j₀ = y⁻¹ * y' := hj₀
    rw [← pow_mod_orderOf] at hj₀
    have hlt := Nat.mod_lt j₀ (orderOf_pos (s * t i))
    set j₁ := j₀ % orderOf (s * t i)
    have h0 : j₁ ≠ 0 := fun h => hyy (by
      rw [h, pow_zero] at hj₀; exact (inv_mul_eq_one.1 hj₀.symm).symm)
    obtain ⟨j, hj⟩ : ∃ j, j₁ = j + 1 := ⟨j₁ - 1, by omega⟩
    rw [hj] at hj₀ hlt
    have e2 : y * (s * t i) ^ j * s = y' * t i := by
      have : y' = y * (s * t i) ^ (j + 1) := by rw [hj₀, mul_inv_cancel_left]
      rw [this, pow_succ]; simp only [mul_assoc, ht2, mul_one]
    have h5 : k ≤ j := by
      by_contra h; exact hmin j (by omega) (e2 ▸ hyt')
    have h6 : (s * t i) ^ (k + 1) = 1 := by
      have h7 : t i = (s * t i) ^ k * s := mul_left_cancel (hk.trans (mul_assoc _ _ _))
      rw [pow_succ, ← mul_assoc, ← h7, ht2]
    have := Nat.le_of_dvd (Nat.succ_pos _) (orderOf_dvd_of_pow_eq_one h6)
    omega
  · rw [hχ] at h2; exact absurd h2 (hun _)
  · exact h1

/-- Every element of a point of the change is joined to a touched one there. -/
lemma to_touched (hD : D = Subgroup.closure {b, c}) {i : ℕ} (hi : i < n) {g : G}
    (hg : (g : G ⧸ D) = f i) : ∃ z ∈ L i, (fac a b c W.col).Reachable g z := by
  obtain ⟨z, hz⟩ := W.ne i hi
  have hb : b ∈ D := by rw [hD]; exact Subgroup.subset_closure (by simp)
  have hc : c ∈ D := by rw [hD]; exact Subgroup.subset_closure (by simp)
  have key : ∀ d ∈ Subgroup.closure ({b, c} : Set G),
      ∃ z' ∈ L i, (fac a b c W.col).Reachable (z * d) z' := by
    intro d hd
    have hstep : ∀ x ∈ Subgroup.closure ({b, c} : Set G), ∀ s, (s = b ∨ s = c) →
        (∃ z' ∈ L i, (fac a b c W.col).Reachable (z * x) z') →
        ∃ z' ∈ L i, (fac a b c W.col).Reachable (z * (x * s)) z' := by
      rintro x hx s hs ⟨z', hz', h⟩
      rw [← hD] at hx
      have hp : ((z * x : G) : G ⧸ D) = f i := by
        rw [QuotientGroup.mk_mul_of_mem _ hx]; exact W.pt i hi z hz
      rw [← mul_assoc]
      by_cases h1 : z * x ∈ L i
      · by_cases h2 : s = t i
        · exact ⟨_, h2 ▸ W.cl i hi _ h1, .refl _⟩
        · exact ⟨z', hz', (W.rs I hi h1 hs h2).symm.trans h⟩
      · exact ⟨z', hz', (W.ro I (fun h => h1 ((W.touched hi hp).1 h)) hs).symm.trans h⟩
    have hinv : ∀ y ∈ ({b, c} : Set G), y⁻¹ = y := by
      rintro y (rfl | rfl)
      exacts [inv_eq_of_mul_eq_one_left I.b2, inv_eq_of_mul_eq_one_left I.c2]
    induction hd using Subgroup.closure_induction_right with
    | one => exact ⟨z, hz, by rw [mul_one]⟩
    | mul_right x hx y hy h => exact hstep x hx y hy h
    | mul_inv_cancel x hx y hy h => rw [hinv y hy]; exact hstep x hx y hy h
  have h1 := QuotientGroup.eq.1 ((W.pt i hi z hz).trans hg.symm)
  rw [hD] at h1
  simpa using key _ h1

/-- The change is good if all touched elements are joined. -/
theorem good [DecidableEq (G ⧸ D)] (hD : D = Subgroup.closure {b, c}) (e : G)
    (hcon : ∀ i < n, ∀ g ∈ L i, (fac a b c W.col).Reachable e g) :
    Good a b c (((Finset.range n).image fun i => (f i : G ⧸ D) : Finset (G ⧸ D)) : Set (G ⧸ D))
      ∅ W.col := by
  have hmem : ∀ {i}, i < n → (f i : G ⧸ D) ∈
      (((Finset.range n).image fun i => (f i : G ⧸ D) : Finset (G ⧸ D)) : Set (G ⧸ D)) := fun hi =>
    Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, Finset.mem_range.2 hi, rfl⟩)
  have hz : ∀ i < n, ∀ g : G, (g : G ⧸ D) = f i → (fac a b c W.col).Reachable e g := by
    intro i hi g hg
    obtain ⟨z, h1, h2⟩ := W.to_touched I hD hi hg
    exact (hcon i hi z h1).trans h2.symm
  have hb : b ∈ D := by rw [hD]; exact Subgroup.subset_closure (by simp)
  have hc : c ∈ D := by rw [hD]; exact Subgroup.subset_closure (by simp)
  have hrs : ∀ s, (s = b ∨ s = c) → ∀ g, (fac a b c W.col).Reachable g (g * s) := by
    intro s hs g
    by_cases h : ∃ i < n, g ∈ L i
    · obtain ⟨i, hi, h⟩ := h
      refine (hcon i hi g h).symm.trans (hz i hi _ ?_)
      rw [QuotientGroup.mk_mul_of_mem _ (by rcases hs with rfl | rfl <;> assumption)]
      exact W.pt i hi g h
    · exact W.ro I h hs
  refine ⟨W.valid I, hrs b (Or.inl rfl), hrs c (Or.inr rfl), ?_, by simp, fun g => ?_⟩
  · intro g g' h h'
    obtain ⟨i, hi, h1⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h)
    obtain ⟨j, hj, h2⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h')
    exact (hz i (Finset.mem_range.1 hi) g h1.symm).symm.trans
      (hz j (Finset.mem_range.1 hj) g' h2.symm)
  · by_cases h : ∃ i < n, g ∈ L i
    · obtain ⟨i, hi, h⟩ := h
      obtain ⟨j, hj, h'⟩ := W.cla i hi g h
      refine Or.inr fun R hR => hR.1 _ ?_ _ ?_
      · rw [W.pt i hi g h]; exact hmem hi
      · rw [W.pt j hj _ h']; exact hmem hj
    · exact Or.inl (W.col_else h)

end Tog

end TwoFaces
