import HexWords.Family

/-! Closed words made of rings of hexagons, for the family of order `144 n²`. -/

namespace HexWords.Family

open Subgroup Equiv

variable {n : ℕ} {G : Type*} [Group G]

/-- The ring words of `M`, one after another. `true` turns around `b`, `false` around `a`. -/
def word (a b c : G) (n : ℕ) (M : List Bool) : List G :=
  M.flatMap fun t => ring (if t then a else b) (if t then b else a) c (3 * n)

/-- `a`, `b`, `c` in `G` stand for the three maps of the family. -/
structure Rep (n : ℕ) (w : ZMod n × ZMod n) (a b c : G) where
  φ : G →* H n
  inj : Function.Injective φ
  ha : φ a = A n
  hb : φ b = B n
  hc : φ c = C w
  gen : closure {a, b, c} = ⊤

namespace Rep

variable {w : ZMod n × ZMod n} {a b c : G} (D : Rep n w a b c)
include D

lemma sqa : a * a = 1 := D.inj (by rw [map_mul, D.ha, sq_A, map_one])
lemma sqb : b * b = 1 := D.inj (by rw [map_mul, D.hb, sq_B, map_one])
lemma sqc : c * c = 1 := D.inj (by rw [map_mul, D.hc, sq_C, map_one])
lemma cube : (a * b) ^ 3 = 1 := D.inj (by rw [map_pow, map_mul, D.ha, D.hb, cube_AB, map_one])

lemma sq' (t : Bool) : (if t then a else b) * (if t then a else b) = 1 := by
  cases t <;> simp [D.sqa, D.sqb]

lemma cube' (t : Bool) : ((if t then a else b) * (if t then b else a)) ^ 3 = 1 := by
  cases t
  · simpa using flip3 D.cube
  · simpa using D.cube

lemma phi1 (t : Bool) : D.φ (if t then a else b) = P n t := by
  cases t <;> simp [P, D.ha, D.hb]
lemma phi2 (t : Bool) : D.φ (if t then b else a) = P n (!t) := by
  cases t <;> simp [P, D.ha, D.hb]

lemma phi_turn (t : Bool) :
    D.φ (turn (if t then a else b) (if t then b else a) c) = turn (P n t) (P n (!t)) (C w) := by
  simp only [turn, map_mul, D.phi1, D.phi2, D.hc]

lemma sq'' (t : Bool) : (if t then b else a) * (if t then b else a) = 1 := by
  cases t <;> simp [D.sqa, D.sqb]

lemma phi_ring [NeZero n] (t : Bool) :
    D.φ (ring (if t then a else b) (if t then b else a) c (3 * n)).prod = nf (shift w t) (xi t) := by
  rw [ring_prod (D.sq' t) (D.sq'' t) D.sqc (D.cube' t) (Nat.mul_pos (by norm_num) (NeZero.pos n))]
  · simp only [map_mul, D.phi1, D.phi2, D.hc, shift_eq]
  · exact D.inj (by rw [map_pow, D.phi_turn, turn_order, map_one])

lemma sign_prod (M : List Bool) : Perm.sign (M.map xi).prod = 1 := by
  induction M with
  | nil => simp
  | cons t M ih => simp [ih, sign_xi]

lemma phi_word [NeZero n] (M : List Bool) :
    D.φ (word a b c n M).prod = nf (M.map (shift w)).sum (M.map xi).prod := by
  induction M with
  | nil => simp [word, nf_one]
  | cons t M ih =>
    rw [word, List.flatMap_cons, List.prod_append, map_mul, D.phi_ring]
    change _ * D.φ (word a b c n M).prod = _
    rw [ih, nf_mul_even _ _ (sign_xi t)]
    simp

omit D in
lemma word_length [NeZero n] (M : List Bool) :
    (word a b c n M).length = 36 * n * M.length := by
  induction M with
  | nil => simp [word]
  | cons t M ih =>
    rw [word, List.flatMap_cons, List.length_append,
      ring_length _ _ _ (Nat.mul_pos (by norm_num) (NeZero.pos n))]
    change _ + (word a b c n M).length = _
    rw [ih, List.length_cons]; ring

/-- Elements of `⟨a, b⟩` act linearly. -/
lemma linear {h : G} (hh : h ∈ closure {a, b}) (x y : ZMod n × ZMod n) :
    (D.φ h).1 (x - y) = (D.φ h).1 x - (D.φ h).1 y := by
  rcases mem_six D.sqa D.sqb D.cube hh with rfl | rfl | rfl | rfl | rfl | rfl <;>
    ext <;> simp [D.ha, D.hb] <;> ring

lemma conj_c {h : G} (hh : h ∈ closure {a, b}) :
    ∃ s σ, D.φ (h * c * h⁻¹) = nf s σ := by
  refine ⟨(D.φ h).1 w, (D.φ h).2 * swap 1 2 * (D.φ h).2⁻¹, Prod.ext (Equiv.ext fun v => ?_) ?_⟩
  · have hs : Perm.sign (swap (1 : Fin 4) 2) = -1 := by decide
    rw [nf_odd _ _ (by simp [hs, mul_comm])]
    simp only [map_mul, map_inv, Prod.fst_mul, Prod.fst_inv, Perm.mul_apply, D.hc, C_apply]
    rw [D.linear hh]; simp
  · simp [D.hc]

lemma nf_mul_ex (s s' : ZMod n × ZMod n) (σ σ' : Perm (Fin 4)) :
    ∃ t τ, nf s σ * nf s' σ' = nf t τ := by
  rcases Int.units_eq_one_or (Perm.sign σ) with h | h
  · exact ⟨_, _, nf_mul_even _ _ h⟩
  · exact ⟨_, _, nf_mul_odd _ _ h⟩

lemma normal_form (g : G) : ∃ s σ, ∃ h ∈ closure ({a, b} : Set G), D.φ g = nf s σ * D.φ h := by
  have step : ∀ g y : G, y ∈ ({a, b, c} : Set G) →
      (∃ s σ, ∃ h ∈ closure ({a, b} : Set G), D.φ g = nf s σ * D.φ h) →
      ∃ s σ, ∃ h ∈ closure ({a, b} : Set G), D.φ (g * y) = nf s σ * D.φ h := by
    rintro g y hy ⟨s, σ, h, hh, e⟩
    by_cases hyc : y = c
    · subst hyc
      obtain ⟨s', σ', e'⟩ := D.conj_c hh
      obtain ⟨t, τ, e''⟩ := D.nf_mul_ex s s' σ σ'
      refine ⟨t, τ, h, hh, ?_⟩
      rw [← e'', ← e', map_mul, e, mul_assoc, mul_assoc, ← map_mul, ← map_mul]
      simp
    · have hy2 : y ∈ closure ({a, b} : Set G) := by
        rcases hy with rfl | rfl | h'
        · exact subset_closure (by simp)
        · exact subset_closure (by simp)
        · exact absurd h' hyc
      exact ⟨s, σ, h * y, mul_mem hh hy2, by rw [map_mul, e, map_mul, mul_assoc]⟩
  have hg : g ∈ closure ({a, b, c} : Set G) := by rw [D.gen]; trivial
  induction hg using closure_induction_right with
  | one => exact ⟨0, 1, 1, one_mem _, by simp [nf_one]⟩
  | mul_right x _ y hy ih => exact step _ _ hy ih
  | mul_inv_cancel x _ y hy ih =>
    have : y⁻¹ = y := by
      rcases hy with rfl | rfl | rfl
      · exact inv_eq_of_mul_eq_one_left D.sqa
      · exact inv_eq_of_mul_eq_one_left D.sqb
      · exact inv_eq_of_mul_eq_one_left D.sqc
    rw [this]; exact step _ _ hy ih

omit D in
/-- The six elements of `⟨a, b⟩`. -/
def six (a b : G) : Fin 6 → G := ![1, a, b, a * b, b * a, a * b * a]

omit D in
lemma six_mem (a b : G) (i : Fin 6) : six a b i ∈ closure ({a, b} : Set G) := by
  have ma : a ∈ closure ({a, b} : Set G) := subset_closure (by simp)
  have mb : b ∈ closure ({a, b} : Set G) := subset_closure (by simp)
  fin_cases i
  · exact one_mem _
  · exact ma
  · exact mb
  · exact mul_mem ma mb
  · exact mul_mem mb ma
  · exact mul_mem (mul_mem ma mb) ma

lemma form_inj [Fact (1 < n)] {s s' : ZMod n × ZMod n} {σ σ' : Perm (Fin 4)} {i j : Fin 6}
    (h : nf s σ * D.φ (six a b i) = nf s' σ' * D.φ (six a b j)) : s = s' ∧ σ = σ' ∧ i = j := by
  have ev : ∀ v, (nf s σ).1 ((D.φ (six a b i)).1 v) = (nf s' σ').1 ((D.φ (six a b j)).1 v) :=
    fun v => by
      have := congrArg (fun x : H n => x.1 v) h
      simpa using this
  have z : ∀ k, (D.φ (six a b k)).1 0 = 0 := fun k => by
    have := D.linear (six_mem a b k) 0 0
    simpa using this
  have hs : s = s' := by
    have := ev 0
    rw [z, z] at this
    rcases Int.units_eq_one_or (Perm.sign σ) with h1 | h1 <;>
      rcases Int.units_eq_one_or (Perm.sign σ') with h2 | h2 <;>
      simpa [nf, h1, h2] using this
  subst hs
  have hij : i = j := by
    have e1 := ev (1, 0)
    have e2 := ev (0, 1)
    rcases Int.units_eq_one_or (Perm.sign σ) with h1 | h1 <;>
      rcases Int.units_eq_one_or (Perm.sign σ') with h2 | h2 <;>
      simp only [nf, h1, h2, ite_true, Equiv.coe_addLeft, Equiv.subLeft_apply, reduceCtorEq,
        ite_false, add_right_inj, sub_right_inj, Int.reduceNeg, neg_eq_self, one_ne_zero,
        Units.ext_iff, Units.val_neg, Units.val_one, sub_eq_add_neg] at e1 e2 <;>
      clear ev z h <;>
      fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp [six, D.ha, D.hb] at e1 e2)
  subst hij
  exact ⟨rfl, (nf_inj (mul_right_cancel h)).2, rfl⟩

/-- **Words made of rings.** If the rings of `M`, repeated `R` times, are `4n` in number, close up,
and start once on each line at each of the four places, then `X` has a Hamilton cycle. -/
theorem hamilton_of_rings [Fintype G] [DecidableEq G] (hn : 1 < n) (h3 : Nat.Coprime n 3)
    (hu : ∀ t, IsUnit (len w t)) (M : List Bool) (R : ℕ) (hR : R * M.length = 4 * n)
    (hx : (M.map xi).prod = 1) (hz : R • (M.map (shift w)).sum = 0)
    (hcov : ∀ (e : Prop) [Decidable e] (k : Fin 4) (j : ZMod n), ∃ m < R, ∃ M₁ t M₂,
      M = M₁ ++ t :: M₂ ∧ (M₁.map xi).prod 2 = k ∧
      j = m * ((M.map (shift w)).sum.1 - (M.map (shift w)).sum.2) +
        ((M₁.map (shift w)).sum.1 - (M₁.map (shift w)).sum.2) +
        if e then 0 else (off w t).1 - (off w t).2) :
    ∃ g, ∃ W : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, W.IsHamiltonianCycle := by
  haveI : NeZero n := ⟨by omega⟩
  haveI : Fact (1 < n) := ⟨hn⟩
  set W := (List.replicate R (word a b c n M)).flatten with hW
  have hlen : W.length = 144 * n ^ 2 := by
    rw [hW, List.length_flatten, List.map_replicate, List.sum_replicate, word_length, smul_eq_mul]
    calc R * (36 * n * M.length) = 36 * n * (R * M.length) := by ring
      _ = _ := by rw [hR]; ring
  have cover : ∀ (s : ZMod n × ZMod n) (σ : Perm (Fin 4)) (h : G), h ∈ closure ({a, b} : Set G) →
      ∃ v ∈ visits 1 W, D.φ v = nf s σ * D.φ h := by
    intro s σ h hh
    obtain ⟨m, hm, M₁, t, M₂, hM, h2, hj⟩ := hcov (Perm.sign σ = 1) (σ 2) (s.1 - s.2)
    set u := 1 * (word a b c n M).prod ^ m * (word a b c n M₁).prod with hu'
    have hφ : D.φ u = nf (m • (M.map (shift w)).sum + (M₁.map (shift w)).sum)
        (M₁.map xi).prod := by
      rw [hu', one_mul, map_mul, map_pow, D.phi_word, D.phi_word, hx, nf_pow _ (by simp),
        one_pow, nf_mul_even _ _ (by simp), one_mul]
    have hv : ∀ x, x ∈ visits u (ring (if t then a else b) (if t then b else a) c (3 * n)) →
        x ∈ visits 1 W := by
      intro x hx'
      refine visits_replicate hm ?_
      have : word a b c n M = word a b c n M₁ ++
          (ring (if t then a else b) (if t then b else a) c (3 * n) ++ word a b c n M₂) := by
        rw [hM]; simp [word]
      rw [show visits (1 * (word a b c n M).prod ^ m) (word a b c n M) =
        visits (1 * (word a b c n M).prod ^ m) (word a b c n M₁ ++
          (ring (if t then a else b) (if t then b else a) c (3 * n) ++ word a b c n M₂)) by
          rw [← this], visits_append, visits_append]
      exact Or.inr (Or.inl hx')
    have hh' : h ∈ closure ({if t then a else b, if t then b else a} : Set G) := by
      cases t
      · simpa [Set.pair_comm] using hh
      · simpa using hh
    obtain ⟨i, hi, e⟩ := ring_place w h3 t (hu t) (τ := m • (M.map (shift w)).sum +
      (M₁.map (shift w)).sum) (s := s) (σ := σ) (D.sign_prod M₁) h2 (by
        have e1 : ∀ x : ZMod n × ZMod n, (m • x).1 = m * x.1 := fun x => by simp
        have e2 : ∀ x : ZMod n × ZMod n, (m • x).2 = m * x.2 := fun x => by simp
        rw [hj, Prod.fst_add, Prod.snd_add, e1, e2]; ring)
    have cov := ring_covers (c := c) (D.sq' t) (D.sq'' t) (D.cube' t) u hi hh'
    rcases e with e | e
    · exact ⟨_, hv _ cov.1, by rw [map_mul, map_mul, map_pow, hφ, D.phi_turn, ← e]⟩
    · refine ⟨_, hv _ cov.2, ?_⟩
      rw [map_mul, map_mul, map_mul, map_pow, hφ, D.phi_turn, map_mul, map_mul, D.phi2, D.hc, ← e]
  have hall : ∀ g, g ∈ visits 1 W := by
    intro g
    obtain ⟨s, σ, h, hh, e⟩ := D.normal_form g
    obtain ⟨v, hv, e'⟩ := cover s σ h hh
    rwa [D.inj (e.trans e'.symm)]
  have hcard : W.length = Fintype.card G := by
    apply le_antisymm
    · choose f _ hf using fun x : (ZMod n × ZMod n) × Perm (Fin 4) × Fin 6 =>
        cover x.1 x.2.1 (six a b x.2.2) (six_mem a b _)
      have hf' : Function.Injective f := by
        rintro ⟨s, σ, i⟩ ⟨s', σ', j⟩ h
        have := (hf (s, σ, i)).symm.trans ((congrArg D.φ h).trans (hf (s', σ', j)))
        obtain ⟨rfl, rfl, rfl⟩ := D.form_inj this
        rfl
      have := Fintype.card_le_of_injective f hf'
      have h24 : Fintype.card (Perm (Fin 4)) = 24 := by
        rw [Fintype.card_perm, Fintype.card_fin]; rfl
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ZMod.card, h24,
        Fintype.card_fin] at this
      rw [hlen]; nlinarith
    · have hs : Function.Surjective fun i : Fin W.length => 1 * (W.take i).prod := by
        intro g
        obtain ⟨i, hi, e⟩ := mem_visits.1 (hall g)
        exact ⟨⟨i, hi⟩, e.symm⟩
      simpa using Fintype.card_le_of_surjective _ hs
  have ne : ∀ {x : G}, (D.φ x).2 ≠ 1 → (1 : G) ≠ x := by
    rintro x h rfl; exact h (by simp)
  refine ham_of_word _ ?_ W ?_ hcard ?_ ?_ hall
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨ne (by rw [D.ha, A_snd]; decide), ne (by rw [D.hb, B_snd]; decide),
      ne (by rw [D.hc, C_snd]; decide)⟩
  · intro s hs
    obtain ⟨l, hl, hs⟩ := List.mem_flatten.1 hs
    rw [(List.mem_replicate.1 hl).2] at hs
    obtain ⟨t, _, hs⟩ := List.mem_flatMap.1 hs
    have := ring_mem _ _ _ _ hs
    cases t <;> simp at this ⊢ <;> tauto
  · rw [← hcard, hlen]; nlinarith
  · apply D.inj
    rw [hW, List.prod_flatten, List.map_replicate, List.prod_replicate, map_pow, D.phi_word, hx,
      nf_pow _ (by simp), one_pow, hz, nf_one, map_one]

/-- **Theorem A.** For odd `n` prime to 3 and `p`, `q`, `q - p` units modulo `n`, where
`p = 2w₁ - w₂` and `q = 2w₂ - w₁`, the Cayley graph has a Hamilton cycle. -/
theorem hamilton_odd [Fintype G] [DecidableEq G] (hn : 1 < n) (h2 : Odd n) (h3 : Nat.Coprime n 3)
    (hp : IsUnit (2 * w.1 - w.2)) (hq : IsUnit (2 * w.2 - w.1))
    (hd : IsUnit ((2 * w.2 - w.1) - (2 * w.1 - w.2))) :
    ∃ g, ∃ W : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, W.IsHamiltonianCycle := by
  haveI : NeZero n := ⟨by omega⟩
  have two : IsUnit (2 : ZMod n) := by
    have := (ZMod.isUnit_iff_coprime 2 n).2 (Nat.coprime_two_left.2 h2)
    simpa using this
  obtain ⟨U, hU⟩ := two.mul hd
  have solve : ∀ r : ZMod n, ∃ m < n, (m : ZMod n) * (2 * ((2 * w.2 - w.1) - (2 * w.1 - w.2))) = r :=
    fun r => ⟨(r * (U⁻¹ : (ZMod n)ˣ)).val, ZMod.val_lt _, by
      rw [← hU, ZMod.natCast_val, ZMod.cast_id, mul_assoc, Units.inv_mul, mul_one]⟩
  refine D.hamilton_of_rings hn h3 (fun t => by cases t <;> simpa [len])
    [true, false, true, false] n (by simp; ring) (by decide) (by ext <;> simp) ?_
  intro e _ k j
  have fin : ∀ M₁ t M₂, [true, false, true, false] = M₁ ++ t :: M₂ → (M₁.map xi).prod 2 = k →
      ∃ m < n, ∃ M₁ t M₂, [true, false, true, false] = M₁ ++ t :: M₂ ∧
        (M₁.map xi).prod 2 = k ∧ j = m * (([true, false, true, false].map (shift w)).sum.1 -
          ([true, false, true, false].map (shift w)).sum.2) +
          ((M₁.map (shift w)).sum.1 - (M₁.map (shift w)).sum.2) +
          if e then 0 else (off w t).1 - (off w t).2 := by
    intro M₁ t M₂ h1 h2
    obtain ⟨m, hm, h⟩ := solve (j - ((M₁.map (shift w)).sum.1 - (M₁.map (shift w)).sum.2) -
      if e then 0 else (off w t).1 - (off w t).2)
    refine ⟨m, hm, M₁, t, M₂, h1, h2, ?_⟩
    have S : ([true, false, true, false].map (shift w)).sum.1 -
        ([true, false, true, false].map (shift w)).sum.2 =
        2 * ((2 * w.2 - w.1) - (2 * w.1 - w.2)) := by simp [shift]; ring
    rw [S, h]; ring
  fin_cases k
  · exact fin [true, false] true [false] rfl (by decide)
  · exact fin [true, false, true] false [] rfl (by decide)
  · exact fin [] true [false, true, false] rfl (by decide)
  · exact fin [true] false [true, false] rfl (by decide)

set_option maxRecDepth 4000 in
/-- **Theorem A′.** For `n = 2h`, `h > 1` odd and prime to 3, `p` and `q` units modulo `n` and
`q - p` a unit modulo `h`, the Cayley graph has a Hamilton cycle. -/
theorem hamilton_twice_odd [Fintype G] [DecidableEq G] {h : ℕ} (hn : n = 2 * h) (h2 : Odd h)
    (h1 : 1 < h) (h3 : Nat.Coprime h 3)
    (hp : IsUnit (2 * w.1 - w.2)) (hq : IsUnit (2 * w.2 - w.1))
    (hd : IsUnit (ZMod.castHom (Dvd.intro_left 2 hn.symm) (ZMod h)
      ((2 * w.2 - w.1) - (2 * w.1 - w.2)))) :
    ∃ g, ∃ W : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, W.IsHamiltonianCycle := by
  haveI : NeZero n := ⟨by omega⟩
  haveI : NeZero h := ⟨by omega⟩
  have dh : h ∣ n := Dvd.intro_left 2 hn.symm
  have d2 : 2 ∣ n := Dvd.intro h hn.symm
  set f := ZMod.castHom dh (ZMod h) with hf
  set g := ZMod.castHom d2 (ZMod 2) with hg
  have zero : ∀ x : ZMod n, f x = 0 → g x = 0 → x = 0 := by
    intro x hx hy
    rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff] at hx hy
    rw [← ZMod.natCast_zmod_val x, ZMod.natCast_eq_zero_iff]
    exact (dvd_of_eq hn).trans ((Nat.coprime_two_left.2 h2).mul_dvd_of_dvd_of_dvd hy hx)
  have two : IsUnit (2 : ZMod h) := by
    have := (ZMod.isUnit_iff_coprime 2 h).2 (Nat.coprime_two_left.2 h2)
    simpa using this
  have unit2 : ∀ x : ZMod 2, IsUnit x → x = 1 := by
    intro x hx
    have : x ≠ 0 := hx.ne_zero
    revert this; revert x; decide
  have gp : g (2 * w.1 - w.2) = 1 := unit2 _ (hp.map g)
  have gq : g (2 * w.2 - w.1) = 1 := unit2 _ (hq.map g)
  set d := (2 * w.2 - w.1) - (2 * w.1 - w.2) with hdd
  obtain ⟨U, hU⟩ := (two.mul two).mul hd
  have solve : ∀ r : ZMod n, g r = 0 → ∃ m < h, (m : ZMod n) * (4 * d) = r := by
    intro r hr
    refine ⟨(f r * (U⁻¹ : (ZMod h)ˣ)).val, ZMod.val_lt _, sub_eq_zero.1 (zero _ ?_ ?_)⟩
    · rw [map_sub, map_mul, map_natCast, map_mul, ZMod.natCast_val, ZMod.cast_id]
      have : f 4 * f d = U := by
        rw [hU]; congr 1
        rw [show (4 : ZMod n) = 2 * 2 by norm_num, map_mul, map_ofNat]
      rw [this, mul_assoc, Units.inv_mul, mul_one, sub_self]
    · have : g 4 = 0 := by rw [map_ofNat]; decide
      rw [map_sub, map_mul, map_mul, this, hr]; simp
  refine D.hamilton_of_rings (by omega) (by rw [hn]; exact Nat.Coprime.mul_left (by norm_num) h3)
    (fun t => by cases t <;> simpa [len])
    [true, true, false, false, true, true, false, false] h (by rw [hn]; simp; ring) (by decide)
    ?_ ?_
  · have : ((h : ℕ) : ZMod n) * 2 = 0 := by
      have := ZMod.natCast_self n
      rw [hn] at this ⊢; push_cast at this ⊢; linear_combination this
    ext
    · simp [shift]; linear_combination (-6 * w.1) * this
    · simp [shift]; linear_combination (-6 * w.2) * this
  intro e _ k j
  have fin : ∀ M₁ t M₂ M₁' M₂',
      [true, true, false, false, true, true, false, false] = M₁ ++ t :: M₂ →
      [true, true, false, false, true, true, false, false] = M₁' ++ t :: M₂' →
      (M₁.map xi).prod 2 = k → (M₁'.map xi).prod 2 = k →
      g ((M₁'.map (shift w)).sum.1 - (M₁'.map (shift w)).sum.2) =
        g ((M₁.map (shift w)).sum.1 - (M₁.map (shift w)).sum.2) + 1 →
      ∃ m < h, ∃ M₁ t M₂, [true, true, false, false, true, true, false, false] = M₁ ++ t :: M₂ ∧
        (M₁.map xi).prod 2 = k ∧
        j = m * (([true, true, false, false, true, true, false, false].map (shift w)).sum.1 -
          ([true, true, false, false, true, true, false, false].map (shift w)).sum.2) +
          ((M₁.map (shift w)).sum.1 - (M₁.map (shift w)).sum.2) +
          if e then 0 else (off w t).1 - (off w t).2 := by
    intro M₁ t M₂ M₁' M₂' e1 e1' e2 e2' hpar
    have S : ([true, true, false, false, true, true, false, false].map (shift w)).sum.1 -
        ([true, true, false, false, true, true, false, false].map (shift w)).sum.2 = 4 * d := by
      simp [shift, hdd]; ring
    have cases2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    have one2 : (1 : ZMod 2) - 1 = 0 := by decide
    rcases cases2 (g (j - ((M₁.map (shift w)).sum.1 - (M₁.map (shift w)).sum.2) -
      if e then 0 else (off w t).1 - (off w t).2)) with h0 | h0
    · obtain ⟨m, hm, h⟩ := solve _ h0
      exact ⟨m, hm, M₁, t, M₂, e1, e2, by rw [S, h]; ring⟩
    · obtain ⟨m, hm, h⟩ := solve (j - ((M₁'.map (shift w)).sum.1 - (M₁'.map (shift w)).sum.2) -
        if e then 0 else (off w t).1 - (off w t).2) (by
          rw [map_sub, map_sub] at h0 ⊢
          rw [hpar]; linear_combination h0)
      exact ⟨m, hm, M₁', t, M₂', e1', e2', by rw [S, h]; ring⟩
  have cast2 : (2 : ZMod 2) = 0 := by decide
  have s1 : g ((shift w true).1 - (shift w true).2) = 1 := by
    rw [← gq]; congr 1; simp [shift]; ring
  have s2 : g ((shift w false).1 - (shift w false).2) = 1 := by
    have : (shift w false).1 - (shift w false).2 = -(2 * w.1 - w.2) := by simp [shift]; ring
    rw [this, map_neg, gp]; decide
  rw [map_sub] at s1 s2
  fin_cases k
  · refine fin [true, true, false] false [true, true, false, false]
      [true, true, false, false, true, true] [false] rfl rfl (by decide) (by decide) ?_
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Prod.fst_add,
      Prod.snd_add, Prod.fst_zero, Prod.snd_zero, map_sub, map_add, map_zero]
    linear_combination 2 * s1 + s2 + cast2
  · refine fin [true, true] false [false, true, true, false, false]
      [true, true, false, false, true, true, false] [] rfl rfl (by decide) (by decide) ?_
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Prod.fst_add,
      Prod.snd_add, Prod.fst_zero, Prod.snd_zero, map_sub, map_add, map_zero]
    linear_combination 2 * s1 + 3 * s2 + 2 * cast2
  · refine fin [] true [true, false, false, true, true, false, false]
      [true, true, false, false, true] [false, false] rfl rfl (by decide) (by decide) ?_
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Prod.fst_add,
      Prod.snd_add, Prod.fst_zero, Prod.snd_zero, map_sub, map_add, map_zero]
    linear_combination 3 * s1 + 2 * s2 + 2 * cast2
  · refine fin [true] true [false, false, true, true, false, false]
      [true, true, false, false] [true, false, false] rfl rfl (by decide) (by decide) ?_
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Prod.fst_add,
      Prod.snd_add, Prod.fst_zero, Prod.snd_zero, map_sub, map_add, map_zero]
    linear_combination s1 + 2 * s2 + cast2

end Rep

/-- The group of the family with the constant `w`, and its three generators. -/
abbrev F (w : ZMod n × ZMod n) : Subgroup (H n) := closure {A n, B n, C w}

def gA (w : ZMod n × ZMod n) : F w := ⟨A n, subset_closure (by simp)⟩
def gB (w : ZMod n × ZMod n) : F w := ⟨B n, subset_closure (by simp)⟩
def gC (w : ZMod n × ZMod n) : F w := ⟨C w, subset_closure (by simp)⟩

/-- The data of `Rep` exist, for every `n` and `w`. -/
def repF (w : ZMod n × ZMod n) : Rep n w (gA w) (gB w) (gC w) where
  φ := (F w).subtype
  inj := (F w).subtype_injective
  ha := rfl
  hb := rfl
  hc := rfl
  gen := by
    have : ({gA w, gB w, gC w} : Set (F w)) = (Subtype.val) ⁻¹' {A n, B n, C w} := by
      ext ⟨x, hx⟩; simp [gA, gB, gC, Subtype.ext_iff]
    rw [this]; exact closure_closure_coe_preimage

/-- The case `n = 5`, `p = 1`, `q = 2`, of order 3600. -/
example : ∃ (_ : Fintype (F ((3, 0) : ZMod 5 × ZMod 5))) (g : _)
    (W : (SimpleGraph.mulCayley ({gA (3, 0), gB (3, 0), gC (3, 0)} :
      Set (F ((3, 0) : ZMod 5 × ZMod 5)))).Walk g g), W.IsHamiltonianCycle := by
  classical
  refine ⟨Fintype.ofFinite _, ?_⟩
  letI := Fintype.ofFinite (F ((3, 0) : ZMod 5 × ZMod 5))
  have u : ∀ x : ZMod 5, x ≠ 0 → IsUnit x := by decide
  exact (repF ((3, 0) : ZMod 5 × ZMod 5)).hamilton_odd (by norm_num) (by decide) (by norm_num)
    (u _ (by decide)) (u _ (by decide)) (u _ (by decide))

end HexWords.Family
