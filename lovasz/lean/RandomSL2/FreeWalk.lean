import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Facts about free groups: commuting elements, and the number of words with a given product. -/

namespace RandGen
open FreeGroup

section Commuting
variable {α : Type*}

lemma of_not_commute {i j : α} (h : i ≠ j) : ¬ Commute (of i) (of j) := by
  classical
  intro hc
  have := congrArg toWord hc.eq
  simp [toWord_mul, reduce.cons, h] at this

/-- A commutative subgroup of a free group is cyclic (Nielsen–Schreier). -/
lemma cyclic_of_comm (H : Subgroup (FreeGroup α)) (hc : ∀ a ∈ H, ∀ b ∈ H, Commute a b) :
    ∃ r : FreeGroup α, H = Subgroup.zpowers r := by
  classical
  let e := IsFreeGroup.toFreeGroup H
  have hs : Subsingleton (IsFreeGroup.Generators H) := by
    constructor
    intro i j
    by_contra hij
    apply of_not_commute hij
    have h1 : Commute (e.symm (of i)) (e.symm (of j)) := by
      have := hc _ (e.symm (of i)).2 _ (e.symm (of j)).2
      exact Subtype.ext this
    simpa using h1.map e.toMonoidHom
  have hcyc : ∃ g : FreeGroup (IsFreeGroup.Generators H), ∀ x, x ∈ Subgroup.zpowers g := by
    rcases isEmpty_or_nonempty (IsFreeGroup.Generators H) with he | ⟨⟨i⟩⟩
    · exact ⟨1, fun x => by rw [Subsingleton.elim x 1]; exact one_mem _⟩
    · refine ⟨of i, fun x => ?_⟩
      induction x using FreeGroup.induction_on with
      | one => exact one_mem _
      | of j => rw [Subsingleton.elim j i]; exact Subgroup.mem_zpowers _
      | inv_of j h => exact inv_mem h
      | mul x y hx hy => exact mul_mem hx hy
  obtain ⟨g, hg⟩ := hcyc
  refine ⟨(e.symm g : FreeGroup α), le_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hg (e ⟨x, hx⟩))
    refine Subgroup.mem_zpowers_iff.2 ⟨n, ?_⟩
    have : e.symm (g ^ n) = ⟨x, hx⟩ := by rw [hn]; simp
    rw [map_zpow] at this
    simpa using congrArg Subtype.val this
  · rw [Subgroup.zpowers_le]
    exact (e.symm g).2

lemma closure_commute {S : Set (FreeGroup α)} (h : ∀ a ∈ S, ∀ b ∈ S, Commute a b) :
    ∀ a ∈ Subgroup.closure S, ∀ b ∈ Subgroup.closure S, Commute a b := by
  have h1 : Subgroup.closure S ≤ Subgroup.centralizer S := (Subgroup.closure_le _).2 fun a ha =>
    Subgroup.mem_centralizer_iff.2 fun b hb => h b hb a ha
  intro a ha b hb
  have h2 : Subgroup.closure S ≤ Subgroup.centralizer {a} := (Subgroup.closure_le _).2 fun c hc =>
    Subgroup.mem_centralizer_singleton_iff.2 (Subgroup.mem_centralizer_iff.1 (h1 ha) c hc)
  exact (Subgroup.mem_centralizer_singleton_iff.1 (h2 hb)).symm

/-- Exponent sum of the letter `i`. -/
noncomputable def expo (i : α) : FreeGroup α →* Multiplicative ℤ := by
  classical
  exact FreeGroup.lift (fun j => if j = i then Multiplicative.ofAdd 1 else 1)

lemma mem_zpowers_of_commute {b : FreeGroup α} {i : α} (h : Commute b (of i)) :
    ∃ m : ℤ, b = of i ^ m := by
  classical
  obtain ⟨r, hr⟩ := cyclic_of_comm (Subgroup.closure {b, of i}) (closure_commute (by
    rintro x (rfl | rfl) y (rfl | rfl)
    · exact Commute.refl _
    · exact h
    · exact h.symm
    · exact Commute.refl _))
  have h1 : of i ∈ Subgroup.zpowers r := hr ▸ Subgroup.subset_closure (by simp)
  have h2 : b ∈ Subgroup.zpowers r := hr ▸ Subgroup.subset_closure (by simp)
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 h1
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 h2
  have h3 : n * Multiplicative.toAdd (expo i r) = 1 := by
    have := congrArg (fun x => Multiplicative.toAdd (expo i x)) hn
    simpa [expo] using this
  have hn' : n = 1 ∨ n = -1 := Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ h3)
  rcases hn' with rfl | rfl
  · exact ⟨m, by rw [← hm, ← hn]; simp⟩
  · exact ⟨-m, by rw [← hm, ← hn]; simp⟩

lemma center_trivial {i j : α} (hij : i ≠ j) {b : FreeGroup α} (h : ∀ x, Commute b x) : b = 1 := by
  classical
  obtain ⟨m, hm⟩ := mem_zpowers_of_commute (h (of i))
  obtain ⟨n, hn⟩ := mem_zpowers_of_commute (h (of j))
  have := congrArg (fun x => Multiplicative.toAdd (expo i x)) (hm.symm.trans hn)
  simp [expo, hij.symm] at this
  rw [hm, this]; simp

/-- Commuting is transitive on nontrivial elements of a free group. -/
lemma commute_trans {a b c : FreeGroup α} (hb : b ≠ 1) (h1 : Commute a b) (h2 : Commute b c) :
    Commute a c := by
  classical
  let Z := Subgroup.centralizer {b}
  let e := IsFreeGroup.toFreeGroup Z
  have ha : a ∈ Z := Subgroup.mem_centralizer_singleton_iff.2 h1.eq
  have hbZ : b ∈ Z := Subgroup.mem_centralizer_singleton_iff.2 rfl
  have hc : c ∈ Z := Subgroup.mem_centralizer_singleton_iff.2 h2.symm.eq
  have hs : Subsingleton (IsFreeGroup.Generators Z) := by
    constructor
    intro i j
    by_contra hij
    have : e ⟨b, hbZ⟩ = 1 := by
      apply center_trivial hij
      intro x
      have hx : Commute (⟨b, hbZ⟩ : Z) (e.symm x) :=
        Subtype.ext (Subgroup.mem_centralizer_singleton_iff.1 (e.symm x).2).symm
      simpa using hx.map e.toMonoidHom
    apply hb
    have h' : (⟨b, hbZ⟩ : Z) = 1 := by simpa using this
    exact congrArg Subtype.val h'
  have key : ∀ x y : FreeGroup (IsFreeGroup.Generators Z), Commute x y := by
    rcases isEmpty_or_nonempty (IsFreeGroup.Generators Z) with he | ⟨⟨i⟩⟩
    · intro x y; rw [Subsingleton.elim x y]
    · have hz : ∀ x : FreeGroup (IsFreeGroup.Generators Z), x ∈ Subgroup.zpowers (of i) := by
        intro x
        induction x using FreeGroup.induction_on with
        | one => exact one_mem _
        | of j => rw [Subsingleton.elim j i]; exact Subgroup.mem_zpowers _
        | inv_of j h => exact inv_mem h
        | mul x y hx hy => exact mul_mem hx hy
      intro x y
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hz x)
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hz y)
      exact (Commute.refl _).zpow_zpow _ _
  have := (key (e ⟨a, ha⟩) (e ⟨c, hc⟩)).map e.symm.toMonoidHom
  have h3 : Commute (⟨a, ha⟩ : Z) ⟨c, hc⟩ := by simpa using this
  exact congrArg Subtype.val h3.eq

lemma sq_ne_one {y : FreeGroup α} (hy : y ≠ 1) : y ^ 2 ≠ 1 := by
  intro h
  exact hy (HasUniqueRoots.pow_left_injective (n := 2) (by norm_num) (by simpa using h))

/-- If `u ≠ 1` commutes with `y⁻¹ u y` then `u` commutes with `y`. -/
lemma commute_of_conj {u y : FreeGroup α} (hu : u ≠ 1) (h : Commute u (y⁻¹ * u * y)) :
    Commute u y := by
  classical
  by_cases hy : y = 1
  · subst hy; exact Commute.one_right u
  obtain ⟨r, hr⟩ := cyclic_of_comm (Subgroup.centralizer {u}) (by
    intro a ha b hb
    exact commute_trans hu (Subgroup.mem_centralizer_singleton_iff.1 ha)
      (Subgroup.mem_centralizer_singleton_iff.1 hb).symm)
  have mem : ∀ x, x ∈ Subgroup.zpowers r ↔ Commute x u := fun x => by
    rw [← hr]; exact Subgroup.mem_centralizer_singleton_iff
  have hru : Commute r u := (mem r).1 (Subgroup.mem_zpowers r)
  have hc : ∀ (z a b : FreeGroup α), Commute a b → Commute (z⁻¹ * a * z) (z⁻¹ * b * z) := by
    intro z a b hab
    simpa using hab.map (MulAut.conj z⁻¹).toMonoidHom
  have ne : ∀ z : FreeGroup α, z⁻¹ * u * z ≠ 1 := by
    intro z hz
    apply hu
    have : u = z * (z⁻¹ * u * z) * z⁻¹ := by group
    rw [this, hz]; group
  have h1 : Commute (y⁻¹ * r * y) u := commute_trans (ne y) (hc y _ _ hru) h.symm
  have h' : Commute (y * u * y⁻¹) u := by
    have := hc y⁻¹ _ _ h
    have e1 : y⁻¹⁻¹ * (y⁻¹ * u * y) * y⁻¹ = u := by group
    rw [e1] at this
    simpa using this
  have h2 : Commute (y * r * y⁻¹) u := by
    have := hc y⁻¹ _ _ hru
    have n2 := ne y⁻¹
    simp only [inv_inv] at this n2
    exact commute_trans n2 this h'
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 ((mem _).2 h1)
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 ((mem _).2 h2)
  have hr1 : r ≠ 1 := by
    rintro rfl
    have := (mem u).2 (Commute.refl u)
    simp at this
    exact hu this
  have h3 : r ^ (m * n) = r ^ (1 : ℤ) := by
    have : y * (y⁻¹ * r * y) * y⁻¹ = r := by group
    rw [← hm] at this
    have e2 : (y * r * y⁻¹) ^ m = y * r ^ m * y⁻¹ := by
      simpa using (map_zpow (MulAut.conj y) r m).symm
    rw [mul_comm, zpow_mul, hn, e2, this, zpow_one]
  have hinj : m * n = 1 := by
    have h4 : r ^ (m * n - 1) = 1 := by rw [zpow_sub, h3]; simp
    by_contra hne
    have h5 : m * n - 1 ≠ 0 := sub_ne_zero.2 hne
    have h6 : r ^ (m * n - 1).natAbs = 1 := by
      rcases Int.natAbs_eq (m * n - 1) with h7 | h7
      · rw [← zpow_natCast, ← h7, h4]
      · rw [← zpow_natCast, ← inv_inj, ← zpow_neg, ← h7, h4, inv_one]
    exact hr1 (HasUniqueRoots.pow_left_injective (Int.natAbs_ne_zero.2 h5) (by simpa using h6))
  have hy2 : Commute (y ^ 2) r := by
    rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ hinj) with rfl | rfl
    · have : Commute y r := by
        have h8 : r * y = y * r := by
          have : y * r ^ (1:ℤ) = r * y := by rw [hm]; group
          simpa using this.symm
        exact h8.symm
      exact this.pow_left 2
    · have h8 : y * r⁻¹ = r * y := by
        have : y * r ^ (-1:ℤ) = r * y := by rw [hm]; group
        simpa using this
      have h9 : y * r = r⁻¹ * y := by
        have : r⁻¹ * (r * y) * r = r⁻¹ * (y * r⁻¹) * r := by rw [h8]
        simpa [mul_assoc] using this
      change y ^ 2 * r = r * y ^ 2
      rw [pow_two, mul_assoc, h9, ← mul_assoc, h8, mul_assoc]
  have h10 : Commute y r := commute_trans (sq_ne_one hy) ((Commute.refl y).pow_right 2) hy2
  exact (commute_trans hr1 h10 hru).symm

/-- The short metabelian test: if the commutator `u` of `x, y` commutes with `x⁻¹ux` and with
`y⁻¹uy`, then `x` and `y` commute. -/
lemma commute_of_metabelian {x y : FreeGroup α}
    (h1 : Commute (x * y * x⁻¹ * y⁻¹) (x⁻¹ * (x * y * x⁻¹ * y⁻¹) * x))
    (h2 : Commute (x * y * x⁻¹ * y⁻¹) (y⁻¹ * (x * y * x⁻¹ * y⁻¹) * y)) : Commute x y := by
  by_cases hu : x * y * x⁻¹ * y⁻¹ = 1
  · have : x * y = y * x := by
      have h := congrArg (fun z => z * (y * x)) hu
      simpa [mul_assoc] using h
    exact this
  · exact commute_trans hu (commute_of_conj hu h1).symm (commute_of_conj hu h2)

end Commuting

section Count
variable {α : Type*} [DecidableEq α]

lemma natCast_le_norm_pow {r : FreeGroup α} (hr : r ≠ 1) (n : ℕ) : n ≤ (r ^ n).norm := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hne : reduceCyclically r.toWord ≠ [] := by
    intro h
    have := reduceCyclically.conj_conjugator_reduceCyclically r.toWord
    apply hr
    have h2 := congrArg mk this
    rw [h, mk_toWord] at h2
    rw [← h2, List.append_nil, ← mul_mk, ← inv_mk, mul_inv_cancel]
  have hl : 1 ≤ (reduceCyclically r.toWord).length := List.length_pos_iff.2 hne
  have : (r ^ n).norm = (reduceCyclically.conjugator r.toWord).length +
      (n * (reduceCyclically r.toWord).length + (reduceCyclically.conjugator r.toWord).length) := by
    rw [FreeGroup.norm, toWord_pow, reduceCyclically.reduce_flatten_replicate isReduced_toWord,
      ite_eq_right hn.ne']
    simp
  rw [this]
  nlinarith

lemma natAbs_le_norm_zpow {r : FreeGroup α} (hr : r ≠ 1) (n : ℤ) : n.natAbs ≤ (r ^ n).norm := by
  rcases Int.natAbs_eq n with h | h
  · have := natCast_le_norm_pow hr n.natAbs
    rwa [← zpow_natCast, ← h] at this
  · have := natCast_le_norm_pow hr n.natAbs
    rwa [← norm_inv_eq, ← zpow_natCast, ← zpow_neg, ← h] at this

/-- A finite set of pairwise commuting elements of norm at most `R` has at most `2R+1` members. -/
lemma card_commuting_le (T : Finset (FreeGroup α)) (R : ℕ)
    (hc : ∀ a ∈ T, ∀ b ∈ T, Commute a b) (hR : ∀ a ∈ T, a.norm ≤ R) : T.card ≤ 2 * R + 1 := by
  obtain ⟨r, hr⟩ := cyclic_of_comm (Subgroup.closure (T : Set (FreeGroup α)))
    (closure_commute fun a ha b hb => hc a ha b hb)
  have hT : ∀ a ∈ T, ∃ n : ℤ, r ^ n = a := fun a ha =>
    Subgroup.mem_zpowers_iff.1 (hr ▸ Subgroup.subset_closure ha)
  by_cases h1 : r = 1
  · have : T ⊆ {1} := by
      intro a ha
      obtain ⟨n, hn⟩ := hT a ha
      simp [← hn, h1]
    have := Finset.card_le_card this
    simp at this; omega
  · have : T ⊆ (Finset.Icc (-(R:ℤ)) R).image (fun n => r ^ n) := by
      intro a ha
      obtain ⟨n, hn⟩ := hT a ha
      have h2 := natAbs_le_norm_zpow h1 n
      rw [hn] at h2
      have h3 := h2.trans (hR a ha)
      refine Finset.mem_image.2 ⟨n, Finset.mem_Icc.2 ⟨by omega, by omega⟩, hn⟩
    refine (Finset.card_le_card this).trans (Finset.card_image_le.trans ?_)
    simp; omega

end Count

section Words
variable {k : ℕ}

/-- The `2k` letters `x_i^{±1}`. -/
abbrev Lt (k : ℕ) := Fin k × Bool

/-- The element of the free group given by one letter. -/
def ltr (a : Lt k) : FreeGroup (Fin k) := FreeGroup.mk [a]

/-- Number of words of length `l` in the letters whose product is `x`. -/
def cnt : ℕ → FreeGroup (Fin k) → ℕ
  | 0, x => if x = 1 then 1 else 0
  | l + 1, x => ∑ a : Lt k, cnt l ((ltr a)⁻¹ * x)

lemma norm_step (a : Lt k) (x : FreeGroup (Fin k)) :
    ((ltr a)⁻¹ * x).norm = x.norm + 1 ∨
      (x.toWord.head? = some a ∧ ((ltr a)⁻¹ * x).norm + 1 = x.norm) := by
  have h : ((ltr a)⁻¹ * x).toWord = reduce ((a.1, !a.2) :: x.toWord) := by
    conv_lhs => rw [← mk_toWord (x := x)]
    rw [ltr, inv_mk, mul_mk, toWord_mk]
    simp [invRev]
  unfold FreeGroup.norm
  rw [h, reduce.cons, reduce_toWord]
  cases hx : x.toWord with
  | nil => left; simp
  | cons b t =>
    by_cases hb : a.1 = b.1 ∧ (!a.2) = !b.2
    · right
      have : a = b := Prod.ext hb.1 (by simpa using hb.2)
      simp [this]
    · left; simp only [hb, ite_false]; simp

/-- At most `2^l d^{(l-|x|)/2}` words of length `l` have product `x`, where `d = 2k`. -/
lemma cnt_le (s : ℝ) (hs : 1 ≤ s) (hk : s ^ 2 = 2 * k) (l : ℕ) (x : FreeGroup (Fin k)) :
    (cnt l x : ℝ) * s ^ x.norm ≤ 2 ^ l * s ^ l := by
  have hs0 : 0 < s := by linarith
  induction l generalizing x with
  | zero =>
    by_cases hx : x = 1
    · subst hx; simp [cnt]
    · simp [cnt, hx]
  | succ l ih =>
    set B := (2:ℝ) ^ l * s ^ l with hB
    have hB0 : 0 ≤ B := by positivity
    have key : ∀ a : Lt k, (cnt l ((ltr a)⁻¹ * x) : ℝ) * s ^ x.norm * s ≤
        B + (if x.toWord.head? = some a then B * s ^ 2 else 0) := by
      intro a
      have h := ih ((ltr a)⁻¹ * x)
      rcases norm_step a x with h1 | ⟨h1, h2⟩
      · rw [h1, pow_succ, ← mul_assoc] at h
        have : 0 ≤ (if x.toWord.head? = some a then B * s ^ 2 else 0) := by
          split_ifs <;> positivity
        linarith
      · rw [ite_eq_left h1, ← h2, pow_succ]
        nlinarith [sq_nonneg s]
    have hone : ∑ a : Lt k, (if x.toWord.head? = some a then B * s ^ 2 else 0) ≤ B * s ^ 2 := by
      cases h : x.toWord.head? with
      | none => simp; positivity
      | some b => simp [Finset.sum_ite_eq]
    have hsum := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset (Lt k))) => key a)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul] at hsum
    have e : ((k * 2 : ℕ) : ℝ) = s ^ 2 := by push_cast; linarith
    rw [e] at hsum
    have : ((cnt (l+1) x : ℝ) * s ^ x.norm) * s ≤ (2 ^ (l+1) * s ^ (l+1)) * s := by
      simp only [cnt]
      push_cast
      calc _ ≤ s ^ 2 * B + B * s ^ 2 := hsum.trans (by linarith)
        _ = _ := by rw [hB]; ring
    exact le_of_mul_le_mul_right this hs0

lemma cnt_eq_zero (l : ℕ) (x : FreeGroup (Fin k)) (h : l < x.norm) : cnt l x = 0 := by
  induction l generalizing x with
  | zero =>
    have : x ≠ 1 := by rintro rfl; simp at h
    simp [cnt, this]
  | succ l ih =>
    simp only [cnt]
    refine Finset.sum_eq_zero fun a _ => ih _ ?_
    rcases norm_step a x with h1 | ⟨_, h2⟩ <;> omega

end Words
end RandGen
