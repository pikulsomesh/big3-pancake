import Girth6.Hex

/-! Linked hexagons and blocks. -/

open Finset

namespace Girth6

variable {H : Type*} [DecidableEq H] [Fintype H] {τ : H × Fin 6 → H × Fin 6}

/-- `h` is linked to `k`: the direction at `h` depends on the weight at `k`. -/
def Lk (P : H → Fin 3 → Rat2 (H × Bool)) (h k : H) : Prop :=
  br (shP ∅ P h) (shP {k} P h) ≠ 0

lemma cancel_pair {F : Type*} [Field F] [CharP F 2] {d b d' b' c c' : F}
    (e1 : d * b + d' * b' = 0) (e2 : d * (c * b) + d' * (c' * b') = 0) (hd : d ≠ 0) (hb : b ≠ 0) :
    c = c' := by
  have : (c + c') * (d * b) = 0 := by
    linear_combination e2 + c' * e1 - c' * (d' * b') * two0 (F := F)
  exact eq_of_add ((mul_eq_zero.1 this).resolve_right (mul_ne_zero hd hb))

section
variable (inv : ∀ x, τ (τ x) = x) (ne : ∀ x, τ x ≠ x) {P : H → Fin 3 → Rat2 (H × Bool)}
  (hP : P ∈ GSol τ) (hn : ∀ h, NC (P h))
include inv ne hP hn

lemma Lk.ne' {h k : H} (hl : Lk P h k) : h ≠ k := by
  rintro rfl
  exact hl (dir_h inv ne hP hP (by simp [symmDiff]))

omit hn in
lemma par_pair {h k : H} (hk : h ≠ k) : br (shP {k} P h) (shP {h, k} P h) = 0 := by
  refine dir_h inv ne hP hP ?_
  ext x; simp only [mem_symmDiff, mem_insert, mem_singleton]
  constructor
  · tauto
  · rintro rfl; exact Or.inr ⟨Or.inl rfl, hk⟩

/-- The value that is not zero for linked hexagons, with both weights exchanged. -/
lemma lk_iff {h k : H} (hk : h ≠ k) : Lk P h k ↔ br (shP ∅ P h) (shP {h, k} P h) ≠ 0 := by
  have h1 := par_pair inv ne hP hk
  refine not_congr ⟨fun h0 => par_trans (nc_shP.2 (hn h)) h0 h1, fun h0 => ?_⟩
  exact par_trans (nc_shP.2 (hn h)) h0 (by rw [br_comm]; exact h1)

omit hn in
lemma pair_sum {Q : H → Fin 3 → Rat2 (H × Bool)} (hQ : Q ∈ GSol τ) {h k : H} (hk : h ≠ k) :
    det2 h * br (shP ∅ Q h) (shP {h, k} P h) + det2 k * br (shP ∅ Q k) (shP {h, k} P k) = 0 := by
  have := iso inv ne hQ hP ∅ {h, k}
  have h1 : symmDiff ∅ ({h, k} : Finset H) = {h, k} := by simp [symmDiff]
  rwa [h1, Finset.sum_pair hk] at this

lemma Lk.symm {h k : H} (hl : Lk P h k) : Lk P k h := by
  have hk := Lk.ne' inv ne hP hn hl
  rw [lk_iff inv ne hP hn hk.symm, Finset.pair_comm]
  rw [lk_iff inv ne hP hn hk] at hl
  intro h0
  have := pair_sum inv ne hP hP hk
  rw [h0, mul_zero, add_zero] at this
  exact (mul_ne_zero (det2_ne h) hl) this

/-- A solution that is constant on `h` is constant on every hexagon linked to `h`. -/
lemma const_of_lk {Q : H → Fin 3 → Rat2 (H × Bool)} (hQ : Q ∈ GSol τ) {h k : H} (hl : Lk P h k)
    (h0 : ¬ NC (Q h)) : ¬ NC (Q k) := by
  intro hq
  have hk := Lk.ne' inv ne hP hn hl
  have h1 := pair_sum inv ne hP hQ hk
  rw [br_zero_of_not_nc (by rwa [nc_shP]), mul_zero, zero_add] at h1
  have h2 := (mul_eq_zero.1 h1).resolve_left (det2_ne k)
  have h3 : br (shP ∅ P k) (shP ∅ Q k) = 0 := by
    rw [br_shP, dir_same inv ne hP hQ (hn k), map_zero]
  have h4 := par_trans (nc_shP.2 hq) h3 h2
  have h5 := Lk.symm inv ne hP hn hl
  rw [lk_iff inv ne hP hn hk.symm, Finset.pair_comm] at h5
  exact h5 h4

lemma par_three {m h k : H} (hmh : m ≠ h) (hmk : m ≠ k) (hhk : h ≠ k) (h1 : ¬ Lk P m h)
    (h2 : ¬ Lk P m k) : br (shP ∅ P m) (shP {m, h, k} P m) = 0 := by
  have n : ∀ s, NC (shP s P m) := fun s => nc_shP.2 (hn m)
  have a1 : br (shP ∅ P m) (shP {h} P m) = 0 := not_not.1 h1
  have a2 : br (shP ∅ P m) (shP {k} P m) = 0 := not_not.1 h2
  have h6 : symmDiff ∅ ({h} : Finset H) = {h} := by simp [symmDiff]
  have h7 : symmDiff {k} ({h} : Finset H) = {h, k} := by
    ext x; simp only [mem_symmDiff, mem_insert, mem_singleton]
    constructor
    · tauto
    · rintro (rfl | rfl)
      · exact Or.inr ⟨rfl, hhk⟩
      · exact Or.inl ⟨rfl, hhk.symm⟩
  have a3 : br (shP {h} P m) (shP {h, k} P m) = 0 := by
    have := br_sw ∅ {k} {h} P P m
    rw [h6, h7] at this
    rw [this, a2]
    exact map_zero (sw {h})
  have a4 : br (shP {h, k} P m) (shP {m, h, k} P m) = 0 := by
    refine dir_h (h := m) inv ne hP hP ?_
    ext x; simp only [mem_symmDiff, mem_insert, mem_singleton]
    constructor
    · tauto
    · rintro rfl; exact Or.inr ⟨Or.inl rfl, by simp [hmh, hmk]⟩
  exact par_trans (n _) (par_trans (n _) a1 a3) a4

variable {D : Set H} (hD : ∀ h ∈ D, ∀ k, Lk P h k → k ∈ D)
  {h₀ : H} (h₀D : h₀ ∈ D) (hD' : ∀ k ∈ D, Relation.ReflTransGen (Lk P) h₀ k)
include hD h₀D hD'

/-- Something that agrees on linked hexagons is constant on a block. -/
lemma block_const {X : Type*} (f : H → X) (hf : ∀ h ∈ D, ∀ k ∈ D, Lk P h k → f h = f k) :
    ∀ k ∈ D, f k = f h₀ := by
  intro k hk
  have : ∀ k, Relation.ReflTransGen (Lk P) h₀ k → k ∈ D ∧ f k = f h₀ := by
    intro k hk
    induction hk with
    | refl => exact ⟨h₀D, rfl⟩
    | tail _ h2 ih =>
      have := hD _ ih.1 _ h2
      exact ⟨this, (hf _ ih.1 _ this h2).symm.trans ih.2⟩
  exact (this k (hD' k hk)).2

lemma block_scal_one {m : H} (hm : m ∉ D) :
    ∃ c, ∀ h ∈ D, Scal c (shP ∅ P h) (shP {m} P h) := by
  have h1 : ∀ h, h ∈ D → ∃ c, Scal c (shP ∅ P h) (shP {m} P h) := fun h hh =>
    exists_scal (nc_shP.2 (hn h)) (by
      by_contra h0
      exact hm (hD h hh m h0))
  classical
  let c : H → Rat2 (Bool × H × Bool) := fun h => if hh : h ∈ D then (h1 h hh).choose else 0
  have hc : ∀ h ∈ D, Scal (c h) (shP ∅ P h) (shP {m} P h) := fun h hh => by
    simp only [c, hh, dite_true]; exact (h1 h hh).choose_spec
  refine ⟨c h₀, fun h hh => ?_⟩
  rw [← block_const inv ne hP hn hD h₀D hD' c ?_ h hh]
  · exact hc h hh
  intro h hh k hk hl
  have hhk := Lk.ne' inv ne hP hn hl
  have hmh : m ≠ h := fun h => hm (h ▸ hh)
  have hmk : m ≠ k := fun h => hm (h ▸ hk)
  have e1 := pair_sum inv ne hP hP hhk
  have e2 := iso inv ne hP hP ∅ {m, h, k}
  have h2 : symmDiff ∅ ({m, h, k} : Finset H) = {m, h, k} := by simp [symmDiff]
  rw [h2, Finset.sum_insert (by simp [hmh, hmk]), Finset.sum_pair hhk] at e2
  have h3 : symmDiff {m} ({h, k} : Finset H) = {m, h, k} := by
    ext x; simp only [mem_symmDiff, mem_insert, mem_singleton]
    constructor
    · tauto
    · rintro (rfl | rfl | rfl) <;> simp [hmh, hmk, hmh.symm, hmk.symm]
  have h4 : symmDiff ∅ ({h, k} : Finset H) = {h, k} := by simp [symmDiff]
  -- the term at `m`
  have h5 := par_three inv ne hP hn hmh hmk hhk
    (fun h0 => hm (hD h hh m (Lk.symm inv ne hP hn h0)))
    (fun h0 => hm (hD k hk m (Lk.symm inv ne hP hn h0)))
  have s1 := scal_sw {h, k} (hc h hh)
  have s2 := scal_sw {h, k} (hc k hk)
  rw [h3, h4] at s1 s2
  rw [h5, mul_zero, zero_add, s1.br_right, s2.br_right] at e2
  have hb := (lk_iff inv ne hP hn hhk).1 hl
  apply (sw {h, k}).injective
  exact cancel_pair e1 e2 (det2_ne h) hb

/-- Exchanging weights outside a block multiplies the solution on the block by one scalar. -/
lemma block_scal (s : Finset H) (hs : ∀ m ∈ s, m ∉ D) :
    ∃ c, ∀ h ∈ D, Scal c (shP ∅ P h) (shP s P h) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun h _ => ⟨by simp, by simp⟩⟩
  | insert m s hms ih =>
    obtain ⟨c, hc⟩ := ih fun x hx => hs x (Finset.mem_insert_of_mem hx)
    obtain ⟨d, hd⟩ := block_scal_one inv ne hP hn hD h₀D hD' (hs m (Finset.mem_insert_self _ _))
    refine ⟨sw s d * c, fun h hh => ?_⟩
    have h1 := scal_sw s (hd h hh)
    have h2 : symmDiff ∅ s = s := by simp [symmDiff]
    have h3 : symmDiff {m} s = insert m s := by
      ext x; simp only [mem_symmDiff, mem_insert, mem_singleton]
      constructor
      · tauto
      · rintro (rfl | h)
        · exact Or.inl ⟨rfl, hms⟩
        · exact Or.inr ⟨h, fun h' => hms (h' ▸ h)⟩
    rw [h2, h3] at h1
    exact (hc h hh).trans h1

/-- The key fact for the dimension count: a functional that is orthogonal to all shifts of the
solution inside the block is a multiple of the solution. -/
lemma block_ann (l : H → Fin 3 → Rat2 (Bool × H × Bool))
    (hl : ∀ h ∈ D, ∀ k ∈ D, ∑ x ∈ ({h, k} : Finset H), det2 x * br (l x) (shP {h, k} P x) = 0) :
    ∃ c, ∀ h ∈ D, Scal c (shP ∅ P h) (l h) := by
  have h1 : ∀ h, h ∈ D → ∃ c, Scal c (shP ∅ P h) (l h) := fun h hh => by
    refine exists_scal (nc_shP.2 (hn h)) ?_
    have := hl h hh h hh
    rw [Finset.pair_eq_singleton, Finset.sum_singleton] at this
    have h2 := (mul_eq_zero.1 this).resolve_left (det2_ne h)
    have h3 : br (shP ∅ P h) (shP {h} P h) = 0 := dir_h inv ne hP hP (by simp [symmDiff])
    exact par_trans (nc_shP.2 (hn h)) h3 (by rw [br_comm]; exact h2)
  classical
  let c : H → Rat2 (Bool × H × Bool) := fun h => if hh : h ∈ D then (h1 h hh).choose else 0
  have hc : ∀ h ∈ D, Scal (c h) (shP ∅ P h) (l h) := fun h hh => by
    simp only [c, hh, dite_true]; exact (h1 h hh).choose_spec
  refine ⟨c h₀, fun h hh => ?_⟩
  rw [← block_const inv ne hP hn hD h₀D hD' c ?_ h hh]
  · exact hc h hh
  intro h hh k hk hlk
  have hhk := Lk.ne' inv ne hP hn hlk
  have e1 := pair_sum inv ne hP hP hhk
  have e2 := hl h hh k hk
  rw [Finset.sum_pair hhk, (hc h hh).br_left, (hc k hk).br_left] at e2
  have hb := (lk_iff inv ne hP hn hhk).1 hlk
  exact cancel_pair e1 e2 (det2_ne h) hb

end

end Girth6
