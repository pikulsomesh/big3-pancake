import Explicit.Ball

/-! Section 4 of `EXPLICIT_LENGTH.md`: a small set of points has few triples with two of its
points. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace Tiling

open Tits HardCase Finset
open Classical

universe u

variable {l m : ℕ} {hl : 4 ≤ l} {hm : 5 ≤ m}
variable {W : Type} [Group W] {cs : CoxeterSystem (triM l m hl hm) W}
variable {G : Type u} [Group G] [Fintype G] {a b c : G} {χ : G →* ℤˣ} {π : W →* G} {R : ℕ}

set_option quotPrecheck false in
local notation "𝔻" => (Subgroup.closure {b, c} : Subgroup G)

/-- points of a triple in `C`, minus one, summed over all flags -/
noncomputable def X (a b : G) (D : Subgroup G) (C : Finset (G ⧸ D)) : ℕ :=
  ∑ g, (((tri a b D g).filter fun p => p ∈ C).card - 1)

lemma X_smul {D : Subgroup G} (x : G) (C : Finset (G ⧸ D)) :
    X a b D (C.image fun p => x • p) = X a b D C := by
  unfold X
  refine (Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun g => ?_).symm
  congr 1
  refine card_bij (fun p _ => x • p) (fun p hp => ?_) (fun p _ q _ h => MulAction.injective x h) fun p hp => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 hp
    exact mem_filter.2 ⟨(Pts.mem_tri_smul x g p).2 h1, mem_image_of_mem _ h2⟩
  · obtain ⟨h1, h2⟩ := mem_filter.1 hp
    obtain ⟨q, hq, rfl⟩ := mem_image.1 h2
    exact ⟨q, mem_filter.2 ⟨(Pts.mem_tri_smul x g q).1 h1, hq⟩, rfl⟩

/-- What a set loses without a part `C` is on the triples that meet `C`. -/
lemma X_sdiff {D : Subgroup G} (B C : Finset (G ⧸ D)) : X a b D B ≤ X a b D (B \ C) +
    ∑ g ∈ univ.filter (fun g => ∃ q ∈ tri a b D g, q ∈ C), (((tri a b D g).filter fun p => p ∈ B).card - 1) := by
  unfold X
  rw [sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun g _ => ?_
  split_ifs with h
  · omega
  · refine le_of_eq (congrArg (· - 1) (congrArg card (filter_congr fun p hp => ?_)))
    rw [mem_sdiff]
    exact ⟨fun h' => ⟨h', fun h'' => h ⟨p, hp, h''⟩⟩, fun h => h.1⟩

/-- the points of `B` on a common triple with a point of `C` -/
noncomputable def nxt (a b : G) (D : Subgroup G) (B C : Finset (G ⧸ D)) : Finset (G ⧸ D) :=
  B.filter fun p => ∃ g, p ∈ tri a b D g ∧ ∃ q ∈ tri a b D g, q ∈ C

lemma nxt_sub {D : Subgroup G} {B C : Finset (G ⧸ D)} : nxt a b D B C ⊆ B := by
  unfold nxt; exact filter_subset _ _

lemma mem_nxt {D : Subgroup G} {B C : Finset (G ⧸ D)} {p q : G ⧸ D} {g : G} (hp : p ∈ B)
    (h1 : p ∈ tri a b D g) (h2 : q ∈ tri a b D g) (hq : q ∈ C) : p ∈ nxt a b D B C := by
  unfold nxt; exact mem_filter.2 ⟨hp, g, h1, q, h2, hq⟩

lemma of_nxt {D : Subgroup G} {B C : Finset (G ⧸ D)} {p : G ⧸ D} (h : p ∈ nxt a b D B C) :
    ∃ g, p ∈ tri a b D g ∧ ∃ q ∈ tri a b D g, q ∈ C := by
  unfold nxt at h; exact (mem_filter.1 h).2

/-- neighbours of the point `D` -/
noncomputable def nb (a : G) (D : Subgroup G) (C : Finset (G ⧸ D)) : ℕ :=
  (C.filter fun p => p ∈ nbrs a D ∧ p ≠ ((1 : G) : G ⧸ D)).card

lemma nb_mono {D : Subgroup G} {C C' : Finset (G ⧸ D)} (h : C ⊆ C') : nb a D C ≤ nb a D C' :=
  card_le_card (filter_subset_filter _ h)

namespace Qi
open Ps
variable (S : Qi cs a b c π R)
include S

lemma sum_bd {C : Finset (G ⧸ 𝔻)} (ho : ((1 : G) : G ⧸ 𝔻) ∈ C) :
    ∑ p ∈ C, bd a b c p + 4 + 2 * nb a 𝔻 C ≤ 4 * C.card := by
  have h1 : ∑ p ∈ C, (if p = ((1 : G) : G ⧸ 𝔻) then 4 else 0) = 4 := by
    rw [sum_ite_eq' C]; simp [ho]
  have h2 : ∑ p ∈ C, (if p ∈ nbrs a 𝔻 ∧ p ≠ ((1 : G) : G ⧸ 𝔻) then 2 else 0) = 2 * nb a 𝔻 C := by
    rw [nb, card_filter, mul_sum]; exact sum_congr rfl fun p _ => by split_ifs <;> rfl
  have h3 : 4 * C.card = ∑ p ∈ C, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
  have h4 : ∑ p ∈ C, (bd a b c p + (if p = ((1 : G) : G ⧸ 𝔻) then 4 else 0) +
      if p ∈ nbrs a 𝔻 ∧ p ≠ ((1 : G) : G ⧸ 𝔻) then 2 else 0) ≤ ∑ p ∈ C, 4 := by
    refine sum_le_sum fun p _ => ?_
    unfold bd
    by_cases h : p = ((1 : G) : G ⧸ 𝔻)
    · simp [h]
    · by_cases h' : p ∈ nbrs a 𝔻 <;> simp [h, h']
  rwa [sum_add_distrib, sum_add_distrib, h1, h2, ← h3] at h4

/-- the triples that meet `C` -/
lemma meet (H : Pts a b c 𝔻) {r : ℕ} (hr : 2 * (r + 1) ≤ R) {B C : Finset (G ⧸ 𝔻)} (hC : C ⊆ Ball cs b c π r)
    (hCB : C ⊆ B) (ho : ((1 : G) : G ⧸ 𝔻) ∈ C) :
    ∑ g ∈ univ.filter (fun g => ∃ q ∈ tri a b 𝔻 g, q ∈ C), (((tri a b 𝔻 g).filter fun p => p ∈ B).card - 1)
      + 12 + 6 * nb a 𝔻 (nxt a b 𝔻 B C) ≤ 12 * (nxt a b 𝔻 B C).card := by
  have h1 : ∀ g ∈ univ.filter (fun g => ∃ q ∈ tri a b 𝔻 g, q ∈ C), g * a ∈ univ.filter (fun g => ∃ q ∈ tri a b 𝔻 g, q ∈ C) := by
    intro g hg; simp only [mem_filter, mem_univ, true_and, H.tri_a] at hg ⊢; exact hg
  have h2 : ∀ g ∈ univ.filter (fun g => ∃ q ∈ tri a b 𝔻 g, q ∈ C), g * b ∈ univ.filter (fun g => ∃ q ∈ tri a b 𝔻 g, q ∈ C) := by
    intro g hg; simp only [mem_filter, mem_univ, true_and, H.tri_b] at hg ⊢; exact hg
  have h3 : ∀ g ∈ univ.filter (fun g => ∃ q ∈ tri a b 𝔻 g, q ∈ C), ∃ q ∈ tri a b 𝔻 g, q ∈ Ball cs b c π r := by
    intro g hg; obtain ⟨-, q, h, h'⟩ := mem_filter.1 hg; exact ⟨q, h, hC h'⟩
  have hn : nxt a b 𝔻 B C ⊆ Ball cs b c π (r + 1) := by
    intro p hp
    obtain ⟨-, g, hp, q, hq, h⟩ := mem_filter.1 hp
    exact S.tri_ball H ⟨q, hq, hC h⟩ hp
  have ho' : ((1 : G) : G ⧸ 𝔻) ∈ nxt a b 𝔻 B C :=
    mem_filter.2 ⟨hCB ho, 1, by simp [tri], _, by simp [tri], ho⟩
  have k1 := S.count H hr hn h1 h2 h3
  have k2 := S.sum_bd ho'
  have k3 : ∑ g ∈ univ.filter (fun g => ∃ q ∈ tri a b 𝔻 g, q ∈ C), (((tri a b 𝔻 g).filter fun p => p ∈ B).card - 1) =
      ∑ g ∈ univ.filter (fun g => ∃ q ∈ tri a b 𝔻 g, q ∈ C), (((tri a b 𝔻 g).filter fun p => p ∈ nxt a b 𝔻 B C).card - 1) := by
    refine sum_congr rfl fun g hg => ?_
    congr 2
    ext p
    simp only [mem_filter, nxt, and_congr_right_iff]
    exact fun hp => ⟨fun h => ⟨h, g, hp, (mem_filter.1 hg).2⟩, fun h => h.1⟩
  rw [k3]
  omega

/-- The points of `B` that are reached from the point `D` in `j` steps: a relation `Φ` between the numbers for a
set `C` and for the points in reach of `C` holds for these sets. -/
lemma reach (H : Pts a b c 𝔻) {B : Finset (G ⧸ 𝔻)} (hoB : ((1 : G) : G ⧸ 𝔻) ∈ B) {Φ : ℕ → ℕ → ℕ → Prop}
    (hΦ : ∀ x y y' z, y ≤ y' → Φ x y' z → Φ x y z)
    (step : ∀ r (C : Finset (G ⧸ 𝔻)), 2 * (r + 1) ≤ R → C ⊆ Ball cs b c π r → C ⊆ B → ((1 : G) : G ⧸ 𝔻) ∈ C →
      Φ C.card (nb a 𝔻 (nxt a b 𝔻 B C)) (nxt a b 𝔻 B C).card) :
    ∃ k : ℕ → ℕ, k 0 = 1 ∧ (∀ j, k j ≤ B.card) ∧ ∀ j, 2 * (j + 1) ≤ R → Φ (k j) (k 1 - 1) (k (j + 1)) := by
  -- the sets `Cⱼ`
  let K : ℕ → Finset (G ⧸ 𝔻) := fun j => Nat.rec {((1 : G) : G ⧸ 𝔻)} (fun _ C => nxt a b 𝔻 B C) j
  have K0 : K 0 = {((1 : G) : G ⧸ 𝔻)} := rfl
  have Ks : ∀ j, K (j + 1) = nxt a b 𝔻 B (K j) := fun j => rfl
  have KB : ∀ j, K j ⊆ B := by
    intro j; cases j
    · rw [K0]; exact singleton_subset_iff.2 hoB
    · rw [Ks]; exact nxt_sub
  have Ko : ∀ j, ((1 : G) : G ⧸ 𝔻) ∈ K j := by
    intro j; induction j with
    | zero => rw [K0]; exact mem_singleton_self _
    | succ j ih => rw [Ks]; exact mem_nxt (g := 1) hoB (by simp [tri]) (by simp [tri]) ih
  have Km : ∀ j, K j ⊆ K (j + 1) := by
    intro j p hp
    rw [Ks]
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
    exact mem_nxt (g := g) (KB j hp) (by simp [tri]) (by simp [tri]) hp
  have Kb : ∀ j, K j ⊆ Ball cs b c π j := by
    intro j; induction j with
    | zero => rw [K0]; exact singleton_subset_iff.2 (S.one_ball 0)
    | succ j ih =>
      intro p hp
      rw [Ks] at hp
      obtain ⟨g, hp, q, hq, h⟩ := of_nxt hp
      exact S.tri_ball H ⟨q, hq, ih h⟩ hp
  have K1 : (K 1).card ≤ 1 + nb a 𝔻 (K 1) := by
    refine (card_le_card (t := insert ((1 : G) : G ⧸ 𝔻) ((K 1).filter fun p => p ∈ nbrs a 𝔻 ∧ p ≠ ((1 : G) : G ⧸ 𝔻)))
      fun p hp => ?_).trans ((card_insert_le _ _).trans (by rw [nb]; omega))
    by_cases h : p = ((1 : G) : G ⧸ 𝔻)
    · exact mem_insert.2 (Or.inl h)
    refine mem_insert_of_mem (mem_filter.2 ⟨hp, ?_, h⟩)
    rw [show K 1 = nxt a b 𝔻 B (K 0) from rfl, K0] at hp
    obtain ⟨g, hp, q, hq, hq1⟩ := of_nxt hp
    obtain rfl := mem_singleton.1 hq1
    obtain ⟨h', h1, h2⟩ := H.exists_flag hq
    have hD : h' ∈ 𝔻 := by have := QuotientGroup.eq.1 h1.symm; simpa using this
    rw [← h2] at hp
    simp only [tri, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact absurd h1 h
    · exact ⟨h', hD, rfl⟩
    · exact ⟨h' * b, mul_mem hD H.b_mem, rfl⟩
  refine ⟨fun j => (K j).card, card_singleton _, fun j => card_le_card (KB j), fun j hj => ?_⟩
  have h2 : K 1 ⊆ K (j + 1) := monotone_nat_of_le_succ Km (show 1 ≤ j + 1 by omega)
  have h3 := nb_mono (a := a) (D := 𝔻) h2
  exact hΦ _ _ _ _ (show (K 1).card - 1 ≤ nb a 𝔻 (nxt a b 𝔻 B (K j)) by rw [← Ks]; omega) (step j (K j) hj (Kb j) (KB j) (Ko j))

/-- **Growth inside a set.** If `B` loses at least `p |C| / q` with each part `C` that contains the point `D`,
then the points of `B` that are reached from `D` in `j` steps grow quickly. -/
theorem grow (H : Pts a b c 𝔻) {B : Finset (G ⧸ 𝔻)} (hoB : ((1 : G) : G ⧸ 𝔻) ∈ B) {p q : ℕ}
    (hB : ∀ C ⊆ B, ((1 : G) : G ⧸ 𝔻) ∈ C → p * C.card + q * X a b 𝔻 (B \ C) ≤ q * X a b 𝔻 B) :
    ∃ k : ℕ → ℕ, k 0 = 1 ∧ (∀ j, k j ≤ B.card) ∧
      ∀ j, 2 * (j + 1) ≤ R → p * k j + q * (12 + 6 * (k 1 - 1)) ≤ q * (12 * k (j + 1)) := by
  refine S.reach H hoB (Φ := fun x y z => p * x + q * (12 + 6 * y) ≤ q * (12 * z))
    (fun x y y' z h h' => le_trans (by gcongr) h') fun r C hr h1 h2 h3 => ?_
  have k1 := S.meet H hr h1 h2 h3
  have h4 := X_sdiff (a := a) (b := b) B C
  have h5 := hB _ h2 h3
  have h6 := Nat.mul_le_mul_left q (show X a b 𝔻 B + (12 + 6 * nb a 𝔻 (nxt a b 𝔻 B C)) ≤
    X a b 𝔻 (B \ C) + 12 * (nxt a b 𝔻 B C).card by omega)
  simp only [mul_add] at h6 ⊢
  omega

end Qi

namespace Sh
open Ps
variable (S : Sh cs a b c χ π R)
include S

theorem small (hR8 : l + 8 ≤ R) (H : Pts a b c 𝔻) (hN : Nat.card 𝔻 = 2 * m) (C : Finset (G ⧸ 𝔻)) (hC : 2 ≤ C.card)
    (hX : 3 * m * C.card ≤ X a b 𝔻 C + 4 * (m - 1)) : 8 * (m - 1) ^ 2 < m * C.card := by
  -- a smallest such set, moved to the point `D`
  obtain ⟨B₀, hB₀, hmin⟩ := exists_min_image
    (univ.filter fun C : Finset (G ⧸ 𝔻) => 2 ≤ C.card ∧ 3 * m * C.card ≤ X a b 𝔻 C + 4 * (m - 1)) card
    ⟨C, mem_filter.2 ⟨mem_univ _, hC, hX⟩⟩
  have hle : B₀.card ≤ C.card := hmin C (mem_filter.2 ⟨mem_univ _, hC, hX⟩)
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left m hle)
  obtain ⟨-, i1, i2⟩ := mem_filter.1 hB₀
  obtain ⟨p, hp⟩ := card_pos.1 (by omega : 0 < B₀.card)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨B, hB⟩ : ∃ B, B = B₀.image fun p => g⁻¹ • p := ⟨_, rfl⟩
  have hcard : B.card = B₀.card := by rw [hB]; exact card_image_of_injective _ (MulAction.injective _)
  have hXB : X a b 𝔻 B = X a b 𝔻 B₀ := by rw [hB]; exact X_smul _ _
  have hoB : ((1 : G) : G ⧸ 𝔻) ∈ B := by
    rw [hB]; exact mem_image.2 ⟨_, hp, by rw [Pts.smul_mk, inv_mul_cancel]⟩
  rw [← hcard] at i1 i2 ⊢
  rw [← hXB] at i2
  have hmin' : ∀ C : Finset (G ⧸ 𝔻), 2 ≤ C.card → C.card < B.card → X a b 𝔻 C + 4 * (m - 1) < 3 * m * C.card := by
    intro C h1 h2
    by_contra h
    have := hmin C (mem_filter.2 ⟨mem_univ _, h1, by omega⟩)
    omega
  clear hB hcard hXB hp hmin hB₀ hle hX hC C
  -- one step
  have step : ∀ r (C : Finset (G ⧸ 𝔻)), 2 * (r + 1) ≤ R → C ⊆ Ball cs b c π r → C ⊆ B →
      ((1 : G) : G ⧸ 𝔻) ∈ C →
      m * C.card + 4 + 2 * nb a 𝔻 (nxt a b 𝔻 B C) < 4 * (nxt a b 𝔻 B C).card := by
    intro r C hr h1 h2 h3
    have k1 := S.meet H hr h1 h2 h3
    have k2 := X_sdiff (a := a) (b := b) B C
    have k3 := card_sdiff_add_card_eq_card h2
    by_cases h4 : 2 ≤ (B \ C).card
    · have k4 := hmin' _ h4 (by have := card_pos.2 ⟨_, h3⟩; omega)
      have k5 : 3 * m * B.card = 3 * m * (B \ C).card + 3 * (m * C.card) := by rw [← k3]; ring
      omega
    · exfalso
      have k4 : X a b 𝔻 (B \ C) = 0 := by
        unfold X
        refine sum_eq_zero fun g _ => ?_
        have : ((tri a b 𝔻 g).filter fun p => p ∈ B \ C).card ≤ (B \ C).card :=
          card_le_card fun p hp => (mem_filter.1 hp).2
        omega
      have k5 : (nxt a b 𝔻 B C).card ≤ B.card := card_le_card (filter_subset _ _)
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le i1
      obtain ⟨n', hn'⟩ := Nat.exists_eq_add_of_le hm
      rw [hn, hn'] at i2
      rw [hn] at k5
      ring_nf at i2
      have : 0 ≤ n * n' := Nat.zero_le _
      omega
  obtain ⟨K, K0, KB, st⟩ := S.reach H hoB (Φ := fun x y z => m * x + 4 + 2 * y < 4 * z) (fun _ _ _ _ h h' => by omega) step
  have k0 := st 0 (by omega)
  have k1 := st 1 (by omega)
  have k2 := st 2 (by omega)
  have k3 := st 3 (by omega)
  have k4 := st 4 (by omega)
  simp only [Nat.reduceAdd] at k0 k1 k2 k3 k4
  rw [K0] at k0
  have k5 := KB 5
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left m k5)
  clear st KB K0 step hmin' hN
  by_cases h9 : m ≤ 8
  · interval_cases m <;> omega
  · have j1 : ∀ x, 9 * x ≤ m * x := fun x => Nat.mul_le_mul_right x (by omega)
    have j2 := j1 (K 1)
    have j3 := j1 (K 2)
    have j4 := j1 (K 3)
    have j5 := j1 (K 4)
    have j6 : 8 * m ≤ (K 5) := by omega
    have j7 := Nat.mul_le_mul_left m j6
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    nlinarith

end Sh

end Tiling
