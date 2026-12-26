import FlipsK.JoinAll
import FlipsK.Select

/-!
# Choices without conflicts exist

We bound the number of conflicts and apply `select`.
-/

namespace FlipsK
open Equiv Finset

variable {n : ℕ} [NeZero n] {c : P n} {k : ℕ} {t : ZMod n} {B : ℕ} (S : Setup c k t B) {m : ℕ}

instance : Finite (FarI c k t B m) := inferInstanceAs (Finite {p : P n × ZMod n // _})
instance : Finite (NearI c k t B m) := inferInstanceAs (Finite {p : P n × ZMod n // _})
noncomputable instance : Fintype (FarI c k t B m) := Fintype.ofFinite _
noncomputable instance : Fintype (NearI c k t B m) := Fintype.ofFinite _
noncomputable instance : DecidableEq (FarI c k t B m) := Classical.decEq _
noncomputable instance : DecidableEq (NearI c k t B m) := Classical.decEq _

/-- candidates for a far square -/
def VF (τ : FarI c k t B m) : Finset (Finset ℕ) := (Ico 13 (13 + 2 * m) \ mt k τ.1.2).powerset
/-- candidates for a near square -/
def VN (_ : NearI c k t B m) : Finset (Finset ℕ) := (BB B m).powerset

theorem inter_aux {X w I M : Finset ℕ} (h1 : w ⊆ I \ M) (h2 : ∀ i ∈ I, i ∉ M → i ∉ X) :
    symmDiff X w ∩ (I \ M) = w := by
  ext i
  have a1 := @h1 i
  have a2 := h2 i
  simp only [mem_inter, mem_sdiff, mem_symmDiff] at *; tauto

include S

theorem Setup.mu_mu {g : ZMod n} (hg : Far n k g) (a : ℕ) : mu c g a * mu c g a = 1 := by
  have h1 := S.mv_mv g false
  have h2 := S.mv_mv g true
  have h3 := S.mv_comm hg false true
  unfold mu
  cases a.testBit 0 <;> cases a.testBit 1 <;> simp only [Bool.false_eq_true, ite_false, ite_true, one_mul, mul_one, h1, h2]
  rw [← mul_assoc, mul_assoc (mv c g false), ← h3, ← mul_assoc (mv c g false), h1, one_mul, h2]

theorem Setup.zr_back (Z : Finset ℕ) (y : P n) : S.zr Z y * S.phi (cs c k t B y ∩ Z) = y := by
  rw [zr, mul_assoc, S.phi_self, mul_one]

/-- a candidate of a far square with a member in one of the slices `T` -/
def Setup.HitF (T : Finset (P n)) (τ : FarI c k t B m) (w : Finset ℕ) : Prop :=
  ∃ a < 4, S.zr AA (S.rt τ.1.1 τ.1.2 w a) ∈ T
/-- a candidate of a near square with a stack on one of the circles `Y` -/
def Setup.HitN (Y : Finset (P n)) (x : NearI c k t B m) (w : Finset ℕ) : Prop :=
  ∃ b < 4, ∃ r, ∃ y ∈ Y, ∃ g e, Cn y ∧ S.vn x w * el c b r = st y g e

open Classical in
theorem Setup.far_count (hm : 13 + 2 * m ≤ B) (T : Finset (P n)) :
    ∑ τ : FarI c k t B m, ((VF τ).filter fun w => S.HitF T τ w).card ≤
      T.card * (1024 * n) := by
  rw [← card_sigma]
  let G : P n × ℕ × Finset ℕ × ZMod n → (P n × ZMod n) × Finset ℕ := fun q =>
    let z := q.1 * S.phi q.2.2.1
    let w := cs c k t B z ∩ (Ico 13 (13 + 2 * m) \ mt k q.2.2.2)
    ((z * S.phi w * mu c q.2.2.2 q.2.1, q.2.2.2), w)
  have h1 : T.card * (1024 * n) = (T ×ˢ range 4 ×ˢ AA.powerset ×ˢ (univ : Finset (ZMod n))).card := by
    simp only [card_product, card_range, card_powerset, card_univ, ZMod.card, show AA.card = 8 from by decide]
    ring
  rw [h1]
  refine le_trans ?_ (card_image_le (f := G))
  refine card_le_card_of_injOn (fun p => (p.1.1, p.2)) (fun p hp => ?_) (fun p _ q _ h => ?_)
  · obtain ⟨τ, w⟩ := p
    rw [mem_coe, mem_sigma, mem_filter, VF, mem_powerset] at hp
    obtain ⟨_, hw, a, ha, hT⟩ := hp
    simp only at hw hT
    obtain ⟨⟨y, g⟩, hy, hg, hz⟩ := τ
    simp only at hw hT hg hz
    set z := S.rt y g w a with hzdef
    rw [mem_coe, mem_image]
    refine ⟨(S.zr AA z, a, cs c k t B z ∩ AA, g), ?_, ?_⟩
    · simp only [mem_product, mem_range, mem_powerset, mem_univ, and_true]
      exact ⟨hT, ha, inter_subset_right⟩
    · have hwI : w ⊆ Ico 3 B := fun i hi => by
        have := hw hi; simp only [mem_sdiff, mem_Ico] at *; omega
      have e1 : cs c k t B z ∩ (Ico 13 (13 + 2 * m) \ mt k g) = w := by
        rw [hzdef, rt, S.cs_phi _ hwI]
        refine inter_aux hw fun i hi hi' h => hi' (hz i ((S.mu_cs hm hg y a hi').1 h) ?_)
        rw [mem_Ico] at hi
        simp only [Zs, mem_union, mem_Ico]; omega
      simp only [G, S.zr_back, e1]
      rw [hzdef, rt, mul_assoc (y * _) (S.phi w) (S.phi w), S.phi_self, mul_one, mul_assoc, S.mu_mu hg, mul_one]
  · obtain ⟨τ, w⟩ := p
    obtain ⟨τ', w'⟩ := q
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have : τ = τ' := Subtype.ext h1
    subst this; subst h2; rfl

open Classical in
theorem Setup.near_count (hm : 13 + 2 * m ≤ B) (Y : Finset (P n)) :
    ∑ x : NearI c k t B m, ((VN x).filter fun w => S.HitN Y x w).card ≤ Y.card * (16 * n) := by
  rw [← card_sigma]
  choose cy cg ce hcy hst using fun v : P n => S.exists_cn v
  let G : P n × ℕ × Bool × ZMod n × Bool → (P n × ZMod n) × Finset ℕ := fun q =>
    let v := st q.1 q.2.2.2.1 q.2.2.2.2 * (el c q.2.1 q.2.2.1)⁻¹
    let w := cs c k t B (cy v) ∩ BB B m
    ((cy v * S.phi w, cg v), w)
  have h1 : Y.card * (16 * n) =
      (Y ×ˢ range 4 ×ˢ (univ : Finset Bool) ×ˢ (univ : Finset (ZMod n)) ×ˢ (univ : Finset Bool)).card := by
    simp only [card_product, card_range, card_univ, ZMod.card, Fintype.card_bool]
    ring
  rw [h1]
  refine le_trans ?_ (card_image_le (f := G))
  refine card_le_card_of_injOn (fun p => (p.1.1, p.2)) (fun p hp => ?_) (fun p _ q _ h => ?_)
  · obtain ⟨x, w⟩ := p
    rw [mem_coe, mem_sigma, mem_filter, VN, mem_powerset] at hp
    obtain ⟨_, hw, b, hb, r, y, hy, g, e, _, hE⟩ := hp
    simp only at hw hE
    rw [mem_coe, mem_image]
    refine ⟨(y, b, r, g, e), ?_, ?_⟩
    · simp only [mem_product, mem_range, mem_univ, and_true]
      exact ⟨hy, hb⟩
    · have hv : st y g e * (el c b r)⁻¹ = S.vn x w := by rw [← hE, mul_inv_cancel_right]
      have h2 := hst (S.vn x w)
      obtain ⟨e1, e2, _⟩ := st_inj (S.cn_phi x.2.1 w) (hcy _) h2
      have hwI : w ⊆ Ico 3 B := fun i hi => by
        have := hw hi; simp only [BB, mem_Ico] at *; omega
      have e3 : cs c k t B (cy (S.vn x w)) ∩ BB B m = w := by
        rw [← e1, S.cs_phi _ hwI]
        ext i
        have a1 := @hw i
        have a2 : i ∈ cs c k t B x.1.1 → i ∉ BB B m := fun h h' => disjoint_left.1 x.2.2.2 h h'
        simp only [mem_inter, mem_symmDiff]; tauto
      simp only [G, hv, e3]
      rw [← e1, ← e2, mul_assoc, S.phi_self, mul_one]
  · obtain ⟨x, w⟩ := p
    obtain ⟨x', w'⟩ := q
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have : x = x' := Subtype.ext h1
    subst this; subst h2; rfl

/-- when two candidates are in conflict -/
def Setup.conf : FarI c k t B m ⊕ NearI c k t B m → Finset ℕ → FarI c k t B m ⊕ NearI c k t B m → Finset ℕ → Prop
  | .inl τ, w, .inl τ', w' => ∃ a < 4, ∃ a' < 4,
      S.zr AA (S.rt τ.1.1 τ.1.2 w a) = S.zr AA (S.rt τ'.1.1 τ'.1.2 w' a')
  | .inl τ, w, .inr x, w' => ∃ a < 4, ∃ b < 4, ∃ r y g e, Cn y ∧ S.vn x w' * el c b r = st y g e ∧
      S.zr AA (S.rt τ.1.1 τ.1.2 w a) = S.zr AA y
  | .inr x, w', .inl τ, w => ∃ a < 4, ∃ b < 4, ∃ r y g e, Cn y ∧ S.vn x w' * el c b r = st y g e ∧
      S.zr AA (S.rt τ.1.1 τ.1.2 w a) = S.zr AA y
  | .inr x, w, .inr x', w' => ∃ b < 4, ∃ r, ∃ b' < 4, ∃ r' y g e y' g' e', Cn y ∧ Cn y' ∧
      S.vn x w * el c b r = st y g e ∧ S.vn x' w' * el c b' r' = st y' g' e' ∧
      S.zr (Zs false (m + 4)) y = S.zr (Zs false (m + 4)) y'

theorem Setup.conf_symm : ∀ i x j y, S.conf (m := m) i x j y → S.conf j y i x
  | .inl _, _, .inl _, _ => fun ⟨a, ha, a', ha', h⟩ => ⟨a', ha', a, ha, h.symm⟩
  | .inl _, _, .inr _, _ => id
  | .inr _, _, .inl _, _ => id
  | .inr _, _, .inr _, _ => fun ⟨b, hb, r, b', hb', r', y, g, e, y', g', e', h1, h2, h3, h4, h5⟩ =>
      ⟨b', hb', r', b, hb, r, y', g', e', y, g, e, h2, h1, h4, h3, h5.symm⟩

open Classical in
/-- **Choices exist** when there are enough blocks. -/
theorem Setup.exists_choice (hm : 13 + 2 * m ≤ B) (hA : 524288 * n ≤ 2 ^ (2 * m))
    (hN : 262144 * n * 2 ^ (2 * m) ≤ 2 ^ (B - (13 + 2 * m))) :
    ∃ (f : FarI c k t B m → Finset ℕ) (h : NearI c k t B m → Finset ℕ), S.Choice f h := by
  set M : ℕ := 2 ^ (2 * m) with hM
  set K : ℕ := 2 ^ (B - (13 + 2 * m)) with hK
  have hMp : 0 < M := by positivity
  have hKp : 0 < K := by positivity
  have hMq : (0 : ℚ) < M := by exact_mod_cast hMp
  have hKq : (0 : ℚ) < K := by exact_mod_cast hKp
  have hAq : (524288 * n : ℚ) ≤ M := by exact_mod_cast hA
  have hNq : (262144 * n * M : ℚ) ≤ K := by exact_mod_cast hN
  have hM1 : (1 : ℚ) ≤ M := by exact_mod_cast hMp
  have hn0 : (0 : ℚ) ≤ n := by positivity
  let V : FarI c k t B m ⊕ NearI c k t B m → Finset (Finset ℕ) := Sum.elim VF VN
  let β : FarI c k t B m ⊕ NearI c k t B m → ℚ := Sum.elim (fun _ => M / 16) (fun _ => K / 2)
  -- a bound for all conflicts of one candidate
  have main : ∀ i x (T Y : Finset (P n)),
      (∀ τ w, S.conf i x (.inl τ) w → S.HitF T τ w) →
      (∀ x' w, S.conf i x (.inr x') w → S.HitN Y x' w) →
      ∑ j, (((V j).filter fun y => S.conf i x j y).card : ℚ) / β j ≤
        (T.card * (1024 * n)) / (M / 16) + (Y.card * (16 * n)) / (K / 2) := by
    intro i x T Y h1 h2
    rw [Fintype.sum_sum_type]
    refine add_le_add ?_ ?_
    · simp only [V, β, Sum.elim_inl]
      rw [← sum_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have := S.far_count hm T
      refine le_trans ?_ (le_trans ((Nat.cast_le (α := ℚ)).2 this) (by push_cast; exact le_rfl))
      push_cast
      refine sum_le_sum fun τ _ => ?_
      exact_mod_cast card_le_card fun w hw => by
        rw [mem_filter] at *; exact ⟨hw.1, h1 τ w hw.2⟩
    · simp only [V, β, Sum.elim_inr]
      rw [← sum_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have := S.near_count hm Y
      refine le_trans ?_ (le_trans ((Nat.cast_le (α := ℚ)).2 this) (by push_cast; exact le_rfl))
      push_cast
      refine sum_le_sum fun x' _ => ?_
      exact_mod_cast card_le_card fun w hw => by
        rw [mem_filter] at *; exact ⟨hw.1, h2 x' w hw.2⟩
  choose cy cg ce hcy hst using fun v : P n => S.exists_cn v
  have hAA : AA.powerset.card = 256 := by rw [card_powerset]; rfl
  have hGd : (Zs false (m + 4)).powerset.card ≤ 256 * M := by
    rw [card_powerset, hM, show 256 * 2 ^ (2 * m) = 2 ^ (8 + 2 * m) by rw [pow_add]; norm_num]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    refine (card_union_le _ _).trans ?_
    simp only [Nat.card_Ico]; omega
  obtain ⟨F, hF1, hF2⟩ := select V (S.conf (m := m)) S.conf_symm β
    (by rintro (_ | _) <;> simp only [β, Sum.elim_inl, Sum.elim_inr] <;> positivity)
    (by
      rintro (τ | x)
      · have h1 : 2 ^ (2 * m - 3) ≤ (VF τ).card := by
          rw [VF, card_powerset]
          refine Nat.pow_le_pow_right (by norm_num) ?_
          have h2 := le_card_sdiff (mt k τ.1.2) (Ico 13 (13 + 2 * m))
          have h3 : (mt k τ.1.2).card ≤ 3 := card_le_three
          rw [Nat.card_Ico] at h2; omega
        have h2 : M ≤ 8 * 2 ^ (2 * m - 3) := by
          rw [hM, show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        have h3 : (M : ℚ) ≤ 8 * (VF τ).card := by exact_mod_cast h2.trans (Nat.mul_le_mul_left 8 h1)
        simp only [V, β, Sum.elim_inl]; linarith
      · have h1 : (VN x).card = K := by rw [VN, card_powerset, BB, Nat.card_Ico]
        simp only [V, β, Sum.elim_inr, h1]; linarith)
    (by
      rintro (τ | x) w _
      · -- conflicts of a far candidate
        refine (main (.inl τ) w ((range 4).image fun a => S.zr AA (S.rt τ.1.1 τ.1.2 w a))
          (((range 4) ×ˢ AA.powerset).image fun q => S.zr AA (S.rt τ.1.1 τ.1.2 w q.1) * S.phi q.2) ?_ ?_).trans ?_
        · rintro τ' w' ⟨a, ha, a', ha', h⟩
          exact ⟨a', ha', mem_image.2 ⟨a, mem_range.2 ha, h⟩⟩
        · rintro x w' ⟨a, ha, b, hb, r, y, g, e, hy, h1, h2⟩
          refine ⟨b, hb, r, y, mem_image.2 ⟨(a, cs c k t B y ∩ AA), ?_, ?_⟩, g, e, hy, h1⟩
          · simp only [mem_product, mem_range, mem_powerset]; exact ⟨ha, inter_subset_right⟩
          · simp only [h2, S.zr_back]
        · have c1 : (((range 4).image fun a => S.zr AA (S.rt τ.1.1 τ.1.2 w a)).card : ℚ) ≤ 4 := by
            exact_mod_cast card_image_le.trans (by simp)
          have c2 : ((((range 4) ×ˢ AA.powerset).image fun q => S.zr AA (S.rt τ.1.1 τ.1.2 w q.1) * S.phi q.2).card : ℚ) ≤
              1024 := by
            exact_mod_cast card_image_le.trans (by rw [card_product, hAA, card_range])
          rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
          have d0 := mul_pos hMq hKq
          have d1 : (262144 * n : ℚ) ≤ K := (le_mul_of_one_le_right (by positivity) hM1).trans hNq
          have d2 := mul_le_mul_of_nonneg_right c1 (show (0 : ℚ) ≤ 1024 * n by positivity)
          have d3 := mul_le_mul_of_nonneg_right c2 (show (0 : ℚ) ≤ 16 * n by positivity)
          have d4 := mul_le_mul_of_nonneg_right hAq hKq.le
          have d5 := mul_le_mul_of_nonneg_left d1 hMq.le
          have d6 := mul_le_mul_of_nonneg_right d2 hKq.le
          have d7 := mul_le_mul_of_nonneg_left d3 hMq.le
          linarith
      · -- conflicts of a near candidate
        refine (main (.inr x) w (((range 4) ×ˢ (univ : Finset Bool)).image fun q => S.zr AA (cy (S.vn x w * el c q.1 q.2)))
          ((((range 4) ×ˢ (univ : Finset Bool)) ×ˢ (Zs false (m + 4)).powerset).image fun q =>
            S.zr (Zs false (m + 4)) (cy (S.vn x w * el c q.1.1 q.1.2)) * S.phi q.2) ?_ ?_).trans ?_
        · rintro τ' w' ⟨a, ha, b, hb, r, y, g, e, hy, h1, h2⟩
          refine ⟨a, ha, mem_image.2 ⟨(b, r), by simp [hb], ?_⟩⟩
          have := (st_inj hy (hcy _) (h1.symm.trans (hst _))).1
          rw [h2, this]
        · rintro x' w' ⟨b, hb, r, b', hb', r', y, g, e, y', g', e', hy, hy', h1, h2, h3⟩
          refine ⟨b', hb', r', y', mem_image.2 ⟨((b, r), cs c k t B y' ∩ Zs false (m + 4)), ?_, ?_⟩, g', e', hy', h2⟩
          · simp only [mem_product, mem_range, mem_powerset, mem_univ, and_true]; exact ⟨hb, inter_subset_right⟩
          · have := (st_inj hy (hcy _) (h1.symm.trans (hst _))).1
            simp only
            rw [← this, h3, S.zr_back]
        · have c1 : ((((range 4) ×ˢ (univ : Finset Bool)).image fun q =>
              S.zr AA (cy (S.vn x w * el c q.1 q.2))).card : ℚ) ≤ 8 := by
            exact_mod_cast card_image_le.trans (by simp)
          have c2 : (((((range 4) ×ˢ (univ : Finset Bool)) ×ˢ (Zs false (m + 4)).powerset).image fun q =>
              S.zr (Zs false (m + 4)) (cy (S.vn x w * el c q.1.1 q.1.2)) * S.phi q.2).card : ℚ) ≤ 2048 * M := by
            have : 8 * (Zs false (m + 4)).powerset.card ≤ 2048 * M := by omega
            exact_mod_cast card_image_le.trans (by
              rw [card_product, card_product, card_range, card_univ, Fintype.card_bool]; exact this)
          rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
          have d2 := mul_le_mul_of_nonneg_right c1 (show (0 : ℚ) ≤ 1024 * n by positivity)
          have d3 := mul_le_mul_of_nonneg_right c2 (show (0 : ℚ) ≤ 16 * n by positivity)
          have d4 := mul_le_mul_of_nonneg_right hAq hKq.le
          have d5 := mul_le_mul_of_nonneg_left hNq hMq.le
          have d6 := mul_le_mul_of_nonneg_right d2 hKq.le
          have d7 := mul_le_mul_of_nonneg_left d3 hMq.le
          linarith) ∅
  have hV1 : ∀ τ, F (.inl τ) ⊆ Ico 13 (13 + 2 * m) \ mt k τ.1.2 := fun τ => mem_powerset.1 (hF1 (.inl τ))
  refine ⟨fun τ => F (.inl τ), fun x => F (.inr x), ?_⟩
  refine ⟨fun τ => (hV1 τ).trans sdiff_subset, fun τ => disjoint_left.2 fun i hi => (mem_sdiff.1 (hV1 τ hi)).2,
    fun x => mem_powerset.1 (hF1 (.inr x)), ?_, ?_, ?_⟩
  · intro τ τ' a ha a' ha' h
    by_contra hne
    exact hF2 (.inl τ) (.inl τ') (fun h => hne (Sum.inl.inj h)) ⟨a, ha, a', ha', h⟩
  · intro τ x a ha b hb r y g e hy h h'
    exact hF2 (.inl τ) (.inr x) (by simp) ⟨a, ha, b, hb, r, y, g, e, hy, h, h'⟩
  · intro x x' b hb r b' hb' r' y g e y' g' e' hy hy' h1 h2 h3
    by_contra hne
    exact hF2 (.inr x) (.inr x') (fun h => hne (Sum.inr.inj h))
      ⟨b, hb, r, b', hb', r', y, g, e, y', g', e', hy, hy', h1, h2, h3⟩

end FlipsK
