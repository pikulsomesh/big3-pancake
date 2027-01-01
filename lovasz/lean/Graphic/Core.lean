import Graphic.Zero
import Graphic.Family

/-! The counting bound: the colours that meet `K` can be merged. -/

open Module

set_option linter.unusedSectionVars false

namespace Graphic

universe u
variable {𝕜 : Type*} [Field 𝕜] {V : Type u} [Fintype V] [DecidableEq V] {C : Type*} [DecidableEq C]

local notation "ed" => edF 𝕜
local notation "Z" => ZF 𝕜
local notation "res" => resF 𝕜

/-- At most one class of `r` has more than one point. -/
def OneClass (r : Setoid V) : Prop := ∀ x y v w, x ≠ y → r x y → v ≠ w → r v w → r x v

/-- Every class of `r` that carries a vector of `M` carries at least three points of `M`. -/
def Wide (r : Setoid V) (M : Submodule 𝕜 (V → 𝕜)) : Prop :=
  ∀ v, (∃ m ∈ M, m v ≠ 0) → ∃ y z, y ≠ v ∧ z ≠ v ∧ y ≠ z ∧ r v y ∧ r v z ∧
    (∃ m ∈ M, m y ≠ 0) ∧ ∃ m ∈ M, m z ≠ 0

lemma res_one {r : Setoid V} (h : OneClass r) {x y : V} (hxy : x ≠ y) (hr : r x y) {m : V → 𝕜}
    (hm : m ∈ Z r) : res r x m = m := by
  have h1 : Z r ≤ LinearMap.eqLocus (res r x) LinearMap.id := le_ofSub.1 (by
    intro v w hvw
    show res r x (ed v w) = ed v w
    by_cases e : v = w
    · rw [e, ed_self, map_zero]
    · have := h x y v w hxy hr e hvw
      exact res_ed_in this (r.trans this hvw))
  exact h1 hm

variable (σ : C → Setoid V)

/-- The relation space is closed under restriction to classes of the join. -/
lemma nn_res (T : Finset C) (z : V) {m : V → 𝕜} (hm : m ∈ nn (fun c => Z (σ c)) T T) :
    res (T.sup σ) z m ∈ nn (fun c => Z (σ c)) T T := by
  have : nn (fun c => Z (σ c)) T T ≤ (nn (fun c => Z (σ c)) T T).comap (res (T.sup σ) z) := by
    refine Finset.sup_le fun a ha m hm => ?_
    refine Finset.le_sup (f := fun a => Z (σ a) ⊓ (T.erase a).sup fun c => Z (σ c)) ha ⟨?_, ?_⟩
    · exact res_mem (Finset.le_sup ha) z hm.1
    · have h2 := hm.2
      rw [SetLike.mem_coe, ← Z_finsup] at h2 ⊢
      exact res_mem (Finset.sup_mono (Finset.erase_subset _ _)) z h2
  exact this hm

/-- The last step: one colour `c` against a connected family `T`. -/
lemma last_step {K : Submodule 𝕜 (V → 𝕜)} (hK : ∀ x y, x ≠ y → ed x y ∉ K) {c : C} {T : Finset C}
    (hM : Z (σ c) ⊓ Z (T.sup σ) ≤ K) (hN : nn (fun c => Z (σ c)) T T ≤ K)
    (h0 : Z (σ c) ⊓ Z (T.sup σ) ≠ ⊥) (hw : Wide (σ c) (Z (σ c) ⊓ Z (T.sup σ)))
    {N : Submodule 𝕜 (V → 𝕜)} (h1 : nn (fun c => Z (σ c)) T T ≤ N)
    (h2 : Z (σ c) ⊓ Z (T.sup σ) ≤ N) :
    finrank 𝕜 (nn (fun c => Z (σ c)) T T) + 2 ≤ finrank 𝕜 N := by
  classical
  by_contra hlt
  obtain ⟨m, hm, x, y, hxy, hs, he⟩ := cycle' h0
  have hmN : m ∉ nn (fun c => Z (σ c)) T T := fun h => hK x y hxy (hN (he ▸ nn_res σ T x h))
  -- `N` is spanned by the relations and `m`
  have h3 : nn (fun c => Z (σ c)) T T ⊔ Submodule.span 𝕜 {m} = N := by
    refine Submodule.eq_of_le_of_finrank_le (_root_.sup_le h1 ?_) ?_
    · rw [Submodule.span_singleton_le_iff_mem]; exact h2 hm
    · have h4 : finrank 𝕜 (nn (fun c => Z (σ c)) T T) <
          finrank 𝕜 ↥(nn (fun c => Z (σ c)) T T ⊔ Submodule.span 𝕜 {m}) := by
        refine Submodule.finrank_lt_finrank_of_lt ⟨le_sup_left, fun h => hmN (h ?_)⟩
        exact (le_sup_right : Submodule.span 𝕜 {m} ≤ _) (Submodule.mem_span_singleton_self m)
      omega
  have h5 : ∀ n ∈ Z (σ c) ⊓ Z (T.sup σ), (∀ v, T.sup σ x v → n v = 0) →
      n ∈ nn (fun c => Z (σ c)) T T := by
    intro n hn hv
    have h6 := h2 hn
    rw [← h3] at h6
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 h6
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hq
    have h7 : res (T.sup σ) x (p + t • m) = 0 := by
      funext v
      by_cases h : T.sup σ x v
      · rw [res_in h]; exact hv v h
      · rw [res_out h]; rfl
    rw [map_add, map_smul, he] at h7
    by_cases ht : t = 0
    · rw [ht, zero_smul, add_zero]; exact hp
    · refine absurd (hN ?_) (hK x y hxy)
      have h8 : ed x y = (-t⁻¹) • res (T.sup σ) x p := by
        rw [eq_neg_of_add_eq_zero_left h7, smul_neg, neg_smul, neg_neg, smul_smul,
          inv_mul_cancel₀ ht, one_smul]
      rw [h8]
      exact Submodule.smul_mem _ _ (nn_res σ T x hp)
  -- a class of `σ c` and a class of the join share at most one point
  have h9 : ∀ v w, σ c v w → T.sup σ v w → v = w := fun v w h h' => by
    by_contra hne
    exact hK v w hne (hM ⟨ed_mem h, ed_mem h'⟩)
  let X := Finset.univ.filter fun v => (∃ n ∈ Z (σ c) ⊓ Z (T.sup σ), n v ≠ 0) ∧ ¬ T.sup σ x v
  have hX : ∀ v, v ∈ X ↔ (∃ n ∈ Z (σ c) ⊓ Z (T.sup σ), n v ≠ 0) ∧ ¬ T.sup σ x v := fun v => by
    simp [X]
  have hp : ∀ v, (∃ n ∈ Z (σ c) ⊓ Z (T.sup σ), n v ≠ 0) → ∃ w ∈ X, w ≠ v ∧ σ c v w := by
    intro v hv
    obtain ⟨y, z, hy, hz, hyz, ry, rz, sy, sz⟩ := hw v hv
    by_cases hxy' : T.sup σ x y
    · refine ⟨z, (hX z).2 ⟨sz, fun h => hyz ?_⟩, hz, rz⟩
      exact h9 y z ((σ c).trans ((σ c).symm ry) rz) ((T.sup σ).trans ((T.sup σ).symm hxy') h)
    · exact ⟨y, (hX y).2 ⟨sy, hxy'⟩, hy, ry⟩
  have hXne : X.Nonempty := by
    have : ∃ v, m v ≠ 0 := by
      by_contra h
      push Not at h
      exact hmN ((funext h : m = 0) ▸ Submodule.zero_mem _)
    obtain ⟨v, hv⟩ := this
    obtain ⟨w, hw, -⟩ := hp v ⟨m, hm, hv⟩
    exact ⟨w, hw⟩
  obtain ⟨n, hn, hnX, a, -, b, -, hab, -, hr⟩ := cycle (𝕜 := 𝕜) (σ c) (T.sup σ) hXne
    (fun v hv => hp v ((hX v).1 hv).1) (fun v hv => by
      obtain ⟨⟨n, hn, hnv⟩, hxv⟩ := (hX v).1 hv
      obtain ⟨w, hwv, hs, hnw⟩ := partner hn.2 hnv
      exact ⟨w, (hX w).2 ⟨⟨n, hn, hnw⟩, fun h => hxv ((T.sup σ).trans h ((T.sup σ).symm hs))⟩,
        hwv, hs⟩)
  have h10 := h5 n hn fun v hv => hnX v fun h => ((hX v).1 h).2 hv
  exact hK a b hab (hN (hr ▸ nn_res σ T a h10))

/-- The counting bound. -/
theorem core {K : Submodule 𝕜 (V → 𝕜)} (hK : ∀ x y, x ≠ y → ed x y ∉ K) :
    ∀ S : Finset C, (∀ c ∈ S, K ⊓ Z (σ c) ≠ ⊥) →
    (∀ c ∈ S, OneClass (σ c) ∨ (2 ≤ finrank 𝕜 ↥(K ⊓ Z (σ c)) ∧ Wide (σ c) (K ⊓ Z (σ c)))) →
    S.card + finrank 𝕜 (Z (S.sup σ)) + ∑ c ∈ S, finrank 𝕜 ↥(K ⊓ Z (σ c)) ≤
      2 * finrank 𝕜 ↥(S.sup fun c => K ⊓ Z (σ c)) + ∑ c ∈ S, finrank 𝕜 (Z (σ c)) := by
  classical
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
  intro h1 h2
  by_contra hf
  have hSne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl
    refine hf ?_
    rw [Finset.sup_empty, Z_bot]; simp
  set W : C → Submodule 𝕜 (V → 𝕜) := fun c => Z (σ c) with hW
  have IH : ∀ T, T ⊂ S → T.card + finrank 𝕜 (Z (T.sup σ)) + ∑ c ∈ T, finrank 𝕜 ↥(K ⊓ Z (σ c)) ≤
      2 * finrank 𝕜 ↥(T.sup fun c => K ⊓ Z (σ c)) + ∑ c ∈ T, finrank 𝕜 (Z (σ c)) :=
    fun T hT => ih T hT (fun c hc => h1 c (hT.1 hc)) fun c hc => h2 c (hT.1 hc)
  have zs : ∀ T : Finset C, Z (T.sup σ) = T.sup W := fun T => Z_finsup T σ
  rw [zs] at hf
  have IH := fun T hT => (zs T ▸ IH T hT)
  have hLU : ∀ T : Finset C, (T.sup fun c => K ⊓ Z (σ c)) ≤ T.sup W :=
    fun T => Finset.sup_mono_fun fun c _ => inf_le_right
  have hWc : ∀ c, finrank 𝕜 (W c) = finrank 𝕜 (Z (σ c)) := fun _ => rfl
  -- each colour of a smallest counterexample
  have step : ∀ c ∈ S, K ⊓ Z (σ c) = W c ⊓ (S.erase c).sup W ∧
      S.card + finrank 𝕜 ↥(S.sup W) + ∑ c ∈ S, finrank 𝕜 ↥(K ⊓ Z (σ c)) =
      2 * finrank 𝕜 ↥(S.sup fun c => K ⊓ Z (σ c)) + ∑ c ∈ S, finrank 𝕜 (Z (σ c)) + 1 := by
    intro c hc
    have i1 := IH _ (Finset.erase_ssubset hc)
    have e1 := dim_sup (W c) ((S.erase c).sup W)
    have e2 := dim_sup (K ⊓ Z (σ c)) ((S.erase c).sup fun c => K ⊓ Z (σ c))
    rw [← Finset.sup_insert, Finset.insert_erase hc] at e1
    rw [← Finset.sup_insert (f := fun c => K ⊓ Z (σ c)), Finset.insert_erase hc] at e2
    have e3 := Finset.sum_erase_add S (fun c => finrank 𝕜 ↥(K ⊓ Z (σ c))) hc
    have e4 := Finset.sum_erase_add S (fun c => finrank 𝕜 ↥(Z (σ c))) hc
    have e5 := Finset.card_erase_add_one hc
    have l1 : (K ⊓ Z (σ c)) ⊓ ((S.erase c).sup fun c => K ⊓ Z (σ c)) ≤ K ⊓ Z (σ c) := inf_le_left
    have l2 : (K ⊓ Z (σ c)) ⊓ ((S.erase c).sup fun c => K ⊓ Z (σ c)) ≤
        W c ⊓ (S.erase c).sup W := inf_le_inf inf_le_right (hLU _)
    have d1 := Submodule.finrank_mono l1
    have d2 := Submodule.finrank_mono l2
    have a1 := hWc c
    refine ⟨?_, by omega⟩
    rw [← Submodule.eq_of_le_of_finrank_le l1 (by omega),
      ← Submodule.eq_of_le_of_finrank_le l2 (by omega)]
  obtain ⟨c₀, hc₀⟩ := hSne
  have hfail := (step c₀ hc₀).2
  have hKS : (S.sup fun c => K ⊓ Z (σ c)) = nn W S S :=
    Finset.sup_congr rfl fun c hc => (step c hc).1
  have hNK : ∀ T ⊆ S, nn W T T ≤ K := fun T hT => (nn_mono hT hT).trans
    (hKS ▸ Finset.sup_le fun c _ => inf_le_left)
  have hdim := dim_nn (W := W) (Finset.Subset.refl S)
  have hs1 : ∑ c ∈ S, finrank 𝕜 ↥(K ⊓ Z (σ c)) =
      ∑ c ∈ S, finrank 𝕜 ↥(W c ⊓ (S.erase c).sup W) :=
    Finset.sum_congr rfl fun c hc => by rw [(step c hc).1]
  rw [← hKS, ← hs1] at hdim
  have hl : S.card = finrank 𝕜 ↥(S.sup fun c => K ⊓ Z (σ c)) + 1 := by
    have a1 : ∑ c ∈ S, finrank 𝕜 (W c) = ∑ c ∈ S, finrank 𝕜 (Z (σ c)) := rfl
    omega
  rw [hKS] at hl
  -- no colour has only one class
  have h3 : ∀ c ∈ S, 2 ≤ finrank 𝕜 ↥(K ⊓ Z (σ c)) ∧ Wide (σ c) (K ⊓ Z (σ c)) := by
    intro c hc
    refine (h2 c hc).resolve_left fun h => ?_
    have e := (step c hc).1
    have h4 := h1 c hc
    rw [e, ← zs, inf_comm] at h4
    obtain ⟨m, hm, x, y, hxy, hr, he⟩ := cycle' h4
    rw [res_one h hxy hr hm.2] at he
    have : m ∈ K ⊓ Z (σ c) := by rw [e, ← zs, inf_comm]; exact hm
    exact hK x y hxy (he ▸ this.1)
  have hq : ∀ T ⊆ S, ∀ R ⊆ S, T.sup W ⊓ R.sup W ≠ ⊥ → ¬ T.sup W ⊓ R.sup W ≤ nn W T T := by
    intro T hT R _ hne
    rw [← zs, ← zs, inf_comm] at hne ⊢
    exact not_le hne (fun z m hm => nn_res σ T z hm) fun x y hxy h => hK x y hxy (hNK T hT h)
  -- the family is connected
  have hconn : Conn W S := by
    intro P hP hPne hPS h0
    have i1 := IH P ⟨hP, fun h => hPS (Finset.Subset.antisymm hP h)⟩
    have i2 := IH (S \ P) ⟨Finset.sdiff_subset, fun h => by
      obtain ⟨p, hp⟩ := hPne
      exact (Finset.mem_sdiff.1 (h (hP hp))).2 hp⟩
    have e1 := dim_sup (P.sup W) ((S \ P).sup W)
    have e2 := dim_sup (P.sup fun c => K ⊓ Z (σ c)) ((S \ P).sup fun c => K ⊓ Z (σ c))
    rw [← sup_split hP] at e1 e2
    rw [h0, finrank_bot] at e1
    have e6 : (P.sup fun c => K ⊓ Z (σ c)) ⊓ ((S \ P).sup fun c => K ⊓ Z (σ c)) = ⊥ :=
      le_bot_iff.1 (h0 ▸ inf_le_inf (hLU P) (hLU (S \ P)))
    rw [e6, finrank_bot] at e2
    have e3 := Finset.sum_sdiff (f := fun c => finrank 𝕜 ↥(K ⊓ Z (σ c))) hP
    have e4 := Finset.sum_sdiff (f := fun c => finrank 𝕜 ↥(Z (σ c))) hP
    have e5 := Finset.card_sdiff_add_card_eq_card hP
    omega
  have hS2 : 2 ≤ S.card := by
    by_contra hlt
    have := (h3 c₀ hc₀).1
    have h4 : K ⊓ Z (σ c₀) ≤ nn W S S := hKS ▸ Finset.le_sup (f := fun c => K ⊓ Z (σ c)) hc₀
    have := Submodule.finrank_mono h4
    omega
  obtain ⟨T₁, hs, hne, hnT, hc, hi, h0⟩ := peel hconn hS2
  have hR : (S \ T₁).Nonempty := by
    rw [Finset.sdiff_nonempty]; exact fun h => hnT (Finset.Subset.antisymm hs h)
  have c1 := dim_conn hq T₁ hs hc
  have c3 : finrank 𝕜 (nn W T₁ T₁) < finrank 𝕜 (nn W T₁ S) :=
    Submodule.finrank_lt_finrank_of_lt ⟨nn_mono Finset.Subset.rfl hs, fun h =>
      hq T₁ hs (S \ T₁) Finset.sdiff_subset hi ((inf_le_nn hs).trans h)⟩
  obtain ⟨c4, c4'⟩ := count hs hR h0
  have c5 : 1 ≤ finrank 𝕜 ↥(T₁.sup W ⊓ (S \ T₁).sup W) := Submodule.one_le_finrank_iff.2 hi
  have c6 := Finset.card_sdiff_add_card_eq_card hs
  have c7 := Finset.card_pos.2 hR
  by_cases h1R : (S \ T₁).card = 1
  · obtain ⟨c, hcR⟩ := Finset.card_eq_one.1 h1R
    have hcS : c ∈ S := (Finset.mem_sdiff.1 (hcR ▸ Finset.mem_singleton_self c : c ∈ S \ T₁)).1
    have hT₁ : S.erase c = T₁ := by
      rw [Finset.erase_eq, ← hcR, Finset.sdiff_sdiff_eq_self hs]
    have e := (step c hcS).1
    rw [hT₁, ← zs] at e
    have h5 := h3 c hcS
    have h6 := h1 c hcS
    rw [e] at h5 h6
    have h7 : finrank 𝕜 (nn W T₁ T₁) + 2 ≤ finrank 𝕜 (nn W T₁ S) := last_step σ hK (N := nn W T₁ S) (e ▸ inf_le_left) (hNK T₁ hs) h6 h5.2
      (nn_mono Finset.Subset.rfl hs) (by
        have := inf_le_nn (W := W) hs
        rw [hcR, Finset.sup_singleton, ← zs, inf_comm] at this
        exact this)
    rw [h1R] at c4 c6
    omega
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ (S \ T₁).card by omega)
    by_cases h8 : nn W (S \ T₁) (S \ T₁) = ⊥
    · obtain ⟨d, hd⟩ := hR
      have h9 := c4' d hd
      have hdS := (Finset.mem_sdiff.1 hd).1
      have h10 : W d ⊓ ((S \ T₁).erase d).sup W = ⊥ := le_bot_iff.1 (h8 ▸
        Finset.le_sup (f := fun a => W a ⊓ ((S \ T₁).erase a).sup W) hd)
      rw [h10, finrank_bot, ← (step d hdS).1] at h9
      have h11 := (h3 d hdS).1
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show 2 ≤ finrank 𝕜 ↥(T₁.sup W ⊓ (S \ T₁).sup W) by omega)
      rw [hk, hj] at c4
      have : (2 + k) * (2 + j) = 4 + 2 * k + 2 * j + k * j := by ring
      rw [this] at c4
      omega
    · have h9 : 1 ≤ finrank 𝕜 (nn W (S \ T₁) (S \ T₁)) := Submodule.one_le_finrank_iff.2 h8
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le c5
      rw [hk, hj] at c4
      have : (2 + k) * (1 + j) = 2 + k + 2 * j + k * j := by ring
      rw [this] at c4
      omega

end Graphic
