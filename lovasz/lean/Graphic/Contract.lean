import Graphic.Reduce

/-! Contracting the pairs `x, y` with `e_x - e_y` in `K`: some optimal subspace comes from a
partition of the points. -/

open Module

set_option linter.unusedSectionVars false

namespace Graphic

universe u
variable {𝕜 : Type*} [Field 𝕜] {V : Type u} [Fintype V] [DecidableEq V] {T : Type*}
  [Fintype T] [DecidableEq T]

local notation "ed" => edF 𝕜
local notation "Z" => ZF 𝕜
local notation "res" => resF 𝕜

section Push
variable {V' : Type u} [Fintype V'] [DecidableEq V']

/-- The linear map induced by a map of points. -/
noncomputable def pushF (𝕜 : Type*) [Field 𝕜] (f : V → V') : (V → 𝕜) →ₗ[𝕜] (V' → 𝕜) :=
  (LinearMap.lsum 𝕜 (fun _ : V => 𝕜) 𝕜) fun v => LinearMap.single 𝕜 (fun _ : V' => 𝕜) (f v)

local notation "push" => pushF 𝕜

lemma push_single (f : V → V') (v : V) : push f (Pi.single v 1) = Pi.single (f v) 1 := by
  unfold pushF
  rw [LinearMap.lsum_apply, LinearMap.sum_apply, Finset.sum_eq_single v]
  · simp
  · intro w _ hw; simp [Pi.single_eq_of_ne hw]
  · simp

lemma push_ed (f : V → V') (v w : V) : push f (ed v w) = ed (f v) (f w) := by
  unfold edF; rw [map_sub, push_single, push_single]

lemma basis_span {N : Submodule 𝕜 (V → 𝕜)} (h : ∀ v, (Pi.single v 1 : V → 𝕜) ∈ N) (m : V → 𝕜) :
    m ∈ N := by
  have : m = ∑ v, m v • (Pi.single v 1 : V → 𝕜) := by
    funext w; simp [Finset.sum_apply, Pi.single_apply]
  rw [this]
  exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (h v)

end Push

local notation "push" => pushF 𝕜

lemma comap_dim {V' : Type u} [Fintype V'] [DecidableEq V'] (π : (V → 𝕜) →ₗ[𝕜] (V' → 𝕜))
    (hπ : Function.Surjective π) (Y : Submodule 𝕜 (V' → 𝕜)) :
    finrank 𝕜 (Y.comap π) = finrank 𝕜 Y + finrank 𝕜 (LinearMap.ker π) := by
  have h := LinearMap.finrank_range_add_finrank_ker (π.domRestrict (Y.comap π))
  have hle : LinearMap.ker π ≤ Y.comap π := fun m hm => by
    show π m ∈ Y
    rw [LinearMap.mem_ker.1 hm]; exact Y.zero_mem
  have h1 : LinearMap.range (π.domRestrict (Y.comap π)) = Y := by
    rw [LinearMap.range_domRestrict, Submodule.map_comap_eq_of_surjective hπ]
  have h2 : LinearMap.ker (π.domRestrict (Y.comap π)) =
      (LinearMap.ker π).comap (Y.comap π).subtype := rfl
  rw [h1, h2, (Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at h
  exact h.symm

open Classical in
lemma push_surj (P : Setoid V) : Function.Surjective (push (Quotient.mk P)) := fun m =>
  ⟨push Quotient.out m, basis_span (N := LinearMap.eqLocus
    ((push (Quotient.mk P)).comp (push Quotient.out)) LinearMap.id) (fun v => by
      show push (Quotient.mk P) (push Quotient.out (Pi.single v 1)) = Pi.single v 1
      rw [push_single, push_single, Quotient.out_eq]) m⟩

open Classical in
lemma sub_mem_Z (P : Setoid V) (m : V → 𝕜) :
    m - push Quotient.out (push (Quotient.mk P) m) ∈ Z P := by
  have := basis_span (N := (Z P).comap (LinearMap.id - (push Quotient.out).comp (push (Quotient.mk P))))
    (fun v => by
      show Pi.single v 1 - push Quotient.out (push (Quotient.mk P) (Pi.single v 1)) ∈ Z P
      rw [push_single, push_single]
      exact ed_mem (P.symm (Quotient.mk_out v))) m
  exact this

open Classical in
lemma ker_push (P : Setoid V) : LinearMap.ker (push (Quotient.mk P)) = Z P := by
  apply le_antisymm
  · intro m hm
    have := sub_mem_Z P m
    rwa [LinearMap.mem_ker.1 hm, map_zero, sub_zero] at this
  · refine le_ofSub.1 fun v w hvw => ?_
    show push (Quotient.mk P) (ed v w) = 0
    rw [push_ed, show Quotient.mk P v = Quotient.mk P w from Quotient.sound hvw, ed_self]

/-- The rank of a partition: number of points minus number of classes. -/
lemma dim_Z (P : Setoid V) : finrank 𝕜 (Z P) + Nat.card (Quotient P) = Fintype.card V := by
  classical
  have h := LinearMap.finrank_range_add_finrank_ker (push (Quotient.mk P))
  rw [LinearMap.range_eq_top.2 (push_surj P), finrank_top, ker_push, finrank_fintype_fun_eq_card,
    finrank_fintype_fun_eq_card] at h
  rw [Nat.card_eq_fintype_card]; omega

/-- Some optimal subspace comes from a partition. -/
theorem exists_partition : ∀ (n : ℕ) (V : Type u) [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ (x y z : T → V) (ν : ℕ), (∀ (K : Submodule 𝕜 (V → 𝕜)) p, ν ≤ val x y z K p) →
    (∃ (K : Submodule 𝕜 (V → 𝕜)) (p : T → T), val x y z K p = ν) →
    ∃ (P : Setoid V) (q : T → T), val x y z (Z P) q = ν := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ hn x y z ν hlow hex
  -- an extremal pair
  let μ : Submodule 𝕜 (V → 𝕜) → (T → T) → ℕ := fun K p =>
    (Fintype.card T + 1) * finrank 𝕜 K + (Finset.univ.image p).card
  let B := (Fintype.card T + 1) * finrank 𝕜 (V → 𝕜) + Fintype.card T
  have hc : ∀ p : T → T, (Finset.univ.image p).card ≤ Fintype.card T := fun p => Finset.card_le_univ _
  have hμ : ∀ K p, μ K p ≤ B := fun K p =>
    Nat.add_le_add (Nat.mul_le_mul_left _ (Submodule.finrank_le K)) (hc p)
  have hP : ∃ m, ∃ K p, val x y z K p = ν ∧ μ K p + m = B := by
    obtain ⟨K, p, h⟩ := hex
    exact ⟨B - μ K p, K, p, h, Nat.add_sub_cancel' (hμ K p)⟩
  obtain ⟨K, p, hv, hm⟩ := Nat.find_spec hP
  have hmax : ∀ K' p', val x y z K' p' = ν → μ K' p' ≤ μ K p := by
    intro K' p' h'
    have h1 := Nat.find_min' hP ⟨K', p', h', Nat.add_sub_cancel' (hμ K' p')⟩
    have := hμ K' p'
    omega
  have hE : Ext x y z ν K p := by
    refine ⟨hlow, hv, fun K' p' h' => ?_, fun p' h' => ?_⟩
    · have h1 := hmax K' p' h'
      by_contra hlt
      have h2 : finrank 𝕜 K + 1 ≤ finrank 𝕜 K' := by omega
      have h3 := Nat.mul_le_mul_left (Fintype.card T + 1) h2
      have h4 := hc p
      simp only [μ] at h1
      rw [mul_add, mul_one] at h3
      omega
    · have h1 := hmax K p' h'
      simp only [μ] at h1
      omega
  by_cases hK : ∀ v w, v ≠ w → ed v w ∉ K
  · obtain ⟨q, hq⟩ := hE.zero hK
    exact ⟨⊥, q, by rw [Z_bot]; exact hq⟩
  -- contract
  push Not at hK
  obtain ⟨v₀, w₀, hne, hvw⟩ := hK
  let P₀ := ofSub K
  let f : V → Quotient P₀ := Quotient.mk P₀
  let s : Quotient P₀ → V := Quotient.out
  have hfs : ∀ w, f (s w) = w := Quotient.out_eq
  let π := push f
  let θ := push s
  have hsurj : Function.Surjective π := push_surj P₀
  have hdiff : ∀ m, m - θ (π m) ∈ Z P₀ := sub_mem_Z P₀
  have hker : LinearMap.ker π = Z P₀ := ker_push P₀
  have hcol : ∀ p c, (Z (col x y z p c)).map π = Z (col (f ∘ x) (f ∘ y) (f ∘ z) p c) := by
    intro p c
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap, Zcol_le]
      intro t ht
      have := Zcol_le.1 (le_refl (Z (col (f ∘ x) (f ∘ y) (f ∘ z) p c))) t ht
      exact ⟨by rw [Submodule.mem_comap, push_ed]; exact this.1,
        by rw [Submodule.mem_comap, push_ed]; exact this.2⟩
    · rw [Zcol_le]
      intro t ht
      have := Zcol_le.1 (le_refl (Z (col x y z p c))) t ht
      exact ⟨⟨_, this.1, push_ed _ _ _⟩, ⟨_, this.2, push_ed _ _ _⟩⟩
  have hval : ∀ (Y : Submodule 𝕜 (Quotient P₀ → 𝕜)) p, val x y z (Y.comap π) p =
      val (f ∘ x) (f ∘ y) (f ∘ z) Y p + finrank 𝕜 (Z P₀) := by
    intro Y p
    have h1 := comap_dim π hsurj Y
    rw [hker] at h1
    have h2 : ∀ c, rk (Y.comap π) (Z (col x y z p c)) =
        rk Y (Z (col (f ∘ x) (f ∘ y) (f ∘ z) p c)) := by
      intro c
      have h3 := comap_dim π hsurj (Y ⊔ Z (col (f ∘ x) (f ∘ y) (f ∘ z) p c))
      have h4 : (Y ⊔ Z (col (f ∘ x) (f ∘ y) (f ∘ z) p c)).comap π =
          Y.comap π ⊔ Z (col x y z p c) := by
        rw [← hcol]
        conv_lhs => rw [← Submodule.map_comap_eq_of_surjective hsurj Y, ← Submodule.map_sup,
          Submodule.comap_map_eq]
        refine sup_eq_left.2 (le_trans ?_ le_sup_left)
        intro m hm
        show π m ∈ Y
        rw [LinearMap.mem_ker.1 hm]; exact Y.zero_mem
      rw [h4, hker] at h3
      unfold rk; omega
    unfold val
    rw [h1, Finset.sum_congr rfl fun c _ => by rw [h2 c]]
    ring
  have hKP : Z P₀ ≤ K := le_ofSub.1 le_rfl
  have hKc : (K.map π).comap π = K := by
    rw [Submodule.comap_map_eq, hker, sup_eq_left.2 hKP]
  have hcard : Fintype.card (Quotient P₀) < n := by
    rw [← hn]; exact Fintype.card_lt_of_surjective_not_injective f Quotient.mk_surjective
      fun hi => hne (hi (Quotient.sound hvw))
  have h1 := hval (K.map π) p
  rw [hKc, hv] at h1
  obtain ⟨P', q, hq⟩ := ih _ hcard (Quotient P₀) rfl (f ∘ x) (f ∘ y) (f ∘ z)
    (ν - finrank 𝕜 (Z P₀)) (fun Y p => by
      have := hlow (Y.comap π) p
      rw [hval] at this; omega) ⟨K.map π, p, by omega⟩
  refine ⟨ofSub ((Z P').comap π), q, ?_⟩
  have h2 : Z (ofSub ((Z P').comap π)) = (Z P').comap π := by
    apply le_antisymm (le_ofSub.1 le_rfl)
    intro m hm
    have e : m = (m - θ (π m)) + θ (π m) := by abel
    rw [e]
    refine Submodule.add_mem _ ?_ ?_
    · refine Z_mono (le_ofSub.2 ?_) (hdiff m)
      rw [← hker]
      intro m hm
      show π m ∈ Z P'
      rw [LinearMap.mem_ker.1 hm]; exact Submodule.zero_mem _
    · have h3 : Z P' ≤ (Z (ofSub ((Z P').comap π))).comap θ := le_ofSub.1 fun a b hab => by
        show θ (ed a b) ∈ Z (ofSub ((Z P').comap π))
        rw [push_ed]
        refine ed_mem ?_
        show π (ed (s a) (s b)) ∈ Z P'
        rw [push_ed, hfs, hfs]; exact ed_mem hab
      exact h3 hm
  rw [h2, hval, hq]
  omega

end Graphic
