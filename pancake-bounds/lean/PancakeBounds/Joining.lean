import PancakeBounds.JoinEnds

/-!
# Joining two plans: `Batching → Joining`

Lemma 3 of Qin, Sun and Wang (arXiv 2612.29200, Section 5), derived from their Proposition 9 (`Batching`),
which is a hypothesis here. The 4/3 bound itself is not proved in this file.
-/

namespace Pancake.FT
open Pancake.Rows Finset

/-- **One side**, with all constants chosen. -/
theorem side_eps (hBat : Batching) (B : ℕ) (hB : 0 < B) (ε : ℚ) (hε : 0 < ε) : ∃ g : ℕ, 0 < g ∧ ∀ M : ℕ, ∃ n₀ : ℕ,
    ∀ (α : Type) [Fintype α] [DecidableEq α], n₀ ≤ Fintype.card α →
    ∀ (G F Λ J : Links α) (𝓡 : Finset (Row α)) (cl : Row α → ℕ), Sched G 𝓡 cl B M → F ⊆ G →
      (∀ r ∈ 𝓡, ∀ l ∈ F, l ∉ cuts r) → G ⊆ Λ → (∀ r ∈ 𝓡, ∀ l ∈ contacts r, l ∈ Λ) → Matching J →
      Far Λ J g → (∀ a, {x | Adj (Λ ∪ J) a x}.ncard ≤ 6) →
      (∀ l ∈ J, ∃ r r', Follow 𝓡 cl J r r' ∧ OutIn r r' l) → 𝓡.card ≤ Fintype.card α →
      ∃ (T T' : Stack α) (m : ℕ), Full T ∧ Full T' ∧ SReach m T T' ∧
        (((F ∪ {l | ∃ r ∈ 𝓡, l ∈ cuts r}) \ links T).ncard : ℚ) ≤ ε * Fintype.card α ∧
        (((F ∪ {l | ∃ r ∈ 𝓡, l ∈ contacts r} ∪ J) \ links T').ncard : ℚ) ≤ ε * Fintype.card α ∧
        (m : ℚ) ≤ ∑ r ∈ 𝓡, (r.length : ℚ) + ε * Fintype.card α := by
  obtain ⟨b, hb⟩ := exists_nat_gt (8 / ε)
  have hb0 : 0 < b := by
    have : (0 : ℚ) < b := lt_trans (by positivity) hb
    exact_mod_cast this
  set R := b * B with hR
  have hR0 : 0 < R := Nat.mul_pos hb0 hB
  have hRq : (0 : ℚ) < R := by exact_mod_cast hR0
  set η : ℚ := ε / (8 * (R + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (128 * R / (η * ε))
  have hm0 : (0 : ℚ) < m := lt_trans (by positivity) hm
  set g := 2 * (2 * R * m) + 4 * R with hg
  refine ⟨g, by omega, fun M => ?_⟩
  obtain ⟨n₁, hn₁⟩ := hBat (M * (2 * R * (6 + 1) ^ (2 * R * m) + 1)) R ε hε
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt (2 / η)
  refine ⟨max n₁ n₂, ?_⟩
  intro α _ _ hα G F Λ J 𝓡 cl hS hF hFc hGΛ hcΛ hJM hfar hdeg hJ h𝓡
  have hα1 : n₁ ≤ Fintype.card α := (le_max_left _ _).trans hα
  have hα2 : (n₂ : ℚ) ≤ Fintype.card α := by exact_mod_cast (le_max_right _ _).trans hα
  obtain ⟨𝓑, Br, κ, hBl⟩ := exists_blocks hS hGΛ hcΛ hJM hfar hb0 (by omega)
  have S : Setup G F Λ J 𝓡 cl B M b g 𝓑 Br κ :=
    ⟨hS, hBl, hF, hFc, hGΛ, hcΛ, hJM, hfar, by omega, hB, hb0⟩
  set N : ℚ := (Fintype.card α : ℚ) with hN
  have hN0 : 0 < N := lt_of_lt_of_le (lt_trans (by positivity) hn₂) hα2
  set t := ⌊η * N⌋₊ with ht
  have ht1 : (t : ℚ) ≤ η * N := Nat.floor_le (by positivity)
  have ht2 : η * N / 2 ≤ t := by
    have h1 : η * N < t + 1 := Nat.lt_floor_add_one _
    have h2 : 2 < η * N := by
      have := hn₂.trans_le hα2
      rw [div_lt_iff₀ hη0] at this; linarith
    linarith
  obtain ⟨G', C, miss, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := S.classes m t 6 hdeg le_rfl hJ
  have hG' : Matching G' := .of_real h2
  obtain ⟨T, T', k, k1, k2, k3, k4, k5⟩ := hn₁ α hα1 G' C h2 h3.le h4 h5 h6 h7
  -- the losses
  have hmiss : (miss : ℚ) * R ≤ ε * N / 8 := by
    have a1 : (miss : ℚ) * (t * m) ≤ 8 * N ^ 2 := by
      have : (0 : ℚ) ≤ miss * (2 * N) := by positivity
      nlinarith
    have a2 : (miss : ℚ) * (η * N / 2 * m) ≤ 8 * N ^ 2 :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht2 hm0.le) (by positivity)).trans a1
    have a3 : (miss : ℚ) * (η * m) ≤ 16 * N := by
      have : (miss : ℚ) * (η * m) * N ≤ 16 * N * N := by nlinarith
      exact le_of_mul_le_mul_right this hN0
    rw [div_lt_iff₀ (by positivity)] at hm
    have a4 : (miss : ℚ) * (128 * R) ≤ miss * (m * (η * ε)) :=
      mul_le_mul_of_nonneg_left hm.le (by positivity)
    have a5 : (miss : ℚ) * (η * m) * ε ≤ 16 * N * ε := mul_le_mul_of_nonneg_right a3 hε.le
    nlinarith
  have htR : (t : ℚ) + t * R ≤ ε * N / 8 := by
    have : (t : ℚ) * (R + 1) ≤ η * N * (R + 1) := mul_le_mul_of_nonneg_right ht1 (by positivity)
    have e : η * N * (R + 1) = ε * N / 8 := by rw [hη]; field_simp
    linarith
  have hBr : (Br.card : ℚ) ≤ ε * N / 4 := by
    have a1 : (b : ℚ) * Br.card ≤ 2 * N := by
      have a2 : (b : ℚ) * Br.card ≤ 2 * 𝓡.card := by exact_mod_cast hBl.few
      have a3 : (𝓡.card : ℚ) ≤ N := by rw [hN]; exact_mod_cast h𝓡
      linarith
    rw [div_lt_iff₀ hε] at hb
    have a2 : 8 * (Br.card : ℚ) ≤ b * ε * Br.card := mul_le_mul_of_nonneg_right hb.le (by positivity)
    have a3 : ε * ((b : ℚ) * Br.card) ≤ ε * (2 * N) := mul_le_mul_of_nonneg_left a1 hε.le
    nlinarith
  have hεN : 0 ≤ ε * N := by positivity
  have mono : ∀ {A X Y : Links α}, X ⊆ Y → (A \ Y).ncard ≤ (A \ X).ncard := fun h =>
    Set.ncard_le_ncard (Set.sdiff_subset_sdiff_right h) (Set.toFinite _)
  refine ⟨T, T', k, k1, k1.of_perm k4.reach.perm, k4, ?_, ?_, ?_⟩
  · have a1 : (((F ∪ {l | ∃ r ∈ 𝓡, l ∈ cuts r}) \ links T).ncard : ℚ) ≤ t + (t + miss) * R := by
      exact_mod_cast (mono k2).trans h8
    nlinarith
  · have a1 : (((F ∪ {l | ∃ r ∈ 𝓡, l ∈ contacts r} ∪ J) \ links T').ncard : ℚ) ≤
        t + (t + miss) * R + Br.card := by exact_mod_cast (mono k3).trans h9
    nlinarith
  · have a1 : (C.flatten.flatten.length : ℚ) ≤ ∑ r ∈ 𝓡, (r.length : ℚ) := by exact_mod_cast h10
    linarith

variable {α : Type}

theorem mem_filter' {β : Type*} {p : β → Prop} {inst : DecidablePred p} {s : Finset β} {x : β}
    (h : x ∈ @Finset.filter β p inst s) : x ∈ s ∧ p x := Finset.mem_filter.1 h

theorem close_of_val {j B : ℕ} {x y : ZMod (j + 1)} (h1 : x.val < y.val + B) (h2 : y.val < x.val + B) :
    Close B x y := by
  rcases le_total x.val y.val with h | h
  · refine ⟨y.val - x.val, by omega, Or.inl ?_⟩
    rw [Nat.cast_sub h, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
  · refine ⟨x.val - y.val, by omega, Or.inr ?_⟩
    rw [Nat.cast_sub h, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring

/-- the lengths of separate rows add up to the number of their cuts -/
theorem sum_length [Fintype α] {G F : Links α} {𝓡 : Finset (Row α)} (hS : Sep G {r | r ∈ 𝓡}) (hF : F ⊆ G)
    (hFc : ∀ r ∈ 𝓡, ∀ l ∈ F, l ∉ cuts r) : ∑ r ∈ 𝓡, r.length + F.ncard ≤ G.ncard := by
  classical
  let A : Finset (Sym2 (End α)) := 𝓡.biUnion fun r => (r.map cut).toFinset
  have h1 : A.card = ∑ r ∈ 𝓡, r.length := by
    rw [card_biUnion]
    · refine sum_congr rfl fun r hr => ?_
      rw [List.toFinset_card_of_nodup (hS.nd r hr), List.length_map]
    · intro r hr r' hr' hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro l hl hl'
      rw [List.mem_toFinset, List.mem_map] at hl hl'
      obtain ⟨v, hv, rfl⟩ := hl
      obtain ⟨v', hv', e⟩ := hl'
      exact hne (hS.uniq r hr r' hr' v hv v' hv' e.symm)
  have hA : ∀ l ∈ A, ∃ r ∈ 𝓡, l ∈ cuts r := by
    intro l hl
    obtain ⟨r, hr, hl⟩ := mem_biUnion.1 hl
    rw [List.mem_toFinset, List.mem_map] at hl
    obtain ⟨v, hv, rfl⟩ := hl
    exact ⟨r, hr, cut_mem hv⟩
  rw [← h1, ← Set.ncard_coe_finset, ← Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _)]
  · refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro l (hl | hl)
    · obtain ⟨r, hr, hl⟩ := hA l hl; exact hS.sub r hr hl
    · exact hF hl
  · rw [Set.disjoint_left]
    intro l hl hl'
    obtain ⟨r, hr, hl⟩ := hA l hl
    exact hFc r hr l hl' hl

theorem card_le_sum_length {𝓡 : Finset (Row α)} (h : ∀ r ∈ 𝓡, r ≠ []) : 𝓡.card ≤ ∑ r ∈ 𝓡, r.length := by
  rw [card_eq_sum_ones]
  exact sum_le_sum fun r hr => List.length_pos_iff.2 (h r hr)

theorem flatMap_contacts_length (o : List (Row α)) : (o.flatMap contacts).length ≤ o.flatten.length := by
  induction o with
  | nil => simp
  | cons r o ih =>
    have := contacts_length r
    simp only [List.flatMap_cons, List.flatten_cons, List.length_append]; omega

/-- **One plan on the clock.** All that is needed from a plan, for any start times `s`. -/
theorem side_data [Fintype α] [DecidableEq α] {P : Stack α} {G F E : Links α} {ops : List (List (Row α))}
    {B D : ℕ} (hP : Full P) (hGP : G ⊆ links P) (h : IsPlan G F E ops) (hfl : Flexible G ops B D) :
    ∃ (Ain Aout : Finset (End α)) (op k : End α → ℕ) (K : ℕ → ℕ → Prop) (I : Finset ℕ),
      Ends G F E ops Ain Aout op k ∧ (∀ i j, K i j → K j i) ∧
      (∀ i, ∀ N ⊆ I, (∀ j ∈ N, K i j) → N.card ≤ D) ∧ I.card ≤ Fintype.card α ∧
      (∀ e, e ∈ Ain ∨ e ∈ Aout → op e ∈ I) ∧
      ∀ (j : ℕ) (s : ℕ → ZMod (j + 1)), ∃ (𝓡 : Finset (Row α)) (cl : Row α → ℕ),
        Sched G 𝓡 cl B (j + 1) ∧ (∀ r ∈ 𝓡, r ∈ ops.flatten) ∧
        (∀ e, e ∈ Ain ∨ e ∈ Aout → op e ∉ badOps B K I s → ∃ r ∈ 𝓡, cl r = (s (op e) + (k e : ZMod (j + 1))).val ∧
          (e ∈ Ain → ∃ v, r.head? = some v ∧ e = v.1) ∧ (e ∈ Aout → ∃ v, r.getLast? = some v ∧ e = v.2)) ∧
        (G \ (F ∪ {l | ∃ r ∈ 𝓡, l ∈ cuts r})).ncard ≤ B * (badOps B K I s).card ∧
        (E \ {l | ∃ r ∈ 𝓡, l ∈ contacts r}).ncard ≤ B * (badOps B K I s).card := by
  classical
  have hG : ∃ T, Full T ∧ Realizes T G := ⟨P, hP, hGP⟩
  obtain ⟨Ain, Aout, op, k, hE⟩ := plan_ends hG h
  obtain ⟨K₀, hK₀, hK₁⟩ := hfl.conflict
  have hS := plan_sep h
  let K₂ : Fin ops.length → Fin ops.length → Prop := fun i j => K₀ i j ∧ K₀ j i
  let K : ℕ → ℕ → Prop := fun i j => ∃ (hi : i < ops.length) (hj : j < ops.length), K₂ ⟨i, hi⟩ ⟨j, hj⟩
  let I : Finset ℕ := (range ops.length).filter fun i => ∃ hi : i < ops.length, ops[i] ≠ []
  have hI : ∀ i, i ∈ I ↔ ∃ hi : i < ops.length, ops[i] ≠ [] := by
    intro i; simp only [I, mem_filter, mem_range]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have rowI : ∀ {i : Fin ops.length} {r}, r ∈ ops[i] → (i : ℕ) ∈ I := fun {i r} hr =>
    (hI _).2 ⟨i.2, List.ne_nil_of_mem hr⟩
  have hlen : ∀ i : Fin ops.length, ops[i].length ≤ B := fun i =>
    (length_le_flatten fun r hr => h.nonempty r (List.mem_flatten.2 ⟨_, List.getElem_mem i.2, hr⟩)).trans
      (hfl.size _ (List.getElem_mem i.2))
  refine ⟨Ain, Aout, op, k, K, I, hE, ?_, ?_, ?_, ?_, ?_⟩
  · rintro i j ⟨hi, hj, h1, h2⟩; exact ⟨hj, hi, h2, h1⟩
  · intro i N hNI hNK
    by_cases hi : i < ops.length
    · have h1 := hK₀ ⟨i, hi⟩
      refine le_trans ?_ h1
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
      rw [← card_map Fin.valEmbedding]
      refine card_le_card fun j hj => ?_
      obtain ⟨hi', hj', h2, -⟩ := hNK j hj
      exact mem_map.2 ⟨⟨j, hj'⟩, by simpa using h2, rfl⟩
    · rw [Finset.eq_empty_of_forall_notMem (s := N) fun j hj => by
        obtain ⟨hi', -⟩ := hNK j hj; exact hi hi']
      simp
  · -- every nonempty operation has a row of its own
    have h1 : ∀ i ∈ I, ∃ r, ∃ hi : i < ops.length, r ∈ ops[i] := by
      intro i hi
      obtain ⟨hi, h2⟩ := (hI i).1 hi
      obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ h2
      exact ⟨r, hi, hr⟩
    choose! f hf using h1
    have h2 : I.card ≤ ops.flatten.toFinset.card := by
      refine card_le_card_of_injOn f ?_ ?_
      · intro i hi
        obtain ⟨hi', hr⟩ := hf i hi
        simp only [List.coe_toFinset, Set.mem_ofPred_eq]
        exact List.mem_flatten.2 ⟨_, List.getElem_mem hi', hr⟩
      · intro i hi j hj hij
        obtain ⟨hi', hr⟩ := hf i hi
        obtain ⟨hj', hr'⟩ := hf j hj
        obtain ⟨m, hm⟩ := exists_rowAt (i := ⟨i, hi'⟩) hr
        obtain ⟨m', hm'⟩ := exists_rowAt (i := ⟨j, hj'⟩) hr'
        obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (h.nonempty _ (mem_ops.2 ⟨_, _, hm⟩))
        have hij : f i = f j := hij
        have := (rowAt_unique h.once hm hm' hv (hij ▸ hv) rfl).1
        exact congrArg Fin.val this
    have h3 : ops.flatten.toFinset.card ≤ ∑ r ∈ ops.flatten.toFinset, r.length :=
      card_le_sum_length fun r hr => h.nonempty r (by simpa using hr)
    have h4 := sum_length (𝓡 := ops.flatten.toFinset) (F := ∅)
      (hS.mono fun r hr => by simpa using hr) (Set.empty_subset _) (by simp)
    have h5 := (Set.ncard_le_ncard hGP (Set.toFinite _)).trans (links_card hP)
    omega
  · intro e he
    obtain ⟨i, r, h1, h2, -⟩ := hE.row e he
    rw [h2]; exact rowI h1.mem
  · intro j s
    let kept : Set (Fin ops.length) := {i | (i : ℕ) ∈ I ∧ (i : ℕ) ∉ badOps B K I s}
    obtain ⟨𝓡, cl, h1, h2, h3⟩ := plan_sched hG h hfl.size hfl.order K₂ (by
        rintro S i i' hS hi hi' hne ⟨r, hr, r', hr', hm⟩
        exact ⟨hK₁ S i i' hS hi hi' hne ⟨r, hr, r', hr', hm⟩,
          hK₁ S i' i hS hi' hi hne.symm ⟨r', hr', r, hr, hm.symm'⟩⟩)
      (fun i => (s i).val) kept (j + 1) (by
        rintro i ⟨hi, hb⟩
        by_contra hcon
        exact hb (badOps_mem.2 ⟨hi, Or.inl (by omega)⟩)) (by
        rintro i ⟨hi, hb⟩ i' ⟨hi', hb'⟩ hne hk ⟨a1, a2⟩
        refine hb (badOps_mem.2 ⟨hi, Or.inr ⟨i', hi', fun e => hne (Fin.ext e.symm), ⟨i.2, i'.2, hk⟩, ?_⟩⟩)
        exact close_of_val a1 a2)
    have hrow𝓡 : ∀ r ∈ ops.flatten, r ∈ 𝓡 ∨ ∃ i ∈ badOps B K I s, ∃ hi : i < ops.length, r ∈ ops[i] := by
      intro r hr
      obtain ⟨i, m, hm⟩ := mem_ops.1 hr
      by_cases hb : (i : ℕ) ∈ badOps B K I s
      · exact Or.inr ⟨i, hb, i.2, hm.mem⟩
      · exact Or.inl ((h2 r).2 ⟨i, ⟨rowI hm.mem, hb⟩, hm.mem⟩)
    have hcount : ∀ (f : List (Row α) → List (Sym2 (End α))), (∀ o ∈ ops, (f o).length ≤ B) → ∀ A : Links α,
        (∀ l ∈ A, ∃ i ∈ badOps B K I s, ∃ hi : i < ops.length, l ∈ f ops[i]) →
        A.ncard ≤ B * (badOps B K I s).card := by
      intro f hf A hA
      let g : ℕ → Finset (Sym2 (End α)) := fun i => if hi : i < ops.length then (f ops[i]).toFinset else ∅
      have h4 : A ⊆ (((badOps B K I s).biUnion g : Finset (Sym2 (End α))) : Set _) := by
        intro l hl
        obtain ⟨i, hi, hi', h5⟩ := hA l hl
        refine mem_coe.2 (mem_biUnion.2 ⟨i, hi, ?_⟩)
        simp only [g, dite_eq_left hi', List.mem_toFinset]; exact h5
      refine (Set.ncard_le_ncard h4 (Finset.finite_toSet _)).trans ?_
      rw [Set.ncard_coe_finset, mul_comm]
      refine card_biUnion_le_card_mul _ _ _ fun i _ => ?_
      simp only [g]
      split_ifs with hi
      · exact (List.toFinset_card_le _).trans (hf _ (List.getElem_mem hi))
      · simp
    refine ⟨𝓡, cl, h1, ?_, ?_, ?_, ?_⟩
    · intro r hr
      obtain ⟨i, -, hr⟩ := (h2 r).1 hr
      exact List.mem_flatten.2 ⟨_, List.getElem_mem i.2, hr⟩
    · intro e he hb
      obtain ⟨i, r, a1, a2, a3, a4⟩ := hE.row e he
      have hkept : i ∈ kept := ⟨rowI a1.mem, by rw [← a2]; exact hb⟩
      refine ⟨r, (h2 r).2 ⟨i, hkept, a1.mem⟩, ?_, a3, a4⟩
      rw [h3 i hkept _ r a1, a2]
      have h5 : (s i).val + B ≤ j + 1 := by
        by_contra hcon
        exact hkept.2 (badOps_mem.2 ⟨hkept.1, Or.inl (by omega)⟩)
      have h6 := a1.lt
      have h7 := hlen i
      rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]
    · refine hcount (fun o => o.flatten.map cut) (fun o ho => by
        rw [List.length_map]; exact hfl.size o ho) _ ?_
      rintro l ⟨hl, hl'⟩
      obtain ⟨v, hv, rfl⟩ := (h.all l).1 ⟨hl, fun h => hl' (Or.inl h)⟩
      obtain ⟨r, hr, hv⟩ := List.mem_flatten.1 hv
      rcases hrow𝓡 r hr with h4 | ⟨i, hi, hi', h4⟩
      · exact absurd (Or.inr ⟨r, h4, cut_mem hv⟩) hl'
      · exact ⟨i, hi, hi', List.mem_map.2 ⟨v, List.mem_flatten.2 ⟨r, h4, hv⟩, rfl⟩⟩
    · refine hcount (fun o => o.flatMap contacts)
        (fun o ho => (flatMap_contacts_length o).trans (hfl.size o ho)) _ ?_
      rintro l ⟨hl, hl'⟩
      obtain ⟨r, hr, hv⟩ := (h.contacts l).1 hl
      rcases hrow𝓡 r hr with h4 | ⟨i, hi, hi', h4⟩
      · exact absurd ⟨r, h4, hv⟩ hl'
      · exact ⟨i, hi, hi', List.mem_flatMap.2 ⟨r, h4, hv⟩⟩

/-- the signs of the ends that are free on both sides nearly cancel -/
theorem sig_sum [DecidableEq α] {Ain Aout E₀ : Finset (End α)} (hd : Disjoint Ain Aout)
    (hc : Ain.card = Aout.card) (hE : E₀ ⊆ Ain ∪ Aout) {w : ℕ} (hw : ((Ain ∪ Aout) \ E₀).card ≤ w) :
    |∑ e ∈ E₀, sig (decide (e ∈ Aout))| ≤ w := by
  have h1 : ∑ e ∈ Ain ∪ Aout, sig (decide (e ∈ Aout)) = 0 := by
    rw [sum_union hd]
    have a1 : ∑ e ∈ Ain, sig (decide (e ∈ Aout)) = -(Ain.card : ℚ) := by
      rw [sum_congr rfl fun e he => by
        rw [show sig (decide (e ∈ Aout)) = -1 by simp [sig, Finset.disjoint_left.1 hd he]]]
      simp
    have a2 : ∑ e ∈ Aout, sig (decide (e ∈ Aout)) = (Aout.card : ℚ) := by
      rw [sum_congr rfl fun e he => by rw [show sig (decide (e ∈ Aout)) = 1 by simp [sig, he]]]
      simp
    rw [a1, a2, hc]; ring
  rw [← sum_sdiff hE] at h1
  have h2 : |∑ e ∈ (Ain ∪ Aout) \ E₀, sig (decide (e ∈ Aout))| ≤ w := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_sig, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hw
  rw [show ∑ e ∈ E₀, sig (decide (e ∈ Aout)) = -∑ e ∈ (Ain ∪ Aout) \ E₀, sig (decide (e ∈ Aout)) by linarith,
    abs_neg]
  exact h2

/-- the sums of the kept ends in all cells -/
theorem cell_sums {κ Z : Type} [Fintype κ] [DecidableEq κ] [DecidableEq Z] (E₀ Z₀ : Finset Z) (hZ : Z₀ ⊆ E₀)
    (cell : Z → κ) (sg : Z → Bool) :
    ((∑ c, (((Z₀.filter fun e => cell e = c ∧ sg e = true).card : ℤ) -
      (Z₀.filter fun e => cell e = c ∧ sg e = false).card).natAbs : ℕ) : ℚ) ≤
      ∑ c, |∑ e ∈ E₀.filter (fun e => cell e = c), sig (sg e)| + (E₀ \ Z₀).card := by
  have h1 : ∀ c, ((((Z₀.filter fun e => cell e = c ∧ sg e = true).card : ℤ) -
      (Z₀.filter fun e => cell e = c ∧ sg e = false).card).natAbs : ℚ) ≤
      |∑ e ∈ E₀.filter (fun e => cell e = c), sig (sg e)| + ((E₀ \ Z₀).filter fun e => cell e = c).card := by
    intro c
    have a1 : (((((Z₀.filter fun e => cell e = c ∧ sg e = true).card : ℤ) -
        (Z₀.filter fun e => cell e = c ∧ sg e = false).card).natAbs : ℕ) : ℚ) =
        |∑ e ∈ Z₀.filter (fun e => cell e = c), sig (sg e)| := by
      have a2 : ∑ e ∈ Z₀.filter (fun e => cell e = c), sig (sg e) =
          ((Z₀.filter fun e => cell e = c ∧ sg e = true).card : ℚ) -
          (Z₀.filter fun e => cell e = c ∧ sg e = false).card := by
        rw [← filter_filter, ← filter_filter, card_filter, card_filter]
        push_cast
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun e _ => ?_
        cases sg e <;> simp [sig]
      rw [a2, Nat.cast_natAbs]; push_cast; rfl
    rw [a1]
    have a3 : ∑ e ∈ E₀.filter (fun e => cell e = c), sig (sg e) =
        ∑ e ∈ Z₀.filter (fun e => cell e = c), sig (sg e) +
        ∑ e ∈ (E₀ \ Z₀).filter (fun e => cell e = c), sig (sg e) := by
      rw [← sum_union (disjoint_filter_filter disjoint_sdiff), ← filter_union, union_sdiff_of_subset hZ]
    have a4 : |∑ e ∈ (E₀ \ Z₀).filter (fun e => cell e = c), sig (sg e)| ≤
        ((E₀ \ Z₀).filter fun e => cell e = c).card := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      simp [abs_sig]
    have a5 := abs_sub_abs_le_abs_sub (∑ e ∈ Z₀.filter (fun e => cell e = c), sig (sg e))
      (-∑ e ∈ (E₀ \ Z₀).filter (fun e => cell e = c), sig (sg e))
    rw [abs_neg, sub_neg_eq_add, ← a3] at a5
    linarith
  push_cast
  refine (sum_le_sum fun c _ => ?_).trans (b := ∑ c, (|∑ e ∈ E₀.filter (fun e => cell e = c), sig (sg e)| +
    (((E₀ \ Z₀).filter fun e => cell e = c).card : ℚ))) ?_
  · exact h1 c
  · rw [sum_add_distrib]
    have := card_eq_sum_card_fiberwise (s := E₀ \ Z₀) (f := cell) (t := univ) (fun _ _ => mem_univ _)
    rw [this]; push_cast; rfl

/-- **`Joining` with signs.** The statement is that of `Joining`, but the flips lead from the signed stack `P` to
the signed stack `Q`. -/
def JoiningS : Prop :=
  ∃ c : ℚ, ∀ (B D : ℕ) (ε : ℚ), 0 < ε → ∃ n₀ : ℕ, ∀ (α : Type) [Fintype α] [DecidableEq α],
    n₀ ≤ Fintype.card α → ∀ (P Q : Stack α) (GP GQ E F : Links α) (opsP opsQ : List (List (Row α)))
      (L : ℕ), Full P → Full Q → GP ⊆ links P → GQ ⊆ links Q →
      (links P \ GP).ncard ≤ L → (links Q \ GQ).ncard ≤ L → Disjoint E F →
      IsPlan GP F E opsP → IsPlan GQ E F opsQ → Flexible GP opsP B D → Flexible GQ opsQ B D →
      ∃ m : ℕ, SReach m P Q ∧
        (m : ℚ) ≤ 2 * Fintype.card α - E.ncard - F.ncard + c * (L + 1) + ε * Fintype.card α

set_option maxHeartbeats 4000000 in
/-- **Lemma 3 of Qin, Sun and Wang**, from their Proposition 9, with signs. -/
theorem batching_joiningS (hBat : Batching) : JoiningS := by
  classical
  refine ⟨40, ?_⟩
  intro B₀ D ε hε
  set B := B₀ + 1 with hB
  set ε₁ : ℚ := ε / 50 with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  obtain ⟨g, hg0, hside⟩ := side_eps hBat B (by omega) ε₁ hε₁0
  obtain ⟨j, n₁, hclk⟩ := two_clocks B D ε₁ hε₁0
  obtain ⟨n₂, hn₂⟩ := hside (j + 1)
  obtain ⟨n₃, hn₃⟩ := exists_nat_gt (((j + 1) * ((j + 1) * 2) * (4 * 7 ^ g) : ℚ) / ε₁)
  refine ⟨max n₁ (max n₂ n₃), ?_⟩
  intro α _ _ hα P Q GP GQ E F opsP opsQ L hP hQ hGP hGQ hLP hLQ hEF hpP hpQ hfP hfQ
  have hα1 : n₁ ≤ Fintype.card α := (le_max_left _ _).trans hα
  have hα2 : n₂ ≤ Fintype.card α := (le_max_left _ _).trans ((le_max_right _ _).trans hα)
  have hα3 : (n₃ : ℚ) ≤ Fintype.card α := by
    exact_mod_cast (le_max_right n₂ n₃).trans ((le_max_right _ _).trans hα)
  have up : ∀ {G : Links α} {ops}, Flexible G ops B₀ D → Flexible G ops B D := fun h =>
    ⟨fun o ho => (h.size o ho).trans (by omega), h.order, h.conflict⟩
  obtain ⟨Pin, Pout, pop, pk, KP, IP, hEP, hKP, hDP, hIP, hopP, hSP⟩ := side_data hP hGP hpP (up hfP)
  obtain ⟨Qin, Qout, qop, qk, KQ, IQ, hEQ, hKQ, hDQ, hIQ, hopQ, hSQ⟩ := side_data hQ hGQ hpQ (up hfQ)
  -- ends that are free in both plans
  set E₀ : Finset (End α) := (Pin ∪ Pout) ∩ (Qin ∪ Qout) with hE₀
  have hE₀P : ∀ e ∈ E₀, e ∈ Pin ∨ e ∈ Pout := fun e he => mem_union.1 (mem_inter.1 he).1
  have hE₀Q : ∀ e ∈ E₀, e ∈ Qin ∨ e ∈ Qout := fun e he => mem_union.1 (mem_inter.1 he).2
  have uP : (univ.filter fun e : End α => ¬ ∃ f, s(e, f) ∈ GP).card ≤ 2 * L + 2 := by
    convert unlinked_card hP hLP
  have uQ : (univ.filter fun e : End α => ¬ ∃ f, s(e, f) ∈ GQ).card ≤ 2 * L + 2 := by
    convert unlinked_card hQ hLQ
  have wP : ((Pin ∪ Pout) \ E₀).card ≤ 2 * L + 2 := by
    refine (card_le_card fun e he => ?_).trans uQ
    obtain ⟨h1, h2⟩ := mem_sdiff.1 he
    have h3 : e ∉ Qin ∪ Qout := fun h => h2 (mem_inter.2 ⟨h1, h⟩)
    rw [mem_union, not_or] at h3
    refine mem_filter.2 ⟨mem_univ _, (hEQ.other e h3.1 h3.2).resolve_left ?_⟩
    rintro ⟨f, hf⟩
    exact hEP.free e (mem_union.1 h1) ⟨f, hf.symm⟩
  have wQ : ((Qin ∪ Qout) \ E₀).card ≤ 2 * L + 2 := by
    refine (card_le_card fun e he => ?_).trans uP
    obtain ⟨h1, h2⟩ := mem_sdiff.1 he
    have h3 : e ∉ Pin ∪ Pout := fun h => h2 (mem_inter.2 ⟨h, h1⟩)
    rw [mem_union, not_or] at h3
    refine mem_filter.2 ⟨mem_univ _, (hEP.other e h3.1 h3.2).resolve_left ?_⟩
    rintro ⟨f, hf⟩
    exact hEQ.free e (mem_union.1 h1) ⟨f, hf.symm⟩
  obtain ⟨tP, tQ, c1, c2, c3⟩ := hclk (Fintype.card α) hα1 E₀ pop pk qop qk KP KQ IP IQ
    (fun e => decide (e ∈ Pout)) (fun e => decide (e ∈ Qout)) ((2 * L + 2 : ℕ) : ℚ) hKP hKQ
    (fun i => hDP i _ (filter_subset _ _) fun j hj => (mem_filter' hj).2)
    (fun i => hDQ i _ (filter_subset _ _) fun j hj => (mem_filter' hj).2) hIP hIQ (fun e he => hopP e (hE₀P e he))
    (fun e he => hopQ e (hE₀Q e he)) (hEP.fiber (up hfP).size E₀ hE₀P) (hEQ.fiber (up hfQ).size E₀ hE₀Q)
    (sig_sum hEP.disj hEP.same inter_subset_left wP) (sig_sum hEQ.disj hEQ.same inter_subset_right wQ)
  obtain ⟨RP, clP, sP, rP, eP, lP1, lP2⟩ := hSP j tP
  obtain ⟨RQ, clQ, sQ, rQ, eQ, lQ1, lQ2⟩ := hSQ j tQ
  set bP := badOps B KP IP tP
  set bQ := badOps B KQ IQ tQ
  -- the joins
  set Z : Finset (End α) := E₀.filter fun e => pop e ∉ bP ∧ qop e ∉ bQ with hZ
  let cell : End α → ZMod (j + 1) × ZMod (j + 1) × Bool := fun e =>
    (tP (pop e) + pk e, tQ (qop e) + qk e, decide (e ∈ Pout) == decide (e ∈ Qout))
  let sg : End α → Bool := fun e => decide (e ∈ Pout)
  set Λ : Links α := links P ∪ links Q with hΛ
  have hdegΛ : ∀ a, {b | Adj Λ a b}.ncard ≤ 4 :=
    adj_union_card (d := 2) (d' := 2) (adj_card hP.matching) (adj_card hQ.matching)
  obtain ⟨J, j1, j2, j3, j4⟩ := exists_joins Λ 4 g hdegΛ Z cell sg
    (fun c => (((Z.filter fun e => cell e = c ∧ sg e = true).card : ℤ) -
      (Z.filter fun e => cell e = c ∧ sg e = false).card).natAbs) (fun c => by rw [Int.natCast_natAbs])
  have hdeg : ∀ a, {x | Adj (Λ ∪ J) a x}.ncard ≤ 6 := adj_union_card hdegΛ (adj_card j2)
  have hEΛ : ∀ l ∈ E, l ∈ Λ := fun l hl => Or.inr (hGQ (hpQ.keep hl))
  have hFΛ : ∀ l ∈ F, l ∈ Λ := fun l hl => Or.inl (hGP (hpP.keep hl))
  have mZ : ∀ {e}, e ∈ Z → e ∈ E₀ ∧ pop e ∉ bP ∧ qop e ∉ bQ := fun h => mem_filter.1 h
  have nout : ∀ {Ai Ao : Finset (End α)} {e}, (e ∈ Ai ∨ e ∈ Ao) → e ∉ Ao → e ∈ Ai := fun h h' =>
    h.resolve_right h'
  have hJP : ∀ l ∈ J, ∃ r r', Follow RP clP J r r' ∧ OutIn r r' l := by
    intro l hl
    obtain ⟨e, f, rfl, he, hf, hc, hse, hsf⟩ := j1 l hl
    obtain ⟨e0, eb, -⟩ := mZ he
    obtain ⟨f0, fb, -⟩ := mZ hf
    obtain ⟨r, hr, a1, -, a2⟩ := eP e (hE₀P e e0) eb
    obtain ⟨r', hr', b1, b2, -⟩ := eP f (hE₀P f f0) fb
    obtain ⟨v, hv, rfl⟩ := a2 (by simpa [sg] using hse)
    obtain ⟨v', hv', rfl⟩ := b2 (nout (hE₀P _ f0) (by simpa [sg] using hsf))
    have ho : OutIn r r' s(v.2, v'.1) := ⟨v, v', hv, hv', rfl⟩
    refine ⟨r, r', ⟨hr, hr', ?_, _, hl, ho⟩, ho⟩
    rw [a1, b1]; exact congrArg ZMod.val (congrArg Prod.fst hc)
  have hJQ : ∀ l ∈ J, ∃ r r', Follow RQ clQ J r r' ∧ OutIn r r' l := by
    intro l hl
    obtain ⟨e, f, rfl, he, hf, hc, hse, hsf⟩ := j1 l hl
    -- one of the two is an output of the second plan
    have hopp : (e ∈ Qout ∧ f ∉ Qout) ∨ (f ∈ Qout ∧ e ∉ Qout) := by
      have h1 := congrArg (fun x => x.2.2) hc
      simp only [cell] at h1
      simp only [sg] at hse hsf
      rw [hse, hsf] at h1
      by_cases h2 : e ∈ Qout <;> by_cases h3 : f ∈ Qout
      · simp [h2, h3] at h1
      · exact Or.inl ⟨h2, h3⟩
      · exact Or.inr ⟨h3, h2⟩
      · simp [h2, h3] at h1
    have key : ∀ e f : End α, e ∈ Z → f ∈ Z → s(e, f) ∈ J → cell e = cell f → e ∈ Qout → f ∉ Qout →
        ∃ r r', Follow RQ clQ J r r' ∧ OutIn r r' s(e, f) := by
      intro e f he hf hl hc h1 h2
      obtain ⟨e0, -, eb⟩ := mZ he
      obtain ⟨f0, -, fb⟩ := mZ hf
      obtain ⟨r, hr, a1, -, a2⟩ := eQ e (hE₀Q e e0) eb
      obtain ⟨r', hr', b1, b2, -⟩ := eQ f (hE₀Q f f0) fb
      obtain ⟨v, hv, rfl⟩ := a2 h1
      obtain ⟨v', hv', rfl⟩ := b2 (nout (hE₀Q _ f0) h2)
      have ho : OutIn r r' s(v.2, v'.1) := ⟨v, v', hv, hv', rfl⟩
      refine ⟨r, r', ⟨hr, hr', ?_, _, hl, ho⟩, ho⟩
      rw [a1, b1]; exact congrArg ZMod.val (congrArg (fun x => x.2.1) hc)
    rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact key e f he hf hl hc h1 h2
    · rw [Sym2.eq_swap] at hl ⊢
      exact key f e hf he hl hc.symm h1 h2
  -- the two sides
  have hFP : ∀ r ∈ RP, ∀ l ∈ F, l ∉ cuts r := by
    rintro r hr l hl ⟨v, hv, rfl⟩
    exact ((hpP.all _).2 ⟨v, List.mem_flatten.2 ⟨r, rP r hr, hv⟩, rfl⟩).2 hl
  have hEQ' : ∀ r ∈ RQ, ∀ l ∈ E, l ∉ cuts r := by
    rintro r hr l hl ⟨v, hv, rfl⟩
    exact ((hpQ.all _).2 ⟨v, List.mem_flatten.2 ⟨r, rQ r hr, hv⟩, rfl⟩).2 hl
  have sumP := sum_length sP.sep hpP.keep hFP
  have sumQ := sum_length sQ.sep hpQ.keep hEQ'
  have gP := (Set.ncard_le_ncard hGP (Set.toFinite _)).trans (links_card hP)
  have gQ := (Set.ncard_le_ncard hGQ (Set.toFinite _)).trans (links_card hQ)
  have cP := card_le_sum_length sP.ne
  have cQ := card_le_sum_length sQ.ne
  obtain ⟨T₀, T₁, mP, p1, p2, p3, p4, p5, p6⟩ := hn₂ α hα2 GP F Λ J RP clP sP hpP.keep hFP
    (fun l hl => Or.inl (hGP hl)) (fun r hr l hl => hEΛ l ((hpP.contacts l).2 ⟨r, rP r hr, hl⟩)) j2 j3 hdeg hJP
    (by omega)
  obtain ⟨S₀, S₁, mQ, q1, q2, q3, q4, q5, q6⟩ := hn₂ α hα2 GQ E Λ J RQ clQ sQ hpQ.keep hEQ'
    (fun l hl => Or.inr (hGQ hl)) (fun r hr l hl => hFΛ l ((hpQ.contacts l).2 ⟨r, rQ r hr, hl⟩)) j2 j3 hdeg hJQ
    (by omega)
  obtain ⟨m₁, d1, d2⟩ := near_sort p1 hP
  obtain ⟨m₂, d3, d4⟩ := near_sort p2 q2
  obtain ⟨m₃, d5, d6⟩ := near_sort q1 hQ
  have total := (((d1.symm'.trans' p3).trans' d3).trans' q3.symm').trans' d5
  refine ⟨_, total, ?_⟩
  set N := Fintype.card α with hN
  have fin : ∀ A : Links α, A.Finite := fun A => Set.toFinite A
  have ncu : ∀ A A' : Links α, (A ∪ A').ncard ≤ A.ncard + A'.ncard := Set.ncard_union_le
  -- the start stacks
  have start : ∀ (T T₀ : Stack α) (G F' : Links α) (R : Finset (Row α)) (b : ℕ), (links T \ G).ncard ≤ L →
      (G \ (F' ∪ {l | ∃ r ∈ R, l ∈ cuts r})).ncard ≤ b →
      (links T \ links T₀).ncard ≤ L + b + ((F' ∪ {l | ∃ r ∈ R, l ∈ cuts r}) \ links T₀).ncard := by
    intro T T₀ G F' R b h1 h2
    have h3 : links T \ links T₀ ⊆ (links T \ G) ∪ (G \ (F' ∪ {l | ∃ r ∈ R, l ∈ cuts r})) ∪
        ((F' ∪ {l | ∃ r ∈ R, l ∈ cuts r}) \ links T₀) := by
      intro l ⟨a1, a2⟩
      by_cases a3 : l ∈ G
      · by_cases a4 : l ∈ F' ∪ {l | ∃ r ∈ R, l ∈ cuts r}
        · exact Or.inr ⟨a4, a2⟩
        · exact Or.inl (Or.inr ⟨a3, a4⟩)
      · exact Or.inl (Or.inl ⟨a1, a3⟩)
    have h4 := Set.ncard_le_ncard h3 (fin _)
    have h5 := ncu ((links T \ G) ∪ (G \ (F' ∪ {l | ∃ r ∈ R, l ∈ cuts r})))
      ((F' ∪ {l | ∃ r ∈ R, l ∈ cuts r}) \ links T₀)
    have h6 := ncu (links T \ G) (G \ (F' ∪ {l | ∃ r ∈ R, l ∈ cuts r}))
    omega
  have x1 := start P T₀ GP F RP _ hLP lP1
  have x2 := start Q S₀ GQ E RQ _ hLQ lQ1
  -- the two results share nearly all of `E ∪ F ∪ J`
  set A : Links α := E ∪ F ∪ J with hA
  have hAc : A.ncard = E.ncard + F.ncard + J.ncard := by
    rw [hA, Set.ncard_union_eq _ (fin _) (fin _), Set.ncard_union_eq hEF (fin _) (fin _)]
    rw [Set.disjoint_left]
    intro l hl hlJ
    have hlΛ : l ∈ Λ := hl.elim (hEΛ l) (hFΛ l)
    -- a join is not a link of either stack
    induction l with
    | h e f => exact j3 e f hlJ (((Near.refl 0 _).step (Adj.of_mem (Or.inl hlΛ))).le hg0)
  have y1 : (A \ links T₁).ncard ≤ ((F ∪ {l | ∃ r ∈ RP, l ∈ contacts r} ∪ J) \ links T₁).ncard +
      B * bP.card := by
    have h3 : A \ links T₁ ⊆ ((F ∪ {l | ∃ r ∈ RP, l ∈ contacts r} ∪ J) \ links T₁) ∪
        (E \ {l | ∃ r ∈ RP, l ∈ contacts r}) := by
      rintro l ⟨(a1 | a1) | a1, a2⟩
      · by_cases a3 : l ∈ {l | ∃ r ∈ RP, l ∈ contacts r}
        · exact Or.inl ⟨Or.inl (Or.inr a3), a2⟩
        · exact Or.inr ⟨a1, a3⟩
      · exact Or.inl ⟨Or.inl (Or.inl a1), a2⟩
      · exact Or.inl ⟨Or.inr a1, a2⟩
    have := (Set.ncard_le_ncard h3 (fin _)).trans (ncu _ _)
    omega
  have y2 : (A \ links S₁).ncard ≤ ((E ∪ {l | ∃ r ∈ RQ, l ∈ contacts r} ∪ J) \ links S₁).ncard +
      B * bQ.card := by
    have h3 : A \ links S₁ ⊆ ((E ∪ {l | ∃ r ∈ RQ, l ∈ contacts r} ∪ J) \ links S₁) ∪
        (F \ {l | ∃ r ∈ RQ, l ∈ contacts r}) := by
      rintro l ⟨(a1 | a1) | a1, a2⟩
      · exact Or.inl ⟨Or.inl (Or.inl a1), a2⟩
      · by_cases a3 : l ∈ {l | ∃ r ∈ RQ, l ∈ contacts r}
        · exact Or.inl ⟨Or.inl (Or.inr a3), a2⟩
        · exact Or.inr ⟨a1, a3⟩
      · exact Or.inl ⟨Or.inr a1, a2⟩
    have := (Set.ncard_le_ncard h3 (fin _)).trans (ncu _ _)
    omega
  have y3 : (links S₁ \ links T₁).ncard + A.ncard ≤ N + (A \ links T₁).ncard + (A \ links S₁).ncard := by
    have h1 : A ⊆ (links S₁ ∩ links T₁) ∪ ((A \ links T₁) ∪ (A \ links S₁)) := by
      intro l hl
      by_cases a1 : l ∈ links T₁ <;> by_cases a2 : l ∈ links S₁
      · exact Or.inl ⟨a2, a1⟩
      · exact Or.inr (Or.inr ⟨hl, a2⟩)
      · exact Or.inr (Or.inl ⟨hl, a1⟩)
      · exact Or.inr (Or.inr ⟨hl, a2⟩)
    have h2 := (Set.ncard_le_ncard h1 (fin _)).trans (ncu _ _)
    have h3 := ncu (A \ links T₁) (A \ links S₁)
    have h4 := Set.ncard_inter_add_ncard_sdiff_eq_ncard (links S₁) (links T₁) (fin _)
    have h5 := links_card q2
    omega
  -- how many joins there are
  have z1 : 2 * N ≤ 2 * E.ncard + 2 * F.ncard + (4 * L + 4) + E₀.card := by
    have h1 : (univ : Finset (End α)) ⊆ (univ.filter fun e : End α => ∃ f, s(e, f) ∈ E) ∪
        (univ.filter fun e : End α => ∃ f, s(e, f) ∈ F) ∪
        (univ.filter fun e : End α => ¬ ∃ f, s(e, f) ∈ GP) ∪
        (univ.filter fun e : End α => ¬ ∃ f, s(e, f) ∈ GQ) ∪ E₀ := by
      intro e _
      simp only [mem_union, mem_filter, mem_univ, true_and]
      by_cases a1 : e ∈ Pin ∪ Pout
      · by_cases a2 : e ∈ Qin ∪ Qout
        · exact Or.inr (mem_inter.2 ⟨a1, a2⟩)
        · rw [mem_union, not_or] at a2
          rcases hEQ.other e a2.1 a2.2 with ⟨f, h | h⟩ | h
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨f, h⟩)))
          · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨f, h⟩)))
          · exact Or.inl (Or.inr h)
      · rw [mem_union, not_or] at a1
        rcases hEP.other e a1.1 a1.2 with ⟨f, h | h⟩ | h
        · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨f, h⟩)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨f, h⟩)))
        · exact Or.inl (Or.inl (Or.inr h))
    have h2 := card_le_card h1
    rw [card_univ, Fintype.card_prod, Fintype.card_bool] at h2
    have h3 : (univ.filter fun e : End α => ∃ f, s(e, f) ∈ E).card ≤ 2 * E.ncard := by
      convert touched_card E
    have h4 : (univ.filter fun e : End α => ∃ f, s(e, f) ∈ F).card ≤ 2 * F.ncard := by
      convert touched_card F
    have h5 := card_union_le ((univ.filter fun e : End α => ∃ f, s(e, f) ∈ E) ∪
        (univ.filter fun e : End α => ∃ f, s(e, f) ∈ F) ∪
        (univ.filter fun e : End α => ¬ ∃ f, s(e, f) ∈ GP) ∪
        (univ.filter fun e : End α => ¬ ∃ f, s(e, f) ∈ GQ)) E₀
    have h6 := card_union_le ((univ.filter fun e : End α => ∃ f, s(e, f) ∈ E) ∪
        (univ.filter fun e : End α => ∃ f, s(e, f) ∈ F) ∪
        (univ.filter fun e : End α => ¬ ∃ f, s(e, f) ∈ GP))
        (univ.filter fun e : End α => ¬ ∃ f, s(e, f) ∈ GQ)
    have h7 := card_union_le ((univ.filter fun e : End α => ∃ f, s(e, f) ∈ E) ∪
        (univ.filter fun e : End α => ∃ f, s(e, f) ∈ F))
        (univ.filter fun e : End α => ¬ ∃ f, s(e, f) ∈ GP)
    have h8 := card_union_le (univ.filter fun e : End α => ∃ f, s(e, f) ∈ E)
        (univ.filter fun e : End α => ∃ f, s(e, f) ∈ F)
    omega
  have z2 : (E₀ \ Z).card ≤ 2 * (B * bP.card) + 2 * (B * bQ.card) := by
    have h1 : E₀ \ Z ⊆ (bP.biUnion fun i => E₀.filter fun e => pop e = i) ∪
        (bQ.biUnion fun i => E₀.filter fun e => qop e = i) := by
      intro e he
      obtain ⟨a1, a2⟩ := mem_sdiff.1 he
      by_cases a3 : pop e ∈ bP
      · exact mem_union_left _ (mem_biUnion.2 ⟨_, a3, mem_filter.2 ⟨a1, rfl⟩⟩)
      · by_cases a4 : qop e ∈ bQ
        · exact mem_union_right _ (mem_biUnion.2 ⟨_, a4, mem_filter.2 ⟨a1, rfl⟩⟩)
        · exact absurd (mem_filter.2 ⟨a1, a3, a4⟩) a2
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have h3 := card_biUnion_le_card_mul bP (fun i => E₀.filter fun e => pop e = i) (2 * B)
      fun i _ => hEP.fiber (up hfP).size E₀ hE₀P i
    have h4 := card_biUnion_le_card_mul bQ (fun i => E₀.filter fun e => qop e = i) (2 * B)
      fun i _ => hEQ.fiber (up hfQ).size E₀ hE₀Q i
    have e1 : bP.card * (2 * B) = 2 * (B * bP.card) := by ring
    have e2 : bQ.card * (2 * B) = 2 * (B * bQ.card) := by ring
    omega
  have hZE : Z ⊆ E₀ := filter_subset _ _
  have z3 : Z.card + (E₀ \ Z).card = E₀.card := by
    rw [add_comm]; exact card_sdiff_add_card_eq_card hZE
  have z4 := cell_sums E₀ Z hZE cell sg
  have z5 : ∑ c, |∑ e ∈ E₀.filter (fun e => cell e = c), sig (sg e)| ≤ ε₁ * N + 2 * ((2 * L + 2 : ℕ) : ℚ) := c3
  have z6 : (((j + 1) * ((j + 1) * 2) * (4 * 7 ^ g) : ℕ) : ℚ) ≤ ε₁ * N := by
    have := hn₃.le.trans hα3
    rw [div_le_iff₀ hε₁0] at this
    push_cast; linarith
  have hκ : Fintype.card (ZMod (j + 1) × ZMod (j + 1) × Bool) * (4 * (4 + 3) ^ g) =
      (j + 1) * ((j + 1) * 2) * (4 * 7 ^ g) := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool]
  rw [hκ] at j4
  -- everything together
  set errs := ∑ c, (((Z.filter fun e => cell e = c ∧ sg e = true).card : ℤ) -
      (Z.filter fun e => cell e = c ∧ sg e = false).card).natAbs
  have hεN : ε₁ * N * 50 = ε * N := by rw [hε₁]; ring
  qify at x1 x2 y1 y2 y3 hAc z1 z2 z3 j4 sumP sumQ gP gQ d2 d4 d6
  push_cast at z4 z5 z6 ⊢
  linarith

/-- **Lemma 3 of Qin, Sun and Wang**, from their Proposition 9. -/
theorem batching_joining (hBat : Batching) : Joining := by
  obtain ⟨c, h⟩ := batching_joiningS hBat
  refine ⟨c, fun B D ε hε => ?_⟩
  obtain ⟨n₀, h⟩ := h B D ε hε
  refine ⟨n₀, fun α _ _ hα P Q GP GQ E F opsP opsQ L h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 => ?_⟩
  obtain ⟨m, h12, h13⟩ := h α hα P Q GP GQ E F opsP opsQ L h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  exact ⟨m, h12.reach, h13⟩

end Pancake.FT

