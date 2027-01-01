import PancakeBounds.AttachSign
import PancakeBounds.AttachHalf

/-!
# One recorded run, joined to the start plan

The slots `f`, the order `π` and the broken links `X` are fixed. The agents outside `good` are given up. `core`: the number of flips, with the
number of agents given up, the broken pairs and the surplus of the slots as losses.
-/

namespace Pancake.FT.Att
open Pancake.Rows Pancake.FT.Restart Finset

variable {α : Type} {GQ E A : Links α} {B B' N H : ℕ} {h : Fin N → Fin H} {R : Equiv.Perm (Fin N) → Fin N → List (Row α)}

theorem Policy.run (O : Policy GQ E A B h R) (hG : ∃ T, Full T ∧ Realizes T GQ) (σ : Equiv.Perm (Fin N)) : Run GQ (R σ) B (Bef h σ) :=
  ⟨hG, O.once σ, fun _ _ hr _ hv => O.cut_in hr hv, fun i => (length_le_flatten (O.nonempty σ i)).trans (O.size σ i), O.nonempty σ, O.works σ⟩

/-- the surplus of last outputs over first inputs at agent `i` -/
noncomputable def surp (R : Equiv.Perm (Fin N) → Fin N → List (Row α)) (UV : Finset (End α × End α)) (i : Fin N) : ℚ :=
  ∑ y ∈ UV, (ind (EndOf R i y.2) - ind (EndOf R i y.1))

/-- links that belong to few agents are few -/
theorem few_links [Fintype α] (F : Fin N → List (Sym2 (End α))) (hF : ∀ i, (F i).length ≤ B) (S : Set (Fin N)) :
    {l | ∃ i ∈ S, l ∈ F i}.ncard ≤ B * S.ncard := by
  classical
  have : {l | ∃ i ∈ S, l ∈ F i} = ((S.toFinset.biUnion fun i => (F i).toFinset : Finset (Sym2 (End α))) : Set (Sym2 (End α))) := by
    ext l; simp
  rw [this, Set.ncard_coe_finset, Set.ncard_eq_toFinset_card']
  refine (card_biUnion_le_card_mul _ _ B fun i _ => (List.toFinset_card_le _).trans (hF i)).trans ?_
  rw [mul_comm]

/-- the pairs at one agent -/
theorem Start.agent [Fintype α] [DecidableEq α] {GP : Links α} {D : ℕ} {UV : Finset (End α × End α)} {ops : Links α → List (List (Row α))}
    (SP : Start GP E A B D UV ops) (O : Policy GQ E A B' h R) (hG : ∃ T, Full T ∧ Realizes T GP) (i : Fin N) :
    (∑ y ∈ UV, ind (EndOf R i y.2) ≤ (2 * B' : ℕ)) ∧ ∑ y ∈ UV, ind (EndOf R i y.1) ≤ (2 * B' : ℕ) := by
  classical
  have mP := Matching.of_real hG
  have plan0 := SP.plan ∅ (Set.empty_subset _)
  have sep0 := plan_sep plan0
  have sub0 : ∀ v ∈ (ops ∅).flatten.flatten, cut v ∈ GP := fun v hv => ((plan0.all _).2 ⟨v, hv, rfl⟩).1
  have injUV : ∀ y ∈ UV, ∀ y' ∈ UV, (y.1 = y'.1 → y = y') ∧ (y.2 = y'.2 → y = y') := by
    intro y hy y' hy'
    obtain ⟨r, hr, -, v, w, h1, h2, rfl⟩ := (SP.ends ∅ (Set.empty_subset _) y).1 hy
    obtain ⟨r', hr', -, v', w', h1', h2', rfl⟩ := (SP.ends ∅ (Set.empty_subset _) y').1 hy'
    have mv := List.mem_of_head? h1
    have mv' := List.mem_of_head? h1'
    have mw := List.mem_of_getLast? h2
    have mw' := List.mem_of_getLast? h2'
    have cG : ∀ {r v}, r ∈ (ops ∅).flatten → v ∈ r → cut v ∈ GP := fun hr hv => sub0 _ (List.mem_flatten.2 ⟨_, hr, hv⟩)
    constructor
    · intro e
      obtain rfl := sep0.uniq r hr r' hr' v mv v' mv' (cut_eq_of_end mP (cG hr mv) (cG hr' mv') (.inl rfl) (.inl e))
      rw [h1, Option.some_inj] at h1'; rw [h2, Option.some_inj] at h2'; rw [h1', h2']
    · intro e
      obtain rfl := sep0.uniq r hr r' hr' w mw w' mw' (cut_eq_of_end mP (cG hr mw) (cG hr' mw') (.inr rfl) (.inr e))
      rw [h1, Option.some_inj] at h1'; rw [h2, Option.some_inj] at h2'; rw [h1', h2']
  have h0 : (univ.filter fun e : End α => EndOf R i e).card ≤ 2 * B' := by convert O.endOf_card i
  constructor
  · rw [sum_ind]
    have : (UV.filter fun y => EndOf R i y.2).card ≤ (univ.filter fun e : End α => EndOf R i e).card :=
      card_le_card_of_injOn (·.2) (fun y hy => by
        simpa using (mem_filter.1 (mem_coe.1 hy)).2) fun y hy y' hy' e => (injUV y (mem_filter.1 (mem_coe.1 hy)).1 y' (mem_filter.1 (mem_coe.1 hy')).1).2 e
    exact_mod_cast this.trans h0
  · rw [sum_ind]
    have : (UV.filter fun y => EndOf R i y.1).card ≤ (univ.filter fun e : End α => EndOf R i e).card :=
      card_le_card_of_injOn (·.1) (fun y hy => by
        simpa using (mem_filter.1 (mem_coe.1 hy)).2) fun y hy y' hy' e => (injUV y (mem_filter.1 (mem_coe.1 hy)).1 y' (mem_filter.1 (mem_coe.1 hy')).1).1 e
    exact_mod_cast this.trans h0

/-- the ticks of the slots -/
theorem slot_lt {m : ℕ} {f : Fin N → Fin m} (i j : Fin N) :
    finProdFinEquiv (h j, f j) < finProdFinEquiv (h i, f i) ↔ h j < h i ∨ (h j = h i ∧ f j < f i) := by
  rw [Fin.lt_def, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
  have h1 := (f i).2
  have h2 := (f j).2
  rcases lt_trichotomy (h j) (h i) with h3 | h3 | h3
  · have h4 := Nat.mul_le_mul_left m (show (h j).val + 1 ≤ (h i).val from h3)
    rw [mul_add] at h4
    simp only [h3, true_or, iff_true]; omega
  · simp only [h3, lt_irrefl, false_or, true_and, Fin.lt_def]; omega
  · have h4 := Nat.mul_le_mul_left m (show (h i).val + 1 ≤ (h j).val from h3)
    rw [mul_add] at h4
    simp only [h3.not_gt, h3.ne', false_and, or_false, iff_false]; omega

set_option maxHeartbeats 2000000 in
theorem core : ∃ c : ℚ, 0 ≤ c ∧ ∀ (B D H m T : ℕ) (ε : ℚ), 0 < ε → 0 < T → ∃ C : ℚ, 0 ≤ C ∧ ∃ n₀ : ℕ,
    ∀ (α : Type) [Fintype α] [DecidableEq α], n₀ ≤ Fintype.card α →
    ∀ (P Q : Stack α) (GP GQ E A : Links α) (L : ℕ) (UV : Finset (End α × End α))
      (ops : Links α → List (List (Row α))) (N : ℕ) (h : Fin N → Fin H) (R : Equiv.Perm (Fin N) → Fin N → List (Row α)),
      Full P → Full Q → GP ⊆ links P → GQ ⊆ links Q → (links P \ GP).ncard ≤ L → (links Q \ GQ).ncard ≤ L → Disjoint E A →
      Start GP E A B D UV ops → Policy GQ E A B h R →
      ∀ (f : Fin N → Fin m) (π : Equiv.Perm (Fin N)) (X : Links α) (good : Set (Fin N)),
        (∀ i ∈ good, ∀ r ∈ R (ord f π) i, (∀ l ∈ cuts r, l ∉ X) ∧ ∀ l ∈ contacts r, l ∉ X) →
        (∀ i ∈ good, ∀ i', i' ≠ i → h i' = h i → f i' = f i → ¬ Share GQ h R π X (f i) f i i') →
        ∃ k : ℕ, SReach k P Q ∧ (k : ℚ) ≤ 2 * Fintype.card α - E.ncard - made R (ord f π) + c * (L + 1) + c * (B + 1) * (goodᶜ.ncard : ℕ) +
          c * (E ∩ X).ncard + c * ∑ j : Fin (H * m), |∑ i, surp R UV i * ind (finProdFinEquiv (h i, f i) = j)| +
          c * (2 * B * (N * (B * (2 * B))) / T) + C + ε * Fintype.card α := by
  classical
  obtain ⟨c, hc, hj⟩ := joining_half batching
  refine ⟨5 * c + 1, by linarith, fun B D H m T ε hε hT => ?_⟩
  set M := H * m * (T + B) with hM
  obtain ⟨n₀, hj⟩ := hj B D M ε hε
  set C₁ : ℚ := ((H * m : ℕ) : ℚ) * ((T + B) * (B * ((2 * (2 * B : ℕ) + 1) ^ B * (2 * B : ℕ) : ℕ))) with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨c * (M * ((M + 1 : ℕ) * (M + 1 : ℕ)) + C₁), by positivity, n₀, ?_⟩
  intro α _ _ hα P Q GP GQ E A L UV ops N h R hP hQ hGP hGQ hLP hLQ hEA SP O f π X good hcut hshare
  set σ := ord f π with hσ
  have hG : ∃ T, Full T ∧ Realizes T GQ := ⟨Q, hQ, hGQ⟩
  have hG' : ∃ T, Full T ∧ Realizes T GP := ⟨P, hP, hGP⟩
  have mQ := Matching.of_real hG
  have mP := Matching.of_real hG'
  have O' := O.run hG σ
  have hE : E ⊆ GQ := O.keep
  set g : Fin N → Fin (H * m) := fun i => finProdFinEquiv (h i, f i) with hg
  have glt : ∀ i j, g j < g i ↔ h j < h i ∨ (h j = h i ∧ f j < f i) := fun i j => slot_lt i j
  have geq : ∀ i j, g j = g i → h j = h i ∧ f j = f i := fun i j e => by
    have := finProdFinEquiv.injective e; exact Prod.ext_iff.1 this
  -- the offsets
  have endR : ∀ i e, (∃ r ∈ R σ i, ∃ v ∈ r, IsEnd e v) ↔ EndOf R i e := fun i e => O.endOf.symm
  have rows0 := fun F hF => plan_ends_rows hG' (SP.plan F hF)
  -- facts on the pairs `UV`
  have UVfree : ∀ y ∈ UV, (∀ f, s(y.1, f) ∉ A) ∧ ∀ f, s(y.2, f) ∉ A := by
    intro y hy
    obtain ⟨r, hr, -, v, w, h1, h2, rfl⟩ := (SP.ends A subset_rfl y).1 hy
    obtain ⟨Ain, Aout, op, k, hEnds, hrows⟩ := rows0 A subset_rfl
    obtain ⟨v', w', h1', h2', h3, h4⟩ := hrows r hr
    rw [h1, Option.some_inj] at h1'; rw [h2, Option.some_inj] at h2'
    subst h1' h2'
    exact ⟨fun f hf => hEnds.free _ (.inl h3) ⟨f, .inr hf⟩, fun f hf => hEnds.free _ (.inr h4) ⟨f, .inr hf⟩⟩
  set F' : Links α := {l | ∃ i ∈ good, ∃ r ∈ R σ i, l ∈ contacts r} with hF'
  have hF'A : F' ⊆ A := by rintro l ⟨i, -, r, hr, hl⟩; exact O.arrow σ i r hr l hl
  -- the start plan
  have plan0 := SP.plan F' hF'A
  have sep0 := plan_sep plan0
  have sub0 : ∀ v ∈ (ops F').flatten.flatten, cut v ∈ GP := fun v hv => ((plan0.all _).2 ⟨v, hv, rfl⟩).1
  set S : Finset (Sym2 (End α)) := univ.filter fun l => ∃ r ∈ (ops F').flatten, ∃ v, r = [v] ∧ cut v = l with hS
  -- the ends of the target rows
  have tickR : ∀ {s : Fin N → ℕ} {t r}, r ∈ tick (R σ) s good t → ∃ i ∈ good, ∃ k, (R σ i)[k]? = some r ∧ s i + k = t := by
    intro s t r hr
    obtain ⟨i, h1, h2, h3⟩ := mem_tick.1 hr
    exact ⟨i, h1, _, h3, by omega⟩
  -- the number of pairs at one agent
  have atAgent : ∀ i, (∑ y ∈ UV, ind (EndOf R i y.2) ≤ (2 * B : ℕ)) ∧ ∑ y ∈ UV, ind (EndOf R i y.1) ≤ (2 * B : ℕ) := SP.agent O hG'
  obtain ⟨o, ho⟩ := O'.shift UV (b := 2 * B) hT g (fun i => by simpa only [endR] using atAgent i)
  simp only [endR] at ho
  set s : Fin N → ℕ := fun i => (g i).val * (T + B) + (o i).val with hs
  -- the target plan
  set G' : Links α := (E \ X) ∪ {l | ∃ i ∈ good, ∃ r ∈ R σ i, l ∈ cuts r} with hG'def
  set C := (List.range' 0 M).map (tick (R σ) s good) with hC
  have sM : ∀ i, s i + B ≤ M := by
    intro i
    have h1 := Nat.mul_le_mul_right (T + B) (show (g i).val + 1 ≤ H * m from (g i).2)
    have h2 := (o i).2
    rw [Nat.succ_mul] at h1
    simp only [hs]; omega
  have planT : IsPlan G' (E \ X) F' C := O'.plan (O.all σ) sM
  have hG'Q : G' ⊆ GQ := by
    rintro l (h1 | ⟨i, -, r, hr, v, hv, rfl⟩)
    · exact hE h1.1
    · exact O.cut_in hr hv
  have classT : Classes G' C := by
    refine O'.classes (X := X) (f := g) (fun i j h1 => ?_) (fun i j h1 => ?_) (fun i => Bef.irr i) (fun i j h1 => ?_) hcut
      (fun i hi i' hii he => ?_) hG'Q ?_ ?_ ?_ M
    · rw [glt] at h1; rw [bef_ord]
      exact h1.imp_right fun h2 => ⟨h2.1, .inl h2.2⟩
    · by_contra h2
      rw [not_le, glt] at h2
      rw [bef_ord] at h1
      rcases h2 with h2 | ⟨h2, h3⟩ <;> rcases h1 with h1 | ⟨h1, h4 | ⟨h4, -⟩⟩
      · exact absurd h1 h2.asymm
      · exact absurd h1 h2.ne'
      · exact absurd h1 h2.ne'
      · exact absurd h2 h1.ne'
      · exact absurd h3 h4.asymm
      · exact absurd h4 h3.ne'
    · have h2 := Nat.mul_le_mul_right (T + B) (show (g j).val + 1 ≤ (g i).val from h1)
      have h3 := (o j).2
      rw [Nat.succ_mul] at h2
      simp only [hs]; omega
    · obtain ⟨e1, e2⟩ := geq _ _ he
      rintro ⟨v, hv, v', hv', hsm⟩
      obtain ⟨r, hr, hv⟩ := List.mem_flatten.1 hv
      obtain ⟨r', hr', hv'⟩ := List.mem_flatten.1 hv'
      refine hshare i hi i' hii e1 e2 ⟨v.1, v'.1, (endR _ _).1 ⟨r, hr, v, hv, .inl rfl⟩, (endR _ _).1 ⟨r', hr', v', hv', .inl rfl⟩, ?_⟩
      have : Early h f (h i) (f i) = {k | g k < g i} := by ext k; exact (glt i k).symm
      rwa [this]
    · rintro l (h1 | ⟨i, hi, r, hr, hl⟩)
      · exact h1.2
      · exact (hcut i hi r hr).1 l hl
    · rintro i hi r hr l ⟨v, hv, rfl⟩ (h1 | ⟨j, hj, r', hr', v', hv', e⟩)
      · exact ((O.all σ _).2 ⟨i, r, hr, cut_mem hv⟩).2 h1.1
      · exact hi (O.row_index hr hr' hv hv' e ▸ hj)
    · intro i hi r hr l hl; exact .inr ⟨i, hi, r, hr, hl⟩
  have memC : ∀ r ∈ C.flatten, ∃ i ∈ good, r ∈ R σ i := by
    intro r hr
    obtain ⟨c, hc, hr⟩ := List.mem_flatten.1 hr
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hc
    obtain ⟨i, hi, k, h1, -⟩ := tickR hr
    exact ⟨i, hi, List.mem_of_getElem? h1⟩
  -- the class of a free end
  let Fr : ℕ → End α → Prop := fun t e => ∃ r ∈ tick (R σ) s good t, (∃ v, r.head? = some v ∧ e = v.1) ∨ ∃ w, r.getLast? = some w ∧ e = w.2
  have FrAt : ∀ {t e}, Fr t e → ∃ i ∈ good, ∃ k, RowEnd (R σ) i k e ∧ s i + k = t := by
    rintro t e ⟨r, hr, h1⟩
    obtain ⟨i, hi, k, h2, h3⟩ := tickR hr
    refine ⟨i, hi, k, ⟨r, h2, ?_⟩, h3⟩
    rcases h1 with ⟨v, h4, rfl⟩ | ⟨v, h4, rfl⟩
    · exact ⟨v, List.mem_of_head? h4, .inl rfl⟩
    · exact ⟨v, List.mem_of_getLast? h4, .inr rfl⟩
  have FrLt : ∀ {t e}, Fr t e → t < M := by
    intro t e h1
    obtain ⟨i, -, k, h2, h3⟩ := FrAt h1
    have := O'.rowEnd_lt h2; have := sM i; omega
  have FrU : ∀ {t t' e}, Fr t e → Fr t' e → t = t' := by
    intro t t' e h1 h2
    obtain ⟨i, -, k, h3, h4⟩ := FrAt h1
    obtain ⟨i', -, k', h5, h6⟩ := FrAt h2
    obtain ⟨rfl, rfl⟩ := O'.rowEnd h3 h5
    omega
  let φ : End α → Fin (M + 1) := fun e => if h : ∃ t, Fr t e then ⟨h.choose, (FrLt h.choose_spec).trans (Nat.lt_succ_self M)⟩ else Fin.last M
  have φeq : ∀ {t e}, Fr t e → (φ e : ℕ) = t := by
    intro t e h1
    have h2 : ∃ t, Fr t e := ⟨t, h1⟩
    simp only [φ, h2, dite_true]
    exact FrU h2.choose_spec h1
  have φlast : ∀ {e}, (¬ ∃ t, Fr t e) → φ e = Fin.last M := fun h1 => dite_eq_right h1
  have φiff : ∀ {t e}, t < M → ((φ e : ℕ) = t ↔ Fr t e) := by
    intro t e ht
    refine ⟨fun h1 => ?_, φeq⟩
    by_cases h2 : ∃ t, Fr t e
    · obtain ⟨t', h2⟩ := h2
      rwa [← h1, φeq h2]
    · rw [φlast h2] at h1; simp at h1; omega
  -- the directions of the one-cut rows
  obtain ⟨Hd, hHd⟩ := exists_dir S φ
  set ops' := (ops F').map (List.map (turn Hd)) with hops'
  have planS : IsPlan GP F' E ops' := turn_plan plan0
  have flexS : Flexible GP ops' B D := turn_flex (SP.flex F' hF'A) plan0.once sub0 hG'
  have sepS := plan_sep planS
  have memS : ∀ r, r ∈ ops'.flatten ↔ ∃ r₀ ∈ (ops F').flatten, turn Hd r₀ = r := by
    intro r; rw [hops', flat_map, List.mem_map]
  have cGS : ∀ {r v}, r ∈ ops'.flatten → v ∈ r → cut v ∈ GP := fun {r v} hr hv => sepS.sub r hr (cut_mem hv)
  have rel1 : ∀ r ∈ {r | r ∈ ops'.flatten}, ∃ q ∈ S.disjSum UV, Rel Hd q r := by
    intro r hr
    obtain ⟨r₀, h1, rfl⟩ := (memS r).1 hr
    match r₀, h1 with
    | [], h1 => exact absurd rfl (plan0.nonempty _ h1)
    | [v], h1 => exact ⟨.inl (cut v), inl_mem_disjSum.2 (mem_filter.2 ⟨mem_univ _, _, h1, v, rfl, rfl⟩), rfl⟩
    | v :: v' :: r₀, h1 =>
      have h2 : ∃ w, (v :: v' :: r₀).getLast? = some w := ⟨_, List.getLast?_eq_getLast_of_ne_nil (by simp)⟩
      obtain ⟨w, h2⟩ := h2
      have h3 : 2 ≤ (v :: v' :: r₀).length ∧ ∃ a b, (v :: v' :: r₀).head? = some a ∧ (v :: v' :: r₀).getLast? = some b ∧
        (v.1, w.2) = (a.1, b.2) := ⟨by simp, v, w, rfl, h2, rfl⟩
      exact ⟨.inr (v.1, w.2), inr_mem_disjSum.2 ((SP.ends F' hF'A _).2 ⟨_, h1, h3⟩), h3⟩
  have rel2 : ∀ q ∈ S.disjSum UV, ∃ r ∈ {r | r ∈ ops'.flatten}, Rel Hd q r := by
    rintro (l | y) hq
    · obtain ⟨-, r, hr, v, rfl, rfl⟩ := mem_filter.1 (inl_mem_disjSum.1 hq)
      exact ⟨_, (memS _).2 ⟨_, hr, rfl⟩, rfl⟩
    · obtain ⟨r, hr, h1⟩ := (SP.ends F' hF'A y).1 (inr_mem_disjSum.1 hq)
      refine ⟨r, (memS _).2 ⟨r, hr, ?_⟩, h1⟩
      match r, h1 with
      | [], h1 => rfl
      | [v], h1 => exact absurd h1.1 (by simp)
      | _ :: _ :: _, _ => rfl
  have cnt2 := count_ends S UV {r | r ∈ ops'.flatten} rel1 rel2 Prod.snd (by
    intro r hr r' hr' v w v' w' a1 a2 b1 b2 e
    have mw := List.mem_of_getLast? a2
    have mw' := List.mem_of_getLast? b2
    exact sepS.uniq r hr r' hr' w mw w' mw' (cut_eq_of_end mP (cGS hr mw) (cGS hr' mw') (.inr rfl) (.inr e)))
  have cnt1 := count_ends S UV {r | r ∈ ops'.flatten} rel1 rel2 Prod.fst (by
    intro r hr r' hr' v w v' w' a1 a2 b1 b2 e
    have mw := List.mem_of_head? a1
    have mw' := List.mem_of_head? b1
    exact sepS.uniq r hr r' hr' v mw v' mw' (cut_eq_of_end mP (cGS hr mw) (cGS hr' mw') (.inl rfl) (.inl e)))
  have ne : ∀ r ∈ ops'.flatten, ∃ v w, r.head? = some v ∧ r.getLast? = some w := fun r hr => by
    have := planS.nonempty r hr
    exact ⟨_, _, List.head?_eq_some_head this, List.getLast?_eq_getLast_of_ne_nil this⟩
  -- the ends of agents that are given up
  have badEnd : ∀ y : End α, (∀ f, s(y, f) ∉ A) → ∑ t ∈ range M, |ind ((φ y : ℕ) = t) - ind (At (R σ) s t y)| ≤
      ∑ i, ind (i ∉ good) * ind (EndOf R i y) := by
    intro y hy
    by_cases hb : ∃ i ∉ good, EndOf R i y
    · obtain ⟨i, hi, hb⟩ := hb
      have h1 : ∀ t ∈ range M, |ind ((φ y : ℕ) = t) - ind (At (R σ) s t y)| ≤ ind (At (R σ) s t y) := by
        intro t ht
        rw [ind_neg, zero_sub, abs_neg, abs_of_nonneg (ind_nonneg _)]
        rw [φiff (mem_range.1 ht)]
        intro h2
        obtain ⟨j, hj, k, ⟨r, hr, h3⟩, -⟩ := FrAt h2
        exact hi (O.endOf_uniq mQ hb ((endR _ _).1 ⟨r, List.mem_of_getElem? hr, h3⟩) ▸ hj)
      refine (sum_le_sum h1).trans ?_
      have h2 : (1 : ℚ) ≤ ∑ i, ind (i ∉ good) * ind (EndOf R i y) := by
        refine le_trans ?_ (single_le_sum (f := fun i => ind (i ∉ good) * ind (EndOf R i y)) (fun i _ => mul_nonneg (ind_nonneg _) (ind_nonneg _)) (mem_univ i))
        rw [ind_pos hi, ind_pos hb]; norm_num
      refine le_trans ?_ h2
      rw [sum_ind]
      have : ((range M).filter fun t => At (R σ) s t y).card ≤ 1 := by
        rw [card_le_one]
        intro a ha b hb
        obtain ⟨i, k, h3, h4⟩ := (mem_filter.1 ha).2
        obtain ⟨i', k', h5, h6⟩ := (mem_filter.1 hb).2
        obtain ⟨rfl, rfl⟩ := O'.rowEnd h3 h5
        omega
      exact_mod_cast this
    · have h1 : ∀ t ∈ range M, |ind ((φ y : ℕ) = t) - ind (At (R σ) s t y)| = 0 := by
        intro t ht
        have : (φ y : ℕ) = t ↔ At (R σ) s t y := by
          rw [φiff (mem_range.1 ht)]
          constructor
          · intro h2; obtain ⟨i, -, k, h3⟩ := FrAt h2; exact ⟨i, k, h3⟩
          · rintro ⟨i, k, ⟨r, hr, v, hv, he⟩, h3⟩
            have hr' := List.mem_of_getElem? hr
            have hi : i ∈ good := by
              by_contra hi; exact hb ⟨i, hi, (endR _ _).1 ⟨r, hr', v, hv, he⟩⟩
            exact ⟨r, mem_tick.2 ⟨i, hi, by omega, by rwa [show t - s i = k by omega]⟩,
              free_end hv he fun f hf => hy f (O.arrow σ i r hr' _ hf)⟩
        rw [propext this, sub_self, abs_zero]
      rw [sum_congr rfl h1, sum_const_zero]
      exact sum_nonneg fun i _ => mul_nonneg (ind_nonneg _) (ind_nonneg _)
  have badSum : ∀ pr : End α × End α → End α, (∀ y ∈ UV, ∀ f, s(pr y, f) ∉ A) → (∀ i, ∑ y ∈ UV, ind (EndOf R i (pr y)) ≤ (2 * B : ℕ)) →
      ∑ t ∈ range M, ∑ y ∈ UV, |ind ((φ (pr y) : ℕ) = t) - ind (At (R σ) s t (pr y))| ≤ 2 * B * (goodᶜ.ncard : ℕ) := by
    intro pr h1 h2
    rw [sum_comm]
    refine (sum_le_sum fun y hy => badEnd _ (h1 y hy)).trans ?_
    rw [sum_comm]
    calc _ = ∑ i, ind (i ∉ good) * ∑ y ∈ UV, ind (EndOf R i (pr y)) := sum_congr rfl fun i _ => (mul_sum ..).symm
      _ ≤ ∑ i, ind (i ∉ good) * (2 * B : ℕ) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h2 i) (ind_nonneg _)
      _ = _ := by
        rw [← sum_mul, sum_ind, Set.ncard_eq_toFinset_card']
        have : (univ.filter fun i => i ∉ good) = goodᶜ.toFinset := by ext i; simp
        rw [this]; push_cast; ring
  -- the sign defect
  set Dsl : ℚ := ∑ j : Fin (H * m), |∑ i, surp R UV i * ind (g i = j)| with hDsl
  set Δ : ℚ := M * ((M + 1 : ℕ) * (M + 1 : ℕ)) + (Dsl + 2 * B * (N * (B * (2 * B))) / T + C₁) + 4 * B * (goodᶜ.ncard : ℕ) with hΔ
  have hdef : ∑ i : Fin M, |(({e | φ e = i.castSucc ∧ ∃ r ∈ ops'.flatten, ∃ v, r.getLast? = some v ∧ e = v.2}.ncard : ℚ) -
        {e | φ e = i.castSucc ∧ ∃ r ∈ ops'.flatten, ∃ v, r.head? = some v ∧ e = v.1}.ncard)| ≤ Δ := by
    have one : ∀ t : Fin M, |(({e | φ e = t.castSucc ∧ ∃ r ∈ ops'.flatten, ∃ v, r.getLast? = some v ∧ e = v.2}.ncard : ℚ) -
        {e | φ e = t.castSucc ∧ ∃ r ∈ ops'.flatten, ∃ v, r.head? = some v ∧ e = v.1}.ncard)| ≤
        (M + 1 : ℕ) * (M + 1 : ℕ) + |∑ y ∈ UV, (ind (At (R σ) s t y.2) - ind (At (R σ) s t y.1))| +
          (∑ y ∈ UV, |ind ((φ y.2 : ℕ) = t) - ind (At (R σ) s t y.2)| + ∑ y ∈ UV, |ind ((φ y.1 : ℕ) = t) - ind (At (R σ) s t y.1)|) := by
      intro t
      have e2 := cnt2 fun e => φ e = t.castSucc
      have e1 := cnt1 fun e => φ e = t.castSucc
      have s2 : {e | φ e = t.castSucc ∧ ∃ r ∈ ops'.flatten, ∃ v, r.getLast? = some v ∧ e = v.2} =
          {e | φ e = t.castSucc ∧ ∃ r ∈ {r | r ∈ ops'.flatten}, ∃ v w, r.head? = some v ∧ r.getLast? = some w ∧ e = Prod.snd (v.1, w.2)} := by
        ext e; refine and_congr_right fun _ => exists_congr fun r => and_congr_right fun hr => ?_
        obtain ⟨v, w, a1, a2⟩ := ne r hr
        exact ⟨fun ⟨w, b1, b2⟩ => ⟨v, w, a1, b1, b2⟩, fun ⟨_, w, _, b1, b2⟩ => ⟨w, b1, b2⟩⟩
      have s1 : {e | φ e = t.castSucc ∧ ∃ r ∈ ops'.flatten, ∃ v, r.head? = some v ∧ e = v.1} =
          {e | φ e = t.castSucc ∧ ∃ r ∈ {r | r ∈ ops'.flatten}, ∃ v w, r.head? = some v ∧ r.getLast? = some w ∧ e = Prod.fst (v.1, w.2)} := by
        ext e; refine and_congr_right fun _ => exists_congr fun r => and_congr_right fun hr => ?_
        obtain ⟨v, w, a1, a2⟩ := ne r hr
        exact ⟨fun ⟨v, b1, b2⟩ => ⟨v, w, b1, a2, b2⟩, fun ⟨v, _, b1, _, b2⟩ => ⟨v, b1, b2⟩⟩
      rw [s2, s1, e2, e1]
      have d1 := hHd t.castSucc
      have ii : ∀ e, φ e = t.castSucc ↔ (φ e : ℕ) = t := fun e => by rw [Fin.ext_iff]; rfl
      have d2 : ∑ l ∈ S, (ind (φ (Prod.snd (dir Hd l)) = t.castSucc) - ind (φ (Prod.fst (dir Hd l)) = t.castSucc)) =
          ∑ l ∈ S, ((if φ (dir Hd l).2 = t.castSucc then (1 : ℚ) else 0) - if φ (dir Hd l).1 = t.castSucc then 1 else 0) := by
        refine sum_congr rfl fun l _ => ?_
        unfold ind; congr
      rw [← d2, sum_sub_distrib] at d1
      simp only [ii] at d1 ⊢
      rw [show ∀ a b c d : ℚ, a + b - (c + d) = (a - c) + (b - d) by intros; ring, add_assoc]
      refine (abs_add_le _ _).trans (add_le_add d1 ?_)
      have d3 : ∑ y ∈ UV, ind ((φ y.2 : ℕ) = t) - ∑ y ∈ UV, ind ((φ y.1 : ℕ) = t) =
          ∑ y ∈ UV, (ind (At (R σ) s t y.2) - ind (At (R σ) s t y.1)) + (∑ y ∈ UV, (ind ((φ y.2 : ℕ) = t) - ind (At (R σ) s t y.2)) -
            ∑ y ∈ UV, (ind ((φ y.1 : ℕ) = t) - ind (At (R σ) s t y.1))) := by
        simp only [sum_sub_distrib]; ring
      rw [d3]
      refine (abs_add_le _ _).trans (add_le_add_right ((abs_sub _ _).trans (add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _))) _)
    refine (sum_le_sum fun t _ => one t).trans ?_
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]
    rw [Fin.sum_univ_eq_sum_range (fun t => |∑ y ∈ UV, (ind (At (R σ) s t y.2) - ind (At (R σ) s t y.1))|) M,
      Fin.sum_univ_eq_sum_range (fun t => ∑ y ∈ UV, |ind ((φ y.2 : ℕ) = t) - ind (At (R σ) s t y.2)|) M,
      Fin.sum_univ_eq_sum_range (fun t => ∑ y ∈ UV, |ind ((φ y.1 : ℕ) = t) - ind (At (R σ) s t y.1)|) M]
    have b2 := badSum Prod.snd (fun y hy => (UVfree y hy).2) fun i => (atAgent i).1
    have b1 := badSum Prod.fst (fun y hy => (UVfree y hy).1) fun i => (atAgent i).2
    have b0 : ∑ t ∈ range M, |∑ y ∈ UV, (ind (At (R σ) s t y.2) - ind (At (R σ) s t y.1))| ≤
        Dsl + 2 * B * (N * (B * (2 * B))) / T + C₁ := by
      refine ho.trans (le_of_eq ?_)
      rw [hC₁, hDsl]; push_cast; rfl
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hΔ]; linarith
  -- the losses
  have fin : ∀ Y : Links α, Y.Finite := fun Y => Set.toFinite Y
  set b := goodᶜ.ncard with hb
  have lossT : (links Q \ G').ncard ≤ L + (E ∩ X).ncard + B * b := by
    have h1 : links Q \ G' ⊆ (links Q \ GQ) ∪ (E ∩ X) ∪ {l | ∃ i ∈ goodᶜ, l ∈ (R σ i).flatten.map cut} := by
      rintro l ⟨h1, h2⟩
      by_cases h3 : l ∈ GQ
      · by_cases h4 : l ∈ E
        · by_cases h5 : l ∈ X
          · exact .inl (.inr ⟨h4, h5⟩)
          · exact absurd (.inl ⟨h4, h5⟩) h2
        · obtain ⟨i, r, hr, v, hv, rfl⟩ := (O.all σ l).1 ⟨h3, h4⟩
          refine .inr ⟨i, fun hi => h2 (.inr ⟨i, hi, r, hr, cut_mem hv⟩), List.mem_map_of_mem (List.mem_flatten.2 ⟨r, hr, hv⟩)⟩
      · exact .inl (.inl ⟨h1, h3⟩)
    have h2 := (Set.ncard_le_ncard h1 (fin _)).trans (Set.ncard_union_le _ _)
    have h3 := Set.ncard_union_le (links Q \ GQ) (E ∩ X)
    have h4 := few_links (fun i => (R σ i).flatten.map cut) (fun i => by rw [List.length_map]; exact O.size σ i) goodᶜ
    rw [← hb] at h4
    omega
  have madeF : made R σ ≤ F'.ncard + B * b := by
    have h1 : {l | ∃ i, ∃ r ∈ R σ i, l ∈ contacts r} ⊆ F' ∪ {l | ∃ i ∈ goodᶜ, l ∈ (R σ i).flatMap contacts} := by
      rintro l ⟨i, r, hr, hl⟩
      by_cases hi : i ∈ good
      · exact .inl ⟨i, hi, r, hr, hl⟩
      · exact .inr ⟨i, hi, List.mem_flatMap.2 ⟨r, hr, hl⟩⟩
    have h2 := (Set.ncard_le_ncard h1 (fin _)).trans (Set.ncard_union_le _ _)
    have h4 := few_links (fun i => (R σ i).flatMap contacts) (fun i => (flatMap_contacts_length _).trans (O.size σ i)) goodᶜ
    rw [← hb] at h4
    unfold made; omega
  have hEX : (E \ X).ncard + (E ∩ X).ncard = E.ncard := by rw [add_comm]; exact Set.ncard_inter_add_ncard_sdiff_eq_ncard E X (fin _)
  obtain ⟨k, hk, hkb⟩ := hj α hα Q P G' GP F' (E \ X) E C ops' φ (L + (E ∩ X).ncard + B * b) Δ hQ hP (hG'Q.trans hGQ) hGP lossT
    (hLP.trans (by omega)) (Set.disjoint_of_subset_left hF'A hEA.symm) Set.sdiff_subset (hE.trans hGQ)
    (by
      have : E \ (E \ X) ⊆ E ∩ X := by rintro l ⟨h1, h2⟩; exact ⟨h1, by by_contra h3; exact h2 ⟨h1, h3⟩⟩
      have := Set.ncard_le_ncard this (fin _); omega)
    planT classT (by simp [hC]) (fun c hc r hr => by
      obtain ⟨i, -, h1⟩ := memC r (List.mem_flatten.2 ⟨c, hc, hr⟩)
      have h2 : r.length ≤ (R σ i).flatten.length := (List.sublist_flatten_of_mem h1).length_le
      exact h2.trans (O.size σ i)) planS flexS
    (by
      intro i k r hr
      have h1 : r ∈ tick (R σ) s good i := by
        have := hr.mem
        simpa [hC] using this
      exact ⟨fun v hv => φeq ⟨r, h1, .inl ⟨v, hv, rfl⟩⟩, fun v hv => φeq ⟨r, h1, .inr ⟨v, hv, rfl⟩⟩⟩)
    (by
      intro e he
      refine φlast ?_
      rintro ⟨t, ht⟩
      have htM := FrLt ht
      obtain ⟨r, hr, h1⟩ := ht
      obtain ⟨h2, h3⟩ := he r (List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨t, by simp; omega, rfl⟩, hr⟩)
      rcases h1 with ⟨v, h4, h5⟩ | ⟨v, h4, h5⟩
      exacts [h2 v h4 h5, h3 v h4 h5]) hdef
  refine ⟨k, hk.symm', hkb.trans ?_⟩
  have q1 : (made R σ : ℚ) ≤ F'.ncard + B * b := by exact_mod_cast madeF
  have q2 : ((E \ X).ncard : ℚ) + (E ∩ X).ncard = E.ncard := by exact_mod_cast hEX
  have p1 : (0 : ℚ) ≤ B * b := by positivity
  have p2 : (0 : ℚ) ≤ (E ∩ X).ncard := by positivity
  have p3 : 0 ≤ Dsl := sum_nonneg fun _ _ => abs_nonneg _
  have p4 : (0 : ℚ) ≤ 2 * B * (N * (B * (2 * B))) / T := by positivity
  have p5 : (0 : ℚ) ≤ L := by positivity
  have p6 : (0 : ℚ) ≤ b := by positivity
  rw [hΔ]
  push_cast at *
  have m1 := mul_nonneg hc p1
  have m2 := mul_nonneg hc p2
  have m3 := mul_nonneg hc p3
  have m4 := mul_nonneg hc p4
  have m5 := mul_nonneg hc p5
  have m6 := mul_nonneg hc p6
  nlinarith

end Pancake.FT.Att
