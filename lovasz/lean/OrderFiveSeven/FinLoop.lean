import OrderFiveSeven.LoopPts
import OrderFiveSeven.SixForest

/-! |ac| = |bc| = 7: a Hamilton cycle in a finite group that is given by relations, from a table for the cosets of `⟨b, c⟩`, a closed
walk `a x₀ a x₁ ⋯ = 1` and a forest around its points. (`FinForest.lean` is the same for the walk with six points; the checks are faster
here, for groups with many points.) -/

namespace OrderFiveSeven

universe u

open HardCase OrderSix PathTheorem Finset
open OrderFive (Data ac ac_mul ac_one HC)

/-- a word from a number: the digits in base 4, the last one first; 1, 2, 3 are the letters a, b, c -/
def undig : ℕ → List ℕ :=
  Nat.rec (fun _ => []) (fun _ ih n => bif Nat.beq n 0 then [] else Nat.mod (Nat.pred (Nat.mod n 4)) 3 :: force (Nat.div n 4) ih) 48
def addb (M x : ℕ) : ℕ := Nat.lor M (Nat.shiftLeft 1 x)

/-- each triple has a new point and an old point; at the end all points are reached. `M` is the set of the points reached, `r₁` and `r₂` are the
rows of the second and the third point of the first triple -/
noncomputable def growM (A : Data) (r₁ r₂ : ℕ) (S : List ℕ) : ℕ → Bool :=
  List.rec (fun M => Nat.beq (Nat.succ M) (Nat.pow 2 A.N)) (fun w _ ih M =>
    force (A.follow (undig w) 0) fun x => force (A.follow (undig w) r₁) fun y => force (A.follow (undig w) r₂) fun z =>
      (!bit M x && (bit M y || bit M z)) && force (addb (addb (addb M x) y) z) ih) S

/-- the rows `x`, `x b`, `x b c`, … -/
noncomputable def turnM (A : Data) (n : ℕ) : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool :=
  Nat.rec (fun _ _ M k => k M) (fun _ ih x g M k => force (addb M x) fun M => force (A.go x g) fun x => force (Nat.sub 3 g) fun g => ih x g M k) n
noncomputable def orbM (A : Data) (reps : List ℕ) : ℕ → Bool :=
  List.rec (fun M => Nat.beq (Nat.succ M) (Nat.pow 2 A.N)) (fun w _ ih M => force (A.follow (undig w) 0) fun x => turnM A 14 x 1 M ih) reps

noncomputable def loopRows (A : Data) (xs : List ℕ) : List ℕ := (List.range xs.length).map fun i => A.follow (lpt xs i).reverse 0

/-- the simple checks together -/
noncomputable def finL (A : Data) (xs S reps : List ℕ) : Bool :=
  ((xs.all fun x => Nat.beq x 1 || Nat.beq x 2) && (Nat.blt 3 xs.length && (Nat.blt 0 A.N && Nat.beq (2 * S.length + xs.length) A.N))) &&
    ((nodupB (loopRows A xs) && force (bits (loopRows A xs)) (growM A (A.follow [0] 0) (A.follow [0, 1] 0) S)) && orbM A reps 1)

lemma undig_lt (n : ℕ) : ∀ g ∈ undig n, g < 3 := by
  unfold undig
  generalize 48 = k
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    intro g hg
    change g ∈ (bif Nat.beq n 0 then [] else Nat.mod (Nat.pred (Nat.mod n 4)) 3 :: force (Nat.div n 4) _) at hg
    cases h : Nat.beq n 0
    · rw [h, cond_false, force_eq, List.mem_cons] at hg
      rcases hg with rfl | hg
      exacts [Nat.mod_lt _ (by norm_num), ih _ g hg]
    · rw [h] at hg; simp at hg

lemma bit_addb {M x i : ℕ} : bit (addb M x) i = true ↔ bit M i = true ∨ i = x := by
  rw [bit_eq, bit_eq, addb]
  change Nat.testBit (M ||| 1 <<< x) i = true ↔ _
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow]
  simp only [decide_eq_true_eq]; tauto

lemma full_bit {M N : ℕ} (h : Nat.beq (Nat.succ M) (Nat.pow 2 N) = true) {x : ℕ} (hx : x < N) : bit M x = true := by
  have h := Nat.eq_of_beq_eq_true h
  change M + 1 = 2 ^ N at h
  rw [bit_eq, show M = 2 ^ N - 1 by omega, Nat.testBit_two_pow_sub_one]; simpa using hx

lemma dw_succ (y : ℕ) : dw (y + 1) = dw y ++ [if y % 2 = 0 then 1 else 2] := by
  rcases Nat.even_or_odd' y with ⟨k, rfl | rfl⟩
  · have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : 2 * k / 2 = k := by omega
    simp [dw, h1, h2]
  · have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    simp [dw, h1, h2, List.replicate_succ', Nat.add_mod]

variable {A : Data}

lemma turnM_spec {u : List ℕ} {k : ℕ → Bool} : ∀ (n y M : ℕ), turnM A n (A.follow (u ++ dw y) 0) (if y % 2 = 0 then 1 else 2) M k = true →
    ∃ M', k M' = true ∧ ∀ i, bit M' i = true → bit M i = true ∨ ∃ z < y + n, i = A.follow (u ++ dw z) 0
  | 0, y, M, h => ⟨M, h, fun i hi => Or.inl hi⟩
  | n + 1, y, M, h => by
    have e0 : ∀ x g M, turnM A (n + 1) x g M k =
        force (addb M x) fun M => force (A.go x g) fun x => force (Nat.sub 3 g) fun g => turnM A n x g M k := fun _ _ _ => rfl
    rw [e0, force_eq, force_eq, force_eq] at h
    have e1 : A.go (A.follow (u ++ dw y) 0) (if y % 2 = 0 then 1 else 2) = A.follow (u ++ dw (y + 1)) 0 := by
      rw [dw_succ, ← List.append_assoc, OrderFive.Data.follow_append _ [_], OrderFive.Data.follow_cons]; rfl
    have e2 : Nat.sub 3 (if y % 2 = 0 then 1 else 2) = if (y + 1) % 2 = 0 then 1 else 2 := by
      rcases Nat.mod_two_eq_zero_or_one y with h | h <;> simp [h, Nat.add_mod]
    rw [e1, e2] at h
    obtain ⟨M', h1, h2⟩ := turnM_spec n (y + 1) _ h
    refine ⟨M', h1, fun i hi => ?_⟩
    rcases h2 i hi with h3 | ⟨z, hz, h3⟩
    · rcases bit_addb.1 h3 with h3 | h3
      exacts [Or.inl h3, Or.inr ⟨y, by omega, h3⟩]
    · exact Or.inr ⟨z, by omega, h3⟩

lemma orbM_spec {reps : List ℕ} : ∀ {M : ℕ}, orbM A reps M = true → ∀ x < A.N, bit M x = true ∨ ∃ w ∈ reps, ∃ y : ℕ, x = A.follow (undig w ++ dw y) 0 := by
  induction reps with
  | nil => exact fun h x hx => Or.inl (full_bit h hx)
  | cons w reps ih =>
    intro M h x hx
    change (force (A.follow (undig w) 0) fun x => turnM A 14 x 1 M (orbM A reps)) = true at h
    rw [force_eq] at h
    obtain ⟨M', h1, h2⟩ := turnM_spec (u := undig w) 14 0 M (by simpa [dw] using h)
    rcases ih h1 x hx with h3 | ⟨v, hv, y, h3⟩
    · rcases h2 x h3 with h3 | ⟨z, -, h3⟩
      exacts [Or.inl h3, Or.inr ⟨w, by simp, z, h3⟩]
    · exact Or.inr ⟨v, by simp [hv], y, h3⟩

/-- the three rows of a triple -/
noncomputable def triL (A : Data) (w : ℕ) : ℕ × ℕ × ℕ := (A.follow (undig w) 0, A.follow (0 :: undig w) 0, A.follow (0 :: 1 :: undig w) 0)

lemma growM_spec {X : Type u} {V : ℕ → X} {S : List ℕ} : ∀ {M : ℕ}, growM A (A.follow [0] 0) (A.follow [0, 1] 0) S M = true →
    (∀ Q : Setoid X, ∀ o, (∀ x, bit M x = true → Q (V x) o) → (∀ w ∈ S, Q (V (triL A w).1) (V (triL A w).2.1) ∧ Q (V (triL A w).1) (V (triL A w).2.2)) →
      ∀ x < A.N, Q (V x) o) ∧ (S.map fun w => (triL A w).1).Nodup ∧ ∀ w ∈ S, bit M (triL A w).1 = false := by
  induction S with
  | nil => exact fun h => ⟨fun Q o hQ _ x hx => hQ x (full_bit h hx), by simp, by simp⟩
  | cons w S ih =>
    intro M h
    change (force _ fun x => force _ fun y => force _ fun z => (!bit M x && (bit M y || bit M z)) &&
      force (addb (addb (addb M x) y) z) (growM A (A.follow [0] 0) (A.follow [0, 1] 0) S)) = true at h
    rw [force_eq, force_eq, force_eq, force_eq, ← Data.follow_append, ← Data.follow_append] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨i1, i2, i3⟩ := ih h3
    have b3 : ∀ x, bit (addb (addb (addb M (triL A w).1) (triL A w).2.1) (triL A w).2.2) x = true ↔
        ((bit M x = true ∨ x = (triL A w).1) ∨ x = (triL A w).2.1) ∨ x = (triL A w).2.2 := fun x => by rw [bit_addb, bit_addb, bit_addb]
    refine ⟨fun Q o hQ hS => i1 Q o ?_ fun v hv => hS v (List.mem_cons_of_mem _ hv), ?_, ?_⟩
    · obtain ⟨g1, g2⟩ := hS w (List.mem_cons_self ..)
      have g0 : Q (V (triL A w).1) o := by
        rcases h2 with h2 | h2
        exacts [Q.trans g1 (hQ _ h2), Q.trans g2 (hQ _ h2)]
      intro x hx
      rcases (b3 x).1 hx with ((hx | rfl) | rfl) | rfl
      exacts [hQ x hx, g0, Q.trans (Q.symm g1) g0, Q.trans (Q.symm g2) g0]
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun h => ?_, i2⟩
      obtain ⟨v, hv, e⟩ := List.mem_map.1 h
      have h4 := i3 v hv
      rw [e] at h4
      exact absurd ((b3 _).2 (Or.inl (Or.inl (Or.inr rfl)))) (by rw [Bool.not_eq_true]; exact h4)
    · intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact h1
      · have h4 := i3 v hv
        by_contra h5
        rw [Bool.not_eq_false] at h5
        exact absurd ((b3 _).2 (Or.inl (Or.inl (Or.inl h5)))) (by rw [Bool.not_eq_true]; exact h4)

section
variable {G : Type u} [Group G] {a b c : G} {R : List (List ℕ)} {xs S reps : List ℕ}

/-- **A forest around the loop, from the table.** -/
theorem loop_table [Fintype G] (hA : A.Ok (base 7 7 ++ R) [[1], [2]]) (F : finL A xs S reps = true)
    (I : TheoremD.Invs a b c) (hB : ∀ w ∈ base 7 7, ev a b c w = 1)
    (hR : ∀ w ∈ R, ev a b c w = 1) (hgen : Subgroup.closure {a, b, c} = ⊤) (hw : ev a b c (wL xs) = 1) {D : Subgroup G}
    (hD : D = Subgroup.closure {b, c}) (hreps : ∀ w ∈ reps, ev a b c (undig w) ∉ D) :
    LoopForest a b c D xs := by
  classical
  simp only [finL, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq, force_eq] at F
  obtain ⟨⟨f1, f2, f3, f4⟩, ⟨f5, f6⟩, f7⟩ := F
  have mb : b ∈ D := by rw [hD]; exact Subgroup.subset_closure (by simp)
  have mc : c ∈ D := by rw [hD]; exact Subgroup.subset_closure (by simp)
  have fixD : ∀ d ∈ D, ac (((1 : G) : G ⧸ D)) d = ((1 : G) : G ⧸ D) := fun d hd => by
    rw [ac, Pts.smul_mk, mul_one]; exact QuotientGroup.eq.2 (by simpa using hd)
  obtain ⟨V, h0, H⟩ := hA.spec I.a2 I.b2 I.c2 (fun w hw => (List.mem_append.1 hw).elim (hB w) (hR w)) (((1 : G) : G ⧸ D)) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact fixD _ (by simpa [ev_cons] using mb)
    · exact fixD _ (by simpa [ev_cons] using mc))
  have hV : ∀ w : List ℕ, (∀ g ∈ w, g < 3) → V (A.follow w 0) = (((ev a b c w)⁻¹ : G) : G ⧸ D) := fun w hw => by
    rw [H.follow hA hw f3, h0, ac, Pts.smul_mk, mul_one]
  have flt : ∀ w : List ℕ, (∀ g ∈ w, g < 3) → A.follow w 0 < A.N := fun w hw => hA.follow_lt hw f3
  have dl : ∀ y, ∀ g ∈ dw y, g < 3 := by
    intro y g hg
    simp only [dw, List.mem_append, List.mem_flatten, List.mem_replicate] at hg
    rcases hg with ⟨l, ⟨-, rfl⟩, h⟩ | ⟨-, rfl⟩
    · simp at h; omega
    · norm_num
  -- the rows other than the first are not the first point
  have orb : ∀ m < A.N, m ≠ 0 → ∃ w y, w ∈ reps ∧ A.follow (undig w ++ dw y) 0 = m := by
    intro m hm hm0
    rcases orbM_spec f7 m hm with h | ⟨w, hw, y, h⟩
    · rw [bit_eq, Nat.testBit_one_eq_true_iff_self_eq_zero] at h; exact (hm0 h).elim
    · exact ⟨w, y, hw, h.symm⟩
  have wl : ∀ w y, ∀ g ∈ undig w ++ dw y, g < 3 := fun w y g hg =>
    (List.mem_append.1 hg).elim (undig_lt w g) (dl y g)
  have ne0 : ∀ m < A.N, m ≠ 0 → V m ≠ V 0 := by
    intro m hm hm0 h
    obtain ⟨w, y, hw, rfl⟩ := orb m hm hm0
    rw [hV _ (wl w y), h0] at h
    have h1 := QuotientGroup.eq.1 h
    rw [inv_inv, mul_one, ev_append] at h1
    exact hreps w hw ((Subgroup.mul_mem_cancel_right _ (by rw [hD]; exact dw_mem y)).1 h1)
  have inj : ∀ i < A.N, ∀ j < A.N, V i = V j → i = j := by
    intro i hi j hj h
    obtain ⟨u, hu, hj0⟩ : ∃ u : List ℕ, (∀ g ∈ u, g < 3) ∧ A.follow u 0 = j := by
      by_cases h : j = 0
      · exact ⟨[], by simp, h.symm⟩
      · obtain ⟨w, y, hw, h⟩ := orb j hj h; exact ⟨_, wl w y, h⟩
    have hr : ∀ g ∈ u.reverse, g < 3 := fun g hg => hu g (List.mem_reverse.1 hg)
    have e1 : A.follow u.reverse j = 0 := by rw [← hj0]; exact hA.follow_reverse hu f3
    have e2 : V (A.follow u.reverse i) = V 0 := by
      rw [H.follow hA hr hi, h, ← H.follow hA hr hj, e1]
    have e3 : A.follow u.reverse i = 0 := by
      by_contra h3; exact ne0 _ (hA.follow_lt hr hi) h3 e2
    have e4 := hA.follow_reverse hr hi
    rw [List.reverse_reverse, e3, hj0] at e4
    exact e4.symm
  have surj : ∀ p : G ⧸ D, ∃ x < A.N, V x = p := by
    intro p
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
    obtain ⟨w, hw, e⟩ := exists_word I hgen g⁻¹
    exact ⟨_, flt w hw, by rw [hV w hw, e, inv_inv]⟩
  have hN : Nat.card (G ⧸ D) = A.N := by
    rw [← Nat.card_fin A.N]
    refine (Nat.card_congr (Equiv.ofBijective (fun x : Fin A.N => V x) ⟨fun x y h => Fin.ext (inj _ x.2 _ y.2 h), fun p => ?_⟩)).symm
    obtain ⟨x, hx, h⟩ := surj p
    exact ⟨⟨x, hx⟩, h⟩
  -- the points of the loop
  have lw : ∀ i ≤ xs.length, HardCase.walk a (lx b c xs) i = ev a b c (lpt xs i) := by
    intro i hi
    induction i with
    | zero => simp [HardCase.walk, lpt, wL]
    | succ i ih =>
      have h : lpt xs (i + 1) = lpt xs i ++ [0, xs[i]] := by
        rw [lpt, lpt, List.take_add_one, List.getElem?_eq_getElem (by omega), wL, List.flatMap_append]; rfl
      have h2 : ev a b c [0, xs[i]] = a * lx b c xs i := by
        have e : isC xs i = Nat.beq xs[i] 2 := by rw [isC, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
        rw [lx, e]
        rcases f1 _ (List.getElem_mem (by omega : i < xs.length)) with h | h <;> rw [h] <;> simp [ev_cons]
      rw [HardCase.walk, ih (by omega), h, ev_append, h2, mul_assoc]
  have ll : ∀ i, ∀ g ∈ (lpt xs i).reverse, g < 3 := by
    intro i g hg
    simp only [List.mem_reverse, lpt, wL, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hg
    obtain ⟨x, hx, rfl | rfl⟩ := hg
    · norm_num
    · rcases f1 _ (List.mem_of_mem_take hx) with h | h <;> omega
  have hz : ∀ i < xs.length, V (A.follow (lpt xs i).reverse 0) = (HardCase.walk a (lx b c xs) i : G) := fun i hi => by
    rw [hV _ (ll i), OrderFive.ev_rev I, inv_inv, lw i hi.le]
  have hnd := nodupB_spec f5
  have W : ShortWalk a b c D xs.length (lx b c xs) := by
    refine ⟨fun i => lx_mem xs i, by rw [lw _ le_rfl, lpt, List.take_length, hw], fun i hi j hj h => ?_⟩
    rw [← hz i hi, ← hz j hj] at h
    have h := inj _ (flt _ (ll i)) _ (flt _ (ll j)) h
    exact List.inj_on_of_nodup_map hnd (List.mem_range.2 hi) (List.mem_range.2 hj) h
  have hmem : ∀ {p : G ⧸ D}, p ∈ walkPoints a D xs.length (lx b c xs) ↔ ∃ x ∈ loopRows A xs, V x = p := by
    intro p
    rw [mem_walkPoints]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨_, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩, hz i hi⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact ⟨i, List.mem_range.1 hi, hz i (List.mem_range.1 hi)⟩
  have tr : ∀ w : ℕ, V (triL A w).1 = (((ev a b c (undig w))⁻¹ : G) : G ⧸ D) ∧
      V (triL A w).2.1 = (((ev a b c (undig w))⁻¹ * a : G) : G ⧸ D) ∧ V (triL A w).2.2 = (((ev a b c (undig w))⁻¹ * b * a : G) : G ⧸ D) := by
    intro w
    have hw := undig_lt w
    have ia := inv_eq_of_mul_eq_one_left I.a2
    have ib := inv_eq_of_mul_eq_one_left I.b2
    refine ⟨hV _ hw, ?_, ?_⟩
    · refine (hV (0 :: undig w) fun g hg => ?_).trans ?_
      · rcases List.mem_cons.1 hg with rfl | h; exacts [by norm_num, hw g h]
      · rw [ev_cons, mul_inv_rev, let0, ia]
    · refine (hV (0 :: 1 :: undig w) fun g hg => ?_).trans ?_
      · rcases List.mem_cons.1 hg with rfl | h
        · norm_num
        · rcases List.mem_cons.1 h with rfl | h; exacts [by norm_num, hw g h]
      · rw [ev_cons, ev_cons, mul_inv_rev, mul_inv_rev, let0, let1, ia, ib]
  obtain ⟨g1, g2, -⟩ := growM_spec (V := V) f6
  have nd : (S.map fun w => (ev a b c (undig w))⁻¹).Nodup := by
    refine List.Nodup.of_map (fun g : G => (g : G ⧸ D)) ?_
    rw [List.map_map]
    have e : S.map ((fun g : G => (g : G ⧸ D)) ∘ fun w => (ev a b c (undig w))⁻¹) = (S.map fun w => (triL A w).1).map V := by
      rw [List.map_map]; exact List.map_congr_left fun w hw => (tr w).1.symm
    rw [e]
    refine List.Nodup.map_on ?_ g2
    intro x hx y hy h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hy
    exact inj _ (flt _ (undig_lt w)) _ (flt _ (undig_lt w')) h
  refine ⟨W, by omega, (S.map fun w => (ev a b c (undig w))⁻¹).toFinset, ?_, ?_⟩
  · intro Q hQ
    have hz0 : V 0 ∈ ((walkPoints a D xs.length (lx b c xs) : Finset (G ⧸ D)) : Set (G ⧸ D)) := by
      refine mem_coe.2 (mem_walkPoints.2 ⟨0, by omega, ?_⟩)
      rw [h0]; rfl
    have hall := g1 Q (V 0) (fun x hx => by
      rw [bit_eq, testBit_bits] at hx
      exact hQ.1 _ (mem_coe.2 (hmem.2 ⟨x, hx, rfl⟩)) _ hz0) (fun w hw => by
      obtain ⟨e1, e2, e3⟩ := tr w
      rw [e1, e2, e3]
      exact hQ.2 _ (List.mem_toFinset.2 (List.mem_map.2 ⟨w, hw, rfl⟩)))
    intro p q
    obtain ⟨x, hx, rfl⟩ := surj p
    obtain ⟨y, hy, rfl⟩ := surj q
    exact Q.trans (hall x hx) (Q.symm (hall y hy))
  · rw [List.toFinset_card_of_nodup nd, List.length_map, hN, W.card_points]; exact f4

end

/-- the words that are 1 if a word of `reps` is in `⟨b, c⟩` -/
def repW (reps : List ℕ) : List (List ℕ) := reps.flatMap fun w => (List.range 14).map fun y => undig w ++ (dw y).reverse
lemma rel_snoc {G : Type u} [Group G] {a b c : G} {R : List (List ℕ)} {w : List ℕ} (h : ∀ v ∈ R, ev a b c v = 1) (e : ev a b c w = 1) :
    ∀ v ∈ R ++ [w], ev a b c v = 1 := fun v hv => by
  rcases List.mem_append.1 hv with hv | hv
  exacts [h v hv, by rw [List.mem_singleton.1 hv]; exact e]
/-- the walk fixes the points `⟨b, c⟩` and `a⟨b, c⟩` -/
noncomputable def closeB (A : Data) (xs : List ℕ) : Bool :=
  Nat.beq (A.follow (wL xs) 0) 0 && Nat.beq (A.follow (wL xs) (A.follow [0] 0)) (A.follow [0] 0)

/-- **A finite group with exceptions.** There is a forest around the loop, or one of the words of `X` is 1. -/
theorem fin_loop {G : Type u} [Group G] [Fintype G] {a b c : G} {χ : G →* ℤˣ} (O : OkS a b c 7 7) (X3 : Odd3 χ a b c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) {D : Subgroup G} (hD : D = Subgroup.closure {b, c}) {R X : List (List ℕ)} {xs S reps : List ℕ}
    (hA : A.Ok (base 7 7 ++ R) [[1], [2]]) (F : finL A xs S reps = true) (hw : closeB A xs = true)
    (hC : ∃ cs, runL 7 7 R (((repW reps).filter (okP X)).map fun w => [w]) cs = true) (hR : ∀ w ∈ R, ev a b c w = 1) :
    LoopForest a b c D xs ∨ ∃ x ∈ X, ev a b c x = 1 := by
  subst hD
  have I := O.I
  have hB := base_ok I O.h3 O.hl O.hm
  by_cases hX : ∀ w ∈ X, ev a b c w ≠ 1
  swap
  · push Not at hX; exact Or.inr hX
  left
  have hlt : ∀ g ∈ wL xs, g < 3 := by
    have F' := F
    simp only [finL, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Nat.beq_eq] at F'
    intro g hg
    simp only [wL, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hg
    obtain ⟨x, hx, rfl | rfl⟩ := hg
    · norm_num
    · rcases F'.1.1 _ hx with h | h <;> omega
  have f3 : 0 < A.N := by
    simp only [finL, Bool.and_eq_true, Nat.blt_eq] at F; exact F.1.2.2.1
  have hw1 : ev a b c (wL xs) = 1 := by
    have fixD : ∀ d ∈ Subgroup.closure {b, c}, ac (((1 : G) : G ⧸ Subgroup.closure {b, c})) d = ((1 : G) : G ⧸ Subgroup.closure {b, c}) := fun d hd => by
      rw [ac, Pts.smul_mk, mul_one]; exact QuotientGroup.eq.2 (by simpa using hd)
    obtain ⟨V, h0, H⟩ := hA.spec I.a2 I.b2 I.c2 (fun w hw => (List.mem_append.1 hw).elim (hB w) (hR w)) (((1 : G) : G ⧸ Subgroup.closure {b, c})) (by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact fixD _ (by simpa [ev_cons] using Subgroup.subset_closure (show b ∈ ({b, c} : Set G) by simp))
      · exact fixD _ (by simpa [ev_cons] using Subgroup.subset_closure (show c ∈ ({b, c} : Set G) by simp)))
    simp only [closeB, Bool.and_eq_true, Nat.beq_eq] at hw
    have l0 : ∀ g ∈ [0], g < 3 := by simp
    have e1 := H.follow hA hlt f3
    have e2 := H.follow hA hlt (hA.follow_lt l0 f3)
    have e3 := H.follow hA l0 f3
    rw [hw.1, h0, ac, Pts.smul_mk, mul_one] at e1
    rw [hw.2, e3, h0, ac, ac, Pts.smul_mk, Pts.smul_mk, mul_one] at e2
    have e1 := QuotientGroup.eq.1 e1
    have e2 := QuotientGroup.eq.1 e2
    rw [inv_one, one_mul] at e1
    have e1 := inv_mem_iff.1 e1
    have ia := inv_eq_of_mul_eq_one_left I.a2
    rw [show ev a b c [0] = a by simp [ev_cons], ia, ia] at e2
    have e2 := inv_mem_iff.2 e2
    rw [mul_inv_rev, mul_inv_rev, inv_inv, ia] at e2
    exact O.free _ e1 e2
  refine loop_table hA F I hB hR hgen hw1 rfl fun w hw h => ?_
  obtain ⟨y, hy, e⟩ := exists_dw I (by rw [O.hm]; norm_num) h
  rw [O.hm] at hy
  refine not_words O X3 hR hX hC (w := undig w ++ (dw y).reverse) ?_ (fun g hg => ?_) ?_
  · exact List.mem_flatMap.2 ⟨w, hw, List.mem_map.2 ⟨y, List.mem_range.2 hy, rfl⟩⟩
  · rcases List.mem_append.1 hg with hg | hg
    exacts [undig_lt w g hg, dw_lt3 y hy g (List.mem_reverse.1 hg)]
  · rw [ev_append, OrderFive.ev_rev I, e, mul_inv_cancel]

/-- the same for a Hamilton cycle -/
theorem fin_side {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G} {χ : G →* ℤˣ} (O : OkS a b c 7 7) (X3 : Odd3 χ a b c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) {R X : List (List ℕ)} {xs S reps : List ℕ}
    (hA : A.Ok (base 7 7 ++ R) [[1], [2]]) (F : finL A xs S reps = true) (hw : closeB A xs = true)
    (hC : ∃ cs, runL 7 7 R (((repW reps).filter (okP X)).map fun w => [w]) cs = true) (hR : ∀ w ∈ R, ev a b c w = 1) :
    HC a b c ∨ ∃ x ∈ X, ev a b c x = 1 :=
  (fin_loop O X3 hgen rfl hA F hw hC hR).imp_left fun h => h.hamilton O.I O.h3

end OrderFiveSeven

#print axioms OrderFiveSeven.fin_side
