import Shifts.Around

/-!
# The main case: joining the orbits of the centralizer of a transposition

`r ∈ D` moves `x`. The orbits of `cen D r` are joined along a path that contains all orbits of points
moved by `r` and the orbits of points fixed by `r` that are hard to insert (`r` is central there). The
other orbits are inserted into the last orbit of points moved by `r`.
-/

open Equiv
open scoped Classical

namespace Shifts
open Sympl

/-- A path through two kinds of things, in which one of two neighbours is always of the first kind. -/
lemma exists_chain {X : Type*} (M : X → Prop) : ∀ (n : ℕ) (R : Finset X), R.card = n →
    ∀ (p : ℕ → X) (m : ℕ), (∀ i < m, M (p i) ∨ M (p (i + 1))) → (∀ i j, i < j → j ≤ m → p i ≠ p j) →
      (∀ i ≤ m, p i ∉ R) →
      (R.filter fun a => ¬ M a).card ≤ (R.filter fun a => M a).card + (if M (p m) then 1 else 0) →
      ∃ (p' : ℕ → X) (m' : ℕ), (p' 0 = p 0) ∧ (∀ i < m', M (p' i) ∨ M (p' (i + 1))) ∧
        (∀ i j, i < j → j ≤ m' → p' i ≠ p' j) ∧
        ∀ x, (∃ i ≤ m', p' i = x) ↔ (∃ i ≤ m, p i = x) ∨ x ∈ R := by
  intro n
  induction n with
  | zero =>
    intro R hR p m h1 h2 _ _
    rw [Finset.card_eq_zero] at hR
    exact ⟨p, m, rfl, h1, h2, fun x => by simp [hR]⟩
  | succ n ih =>
    intro R hR p m h1 h2 h3 h4
    -- the next one
    obtain ⟨a, haR, ha1, ha2⟩ : ∃ a ∈ R, (M (p m) ∨ M a) ∧
        ((R.erase a).filter fun a => ¬ M a).card ≤
          ((R.erase a).filter fun a => M a).card + (if M a then 1 else 0) := by
      have e1 : ∀ a ∈ R, M a → ((R.erase a).filter fun a => M a).card + 1 = (R.filter fun a => M a).card ∧
          ((R.erase a).filter fun a => ¬ M a) = R.filter fun a => ¬ M a := by
        intro a ha hM
        constructor
        · rw [Finset.filter_erase, Finset.card_erase_add_one (Finset.mem_filter.2 ⟨ha, hM⟩)]
        · rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
          simp [hM]
      have e2 : ∀ a ∈ R, ¬ M a → ((R.erase a).filter fun a => ¬ M a).card + 1 =
          (R.filter fun a => ¬ M a).card ∧ ((R.erase a).filter fun a => M a) = R.filter fun a => M a := by
        intro a ha hM
        constructor
        · rw [Finset.filter_erase, Finset.card_erase_add_one (Finset.mem_filter.2 ⟨ha, hM⟩)]
        · rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
          simp [hM]
      by_cases hm : M (p m)
      · by_cases hex : ∃ a ∈ R, ¬ M a
        · obtain ⟨a, ha, hMa⟩ := hex
          refine ⟨a, ha, Or.inl hm, ?_⟩
          obtain ⟨b1, b2⟩ := e2 a ha hMa
          rw [b2]; simp only [hm, hMa, ite_true, ite_false] at h4 ⊢; omega
        · push Not at hex
          obtain ⟨a, ha⟩ : R.Nonempty := Finset.card_pos.1 (by omega)
          refine ⟨a, ha, Or.inl hm, ?_⟩
          have : ((R.erase a).filter fun a => ¬ M a) = ∅ :=
            Finset.filter_eq_empty_iff.2 fun b hb h => h (hex b (Finset.mem_of_mem_erase hb))
          rw [this]; simp
      · have h5 := Finset.card_filter_add_card_filter_not (s := R) (fun a => M a)
        simp only [hm, ite_false] at h4
        obtain ⟨a, ha⟩ : (R.filter fun a => M a).Nonempty := Finset.card_pos.1 (by omega)
        rw [Finset.mem_filter] at ha
        refine ⟨a, ha.1, Or.inr ha.2, ?_⟩
        obtain ⟨b1, b2⟩ := e1 a ha.1 ha.2
        rw [b2]; simp only [ha.2, ite_true]; omega
    let p₁ : ℕ → X := fun i => if i ≤ m then p i else a
    have q1 : ∀ i ≤ m, p₁ i = p i := fun i hi => by simp [p₁, hi]
    have q2 : p₁ (m + 1) = a := by simp [p₁]
    obtain ⟨p', m', g1, g2, g3, g4⟩ := ih (R.erase a) (by rw [Finset.card_erase_of_mem haR]; omega) p₁ (m + 1)
      (fun i hi => by
        rcases Nat.lt_or_ge i m with h | h
        · rw [q1 i (by omega), q1 (i + 1) (by omega)]; exact h1 i h
        · obtain rfl : i = m := by omega
          rw [q1 i le_rfl, q2]; exact ha1)
      (fun i j hij hj => by
        rw [q1 i (by omega)]
        rcases Nat.lt_or_ge m j with h | h
        · obtain rfl : j = m + 1 := by omega
          rw [q2]; exact fun e => h3 i (by omega) (e ▸ haR)
        · rw [q1 j h]; exact h2 i j hij h)
      (fun i hi => by
        rcases Nat.lt_or_ge m i with h | h
        · obtain rfl : i = m + 1 := by omega
          rw [q2]; simp
        · rw [q1 i h]; exact fun e => h3 i h (Finset.mem_of_mem_erase e))
      (by rw [q2]; exact ha2)
    refine ⟨p', m', by rw [g1, q1 0 (by omega)], g2, g3, fun x => ?_⟩
    rw [g4 x, Finset.mem_erase]
    constructor
    · rintro (⟨i, hi, rfl⟩ | h)
      · rcases Nat.lt_or_ge m i with h | h
        · obtain rfl : i = m + 1 := by omega
          rw [q2]; exact Or.inr haR
        · exact Or.inl ⟨i, h, (q1 i h).symm⟩
      · exact Or.inr h.2
    · rintro (⟨i, hi, rfl⟩ | h)
      · exact Or.inl ⟨i, by omega, q1 i hi⟩
      · by_cases hx : x = a
        · exact Or.inl ⟨m + 1, le_rfl, by rw [q2, hx]⟩
        · exact Or.inr ⟨hx, h⟩

section
variable {G V : Type*} [Group G] [MulAction G V] {S : Set G} {H K : Subgroup G}

/-- **Leaves.** The sets `P i` can be inserted into every step of `M`. If there are at most as many of them
as unused steps, they can all be inserted. -/
lemma insert_leaves [Finite V] {ι : Type*} (P : ι → Set V) (x : V) (M : Set V) (F : Finset ι) :
    ∀ {U E : Set V} {σ : Perm V}, Tour S K U σ → E ⊆ U → x ∈ U →
    (∀ w ∈ E, w ∈ M ∧ w ≠ x ∧ ∃ t ∈ S, t ∈ H ∧ σ w = t • w) →
    (∀ i ∈ F, ∀ z ∈ P i, z ∉ U) → (∀ i ∈ F, ∀ j ∈ F, i ≠ j → ∀ z ∈ P i, z ∉ P j) →
    (∀ i ∈ F, ∀ w ∈ M, ∀ t ∈ S, t ∈ H → ∃ ν, Tour S K (P i) ν ∧ ∃ b ∈ P i,
      (∃ s ∈ S, s ∈ K ∧ ν b = s • w) ∧ ∃ s ∈ S, s ∈ K ∧ t • w = s • b) →
    F.card ≤ E.ncard → ∃ σ' : Perm V, Tour S K (U ∪ {z | ∃ i ∈ F, z ∈ P i}) σ' ∧ σ' x = σ x := by
  induction F using Finset.induction_on with
  | empty => intro U E σ h _ _ _ _ _ _ _; exact ⟨σ, by simpa using h, rfl⟩
  | insert i F hiF ih =>
    intro U E σ hσ hEU hx hE hdU hdP hP hcard
    rw [Finset.card_insert_of_notMem hiF] at hcard
    obtain ⟨w, hwE⟩ := (Set.ncard_pos (Set.toFinite E)).1 (by omega)
    obtain ⟨hwM, hwx, t, ht, htH, hσw⟩ := hE w hwE
    obtain ⟨ν, hν, b, hb, hb1, hb2⟩ := hP i (Finset.mem_insert_self _ _) w hwM t ht htH
    obtain ⟨σ', g1, -, -, g4, -⟩ := hσ.insert hν (hdU i (Finset.mem_insert_self _ _)) (hEU hwE) hb hb1
      (by rw [hσw]; exact hb2)
    obtain ⟨σ'', f1, f2⟩ := ih (U := U ∪ P i) (E := E \ {w}) g1
      (fun z hz => Or.inl (hEU hz.1)) (Or.inl hx)
      (fun z hz => by
        obtain ⟨a1, a2, a3⟩ := hE z hz.1
        rw [g4 z (hEU hz.1) hz.2]; exact ⟨a1, a2, a3⟩)
      (fun j hj z hz => by
        rintro (h | h)
        · exact hdU j (Finset.mem_insert_of_mem hj) z hz h
        · exact hdP j (Finset.mem_insert_of_mem hj) i (Finset.mem_insert_self _ _)
            (fun e => hiF (e ▸ hj)) z hz h)
      (fun j hj k hk => hdP j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
      (fun j hj => hP j (Finset.mem_insert_of_mem hj))
      (by rw [Set.ncard_sdiff_singleton_of_mem hwE]; omega)
    refine ⟨σ'', ?_, by rw [f2, g4 x hx hwx.symm]⟩
    have : U ∪ {z | ∃ j ∈ insert i F, z ∈ P j} = U ∪ P i ∪ {z | ∃ j ∈ F, z ∈ P j} := by
      ext z
      simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_insert, exists_eq_or_imp, or_assoc]
    rw [this]; exact f1

end

section main
variable {G V : Type*} [Group G] [MulAction G V] {D : Set G}

/-- **The main case.** `D` is one class of 3-transpositions of symplectic type, without blocks that an
element of `D` could preserve, and without twins that are central in the stabilizer of a point. If the
orbits of the groups `cen D d` have tours through each edge, so has `V`. -/
theorem main_case [Finite G] [Finite V] [MulAction.IsPretransitive G V] (hD : Sympl D)
    (hex : ∀ d ∈ D, ∃ w ∈ D, ¬ Commute w d) (hb : NoBlocks D V) (hgen : Subgroup.closure D = ⊤)
    (hclass : ∀ d ∈ D, ∀ e ∈ D, ∃ g : G, g * d * g⁻¹ = e)
    (htw : ∀ v : V, ∀ e ∈ D, e • v = v → ∀ e' ∈ D, e' • v = v → (∀ f ∈ D, f • v = v → Commute f e) →
      (∀ f ∈ D, f • v = v → Commute f e') → (∀ z ∈ D, Commute z e ↔ Commute z e') → e = e')
    {r : G} (hr : r ∈ D) (hfull : EdgeFull (insert 1 D) (cen D r) V) {x : V} (hrx : r • x ≠ x) :
    ∃ σ : Perm V, Tour (insert 1 D) ⊤ (Set.univ : Set V) σ ∧ σ x = r • x := by
  set H := cen D r with hH
  set S : Set G := insert 1 D with hS
  have hS1 : (1 : G) ∈ S := Or.inl rfl
  have hDS : ∀ s ∈ D, s ∈ S := fun s hs => Or.inr hs
  have hSi : ∀ s ∈ S, s⁻¹ ∈ S := by
    rintro s (rfl | hs)
    · rw [inv_one]; exact hS1
    · rw [hD.inv hs]; exact hDS s hs
  have hSc : ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S := by
    rintro g s (rfl | hs)
    · rw [mul_one, mul_inv_cancel]; exact hS1
    · exact hDS _ (hD.conj g s hs)
  have hrH : r ∈ H := mem_cen hr (.refl _)
  have hgenH : H ≤ Subgroup.closure (S ∩ H) :=
    (Subgroup.closure_le _).2 fun t ht => Subgroup.subset_closure ⟨hDS t ht.1, mem_cen ht.1 ht.2⟩
  let X := Quotient (MulAction.orbitRel H V)
  let mk : V → X := Quotient.mk''
  have hmk : ∀ v w : V, mk v = mk w ↔ v ∈ MulAction.orbit H w := fun v w => by
    show Quotient.mk'' v = Quotient.mk'' w ↔ _
    rw [Quotient.eq'']; exact MulAction.orbitRel_apply
  have : Fintype X := Fintype.ofFinite X
  -- points moved by `r`, and points fixed by `r` in which `r` is central
  have hinv1 : ∀ v w, mk v = mk w → (r • v = v ↔ r • w = w) := by
    intro v w h
    obtain ⟨⟨k, hk⟩, rfl⟩ := (hmk v w).1 h
    have hc := (cen_commute hk).eq
    show r • k • w = k • w ↔ _
    rw [smul_smul, ← hc, mul_smul, smul_left_cancel_iff]
  have hinv2 : ∀ v w, mk v = mk w → (∀ f ∈ D, f • v = v → Commute f r) →
      ∀ f ∈ D, f • w = w → Commute f r := by
    intro v w h hv f hf hfw
    obtain ⟨⟨k, hk⟩, rfl⟩ := (hmk v w).1 h
    have h1 := hv (k * f * k⁻¹) (hD.conj k f hf) (by
      show (k * f * k⁻¹) • k • w = k • w
      rw [smul_smul, inv_mul_cancel_right, mul_smul, hfw])
    have h2 : k * r * k⁻¹ = r := by rw [(cen_commute hk).eq, mul_inv_cancel_right]
    rw [← h2, Commute.conj_iff] at h1
    exact h1
  let Mov : X → Prop := fun Y => ∃ v, mk v = Y ∧ r • v ≠ v
  let Com : X → Prop := fun Y => ∃ v, mk v = Y ∧ r • v = v ∧ ∀ f ∈ D, f • v = v → Commute f r
  have hMov : ∀ v, Mov (mk v) ↔ r • v ≠ v := by
    intro v
    constructor
    · rintro ⟨w, h, hw⟩ h'; exact hw ((hinv1 w v h).2 h')
    · intro h; exact ⟨v, rfl, h⟩
  -- the orbits on the path: all `Mov`, and the `Com` with at least two points
  let Big : X → Prop := fun Y => ∃ v, mk v = Y ∧ ∃ h ∈ H, h • v ≠ v
  have hBig : ∀ v, Big (mk v) → ∃ h ∈ H, h • v ≠ v := by
    rintro v ⟨w, h, k, hk, hkw⟩
    by_contra hc
    push Not at hc
    obtain ⟨⟨l, hl⟩, rfl⟩ := (hmk w v).1 h
    apply hkw
    show k • l • v = l • v
    rw [hc l hl, hc k hk]
  let R : Finset X := Finset.univ.filter fun Y => Y ≠ mk x ∧ (Mov Y ∨ (Com Y ∧ Big Y))
  have hR : ∀ Y, Y ∈ R ↔ Y ≠ mk x ∧ (Mov Y ∨ (Com Y ∧ Big Y)) := fun Y => by simp [R]
  have hxM : Mov (mk x) := (hMov x).2 hrx
  have hcount : (R.filter fun Y => ¬ Mov Y).card ≤ (R.filter fun Y => Mov Y).card + 1 := by
    have h1 := card_central_le hD hex hgen hclass htw hr
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Fintype.card_subtype] at h1
    have h2 : (R.filter fun Y => ¬ Mov Y) ⊆ Finset.univ.filter fun Y => Com Y := by
      intro Y hY
      rw [Finset.mem_filter, hR] at hY
      rcases hY.1.2 with h | h
      · exact absurd h hY.2
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h.1⟩
    have h3 : (Finset.univ.filter fun Y => Mov Y) ⊆ insert (mk x) (R.filter fun Y => Mov Y) := by
      intro Y hY
      rw [Finset.mem_filter] at hY
      by_cases h : Y = mk x
      · rw [h]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨(hR Y).2 ⟨h, Or.inl hY.2⟩, hY.2⟩)
    have h4 := Finset.card_le_card h2
    have h5 := (Finset.card_le_card h3).trans (Finset.card_insert_le _ _)
    exact h4.trans (h1.trans h5)
  obtain ⟨p', m, g1, g2, g3, g4⟩ := exists_chain Mov _ R rfl (fun _ => mk x) 0
    (fun i hi => absurd hi (by omega)) (fun i j hij hj => absurd hij (by omega))
    (fun i _ h => ((hR _).1 h).1 rfl) (by simpa [hxM] using hcount)
  have hout : ∀ Y : X, mk Y.out = Y := fun Y => Quotient.out_eq' Y
  let pV : ℕ → V := fun i => if i = 0 then x else (p' i).out
  have hpV0 : pV 0 = x := by simp [pV]
  have hpV : ∀ i, mk (pV i) = p' i := by
    intro i
    by_cases h : i = 0
    · rw [h, hpV0]; exact g1.symm
    · have : pV i = (p' i).out := by simp [pV, h]
      rw [this]; exact hout _
  have hin : ∀ i ≤ m, p' i = mk x ∨ p' i ∈ R := fun i hi => by
    rcases (g4 _).1 ⟨i, hi, rfl⟩ with ⟨j, -, h⟩ | h
    · exact Or.inl h.symm
    · exact Or.inr h
  have hbig : ∀ i ≤ m, ∃ g ∈ H, g • pV i ≠ pV i := by
    intro i hi
    by_cases h : Mov (p' i)
    · exact ⟨r, hrH, (hMov _).1 (by rw [hpV]; exact h)⟩
    · rcases hin i hi with h1 | h1
      · rw [h1] at h; exact absurd hxM h
      · rcases ((hR _).1 h1).2 with h2 | h2
        · exact absurd h2 h
        · exact hBig _ (by rw [hpV]; exact h2.2)
  have hadj : ∀ i < m, ∃ w ∈ MulAction.orbit H (pV i), ∃ s ∈ S, s ∈ (⊤ : Subgroup G) ∧
      s • w ∈ MulAction.orbit H (pV (i + 1)) := by
    intro i hi
    rcases g2 i hi with h | h
    · obtain ⟨s, hs, -, h1⟩ := exists_adj hD hex hb hgen hr ((hMov (pV i)).1 (by rw [hpV]; exact h))
        (pV (i + 1))
      exact ⟨pV i, MulAction.mem_orbit_self _, s, hDS s hs, trivial, h1⟩
    · obtain ⟨s, hs, -, h1⟩ := exists_adj hD hex hb hgen hr
        ((hMov (pV (i + 1))).1 (by rw [hpV]; exact h)) (pV i)
      exact ⟨s • pV (i + 1), h1, s, hDS s hs, trivial, by
        rw [smul_smul, hD.sq s hs, one_smul]; exact MulAction.mem_orbit_self _⟩
  have hdis : ∀ i j, i < j → j ≤ m → pV j ∉ MulAction.orbit H (pV i) := fun i j hij hj h =>
    g3 i j hij hj (by rw [← hpV, ← hpV]; exact ((hmk _ _).2 h).symm)
  obtain ⟨σ, t1, t2, E, t3, t4⟩ := join_path (K := ⊤) hSi hSc le_top hgenH hfull pV (hDS r hr) hrH
    (by rw [hpV0]; exact hrx) m hbig hadj hdis
  rw [hpV0] at t2
  -- the last orbit of points moved by `r` on the path
  obtain ⟨i₀, hi₀, hM₀, hlast⟩ : ∃ i₀ ≤ m, Mov (p' i₀) ∧ (i₀ < m → ¬ Mov (p' m)) := by
    by_cases h : Mov (p' m)
    · exact ⟨m, le_rfl, h, fun h' => absurd h' (lt_irrefl m)⟩
    · have hm : m ≠ 0 := by
        rintro rfl; apply h; rw [g1]; exact hxM
      have h1 := g2 (m - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at h1
      exact ⟨m - 1, by omega, h1.resolve_right h, fun _ => h⟩
  have hr₀ : r • pV i₀ ≠ pV i₀ := (hMov _).1 (by rw [hpV]; exact hM₀)
  -- the other orbits
  let F : Finset X := Finset.univ.filter fun Y => ¬ ∃ i ≤ m, p' i = Y
  have hF : ∀ Y, Y ∈ F ↔ ¬ ∃ i ≤ m, p' i = Y := fun Y => by simp [F]
  have hF1 : ∀ Y ∈ F, Y ≠ mk x ∧ Y ∉ R := fun Y hY => by
    rw [hF, g4] at hY
    push Not at hY
    exact ⟨fun h => hY.1 0 le_rfl h.symm, hY.2⟩
  have hF2 : ∀ Y ∈ F, ¬ Mov Y := fun Y hY h => (hF1 Y hY).2 ((hR Y).2 ⟨(hF1 Y hY).1, Or.inl h⟩)
  have hFix : ∀ Y, ¬ Mov Y → ∃ v, mk v = Y ∧ r • v = v := fun Y hY => by
    refine ⟨Y.out, hout Y, ?_⟩
    by_contra h
    exact hY ⟨Y.out, hout Y, h⟩
  have hcard : F.card ≤ (E ∩ MulAction.orbit H (pV i₀)).ncard := by
    have h1 := card_fix_lt hD hex hb hgen hr hr₀
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
    have h2 := t4 i₀ hi₀
    have h3 : F.card + (if i₀ < m then 1 else 0) ≤
        (Finset.univ.filter fun Y : X => ∃ v, mk v = Y ∧ r • v = v).card := by
      by_cases h : i₀ < m
      · have h4 : p' m ∉ F := fun h' => (hF _).1 h' ⟨m, le_rfl, rfl⟩
        rw [ite_eq_left h, ← Finset.card_insert_of_notMem h4]
        refine Finset.card_le_card fun Y hY => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_insert.1 hY with rfl | hY
        · exact hFix _ (hlast h)
        · exact hFix _ (hF2 Y hY)
      · rw [ite_eq_right h, add_zero]
        exact Finset.card_le_card fun Y hY => Finset.mem_filter.2 ⟨Finset.mem_univ _, hFix _ (hF2 Y hY)⟩
    have h1' : (Finset.univ.filter fun Y : X => ∃ v, mk v = Y ∧ r • v = v).card + 1 ≤
      (MulAction.orbit H (pV i₀)).ncard := h1
    by_cases h : i₀ < m
    · rw [ite_eq_left h] at h2 h3; omega
    · rw [ite_eq_right h] at h2 h3; omega
  obtain ⟨σ', s1, s2⟩ := insert_leaves (S := S) (H := H) (K := ⊤) (fun Y : X => MulAction.orbit H Y.out) x
    (MulAction.orbit H (pV i₀)) F t1 (E := E ∩ MulAction.orbit H (pV i₀))
    (fun z hz => ⟨i₀, hi₀, hz.2⟩) ⟨0, by omega, by rw [hpV0]; exact MulAction.mem_orbit_self _⟩
    (fun w hw => ⟨hw.2, by rw [← hpV0]; exact (t3 w hw.1).1, (t3 w hw.1).2⟩)
    (fun Y hY z hz => by
      rintro ⟨i, hi, h⟩
      refine (hF Y).1 hY ⟨i, hi, ?_⟩
      rw [← hpV, ← hout Y, ← (hmk _ _).2 h, (hmk _ _).2 hz])
    (fun Y _ Y' _ hne z hz hz' => hne (by
      rw [← hout Y, ← hout Y', ← (hmk _ _).2 hz, (hmk _ _).2 hz']))
    (by
      intro Y hY w hw t ht htH
      have hv : r • Y.out = Y.out := by
        by_contra h
        exact hF2 Y hY ⟨Y.out, hout Y, h⟩
      have hw1 : ∀ w ∈ MulAction.orbit H (pV i₀), r • w ≠ w := fun w hw h =>
        hr₀ ((hinv1 _ _ ((hmk _ _).2 hw)).1 h)
      by_cases hc : ∃ e ∈ D, e • Y.out = Y.out ∧ ¬ Commute e r
      · obtain ⟨e, he, hev, her⟩ := hc
        obtain ⟨p₁, hp₁, p₂, hp₂, ⟨t', ht', ht'H, h1⟩, h2, ⟨s, hs, h3⟩, s', hs', h4⟩ :=
          exists_insert hD hex hb hgen hr (hw1 w hw) hv he hev her ht htH
        obtain ⟨ν, hν, h5⟩ := hfull p₂ t' ht' ht'H (by rw [← h1]; exact h2)
        rw [MulAction.orbit_eq_iff.2 hp₂] at hν
        exact ⟨ν, hν.mono le_top, p₂, hp₂, ⟨s, hDS s hs, trivial, by rw [h5, ← h1, h3]⟩,
          s', hDS s' hs', trivial, h4⟩
      · push Not at hc
        have hnb : ∀ h ∈ H, h • Y.out = Y.out := by
          by_contra h
          push Not at h
          exact (hF1 Y hY).2 ((hR Y).2 ⟨(hF1 Y hY).1, Or.inr ⟨⟨Y.out, hout Y, hv, hc⟩, ⟨Y.out, hout Y, h⟩⟩⟩)
        have hsing : MulAction.orbit H Y.out = {Y.out} := by
          ext z
          constructor
          · rintro ⟨⟨h, hh⟩, rfl⟩; exact hnb h hh
          · rintro rfl; exact MulAction.mem_orbit_self _
        have hone : ∀ w ∈ MulAction.orbit H (pV i₀), ∃ s ∈ D, s • w = Y.out := by
          intro w hw
          obtain ⟨s, hs, -, h⟩ := exists_adj hD hex hb hgen hr (hw1 w hw) Y.out
          rw [← hH, hsing] at h
          exact ⟨s, hs, h⟩
        show ∃ ν, Tour S ⊤ (MulAction.orbit H Y.out) ν ∧ _
        rw [hsing]
        obtain ⟨s, hs, h1⟩ := hone w hw
        obtain ⟨s', hs', h2⟩ := hone (t • w) (smul_mem_orbit htH hw)
        exact ⟨1, tour_singleton hS1 _, _, rfl, ⟨s, hDS s hs, trivial, h1.symm⟩,
          s', hDS s' hs', trivial, by rw [← h2, smul_smul, hD.sq s' hs', one_smul]⟩)
    hcard
  refine ⟨σ', ?_, s2.trans t2⟩
  have : {x | ∃ i ≤ m, x ∈ MulAction.orbit H (pV i)} ∪ {z | ∃ Y ∈ F, z ∈ MulAction.orbit H Y.out} =
      Set.univ := by
    ext z
    simp only [Set.mem_univ, iff_true]
    by_cases h : ∃ i ≤ m, p' i = mk z
    · obtain ⟨i, hi, h⟩ := h
      exact Or.inl ⟨i, hi, (hmk _ _).1 (by rw [hpV, h])⟩
    · exact Or.inr ⟨mk z, (hF _).2 h, (hmk _ _).1 (hout _).symm⟩
  rw [← this]; exact s1

end main

end Shifts

#print axioms Shifts.main_case
