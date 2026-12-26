import NormalLift.Half

/-! Lifting through a normal subgroup of order 2, wherever it lies (`lovasz/NORMAL_LIFTS.md`,
section 5). -/

open TheoremD hiding Good Good.const Good.connected
open HardCase hiding Good
open Finset

namespace NormalLift

universe u v
variable {G : Type u} [Group G]

namespace Half2
variable {a b c z : G} {D : Subgroup G} {r h : ℕ} {x y : ℕ → G} {χ : G →* ℤˣ}
variable (P : Half2 a b c z D r h x y χ)
include P

local notation "𝓕" => fac a b c (colour a z r x)

lemma mem_points {p : G ⧸ D} :
    p ∈ walkPoints a D r x ↔ ∃ i < r, p = (walk a x i * a : G) := by
  have r0 := P.r0
  rw [mem_walkPoints]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · exact ⟨r - 1, by omega, by rw [← P.mk_succ, Nat.sub_add_cancel (by omega), P.mk_r]⟩
    · exact ⟨i - 1, by omega, by rw [← P.mk_succ, Nat.sub_add_cancel h0]⟩
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i + 1 = r
    · exact ⟨0, by omega, by rw [← P.mk_succ, h, P.mk_r]⟩
    · exact ⟨i + 1, by omega, by rw [← P.mk_succ]⟩

lemma card_points : (walkPoints a D r x).card = r := by
  classical
  rw [walkPoints, card_image_of_injOn, card_range]
  intro i hi j hj h
  exact P.distinct i (by simpa using hi) j (by simpa using hj) h

/-- Away from the walk a point lies on one cycle. -/
lemma out_reach {g g' : G} (hg : (g : G ⧸ D) ∉ walkPoints a D r x) (h : (g : G ⧸ D) = g') :
    (𝓕).Reachable g g' := by
  have hs : ∀ s, s = b ∨ s = c → ∀ g : G, (g : G ⧸ D) ∉ walkPoints a D r x →
      (𝓕).Reachable g (g * s) := by
    intro s hs g hg
    refine (P.I.adj P.valid (Or.inr hs) g ?_).reachable
    rw [colour_not]
    · rcases hs with rfl | rfl
      exacts [P.I.ab.symm, P.I.ac.symm]
    · rintro ⟨i, hi⟩; exact hg (P.mem_points.2 ⟨i, hi.1, P.fin_mk hi⟩)
  have key : ∀ d ∈ D, (𝓕).Reachable g (g * d) := by
    intro d hd
    have hd0 := hd
    rw [P.D_eq] at hd
    have hi : ∀ s ∈ ({b, c} : Set G), s⁻¹ = s ∧ (s = b ∨ s = c) := by
      rintro s (rfl | rfl)
      exacts [⟨inv_eq_of_mul_eq_one_left P.I.b2, Or.inl rfl⟩,
        ⟨inv_eq_of_mul_eq_one_left P.I.c2, Or.inr rfl⟩]
    clear hd0
    induction hd using Subgroup.closure_induction_right with
    | one => rw [mul_one]
    | mul_right t ht s hs' ih =>
      rw [← mul_assoc]
      refine ih.trans (hs s (hi s hs').2 _ ?_)
      rwa [QuotientGroup.mk_mul_of_mem _ (P.D_eq ▸ ht)]
    | mul_inv_cancel t ht s hs' ih =>
      rw [(hi s hs').1, ← mul_assoc]
      refine ih.trans (hs s (hi s hs').2 _ ?_)
      rwa [QuotientGroup.mk_mul_of_mem _ (P.D_eq ▸ ht)]
  have := key _ (QuotientGroup.eq.1 h)
  rwa [mul_inv_cancel_left] at this

/-- **Assembly.** `lab` separates the cycles of the 2-factor into `2|S| + 1` classes, and the triples
of `S`, lifted to the hexagons `v e`, join everything. The vertices `ok` represent the points. -/
lemma assemble [Fintype G] [DecidableEq G] (braid : a * b * a = b * a * b)
    {M N : Set (G ⧸ D)} {S : Finset G} (hS : JoinsTwo a b M N S)
    {Y : Type u} [Fintype Y] (lab : G → Y) (hsurj : Function.Surjective lab)
    (hlab : ∀ g h, (𝓕).Adj g h → lab g = lab h) (hcard : 2 * S.card + 1 = Fintype.card Y)
    (ok : G → Prop) (ok1 : ∀ p : G ⧸ D, ∃ g : G, (g : G ⧸ D) = p ∧ ok g)
    (ok2 : ∀ g h : G, ok g → ok h → (g : G ⧸ D) = h → (𝓕).Reachable g h)
    (okM : ∀ g h : G, ok g → ok h → (g : G ⧸ D) ∈ M → (h : G ⧸ D) ∈ M → (𝓕).Reachable g h)
    (okN : ∀ g h : G, ok g → ok h → (g : G ⧸ D) ∈ N → (h : G ⧸ D) ∈ N → (𝓕).Reachable g h)
    (ok3 : ∀ g : G, ∃ g', ok g' ∧ (𝓕).Reachable g g')
    (v : G → G) (hv : ∀ e ∈ S, v e = e ∨ v e = z * e)
    (hok : ∀ e ∈ S, ok (v e) ∧ ok (v e * a) ∧ ok (v e * b * a))
    (hclean : ∀ e ∈ S, ∀ g ∈ hexa a b (v e), colour a z r x g = a) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  classical
  have : Fintype (Pt a b c (colour a z r x)) := Fintype.ofFinite _
  have hv1 : ∀ e ∈ S, ((v e : G) : G ⧸ D) = e ∧ ((v e * a : G) : G ⧸ D) = (e * a : G) ∧
      ((v e * b * a : G) : G ⧸ D) = (e * b * a : G) := by
    intro e he
    rcases hv e he with h | h <;> rw [h]
    · exact ⟨rfl, rfl, rfl⟩
    · refine ⟨P.mk_z _, ?_, ?_⟩
      · rw [mul_assoc]; exact P.mk_z _
      · rw [mul_assoc, mul_assoc, ← mul_assoc e]; exact P.mk_z _
  have hconn : ∀ R : Setoid (Pt a b c (colour a z r x)),
      (∀ i ∈ (Finset.univ : Finset S), R (pt a b c _ (v i.1)) (pt a b c _ (v i.1 * a)) ∧
        R (pt a b c _ (v i.1)) (pt a b c _ (v i.1 * b * a))) → ∀ p q, R p q := by
    intro R hR
    let R' : Setoid (G ⧸ D) :=
      { r := fun p q => ∀ g h : G, ok g → ok h → (g : G ⧸ D) = p → (h : G ⧸ D) = q →
          R (pt a b c _ g) (pt a b c _ h)
        iseqv := ⟨fun p g h hg hh h1 h2 => by rw [pt_eq.2 (ok2 g h hg hh (h1.trans h2.symm))],
          fun H g h hg hh h1 h2 => R.symm (H h g hh hg h2 h1), fun {p q s} H H' g h hg hh h1 h2 => by
            obtain ⟨k, hk, hk'⟩ := ok1 q
            exact R.trans (H g k hg hk' h1 hk) (H' k h hk' hh hk h2)⟩ }
    have h1 : ∀ p q, R' p q := by
      refine hS R' (fun p hp q hq g h hg hh h1 h2 => ?_) (fun p hp q hq g h hg hh h1 h2 => ?_)
        fun e he => ⟨fun g h hg hh h1 h2 => ?_, fun g h hg hh h1 h2 => ?_⟩
      · rw [pt_eq.2 (okM g h hg hh (h1 ▸ hp) (h2 ▸ hq))]
      · rw [pt_eq.2 (okN g h hg hh (h1 ▸ hp) (h2 ▸ hq))]
      · obtain ⟨e1, e2, e3⟩ := hv1 e he
        obtain ⟨o1, o2, o3⟩ := hok e he
        rw [pt_eq.2 (ok2 g _ hg o1 (h1.trans e1.symm)), pt_eq.2 (ok2 h _ hh o2 (h2.trans e2.symm))]
        exact (hR ⟨e, he⟩ (mem_univ _)).1
      · obtain ⟨e1, e2, e3⟩ := hv1 e he
        obtain ⟨o1, o2, o3⟩ := hok e he
        rw [pt_eq.2 (ok2 g _ hg o1 (h1.trans e1.symm)), pt_eq.2 (ok2 h _ hh o3 (h2.trans e3.symm))]
        exact (hR ⟨e, he⟩ (mem_univ _)).2
    intro p q
    induction p using SimpleGraph.ConnectedComponent.ind with | _ g => ?_
    induction q using SimpleGraph.ConnectedComponent.ind with | _ h => ?_
    obtain ⟨g', o1, h2⟩ := ok3 g
    obtain ⟨h', o2, h3⟩ := ok3 h
    have := h1 (g' : G ⧸ D) (h' : G ⧸ D) g' h' o1 o2 rfl rfl
    rwa [← pt_eq.2 h2, ← pt_eq.2 h3] at this
  -- the number of cycles
  have hge : Fintype.card Y ≤ Fintype.card (Pt a b c (colour a z r x)) := by
    have hreach : ∀ g h, (𝓕).Reachable g h → lab g = lab h := by
      rintro g h ⟨w⟩
      induction w with
      | nil => rfl
      | cons hadj _ ih => exact (hlab _ _ hadj).trans ih
    let f : Pt a b c (colour a z r x) → Y := Quot.lift lab hreach
    refine Fintype.card_le_of_surjective f fun y => ?_
    obtain ⟨g, rfl⟩ := hsurj y
    exact ⟨pt a b c _ g, rfl⟩
  have hle : Fintype.card (Pt a b c (colour a z r x)) ≤ 2 * S.card + 1 := by
    have h1 := finrank_zeros_le hconn
    have h2 := dim_add (Parity.pairSpan ℚ
      (PathTheorem.dl (F := ℚ) (fun i : S => pt a b c (colour a z r x) (v i.1))
        fun i => pt a b c _ (v i.1 * a))
      (PathTheorem.dl (fun i : S => pt a b c (colour a z r x) (v i.1))
        fun i => pt a b c _ (v i.1 * b * a)) ((univ : Finset S) : Set S))
    have h3 := Parity.finrank_pairSpan_le (F := ℚ)
      (PathTheorem.dl (F := ℚ) (fun i : S => pt a b c (colour a z r x) (v i.1))
        fun i => pt a b c _ (v i.1 * a))
      (PathTheorem.dl (fun i : S => pt a b c (colour a z r x) (v i.1))
        fun i => pt a b c _ (v i.1 * b * a)) univ
    rw [card_univ, Fintype.card_coe] at h3
    omega
  obtain ⟨col', hv', -, hr'⟩ := switch_tree P.I braid P.valid (ι := S) (fun i => v i.1)
    (fun _ => a) (fun _ => b) (fun i => ⟨Or.inl ⟨rfl, rfl⟩, hclean i.1 i.2⟩) univ
    ⟨by rw [card_univ, Fintype.card_coe]; omega, hconn⟩
  exact P.I.hamiltonian hv' (hr' 1)

open Classical in
/-- A hexagon with at most one point on the walk is untouched. -/
lemma clean (H : Pts a b c D) {e : G}
    (he : ((tri a b D e).filter fun p => p ∈ walkPoints a D r x).card ≤ 1) {e' : G}
    (he' : tri a b D e' = tri a b D e) : ∀ g ∈ hexa a b e', colour a z r x g = a := by
  intro g hg
  refine colour_not fun hf => ?_
  obtain ⟨j, hj⟩ := P.fin_a hf
  obtain ⟨i, hi⟩ := hf
  have h2 : tri a b D g = tri a b D e := by
    rw [← he']
    rcases mem_hexa.1 hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [H.tri_a, H.tri_b]
  have h4 := card_le_one.1 he (g : G ⧸ D)
    (mem_filter.2 ⟨by rw [← h2]; simp [tri], P.mem_points.2 ⟨i, hi.1, P.fin_mk hi⟩⟩) (g * a : G)
    (mem_filter.2 ⟨by rw [← h2]; simp [tri], P.mem_points.2 ⟨j, hj.1, P.fin_mk hj⟩⟩)
  exact H.ne1 g h4

open Classical in
/-- An even number of steps. -/
theorem hamilton_even [Fintype G] [DecidableEq G] (H : Pts a b c D) (hr : Even r)
    (hv : Even (Nat.card (G ⧸ D))) (hr4 : 4 ≤ r) (hd : 8 * r ≤ (nbrs a D).ncard) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  set L := walkPoints a D r x with hL
  have hLc : L.card = r := P.card_points
  obtain ⟨S, hS, hS'⟩ := contraction_eighth H hv (Z := L) (by rwa [hLc]) (by omega) (by rwa [hLc])
  have hLne : L.Nonempty := card_pos.1 (by omega)
  have hin : ∀ {g g' : G}, (g : G ⧸ D) ∈ L → (g' : G ⧸ D) ∈ L → (𝓕).Reachable g g' :=
    fun h h' => P.even_reach hr (P.mem_points.1 h) (P.mem_points.1 h')
  have hsame : ∀ g g' : G, (g : G ⧸ D) = g' → (𝓕).Reachable g g' := fun g g' h => by
    by_cases hg : (g : G ⧸ D) ∈ L
    · exact hin hg (h ▸ hg)
    · exact P.out_reach hg h
  obtain ⟨f, hf, hf'⟩ := hS.free hLne hS' (fun _ => 1) fun _ => 2
  have hone : ∀ e ∈ S, ((tri a b D e).filter fun p => p ∈ L).card ≤ 1 := by
    intro e he
    obtain ⟨h1, h2⟩ := hf' e he
    refine card_le_one.2 fun p hp q hq => ?_
    obtain ⟨hp, hpL⟩ := mem_filter.1 hp
    obtain ⟨hq, hqL⟩ := mem_filter.1 hq
    have h3 := hf p hpL q hqL
    simp only [tri, mem_insert, mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      first
        | rfl
        | (exfalso; linarith)
  refine P.assemble H.braid (M := L) (N := L) (S := S)
    (fun R h1 _ h3 => hS R ⟨h1, h3⟩)
    (Y := Option {p // p ∉ L})
    (fun g => if hg : (g : G ⧸ D) ∈ L then none else some ⟨g, hg⟩) ?_ ?_ ?_
    (fun _ => True) (fun p => ?_) (fun g g' _ _ h => hsame g g' h)
    (fun g g' _ _ h h' => hin h h') (fun g g' _ _ h h' => hin h h')
    (fun g => ⟨g, trivial, .refl _⟩) id (fun e _ => Or.inl rfl)
    (fun e _ => ⟨trivial, trivial, trivial⟩) fun e he => P.clean H (hone e he) rfl
  · rintro (_ | ⟨p, hp⟩)
    · obtain ⟨p, hp⟩ := hLne
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
      exact ⟨g, dite_eq_left hp⟩
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
      exact ⟨g, dite_eq_right hp⟩
  · intro g g' hadj
    obtain ⟨s, hs, rfl, h1, -⟩ := Invs.adj_iff hadj
    have hD : s ∈ D → ((g * s : G) : G ⧸ D) = g := fun h => QuotientGroup.mk_mul_of_mem _ h
    rcases hs with rfl | rfl | rfl
    · have hfin : ∃ i, fin s z r x g i := by
        by_contra hf
        rw [colour_not hf] at h1; exact h1 rfl
      obtain ⟨j, hj⟩ := P.fin_a hfin
      obtain ⟨i, hi⟩ := hfin
      rw [dite_eq_left (P.mem_points.2 ⟨i, hi.1, P.fin_mk hi⟩),
        dite_eq_left (P.mem_points.2 ⟨j, hj.1, P.fin_mk hj⟩)]
    · simp only [hD P.bD]
    · simp only [hD P.cD]
  · have h1 := card_le_univ L
    rw [Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe]
    rw [Nat.card_eq_fintype_card] at hS'
    omega
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
    exact ⟨g, rfl, trivial⟩

open Classical in
/-- An odd number of steps: the 2-factor has two cycles through all points of the walk. -/
theorem hamilton_odd [Fintype G] [DecidableEq G] (H : Pts a b c D) (hr : Odd r)
    (hv : Even (Nat.card (G ⧸ D))) (hr4 : 4 ≤ r) (hd : 12 * r ≤ (nbrs a D).ncard) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  set L := walkPoints a D r x with hL
  have hLc : L.card = r := P.card_points
  obtain ⟨q, hq⟩ : L.Nonempty := card_pos.1 (by omega)
  let σ : G → Prop := side a z r h x y
  have hcov : ∀ {g : G}, (g : G ⧸ D) ∈ L → σ g ∨ σ (z * g) := fun hg =>
    P.side_cover (P.mem_points.1 hg)
  have hσL : ∀ {g : G}, σ g → (g : G ⧸ D) ∈ L := fun hg => P.mem_points.2 (P.side_mk hg)
  have hnot : ∀ {g : G}, (g : G ⧸ D) ∈ L → ¬ σ g → σ (z * g) := fun hg h => (hcov hg).resolve_left h
  have hr1 : ∀ {g g' : G}, σ g → σ g' → (𝓕).Reachable g g' := fun h h' => P.side_reach h h'
  have hr2 : ∀ {g g' : G}, (g : G ⧸ D) ∈ L → (g' : G ⧸ D) ∈ L → ¬ σ g → ¬ σ g' →
      (𝓕).Reachable g g' := fun {g g'} hg hg' h h' => by
    have := P.reach_z (P.side_reach (hnot hg h) (hnot hg' h'))
    rwa [P.zz, P.zz] at this
  set M := L.erase q with hM
  set N : Finset (G ⧸ D) := {q} with hN
  have hMN : M ∪ N = L := by rw [hM, hN, union_comm, ← insert_eq, insert_erase hq]
  have hdis : Disjoint M N := by rw [hN, disjoint_singleton_right]; exact notMem_erase _ _
  have hMc : M.card + 1 = r := by rw [hM, card_erase_add_one hq, hLc]
  have hr5 : 5 ≤ r := by obtain ⟨m, hm⟩ := hr; omega
  obtain ⟨S, hS, hone, hS'⟩ := contraction_two H hv hdis (singleton_nonempty q) (by omega)
    (by rwa [hMN, hLc]) (by rwa [hMN, hLc])
  rw [hMN] at hone
  let ok : G → Prop := fun g => ((g : G ⧸ D) ∈ M → σ g) ∧ ((g : G ⧸ D) = q → ¬ σ g)
  have hML : ∀ {p}, p ∈ M → p ∈ L := fun h => mem_of_mem_erase h
  have hMq : ∀ {p}, p ∈ M → p ≠ q := fun h => ne_of_mem_erase h
  have hokM : ∀ {g : G}, (g : G ⧸ D) ∈ M → σ g → ok g := fun h h' =>
    ⟨fun _ => h', fun h2 => absurd h2 (hMq h)⟩
  have hokq : ∀ {g : G}, (g : G ⧸ D) = q → ¬ σ g → ok g := fun h h' =>
    ⟨fun h2 => absurd h (hMq h2), fun _ => h'⟩
  have hokout : ∀ {g : G}, (g : G ⧸ D) ∉ L → ok g := fun h =>
    ⟨fun h2 => absurd (hML h2) h, fun h2 => absurd (h2 ▸ hq) h⟩
  -- one of the two lifts is good
  have hlift : ∀ g : G, ok g ∨ ok (z * g) := by
    intro g
    by_cases hg : (g : G ⧸ D) ∈ L
    · by_cases hgq : (g : G ⧸ D) = q
      · by_cases h1 : σ g
        · exact Or.inr (hokq (by rw [P.mk_z, hgq]) (P.side_not h1))
        · exact Or.inl (hokq hgq h1)
      · have hgM : (g : G ⧸ D) ∈ M := mem_erase.2 ⟨hgq, hg⟩
        exact (hcov hg).imp (hokM hgM) (hokM (by rwa [P.mk_z]))
    · exact Or.inl (hokout hg)
  have hvex : ∀ e ∈ S, ∃ v, (v = e ∨ v = z * e) ∧ ok v ∧ ok (v * a) ∧ ok (v * b * a) := by
    intro e he
    have hc1 := card_le_one.1 (hone e he)
    have e1 : ((z * e : G) : G ⧸ D) = e := P.mk_z e
    have e2 : ((z * e * a : G) : G ⧸ D) = (e * a : G) := by rw [mul_assoc]; exact P.mk_z _
    have e3 : ((z * e * b * a : G) : G ⧸ D) = (e * b * a : G) := by
      rw [mul_assoc, mul_assoc, ← mul_assoc e]; exact P.mk_z _
    have hex : ∃ t : G, (t = 1 ∨ t = a ∨ t = b * a) ∧ ∀ t' : G, (t' = 1 ∨ t' = a ∨ t' = b * a) →
        t' ≠ t → ((e * t' : G) : G ⧸ D) ∉ L := by
      have hmem : ∀ t : G, (t = 1 ∨ t = a ∨ t = b * a) → ((e * t : G) : G ⧸ D) ∈ tri a b D e := by
        rintro t (rfl | rfl | rfl) <;> simp [tri, mul_assoc]
      by_cases h0 : ∃ t : G, (t = 1 ∨ t = a ∨ t = b * a) ∧ ((e * t : G) : G ⧸ D) ∈ L
      · obtain ⟨t, ht, htL⟩ := h0
        refine ⟨t, ht, fun t' ht' hne h' => ?_⟩
        have h2 := hc1 _ (mem_filter.2 ⟨hmem t ht, htL⟩) _ (mem_filter.2 ⟨hmem t' ht', h'⟩)
        have n1 := H.ne1 e
        have n2 := H.ne2 e
        have n3 := H.ne3 e
        rcases ht with rfl | rfl | rfl <;> rcases ht' with rfl | rfl | rfl <;>
          simp only [mul_one, ← mul_assoc] at h2 <;>
          first
            | exact hne rfl
            | exact n1 h2
            | exact n1 h2.symm
            | exact n2 h2
            | exact n2 h2.symm
            | exact n3 h2
            | exact n3 h2.symm
      · exact ⟨1, Or.inl rfl, fun t' ht' _ h' => h0 ⟨t', ht', h'⟩⟩
    obtain ⟨t, ht, hout⟩ := hex
    obtain ⟨v, hv, hvt⟩ : ∃ v, (v = e ∨ v = z * e) ∧ ok (v * t) := by
      rcases hlift (e * t) with h1 | h1
      · exact ⟨e, Or.inl rfl, h1⟩
      · exact ⟨z * e, Or.inr rfl, by rwa [mul_assoc]⟩
    have hall : ∀ t' : G, (t' = 1 ∨ t' = a ∨ t' = b * a) → ok (v * t') := by
      intro t' ht'
      by_cases h1 : t' = t
      · rwa [h1]
      · refine hokout ?_
        have := hout t' ht' h1
        rcases hv with rfl | rfl
        · exact this
        · rw [mul_assoc, P.mk_z]; exact this
    refine ⟨v, hv, by simpa using hall 1 (by simp), hall a (by simp), ?_⟩
    rw [mul_assoc]; exact hall (b * a) (by simp)
  choose! v hv1 hv2 using hvex
  refine P.assemble H.braid (M := M) (N := N) (S := S) hS
    (Y := {p // p ∉ L} ⊕ ULift.{u} Bool)
    (fun g => if hg : (g : G ⧸ D) ∈ L then Sum.inr ⟨decide (σ g)⟩ else Sum.inl ⟨g, hg⟩) ?_ ?_ ?_
    ok (fun p => ?_) (fun g g' hg hg' h => ?_) (fun g g' hg hg' h h' => ?_)
    (fun g g' hg hg' h h' => ?_) (fun g => ?_) v hv1 hv2 fun e he => ?_
  · have hs : ∀ β : Bool, ∃ g : G, (g : G ⧸ D) ∈ L ∧ decide (σ g) = β := by
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective q
      obtain ⟨g', hg', h1⟩ : ∃ g' : G, (g' : G ⧸ D) ∈ L ∧ σ g' := by
        have hgL : (g : G ⧸ D) ∈ L := by
          have : (g : G ⧸ D) = q := hg
          rw [this]; exact hq
        rcases hcov hgL with h1 | h1
        exacts [⟨g, hgL, h1⟩, ⟨z * g, hσL h1, h1⟩]
      rintro (_ | _)
      · exact ⟨z * g', by rwa [P.mk_z], decide_eq_false (P.side_not h1)⟩
      · exact ⟨g', hg', decide_eq_true h1⟩
    rintro (⟨p, hp⟩ | β)
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
      exact ⟨g, dite_eq_right hp⟩
    · obtain ⟨g, hg, h1⟩ := hs β.down
      exact ⟨g, (dite_eq_left hg).trans (by rw [h1])⟩
  · intro g g' hadj
    have hstep : ∀ g g', (𝓕).Adj g g' → σ g → σ g' := by
      intro g g' hadj hg
      obtain ⟨s, hs, rfl, h1, -⟩ := Invs.adj_iff hadj
      exact P.side_step hr hg hs h1
    have hσ : σ g ↔ σ g' := ⟨hstep _ _ hadj, hstep _ _ hadj.symm⟩
    obtain ⟨s, hs, rfl, h1, -⟩ := Invs.adj_iff hadj
    have hD : s ∈ D → ((g * s : G) : G ⧸ D) = g := fun h => QuotientGroup.mk_mul_of_mem _ h
    rcases hs with rfl | rfl | rfl
    · have hfin : ∃ i, fin s z r x g i := by
        by_contra hf
        rw [colour_not hf] at h1; exact h1 rfl
      obtain ⟨j, hj⟩ := P.fin_a hfin
      obtain ⟨i, hi⟩ := hfin
      rw [dite_eq_left (P.mem_points.2 ⟨i, hi.1, P.fin_mk hi⟩),
        dite_eq_left (P.mem_points.2 ⟨j, hj.1, P.fin_mk hj⟩)]
      simp only [hσ]
    · simp only [hD P.bD, hσ]
    · simp only [hD P.cD, hσ]
  · have h1 := card_le_univ L
    rw [Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_ulift,
      Fintype.card_bool]
    rw [Nat.card_eq_fintype_card, card_singleton] at hS'
    omega
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
    rcases hlift g with h1 | h1
    exacts [⟨g, rfl, h1⟩, ⟨z * g, P.mk_z g, h1⟩]
  · by_cases hgL : (g : G ⧸ D) ∈ L
    · by_cases hgq : (g : G ⧸ D) = q
      · exact hr2 hgL (h ▸ hgL) (hg.2 hgq) (hg'.2 (h ▸ hgq))
      · have hgM : (g : G ⧸ D) ∈ M := mem_erase.2 ⟨hgq, hgL⟩
        exact hr1 (hg.1 hgM) (hg'.1 (h ▸ hgM))
    · exact P.out_reach hgL h
  · exact hr1 (hg.1 h) (hg'.1 h')
  · have h1 := mem_singleton.1 (mem_coe.1 h)
    have h2 := mem_singleton.1 (mem_coe.1 h')
    exact hr2 (h1 ▸ hq) (h2 ▸ hq) (hg.2 h1) (hg'.2 h2)
  · by_cases hgL : (g : G ⧸ D) ∈ L
    · by_cases h1 : σ g
      · -- a representative of `M`
        obtain ⟨p, hp⟩ : M.Nonempty := card_pos.1 (by omega)
        obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective p
        rcases hcov (hML hp) with h2 | h2
        · exact ⟨g', hokM hp h2, hr1 h1 h2⟩
        · exact ⟨z * g', hokM (by rw [P.mk_z]; exact hp) h2, hr1 h1 h2⟩
      · obtain ⟨g', hg'⟩ := QuotientGroup.mk_surjective q
        have hg' : (g' : G ⧸ D) = q := hg'
        have hzL : ((z * g' : G) : G ⧸ D) = q := by rw [P.mk_z, hg']
        by_cases h2 : σ g'
        · exact ⟨z * g', hokq hzL (P.side_not h2), hr2 hgL (hzL ▸ hq) h1 (P.side_not h2)⟩
        · exact ⟨g', hokq hg' h2, hr2 hgL (hg' ▸ hq) h1 h2⟩
    · exact ⟨g, hokout hgL, .refl _⟩
  · refine P.clean H (hone e he) ?_
    rcases hv1 e he with h1 | h1 <;> rw [h1]
    simp only [tri]
    rw [P.mk_z, mul_assoc z, P.mk_z, mul_assoc z, mul_assoc z, P.mk_z]

end Half2

/-- **Theorem 6.** `N` is a normal subgroup of order 2, the kernel of `φ`, anywhere in `G`. A closed
walk of `r` different points in the quotient with both letters and `4 ≤ r ≤ d/16`, where `d` is the
number of neighbours of a point of the quotient, gives a Hamilton cycle of `G`. -/
theorem hamilton_of_kernel_two [Fintype G] [DecidableEq G] {H : Type v} [Group H] [Finite H]
    {a b c : G} (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (φ : G →* H) (hφ : Function.Surjective φ) (hN : Nat.card φ.ker = 2)
    (r : ℕ) (x : ℕ → G) (hx : ∀ i, x i = b ∨ x i = c)
    (W : ShortWalk (φ a) (φ b) (φ c) ((Subgroup.closure {b, c}).map φ) r (φ ∘ x))
    (hxb : ∃ i < r, x i = b) (hxc : ∃ i < r, x i = c)
    (hr4 : 4 ≤ r) (hd : 16 * r ≤ (nbrs (φ a) ((Subgroup.closure {b, c}).map φ)).ncard) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  classical
  by_cases hND : ∀ n ∈ φ.ker, n ∈ Subgroup.closure {b, c} → n = 1
  · exact hamilton_of_order_two ha hb hc hab hac hbc hgen h3 φ hφ hN hND r x hx W hxb hxc hr4 hd
  push Not at hND
  obtain ⟨z, hzk, hzD, hz1⟩ := hND
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  set D := Subgroup.closure {b, c} with hD
  have hdG := hd.trans (degree_le (a := a) (D := D) φ)
  have honly : ∀ n ∈ φ.ker, n = 1 ∨ n = z := by
    intro n hn
    by_contra hne
    push Not at hne
    have h4 : ({1, n, z} : Set G) ⊆ φ.ker := by
      rintro t (rfl | rfl | rfl)
      exacts [φ.ker.one_mem, hn, hzk]
    have h5 := Set.ncard_le_ncard h4 (Set.toFinite _)
    rw [Set.ncard_eq_three.2 ⟨1, n, z, hne.1.symm, hz1.symm, hne.2, rfl⟩] at h5
    have h6 : (φ.ker : Set G).ncard = 2 := hN
    omega
  have hz2 : z * z = 1 := by
    rcases honly _ (φ.ker.mul_mem hzk hzk) with h | h
    · exact h
    · exact absurd (mul_eq_left.1 h) hz1
  have hzc : ∀ g, z * g = g * z := by
    intro g
    rcases honly _ ((MonoidHom.normal_ker φ).conj_mem z hzk g) with h | h
    · exact absurd (conj_eq_one_iff.1 h) hz1
    · exact (mul_inv_eq_iff_eq_mul.1 h).symm
  have hdist : ∀ i < r, ∀ j < r, ((walk a x i : G) : G ⧸ D) = (walk a x j : G) → i = j := by
    intro i hi j hj h
    refine W.distinct i hi j hj ?_
    have h2 := congrArg (ShortRel.down φ D) h
    simpa only [ShortRel.down_mk, map_walk] using h2
  have hwk : walk a x r ∈ φ.ker := by rw [MonoidHom.mem_ker, map_walk, W.closed]
  rcases honly _ hwk with hw | hw
  · exact mixed_walk_cycle a b c ha hb hc hab hac hbc hgen h3 r x ⟨hx, hw, hdist⟩ hxb hxc hr4
      (le_trans (by omega) hdG)
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  by_cases hv : Even (Nat.card (G ⧸ D))
  swap
  · exact cycle_of_odd I ha hb hc hgen h3 hv
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  have PP : Par a b c χ := ⟨I, braid, hgen, xa, xb, xc⟩
  have hχw : ∀ n, χ (walk a x n) = 1 := by
    intro n
    induction n with
    | zero => simp [walk]
    | succ n ih =>
      rw [walk, map_mul, map_mul, ih, xa]
      rcases hx n with h | h <;> rw [h] <;> simp [xb, xc]
  have hzp : z ∈ Subgroup.zpowers (b * c) := by
    rw [← PP.even_D]
    exact ⟨hzD, MonoidHom.mem_ker.2 (by rw [← hw]; exact hχw r)⟩
  obtain ⟨h, h0, ho, hh⟩ := middle hzp hz1 hz2
  have hzi : z⁻¹ = z := inv_eq_of_mul_eq_one_left hz2
  have hcb : c * b = (b * c)⁻¹ := by
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_left I.b2, inv_eq_of_mul_eq_one_left I.c2]
  have ho' : orderOf (c * b) = 2 * h := by rw [hcb, orderOf_inv, ho]
  have hh' : (c * b) ^ h = z := by rw [hcb, inv_pow, hh, hzi]
  let y : ℕ → G := fun i => if x i = b then c else b
  have hy : ∀ i, (x i = b ∧ y i = c) ∨ (x i = c ∧ y i = b) := fun i => by
    rcases hx i with h | h
    · exact Or.inl ⟨h, ite_eq_left h⟩
    · exact Or.inr ⟨h, ite_eq_right (by rw [h]; exact hbc.symm)⟩
  have P : Half2 a b c z D r h x y χ :=
    ⟨I, hD, hzc, hz2, hzD, hy, hw, hdist, h0,
      fun i => by rcases hy i with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> assumption,
      fun i => by rcases hy i with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> assumption,
      xa, xb, xc, by omega⟩
  have HP : Pts a b c D := ⟨⟨I.a2, I.b2, braid, P.bD⟩, I.c2, hD, hgen, notMem_of_degree (by omega)⟩
  rcases Nat.even_or_odd r with hr | hr
  · exact P.hamilton_even HP hr hv hr4 (le_trans (by omega) hdG)
  · exact P.hamilton_odd HP hr hv hr4 (le_trans (by omega) hdG)

end NormalLift

#print axioms NormalLift.hamilton_of_kernel_two
