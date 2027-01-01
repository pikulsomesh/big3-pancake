import Shifts.Orbits

/-!
# Subgroups that meet every coset

If `S` meets every coset of `H` in `K`, any two orbits of `H` inside an orbit of `K` are adjacent, so
tours pass from `H` to `K`.
-/

open Equiv

namespace Shifts

variable {G V : Type*} [Group G] [MulAction G V] {S : Set G} {H K : Subgroup G}

/-- **Fixed points, all in one step.** -/
theorem insert_clique [Finite V] (h1 : (1 : G) ∈ S) {x w : V} (F : Finset V) :
    ∀ {U : Set V} {σ : Perm V}, Tour S K U σ → w ∈ U → x ∈ U → w ≠ x →
    (∀ a ∈ F, a ∉ U ∧ (∃ s ∈ S, s ∈ K ∧ a = s • w) ∧ ∃ s ∈ S, s ∈ K ∧ σ w = s • a) →
    (∀ a ∈ F, ∀ b ∈ F, a ≠ b → ∃ s ∈ S, s ∈ K ∧ a = s • b) →
    ∃ σ' : Perm V, Tour S K (U ∪ F) σ' ∧ σ' x = σ x := by
  classical
  induction F using Finset.induction_on with
  | empty => intro U σ h _ _ _ _ _; exact ⟨σ, by simpa using h, rfl⟩
  | insert a F haF ih =>
    intro U σ hσ hw hx hwx hF hcl
    obtain ⟨haU, h2, h3⟩ := hF a (Finset.mem_insert_self _ _)
    obtain ⟨σ₁, d1, d2, d3, d4, -⟩ := hσ.insert (tour_singleton (K := K) h1 a)
      (by rintro z rfl; exact haU) hw rfl h2 h3
    obtain ⟨σ', f1, f2⟩ := ih (U := U ∪ {a}) d1 (Or.inl hw) (Or.inl hx) hwx
      (fun c hc => by
        obtain ⟨a1, a2, a3⟩ := hF c (Finset.mem_insert_of_mem hc)
        have hca : c ≠ a := fun h => haF (h ▸ hc)
        refine ⟨?_, a2, ?_⟩
        · rintro (h | h)
          · exact a1 h
          · exact hca h
        · rw [d2]
          exact hcl a (Finset.mem_insert_self _ _) c (Finset.mem_insert_of_mem hc) hca.symm)
      (fun c hc d hd => hcl c (Finset.mem_insert_of_mem hc) d (Finset.mem_insert_of_mem hd))
    refine ⟨σ', ?_, f2.trans (d4 x hx hwx.symm)⟩
    have : U ∪ ((insert a F : Finset V) : Set V) = U ∪ {a} ∪ F := by
      rw [Finset.coe_insert, Set.insert_eq, Set.union_assoc]
    rw [this]; exact f1

/-- If every element of `K` acts like an element of `S ∩ K`, any two points of an orbit of `K` can
follow each other. -/
theorem EdgeFull.of_forall [Finite V] (h1 : (1 : G) ∈ S)
    (hK : ∀ k ∈ K, ∃ s ∈ S, s ∈ K ∧ ∀ v : V, k • v = s • v) : EdgeFull S K V := by
  classical
  intro x r hr hrK hrx
  obtain ⟨σ, hσ, hσx⟩ := tour_zpowers hr x
  have hz : Subgroup.zpowers r ≤ K := by rw [Subgroup.zpowers_le]; exact hrK
  have hsub : MulAction.orbit (Subgroup.zpowers r) x ⊆ MulAction.orbit K x := by
    rintro _ ⟨⟨g, hg⟩, rfl⟩; exact ⟨⟨g, hz hg⟩, rfl⟩
  have hto : ∀ y ∈ MulAction.orbit K x, ∀ z ∈ MulAction.orbit K x, ∃ s ∈ S, s ∈ K ∧ z = s • y := by
    intro y hy z hz
    rw [← MulAction.orbit_eq_iff.2 hy] at hz
    obtain ⟨k, hk, rfl⟩ := exists_of_mem_orbit hz
    obtain ⟨s, hs, hsK, h⟩ := hK k hk
    exact ⟨s, hs, hsK, h y⟩
  have hxU : x ∈ MulAction.orbit (Subgroup.zpowers r) x := MulAction.mem_orbit_self x
  have hwU : r • x ∈ MulAction.orbit (Subgroup.zpowers r) x :=
    ⟨⟨r, Subgroup.mem_zpowers r⟩, rfl⟩
  let F : Finset V :=
    (Set.toFinite (MulAction.orbit K x \ MulAction.orbit (Subgroup.zpowers r) x)).toFinset
  have hF : ∀ a, a ∈ F ↔ a ∈ MulAction.orbit K x ∧ a ∉ MulAction.orbit (Subgroup.zpowers r) x :=
    fun a => by simp only [F, Set.Finite.mem_toFinset, Set.mem_sdiff]
  obtain ⟨σ', t1, t2⟩ := insert_clique h1 (x := x) (w := r • x) F (hσ.mono hz) hwU hxU hrx
    (fun a ha => by
      obtain ⟨h2, h3⟩ := (hF a).1 ha
      exact ⟨h3, hto _ (hsub hwU) _ h2, hto _ h2 _ (hsub (hσ.mem hwU))⟩)
    (fun a ha b hb _ => hto _ ((hF b).1 hb).1 _ ((hF a).1 ha).1)
  refine ⟨σ', ?_, t2.trans hσx⟩
  have : MulAction.orbit (Subgroup.zpowers r) x ∪ (F : Set V) = MulAction.orbit K x := by
    ext y
    constructor
    · rintro (h | h)
      · exact hsub h
      · exact ((hF y).1 h).1
    · intro h
      by_cases h' : y ∈ MulAction.orbit (Subgroup.zpowers r) x
      · exact Or.inl h'
      · exact Or.inr ((hF y).2 ⟨h, h'⟩)
  rw [← this]; exact t1

/-- If every element of `K` is in `S`, any two points of an orbit of `K` can follow each other. -/
theorem EdgeFull.of_subset [Finite V] (h1 : (1 : G) ∈ S) (hK : ∀ k ∈ K, k ∈ S) :
    EdgeFull S K V :=
  .of_forall h1 fun k hk => ⟨k, hK k hk, hk, fun _ => rfl⟩

/-- Moving a tour of an orbit of `K` by an element of `K`. -/
lemma Tour.move (hconj : ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S) {x : V} {σ : Perm V}
    (h : Tour S K (MulAction.orbit K x) σ) {k : G} (hk : k ∈ K) :
    Tour S K (MulAction.orbit K x) (MulAction.toPerm k * σ * (MulAction.toPerm k)⁻¹) := by
  have hap : ∀ y, (MulAction.toPerm k * σ * (MulAction.toPerm k)⁻¹ : Perm V) y =
      k • σ (k⁻¹ • y) := fun y => rfl
  have hin : ∀ y, y ∈ MulAction.orbit K x ↔ k⁻¹ • y ∈ MulAction.orbit K x := fun y =>
    ⟨smul_mem_orbit (K.inv_mem hk), fun h => by simpa using smul_mem_orbit hk h⟩
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy z => ?_⟩
  · rw [hap, h.out _ fun h' => hy ((hin y).2 h'), smul_inv_smul]
  · obtain ⟨r, h1, h2, h3⟩ := h.arc _ ((hin y).1 hy)
    exact ⟨k * r * k⁻¹, hconj k r h1, K.mul_mem (K.mul_mem hk h2) (K.inv_mem hk), by
      rw [hap, h3]; simp only [mul_smul]⟩
  · rw [Perm.sameCycle_conj, hin z, h.one _ ((hin y).1 hy)]; rfl

/-- **Orbits that are pairwise adjacent.** Tours of the orbits of `H` are known, and any two different
orbits of `H` inside the orbit `K x` are adjacent. Then `K x` has a tour through any edge `x → r • x`
with `r ∈ S ∩ H`. -/
theorem tour_of_adjacent [Finite V] (h1 : (1 : G) ∈ S) (hS : ∀ s ∈ S, s⁻¹ ∈ S)
    (hconj : ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S) (hHK : H ≤ K)
    (hgen : H ≤ Subgroup.closure (S ∩ H)) (hfull : EdgeFull S H V) {x : V}
    (hadj : ∀ u ∈ MulAction.orbit K x, ∀ v ∈ MulAction.orbit K x, v ∉ MulAction.orbit H u →
      ∃ s ∈ S, s ∈ K ∧ s • u ∈ MulAction.orbit H v)
    {r : G} (hr : r ∈ S) (hrH : r ∈ H) (hrx : r • x ≠ x) :
    ∃ σ : Perm V, Tour S K (MulAction.orbit K x) σ ∧ σ x = r • x := by
  classical
  have hsub : ∀ y ∈ MulAction.orbit K x, ∀ z ∈ MulAction.orbit H y, z ∈ MulAction.orbit K x := by
    rintro y hy z hz
    obtain ⟨h, hh, rfl⟩ := exists_of_mem_orbit hz
    exact smul_mem_orbit (hHK hh) hy
  let Q : Set (Set V) := {A | (∃ y ∈ MulAction.orbit K x, (∃ g ∈ H, g • y ≠ y) ∧
    A = MulAction.orbit H y) ∧ A ≠ MulAction.orbit H x}
  have hQf : Finite Q := (Set.toFinite Q).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  let rep : Q → V := fun A => A.2.1.choose
  have hrep : ∀ A : Q, rep A ∈ MulAction.orbit K x ∧ (∃ g ∈ H, g • rep A ≠ rep A) ∧
      A.1 = MulAction.orbit H (rep A) := fun A => A.2.1.choose_spec
  let p : ℕ → V := fun i => match i with
    | 0 => x
    | i + 1 => if h : i < n then rep (e.symm ⟨i, h⟩) else x
  have hp : ∀ i (h : i < n), p (i + 1) = rep (e.symm ⟨i, h⟩) := fun i h => by
    simp only [p, dite_eq_left h]
  have hpK : ∀ i, p i ∈ MulAction.orbit K x := by
    intro i
    match i with
    | 0 => exact MulAction.mem_orbit_self x
    | i + 1 =>
      by_cases h : i < n
      · rw [hp i h]; exact (hrep _).1
      · simp only [p, dite_eq_right h]; exact MulAction.mem_orbit_self x
  have hbig : ∀ i ≤ n, ∃ g ∈ H, g • p i ≠ p i := by
    intro i hi
    match i with
    | 0 => exact ⟨r, hrH, hrx⟩
    | i + 1 => rw [hp i (by omega)]; exact (hrep _).2.1
  have hdis : ∀ i j, i < j → j ≤ n → p j ∉ MulAction.orbit H (p i) := by
    intro i j hij hj hmem
    obtain ⟨j, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
    rw [hp j (by omega)] at hmem
    have h2 := (hrep (e.symm ⟨j, by omega⟩)).2.2
    have h3 := MulAction.orbit_eq_iff.2 hmem
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact (e.symm ⟨j, by omega⟩).2.2 (h2.trans h3)
    · obtain ⟨i, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
      rw [hp i (by omega)] at h3
      have h4 := (hrep (e.symm ⟨i, by omega⟩)).2.2
      have h5 := e.symm.injective (Subtype.ext (h2.trans (h3.trans h4.symm)))
      rw [Fin.mk.injEq] at h5
      omega
  obtain ⟨σ, t1, t2, E, t3, t4⟩ := join_path hS hconj hHK hgen hfull p (r := r) hr hrH hrx n hbig
    (fun i hi => by
      obtain ⟨s, hs, hsK, h⟩ := hadj _ (hpK i) _ (hpK (i + 1)) (hdis i (i + 1) (by omega) (by omega))
      exact ⟨p i, MulAction.mem_orbit_self _, s, hs, hsK, h⟩) hdis
  -- a step in the last orbit is left
  obtain ⟨w, hwE, hwo⟩ : (E ∩ MulAction.orbit H (p n)).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _)]
    have h2 := t4 n le_rfl
    rw [ite_eq_right (by omega)] at h2
    obtain ⟨g, hg, hgp⟩ := hbig n le_rfl
    have h3 : 1 < (MulAction.orbit H (p n)).ncard := (Set.one_lt_ncard (Set.toFinite _)).2
      ⟨_, smul_mem_orbit hg (MulAction.mem_orbit_self _), _, MulAction.mem_orbit_self _, hgp⟩
    omega
  obtain ⟨hwx, t, ht, htH, hσw⟩ := t3 w hwE
  let F : Finset V := (Set.toFinite {a | a ∈ MulAction.orbit K x ∧ ∀ h ∈ H, h • a = a}).toFinset
  have hF : ∀ a, a ∈ F ↔ a ∈ MulAction.orbit K x ∧ ∀ h ∈ H, h • a = a := fun a => by
    simp only [F, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hone : ∀ a ∈ F, MulAction.orbit H a = {a} := by
    intro a ha
    ext z
    constructor
    · intro hz
      obtain ⟨h, hh, rfl⟩ := exists_of_mem_orbit hz
      exact ((hF a).1 ha).2 h hh
    · rintro rfl; exact MulAction.mem_orbit_self _
  have hto : ∀ a ∈ F, ∀ u ∈ MulAction.orbit K x, u ≠ a → ∃ s ∈ S, s ∈ K ∧ a = s • u := by
    intro a ha u hu hua
    have hau : a ∉ MulAction.orbit H u := by
      intro h
      have := MulAction.orbit_eq_iff.2 h
      rw [hone a ha] at this
      have h2 : u ∈ ({a} : Set V) := by rw [this]; exact MulAction.mem_orbit_self u
      exact hua h2
    obtain ⟨s, hs, hsK, h⟩ := hadj u hu a ((hF a).1 ha).1 hau
    rw [hone a ha] at h
    exact ⟨s, hs, hsK, h.symm⟩
  have hwK : w ∈ MulAction.orbit K x := hsub _ (hpK n) _ hwo
  have hFU : ∀ a ∈ F, a ∉ {y | ∃ i ≤ n, y ∈ MulAction.orbit H (p i)} := by
    rintro a ha ⟨i, hi, h⟩
    obtain ⟨g, hg, hgp⟩ := hbig i hi
    have h2 := MulAction.orbit_eq_iff.2 h
    rw [hone a ha] at h2
    have h3 : p i ∈ ({a} : Set V) := h2 ▸ MulAction.mem_orbit_self _
    rw [Set.mem_singleton_iff] at h3
    exact hgp (h3 ▸ ((hF a).1 ha).2 g hg)
  obtain ⟨σ', s1, s2⟩ := insert_clique h1 (x := x) (w := w) F t1 ⟨n, le_rfl, hwo⟩
    ⟨0, by omega, MulAction.mem_orbit_self _⟩ hwx
    (fun a ha => by
      have hwo' : ∀ u ∈ MulAction.orbit H (p n), u ≠ a := fun u hu h =>
        hFU a ha ⟨n, le_rfl, h ▸ hu⟩
      refine ⟨hFU a ha, hto a ha w hwK (hwo' w hwo), ?_⟩
      have h2 : σ w ∈ MulAction.orbit H (p n) := by rw [hσw]; exact smul_mem_orbit htH hwo
      obtain ⟨s, hs, hsK, h⟩ := hto a ha _ (hsub _ (hpK n) _ h2) (hwo' _ h2)
      exact ⟨s⁻¹, hS s hs, K.inv_mem hsK, by rw [h, inv_smul_smul]⟩)
    (fun a ha b hb hab => hto a ha b ((hF b).1 hb).1 hab.symm)
  refine ⟨σ', ?_, s2.trans t2⟩
  have : {y | ∃ i ≤ n, y ∈ MulAction.orbit H (p i)} ∪ (F : Set V) = MulAction.orbit K x := by
    ext y
    constructor
    · rintro (⟨i, -, h⟩ | h)
      · exact hsub _ (hpK i) _ h
      · exact ((hF y).1 h).1
    · intro hy
      by_cases hfix : ∀ h ∈ H, h • y = y
      · exact Or.inr ((hF y).2 ⟨hy, hfix⟩)
      · push Not at hfix
        left
        by_cases hyx : MulAction.orbit H y = MulAction.orbit H x
        · exact ⟨0, by omega, hyx ▸ MulAction.mem_orbit_self y⟩
        · let A : Q := ⟨MulAction.orbit H y, ⟨y, hy, hfix, rfl⟩, hyx⟩
          refine ⟨e A + 1, by have := (e A).2; omega, ?_⟩
          rw [hp _ (e A).2, ← (hrep _).2.2]
          simp only [Fin.eta, Equiv.symm_apply_apply]
          exact MulAction.mem_orbit_self y
  rw [← this]; exact s1

/-- **From `H` to `K`.** `S` meets every coset of `H` in `K` except perhaps `H` itself, and every
element of `S ∩ K` is conjugate in `K` to an element of `H`. -/
theorem EdgeFull.step [Finite V] (h1 : (1 : G) ∈ S) (hS : ∀ s ∈ S, s⁻¹ ∈ S)
    (hconj : ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S) (hHK : H ≤ K)
    (hgen : H ≤ Subgroup.closure (S ∩ H)) (hfull : EdgeFull S H V)
    (hcos : ∀ k ∈ K, k ∉ H → ∃ s ∈ S, s ∈ K ∧ ∃ h ∈ H, s = h * k)
    (hcj : ∀ s ∈ S, s ∈ K → ∃ k ∈ K, k * s * k⁻¹ ∈ H) : EdgeFull S K V := by
  classical
  have core : ∀ x : V, ∀ r ∈ S, r ∈ H → r • x ≠ x →
      ∃ σ : Perm V, Tour S K (MulAction.orbit K x) σ ∧ σ x = r • x := by
    intro x r hr hrH hrx
    refine tour_of_adjacent h1 hS hconj hHK hgen hfull (fun u hu v hv huv => ?_) hr hrH hrx
    rw [← MulAction.orbit_eq_iff.2 hu] at hv
    obtain ⟨k, hk, rfl⟩ := exists_of_mem_orbit hv
    obtain ⟨s, hs, hsK, h, hh, rfl⟩ := hcos k hk fun h => huv ⟨⟨k, h⟩, rfl⟩
    exact ⟨_, hs, hsK, ⟨h, hh⟩, by rw [mul_smul]; rfl⟩
  intro x r hr hrK hrx
  obtain ⟨k, hk, hkr⟩ := hcj r hr hrK
  obtain ⟨σ, h2, h3⟩ := core (k • x) _ (hconj k r hr) hkr (by
    simp only [mul_smul, inv_smul_smul]
    exact fun h => hrx (MulAction.injective k h))
  rw [MulAction.orbit_eq_iff.2 (smul_mem_orbit hk (MulAction.mem_orbit_self x))] at h2
  refine ⟨_, h2.move hconj (K.inv_mem hk), ?_⟩
  show k⁻¹ • σ (k⁻¹⁻¹ • x) = r • x
  rw [inv_inv, h3]; simp only [mul_smul, inv_smul_smul]

/-- In the same situation `K` is generated by elements of `S`. -/
lemma gen_step (hHK : H ≤ K) (hgen : H ≤ Subgroup.closure (S ∩ H))
    (hcos : ∀ k ∈ K, k ∉ H → ∃ s ∈ S, s ∈ K ∧ ∃ h ∈ H, s = h * k) :
    K ≤ Subgroup.closure (S ∩ K) := by
  have h1 : H ≤ Subgroup.closure (S ∩ K) :=
    hgen.trans (Subgroup.closure_mono (Set.inter_subset_inter_right S hHK))
  intro k hk
  by_cases h : k ∈ H
  · exact h1 h
  · obtain ⟨s, hs, hsK, g, hg, e⟩ := hcos k hk h
    have : k = g⁻¹ * s := by rw [e, inv_mul_cancel_left]
    rw [this]
    exact mul_mem (inv_mem (h1 hg)) (Subgroup.subset_closure ⟨hs, hsK⟩)

/-- **Ladders.** Start with a group generated by one element of `S`, in which every element of `S`
other than `1` is a generator. Each further group `K` is related to the one before it, `H`, as in
`EdgeFull.step`: `S ∩ K` meets every coset of `H` in `K` other than `H`, and every element of `S ∩ K`
is conjugate in `K` to an element of `H`. -/
inductive Ladder (S : Set G) : Subgroup G → Prop
  | base (r : G) : r ∈ S →
      (∀ s ∈ S, s ∈ Subgroup.zpowers r → s = 1 ∨ Subgroup.zpowers s = Subgroup.zpowers r) →
      Ladder S (Subgroup.zpowers r)
  | step (H K : Subgroup G) : Ladder S H → H ≤ K →
      (∀ k ∈ K, k ∉ H → ∃ s ∈ S, s ∈ K ∧ ∃ h ∈ H, s = h * k) →
      (∀ s ∈ S, s ∈ K → ∃ k ∈ K, k * s * k⁻¹ ∈ H) → Ladder S K

/-- **Theorem 4.** At the top of a ladder every edge of every orbit is on a tour, whatever the action
is. -/
theorem Ladder.edgeFull [Finite V] (h1 : (1 : G) ∈ S) (hS : ∀ s ∈ S, s⁻¹ ∈ S)
    (hconj : ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S) {K : Subgroup G} (h : Ladder S K) :
    K ≤ Subgroup.closure (S ∩ K) ∧ EdgeFull S K V := by
  induction h with
  | base r hr hall =>
    refine ⟨?_, fun x s hs hsr hsx => ?_⟩
    · rw [Subgroup.zpowers_le]; exact Subgroup.subset_closure ⟨hr, Subgroup.mem_zpowers r⟩
    · rcases hall s hs hsr with rfl | h
      · exact absurd (one_smul G x) hsx
      · rw [← h]; exact tour_zpowers hs x
  | step H K _ hHK hcos hcj ih =>
    exact ⟨gen_step hHK ih.1 hcos, ih.2.step h1 hS hconj hHK ih.1 hcos hcj⟩

/-- From tours to Hamilton cycles, with a prescribed edge. -/
theorem EdgeFull.cycle [Fintype V] [DecidableEq V] [MulAction.IsPretransitive G V]
    (h3 : 3 ≤ Fintype.card V) (hfull : EdgeFull S ⊤ V) {X : SimpleGraph V}
    (hadj : ∀ s ∈ S, ∀ x : V, s • x = x ∨ X.Adj x (s • x)) {r : G} (hr : r ∈ S) {x : V}
    (hrx : r • x ≠ x) : ∃ p : X.Walk x x, p.IsHamiltonianCycle ∧ s(x, r • x) ∈ p.edges := by
  obtain ⟨σ, h1, h2⟩ := hfull x r hr trivial hrx
  have hall : ∀ y, y ∈ MulAction.orbit (⊤ : Subgroup G) x := by
    intro y
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
    exact ⟨⟨g, trivial⟩, rfl⟩
  have hsame : ∀ y z, σ.SameCycle y z := fun y z => (h1.one y (hall y) z).1 (hall z)
  rw [← h2]
  refine cycle_of_perm h3 σ (fun y => ?_) hsame x
  obtain ⟨s, hs, -, h⟩ := h1.arc y (hall y)
  rcases hadj s hs y with h' | h'
  · exfalso
    obtain ⟨i, hi⟩ := hsame y x
    rw [Function.IsFixedPt.perm_zpow (show σ y = y from h.trans h') i] at hi
    subst hi
    exact hrx (h2.symm.trans (h.trans h'))
  · rw [h]; exact h'

end Shifts
