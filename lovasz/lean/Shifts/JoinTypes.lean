import Shifts.JoinAround

/-!
# Joining orbits of three types

An abstract form of the main case of `Shifts.JoinAround`. `H` is a subgroup whose orbits have tours through
each edge. Some points are called *moved*: their orbits are adjacent to all orbits. Some other orbits are
put between two orbits of moved points on a path, and the remaining ones are inserted into steps of the
last orbit of moved points on that path.
-/

open Equiv
open scoped Classical

namespace Shifts

universe w

variable {G V : Type*} [Group G] [MulAction G V] {S : Set G} {H : Subgroup G}

/-- **Inserting an orbit.** `s` takes `v` into the orbit of `w`, and some step `t'` of `H` fixes `v` and moves
`s • v`. Then the orbit of `w` can be inserted between `v` and `t • v`. -/
lemma insert_of_move (hSi : ∀ s ∈ S, s⁻¹ ∈ S) (hSc : ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S)
    (hfull : EdgeFull S H V) {v w : V} {s : G} (hs : s ∈ S) (hsv : s • v ∈ MulAction.orbit H w)
    {t' : G} (ht' : t' ∈ S) (ht'H : t' ∈ H) (h1 : t' • v = v) (h2 : t' • s • v ≠ s • v) {t : G}
    (ht : t ∈ S) (htH : t ∈ H) :
    ∃ ν, Tour S ⊤ (MulAction.orbit H w) ν ∧ ∃ b ∈ MulAction.orbit H w,
      (∃ s ∈ S, s ∈ (⊤ : Subgroup G) ∧ ν b = s • v) ∧
        ∃ s ∈ S, s ∈ (⊤ : Subgroup G) ∧ t • v = s • b := by
  by_cases hc : t • s • v = s • v
  · obtain ⟨ν, hν, h3⟩ := hfull (s • v) t' ht' ht'H h2
    rw [MulAction.orbit_eq_iff.2 hsv] at hν
    refine ⟨ν, hν.mono le_top, s • v, hsv, ⟨t' * s * t'⁻¹, hSc _ _ hs, trivial, ?_⟩,
      t * s⁻¹ * t⁻¹, hSc _ _ (hSi s hs), trivial, ?_⟩
    · rw [h3, mul_smul, mul_smul, inv_smul_eq_iff.2 h1.symm]
    · rw [mul_smul, mul_smul, inv_smul_eq_iff.2 hc.symm, inv_smul_smul]
  · have h4 : t⁻¹ • t • s • v ≠ t • s • v := by rw [inv_smul_smul]; exact Ne.symm hc
    obtain ⟨ν, hν, h3⟩ := hfull (t • s • v) t⁻¹ (hSi t ht) (H.inv_mem htH) h4
    have h5 := smul_mem_orbit htH hsv
    rw [MulAction.orbit_eq_iff.2 h5] at hν
    refine ⟨ν, hν.mono le_top, t • s • v, h5, ⟨s, hs, trivial, by rw [h3, inv_smul_smul]⟩,
      t * s⁻¹ * t⁻¹, hSc _ _ (hSi s hs), trivial, ?_⟩
    rw [mul_smul, mul_smul, inv_smul_smul, inv_smul_smul]

/-- **Three types of orbits.** The points in `Mov` have orbits adjacent to all orbits. There are at most as
many orbits in `Com` as in `Mov`. The other orbits can be inserted into each step of an orbit in `Mov`, and
there is room for all of them in one orbit. -/
theorem tour_of_types [Finite V] (hS1 : (1 : G) ∈ S) (hSi : ∀ s ∈ S, s⁻¹ ∈ S)
    (hSc : ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S) (hgenH : H ≤ Subgroup.closure (S ∩ H))
    (hfull : EdgeFull S H V) {r : G} (hr : r ∈ S) (hrH : r ∈ H) {x : V} (hrx : r • x ≠ x)
    (Mov Com : V → Prop) (hMov : ∀ h ∈ H, ∀ v, Mov v → Mov (h • v))
    (hCom : ∀ h ∈ H, ∀ v, Com v → Com (h • v)) (hxM : Mov x)
    (hMbig : ∀ v, Mov v → ∃ h ∈ H, h • v ≠ v) (hCbig : ∀ v, Com v → ∃ h ∈ H, h • v ≠ v)
    (hadj : ∀ v, Mov v → ∀ w, ∃ s ∈ S, s • v ∈ MulAction.orbit H w)
    (hins : ∀ w, ¬ Mov w → ¬ Com w → (∃ h ∈ H, h • w ≠ w) → ∀ v, Mov v → ∀ t ∈ S, t ∈ H →
      ∃ ν, Tour S ⊤ (MulAction.orbit H w) ν ∧ ∃ b ∈ MulAction.orbit H w,
        (∃ s ∈ S, s ∈ (⊤ : Subgroup G) ∧ ν b = s • v) ∧
          ∃ s ∈ S, s ∈ (⊤ : Subgroup G) ∧ t • v = s • b)
    (hcount : Nat.card {Y : Quotient (MulAction.orbitRel H V) // ∃ v, Quotient.mk'' v = Y ∧ Com v} ≤
      Nat.card {Y : Quotient (MulAction.orbitRel H V) // ∃ v, Quotient.mk'' v = Y ∧ Mov v})
    (hroom : ∀ v, Mov v → ∃ (T : Type w) (_ : Finite T) (f : V → T),
      (∀ w w', ¬ Mov w → ¬ Com w → ¬ Mov w' → ¬ Com w' → f w = f w' → w ∈ MulAction.orbit H w') ∧
        Nat.card T + (if ∃ w, Com w then 1 else 0) + 1 ≤ (MulAction.orbit H v).ncard) :
    ∃ σ : Perm V, Tour S ⊤ (Set.univ : Set V) σ ∧ σ x = r • x := by
  let X := Quotient (MulAction.orbitRel H V)
  let mk : V → X := Quotient.mk''
  have hmk : ∀ v w : V, mk v = mk w ↔ v ∈ MulAction.orbit H w := fun v w => by
    show Quotient.mk'' v = Quotient.mk'' w ↔ _
    rw [Quotient.eq'']; exact MulAction.orbitRel_apply
  have : Fintype X := Fintype.ofFinite X
  let M : X → Prop := fun Y => ∃ v, mk v = Y ∧ Mov v
  let C : X → Prop := fun Y => ∃ v, mk v = Y ∧ Com v
  have hM : ∀ v, M (mk v) ↔ Mov v := by
    intro v
    constructor
    · rintro ⟨w, h, hw⟩
      obtain ⟨⟨k, hk⟩, rfl⟩ := (hmk v w).1 h.symm
      exact hMov k hk w hw
    · intro h; exact ⟨v, rfl, h⟩
  have hC : ∀ v, C (mk v) ↔ Com v := by
    intro v
    constructor
    · rintro ⟨w, h, hw⟩
      obtain ⟨⟨k, hk⟩, rfl⟩ := (hmk v w).1 h.symm
      exact hCom k hk w hw
    · intro h; exact ⟨v, rfl, h⟩
  -- the orbits on the path: all `M`, and all `C`
  let R : Finset X := Finset.univ.filter fun Y => Y ≠ mk x ∧ (M Y ∨ C Y)
  have hR : ∀ Y, Y ∈ R ↔ Y ≠ mk x ∧ (M Y ∨ C Y) := fun Y => by simp [R]
  have hxM' : M (mk x) := (hM x).2 hxM
  have hcount' : (R.filter fun Y => ¬ M Y).card ≤ (R.filter fun Y => M Y).card + 1 := by
    have h1 := hcount
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Fintype.card_subtype] at h1
    have h2 : (R.filter fun Y => ¬ M Y) ⊆ Finset.univ.filter fun Y => C Y := by
      intro Y hY
      rw [Finset.mem_filter, hR] at hY
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hY.1.2.resolve_left hY.2⟩
    have h3 : (Finset.univ.filter fun Y => M Y) ⊆ insert (mk x) (R.filter fun Y => M Y) := by
      intro Y hY
      rw [Finset.mem_filter] at hY
      by_cases h : Y = mk x
      · rw [h]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨(hR Y).2 ⟨h, Or.inl hY.2⟩, hY.2⟩)
    have h4 := Finset.card_le_card h2
    have h5 := (Finset.card_le_card h3).trans (Finset.card_insert_le _ _)
    exact h4.trans (h1.trans h5)
  obtain ⟨p', m, g1, g2, g3, g4⟩ := exists_chain M _ R rfl (fun _ => mk x) 0
    (fun i hi => absurd hi (by omega)) (fun i j hij hj => absurd hij (by omega))
    (fun i _ h => ((hR _).1 h).1 rfl) (by simpa [hxM'] using hcount')
  have hout : ∀ Y : X, mk Y.out = Y := fun Y => Quotient.out_eq' Y
  let pV : ℕ → V := fun i => if i = 0 then x else (p' i).out
  have hpV0 : pV 0 = x := by simp [pV]
  have hpV : ∀ i, mk (pV i) = p' i := by
    intro i
    by_cases h : i = 0
    · rw [h, hpV0]; exact g1.symm
    · have : pV i = (p' i).out := by simp [pV, h]
      rw [this]; exact hout _
  have hin : ∀ i ≤ m, M (p' i) ∨ C (p' i) := fun i hi => by
    rcases (g4 _).1 ⟨i, hi, rfl⟩ with ⟨j, -, h⟩ | h
    · left; rw [← h]; exact hxM'
    · exact ((hR _).1 h).2
  have hbig : ∀ i ≤ m, ∃ g ∈ H, g • pV i ≠ pV i := by
    intro i hi
    rcases hin i hi with h | h
    · exact hMbig _ ((hM _).1 (by rw [hpV]; exact h))
    · exact hCbig _ ((hC _).1 (by rw [hpV]; exact h))
  have hadj' : ∀ i < m, ∃ w ∈ MulAction.orbit H (pV i), ∃ s ∈ S, s ∈ (⊤ : Subgroup G) ∧
      s • w ∈ MulAction.orbit H (pV (i + 1)) := by
    intro i hi
    rcases g2 i hi with h | h
    · obtain ⟨s, hs, h1⟩ := hadj (pV i) ((hM _).1 (by rw [hpV]; exact h)) (pV (i + 1))
      exact ⟨pV i, MulAction.mem_orbit_self _, s, hs, trivial, h1⟩
    · obtain ⟨s, hs, h1⟩ := hadj (pV (i + 1)) ((hM _).1 (by rw [hpV]; exact h)) (pV i)
      exact ⟨s • pV (i + 1), h1, s⁻¹, hSi s hs, trivial, by
        rw [inv_smul_smul]; exact MulAction.mem_orbit_self _⟩
  have hdis : ∀ i j, i < j → j ≤ m → pV j ∉ MulAction.orbit H (pV i) := fun i j hij hj h =>
    g3 i j hij hj (by rw [← hpV, ← hpV]; exact ((hmk _ _).2 h).symm)
  obtain ⟨σ, t1, t2, E, t3, t4⟩ := join_path (K := ⊤) hSi hSc le_top hgenH hfull pV hr hrH
    (by rw [hpV0]; exact hrx) m hbig hadj' hdis
  rw [hpV0] at t2
  -- the last orbit of moved points on the path
  obtain ⟨i₀, hi₀, hM₀, hlast⟩ : ∃ i₀ ≤ m, M (p' i₀) ∧ (i₀ < m → ¬ M (p' m)) := by
    by_cases h : M (p' m)
    · exact ⟨m, le_rfl, h, fun h' => absurd h' (lt_irrefl m)⟩
    · have hm : m ≠ 0 := by
        rintro rfl; apply h; rw [g1]; exact hxM'
      have h1 := g2 (m - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at h1
      exact ⟨m - 1, by omega, h1.resolve_right h, fun _ => h⟩
  have hMv₀ : Mov (pV i₀) := (hM _).1 (by rw [hpV]; exact hM₀)
  -- the other orbits
  let F : Finset X := Finset.univ.filter fun Y => ¬ ∃ i ≤ m, p' i = Y
  have hF : ∀ Y, Y ∈ F ↔ ¬ ∃ i ≤ m, p' i = Y := fun Y => by simp [F]
  have hF1 : ∀ Y ∈ F, Y ≠ mk x ∧ Y ∉ R := fun Y hY => by
    rw [hF, g4] at hY
    push Not at hY
    exact ⟨fun h => hY.1 0 le_rfl h.symm, hY.2⟩
  have hF2 : ∀ Y ∈ F, ¬ M Y := fun Y hY h => (hF1 Y hY).2 ((hR Y).2 ⟨(hF1 Y hY).1, Or.inl h⟩)
  have hF3 : ∀ Y ∈ F, ¬ C Y := fun Y hY h => (hF1 Y hY).2 ((hR Y).2 ⟨(hF1 Y hY).1, Or.inr h⟩)
  have hF2' : ∀ Y ∈ F, ¬ Mov Y.out := fun Y hY h => hF2 Y hY ⟨_, hout Y, h⟩
  have hF3' : ∀ Y ∈ F, ¬ Com Y.out := fun Y hY h => hF3 Y hY ⟨_, hout Y, h⟩
  have hcard : F.card ≤ (E ∩ MulAction.orbit H (pV i₀)).ncard := by
    obtain ⟨T, hT, f, h1, h2⟩ := hroom _ hMv₀
    have h3 := t4 i₀ hi₀
    have h4 : F.card ≤ Nat.card T := by
      have e : Nat.card {Y // Y ∈ F} = F.card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      rw [← e]
      refine Nat.card_le_card_of_injective (fun Y : {Y // Y ∈ F} => f Y.1.out) ?_
      rintro ⟨Y, hY⟩ ⟨Y', hY'⟩ h
      have h5 := h1 _ _ (hF2' Y hY) (hF3' Y hY) (hF2' Y' hY') (hF3' Y' hY') h
      exact Subtype.ext ((hout Y).symm.trans (((hmk _ _).2 h5).trans (hout Y')))
    by_cases h : i₀ < m
    · have h5 : ∃ w, Com w := by
        obtain ⟨w, -, hw⟩ := (hin m le_rfl).resolve_left (hlast h)
        exact ⟨w, hw⟩
      rw [ite_eq_left h5] at h2
      rw [ite_eq_left h] at h3
      omega
    · rw [ite_eq_right h] at h3
      omega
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
      have hMw : ∀ w ∈ MulAction.orbit H (pV i₀), Mov w := by
        rintro _ ⟨⟨k, hk⟩, rfl⟩; exact hMov k hk _ hMv₀
      by_cases hc : ∃ h ∈ H, h • Y.out ≠ Y.out
      · exact hins _ (hF2' Y hY) (hF3' Y hY) hc w (hMw w hw) t ht htH
      · push Not at hc
        have hsing : MulAction.orbit H Y.out = {Y.out} := by
          ext z
          constructor
          · rintro ⟨⟨h, hh⟩, rfl⟩; exact hc h hh
          · rintro rfl; exact MulAction.mem_orbit_self _
        have hone : ∀ w ∈ MulAction.orbit H (pV i₀), ∃ s ∈ S, s • w = Y.out := by
          intro w hw
          obtain ⟨s, hs, h⟩ := hadj w (hMw w hw) Y.out
          rw [hsing] at h
          exact ⟨s, hs, h⟩
        show ∃ ν, Tour S ⊤ (MulAction.orbit H Y.out) ν ∧ _
        rw [hsing]
        obtain ⟨s, hs, h1⟩ := hone w hw
        obtain ⟨s', hs', h2⟩ := hone (t • w) (smul_mem_orbit htH hw)
        exact ⟨1, tour_singleton hS1 _, _, rfl, ⟨s, hs, trivial, h1.symm⟩,
          s'⁻¹, hSi s' hs', trivial, by rw [← h2, inv_smul_smul]⟩)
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

end Shifts
