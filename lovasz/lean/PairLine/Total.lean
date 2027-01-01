import PairLine.Free
import PairLine.Odd
import PairLine.Hang
import PairLine.Cut
import PairLine.Number
import PairLine.Double

/-! Every index: Hamilton cycle whenever `(ab)⁴ = 1` and `(ab)²` maps `⟨b, c⟩` to itself. -/

set_option linter.unusedSectionVars false

namespace PairLine

open Classical

section matchings
variable {X Q : Type*} {ι : Q → Q} {π : Q → X}

/-- Choose an edge for every pair of a matching. -/
lemma lift_match [Finite X] (D : Darts ι π) (f : X → X) (ff : ∀ v, f (f v) = v)
    (hf : ∀ v, f v ≠ v → ∃ q, π q = v ∧ π (ι q) = f v) :
    ∃ m : X → Option Q, (∀ x, m x = none ↔ f x = x) ∧ (∀ x q, m x = some q → π q = x ∧ π (ι q) = f x) ∧
      ∀ x q, m x = some q → m (π (ι q)) = some (ι q) := by
  have : Fintype X := Fintype.ofFinite _
  have h : ∀ v, ∃ o : Option Q, (o = none ↔ f v = v) ∧ ∀ q, o = some q → π q = v ∧ π (ι q) = f v := by
    intro v
    by_cases h : f v = v
    · exact ⟨none, by simp [h], by simp⟩
    · obtain ⟨q, hq⟩ := hf v h
      exact ⟨some q, by simp [h], fun q' h' => by cases h'; exact hq⟩
  choose o o1 o2 using h
  let n : X → ℕ := fun x => Fintype.equivFin X x
  have ni : ∀ x y, n x = n y → x = y := fun x y h => (Fintype.equivFin X).injective (Fin.ext h)
  refine ⟨fun x => if n x < n (f x) then o x else (o (f x)).map ι, fun x => ?_, fun x q h => ?_, fun x q h => ?_⟩
  · dsimp only
    split_ifs
    · exact o1 x
    · rw [Option.map_eq_none_iff, o1, ff]; exact eq_comm
  · dsimp only at h
    split_ifs at h
    · exact o2 x q h
    · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
      have := o2 _ p hp
      rw [ff] at this
      exact ⟨this.2, by rw [D.inv]; exact this.1⟩
  · dsimp only at h ⊢
    split_ifs at h with h1
    · rw [(o2 x q h).2, ff, ite_eq_right (by omega), h]; rfl
    · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
      have h2 := o2 _ p hp
      have h3 : n x ≠ n (f x) := fun h3 => by
        rw [(o1 (f x)).2 (by rw [ff]; exact ni _ _ h3)] at hp; exact absurd hp (by simp)
      rw [D.inv, h2.1, ff, ite_eq_left (by omega), hp]

/-- A matching that misses one point. -/
lemma miss_of [Finite X] (D : Darts ι π) {t : X} (f : X → X) (ff : ∀ v, f (f v) = v)
    (hf : ∀ v, f v ≠ v → ∃ q, π q = v ∧ π (ι q) = f v) (h : ∀ v, f v = v ↔ v = t) : ∃ m, Miss ι π t m := by
  obtain ⟨m, m1, m2, m3⟩ := lift_match D f ff hf
  exact ⟨m, fun x => (m1 x).trans (h x), fun x q h => (m2 x q h).1, m3⟩

/-- A matching that misses three points, and one more edge. -/
lemma miss_add [Finite X] (D : Darts ι π) {t v w : X} (f : X → X) (ff : ∀ v, f (f v) = v)
    (hf : ∀ v, f v ≠ v → ∃ q, π q = v ∧ π (ι q) = f v) (h : ∀ x, f x = x ↔ x = v ∨ x = t ∨ x = w)
    (q : Q) (qv : π q = v) (qw : π (ι q) = w) (vt : v ≠ t) (wt : w ≠ t) : ∃ m, Miss ι π t m ∧ m v = some q := by
  obtain ⟨m, m1, m2, m3⟩ := lift_match D f ff hf
  have vw : w ≠ v := by rw [← qv, ← qw]; exact D.ne q
  have hv := (h v).2 (by simp)
  have hw := (h w).2 (by simp)
  refine ⟨fun x => if x = v then some q else if x = w then some (ι q) else m x,
    ⟨fun x => ?_, fun x p hp => ?_, fun x p hp => ?_⟩, by simp⟩
  · split_ifs with h1 h2
    · simp [h1, vt]
    · simp [h2, wt]
    · rw [m1, h]; simp [h1, h2]
  · split_ifs at hp with h1 h2
    · cases hp; rw [qv, h1]
    · cases hp; rw [qw, h2]
    · exact (m2 x p hp).1
  · split_ifs at hp with h1 h2
    · cases hp; rw [qw, ite_eq_right vw, ite_eq_left rfl]
    · cases hp; rw [D.inv, qv, ite_eq_left rfl]
    · have h3 := (m2 x p hp).2
      have h4 : f x ≠ v := fun h => h1 (by rw [← ff x, h, hv])
      have h5 : f x ≠ w := fun h => h2 (by rw [← ff x, h, hw])
      have h6 := m3 x p hp
      rw [h3] at h6 ⊢
      rw [ite_eq_right h4, ite_eq_right h5, h6]

end matchings

universe u
variable {G : Type u} [Group G] {a b c z : G} {E : Subgroup G}

section
variable (H : Base a b c z E)
include H

/-- The lines of the blocks, and the parity of the number of letters inside a block. -/
theorem exists_lines (b1 : b ≠ 1) (z1 : z ≠ 1) (zb1 : z ≠ b) :
    ∃ lam kap : G → ZMod 2, (∀ g, lam (g * b) = lam g) ∧ (∀ g, lam (g * c) = lam g) ∧
      (∀ g, lam (g * z) = lam g + 1) ∧ (∀ g, kap (g * b) = kap g + 1) ∧ (∀ g, kap (g * c) = kap g + 1) ∧
      ∀ g, kap (g * z) = kap g := by
  have z2 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  have bi := inv_eq_of_mul_eq_one_left H.bb
  have zi := inv_eq_of_mul_eq_one_left H.zz
  let P : G → ZMod 2 → ZMod 2 → Prop := fun x e e' => ∃ i : ℤ, x = (b * c) ^ i * (zp z e * zp b e')
  have vz : ∀ e e' : ZMod 2, V4 b z (zp z e * zp b e') := by
    intro e e'; unfold zp V4; split_ifs <;> simp
  have inj : ∀ e e' f f' : ZMod 2, zp z e * zp b e' = zp z f * zp b f' → e = f ∧ e' = f' := by
    have h1 : (1 : ZMod 2) ≠ 0 := by decide
    have h2 : z * b ≠ 1 := fun h => zb1 (by rw [← bi]; exact eq_inv_of_mul_eq_one_left h)
    intro e e' f f' h
    rcases z2 e with h3 | h3 <;> rcases z2 e' with h4 | h4 <;> rcases z2 f with h5 | h5 <;>
      rcases z2 f' with h6 | h6 <;> subst h3 <;> subst h4 <;> subst h5 <;> subst h6 <;>
      simp [zp, b1, z1, zb1, h2, b1.symm, z1.symm, zb1.symm, h2.symm] at h ⊢
  have uniq : ∀ x e e' f f', P x e e' → P x f f' → e = f ∧ e' = f' := by
    rintro x e e' f f' ⟨i, h⟩ ⟨j, h'⟩
    apply inj
    have h1 : (b * c) ^ (-j + i) = zp z f * zp b f' * (zp z e * zp b e')⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, zpow_add, mul_assoc, ← h, h', zpow_neg, inv_mul_cancel_left]
    have h2 := H.ind _ (by rw [h1]; exact H.v4_mul (vz _ _) (H.v4_inv (vz _ _)))
    rw [h2, eq_mul_inv_iff_mul_eq, one_mul] at h1
    exact h1
  have ex : ∀ x ∈ E, ∃ e e', P x e e' := by
    intro x hx
    obtain ⟨i, t, h | h | h | h, e⟩ := H.form x hx
    · exact ⟨0, 0, i, by rw [e, h]; simp [zp]⟩
    · exact ⟨0, 1, i, by rw [e, h]; simp [zp]⟩
    · exact ⟨1, 0, i, by rw [e, h]; simp [zp]⟩
    · exact ⟨1, 1, i, by rw [e, h]; simp [zp]⟩
  have pb : ∀ x e e', P x e e' → P (x * b) e (e' + 1) := by
    rintro x e e' ⟨i, h⟩
    refine ⟨i, ?_⟩
    rw [h, mul_assoc, mul_assoc]
    rcases z2 e' with h' | h' <;> subst h'
    · simp [zp]
    · simp [zp, H.bb, show (1 : ZMod 2) + 1 = 0 by decide]
  have pz : ∀ x e e', P x e e' → P (x * z) (e + 1) e' := by
    rintro x e e' ⟨i, h⟩
    refine ⟨i, ?_⟩
    have h1 : zp b e' * z = z * zp b e' := by
      unfold zp; split_ifs
      · rw [one_mul, mul_one]
      · exact H.bz.symm
    rw [h, mul_assoc, mul_assoc, h1, ← mul_assoc (zp z e)]
    congr 2
    rcases z2 e with h' | h' <;> subst h'
    · simp [zp]
    · simp [zp, H.zz, show (1 : ZMod 2) + 1 = 0 by decide]
  have pr : ∀ x e e', P x e e' → P (x * (b * c)) e e' := by
    have zr : ∀ i : ℤ, ∃ j : ℤ, z * (b * c) ^ i = (b * c) ^ j * z := fun i => by
      obtain ⟨j, hj⟩ := H.pow i
      exact ⟨j, by rw [← hj, H.rz]⟩
    have br : ∀ i : ℤ, b * (b * c) ^ i = (b * c) ^ (-i) * b := fun i => by
      have h1 : b * (b * c) * b⁻¹ = (b * c)⁻¹ := by
        rw [mul_inv_rev, bi, inv_eq_of_mul_eq_one_left H.cc, ← mul_assoc, H.bb, one_mul]
      have := (conj_zpow (i := i) (a := b) (b := b * c)).symm
      rw [h1, inv_zpow, ← zpow_neg] at this
      rw [← this, inv_mul_cancel_right]
    have v1 : ∀ e' : ZMod 2, ∀ i : ℤ, ∃ j : ℤ, zp b e' * (b * c) ^ i = (b * c) ^ j * zp b e' := by
      intro e' i; unfold zp; split_ifs
      · exact ⟨i, by simp⟩
      · exact ⟨-i, br i⟩
    have v2 : ∀ e : ZMod 2, ∀ i : ℤ, ∃ j : ℤ, zp z e * (b * c) ^ i = (b * c) ^ j * zp z e := by
      intro e i; unfold zp; split_ifs
      · exact ⟨i, by simp⟩
      · exact zr i
    rintro x e e' ⟨i, h⟩
    obtain ⟨j, hj⟩ := v1 e' 1
    obtain ⟨l, hl⟩ := v2 e j
    rw [zpow_one] at hj
    refine ⟨i + l, ?_⟩
    rw [h, mul_assoc, mul_assoc, hj, ← mul_assoc (zp z e), hl, zpow_add]; simp only [mul_assoc]
  have pc : ∀ x e e', P x e e' → P (x * c) e (e' + 1) := by
    intro x e e' h
    have := pr _ _ _ (pb _ _ _ h)
    rwa [← mul_assoc, H.rb] at this
  have hr : ∀ g : G, (Quotient.out (g : G ⧸ E))⁻¹ * g ∈ E := fun g => by
    rw [← QuotientGroup.eq]; exact Quotient.out_eq _
  choose lam kap hP using fun g : G => ex _ (hr g)
  have step : ∀ g s : G, s ∈ E → ∀ e e', P ((Quotient.out (g : G ⧸ E))⁻¹ * g * s) e e' →
      lam (g * s) = e ∧ kap (g * s) = e' := by
    intro g s hs e e' h
    have h1 := hP (g * s)
    rw [H.mk_mul hs, ← mul_assoc] at h1
    exact uniq _ _ _ _ _ h1 h
  have cE : c ∈ E := by
    have := E.mul_mem H.bE H.rE
    rwa [← mul_assoc, H.bb, one_mul] at this
  exact ⟨lam, kap, fun g => (step g b H.bE _ _ (pb _ _ _ (hP g))).1, fun g => (step g c cE _ _ (pc _ _ _ (hP g))).1,
    fun g => (step g z H.zE _ _ (pz _ _ _ (hP g))).1, fun g => (step g b H.bE _ _ (pb _ _ _ (hP g))).2,
    fun g => (step g c cE _ _ (pc _ _ _ (hP g))).2, fun g => (step g z H.zE _ _ (pz _ _ _ (hP g))).2⟩

/-- The four-group. -/
def Vs : Subgroup G where
  carrier := {t | V4 b z t}
  one_mem' := Or.inl rfl
  mul_mem' := fun h h' => H.v4_mul h h'
  inv_mem' := fun h => H.v4_inv h

/-- The octagon at `g`, seen from the other side. -/
def flip : G ⧸ Vs H → G ⧸ Vs H :=
  Quotient.lift (fun g => ((g * a : G) : G ⧸ Vs H)) fun g g' h => by
    have h : V4 b z (g⁻¹ * g') := QuotientGroup.leftRel_apply.1 h
    refine QuotientGroup.eq.2 ?_
    have := v4_a H h
    change V4 b z _
    rwa [mul_inv_rev, inv_eq_of_mul_eq_one_left H.aa, mul_assoc a, ← mul_assoc g⁻¹, ← mul_assoc]

/-- The block of an octagon. -/
def side : G ⧸ Vs H → G ⧸ E :=
  Quotient.lift (fun g => ((g : G) : G ⧸ E)) fun g g' h => by
    have h : V4 b z (g⁻¹ * g') := QuotientGroup.leftRel_apply.1 h
    exact QuotientGroup.eq.2 (H.v4_mem h)

lemma flip_mk (g : G) : flip H (g : G ⧸ Vs H) = ((g * a : G) : G ⧸ Vs H) := rfl
lemma side_mk (g : G) : side H (g : G ⧸ Vs H) = ((g : G) : G ⧸ E) := rfl

lemma darts : Darts (flip H) (side H) := by
  constructor
  · intro q
    induction q using QuotientGroup.induction_on with | _ g =>
    rw [flip_mk, flip_mk, H.ra]
  · intro q
    induction q using QuotientGroup.induction_on with | _ g =>
    rw [flip_mk, side_mk, side_mk]; exact H.ne_a g

/-- A function of octagons. -/
lemma lift_fun (f : G → ZMod 2) (fb : ∀ g, f (g * b) = f g) (fz : ∀ g, f (g * z) = f g) :
    ∃ F : G ⧸ Vs H → ZMod 2, ∀ g : G, F (g : G ⧸ Vs H) = f g := by
  refine ⟨Quotient.lift f fun g g' h => ?_, fun g => rfl⟩
  have h : V4 b z (g⁻¹ * g') := QuotientGroup.leftRel_apply.1 h
  have e : g' = g * (g⁻¹ * g') := by group
  rw [e]
  rcases h with h | h | h | h <;> rw [h]
  · rw [mul_one]
  · rw [fb]
  · rw [fz]
  · rw [← mul_assoc, fb, fz]

/-- Edges of the graph of blocks are octagons. -/
lemma adj_dart {v w : G ⧸ E} (h : (blocks a E H.aa H.aE).Adj v w) :
    ∃ q, side H q = v ∧ side H (flip H q) = w := by
  obtain ⟨x, h1, h2⟩ := h
  exact ⟨(x : G ⧸ Vs H), h1, h2⟩

lemma dart_adj (q : G ⧸ Vs H) : (blocks a E H.aa H.aE).Adj (side H q) (side H (flip H q)) := by
  induction q using QuotientGroup.induction_on with | _ g => exact ⟨g, rfl, rfl⟩

/-- The mates in a matching of octagons are a matching of blocks. -/
lemma mate_blocks [Fintype (G ⧸ E)] [Fintype (G ⧸ Vs H)] {t : G ⧸ E} {m} (hm : Miss (flip H) (side H) t m) (v : G ⧸ E) :
    mate (flip H) (side H) m (mate (flip H) (side H) m v) = v ∧
      (mate (flip H) (side H) m v ≠ v → (blocks a E H.aa H.aE).Adj v (mate (flip H) (side H) m v)) ∧
      (mate (flip H) (side H) m v = v ↔ v = t) := by
  have D := darts H
  refine ⟨mate_mate D hm v, fun h => ?_, mate_eq D hm, fun h => by rw [h]; exact mate_t D hm⟩
  have hv : v ≠ t := fun h' => h (by rw [h']; exact mate_t D hm)
  obtain ⟨q, hq⟩ := ex_dart D hm hv
  have := dart_adj H q
  rwa [hm.start _ _ hq, ← mate_some D hq] at this

/-- Symmetries carry every edge to every other edge. -/
lemma blocks_arc (x y x' y' : G ⧸ E) (h : (blocks a E H.aa H.aE).Adj x y) (h' : (blocks a E H.aa H.aE).Adj x' y') :
    ∃ φ : blocks a E H.aa H.aE ≃g blocks a E H.aa H.aE, φ x = x' ∧ φ y = y' := by
  obtain ⟨g, rfl, rfl⟩ := h
  obtain ⟨g', rfl, rfl⟩ := h'
  have key : ∀ (g : G) (u v : G ⧸ E), (blocks a E H.aa H.aE).Adj u v →
      (blocks a E H.aa H.aE).Adj (g • u) (g • v) := by
    rintro g u v ⟨x, rfl, rfl⟩
    exact ⟨g * x, rfl, by rw [mul_assoc]; rfl⟩
  refine ⟨⟨MulAction.toPerm (g' * g⁻¹), fun {u v} => ⟨fun h => ?_, key _ _ _⟩⟩, ?_, ?_⟩
  · have := key (g' * g⁻¹)⁻¹ _ _ h
    simp only [MulAction.toPerm_apply] at this
    rwa [smul_smul, smul_smul, inv_mul_cancel, one_smul, one_smul] at this
  · change (((g' * g⁻¹) * g : G) : G ⧸ E) = _
    rw [inv_mul_cancel_right]
  · change (((g' * g⁻¹) * (g * a) : G) : G ⧸ E) = _
    rw [← mul_assoc, inv_mul_cancel_right]

/-- Every index: either there is an odd ring of blocks that gives a Hamilton cycle, or the number of letters
has a parity. -/
theorem ring_or_par [Fintype G] (hg : Subgroup.closure ({a, b, c} : Set G) = ⊤) (hodd : ¬ Even E.index)
    (ha : a ≠ 1) (hb : b ≠ 1) (hc : c ≠ 1) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (z1 : z ≠ 1) :
    (∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle) ∨
      ∃ lam kap, Par a b c z lam kap := by
  have : Fintype (G ⧸ E) := Fintype.ofFinite _
  have : Fintype (G ⧸ Vs H) := Fintype.ofFinite _
  have c2 : ∀ u : ZMod 2, u + 1 + 1 = u := by decide
  have zb1 : z ≠ b := fun h => ha (by
    have h1 := H.aba 1
    simp only [one_mul] at h1
    rw [h, H.bb] at h1
    have h2 : b = 1 := by
      have := congrArg (fun x => a * x * a) h1
      simp only [← mul_assoc] at this
      rwa [H.aa, one_mul, H.ra, mul_one, H.aa] at this
    exact absurd h2 hb)
  obtain ⟨lam, kap, lb, lc, lz, kb, kc, kz⟩ := exists_lines H hb z1 zb1
  have hconn := blocks_conn H hg
  have aba : ∀ g : G, g * b * a = g * a * z * b := fun g => by rw [← H.aba, H.ra]
  have D := darts H
  obtain ⟨ε, hε⟩ := lift_fun H (fun g => kap g + kap (g * a) + 1)
    (fun g => by rw [aba, kb, kb, kz]; generalize kap g = s; generalize kap (g * a) = s'; revert s s'; decide)
    (fun g => by rw [H.za, kz, kz])
  have hmiss : ∀ x, ∃ m, Miss (flip H) (side H) x m := by
    intro x
    obtain ⟨M, hM⟩ := exists_near hconn (blocks_trans H) (by rw [← Nat.card_eq_fintype_card]; exact hodd) x
    exact miss_of D M (fun v => (hM v).1) (fun v h => adj_dart H ((hM v).2.1 h)) (fun v => (hM v).2.2)
  rcases odd_or_even D ε (fun q => by
      induction q using QuotientGroup.induction_on with | _ g =>
      rw [flip_mk, hε, hε, H.ra]; ring) hmiss with ⟨δ, hδ⟩ | ⟨m, s, u, d, R⟩
  · right
    have cE : c ∈ E := by
      have := E.mul_mem H.bE H.rE
      rwa [← mul_assoc, H.bb, one_mul] at this
    refine ⟨lam, fun g => kap g + δ (g : G ⧸ E), lb, lc, lz, fun g => ?_, fun g => ?_, fun g => ?_⟩
    · have := hδ (g : G ⧸ Vs H)
      rw [hε, flip_mk, side_mk, side_mk] at this
      generalize kap g = A at this ⊢
      generalize kap (g * a) = B at this ⊢
      generalize δ (g : G ⧸ E) = C at this ⊢
      generalize δ ((g * a : G) : G ⧸ E) = F at this ⊢
      revert A B C F; decide
    · rw [kb, H.mk_mul H.bE]; ring
    · rw [kc, H.mk_mul cE]; ring
  · left
    let y : ℕ → G := fun i => Quotient.out (d i)
    have hy : ∀ i, ((y i : G) : G ⧸ Vs H) = d i := fun i => Quotient.out_eq _
    have y1 : ∀ i, ((y i : G) : G ⧸ E) = side H (d i) := fun i => by rw [← hy]; rfl
    have y2 : ∀ i, ((y i * a : G) : G ⧸ E) = side H (flip H (d i)) := fun i => by rw [← hy]; rfl
    have y3 : ∀ i, i ≤ 2 * s → ((y i : G) : G ⧸ E) = u i := fun i hi => by rw [y1, R.st i hi]
    refine ham_of_odd H kap kb kc kz hconn (mate (flip H) (side H) m) R.one y (fun v => ?_) (fun i hi => ?_) ?_
      (fun i j hi hj h => ?_) (fun i hi => ?_) ?_ ha hb hc hab hac hbc
    · rw [y3 0 (by omega)]; exact mate_blocks H R.miss v
    · rw [y2, R.nx i hi, y3 _ (by omega)]
    · rw [y2, R.nl, y3 0 (by omega)]
    · rw [y3 i hi, y3 j hj] at h; exact R.inj i j hi hj h
    · obtain ⟨j, hj, h⟩ := R.pres i hi
      exact ⟨j, hj, by rw [y3 i hi, y3 j hj, h]⟩
    · refine Eq.trans ?_ R.odd
      exact Finset.sum_congr rfl fun i _ => by have := hε (y i); rw [hy] at this; exact this.symm

/-- **Blocks with at least three neighbours.** -/
theorem ham_of_par [Fintype G] {lam kap : G → ZMod 2} (K : Par a b c z lam kap)
    (hg : Subgroup.closure ({a, b, c} : Set G) = ⊤) (hodd : ¬ Even E.index)
    (a1 : a * (b * c) * a ∉ E) (a2 : a * (b * c) ^ 2 * a ∉ E) (h4 : 4 ∣ orderOf (b * c)) {l : ℕ}
    (hl : z * (b * c) * z = (b * c) ^ l) (lm : l < orderOf (b * c)) (l1 : l ≠ 1)
    (ll : l * l % orderOf (b * c) = 1 % orderOf (b * c)) (l2 : ¬ orderOf (b * c) ∣ 2 * (l + 1))
    (ha : a ≠ 1) (hb : b ≠ 1) (hc : c ≠ 1) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have : Fintype (G ⧸ E) := Fintype.ofFinite _
  have : Fintype (G ⧸ Vs H) := Fintype.ofFinite _
  have hm0 : 0 < orderOf (b * c) := orderOf_pos _
  have ai := inv_eq_of_mul_eq_one_left H.aa
  have zi := inv_eq_of_mul_eq_one_left H.zz
  have z2 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  have hconn := blocks_conn H hg
  have D := darts H
  have odd : ¬ Even (Fintype.card (G ⧸ E)) := by rw [← Nat.card_eq_fintype_card]; exact hodd
  have mρ : ∀ (i : ℕ) (x : G), ((x * (b * c) ^ i : G) : G ⧸ E) = x := fun i x => H.mk_mul (E.pow_mem H.rE i) x
  -- octagons that lead to the same block
  have same : ∀ (x : G) (i j : ℕ), ((x * (b * c) ^ i * a : G) : G ⧸ E) = ((x * (b * c) ^ (i + j) * a : G) : G ⧸ E) ↔
      a * (b * c) ^ j * a ∈ E := by
    intro x i j
    rw [QuotientGroup.eq]
    have : (x * (b * c) ^ i * a)⁻¹ * (x * (b * c) ^ (i + j) * a) = a * (b * c) ^ j * a := by
      rw [pow_add]; simp only [mul_inv_rev, ai]; group
    rw [this]
  -- the period
  have pm : ∀ i j : ℕ, a * (b * c) ^ (i + j) * a = (a * (b * c) ^ i * a) * (a * (b * c) ^ j * a) := fun i j => by
    rw [pow_add]; simp only [← mul_assoc]; rw [H.ra]
  have hex : ∃ e : ℕ, 0 < e ∧ a * (b * c) ^ e * a ∈ E :=
    ⟨orderOf (b * c), hm0, by rw [pow_orderOf_eq_one, mul_one, H.aa]; exact E.one_mem⟩
  obtain ⟨e0, eE⟩ := Nat.find_spec hex
  have emin : ∀ i, 0 < i → a * (b * c) ^ i * a ∈ E → Nat.find hex ≤ i := fun i h h' => Nat.find_min' hex ⟨h, h'⟩
  set e := Nat.find hex with he
  have emul : ∀ n : ℕ, a * (b * c) ^ (e * n) * a ∈ E := by
    intro n
    induction n with
    | zero => rw [mul_zero, pow_zero, mul_one, H.aa]; exact E.one_mem
    | succ n ih => rw [mul_add, mul_one, pm]; exact E.mul_mem ih eE
  have edvd : ∀ i, a * (b * c) ^ i * a ∈ E → e ∣ i := by
    intro i hi
    by_contra h
    have h1 : 0 < i % e := Nat.pos_of_ne_zero fun h' => h (Nat.dvd_of_mod_eq_zero h')
    have h2 : a * (b * c) ^ (i % e) * a ∈ E := by
      have h3 := pm (e * (i / e)) (i % e)
      rw [Nat.div_add_mod] at h3
      rw [h3] at hi
      exact (E.mul_mem_cancel_left (emul _)).1 hi
    exact absurd (emin _ h1 h2) (not_le.2 (Nat.mod_lt _ e0))
  have em : e ∣ orderOf (b * c) := edvd _ (by rw [pow_orderOf_eq_one, mul_one, H.aa]; exact E.one_mem)
  have e3 : 3 ≤ e := by
    have h1 : e ≠ 1 := fun h => a1 (by rw [h, pow_one] at eE; exact eE)
    have h2 : e ≠ 2 := fun h => a2 (by rw [h] at eE; exact eE)
    omega
  -- three positions
  obtain ⟨x₁, x₂, x₃, y₁, y₂, y₃, P1, P2, P3, x12, x23, y32, y21⟩ := rev3 h4 hm0 ll lm l1 l2 em e3
  obtain ⟨y, ky⟩ : ∃ y : G, kap y = 0 := by
    rcases z2 (kap 1) with h | h
    · exact ⟨1, h⟩
    · exact ⟨1 * b, by rw [K.kb, h]; decide⟩
  let x : Fin 3 → ℕ := ![x₁, x₂, x₃]
  let y' : Fin 3 → ℕ := ![y₁, y₂, y₃]
  have hP : ∀ i, Pos (orderOf (b * c)) l e (x i) (y' i) := by
    intro i; fin_cases i
    exacts [P1, P2, P3]
  have mono : ∀ i j, i ≠ j → x i < x j ∧ y' j < y' i ∨ x j < x i ∧ y' i < y' j := by
    have h1 : x 0 = x₁ := rfl
    have h2 : x 1 = x₂ := rfl
    have h3 : x 2 = x₃ := rfl
    have h4 : y' 0 = y₁ := rfl
    have h5 : y' 1 = y₂ := rfl
    have h6 : y' 2 = y₃ := rfl
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h1, h2, h3, h4, h5, h6] <;>
      first | exact absurd rfl hij | omega
  have conj : ∀ i, z * (b * c) ^ (x i) * z = (b * c) ^ (y' i) := fun i => by
    have h1 := (conj_pow (i := x i) (a := z) (b := b * c)).symm
    rw [zi, hl, ← pow_mul] at h1
    rw [h1, ← (hP i).2.2.2.2.1, pow_mod_orderOf]
  let q : Fin 3 → G ⧸ Vs H := fun i => ((y * (b * c) ^ (x i) : G) : G ⧸ Vs H)
  have hq : Function.Injective q := by
    intro i j h
    by_contra hij
    have h1 : V4 b z ((y * (b * c) ^ (x i))⁻¹ * (y * (b * c) ^ (x j))) := QuotientGroup.eq.1 h
    have h2 : (y * (b * c) ^ (x i))⁻¹ * (y * (b * c) ^ (x j)) = (b * c) ^ (-(x i : ℤ) + x j) := by
      rw [zpow_add, zpow_neg, zpow_natCast, zpow_natCast]; group
    rw [h2] at h1
    have h3 := H.ind _ h1
    rw [zpow_add, zpow_neg, zpow_natCast, zpow_natCast, inv_mul_eq_one] at h3
    have h4 := pow_injOn_Iio_orderOf (Set.mem_Iio.2 (hP i).2.1) (Set.mem_Iio.2 (hP j).2.1) h3
    have := mono i j hij
    omega
  set t : G ⧸ E := ((y * a : G) : G ⧸ E) with ht
  have vt : ((y : G) : G ⧸ E) ≠ t := (H.ne_a y).symm
  have sq : ∀ i, side H (q i) = ((y : G) : G ⧸ E) := fun i => mρ _ _
  have wt : ∀ i, side H (flip H (q i)) ≠ t := fun i h => by
    have h1 := (same y 0 (x i)).1 (by rw [pow_zero, mul_one, zero_add]; exact h.symm)
    exact (hP i).2.2.2.2.2 (edvd _ h1)
  -- the matchings
  have hmiss : ∀ i, ∃ m, Miss (flip H) (side H) t m ∧ m ((y : G) : G ⧸ E) = some (q i) := by
    intro i
    obtain ⟨d, hd⟩ : ∃ d, ∀ v, dg (blocks a E H.aa H.aE) v = d := by
      refine ⟨dg (blocks a E H.aa H.aE) ((1 : G) : G ⧸ E), fun v => ?_⟩
      obtain ⟨φ, hφ⟩ := blocks_trans H ((1 : G) : G ⧸ E) v
      rw [← hφ, dg_iso]
    have d3 : 3 ≤ d := by
      rw [← hd ((1 : G) : G ⧸ E), dg, Finset.sum_boole]
      have c3 : ({(((b * c) ^ 0 * a : G) : G ⧸ E), (((b * c) ^ 1 * a : G) : G ⧸ E),
          (((b * c) ^ 2 * a : G) : G ⧸ E)} : Finset (G ⧸ E)).card = 3 := by
        refine Finset.card_eq_three.2 ⟨_, _, _, fun h => ?_, fun h => ?_, fun h => ?_, rfl⟩
        · have := (same 1 0 1).1 (by simpa only [one_mul] using h); rw [pow_one] at this; exact a1 this
        · exact a2 ((same 1 0 2).1 (by simpa only [one_mul] using h))
        · have := (same 1 1 1).1 (by simpa only [one_mul] using h); rw [pow_one] at this; exact a1 this
      refine c3 ▸ Finset.card_le_card fun v hv => ?_
      have adj : ∀ i : ℕ, (blocks a E H.aa H.aE).Adj ((1 : G) : G ⧸ E) (((b * c) ^ i * a : G) : G ⧸ E) := fun i =>
        ⟨(b * c) ^ i, by have := mρ i 1; rwa [one_mul] at this, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rcases hv with h | h | h <;> rw [h]
      exacts [adj 0, adj 1, adj 2]
    have a1 : (blocks a E H.aa H.aE).Adj ((y : G) : G ⧸ E) t := ⟨y, rfl, rfl⟩
    have a2 : (blocks a E H.aa H.aE).Adj ((y : G) : G ⧸ E) (side H (flip H (q i))) := by
      have := dart_adj H (q i); rwa [sq] at this
    obtain ⟨f, hf⟩ := exists_minus hconn (blocks_arc H) hd d3 odd a1 a2 (wt i).symm
    exact miss_add D f (fun v => (hf v).1) (fun v h => adj_dart H ((hf v).2.1 h)) (fun v => (hf v).2.2) (q i)
      (sq i) rfl vt (wt i)
  -- the orientation
  have n0 : ∀ u : ZMod 2, u + 1 + 1 = u := by decide
  have aba : ∀ g : G, g * b * a = g * a * z * b := fun g => by rw [← H.aba, H.ra]
  obtain ⟨θ, hθ⟩ := lift_fun H (fun g => lam (g * a) + lam g + kap g)
    (fun g => by
      rw [aba, K.lb, K.lb, K.lz, K.kb]
      generalize lam (g * a) = A; generalize lam g = B; generalize kap g = C
      revert A B C; decide)
    (fun g => by
      rw [H.za, K.lz, K.lz, kz H K]
      generalize lam (g * a) = A; generalize lam g = B; generalize kap g = C
      revert A B C; decide)
  obtain ⟨i, j, hij, m, hm, N, u, d, R⟩ := three D θ (fun p => by
    induction p using QuotientGroup.induction_on with | _ g =>
    rw [flip_mk, hθ, hθ, H.ra, K.ka]; ring) vt q hq hmiss
  -- even representatives
  have hrep : ∀ p : G ⧸ Vs H, ∃ g : G, (g : G ⧸ Vs H) = p ∧ kap g = 0 := by
    intro p
    induction p using QuotientGroup.induction_on with | _ g =>
    rcases z2 (kap g) with h | h
    · exact ⟨g, rfl, h⟩
    · refine ⟨g * b, ?_, by rw [K.kb, h]; decide⟩
      rw [QuotientGroup.eq]
      change V4 b z _
      rw [mul_inv_rev, inv_mul_cancel_right]
      exact H.v4_inv (by simp [V4])
  choose rep r1 r2 using hrep
  have s1 : ∀ i, ((rep (d i) : G) : G ⧸ E) = side H (d i) := fun i => by rw [← side_mk, r1]
  have s2 : ∀ i, ((rep (d i) * a : G) : G ⧸ E) = side H (flip H (d i)) := fun i => by
    rw [← side_mk, ← flip_mk, r1]
  have s3 : ∀ i, i < N → ((rep (d i) : G) : G ⧸ E) = u i := fun i hi => by rw [s1, R.st i hi]
  have v4 : ∀ g g' : G, (g : G ⧸ Vs H) = (g' : G ⧸ Vs H) → ∃ w, V4 b z w ∧ g' = g * w := fun g g' h =>
    ⟨g⁻¹ * g', QuotientGroup.eq.1 h, by group⟩
  have N2 := R.two
  obtain ⟨w, hw, ew⟩ := v4 (y * (b * c) ^ (x i)) (rep (d 0)) (by rw [r1, R.d0])
  obtain ⟨w', hw', ew'⟩ := v4 (y * (b * c) ^ (x j)) (rep (d (N - 1)) * a) (by rw [← flip_mk, r1, R.dN])
  have fin := fun {i₁ j₁ i' j' : ℕ} (i0 : 0 < i₁) (ij : i₁ < j₁) (jm : j₁ < orderOf (b * c)) (j0' : 0 < j')
    (ji' : j' < i') (im' : i' < orderOf (b * c)) (hi : z * (b * c) ^ i₁ * z = (b * c) ^ i')
    (hj : z * (b * c) ^ j₁ * z = (b * c) ^ j') (hpq : (x i = i₁ ∧ x j = j₁) ∨ (x i = j₁ ∧ x j = i₁)) =>
    ham_of_hang H K hconn (mate (flip H) (side H) m) y (fun v => mate_blocks H hm v) ky R.two R.ev
      (fun i => rep (d i)) (fun i _ => r2 _) (fun i hi => by rw [s2, R.nx i hi, s3 _ hi])
      (by rw [s2, R.dN, sq, s3 0 (by omega), R.u0])
      (fun i j hi hj h => by rw [s3 i hi, s3 j hj] at h; exact R.inj i j hi hj h)
      (fun i hi => by rw [s3 i hi]; exact R.out i hi)
      (fun i hi => by
        obtain ⟨j, hj, h⟩ := R.pres i hi
        exact ⟨j, hj, by rw [s3 i hi, s3 j hj, h]⟩)
      (by
        rw [← R.odd]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := hθ (rep (d i))
        rw [r1, r2, add_zero] at this; exact this.symm)
      i0 ij jm j0' ji' im' hi hj hpq hw hw' ew ew' ha hb hc hab hac hbc
  rcases mono i j hij with h | h
  · exact fin (hP i).1 h.1 (hP j).2.1 (hP j).2.2.1 h.2 (hP i).2.2.2.1 (conj i) (conj j) (Or.inl ⟨rfl, rfl⟩)
  · exact fin (hP j).1 h.1 (hP i).2.1 (hP i).2.2.1 h.2 (hP j).2.2.2.1 (conj j) (conj i) (Or.inr ⟨rfl, rfl⟩)

end

/-- **Theorem 9.** Let a finite group be generated by involutions `a, b, c` with `|ab| = 4` and `|bc| ≥ 3`, and let
`(ab)²` map `⟨b, c⟩` to itself. Then the Cayley graph for `a, b, c` has a Hamilton cycle. -/
theorem hamilton_normal [Fintype G] (a b c : G) (ha : orderOf a = 2) (hb : orderOf b = 2)
    (hc : orderOf c = 2) (hg : Subgroup.closure ({a, b, c} : Set G) = ⊤)
    (hab : orderOf (a * b) = 4) (hbc : 3 ≤ orderOf (b * c))
    (hn : (a * b) ^ 2 * c * (a * b) ^ 2 ∈ Subgroup.closure ({b, c} : Set G)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases hev : Even (Blk a b c).index
  · exact hamilton_even a b c ha hb hc hg hab hbc hn hev
  by_cases hdiv : 4 ∣ orderOf (b * c)
  swap
  · exact hamilton_not_four a b c ha hb hc hg hab hbc hdiv hn
  by_cases hinv : (a * b) ^ 2 * (b * c) ^ 2 * (a * b) ^ 2 = ((b * c) ^ 2)⁻¹
  · exact hamilton_inv a b c ha hb hc hg hab hbc hn hinv
  by_cases hconj : ∀ g : G, g⁻¹ * (a * b) ^ 2 * g ∉ Subgroup.zpowers (b * c)
  · exact hamilton_not_conj a b c ha hb hc hg hab hbc hn hconj
  by_cases a2 : a * (b * c) ^ 2 * a ∈ Blk a b c
  · exact hamilton_two a b c ha hb hc hg hab hbc hn hev a2
  have ne1 : ∀ x : G, orderOf x = 2 → x ≠ 1 := fun x hx h => by
    rw [h, orderOf_one] at hx; omega
  have hbc' : b ≠ c := fun h => by
    rw [h, ← pow_two, ← hc, pow_orderOf_eq_one, orderOf_one] at hbc; omega
  by_cases hD : a * b * a ∈ Subgroup.closure ({b, c} : Set G)
  · exact TwoPower.hamilton a b c ha hb hc hbc' hg hD 2 hab
  have H := base ha hb hc hab hbc hn hD
  have bD : b ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have cD : c ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have hab' : a ≠ b := fun h => hD (by rw [h]; exact mul_mem (mul_mem bD bD) bD)
  have hac' : a ≠ c := fun h => hD (by rw [h]; exact mul_mem (mul_mem cD bD) cD)
  have hz1 : (a * b) ^ 2 ≠ 1 := fun h => by
    have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h); omega
  rcases ring_or_par H hg hev (ne1 a ha) (ne1 b hb) (ne1 c hc) hab' hac' hbc' hz1 with h | ⟨lam, kap, K⟩
  · exact h
  have hne := conj_ne H hg hz1 hconj
  set z := (a * b) ^ 2 with hz
  set E := Blk a b c with hE
  have zi := inv_eq_of_mul_eq_one_left H.zz
  have : Fintype (G ⧸ E) := Fintype.ofFinite _
  obtain ⟨M, hM⟩ := exists_near (blocks_conn H hg) (blocks_trans H)
    (by rw [← Nat.card_eq_fintype_card]; exact hev) ((1 : G) : G ⧸ E)
  have haca := aca_not_mem H M (fun v => (hM v).1) (fun v => (hM v).2.1) (fun v => (hM v).2.2)
  have a1 : a * (b * c) * a ∉ E := fun h => haca (by
    have := E.mul_mem (conj_v4 H (t := b) (by simp [V4])) h
    rwa [show a * b * a * (a * (b * c) * a) = a * c * a by
      simp only [← mul_assoc]; rw [H.ra, H.rb]] at this)
  obtain ⟨k, hk, hk2⟩ := exists_k H
  have m0 : (0 : ℤ) < orderOf (b * c) := by omega
  obtain ⟨l, hl⟩ : ∃ l : ℕ, k % orderOf (b * c) = l :=
    ⟨(k % orderOf (b * c)).toNat, by have := Int.emod_nonneg k m0.ne'; omega⟩
  have hkl : z * (b * c) * z = (b * c) ^ l := by rw [hk, ← zpow_mod_orderOf, hl, zpow_natCast]
  have zpowl : ∀ i : ℕ, z * (b * c) ^ i * z = (b * c) ^ (l * i) := fun i => by
    have := (conj_pow (i := i) (a := z) (b := b * c)).symm
    rw [zi, hkl, ← pow_mul] at this; exact this
  refine ham_of_par H K hg hev a1 a2 hdiv hkl (by have := Int.emod_lt_of_pos k m0; omega)
    (fun h => hne (by rw [hkl, h, pow_one])) ?_ (fun h => hinv ?_) (ne1 a ha) (ne1 b hb) (ne1 c hc) hab' hac' hbc'
  · have : (b * c) ^ (l * l) = (b * c) ^ 1 := by
      rw [← zpowl, ← hkl, pow_one]; simp only [← mul_assoc]; rw [H.zz, one_mul, H.rz]
    exact pow_eq_pow_iff_modEq.1 this
  · rw [zpowl, eq_inv_iff_mul_eq_one, ← pow_add]
    exact orderOf_dvd_iff_pow_eq_one.1 (by rwa [show l * 2 + 2 = 2 * (l + 1) by ring])

end PairLine
