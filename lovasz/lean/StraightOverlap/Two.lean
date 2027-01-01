import StraightOverlap.Cover

/-! A covering of 2-power degree along the points does not split a one-circle state
(`STRAIGHT_OVERLAP.md`, section 2). -/

namespace Straight

universe u

open Finset
open Classical

set_option linter.unusedSectionVars false

lemma zz (a : ZMod 2) : a + a = 0 := CharTwo.add_self_eq_zero a

/-- A telescope in characteristic two. -/
lemma tele (G : ℕ → ZMod 2) (m : ℕ) : ∑ j ∈ range m, (G j + G (j + 1)) = G 0 + G m := by
  induction m with
  | zero => simp [zz]
  | succ m ih => rw [sum_range_succ, ih]; linear_combination zz (G m)

section Hex
variable {E : Type*} {Z : Hexes E} {P : E → Prop} (W : Z.Good P fun _ => True)
include W

/-- The forced pattern at the hexagons of `P` commutes with the opposite vertex. -/
lemma base_o (x : E) :
    Z.base P (fun _ => True) (Z.o x) = Z.o (Z.base P (fun _ => True) x) := by
  by_cases h1 : P x
  · rw [Hexes.base_P h1, Hexes.base_P (W.Po _ h1)]
  have h1' : ¬ P (Z.o x) := fun h => h1 (W.Po_iff.1 h)
  by_cases h2 : P (Z.α x)
  · rw [W.base_α h2 trivial, W.base_β (x := Z.o x) (by rw [Z.βo, ← Z.oα]; exact W.Po _ h2) trivial,
      Z.βo, Z.αα, ← Z.oβ, Z.oo]
  by_cases h3 : P (Z.β x)
  · rw [W.base_β h3 trivial, W.base_α (x := Z.o x) (by rw [Z.αo, ← Z.oβ]; exact W.Po _ h3) trivial,
      Z.αo, Z.ββ, ← Z.oα, Z.oo]
  · rw [Hexes.base_free h1 h2 h3, Hexes.base_free h1' (by rw [Z.αo, ← Z.oβ, W.Po_iff]; exact h3)
      (by rw [Z.βo, ← Z.oα, W.Po_iff]; exact h2)]

/-- At a hexagon that meets `P`, the forced pattern joins two vertices of one side. -/
lemma base_side {x : E} (h1 : ¬ P x) (hF : ¬ Z.Free P x) :
    (Z.base P (fun _ => True) x = Z.β (Z.α x) ∨ Z.base P (fun _ => True) x = Z.α (Z.β x)) ∧
      ¬ P (Z.base P (fun _ => True) x) := by
  by_cases h2 : P (Z.α x)
  · rw [W.base_α h2 trivial]; exact ⟨Or.inl rfl, W.Pβ _ h2⟩
  by_cases h3 : P (Z.β x)
  · rw [W.base_β h3 trivial]; exact ⟨Or.inr rfl, W.Pα _ h3⟩
  exact absurd ⟨h1, h2, h3⟩ hF

variable [Fintype E] {st : E → Fin 3}

/-- The opposite vertex, then the pair of the state: two steps around a free hexagon. -/
lemma turn_eq (hs : W.sys.Inv st) {x : E} (hx : Z.Free P x) (h2 : st x ≠ 2) :
    (st x = 0 ∧ W.sys.pair st (Z.o x) = Z.β (Z.α x) ∨
      st x = 1 ∧ W.sys.pair st (Z.o x) = Z.α (Z.β x)) ∧
      Z.Free P (W.sys.pair st (Z.o x)) ∧ st (W.sys.pair st (Z.o x)) = st x := by
  have hF : W.sys.Fr x := hx
  have hb : W.sys.b x = Z.o x := by
    change Z.base P (fun _ => True) x = _
    exact Hexes.base_free hx.1 hx.2.1 hx.2.2
  have hFo : W.sys.Fr (Z.o x) := by rw [← hb]; exact Sys.Frb hF
  have hso : st (Z.o x) = st x := by rw [← hb]; exact hs.b hF
  rcases Sys.fin3 (st x) with h0 | h0 | h0
  · rw [Sys.pair_zero hFo (hso.trans h0)]
    refine ⟨Or.inl ⟨h0, Z.αo x⟩, W.sys.Frα _ hFo, ?_⟩
    exact ((hs _ hFo).1).trans hso
  · rw [Sys.pair_one hFo (hso.trans h0)]
    refine ⟨Or.inr ⟨h0, Z.βo x⟩, W.sys.Frβ _ hFo, ?_⟩
    exact ((hs _ hFo).2).trans hso
  · exact absurd h0 h2

/-- Three such turns lead back. -/
lemma turn_three (hs : W.sys.Inv st) {x : E} (hx : Z.Free P x) (h2 : st x ≠ 2) :
    W.sys.pair st (Z.o (W.sys.pair st (Z.o (W.sys.pair st (Z.o x))))) = x := by
  obtain ⟨h3, hF1, hs1⟩ := turn_eq W hs hx h2
  have h21 : st (W.sys.pair st (Z.o x)) ≠ 2 := by rw [hs1]; exact h2
  obtain ⟨h4, hF2, hs2⟩ := turn_eq W hs hF1 h21
  have h22 : st (W.sys.pair st (Z.o (W.sys.pair st (Z.o x)))) ≠ 2 := by rw [hs2]; exact h21
  obtain ⟨h5, -, -⟩ := turn_eq W hs hF2 h22
  rw [hs1] at h4
  rw [hs2, hs1] at h5
  have n01 : (0 : Fin 3) ≠ 1 := by decide
  rcases h3 with ⟨k, h3⟩ | ⟨k, h3⟩
  · rw [k] at h4 h5
    have h4 := (h4.resolve_right fun h => n01 h.1).2
    have h5 := (h5.resolve_right fun h => n01 h.1).2
    rw [h5, h4, h3]
    change Z.β (Z.α (Z.β (Z.o x))) = x
    rw [← Z.o_eq, Z.oo]
  · rw [k] at h4 h5
    have h4 := (h4.resolve_left fun h => n01.symm h.1).2
    have h5 := (h5.resolve_left fun h => n01.symm h.1).2
    have h6 : Z.β (Z.α (Z.β x)) = Z.o x := (Z.o_eq x).symm
    rw [h5, h4, h3, h6]
    exact Z.oo x

end Hex

variable {E E' Q : Type u} [Fintype E] [Fintype E'] [Fintype Q] {Z : Hexes E} {Z' : Hexes E'}
  {π : E → E'} {ζ : E → E}

/-- **No flip.** If the free hexagons are in one of their two states and the number of points is even,
then no function that is constant on links and pairs changes by 1 under a turn of every point other
than `P₀`. -/
theorem Cover.no_flip [Nonempty E'] (C : Cover Z Z' π ζ) {pt : E' → Q} {m : ℕ} (H : Circles Z' pt m)
    {χ : E' → ZMod 2} (χτ : ∀ x, χ (Z'.τ x) = χ x + 1) (χα : ∀ x, χ (Z'.α x) = χ x + 1)
    (χβ : ∀ x, χ (Z'.β x) = χ x + 1) (hv : Even (Fintype.card Q)) {P₀ : Q}
    (W : Z'.Good (fun x => pt x = P₀) fun _ => True) {st : E' → Fin 3} (hs : W.sys.Inv st)
    (h2 : ∀ x, Z'.Free (fun x => pt x = P₀) x → st x ≠ 2)
    (hρ : ∀ x, Z.ρ^[m] x = ζ x ∨ ζ (Z.ρ^[m] x) = x) {g : E → ZMod 2}
    (gτ : ∀ x, g (Z.τ x) = g x)
    (gp : ∀ x, g ((C.good W).sys.pair (fun x => st (π x)) x) = g x)
    (gζ : ∀ x, pt (π x) ≠ P₀ → g (ζ x) = g x + 1) : False := by
  have z1 : ∀ a : ZMod 2, a + 1 + 1 = a := by decide
  have z01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have χo : ∀ x, χ (Z'.o x) = χ x + 1 := fun x => by rw [Hexes.o, χα, χβ, χα, z1]
  -- a section of `π`
  let s : E' → E := Function.surjInv C.surj
  have hsec : ∀ x', π (s x') = x' := Function.surjInv_eq C.surj
  let d : E' → ZMod 2 := fun x' => g (s x') + g (Z.o (s x'))
  have hd : ∀ x, pt (π x) ≠ P₀ → d (π x) = g x + g (Z.o x) := by
    intro x hx
    obtain ⟨j, hj⟩ := C.fib x (s (π x)) (hsec _).symm
    have h3 : Z.o (ζ^[j] x) = ζ^[j] (Z.o x) := by
      clear hj
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, C.ζo]
    have h4 := (C.ζj (P := fun x => pt x = P₀) gζ j (x := x) hx).1
    have h5 := (C.ζj (P := fun x => pt x = P₀) gζ j (x := Z.o x) (by rw [C.πo, H.po]; exact hx)).1
    change g (s (π x)) + g (Z.o (s (π x))) = _
    rw [hj, h3, h4, h5]
    linear_combination zz (j : ZMod 2)
  let L : Finset E' := univ.filter fun x => pt x ≠ P₀ ∧ χ x = 0
  have hL : ∀ x, x ∈ L ↔ pt x ≠ P₀ ∧ χ x = 0 := fun x => by simp [L]
  -- the sum by points
  have e1 : ∑ x ∈ L, d x = 1 := by
    have hq : ∀ q ∈ univ.erase P₀, ∑ x ∈ L with pt x = q, d x = 1 := by
      intro q hq
      have hq : q ≠ P₀ := ne_of_mem_erase hq
      obtain ⟨y, hy, hχy⟩ : ∃ y, pt y = q ∧ χ y = 0 := by
        obtain ⟨x, hx⟩ := H.exists_pt q
        rcases z01 (χ x) with h | h
        · exact ⟨x, hx, h⟩
        · exact ⟨Z'.τ x, (H.pτ x).trans hx, by rw [χτ, h]; rfl⟩
      obtain ⟨hinj, hset, -⟩ := H.enum χτ χo y
      have hLq : (L.filter fun x => pt x = q) = (range m).image fun j => Z'.ρ^[j] y := by
        rw [← hset]
        ext x
        simp only [L, mem_filter, mem_univ, true_and, hy, hχy]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨by rw [h.1]; exact hq, h.2⟩, h.1⟩⟩
      have hpy : ∀ j, pt (π (Z.ρ^[j] (s y))) = q := by
        intro j
        rw [C.πρj, hsec]
        induction j with
        | zero => exact hy
        | succ j ih => rw [Function.iterate_succ_apply', Hexes.ρ, H.pτ, H.po, ih]
      rw [hLq, sum_image hinj]
      have hterm : ∀ j ∈ range m, d (Z'.ρ^[j] y) = g (Z.ρ^[j] (s y)) + g (Z.ρ^[j + 1] (s y)) := by
        intro j _
        have h3 : Z'.ρ^[j] y = π (Z.ρ^[j] (s y)) := by rw [C.πρj, hsec]
        rw [h3, hd _ (by rw [hpy]; exact hq), Function.iterate_succ_apply', Hexes.ρ, gτ]
      rw [sum_congr rfl hterm, tele fun j => g (Z.ρ^[j] (s y))]
      change g (s y) + _ = _
      rcases hρ (s y) with h | h
      · rw [h, gζ _ (by rw [hsec, hy]; exact hq)]
        linear_combination zz (g (s y))
      · have h3 := gζ (Z.ρ^[m] (s y)) (by rw [hpy]; exact hq)
        rw [h] at h3
        rw [h3]
        linear_combination zz (g (Z.ρ^[m] (s y)))
    rw [← sum_fiberwise_of_maps_to (s := L) (t := univ.erase P₀) (g := pt)
      (fun x hx => mem_erase.2 ⟨((hL x).1 hx).1, mem_univ _⟩), sum_congr rfl hq, sum_const,
      card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul, mul_one]
    have h3 : 0 < Fintype.card Q := Fintype.card_pos_iff.2 ⟨P₀⟩
    obtain ⟨k, hk⟩ := hv
    rw [show Fintype.card Q - 1 = 2 * (k - 1) + 1 by omega]
    push_cast
    rw [show (2 : ZMod 2) = 0 from rfl]; ring
  -- the sum by hexagons
  have hpair : ∀ {y : E}, ¬ Z'.Free (fun x => pt x = P₀) (π y) →
      g (Z.base (fun x => pt (π x) = P₀) (fun _ => True) y) = g y := by
    intro y hy
    have h3 := gp y
    have h4 : ¬ (C.good W).sys.Fr y := fun h => hy (C.free.1 h)
    rwa [Sys.pair_out h4] at h3
  have e2 : ∑ x ∈ L with ¬ Z'.Free (fun x => pt x = P₀) x, d x = 0 := by
    rw [half (σ := Z'.base (fun x => pt x = P₀) fun _ => True) (c := 0) (fun x hx => ?_)
      (fun x _ => W.base_base x) (fun x _ => W.base_ne x) (fun x hx => ?_), zero_mul]
    · obtain ⟨h3, h4⟩ := mem_filter.1 hx
      obtain ⟨h5, h6⟩ := (hL x).1 h3
      obtain ⟨h7, h8⟩ := base_side W h5 h4
      refine mem_filter.2 ⟨(hL _).2 ⟨h8, ?_⟩, W.sys.not_Frb h4⟩
      rcases h7 with h7 | h7 <;> rw [h7]
      · rw [χβ, χα, z1, h6]
      · rw [χα, χβ, z1, h6]
    · obtain ⟨h3, h4⟩ := mem_filter.1 hx
      obtain ⟨h5, h6⟩ := (hL x).1 h3
      obtain ⟨-, h8⟩ := base_side W h5 h4
      obtain ⟨y, rfl⟩ := C.surj x
      have h9 : ¬ Z'.Free (fun x => pt x = P₀) (π (Z.o y)) := fun h => by
        rw [C.πo] at h
        have h10 : W.sys.Fr (W.sys.b (Z'.o (π y))) := Sys.Frb (Y := W.sys) h
        have h11 : W.sys.b (Z'.o (π y)) = π y := by
          change Z'.base (fun x => pt x = P₀) (fun _ => True) (Z'.o (π y)) = _
          rw [Hexes.base_free (P := fun x => pt x = P₀) h.1 h.2.1 h.2.2, Z'.oo]
        rw [h11] at h10
        exact h4 h10
      rw [← C.πbase (P := fun x => pt x = P₀), hd _ (by rw [C.πbase (P := fun x => pt x = P₀)]; exact h8),
        ← base_o (C.good W), hpair h4, hpair h9, hd _ h5, add_zero]
  have e3 : ∑ x ∈ L with Z'.Free (fun x => pt x = P₀) x, d x = 0 := by
    set LF := L.filter fun x => Z'.Free (fun x => pt x = P₀) x with hLF
    let ψ : E' → E' := fun x => W.sys.pair st (Z'.o x)
    have m1 : ∀ x ∈ LF, ψ x ∈ LF := by
      intro x hx
      obtain ⟨h3, h4⟩ := mem_filter.1 hx
      obtain ⟨h5, h6⟩ := (hL x).1 h3
      obtain ⟨h7, h8, -⟩ := turn_eq W hs h4 (h2 x h4)
      refine mem_filter.2 ⟨(hL _).2 ⟨h8.1, ?_⟩, h8⟩
      change χ (W.sys.pair st (Z'.o x)) = 0
      rcases h7 with ⟨-, h7⟩ | ⟨-, h7⟩ <;> rw [h7]
      · rw [χβ, χα, z1, h6]
      · rw [χα, χβ, z1, h6]
    have m3 : ∀ x ∈ LF, ψ (ψ (ψ x)) = x := fun x hx =>
      turn_three W hs (mem_filter.1 hx).2 (h2 x (mem_filter.1 hx).2)
    have s1 : ∑ x ∈ LF, d (ψ x) = ∑ x ∈ LF, d x :=
      sum_nbij' ψ (fun x => ψ (ψ x)) m1 (fun x hx => m1 _ (m1 _ hx)) m3 m3 fun _ _ => rfl
    have s2 : ∑ x ∈ LF, d (ψ (ψ x)) = ∑ x ∈ LF, d x :=
      sum_nbij' (fun x => ψ (ψ x)) ψ (fun x hx => m1 _ (m1 _ hx)) m1 m3 m3 fun _ _ => rfl
    have hterm : ∀ x ∈ LF, d x + d (ψ x) + d (ψ (ψ x)) = 0 := by
      intro x hx
      obtain ⟨y, rfl⟩ := C.surj x
      let ψE : E → E := fun x => (C.good W).sys.pair (fun x => st (π x)) (Z.o x)
      have hψ : ∀ y, ψ (π y) = π (ψE y) := fun y => by
        change W.sys.pair st (Z'.o (π y)) = π ((C.good W).sys.pair _ (Z.o y))
        rw [C.πpair W st, C.πo]
      have hg : ∀ y, pt (π y) ≠ P₀ → d (π y) = g y + g (ψE y) := fun y hy => by
        rw [hd y hy]; change _ = _ + g ((C.good W).sys.pair _ (Z.o y)); rw [gp]
      have n1 : ∀ x ∈ LF, pt x ≠ P₀ := fun x hx => ((hL x).1 (mem_filter.1 hx).1).1
      have hx1 := m1 _ hx
      have hx2 := m1 _ hx1
      have h3 : ψE (ψE (ψE y)) = y := turn_three (C.good W) (C.inv W hs)
        (C.free.2 (mem_filter.1 hx).2) (h2 _ (mem_filter.1 hx).2)
      rw [hg y (n1 _ hx), hψ, hg _ (by rw [← hψ]; exact n1 _ hx1), hψ,
        hg _ (by rw [← hψ, ← hψ]; exact n1 _ hx2), h3]
      linear_combination zz (g y) + zz (g (ψE y)) + zz (g (ψE (ψE y)))
    have h3 := sum_congr rfl hterm
    rw [sum_add_distrib, sum_add_distrib, s1, s2, sum_const_zero] at h3
    linear_combination h3 - zz (∑ x ∈ LF, d x)
  rw [← sum_filter_add_sum_filter_not L (fun x => Z'.Free (fun x => pt x = P₀) x), e3, e2,
    add_zero] at e1
  exact zero_ne_one e1

end Straight
